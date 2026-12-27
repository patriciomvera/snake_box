import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2380983 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13893107776) (lf 57349) (lf 57349)) (lf 100617059360931) (lf 1053962173398220994) (lf 2089087)) (node (lf 1433745) (lf 12819226795) (lf 68725718605853) (lf 3195179)) (node (lf 48930482233365) (lf 105565532897432) (lf 61029942616103) (lf 3539325)) (node (lf 35736342749209) (lf 69823216705591) (lf 2056439) (lf 139648446742556))) (node (node (node (lf 872488965) (lf 16912449603) (lf 872488965) (lf 872488965)) (lf 92919941079177) (lf 1958095) (lf 141304359002337)) (node (lf 11879587985) (lf 62126769446929) (lf 123709890863261) (lf 3424567)) (node (lf 1269787) (lf 9224227824150620029098) (lf 1908905) (lf 12483354682)) (node (lf 88521223381137) (lf 140200551833759) (lf 8523800679) (lf 11543150636))) (node (node (node (lf 1368199) (lf 139652339056726) (lf 1368199) (lf 1368199)) (lf 129205167038635) (lf 1802450) (lf 3482023)) (node (lf 29139004465171) (lf 3959873587) (lf 140202699579551) (lf 3260747)) (node (lf 18143888187405) (lf 35738221977645) (lf 68727060930605) (lf 85772107743256)) (node (lf 11476967587) (lf 7121298999747529801888) (lf 852056) (lf 548916))) (node (node (lf 86321394720901) (lf 130304812884133) (lf 5973401625) (lf 3490073)) (node (lf 84023517438318590189256710) (lf 65424633159703) (lf 1153045214564843680) (lf 3211631)) (node (lf 2214846487) (lf 106115557073053) (lf 110620845065368920025317422) (lf 139648178307096)) (node (lf 95119098552453) (lf 15570878600) (lf 16846119099) (lf 117659958689846)))) (node (node (node (node (lf 9518817198302440767492) (lf 12885819456) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 6715398561535624495238) (lf 14832771277) (lf 14093884496544365527102)) (node (lf 927837191354318982) (lf 16040583343) (lf 12839492374438441861196) (lf 3440941)) (node (lf 10330573015638421454856) (lf 33539064422427) (lf 9076870068535266394310) (lf 3441023)) (node (lf 35736342732817) (lf 140200686117051) (lf 2056419) (lf 102265856147496))) (node (node (node (lf 2483134469) (lf 15435874383) (lf 2483134469) (lf 2483134469)) (lf 6789194545579406164104) (lf 15101206733) (lf 141304291655872)) (node (lf 1812127763) (lf 106114751783081) (lf 16980353181) (lf 3522875)) (node (lf 10404369013426501148690) (lf 9224227823600260169882) (lf 16040960235) (lf 1105999)) (node (lf 123705863938193) (lf 11806208975238779502624) (lf 17114783975) (lf 13087637548))) (node (node (node (lf 22541129293829) (lf 139653010145376) (lf 22541129293829) (lf 22541129293829)) (lf 1417261) (lf 1802388) (lf 3162383)) (node (lf 86321931657363) (lf 12550824099) (lf 1843297) (lf 3211601)) (node (lf 121506840682651) (lf 68723839311917) (lf 13429734148749316948012) (lf 100065759117336)) (node (lf 15235080355) (lf 9445602264933327044768) (lf 8389615707) (lf 14362001460))) (node (node (lf 112711552966797) (lf 8707709976289488486540) (lf 6376087579) (lf 3277083)) (node (lf 100615985504407) (lf 135802505339063) (lf 1859747) (lf 3482023)) (node (lf 10805829783) (lf 864795044787617948) (lf 1144045712696787118) (lf 100066027552796)) (node (lf 774711505958748292) (lf 745549) (lf 1711436586065559612) (lf 138550679928886)))) (node (node (node (node (lf 1597573) (lf 1695939) (lf 1597573) (lf 1597573)) (lf 26940786663461) (lf 15906480269) (lf 140204578693311)) (node (lf 5435957257) (lf 35737416622121) (lf 123709890977949) (lf 3375413)) (node (lf 101715094462613) (lf 94905178124558541550665754) (lf 9076870067985174806694) (lf 10469212167)) (node (lf 53330676293649) (lf 140200686117039) (lf 1859763) (lf 11274936360))) (node (node (node (lf 11074183301) (lf 16912449615) (lf 11074183301) (lf 11074183301)) (lf 8560118009301034123400) (lf 1008921229322190992) (lf 3195139)) (node (lf 14161191059) (lf 106114751733905) (lf 69825498701911) (lf 3440961)) (node (lf 120409073885339) (lf 35738222026781) (lf 16040943843) (lf 15033491552)) (node (lf 123708011454617) (lf 1441187619047604256) (lf 16577781943) (lf 123156845821996))) (node (node (node (lf 92919001325701) (lf 16912449648) (lf 92919001325701) (lf 92919001325701)) (lf 90673421238059478307602444) (lf 103367511432038939215151126) (lf 3293455)) (node (lf 10537345173) (lf 1387141674136125476) (lf 12986944728738600517664) (lf 3277149)) (node (lf 6936696433977169445004) (lf 68723570810909) (lf 16980484301) (lf 13087473688)) (node (lf 29139809902627) (lf 1630403) (lf 17114833147) (lf 16912449588))) (node (node (lf 253969) (lf 4228259887) (lf 16846135515) (lf 3473693)) (node (lf 118209782210711) (lf 9076626847213796245654) (lf 15906709669) (lf 3187075)) (node (lf 12819095707) (lf 35738356244535) (lf 62129454063665) (lf 13087506460)) (node (lf 88859811084653856798556166) (lf 876635) (lf 141304224653533) (lf 13893058618)))) (node (node (node (node (lf 1597587) (lf 15435874371) (lf 1597587) (lf 1597587)) (lf 10920688686960707141640) (lf 909391) (lf 9445881521099733975230)) (node (lf 10805715085) (lf 35737416605713) (lf 15101305037) (lf 3506485)) (node (lf 828750302635278484) (lf 105015911276699) (lf 7584161833) (lf 11543830572)) (node (lf 123705863954589) (lf 140200551866551) (lf 1040503) (lf 126455112319016))) (node (node (node (lf 188423) (lf 123159664394326) (lf 188423) (lf 188423)) (lf 10994736881380318601250) (lf 1728659) (lf 3285391)) (node (lf 14161240211) (lf 3691421747) (lf 140202833862875) (lf 3547567)) (node (lf 981871590655615122) (lf 68723570860085) (lf 1941613) (lf 1106032)) (node (lf 2617548835) (lf 141300197744801) (lf 966760) (lf 139649520484396))) (node (node (lf 10268844169) (lf 103915460059301) (lf 1108007568553951382) (lf 3211543)) (node (lf 1237015) (lf 1387141674136010772) (lf 141302345490653) (lf 3490145)) (node (lf 8117414155484147122316) (lf 139101174472891) (lf 1135037413930401964) (lf 123155503644696)) (node (lf 29140078338053) (lf 15503909063) (lf 17114816747) (lf 12214362166))) (node (node (lf 647215) (lf 11879702695) (lf 14698569883) (lf 3227943)) (node (lf 1253401) (lf 106115288719513) (lf 15839543460) (lf 3416479)) (node (lf 14966841503) (lf 35738356211743) (lf 1007699) (lf 123155772080156)) (node (lf 127004935774371) (lf 1925325) (lf 1153060609606910140) (lf 12483166266))))) (node (node (node (node (node (lf 155653) (lf 117660629778496) (lf 155653) (lf 155653)) (lf 127005338427555) (lf 1679437) (lf 14093884496544902529118)) (node (lf 1302663) (lf 16040452267) (lf 53332555702301) (lf 3260715)) (node (lf 48930482233353) (lf 101717040758936) (lf 131407277777095) (lf 3359103)) (node (lf 53330676293663) (lf 106115691405495) (lf 2023651) (lf 94569274638376))) (node (node (node (lf 1409359877) (lf 16913031292) (lf 1409359877) (lf 1409359877)) (lf 101716168335497) (lf 1712209) (lf 141304359002305)) (node (lf 14027071633) (lf 91882494582086001678942224) (lf 139103322218653) (lf 3522871)) (node (lf 50031738724379) (lf 9224227824150620029082) (lf 7449976939) (lf 12886007872)) (node (lf 106113677893785) (lf 9371810785588751483038) (lf 8523800663) (lf 100067101294636))) (node (node (node (lf 1630343) (lf 126458870415456) (lf 1630343) (lf 1630343)) (lf 102816082649251) (lf 14765670548) (lf 3514795)) (node (lf 29139004497941) (lf 12550856883) (lf 8265145767599913156766) (lf 3293515)) (node (lf 85835946946058649289785356) (lf 35738221977629) (lf 62129722466349) (lf 92369177608216)) (node (lf 12013838499) (lf 9445602264933595545776) (lf 2056315) (lf 1597492))) (node (node (lf 95117487743109) (lf 130303739076749) (lf 6510288921) (lf 3522841)) (node (lf 87421443301523) (lf 11437512784544503578662) (lf 1153045214430625952) (lf 3285391)) (node (lf 2080595991) (lf 139101174472877) (lf 140203773485287) (lf 92369446043676)) (node (lf 11611218085) (lf 127557309087880) (lf 2072701) (lf 123157516910646)))) (node (node (node (node (lf 1106053) (lf 138551351017536) (lf 1106053) (lf 1106053)) (lf 8486285992611741450374) (lf 15906513101) (lf 14093884494345342271550)) (node (lf 1187857) (lf 8781505959783715651750) (lf 12839366271999406604316) (lf 3457325)) (node (lf 10330573015638421438472) (lf 34638576050203) (lf 9076870068535266394278) (lf 3539327)) (node (lf 53330676293661) (lf 106115691372719) (lf 2056403) (lf 105564391079976))) (node (node (node (lf 2483200005) (lf 15436734566) (lf 2483200005) (lf 2483200005)) (lf 8560118009301034123428) (lf 14027432081) (lf 141304157438144)) (node (lf 10134659219) (lf 106114751766697) (lf 139103053652125) (lf 3350935)) (node (lf 102815008792731) (lf 1548349) (lf 15906726115) (lf 1695879)) (node (lf 123708011454621) (lf 1441187619047702576) (lf 17114783959) (lf 11543371820))) (node (node (node (lf 84122371432581) (lf 15435956326) (lf 84122371432581) (lf 84122371432581)) (lf 90671650296583557193433100) (lf 1761367) (lf 3211535)) (node (lf 10268876947) (lf 12550824083) (lf 53332690051161) (lf 3195219)) (node (lf 86322065875085) (lf 68723839311901) (lf 16980484331) (lf 102264782405656)) (node (lf 15235113123) (lf 9445602263833815416992) (lf 8389615675) (lf 15033172020))) (node (node (lf 918820095555379332) (lf 8707709974640019669132) (lf 8255135771) (lf 3326235)) (node (lf 118208171548823) (lf 7010591510958326464662) (lf 15772475619) (lf 3359091)) (node (lf 12819112095) (lf 1135011022429847708) (lf 1144045712428351662) (lf 102265050841116)) (node (lf 1368103) (lf 876621) (lf 1711436585126035516) (lf 139650191573046)))) (node (node (node (node (lf 1204359) (lf 14362001475) (lf 1204359) (lf 1204359)) (lf 57727112241189) (lf 1062970472298815628) (lf 140203773386943)) (node (lf 3288604689) (lf 62126769446959) (lf 16980353243) (lf 3391797)) (node (lf 88520954912905) (lf 105016045559987) (lf 1908841) (lf 10470088732)) (node (lf 87046200935750735069642768) (lf 140200686117023) (lf 1728691) (lf 13892911144))) (node (node (node (lf 738671712145571973) (lf 16913129596) (lf 738671712145571973) (lf 738671712145571973)) (lf 8560118009301034107016) (lf 12470404365078690807826) (lf 3219847)) (node (lf 10403111059) (lf 797232803100295312) (lf 69825498701855) (lf 3473729)) (node (lf 102815008776339) (lf 68723839311931) (lf 16846282987) (lf 15435874311)) (node (lf 123708011454609) (lf 1441187618913386528) (lf 16577650871) (lf 126455380754476))) (node (node (node (lf 10268778629) (lf 17046683760) (lf 10268778629) (lf 10268778629)) (lf 97318390292645) (lf 103367511405016791359471638) (lf 3326223)) (node (lf 10268876933) (lf 1387141674136125460) (lf 12986944728738600452128) (lf 3277151)) (node (lf 8117288054694580748428) (lf 68723570745373) (lf 16980484269) (lf 10201194520)) (node (lf 29140078338083) (lf 1728707) (lf 16980599019) (lf 17046683700))) (node (node (lf 385041) (lf 3154468903) (lf 14832853147) (lf 3490077)) (node (lf 6715326495144419672198) (lf 9076653869361651826838) (lf 15839592674) (lf 3219847)) (node (lf 14966579355) (lf 35738356244511) (lf 13577312605488510795824) (lf 10469629980)) (node (lf 88859811120685952352403462) (lf 12175328519692063703106) (lf 141304224653501) (lf 117660227125306)))) (node (node (node (node (lf 1597603) (lf 15436636262) (lf 1597603) (lf 1597603)) (lf 10920940892388331929636) (lf 1712335) (lf 9445881521099197104318)) (node (lf 10805715081) (lf 62126769446957) (lf 16980386013) (lf 3522869)) (node (lf 828746454143238280) (lf 105015911211163) (lf 1908967) (lf 1105972)) (node (lf 106113677910169) (lf 140200551866543) (lf 974951) (lf 11275206696))) (node (node (node (lf 319495) (lf 126458199326806) (lf 319495) (lf 319495)) (lf 96218878664867) (lf 14698602707) (lf 3350935)) (node (lf 7748434236364146507923) (lf 3959857203) (lf 140202833862871) (lf 3162443)) (node (lf 1286173) (lf 33539064438813) (lf 68727060930667) (lf 16912449543)) (node (lf 2885984291) (lf 106115557171361) (lf 966744) (lf 12214255668))) (node (node (lf 11342585993) (lf 130303739125925) (lf 1108003719927611542) (lf 3227927)) (node (lf 47832447000599) (lf 1499191) (lf 1153045214564942032) (lf 3514795)) (node (lf 8117414157133615890572) (lf 103916399599773) (lf 1957999) (lf 126454038577176)) (node (lf 95119098552483) (lf 8486466157489704943750) (lf 17114816731) (lf 13087719478))) (node (node (lf 9961593105864873607174) (lf 12819243183) (lf 16846119067) (lf 3260711)) (node (lf 18143619768341) (lf 101717107875993) (lf 15839592612) (lf 3441021)) (node (lf 8191210140627843104918) (lf 69823350956087) (lf 1007667) (lf 126454307012636)) (node (lf 100617059377319) (lf 1794243) (lf 1153060609606779068) (lf 138550948364346))))) (node (node (node (node (node (lf 286725) (lf 123158187999296) (lf 286725) (lf 286725)) (lf 127005875298467) (lf 7315628109) (lf 14093884496544902529086)) (node (lf 1433735) (lf 12819226791) (lf 68725987057693) (lf 3375405)) (node (lf 10330573015638421454868) (lf 105565532782744) (lf 131407143526567) (lf 3383707)) (node (lf 35736342732825) (lf 106115691405487) (lf 2023635) (lf 11274715176))) (node (node (node (lf 2483101701) (lf 17047249022) (lf 2483101701) (lf 2483101701)) (lf 101716705222821) (lf 12396716473473078771788) (lf 141304358772929)) (node (lf 7674638256168252833928) (lf 97318524526761) (lf 16980353229) (lf 3359035)) (node (lf 10404224882845128286226) (lf 9224227824150619963546) (lf 8255283307) (lf 1105987)) (node (lf 123705863938201) (lf 9371810785588483047582) (lf 8523800631) (lf 102266124582956))) (node (node (node (lf 1122313) (lf 15033303136) (lf 1122313) (lf 1122313)) (lf 129205167022243) (lf 1720468) (lf 3547567)) (node (lf 29139004465157) (lf 12282388643) (lf 9371954918371161129118) (lf 3342667)) (node (lf 85837127663781805736230924) (lf 68723839311925) (lf 68726792233005) (lf 94568200896536)) (node (lf 11476983971) (lf 9445602264933595545760) (lf 8523849851) (lf 647220))) (node (node (lf 95118293082253) (lf 6936768500368374268044) (lf 6376104027) (lf 3195163)) (node (lf 100615582834835) (lf 11437512784544503578646) (lf 1892579) (lf 3309935)) (node (lf 6375858207) (lf 139101174472861) (lf 140203773452463) (lf 94568469331996)) (node (lf 11342749829) (lf 15570960520) (lf 1711436586065690716) (lf 126456051843126)))) (node (node (node (node (lf 1204357) (lf 139650862661696) (lf 1204357) (lf 1204357)) (lf 8486322024707295297670) (lf 15906611405) (lf 141304358756543)) (node (lf 2214731785) (lf 1450033) (lf 15101305051) (lf 3522861)) (node (lf 88520954929301) (lf 67623924883483) (lf 9076843046387410583718) (lf 10200743943)) (node (lf 35736342700049) (lf 106115691372703) (lf 2056371) (lf 11274838056))) (node (node (node (lf 10000343173) (lf 917583) (lf 10000343173) (lf 10000343173)) (lf 8560081976655523119240) (lf 123709085556881) (lf 3162371)) (node (lf 10403094675) (lf 97318390276241) (lf 9298167940976811278492) (lf 3375425)) (node (lf 102814874558611) (lf 35738222026805) (lf 16846266603) (lf 14362001415)) (node (lf 106113677861009) (lf 1441187619047702560) (lf 17114783927) (lf 13892943916))) (node (node (node (lf 92918464454789) (lf 138553901154406) (lf 92918464454789) (lf 92918464454789)) (lf 90673421238059478307651620) (lf 48934106587159) (lf 3244303)) (node (lf 10537312403) (lf 837769598262853778) (lf 53332690018337) (lf 3359063)) (node (lf 121506572230805) (lf 33538661785629) (lf 15906726061) (lf 105563317338136)) (node (lf 8338730055520019054755) (lf 680003) (lf 8523833451) (lf 15435874356))) (node (node (lf 918828891648401540) (lf 8707709976289488437388) (lf 14967087323) (lf 3391773)) (node (lf 118209782161559) (lf 9076653869361651925158) (lf 15504007331) (lf 3252619)) (node (lf 14966595743) (lf 1135012671898615964) (lf 62129856913457) (lf 105563585773596)) (node (lf 56628540153895) (lf 745551) (lf 139105067180253) (lf 105565599039546)))) (node (node (node (node (lf 1335431) (lf 14362894422) (lf 1335431) (lf 1335431)) (lf 57727649128487) (lf 663631) (lf 9445881521099734106334)) (node (lf 5436219409) (lf 35737416605737) (lf 14832853149) (lf 3424565)) (node (lf 6789122479188201341064) (lf 103916399648923) (lf 7584161895) (lf 11274616839)) (node (lf 88521357631641) (lf 105015911309487) (lf 1126035161941164210) (lf 117659019165736))) (node (node (node (lf 1105927) (lf 17046683727) (lf 1105927) (lf 1105927)) (lf 1400875) (lf 1761491) (lf 3227907)) (node (lf 12013723795) (lf 864788446912512144) (lf 105785658223678075989245982) (lf 3506497)) (node (lf 120409073868947) (lf 33539064504365) (lf 16040943787) (lf 15436144742)) (node (lf 7084274890716363292816) (lf 106115691421857) (lf 7986815065) (lf 11543642156))) (node (node (node (lf 11342520453) (lf 139654889193596) (lf 11342520453) (lf 11342520453)) (lf 103915728511147) (lf 1108007568553951430) (lf 3490065)) (node (lf 10537312389) (lf 1387137825643986964) (lf 12986944727638820388896) (lf 3318163)) (node (lf 8117414157133615939732) (lf 106115557187757) (lf 15906480301) (lf 13892780056)) (node (lf 29140078370853) (lf 1859779) (lf 16980599003) (lf 102266795671606))) (node (node (lf 647185) (lf 4228243499) (lf 14967070931) (lf 3178785)) (node (lf 7895918115861830975622) (lf 9076653868811560468630) (lf 129757943185572) (lf 3375485)) (node (lf 12819095703) (lf 69823350956091) (lf 1007735) (lf 13892812828)) (node (lf 96218610196643) (lf 1679555) (lf 139104127525053) (lf 123157785346106)))) (node (node (node (node (lf 873787397950718084) (lf 917571) (lf 873787397950718084) (lf 873787397950718084)) (lf 10920940888539839889416) (lf 1695943) (lf 9445881518900173848766)) (node (lf 11879456905) (lf 35737416572945) (lf 15101304989) (lf 3359031)) (node (lf 828750302635278472) (lf 102816351084699) (lf 15638257833) (lf 12214255623)) (node (lf 123705863954585) (lf 140200551866527) (lf 974935) (lf 138549740404776))) (node (node (node (lf 1122439) (lf 14362214486) (lf 1122439) (lf 1122439)) (lf 102816082665643) (lf 14430134419) (lf 3416479)) (node (lf 1220629) (lf 3557187619) (lf 140202833862815) (lf 3195211)) (node (lf 51129505521691) (lf 68723570860077) (lf 68726792478765) (lf 16912539772)) (node (lf 2886000675) (lf 141300197728441) (lf 7919698008) (lf 12482723892))) (node (node (lf 11342651529) (lf 130303739125901) (lf 1108007568553853078) (lf 3277079)) (node (lf 47832447049751) (lf 30239992635415) (lf 1013431976714698912) (lf 3178861)) (node (lf 1302559) (lf 139100906021037) (lf 69826572574823) (lf 10201464856)) (node (lf 11342749859) (lf 15570960582) (lf 17114816699) (lf 12214460470))) (node (node (lf 1187975) (lf 16040468655) (lf 9224371956933029675162) (lf 3457321)) (node (lf 48929945346069) (lf 106115288604825) (lf 1892455) (lf 3473789)) (node (lf 1318945) (lf 69823350956079) (lf 679987) (lf 10469900316)) (node (lf 127005338443943) (lf 1925315) (lf 1139548160517701820) (lf 139650460008506))))) (node (node (node (node (node (lf 548869) (lf 126456722931776) (lf 548869) (lf 548869)) (lf 127005875364007) (lf 6241755149) (lf 14093884496544902398014)) (node (lf 1433759) (lf 16040452263) (lf 68725718491165) (lf 3391789)) (node (lf 10330573011789929414664) (lf 1531963) (lf 131407143297191) (lf 3408255)) (node (lf 53328528777241) (lf 106115691405471) (lf 2023603) (lf 100066832859176))) (node (node (node (lf 1409392645) (lf 14362001487) (lf 1409392645) (lf 1409392645)) (lf 101716705222793) (lf 12396716465226540220432) (lf 141304224555201)) (node (lf 1543675923) (lf 106114751783085) (lf 14832738461) (lf 3391803)) (node (lf 10404368998033204142098) (lf 9224218816401005428890) (lf 7315742763) (lf 1597575)) (node (lf 106113677893777) (lf 1581121) (lf 7986667575) (lf 105564659515436))) (node (node (node (lf 13745036271621) (lf 138553498501216) (lf 13745036271621) (lf 13745036271621)) (lf 1053937981860438178) (lf 14765670548) (lf 3383707)) (node (lf 10182728842672787832836) (lf 12282388627) (lf 9371950412022486253726) (lf 3178833)) (node (lf 88521223397525) (lf 35738221912093) (lf 13429788193594314408012) (lf 10200973336)) (node (lf 12013854883) (lf 9445602264933595480224) (lf 8389615723) (lf 1695796))) (node (node (lf 95118293049477) (lf 8707709976289488486564) (lf 6241869851) (lf 3244315)) (node (lf 118207768879251) (lf 11437512780695877238806) (lf 1925347) (lf 3457393)) (node (lf 10805829787) (lf 139100905906333) (lf 1076488969238724782) (lf 10469408796)) (node (lf 11611185285) (lf 647245) (lf 1711436586065690684) (lf 12214730806)))) (node (node (node (node (lf 1335429) (lf 1597519) (lf 1335429) (lf 1335429)) (lf 1384489) (lf 14832738445) (lf 140204578824415)) (node (lf 3288473609) (lf 35737416622125) (lf 139103322218715) (lf 3178801)) (node (lf 84122774184073) (lf 94905178124558541550665770) (lf 9076870068535266164902) (lf 10201653272)) (node (lf 53330676293657) (lf 140200686117047) (lf 1859795) (lf 13087604776))) (node (node (node (lf 11074084997) (lf 1695856) (lf 11074084997) (lf 11074084997)) (lf 8560118005452542083208) (lf 15101206673) (lf 3187075)) (node (lf 12013707411) (lf 106114751766673) (lf 1826911) (lf 3408193)) (node (lf 120407060603027) (lf 35738222026797) (lf 15906726059) (lf 14362402902)) (node (lf 123705863905425) (lf 11806208975238779502624) (lf 16577781975) (lf 117659287601196))) (node (node (node (lf 9731907717) (lf 139653412798566) (lf 9731907717) (lf 9731907717)) (lf 90673421238059478307651596) (lf 52232775720983) (lf 3260687)) (node (lf 86321931657349) (lf 11363464594523139899412) (lf 53332555800609) (lf 3178845)) (node (lf 103914654638229) (lf 68723570810925) (lf 139104127639725) (lf 10201096216)) (node (lf 1351717) (lf 811075) (lf 8523833403) (lf 917556))) (node (node (lf 918828892453732493) (lf 3288719399) (lf 14832853203) (lf 3440925)) (node (lf 118209782145171) (lf 9076653869361651925142) (lf 15772442787) (lf 3449251)) (node (lf 10671579287) (lf 1564735) (lf 62129722695729) (lf 10469531676)) (node (lf 88858040197222780681601030) (lf 876623) (lf 139105067180221) (lf 13087752250)))) (node (node (node (node (lf 1335443) (lf 15033983072) (lf 1335443) (lf 1335443)) (lf 57727112241161) (lf 778319) (lf 9445881521099734106302)) (node (lf 82209907429036952849055752) (lf 62125695672361) (lf 139103053766813) (lf 3473717)) (node (lf 720660063086346376) (lf 103916399583387) (lf 7047274537) (lf 11275395112)) (node (lf 106113677910173) (lf 105015911309471) (lf 2023543) (lf 123156577386536))) (node (node (node (lf 73735) (lf 17047347326) (lf 73735) (lf 73735)) (lf 58827831877675) (lf 1794259) (lf 3252619)) (node (lf 12013756563) (lf 1466419) (lf 123710025195735) (lf 3522881)) (node (lf 837756402579759250) (lf 33539064504349) (lf 9224444023324234498218) (lf 917511)) (node (lf 8265006124671624773776) (lf 141300197744825) (lf 7919698008) (lf 138550008840236))) (node (node (lf 92919001391241) (lf 130304007577771) (lf 999917328870719638) (lf 3178773)) (node (lf 702645114753925252) (lf 11363464594523139899412) (lf 123710025212113) (lf 3408225)) (node (lf 8117414157133615939724) (lf 106115557187741) (lf 139104127393965) (lf 117657945423896)) (node (lf 29139809902597) (lf 1630279) (lf 16980598971) (lf 105565330604086))) (node (node (lf 647199) (lf 7449468967) (lf 14967070875) (lf 3211559)) (node (lf 7896026205551422750854) (lf 106115288719529) (lf 15571108004) (lf 3391869)) (node (lf 14966579351) (lf 35738356211759) (lf 974899) (lf 117658213859356)) (node (lf 100616656707747) (lf 1794253) (lf 1153060609606910172) (lf 126456320278586)))) (node (node (node (node (lf 1089541) (lf 1597552) (lf 1089541) (lf 1089541)) (lf 10920940892388331913224) (lf 1827023) (lf 9408965512754617893054)) (node (lf 14026940553) (lf 62126769446953) (lf 139103322218701) (lf 3408183)) (node (lf 828750302635262088) (lf 7010609527555859234970) (lf 15638257833) (lf 12214919222)) (node (lf 123708011454623) (lf 140200551833775) (lf 974903) (lf 139649252048936))) (node (node (node (lf 1237127) (lf 138552827412566) (lf 1237127) (lf 1237127)) (lf 102815948431523) (lf 14698569875) (lf 3449251)) (node (lf 29138736029715) (lf 3557187603) (lf 140202699612375) (lf 3244363)) (node (lf 51129237069837) (lf 68723570860061) (lf 68727060930637) (lf 17046757502)) (node (lf 11208532131) (lf 141300197630113) (lf 7919698008) (lf 12885426228))) (node (node (lf 6198790635083801870468) (lf 130304007577765) (lf 6510288983) (lf 3408153)) (node (lf 84022336846697872777953286) (lf 34638307581975) (lf 1153045214564941984) (lf 3309933)) (node (lf 2214846491) (lf 139100906021021) (lf 69826438291503) (lf 138548666662936)) (node (lf 11611185315) (lf 13960265864) (lf 16846250171) (lf 13893025846))) (node (node (lf 1302673) (lf 11745452199) (lf 1810525) (lf 3522857)) (node (lf 48930482233367) (lf 105565532897448) (lf 57731273482279) (lf 3506557)) (node (lf 35736342749213) (lf 69823350956063) (lf 13651140118577370775602) (lf 138548935098396)) (node (lf 127005875314855) (lf 1925339) (lf 1153060608667254972) (lf 13087801408))))))
set_option maxRecDepth 524288 in
private def p2380983 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7bc16e82df03d6048406c808f011a022c0128023004201141d4833b10f10fae2d584588677148402281eb00460094046808f00e201cc023804903de0b7c16e868506760b84010822d0f4216e41f587cd09ca150c12b84f490f301140108023004a022c0238049011a023c06c81eb00e201cc0f782df05ba08dc1d488791181232e22f85ba918b10e406580bb0596110c3f6847f066e051243cc0450042008c012808b008e012404680d903d601c403981ef011e0b7c16e8237075221e2343c6590de619921d4c8c9118a0d1c1d4824b0d5e1be434348c9869a0b3c12588c7918e1a52462c8c50e8d231e3778688918b0c343e3871b0f7e148411882a910fb02240cd811c8a8f1a143c243098f6a0aac4044237846e08d40388073008e01240f782dd05be07ac06c808f011a022c01280230042011400f85470d0a21f43c5878f0e2e1e0c3a188c505aa1a5431f866f0612051423f84410b1e164c21c801d03be0732184c7930f1e08d4090832b06120d443c4879d0bae0c941db88ae918b1c5c3c9878f089a046c26480cb003a13a40ef84f7039a13e428d85870b2615342aa8441080210c423683df08b20f6a461c5530bf121f60118025011a023c0388073008e01240f782df05ba151c342823703d6011443e88c18e8a1d3445fc2ab117b078c290822c90fb008c012808d011e01c40398047009207bc16f82dd0a8e1a1411b81eb10f303640458045003e1aea342c3430d0a0b3c375c68f0d5d1aee35d86dd83c607743d387a90e32007417e86ca8d9f0074365c0cb02351aee290822f05fa1ffc40087a709f613dc1f2852b0aaa163c218887d08811a161a183a88c5f19642dfc6f30d01151e11b823500e201cc023804903de0b7c0f58121011e02340118021008a150e3c287470b7e151c2a1847f06761484220858f09ed16fe186833b0f7e1e8415582288a8f0cac198834b0f7a0cec3e887a10a42175c2a983270b2213d22a1c1450752122643c866c87d714543e7433b83c61e82186c2fd0f7d08de0388073008e01240f782dd05be036402280050006000418680e108960cec1f5834d0f0a048c319867703e213f43e187c70e36150a091c073000a1a04091823687d703640388073008e01240f782df05ba0004001830d01c20cec170808f011a01d401280230042001c00283eb07521abc31e866d0d0e1a4c0a28251059e119c293823707e618cc35d86770c5e07c436786dd091215043e744898a8e122422f857f8a2a16fa1f5c0d900e201cc023804903de0b7c16e800100060c34070833b05c2023c0468075004a008c0108045003e001c00283eb059e22f434a86bb0d7a18fc31786330cde1a2436e8677028a09440f8852709fa112c0f580d90afe1d4438787550a861d0a2bfc57f0d0714542dc457f8a8e12143cd857f0cf7144c2dc457f8afe0bf4404457f845e077408e811b0afe1ffc391865d819600722bfc1b110890fae06c807100e6011c02481ef05be0b740008003061a038419d844b011e023401280230042011400283eb08ce08dc319867703e213f43e187c70e361e142a1c3db09ff14841f044838fde1c8400e444d886604721f5c44b028a19c4320868b04a214e43e187c70e361e1429084f307c213941ed433b811e0234024804700e601c4012802300420114002800307d20fac226833b025208e433486e30d05113627f863d0d5e0ea422682cf0d2a18fc3378689090513fe3368687090705142028250889b1134128868b0c8219c40a284830e8e1efc3c287cb05fa0fc60d8811c861b01c40398047009207bc16e808f011a01d401280230042001c00280030002196432e86330c72199434086bd0d9619ec0f888bd024604a411b830d0676023c0468025004600841f881450ce219043458251089b150c3e744338f1606c43cb43f180e201cc023804903de0b74170808f004a00840038003080a094434286470dd60fc4219844d0b750fc62bf84ff0b71048e1f88123047108de35e866500ea01c40038003025208dc1f948bd869a0b3c34a863f0cde1a240a28251080a119c29383f283df0014001800101be07bc32e86e30cf522ee27484f6917305cc09c48b78702181a45ac07b07e6192c37986bc91670ffc25648b185da0bc40ba80f4915f17e42fd854f10d922b625485fa915717442fc48a990ee0eca36cc6db0db11bde26886f70df21b5a453c43508b5225e44b87028d47191435148a58e0a1c0a451c4e50a3a142a450c16f016603ca44fc18507652276257860291370b1c00e4899886a1162384c4a90bf91a8638486ef0d41225e38286ac912b128424884008d37191434d4893886a1152448c6930df2197a447c5390bcd2236065888b8872110a444c1af0111194e375857e8c7701ec31d8652910f0754168488582660072441c19f03660222440c8670df521fe15d82d290fb123424c840090f721dc1d648798df21aba43bc6af10eb1be437b443f887e1652439c6ad10e31c1434e4635801218dc31a486f85720b4a35bc6450d6d21b624984a5080121ae00483f30c6a1bb435f4869893617da433c63f0d2921962e585e68d1f1be434942a380f60a8c32486f10d1d06660d481990111218e0e0824707fb0ff400e4861892e12ac200485f88be118c3ab485d8fca14543f3485b8a2a211242cc7e108be1f8a42bc29b0755) (ReplayFast.packedGroup 6 0x22248ac34302a7050c0a982d892270d7c2fd470387320bba343c1db04c9199632387030c0d18de044848983f60e5417542cf82860b3c0a9c8670cdd01b62448142800f012403687850092011c0368743000e1d8c0a9878b03460364022841181a2045a0a9c06d0092011c48a8742824b092c1288527047104862c7844280db011c48987470d0e1d3409282f70e9218dc349863d0dae001c3a08121012202340458071003e1044470875903561274332815502a60d841de806d123310a427146658a261c3c3a880cd003a077445d446b89520d942fd41259226011c3a386370d2618f436b8007012202340388411024a1d62208c0030002104409386650c66196406f80e108d3167c465441188d2119c26941259226011c3a386370d2a18fc37d86890d0e1d3400387410242023c0458071004a0084022801f00060004208875f1232037c32c86330cca049c092846b08ce0ce42f44919824210443af88e112320cac1b08745123b09442a0875c9233144c24e81ab0e1e1d440aa8157019a007448682ab00da10a41f24411893a06ac1b286270bfe0f2c0ab8411055601b2343c0470242023c04680250046007c34386930c7a1abc219c70f0ea223f41d8832b068a0cb41b7875f0e96175c21949139226001c32dc0d90116011400f865b05f60bf43ff87230fae1a7648c88e08ccf10d4479465b92061dc438987750eda1a74365811d0ed200740cd88e10112144c154890c8c6f001c0238071004a008c001800111be0b5406f82bb0cb6049431b866691db14844764913803e244c17d89150f761c6c48dc59f0f8616e448cc51311d9245e2cf85ba922b1a1c349863d0d5e001c09080d9011e0234023808b00e2009401180450006000447e83b106560d041a2832d06de049433286330cb2037c070859f11c20dec2dd851308be2344185820d01a2045c0ca81a5108e1cc442487b10fea02242e8823d064908363bc877f0f021d94310820c9227148402280d9000e007c468811b01a21c4c476491186820cb43d2490f87220e4c044490d846206fc119490b87060bba484c1f705e1241e0fd80889207034408d4687800e011c03880250046000c00082d905aa0cb415c8687024923fe1a288fc8d0b0d041a287b688670c8c11dc2cb05920072100c281011107be25d845c800f07bc024804501b2011c3a180070f0a23fc3c585130e2e1e4c045801f040223843c3420185f20fc408e88d903360804044400783de01243c281ef0092007c02280d9008e1d0c48180210046009404680070f061c5c3c7823b0f3a0d4416c86950c7e19bc3428433022e032c00e81df05b908061008668847707bc024879b003e011404580d9008e1d0c481878b0276001c3c1836304760be43c3859f0b7214543cc85530b4f1394279423b8e2e23542d382a70476077c03549058aa613d2481c04903de23fc3c248ef8b3616743cc83d90f2919b637c866c83df011c47781ef0e8d24060ff822e83df23fc0f748ef83de23bc47fc343011e0234012802311fb0b64478c8f10d2523ee2e885f691f3214442985d10aa617da343c68701bd122624483b291df148438d88ee91ef177419448f58652096419148f387b216bc22d48f18c7a1abc1d948ef8f86007c476c2dd03ba0074457c0cb0872111235dc5cb0bd107be29086bb03c607ba106c5d1115d07be022804703de1d3435d82ab045a23b417b87490b3e1c3c27b84e909ca1d7410681fd0d061d6a476c04703de1d3435d82ab008a23ae0f1823291bb0bbc462c58106451aee02381ef0e8e001c3a242df84a20b7c2f341ef8a42007c022802100460094045808d01b204840f788dd06120bec3eb830d11be1a5431f866f0e461ffc12488c5003a076c35d88e9839213da0fac1db054a07d411643098a420c22473c1f7058a0bc2184c723049223540ed822f046607dc0fc83090fae201c472c59f0d05238e0fa822891c3167c2dc48df85720b5246ec1ef01b2011400f88d78a42235a46dc38f0b5a185a46cc6cb0d9e007246bc2fd055608cc11881db0082235636588d3803a23461e883e0919f167c466c2b905c501ae1328267082201aa460c387011121e60fd86698cd20e2c408c58705e51bf60fb82c505d509ee13d86dd82d60222367c3d107ea204421883de8d3b1b2c08e801d033607dc16280890cd30e2c17545a7823a066c18580888a8f0aa40fd82308677190434b430b883610741f142df8dfa1ba434541ef81b2011400f81ef05be147c3da87b305c3166c34142df8e321ea436e82dd8a8613da11bc2a9011107be06c808b008a007c003830d02531efc3e185210e3604a40ee86ce82531c6c3e3822f046609e443e41238b3a16ea003c1ef011e0234023807500e200940118021000e000c000834d05b21a4434a86470c7e1a743378689028a09441258467080a149c1f981230d8218cc31c86590cd2037c07081290b4e0b0418582e283df023c0468049008e01cc0388025004607bc16f82dd046e0cec2a382e0875310dc22142e18092011c038807303de0b740478025004600841d482e10f051a161a8848502890b86024807100e6011c0f782e10cf601243c580470e861c5c3c9878f01b2022c022801f07ca150c27b84f303be155400e8431019606c408b45438b1e13a432e8444875323243c2433b846e01c403980470092)) (q (ReplayFast.packedGroup 6 0x18fc34486fb0d0e1d14128853909e50246023806b0e8e007c022802100460094045808d011e024406c800708661d34121875f02a61d043aa870f0ea204a417b874911be1a4c34a863d0c7e1b5c34486fb025e0d3c19c87450e961a040fa8323063e177c2f0823d08020224034819702f6055c257847f0942134c3ac412f808e01ac00f80450042008c012808b011a023c06c8433000e1d34121875f02a61d043aa870f0ea222143a282510a7213cc2c784e909ce007406680bb088e04bc2538400910b1d5438787510d0e1d2c34081f506460c7c2c5823f003a033405d46878b96078c44784fa82531d1c094834f11561d12094c74702a61d043aa870f11561d1415b874b0d021a1c344863f0d2a237c3a4887902520222343c251049614e411a84f30b120c8215bc2bb05ae1a5431f86891239054e3a3835102a5090e023806b0042008c012808d08661d34003874704860d641b2874b076a1d02121c04700d6007c04584330e8e1d3415b85210ea21c3c3aa88850e82090c3a583350d0e1d12121c23b048522163aa870f0ea20cdc1a6874b0e8a08ec34085d706420c8c323c23d047e221215bc52100d6011c0108023004a0234003808f0e8e054c3a08647056e163416b86950c7e1a2425488d50bfa1d1429c82508c8f01ac023801f0042008c012808b011a001c219874d011e1d1c0a987410eaa1c3c3a882430e960aec16b86910d2a191c31f86a50d12230417b8749095223543a282510a72226c2fe87610b86234246ac7550ea21a1a468c38106211a1e0f186869183011c0358747004a008c00f80450042022c046808f08661d4438787550e9a001c0a9874104861d2c15d82d70d2a18fc34484a911561d14128853909e616242fe48ab855623aa121c6810bae0c84191812d0256007412180889137188c4554885910a0222219c04700d6001c047808d011600940118021008a007c219874690fb1af41f944338eaa1c3c3a889150e8223f41958345065a0d043af874b0e8a08ec2eb8433025607d40448513047a23843a4865b872a0c82219c7510e1e08ec3aa8327064610cc11e86af011218f41cb869311be1d220fac12b025a02240fa801c829716b4177406b80d6052c32d4411834610421cec39b073a022232dc13b0cb5218628a88088d9f12ec2d586188d3b0b1444d46878aa613d42c484e710c217f20a5c06b003e011401180250116023404780d902961c6c3e180d102360bec34e87ba861b0d7c2eb811d0236051c100430b8c5217ea0a5c90305f623f40a5871f0086238428983e082970d041a2832b12060bec186814b06161f7c28988e082971a1c044814b09921b3c43e823b0fd21e8c2eb82a5047a0c8414288bc8d0f04ac0ca811701921a1c3f487db0f46175c11d801d117f08fc193468791be238434985130c7a2344357823b07620dbc1bd83090645052e044887d0fd21f6c3f187a30bae08ec0d282a5047a0c9c08b812d02961a1c00e487d91be238434985130c7a2344357823b07620dbc1bd830906420c8c121812d00390c36196834512060bec3fd87d50b3e0c343fa85bb08be1fcc32ec0d1095218ce21a8442861b069420843098bae177442a4129858604ac1cb88dc80db15dc2dd406b800e0364047808d011600940118021008a007c036865b003e01140108023004a022c046808f01b2001c036812905f60bf418687d705720ed416787ed06560d441a6880b0bae0c24035811686131e9c3ff87230476200448f8327047e1972035c5d705fa1e9c3ff8723047620044938089054a08f40f1806a8253007c022802100460094045808d011e0364003806d061204a2244c23b023a046c0cd8201011202b41c2801d04860c82184c01f008a008401180250116023404780d9000e01b418480410e4612241a688bf0e3112261da87210082050c337863f0d2a237c16b871f056e0e0c17543b585760cdc1674309803e01140108023004a022c046808f01b2001c036830906560cdc1a8834d0c660ed4244811c8d030e14460448989121ea43d387b704760fc40cd85d701120e14190824311b11226244811b0476248447185d71016066c044823d070a0c7a319c7f10fda1e9443e852103ea2352184c01f008a008401180250116023404780d9000e01b4023807300e200140018001028619bc338863f0c821a5434588df05ae037c15b82bb0cb218cc340891b024a04741da83090913148446843b58a420c2a184c3b50b020c2424446378962181a244c7a312161e9a184c8d706110ed649183b50f46059c31b43b584020ed4244808903360e5c49287a6876b1f5c3d183b5124b092c11a8328924724841aa830892371fc43ea87ed10f221f2036c06d05f6246c3b887130eea1d9c3b488df0d2618f435788fd06560d1419683410efe1dac3b285d704762494044892306420c8c11f8884924f059c1004925847a0c84491c36f0761246e03689151235247e11d80ad003a076c11f832100d605c448f491b8e360bec48d87ba80db01b43b387750e261dc447e832b068a0cb41a0877f0ed61d942eb89208247048c3bb49218476047408d820111c7059c0568089003a0a940ed88e284030c8c193816b040101b648a871b00da1f0c19887bd04760cc43de834b0fa2175c1a387a1065604743e387c30d9600740ed823f064e01ac0b3891f854a) (q (ReplayFast.packedGroup 6 0xfc07b40f3807e03ca105c04104151316210856684130104104441f883e13122b4c4210ad115ae210856a898f107c26344c3883e130a1edc3d107b524861418920914300fc45048958c4a22524b4c62512cf12ec26f49658b5e0f6428446d787b21b5a327c64f00f51c1649487968c6316b42ee861e851724ac42941fd83fa0a2a004c63100111aa635c86a88d4b1c14352427b814209ea4b1c0ef05dd199625786648ca71c143294961847e0c82370c5df06411af61f985610d7a1bcc370495f92a61ed24aec5b301e20bba4adc58d0c312566238846d0c31255e01f80410e7e16b417a49558b1a0bb2390c7f10e41254e28c812492a3017408f494f85860d6c4a6c5df04820c822bfc59b0afd25262ef85290a5e252430b494b86a20ce43b549498b0e0c8233ac07b0c921bc433a49478eba24a43a149458ac6185a22ec9290f05115e22b858508b9250e2e285e8825f16bc09746e38b3e24a2327c6e30c9d24ae28c85c0864b24ac3cb431f864a163418f46898b321a224a0c47108e60c8a49fc59d0b3e1f8244ac35507120f1a3f7c7ef112a1daa49ec0e708b121864308806920f0bbc17680e9120d24ee0fd82ec804b1714012493986de156c302446f88de11b422a466f8b3219ba49bc05d0239102620483dc913b156c44e438b871a0e2c04449358572221a0f7c5ab03dd24ce2cf87e4926324a44044237856208da299c5ad0c361864210858d0a660bb40ff85668c3b0e7c1d080888c3718742c0861a925f1bec468492d85860d5c191492b908a24a628c85b8843b011410e417b80aa05ea493c1ff0c5d249601282d28e431c84044406d80da0b4a34ac06d0b760b4c2ba80258d2a00942f4492381b212bc22c49218a6a091a48fc23f0399247602d823092371714303491580ca06840ad49038b3a232a47fc51b0a1121e617b887891db116c22e843b098923ae15583c291c7172c46ec4850bd123661a2880c91af030c08546c58d8a0fca46ac8730759234629c85ea8217042c44882d291930aec19682d291830ae417348ab8b0a1102447c4a90885222619b82d2910b124c23e487f893a112236ec2f105de0a1436e486d8bbe12da35dc3390d751d561b782f48ddf164c22246d780ba0f82368c2b9089919f619c887e86770cec33e4663855e0a9c04446458c8a198a366c6af0759192e325807a8d8301a413546418c8219f235fc1ff05d91a762ce85bc8d2703bc178468b866219ca344c59f0fd51a1e35f83f28ce706141d6467181da116a337c59b109d050e2e88825106e174c2c581428cc307dc176432f865e0eaa31cc6d107e618e4360465b80d209b232bc58b0881191e36d86608c7f0cd431f464386ba0904135463f8576221a15bc4e50a3a0ada31ec19d111118be27285af07b2146c286460b85361504305462d8b3e16da305c5cb06e2179c304c8770755135e24983a889a71c1436644b785860e0c191444d869e0b42167c473027105ee0f2822e818f0024063862d0de2195a091c4e50a3613da047c08f02f60b3c226877d0a2a1dec1ec8122889b023c0bd82cf096e023c0bd82cf011e144c3be85190ec61394226850d03fe245c3b444b78ef6166c2dd444d8b2e16ea219c5990b750b3e3bc82cf086611343bb4489896e10ec22a444d8b5e0f6428984351126110426b83dc88670b3c28987710e2611843a0877d0a321d8c27288ed0823079427b43b581d20222186c37b07550b76440804885af10dc22042cf8ef614543be42b783ba13d2121c5010c0908ee27384f282f71df404785130a3214543b1877b09ca05ec2dd85970b3a167c3bb876907b207fc286417b8a2a1dec231845f0e8205ec3bb41f581a611120bdc4350a261dc438983d90b5e23cc0738153003a13b428681bf05b9054e02983e0828721b4220408f8286023c3bc41438b7204943c085970b3616743bd8777025312ec094412f87b21172094c3d9112504962cc85b881bf028413e8088811f023c2e084630e81023e2dc85970b3616742cf877b0eee1da421a808d81da0f6422d407185760cb4168406b8a3e0f6a024c5c50bcd011e44085e6804b1bbc37d40218c1615d430440078aee15ec30340038b4a0e0417240018092011c0008743000e0364047808d004a008c01080450f0a000c3ce806b01be1d8c47f807081bf24541a8878b059e0be415c878680d701ac481876280d724541a8844d0286121433786730c7e190c34a86ff05ae007e2bd85e8800700040248785008e1d0c00380d9011e0234045802500460084022801f000601ac3b184110f0a1c5c3c9878f0f160bfc34e88fd065a0d043c487830bae0cac048c005011201ce0958397064501ae38b87930f1e24541da878b0f120be411d86810bae0d643c3832106460ae411a88c90c8e1e0a001c0030ec601ac038c4110f1501ae38b87930f1e23f4196878904760c32002c23d0cb5000e38b87930f1e24541da878b0f12175c1ac8488800302441958025008e023c0358021004610cc121875f0e9a1d1c000874106c20d5c3a282b70e950006048832b008e01ac0108023004a023404784330e9a001c0398071000a000c0008143076a19bc338874b0c7e19041aa86950d161d1446f81250c5e037a048c025008e023c035801f0042008c121875f0a421c3c3a887470122164411d869d0e961d2419c88df0d2a) (ReplayFast.packedGroup 6 0x19e633c864c940f0eb406c8754818303041694197834e065a4adc7f1092e256a502c62f0fe5065e0cb808894071394317820912c9256e255848281bf0e3c2d683c50786256c06f41ef87b203b40f74a0187b227224ffc59b13fb145c2dc49fb85720b424fcc5c70a7a179a4fbc18f076515f625d845508ae162c21e80f302ea1862229c2e70afa114a108c2b90d6e1a6c351821107551a862d2850d0a1207ac2ad86a1119927d6068844893e717242f4421185c608441684191853a06441d940bf8c961934004880f017e0b4a4adc16902da256a4f8c1230892073c05e82d88a7714ec4f84973852625cc45a89f18b8e179a37bc6f70bd127be0168031045d05e622c82f1050a05e41d1495b92b60bba4f6c349075527ae16285b1040a0bd24ebc45b08aa05dc05580f291db115c22d88ed0b2605e44ae43b18762275c2b949e9886a11024f3c6eb05a527962ea84930bf5278e37287a493c3069c15883ca8ca7194c34849df815e16524eec1df03ce0ff24edc4e50a192766194832106ae04e24dec3331379275e32886b293ab0a141438616838b09fc0e249d393a21c4c4b0c2c912c12746165812d064507160e2824692470ae41bd82e492170b0c48544d18c8e1b64082892309a1273e2c989cd893a034422149cb891a12e426f4889818622221dac2f907160bb41778207076927262d980ed114d271e23085bc938b270427b49c38976224a4e0c58f088926fe45485ea937b0d143de49bb8bce19ae44082d084130a1c1044127861e0c4429381270cd61b1244fc0ef087a23ca1b9c29f113d057e1b983ad02be0c423b7c83d0c5e212a388c7110ede22d2148c29106fa0eaa4dcc5b109da081428546df86660ce43df4549870218121f9c54907e61b7a31cc18d0765122e31c848a82970e3c0a549b789ca146c27a49b5871e1b3a4d9c43b0b2926c627484f8906720cc00d801100321c4a4d7c463125526b62ab89a8935715444d4c82f0036004400c801c934f0cc4197c18b075904261ba832e806f00e401b8108934b214c310884493470f4c1ea85949343189c42246378b5e146c31b499f92561f3a4cec8090c46214a4cdc5530bf926663c98998931f0cb44c749998022006c00c86c2912f225c1d6455d8aba168430149978a3613ca4cac5d30a9617f24c9c6eb05a125fe1ba868a900320044bf498f91920dd44c749918dd60eaa4bec01112f923c6464832d11e1263e37583ac9317262c22d437f86fa0dfc32649878aa2152c3e3c7c7130d263629484c48fbf1f7c00d801100321bca4c5c0f1083e1152105c28504152626284850d050e15a231bc3d909ca18bc28482870ad2082429481bf09e9168e2d18636890700442414981802226024c3c01b00320044376497f8036006400886f08d431a8430246e58fe225fa2b0c6af0d1e221a03dc07b0dca15824c1c58f08b125fe4c1897e930b115c22c8043087610f400d83d2930717ec2ff85d30baa155c00849818032006c35c432f852a0cba4bfc5fb0bfe174c2ea85570907006c00c848292fb006c00c86da92f701fc15949798b4a0b8a4bbc5a90ac6142207bc16f016603da4bac58b088525ce149853b1169088e0f582e701b2045c111811892df158c27585368c1b138c30684dc854f0e0c1aa82f912e20f04153866301d225ba4b8c2ab05fa0f024b7c2c305d60bbc2c085b1064208fc105496d847e1b8400d494d8596253400c496b88721102496c6f908c21ba247bc76108c62122462c71908c61be243ec85f107211843ac482585721c9c169868f0d3d208e2f0847c903f212422f88409037139c2ca481785860e6447b481585960b241fd47ef826217843f7480f857a0afc31a47ff881a111a3edc2c307321f0e2ee83208f53013405242af86aa0a9c157878e8267161c46240e3859610e4071813301751e3e340808902560c7a3b8c2c9064d1d462c584448e57164c223472785720b9209ac13507f502461ad8090841b1dd4106401d8e72007238cc7310ee11c4e39e87508df31c3c37c46f38e3e1bca378c7230de11bb638d86ec8dd31cbc37446e78e6a1b9a36dc7130db51b5639f86d48d871c5c36146b98e321ae2318c5d50c6101ae20e806a88031cac20046ab8e521aaa1e8c04307a10f6e20e83da88031c9c200401b80361002008c0110801006600c8400803b207c00e4771902e00723a8c82300391be63a8801c8de71f6c00e46f18ffe0072376c7c300391ba640a801c8dcf206c00e46db8ee2007236ac82500391b0e3c7801c8d731ea400e46ab901e00721fdc3fb00390f461e8801c87a70f4c00e43f587ea00721eac3d5003919ae355866a87e71b541f9407b8daa01ea33cc6ed0cf11a9e379887c80131bcc00446498de2192233fc6b90cfd1a3635c868c8cab1be435340978db6025a328c6e90dcd0fce36183f2812f195404b407b8ca201ea324c64900f51936326807a920f0bec483409185860242106c77104191af620c86bc8c170d24305454387aa150a34ec45f0d39221624c86568fdf0e0c49646438fe21fba318c4371109151e2a7864280d70f44035400585860012001c2c10005109e17b854683e700ec0f941f1807607c220ac415084d158620c8560896b105c25a4425882a1092070c03901c1159e1cc863081bf108406f405f807a017a218c41b086103d601f80f481ef)))) (q (q (ReplayFast.packedGroup 6 0x1e02556c43511ef126c220428b8b3203e447b828a955700fc021845a81bf037c46d4aa9807e2aa246bc57711ad2aa602082ea951b0b0c1cc8a8c954f050c4564aa59092128c3c04aa389ca078c27b4aa1853627da19dc1d5052a0cea54fc36f0d9d2a762528800953717441b388ac95331664406837310a523762ba88dc93c312744f4441b88362782537c41b14dd08de20d823684c7106c1314259883609620e6c41b03990bce20d82f2942f106c50b4a138836284a3c7c41b0f1d257620d895c945b106c51648ed883623b20cbc41b032d0ed620d83b48023106c0084019883600624a6c41b1299198e20d8662930b106c4c242af88360aba00dc41b00350a9e20d82a68717106c1c5427b883609ea30ec41b0c390e7620d839c921f106c48749078836241a36ec41b0db918f620d863c9107106c441420188360802048c41b01211a0620d86808113106c04441998836066254bc84d068a201a02ac055145525b64b687e8952b0d3c42a4a938d0a202c1a787a68857013c21583e4952303542244a8f94361dfc1a2876c91b3236442a4a8d8836250400c80110802268a4f3c02d0891265627289951311009601282d0867715dc19d821e86e715dc061834313ce0dca545c96f10a12a263f484a90ed1264e2bb899307652a1e2a987ae950b1dfc253849510651dd62548493094a1dd242bc37510ad2a0e06c88ff85860bc242bc32d07591e4e1ae85fc88430dc41d5441d8682215a20dc421083a106c29083dc884310843c9482f8a2a0492415c513024910864178929083a10842cb859b1056139447f453f8a7e121e24385ea950315042f34a4b85da292c1754a7f85f2068c1e040c5818a0b620f9c67903e529f621c83d291af061c46b4a7b81ca0bc253cc1d505b129de251835f0bfd0cbe1a1832e94eb0a544fb4a638582298a2bec5ab0af929ce1a2804894e30a6445a497985720dec4bc4a45851215aa4f0c35713c21a045224a6f82ea07ec0444a6d824a213a45fc6eb10dd22462d8820513d604441764771912204120e6c35b002a003c45f823f039a1dc24b6c3450fad073600a800f117e0d6c03481cd12d9247e0fc891e8827129c2094a6b83ae1d723b8c1df04c609aa277c5c50b45098e2a68a6a839b08fc00a800f117e0d6c164806900ca006c340839d09de1dc42ef817101220e940e6828904c614da535c55500350536220814d088929a606a844494cf030c0c288fc94cb17e420685fa94c70e044bc401f8d1e21d400f82d291670fe44594a61892612943ef40c5818a203a45fc35b0262178440a88be8f870e243e14385870a0c7a335c66b0091297e122877094bb04c40ab4a5b85ba0b623b8c5df0ee1296611e826494af178409883228dc314bc37041a7834e01840ad493d887a24f20ebc463086507460eb81d10c6919d617c82ee832719d40c9491f859213b40ed891e924716944914a5582620562529c5df0a5e0ca2411c131104529462c784f293832704279497385fa015c08a408d8b660232150c2a112e516862d785a09463163c220478f85ee1e3a4e9c35b13a51c463b98710931716cc4c5496d859225b236eca370db925f628e897c91c70cfc4714a038a36280a444c2bb111127662908a30873f16b41cf46718b6619c24cbc4e5132d26b64c087b48d2716cc34949818a9e26b24bbc54b135525be2a987b4906f17644b747f189d625da3d6c7ad1301120e3f8848281c7032c07142858bbe0a12035c04300d50f6e02183da84a720dc008825286770cec16849cd84820c9a46ac09f00bd233646a88cc84b3123424c801a84a720dc00d80190da905262c289cc814b0d9c2a785fe80c7018c006802f04b2094c12d8323014a104c0a4813882df0ca40b789d8949f160c27a405b8562016a136c55304d929361c182c305d9292e2d9886c82f714840bd4a498a4213ca11dc5210475276e28e89da948f152c2fc48b1946e22c24aec38b12ba02220fdc2c303f60e5417648eb86c623aa026c2b1009a08ca522c3c3078a0aa40cb4a4386b604b40ac417585e205d41764a418ebe1d1c1a2874c947f17143014a3d8bba0e6430b4a3b858e03d2516c411145a139c2538495002128e623f85ea946f00fc02082f0873f07ec1cf82ec946b08ac0178230946714c42ca4661858a1982516c41101aa0482512c4390156111a44ec541009121b60598a248f1f0b0c1c1835705de0bb40fd81f7145a0aac15880890f1e05bc43682468b430f644b2889d08a9157e2d0837d0abe1812518c05503ca08ca218c40b086128be401829b0f5d28b61ab8197078128ae1ec83e0945314bc1234a2785361f9a02dc05b046528960b780f4944712e42ed861894430b1410282f0943f0464016811c943b0b141e8409d8456027411746f7890a1bda50dc3510686202a50cc5c511b91a4e163869292fb13940f281dd07a214323bac77512f920461a2829f07550bae40882ea8a1f16bc28f83d90a1d0a162eb85e1106507361408285039926ce2ed85ab1365284e00d8a12942f006400880d6942b1e8c0ea8786942700640088401059a268a179c2fd05620aa41c5808901d20bca508c0e50d95283e24283510186118c34a4a0d88c616ea4f9c5a91419120624089f2876b16c41da4a0d8aca0e4430b490185f62402036c6af0d1e01b2505c4610b75282617d80e90239) (q (ReplayFast.packedGroup 6 0x166c41d83450d29143e2cb805583fe10d444f83d90a3e143c55584550a1a183c2c884ed00aa268a3facab1008b01142cb81030b36201c2cf87d70b3a200c21a828b1016174416ac51d09ca10442688594841b16742cd8597127e20ec41f81ff11dd01162cd8045041a0b54559884c85ab167c14581030b2e0b543f1884703fe10d41ec851f08aa14343f884bf146216d625285b485ab167c145810301f2165c16a87e9086a0f6428f89d708861fc453042d5831e118c145810303fe165c1ec851f0a1a1fc42c88a31140e030c32f420d808a167c145859906560d0c1a0832d10460b54423820d0f621fd42e884a907320b0c2fe8927129e155c09885b485ab0a2c16a8044904710d43f487d50ed22a243d185d10bfa155c2a788230fbd22f61cc82c305e913460ff825b13b50b560c78343020613441ec851f05aa1fc405e84490cbf1dd454244d188c6166c268884c85ab10d4231857711e60364082865f0d1e0b54085c1cf024501162ce859b0516040c07c8597127e21f441c883b107e20f40ff88ef0b3a166c41d81030a3e011405e84e509e6135c2a585510efd01160c781030b3a166c41d893f03fe15dc036810b154227dc02287af051a22f2477c5d106860cb43bb87f307320b0c4778926940f15dc2cb82d30d32219c32386b1140e0412411c4bf1045249e1af832291df21b417a428b8b32167442081030cde249c344425b858e2872081c5990206096c3cf859d0b3e1e543c3838f11de189425d86cf0b160a2a55cc0d5094e069a477c25b0b361e642ce87950f2e2ae450788ef0ec52ae612d81030b321e7c2cf87870b361e643ce86230ef216743ca8597071e174430c84bf157a266246dc2590bb2158c30a425989320964008801907a2224a3bcc5d91571096e3bc88db0bb617642c5825b01f22aec24c849d1583285c2224abf8032007255dc65711b7040c12d877901f2165c55f8abb0932236a55fc10304b61de407c8597157e0e3c49f8abb886a2aea55fc59d0b3618942cc85970d9e186430b893f1076236c25e8565088228ac2c9895711052aee25d83eb15561894367838f07260e241c880f3110602d44b489cb103612645094a2b8932138c220842d0b26255c04449b5893224623bcc77904b6166451589b50f0128ae560866e936b16744f08840929718bc217820701111de612d8779020515f61ec857c8ef3252c3bc48db8c4a16742cd8597127e20ec1c788db1446158c3bf49af893e2aea4a5c94b0b1617442ec85db10661264220494b8c4a167c2ce894b0fd226d441f494b955a18942ce8597127e2af4434838f0a96288c3bfc0110032006c37447798b32215433784e50b3a21042cb851b07b226242a585a68b6b0064008801b0e31096e2da87790ba2166c12d877f11af26bc426477f8b6a1de412d85dd0ba21dfc2ee894b13751dfe2ce8847107e1fec3bf8463066e235c022851b1455096e2cd825b1086118c2e08a8d8a32212a12dc5b50ef217442ce825b15192a6600881e8951b03e454649af9086283c3bd47799532166c55f89af10861de4560c351137526be50789af0ef92afe2ce859b01f22afc42188d510712afe54c85b50b3626bc425825b81f213942ce88d51376048c28d893f06560ce41a784f30fe6096c3d74ab78032006c00886e6953316d455b884708c62a6255bc59f0b3a166c0818597157e118c55b4abf8c462af442188390fc6139421a838f11b6165430c8563058e0b1425f80110e312af62528abb8aa223ea55cc56311b52ade2ce859b12562a6e425837389ca146c279883d12ee10d41b94a8d91aa20fa235c62308d523be07c88d48b6b166442485b510aa283c3c0859d108203e446a866e8b6b16642ce88410cde16d434448ad8952266a2dac43507b2262c1b9c49308810cee2538a9084b7096c3ed428b8b3a1e542cb88ef08a9040e0818a8d051616743ca84bb0b2e23bc44941038b3a166c546828b0b2e040c40381291005040e1458a8d157e040c2ce859b0b2e0cec55e859706e604a455b433b868a16742cd89bb1075040e2da859d0b36165c55c829f06e62aec3108aad0ba21ddc54d88ad0f5e0cac0ea833b0206264a381c2c30e052afe546828b1256165c2cd859d157b20f4094884a957316742cd859715722aee4268129107d2ae6556859d10792ade4f0877a916308144584a9992562142546ca99151a1e742cd879915621e2a546c59b15322a34423880510862ac61a289ba951b16742cd828b01f22a3440588071006283c46a876c94d3177455848d5886a146c1ec83e107ba29a446a4a8d88c616640c78a8c956b0d14196896d0ff60c24558c2c30b292a362cf859d0b362a344268a9710761a5621a8441088a11fc05e8694951b165c28d84e5024613cc0e78a8d1376264c14f829515152a36272851b09e6048c1958345065a1a144b6883f0ff6077c2aa854d086a11041848a8c924b111423f80bd124926ee2ba85770a36139409184f3039e14e44dd4aaf86ce266a54cc28b01f2165c54c859b0b3a23bc3cc8aaf0f292a6654c859b1562201c559c84308c613460c784350aee165c220844508fe12a405e84d10ef61a641a182d295630a2c54c80f90b2e0f64557c893097e0f6421a84410a36111425284a90fe2285a54cc0f90b3a21f4495883c851716643cf828b0b3216744208a9913c2) (ReplayFast.packedGroup 6 0x24940278597071e023607686750b26023202ac0f1014a013c022857700aa0d8c3ae87450a32075414b88870d2e190410d81eb0c5d03c60528925009e188c2e8859f06560154078865d143a1da2078c38f05f22aa44754055814a249402786230ba2167c02285970e920e3c3bc805514ca037e008801b0ed50296492804f0c4617444f9820f0b3a01142cb893f0eae0e3c17c86191552037c0cd836307920acc03f84c308da11d4220404f924a167c2ce804f01e2029440181ef0fad02962cb85990b3e249402780a501e20c240d4820f07421fa41f183b1142910ae2ec85db00350ec61ec8a030762122413143e3924a15d42bb859705a2219c37d85e70a720ec625d83d90a36294422a43a1924a081c18441a992da03b40d443098b3a2ac441f40a581e2013c492859f0b2e174431080a5097618542b18565061200fc076863d12ce123c24f87de861312ec31083eb08ae10ec021863d12ce127c0088984814b03c449285d10c4221a402780a50b3a26bc2a9854b150e1dfc41e8a2f03aa272c0be8992814b249431085d10b3e165c1a18341065a029425d86150ac61594184871f0ed21a5431e84de8613174431086cf065a0d0c19583991222190c37240a58c4216742cb893f0eee1ebc3f984a3014a0e6453b8a230aae1dfa0d4c7f5068a06a20e3c20f124a13941ec8a030a3618bc3f881c7037e26cc4db85510035081e07683d9011a227c28d862f025e1fc421d8041040e081426083d3011210ac00841f3807607ca0d4c547151e2a4c39e839913a60244025c0cf0096068408b410b8a3220f2078c04f124a167c2ce859701e2200c1d087d681e303c4272804f124a167c2cc85970612167c2cb89250742042c1d887e88217167c2cb892507421f8c32e87690fce0a7c08581a8874310d40fa84e501da272422c825b0b2a184422289eb0f510c2621a832b0fea0d141a18341065a2ad42ca88230cba0b0c18440f1924a167c2ce85990b2e03c41f1837307410f8e2cb85990b3a167c49280f1009e0e8414f859d1072167409181cf0c3a06a43bb40f186561fd41a28343068220fc3bb88ad0f5d013e022874d11aa01142cf87490b3a1d5c49980f101de00fc1ec851b0c5e252c103820507c6022402786f8926701142ce8757124a235425d812e91ab01143ae80450eb20a7c022859d0eae083c46a81230e82073c0d4466985f2066c1038668924b16642ce8841008a1d84500868882530bec0ff812913b6096c178490785f607fc17540558bb60152482c5d912890bce0ff82f3046122662ee89d0906f079c27c47a981960f420cdc1ad033602223c7c1e312091dae00c86f885270ddc14983aa8eab090441b45f986ba17e236fc58d0b160bbc30884588c3b12a44fa4613897622622bec2050a19141e51b861d120d020604081b6876315d42bb8435124a1102145c04b023d09ee02c822884a7016404442298342047a0d4c3430316264a094c05105f607fc17582f1140e27bc13d8114820b014450f811b04f600c411441038ab6141c3aa802080ab12fc30c40458b2e040c02280550b36167c1458625020a23bc3f284bb071e0bdc30c861b0b1a17640d4410580aa01141458625020603e42cb8129097604142be41298c4a165c094893e83530e7c262412983fe0e3c17b810505d60bb425e8a3a820b07fc1c782f712aa186202ac0550b36167c3f280450cde23bc25d810301f2165c21a845901de27842908441088a126424680d7142e139c208405580aa1a240228597025224fa035c51100d6142a02ac25303520414081859700aa0ec212cc48d04b10ec62ce83a1937620fa129c5990b3a210408181ff008a165c28f83d90a1a12242758253093228c20d4c10303fe06a436f83a10dbe1674022810301f2165c556883d0c4217444348539093617ec401836f0a3e1dac2ad861309be136c0be8423085e0ec40da8367145d1dae24d8a310a151b7e2ce80450c4217442cb86cf0c2e288c2b189af0efd06a62cc859d10822ab40224105820a06a42cd893283531664082866f11de01142cb82db0fea166c4038a97065a18843fb83990d9d04160d481050b3e25b2082c1a90d12011408180f9155a04120d4c1030b3203e42cb81a911b2015408245478a8e1b7c1a287ec8a8f1e3c40541058b3a200c1a2810483530114081859901f2178c0d48aad02090836106830986860cb43b541a98bc60cac264873f101a0d0c1a0832d0f022a943dc87fd0612247c04881a9055a01940ab8131025a1b540f087a90a8e10b412948eb8c46174406f48d7907e0ce43f947f58b12162c2e885dd156a202c36f87ec8f1f0cb43fd4695892e12ac3ef420d8fda0cdc3b641058b3a083440140458fea166c4218463020601142cf87e511de0a2c2cb8105109a235c3c787f706721a523c7c2f70f1e0104526410582060bdc2cb838f0cc223bc2bb86230ba211ac4758abd0c321dec3d984bf0186061c1a682d30d32191c08280d905de164416386e703ca0044530c54b09f123be2cd859d10751fd63fa828b020603e42cb88ee943b0cac1a685fb0bf21e8c2a78a60940f16440ff850d146a096a477c055086a0f644eb84448feb011414581030b2e24fc0ff838f05ee183e176858d0b260b52022c28b0206165c2cd859d0b3e0114403880300aa1f5a022c0450b361fd442184630b3a))) (q (ReplayFast.packedGroup 6 0x17417d88e702361b2c06986f08453117c2bb40a585f616cc052406b80d608a412d423183fe16c428e897d120108a600382fb0b62072408281218c1e04820bac4ed087504860ff85b105f615f43bb87c9031616e4289805d120208c40e7828d021223f43f980bd058629bc050811e80d7001c12d82fb0b62072408281ff0b620bec06884a905de04842c9806b02ea0bb4144808900ae08a2082c1ff0b620bec076810b0d26241c473810507a1082e0a280c90415096e12d85b307b60a440034331807a046a177c0d1111d0296076805d0149020647f808105d5096e003825b053b0f6c148c05d09fd096e02e82fb01da029647380ed086a1b2c052420b85f603b40a2810b11ce033c1e841c9807e01040418085155223fc1d1417b81ca032408d410b81da23b2003c007064900a62498a9c800f001c01488070b76117c500880282070d0c50c870100db1adc34d81c8800f00a40038799021602f43c2806d0f3a071c06880d301961d8c361818b090a0b14448801f06de1b32036c0070f0a00a43cc85b1021602f406880d301961d8c361818b06860b1444884ed131e0dbc3c483ad096601b421a845f0f29001e08580bd0052001c148817b120616e4289851901a2034c047818b05de096c10581030f990a4616189030b72144c28c80d1011e082c3e68a010f91082e0c580d1151e082c41e81038196034c2d980ed114e10d41e88459095e26e4448810306de225a105c84d05220a72003c029000e07460e889030b7214641b941d1920620ea003c10b017a00a42d980ed01a2034c06588a7086a096c1e88459095e0744198808f0416122435686af114a1a3c30380070b9e0b4c3de433186de0dd444887f683a313a4259410b821619b4085802914021e62085c1d11206042c2dc41d18052112c50081d0853b1c0450c42918d361adc3998819105207220e8c145107506560958194805300a44ff879683930d0c0e480c183a20afc06041c985220c241d6829d076500a6014864282f3117c2db4029839200a41ca80bd01a2034c0bc808f0316183c177c7f3131e1f22105c33108ad05e62d980ed086a096c0bc82ee839300a427e866f058616cc076843511fe0bbc105845903920e5c20f85e10b2919be4ff866d92061e52332c34114f100a6014864393fe1e2a31eca8f1431184e254836712ea17f2014c029072a044430987850f7a145c06885cf06ea1a743b387c9091216cc21a86ad0cca1162309c0bd13fe1e244c780d103161d8a308c7950c1f117c219460390ea2862014c02913fe1e122fcc69d0f9100a616189ff0f221e3438a8395017a044406880d301961d8c361801512061e542d9843509d212cc3ce848500520bd42dc81bf0abf144c27b44b38bae16521cac9ff12061e540a2c435088900a61a1818b06de0e5c1ca83ad01121ab4357808b114a19b4347814505a60b64014857b000e203c2af84b30c99133626683ac84b7164c12d86708b470a14100457f86820ec2084c10910ad02060b58081074515f63e483430eed15e61d683ab01260a3c0c945778afe2022287c3d3088d134602b81a10229082e16188ff04160bba260c5d70bf106560ca815084a700f412944898316269c1d68457841a1ef2228c341052a0eaa21dc28900d50f8e0c5834b0ded0ec614a83b286ff200c25881ff0b62134c452837f0af2173c2288a830fd90e861b38aa686ff12c40ff85b10b46180c1b7855b05da1644035429d853a0dfa184c17f031219320e8c1d1018b0314168429f8b6228820f7c6850fa20d243d041c78f0a0d143ce417b937a151c3e841098dd601c205dc1d500e21bac084405589da15f2027c01711610116027859b00aa210c3378597008a1d6c477859f0fca03b43094055809e23bc2cd859f0fca01143ad80ed0cde165c02a838f0cea164c16382c501490156027859b0b2e23bc022875b0b3e1f9402a82fb01da272402e86cb0236034c12d89090dcd01562cd804f100e212c027859b0f320a7c2cd859f009e1f94022875b0cde23bc2cb843503ea2aac2228543017a0344534877b0fee062c478404f809e167c0228055127e05ec3a4408d825a02ea02ac055009e24942ce80450b2e1d5c3ca82fb03fe02341c7860e82f71e1c078c51f0dad02964e481f507a102460ff817b09a101565008054811b015402789250b3a200c3ca808d06de0e643f9832d03fe0bec02e851f120208c40e7828d132201c2046c59d009e1e540ff82fb0b2e241c33080e502f61ba202ac045124a013c3a1859d0a1e1d5a027c08d009e249402a86250b3e01142cb893f0e9212ec0d889691396236a046c04f124a0154312859d008a165c1c78a23011a0be404880ed0dbe1b3a048c04f124a0e3c02285990b3a01543128597144602343bc877f036218941c7888513e6186425e8a2a811b18943bc838f0eae037c44286ce80ab01542cf8091011a1fa44dd893f009e24942cf832b06720d441a787d50ed21e8c1c481cd11321bcc21a81f4811b024402789250b2e0e3c046859d00aa20fc4dd80910b3a013c02a8925071e0be455480a50b2e0232052c83f11ae0d441a787770f5e068c153409180aa013c492859f0b3201143a4875f13760e3c195833906a20d3c3a587410e8a177416187ef039a253c44c895701be1be455c809080ab029402a80f1038d06a61b188c281e3) (q (ReplayFast.packedGroup 6 0x13e2d8804e88d71744235412186920482031c07f00c50bce17b82f285ab16c416a41298a3a04a22bbca3714dd15b61a18a668ac301144124507808a16ea185c35b06150d7e17d8506809f0b14027408186ce020208dc35f0235047e1ae811e80e70b0c039420986b608222aec5d7124d02462c3809089a30d2c46e44cd8b5a29a2259c51d154512c61628890894306b44b94491808a1c9a244c045125105d624d817488af16b445e443f8b5a1c0a21dc5a9120901562d88054886314643a1418983120eca004c0090eb50ebe37a8701114a1adc302856d07550e961a4829b0c12090a1cbc5550a9a1f1a0e8c18103a10e562a887ac82bb128c0ae437f837a07c2185c12d061605521a3c23d05690c2e24884a1041308242ef801884cf0d1c0c48299075d090e1a4889c845f02b419442298a821df2106c5b10d7d07460c6864a837f17ec2eb89e282bb175c489412193f229c208fc54f0482099a08dc49714b9040e27384f4810312ac2ab85fc801316c40ff88a2800f00243e98009101a001c3f5808110aa2364081879f0b761cfc40f843503ea14842a1844509ee032c0ee86d48207212408187b90e7e16ec40f843503ea150c22280cb0daa077c088c55f0b71040e15c81bf11c2219c28985170d621bec427857f0b76169c26788d08103002404087d281c3034c2a14081800e00243f5880d1092040c070811b01021e040c5873f086a01740fa811f10ce1ac41d988e1051a144c0a280cb11a6243408888f3109e0b84429411f90de02f4222411b8012212432e808082070024424800701021e7c4ff8637109d0386406832b06860cb43c0811b0ff9002600487cb001203844238805000e1f8c1a281031086047c35686f5061a2384539856f1089047e1bd8871114a1c9c48d80d90cce20e422785ba82070d1408186910dea21bc4708a73017a08a2081c5c511c20dec43888a5048625e2070c1030012001c3f188e10a2601741f2885b1086048c2d381e503ba10c42a58719014605d40658a25022d01ae2738a60801300240908009020601ac0a280cb01a61bc402e85b90a260774474822e80d7002421a8145022223cc43085b880130834003800903a201ac1bd815d0b76117c41f811f01c2023c2dc804901a208a62898539138105761a285bb08be20fa035c85908650026003820d020600243e887bb0b8a0dec0ae87d106f6047c3b380d1137a07bc03581cd06161bb2004c007041a040c114837b08960174197811f10421cec004432f838e023a185c05103c209ee0338032841b040c106871b12061f2421a81f50882150c5248493130d083610685bb06fe040c22f872d10260174004861d011d083632e820d06fe0dec047832f0d5e1a3c4fd886f04f62382106c34306820cb4106865d0b76117c1ca420d86561d9410685d706161dd42a7862909810e56195857d0fe6046e254811a86ff040c003837f045310d40fa85b90a26051406586f3045222ea1bfc8590b7506de05e89c482bb10cc07085e90996133c44b891a81c31bd438088a50d6e133448d400986f603e409d818b06860cbc46686ad0d5e07ac438868f124627ec43788e101b2029c0e7802b037202f42898117001208b432c80a101c205740db437380ba045a114c1e504510bc61528a5884530774379410382060c920dfc341110d040e003810302421e2c4ff88071406048c0df862e82170c8411483268207040c08581d08427062c1a583ac83a3183c3e4411f8316121408f41c781a20512085c1030f0a001c08189ff0c6e1f32081c0070206074430881c70216082e481883e83a3040c336810313fe07420e3c9030fc1040e00384350426040c3c381c70f3a111405e80d110de1d8c43386fb1431040e21a82f10205042e1bd83450416042c3808943099616ea178c37b05e211140c58a1b017a07ea178c44505df034404741038e3a1f643ee87e902061da414fc0d10889084e003865d04261e1c3b1837b0572062c1a183ad0d5e1a3c4fd82d30b7209ee0e780bd04b7144c4e24213800e096c1bd827b03160d0c46683ad0d5e1a3c4fd82130b7109ee32e808e84b727fc31b87e4845305c409c4211859610fa105c37b02161c2c48d4209859604b44e6801883f722fc1d6417b84ee0b8a0bac4930b6905ae14a83470755047e1a5887b1285046e2eb830a82170d14108406b8596039c035410986821584228410582d60e92076c50d0a1202360df820880f7106403d406b887a0232003c00700d62124085808192062102035c06b000e280440f85ba80d7001c3cf89ff109d001e00382fb00d61cc412d85b103fe0414076817b05de020408e40ed83fe16c439882fb00a2015c07680e501d21c6404481750cc103b62d8829f05e20b1c38c406b800e0bec03581090e461efc40580ed020a200c22f837f0dea01740bd863d0ed903b640585c50f7e001c403811f0eda2a3c50c86f5114a03b440184b10aba2022076c5b301da046a08fc007023e04864658802823f16cc1054109800e0bec12d85b10392041409085b105f6034411480e90866117c3e4805d0a3e09ec480811f0112073c0be81fb02121fca114c0d105f6046426886ef0db9042e17d85b301da051408588e700ba1b2c06983d080d7001c03582290b62017408d82ef81ca08c20bdc2fb02f608c2114c007100e029411488028237) (ReplayFast.packedGroup 6 0x576310815d051d0fae24d82d687d3100400d801100320f4c22043e38b9e152210dc1d50435095619182550651037e2a083530bd500262cc80090b7101b60e687448013002406f849b07c5002606f8599074e1d4c3a7870d0ebe17143a38a4107d211fc24e85e90e821c040368743001216e21f4c12507c70f8c289870f075f139409184410822077453e416d89b605b423a40df8b3218043a380df075e1d241bd84330b7221f428985af086a229c4eb889302ee107c23684d714621d7c2e286a0875f16c406f8601086621f44498435131611b44f440df8eb20f64481875680130d0c022847f091a126c24c875f01be17142f484fd0eba0ebc1bd823b0e9214a400443e388621d721c2c5ad0db90cc624083ab075a05fc15042af8d021b82134c241055e09a2173c35b032e08f41c24295808a1d1a147c49b10d21104224854b0aa210dc50b42898f161efc138c045126107be28981b68157202405581dd03dd02ae3df8031015502c62aa854d003102ae37880ab0162032c3a680450b7216ec28a8461100e23cc401422b815a02bc34341ef8f1612243df41b7808a16e20c7c5d70bf505962ef810a812b161447b40378696118c0c089f704e21214219818f0b761704481857509a20f8c38086ff082e059432286d9006e135404a85710c9e192436986c707d10606357887509a216ea0b4c03f066104062d480ec81f71d0c2308794817f0a5433840b5816a1b7c3dd81d10fc616ec23087e10b56270c1ec885d0b7102d605a80bf0b3e03ce50587ae817f02d42cf834901f502d60f7859f016a02fc50687b0817f16ac4e187b507b223943d940b583020e9c31585ab0896270c48b80b502021f3c47283dc816b0e9c07c843509760fac180836f06e202fc05a818513c2023a05ac43509760fac45080d90b56112c2cf83b30d5a1abc35988710d1e21d432885b90a2606dc2a085150bce26fc2bd85c308fe0b9c30f81eb0ab615dc2b9842309ba05a40798017016a248419441b78f9e27ec43781cf036d02fe1bc837701b210d42cf828d05360a643e780bf05721a4443882e70b7207ac2898a350456077400e80ab088902fe39b881d105a02fc3e7418183020a243f4876b108d0a260c082890fc607443dd428983020a242cf80f910fa16ea144c181086a07bc48b84630f621f2c422829b0a821dc4114c5eb03f711fc220410183f603fc080856083f71cec1d680fd117d06060c087b70fd21f440fd843509760fac42880d90e4e0dbc1b886390d9d07ee41f819988c2245a0c0c19903de06040e9c7a103771ebc0c6c4610a0d060649f81fb01f708a4505818d03020e9c396883d145e209c40987c90ee203ec0dd837703a508a61d385bb0b72118441e8a2f0f92150428a83b3137e20ec357847f0d1e27c20fdca0b0fc106d61bb828f13d906660f781990f461e840da836f06e21b3c2ee87a4836b12ec21a83eb01b207ec39d876502fa12744b3419981f212ec21a83eb01b216fc0da81990b96179c2a087e70b8e1f3a0dac17d030a259c23f849d045217aa0ccc3a7097610d41f580d90b562aac305829b0a8226fc2f3847f0b86259c0da86cf0c2a0a240cc460b8fce1fe43e7876d0e7516fe07c87010d6e1a2c24e860b0b7d1a2e25d843507d6259c0be8169075a03cc1b780ab12ea1b3a0dac4bb086a0fac4b384db02d206d2305c7010d6e023c0c2868b07660dc451345bf8e021adc047818507660eb414d836f0d261fe20e8c4630a0d06ee3058349052610741d981d106f206342df80bf118e06ea3b8c59f0e021adc34d83b310de04042dd44b58b5a177425a88168edb177454f476b88c6245a260c35d098217ec24989808ed3125452a41038a9a040a117c2cb045d1d8e16389628b8f0dc439d440786e2238c43b821284a31aec440867c836b028c0da424f881a156211cc4951351076623f89e883a71abc34780be81f71c9c20e80fb117d06ee4fc85410bd6179c2e38407049e09440dd8238817f1b440e986d103b202fa393c72708391b36366886e8e770eb4393c87309211c0e0c2808e8133056404c81548def0e6c19082830c3d131e28387d288eb11d4263401f803e0eb2375c2b905761f52372c5bb122e1b7e02287ba8dbb0e6417646d7893e155c47d45358a6a0a0c26246d588021b522dec5170b791b5600c857c8c7317442ee87fa803f007c35745c78b92171c31c4695904e1a52366c0db0ee110ae2ec85db002210ac55f4639916a0a8431c46bf88ee22e234ac8130e5a22d225ac9210c2d105629a81c487d312d41f484148d27177436745458bbe1512343c5df1399168e0ac815500d201942d14209948601a41044685839a1b9a1eec7cd07b21f2202fc34b06861f42016c3e107ba027c02f802f005a271233ac439003919c614d879a8cdf02f443745458a5e0c9a29ec5450a7a1b12336c5df1035199e0c280c3131d1986061856083f70614061834303f5197606a815a8cb31274220464b8a42038627b80e11389190e2eb87928c7b0674504463781a61122317c5c5068a011403687010e1629cc2f484810c0a101429186870182219c358881102d60fca308c0d30039183e069828a8c13033406a86f88b6b129c24a82088afb004400d89a28aef28143fb4121851e0482031c3f700c50bce2d882f2825316c4094451d858615da1afc5ad06bd))))) (q (q (q (ReplayFast.packedGroup 6 0x2ee09380c91086126c00f888d0f9a02ec2eb86370dce0b24274861d088210dc0b681c102ba17cc08541278176175c09381138192210c434854b0936044c19a41278192210c30081d28177058c3e687f7024e007c06488430c42213c05d8aad053a1e620b1c1630192210c0c2813d093e195a0c2c0c910d2210a0b1c0c91086126c2a8854b0669049e425801f0f9a1ecc054c04505c9007e00f82691099007e054801f06021f343ad80c9108601142dd8461107610d44f089e9088a061423f80bd04a21fda054c01f0f9a1d6c0648843008a212c054879905ee1f9415c8269109a0c2c2dd8461107610d40938445017a0a9a09fc5cb032502d606481631085007e21082e70fee04fc4038269109a1f34064884306161d6c022801f109e02d410b81e30b5612ec4f485210206096205ac8070f9a0324421830b109a1d6c00f884f08e202d41618399061e20ec4f0836d07d50c3e3e6818d0eb50b9e134884d0b961f3415d80c910860c2c3ad82e7054d09a63e68045061e16ea09fc0c910861f34134813f0616126c067413f8f9a1d6c0648843027e0b9e05e80c310fe1dea09fc7cd0eb6032442182e705a6141c43384610df620ec187884d024e04fa187c4d50eb50b9e13487cd0e6a0ae415d87e50fee106c3e6875b0192210c02282e684d31f343ad80c9108601143138625109a0c2c42785c504d21dec06182a705720aec3f287f705cf06142dd42a78f9a1d6c169850710ce118437d813f107509a63e6875b019211d4421421785ce16ea0f8c5ad0ba20e3c31186188193032421041c783360a9a064c0c9109a0c3c24984a5156e06562a5823a8193085c06487cd03e21d6c02288cb038e20ea064c30f0bc61324459824f0f9a03240f8875b061e11fc02287350b72065428981cf0426270210bc1e3032b07c43ad87350c9503260f8875b061e1f3439a832b069a213454b835106720d3c064877b0fee1ecc0d181cd042e05440ca8473025a198c3738269081a2adc120826503c210863e6840790960dfe244879884d309a4187434d861e1294210830f06fe0cac3e6840702760d3419b87b30fee10942498ab6884b0c3c2a78241084a119c255c3ff0216164429b8a450ad60c7c04382ce88cf1094120854f07fe253452284e70a6d101e203830e884b188c1c48949113510863e6830f100e0d0c203c4a90ef50dfe3e685d7027a1fdc25583370ef50dc61c182c30641085e0e68735042d0cf61b38708866b0b5c55b4333839e192a188c363133508ce02e82fd0465033e3e6832b0bf6063c2ff813d0fee155c19a87b281931f3419c834f06a21fdc3d9877b0192033c342430f8f9a141c22f84d085cb136c2dc4269839a0d8439a85b5094e12543738ab700ce09a2171c12b0ab909ce17e81ac842f019403380690d021b9c27789d0842702f406982d90a86219c49784f283e307443e641bd8b9e22da0c9c33d1501060626186f682c7127c247813d148e2ada0afc3890bba057a093c5c30b8a049c427815f8c4a1b3a09fc1d90bd1041e10b8106827b17542e98ab6824f172c2e287f70712213a090c5ab0c2d00de23180370302084a054c51909b9025e41488190e6600062e5833306e20b042cf85b90b76057c38085e90bce1014000869f10e219543568311061e0eb42338527099e04f424540018b960ccc2cf85b902be1c042f385e9080a16ec1b882c105ca0b8c07f86ad0d6a1a94188830f02c602a42338273037a149c093886b0d4e22d4203813d027e19dc364800103e224a410a8425012d03fe1b882c10b3e0b8c17285cb0666179c2f4840508420eb4137856f042a024c07f8161099e0a8c0c984810241057e1b882c10b3e1adc35186a908420eb4171830f02be09bc04982150cf20dfa185c84d06560d3c1a88339152e1ecc3bd87f7035612740e6853b0dce0334185453b80ce1972173c4611075055e1ad82e702ad140e2e1858b10ce1bec0fd85e888e3011423887f70a0613ba238c471008a140e2c585890b72144c22084fb881a13ca238c4fb0f32140c238823b156d11c62c584710881140e2e1858b0a7214b42f38ab70e0211c434d867d017a110a27dca8d036d13be2f085df156d05b622089b100d610dc0b6426384c626c226ec1b70f99136e39a85190f32078c32544d588c611844218aad1075007e23a877b0cce1fdc00f837b0fca10cc0c2c2c301f2118441d85b3086a27a43368499091a2b0200fc1850186141c00f846108fe13464f4883a88eb01142dd846113c220ea22dc52109f501360f2804c887b10f4073845a835b0f2c1e181ad0d0111ae27783510c061c1a211c13102b2168c0338814801300243ad43eb8b5612ec19085350c3d0a862ec8a330c2d062629d84810a7e22d4150818887cb1bac16843df8c961484148841103ba0f4219fc7d1067e1d9a1b4c0db0cc10a3e022859d0f91074e24d8449012b050c1f580950fa6126c220858f02ba152c0b6c55107d10576022814f8cf613ca089c49b123210a422089e902d9025624d862110d217ec0ae814f01a2074c1b4854b07d22464214809513d206bc08983df07ca010c1ed8503073a185a0e9c49b0c4221a40d88422829f18840a7846b051d053e556862110d205740a781d30e890576310849b0dae153c1f4414f8492126c31085fb10d205741b4814f084726d4200c54b07d1) (q (ReplayFast.packedGroup 6 0xcd600583fd0db6197c068850e800f002c19986f9074e0fd41fd83fd0c02166419a800686671bb407c85070666231219ac4c902ea0fa2187c6ed008a03e418785ba8667002c1e984450cb2035a187c00b07a623dc462430b89fa12aa180c4fd0a69007e1d7801e8203040400f42f589fa2632106c20d003d08c6118801e81db03b400f42f39402007a027c04f003d081e103801e8123024400f42eb8eaa007a174c669003d0b9e21d801e85ab0b5400f42e58966007a02ac055003d03c6078801e856f0bcc00f41298252007a158c4b1003d04be097801e854f265400f429d923e007a134c5a1003d09664ed801e849b25f400f423593e6007a119c965003d085e4c4801e840b169c00f42039406007a0ffc901003d07f61da801e83f3227c00f41f7932e007a0e9c9b9003d07263f8801e835b07f400f4193856e007a091c123003d05a6479801e8293080c00f413d83f2007a093c205003d04861ec801e8227159400f40e98ac6007a073c4ed003d033e0ff801e819316a400f40b58b5e007a054c51f003d025e2d8801e812b146c00f408589fa1312041c511003d01f6285801e8087143400f40418a12007a01fc505003d00f6275801e806b139400f401589fa0f6a009c3890bba0482005c00b0b3e16e42898043007a0f82005c71f010a025c18380350b5a020c01f83a315521cfc00a8013001616c400f85b3086627fc05a892c807f1c6c38f803f006a16cc39780950e3e00d42d980a8807f1c7c01a85b1003e16cc2cb80150016004c17b82f90e2e24b42de4035806a1c6c38f8043002a002c01f801300fa0be4020407d8e36010c03e870f13921cbc04ac0e90a0d01f60218015001600fc00980f90083141c453892c806b1c7c01a871b0a0e0054009800b0c020724021803f114e03244964035806a010438d80450b76010c00a800b007e004c453872f125a117c0b480950e610106020873103a600d2020c4c9002a004c005871f00821c5c17d871b118a141a020c20f060a1c7c02189c912061cba01ac73d006a1c8c38d80e70e3e010401f807d05d60dbc1c7873f0e5e00f401f80a90226045406780150016004c23580d10db5044e00a800b002606c40d1871908d61b6a074c03d007e117c067c11d03621cc2054c045015101f6022871f002a002c00982f900f900d607380350e5e1674054c0150026002c03ec92d0b7500d638d804501ce1cbc00a800b0026033c020871f007e1c6c39e8097074e0c1c04280830e4a1ca401a80150016004c03e873f074607241ba82f505f6273c38b862f0db501f603e80410e3e00fc38d8045002a002c00980e90e2e0d7c17d8591139e0bac36d836f015103a602289290e7102d617d8716812f1c7c042808300fa1c8404b80b501cf00fc02188a6816b00fc02084570e7e23fc05a80c985f61c5c4a98738816b00fc0208457016a1cfa04bc71f007e0104041807d010a1c8422b873f002a002c00985970b661cbc04b836f07060ba437880c9019f232c38c40c98b2e160c00a800b0026032436d80a9016b005400580130169032600a800b0026052405ac92d086502a601e803f023a05a40be80bd0e360d0c1d686af0d1e0b642dc81cf0abd025e041807d010a1c8438f85b30e5e025c01f804108ae1cfc2308432812f2aa42d8801f0b2e1c3c17d89fd0e2d014617087ce803f03244218097100e0144313801f0362126c0e989190c0204f408940519096014406787cd012e201c00f80c91086011424485b90f32144c17e8233052201744ec81dd07b60fc407386e680a30324421801f012e201c0d887cd0e6a01fc02887e505f20e2c0748a1f02320bac06586e703ee0dfa028c0c91086014424e877b08fe1f34426801f0e6a0ae405487b30912037c3cc87010d360ccc22640518192210c00f8097100e06c409380510f66136c5364051816a1fdc42680c91086025c403801f0362049c42785c500fe1f3439a819309121c043cc869b05fa085c3f2838b0c7a03a402881190dfa032c37340b58192210c04b8807003e06c4093884f0f9a213405a838701c606b43d98541091201243cc870105fa1a6c10b87e50c7a03a402886fd0dcd085e3e684890f32007c39a83330da106b60648843003e025c40381b10f9a0d544b88406824f189425e84de819f025c40387cd0e6a08dc1bf40b58192210c3e6830b0192210c04b88070c4e033c0648843012e201c313832b016902ee17e8359035a0f141588680812f212c05d884d0f9a049c3fb80970fca007c02285b90a321e640528216824f212c0648843024e1f340db85190f32278410bc29d003d049e42580bb074e049c1b680a9803e02a43e6416d8bba185c30c816d12420c8418f82cb0d7d05b600b82c902c71afc19141278ef6049c3d9816d0f9a007c0228735109616e424485130f32058c0ee80e082db05b41d387cd01762a5c426801f0192210c39a847f093213bc10b87e505860c8411a884b0a820a6c06f87010d1a122412683330f31085e23f884b0f9a02ec42683a7152e007c022882910321cd439985410536037c10b89bf0e0216e41bb83090d36144c0628185839e03820b6c73506de05b4427839d030a11fc3e680bb109a212c10bc41d10ee037a0c2c0c91086007c0d7842f0c1905b605d884d074a212a0b1c01f0c6e223437341278f9a007c02282e51095) (ReplayFast.packedGroup 6 0x13cc2dc85130a9605d400f40fd84ea092a07ac04b1089015e17e836f0ac203641c881ef0336015c08e40b986b209ca059c54b11f502b614b821a80df0f04191812b046d012e02286828027049c0e9893905d9001600287f91012004c02580bb05ae25da025c3ff12ee012a030c435016a1652025c85110a6012c3ae803f0dc20dbc2a282af0a5e14b41b887e70b4a0ffc29c87cf0572018400e810b039a03443da834f00921bd438088710d36124444380d909421e6a030c017015a02cc25085b90a2615340f480e08097214401f86e106de1514297852d06e21f9c1ff8539009604b43be87cf01860d4416e886e8097214401f8539003a042c0e687b50f9e16941a780490dea1c04438869b092221bc07e85ba807f0b24165801c802714e4404803f002614b41b887e700960c9c3e7806f10a20184377406f802614b401f804b064e20242c98853028e075c088404b901200fc00983ff07f20034025854f017204e4043807f02ce01bc0b2817101ea034c3ae8157022321144d0849b031d03d639580f50be20f1c1598225044e00ca07ac3190e5617c41e240b98952035407a404b8a7214b41b887e710a21f3c03088530b8a003405c80f508fe127442285e50dea21c402585930299012e3e786e1055e0dbc0eb84910eba036402540f58e56069c15740b987fe1bbc0b2406190a603543be835105ba19ba009c03f1012214c07a80610f9e02e4018804500260dc42c4811080270354009877c81730c7c05c85930e561ffc23989a881730c842c580b880c31f3c0e5838300261df406a8061034e1da420689a880271f9c009885281eb02ec0c789a101ea0edc0e583b90472075c145875c8473034c0afc75d02af07443e740f58bae02ec0ab8320807f214c404803f0a5e02ec2eb800f001a03d41fb8557048e021c140833b02720c8c0abc593088103d629780bb135210dc0c789a1088e034c53540bb894a124c4d4403f8a5e202405d803f1522103411c40bb8a5e0b0c1c180f50892034c3ae87cf008a16ec230816e807f1df43f3852f10a61f3c009c8510a720ae41a880490e021a6c16980c30eba004c4d4843703e9004e2068636800b20243fc85dd0712004c00286230c4a2144422803f02be0c8c2c982c905961f3c00e81570a5e03543ff89a90ab209743b4400b801602ea139c00b04e5084e005821281c3002c070401f8016007a157c00b055d0dd6005842286bf002c1ef4355801615f21a6c00b0c95066e005819a85d3002c17442b780160ada094c00b025108de0058236862f002c4ae41978016065a18ac00b13b907f600581fc826b002c09a42f580160f52173c00b07f5095e00588d2847f002c1e9421d80160e2a100c00b073907be005890e83db002c10041cb80161a020e3c00b0a85022600580888303002c431415f8a5e21141c4831d02be226452b812b135210340c0801d0382072c3e7818583de13da0c0c00b0712295c2ee80d5034e02242238585086a06020afc52f030a057c005801d026a0064206896a830b14bc11f81c10396093c27b85130d3a05be4f4883c82bf1df4428816f01a6057a0b7c31d0a5e0e2405c843713521034224415f82de1f3a05cc7ff13522504223403f8c4621443128845071217743e1831f0f9e161c2c982c90596007405c861f0a5200fc0abc77d141e051e0fa875c807f04c401f40b98f860b2c2c98389063e053435f400590120e242ee8949000a1f0c18f85870b260b241658619003a1afc23b803f81aa1ffc4d4400590120e242ee80050c36186418080c8800b002c4048389000a02e44a4847702e626a4206896b08921afc0a380d1078a00fc1e340b980160e244a485dd02660c8c30b815f05921f3c141818f1242214405c825704ba21141e3815703361df40b7ca0f0eb9057e2068959135103d62068941135102e612b823d06bd00fe11b83028027002c40487f906b221443e7804506ae1df41aa87b506560e2400287e70a72004c0af8845090a283c2f5875d0e0216e434d8513030a1b42009c8090ff21f3c1c4801306b201141aa85dd107a063401f88cb0eba185c42285290362093c2ac840b09c5004e40487f907120d643e785ab107a06343ae8045119621140d8803f0b0a161c1aa89cb0882093c0098a52807f189401f401390121fe43e78045071200142ee85290026187c30d85ab0c4a20f401fc8cb1089004e3fc8315062e20241ab83890bba05cc35f822f017202cc009881b10121f3c2d5883d098606343ae81b10231004e40487f90f9e1f9c15c83550f6a0cac1c483bd0776004c173883d031a1d7417e879b03aa221c28b81ed0d2e190410e8116800b2024161800501ea0ffc01f8a5281eb0d5c3be835910a21f3c1aa85ad0bba15641fb803f102e07145268457077a0be430c84b50eba283c0bb8017108a057c07a403f86ae16b416185dd062e00fc35f816f0c320ef421f403f8b5a0b0c2ee80b90166115c21f83bd0c2e275417a803f0b2900162ee8809096e0d34124800510a207c423b89ac800b20243ed834d04ae1774002835f108a071c3e7435f8016220c44a41c7801620241a685dd12c200140e3875d05861b84507877d0fde22640cb89a9003a103429d434d838e1d742ee84b70fb60b0c37081c508ae1f3c436804502be283442241c780160b0c17c83850dc21f6c0e2827f038d))) (q (ReplayFast.packedGroup 6 0xd1407f85e90ff2170c223836f0402124446783ab075a022c10a826f02c20a8a02cc8530a26050c1da83df0c2a26a4074853113fe1e3c3cd405392061ed42cf82db0b7616e4230875d0212214c02980dd0332016442840dd8a261e6c28b842301c200d41f084f303be079c08e405985b60e9c3da844b1206167c2dc85bb08c21d7408488530e6e219c37d86b10d2221c440e80ff0ff203dc1a280590bba014c28982b9041e06f406e829d06de099c13b81ad044608b207bc05301ee045c0d281af033a080408081bd0359040617f84230d9604e2029c51300a601743cd85170846071c07084f30202077c08ec0b107a101661b985dd0a260e9c14683ab07660dbc0be825501ee113c08b805900ba0ad43cd827904fa145c0e380c900f9045e08e811705fe099c0de829c889f034c029811686e7164c0fa803e84ef078401f88f4835b06bc0ce8089054a044c11e81ac84cf032c30841bd8a260b7206ec8670d621a444388491119e03741d583ad04de024c15141998bc626941c588f88213240c34888a510e21ed42cf837b124610cc227891b037a21443fc838b12de190a03dc37b03321d7415c81090f3601ec047825d01a2099a12ec3410572097203dc37b057204243cd8737068206dc0cc875d00f602f4133825d84ba0b42133c2b902121e6c1a081990eba1a4443388710d6212441d680d902fa0dca03dc34105720dec2cf85070ac20b4c06e844f0d22219c43888a50d62233c303802104ce1734280827700f511ee21c824c88f314844e2406d8e961d04036860888eb0aa40cd441b8032006c20d447385ee033c15b4471806a01f2237c045118111ae1c184b714fe292a233c52109ed0c5e2d9821d12760c5a118c38b0bed04a609480e50461115605a812108dd11361a586728367166448d419f833e06cc04444478b560eec30c443f86a21214012443d880a148c1f940998bc204c404c443b81d60fd2217c3a313e910b6344892910a510a62148433098d10a623080f9041e27fc2108953024a144c212c02d024220f2211c43707b61102210c85309121f4a20fc5d91035107628985150409106e09c810b010e28a219dc0b5086a106a059c2a7157a0e2c05986d4803f18d419d4001803e000207fc01f01fd07ce00f81f28313007c0c44331803e0cc220cc01f0a790a8e00f82a2882f007c2bc4309803e0c221f9c01f07e50fbe00f848a87db007c36243e7803e18ea19dc01f0c990a9e15381430b1220ac2794319801a005c0f442a78baa261c2f7831909e217442f685810baa174c2a880190022006c1e882a7009626aa18cc1430b120ab641584f6840f021c4bd40f5894a111a003c8010032006c0088006811b04ec06b407980362a6203bc47908f6165203ac3d5036603d200fc01f008a1f1200fc01f10620c6420b84190f8a0ab401a809509e614e403a88350b8a28fc38388750bca075c23f84850ea627d43b940758f8a0ab40918095006a0c641f783ed07ce01e403b80750b76117c23186950ea60c9411980f1040e023208cc1b102310c6641687c5003e20c41f783ed07ce01e403b8075055a06dc28985190f220a0401a812309e6104423f83b707b60e8c0e781e303ba0cec38887ab0d5614b406f843905aa1c0418c87dc8837048422a401f803e1f12203c38b0bf5007e00f882c862b06c41f4401f803e0c52198c34b06610ff61a48a7487c716941f141bd8b4a06f21fdc4c909590fe6264862887eb132420f43f18992130a07ac4e101e90fae26f80f487d3138c07a41af835e03d20d9c1b301e906760ce80f4833f067c07a43df891e03d21edc48d01e906c60d880f487b310b407a43d5885e03d21e9c4bd01e90ef625c80f4877712ec07a43b989b203d21dbc49901e90ed624f80f4875f10a407a43a3893a03d20d2c1a501e90e7625180f48717126c07a43878c4203d21c2c62501e906ae0d580f486ff189c07a41cb8a9613ca00fc2ad006a011400f80f5141a1d4c1bf835f094a124c0e5801886ff0ab4140401f855a02a424d801e8677006c00c80110d550c9605a81210085011e226834f008d0c562448790855b0114341882c842f071c27940418082085c2948204850b03542c58285094e111a0bac4e702b903d607a8844801f005c00780d6820708ac18a810281eb1f2c07a8174854b0ab4152808881eb211407a81e30f9606dc28a812282ab02d409089d6813302640f68154858f0b1c53d426b8482153413540f581ea1f2a15bc097149909a60548268852f27a421a847f034f084c22241478152017415b40f5828e03d43f18297064a03940d3805d04610c9614b814701ea1f8c09481a6852f0b8442241478f62141c0d3887d028e0d3c19288450a820a5a192c435108a051c1a78445017a0b640e7832385c2048a18cc69b0da10b7602e834d052207740f2801504ae10d4157c0cb08890a5e0a3828b90ce1bec2f5804b08fe0a06054801e81eb1ec40d380f5028e0d3c02288450a8209cc36888670df617ac2dc847f0a26007a139c1cf024509760e7834c84730d3c02285c5123618144fc89430092119420286bc844f00d42ca4225867221920a3c1470f95086e090843c83a715440fb41cb8a9602a410241a7908a05d6022870482cb039c04b82c50b29051e02281470649055e2d68a3c829b175c3844147908e03d402280a9006a) (q (ReplayFast.packedGroup 6 0x27ec3d0416f8f6a0ffc1fb816b001a1e8c2cf855902dd05ee1bb817a82d705ac00687a30f6a167c0b7c41d0b7105ae063811082c714543da414783ba051a0abc4e9059216520a9c0350ab213e20a7c1b70f41052e28b8782826b0a9c113412f8a321e0a08bc37105860efc0cb827f08d500363d08117026a1ee4006895f0f0500360068045025e01de06780a900ed04d609a87b4822b10d408a4135822e1ee4022800d12a61a0c3c18097019e0bdc04882ec822f00341c787b501ea04d42c68116826b003400a8745071e141c094c46108c61ebc1c28446822f003417b804b041903d63c184890f6903be311835914c9027611b80c0801b1ed400684890f4101ee28387a0801b02743a281290586003423184610f5e10d42d98116801b10cc04e874502520b0c3c187b90b5a0e642ee814b01ea07941998439083e00340e282470506115c043856702ae03bc512807b077103d63c181290f721ed42ee87a1008a053c34182d4801b00341908329045e04d409687ad01ea0db20a7c7830b1e119a0a5c4e9005d02763c18129013a1e84022812e828f079435c409d85f6025c05480cf058e1474126809c825f1a0c3da41298f0604a407e8744825304a4097838b02871e84283846113d21eba097c1d10f4104a63d087b70f4a06ec21a89e9088a11fc05e8250823b13a42334117884627a433683b70f5904560908169112605dc1fa41118a960e52063c49305ad03061c2819f079102961b1826c813f052c0bb81f080ef0bdc1c6821d046e247202ec07708f9005602e8521028e029400a809f084e066c17d81531412095c11b890c813f039406582fb10f2066c08a407b88da0fc2011c35902210006010800110a20e2c011816e806f0e2c224402380022144010838b0046011428384610eba18dc2dc8513042d008e000885112ee108c010c00110a201142dc85bb1206144c231883d0eba10d44f481f50176071c0e54001804200041a2804503a2008a010c1cf00421e6c000834d004f07443ae402180020d14022803703aa008443386b107fa008e2dc89030eba144c14b883c804300dc0ea8345008a0b442bd80210e0216e44ff85e70a2614e4102402183aa0d1416882bf057a0b64010820f017e000440e87370d6e1a3433f809f07fa06441d88451018e060c01380230496087c10c82750a2e07ca01bc7b5008a01ec01b877d092a129c4d484e70a9a053a01bc001006e03043ae407b800227a4030c9031079000600089ff00f61df4022879b0b7200761d18513145a110400e858f005f0774233400180f61df41d1802f0eba00d400087f91522195c01f8061009f063441e401d8cea1102000c3a7005e045c182807b0efa0e8c40e873700021f9c08e804f15220072027c9e9009d0476066888a822f00bc3ae80450b76118441e80b5024213fc12c8221024501ee03d879b027600bc3ae8345008a045c43386fb0b76118441e8423086a27a4222847f076e17ac50b85390475045e017875d00f61e6c061813b068a0b640e7842308ce11e42c784e7142e03761db844080f727fc107802f0eba01142dc85bb0a2611842124021926a0082017c42f068a011403d87e7005e037412480fd0f3616e44ff8513024600d410283190a72089453985eb0ff2214c23f8399099a18dc22482b1047d03f602e80a50522005409440dd80f61f9c3da80dd01fa06da06ec79b018327fc09180950202077c0f38108805f01ec3f3877d008a16e428980c10f6a03f43cd80dd13fe048c080802f03be042621c823e81fb144c0de805d05f607fc50881e103b60072060c0450b721c041a2809f037a0174094409f8d1a1a6c35b881d0e6e1e6c05f816b0afe075433280c1028203f4184407b868a008403d87010d36097449a879a80f70d1404f807b0776214c07bc1d9128501ee04f83a70bc60084124836d068a207439b883d01ee01ec00088530ff203241b985dd006a04242ca839b0872058a04fc021068a0e9c2f1824906da207439b809f107a01ec42980f7000203243fc83730bba1bdc084c0950846048c01a84f30b2a14e421c85eb021611fc31b818081ef27fc00a82910f35027e1a28435013e16ac42981fb1285027e21a83a70bc609241b6893d08b203ac220842303ea11fc1db82cf1352007435d8a5f0ff101c60ee81e50039008601087b5057201c404f82d3119203da038c0210f6a0ae4168807101ef0d0c1a287f90efa03dc428409f817a073c12d81b680670d6c03380330ed209ac008855508261b0432d809f068d03de0e685d706ba178c19e84a912ee0dd406880cd00da03541874053807a03dc51840218f6a167c029883d0b7616e4289802108c61d7421a810181c2077c02cc267088900862cf85b900a620f434888a510e21ed402c837b124625e406c81090c0a00842e284af10a22a2c080410983d6144c2ad8501016a11c2080c513107a04043cd81e30f1e293c4c1405980b2014c0b740ff81fe0c92080c83d0a2e1dbc07fc12f011707ac06c846e80b3014c41e88530b3e16ec2dc88670df61ac434888710f6a207439b82db08fe01644d28851068a03fc2f585e90ff214e429285c901161e6c28b82eb07e6080c22a8403003503de22a8121081226a2045c1e308b5016623f8053107a214c1dd85ab0b3e16ec2dc88670df61ac434888710f6a207439b805910a2) (ReplayFast.packedGroup 6 0x1304077400f80d620240eb8023000700743be811f074e000c00787cf004e1f9c00a82f70eba283c0eb885110a626741c785ad073e027c042820c804f1f3c0078057000600743be802708c6061c50780c303ae1b344288853107a174421a85ab0b2a139c05d89e8804f009c3ae81bd0215009e3e78003004e1f3c00180f101ea20f202bc1490ff1003e02b800f015e1bba02bc5910386119a007c2cd0006047c00a815e8007000c3e781b70a2611144e2843900e1000e05e87f90006164c3e7844108fe0e2c12888508007000c3f38057001e1f3c0db85130882163c2088108801f047c00a801d001d015e08f80030fce027442987f9029200543ae801d0efa11fc1c5885112861c0434d819080071f3c08f801d0efa000c05e80c30eba0bf40d8895080071fe400e877d066e0b0408f82d30d2221c403a875d05fa06c402b8853021e000a02bc0a500ae040a052c385014a06c4155823706d60f4c1c583ea80eb03644298507023e0e14230883d086a01d406e842a81b31fe4160801d0efa0cdc1698691114a21c41c08a6300060da406c883d086a05a40db850107c502761c2809c832322243e7409d85ee0e3c1cf809d0a65052600e877d066e1f3a010c0f1107900763e780210eba074400e81b68043008417e811f8f9e0004404402181a20082087c0d9126d008601081a512a1042e0db87ce804325440d1880900421f3a075c11f0019038615381a8802f12a424984a50716175c1ac80e1002e0b24085801a81c310d422280d30196099c1e886ed01c2224c21d88a681c3012c05a40b9847a0032005c00b0171022e31180a48107020c231874901161e1c29082dc811727fc041c45f0fc210d42318749024202d40b4821b01d607d4379808b0322043c12981490106044c07084488323025422f87e102420f820c6c2650019062e028874680b3060c02c41858b1e07d40e3405989f220dc0ef810900b1060e2a6855513510606131800c82fb27a441f40b3870e02ca099c3b7106500263ae8009086204ca004c75d00121d340b9c2f705c201da037c35900dd002614a89470b7200243b085d10eba1454067812308f60b52042c5d10c32185c04283ff054210d41f8416d80121d32048c16d0e8d01de03b809082df0f641f4416d871601143ae85b90d060a042184133852a16e2085c24502150026004875c823b10e4084824d02390026417800881df0d6444d85d70712188c077816d1292063c2c381330926106a0b5c7d303a21d8202ac5c10a2610cc3e985bb0b3616742cf828f0f760cec1ee84bf039201540fc87c70dda10244f383e082c700d4279897708d2108a0a7c0af0599052e234837e828f0ae421f40478a82011a0a1c1df001904a622284490b2610e421b840d06a9039e00d801100320f42045c0e705e9010e0458042823f0a9c461411783c60032081c2fd020503061c280c1022e1862048c0910419040e0d883850791017e4f68299069227e420b83e70902106424383ec80a3118c23087c900a20e2c4f4405188c21f24231805f0f7e01443e9838500ea17642ed87c7076e195a028c7d108c21f2421a84630c0216642e281030846110423f83b712861f1c37a84e7114a10a43c2805104d1040e23087c908c6040c3de811f067d040e19586010fa211843e4843508c6108c220844507460edc3b387c706a6177c0068103072e0904115830b0129017e23184610f92017c3b3811f874627a202fc4610f9227a402f811f0fa61f4423087c9086a118c23f83db076e250c3e387010d6e11344bf837b0f7a1eec16185df0b66206a08fc4610f92118c2d583bb112601441ee4041806a010204ec3d30139045e1e9823682231214088411587360c82088c18b137d029617e80a503360e4415483c2814b0f141e58393046d01be17b801505860e0c2eb8371096e292c0378195038901be18882ab03c6029420788c305ee0b0c1c184b700de047c4a083c102ce006409c406b80021f3a01bc2a7073a2aba014c1110052163c21a8a5109f2200c28980ab0c5a117c01b4029888200a403580ab088904462fa854b0aa20b5c40040f5808a232a079c4690ead01be17b811707060b0c037400d830205ac3db800d029e058c3d083510eca1ed41d1851905021e0a005c475001501d61dd844700ea07ba006c00d0f41038622a811480f711dc0b983f0801b050c3dc800d0f46167c03d87b70b721ed42e8851302c6146410280c9024600d43c18111028e10dc4ef84d680f701ec0a187b9001a1e8c15c80f30f4e167c07081cf05a2219c28186fb0b72144c07a847f0d7617ac3d285390712270409482130e8903d62208439028e03d2070c0e108fe11042c7818481c301ec0a187b9001a1e8c07987a7029602f412881b710de1e9428985030712038409487448297048c23c814a8287050c0b587b6822b02d408a4143824a00343d182b90a26058c097c035024613cc0e785390cd503ce0978745030203cc3b283a3028503ce0978745001a1e8c2cf816f13d203ca097c181085e1d940b78441111a163c0a7835f025e1ed20b7c18102de00343d1859f076e1eb40be823b08ba1ed20bec47f02d61edc1a5800d0f46167c29c85eb0f6a1c0434d868302fa048a0c0c16f02d601ec231845f0e8a1ebc21a89e903ea11140e3814f01a2144c27d83fa8297052c0a7417d839e)))) (q (q (ReplayFast.packedGroup 6 0x23c3a5806d01b900ae00b8343011e0cb41a0832b0056016c0198343011e00ac0d0834100ca005c196805b0236175c1d3803b002e0d041968343011e00ac02d85d7068a197c068805680b70cac02d895b01a201c2015c0170686023c196834106560e9c015805b12b6017c0df80d107f2065c04f803f0905017e00b832d0686023c015832b0682016c4ad83450c7203c202dc5d300d21c22025c387005d00ae00b8343011e0d04195802b006701a40a6402b8686023c0c480170bae0d0419583a7006604c40958089005600ee0178081000d00ce1a1808f0312005c2eb834101160d14195832703da02e404480e30cbe03d419a40178686023c1a083a70a8e022c1a2832b0076017c389805b050a012c542806f002e021c03f812b00e60c7c0a882010209005e1a083a70a8e0d141a1804b150a01bc047832b011600ec02f871300b6005c019404b86820d0c04783a70a8e022c1a2832b0076017c389805b01ea056404c809b0146024c045803b00be1c4c142805b0ed201bc18e831b1066018c02540938686023c1a083a70a8e022c1a2832b0076017c38980f50132028402d809303190266045803b00be1c4c02d815901ea059c1d38089018200ca049c3450686023c1a083a70a8e022c01d832b00be003c389405f8596026201dc0d5019a1c4a01cc039007611bc38e405780ae0624015807101120804171402b8172045200fc5c50b320dec2dd801f0e021c2c53985e90c0a06cc20281810a46119401584cb00be0fba015c5c50b320dec30282b9119e05ec2808238803f0dec35b869b0d460c341d6886f13f612444678093014e00ac0b0826f0372007a052c601070e02920ccc3bb005d065e21b83db0885056e0ad808e82cb15041a78a5a82c725dc4284149892a023a080c5190a2e144c0a480350b76232c231883d0eba13cc21a89e90202010407741498a2e083c28c80350a260a9c0e981cb024613cc54d89a90042058c21b84d70fce0594018805281a7034c17c860f0dde07f205ac44113d2006c2c7843902921ba2020c095016a04840e48040832b062c02a41918a320a043ce41898b260a7a041c083086505fe3f3810b89121e1a00bc10b002e063206bc2710f1500ce00780328183005c06b40998182026200dc4230035017e1a5869f10e221d435681b5075a11340bf805e81b3151c06c8a8e82e711fc24282ef089105ae35886fb052614fc0c48379066103661d1808b08822a44084404b81aa0362005c00b011d00be0258853005e1f4c16d8045085a16e4170879f0a2600d408b84f68097214c01787d30572012c42a8a95091215043cf816b05a221bc0e780bd08f105ae429828b0fa5012e02588530fa601141c585b905c21464140879e809705ac02584210f3d012e025803501c1012e107804a81c322bc1af402f83221d84070802e80ef0bdc03b411d8152033c01a809705aa104408e404b8032012c3e9402f8842064400c879f0fd600bc0ca81731019065604787610fa60c8c0e78117053615b2017c4210f3e14841d18a2d0882163c0178108832310843cf80fd0fd5061e1d1808e81d70aec2e58046806f015c07583f9006d060e0d5808e830301242e286050366119421e4169886a05a2097c3af07d1038623184c68037050c0c0401980061e6a008c01b0032004419986f881330264097400d81c2003202cc0590019057e0c1800c82a70e5c006414b8492054a01bc0370019052641b800c82030404006412f84120032019c0330019043e124820682170a940064079849201e2081c249063103de172800c81eb14ec00640f1955e0032077c249049d03761ba800c816302c400640d984f6003206bc2f1001903062da800c81771a1c00640af84921052040c081001902961d0800c813f184c006409d84922a4a045c1cd0019018e031800c810b09240e2407584922482038c91500190196032800c80df0904006406b84be0032034c54f0019019e2a6800c80b7019c006405786ce0032029c24903d1013e12482b2809b01a400640438aaa003201fc5570019008e124836a8043154c006401d84c2003200bc1e10019003e0f3800c80170d84006400584920db2001c0050eba000c011806b101211cc3f3800b10a200743be87cf01860d4428381b710de11842898691107a21c409080b5086a05a4029804280170014007875c800b1f3c01180030002202417e800510a2002c2ee8389002e141c011845f0041005e0648385046a0302002c0010009002e4298001101200543f382b9036e144c00e877d06a2008c09740059012000c03787e70016052c41e83590116175c1838005002e17f2011c7cf00461d740de81b680471f3c00180230b2200fc0db85130821008e0078851003a1df43e783510186283c011836f009e214c02b84330f9e000440482f701f20074230883d0a4216cc18b84350ec6013406b844480af1f9c0db886f0a26219c37d8026809f000440480030bba0e14223804e80470004404800f10a200743be8351141e000c01188530bba02741c283890fce111c1b4883c8047166c2dc80011012003c428801d0efa0d44061859b0a26008c17b80270e021a6c16c85bb039e118402d83171079009e4a1804908fe14e45288440804700743be835101861f9c437836910ce20f437d80f6801f003c03588530006175c00e8809133a) (q (ReplayFast.packedGroup 6 0xb602687d90b3e0f3c1e685c5005a048c0e787c10572194c368407b809a1f643b5874e809b178c028800b009a009c091804f020a1d243eb817f069e073c03d82d907ca030c04f404f839e1b44027807b01ae00044708431023d01ee43386fb006a02a420881dd02121104001847f01be061a027c1cf0da20d3c0418303008a0d3c0e786d101061a64323869110e201b401a8095016a03b41eb804f00f6122407d85ba80f7011400c875d107a030c23080db00f6041c316404f8132061c0c1844107d2162c1ea804e8107219c37d8035041e02a420881dd003203740848228809b048c013800b008f02542118024807302dc064402780a2011400f85ba804b003c0a1811700da00d407683d1016213ca00fc85f086a05540a2400b80a2002c00f81b700ae047a00fc0cd00a2002c00f8041004a009c09181cf007202f40b2811e8073073c3eb85c50176047c2a08033053605940a082de804f00940918027023d009615c804d0246073c3688047004a1a44433847f10e21bec31b888d00720124089853901ae064c378404d857200d402682ac803f020c066805100160ae423480b3013a048c0e781470da2011c012869108fe21c40708039024a007c40140b380a20ae409181cf022e050c00782890212005c072400b801602ca06cc057024902ce028804501e9023e054803509ed002e066805100161f9c244802b0f0d009e08b810a8017033402882b90016048c0e78027009b073c0a1800f0212038c1a880e48017014415c80cd08d2048c0e7814700160d3c0238025107a11fc070400b839e051c04782ef08d20ae40a1800f0016013408480d901ca0ce407f877f0fe602cc37440d985de0362072c1fb00490336028804501ea00b40288123039e0332023c5c5008d033601387e70e92059421980bd08c205143f04027869e1b4443386fb11c2144c01340c18bc2055a016c1f7012a03fc07b804300ce00b4073842310be10ca008c011008613e2028c051019a065407e8785023e146406040cd8fa2014403b80cd01ca043c3e7811100460342088c0770f0a146417985f8821f0bcc14782f9012e171408781b10196034c3768127056e1ef43e7813f0dea229404a8012821f0bcc3e4828f00ee1e1422f85b70a321f3a072c0770f0a0bcc3e785190f920a3c0bc80e4819b01dc3c2818b133d021604c80690109014602887470f7600ac066878481ff00d40fb809500f90176034800707b610dc02e405180a21b9204fc07f013d0396211815303ed032e06580e5023102961ac818e80fb08cc07f8325050e029201ec06d007a024c03e41058e9200043dd40b3859602ca031c063001103064ff85b905e60a3a045c4890f150206040808a813f026404f81110209027e04c805f0182028c2c3809e820b060c06083c681ab12243ae40cd8dc61f3a050c0a1020a0faa050c00710660edc097406580da019404980a0815f0f5418a4023813206c417c807307920f140318023021e017c161890b015e021407280cc809f01b4043804e815f018c02f80d500e202bc19440d580be0352089c017003e06da07fc52b0a5208ca05ac19901fd02160038084813f017c04f832101460c04036404d816a01340ad40af815e0bb2088c09b046d04161ed813280ab0004028805481f30b2c16486ec809f02841e48081009d03d642880570b7103a63ce80e9005600d43ce8521064a20fc2ce8057138e1d7a074c0350f3a14840f5813d019e1fa407a883f00561d7c20881090fa2111405e810480af144c28a8519006a1e7407c875f01d207ac06787e90fa2015c082883f01eb0484091822109fd015e3e880f90ebe03d4061818700ad041606d846f0d3e1a3c46f81cf09ed03e628c802b0f3903a628a80350a260c9441f875f08c203a207ac515006a144c07a8325041503d628c879d0056145428c879d0ebe033c3b587e881e30bcc3ca40e98a0e1f4206ac06301a9022e03680a0810f022c0438088810b018c03980a280eb021403a807c81c70bbc0c3844281c30bbc31940dd8a72150408b84f481b305241d440d580e20282068c2ef0177061c224407b90e2134c229402f80f600ba053c43502d20cec0aa817709ae029a059c0b30175001609d8004804704ec01140cd827604e2064c13b026d023e0d1808e81830d5c04740b986ca023a026c04d011d02d6253808e816704b404740a78c020fd2052c6010ad100be30f802e8147186401740a18c2e00ba04fc61b005d026e1e9802e81330e14017409381d200ba045c393005d021e1c8802e8103044c017407f871200ba039c38f005d01c61cc802e80df188c017406d819200ba034c5db005d01962ec802e80c716b4017405f8bba00ba009c2c50025016e1a5811080af14540c84041813a036201fc5e1042100ee27381ca806f005c4fd402b830a0382000c0010a0d001e1de802e800303e400b83a708c61184000802b0536001c01b8541091200ec23f83a30e0626fa01dc9e90f2a0b84140400788460e2c22088ab0b1e164c0ae80b30a961544003802e806f118c00080f908c2108c022817d107e0e8c1db8145142e1a0c020403384860a6c454402b884600ac05a83b702ea0042015c04300ce004200bc02b074e005c1a1808f068200da015c01706820cac1a1808f00560cb41a286390e1201a401f8011092e00cc0e880a48067) (ReplayFast.packedGroup 5 0x4e3f4859f01e90046004801100a20d3c00081f7024605cc29c81cf0bd622041f240118012001c03f8051069e000c02f806d000200d40fb8095024605cc0e780ed0426048422281290b260042004c00700060022006c437007e03040fa82e6801301b40008035012a048c01280ed0286003c21b82af07a1001e0038009001a004c028809d0006035c0008015023e12241218033074a1c543c6870106fa1a6c09180d1039e0314184401580a2000c000811f091210cc22f80f0801b0024006801381b2047a006c009001a047c000802b03ee108c021806712a62662006c0090017047c02880010056025409181730116073c0a1800f002e04240d340098002001c00a80090f3a254c4284009800e0144005834f0b8a166400082f9002a025c01a80090362034c0fb85390092049437a8513114a004c02984f68013166400082f30011002e003800105e6014417c8015006a002c06581b101a6006c211805909121b0a005c5990013005409288cb02021e52003c00b00061e344a9881c800700ac000c0070012000c031801f00020034153811d01ad003600181f70aa20024001806f000e01cc032800d054e0474091810300f2279426b80b90062023200fc0070012000c031801f012e00b200fc0070012000c01380628023017c049802f14a5000e0288045000600444a3875f0012001c08e805f0eba023c01c874a8023000c02880450022251a001c0510012001c000801f0052202c06b811d00be023c00187ed0073073c0754029803e00a4003807700120214039809900ca00e40fb404780f2052a01cc123020601e40778449081600c4046818307d100a60e88050803f0144000801f01ae00460048007006a033c054811d022e00f40348010803f01440228009000e01cc03b81d1010a026403281f70086057c49489988013001c00f80970012075c026402788c6267c153811d0f09007e0288007003e05b403b80d50e85007e02880070002007c06b8123023a02ac3a8401f806a01dc0fb8433024a1184289807d107a254c3ca4007808e01b401a8027054e007c1c580910096101c11885510a96013c0008029014a02e4509800700ba028c31881710071013e036802d806a0a9c0258231080e261c003805d014618c402a831302e202dc3df80c90171007e00f850700da048c0fb8987086e135c09a8031038603e40a7400d80de0032013c047004e00b43af806d006a07dc04a81230846058c074820f01da048441f84611255011e0668047009b0e2c0fb842303a61002023c0cd014e075c0798748805300a43eb402d809a1f6403d802d008e048c02787c0808f00b403d80470245))) (q (ReplayFast.packedGroup 3 0x18424488cb0f29003600082f903ee048c0a1800f00d6007408483c1088a043417440098022014400480410006004a004c007002200340288009000600040d88099002a21443ce80570ff618fc34b80a10c8202b40f58095007900561a781f7024614e40e783e510ce1bec51c80010362026422080af07d6162c043809b01020222006c051002200240038003001a0104009c0d7023e004c00084890f1a1c543c3812301a2073c0b58867006d00360018035000201b4006805f013206c403f80650146020404d804701120edc0b740118012004400980510002047c24485410006022c05f890300b60cbc3ca40118022) (q (ReplayFast.packedGroup 2 0x16e400080350a2607dc09180d1000a0c8437081c100e9003e022811f002612243c4827301d5002e00680030016014408f8045125207dc091801b084602c400786c28017000c028800d008a047c005801392521e72005c00b001b00240018007000201cc00880d100460032008c00900a2011400082f30006) (ReplayFast.packedGroup 1 0x44ff801905c2000600180050002025409181d30076031c03c4005800200840fb4001800e0024006800b00a20044001804500da003c161807100be))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2380983 : (runProg 6 (evenMask 217) (s2380983,get4 s2380983 0) p2380983).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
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
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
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
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h58 h60 h64 h90 h100 h106 h108 h114 h120 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u98 := (R u114 (R u106 (R u100 Z1752 100) 106) 114)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u114 (R u106 Z2980 106) 114) 121)
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2380983 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4069,(R u1 Z3 1),(R u1 Z3 1)⟩,Z954,(R u101 (R Z1904 u69 69) 101),Z3211⟩,⟨(R u71 Z321 71),(R u71 Z1169 71),Z2339,Z3519⟩,⟨Z559,(R (R Z1443 u90 90) u124 124),Z2601,Z3879⟩,⟨Z764,Z1566,(R u121 Z2935 121),Z3979⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4099,(R u1 Z36 1),(R u1 Z36 1)⟩,Z999,(R u101 (R u71 Z2000 71) 101),Z3293⟩,⟨(R u71 Z368 71),Z1202,Z2370,Z3575⟩,⟨Z599,Z1495,(R u114 (R u100 Z2689 100) 114),Z3908⟩,⟨Z795,Z1598,(R u57 Z3010 57),(R Z3999 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4146,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1058,(R (R (R u106 (R Z2164 u98 98) 106) u108 108) u122 122),Z3335⟩,⟨Z446,(R u57 Z1248 57),Z2427,Z3666⟩,⟨Z663,Z1511,Z2768,Z3939⟩,⟨(R u65 Z843 65),Z1653,(R (R (R u60 (R (R Z3078 u28 28) u58 58) 60) u64 64) u188 188),(R Z4020 u90 90)⟩⟩,⟨⟨Z284,Z1120,(R u60 Z2233 60),Z3437⟩,⟨Z515,Z1361,(R Z2486 u108 108),Z3820⟩,⟨(R u7 Z710 7),Z1540,Z2829,Z3959⟩,⟨Z902,(R (R u100 (R Z1868 u98 98) 100) u108 108),(R u121 Z3150 121),Z4042⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4075 u120 120),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z964,(R u101 Z1933 101),(R Z3235 u64 64)⟩,⟨(R u71 (R Z333 u69 69) 71),(R u71 Z1175 71),(R Z2350 u42 42),Z3530⟩,⟨(R Z571 u28 28),Z1455,Z2641,Z3883⟩,⟨Z772,Z1583,(R u121 Z2939 121),Z3983⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4122,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1017,(R u100 Z2048 100),(R (R Z3315 u120 120) u124 124)⟩,⟨(R u1 Z398 1),Z1213,(R u106 Z2374 106),Z3596⟩,⟨(R Z625 u5 5),Z1499,(R u101 Z2729 101),Z3919⟩,⟨Z799,(R Z1627 u28 28),(R u121 Z3036 121),Z4004⟩⟩,⟨⟨⟨Z153,Z4152,Z153,Z153⟩,Z1076,(R (R (R u106 (R Z2169 u98 98) 106) u108 108) u122 122),Z3382⟩,⟨Z467,(R u121 Z1279 121),Z2435,Z3690⟩,⟨Z682,Z1515,(R Z2776 u50 50),Z3943⟩,⟨(R u65 Z853 65),Z1657,(R u57 Z3111 57),(R Z4026 u90 90)⟩⟩,⟨⟨Z293,Z1126,(R u37 Z2291 37),Z3446⟩,⟨Z525,Z1374,(R u121 (R u114 Z2523 114) 121),Z3830⟩,⟨(R u71 Z736 71),(R Z1547 u90 90),(R Z2856 u120 120),Z3963⟩,⟨(R Z911 u90 90),(R u37 Z1875 37),(R (R Z3181 u58 58) u64 64),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4084,(R u65 Z23 65),(R u65 Z23 65)⟩,Z971,(R u101 Z1941 101),Z3253⟩,⟨(R u7 Z341 7),Z1187,Z2359,Z3563⟩,⟨Z575,Z1470,Z2646,Z3897⟩,⟨Z778,Z1588,(R u121 Z2943 121),Z3988⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4128,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1021,(R Z2061 u120 120),Z3319⟩,⟨(R u65 Z422 65),Z1225,Z2388,Z3616⟩,⟨Z635,Z1503,(R u101 Z2738 101),Z3926⟩,⟨Z803,(R (R Z1631 u28 28) u64 64),(R u121 Z3040 121),Z4010⟩⟩,⟨⟨⟨Z181,(R Z4163 u120 120),Z181,Z181⟩,Z1102,Z2193,Z3388⟩,⟨(R u106 Z479 106),(R (R Z1310 u28 28) u58 58),(R Z2458 u64 64),Z3746⟩,⟨Z699,Z1519,(R u114 Z2796 114),Z3947⟩,⟨Z866,(R u101 (R u65 Z1698 65) 101),(R u121 Z3132 121),(R Z4032 u90 90)⟩⟩,⟨⟨(R u7 Z304 7),(R u7 Z1137 7),(R u101 Z2310 101),Z3455⟩,⟨Z538,Z1391,(R u114 Z2580 114),Z3866⟩,⟨(R u71 Z745 71),Z1554,Z2878,Z3967⟩,⟨Z940,(R u37 Z1885 37),Z3198,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4093,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z991 u28 28),(R u37 (R u7 Z1974 7) 37),Z3260⟩,⟨(R u71 Z362 71),Z1196,(R u106 Z2366 106),Z3569⟩,⟨(R Z595 u108 108),Z1485,(R u60 Z2665 60),Z3902⟩,⟨Z788,Z1592,(R u60 (R u57 Z3000 57) 60),Z3994⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4140,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1049 u5 5),(R u121 (R u106 Z2100 106) 121),Z3324⟩,⟨(R u65 Z431 65),(R u57 Z1239 57),Z2411,Z3620⟩,⟨(R Z647 u69 69),Z1507,Z2753,(R Z3932 u120 120)⟩,⟨(R u1 Z814 1),Z1642,(R (R (R u60 (R (R Z3074 u28 28) u58 58) 60) u64 64) u188 188),Z4016⟩⟩,⟨⟨(R u100 Z185 100),Z1107,(R Z2219 u108 108),Z3424⟩,⟨Z493,(R (R Z1314 u28 28) u58 58),Z2464,Z3762⟩,⟨Z703,Z1530,(R Z2803 u120 120),Z3953⟩,⟨Z881,(R u100 Z1799 100),(R u121 Z3142 121),Z4036⟩⟩,⟨⟨(R u7 Z316 7),(R u71 Z1161 71),(R u101 Z2320 101),Z3501⟩,⟨Z546,Z1426,(R (R u114 (R Z2592 u98 98) 114) u122 122),Z3875⟩,⟨(R u71 Z751 71),Z1559,(R u57 Z2924 57),Z3973⟩,⟨Z947,(R u101 Z1892 101),(R Z3206 u122 122),(R Z4061 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4071,(R u1 Z5 1),(R u1 Z5 1)⟩,Z956,Z1905,(R Z3232 u64 64)⟩,⟨(R u71 Z327 71),(R u71 Z1171 71),Z2344,Z3522⟩,⟨Z564,(R (R Z1444 u90 90) u124 124),Z2626,Z3880⟩,⟨Z768,Z1580,(R u121 Z2936 121),Z3980⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4100,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1004,Z2011,Z3294⟩,⟨(R u71 Z369 71),Z1205,Z2371,Z3579⟩,⟨Z609,Z1496,(R u37 Z2703 37),Z3910⟩,⟨Z796,Z1603,(R u57 Z3011 57),Z4000⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4148,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1060,(R (R (R u106 Z2166 106) u108 108) u122 122),Z3337⟩,⟨Z452,(R u121 Z1274 121),Z2430,Z3668⟩,⟨Z673,Z1512,Z2769,Z3940⟩,⟨(R u65 Z845 65),Z1654,Z3105,(R Z4021 u90 90)⟩⟩,⟨⟨Z285,Z1121,(R u60 Z2242 60),Z3439⟩,⟨Z520,(R Z1363 u28 28),(R Z2487 u108 108),Z3823⟩,⟨(R u7 Z716 7),Z1541,Z2843,Z3960⟩,⟨(R u114 Z903 114),(R (R u100 Z1869 100) u108 108),Z3158,Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4077,(R u65 Z19 65),(R u65 Z19 65)⟩,Z966,(R u101 Z1934 101),(R Z3236 u64 64)⟩,⟨Z334,Z1177,(R Z2351 u42 42),Z3531⟩,⟨(R Z572 u28 28),Z1461,Z2642,Z3886⟩,⟨Z774,Z1584,(R u121 Z2940 121),Z3984⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4123,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1018,(R u100 Z2050 100),(R (R Z3316 u120 120) u124 124)⟩,⟨(R u65 Z415 65),Z1219,Z2375,Z3613⟩,⟨Z628,Z1500,(R u101 Z2732 101),Z3920⟩,⟨Z800,(R (R Z1628 u28 28) u64 64),(R u121 Z3037 121),Z4006⟩⟩,⟨⟨⟨Z178,(R Z4158 u120 120),Z178,Z178⟩,Z1097,Z2170,Z3384⟩,⟨(R u106 Z470 106),(R u121 Z1280 121),Z2436,Z3699⟩,⟨Z683,Z1516,(R u114 Z2784 114),Z3944⟩,⟨(R u65 Z856 65),Z1658,(R u57 Z3112 57),(R Z4027 u90 90)⟩⟩,⟨⟨(R Z295 u69 69),Z1127,(R u37 Z2296 37),Z3449⟩,⟨Z526,Z1388,(R u121 Z2525 121),Z3833⟩,⟨(R u71 Z739 71),(R Z1551 u90 90),(R Z2857 u120 120),Z3964⟩,⟨Z917,(R u37 Z1876 37),(R (R Z3184 u58 58) u64 64),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4087,(R u65 Z25 65),(R u65 Z25 65)⟩,Z974,(R Z1957 u98 98),Z3257⟩,⟨(R u7 Z342 7),Z1191,(R u106 Z2361 106),Z3564⟩,⟨Z583,Z1474,Z2647,Z3898⟩,⟨Z780,Z1589,(R u121 Z2944 121),Z3989⟩⟩,⟨⟨⟨(R Z87 u98 98),Z4129,(R Z87 u98 98),(R Z87 u98 98)⟩,Z1022,(R Z2086 u42 42),Z3320⟩,⟨(R u65 Z424 65),(R Z1231 u120 120),Z2392,Z3617⟩,⟨Z637,Z1504,(R u101 Z2740 101),Z3929⟩,⟨Z804,(R (R Z1632 u28 28) u64 64),(R u121 Z3041 121),Z4012⟩⟩,⟨⟨⟨(R u100 Z182 100),(R Z4164 u120 120),(R u100 Z182 100),(R u100 Z182 100)⟩,Z1103,Z2194,Z3390⟩,⟨(R u106 Z481 106),(R (R Z1311 u28 28) u58 58),(R Z2459 u64 64),Z3754⟩,⟨Z700,Z1520,(R u114 Z2797 114),Z3949⟩,⟨Z869,(R u101 (R u65 Z1703 65) 101),(R u121 Z3136 121),(R Z4033 u90 90)⟩⟩,⟨⟨(R u7 Z305 7),(R u7 Z1141 7),(R u101 Z2311 101),Z3456⟩,⟨Z540,Z1392,(R (R u114 (R Z2588 u98 98) 114) u122 122),Z3868⟩,⟨(R u71 Z746 71),Z1556,(R Z2883 u64 64),Z3969⟩,⟨Z943,(R u37 (R Z1888 u5 5) 37),Z3199,Z4057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4094,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z992 u28 28),(R u101 (R u71 Z1988 71) 101),Z3261⟩,⟨(R u71 Z365 71),Z1197,(R u106 Z2367 106),Z3570⟩,⟨(R Z596 u108 108),Z1487,(R u114 (R u100 Z2676 100) 114),(R Z3904 u90 90)⟩,⟨Z790,Z1594,(R u60 (R u57 Z3001 57) 60),(R Z3995 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4142,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1050,(R u121 Z2102 121),Z3328⟩,⟨Z436,(R u57 Z1242 57),Z2414,Z3661⟩,⟨Z652,Z1508,Z2755,Z3935⟩,⟨(R u1 Z817 1),Z1644,(R (R (R u60 (R (R Z3075 u28 28) u58 58) 60) u64 64) u188 188),(R Z4017 u90 90)⟩⟩,⟨⟨(R u100 Z186 100),Z1109,(R Z2220 u108 108),Z3425⟩,⟨Z503,Z1341,(R Z2482 u108 108),Z3763⟩,⟨Z704,Z1534,Z2806,Z3955⟩,⟨Z891,Z1817,(R u121 Z3143 121),Z4037⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u71 Z1163 71),(R u101 Z2322 101),Z3503⟩,⟨Z547,Z1428,(R (R u114 (R Z2593 u98 98) 114) u122 122),Z3876⟩,⟨Z754,Z1560,(R u57 Z2925 57),Z3975⟩,⟨Z948,(R u101 Z1898 101),(R Z3207 u122 122),Z4063⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4072,(R u1 Z6 1),(R u1 Z6 1)⟩,Z958,(R u37 Z1913 37),(R Z3233 u64 64)⟩,⟨(R u71 Z328 71),(R u71 Z1172 71),Z2345,Z3527⟩,⟨(R Z569 u28 28),(R (R Z1446 u90 90) u124 124),Z2633,Z3881⟩,⟨Z770,Z1581,(R u121 Z2937 121),(R Z3981 u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4102,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1007,(R Z2032 u36 36),Z3300⟩,⟨Z386,Z1209,(R u106 Z2372 106),Z3589⟩,⟨(R Z620 u5 5),Z1497,(R u37 Z2708 37),Z3913⟩,⟨Z797,Z1604,(R u57 Z3012 57),Z4001⟩⟩,⟨⟨⟨Z141,(R Z4149 u120 120),Z141,Z141⟩,Z1067,(R (R (R u106 (R Z2167 u98 98) 106) u108 108) u122 122),Z3339⟩,⟨Z457,(R u121 Z1276 121),Z2432,Z3670⟩,⟨Z678,Z1513,Z2773,Z3941⟩,⟨(R u65 Z849 65),Z1655,(R u57 Z3106 57),(R Z4023 u90 90)⟩⟩,⟨⟨Z287,Z1123,(R u37 Z2278 37),Z3443⟩,⟨Z522,(R Z1364 u28 28),(R u121 (R u114 Z2516 114) 121),Z3824⟩,⟨(R u7 Z725 7),Z1542,Z2850,Z3961⟩,⟨(R u114 Z906 114),(R (R u100 (R Z1870 u98 98) 100) u108 108),(R (R Z3179 u58 58) u64 64),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4078,(R u65 Z21 65),(R u65 Z21 65)⟩,Z969,(R u101 Z1939 101),Z3247⟩,⟨(R u7 Z339 7),Z1182,(R u106 Z2356 106),Z3534⟩,⟨Z573,Z1467,Z2644,Z3895⟩,⟨Z775,Z1585,(R u121 Z2941 121),Z3985⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4124 u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1019,Z2052,Z3317⟩,⟨(R u65 Z418 65),Z1220,Z2379,Z3614⟩,⟨Z631,Z1501,(R u101 Z2734 101),Z3923⟩,⟨Z801,(R (R Z1629 u28 28) u64 64),(R u121 Z3038 121),Z4007⟩⟩,⟨⟨⟨Z179,Z4160,Z179,Z179⟩,Z1098,Z2174,Z3385⟩,⟨(R u106 Z473 106),(R Z1282 u90 90),Z2442,Z3716⟩,⟨Z685,Z1517,(R u114 Z2786 114),Z3945⟩,⟨Z859,(R u37 (R u1 Z1677 1) 37),(R u57 Z3116 57),(R Z4029 u90 90)⟩⟩,⟨⟨(R Z296 u69 69),Z1128,(R u101 Z2304 101),Z3452⟩,⟨Z529,Z1389,(R u121 Z2529 121),Z3854⟩,⟨(R u71 Z740 71),(R Z1552 u90 90),Z2866,Z3965⟩,⟨Z926,(R u37 Z1879 37),Z3192,Z4050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4088,(R u65 Z26 65),(R u65 Z26 65)⟩,Z977,(R u37 (R u7 Z1962 7) 37),Z3258⟩,⟨(R u7 Z344 7),Z1193,(R u106 Z2362 106),Z3566⟩,⟨Z593,Z1479,(R u60 Z2652 60),Z3899⟩,⟨Z785,Z1590,(R (R u121 Z2945 121) u122 122),Z3991⟩⟩,⟨⟨⟨Z88,Z4130,Z88,Z88⟩,Z1023,(R u121 (R u106 Z2093 106) 121),Z3321⟩,⟨(R u65 Z427 65),(R Z1233 u120 120),Z2408,Z3618⟩,⟨Z644,Z1505,(R u101 Z2742 101),Z3930⟩,⟨Z805,Z1635,(R u60 Z3060 60),(R Z4013 u120 120)⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4167,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1104,(R Z2217 u108 108),Z3397⟩,⟨(R u106 Z484 106),(R (R Z1312 u28 28) u58 58),(R Z2461 u64 64),Z3756⟩,⟨Z701,Z1528,(R u114 Z2798 114),Z3950⟩,⟨Z875,(R u101 (R u65 Z1704 65) 101),(R u121 Z3137 121),Z4034⟩⟩,⟨⟨(R u7 Z306 7),(R u7 Z1143 7),(R u101 Z2313 101),Z3469⟩,⟨Z541,Z1393,(R (R u114 Z2589 114) u122 122),Z3873⟩,⟨(R u71 Z748 71),Z1557,(R u57 Z2919 57),Z3970⟩,⟨Z944,(R u101 Z1890 101),Z3204,Z4058⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4095 u120 120),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z994 u28 28),(R u101 (R u71 Z1997 71) 101),Z3262⟩,⟨(R u71 Z366 71),Z1199,(R u106 Z2368 106),Z3572⟩,⟨(R Z597 u108 108),Z1490,(R u114 Z2677 114),Z3905⟩,⟨Z791,Z1595,(R u60 (R u57 Z3002 57) 60),Z3997⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4143 u120 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1051,(R u121 Z2106 121),Z3331⟩,⟨Z440,(R u57 Z1244 57),Z2418,Z3663⟩,⟨Z656,Z1509,Z2762,Z3936⟩,⟨(R u1 Z823 1),Z1645,(R (R u60 (R (R Z3076 u28 28) u58 58) 60) u188 188),(R Z4018 u90 90)⟩⟩,⟨⟨(R u100 Z187 100),Z1112,(R Z2221 u108 108),Z3427⟩,⟨Z512,Z1355,(R Z2483 u108 108),Z3810⟩,⟨Z705,Z1535,Z2811,(R Z3956 u120 120)⟩,⟨(R u114 Z894 114),(R (R u100 (R Z1865 u98 98) 100) u108 108),(R u121 Z3144 121),Z4039⟩⟩,⟨⟨(R u71 Z319 71),(R u71 Z1165 71),Z2325,Z3512⟩,⟨Z550,Z1437,Z2594,Z3877⟩,⟨Z758,Z1562,(R u57 Z2928 57),(R Z3976 u120 120)⟩,⟨Z950,(R u101 Z1899 101),(R Z3209 u122 122),Z4064⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4074,(R u1 Z7 1),(R u1 Z7 1)⟩,Z961,(R u37 Z1914 37),(R Z3234 u64 64)⟩,⟨(R u71 Z330 71),(R u71 Z1174 71),Z2349,Z3528⟩,⟨(R Z570 u28 28),Z1447,Z2639,Z3882⟩,⟨Z771,Z1582,(R u121 Z2938 121),Z3982⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4116,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1013,(R Z2034 u36 36),Z3306⟩,⟨(R u1 Z389 1),Z1210,(R u106 Z2373 106),Z3591⟩,⟨(R Z621 u5 5),Z1498,(R u37 Z2710 37),Z3914⟩,⟨Z798,Z1606,(R u57 Z3015 57),Z4002⟩⟩,⟨⟨⟨Z152,Z4151,Z152,Z152⟩,(R Z1072 u69 69),(R (R u106 (R Z2168 u98 98) 106) u122 122),Z3341⟩,⟨(R Z462 u42 42),(R u121 Z1277 121),Z2434,Z3689⟩,⟨Z679,Z1514,(R Z2774 u50 50),(R Z3942 u90 90)⟩,⟨(R u65 Z851 65),Z1656,(R u57 Z3110 57),(R Z4024 u90 90)⟩⟩,⟨⟨Z290,Z1124,(R u37 Z2285 37),Z3445⟩,⟨Z523,(R Z1365 u28 28),(R u121 (R u114 Z2519 114) 121),Z3829⟩,⟨(R u71 Z733 71),Z1546,(R Z2855 u120 120),(R Z3962 u90 90)⟩,⟨(R u114 Z909 114),(R u37 Z1873 37),(R (R Z3180 u58 58) u64 64),(R Z4046 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4083,(R u65 Z22 65),(R u65 Z22 65)⟩,Z970,(R u101 Z1940 101),Z3251⟩,⟨(R u7 Z340 7),Z1184,Z2358,Z3545⟩,⟨Z574,Z1469,Z2645,Z3896⟩,⟨Z777,Z1586,(R u121 Z2942 121),Z3986⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4125 u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1020,(R u100 Z2055 100),Z3318⟩,⟨(R u65 Z421 65),Z1222,Z2382,Z3615⟩,⟨Z632,Z1502,(R u101 Z2736 101),Z3924⟩,⟨Z802,(R Z1630 u64 64),(R u121 Z3039 121),Z4009⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4161,(R u100 Z180 100),(R u100 Z180 100)⟩,Z1100,Z2177,Z3386⟩,⟨Z477,(R Z1309 u28 28),Z2448,Z3742⟩,⟨Z690,Z1518,Z2788,Z3946⟩,⟨Z864,(R u37 (R u1 Z1678 1) 37),(R u57 Z3118 57),(R (R Z4030 u90 90) u120 120)⟩⟩,⟨⟨(R Z297 u69 69),(R u7 Z1135 7),(R u101 Z2307 101),Z3454⟩,⟨Z535,Z1390,(R u121 Z2532 121),Z3861⟩,⟨(R u71 Z742 71),Z1553,Z2872,Z3966⟩,⟨Z938,(R u37 Z1880 37),Z3193,Z4052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4090,(R u65 Z31 65),(R u65 Z31 65)⟩,Z980,(R u37 (R u7 Z1973 7) 37),Z3259⟩,⟨Z360,Z1195,Z2365,Z3568⟩,⟨(R Z594 u108 108),Z1481,(R u60 Z2656 60),Z3900⟩,⟨Z787,Z1591,Z2999,Z3992⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4131,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1032,(R u121 (R u106 Z2096 106) 121),Z3322⟩,⟨(R u65 Z430 65),Z1235,Z2409,Z3619⟩,⟨(R Z646 u69 69),Z1506,Z2748,(R Z3931 u120 120)⟩,⟨Z808,Z1639,(R (R (R u60 (R Z3073 u58 58) 60) u64 64) u188 188),Z4015⟩⟩,⟨⟨Z184,Z1106,(R Z2218 u108 108),Z3412⟩,⟨(R Z487 u90 90),(R Z1313 u58 58),Z2463,Z3759⟩,⟨Z702,Z1529,Z2799,Z3952⟩,⟨Z878,Z1765,(R u121 Z3138 121),Z4035⟩⟩,⟨⟨(R u7 Z315 7),(R u7 Z1148 7),(R u101 Z2317 101),Z3500⟩,⟨Z545,Z1425,(R (R u114 (R Z2591 u98 98) 114) u122 122),Z3874⟩,⟨(R u71 Z749 71),Z1558,(R u57 Z2922 57),Z3972⟩,⟨Z945,(R u101 Z1891 101),(R Z3205 u122 122),Z4060⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4096 u120 120),Z35,Z35⟩,(R Z996 u28 28),(R u101 (R u71 Z1999 71) 101),Z3263⟩,⟨(R u71 Z367 71),Z1200,Z2369,Z3574⟩,⟨(R Z598 u108 108),Z1494,(R u100 Z2683 100),Z3906⟩,⟨Z794,Z1597,(R u60 (R u57 Z3003 57) 60),Z3998⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4145,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1054,(R u121 Z2109 121),Z3333⟩,⟨Z443,(R u57 Z1245 57),Z2420,Z3665⟩,⟨Z661,Z1510,Z2767,Z3938⟩,⟨(R u65 Z840 65),Z1652,(R (R (R u60 (R Z3077 u28 28) 60) u64 64) u188 188),(R Z4019 u90 90)⟩⟩,⟨⟨Z188,Z1115,(R u60 Z2229 60),Z3433⟩,⟨Z514,Z1358,(R Z2484 u108 108),Z3816⟩,⟨(R u7 Z707 7),Z1536,Z2824,Z3958⟩,⟨(R u114 Z897 114),(R (R u100 (R Z1866 u98 98) 100) u108 108),(R u121 Z3149 121),Z4040⟩⟩,⟨⟨(R u71 Z320 71),(R u71 Z1167 71),Z2329,Z3515⟩,⟨Z553,(R (R Z1442 u90 90) u124 124),Z2598,Z3878⟩,⟨Z761,Z1563,(R (R u57 Z2929 57) u58 58),Z3978⟩,⟨Z952,(R u101 Z1901 101),(R Z3210 u122 122),Z4066⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2380983 ok2380983)
