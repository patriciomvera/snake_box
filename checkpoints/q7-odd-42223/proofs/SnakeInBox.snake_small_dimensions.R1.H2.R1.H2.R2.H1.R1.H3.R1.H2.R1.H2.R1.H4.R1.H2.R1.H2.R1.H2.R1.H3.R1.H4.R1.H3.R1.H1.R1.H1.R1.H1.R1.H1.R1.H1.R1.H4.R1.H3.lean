import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s1662327 : Store4 := (node (node (node (node (node (lf 155653) (lf 7449468967) (lf 139103053766869) (lf 3244399)) (node (lf 1728659) (lf 12819194011) (lf 1062975421309026468) (lf 125357211287616)) (node (lf 14832345243) (lf 125908377215173) (lf 2023651) (lf 14832345243)) (node (lf 11611185315) (lf 14698586323) (lf 3227907) (lf 11611185315))) (node (node (lf 13221601413) (lf 12953460909) (lf 12913153249393756520478) (lf 138548666662936)) (node (lf 14295474309) (lf 8388976669) (lf 7047274597) (lf 139652204838996)) (node (lf 1318945) (lf 1646665) (lf 1144050110474928310) (lf 1318945)) (node (lf 56628540203047) (lf 51682885648454) (lf 3326223) (lf 56628540203047))) (node (node (lf 13490135177) (lf 12282388627) (lf 141302345490649) (lf 105564659515436)) (node (lf 10256777044239291965458) (lf 106115691372703) (lf 16040943843) (lf 2080894)) (node (lf 123705863954585) (lf 1925325) (lf 140754468946156) (lf 123705863954585)) (node (lf 828759099600830600) (lf 123709622509721) (lf 3326257) (lf 828759099600830600))) (node (node (lf 2214731785) (lf 7010591510958326464662) (lf 15504007331) (lf 125356405981236)) (node (lf 119307817394327) (lf 141300197630113) (lf 1957999) (lf 119307817394327)) (node (lf 11476967587) (lf 1712209) (lf 9445881521099734106334) (lf 11476967587)) (node (lf 7315234853) (lf 14967070931) (lf 3260747) (lf 7315234853)))) (node (node (node (lf 1204357) (lf 11745452199) (lf 123709890863261) (lf 3252619)) (node (lf 12147957907) (lf 137451705614490) (lf 61029808136231) (lf 139650862661696)) (node (lf 2214846491) (lf 1026932878649892996) (lf 2056403) (lf 2214846491)) (node (lf 125906229436579) (lf 14698569875) (lf 3293443) (lf 125906229436579))) (node (node (lf 1122313) (lf 1466419) (lf 140202833862871) (lf 105563585773596)) (node (lf 954862087519223940) (lf 35738356211759) (lf 15638257893) (lf 1753174)) (node (lf 53328528777241) (lf 57729796874249) (lf 8523833435) (lf 53328528777241)) (node (lf 12282355879) (lf 119311441748167) (lf 3326231) (lf 12282355879))) (node (node (lf 95118293049477) (lf 3557187621) (lf 8302034753247350751392) (lf 123156845821996)) (node (lf 118209782145171) (lf 12819292319) (lf 1941613) (lf 118209782145171)) (node (lf 123705863938201) (lf 5436448837) (lf 2089087) (lf 123705863938201)) (node (lf 1044936280432214152) (lf 123709622395033) (lf 3309885) (lf 1044936280432214152))) (node (node (lf 5436088337) (lf 9076653869361651826838) (lf 55531981545509) (lf 139650057355316)) (node (lf 10671595675) (lf 1153027620231053472) (lf 1648378493627318318) (lf 10671595675)) (node (lf 15235113123) (lf 1513254010118275088) (lf 9445881518900173848766) (lf 15235113123)) (node (lf 130304007577771) (lf 9224371956933029675162) (lf 3211601) (lf 130304007577771)))) (node (node (node (lf 1089541) (lf 16040583343) (lf 139103053652125) (lf 94568200896536)) (node (lf 14295670931) (lf 4362510365) (lf 131407277777095) (lf 126457259802696)) (node (lf 12819112095) (lf 56630687899719) (lf 1728691) (lf 12819112095)) (node (lf 12148056197) (lf 6174711890) (lf 3211529) (lf 12148056197))) (node (node (lf 40133852274697) (lf 3691405347) (lf 1008928926708973726) (lf 123155772080156)) (node (lf 30238650343447) (lf 69823350956063) (lf 1925227) (lf 138553498501216)) (node (lf 53328528744465) (lf 128107132035269) (lf 2072827) (lf 53328528744465)) (node (lf 12416508069) (lf 9076798002144061571222) (lf 3309861) (lf 12416508069))) (node (node (lf 253969) (lf 34638307680279) (lf 1859683) (lf 138550008840236)) (node (lf 1253401) (lf 9371810785588483047582) (lf 139104127590605) (lf 1253401)) (node (lf 106113677861009) (lf 14832771277) (lf 69827176546398) (lf 106113677861009)) (node (lf 11611234467) (lf 1008925627905540248) (lf 3227973) (lf 11611234467))) (node (node (lf 11879587985) (lf 101717107974297) (lf 468429893160960036) (lf 123157516910646)) (node (lf 14698111123) (lf 55530505183301) (lf 1007715) (lf 14698111123)) (node (lf 55528357404707) (lf 123159329734800) (lf 141304358772929) (lf 55528357404707)) (node (lf 792728653582860428) (lf 53332555767885) (lf 3277149) (lf 792728653582860428)))) (node (node (node (lf 4630618117) (lf 1369121227842879504) (lf 69825498701915) (lf 116558433779736)) (node (lf 12147957893) (lf 8389140509) (lf 9076843046387410583718) (lf 125358553464916)) (node (lf 14966579355) (lf 127008023060679) (lf 17114783927) (lf 14966579355)) (node (lf 125906229436549) (lf 14832804051) (lf 3211535) (lf 125906229436549))) (node (node (lf 10268778629) (lf 12148170915) (lf 53332622934096) (lf 138548935098396)) (node (lf 47832446984211) (lf 12953575599) (lf 16040960235) (lf 138553766936676)) (node (lf 88521357631641) (lf 8560262142083443769480) (lf 2072701) (lf 88521357631641)) (node (lf 12416508041) (lf 123709622509781) (lf 3309863) (lf 12416508041))) (node (node (lf 1433759) (lf 34088551759894) (lf 15504023779) (lf 109963242962996)) (node (lf 2147688456) (lf 35738289045536) (lf 1135037413930598572) (lf 2147688456)) (node (lf 1335331) (lf 15906611405) (lf 141304358953151) (lf 1335331)) (node (lf 1053937981860438178) (lf 14967087323) (lf 3342663) (lf 1053937981860438178))) (node (node (lf 1812127763) (lf 12953526453) (lf 125909316706469) (lf 109964048269376)) (node (lf 414348759850500108) (lf 55531042021381) (lf 811059) (lf 414348759850500108)) (node (lf 55528357404677) (lf 5704933395) (lf 141304157438144) (lf 55528357404677)) (node (lf 1062946280693858444) (lf 68725718556701) (lf 3318163) (lf 1062946280693858444))))) (node (node (node (node (lf 286725) (lf 7449600047) (lf 139103053766813) (lf 3285391)) (node (lf 10403111059) (lf 12013887643) (lf 1892455) (lf 126456722931776)) (node (lf 10805813389) (lf 125907571875973) (lf 2023635) (lf 10805813389)) (node (lf 12148056227) (lf 14295916691) (lf 3252619) (lf 12148056227))) (node (node (lf 1351813) (lf 11879686289) (lf 12913288357382577635358) (lf 94568469331996)) (node (lf 14295670941) (lf 1423205656265326620) (lf 57731273498697) (lf 123159664394326)) (node (lf 35736342749209) (lf 44535120453701) (lf 2056315) (lf 35736342749209)) (node (lf 1324114368627269666) (lf 51682885648406) (lf 3211543) (lf 1324114368627269666))) (node (node (lf 9887797112474236461060) (lf 1466531) (lf 123710025179297) (lf 109962706092076)) (node (lf 100615582834835) (lf 140200686117047) (lf 16040943787) (lf 139654889193596)) (node (lf 123708011454623) (lf 1925339) (lf 140754468946140) (lf 123708011454623)) (node (lf 1044936280432230564) (lf 119311441666201) (lf 3178813) (lf 1044936280432230564))) (node (node (lf 3288473609) (lf 9076653869361651925158) (lf 15772442787) (lf 126455917625396)) (node (lf 7969822190145161576584) (lf 869299194036617376) (lf 69826438324327) (lf 7969822190145161576584)) (node (lf 15235063971) (lf 53331750395977) (lf 9445881521099734106302) (lf 15235063971)) (node (lf 3984712917445207425036) (lf 14967070875) (lf 3293515) (lf 3984712917445207425036)))) (node (node (node (lf 1335429) (lf 12819226795) (lf 139103322218653) (lf 3187075)) (node (lf 14295441555) (lf 137451705548954) (lf 495453140528414790) (lf 116561655005256)) (node (lf 2214846487) (lf 1026937276696404100) (lf 2056371) (lf 2214846487)) (node (lf 12148121765) (lf 981902380739747986) (lf 3326211) (lf 12148121765))) (node (node (lf 13745036271621) (lf 3691421747) (lf 140202833862815) (lf 109961632350236)) (node (lf 1237015) (lf 35738356211743) (lf 15638257865) (lf 138552827412566)) (node (lf 53328528777233) (lf 468418346611163144) (lf 17114833147) (lf 53328528777233)) (node (lf 15503646887) (lf 122609976631495) (lf 3326235) (lf 15503646887))) (node (node (lf 112711552966797) (lf 3557179428) (lf 9445746397716005191840) (lf 125355869110316)) (node (lf 118209782210711) (lf 17114325175) (lf 13429788191944845393964) (lf 118209782210711)) (node (lf 106113677893777) (lf 6241787981) (lf 69827243663455) (lf 106113677893777)) (node (lf 1400875) (lf 1008925627905638600) (lf 3326269) (lf 1400875))) (node (node (lf 5436219409) (lf 9076653868811560468630) (lf 59930162274341) (lf 105565330604086)) (node (lf 10537361555) (lf 9445602264933327044768) (lf 131407344877742) (lf 10537361555)) (node (lf 8338730055520019054755) (lf 123709085556881) (lf 9408965512754617893054) (lf 8338730055520019054755)) (node (lf 95119232770189) (lf 1810525) (lf 3342673) (lf 95119232770189)))) (node (node (node (lf 872488965) (lf 1450033) (lf 8265136760400524181660) (lf 98966247473176)) (node (lf 10537345157) (lf 8389140533) (lf 131407143297191) (lf 1638472)) (node (lf 14966595743) (lf 179226167279687) (lf 1126035161941164210) (lf 14966595743)) (node (lf 15369412773) (lf 5704925252) (lf 3326217) (lf 15369412773))) (node (node (lf 1188963496839159812) (lf 3691405331) (lf 1144037465621479582) (lf 125354795368476)) (node (lf 47830836387863) (lf 69823216672815) (lf 7449976939) (lf 139653010145376)) (node (lf 53330676293657) (lf 8560262142083443769540) (lf 2089211) (lf 53330676293657)) (node (lf 11208532105) (lf 9076770979996205891734) (lf 3326245) (lf 11208532105))) (node (node (lf 385055) (lf 34088551858214) (lf 6913040483) (lf 139649520484396)) (node (lf 2147688470) (lf 1581121) (lf 139104127590573) (lf 2147688470)) (node (lf 123708011454617) (lf 15906513101) (lf 69827176546366) (lf 123708011454617)) (node (lf 15772000427) (lf 1008925627771322520) (lf 3211591) (lf 15772000427))) (node (node (lf 14027071633) (lf 12953526455) (lf 486445941139210276) (lf 125356540198966)) (node (lf 981871590655615122) (lf 55531042054213) (lf 1007699) (lf 981871590655615122)) (node (lf 55528894275619) (lf 1728595) (lf 141304224555201) (lf 55528894275619)) (node (lf 1062946280693907620) (lf 68725987057749) (lf 3162463) (lf 1062946280693907620)))) (node (node (node (lf 4630814725) (lf 11879702701) (lf 69825498701911) (lf 123155503644696)) (node (lf 14295441541) (lf 3557138461) (lf 9076870068535266164902) (lf 126458065109076)) (node (lf 12819095703) (lf 14362935495) (lf 16577781975) (lf 12819095703)) (node (lf 1368103) (lf 990910679573217476) (lf 3244303) (lf 1368103))) (node (node (lf 13490004101) (lf 12148170899) (lf 53332622934048) (lf 139648446742556)) (node (lf 47832447049751) (lf 12953575583) (lf 15906726115) (lf 1884262)) (node (lf 106113677910173) (lf 8560262142083443753096) (lf 68727664902236) (lf 106113677910173)) (node (lf 15637880999) (lf 119311441764553) (lf 3326247) (lf 15637880999))) (node (node (lf 11678236816) (lf 105015642742935) (lf 15772459235) (lf 116560312827956)) (node (lf 10268893321) (lf 141300197744825) (lf 1067481769849749676) (lf 10268893321)) (node (lf 2617548835) (lf 14832738445) (lf 141304358887615) (lf 2617548835)) (node (lf 1417261) (lf 14832853203) (lf 3162443) (lf 1417261))) (node (node (lf 3422740499) (lf 12416622745) (lf 1062977070778040516) (lf 116561118134336)) (node (lf 10805813403) (lf 11953940561512800755716) (lf 679987) (lf 10805813403)) (node (lf 55528894275589) (lf 6107619411) (lf 3162371) (lf 55528894275589)) (node (lf 1433647) (lf 105181121531399715726917660) (lf 3342687) (lf 1433647))))) (node (node (node (node (lf 286739) (lf 11879702699) (lf 139103322218709) (lf 3309935)) (node (lf 14161240211) (lf 104465551409306) (lf 61029942616135) (lf 1572928)) (node (lf 14832345229) (lf 125908377182341) (lf 2023603) (lf 14832345229)) (node (lf 15369281699) (lf 14698602707) (lf 3260675) (lf 15369281699))) (node (node (lf 1613957) (lf 106114751766673) (lf 123710025195735) (lf 98966515908636)) (node (lf 14295670917) (lf 1423205655460020252) (lf 7047274569) (lf 125358687682646)) (node (lf 53330676293663) (lf 40136939708425) (lf 8523849851) (lf 53330676293663)) (node (lf 11745419427) (lf 47834259308566) (lf 3227927) (lf 11745419427))) (node (node (lf 95118293082253) (lf 1466515) (lf 141302345474257) (lf 116559775957036)) (node (lf 100615985504407) (lf 140200686117039) (lf 15772442795) (lf 100615985504407)) (node (lf 88521223381137) (lf 15705260236) (lf 139105000063196) (lf 88521223381137)) (node (lf 1044936279761125512) (lf 123709622493337) (lf 3244349) (lf 1044936279761125512))) (node (node (lf 5435957257) (lf 9076653869361651925142) (lf 1053968771944571042) (lf 1474612)) (node (lf 1269787) (lf 1153027620231119024) (lf 69826438324271) (lf 1269787)) (node (lf 11476983971) (lf 53331750395921) (lf 9445881521099733975230) (lf 11476983971)) (node (lf 97318390292645) (lf 14698569883) (lf 3342667) (lf 97318390292645)))) (node (node (node (lf 1335443) (lf 16040452267) (lf 139103053717709) (lf 3219847)) (node (lf 12147990675) (lf 137450900242586) (lf 495453140528414758) (lf 117661166649416)) (node (lf 6375596055) (lf 1026937276964839556) (lf 1859795) (lf 6375596055)) (node (lf 11611185285) (lf 1744981) (lf 3350935) (lf 11611185285))) (node (node (lf 40133315338245) (lf 3557187619) (lf 140202699612375) (lf 116558702215196)) (node (lf 30238247673875) (lf 69823350956087) (lf 15638241481) (lf 139652339056726)) (node (lf 53330676293661) (lf 468418346611146760) (lf 16980599019) (lf 53330676293661)) (node (lf 1035927981531652258) (lf 9076798002144061571270) (lf 3178785) (lf 1035927981531652258))) (node (node (lf 918820095555379332) (lf 101167217918116) (lf 9445746397716005126304) (lf 126455380754476)) (node (lf 819742003801809042) (lf 17114325167) (lf 139104127639781) (lf 819742003801809042)) (node (lf 123705863938193) (lf 6241755205) (lf 69827243663423) (lf 123705863938193)) (node (lf 1342097980676988962) (lf 1008925627905638552) (lf 3350935) (lf 1342097980676988962))) (node (node (lf 9731940489) (lf 106115288719541) (lf 486445941139456068) (lf 116560447045686)) (node (lf 14698127515) (lf 1153027619828400288) (lf 139654017663150) (lf 14698127515)) (node (lf 1351717) (lf 123709085524113) (lf 141304359002337) (lf 1351717)) (node (lf 130303739125901) (lf 53332555817045) (lf 3178845) (lf 130303739125901)))) (node (node (node (lf 2483101701) (lf 35737416622125) (lf 1826911) (lf 100065759117336)) (node (lf 12147990681) (lf 4362444829) (lf 9076870068535266394278) (lf 138551887888456)) (node (lf 10671579287) (lf 179227241021511) (lf 17114783975) (lf 10671579287)) (node (lf 15369281669) (lf 6174711876) (lf 3178765) (lf 15369281669))) (node (node (lf 1188989885118226436) (lf 12282405043) (lf 1144037465621446814) (lf 126454307012636)) (node (lf 47832447000599) (lf 69823216672799) (lf 7449960547) (lf 126459138850916)) (node (lf 53330676293649) (lf 7969930299079227113608) (lf 2056427) (lf 53330676293649)) (node (lf 12416589991) (lf 9076798002144061472918) (lf 3211559) (lf 12416589991))) (node (node (lf 148437157003280) (lf 34088551858198) (lf 7181475939) (lf 100067638165556)) (node (lf 1677901832) (lf 4362592305) (lf 130307497500845) (lf 1677901832)) (node (lf 123708011454609) (lf 15906480325) (lf 69827176415294) (lf 123708011454609)) (node (lf 11745452195) (lf 1794139) (lf 3227975) (lf 11745452195))) (node (node (lf 7674638256168252833928) (lf 106115288719513) (lf 130307766132963) (lf 1490998)) (node (lf 1286173) (lf 55530236715013) (lf 1007667) (lf 1286173)) (node (lf 29140078338053) (lf 5839167571) (lf 141304291885280) (lf 29140078338053)) (node (lf 1062946280693907596) (lf 53332555767837) (lf 3211615) (lf 1062946280693907596)))) (node (node (node (lf 1122437) (lf 106114751783085) (lf 53332690001951) (lf 125354526933016)) (node (lf 14295670937) (lf 8389042221) (lf 9076870067985174806694) (lf 1736788)) (node (lf 14966841503) (lf 15436677319) (lf 16577781943) (lf 14966841503)) (node (lf 30239724199971) (lf 1761367) (lf 3260687) (lf 30239724199971))) (node (node (lf 10268844169) (lf 1499315) (lf 53332622835744) (lf 98967589650476)) (node (lf 10256632915856673923090) (lf 17114341567) (lf 16846266603) (lf 138553901154406)) (node (lf 123705863954589) (lf 181426532859980) (lf 141304224653533) (lf 123705863954589)) (node (lf 11879620745) (lf 119311441764505) (lf 3244331) (lf 11879620745))) (node (node (lf 1187857) (lf 135802505322663) (lf 15369789603) (lf 117659824472116)) (node (lf 14563877015) (lf 141300197744817) (lf 1135037413930401964) (lf 14563877015)) (node (lf 6644080675) (lf 15906480269) (lf 141304358756543) (lf 6644080675)) (node (lf 3288703013) (lf 16846135515) (lf 3195211) (lf 3288703013))) (node (node (lf 369322658980085779) (lf 12953526425) (lf 1062977070778040484) (lf 117660629778496)) (node (lf 88521223397517) (lf 117111747322053) (lf 67076786634802) (lf 88521223397517)) (node (lf 10773132750418740527108) (lf 5839151123) (lf 3187075) (lf 10773132750418740527108)) (node (lf 3288719399) (lf 139103322218715) (lf 3309933) (lf 3288719399))))) (node (node (node (node (lf 141839281831940) (lf 12819243183) (lf 139103322218701) (lf 3342703)) (node (lf 10537345171) (lf 137451705614506) (lf 61029808365639) (lf 138551351017536)) (node (lf 990879889489084556) (lf 954875284611965060) (lf 2056419) (lf 990879889489084556)) (node (lf 99517413499043) (lf 14430134419) (lf 3285391) (lf 99517413499043))) (node (node (lf 13221798021) (lf 12953460881) (lf 140202833862875) (lf 100066027552796)) (node (lf 954862087250788484) (lf 1564735) (lf 7047258185) (lf 126458199326806)) (node (lf 35736342732825) (lf 44535120437257) (lf 8523833451) (lf 35736342732825)) (node (lf 12282290339) (lf 51682885550102) (lf 3277079) (lf 12282290339))) (node (node (lf 112710479126669) (lf 1482805) (lf 141302345441489) (lf 117659287601196)) (node (lf 118209782161559) (lf 12819292335) (lf 9224444023324234498218) (lf 118209782161559)) (node (lf 106113677893785) (lf 1679437) (lf 140754468831452) (lf 106113677893785)) (node (lf 1044936280432230536) (lf 119311307448473) (lf 3277117) (lf 1044936280432230536))) (node (node (lf 3288604689) (lf 9076626847213796245654) (lf 1876069) (lf 138550545711156)) (node (lf 1270064574955225115) (lf 1153027620231119008) (lf 69826438291503) (lf 1270064574955225115)) (node (lf 15235080355) (lf 53331750363153) (lf 9445881521099197104318) (lf 15235080355)) (node (lf 97318390292621) (lf 16846119067) (lf 3178833) (lf 97318390292621)))) (node (node (node (lf 10872832132) (lf 12819226791) (lf 139103053717661) (lf 85772107743256)) (node (lf 14295474323) (lf 4362510381) (lf 468430992672604198) (lf 125357748158536)) (node (lf 10805829787) (lf 1630279) (lf 1859763) (lf 10805829787)) (node (lf 15369347237) (lf 50583239802948) (lf 3178761) (lf 15369347237))) (node (node (lf 40133852209157) (lf 3557187603) (lf 122610245099679) (lf 117658213859356)) (node (lf 47830433718291) (lf 69823350956079) (lf 128108541542600) (lf 1835104)) (node (lf 35736342700049) (lf 128106595147913) (lf 16980599003) (lf 35736342700049)) (node (lf 11879637157) (lf 8191327264458147414166) (lf 3227941) (lf 11879637157))) (node (node (lf 918828892453707908) (lf 1499191) (lf 9445746396616225063072) (lf 1409068)) (node (lf 963857191877664914) (lf 17114325151) (lf 139104127639725) (lf 963857191877664914)) (node (lf 123708011454621) (lf 7315628109) (lf 69827243532351) (lf 123708011454621)) (node (lf 11745468587) (lf 977398781112287384) (lf 3178821) (lf 11745468587))) (node (node (lf 14026940557) (lf 12416639157) (lf 486445941139456036) (lf 117659958689846)) (node (lf 14698143899) (lf 1613893) (lf 139654017630382) (lf 14698143899)) (node (lf 29140078338083) (lf 123159329734856) (lf 141304359002305) (lf 29140078338083)) (node (lf 130303739076749) (lf 53332555816989) (lf 3244381) (lf 130303739076749)))) (node (node (node (lf 4630585349) (lf 35737416605713) (lf 53332690034775) (lf 105563317338136)) (node (lf 14295474329) (lf 8389140525) (lf 8781695141208057757862) (lf 117661971955796)) (node (lf 12819095707) (lf 179227241136199) (lf 17114783959) (lf 12819095707)) (node (lf 125905692565637) (lf 121510599237843) (lf 3162383) (lf 125905692565637))) (node (node (lf 9731907717) (lf 1482931) (lf 1843297) (lf 1277980)) (node (lf 30238650327059) (lf 12953575607) (lf 4501501009324950700074) (lf 1867876)) (node (lf 87045020344130017658339344) (lf 8560262138234951729288) (lf 2056411) (lf 87045020344130017658339344)) (node (lf 11879637129) (lf 9076798001593970114710) (lf 3227943) (lf 11879637129))) (node (node (lf 1302673) (lf 30239925518358) (lf 6778806307) (lf 105565196386356)) (node (lf 17593863946248) (lf 4362592289) (lf 139104127393965) (lf 17593863946248)) (node (lf 8265006124671624773776) (lf 13758931085) (lf 69826371108926) (lf 8265006124671624773776)) (node (lf 15771984035) (lf 6376104027) (lf 3260743) (lf 15771984035))) (node (node (lf 1204243) (lf 12416639129) (lf 128108474425541) (lf 138550679928886)) (node (lf 6241394717) (lf 55531042086981) (lf 811091) (lf 6241394717)) (node (lf 55528894341157) (lf 6107603027) (lf 141304291655872) (lf 55528894341157)) (node (lf 1062944631225090188) (lf 68725987057693) (lf 3277151) (lf 1062944631225090188)))) (node (node (node (lf 1155205) (lf 12953460911) (lf 69825498701855) (lf 1245208)) (node (lf 12147990661) (lf 8389042205) (lf 1908841) (lf 138552693194836)) (node (lf 8191210140627843104918) (lf 15436792007) (lf 16577650871) (lf 8191210140627843104918)) (node (lf 56628540137507) (lf 47834326425623) (lf 3293455) (lf 56628540137507))) (node (node (lf 13490069641) (lf 12282388643) (lf 53332488618016) (lf 100067101294636)) (node (lf 10256777031044749778962) (lf 106115691372719) (lf 15906726059) (lf 2064508)) (node (lf 106113677910169) (lf 1794253) (lf 1153060609606910172) (lf 106113677910169)) (node (lf 15637815461) (lf 123709622509769) (lf 3178801) (lf 15637815461))) (node (node (lf 1140957193) (lf 135802505322647) (lf 15772475619) (lf 123157382692916)) (node (lf 88520954929289) (lf 141300197695649) (lf 1135037413527748780) (lf 88520954929289)) (node (lf 11208532131) (lf 8707854109071898083468) (lf 140203773386943) (lf 11208532131)) (node (lf 7315267629) (lf 14832853147) (lf 3244363) (lf 7315267629))) (node (node (lf 1269907) (lf 864792845495992472) (lf 1044961022799544484) (lf 123158187999296)) (node (lf 10537361549) (lf 125907840344261) (lf 2056439) (lf 10537361549)) (node (lf 10773348923200854310916) (lf 14430150867) (lf 3195139) (lf 10773348923200854310916)) (node (lf 7449485359) (lf 123709890977949) (lf 3211631) (lf 7449485359))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22404c8183001d 0x128435d46c5849a 0x13ec12a46c78d6e 0x107415586c98746) (w 0x10441a2441d8176 0x58400746cb8806 0x60c0c8800e8d9b 0x53409e805a8323)) (q (w 0x5360c5824c827b 0x8642cb860b0b7d 0xb3c02d46cf80aa 0x1c2c6858a8da3) (w 0x160430485de8b17 0xd12369c007067a 0x92a36ac3fd080e 0x2ac12a46d78456))) (q (q (w 0x1c2c185808db3 0x15fc30685988b03 0x144a2c1c00700aa 0x1140fc43898712) (w 0x50c0aa805a8db7 0x1b7e087805a8dbb 0x10ea0d6c1650359 0x16342d043f787ee)) (q (w 0x2d4069458d80aa 0x165c305858e8b43 0xe42370c055006a 0x9321fcc37507f2) (w 0x103c2a246e3846e 0x8ec11c800e8dcb 0x1b9e29885128477 0x1ba61fa812d0875)))) (q (q (q (w 0x150a375c52b0a81 0x18342ee46ed881e 0x1bbe02a833d0b32 0x38a378c11901e5) (w 0x3a379c3c902a6 0x128423846f58116 0x5c1ca46f788a6 0x9ec13e86568df3)) (q (w 0x1bf61fa83948df7 0x1a1237fc4d30a81 0xe4a380c64f0442 0x117437a470386ea) (w 0x1c1e15e85648e0b 0x932384c2bd0511 0x9ec362470b8306 0x1bf432d423b8476))) (q (q (w 0x1c3610f805a8d8b 0x1c3e10f81a9038d 0x16c388c2bf04c1 0x3c09f81a7047e) (w 0x1c4e1e3808b01c6 0x81c38ac11100b5 0x69c11f8260840f 0x9a238cc00f0e2f)) (q (w 0x1c4415f82698a0a 0xaec02d47118352 0x7cc1ae804c8e37 0x8ac129471d83e2) (w 0x1c8636b866c8e3f 0x702391c5310511 0x1b5c33541a5834a 0x69c11f82668e4b))))) (q (q (q (q (w 0x1ca6180847e8e4f 0xa22395c7250df5 0x1cbe132872d89fe 0xf241e386c50cbd) (w 0xc6428d83b28d8b 0xa9c39186668e63 0x175a399c2d90532 0x6ac0e245d78c06)) (q (w 0x1cde269847c8e6b 0x16a39cc1850389 0xa34144873b8416 0x914121800e8e7b) (w 0xf240a480e28e7f 0xa3c14986508293 0x1d0e0e881f28e83 0x16a3a2c2930c41))) (q (q (w 0x51c33d47478352 0x1d2e15b82648e93 0x1d360e3815f0391 0x1d3e32d87030cb9) (w 0x1d2607180970e91 0x18a431687130c4d 0x21c16087188e27 0x19ec336871100b6)) (q (w 0x1c4e3898749078e 0x1c66126808d0321 0x9823a4c1910499 0x7c23a8c1a9058e) (w 0x75410d87538302 0x40c043805b001e 0x992081c0e30272 0x75414341398596)))) (q (q (q (w 0x1d56043800f0486 0x197c03f81410e79 0x14c41c686fd0152 0x16a0a0c2990cce) (w 0x1c74087873d8436 0x3c0c081d1051a 0x38c0a0865b0116 0x14c414a863d0d8a)) (q (w 0xa4439f82990cce 0xa34088873a8283 0x6040d241118512 0x1fc02d800f0436) (w 0x38c08881a5821e 0x1c0c31746c58e7e 0x1cee1e383c30c5a 0x18e431185310d8a))) (q (q (w 0x5043128293051e 0x1cce39f87328283 0xa1c38e81170e79 0x1fc007818103a2) (w 0x199c29887330e7e 0xa4414a82990c7a 0x1cce08781108e3b 0x1c7431286d70c4d)) (q (w 0x15520a0c14104ee 0xae4142471d8836 0x1a1c09f805b039e 0x1cfc36281a50a62) (w 0x1a1c2988732834b 0x1bf434f415782ae 0xae414385310d62 0x55c09f805b039e)))))) (q (q (q (q (q (w 0x6941e483c70e7e 0x75437a864482af 0x16c15c82870dfa 0x1bcc09f85310c92) (w 0x55c32086510e7e 0x69615c871a82af 0x193c342822105c6 0x50414f829b02ae)) (q (w 0x17403080630156 0x440148017002a 0x1b161e1874e82af 0x1caa0abc1570cc9) (w 0x5040ab827704fa 0x17403080630156 0x440148017002a 0x16c388862682af))) (q (q (w 0x9f4071813f0dae 0x5c014873b0c52 0x1894055805d002a 0xa4008814102ae) (w 0x18402e8015002e 0x7c20a0c0ab00c6 0x14c408841578436 0x38c07d81030ca2)) (q (w 0x40e14782930e7e 0x1c8438186d70cdd 0x1cba088c3c3078e 0x16c11e80e90592) (w 0x40c088823d0ea2 0x14c429986c28207 0x3fc3a9800e8223 0x86c0e7828d01d6)))) (q (q (q (w 0x19dc31f85310e7e 0xa22379c05b0dae 0x1c6e15382ad0222 0x3c390c1d10519) (w 0x19dc31f85310e7e 0x1bcc07480870dae 0xa3c149810304ee 0x1bce1f983948207)) (q (w 0xa24395c0e900b5 0x1cee39f87550e5f 0x14c439d82a705b1 0x50408186670e9f) (w 0x17403080630156 0x440148017002a 0x3fc0ab805a8ea7 0x12c0f8415781d2))) (q (q (w 0x14dc0b58345036a 0x55c14685070a6a 0xa5c31e818103a2 0x524043800f0ea6) (w 0x2ac0a081030e7e 0xa400b801500ba 0x25c32d41498022 0x197c3a786670de6)) (q (w 0x18c05581030292 0x5c00a805d00c2 0x40e0a080110052 0x52621485170ac9) (w 0x51c34246f38ada 0x9f4392474f81c6 0xa43a7872584ee 0x19f23a7c0ab002a))))) (q (q (q (q (w 0x51c33d87538e06 0x14c429985748eab 0x1cee0d282e70e76 0xb3436847538ea6) (w 0x1c4e36b87128da3 0x3d438987550ea5 0x1d3c1e183c70792 0x5c00a805d0156)) (q (w 0x5439280110052 0x25c36280e28e27 0x1c4c37d8657028e 0x5c01481410206) (w 0x55c14641038156 0x21c00781d10302 0xa3c34a86430a62 0xa44315873f0526))) (q (q (w 0xb8c0e786de8283 0x14c411082870512 0xa7c14d86950c86 0x19e413e873f034a) (w 0x16c074811e82af 0xb9c1718441043e 0x51c13e81a50e76 0x55c315814701c6)) (q (w 0x19640a0867904fa 0x17401480110206 0x1b8a016c0ab005a 0x4411d41038316) (w 0x1464132402d805a 0x1ac414b86488283 0x8ee255868282af 0xcf2220c2c7050d)))) (q (q (q (w 0x135c1a246c58bba 0xac016861e8dbf 0xb618c83b68057 0x992375c56f0dd5) (w 0x23c00747138a3e 0x1cee28385448e4b 0x1102395c1cf0e55 0xb241444441839e)) (q (w 0x110402d82c981d2 0x1d4e1b983b08e9f 0xe8a3aac4f50aa9 0xf8c219475786ea) (w 0x18416c47598232 0x834143475b80c6 0x13b625c84ed0422 0x1d7614483e30ad5))) (q (q (w 0xc6e18f84ab0635 0x160a3afc60d0afd 0x94c05c81a1033e 0x114c23740b984aa) (w 0x15f42ed833c8ec3 0x11ee22d847a8afb 0x16a2edc3810735 0x1d96089876380e2)) (q (w 0xd123b3c3df01e5 0xa223b4c359097e 0x70a3b5c23d056e 0x74c0fb476d8952) (w 0x1dc602581f88edf 0x161e19e85870bc1 0x7022f0c1a704c5 0x9dc132477381be))))))) (q (q (q (q (q (q (w 0x12a423e4775818e 0x1de617783948eef 0x1c0a3bdc2f30729 0x13dc1c9477d85e6) (w 0xfd43bd477f88e2 0x1e0e09980d28f03 0x11b23c2c0c70765 0xdd41c7478788a6)) (q (w 0x177e2ef833c8f13 0x9323c5c0c904cd 0x1e3e0c9878d84f2 0x98a3c8c3750721) (w 0x9bc12647938356 0x1e5e26b87708f2b 0x1523ccc1770ded 0x4a421f45998b32))) (q (q (w 0x89410e805a8f37 0x1e7e05a82548f3b 0x1e8629a85370689 0x92c3d1c4fb0721) (w 0x1e1e17987868f4b 0x1e9e05880ad0b05 0xe423d4c4f30721 0x10419b47ab87e6)) (q (w 0x1ebe282824c8f5b 0x3a3d8c2f30725 0x1ed604987b3810e 0x99c132820f0e29) (w 0xcae1b3832a8e2b 0xe6a3dbc40107d1 0x8ac12b47b98a06 0x1ef614986888f77)))) (q (q (q (w 0x10ca2f2c5e50679 0x1efe1d983b5070a 0x1da2388c2730e21 0x14242a1854107b6) (w 0x145423085128ed3 0x174630485d08f83 0x15ee305857b000d 0xe823e1c5250aa9)) (q (w 0x5aa1bdc37b082e 0x7440f8441783a2 0x74c1a247c58302 0x1f260ca847c8f8f) (w 0xec23e5c4c303b1 0xe923e6c0ab082a 0x5dc35b47cf86ea 0x15a427f85668fa3))) (q (q (w 0x15a601e80748acf 0x1f4e1ba83110749 0x38a3eac22705d9 0x89c38647d7818e) (w 0xb0415f805a8e1b 0x1f6605583a2857f 0xf6e1ed83d90759 0x98a3edc0230151)) (q (w 0x3143a347dd8352 0xb8a3a3c26504c6 0x13cc29d47df856e 0x1240c681f68fc3) (w 0x1f9629a83448fc7 0xa223f3c2bd05d1 0x14ea1efc3dd07be 0x5b427981f90992))))) (q (q (q (q (w 0xfac08287a50722 0xa2c2858284820b 0xa2e301859c850b 0xed22cec27d05c5) (w 0xed23f4c51b0632 0x1f9a1d7c3af0a06 0xa7c31b43b58ae2 0x165c30585ac8ae3)) (q (w 0xe8209bc055026e 0x412191c4390646 0x41634285710442 0x193a2d6c505050d) (w 0x158a082c29d020a 0x14d425c84bf0b5a 0x1f9e0b681f28b5b 0x8f429a81d3050d))) (q (q (w 0xf741ec85648fd7 0x147c065826487bb 0x4ee09d805a8197 0x1fb6113821f05ce) (w 0x7c23f7c27505c5 0x17fa3f8c1070502 0xcf427485dd0c1a 0x17fe1b684488bbb)) (q (w 0x7c23f9c535050d 0x1f92395c1070e56 0x1cfc142828701da 0xa1a3fac04903da) (w 0x14dc14447f783a2 0x3c1a2873f01d6 0x7e40e881d30092 0x1d23fcc1f30ee2)))) (q (q (q (w 0x29c1a2801d06a6 0x7c407680eb097e 0x1fd2395c72b020e 0x1f843d547f58096) (w 0x3ac05347e187e6 0x1fc43fdc1070046 0x1fd439547f1808a 0x324132472b8ff2)) (q (w 0x1fe627c846e8feb 0x81a39ec2230e79 0x1f14007407180e2 0x69402280870126) (w 0xfcc29d42078d0a 0x1a14103859c8a77 0x1ff613a87de840f 0x7023f8c7f10349))) (q (q (w 0x3ac14247ff806e 0x6340c081eb001e 0x91c3f8872b0ff6 0x81c3428105071a) (w 0x81e2bf800683d7 0x15fe28c85330ad5 0x168a0f5c1eb0ae1 0x152395c0070ebe)) (q (w 0x1d7e2d3828b8516 0xe8a3d6c3190f59 0x1f2a3f8c375016a 0x8240d647cb841a) (w 0x15fe165857e835b 0x1d42387c2730e1d 0x8f42204751847a 0x1d8625087608883)))))) (q (q (q (q (q (w 0x1eda3b7c4cf0edd 0x14dc3ae47b78702 0x1d3e11e874e8ebb 0x1a3a3c2770e8d) (w 0x162400345858b0a 0x16262cd8054800f 0x1522cbc59700a9 0x178c19e40558b3e)) (q (w 0x166e30585f2867b 0x81a2cbc60b0b2d 0x183436242078c1a 0x175630485d48b3f) (w 0x16ba2d2c6090b49 0x18242db45af8c12 0x161630185848b6f 0x152003c5f9000d))) (q (q (w 0x17e419e40558bf2 0x164e2e68592867b 0x16aa2d4c5cd0b51 0x17342d945ab8b9a) (w 0x16ee2e685ba8b67 0x172a2e0c5cd0b81 0x14bc3db45cb8b9a 0x178e078800e8b9b)) (q (w 0x125e24b85010935 0xa3224dc22b04a9 0x3a414245f38486 0x1cb22fcc1a500b6) (w 0x8942fc46038a0a 0x14cc384421d843a 0x182601b8074844b 0xb2c305c533050d)))) (q (q (q (w 0x178c144460d847a 0x3bc3b546c58a6e 0x8bc2c040ef8a6e 0x14dc3b54709845a) (w 0x116c289472d81da 0x1fee29b83e88f6f 0xd121c1c3830735 0x1672400c1d10fe6)) (q (w 0x7022cec2b70442 0xb1c02d803d0446 0x14041338263018a 0x7440c081a702d6) (w 0x15742244803847a 0x16342fd444f889e 0x201e02281f0900b 0xeb23a9c4150ea5))) (q (q (w 0x181427443ad8a1a 0xde41c8480980aa 0xde4056807c9017 0x106420f86ee80fb) (w 0x16242ea8314901b 0xd9c1b1880c901f 0xfb41f885e49023 0x20561fa83909027)) (q (w 0xd1240bc4b909d5 0x162240cc4d1099a 0x30240dc2af0562 0xdd440a481d883e) (w 0x14b42668544903f 0xddc1f683909043 0x14fe264853e9047 0x30239dc73b0901))))) (q (q (q (q (w 0x1cae1ba83790e56 0xe42412c41b0181 0x34a1ebc37707ae 0x1082413c123021a) (w 0x134c2a245f58bea 0x20ae2b786c09053 0x15cc357482d8d0a 0xe441a683fa8ae7)) (q (w 0x17dc21083750e06 0xf5c2cb828b0bda 0x161c2f883fa8bdb 0xe441a683928b0f) (w 0x172600385c88be3 0xe52417c4d30d6d 0x1aba418c34b0692 0xfb421d48338ada))) (q (q (w 0x20de0ff8552906b 0x23441cc09f001d 0x161e2f885869077 0x34a41ec3d70722) (w 0x9b4126483f824e 0xacc2cc426d846a 0x13441a24841856a 0x10542aa48438d6e)) (q (w 0xb628d802c908b 0x18c2423c3bf0895 0xb0c0a048499076 0x212e27285528283) (w 0x17f2426c463098d 0x10a4423433d867a 0x42c086843a8bfb 0x4361bc83928217)))) (q (q (q (w 0x1542423c8390c4d 0xab42aa484f8836 0x8c4119820690a3 0x2cc057858290a7) (w 0x8fc120800e815f 0x160e0eb816a8167 0x9c611a827104cd 0x177a42ac4f50aa5)) (q (w 0x216618988578baa 0x9523a5c23d0e95 0x76242dc22b055a 0x3ac144485d82ca) (w 0x90c3fb485f848a 0x218642f800f0fef 0x2172431c17b0495 0x174c189485d8412))) (q (q (w 0xdd41bc848f040e 0x126622c84988627 0x1f52432c12901a5 0x13cc38e47d58296) (w 0x13ec1d148678746 0x144a434c0b50f3e 0x84c0e0445f88be 0x14a4377486b8052)) (q (w 0x21be3aa825290db 0x21b2438c3750741 0x1654021486d8a4e 0x47406540438b2e) (w 0xebc1d987bf0a22 0x1656177846c875f 0x71600e80230389 0x13f2377c2b10ddd)))))))) (q (q (q (q (q (q (q (w 0x2d43e947098e12 0x1f4e27d83a48f7f 0x4cc439c3f30875 0x194030843c90eb) (w 0x4ee0a5813a80c3 0x38a0a5c1730b01 0x1cd243bc277018a 0x106421d473584ee)) (q (w 0x13dc23643ef87de 0x83c0b548798726 0x21141f4420f8416 0x1d8a1f4c37309e6) (w 0x13c42a84763821e 0x21ee188841b0916 0xa22130c26904c1 0x9043c54269846e))) (q (q (w 0xa7c14886868f17 0x7600e80e290fb 0x1552067c115019d 0x21042cc8115883e) (w 0x220625f81d890ff 0x762441c2b705c9 0x24400748858416 0x22262708496910f)) (q (w 0x1c2a134c53104d1 0x6540e4470b8472 0x139c2a9403b8076 0x20c067488b855e) (w 0x33e11f85e08107 0x88c01b818d0391 0x8fe1c58512806f 0x98a2f0c5250aa1)))) (q (q (q (w 0xe8208dc2670236 0x223620d871d09e6 0xbc617882f50da5 0x10fa17ac3670879) (w 0xeda1b3c367026a 0xb92447c3870192 0xb1c13147ed8fda 0x16a163c23d0352)) (q (w 0x1262448c2bf0196 0x10341a244998952 0x1cec22d88938802 0x11ea182c3050902) (w 0x106442c447b895a 0x147c04148598836 0x1ffe0c687fe912b 0x225e15b823d04c5))) (q (q (w 0x76244cc4d303f1 0x2214146489b8572 0x3400483430d8a 0x762078c0f1048a) (w 0x1b1615c828d02c2 0x47608e83e10865 0xa321f0c0b510c9 0xa3c329488583a6)) (q (w 0x217c3668286913b 0x193a366c4ff0a0a 0x133c36f489f905e 0x223e28f888e9143) (w 0x1cca3c5c51f0f15 0x2284327473380ae 0x160e12185829147 0xea3c2c51f0f09))))) (q (q (q (q (w 0x128c3c3403b895a 0x1e1e11187fe8947 0x1f2078c53701e1 0x90c400407d8466) (w 0x200613b88028fff 0x137a189c4f70625 0x160a26cc4d90682 0x3b43fd44df88c6)) (q (w 0x11840c084168b07 0x19406c44178486 0x1fce25f87f28ff7 0x200e29b80ed0511) (w 0x17ca452c1cf03e1 0x80c2a845f38a6a 0x1240fc42038aaa 0x22a60768106914f))) (q (q (w 0x129c43cc2f310f1 0x22b60eb85f29157 0x11740c281b902d5 0x211e04688468373) (w 0x150a245c8590915 0x22be20588598a62 0x182a15cc2b90509 0x12b4183460b857a)) (q (w 0x14341c0848108fa 0x14dc39f872088fb 0x14bc2a2472181da 0xd642a148b189a6) (w 0x7bc26348b38a82 0x1d3c168820f0422 0x118c2f98535022e 0x1141a281a50da2)))) (q (q (q (w 0x2c39082430096 0x1d1430941ef83a2 0x8ac3cf420f8266 0x83e10782d88c27) (w 0x1f1245ac5310dd9 0x22e607488b78e7a 0x1c8402581ef0ffd 0xa4c33541ef8016)) (q (w 0x7bc0c081f68fff 0x228435f48bb83a2 0x22ee00587211176 0x94a3e6c7cd0aa9) (w 0xd6408348bd89f2 0x230627a8252917f 0x7bc1a288b90be5 0x17ce005872103a2))) (q (q (w 0x7440f788b90509 0x7dc07488be8e43 0x1f140388181116e 0x17cc0e881ef0e42) (w 0x7de149866483df 0x17ce08d82c700b5 0x1c863ea81a50fd9 0x1c2a108c21109dd)) (q (w 0x100c1a247c584f2 0x8ac15682528fab 0x22e61378102916f 0x229a1cfc39f091d) (w 0x4d42c648a7831a 0x15f42df8218917f 0xeb61d6849c8b7f 0xe9a461c5310a81)))))) (q (q (q (q (q (w 0x106c37448c58156 0x23262988544918f 0x78a465c41b0ead 0x51c17148cd8992) (w 0x225413048cf84ea 0x1b14144489584c6 0x234618883a08d8b 0x234e00385b102f9)) (q (w 0x1dd246ac22103d5 0x99a3bac51f047a 0xd2c21e48d7847a 0x227c35f434b8876) (w 0x236e1c2858291b3 0x941cd48dd87fe 0x1ef63de86c291bf 0x21f431c82930c51))) (q (q (w 0x1a1c14e864090fb 0x90c3e048e18e82 0x1ffc33b48e38a66 0x66c15382608fff) (w 0x4e611e813891cb 0x9aa376c56f0dd9 0x1a4a473c2cb047a 0x1202474c6b7094e)) (q (w 0xa4c34f48eb899a 0xc6c24a48ed8cf6 0x25c31d431b893a 0x185a24ac6890522) (w 0xc3c44447458e8a 0x8c0e048898336 0x7601c801d00e2 0x1ce201cc4310ad5)))) (q (q (q (w 0xbfc23f4739834e 0x1cde0c7873685ff 0x4fe0a8813f00b5 0x982477c53310bd) (w 0x81a478c2770356 0x29400748f382e6 0x117a47bc09111eb 0xe042c1445f8a5a)) (q (w 0x23ee049800e91f3 0x80e10185dd0aa1 0x231e35288c70c65 0x18f247ec1250875) (w 0x1d063a08667052e 0x23b2219c433076d 0x15dc2a148ff812e 0xe5c22f83449203))) (q (q (w 0xe5e4808401081a 0x208c2f885270bbd 0x240e1ba82d70e3a 0xac427e822f0179) (w 0x149c427871d096a 0x10ec1a583ed0b3e 0x17642ea85a91206 0x1d5c1d083150ba6)) (q (w 0xa3c323841b06ea 0xc541a48856817b 0x1e2421c85270a52 0x12d620d871d111a) (w 0x167a2ecc41b10e1 0x215e21d834b07da 0x1ac4298823d072d 0xbd21cbc51d0526))))) (q (q (q (q (w 0x31c46b412b8256 0xbd613b81ab0a3a 0x88c059811b00b5 0x1cd40e3818d0436) (w 0xc8402084ab017a 0x93c068838d0796 0x9dc0d5851d0906 0x1cd40c6800e817b)) (q (w 0x235c02084ab0186 0x14741e58645082e 0x22d208dc2770356 0xbd408d88ff0aee) (w 0x2f617a80bd051e 0x46e0618787001d 0x14c446b84170e9e 0xa3c05e87bd0ca6))) (q (q (w 0x2f613b81ab0a3a 0x1384131850f0635 0x147438e8551054e 0x235a0e3c41b0356) (w 0x106c0e384f30fb2 0x2f605e8664838f 0x235c20b811b0be5 0xa441478623047a)) (q (w 0x46e13b81ab0a3a 0x3a05ec0bd0cca 0x1d3c25580c3006e 0xf2c29888d7082e) (w 0xe5c35882f50c92 0x6ac28e8293051e 0x46c05e865f04ee 0xde34280bd0cbe)))) (q (q (q (w 0x22404cc099001d 0x1aac465869e817b 0x6ac06e82708237 0x189201bc51d006e) (w 0x15dc37f4271852a 0xe5e2d2881a85eb 0x240220bc5f110d9 0xa44317455189fe)) (q (w 0x18aa37fc65d0be7 0x13f239ac6350622 0x10ea3ecc84f090e 0x4da45ac7c305ae) (w 0xfcc45a413780d2 0x232e18885d8916b 0x147c13381a7001d 0x23fe0438093047a))) (q (q (w 0xa4431a490384ee 0x2032482c6630c6b 0x20362a9888b09c6 0xdcc2798845076d) (w 0x241e2988900908b 0x242e1c8890987d6 0x994153831d108a 0x9dc1e580c70a3e)) (q (w 0x211611e838d006e 0x149c29484e70b7d 0x155c16c834b051e 0x16fe20d86250aaa) (w 0x1bfc20d86e90c6d 0x9dc13381a70f6a 0x99e422823d0786 0x2402486c75100b5))))))) (q (q (q (q (q (q (w 0x13cc1c8890f87d6 0x1542488c4ff0aaa 0x141412e82890202 0x106c354491389fe) (w 0x99c1e18911122b 0x244c1304911908a 0x99c48882a704ee 0x244e03582d89223)) (q (w 0x10ec21e83f50b7e 0x139c20b45bf8836 0x49409a85550aae 0x105e1ba841b0b7e) (w 0x106c21d83eb0aa1 0x105c16b85bf8dfe 0xdc48886ff120a 0x99e13388450786))) (q (q (w 0x105e48a87570d51 0x21f2133c0dd04cd 0x69c3e186670f6a 0x9dc3ba88d7054e) (w 0xf2c13380c70a3e 0xa643334845871a 0x245643e86251223 0x1054447800f0126)) (q (w 0x147c0638727108a 0x9dc01b831d0796 0x1afa422c267071a 0x1ed438b82a70f86) (w 0xa4c31c47c384ee 0xa4448849178c4a 0xa4c3554911922e 0x2ac3ab49178cba)))) (q (q (q (w 0x244448b841b0f86 0x99e13388450786 0x1f0e48180970795 0xef432d82910c59) (w 0x4ac1a586ee908b 0x138c273888d06f6 0xc44252812d10f6 0x4ae32c86250cba)) (q (w 0x4ac1bdc2910c6d 0x1bbe13387c3108a 0x198c34d80970c69 0x1bbe13380370dde) (w 0x1f0c20d88450dfd 0x1a72377c2670dde 0x99e13386ef078e 0xe9c377c2910e69))) (q (q (w 0x17ce482812b0be6 0x1a5206ec0dd04cd 0x1c5c3da42678526 0x37606e86848e2f) (w 0x13dc2aa88e5091d 0x262247c3a109e6 0xf2a3e1c415111e 0x1c2c05e4845813a)) (q (w 0x18e243dc277017b 0x372447c6e9116a 0x1a6206ec6af10f6 0x232c32d487b918e) (w 0x22d2463c65d0cb2 0x23fc31d48b58836 0x31c13b86690522 0x18ec3e186e89197))))) (q (q (q (q (w 0x1a8418e88cb012a 0x31c1de83c30e4e 0x1f0e35982770a3e 0x200600788011139) (w 0xfac36181111201 0x1ab41ba83910f56 0x1a2435980370f86 0x25c350411181ba)) (q (w 0x1b0c148863a8d87 0x44606e86890222 0xdd404a88150c75 0x19a442283c70d42) (w 0x1f0c35686b30222 0xde06e80370d12 0x10f206ec4191069 0x1ac21e41119226))) (q (q (w 0x3c0b386e68d87 0x147c063837f11ae 0x47414447c3847a 0xdd41918788823b) (w 0x21161f2838a906b 0xeba44ec1ef001d 0x231424743af818e 0x18b439a85d8891f)) (q (w 0x15042018818918b 0x15dc465c5310a86 0x1294188848e91af 0x1a9435a868f0836) (w 0xdc18e83af11ae 0x1ce447d468f84ee 0x9dc0208087095a 0x31c39388fa8d6b)))) (q (q (q (w 0x2ac20b48e584ee 0x25c0718699082f 0x14c4164805b028a 0x1ad4472823d058e) (w 0xdc3478041010e 0xa44462468f84ee 0x1ad637f8905118e 0x99415386ef1119)) (q (w 0x8f420d85f30156 0x4ac33145f384ee 0x1bfc2f9812b8836 0x9dc01b831d075e) (w 0x11e404085128ddf 0xec0e4833b0152 0x1dd438a807100e6 0x31c071823d0a62))) (q (q (w 0x2a625682770082 0x6a41d887650075 0x99413085110166 0x9dc02080c701c6) (w 0xec04587c28677 0x38c19d80710152 0xee13b8041018e 0x1c631982910cc1)) (q (w 0x1c5201dc0370076 0x2cc06180e300e6 0xce419b8303001e 0x10413b84ad0e72) (w 0x1bbc01d831f00e2 0x1dfa01dc0370d1e 0x191c25282f302ee 0x1ce34686a70d2e)))))) (q (q (q (q (q (w 0xa9c039841b10cd 0x2ac44e800f019e 0x51404380e30126 0x14c4164805b007a) (w 0x1ce13b823d058e 0x1284188841b091d 0x2a633186590cba 0x191a039c27700e6)) (q (w 0x1ca19cc6a70f32 0xdc18e83af012e 0x1bfa039c2770076 0xebc05480730be6) (w 0xec13b8037063a 0x51420b80e28077 0xb1c29882c900b6 0x9dc0208697047a))) (q (q (w 0x2ac3ab869c80e7 0x16c0a280e30677 0x8f416385310592 0x1cc20d82770082) (w 0xdc04388e5012e 0xee332837b0076 0xd1426685770a81 0x1a9448084030822)) (q (w 0xe9c188868a80e7 0xb2448642c78eae 0x38c0a284ff0a0a 0x2ac0a2c277006e) (w 0x13fc039841b058e 0x36c3a843af8a3e 0x141413b82c900b6 0xebc06dc03d09fe)))) (q (q (q (w 0x106c4878834875f 0xebc34d86a70d22 0x25c01d851f09fe 0x1f2439c800e875f) (w 0x1a6407684ad1032 0x2ac12f87570c06 0x1040438501028a 0x13fc039841b04ee)) (q (w 0xec1d780970a3e 0x97e0f787b480e7 0x1a3434b82f30672 0x2a628f82770152) (w 0xb1c05580db0289 0x1a42054c0a90836 0x2a434d86a70efa 0x147c35440a98a3e))) (q (q (w 0x10419d814481b7 0x1cc05480db0836 0x16fa039c03b012e 0x3c06180e30242) (w 0x12b419b87390606 0xdc43d86b50082 0xec28f831f04ee 0x147c37f40a980e6)) (q (w 0x1cd4252848e81b7 0x36c20d82910c56 0x19720a2c63504ee 0x51628f81450256) (w 0xb1e18084ad066d 0x2a40a2804100e2 0xec28f831f006e 0x10416340a980e6))))) (q (q (q (q (w 0x1cc06d803a828b 0x15dc29f846c81b7 0xd841f5833505de 0x4b4020843d0876) (w 0x189409584530942 0x36c20d837b0cc6 0x147c18f84ff006e 0xee05480730076)) (q (w 0x23c4393801d001d 0x147413b80c70f16 0x71c354401d8356 0x740d5851d04ee) (w 0x7634280370076 0xde045809b001d 0x245400e825f0e81 0x192200ec685003a))) (q (q (w 0x19fc147803b84be 0x19fa039c01d0cbe 0x197c03986310522 0x1c9c04c401d803a) (w 0x22411a874880e7 0x1ca00ec277003a 0x2002039c277018e 0xa4431d80870126)) (q (w 0x19a204cc01d0d12 0x147c03940a9812a 0x1cc3c886ac80e7 0x1acc054863b07ea) (w 0x7404c86690112 0x226197831c80e7 0x1ce00e80730d41 0x1cc04e84950cd1)))) (q (q (q (w 0x1534246401d803a 0xbcc321407389fa 0x202c10340998c96 0x155c29388088153) (w 0xfc42cf40db90a2 0x149c29484b50ba6 0x4ae2ec871d062a 0x154c10085b70345)) (q (w 0x115422b88bd0bbe 0x11c41a783ed09e2 0x71e17984730ef6 0x1b9a033c0670d85) (w 0xd241c742c7846e 0x10ec09b84388603 0xc0e4838686826f 0x22fa197c6f7038d))) (q (q (w 0xcf42654337824a 0xce63b086f705ee 0x1cc43ac85110239 0x13841d6411d8fd2) (w 0x13d43aa8553082a 0x146c12c82550336 0x6240cc800e8677 0x666055833a8313)) (q (w 0xbc219dc3190fd2 0x1fe42a984710966 0x13d427c82310466 0xd2419b85e4867b) (w 0xfac21c843b071e 0x14a412989010402 0x155c29184f30a4e 0xd3e15685550eaa))))))))) (q (q (q (q (q (q (q (q (w 0xeb6293854b0915 0x4d41d7c21705b1 0x2034271833907db 0xbcc17b83ad0aa6) (w 0x114c25084190dee 0x105e0c387428673 0x94a22bc06b0d9d 0x115c0fe81ff10aa)) (q (w 0xfcc1814471883e 0x1dbc1a2430387d6 0x100c2088049032e 0xd120cbc5311052) (w 0x11ce12280eb110a 0x1c7c2ec88890aad 0x45e08b80f288f3 0x13f445b81a110d9))) (q (q (w 0xde405f448b8456 0xc640cc448f86ea 0xd942c641998e62 0xd9627485dd0c0e) (w 0x155c21e82010912 0x14a4129841d0742 0x214427a84f30a4e 0xa3224ac41b055a)) (q (w 0x100408bc287022e 0x14c4121890103a2 0x12d6314829b0c82 0x21f2265c7cd0935) (w 0xa3c33544cd812e 0x14fe13d80bc8a03 0x1ed210dc21b1149 0x189c31f854b9176)))) (q (q (q (w 0x19ac29c82910a02 0x14fc32a4501803a 0xcba280c01d0a02 0x235c311432f894e) (w 0x18a22a6c6410522 0x1b5a2dbc29b11ae 0x16dc34085bf82ee 0x11e424486828b6f)) (q (w 0x11e620d871f0aae 0x155c23c84890475 0x16da11dc41b0e3e 0x174e280864f051e) (w 0x151a2efc28f0c89 0x2a42d145f38aee 0x42c1ca80bf0036 0x56c2f983eb1016))) (q (q (w 0x22dc42d84d30dae 0x16243ad832a8153 0x175c0ce819f062e 0x168c2d385a5040e) (w 0x17044094317817e 0x214416c85270432 0x14420f81250216 0x496156831700a6)) (q (w 0x1c25385b102fd 0x1eca18bc15b024a 0x5ec038832b9176 0x162612385390022) (w 0xbcc03888bb11f5 0xc5c03b83790726 0x216c0ed824701a2 0x152c3154317916e))))) (q (q (q (q (w 0x2a436b8589062e 0x174c29c80d10522 0xc5e1e1839d0a02 0xd3e054841b069d) (w 0x4ac20e81350171 0x152c37f40b9892a 0x2e412385390b63 0x3441a786d70b12)) (q (w 0x1404156822b0ba6 0x2e618b83cb0642 0x10441a2852d05e9 0xbd626985f30806) (w 0x134c18bc5771185 0x21fc2938812869f 0x2fc02980510216 0x162c2c282070b4e))) (q (q (w 0x7e638081f88b0b 0x128c00784c90092 0xacc0d188bb010e 0x16142dc849b04ae) (w 0x5ec314810d000e 0x1a04179878102e6 0x19e4125816d069e 0x14e4068839d0786)) (q (w 0x18a2003c1db0456 0x1c33e881f0a96 0x174c28085390172 0xa442a5862c800f) (w 0x14e42e980070cf6 0x95427d890a800f 0x80414540b9855a 0x13cc24785530b4e)))) (q (q (q (w 0x85c32144a38722 0xd9e09a836705b2 0xd9c25187a304a5 0x20621b3c2ad0216) (w 0xfac48085f30a5e 0x2e606880b906ce 0xcf2138c2710c79 0xcf632c8661094e)) (q (w 0x129c17981e108d9 0x18f432c8661067a 0x9543aa841909f2 0x16120f0c095055a) (w 0xcbc0b88179021a 0x18f432c866105e6 0xab406881e1012a 0x14fc13841e1873a))) (q (q (w 0x1c1e180b903c2 0x122412940b98a02 0x4ac2ec85570eaa 0x18ba095c2ad0836) (w 0x19743238095052a 0x2e41e583210256 0xcaa05cc501000e 0x2e404981e18a72)) (q (w 0xb64238843e84e3 0x189409683f50dd2 0x2e40ed800704e2 0x40a138c501055a) (w 0x2e605c827104f6 0x2f637d80bd0cad 0x196a05cc0070172 0x1e00380b90a7e)))))) (q (q (q (q (q (w 0x49205cc28f0a99 0x129c086832f02f6 0xa3c32580990c86 0xab445b885b0172) (w 0xd143bc847a8173 0x14f41f584030822 0x188c29888cb1202 0xeb40884125851e)) (q (w 0x17c424584fd026a 0x218c2c28379016e 0x19342508453033e 0xa3c3258531023a) (w 0x34405c8321024a 0x22dc148822b000e 0x140442d80ab055a 0x162436b40b7873a))) (q (q (w 0xb64035843e8173 0x674145806b826a 0x42c05f85850b4e 0xab445b885b1016) (w 0x142429184ca8217 0x42c1f585511202 0x34405b80a90172 0xe7428082ad000e)) (q (w 0xb6403382188153 0x19e40985c1066e 0x4d4188820101b5 0x4ac20e85d90aae) (w 0x2de156841b092a 0xa3c05b85b10c8d 0x140429c88b70152 0x2fc0ce875e8153)))) (q (q (q (w 0x7f422b40b98b0a 0x10fc0ff845681b7 0x107c47e410b85b2 0x94c25182548223) (w 0x34408887a3023b 0x496156863d07da 0x492095c33b0cc5 0x2dc43741259212)) (q (w 0x10fa05bc2ad0836 0x47206dc2d901b6 0x476156806b0222 0x1d4c27e41358f46) (w 0x676293845510a2 0x14e029841f00cd 0x19e2ab820100cd 0x19c20a83390255))) (q (q (w 0x5f41c982f30cb2 0x2fc24780050002 0x204c2d485b300a6 0x94c12a80ab033a) (w 0xa92000c65d055a 0x8cc0f080110b92 0xbd433080010462 0xfac1fa85510c4a)) (q (w 0x2dc09281db026a 0x1c29c80d10152 0x92a000c53f0a02 0x204a003c22b02b6) (w 0x13f429382a30b96 0x202c08686d708d2 0x1a04431858506f2 0x8ac29c862905ea))))) (q (q (q (q (w 0x6c2c240538c82 0xfd440586d70dfa 0x3442db800700a6 0x68a003c49b0e3e) (w 0x16ec0e3805382b6 0x4dc25488130d02 0x80433c849f0d06 0x8ec23c84890a4e)) (q (w 0x176438e80bb0aae 0x126c003841b103e 0x18a2003c0d10e3e 0x18a442f800f0126) (w 0x12da033c5310fee 0x16d40e681a309c6 0x81c12b85e50b7a 0x11ac2c2858b0b02))) (q (q (w 0xd3c340817305ee 0xe4400d84f309ee 0x202c36b86fd1046 0x16dc320806707ea) (w 0xacc153822b01a2 0x19e0008501000e 0x106c40f8303026d 0x1c15a82b300ce)) (q (w 0x2f4000850101a2 0x152c2ef40018002 0x14e432d82910c5a 0x6000867b0a7e) (w 0x1e14980950ca9 0x188a033c0950e81 0x19e0338639052e 0x191a054c25f0c49)))) (q (q (q (w 0x7e205fc6ab052e 0x3c086c049031a 0xa7426481ef010e 0x1494314853b11c2) (w 0x4d2043c0bd0d0e 0x2f2092c3f501a2 0xa5c31f40bd853e 0x1e00386768257)) (q (w 0x19dc00382990c4d 0x25431c40078cd6 0x5f612f887c826f 0x1eac1f984fb0239) (w 0x19c0be80a9026e 0x1c092800701a2 0x1a1c05e8086800f 0x1e000801d000e))) (q (q (w 0x18b414980950cb5 0x1c33d869f0532 0x133c18b40018002 0x14c4003c9011126) (w 0xa4414780970c46 0x1c31e401d8002 0x25c31282950a62 0x1e000801d013a)) (q (w 0x189200ec001099a 0x743338299012e 0x404e8001000e 0x7cc111804c800f) (w 0x7626781d30ede 0x22c04d84b5001d 0x19e100886c809b 0x1c00080970099))))))) (q (q (q (q (q (q (w 0x1c0008657099a 0x116c47540018a7e 0xa3c01d8630800f 0xee000867f0522) (w 0x401d853f0cbd 0xa3c2a586528003 0xa4431d85390d12 0x1c1201dc0010d12)) (q (w 0x14fc334404d8136 0xee000803b010f 0x401d87bd010d 0x540b9872a8003) (w 0x3643c187a50722 0xee308864b0266 0x3c26781d30fc5 0x10442018473068a))) (q (q (w 0x240429c88bb0a62 0x446b803b0a62 0x7d201dc111051e 0x100c1a287c7099e) (w 0x88c02289010822 0xec322844100b6 0x14c4147823d0592 0x1cac0b986728077)) (q (w 0x1e941c888d7002a 0x19b409980d90f06 0x4088803b0c2a 0x187443180b88077) (w 0x44406d40878456 0x2dc46b80868153 0x2a409986191016 0xab445b885b00d6)))) (q (q (q (w 0xa3c00081110076 0x14441280608077 0x81c2c885a3006a 0x8bc3d8839305f2) (w 0x167a028c4fb045a 0x11a42c884fd0a4e 0x21e3d88393006a 0x21c27981150e55)) (q (w 0x4cc3c180d90eb6 0x2a6125817310c6 0x11a4030854f09f9 0xac43958393010e) (w 0x218c12581730152 0x4cc3c180d900a2 0x10f42ec881c810f 0x173c17d8327064a))) (q (q (w 0x5c103857b0b46 0x13ec116822f0726 0x2de26985f28153 0x241201dc9090075) (w 0x18ac370802d1116 0x19419384150dfe 0xe5400a837309e6 0xe4421f843b0f22)) (q (w 0x4cc06c81110f4a 0x91c31687830156 0x56c0fe87a68173 0xb643ad8863017b) (w 0xab411588b70dae 0xfc405b8071010e 0x1e0c06e80b907d6 0x18b4311813301b2))))) (q (q (q (q (w 0xa44147803b0c1e 0x2a201dc001048e 0x21ac16c405180a2 0x149c41e407181b2) (w 0xec35740a989e6 0x2de08585528077 0x2e610385910069 0x1e9412583f100a1)) (q (w 0x4cc06c87830dae 0x44427980b680a3 0x42e09980db8722 0x4563a788d90db5) (w 0x4543d084d50ee1 0x42c1f880870d72 0xa3c123820f0426 0xa4c33b816d1046))) (q (q (w 0xc9c03286e08217 0x45600a8395087e 0x574060837509f9 0x16942d7817f000a) (w 0xabc158881b10da 0x1e8425682fe800b 0xc43a782670a0e 0x21c35c800500ba)) (q (w 0xac4157811507e2 0x1e0c14786770216 0x54124816d1046 0x4cc06c829300a2) (w 0x83c3ad80bc800b 0x5400282ad04a6 0x1e0c06c80510492 0x21f447086b10266)))) (q (q (q (w 0x91c00087450526 0x1601d88ed0076 0x104401dc4d70a89 0x21e089858280a3) (w 0x22a205ec3df0825 0x74c0f9410b8806 0x22cc05e4113899e 0xa6431840bd8a86)) (q (w 0x47603080d6822b 0xda401a85930bd5 0x3640328831064e 0x1512092c395087e) (w 0x14342413789a2 0x576000861e800b 0x236a0bec70b1075 0x5c092417f8806))) (q (q (w 0xfd437e80d9033b 0x7360028664838f 0x661ca80190249 0x167c2cb85271095) (w 0x7861b485e90bce 0x14a415285cb0bc9 0x20dc36741f98a4e 0x20c40f0421983f2)) (q (w 0x4cc21f811101ba 0x14e40fc422d80d6 0x13cc18081f8845f 0x4cc21f8111016e) (w 0x12c442185408463 0x20443bd853102fe 0x8c410a86a9045a 0x10ec21f84150836)))))) (q (q (q (q (q (w 0x4cc16c80f50a72 0x8ee1f58858845b 0x5740028577045a 0x36419381e0845b) (w 0x10fc03586fd1062 0x4cc06e82310222 0x3761fa863680d7 0x1ac0f0c2950c6d)) (q (w 0x57429c800501ba 0x171c15240dd845a 0x1941cb422d8516 0x106c06980d90182) (w 0x4cc405843b087e 0x374118c2b1055a 0x115417d424982ba 0x1ec1bc84fd0726))) (q (q (w 0x184015841b0182 0x34c06c88130062 0x17142e585d10b4a 0xfc415682a5045e) (w 0xabc12483f5045a 0x57409980dd0562 0x362015c0050a72 0x3043c1407b80c6)) (q (w 0x306156881b0b4a 0xa1c2a281cb1199 0x10a116c531046e 0x36411680138026) (w 0xfac15782b1054e 0x10e09983f107ea 0x10c06c805f0459 0xb541f582a70266)))) (q (q (q (w 0x5740e6802b0492 0x1be406c402b81ba 0x3760fe86ce8087 0x67606c819d0729) (w 0x18c4116c1ef1091 0xac0e68649045f 0x99e2c387a88493 0x9c6137870b1091)) (q (w 0x5c42884f30725 0x56405887a70bda 0x85c42480d901a6 0xab429c82d9042a) (w 0x19c2ab42178ce2 0x13cc05482530be2 0x13ec41e406789ea 0x17b410084e504a6))) (q (q (w 0x48c03385530aaa 0xab4033c217025e 0x14e412482710ce2 0x2a6015815d039a) (w 0x154c21082011009 0x2c442882530eb6 0xddc45c8671055a 0xe443d4879109f6)) (q (w 0x34c06c890107d6 0x192210bc531024e 0x7340548217052a 0x4da015c02b02ba) (w 0x44405b40a98822 0x1ac1f881f8816f 0x7bc41d41118a4a 0x184414c860f026f))))) (q (q (q (q (w 0x8620fcc62102bb 0x155416c841f00f6 0x1ac1fa83f10222 0xfcc05b406b8266) (w 0x7e4099806b0a4a 0x44614b862080f7 0x1ee03d82970d7d 0x8c41fa81370c71)) (q (w 0xac406042198ca2 0x4cc21f87fb1016 0x7e410c83f3116a 0x99405587828183) (w 0x7e613782350a3e 0x9943d780230d99 0x46c20d80ab111e 0x8d413781f90d56))) (q (q (w 0x30408882970cee 0x199403d82a7055a 0xe3400080050056 0x1b8a03dc54905a6) (w 0xa5c05b40c182da 0x46e060807a816f 0xb4c000811102b9 0x211a088c5390a92)) (q (w 0x57631f862703de 0xa5c14c82ad04de 0x44409980b70236 0x2de0fb83f30a4a) (w 0xb4c000826f0c29 0x46e13786768223 0x5448781330249 0x4cc08d853101b2)))) (q (q (q (w 0x2dc06082ad0222 0x446169854900f6 0x36a0fcc01b0729 0x36e09683f5052a) (w 0x9bc30a89090269 0x188406d860f02fa 0x15240008111016e 0x77416c40db85a6)) (q (w 0x44406d806b0266 0xe34002807b016e 0x732035c54905a6 0x1ac2a482d3071a) (w 0x1ee097859880d7 0x192414c822d0229 0xb4c1c680050cbe 0x1b3a05bc06b0a92))) (q (q (w 0x85c11740db83fe 0x186c32480b70d62 0xe34002865f0002 0x2de035854905a6) (w 0xaa088c29904e1 0x9bc08886b10182 0x1432f82ad0ce2 0x1ac2a482d3071a)) (q (w 0x44614b80b68183 0x19c208ac2950c61 0x3d4371826f00ce 0x1ac4015816d022a) (w 0xe34002865f0222 0x430d80b70182 0x603582d30a92 0xcd2002c51d0f25)))))))) (q (q (q (q (q (q (q (w 0x1f94239402b86c2 0x1ae1ff840900cf 0x1ea05bc13d020d 0x1cfc1c4407b8246) (w 0x193a060c537001e 0xa6431b8297026e 0x14a427982668223 0x147413141158a4e)) (q (w 0x1afc08881f68247 0x4d64298254825b 0x23620e6c4590e6d 0x146409c41dd88ce) (w 0x7fe28c88e68273 0xb2210bc4031161 0xcfc23e4219847a 0x8be1e187ac845b))) (q (q (w 0x72009c05f0025 0x149408a401d8682 0x8c629586ec822b 0x732117c4ab045d) (w 0x7c00e41cd8952 0x214422401d8ede 0x98e212817e8493 0x1c4a133c8550f3d)) (q (w 0x1fc007427184de 0x9343858023055f 0xac611b826904de 0xb26262816908c9) (w 0x1c2c0648023001d 0x3261378271049a 0x9c628e81ab04d5 0xbd604780a1001d)))) (q (q (q (w 0x1ca2013c027001d 0x221a026c4ad009a 0x1f4c3cf42f791be 0x12c05b42ff816a) (w 0xc0e29a87b68603 0xc5e11e81930f29 0xa32135c85d04d5 0x1e4069432b897e)) (q (w 0x143423082f680f3 0x3c0c3864e865f 0xcde20d8868830f 0x1e9a19cc16d0225) (w 0x94c12a81a1033e 0x167c2fa8202833f 0x95614886648407 0x206219dc53f0cc9))) (q (q (w 0x102c298854504c6 0xcf620588c884c7 0xa441478637113e 0x4bc192880e8683) (w 0x34c06a84e509c6 0x99c05a8827107a 0x1c0c15687f105fe 0xc5c354867506ea)) (q (w 0x14e421b863704c6 0x423383410cca 0x99e1fe834484c7 0x193c464801d0da9) (w 0x98c07a8295113e 0x41a086650326 0x8042f6401d88ce 0x4b2131c5530aaa))))) (q (q (q (q (w 0x82c05b401d803a 0x304401828d0092 0x7bc28685110a06 0x17ba060c53701da) (w 0xbe41fd84550e12 0xe4c1c885f1107a 0xc5e1ea855507d2 0x3ac007873d114d)) (q (w 0x18da1a0c1ef01d2 0x8f433a433d867a 0xc5c15382ad0e46 0x102c19e88a101da) (w 0x1adc31b864f022a 0x14e42988665051e 0x740008437025a 0x14d4442425584aa))) (q (q (w 0x36e41380da862f 0x80a195c5350655 0x8042728259016a 0xeba101c55309ce) (w 0x4be0fd85ed025e 0x82c26d835d016d 0x8dc134828d0656 0x2de20588c90a62)) (q (w 0x136c2f683470405 0xb4402d87f300ba 0x4bc1eb86750a92 0x4541568851104e) (w 0x644371826f0cea 0x193c05b80e901d6 0xb4c20588c9026e 0x8dc00e8001086e)))) (q (q (q (w 0x18dc12a812d0a72 0x154c06d85548003 0x740fe88c0803b 0x2c416c875b0d9e) (w 0x36445c8675055a 0x49c14a883f0c9e 0x2252000c2550002 0x130c42e401d84de)) (q (w 0x1f2c0b48512816f 0x217c2b182870716 0x20e206dc5331006 0x1024025810700fe) (w 0x194c31d834503de 0x14cc29a85370d66 0x217c3fb88388097 0x4f4327804b025b))) (q (q (w 0xa64000864f039e 0x4be11b8287052e 0x4bc32487f71091 0xa6431b82970532) (w 0x3ec142412f854e 0x194c31d813d039e 0x4bc299804b0d66 0xa5c14c82a70002)) (q (w 0x4be20a88748097 0x217c14381d51071 0x10c10341fb846e 0x16c02e859900fa) (w 0x7ec41c83f302b2 0x12c16b82a90556 0xa24074885f01ca 0x15fa021c237054e)))))) (q (q (q (q (q (w 0x8dc14387cb025e 0x4bc0b2801c825f 0xa5c06880430c7e 0xa9c14482870096) (w 0x15e42b2401d846e 0xa9c096801c8087 0x21cc20a8042803b 0xb5c29c82d30087)) (q (w 0x4b602582a7086e 0x10fc39a80290055 0x1e2417783a501ae 0xf3418f8375016a) (w 0x4b428b85150c5e 0xa6416b838d01a2 0x7402583f3086e 0x189c28c80428057))) (q (q (w 0x14e4169801d0056 0x12c21b829905ae 0x7600086c1054e 0x14cc32981370c75) (w 0x414c8297003a 0xae1f186f0803b 0x10c200ec01d03ed 0x99a021c11907c6)) (q (w 0x15042a18287097e 0x8dc355856d1166 0x4b6216817e8097 0x136a097c6f30d5d) (w 0x22ba0b2c8191142 0x3411f41f78ada 0x12fc0b241fb82ce 0xa9c14388b30a82)))) (q (q (q (w 0x13aa0b2c5050a62 0x1b2a101c4c3041a 0x8fe2a185410fe6 0x2f6298838d0179) (w 0x19d412ac1330b41 0x1441a242679066 0x834163816903b2 0xa1c40182490986)) (q (w 0xd12168c23704d2 0x1504201833d8972 0xd1e2b185431166 0xf74459833d0a81) (w 0x18da19ec5630a86 0xd3e1ba8833102a 0xd7606c80170725 0x81a064c2350191))) (q (q (w 0x7435f435d86ba 0x14c4379804a86cf 0x1e9c0bc81e28097 0x5c406c80d30026) (w 0x1adc42b845508de 0xb1c1d5849d0d8e 0x4e2cc84150696 0xa920b8c1691071)) (q (w 0x4e2cb80130b86 0x5c4009806101b1 0xd14054805110ba 0xfac2a284c90fe6) (w 0x3d42b584150876 0xa1c0e5880311de 0xd742cc4013846e 0x1f0402d837300ba))))) (q (q (q (q (w 0xd1402887cb02b2 0x72e261820d09d6 0x3a4072807d0026 0x8dc143880304d2) (w 0x15ac21883471066 0xaa4155807d0396 0xa1c16b82d5003a 0x9a407480e51006)) (q (w 0xd9c1538531046e 0x741b3804b0cea 0x145c3544013854e 0xa9c06480138026) (w 0xe616880388193 0xe3440182190192 0x741b3804b0a62 0x4c11a8519054e))) (q (q (w 0xfd400c80f88027 0xb5c298812f0c6e 0x66153826901ca 0x17e211805f1009) (w 0x661b380130031 0x3e4411805f0dd1 0xaa415583f501b2 0x64351866f0c5e)) (q (w 0x4c16b826901ca 0xd9c000801d0096 0x22e4323404b854e 0x12c00c862f052a) (w 0xe2009c6650026 0x99c28c82191006 0x14c4153838d047e 0xd9c00981f7073a)))) (q (q (q (w 0x2f41fe81648033 0xa9c4198543067a 0xd3c05e40398a62 0x641538039086e) (w 0x199411b83670026 0xdac11186088027 0x124424981c48033 0xedc1d883bf063a)) (q (w 0x4ba01cc4290ad6 0x12e15383670a62 0x1743d381730495 0xa1c07481cf00b6) (w 0x8ac15482a70e36 0x22841f588c880bf 0x18dc096864f024a 0xd9c36b80d9002a))) (q (q (w 0x12c009828f0522 0x7fc0da88a68097 0xa2205ec23d04ca 0x193c11e88a10682) (w 0x1b7c36d40c98cea 0x7fc0d881b500b6 0x74c14480e90272 0xa9c06440f9850e)) (q (w 0xa3c0258637025a 0xd9c29880130522 0x100c043810a8097 0x14402e834500b6) (w 0x14443b787a70436 0x1b5c02f816d02e6 0x1a9402480110552 0x217c0f7800f032e))))))) (q (q (q (q (q (q (w 0x200c36f405f854e 0x146411e87eb017a 0x34c055805f0cde 0x191c0f7885f001e) (w 0xa9c025828f0dfe 0x14c40098247003a 0x10c200ec2d706ce 0x2dc2b585630ada)) (q (w 0x146410c880301f2 0x18340ff81a9047a 0x19d41ce85310c6e 0xa4406980ab016a) (w 0x4c00e8367054e 0x4360401385ae 0x6d403a40138026 0xd4c1ac844c803b))) (q (q (w 0x158446e84b9068a 0x12e28b813d0852 0xd202fc11b0e31 0x206435b403580ba) (w 0x2f61df85fe810f 0x1ec368803501ad 0x4d43df81a10b22 0xd605a801304b2)) (q (w 0x1134225836d079d 0xffc060858280f7 0xb3418040c1884e 0x3ac035885f00ce) (w 0x3ec304406b8a66 0x16c11188a706a6 0x74c1a280e90092 0x200c144800f039e)))) (q (q (q (w 0x35e0f7885f050e 0x12ec19582490a25 0x1a5417986b881f3 0x12041c98099052e) (w 0x144c18383730322 0xd14260809f011a 0x12c22685fd06d6 0x8dc1c6813d0da2)) (q (w 0xb34214856111ba 0x3a025c1370292 0x27c0468281109a 0x1bc1a2810701f2) (w 0x113c213855f06d6 0xb3409e82370896 0xa5c33b40998da2 0x2fc3f880f982ba))) (q (q (w 0xf3c1b6844d082a 0xb2c09e86d10132 0xe3406880db059a 0x12c09b823701ea) (w 0x130c080828c8097 0x10241a284290ac2 0x2fa04cc3ff046e 0x12c04c83eb0f22)) (q (w 0x26408083168133 0x12c20483ff068a 0xc2c1af404b846e 0xea424c809989b2) (w 0xdac02388e30892 0x16c1a284eb0016 0x3a426187cb027a 0xa242b5820d016e))))) (q (q (q (q (w 0x2de21488dd050e 0x11740dc801d02d5 0x3c0c1870b0132 0x41c04f808d0502) (w 0x7611b836b008e 0x131c0dd847f09b1 0x1c2c0eb846309be 0x234183800f0306)) (q (w 0x741a28099813e 0xb342ad86d1027a 0x10a446e8237016e 0xa1c106856a816f) (w 0x1b4439740db859a 0x2dc06d813d017a 0x144a05bc2370852 0xa1c401838b02e2))) (q (q (w 0xd1205ec23710be 0x1bc083809901da 0x761e7801d0892 0xbbc22e84d906bd) (w 0x924381800f0a26 0x11c083809f011a 0xbe401a4047871a 0xd602f86b90d7a)) (q (w 0xd202fc23311a5 0x8b442e831b0222 0x3b42c1828d0a1a 0xdb4023834509ba) (w 0x3442ae855b003a 0x2f436882cd027a 0xe3405b80bf0e06 0x27c00781830096)))) (q (q (q (w 0x137a00ec08d046e 0x60c00e834303f6 0x8dc04f808d001e 0x761c6804b016e) (w 0x23408088ad001d 0x10241ff8345013e 0x7609b801d006b 0x159c0eb81d509d5)) (q (w 0x1ea023c515050e 0x11c16686d1027a 0xc9405c40478a2e 0x354381805d002e) (w 0x75417f807d00b6 0x180c14380e501d2 0x10540ac80470ab2 0x27c04687f1001e))) (q (q (w 0x8dc009838d01a2 0x3e428b80bf016a 0x4dc01a80f50a32 0x8543d3401d803a) (w 0x1eac1c980170ca2 0x4c16c878301b2 0x19da01ac1570266 0x2d421140478256)) (q (w 0x17ec03a8361087a 0x163436880ff01f6 0x5a40fe8287051a 0xdcc27d851304a6) (w 0x18c0588029006a 0x1e0c06c88230426 0x1c2c137804705b2 0x27c046800f02b2)))))) (w 0x4cc11b80130002 0x2982ae 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,69824693149721),(2,1040435979876753586),(3,1139539913710534820),(9,46733606772761),(12,68009641297603818190635141),(14,5172638446277141365750440875532313),(19,108312969625746),(20,347129890012435992701408977064235513683993),(21,122606016749714),(22,8523395679382683590806),(27,14295515289),(28,42374213577179615705221067083512725637),(29,1139548159443837101),(33,123160269340827),(35,1135007173198749750),(38,1031441426146427033),(40,1139548158436941981),(41,1324114368627269669),(42,222654191878160),(47,16624648710792589680590852),(48,53332622319625),(51,981896880563921043),(53,9408852907366408233107),(56,55616712759931490785296409),(57,314468205850267247214774861862),(60,17593998188563),(62,382836206641291283),(65,117658147291287),(67,139104127500388),(68,128108541304969),(84,1139548160047816861),(87,26295833830209098598187012),(89,12282388612),(95,1135024765384966209),(96,1148541614735859869),(100,76473782444551332983914540),(101,7932955736791659724959),(103,1107989974287311011),(107,1126004372394057885),(110,220700573614456848),(119,120409476751519),(120,14698250387),(129,12349513901),(130,995364242830393397),(133,1139531112986681484),(134,8707642411847032242220),(137,1139539910153576612),(138,572024779084308508),(139,9224353919441487233170),(142,3579091706258489786385),(145,8523251547150365376678),(146,3579082728196762968068),(150,1148557007898992797),(155,12148121757),(157,106114550341789),(158,123706736386205),(159,106114550341785),(160,9408708773487305965718),(162,8449581680389965529241),(165,14647169687227289714692),(166,101167217918125),(171,1135030262943187009),(190,12349513885),(191,1139532766214021277),(195,815242252062326828),(196,125906229436562),(200,12148056210),(203,1139536611417235589),(204,571993588077150695105126449207),(206,436899747094331417),(207,31132127499067310207008772),(210,12953575568),(214,126456052408487),(227,436895895246839833),(230,139103724937389),(238,130307496837164),(240,10469515309),(245,53199119357137852752724021),(247,11611168925),(251,140204712927389),(252,50583239434245),(257,16040902827),(259,216056316706820),(263,76168968148188647481917488),(264,139654017630399),(267,1139536614504374429),(269,96218878607500),(270,869292046472790173),(274,140200686010522),(279,1040449724913057945),(280,1148557007496159389),(285,17181941853),(292,117661972979867),(298,436896996973273113),(303,11611119769),(304,855785096552431766),(305,21104009753962779231009781866700177424),(308,139100973080730),(309,609137228499441555666606842006),(310,106115154485412),(312,1040435979809603734),(322,12752076954),(325,220455168622608),(343,10872905860),(344,139100973097141),(348,106114617524378),(351,106115691372688),(355,1139545960823275701),(356,126459139874987),(376,32040260867454665727688722),(378,14295515293),(379,8117540287063797440674),(385,1108014716319056050),(386,9335115476717469466757),(393,257522661147534504764931063812),(401,29319919527919614859747397),(405,130307899932826),(407,8523418200130002264245),(411,4685909891718998056985),(412,1139539910153576485),(413,1253428),(421,53332622811168),(434,274854729019146898384798203934),(445,10469515317),(449,990910679573102739),(463,31435871780660140518457367),(474,1148541612991053984),(493,9076793500193768792262),(494,9445881518899032973502),(495,121510733267122),(496,436896996301971481),(503,572010485097168925),(507,563003286043754525),(508,68725315903517),(523,1062949029674328227),(537,5152341173534742342002605238239382),(544,137451235827885),(559,9335160516013486391474),(587,1071984270166769830),(589,34088551882774),(620,138554371768492),(630,1144051760346538162),(669,563017030879158357),(671,1482905),(691,1153061708313116862),(692,7674638256168789745804),(696,10470006837),(697,141304224292960),(702,213862125879372),(705,999920078253867165),(714,887268507200036962),(715,213858098855952),(716,215507366297616),(717,3187039),(718,869295345007591577),(720,47832447057945),(725,3350811),(726,1153061708246114494),(735,55529028624429),(742,1139532766214004890),(746,3252551),(748,572010484829167686),(749,990912329042010308),(750,4095654622005155168302),(752,69827377872990),(753,120407396147332),(754,224307486343244),(760,5704925261),(764,869290397003915408),(769,16577446042),(772,7674638256168252833925),(773,140200686010538),(777,391847256133115929),(866,75566497671433415650746522),(867,15436906601),(868,423386197889835030),(872,17114325136),(873,3911115109376611991556),(875,3691421732),(876,83017289097266),(877,8707655931444088512657),(878,123708011561121),(881,12349513892),(882,1139548160517644445),(883,1139545960823275698),(885,140204713017537),(890,117108861247620),(894,53332018757661),(896,11878793260),(899,9445881521099733975233),(901,12349513891),(902,12953460894),(903,1044941228704391304),(904,106115154436246),(907,7010591510956917072022),(910,572024229395619902),(911,34088551882790),(912,140750441873565),(914,117108861280388),(918,120409476751517),(919,9224227818652189302928),(921,137450900168863),(925,9335115476717939490980),(926,11879686302),(927,1466500),(928,138550546104385),(931,9076653868811560362128),(933,1107991623554752662),(934,1044936280432205960),(935,1126000523767685264),(938,69825297104947),(939,51682885672982),(941,35738288791561),(942,9408947493956786569394),(944,59380540940324),(945,97318457319579),(947,995382389537726610),(948,140754468626603),(949,137451906982042),(950,8523427187535362965668),(953,55617081703874596701413527),(955,1062976521022226596),(960,454916894383218717),(961,53330676228118),(962,7969961829224420925593),(963,828757450333233285),(966,106115020243108),(967,125907034874034),(968,6174728277),(971,9334975835989278490781),(973,436899746758762521),(974,106114751766686),(975,391847256133091353),(978,50583239565348),(979,16624427273292065200537604),(980,8255144021),(981,68725986992210),(985,89070979195012),(986,10872922265),(988,1112510068736827588),(989,30240126844950),(992,9408965504506401276067),(994,12953493667),(997,131403183644834),(999,47834460635158),(1000,125347882704933),(1002,1139539363417915549),(1003,65289927187904618030112904),(1004,314473646016451012196487979058),(1005,954862088123285650),(1006,9076653869361651925167),(1007,869295895434625184),(1008,68726725288021),(1011,1062946280693907493),(1013,129205368447149),(1014,1153027620231119005),(1015,7121298996998213730457),(1016,423386199433338905),(1017,130307900031154),(1018,74356870862036485904154771),(1019,137451705573539),(1022,869295345208918169),(1023,1135012671427887157),(1025,120409275383965),(1027,6494033130150792765585),(1029,6174711827),(1031,3763460089245669244944),(1035,131407546204334),(1036,139104127590618),(1039,53332153114653),(1040,139103993372892),(1041,6510305365),(1044,1139548160047939757),(1045,141304224292990),(1046,141304223744064),(1047,139104127131748),(1049,141304359002208),(1050,3579091739247999885385),(1055,35736074264598),(1056,1765480877145907216),(1057,1139541013557887076),(1061,572024230066503727),(1063,572024230268117079),(1067,14499618276828831719456),(1068,17181941980),(1070,128654404575399),(1071,137451705442451),(1072,1126004372058382468),(1073,55528894382085),(1074,53328260309014),(1078,4686026979260921790480),(1080,51682885673030),(1083,7969817686545936883848),(1084,486445941139349577),(1087,118479416344720865891827728),(1088,1067448780742549666),(1089,1153027619828457648),(1091,117110136389764),(1096,64986884076261718724296848),(1097,139103926198485),(1098,57430765657770610398552216),(1099,1107991623554752678),(1100,9335083922380335382668),(1101,8633945526239057240226),(1103,139104126533676),(1104,139104127500461),(1105,139104127500332),(1107,1062946280693801093),(1109,59380406591561),(1113,140754468946125),(1121,17181941996),(1124,16980476124),(1127,7121298996998213705881),(1128,463922444504809545),(1130,58337054090500026745225269),(1134,1013431976647647389),(1135,990910679573217413),(1136,138551351410741),(1140,15302459497),(1143,140200484511891),(1145,14499595734637613301764),(1146,117110136389778),(1147,14295670946),(1148,999920078253891741)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1662327,get4 s1662327 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1662327 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x146405f8255008d 0x4dc0ab80290a2e 0xdac1a2401d803a 0x1b6c3048807097e) (w 0xa60c680490446 0x3a411486d9023d 0x16c06b86550856 0x4f401486d10e9e)) (q (w 0x3c024818d0436 0x4c06081ef00d6 0x672014c01d0e82 0x197c333813307e6) (w 0x1cba00ec01d0052 0x145c01c87870a22 0x1c7c05586ab0336 0x12410d849b0c26))) (q (q (w 0xa4c0098861031a 0x34413f87ff11c2 0xa600e824705a6 0x23743c3806b014d) (w 0x1c7c355819b0852 0x1b4412380d10c26 0x3443ff827f0052 0x23841238013071a)) (q (w 0xa600e829305a6 0x4f41a280450031 0x1fac3a7880310c2 0xa411e82cb0882) (w 0x6600e82d311c2 0x1b5c0cd816d00e1 0x3443ff827f0e3e 0xa6123801305a6)))) (q (q (q (w 0x229c40b85790ac5 0xb2c220827110c2 0x2ac0148519047a 0x4cc10787830426) (w 0x4c06880190d62 0xa4c16988e1048e 0xa6431b4019803a 0x6629980190d7e)) (q (w 0x232419488791085 0x215c1f583690962 0x108c21d843d0696 0xa2c2cb85f70bce) (w 0x85409688230b32 0x193c35486af03be 0x34c3ad80b1016a 0x640fb801301b2))) (q (q (w 0x4c33a82d90002 0x193a014c137003b 0x37201ac665051e 0x36438f80b10eb6) (w 0xb6433a86650936 0x218c09240138026 0x740ed80128073 0x7dc35740138052)) (q (w 0x4e00c80130266 0x15041fe81e11145 0x4c298856d0a86 0x71c357401d8032) (w 0x7600e80130c6e 0x18da014c37b0cc9 0x4e009801d024e 0x6400982cb0561))))) (q (q (q (q (w 0x3240ed8034803b 0x7400c8531049e 0x4c11e82cb1006 0x4360801d0052) (w 0x4e0bd814a8003 0x228200cc2410fe9 0x7646185430802 0x662014c34d08d9)) (q (w 0x203a01ac37f0776 0x1161d183a10176 0xae2023c535022d 0x1fca025c13b039e) (w 0x8f40914063834a 0x144c11c82f680d7 0x1842037c51b06fe 0x80c2b1407183de))) (q (q (w 0x43203dc533050e 0x464144408d83b6 0x27e20288588133 0xbb417281510349) (w 0x841ab830c814f 0x2de22c87768043 0x67a05cc25f11c1 0x1d84236801b00be)) (q (w 0x41a02fc4a108a6 0x7bc17a40bd8096 0xb9c160870c817f 0x8140ec40c185da) (w 0xfd43cd40c983ca 0x24438588f481a3 0x36e28b856281af 0x212a06ec2f90249)))) (q (q (q (w 0x165c2be84230566 0xd2417d85cf0b36 0xc9c03280b1002e 0x208c3d4843b01a2) (w 0xfd406c80d30dfa 0x19611b860a802f 0x7d2068c2ef000d 0x4ec02581cf01fa)) (q (w 0x3e615b88ce81cb 0x29a07ec4c90fc1 0x3ec02540ff84fa 0x4361e187d68203) (w 0x44636b88f31081 0x46e020827d0391 0x1c4208fc3c70289 0xa1a070c13f01c2))) (q (q (w 0x16b2091c2b7047a 0x1643b3412b857a 0x131c10884ef050a 0x4b61a181170a1e) (w 0x14c42ce8441027d 0x434388813e825f 0xa22086c041018e 0x4ce00682430056)) (q (w 0xa1c14282450055 0x158c2b281330f96 0x89c0d241338a66 0x9f405382e7026b) (w 0x4de2b78542814f 0x1c1a08ec1310239 0x4c629885170ade 0x89209cc22105d1)))))) (q (q (q (q (q (w 0x14cc06d413d846e 0x120c29040db857a 0x526241831c828b 0xc7a0a5c483095d) (w 0x120c23241578906 0x59624186c682bb 0x6b20b5c4970d75 0x147435d41718906)) (q (w 0x63625586ba82f7 0x1aea0ccc4a90d75 0x145435d419d8a36 0x6ae0d586ba8343) (w 0x1aea0d6c4610d75 0x1db435d41b18632 0x6e63e086ba836b 0x1aea016c02d0d75))) (q (q (w 0x117c35d41bb845e 0x2262418088838b 0x1aea0e3c1cd0d75 0xcbc35d4005800a) (w 0x1ee241807a8397 0x1aea037c06f0d75 0xd435d40b7816e 0x1ae03586ba806b)) (q (w 0xb220e6c4830405 0x120c09641d58906 0x31c1e08432825b 0xba20efc51f0f0a) (w 0x1cb431b41e18e1a 0x78e147829b0d0a 0x22820f2c6dd0769 0x145c0988133085a)))) (q (q (q (w 0x1e42098c56f057a 0x4c435481338476 0x3d414f86bf0ade 0xd643ea41318d0a) (w 0xaf42b785ad10b2 0x7de14e864e83eb 0x53c1da41fb8d7e 0x7f43f086ae83fb)) (q (w 0x12405e80e90f3a 0x4140fd87f7001e 0x18dc47781f50d7e 0xaf429984c90262) (w 0x1afa024c69d0d0a 0x3f634e86af01fa 0x792098c78f09b1 0x3f409881e9039e))) (q (q (w 0xd1207ec23700ca 0x4dc1ac813187be 0x199411b87f301fa 0x1a1415e85330092) (w 0xd641ee83448093 0x7b405e857081fb 0x199442c87cb0d7e 0x4f42b180fd0486)) (q (w 0x16b429986030512 0xfdc31b40fd857a 0x1afc17481210276 0x1f2a09bc8a103d2) (w 0x1ec10681370372 0x10c28b837f01b6 0x105414185330d5e 0xaf402480fd07c6))))) (q (q (q (q (w 0x110c0f040438d0a 0xaf407e81190086 0x3ec0f040438d0a 0xd5402183830056) (w 0xf8c08c834506b2 0xaf402480fd0b5a 0x7340d040438d0a 0x14cc02185670aca)) (q (w 0xaa021c685057a 0x9142b2800f0142 0x182c14285050486 0x1a1415e85330086) (w 0x2842b8402b8092 0x19941218245001e 0x1afc032860b0087 0xa7c33240658ade))) (q (q (w 0x18dc35f80a500f7 0x3ee150864e81b7 0xaba07ec6bf03a2 0x3f631b80fd01b6) (w 0x193c051829d0cc9 0x284007813783de 0x1afc15e80fd11de 0xa2409e804281fb)) (q (w 0x15bc35f806501fa 0x14cc15e80490056 0x1ccc171402b8d0a 0x36a021c1a500b6) (w 0xbc423640658142 0x8042a984f10a4e 0xc408887a70e3e 0x2b41dd869311d2)))) (q (q (q (w 0x219406c81730d52 0x77444f86d707c2 0x187c33281290536 0x44264809b014a) (w 0x15cc018c6750a72 0xe0446f83d510b2 0x2b625f8893068a 0x2b605680a10c6d)) (q (w 0x9a406dc29b0cc9 0x82c050863701e6 0x135c45181d900b2 0x2c00480ad067e) (w 0x28407940ad897e 0xcfc26b81d900b2 0x3f625f800b0012 0x2ba088c71103b1))) (q (q (w 0x5cc24686a909ce 0x1d84229819b0a3e 0x1444a874b02ca 0x73c02d805d04e6) (w 0x2ac08884d3105e 0x26c30f812901a6 0x12fc008800b0992 0x1cb431b82b7047a)) (q (w 0x199407e834501de 0x15cc056876b11ee 0x194298889310b2 0x2c3608685097e) (w 0x187c09483ee800b 0x28431b809b0062 0x15cc143851111be 0x14c4091889310b2))))))) (q (q (q (q (q (q (w 0x4614d864e8017 0x29431b81f10cca 0xb74050801f0046 0x19444988590016) (w 0x2e00286850d82 0xc63578573013d 0x18dc023823701b5 0x2403288a30142)) (q (w 0x16002800b0686 0x45a004c0a30cc9 0x1afc39f800f026e 0x18dc048807a8017) (w 0xd0c00580eb008f 0x1cfc19584bf097a 0x5b43c6400b8d7e 0x144c0ce805b8ec2))) (q (q (w 0x19d419b86a906fe 0x67428940658246 0x1aa43b0809b86fe 0x1943328177066e) (w 0x19601881230cea 0x80423784a70089 0x1c742ab84f109e6 0x26c354841b0e3e)) (q (w 0x199204fc1770ec2 0x19430f809f013a 0x2c04388a30062 0x1fcc03182a700ba) (w 0x12ec25f81230cea 0x1b042648343097a 0x114c2ca400b8e7e 0xef40ce87b902ca)))) (q (q (q (w 0xa421c406388ce 0x5ac1b285dd093e 0x8041d0830f0912 0x13c427985290a4e) (w 0x1c7c38e85570336 0xa620d849b0176 0x18e1bf80630a25 0x193c45187f70bc5)) (q (w 0x19639f85310512 0x132401482a70b7e 0x5dc3b0806a813f 0x9d4097806510ba) (w 0x27c33a82b70246 0x27433280630d52 0xc4298873f0992 0x20c13540639126))) (q (q (w 0xadc3b5812302f6 0x1d8404d86d70cea 0x14c4264864f02ee 0x1aa40cf809a80d7) (w 0x19d4115861310c6 0xa9c0d282b700ba 0x1cfc03581db00ca 0x16a032c61f0a62)) (q (w 0xe6a02dc73f0992 0x203c1b9832107a2 0xad41d383a3023a 0x10dc19b80b50566) (w 0x584136406b8836 0x20e298812311ee 0xd541848321101d 0xacc15a83a7023a))))) (q (q (q (q (w 0x19d419b80b500d6 0x26c354841b0106 0x187c032866500b6 0x14c439f846700c6) (w 0x1e3a031c8930062 0x67c30f40658e7e 0xa9c0d2805d012e 0x5d414d86371006)) (q (w 0x8ac298809b0dae 0xaec21a406b8cea 0xa6c31b880311f2 0x78c018843700d6) (w 0x227c04380650cca 0x14c427680630d6e 0x1400588930e7e 0x18e01586c10d0a))) (q (q (w 0x21c22e80f1001d 0x52a032c6b7105e 0xb6c0e181c1007e 0x6b414381a505ba) (w 0x119c0b1816702d2 0x56c29382f080d7 0x173420a85550dae 0x11b444d88a107aa)) (q (w 0xd438f869311d2 0x19d415380290d52 0xabc146876b0512 0x1ac007815d00ee) (w 0x14c439f84c90cca 0x114444988590062 0x221a014c06508ce 0x194014805b035a)))) (q (q (q (w 0x14c427686c100c6 0xac002800b0e7e 0x76c26c400b8d0a 0x9340488189030e) (w 0x1afc04785708053 0xd639f80290cca 0xa7431b81ef0c9d 0xd4007805b853e)) (q (w 0x1439f80290cca 0x1ec31b40298d7e 0x3c0478046806b 0x11e35f805b0d7e) (w 0xa402382790cc9 0xac0058685000a 0xa61138568800b 0x1c32015c1ef0e49))) (q (q (w 0x11e171828901d2 0x1c3402dc0c504c1 0xa22031c27d05ba 0x14c43724065834a) (w 0x20e09f80e280d7 0x1d8a047c2bf0e8d 0xadc3b582e7043e 0x24613985311106)) (q (w 0x1e740f380e90179 0x65437a409b843a 0x432026c04d030a 0x5ec44b409f84ea) (w 0x6a43b987108143 0x15c2fc40ad827e 0x53c357405780b2 0x2be20286ae80b3)))))) (q (q (q (q (q (w 0x1aba05ec3c50d5d 0xdb435740eb880e 0x3f622386ae81df 0x1aba086c4450d5d) (w 0xefc35741118792 0x4de1e086ae825f 0x1aba09ec3b90d5d 0xff4357414f82a6)) (q (w 0x57621286ae82a7 0x1aba0a1c1430d5d 0x10dc218415582aa 0x59e21b836e82c7) (w 0x15da0b4c43706e1 0x10dc1e94175886e 0x61e21b83ca82f7 0x3020c4c4370ae9))) (q (q (w 0x54401440c184e6 0x2b613e80ac8053 0x5a0cfc2d311a9 0x2bc2a140178252) (w 0x6c409783328343 0xf941f38512825f 0x13fc285808e835b 0x1be0e5806e811f)) (q (w 0x13a2036c06d0381 0x2642b541b18c02 0xba204cc73d059e 0x55406041cb80b2) (w 0x1c2c0644155857e 0x43c29a82850dc6 0xb94173870d0e66 0x5ea064c279046e)))) (q (q (q (w 0xe141ed83b7018e 0x31e28f815307b2 0x1c3411380e900c9 0x43e13c80d680cb) (w 0x147c15f87dd1121 0x1dac467889483a3 0x1b402141d9856e 0x120405b850f02e2)) (q (w 0x9cc0d580a08087 0x50c38682e480db 0x9cc2b980c102aa 0xc542ea81b08143) (w 0x155c27985270742 0x10e205bc41b0e3a 0xd342ee406980d2 0x127c05b8061065a))) (q (q (w 0x66c270830f02d6 0xe8424483650872 0x1d54129820109e6 0x155c29386c90176) (w 0x18620d871d0a52 0xcb401980030345 0x21b42c785b9069a 0x1842cb8055008a)) (q (w 0x5ac1b2849f0872 0x66c100830f0912 0x149c27082530742 0x1d5405d84f30a52) (w 0x106c364871d0aae 0x1f1430b4003866e 0xce04e80a5001e 0x1c2c0c988f70d31))))) (q (q (q (q (w 0x9ec30b40618dc6 0x186332806104f2 0x144c04280330491 0x8dc134828703aa) (w 0x18423386650a62 0x93c1ce8145054e 0xce00182ad0a92 0x7542a283990a25)) (q (w 0x14c4143869d000a 0x4b40e9801080c3 0x151437288930c6e 0x14c42a4869d000a) (w 0x15240a28061048a 0x1cfc0ca83048023 0xc0a030c69d000a 0x1a4c44988d106e6))) (q (q (w 0x1a74002811f0a8a 0x106c00880610c3e 0x15241ce814502ae 0xab415380330a62) (w 0x213a008c24f0006 0x192019c4f1090e 0xb8c04980618e7e 0x187c31b827d028e)) (q (w 0x13f4291881f0d0a 0x1d5c2ec82510066 0xc15682a70836 0x1ca008c01106ea) (w 0xcc1d04073873e 0x95a019c41b09ee 0x9441d1407380e6 0x1224427408589f6)))) (q (q (q (w 0xe8c1d3825709e6 0x106c00880b5010a 0x66435b40118006 0x127c27484b308de) (w 0x13dc04ec1a302b6 0x47402a86050b72 0x13840b582b3056a 0x441d184f3109e)) (q (w 0xc04282570336 0x106c05a83a7061e 0x1a6034843a814b 0x2de39f801f020d) (w 0xb8c386806501d2 0x151205dc27d028e 0x18dc1fa869d000a 0x2ee29883eb0176))) (q (q (w 0xdd41c783230089 0xd8c02240e980d2 0x13a442784f310da 0x142a288930962) (w 0x15430280e90d3a 0x14c405d843900d2 0x187c15982b50836 0xa9c1568011014a)) (q (w 0xc15686850006 0x21c4034880e8023 0xfcc04285d90fb2 0xacc15a841b06ea) (w 0x4fa022c5250006 0xa9c0644069843e 0x62400182ad0d0a 0x1882052c5490022)))))))) (q (q (q (q (q (q (q (w 0x1ca05dc7f107e6 0x203c01984850912 0x106c04282b3056a 0x1ce05286648067) (w 0x2d408e8033074d 0x14c36b40338836 0x13cc2dc884f0912 0x1eec1d183a700aa)) (q (w 0x106c31080b5023a 0x4400182b3056a 0xbc103405380e6 0x47401980d51082) (w 0xbe20d83a306fa 0xce307807105e9 0x2d4017815b0f75 0xc36b829d0066))) (q (q (w 0x14c14f841b0bc2 0x20d4022402f80e6 0x14c008841b0176 0x181404e816a8067) (w 0x13dc18784890b72 0xe8c1d380550336 0x186405a811d0f76 0x1784270802f0066)) (q (w 0xacc15a841b00a6 0x1afa017c0730006 0x62417340338022 0x44153854904fa) (w 0x18a2022c003005e 0xc15680450172 0x440178033053e 0xab4342404580e6)))) (q (q (q (w 0x51c31b40038006 0xa7c01780450006 0x18da001c0730066 0x1b2420a8583107e) (w 0xce1c080b5055a 0x187a022c04d02c9 0x2fc34e80010f6a 0x193c148863703de)) (q (w 0x85c033800e809b 0x7bc298819700a2 0x3ac0a9834480a3 0x136147804c80a7) (w 0x1a4a02ac0af0a89 0x2f434e40678f02 0x1c5a038c1410312 0xc443e786370156))) (q (q (w 0x18da039c06d04ee 0x1aa4042c69d103e 0x29607087fc813b 0x69c35487b50109) (w 0x27c1e380a500c6 0xd4c1a8873a810b 0x9400f860902ce 0x61c06381de804b)) (q (w 0x11d423b873b0116 0x9400780810a26 0x69c12e814b0a62 0xf40c481c10392) (w 0xb8c15f82c10586 0x524070823d04ee 0x61a012c06d010a 0x18c0e881a7006e))))) (q (q (q (q (w 0x9dc0428025044e 0xfe40394025847a 0x1c435f86930d52 0x9dc38682dd018a) (w 0x15cc0888137047a 0xfe431b4071804a 0x1afc35487b30d3a 0x15a40e081a7003e)) (q (w 0x1c417182bf007a 0x4dc05e857301fa 0x960708277004a 0xf4038c2bf05c5) (w 0x18c05681c100e7 0x6dc038406384ee 0x9dc01280e3007a 0x9603181a9027e))) (q (q (w 0x1c3409f825b05c5 0x6a40128277018a 0x21dc386402580c6 0x2b2031c27705d6) (w 0x9601280c100d2 0x6cc01e82bf04c1 0x20a042c02504ee 0x52c03640838e22)) (q (w 0x92052c025030a 0x29400740ad8046 0x29634e80ad0116 0x25c027802900e1) (w 0xafc143402984ee 0x6040148151011e 0x2cc19882fd02c2 0x22c01281bf004e)))) (q (q (q (w 0xa613b8082804f 0x4343dc80cf001d 0x53c07782bf00c6 0xf1c19a82770116) (w 0x13e036809f02ae 0x3c1a887b9019d 0x1fba031c2bf02d2 0x13c03182b702a2)) (q (w 0xf1c0458027066a 0x27c0ab80230d3a 0x9413b81bf014a 0xb0402d402780da) (w 0x57c3a6870d009f 0x1fba02dc02504ee 0x9840128063835e 0x2b400780c3056e))) (q (q (w 0x9c387813f00b6 0x4fc031402784ee 0x16e15b80250352 0x9dc027870d0fbd) (w 0x3a031c0e100b6 0x18c01180290186 0x3e43ed4023804a 0xa4061838d0306)) (q (w 0x9dc027870d004a 0x18c011802700b6 0x21406f80728047 0x9401181bd04ee) (w 0x9609e806e8047 0x762013c4010bb5 0x8f4170813b0412 0x90c28940298246)))))) (q (q (q (q (q (w 0x7e436b404f88ba 0xa1202dc80b040e 0x66c42e871f054e 0x1be08c816280c7) (w 0x1a607f8069014d 0xe141c38769022d 0x39a038c5310a22 0x1f42d580790212)) (q (w 0x5a039c6d30bca 0x4a41fa822b0072 0x100409583448073 0x14ac37585431166) (w 0x15cc0e540798ade 0x20e00586e480fb 0xa415b823d008d 0x14c4041402984e6))) (q (q (w 0x44c09840478d3a 0x22641ad823d056e 0x20e4148221031e 0x32c00c81ad01e5) (w 0x1dac04880290a3e 0x9cc15b823d0a62 0x224c00588c88033 0xa416987eb013a)) (q (w 0x28409181d50032 0x24415b853100da 0x193c06d86368033 0xa41588019010b) (w 0x6615b85310122 0xa400c80830109 0x24415b85310562 0x20ac00185728033)))) (q (q (q (w 0x132407281ea8053 0x20e082853b0136 0x216256818f0235 0xd1423682ef004d) (w 0x15401d84c9099e 0x75c08b4027815e 0x1d74037856a8077 0x1be1448287039a)) (q (w 0x8dc16381d50519 0x14c404385448117 0x90c01d8344811f 0x10342988037001a) (w 0xb8a006c40f0802 0xb4c32787010202 0x1a140268664806f 0xa740cf864e8077))) (q (q (w 0xf601e81a48123 0x24c171853100c1 0x1a740a380910d7e 0x19940268685012e) (w 0x4d43424061812a 0xf40e04093809a 0xa9c38f819b0126 0x8ac125816d00c2)) (q (w 0x13434280230cea 0xea01ec0950cca 0xee01e827b04fa 0x2634e804d0011) (w 0xec30f803d8002 0xf601e868480c3 0x3a049c03b0c3e 0x7da04ac1ef011a))))) (q (q (q (q (w 0x7da046c2d3011a 0x1ac35f808d0056 0x9e433282d3000a 0x220446140058126) (w 0x87c03280570486 0xae29882210e1a 0x21a02bc11504c5 0x5fc3d388a302f2)) (q (w 0x15542a984150402 0x6c039406582b6 0x13cc29383930be2 0x21fc1f5805a80d7) (w 0x154c03282010a8e 0x56c02b882300d6 0x1b0402e86a90162 0x694309849b04a6))) (q (q (w 0x92c07a82a7057a 0x49202bc6bf0456 0x48406c80150476 0x92c02b807d05d2) (w 0x1a7413986750456 0x199401d861f000a 0x5635f809304f2 0x2284007801f0215)) (q (w 0x200a007c1ef012a 0x2a41a280ed016e 0x193c0bb86b71042 0x8ac12582d3001e) (w 0x9e433282730cea 0x14c416d885f05be 0x1c3e8401f8126 0x2541a282ef0c9e)))) (q (q (q (w 0x14f42088403072a 0xb6c42f801f07d6 0x8ac125816d05a6 0x1434e82730cea) (w 0x14c404982790cca 0x1c0158014800f 0x1eaa003c0930d7e 0x193c02c808309e6)) (q (w 0xb4c003829d0122 0x9e433280050d3a 0xb143f640058126 0x14342882d0276) (w 0x5f2003c0610a92 0x1401b4015800a 0xb1414e804d0d0a 0x199402686850276))) (q (q (w 0x1e00386bf002a 0xaf4332829d006d 0x1411886bf0146 0x7c0048684803f) (w 0x24435f4009871a 0x199439085491056 0x1a740008685002a 0xec30f80070012)) (q (w 0x1640484007800a 0x14e400287210312 0x2fc3274009800e 0x26004869d053a) (w 0x4c0258077001d 0x1adc1a285c501da 0x1443cb81130546 0xb4c07a81db0442))))))) (q (q (q (q (q (q (w 0x3e0b680090d7e 0xa9c0bd86030765 0x155406684ad0112 0x10bc0e081c3036a) (w 0x5fc1c28063082a 0x208404780f101da 0xe5406883448027 0x1c3200fc3eb0806)) (q (w 0x23c009817f085e 0x1ac35b80a9003e 0x5dc0b7838d1046 0x3d4007864f008e) (w 0xec30f82d3000a 0x19d400886a90a62 0x1afc00386c10032 0x8ac125816d0012))) (q (q (w 0x2435f80190cea 0x1c2b98720800f 0x1600280090d7e 0xf400280150cc9) (w 0x187a002c03b0c3e 0x68434e80010a7e 0x134332852b1066 0x262528692800f)) (q (w 0x4a400b80dd0df9 0x3e002863707ea 0x15042a3852d00a5 0x4e3cf86a88023) (w 0x1a72004c0450011 0x134000866501ae 0x92c0e987e6802b 0x8ac14d864f0e02)))) (q (q (q (w 0x43c2a286651126 0x14c400286370016 0x5434280190cea 0xe0018038802f) (w 0x7e34280490dd5 0x21640a9829b1145 0xc008c5730022 0x1431b801f0d82)) (q (w 0x5434280190cea 0x15ca015c0170d3a 0x12fc1ce88c3001e 0x22c14686c5028a) (w 0x7c0c8807f0102 0x8dc3c7814d0dc6 0x5c34e802b0cca 0x5434280190cea))) (q (q (w 0x4431b400f8a62 0xce44494011800a 0x193c38085450496 0xc34e829b0016) (w 0x19d4332822b0022 0x18dc342801904f2 0xe0078531000a 0x74008c2950c9d)) (q (w 0x5e29880050c6e 0xcc354813d004d 0x227c451816508a6 0x15414a864f03ba) (w 0x19d400b8175015e 0x4332869d04de 0x18dc00182d3009a 0x3c2988539000a))))) (q (q (q (q (w 0x1e400f40038a92 0x1b9a00ec6c10d0a 0x1d741bf881903aa 0x14c414381cd00de) (w 0x9e2d086a8803f 0x18dc093801f0a2e 0x8dc000869d000a 0x1c007826f0cea)) (q (w 0x74360804d0cca 0x74c00840078006 0xa1c00388c91126 0x13433282370a62) (w 0x1431b80010d3a 0x105a003c003003a 0x193c02f80990992 0x8dc29886b7052a))) (q (q (w 0x156c2ac826f0cea 0x564368805d002e 0x1b0400382a711ee 0x1a7400780050c6e) (w 0x7402686650002 0xe64047400f8006 0x3c233804f0702 0x5c003855911ee)) (q (w 0x13400086650d3a 0x14c400186c1003a 0x1e00280348007 0x1431b818b01f5) (w 0x1afc13c800f8dc6 0xa6434240118006 0x1431b8011003f 0x1afc03d80030d7e)))) (q (q (q (w 0xe00286370006 0x3a008c0050ae1 0x1c001861f04f6 0x5b4380811a800f) (w 0x1a741fa87a50536 0x127c25280090d26 0x1a42b980050c6e 0x1c35f80030c3e)) (q (w 0xc4a004c04d0d0a 0x70435b819b02e6 0x9f41908041010a 0x193c001861f0d0a) (w 0x3e0b6804d0e02 0x22640f981cf0085 0x1a4c3c086b7113e 0x5b4177801b001e))) (q (q (w 0xfd436b86fd0722 0x9f429880050c6e 0x242b980190cea 0xc30f868500d2) (w 0x1c0432780070d7e 0x342a24009809a 0x22006c5310016 0x134006869d0536)) (q (w 0xc30f80050c6e 0x187c19d80070d7e 0x19c35b40038006 0x193c17781c70376) (w 0xa4354829b0dfa 0x34034869d0ae6 0x19d400180050c6e 0x1e02686850046)))))) (q (q (q (q (w 0xcec00380110d7d 0x840978012800f 0x63401f80ef00ea 0x26003861f0006) (w 0x187c00080170d39 0xf84354400d800e 0x187c002863706fe 0x6e447b400f800e)) (q (w 0x14c40018175001e 0x8dc000869d05a6 0x187c00a826f0cea 0x340268665000e) (w 0x2bc0128026801b 0x1a741378675001a 0x409380150cca 0xc0028637009a))) (q (q (w 0x629880070c3e 0xc434e85730265 0x1a4a006c0010d0a 0xa9c0d282f30012) (w 0x1c040e381390d6e 0x3dc14d83950c9e 0x18dc2b986650456 0x19d4018869d000a)) (q (w 0xc000868500da 0xb434940098242 0x132445188ab02ba 0x44c35b80530a8e) (w 0x2ac3278701038e 0x1b5c069829b02da 0x1a7431b86650012 0xc03686750062)))) (q (q (q (w 0x1aa403880070c3e 0x43428573001a 0x7140294009800a 0x1c400482370a86) (w 0x15cc00686a9033a 0x1a142988003000a 0x6740e240098002 0x1fc04086a90d8a)) (q (w 0x1b8c00e8191005e 0x1c11b8279029a 0x1a1403686750a62 0x3600480030002) (w 0x1a7400588930a89 0x44c1f085310072 0x193c38086d702da 0x187c33a80090536))) (q (w 0x4342806d000e 0x18dc00686650006 0x40c07d4001800a 0x1afc14f866504f2) (w 0x7c00286370002 0x435f80050c6e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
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
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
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
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h44 h56 h58 h59 h60 h64 h74 h84 h93 h94 h120 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3931 u56 56) u120 120)
  have u67 := (R (R Z3932 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u39 := (R (R Z4124 u56 56) u120 120)
  have u103 := (R (R Z4125 u56 56) u120 120)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s1662327 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u7 Z1148 7),Z2361,Z3821⟩,⟨(R u74 (R u65 Z422 65) 74),(R u93 Z1487 93),(R Z2592 u122 122),Z4073⟩,⟨(R u74 Z685 74),Z1752,(R u121 Z2936 121),(R u74 Z685 74)⟩,⟨(R u84 Z891 84),(R u121 Z2096 121),Z3321,(R u84 Z891 84)⟩⟩,⟨⟨(R u65 Z68 65),(R u84 Z1219 84),(R Z2404 u39 39),Z3958⟩,⟨(R u74 Z484 74),(R u30 Z1520 30),(R u60 Z2649 60),Z4139⟩,⟨Z758,Z1818,(R Z3050 u124 124),Z758⟩,⟨Z935,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3390,Z935⟩⟩,⟨⟨(R u84 Z187 84),(R u121 Z1277 121),Z2467,Z4002⟩,⟨(R Z519 u3 3),Z1585,(R u101 Z2738 101),(R (R Z4164 u56 56) u120 120)⟩,⟨Z791,(R u101 Z1892 101),(R (R Z3206 u94 94) u122 122),Z791⟩,⟨(R u84 Z1017 84),Z2256,Z3551,(R u84 Z1017 84)⟩⟩,⟨⟨(R u7 Z339 7),Z1388,(R u121 Z2529 121),Z4028⟩,⟨Z579,Z1652,Z2806,Z579⟩,⟨(R u65 Z843 65),Z2011,Z3258,(R u65 Z843 65)⟩,⟨(R u30 Z1094 30),(R u101 Z2313 101),Z3666,(R u30 Z1094 30)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u71 Z1167 71),Z2370,Z3854⟩,⟨(R u74 Z469 74),(R (R u93 Z1496 93) u94 94),Z2613,Z4078⟩,⟨(R u7 Z707 7),(R Z1761 u97 97),(R u121 Z2940 121),(R u7 Z707 7)⟩,⟨Z899,(R u121 Z2109 121),Z3325,Z899⟩⟩,⟨⟨Z141,Z1235,Z2414,Z3965⟩,⟨(R u74 Z491 74),Z1558,(R u84 Z2677 84),(R (R Z4143 u56 56) u120 120)⟩,⟨Z771,Z1837,(R u57 Z3117 57),Z771⟩,⟨(R u84 Z948 84),Z2198,Z3430,(R u84 Z948 84)⟩⟩,⟨⟨Z290,(R u30 Z1293 30),Z2483,Z4010⟩,⟨Z535,(R u93 Z1591 93),Z2753,Z535⟩,⟨Z797,(R u37 Z1906 37),Z3211,Z797⟩,⟨(R u84 Z1022 84),Z2267,Z3603,(R u84 Z1022 84)⟩⟩,⟨⟨(R u7 Z343 7),Z1392,Z2551,Z4033⟩,⟨(R u93 Z628 93),(R Z1656 u94 94),(R (R Z2829 u39 39) u56 56),(R u93 Z628 93)⟩,⟨(R u65 Z856 65),(R (R Z2034 u39 39) u56 56),Z3262,(R u65 Z856 65)⟩,⟨Z1106,Z2325,Z3690,Z1106⟩⟩⟩,⟨⟨⟨Z35,(R u71 Z1175 71),Z2375,Z3941⟩,⟨(R u74 Z476 74),(R u30 Z1512 30),Z2626,Z4109⟩,⟨(R u71 Z739 71),Z1773,(R u121 Z2944 121),(R u71 Z739 71)⟩,⟨(R u84 Z904 84),(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),Z3352,(R u84 Z904 84)⟩⟩,⟨⟨Z159,(R u57 Z1250 57),(R Z2430 u103 103),Z3973⟩,⟨Z499,Z1563,Z2700,Z4151⟩,⟨Z776,Z1856,(R u121 (R u93 Z3138 93) 121),Z776⟩,⟨(R u84 Z998 84),Z2219,Z3495,(R u84 Z998 84)⟩⟩,⟨⟨(R u7 Z304 7),Z1353,Z2488,Z4015⟩,⟨Z546,Z1604,Z2796,Z546⟩,⟨Z801,(R u101 Z1933 101),(R (R (R Z3232 u59 59) u64 64) u191 191),Z801⟩,⟨(R u93 Z1054 93),(R Z2274 u124 124),Z3635,(R u93 Z1054 93)⟩⟩,⟨⟨(R u71 Z368 71),Z1423,(R (R Z2565 u58 58) u178 178),Z4043⟩,⟨(R u93 Z644 93),Z1724,(R u57 Z2923 57),(R u93 Z644 93)⟩,⟨Z871,(R (R Z2061 u103 103) u120 120),Z3300,Z871⟩,⟨(R Z1123 u94 94),Z2340,Z3746,(R Z1123 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z1205 u20 20) u56 56),Z2385,Z3951⟩,⟨(R u74 Z480 74),(R u30 Z1516 30),Z2644,Z4134⟩,⟨(R u71 Z746 71),Z1799,(R u121 Z3038 121),(R u71 Z746 71)⟩,⟨Z910,(R u74 Z2150 74),Z3384,Z910⟩⟩,⟨⟨(R u84 Z181 84),(R u121 Z1270 121),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3978⟩,⟨Z509,(R u93 Z1581 93),(R u101 Z2729 101),Z4156⟩,⟨Z785,Z1869,Z3158,Z785⟩,⟨(R u84 Z1004 84),Z2250,Z3505,(R u84 Z1004 84)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u121 Z2516 121),Z4022⟩,⟨(R (R (R (R Z572 u10 10) u28 28) u44 44) u140 140),(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2801 u120 120),(R (R (R (R Z572 u10 10) u28 28) u44 44) u140 140)⟩,⟨Z811,(R u101 Z1939 101),Z3244,Z811⟩,⟨(R Z1072 u69 69),(R u101 Z2304 101),Z3651,(R Z1072 u69 69)⟩⟩,⟨⟨(R u1 Z398 1),(R u84 Z1431 84),Z2577,Z4067⟩,⟨(R (R Z674 u10 10) u142 142),Z1732,(R u57 Z2927 57),(R (R Z674 u10 10) u142 142)⟩,⟨Z883,(R u57 Z2074 57),(R (R Z3316 u120 120) u124 124),Z883⟩,⟨(R Z1128 u94 94),Z2348,Z3756,(R Z1128 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u7 Z1149 7),Z2365,Z3823⟩,⟨(R u65 Z424 65),(R u93 Z1490 93),Z2594,Z4074⟩,⟨(R u74 Z689 74),Z1754,(R u121 Z2937 121),(R u74 Z689 74)⟩,⟨(R u84 Z892 84),(R u121 Z2100 121),Z3322,(R u84 Z892 84)⟩⟩,⟨⟨(R u74 (R u65 Z69 65) 74),(R u84 Z1220 84),(R Z2408 u39 39),Z3961⟩,⟨(R u74 Z485 74),(R u30 (R Z1524 u29 29) 30),Z2650,Z4140⟩,⟨Z764,Z1819,Z3105,Z764⟩,⟨(R (R Z940 u3 3) u20 20),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3424,(R (R Z940 u3 3) u20 20)⟩⟩,⟨⟨(R Z269 u5 5),(R u121 (R u93 Z1279 93) 121),Z2468,Z4005⟩,⟨Z522,Z1586,(R u101 Z2742 101),Z4167⟩,⟨Z794,(R u101 Z1901 101),(R (R Z3207 u94 94) u122 122),Z794⟩,⟨(R u84 Z1018 84),Z2258,Z3598,(R u84 Z1018 84)⟩⟩,⟨⟨(R u7 Z340 7),Z1389,(R u121 Z2532 121),Z4029⟩,⟨Z597,(R Z1653 u94 94),Z2817,Z597⟩,⟨(R u65 Z847 65),Z2022,Z3259,(R u65 Z847 65)⟩,⟨(R Z1099 u150 150),(R u101 Z2317 101),Z3668,(R Z1099 u150 150)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u71 Z1169 71),Z2371,Z3866⟩,⟨(R u74 Z470 74),(R (R u93 Z1497 93) u94 94),(R (R Z2615 u59 59) u179 179),Z4105⟩,⟨(R u7 Z710 7),(R Z1762 u97 97),(R u121 Z2941 121),(R u7 Z710 7)⟩,⟨(R u84 Z901 84),(R Z2112 u97 97),Z3327,(R u84 Z901 84)⟩⟩,⟨⟨Z152,(R u57 Z1239 57),Z2418,Z3968⟩,⟨Z493,Z1559,(R u84 Z2683 84),Z4145⟩,⟨Z773,(R (R Z1843 u44 44) u164 164),(R u121 Z3132 121),Z773⟩,⟨(R u84 Z952 84),Z2207,Z3449,(R u84 Z952 84)⟩⟩,⟨⟨Z293,(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),Z2484,Z4011⟩,⟨Z538,(R u93 Z1592 93),(R Z2777 u56 56),Z538⟩,⟨Z798,(R u37 Z1907 37),Z3225,Z798⟩,⟨Z1023,(R Z2270 u124 124),Z3604,Z1023⟩⟩,⟨⟨(R u7 Z344 7),Z1393,Z2560,Z4035⟩,⟨(R u93 Z631 93),Z1657,(R (R Z2855 u103 103) u120 120),(R u93 Z631 93)⟩,⟨Z859,Z2052,Z3263,Z859⟩,⟨Z1108,Z2329,Z3696,Z1108⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1182,Z2377,Z3942⟩,⟨(R u74 Z477 74),(R u30 Z1513 30),Z2639,(R (R Z4110 u56 56) u120 120)⟩,⟨(R u71 Z740 71),(R (R (R Z1787 u3 3) u33 33) u39 39),(R (R u121 Z2945 121) u122 122),(R u71 Z740 71)⟩,⟨(R u84 Z905 84),(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),Z3359,(R u84 Z905 84)⟩⟩,⟨⟨(R (R Z162 u3 3) u20 20),(R u57 Z1251 57),(R Z2432 u103 103),Z3974⟩,⟨Z500,Z1571,(R u37 Z2703 37),Z4152⟩,⟨Z777,Z1865,(R u121 (R u93 Z3144 93) 121),Z777⟩,⟨(R u84 Z999 84),Z2220,Z3496,(R u84 Z999 84)⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u57 Z2490 57),Z4016⟩,⟨(R (R (R (R Z569 u10 10) u28 28) u44 44) u140 140),Z1606,Z2797,(R (R (R (R Z569 u10 10) u28 28) u44 44) u140 140)⟩,⟨Z803,(R u101 Z1934 101),(R (R (R Z3233 u59 59) u64 64) u191 191),Z803⟩,⟨(R u93 Z1058 93),(R Z2275 u124 124),Z3644,(R u93 Z1058 93)⟩⟩,⟨⟨(R u71 Z369 71),(R u84 Z1425 84),(R (R Z2567 u58 58) u178 178),Z4044⟩,⟨(R Z647 u69 69),Z1726,(R u57 Z2924 57),(R Z647 u69 69)⟩,⟨Z873,Z2064,Z3306,Z873⟩,⟨(R Z1124 u94 94),Z2341,Z3750,(R Z1124 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u84 Z1209 84),Z2388,Z3953⟩,⟨(R u74 Z481 74),(R u30 Z1517 30),Z2645,Z4135⟩,⟨(R u71 Z748 71),(R (R (R Z1813 u67 67) u97 97) u103 103),(R u121 Z3039 121),(R u71 Z748 71)⟩,⟨Z917,(R Z2164 u122 122),Z3385,Z917⟩⟩,⟨⟨(R u84 Z183 84),(R u121 Z1271 121),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3979⟩,⟨Z512,(R u93 Z1582 93),(R u101 Z2732 101),(R (R Z4158 u56 56) u120 120)⟩,⟨Z787,Z1870,(R (R (R Z3179 u58 58) u64 64) u190 190),Z787⟩,⟨(R u84 Z1005 84),Z2251,Z3506,(R u84 Z1005 84)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1384,(R u121 Z2519 121),Z4025⟩,⟨(R u74 Z574 74),Z1639,(R Z2802 u120 120),(R u74 Z574 74)⟩,⟨(R u1 Z814 1),(R u101 Z1940 101),Z3246,(R u1 Z814 1)⟩,⟨Z1076,(R u101 Z2307 101),Z3661,Z1076⟩⟩,⟨⟨(R u1 Z401 1),(R u84 Z1434 84),(R Z2588 u122 122),Z4070⟩,⟨(R u74 Z679 74),(R Z1735 u33 33),(R u57 Z2928 57),(R u74 Z679 74)⟩,⟨Z884,(R u57 Z2076 57),Z3317,Z884⟩,⟨Z1129,Z2353,Z3757,Z1129⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u71 Z1158 71),Z2367,Z3824⟩,⟨(R u65 Z431 65),(R (R u93 Z1494 93) u94 94),Z2600,(R (R Z4075 u56 56) u120 120)⟩,⟨(R u74 Z696 74),Z1758,(R u121 Z2938 121),(R u74 Z696 74)⟩,⟨(R u84 Z894 84),(R u121 Z2102 121),Z3323,(R u84 Z894 84)⟩⟩,⟨⟨(R u74 (R u65 Z70 65) 74),Z1222,Z2409,Z3962⟩,⟨(R u74 Z486 74),(R u30 (R Z1525 u29 29) 30),(R u60 Z2655 60),Z4141⟩,⟨Z768,Z1822,(R u57 Z3106 57),Z768⟩,⟨(R u84 Z944 84),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3425,(R u84 Z944 84)⟩⟩,⟨⟨Z287,(R u121 (R u93 Z1280 93) 121),Z2475,Z4008⟩,⟨Z525,Z1588,(R u101 Z2745 101),Z525⟩,⟨Z795,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R (R Z3209 u94 94) u122 122),Z795⟩,⟨(R u84 Z1020 84),Z2262,Z3601,(R u84 Z1020 84)⟩⟩,⟨⟨(R u7 Z341 7),Z1390,(R Z2537 u97 97),(R (R Z4030 u56 56) u120 120)⟩,⟨Z599,(R Z1654 u94 94),Z2821,Z599⟩,⟨(R u65 Z849 65),Z2026,Z3260,(R u65 Z849 65)⟩,⟨Z1103,(R u101 Z2320 101),Z3670,Z1103⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u71 Z1171 71),Z2372,Z3868⟩,⟨(R u74 Z472 74),(R (R u93 Z1498 93) u94 94),(R (R Z2616 u59 59) u179 179),Z4106⟩,⟨(R u7 Z723 7),(R Z1763 u97 97),(R u121 Z2942 121),(R u7 Z723 7)⟩,⟨(R u84 Z902 84),Z2117,Z3328,(R u84 Z902 84)⟩⟩,⟨⟨Z154,(R u57 Z1244 57),Z2420,Z3971⟩,⟨Z496,Z1560,(R u84 Z2689 84),Z4146⟩,⟨Z774,(R (R Z1844 u44 44) u164 164),(R u121 Z3136 121),Z774⟩,⟨(R Z969 u67 67),Z2217,Z3469,(R Z969 u67 67)⟩⟩,⟨⟨(R Z295 u69 69),(R (R Z1336 u94 94) u122 122),Z2485,Z4012⟩,⟨(R Z540 u67 67),(R u93 Z1594 93),Z2784,(R Z540 u67 67)⟩,⟨Z799,(R u37 Z1910 37),Z3226,Z799⟩,⟨(R (R Z1044 u5 5) u29 29),(R Z2272 u124 124),Z3613,(R (R Z1044 u5 5) u29 29)⟩⟩,⟨⟨(R u71 Z361 71),Z1421,(R (R Z2562 u58 58) u178 178),Z4041⟩,⟨(R u93 Z635 93),(R Z1658 u94 94),(R (R Z2856 u103 103) u120 120),(R u93 Z635 93)⟩,⟨Z864,Z2055,Z3293,Z864⟩,⟨Z1112,Z2330,Z3742,Z1112⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1184,Z2382,Z3943⟩,⟨(R u74 Z478 74),(R u30 Z1514 30),Z2642,Z4112⟩,⟨(R u71 Z742 71),(R (R (R Z1788 u3 3) u33 33) u39 39),(R u121 Z3036 121),(R u71 Z742 71)⟩,⟨(R u84 Z906 84),(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),Z3372,(R u84 Z906 84)⟩⟩,⟨⟨(R (R Z164 u3 3) u20 20),(R u121 Z1265 121),(R Z2433 u103 103),Z3975⟩,⟨Z503,Z1572,(R u37 Z2712 37),Z4153⟩,⟨Z778,Z1866,(R u121 (R u93 Z3149 93) 121),Z778⟩,⟨(R u84 Z1001 84),Z2221,Z3500,(R u84 Z1001 84)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u57 Z2493 57),Z4017⟩,⟨(R (R (R (R Z570 u10 10) u28 28) u44 44) u140 140),(R u30 Z1608 30),Z2798,(R (R (R (R Z570 u10 10) u28 28) u44 44) u140 140)⟩,⟨Z804,(R u101 Z1937 101),(R (R (R Z3234 u59 59) u64 64) u191 191),Z804⟩,⟨(R u93 Z1060 93),Z2276,Z3645,(R u93 Z1060 93)⟩⟩,⟨⟨Z386,Z1426,Z2568,(R (R Z4046 u56 56) u120 120)⟩,⟨Z652,Z1728,(R u57 Z2925 57),Z652⟩,⟨Z881,(R u57 Z2067 57),(R (R Z3311 u120 120) u124 124),Z881⟩,⟨(R Z1126 u94 94),Z2342,Z3752,(R Z1126 u94 94)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z1210,Z2389,Z3954⟩,⟨(R u74 Z482 74),(R u30 Z1518 30),Z2646,(R (R Z4136 u56 56) u120 120)⟩,⟨(R u71 Z751 71),(R (R (R Z1814 u67 67) u97 97) u103 103),(R u121 Z3040 121),(R u71 Z751 71)⟩,⟨Z928,Z2170,Z3386,Z928⟩⟩,⟨⟨(R u84 Z184 84),(R u121 (R u93 Z1274 93) 121),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3999⟩,⟨(R Z514 u3 3),(R u93 Z1583 93),(R u101 Z2734 101),Z4160⟩,⟨Z788,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3198,Z788⟩,⟨(R u84 Z1008 84),Z2253,Z3521,(R u84 Z1008 84)⟩⟩,⟨⟨Z334,Z1385,(R u121 Z2523 121),Z4026⟩,⟨(R u74 Z576 74),Z1641,(R Z2803 u120 120),(R u74 Z576 74)⟩,⟨(R u1 Z821 1),(R u101 Z1941 101),Z3247,(R u1 Z821 1)⟩,⟨(R u30 Z1087 30),(R u101 Z2310 101),Z3663,(R u30 Z1087 30)⟩⟩,⟨⟨(R (R Z410 u10 10) u137 137),(R u84 Z1437 84),(R Z2589 u122 122),Z4071⟩,⟨Z680,Z1749,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z680⟩,⟨(R Z885 u20 20),(R u57 Z2080 57),Z3318,(R Z885 u20 20)⟩,⟨(R u7 Z1135 7),Z2358,Z3816,(R u7 Z1135 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u71 Z1163 71),Z2369,Z3825⟩,⟨(R u74 Z467 74),(R (R u93 Z1495 93) u94 94),Z2606,Z4077⟩,⟨(R Z702 u94 94),(R Z1760 u97 97),(R u121 Z2939 121),(R Z702 u94 94)⟩,⟨Z895,(R u121 Z2106 121),Z3324,Z895⟩⟩,⟨⟨(R u65 Z71 65),(R u84 Z1225 84),Z2411,Z3963⟩,⟨(R u74 Z490 74),Z1553,(R u60 Z2661 60),Z4142⟩,⟨Z770,Z1831,(R u57 Z3116 57),Z770⟩,⟨(R u84 Z945 84),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3427,(R u84 Z945 84)⟩⟩,⟨⟨Z288,Z1288,Z2478,Z4009⟩,⟨Z529,(R u93 Z1590 93),Z2748,Z529⟩,⟨Z796,Z1905,(R (R Z3210 u94 94) u122 122),Z796⟩,⟨(R u84 Z1021 84),Z2264,Z3602,(R u84 Z1021 84)⟩⟩,⟨⟨(R u7 Z342 7),Z1391,Z2541,Z4032⟩,⟨(R (R Z623 u5 5) u29 29),(R Z1655 u94 94),Z2824,(R (R Z623 u5 5) u29 29)⟩,⟨(R u65 Z853 65),Z2029,Z3261,(R u65 Z853 65)⟩,⟨Z1105,(R u101 Z2322 101),Z3689,Z1105⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u71 Z1172 71),Z2374,Z3939⟩,⟨(R u74 Z473 74),(R u30 Z1511 30),(R (R Z2618 u59 59) u179 179),Z4108⟩,⟨(R u71 Z733 71),Z1765,(R u121 Z2943 121),(R u71 Z733 71)⟩,⟨(R u84 Z903 84),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3351,(R u84 Z903 84)⟩⟩,⟨⟨Z156,(R u57 Z1245 57),Z2421,Z3972⟩,⟨Z497,Z1562,(R (R Z2694 u120 120) u124 124),(R (R Z4149 u56 56) u120 120)⟩,⟨Z775,Z1854,(R u121 Z3137 121),Z775⟩,⟨(R u84 Z997 84),Z2218,Z3491,(R u84 Z997 84)⟩⟩,⟨⟨(R Z298 u69 69),Z1341,Z2487,(R (R Z4013 u56 56) u120 120)⟩,⟨(R Z541 u67 67),(R u93 Z1595 93),Z2788,(R Z541 u67 67)⟩,⟨Z800,(R u37 Z1913 37),Z3227,Z800⟩,⟨(R u93 Z1051 93),(R Z2273 u124 124),Z3632,(R u93 Z1051 93)⟩⟩,⟨⟨(R u71 Z364 71),(R u84 Z1422 84),(R (R Z2563 u58 58) u178 178),Z4042⟩,⟨(R u93 Z641 93),Z1712,(R (R Z2857 u103 103) u120 120),(R u93 Z641 93)⟩,⟨Z869,(R (R Z2058 u103 103) u120 120),Z3294,Z869⟩,⟨Z1121,Z2333,Z3745,Z1121⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1196,Z2383,Z3945⟩,⟨(R u74 Z479 74),(R u30 Z1515 30),Z2643,Z4132⟩,⟨(R u71 Z745 71),(R (R (R Z1791 u3 3) u33 33) u39 39),(R u121 Z3037 121),(R u71 Z745 71)⟩,⟨Z909,Z2144,Z3382,Z909⟩⟩,⟨⟨(R u84 Z179 84),(R u121 (R u93 Z1268 93) 121),Z2435,(R (R Z3976 u56 56) u120 120)⟩,⟨Z505,(R u93 Z1580 93),(R Z2722 u181 181),(R (R Z4154 u56 56) u120 120)⟩,⟨Z779,Z1868,(R u121 (R u93 Z3150 93) 121),Z779⟩,⟨(R u84 Z1002 84),Z2222,Z3501,(R u84 Z1002 84)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u57 Z2497 57),Z4019⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R u30 Z1609 30),Z2799,(R (R (R Z571 u28 28) u44 44) u140 140)⟩,⟨Z808,(R u101 Z1938 101),(R (R (R Z3236 u59 59) u64 64) u191 191),Z808⟩,⟨(R u93 Z1067 93),(R u37 Z2278 37),Z3647,(R u93 Z1067 93)⟩⟩,⟨⟨Z387,(R u84 Z1428 84),Z2570,Z4048⟩,⟨(R u30 Z668 30),Z1729,(R u57 Z2926 57),(R u30 Z668 30)⟩,⟨Z882,(R u57 Z2070 57),(R (R Z3315 u120 120) u124 124),Z882⟩,⟨(R Z1127 u94 94),Z2345,Z3754,(R Z1127 u94 94)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R u84 Z1213 84),Z2392,(R (R Z3956 u56 56) u120 120)⟩,⟨(R u74 Z483 74),(R u30 Z1519 30),Z2647,Z4138⟩,⟨Z754,(R (R (R Z1817 u67 67) u97 97) u103 103),(R u121 Z3041 121),Z754⟩,⟨Z932,Z2185,Z3388,Z932⟩⟩,⟨⟨(R u84 Z186 84),(R u121 Z1276 121),(R (R (R Z2461 u44 44) u64 64) u176 176),Z4000⟩,⟨(R Z515 u3 3),Z1584,(R u101 Z2736 101),(R (R Z4163 u56 56) u120 120)⟩,⟨Z790,(R u101 Z1891 101),(R Z3205 u122 122),Z790⟩,⟨(R u84 Z1009 84),Z2254,Z3545,(R u84 Z1009 84)⟩⟩,⟨⟨(R u7 Z335 7),Z1386,(R u121 Z2525 121),Z4027⟩,⟨Z577,Z1651,(R Z2805 u120 120),Z577⟩,⟨(R u65 Z840 65),Z1957,Z3257,(R u65 Z840 65)⟩,⟨(R u30 Z1091 30),(R u101 Z2311 101),Z3665,(R u30 Z1091 30)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R Z1443 u124 124),(R Z2591 u122 122),Z4072⟩,⟨(R u74 Z683 74),Z1750,(R u121 Z2935 121),(R u74 Z683 74)⟩,⟨(R Z887 u20 20),(R u121 Z2093 121),Z3319,(R Z887 u20 20)⟩,⟨(R u7 Z1139 7),Z2359,Z3820,(R u7 Z1139 7)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
