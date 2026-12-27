import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (node (lf 548899) (lf 3260747) (lf 548899) (lf 548899)) (lf 15369281699) (lf 1695949) (lf 9076870068535266164902)) (node (node (lf 918828892453707908) (lf 3375485) (lf 918828892453707908) (lf 918828892453707908)) (lf 8707655931444491223180) (lf 51132995624981) (lf 139104127393965)) (node (node (lf 7822122132367603810436) (lf 10469531676) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1396149972701069334) (lf 9150593986187843240088) (lf 16980598971)) (node (node (lf 6375612447) (lf 138551351017536) (lf 6375612447) (lf 6375612447)) (lf 565315) (lf 53332690051105) (lf 3473689))) (node (node (node (lf 4630683653) (lf 3539285) (lf 4630683653) (lf 4630683653)) (lf 6912598055) (lf 100344827939109294114897932) (lf 16712016101)) (node (node (lf 5436088337) (lf 10469212167) (lf 5436088337) (lf 5436088337)) (lf 12819226795) (lf 972894631594852500) (lf 17248919785)) (node (node (lf 13745439023113) (lf 13087604776) (lf 13745439023113) (lf 13745439023113)) (lf 138001260044443) (lf 53332555817045) (lf 210014909087838)) (node (node (lf 1318945) (lf 16913031292) (lf 1318945) (lf 1318945)) (lf 97926090784102505085681668) (lf 9445746397716005126304) (lf 3408169))) (node (node (node (lf 581639) (lf 3375461) (lf 581639) (lf 581639)) (lf 10920940892388331913224) (lf 1695943) (lf 16040960235)) (node (node (lf 5570224147) (lf 14228185172) (lf 5570224147) (lf 5570224147)) (lf 106114751783085) (lf 9076770979996205891734) (lf 2056439)) (node (node (lf 10404368998033204142098) (lf 13892943916) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1423172670513840156) (lf 139103053766813) (lf 3227907)) (node (node (lf 106113677910173) (lf 15302516836) (lf 106113677910173) (lf 106113677910173)) (lf 56630687899719) (lf 59930430972003) (lf 3522871))) (node (node (node (lf 110512261177481) (lf 3342701) (lf 110512261177481) (lf 110512261177481)) (lf 1053937981860438178) (lf 1728595) (lf 13429720636300764741676)) (node (node (lf 86321931657363) (lf 10201096216) (lf 86321931657363) (lf 86321931657363)) (lf 1532083) (lf 119311441764505) (lf 16712130793)) (node (node (lf 88521223397517) (lf 123157785346106) (lf 88521223397517) (lf 88521223397517)) (lf 106115691405487) (lf 9298167940976408625308) (lf 3162383)) (node (node (lf 11208532131) (lf 138552827412566) (lf 11208532131) (lf 11208532131)) (lf 99135754527523827993837576) (lf 1062977070777794724) (lf 3547567)))) (node (node (node (node (lf 1335429) (lf 3457357) (lf 1335429) (lf 1335429)) (lf 11342749829) (lf 1794255) (lf 57731273498665)) (node (node (lf 1302673) (lf 3473789) (lf 1302673) (lf 1302673)) (lf 1433647) (lf 12544200349672429731860) (lf 7449960495)) (node (node (lf 5838675991) (lf 13892812828) (lf 5838675991) (lf 5838675991)) (lf 1384601) (lf 6376087635) (lf 2072701)) (node (node (lf 6375596055) (lf 14228676692) (lf 6375596055) (lf 6375596055)) (lf 1614019) (lf 106389051217826615441096736) (lf 3277083))) (node (node (node (lf 11074084997) (lf 3473751) (lf 11074084997) (lf 11074084997)) (lf 1384489) (lf 14832738501) (lf 136904835899561)) (node (node (lf 14026940557) (lf 11543085063) (lf 14026940557) (lf 14026940557)) (lf 16040583343) (lf 12617996333166656897094) (lf 1153052362330144944)) (node (node (lf 10330573015638421454856) (lf 116559507521576) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 1126004372998013082) (lf 53332555767885) (lf 1720442135247568958)) (node (node (lf 53330676293663) (lf 117661166649416) (lf 53330676293663) (lf 53330676293663)) (lf 112713432342661) (lf 6913040483) (lf 3522857))) (node (node (node (lf 1630343) (lf 3506533) (lf 1630343) (lf 1630343)) (lf 32438613270563) (lf 53331750395977) (lf 16040943843)) (node (node (lf 10403111059) (lf 15033491552) (lf 10403111059) (lf 10403111059)) (lf 11879686313) (lf 53332287348821) (lf 2056419)) (node (node (lf 120407194837147) (lf 125355869110316) (lf 120407194837147) (lf 120407194837147)) (lf 4362592315) (lf 139103322218701) (lf 3326211)) (node (node (lf 106113677893777) (lf 16912449615) (lf 106113677893777) (lf 106113677893777)) (lf 127008023060679) (lf 59930430971973) (lf 3522875))) (node (node (node (lf 15944059559941) (lf 3309935) (lf 15944059559941) (lf 15944059559941)) (lf 3288703013) (lf 6107619411) (lf 15906726061)) (node (node (lf 117108525670547) (lf 13892780056) (lf 117108525670547) (lf 117108525670547)) (lf 12550824083) (lf 119311441666201) (lf 16712016089)) (node (node (lf 88521223348365) (lf 138550948364346) (lf 88521223348365) (lf 88521223348365)) (lf 1581121) (lf 6510338135) (lf 3293455)) (node (node (lf 12013854883) (lf 138553498501216) (lf 12013854883) (lf 12013854883)) (lf 119310502125765) (lf 13208364209916567371814) (lf 3227975)))) (node (node (node (node (lf 1335443) (lf 3342673) (lf 1335443) (lf 1335443)) (lf 125905692565637) (lf 1053962173398220994) (lf 1621353596925313064)) (node (node (lf 1695903) (lf 3383707) (lf 1695903) (lf 1695903)) (lf 7449468971) (lf 119311307530437) (lf 16040943791)) (node (node (lf 87421443301523) (lf 125354795368476) (lf 87421443301523) (lf 87421443301523)) (lf 136352328122520) (lf 16846135515) (lf 139105067180253)) (node (node (lf 12819112095) (lf 15033983072) (lf 12819112095) (lf 12819112095)) (lf 1613893) (lf 12986944727638820388896) (lf 3522847))) (node (node (node (lf 13221601413) (lf 3318163) (lf 13221601413) (lf 13221601413)) (lf 57727649128487) (lf 14832738445) (lf 15638012073)) (node (node (lf 14027071633) (lf 12885426183) (lf 14027071633) (lf 14027071633)) (lf 35737416622125) (lf 119311441748167) (lf 1153051262549885104)) (node (node (lf 14563877015) (lf 126455112319016) (lf 14563877015) (lf 14563877015)) (lf 8389140539) (lf 68725987057693) (lf 17249050849)) (node (node (lf 35736342732817) (lf 16644636744) (lf 35736342732817) (lf 35736342732817)) (lf 125908377247941) (lf 15504023779) (lf 3359023))) (node (node (node (lf 40134925950981) (lf 3424615) (lf 40134925950981) (lf 40134925950981)) (lf 10994736881380318609451) (lf 12396644407632502292496) (lf 9224444023324234498218)) (node (node (lf 15944596496403) (lf 2031751) (lf 15944596496403) (lf 15944596496403)) (lf 12953460905) (lf 48934106505241) (lf 1859763)) (node (node (lf 102815008776339) (lf 105565599039546) (lf 102815008776339) (lf 102815008776339)) (lf 4362592303) (lf 121510330736797) (lf 3457285)) (node (node (lf 8264866511433774596240) (lf 125358553464916) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 1646665) (lf 13134550210374361710628) (lf 3326269))) (node (node (node (lf 95117487743109) (lf 3391859) (lf 95117487743109) (lf 95117487743109)) (lf 7315234829) (lf 14698586323) (lf 16980484325)) (node (node (lf 117108525703317) (lf 125354526933016) (lf 117108525703317) (lf 117108525703317)) (lf 11946721428) (lf 136903762026697) (lf 8389615723)) (node (node (lf 720662262378037388) (lf 12885549120) (lf 720662262378037388) (lf 720662262378037388)) (lf 12953575601) (lf 6376054815) (lf 3457297)) (node (node (lf 24741763391523) (lf 16644882534) (lf 24741763391523) (lf 24741763391523)) (lf 8560226109437932765320) (lf 131407277777095) (lf 3408201)))) (node (node (node (node (lf 1089541) (lf 3391829) (lf 1089541) (lf 1089541)) (lf 2751782947) (lf 7315529805) (lf 16712016103)) (node (node (lf 2214731785) (lf 3506559) (lf 2214731785) (lf 2214731785)) (lf 11879702695) (lf 119311307415701) (lf 17248936173)) (node (node (lf 711652314142883974) (lf 94569274638376) (lf 711652314142883974) (lf 711652314142883974)) (lf 94905178124557991190806554) (lf 14698569883) (lf 140754468946140)) (node (node (lf 14966579355) (lf 15436636262) (lf 14966579355) (lf 14966579355)) (lf 46734143692805) (lf 123709890896033) (lf 3457315))) (node (node (node (lf 7231862348606289805445) (lf 3473761) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 10920688686960707141640) (lf 647239) (lf 7315742819)) (node (node (lf 1543675923) (lf 13422362631) (lf 1543675923) (lf 1543675923)) (lf 35737416605713) (lf 118211661586583) (lf 811091)) (node (node (lf 14563877001) (lf 105564659515436) (lf 14563877001) (lf 14563877001)) (lf 4362444829) (lf 139103322218715) (lf 17248821441)) (node (node (lf 53330676293657) (lf 14362001487) (lf 53330676293657) (lf 53330676293657)) (lf 7822338331541218279556) (lf 15504007331) (lf 3408183))) (node (node (node (lf 40134926082057) (lf 3211625) (lf 40134926082057) (lf 40134926082057)) (lf 129204227498147) (lf 15101206729) (lf 68726792478765)) (node (node (lf 46731190542357) (lf 92369177608216) (lf 46731190542357) (lf 46731190542357)) (lf 417827) (lf 53332287234073) (lf 16712130775)) (node (node (lf 1286173) (lf 12482895930) (lf 1286173) (lf 1286173)) (lf 516155) (lf 8265136760400524181660) (lf 3547567)) (node (node (lf 6644080675) (lf 123159664394326) (lf 6644080675) (lf 6644080675)) (lf 44535120437257) (lf 1062977070778040516) (lf 3440961))) (node (node (node (lf 112710479093893) (lf 3252619) (lf 112710479093893) (lf 112710479093893)) (lf 130303739125901) (lf 14698569875) (lf 16980484269)) (node (node (lf 10537312389) (lf 92369446043676) (lf 10537312389) (lf 10537312389)) (lf 170428463464486) (lf 136904298930329) (lf 1007707)) (node (node (lf 990879889489035404) (lf 123158187999296) (lf 990879889489035404) (lf 990879889489035404)) (lf 12953460897) (lf 1008928926708908190) (lf 3326231)) (node (lf 55528088969221) (lf 630851) (lf 9076870068535266394310) (lf 3539273))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3293515) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11611218085) (lf 1679555) (lf 9076870067985174806694)) (node (node (lf 139271) (lf 3391869) (lf 139271) (lf 139271)) (lf 1062946280693907596) (lf 46734814781461) (lf 9298226494919463764140)) (node (node (lf 1237015) (lf 13087506460) (lf 1237015) (lf 1237015)) (lf 1581225) (lf 9150562459341049888920) (lf 16846250171)) (node (node (lf 2080595991) (lf 13422362691) (lf 2080595991) (lf 2080595991)) (lf 581699) (lf 53332689952801) (lf 3490073))) (node (node (node (lf 4630814725) (lf 3359063) (lf 4630814725) (lf 4630814725)) (lf 88859811084653856798556166) (lf 14027432133) (lf 15638241481)) (node (node (lf 5436219409) (lf 10470088732) (lf 5436219409) (lf 5436219409)) (lf 16040452267) (lf 990909030104334484) (lf 15906709713)) (node (node (lf 48929945346057) (lf 109962437656616) (lf 48929945346057) (lf 48929945346057)) (lf 855786745484361882) (lf 68725987057755) (lf 210014909087806)) (node (node (lf 18144022470681) (lf 13422420040) (lf 18144022470681) (lf 18144022470681)) (lf 97926681079912863791333380) (lf 9445746397715736690848) (lf 3424553))) (node (node (node (lf 1122439) (lf 3391845) (lf 1122439) (lf 1122439)) (lf 11879653541) (lf 1827023) (lf 15906726115)) (node (node (lf 10134659219) (lf 14362001415) (lf 10134659219) (lf 10134659219)) (lf 11879702701) (lf 9076798002144061472918) (lf 2023651)) (node (node (lf 10404369013426501148690) (lf 116559775957036) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1423205655862673436) (lf 123709890928845) (lf 3252619)) (node (node (lf 123708011454623) (lf 15436734566) (lf 123708011454623) (lf 123708011454623)) (lf 98530627489893313900199942) (lf 57731139264581) (lf 3359035))) (node (node (node (lf 6198790635083801870468) (lf 3211631) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1053944579064422562) (lf 5839167571) (lf 13429788191944845393964)) (node (node (lf 10268876947) (lf 13087473688) (lf 10268876947) (lf 10268876947)) (lf 1466531) (lf 123709622509769) (lf 16712130777)) (node (node (lf 121506840682651) (lf 125356808634426) (lf 121506840682651) (lf 121506840682651)) (lf 106115691405471) (lf 1826911) (lf 3211535)) (node (node (lf 11476967587) (lf 125359358771296) (lf 11476967587) (lf 11476967587)) (lf 99135754527527676485877768) (lf 1892455) (lf 3342661)))) (node (node (node (node (lf 1597573) (lf 3178833) (lf 1597573) (lf 1597573)) (lf 15369314469) (lf 1925327) (lf 57731273269289)) (node (node (lf 1433745) (lf 3506557) (lf 1433745) (lf 1433745)) (lf 3288719403) (lf 12544182333624451366932) (lf 7449927727)) (node (node (lf 5838659603) (lf 116558702215196) (lf 5838659603) (lf 5838659603)) (lf 2039977) (lf 104576584825608357357961242) (lf 8389501021)) (node (node (lf 86441664369572614550798358) (lf 14362001475) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1630403) (lf 12986944728738600517664) (lf 3326235))) (node (node (node (lf 13221568645) (lf 3490135) (lf 13221568645) (lf 13221568645)) (lf 26940786663461) (lf 15906480325) (lf 128108474212521)) (node (node (lf 10805715081) (lf 11543830572) (lf 10805715081) (lf 10805715081)) (lf 8781505959783715651750) (lf 12617996333166656897046) (lf 1071986469257216176)) (node (node (lf 10330573015638421438472) (lf 117659019165736) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 1126002723126591642) (lf 68725987057749) (lf 17249050873)) (node (node (lf 18143888220177) (lf 123158724870216) (lf 18143888220177) (lf 18143888220177)) (lf 125908377215173) (lf 7181475939) (lf 3195179))) (node (node (node (lf 1122313) (lf 3539301) (lf 1122313) (lf 1122313)) (lf 58826892337187) (lf 53331750395921) (lf 16846282987)) (node (node (lf 14161240211) (lf 15301927012) (lf 14161240211) (lf 14161240211)) (lf 106114751766673) (lf 48934106603545) (lf 2056403)) (node (node (lf 102814874558611) (lf 126455380754476) (lf 102814874558611) (lf 102814874558611)) (lf 4362592303) (lf 123709890863261) (lf 3350935)) (node (node (lf 123708011454621) (lf 16913129596) (lf 123708011454621) (lf 123708011454621)) (lf 7896134315035445444742) (lf 59930162274341) (lf 3195197))) (node (node (node (lf 24740957921293) (lf 3342703) (lf 24740957921293) (lf 24740957921293)) (lf 3288702989) (lf 5839151123) (lf 139104127639781)) (node (node (lf 14295408787) (lf 116558433779736) (lf 14295408787) (lf 14295408787)) (lf 1466533) (lf 123709622493385) (lf 1153058410315186392)) (node (node (lf 121506840682645) (lf 12885450816) (lf 121506840682645) (lf 121506840682645)) (lf 4362592289) (lf 53332690001951) (lf 3326223)) (node (node (lf 15235113123) (lf 126459138850916) (lf 15235113123) (lf 15235113123)) (lf 119311039013063) (lf 13208337187768711561254) (lf 3260743)))) (node (node (node (node (lf 1597587) (lf 3227987) (lf 1597587) (lf 1597587)) (lf 15369281669) (lf 1679437) (lf 15638257893)) (node (node (lf 1695919) (lf 3408255) (lf 1695919) (lf 1695919)) (lf 7449468967) (lf 117112149942421) (lf 16040911023)) (node (node (lf 118207768879251) (lf 126454307012636) (lf 118207768879251) (lf 118207768879251)) (lf 1531963) (lf 14832853147) (lf 141304224653533)) (node (node (lf 14966595743) (lf 15301640259) (lf 14966595743) (lf 14966595743)) (lf 46734412161093) (lf 141302345490653) (lf 3178785))) (node (node (node (lf 11074183301) (lf 3375457) (lf 11074183301) (lf 11074183301)) (lf 57727112241161) (lf 15906480269) (lf 9150634525732254580904)) (node (node (lf 14027202705) (lf 12886007872) (lf 14027202705) (lf 14027202705)) (lf 35737416622121) (lf 122610110881991) (lf 1007715)) (node (node (lf 119307280490633) (lf 16644374568) (lf 119307280490633) (lf 119307280490633)) (lf 3959791645) (lf 68725718556749) (lf 17249050817)) (node (node (lf 53330676293661) (lf 138551887888456) (lf 53330676293661) (lf 53330676293661)) (lf 117111747289221) (lf 15772459235) (lf 3457327))) (node (node (node (lf 22541666230281) (lf 3457383) (lf 22541666230281) (lf 22541666230281)) (lf 96218878664867) (lf 14027432137) (lf 1941613)) (node (node (lf 46730922074131) (lf 16912449543) (lf 46730922074131) (lf 46730922074131)) (lf 12953460881) (lf 53332287332425) (lf 1728691)) (node (node (lf 120409073868947) (lf 12482797626) (lf 120409073868947) (lf 120409073868947)) (lf 4362592287) (lf 139103053717661) (lf 3482023)) (node (node (lf 8265006124671624741008) (lf 126458065109076) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 44535120453701) (lf 13134568224772871192612) (lf 3350935))) (node (node (node (lf 95118293082253) (lf 3424627) (lf 95118293082253) (lf 95118293082253)) (lf 97318390292645) (lf 14295916691) (lf 15906676941)) (node (node (lf 10268876933) (lf 126454038577176) (lf 10268876933) (lf 10268876933)) (lf 4228276247) (lf 119311307448473) (lf 8389615707)) (node (node (lf 990879889489084564) (lf 13893107776) (lf 990879889489084564) (lf 990879889489084564)) (lf 12953575585) (lf 123710025195735) (lf 3277077)) (node (node (lf 55528088969251) (lf 138553901154406) (lf 55528088969251) (lf 55528088969251)) (lf 8560262138234951729288) (lf 135805324288167) (lf 3424585)))) (node (node (node (node (lf 2483101701) (lf 3424597) (lf 2483101701) (lf 2483101701)) (lf 3154452519) (lf 5436448781) (lf 15638257865)) (node (node (lf 3288473609) (lf 3539327) (lf 3288473609) (lf 3288473609)) (lf 12819243183) (lf 121510330671253) (lf 16040960209)) (node (node (lf 963857191877664902) (lf 102265856147496) (lf 963857191877664902) (lf 963857191877664902)) (lf 105015911211163) (lf 16846119067) (lf 139105000063196)) (node (node (lf 12819095703) (lf 2031683) (lf 12819095703) (lf 12819095703)) (lf 55530236715013) (lf 123709622460577) (lf 3506467))) (node (node (node (lf 73735) (lf 3490145) (lf 73735) (lf 73735)) (lf 10920940892388331929636) (lf 778319) (lf 7315742763)) (node (node (lf 1812111379) (lf 13422878792) (lf 1812111379) (lf 1812111379)) (lf 35737416572945) (lf 9076798002144061571270) (lf 811059)) (node (node (lf 7969714099905612644488) (lf 11543273516) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 8389140525) (lf 123709890977949) (lf 1157563659344150720)) (node (node (lf 53330676293649) (lf 14362992726) (lf 53330676293649) (lf 53330676293649)) (lf 8412634141899923931268) (lf 15772442787) (lf 3424567))) (node (node (node (lf 79791760605864921497911300) (lf 3228009) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 129205167038635) (lf 14027399313) (lf 68726792429645)) (node (node (lf 46730922074117) (lf 94568200896536) (lf 46730922074117) (lf 46730922074117)) (lf 417811) (lf 123709622509781) (lf 16577781975)) (node (node (lf 2214830101) (lf 13893058618) (lf 2214830101) (lf 2214830101)) (lf 4228341791) (lf 9298167940976811344028) (lf 3227913)) (node (node (lf 6644097059) (lf 125358687682646) (lf 6644097059) (lf 6644097059)) (lf 57729796874249) (lf 1062977070778040484) (lf 3473729))) (node (node (node (lf 112711552966797) (lf 3449251) (lf 112711552966797) (lf 112711552966797)) (lf 130303739076749) (lf 8043744303020015894674) (lf 15906480301)) (node (node (lf 117108525670533) (lf 94568469331996) (lf 117108525670533) (lf 117108525670533)) (lf 170428463464470) (lf 136903761928345) (lf 1007675)) (node (node (lf 1302559) (lf 125357211287616) (lf 1302559) (lf 1302559)) (lf 17248559265) (lf 1004422578034032798) (lf 3375385)) (node (lf 55528357404677) (lf 876621) (lf 9076870068535266394278) (lf 3162443))))) (node (node (node (node (node (lf 1106053) (lf 3342667) (lf 1106053) (lf 1106053)) (lf 95119098552453) (lf 1794253) (lf 1908841)) (node (node (lf 385041) (lf 3416479) (lf 385041) (lf 385041)) (lf 1062944631225090188) (lf 51132995510293) (lf 1957999)) (node (node (lf 1677910035) (lf 109961632350236) (lf 1677910035) (lf 1677910035)) (lf 1581209) (lf 9150593986187843141784) (lf 16846119099)) (node (node (lf 6375596059) (lf 13423370312) (lf 6375596059) (lf 6375596059)) (lf 680003) (lf 53332555735073) (lf 3522841))) (node (node (node (lf 78582687194285503361908741) (lf 3408215) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 127005338427555) (lf 14832771277) (lf 15638241449)) (node (node (lf 82209907429036952849055752) (lf 11274616839) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 12819226791) (lf 990910679573102740) (lf 17248919761)) (node (node (lf 10330573015638421454868) (lf 11274936360) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 1126004372998078634) (lf 53332555816989) (lf 210014908956734)) (node (node (lf 35736342749209) (lf 13893173320) (lf 35736342749209) (lf 35736342749209)) (lf 117111747322053) (lf 9445746396616225063072) (lf 3457321))) (node (node (node (lf 1237127) (lf 3424613) (lf 1237127) (lf 1237127)) (lf 8560081976655523119240) (lf 1958095) (lf 16846266603)) (node (node (lf 10403094675) (lf 14362402902) (lf 10403094675) (lf 10403094675)) (lf 12953460911) (lf 9076798001593970114710) (lf 2023635)) (node (node (lf 87421711769747) (lf 117659287601196) (lf 87421711769747) (lf 87421711769747)) (lf 1564735) (lf 139103322218709) (lf 3260675)) (node (node (lf 88521223381137) (lf 2031695) (lf 88521223381137) (lf 88521223381137)) (lf 98531217785703672605851654) (lf 59930162520133) (lf 3391803))) (node (node (node (lf 7379454317793297612932) (lf 3244399) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 1417261) (lf 6107603027) (lf 15906726117)) (node (node (lf 117108257235091) (lf 109961363914776) (lf 117108257235091) (lf 117108257235091)) (lf 1466515) (lf 136904298930391) (lf 17249018089)) (node (node (lf 121506572230805) (lf 126456320278586) (lf 121506572230805) (lf 121506572230805)) (lf 105565935485086) (lf 53332690034775) (lf 3244303)) (node (node (lf 15235063971) (lf 126458870415456) (lf 15235063971) (lf 15235063971)) (lf 99135754527527676485861384) (lf 61029942616103) (lf 3162439)))) (node (node (node (node (lf 1204359) (lf 3211601) (lf 1204359) (lf 1204359)) (lf 11611185285) (lf 1794243) (lf 57731139051561)) (node (node (lf 1695889) (lf 3539325) (lf 1695889) (lf 1695889)) (lf 3288719399) (lf 12544200349672429617172) (lf 13503516619794991923246)) (node (node (lf 5838725143) (lf 117658213859356) (lf 5838725143) (lf 5838725143)) (lf 2039961) (lf 14967087323) (lf 1711436586065690716)) (node (node (lf 10805829787) (lf 14362894422) (lf 10805829787) (lf 10805829787)) (lf 1728707) (lf 12986944728738600452128) (lf 3440925))) (node (node (node (lf 10000375941) (lf 3539287) (lf 10000375941) (lf 10000375941)) (lf 22542605918217) (lf 13758931085) (lf 16712016073)) (node (node (lf 11879456905) (lf 12482723847) (lf 11879456905) (lf 11879456905)) (lf 1450033) (lf 12617969311018801217558) (lf 1153052362329948336)) (node (node (lf 10805780631) (lf 123156577386536) (lf 10805780631) (lf 10805780631)) (lf 4362559533) (lf 53332555767837) (lf 141304224751841)) (node (node (lf 35736342732825) (lf 125357748158536) (lf 35736342732825) (lf 35736342732825)) (lf 117111478853765) (lf 6778806307) (lf 3309867))) (node (node (node (lf 22541666164741) (lf 3359079) (lf 22541666164741) (lf 22541666164741)) (lf 32438747488291) (lf 53331750363153) (lf 16040943787)) (node (node (lf 7748434236364146507923) (lf 15436144742) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12953460909) (lf 53332287348809) (lf 2056371)) (node (node (lf 120407060603027) (lf 16644407340) (lf 120407060603027) (lf 120407060603027)) (lf 4362592287) (lf 139103322218653) (lf 3391749)) (node (node (lf 123708011454609) (lf 117661971955796) (lf 123708011454609) (lf 123708011454609)) (lf 8486430125394151096454) (lf 13134568226422340206660) (lf 3244349))) (node (node (node (lf 24740957888517) (lf 3482023) (lf 24740957888517) (lf 24740957888517)) (lf 7315267629) (lf 102157552558725185994768402) (lf 130307900350637)) (node (node (lf 86321931657349) (lf 117657945423896) (lf 86321931657349) (lf 86321931657349)) (lf 1466517) (lf 136904298930389) (lf 2056315)) (node (node (lf 121506840682637) (lf 13087801408) (lf 121506840682637) (lf 121506840682637)) (lf 4362477601) (lf 6510338079) (lf 3375377)) (node (node (lf 8338730055520019054755) (lf 16644866148) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 128107668906121) (lf 13208364209366475784230) (lf 3342663)))) (node (node (node (node (lf 1597603) (lf 3277139) (lf 1597603) (lf 1597603)) (lf 8412490009117514285188) (lf 5436448837) (lf 136904835916005)) (node (node (lf 927837191354318982) (lf 3441023) (lf 927837191354318982) (lf 927837191354318982)) (lf 7449600047) (lf 121510599237829) (lf 1076488969238724782)) (node (node (lf 118208171548823) (lf 16644276252) (lf 118208171548823) (lf 118208171548823)) (lf 4228341803) (lf 14967070931) (lf 1153060609606910172)) (node (node (lf 10671579287) (lf 15302418532) (lf 10671579287) (lf 10671579287)) (lf 55530505183301) (lf 123709890961617) (lf 3391779))) (node (node (node (lf 13221666949) (lf 3408225) (lf 13221666949) (lf 13221666949)) (lf 26940786647049) (lf 8707854109071898083468) (lf 1925227)) (node (node (lf 7674638256168252833928) (lf 1105987) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35737416605737) (lf 135804653084887) (lf 1007699)) (node (node (lf 14563877013) (lf 138549740404776) (lf 14563877013) (lf 14563877013)) (lf 8389091373) (lf 68725718556701) (lf 17249018081)) (node (node (lf 35736342700049) (lf 14227767375) (lf 35736342700049) (lf 35736342700049)) (lf 125908377182341) (lf 15369789603) (lf 3309873))) (node (node (node (lf 40133852274697) (lf 3506535) (lf 40133852274697) (lf 40133852274697)) (lf 102816082665643) (lf 15101206733) (lf 68726792478821)) (node (node (lf 46731190509587) (lf 16912539772) (lf 46731190509587) (lf 46731190509587)) (lf 1466419) (lf 53332287332377) (lf 1126035161941164210)) (node (node (lf 981871590655615122) (lf 13087752250) (lf 981871590655615122) (lf 981871590655615122)) (lf 4228341807) (lf 139103053652125) (lf 3514795)) (node (node (lf 1335331) (lf 16644735060) (lf 1335331) (lf 1335331)) (lf 44535120453641) (lf 13134568226422339960868) (lf 3375425))) (node (node (node (lf 112710479126669) (lf 3506547) (lf 112710479126669) (lf 112710479126669)) (lf 95119232770189) (lf 14698602707) (lf 15906676909)) (node (node (lf 117108257235077) (lf 16644243480) (lf 117108257235077) (lf 117108257235077)) (lf 3422871575) (lf 136903762026649) (lf 8389615675)) (node (node (lf 990879889489084556) (lf 116561118134336) (lf 990879889489084556) (lf 990879889489084556)) (lf 17248559295) (lf 123710025195679) (lf 3211543)) (node (node (lf 24741763391493) (lf 16913465468) (lf 24741763391493) (lf 24741763391493)) (lf 8560262142083443769480) (lf 131407143526599) (lf 3457353)))) (node (node (node (node (lf 4630585349) (lf 3473749) (lf 4630585349) (lf 4630585349)) (lf 6912548903) (lf 6241755205) (lf 15638257833)) (node (node (lf 5435957257) (lf 10200743943) (lf 5435957257) (lf 5435957257)) (lf 16040468655) (lf 990910679573217476) (lf 16040960177)) (node (node (lf 1253401) (lf 105564391079976) (lf 1253401) (lf 1253401)) (lf 138001528610971) (lf 9224371956933029675162) (lf 140754468831452)) (node (node (lf 14966579351) (lf 2031811) (lf 14966579351) (lf 14966579351)) (lf 55531042086981) (lf 9445746397716005191888) (lf 3211559))) (node (node (node (lf 188423) (lf 3514795) (lf 188423) (lf 188423)) (lf 10920940888539839889416) (lf 909391) (lf 7449960547)) (node (node (lf 5570207763) (lf 1695879) (lf 5570207763) (lf 5570207763)) (lf 11215841098488869093392) (lf 8191327264458147414166) (lf 679987)) (node (node (lf 1269787) (lf 13087637548) (lf 1269787) (lf 1269787)) (lf 8389140509) (lf 139103053766869) (lf 3187075)) (node (node (lf 87046201075363972919820304) (lf 15033172047) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 8412670172895966150788) (lf 8634112179769926238370) (lf 3473719))) (node (node (node (lf 110510650499205) (lf 3244397) (lf 110510650499205) (lf 110510650499205)) (lf 129205167055019) (lf 15101206673) (lf 68726792429613)) (node (node (lf 46731190509573) (lf 102264782405656) (lf 46731190509573) (lf 46731190509573)) (lf 3959840803) (lf 119311441764553) (lf 136356019618006)) (node (node (lf 6241361941) (lf 116560715481146) (lf 6241361941) (lf 6241361941)) (lf 516143) (lf 9298167940976811278492) (lf 3326217)) (node (node (lf 6644129827) (lf 126458199326806) (lf 6644129827) (lf 6644129827)) (lf 99135754527527676485877828) (lf 1044961022799544484) (lf 3506497))) (node (node (node (lf 918820095555379332) (lf 3187075) (lf 918820095555379332) (lf 918820095555379332)) (lf 792728653582860428) (lf 1744981) (lf 139104127590605)) (node (node (lf 14295474325) (lf 102265050841116) (lf 14295474325) (lf 14295474325)) (lf 170427658059798) (lf 9150593986187843240136) (lf 16980599019)) (node (node (lf 2214846487) (lf 126456722931776) (lf 2214846487) (lf 2214846487)) (lf 1153027620231053472) (lf 1843297) (lf 3408153)) (node (lf 11342749859) (lf 876611) (lf 8781695141208057757862) (lf 3195211))))) (node (node (node (node (node (lf 1204357) (lf 3391821) (lf 1204357) (lf 1204357)) (lf 125905692598437) (lf 1925325) (lf 57731273498697)) (node (node (lf 9961593105864873607174) (lf 3441021) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1062946280693858444) (lf 12544200349672429731908) (lf 7449960551)) (node (node (lf 2080579607) (lf 10469629980) (lf 2080579607) (lf 2080579607)) (lf 2040001) (lf 9150593986187708924056) (lf 1135045110511911098)) (node (node (lf 4228112407) (lf 14227767363) (lf 4228112407) (lf 4228112407)) (lf 811075) (lf 12986944728738600517712) (lf 3244315))) (node (node (node (lf 10000343173) (lf 3424599) (lf 10000343173) (lf 10000343173)) (lf 783718705347707014) (lf 15906513101) (lf 136904835899593)) (node (node (lf 10805715085) (lf 11275395112) (lf 10805715085) (lf 10805715085)) (lf 16040452263) (lf 1761367) (lf 1153052362330144976)) (node (node (lf 10330573011789929414664) (lf 13892911144) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 1126004372998078618) (lf 68725718605909) (lf 210014103650366)) (node (node (lf 53328528793625) (lf 116561655005256) (lf 53328528793625) (lf 53328528793625)) (lf 125907840344261) (lf 1859683) (lf 3506473))) (node (node (node (lf 1368199) (lf 3457381) (lf 1368199) (lf 1368199)) (lf 1400875) (lf 1712209) (lf 15906726059)) (node (node (lf 14161191059) (lf 15033171975) (lf 14161191059) (lf 14161191059)) (lf 97318390276241) (lf 1777753) (lf 2023603)) (node (node (lf 102815008792731) (lf 123156845821996) (lf 102815008792731) (lf 102815008792731)) (lf 4362592315) (lf 123709890928797) (lf 3285391)) (node (node (lf 123705863938201) (lf 2031823) (lf 123705863938201) (lf 123705863938201)) (lf 98531217821735768159698950) (lf 55531981545509) (lf 3473723))) (node (node (node (lf 1155085) (lf 3285391) (lf 1155085) (lf 1155085)) (lf 7315234859) (lf 5704933395) (lf 16980484331)) (node (node (lf 10537312403) (lf 10201194520) (lf 10537312403) (lf 10537312403)) (lf 12550824099) (lf 136903762043081) (lf 17249018073)) (node (node (lf 121506572230797) (lf 16644522042) (lf 121506572230797) (lf 121506572230797)) (lf 105015844126878) (lf 6510338139) (lf 3260687)) (node (node (lf 11476983971) (lf 16644833376) (lf 11476983971) (lf 11476983971)) (lf 114912455614661) (lf 13208364209916567371846) (lf 3211591)))) (node (node (node (node (lf 1335431) (lf 3244369) (lf 1335431) (lf 1335431)) (lf 15369347237) (lf 1925339) (lf 1621353597059760200)) (node (node (lf 1433759) (lf 3359103) (lf 1433759) (lf 1433759)) (lf 7449485359) (lf 121510599237843) (lf 16040943847)) (node (node (lf 84023517438318590189256710) (lf 123155772080156) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12953395353) (lf 14832853203) (lf 141304224768221)) (node (node (lf 10805829783) (lf 15033172035) (lf 10805829783) (lf 10805829783)) (lf 1859779) (lf 12986944728738332016672) (lf 3522845))) (node (node (node (lf 11074117765) (lf 3359067) (lf 11074117765) (lf 11074117765)) (lf 26940786663433) (lf 15906611405) (lf 16712016041)) (node (node (lf 14026940553) (lf 12483354682) (lf 14026940553) (lf 14026940553)) (lf 26941189365801) (lf 12617996333166656798742) (lf 1153052362061512880)) (node (node (lf 10268893321) (lf 125355600674856) (lf 10268893321) (lf 10268893321)) (lf 4362559517) (lf 68725987057741) (lf 141304224751809)) (node (node (lf 53328528777241) (lf 126457259802696) (lf 53328528777241) (lf 53328528777241)) (lf 125907571875973) (lf 6913024035) (lf 3326251))) (node (node (node (lf 40133852209157) (lf 3408231) (lf 40133852209157) (lf 40133852209157)) (lf 10994736874783114616866) (lf 12396576851988690042896) (lf 16846250155)) (node (node (lf 1220629) (lf 2031623) (lf 1220629) (lf 1220629)) (lf 11879686289) (lf 53332287348761) (lf 1859795)) (node (node (lf 120409073885339) (lf 138550008840236) (lf 120409073885339) (lf 120409073885339)) (lf 532543) (lf 139103053717709) (lf 3449251)) (node (node (lf 7084274890716363292816) (lf 123159530176596) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 8486466157489704943750) (lf 13134568226422340206628) (lf 3277117))) (node (node (node (lf 9887797121271134814221) (lf 3359091) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 7315234853) (lf 14430150867) (lf 139104127639725)) (node (node (lf 10537345173) (lf 123155503644696) (lf 10537345173) (lf 10537345173)) (lf 1351829) (lf 123709622493337) (lf 1024123)) (node (node (lf 121506572181645) (lf 109964048269376) (lf 121506572181645) (lf 121506572181645)) (lf 1441187619047604256) (lf 6376087639) (lf 3440913)) (node (node (lf 1351717) (lf 138553766936676) (lf 1351717) (lf 1351717)) (lf 8560262142083443769540) (lf 128108608643271) (lf 3375433)))) (node (node (node (node (lf 873787397950718084) (lf 3375445) (lf 873787397950718084) (lf 873787397950718084)) (lf 1368103) (lf 6241787981) (lf 128108608659657)) (node (node (lf 1187857) (lf 3473791) (lf 1187857) (lf 1187857)) (lf 91277957943850287122169894) (lf 121510599237781) (lf 16040960233)) (node (node (lf 118208171532435) (lf 138548935098396) (lf 118208171532435) (lf 118208171532435)) (lf 4228341787) (lf 14967070875) (lf 140754468946156)) (node (node (lf 12819095707) (lf 15435874371) (lf 12819095707) (lf 12819095707)) (lf 55531042054213) (lf 123709890961569) (lf 3424547))) (node (node (node (lf 13221798021) (lf 3440993) (lf 13221798021) (lf 13221798021)) (lf 57727649128457) (lf 663631) (lf 7449976939)) (node (node (lf 1204243) (lf 1597575) (lf 1204243) (lf 1204243)) (lf 26941055115281) (lf 119311441649815) (lf 1007667)) (node (node (lf 14563942553) (lf 102266124582956) (lf 14563942553) (lf 14563942553)) (lf 8389091357) (lf 123709890978005) (lf 17249018049)) (node (node (lf 53328528744465) (lf 14228774996) (lf 53328528744465) (lf 53328528744465)) (lf 8412670172896167502018) (lf 15772475619) (lf 3359031))) (node (node (node (lf 40134926016521) (lf 3539303) (lf 40134926016521) (lf 40134926016521)) (lf 102815948431523) (lf 14027432081) (lf 59930565189677)) (node (node (lf 15944596496389) (lf 85772107743256) (lf 15944596496389) (lf 15944596496389)) (lf 483379) (lf 48933972287513) (lf 16712130791)) (node (node (lf 981886983952621714) (lf 109963645616186) (lf 981886983952621714) (lf 981886983952621714)) (lf 4228341791) (lf 9298167940976811344076) (lf 3522821)) (node (node (lf 2885984291) (lf 138552693194836) (lf 2885984291) (lf 2885984291)) (lf 57729796874309) (lf 130307766132901) (lf 3408193))) (node (node (node (lf 95118293049477) (lf 3539315) (lf 95118293049477) (lf 95118293049477)) (lf 130303739125925) (lf 14430134419) (lf 16980484301)) (node (node (lf 14295441557) (lf 138548666662936) (lf 14295441557) (lf 14295441557)) (lf 4228177943) (lf 136904298930377) (lf 1007723)) (node (node (lf 990878240020267148) (lf 117660629778496) (lf 990878240020267148) (lf 990878240020267148)) (lf 141300197744801) (lf 123710025162911) (lf 3277079)) (node (lf 55528357437477) (lf 8560262142083443753096) (lf 135805726941351) (lf 3490121)))) (node (node (node (node (lf 1409392645) (lf 3490133) (lf 1409392645) (lf 1409392645)) (lf 6912532515) (lf 7315497029) (lf 136904835915977)) (node (node (lf 3288604689) (lf 10201653272) (lf 3288604689) (lf 3288604689)) (lf 11745452199) (lf 990910679573217428) (lf 17248936145)) (node (node (lf 18143619768341) (lf 11274838056) (lf 18143619768341) (lf 18143619768341)) (lf 102816351084699) (lf 1810525) (lf 8255299679)) (node (node (lf 14966841503) (lf 16912449603) (lf 14966841503) (lf 14966841503)) (lf 55531042021381) (lf 9445746397716005191840) (lf 3375401))) (node (node (node (lf 319495) (lf 3539297) (lf 319495) (lf 319495)) (lf 10920940892388331929608) (lf 1712335) (lf 7449960491)) (node (node (lf 1812127763) (lf 14227767303) (lf 1812127763) (lf 1812127763)) (lf 11215908654132681342992) (lf 9076798002144061571222) (lf 1666398938913718322)) (node (node (lf 10404224882845128286226) (lf 109962706092076) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 8388976669) (lf 121510733455517) (lf 3195139)) (node (node (lf 88521357631641) (lf 15034081376) (lf 88521357631641) (lf 88521357631641)) (lf 1630279) (lf 1876069) (lf 3506487))) (node (node (node (lf 110511187370117) (lf 3309933) (lf 110511187370117) (lf 110511187370117)) (lf 129205167022243) (lf 8265082710607389065360) (lf 68726792233005)) (node (node (lf 10182728842672787832836) (lf 105563317338136) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 3959840787) (lf 136903762043093) (lf 17249018103)) (node (node (lf 85837127537679366701088780) (lf 117660227125306) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 516127) (lf 9298154428528259072156) (lf 3178765)) (node (node (lf 87650737709102135901454371) (lf 16644751446) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 99135164195684672269221896) (lf 1062975421309026468) (lf 3522881))) (node (node (node (lf 918828891648401540) (lf 3219847) (lf 918828891648401540) (lf 918828891648401540)) (lf 1062946280693907620) (lf 51132995625029) (lf 139104127590573)) (node (node (lf 14295408773) (lf 105563585773596) (lf 14295408773) (lf 14295408773)) (lf 170428463366166) (lf 8265118743802991411352) (lf 16980599003)) (node (node (lf 4228128799) (lf 16644571200) (lf 4228128799) (lf 4228128799)) (lf 1597507) (lf 53332690051153) (lf 3424537)) (node (lf 11611185315) (lf 12175328519692063703106) (lf 9076843046387410583718) (lf 3244363))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe3c50a45bd871e16f22bdc4430af50f3e1c583ce87970e2c1e54695888a1a521e6c38b07990196021806496730a8c59c4ac388862b0a064c04501912e1e2d485e8970b1b6c1e485f89707118c08484aa86530ca40434b818d86177a39fc73f00052dfe1cb83e096fb087411e425984b209fa3e4c7e10f911f0e44887c290df224443742c3859e0b0c04a4b7b84ae0c925bcc70306491ff61ff868d0ffa21fc4314b77897e1b3c2fd4b758ac612ea5b9c42f08620a0a5b8c70304b60c925b7c425085e1ab25b6c6750bc107a60f486d496d71c8c38686850ca61ab25b4c39716cf2d6c24347938f26021a1e9c58707a612a23c9c76110fa1e4a5b2c08b01120d9a503c891140d130e221843f0b4512f625e86c509851d9e36d83c909850ca6433876686470ca4366832296c710bc2ab4b618a22144c1934b5f92c215a44af4b5380e605c25a4cb4916a50ef61c483bc8abf05642af4b5d868a0c925adc6b9090617425acc113097d2d5e231848896ab1a143574b4b877e2d2a5a9c6af0d6210bc320841096a31a143914b4f8a1e143425d4b4d885210941f74b4b87220fba5a4c38907160fba5a3c445087e1aba5a2c6b5090d2d0e23184ac9683103c2ab45618c4617622adc561080a156a59fc103097d2cf60818563097d2cee2d885b30d292ce63268260966f095c0f64b35829605ca2b2c4690aca12a2599c8870e192cc63778724965f04240934827820a049a3adc8790eb51d3e2c5874f104d2cb60b981710a1e10c42ab4b2b886201f2402c80507fd2ca617082f0964f16a43048adb15fa173a592c553093d2c8e32686aa9643128458fc6d305e12c7641b8590963714ac2444b198d6a122258bc107020a1d0a57dc39715f52c5635e84889627158c2624b1182120bea587c3c10bd52bae16582c1012922260d78590908f1c3444488468f0b1364575477f90f61dfa3acc7590f091d8e3b18086961b1b2c24e813509451e960cc81568ea71d4c3d24b0b884e109438e4b098d921b942ed47a390f61e8a583c20f05e12c1630985da960703645754b0185ae0d1c10e8add14c608fa3ffc7ff07fd2bfe3d2886d0f0128be0958819945e206257ec8430f412bee2d485cc95f313540dc812495ef14b45794af58ba21ae42454af389a60e5c2464aeb835e2baa578c39109192bbe31386ea95db135c575c05902552ba60d7812a85a30b4435848018cfa176a3a3c3ff0e8e2002573c07b050d1e0e41e878295cb0ebc2ee4a1394261dfa571c25b05092b862d886db0792185c2ff4adf8dae187c5634add843a0be256dc609043a08ea54fc21d0c1608f254eca9d0e2e10a454f4ad78a7a2b5a411c89110452b66289815495af11c42514ad58b620eac30b85dc95a7199c3534ad18d1e16dc2fc4acf8ae611d425d4acd94322202565c5b30bb103d607a84a095930e9424e47fb85a60b1404a473d8e7a1fec1ff4a9d8e3a1c64333867715392b1e1e48a8b0d9e17fa562c09b01320dba561c1990a2e15e2560c46309552afe35b8724903721ec40d4abd86b20bea55dc0f705e12ae63988a7a956f0eac2ec4ab58c76174a559c3c909892ac62da85da955f1ff41ff4aad865a25a2555c9e90676251a554c67112f52a9e12b832a954b03c4551c55308de127a540c36115012a862b48724952f0c9c1958191152d0c5e31686ea827f0c5c09f4a9f8dfa2a7637f8410953729144404a9984ae09fa54bc2a101292a562d885d8952707fc1784a918ca61aaa547c6710bb52a3621584290e291fae43387ea95170f2436d84c0951328742f54a878dae1b641e74a858d820c9a444c86d11112a0e1c4838b07e52a061b1809494ff211c436881c94fb10fc22083f48f1f1d643c74843910a210a53dc6790e2d29e61fa83f308460ef23a7c74f106d29de231848a94eb03ac5374a49949220623d5c87f0f5529ce366871a9313262400b4a7189f613cc4ea4a6f88e60332422c87b108925564aa88af002d29b627d84e913bd29ae16886ae94d31b5c30a86ea94cf29144194a658ad212aa531ca190f3d29862da85dc94bf0d6439247b78f6e22443bd4a5d810e0ffc3b1887f0ff9296e207855c94b30e4425044918d9e12442ee4a578a8e127a52ac6210dd5294e215871c94a31c04527c5530e312936203870694971f7441dc83d107529264428834946711bc260488f9466223a428c87b10a11f063ac87c0948f14b40d9858a948b224444741958e021b52064c19501920462521c5690b1529062b18720947f22543ddc87b0f7528f644a8a3b90f6209a51cc4710da928de10e85e8946b06e41b74a3391221f52518c46f097528be442877c945b0394239849e90df21bc35f4a2b81fa0bc2514c073050d1dae3f6874b810e1d2c3b54a278a62162a512c1110199207e310881e944719d410785da903f19d42ed47558eaa207a510c2870506078c1314883910a220a50fc5a903ee08742e785e9143b2104426c8911099286e3ea8a1991221eda50bc0070022085250ac1e50b79284e43d87d88e87000c043873f10fe1d8a3a0c0030e861d02508c86d108d1f7e3ac87de941f221440c4a0d819e0bc2505c00307fe1d0443c87fe9413151438a4a078f6e0bea502c31b0505280e4ab896312ba28061cb848693ff08742f489fd8d760be24fdc10d0ad60d344fcc4ab0d7a0bea4fbc3ab0939) (q (ReplayFast.packedGroup 6 0x1f540ac834711ee275c0dc836f05760acc3dd88950f7e1e0c3de87530f721f1426382d71392267c46986fb0e4a1c8c2b4856d0ace2784043832909ce21a43c489b30176016457683190252036c31f8b030d1a075c54f459f96ee09941a382d711ee167c5888add130a240c4f9459f8f7622541a386fb174a1c944f485630b3d2dde5bb8bad865e245a5bbcba90dce099447b8baf068e0b5c56e89f3162227844e4899f11a62af417c8103042e2b7c4d98bad05ae0d1c17c8217157a040c37d8add162226140dc861917460dbc3ea8a450e461c94342856316ed2e8e26b805905ae0d1c17c821b157a041c56e8b11057608c45c7898901b62e8a5d8c7b10f012ebe5d28bad8e6a27a25d2c7bb112a0d1c37d87250ac61c8c50c87d50f7e1e0c3dc87c502b20b5c47b89c911a606e426a85690ada159c1b789e105760acc36c808706521eb43c480bb063218fc12781d5174a216a0abcba702ad2eae36785f8975301dc07c8178974f1cac5ce4ba581ce11dc0b980c9097d02ee0a080bb020a04925d1c12b07321e045d0c7b107c12dfe3068b7e973f0efc25e4b9d8cf21c725cdc7190e3a1bf437f86810015055e0ab892501f205e401782f10d9a2686395871882af26845cd8401011a0244204807f02f205d4073815697372e6c39587190e3a1bf437f867717212e6e39587190e3a1bf437f832d0cee2e660098015100d2e5e36784ba91c72c4417c82fb11c6257a506c1ef14192e5638c871d0dfa1bfc3408b82971f0d6416b8b8f15792e4e00a801310a52e4600a801312a9205600a801310292e3e58e82f8971b0cbc4854b8b8e321c7437e86ff0d0221c600a887097130374036839900a207d43a24b1d84362c725a4c7a91135232e02c898c86ab0d5446549a1924a26845a44b83802a004c41e4b71860e24ca5a4c94d060e24e25a3c30711e926864d08967066624524d0c99d0666268258ec21916052abe0fb8b26950b0e6424649a1860e23fa4cec30712a126661838980932b1efc3fb84ac93231dfc58e498d824e1dec50c8abc83e308640f8823c931310e43b583c6924b249447d832d11f9261636b86d913b925b630a85b1127b17742ed842b00c524961978339126d248636b872b1207186437548e38206085c56f48cd83ee0902465c2d704360be2462c925123e1d0a460c6cb093d22f64c789bd118e1d0a45bc25716f2005245ac2e916e2004a455c2e916c215440a580130e060c9a28ec7050a39229e25e84bf0db60f32451c5b30da9227e17482e708192246217842b094521ce3828873064d21ee16082cb10f522163638a8490ff159c2b488050e8e1e543a485ad10dd21f61748a6e82230ba4239811102a2033243dca81012a051c19148758a261c1443a887985ce0caa43bc6d3094521d6382840d10e60ba419545fd8bfa1b0c300487382a61032438c01310cd21b64b9825b001625cc12b825b002620c200bc8c9002d216e46a885a90a7227c429483d91a220f2418c8b31061219e4608988905f2314417482b919a20aa40ac8a31029204e46588129013229c40448079156201a3e9c8bb0fa5104645e8410871701241c5437f916a0dfa1dcc44107710f3e22083ce879711041e543cd88820f321e3c439078d0f1621c83c4878710e41e143c787060f1a1e2c38307890f0e1c183c2882322dc2084015802a1042005c00b0821004e0098410802f264400b485b9342005a429c8e3002d20f64ce8016906325b400b482f931a005a415c999002d205648180169027265400b48099242005a403c93d002d1f4e4c28016881b103400b438b8716005a1bfc37f002d0e361c680168807100c00b43898712005a1c7c38f002d1d263e987488fa31f4c3e847af8fa61eba3c5c7d30f151de63e987788ebb1f4c3ae43ff90620ffa043c831010d000e433800288db21e4236480390f2216a3f4c8790fd11f9643f8aae8e7f21fc39f47cb90fe1f2a3abc87d0ead1f8643e87e483171f840c540258fc200923d4c7e10f511e6643d87988edf21ec3b747f390f61fca3cbc8850f2d1e4644287908ed322143b44745910a1d123e2c8850f891fde41e882a8feb20f43fb442190da10823b8c86d0ee11db6436876c8ecb21b43b2474d90da1d323d9c86d10a51ec643687f48a172244285429791220a5a35fc8750d7d1e6e43b86be8f3321cc35f479790e21afa285c82f0a1511b6409846c8f2b20542364421901210823c8c80708410ffe40183fe852f1ec414b47718f660a5a0efc79b03bd1dbe3cb81de8edb1e640ef47698f2a077a0c5c791031502963b780a48ecb1dc405247618eda0292043c769010d1d5e3b080868ea31d9404340258eae00923a6c75100491d163a6802480071d1400147498e92000a1e9c4cd07a52c5e5a38b48960700f458b47fd887a1ff254ec4d316052a0e1c48a9c94f32a0c53c4a1f8c12287a59dc4cb17052b1e36d8ac695bf139c56f4ae38cde2b8a549c2e315252af616b8abc844700fc111446d870a11b2227c437089d0e8e1c083a28d1b10f434643a187020e8202dc03b00b50f1e02083c6878b01041e243c380820f0a228c43708a1043e01e810e950f111459d43b987162a1a031c3890771010e021806288bf10fc22f4119808a046208dc0450235089e02382268af3110c2bc447b871a11ea1dbc389076d0eee1c483ba942b) (ReplayFast.packedGroup 6 0x33263108cc899af00dc0314a4b94960dba66ac7490fc532f650784889957256c65e86670cee32ac5cd8b9099a71b2c38b4cbf92b61c7438b85410aaa32fa668c6fd0e2d02ee36c80ba999f0bf43db8126999b118c24484a91997283c4124cc992b62a0a663c61502ad331649b82b5155d29fe53f848699833314660872d12b61c6437f86fd0cee2e42662ccc112b6152429c8667172133063968cc0998718644b24cc192b61c5c38e86ff0dfa15245c84cbf8dfa2e4265ec7170e3a1bf46554cbb89ee1baa65cc72d02ad32ae4ad853d195532de0d78124996b2914550485587822152541c6710e2e2a0c36485d894372b7450d836e9967151439687189963183402c8aff84822bfc0944caf8206158c4534cad8da6127a655c54f172132a63128a8e994f286417c4ca58db2137c5184ca388c6119c2f5873f0fce0f0a650c4530869327e1cb860d15e629fc2ea4c9b853e326a5bdc2e716f53276174814b064d31ae5888c6b1675326e0f3826099331cd437586190c5a0f3264bc3c30fd21ffa64ac7831076049459e858a8ed71dac1e14c9388b20fda648c7b30f79323e24e8c8d893e00d41dd4c8b809a035c0954c898d6e1c8a627c657189d321e16c82db0e7d215630588550d761ae456e8c6b0951215610e85eb10ae21543e087f715ba1af42544c8581ee2ca2641c3ab0bba320636784a08e9f13543a78b3a98ff1dfc41b4c7d859a0df263dc5690e4131e632e8bd8823f135408f4c778dae17fc2fc82a7854e089a0abc6d902ad31d62458c739032049a5b6c20f16d931c61cb860d0b9a1ae42434c6f8b6a288a636c73508b213dc2d24c6b8fee1efa596c57d0e1212f425d80c908c22cb40678b1a98a7244c07c8c5294ef132c53b4c6981ce0bc262cc4d50a5631643864c678f622072632c2e505c620f25abc4cb16ad318e31e886e823f14ac2318569163612ac08f858a98c30d6416b8bcf147e2c4262fc4d51635317623c8c5b85ca1b5262cc8871036123262bc42d02f131564d583c913b1314e48980e7105531462d88a22989f16ac5ec46918d221ab2626c1830281312e0be81890b153126431868c988f03e4073886685bf0b7c2338796988b0a4c147823a988705f40934c41851e1ff25d9c5ab0b9918fe31f8bb298370b5c0838c1a987f1ffc2d68740987b040c1df84c48ae31ffc3f48a5d0ae20f0a57ac843141e0e7c0fc8af498770b5c42f4c3986b21c8a42fc35906310afe3da82be8cc319841ff885e986f11942434c358d121c8a619c1a7020e04a2618c90f01ce03e400b41dd90de077418c4437886e10ec2c34c2f870a0e042434c058b5a3012578c6530e162bc42ef4c2d8b62185c2ed4ab38db62aca615c2f9163a0bea614c1b50ea1309e2da838e984b0f0c2f54c238b6a177a610c62300c5307e02681f90481307603b803898370d5c17d4c1993960054005801310b5305e2b18724982b1bfc438c9b710e12e4e37f86fd11d2002c5c947158ce21c52609c6fd0dfe1f6a5d1c6711745304615b8240981f19dc3ed4c0d80a606ac0954ba3938219dc00a800b1745302e338894898130ab41be4c0786be0d743b14c0583e6173a4aac0e701f225525c9c8e90dfa1bfc5c94c0383de08ea600c23b003608fa5ffc0e701f2214a5fec2d717d92fee290858a97f300f401d8128882f105c20a848c97ef0e341c786d48b1f10dc21d858e883b122420e848a97eb2b740eb4bf38cfe1c6a5f8c2bb036a0dba285c4650a42159c285479382fe060439241bd8f2606f25f7c43d08761c825f6c385070e21ba1adc6fb0ada0d6a033c067126a24cc395871d0e321bf437f867717cb249c5f24beb8d0a17ea5f4cabd0f6e2be25f3c79911292f960058015002620225f1c4650a4212221adc35b0e4915861d3856097c3012c0954871801621c23edc9730fb52056005881497bf00f401d812686a70d441a987508e7b113c39e880a97b703642968bdb15392f7642585d097b71df45078af286931bec1a48aa097b307dc2e74bd7837206b44874bd590461dea5e9ca0f09192f4626a80d90a5a12225e7c6fb15412f362d886150bb52f2e004810097930e442e84bc7872e17425e2c749133314842948804930b11342248bae80cf019c4c2899913e92f0e3a887e907892f0610e860917792efe10e8bbd8b5217aa5ddc28f16052ede306839715e92e460058b90930b019c4c28bb71773271c38e86670cee2e0c5cdc6ff0e312e0e0058b82972b271c5cd8b94976f1ccc4bf4bb5810e0ca43d68789049e2ece0a08318975f159c2b68a5c975b014c0db812a930b019c4c24ba9809a08f25c5c9b717362e2a5d2c9410cee2e660058b989747004c4094b7788ce12224c2c3070e5621a64b9871d0e321bf437f86770fb70054009800b1061019e033859f86d20c421a3c0f901ce20f20abc4e50dd5019e0ab896900ce0cb44a7406780ce2eb205dc4e70dd5019e5d489d7068e0b5c47b89c9133e234c2cf84c701762c444f084e709ca26cc4f481b900b20d1c16b8abd17460be41b7821b04321f643ed877f0256033c06d81791606019c3b2c44d0ec902ee263834705ae23dc4e488d313ae1ee43df87bb0f8a1e0c3fb8895017627a427284f713c226cc231810900b212b409381290782033c0d281b502e604f40ebc6fb0e460c64148863f010e21a434640bb9432))) (q (q (ReplayFast.packedGroup 6 0xee4118895709e20d343758b2d12ca0f244af873507c52cb610e85930462255c1a683bf111e25a437787251136225c3e087b315ba1aec2f5860912c60eac19d8b6d126d164e1188957069a340c08e8bbd12be1b6427386eb19822cb42378ca51a1633cc2c9849e9983223c4b486ef0db21ee4449872316621a142b184bb097a1b3c08185f905fe08744b24b2d92ba223c4b486ef177a257c36c834d1a0608c44ab84e7165a330425d4b2d941e257444789690dde2ef44af834d1a062cb4660c5630e4a226441d8cc11a222582660c1b919812cb65de895f08ee11844ae888f12d21b641a68d03023a08c44ab84e70dd612f408c818f0e6a258426a8bd1165a23f2660c4d50a56162a636cc870ec52ef6681823112ae0d34114811d07c6255627b873508b20fbc1fa802b008602ac0568c6d0b46143458b43e3911e25a43778d030212129c4b08b5f1542226c44c87c10fee3302118c34d1a06223c4b4805919f60ad449b823112be0424268834f0dde18044b0873507c61b0c36b8965043a182c1e082ff0f7a288c3d98bbd12c518060dc8aa102521d6444d43e3911e25a41a68cfb056608c44af83d1115e0f2c1a786ef1a06042437583e312ca18042fc85ff0d0a085c68a46019a060d341e88cfb04620acc4af88af07960d3c37583e312ca345c4b1860d111e25a437784d1021201642d389550c021a14391889b112622643ac87c110861fdc09482ff13f206b41158b5f11fa33dc2e84955842e0bfc3df878306da04a21f1cd0309a2042410e83e305fe25843df84ed0fee344c4ae4231869e33ec1a68d03023a223c4b488af12aa137c688896103721bbc68583bf046203f419e88fc84631364237805907a2128424f83910a3e299c2b188a7020604a43bd878114321ec417f823107c1299e3928a670b15342e23784df0db232945198cf3033a127c501c50d0af1255667d82b5126e0aec159834d1a06223c4b4895d09ae34644b28d1112c206e419e88fd1a16280c5118c6f041e1b444aa82f09a1701643dc877d0f422b740958d0b153d3466681895d09ae129c02c88ad0bc631444b1860d072e34444b081b914061df43f8812907c2041c4c44a03911e25a44ae852b12c6183468184d707a222b44a98959141e210c5798a0318e2036c069846516b6196c687c65503e6282a67dcd0300b20f441a6888f12d2254c4ac8cfb0c1618344b289631a2e34444b084d90372343c4ae852b069e28d43ea87d70fb21f7450c8a0f0efe20ec094812b0b22036c1eb844d090e2c7435e82f89a1f0d341e88cfb0c16259430689631a2e0d3c6874d178b621b5c681888f12d222bc4af83cb021217fc2fc82170d0a1bbc1a78d158e4628fc17f4cfb869e33ea689c10907822d0a67dcd0300b20f441a6888f12d222bc67d895f079604242688d09042e08744b286d70c0217fc34286d10dde1c8c44d87590f52049c506824099f7340c02c834d111e25a44a989590db2343c4ae84d71a2225840dc852b146a1f5c3ec87dd141e1dfc3d187f3107633ec094823f0b22113458e4d118e6a055a687c6d91a0601641e8834d111e25a4457846f09be1bac39a896109b206e451a87d50fb229143bf8b31195e04a252bc0fd14ad3436067812a9a17033c16a8cf89a1308fc53182fe99f7340c06d8399024e0f842458cfb14ee040c1df84610982257a683c1271987034c06d873e869b0d346614b1f81fa2c7c52b434d8c0a340c456895312b20874316862112ae258c02c834f069a1f7c3e087a917e20be417f823d047e0b6416d810703f20acc3a1434d8c0a18b44ab862112c60d3c2d48d0300b2178c45783cd043a223c4b488ad12a625643fc884b10ae226c2f485eb0d0a0f044af8b310d161a1c2b18ca512ba135c1cb8afb0ba20f94329865b03f207cc223834d047e0ab415d86ad175e1cd44b0434d8f3e1e8c50c87d905fe2fc4581434b869a0d2c3e087a9047a08fc0fc81f305762c0c3b18d05990e0bf2681c30d11b9340636b890299ff13c418b4991932204aa67ec6b30e1933ee263888f12d229dc246895f0a5613944b04a27835e289a633cc6707c932f665e883487a720ec1e984868acb33ec59843e380b2182c1e084cd115a254c4ac81b902521dec3be87811046213444187b10aca12b425783e30d6a1ae42b5857f089211344b385e714ba223c31b870d12d133ee51e84ae997718b465d4a618c422982350c7190d421c6a67cc1ef05e133de1c8839712ba13b407e8547094933d638d86c90bb5223e395888e99e7130425d819d01860462678c7c1107d33be21483bc92b71efc3dd87f7112a256a676c3cf09ce0f3266bccd70bb12926524848699cf1bdc67344a988c612a2675c84d0fdd33a6237849c99cf1be452e4ce583760dba671c7630f960d0a670c1030979337e2db86d499bb14f424f4cc98df21c82662c1091983133c58886bd0955223e185888e997f1ae42e94cab8c421764211829d8d621a9c14e8694972318b405d495b89561ad4550488f923633244b1888f0c3225943168957060e25444ad86530cf233124adc30d11ba33044b08cab197e25745ed88fc911f0c3446e830712a233044b0895b19ba1bb437f86fd17220d3c33b8b0b0d4e1ac434282ad0e46223c51a4cdd860e25444ad87170e32199c33b8679172215044924cdb877e12ba66cc6bd1855) (ReplayFast.packedGroup 6 0x36461da8876884f1abc21386a89b1f097c43c4d8d829e05d26c5c52b0919362610082f08e43199c38e42958e4a0a543904d87836e014c0944d858e06360e1b0825d06492c56507888316293606318845e9843177c2ed8429184121e638188789aff19942ed4d7d8e0a053c1934b798c8e2de26bdc6670e2d2d6623b8b58899b14c40d98569099a299a60cc6730cca30626bcc5a9043a18242f5885710a21f0444a8d33957e2b72519c49f1a6634c2466c60d1199217609487b705fd0c5e36c89c911a6267c18b81031466181431686210c3218bc4d983cd13de27cc49a85a9060e0c344c088f700b208746bb89d7072e135c1a587f91096215c1f285d115f617a420c81f703f207cc31b866310ba1d0416d80d3199d0d2e10e8059069635d26bbc46f146233cc0ce8d31000e0462519c6d90dd5240e0218a78862f1b6418b86d91366240c51984c113ae1b4c23086eb0c0a188430c862f13de27cc6bb89349aeb087402c8d749aef0e5c2d489c9133e0c1c186898111ee016426b821d069e35c46bac7c10f522b7417f8a9f047e0b646b9c1f905760acc5814d719042212c2458a0d0ba1240e36c8903079935be10b8bea9adb19ec3348c189947096c334868f0ca114760a7851c97db32042ec487f97da21fa1c2c385194515c61c18570995719cc6554acb87062b2a64cc3b9193121ce00688729ad7110422285fc90ff10ec43f4ca38d72328a2b8c43b0ae135a601d8d68872b0e041ca4985887626123a1c03f0e8533661c28cd8975f10ec5d74acb88762b2a6a4c6cf1a910c0637d8300918b08a403348a5914a231245bc2e7116d254e33d895291c7185c47149558c5a255264cc049193121ce382887295f7181c57d4cfb99f629f2582c5b1160932ee39a8cba98d30b94634450b8df2142a2b0c6730ac126260208988974b19e45d24d178e6a345a4afc61b12bd25a63388968988f03f46234bff81de2ffa605c67918152e663998b9c970725045cc4111938e2e0a072c0e5022133b60248cec877301241dc43cf80920f3a1e6c049079935a6029804d18d9359e5888d658f821e6a53dc72b14f5358e361893c9ac31ea411d4d5f908217425d8cbb1025129660678a589abb096c1954d5b815e010a6acc3ab0941355e3378716996f04242678cb69427284c0924d55843a182c1a64d538fb20dba21ac9d508de277a139c5a90c0e173a038c071000e00dc014827304ee0c9c05a843502c605526a8c19f0a2a15e26a7c3610656078c1304d1f8ad231aa439c15305d20044003840f10e6347c1954c9781f620f2565c5690ace325a315c62b1595353603d8a2097172e2c4a143cb80920f2a6a5c3910ca631626a4c49d093e00d4061838e98cf319c2434d478aaa1c726a2c6d30975350e06c8af6942b285436a4d41889a06ec2c84d3f829605da587c6070b522c3a69ec6b514cd0e561ca839b141534ee0cf84c49a732b0c2624d378dde1c8269ac6a90d5e109c058845e9a271ac468986ae9a5b244407c8d2c9a67154429f800a9a63128424f842907752b36566870c9a5f111c02583f086a30d443458722997b06cc2968cbc9a5b204c07389109a571c044844be78df60d2416b8be6951f082c5474d298e5627a2693c72b13ad1cde39b872b1301349632a865b1009348e39b88309a43127c24e80eb0711347e15082609a3b205c4118d1b8ad22cea68ccc070ec615b43924cbd997a162a68bc73712f10c060848359060228fc5504d138c821a52180c2d706b20c02681cd031a26273c26789cc9a27135426589d89a0723ac47784c911d933ee200843f088200ac1f74cf783722ef2660c5b70d1e180a015c02b0779323e29a8b5692130b84193481592122052628c46f09b615146474c3f938e19ac33e8b8297e3271c33b866717052ef602c84d902552d7e15082a503d909663348258965b0eb45904b1596321c32145c23b05160942292c5250ace162a517c5ab187d2676147828d0bd125a63098a9492cf184c62849658aaa19dc38d4263850e09f433482629237072448d495f8d1e16dc5c249598d1e16dc2fd49578462259a4a9c2c915cd1f863f0880a9237070404a48fd82e605c4218807e91c716c457082a7170922be35b8b10915b28645078b1505f5223e0d0812a905311bc26f849e846308c4185891a8e87086c10c87428b2731fc09444ad833a04621f1cc87180d08c6118899c869b042426883c1069a12b435e86b905fa32442f5434d905a20a43e087b305fa1aec2f54231869e08c44ab834d1a06223c4b488af115a254c4ac8593077e0ee447e895d0dde2cb44b083e303721354295895f14ce0cec1e4856d12ca2d7c5f8836f05661d8c3a58811145e238c3dc87bf110620ec38685910832113a517c4d50d7a0b646438cc3009a28bc62f4b5f843a223c4b486ef14ce159c4a989590faa1f5c3ee8a19109a2914441883b11c61c8c38685910d761a1c20c85eb0c121982596c4f70e6a1baa471cd0315ba238c4b248fd915e164c1dc823112ae13c41a686eb165a23f439a8b5e91fb2cb444789690dde2ef468188af0b260ee4118895709e20d3437588ad12a625641e4846f12ca12fc10e810305fe1ee450c87bb0e6a220c3ea889512c22fc4391856d0ace28d434286870d162974156833d0a5e23f438680fd0ca612841f386aa977b158c596c8af0b26)) (q (ReplayFast.packedGroup 6 0x381e338871a96a700340a58b530129381633886230bb5380e1008213106120be4f0882f067608344a24e018b62184c2ff4dff8a421f92254c56909512f0e21c8bc29bfb00144174bf39bf22fca57bc52d141e2bdc6fb80d501ba37ee0f9874086a71d441a982b306dd37e64b484291be5123e29e854f091e337c36a841100160054009838e961b25141a4893680f3154c07881790dfa1bfc03c8b0d076210b41dd40798dfe1bf4005855500f205e26fbc3971086283c5b38af29beb06a42c54df392d219c403180371609038e07180f3107937c63808716899b1bbc2664bcf8ad22f3c51e8ac087a7118c4498899141e1fdc1e94def829605c262bc6cb0e061c14088855118ae128a6f6c1a102e10ede0bc80390aaa0eda6f5c6cb08ea37a65f8871a8c07131c28f8dbd0b6e337c34784610962180c24382171ac220826f3c1fd041220f266fc6fd19bd3796014803707e11a965dc84530d4a36566ca8110954703f45514de381d603fc5fb4de1829603326efc0350bb9372e00580151b9537764c483dc81eb0ed407a4ddb884e04426ecc2d30d61375e21485569bab0ed410885de9ba7253433d8dd18cd204426e7c6730cca0442059c0b308bd37366de8914983b10d425040ed81da30726e5c01310a537260058013002a204a6e3c6a701661aa26e2c17900f604426e1c4b10da937061d88a94992f03a464b4dbf801a00144154dbd8a82155408843e9893e0fa42514dbb82e605dc0c780a703a5367e23784dd1b3d36e623b86d49b6f002c0098015105d36d6009800b002a005a6d9c1ef047936c6227858687630ed41d884111b5f004c00a83889b5b16d436a4da78e32366c29e8110981f199c60749af8cee114c3534049808a01242604187830e04a2498c1e1044d248e4d789230c0e24c24d7c60d0c1226ba6bbc46f1aee1302256c4ad097502360468da6801f0234007429b811a0a6a519c08d1465246e046891a95070234541400b811a002a009c08d002522ae04688aa916b023445a4aeb811a2baa00ac08d00290b0e04682c28ff702343fd4a97811a2a5a540c08d1501025604680949b5301ec13e8b73006605e26ccc08d16c2004c005841117ed35b624e8035093d35ae29e854f0221353e4af861b079228c45a6850d022133ee2db8703194532d637e86ff0221302e28f871a974711d428e4b978dfa355a55dc0ab00852a263108d1094fb2bf42e849cb93ea27a427289e0938f1cd418b49c389ae26c24e0cc0b0cea253a4dfc5b7194526ee4f889df13622b844f649b793aa24542a989f4934b08bc09449738aa614f42a7881492b727d44a68701128319e438d49278ad2256a317c0370775111607c807702ed110e3a182fc82bb353c193415b82ba056c2c544418402084c239838c887f118c2b48cbc83cf28d43ea8a1910463312048c1e7044d02364e38dad138e11040488443023a18bc36f86e7011a26dc4dd408d811a10fc22289c70c5e1b9435582ad0e56272c3778735137e36a44b9834f128228d2317c9c7011a10fc22286a70c5e18643168927138626944e08d55137527064e386e90dc204742208091088626de25d84bd08ee04624a0ccb50fa923a6101827e908f083c59444c3972e180a205c1bb0e95102613a81708803052c69f827384ea0caa102c21d05fd073e102802d050d024e16b8d98811b271c204840b011a27045d186751832250419d8272811b36bc329808d039e024a139c30712e5073e30c89c31282073c18382b512e5073e5578940812716fc20584010d061cac4a081f70452194c21f84450d5e0ab40498b271385024e2208093088a073a046cdaf045211042048093088a19e46b6808d138618640e7c6d70bf235ac2dc8226811b194c30485a9039e1b1c36c89bb043a130c04689a51aaa0f0447485eb109e210c13981ef15750236114862d061a0232261c6d9137616fc32989b7108e130c4d248478b520f045448afa898718b43718cfa839f16fc114830712e6073c4d2862d061a32ec47489bf037202344db8cfb0a56139c4dd85690e9d0236220808d087e13c41f78a7d075a010a0e7c30712e61bbc2208443108e26dc65289bb0782073c4df8569069e35e20e7c091011a10fc2218735061a13b42ce84c30a8e073a423c609087e110c57d8397108e212442289bf0fea221c39a830d0e1a23a428f805909ae16741f084e5078226ea423c52b108e2bea6d7c9270616271a099c133004e010a6d6c30d11d136ae16d810505f936a618389c69b4f15542a080149b4b1cb42a68718954f022c1b24a6389ee13941e5400f8536003c0048095028e23f22ddc1a106dd0a6e14d82570b7607fc33d828490f3298c56d429b9b4a095c0078009154e005443c8147053536960078009154e19a400a48b796e6155a14dc2570b760a0c0078009154e0a6c45b4da38a3e211a2ddc00f00122a9c03d85bb116d3686173887a96bf1bbc55045bb84ae003c0048aa705ce01ec0398015150216ec43c8703032e0d945af82a904f619422b2c92d124624ac49a893111b215a41e081090ac921ee0ff8a2a85370a6c43d83649b3f0e942a8849c9b3b0eb407d84a09b371c5c217871894e729cc1784d9986b20be26cbc005001e1f4a5a0c4071681296e2038a5a9b2b1bfc38d4aa7829e1c1444f8aa695eb036c57a4b7781a62dda6c9c3610645) (ReplayFast.packedGroup 6 0x245203cc039098e0d3c4e2899b13aa245429681b300f2277c2b484631c3e299c419883f0d6e286441187df197a27ec1b780dd05760eda03cc039122a13a44d884a70366275429688cf133627141a784c7023a01e43ea87d70fb21f7450788430f4620ec2928a470b2235042b6844901e204d409889ed0c1a2bdc63887510ffe18dc31d82b304360a5a098c94d12ce2c1c71689f081e3283c4d889d50a5a0ad45c480f113da18340fb8df681e326c44ea899b138a19c40788ce507ae0f6c582848703de119c3a1823881e319c446888cf133627140c489f1160a37cc0f782010426100c11d80b70e8501e627489b103662754296832f06de255c15682b5129a01e44f681350c1a27b433c82e10e0213a44d889d5098e2a4c59481ef041a04c46fb8057107a20d44f884770b221b6c36a84471a7217bc2fa86aa80f304d44234039807213d44f3803909ea25fc01c807909ea131c1a78ad70ad227d45af889b11321f043fb833b13f22534081833112ae03c427a82e11652083409b827280f301e401c4ad789c213d44ef40798aa603c4279813700f21c6c0bc8e070866199c71e8ad70946004c00a841100160e3271ec03107751c2e3858486978b16ac5e24e3b8dae185453849bf85d226fa719c2e118ca255c1068e29865a25324dfc1131bc116163808941137e36f21eec3e107ba08bc2c2836e9bff0ba46f0419183220d923b9c397141e37dc579848703e607e423380df80061dcc06f4ce593e2182c4d84039861a00e2627ce13128d00e601c89e6854f17fc2fc81e1054d2fce170819505e2169c0f785d08eef2c1c3668bf2832b0b840ca4189909a28641a7821d15ba34cc10289ff05b20b6c0c4868b021e1dd43bb8e330e7d00e6186803898171c646cd87170a82199c5f24bcf8ad214ac1e98b5e94e316c463b85ff001207844b64039807225fa27ec397108607dc6278df70ba214a429086b313fa38bc391403992660d3c01c84a709fa302c0988137026a131c4e2899b14e237fc16a82e118ca255c00c8bcf0692043444d87df0f820edc15d8ce49bff233c4cd89c507a2178c0ac811d1c5227b43018e3904e629b64ab82d714d909ce14d883d04e60bc2536c4630ad20d245f3889b112622642d58a0f0fee12a41e287c114da1f9c2948dfe84e7052c06681710d9609ca71cc20d05e1180e467899b0bc625341788603042a16e40f18dc51c6f0cb44ab4dc5929a0cec4fa870106560c940a7814706ca022c1548dc5011a2fc43284dc582f21c6c219807e94db118c3f5839f090d180e231856902b2006401781790a3e180c3f582d905b62afc00188930ee6283c06f84888fd70be417d821902161cfc00187e70ee60f1406f8ccc8c07118c3dc87bf124e283c3fb810b091212a406f83c50fd61dca1dbc2f905f6042c3a141398d0a085c2fe4039981604e409b81350c061b3417082eb14da31944ab832d129a00e45f98077076d180e6058131026e04d453689df136238a44f689d50c06253436d82f1041a07fc41e84771bc203344ab814d066227d466f8dbd1b89180e30683970db60ad419d81f7065a27d44ab86030e0205cc6f58965029e337c0884e3580a208bc64382f89baf0e7c2e8403980ee05e40b880390a26375a4b1c81313de37841988962988b15b42b38397108617446fb86b30b5614a42c087230fca0dbc62282bb0ec5302e60589f09c5f086c3fe4c0b981625fa701c14b193a1b2c0664c0b9c0624cc60582d505c20d3c4ab8add147e0d22605ce03126638bc25384fd069e15a409a84c714e227b423185a917ce255c699879f102e20cc4208881181627d4377852b0e1a162c243836d0b962b6a605c5a90c121c0417881ef15b6173c1b686531816162a717c137026a38a2715c7d51a6728645228d329c532c1c17882130402382e41e894d06760cb44fa895702961c040b88173064e0cac21882a100fe02241b24e0393e2380c53689b09c0704c409b8135098e0f4427e8c01980225fa67cce0305e1300660086c705e207bc714834f1266015e30589c51336233c4ea89ed072e16a42e88841109628644268a450f522b744ff8a9f05b20b6c55f868b00a2015c7054c0187a20f34715893307a20f34717834f0c1604744e2899b119e27544f683970b5230044208cf90ba1300610e85a9143221345228add040a27fc60b82db157e1a2c2b6810f0eea1ddc6b88c8706521ea46004e338652300615d8c009c63084c100883c9c5738ac717c6d305c20b9417184c51586255c0b8883d065a01dc4a64e2d85aa286456e4e2b85e2084c100883d1a7311dc69c80cc9c532c1c178894d04260804196883d12ae378623b8de09c4f0ab415a894d160e19d4107828700ee3192601c21d06de286c3ec82d50f46300c1784e259a6200dc25042118fe20f82076c3af042203b2711c4c913a938865608e20964b03c45924e21895e0f044d34e1f8992291a28cc51908f5387634287269aa3354419341bf828e06fa70dc5a90c1231e270cc97312152fee2b38bfa99d733ac1f0436b8ad20daa60bc4610d6a305c2624e178e460d443438bae9c2b1acc38f85e894ff16a41cb8a7f0ba1384e3958a7b0cf21bf437f871d0aaa36d2708c5411b690dae295836a9c1f0b0c1434e0d922a13d44854e0b8e7e15b43b1436b96620dac2c541bf837e05c2704c5410af1)))) (q (q (ReplayFast.packedGroup 6 0xe5c3dc87f11c6a0f82079c7e9043a18242d483d70f721ef457b87b3184903c6159852d069e06cc5238a67106620d435a86f70df229146998a0f0e4e121c1ce87fc80a315a470f4047803e0cf44fa832f0672255c4a68701108e083c33f8e0701e6038c2da8c20803f2454499804701de007c4ea834f00a227144cd89df13ea27b42b484c908c61bbc2958b5f14ce226c4498899035206ec1b687c10f52283c44187f71636121c38689f9017200842e585c90e8608ea028c9f506620cec4ab88471299007e4ea804701de0d3c08e89c51336233c4ef85690992118c12e89ed0276226c44c87c10fee27e4085801f05aa0b8463282f912ae006410c8be7178a0f4a00fc34f099215a409d889b0f8222643fb89f9021627ec44b87b31126210c3d487df148a03bc12e89ed119e266c4e2811d05e207bc0e289f1003e01442c28a6c80a313244a68603056a16ea00fc843141e18341cb8773176e17442ea85290a4218e44fe87e5100a28bc10d876301e2014400f82bb089a1d820e2c34f0c1216a456e89ff0d162b6c1ed82bb18d904ee07784c904ba0d3c01c83491542255c37682e105e2071415c8927020604ec0148273042a07940f18dc485730d244ab834f15421bb417081c50ad22afc07784c904ba27b408e8add13e213a42c28602838b23440e28a97029e058c6f4425d8ad2266c4e2834f04ba226c44c87df0f821fdc41d89fb13f2042c15c82f105aa1b3463282f91c0e006428f87430376162a1e9c89b0f822b7426483d30fd50ae67198201041e084c4a682b506de0684705425d8ad20d24550872712ae1bb434282e1108e381c17885551b7a080410985b30cd6194441e825d029632741b28191011201fc0b84047808e24ca097c1bb05720dba070c6c70999011e077834f007204744ea804713ea1bbc29580e1025e2cc42b180570db62d640dfc3310676255c4a68b2905360f72097c9f511a203bc449888306761c344a683310ca6255c03c829b107a083403b8287037e0b0a070c4e100bf0cc44ab404793aa03bc01c811d008e27b402f856300ae178c36d8b59025e26c41e480e109760bc4367861b054d04be467899b138a0d3c269860d072e04bc3dc87bd14321eec3b987530f621f5444a85810afe31141b7823507c904be1cb860d09a6158c467899b094e0d3c26682f103de13d44a6812f065a224c4ab88430ee6147c27944f595260f76106883c825f0e5c30684d30ada0d3c15a84fd0fae1e843f8836f047606ec2c1821b1bb9015e2b685670ac627b44ea88cf13360d3c4f8821d0c1216a402b83d70f721ef43dd88430ea61ecc44a8e150bd217ac1a88687077e04bc2e785d10476107c15d857087af16a4304821d094e2b7410282db0206043c25e8775077e321c2f58a1d07b5015e1e88057079a04be0f783d680bf27b41a789d5119e266c4e284a701de047402f89f107ba26c41e484f50f76225439286ed0df6255c17080ed05e204bc30d8a79006e0fca27ac4f512ae024c55e82170206186c56344f5879227b41a789d513362714380858501da2534081812f056a0bec24782ff0d760b6c44d88930fbe210c1b781a903761d0c00c83db0c0a29e21eec9f10db60d3c467899b09a618341cb83dd0f721eec4218773112a147c39284f30df6255a1eec3970c1a134c4f886db069e233c4cd84e91136224c44c87df10861dcc3fa851f09e6255c049832d157a0f744a68103077e250436584c089e737ac5f944e9872e183426989f1069e233c4e28725157e1c9c35986b50df61bdc17c895704360b842c28d71129a1f7c15a836f0d1a03c4435405f8e120d3c10e86090b5234cc6bc884100be0f0c3f387ed0f960f6c6438add0f7a1eec3d988950bd21c9434586fb01e2300c15a834287b707e46eb405f8c120d3c269805715f607bc32982f114e60b5428f8add0ee61ee2023c0ef0072011c2b184e112ae017c1ed87771c51017e270895701de0cb44a68a93160e083c634883d01c2017c1e644e181de01e417081159c620bc2023c34f13aa03bc02389f1043a34cc3cf87d509d21eec44a84e11362134c08a44e9843a2b74102809305aa040c4ab82f11bc238c2270c8d101de1c9439386ed0df61a1470389571b7a01e417086710c4616cc32882f10bb2078c1098388808f03bc1ed80470eee38a44ab411593e2129c077803913620f346728e270ce20dbc11d81a103de30041788a73022a382407044c3948a286426144cd85aa1b4c59f82fa89870f243b38103091d011e2d886db01de01e4170819505e20804109838b071a011c700448f8db60bfc17d82170d6e2afc39185630d0a130a076c76715162b0c3698d5080bf017c076440b813a16421edc3c90db6185c2d882a71c090f5e17880e18d8e351203cc0e1137d00e603c84f513ce01e427a897f00f213d4499803900f211f427084f309ea38341a783d713be26c426689f487af01e427a84e109e600e423e8e0d1362131c1a789df0ad221544f88709065e0ce44ab894d0e02256c170848f1ad61b0c6514079861a01e214bc7091a5206c63108a8280f301e44f34137857606c41b7407980f20c344bf4135902e206c41b8a4514321c946998abf0e4e161c37b86f905f21124717407980f20c344994079861a01e2098c231056a1c0453d894281e306a42054079807201e44fa80dd867a) (q (ReplayFast.packedGroup 6 0xab42c884470b0a15c4114894d00ae080c33c872304fe1bb421f8774872702ec0dc88cf0e1e13542c6883f106a20e43ef8a0f06de081c4a6826b04da04bc196895705c22a6453384e108920e4c210458d817606e4467870f045213542c585911a82112453687d7141e081c4a68e3709c315a44ef899b0ac61c0417081b312ca044454c8e1713e2163436d8cdf09c227b254cc6b50912121c0678397151f0bc410589ec840f081c10182c90cf227b41438af300ee033c63282f094db06e42c5856913be266c2c884490ac615c40ac870906de29b4539c32d0562255c4c28701036618d44b2811094db161402b87230df61bdc37c83430fa22012525c60d1bed292620a84190b7527fe227880d10161f943ab86f718691c3e301831089e7233c39186850d56184c4cd8e1713e110fe3338b22836715045d141358e1e231205dc60313f627fc395810b11de1de446b852d0176033c296872b036223c421f88ed1722239464f86531491042e4778d0309a603c65c888e481771cac1a788ef11c206c4478877911ae06cc27988f31242186408580bb11da15a4078410b91de06cc44e88e111ce239427f860d1bee04d425387d70ada042a279c77911ae06cc0d888f10e560d3c30484f311b619e4524cdf107b91de639587791726155450ec6770e3928360648dba94030bc436882e318ed27fe18588d893f7180c47a49bf8e962ebc4088db092b70134012475d89aa12342c8812b013a105c1ec844f00b61d7440849378aaa15043ed48978e021c6243cc33d121d215634487fe8fdb013409542bd8e020af23f5cdf90e2918e63848d290e0218e23dac5411b191de639589650e321c5c2a086671b951dde2aa86810e35088e37b8a19148a0be4391868704451dd66de89408ee7015c39145818b0a10dc2c047678df2159c39247618c4e17842ed83af184d1c9e1d58ad50882128233fc0cf0cd707bc594465190f22b7231dc1390e4518e638c86391b36384231cc7091a5235ea312c47119b90b1e337825b15c609fc163807c8c070c2400f45f5832615e22c6c61d0b1917be6468ce88bd3221c2ddc845103632fc243458d8b622a3a2c0c36f0b02164206fc6bd05b21224243839f01bd16162b68df480af0dbc2c8828f00ad16061468056897306ec1b780a30b21081e103867f097236f42d98ca88ae310f421d87268973189467a401f861a007a0aac8430ba1007e00f89e6825b05c40b9807b04ea21d42ab40e19432038409682f1097a08340ff838a825b291450c81030972123a086c6d9105212841d583cd194a13040ce8a02803f0c3400f897e81eb32bc39240e5866208c200fc30d003d03761928155065501e650c8d33167a081201cc627156d007e00f803900f227d406e833b129a017c07b82e1190a3684106883d08e6052c24f8a6f0aa214fc0968c5704b901e6499834f00f2007c01c89df0ad215c448a81b3065e255c0728e2b0ae224540d980f70ad2233c4cd89c5069e1c0407287d50fba286441d80f5148a147c6b58aa10e4e2afc2c686350df20bec17c810d043615fa07ac0f5093d15fe34687fd10d6112c3a540e58e02245419c836f129a0ab44a0867901c915c659285530d9603d62388de880f303d403c801e89fb286452282fb195e2cc203cc9f5067a245402f80f700f206fa059c6a701661aa227ac33b155906564a78331126d03d6499801f00722a942378915069e03dc0d9849f1ad603d44f684fd13e21b6c2db819509e913f648a81b301ee0d3c30484f3129a19e460182ad01ca13d6197895681cb35ac37e80f7190a0b8412d84f5041a0c9414180e5154e2caa07ac46f01ee127c6b586fd094203d41d58c6511461b6c4f88ce509e62c1c4a644f3856a300a0adc4d30a562cc44498899141e1dcc41d815b15e513a62a08c0e89c3118450044c3941e1fdc2438b4b095104de533858b0d6a2922085c4d303660dbc09b82b30ea21d8c4c4810a87bb0cbc1184135872e134c09a8d3d090d05560cb815487af1c0453d43d38a561bbc1a784d307a61ee441a8d41021e1c34443881b108a31c2087c5690ada159c21d86550cb62ebc402821b0ef20be417f82db021d0f4e269860d0ee50d2637d8093147e1c9215ec7191b361c5c2a0866710e1007e186801e857329ec4a44273879638ea12ec2e90296357400941e5854206420d8c72b0361007e00f897e827708745c34113843a024a00fc01f126503ce146828f19120be202bc0a3008f021c3da82bc803f007c0d9834f1336275402389ed00ae15a426480f180a203c45254057808e27b400f8039069e2754467899b023a277c07984d31362015c3ea8a190226158c2b684c307ae27c2089ca45143234cc3928abf13e21bb437d82fb12ae040c07640579362277c4f689d50a5a0d3c0d9833d13ea04741978339026e0dbc4ab894d055a1c0417086790352038c17884f5022603b44f88057027506a60ff8a98827716a43048d331af220cc42083c30b1a1fa4407844f073a10642e640f393be2754296834f119e266c07987d50fae1f7450c8a0f1076291c2b1856d01c20f5c4f884c3136218346fb8a0d15e503ce4ef89d5069e06cc19e89f5119e266c4e28159065e0ce409b836f12ae25341598701128203c42b1856d06a61d8c07989f113121b6c08589b10792186c25d8b4d08ea1562085c60d15ee) (ReplayFast.packedGroup 6 0x1f0c5228a0f013a1c8a000c4d50372164406980db046209141b782ad065e1bec533856d087608dc37f86fd174a06c4000804711f224645f282891a99000616b80d301b613540dc86fb14ce15b42b3843b05660ca43c4814103ae00041fe8c2f176a1f2441041d785ae15b421d86fb171e1ee43dd87c5108622540eb8e170826105420c8dc90c12175211bc197057206e41b7832f0ada159c21d82b306a60ca43b18789028208da15cca7b127508de3f482d70ad215b421d86fb046e1d0c3a087b90f7a1eec3e287b3112a075c70b85af08920f0c2f5860903620ae2122c4d50df6299c2b6856708761f543eb87d90fba28643e18a45141e1dfc41d872317f206cc06c80db01a60c2c04ec09d0dfe1bf46178ba5171e23e45f2872b1a8d027637d82d701260a4c3b1823700020ff45da403d8372135404e803d06860f6412280a301362642204cc7f02550f663808a7b11510d0e2b6858514ce20d45078b18848b027401e870106260c2c0dc84d5068620cc41f8835143229143ac8a0f0256123458c838104890d0e0dc84d50b1e16441a181968727105c20a841b102e20844ad8a1900b5091600e8723051e09121a1c4d50e120acc3a583290ec620443e7834303620ae45ed844f07f2105c20a841b102e20844ad8a19046d06ce26a859117f61f543eb87d9148a283c3bf8242807b1c040dc84d506160ac401d81b30576065a01dc03d007600fc42e42b1837215b42c2810714ce20cc35b8a0683670c2c3808313036620cc52285710562065a0d9c2e1019e0c2c17880d90e020c4c0dc84d50b1e162c2b185690562246449588f9152608343bb81b304ba2022158c0d90e1206461598ce2813b1c040dc84d506de1f543eb87d90fba1f7c50c8a45141e210c3bf87a310762fe45fd85850b2206446a0844b013a04ac0948c2f0616065c135c0d301b615c41208239043a086417a8cc30e8221643ff860f0dee16ac391879b0c6e120c2e9419189aa162c2b4859117f62fe42b882e10e02090c06780d901b606441788c2f1a560c9418580c903c6096402d80bf0ec509661708919125623e41068de1101109162b88244848713545fc85710256123420b83810485064626a857105c21c0406780d901b60bc41858c2f032209163b1823780b6065e53d89188323033c380828906ca06440cb832b017e246420488f8817f086c11c812105fd016e6438c2a80a30d3c02840578e9620440238059089d014602d89150672016c48a852d0176036446789c503721354028889b112622643ef8759141e20ec1b7812b091a16142c884b9003a105c1ec844f0eba202c159875680a3016c48a852d01760364467899b138a06e426a80510fae1f643ee8a0f0efe20ec246812b17f616142c8809d082e090a028c94d00b6245429680bb01b2233c4e281b909aa0dbc19789570e022504028883f106a1d6450788430256123456283911632299c391856d051e011c02c823700ae26c41ce89ed0c462db202bc5670e46233c4cd8e1713e231044b386370c7a173c4f64051922a0cbc0dc836f0a5a036446789c509aa2fec52380510b0a164425c856313be015c20984490836105c2ac89b1102e2084287884d0eb21e3c092815f020602fc0a18ab30f0e1e244f887e906520d441e1828f051a1acc2f6405789aa06e42968591088e12e42c28a4717f60cbc4ab82e106de253433c88cf133627144ff82451266015c2c087230d6e2a646538816848b0ab4467899b138a0acc5ed8ce709e627b2121c3d913fd081e5ca8b971b79016e38780bb0372135402d851f025e2534103889b0fbe1d641b7832d055a255c38082e10e361a843338bf110e6053c6f3832b05e2326c0678be10489081e387805b0a3e04bc12182071299090e37686fb12ca1c6c4ab8bf105c221cc0a78de71a560cac17882a101f20d940c8808900fe1ed2103c7251542158c4ef832d12ae04de38081b31bd104be101894112a632d202dc0bb0372233c38784d50c06016c44d889311321f7c507883b06de12e42c785850b16164415685630ad2111c4ef812f136218c412c894d065a0ac44ab87570e02202c4b2844f0486033c20b412f8ad2277c4cd8563040e29cc4a6405b817606e4467870f045213542b88393084220cc41f8835109a1f7c3ac8a0f06de0ab44d8863104b22534097832d04d609b415889570e020b844b2805b026e158c2b685690ea2277c3f4880303660f0c5f8811112be27c420e87230d0a1aac223879107220e7431589ec883b1acc35a871f090e179c1ce8610826f1c9435a8137083a0e740678a8e80b7266c2b881b9119e135402d8a671542158c5d789df0c6a06cc088405b933608a426a86b50dee1be467384890ffe036c3ad805b1865096631882030cf21634634828700ee319441e82f104b205bc3524421837213543018bfb0b0a162c2c885630ad2111c21087d70fb2283c3bf89b113be18c42c6894d0eea104c20b80cf1c6e090e38082e1036613841788111048610fc064832a8eeb266c2b881b9119e13544ff809d025604a406781031c6e13861708de109c1163610182c90cf2254c13f843f1b7a3652210c4d503721644223858b0ad2158c2c28bfb0ae2233c1b784b9055a266c4d889df13fe18c42098421065a255c38082e103662fc4088871b087e0cac0a5816509c3379c178442186de))) (q (q (ReplayFast.packedGroup 6 0x1bec26a81b917f62724469899f0b220ac406f82b505760acc4a781bb038a27bc1078c6f16da0644634803510b507164218a0f0f8a1d5c40584d516ee292c22783fb083210545da85ad0ba506ee3dc877d021e2e3a0c8cb070da2288a0a1c2bb05660dfa05cc4d503722fec000808d0dbe1b9437389c911a6267c30180b901b214b419c8343048a164406f894f088e0ab415983290eae1d8c3c4880b02860bbc0af89ef17b60e4c227415f8cea288c355827f04aa2a1a0a1c52d01b20c4c26a8847165227bc10681ff17b6216c22780b71492106c0a1878d02bd02e618984d503722fec4e488d3133e245c078851f0a5202e405dc29b01760a6c1708b29041a216c0a58dbb1bc1056e14d8847144603e4073838e81732724469899f037213544a782b506de1f543eb87d90fbe2914421877f0f46043c085824500a6361c120826b019e183405c89ee821f036c3f6410b948a2864615837f0d6e0b6c16c87230e822152078c4d50562037c15a82bb0321037e26a82b1037216445fd836f0faa1f5c3ec87df14322914421877f0f46037c06d80bf06fe014c6a08d87089609aa06fc7d90efe1f5c50787d5148a06e426a8245048502e617082f10426080442d814b10e6378423b8dbb1832155c03c8429152a27ca042c60311b20d3c301800111ee14ac377889d11c2239c046833d11ae02e4419883f106a28644268a450f52210c4418b310e460cec38685670ada18dc46d833104620a6c5ff884711e20714087865b010a1ff205cc60311ee0f4c085833d11ae14ac44e88e111ce161407888ed0ad2118c1b5858b06760cc444d8893113206ec46d82310f82283c3fb829b090e2c6c4fc8bff004202e442383b701be23c2078c33d11ae2274470833b0662236c118829b17fe211c478815b01e10f4e30188f70a561b9c37283d31a0623b42b4846306d62f3c2c388931132239422384c287a7180c47b833d11ae2274470833b0662156446d823111ca0a6c5ff884711e2056e1e9860d02b5156647b833b0662236c118829b05c22ffc594820d10a600340a58de11b76045c5a082c309e609541b28b53012a2d8405580b11b9610a41fb44f390ea22da247c6ef0faa1f5c52288830e461c343428a90887f0a6c1a3408d8c06000439d870f069e023205dc0e701f2216a046c0bb11ea13540dc88cf13ea1bbc295833d066225344ab891504060234419883f106a29143ef88830e460dbc3868685055a194c57386ad0d5228a46c0408d929a14ac3778a67087608a42c8844705921084046889311061c3432986ad04fe1ac412d82550c3a1a52210c6ef0faa1f5c522888316d5107654d870c882f014c52e41238e96204429586ef17f616440918a5d089e1954144c397035b17a438641238cb6292459940bb867627d2046c5850ee5000630180bb00020234144834f0616048c19c8946824724b406c81ad02b2048c156872b14f619e438086ff0dfa1c742ac840b96e610c45b782a31441048e384836f0fb21dfc57689ab02460fe40848d2917222762091cd030996048a144c001011a102c14441239356131c3ea87d90f46105c08181230472085c10e8adf13c9105e5228a19040a279462a848e8817102c1968960881718e448744098f3e1e8450c8af500b50ff65a18bd5024d0fe6509836e8513313c487408d8002279a028c08d143a0052000c051017600041a783390511020e04181b285130a24196823083671f7441d81b909aa0d0c0d942898e0206e426a830b05120b7415a824506de1f643ee877f1076049408383d903650a26185870105ba0a241ecc51f13410dfe2b88c2b00b61adc68c42898372135415a836f0fba20ec5fd87d90f461dfc3eb88430faa29143ef803b0512014c6c382390b2235040818109042e0874225826b1316260c56f899685bb23e43958c0a8513135415881b90076036c15a836f0faa1f5c3ec8a19148a283c3d18571017e1d8c617805a80030d3c000424583722eb415d81dd8efe354a0ebc7c30a4214a429680db01a612045fe89990ffe1d043c582dd0282077200ec01d0df60c4c0dc836f055a00ec0eb889b0eb21f04095822f0125075e5d387230d0a1c9449d8b0d1c2e1cac4a58b910c3234d204ec90101ce03e41bf404791f2246414d80e701f22022000c60301760144000803d8a3e268437f86fd174a1cac38e40018372135401e82310df6299c2b38001008e020c56284090971020e3ec87dd0efe20ec205812a808f13540dc808301b20c2c00e805305760dbc3ea87d70fb21f743ef8a45141e210c3bf87a3107604a42c88d41089630bc135401d91f224643958a7b0cf21c7437f86fd0aaa2f92000c1b909aa00ec01e8231037209141b784d50df6299c2b6843b00020274419883f106a28645228759141e1c8c095848d051e00741c08b8f008d027618584d50372164401e8001046209141b786fb14ce15b421d809d008e0a3c1468723147e024a04ec1b9048a0cbc1b784d50df6299c2b6856708761c24159874b06522044430878905121bfc37e82d717d204140a081b1013a13540dc86fb14ce075c1fc83fd1326113c3318c9e851315b421d81b906de0acc1948789065e159c26a82d717d204140a08237013b0134095877b14321f0c5228bf4800308c40dc832f09aa1bec533856d0ace10ec06d80d30616000441988351432) (ReplayFast.packedGroup 6 0x24541a381d50486277c028894d00ce1f543ec806f148a1dfc28f85210a520494095810500361cfc3a0879d0ffe1bdc39287230ac61a24111813705ae255a037c4d50372020a033c1b904d20dba028c679059204bc0b78286807b033c01181b9069e1354296803d055a020c1b7403d86d2180c02b808d003a00ec197833902b211f44fa81ef12ae24cc4a68701128219e40e7828704fe0404218807d04aa031404483651a5500ee00e83690c0608a4188402380ce007600e830b011a24d402b81ef004608c4197803b05e21b3416e403b803a0c2c0118231065e23e4046893501ce03e440488f905ba1bf437f872b00a1008e185801d011a24d438082dd0672065a00ec0df09aa06e41a7805703de01bc11886fb065e007417882d5007609ac01187d50fb21f7450c87c3148a1dfc41d8abd06aa024c56e8bef0e46043c5fd8105043208b40958bfd007a16442408c6303ad00f6001857f0f1218fa011c0df09aa06e41a7830b017601bc118805703de007417886cd007628d4196823504560aec15c80930692217407087bf020a1e0c087803d046e164200ec0df00de08c419780bb09aa06e4185834f011a015c1b4860308fa033c011851f0a52231400e87d50fb228643bf8093045a04aa00ec245065a0072037c0bb01be0d3c02b81ef05c21c0417880cf07b2008e26a81b9007601bc011812b07022f4c3be40bb81be13540dc834f011a015c0f788d3133e2724070824313c202ec11886fb05ae09ac07880cf01a6036c178810b0902048c51a87d5148a075c437863d0e45048e16b86fb05660aec3b181bb198607643cb410b8da208c413582d70df61b640dc858b0ac6042c3ea8a19148a024c2668add0e46085c3748beb13e5042e4e4899f11a606e40f784f509720d4c4a7874103e6207c4f740f1837213540708bfb048a008c294810b146a08d4115812b0f6e024a05dc08d01be0d3c12189e1037213544cf88d301c22fec4e4805703de0da430182e105e2033c12280230a3e14b42948917021602ec51a8269129d008e26a8245037201bc0d9812b146a1dec3be8a19148a283c0a180230919037e1b48603011a23dc06f877911ad037e1ee83690c060c2c46c808d11ee015c3808a7b036223c40fb88da813700c4031408d80ae07bc046809b067a0cec198895701730b8404282f0813b0d1c48a409b89aa06e429586ef03de0c2c1a7833d0676299c198843b0ace08c417082f1019e011c037812b0ef61df43bf8a45141e2c5441b8723185e12342c886370b961054330408d86d2180c47a805703de0da4301833d11ae0cec46d833104620a6c5ff8b28810b253421f891480df13541228235036628d2033c36913f5015e1b4847d011a015c185834f00cd015e1a7836908fa023402b830b0109015e1b4847d011a1bbc198895705c2135429581b914ce15b42b4833b067a0c2c02b804711f22464178829b041a09644048103016e01bc419883f143229143ef875905f60bfc391836f02522be416c82930136036c452406f86d211f404680010616135429586ef0372299c2b4805712560cc44ab833b12320cf447c829b05c2011c178820d1012096408b8603019236ec0228103160e24bc48f803b0ada10ec2c88447058613cc12a8095012e048c037836f08421b94247406f851a0a3c68a405789aa06e401d852b00ae20d40708a0f185d015e26a852b0372164422386ef0662255c170833b067a015c1c0838712762404617829b102e208440e881b013a29143ef8a11110e2c1c3918a350e1a264c34282ad0ca6174430286aa80af135429581b90b22111c1b4847d0002023401d86ef0662255c53385670ada15a421d856306760cf406f82ad05760acc07887570246015c405844f00de02e4310861913d62a7c5a48e1681731bbc35786b10d0a194c20e872280df111c37386e50dbe01bc4a2815f13b501be01d87571016113c3af806f088e0b841b4860308fa02e40af8911053634b4178820d12c6204c08180b710ba04a43a187810732036c3a6415f841e057a05cc8fb01722522078c52b0dde106420a870d18b2220406d8a19148a050a05cc75710162974227863507a202e407c80e705de24f42da880681730b8417882130402201c0a588731bc211dc5c18dbb097619cc2148a950799019e0468001010a180c4cf88d3126a038412189e1017203c429689170a3e090c4f084d50372267c469893501c22fec5c883170dd2071415a82bb129e02ec118816900cd071649a89b300b214a412189e10db213540dc899f11a603845fd89c906de1f6408587a30fe609142268a9f048212141ef89f30c1a0efc53889ee81e324d40dc899f11a6038426a8591088e090c4f089c917220c5c06f89b30dd20ab415a81c50d62253c33a89ef17b603c2121c5691a3e2cec0c9ca3d157d03860dc84d5106620fc50c8a450fbe1d6451a810f028502e604686df0dca1b9c0008935010a06e426a860317f602e411882d7038a147c03384f5129e05a404b82450576074c067836f1436064c0c787d513e612fc23b80e082d309ac1978917129e14a416b86fb1392234c4cf81b909aa06ec0858a35055a0acc12189ef1382083c0c88169050d09ae60d8a3f06b5090e42187c5065229743c485ab05be1e5c0a0847f156a0c62085c4d50faa1f64085877f021d0716197891705ae)) (q (ReplayFast.packedGroup 6 0xcec198833d046223e417080e1026e011c05f85150aea006c2b9814f02360332070c8f9026e02fc00d853b08f2147205fc8f9123204dc02380e10035020e0af80830c321b5c2f186ef00021cd423e8cbb1a221bac1e58273098e0cec198833d046203c41a7815b017e260c45c89a9127e118c084829b18ee169c6b382d902de2d0c1e287e7190e330c026839f18e905be4168a3b0f82225431d82fe817f0d3c198823105c20cec36b80590c1a0e5c05f89b91186262c4a2829b18ee169c0b78105032e35c43e087a903120b6417a823d1ae608fa0c4c6ef0d7e0be43aa81890a4e121a0cbc5e30dde1af4232818905f21ee43de87bb10861d4c44a85cd047e1c8c32d8655188106263778217043217f434287231126210c57a85cd0e9234920b7c2e102de0bfc17d821b04321af416d8d7118ea1d6406d81290e82050a0b7c7b90f7e210c3c185d10cfe049a05fc3970c1a0164231810918ea033c05f82f082b70b841e5890d120a118c08480590c1a0e5c63a80cf165202fe0f782a70b4e35c43ac87a902520db4120408382be04740008083011b13dc64c89548107057c04180010c42344419d8331067a08c4085808d1aaa241449f820f02b631a46cb408d921a2514107815b18de31a46fe408382be00041a7833d01063444302808d06760cc40788230811b1b6400084e5079a129c19e811d0dde0cec198823105c2042c05f89a3130622e4482893f053605bc1e187e70fd202340c4819708ee1f4c07c81b3841a2ca20cbc21d19e601e4594879f1b65062610e85a9009a014c643805b0f721ef442187970f6617440f98384811b16a4377839f073a321c56e87b90f7a1e5c3d98465011a04ea0b7cd79177e158c42b84bd01cb1f040818204817f16a426b8059072e03941c184391aea226c6b880bf166103966758bbe81c3039469f807b00d9020e04189eb135a35544ed4083867a1bbc000847d12460cec198823105c2042c2d480831346260c45c89a9043a042423184cb05fe1ee43de87bf0f822bd43cb87b30fee35c416c82db027638841ce80e08107135c02c808302dd042e17089130216252a0b7c39700b2135c4ee89b91186262c2d48d750ff2212c6b883e515f60f6c2e8846508ce10646874083872e118c1e083e10fe2283c421808282d31df4093415f82be0c34310833b06620cf446d823111ae211c6378bfe82bf057c30c86d700020c3465d8d1107960cf419d88d711b60cc411882e105362ffc63b8b290d92083442980e50801057e000815f19760c341dc895482bf000419d8331067a08c40788923061a0b84479889d11c2239c47288db11ae16a410e839705362ffc17881ef0ba22104425884d0f522c3c0c44143834a30a209bc047165103c6170891112920a6c6968b29041a03c4409412f829603940b9412380b208fa078c00d01e1042e14d8dbf18a62ca4106882b01e3052c0728d3f02e601ec0398a970e0a01b2072c53b0a9601b612e87030025013e54683bc804b01b40fd804f004a2f72070c7490d0e15bc40240df9772152429c811117e2334205fc46116e902ee10681ff1079023634387fe81071c2c57d40238b5218245ec401b8036080c0fe8209100d006e48c820d03fe2022000c01b13ce006c000830b1259000600d89e70036000401181f713c60cec14b89e880cf2864522809300af35bc391402380ae006c01189e9128e08c4709832f121d015e00d802313d20f5c4a34023803600040f7887902b2008c6188b2901c9008e00d8879128e0a6c072400186d211f400d800113d203941b4801b08fa00044f4833b004501461008ab080470da423e801b05c2180c477834f000227a443c81591192251c14d8c3105e2083400b814b025a0684033805100de147c011805680df052c6dd8d3f019a01ec365847904b9014600d83690c0623bc43c847d05c2056414d8c3105e2083400b814b00a1015e02b83f880cf040c0848de113b1015e092803b115a1dea011c47d003623241b480010c0623bc4f48879128e056414d8c3105c20bc41068017029604b40d0802300a3340c26b8de1022e26ac6dd81d3011602ac058836516c200f421488b480470da4301801b11de036c1a7847d000227a443c894705360b840ac8c3105e2083400b80b7108e278c377898f118e0144011836f0faa1f5c3ec8a19148a220c3d18b310e461c3405f8adb0caa196c34687fd10ca218c2848741190e16b43cc4023928e0a6c00b814b016e0c4c4f483690c0623bc4c788c7119226f415682b30576015c441870d0caa008c0bd836501160a840e984f302e5008e46389bd0ec6008c3d5825080af1ee401d805b020e1d8a028c3690c06006c47780db069e11f400089e910f20a6c170815918620bc410680170296211c4f186ef131e231c46489bd1c06327419181031b761c1413a82550aae05c42148425031e046c04a8097015601441b787d50fae1f6450c8a4511061e8c02d82050e461c3405f88630caa1a32028c03b141e210c01e89ab0c1a2da201ec4e70c5a0fda01dc7b90efa269417f4023931e231c4de87630e8622f402d8c870b5a00763b687bc8037015c0f7801b06d2023400e860313ea0bc417086cd062231944ab832f122a38a4103894100ee1c4c1648286803700f40678057011a0d3c00e8023007627d40dc88cf09aa07bc4cd89c51266) (ReplayFast.packedGroup 6 0x26144538ce70b56040c391885d007618dc11588430b9d0c4e26c80590efe1fcc67b8a5907c103d65228a190df603d455e428180920a0414fc30b12690a0602489b3003e2784268813900b20d3c08481dd13d2069449388ae83bb26cc4f08d55037e27ca02dc1dd02510126024813900b611bc26f801f023a090c1e6833106760cf44ab8949122233ec07e8a3280b704e402d830b125d016e4d6801f00b2276c377805b034a278a02dc9ad003e276c6aa81bf13d5012609c801f0662255c024805b09be11bc19e833b0616011c712813680b7047402d41b5924e28f4662405b867a0cec1b4830b11f2011c09b801b08e6052c712887d09da046c6dd819b115501261988957067a0cec09c801f062611bc26f82e10692012407e829e8093047412183bf09be1b642378049120a2f5c48788a1120223ec48380590c1a13641a582ad00b6147c4148ce91ada0d4417782570501016e02c860d09b20d2c15d82b3069e1bbc1588a670ec6158c453810302521dec3c08a190f6206d402d43519ada34821a5c34f146a1f543ec84fd0efe1e8c09482f5047d0d2608e81c504850c4e19e833b0dde047418983170686005c2b484cf069e04241a3c1a5124e079c11782fe802f0b8451580fd06d22aac14d820d0556005a1a1c905121e01640d2431785c20da44a2890d053628ac07e82ab105d0c4e19e833b09da0c2411b8d55037e042a11bc2e1117624fc482829b145608dc52b430985c22514486829b1456295c239882e853f389451541bf89da06fa121c4df0db235da11bc473041a0e320bdc4d909a2276209cc30b003e04e404189a713ae274449489cf0676250c19e890b02f608dc0f783310612257211bc9cf00b2275c37781a5139a0cec4a1834f067a242c0dc84d90c1a261c4da811d06d20cc44ae82e10536311c594820d10ce003405b806f029637fc28f812d0206045c15881d315fe2174094809705661e044c487430f6206d61cd83e0834b0d3c084823682f70d3c0dc8083134e136430686ef00b2261c4da88bf0bc6090c6aa821d079a1fe442b889b139a217409d8b3106a21b6408181050d0e159c60b898505720f9416c839482730c2c0d281ef003e1cd408e8083117e26d44c389a713ae274449481c500b21bbc0fc860d069e04e468089d30486355410e889b139a2cc41a886d90ac612f425d810308c211dc68482b902320aec643817b0ec504e61a7892900b2071426384e5139a04246aa89d30c3204e43bd8127019e28020d2c01f0e6a020c4da8987134e275c4e88929038a0164306834f0676250c18984c709ca0a7c4e6820d03fe04246aa886713a602dc36b8619054e04e42d3877b0f3e2104094823d0ba206940da839b0e850c4e02c8d0113a62a7c6aa879f139a286469982050ac6338214fc34f00b2071426384e5139a04246aa89d30dae186409c877b0f3e049c11e80cf042e17fc36882f08273042450c829f02720bfa184cb290536311a16fc5b31afd0a060dd83bb08560a0216ec03707110b1e3428426857b1b2c3818705076212720dfc7351a0104be2028a4c81df1cd452a401f86d203bc09789d511ea03dc184801f0c060af44fa82c7122a151c51681be858f275407b8369003e180c15e833d13e90af631285450e622fc44608a08857316a46b28adc825f0c34475830d025e23dc3bc88d706720cbc46d83d711b904be186812f06d20cec19e88db11ae03f40e7833111ba0b84594820d10a60aae037828d8aa2071e29f806c825f0c34276812f0e6a188437586c314460cec46d412f89da0c34185833b11b604bc04681c70da611cc17881ff041a214a0e3ce2516520cc446e412f861a03f419e88d6803f13bc00f40ef8106000407780df13e903be02f808311ea000419e891501de071c19d894d025e0a32150c65b0b9902e605c894c853f28645228c8916210a5e06585188527002c00a8bf6851f0bc46ef893c851b02ec594417d82fa1e4c35b82fa830b1b6c2d88db91c61060e5228a19030a060c55f82fa84eb21cc718422395c600b41114071880a01c2012c0d7004909ae3038a7e845b1374116425d899212a212cc7331505091621b89be848718341a54071811201c211bc4cf0c0100961cd8024846310f42bf422d8db6353a111c407058d08261ac8348840f0e1c51740df8e62037a0feca51057904ee304813a83f701045e141d989ca271a022c0451a91075e3388c18839f0b8c43d41c594c632620ddc42d1c79024614f80908173080c05c419784aa0aaa0c4c20f026d05be299865b0e19056e33c8df081070c2c0414143865e23e2041c0830362056c0008083023a1cb423e80e104620cbc19681430a9a369438e87210dfe2e92070c70105c2038455c87190e2e366c29c86670026002c00a821502020bc20a1c92502be05bc38c81430e2d05be37e86ff1029057e2a486810e39056e186800101061cb43bc88d702b60ce446d415b8cf22ae438e85491725050e3378539102903c6663827281c3153444b40838002020c0708463094e0c3447b89c9133e234c49a847d011a26cc26b805907960d3c6aa810913e61b5c30c827313de18341cb8c7501a6036c078885d0252085c3ac85ff0b4e1b446b840f1834a06d43a18d09056603c46fd814281e31d0c3b18409047903862be89cb138e278205fc4071955020e0008083061a))))) (q (q (q (ReplayFast.packedGroup 6 0xee006803b0002007c1a780b913ce005c4ef84dd00be037c4a68aa30672245205cc00d0171037e06f894081cb133c52140df8d962b2465a4001801a275400080b981be017a057c22d13e1020e5a886aa80bf00344fa800d067a020c19d80b900bd020e00681dc802f04242678569032500361858017001a00ec39581d70d821c6438b853d0cce25cc19c8ba4808f13c431380ae802f00ec006801700371cac5c84017803e0034115817b0612020c4e68569069e318409881e6801b007c00689350076005c27386d9023a006c1a7808313ae11bc68583bf079203b44f980e513dd006e00681d9002d00360bd803b002e007c08e800d1a1603b4198833b067a255c0af88f9026e011c48c8d9f0036071c414415f8076007c08e8d0b07920efc23784e70db2057c07e8d9f1b3a0a7c41484a103de14fc1c8834f036a06944a4829b00da204a0dac94b053601b441541a58c1216a403c8d5e82bf2444489834f01cb35e45e0856310ae039425f40ed879211bc27383ab021a03fc07582ef14c20e2a006c3690076005c273817b0db2007c08e8331067a255c170800d0c3e0f240af803d0d9e1b2c23b85ff01da0464048819b064900f61e48a8b097633cc064819d140636ea006c33112ae0b8419e833b003e00ec00b84e702f60da436c811d010624a44a1890b13a60d3c14d8c47160e2ca44e881ef041a18242d48867001a11dc0a58dff00f204b408b884103a602ac2e8845b072200f2057c3ab07e60fbc05780430052009c6414017803e06e40bd801713d224d44f08109099e15a41a7892705fe0bec10186b70349005e00f811d0dde0cc419d833d12ae0c5c1a78109002e133c0da4203845e079a00bc017121d07f636785b906a106e600f811d03721bbc04189cd12520d3c084817b1a060c242b4834683af1cac67f41b98106275a0bdc03b003e047402d415f8106242a02dc30b011900ee02d815f03ae11f401d870902f6255c0dc894d04060cbc48a89b714561b344a041b99c6e05ee0eb815f02f600ec0dc805b0e12007c08e83690e0207f40ac8339129a080c4a08b29044635aa0fec47d122a26dc07e8a0d09c1075e02d817b000227520dcc05b1362007c4ef84d102f6279c2b4801f069e04240c9c9271622064c662417b8076016c06f415f803e075c02dc30b00b50386323832a80b7016c0d8803a80b7038400f803b00b61b6408e80831252137c49083cd1aed0386070803b00b6007c08e815f09be2484159415f8076057c4ab872b01060cb44a18b9d14f6144437e88710aaa2e320afc72b0e021c5c333871914f6020c0fe894306723862070c03b00b632e430284e512421cac00f811d02f6020c0af89a701c2274c4a1805912ae0ad4580417b88de31442a28a530939016e01d81b100b5050e39586210dae24844b48ad1092a0ec437f871480b70d3c01d801f00b6255c15d8143135205ec63089aa82f70af4197890482870aec37d814302f61cac189892b125a06e42b48a670a3e2e74196891886271bec02c83130e56154c52787210e3a1bfc33b8db5034a36da189c6fb06260cbc1a14313865e24320a1c2bb057a050c0df832f121a355448942bd89da36943658a5685770aec15e43098106273a15ec083139a31844e7415f8e5a057c53d86fd18290aee3968083171a36942a686fd0dfe1c7433b887080b70aec23e8701196605ec39581fd1b361c5c38c8bd70cce14f4009800b17ca00546db8ba50fa6016408482b500b50aee08e8083125227344d38d5513a60aec27f89208577047439680e085670f3468542b18ce6178214fc2e114550a0607f80eb107908de38188a2807700ec4fa805f007608dc4fa833b067a02e211bc03b03bb007c0ebc11d0b3d042e3ab880b08a100ee185810b03ba00ec00f811d126a08dc0eb808313ae342c1e684f512ce253a0ebc6d9023a020c4eb846f1a160f3430a85b105c21b54381870503ae370211bc01f0216077401d89e913c20f2c4d9805909b206e411b89f30dae18542d885ff042e0d3c084885c846f27846aa89b283bb0c2c085808313ae00ec00f8a8903ba24d2085c30b021506d62b481b5154104e633985d88217042c09c803b003e0a7c02f811d046e11bc36c8d0b079a18542d882e10daa1c0c38283b109420bbc2ee4237879608dc36b86150b6229a42fc82a70d322f3211bc17b023a0d3c2b282370dde0ac4140417b82f626ac0bd84cf13510a7e08581390076007c02f84df07960624263811d069e0a7c2b241898dae18542d885f9054e31dc2ed85dd09220b9c0c4429f869e137c3778237053e0ac62b48aa1113622643e087f719890a7e26f8281823a0cec19e8316846f26ac4ec8d5513c9062632086d50e0a0ec2085c30b00be04e401d801f06760cf427682370502042c14f8188850313b436b86150b620a0447d8a57163e11bc1e582a6853f13b46aa8a8906110a06170820f108e1774249849b057a1b520c4c189123104e601d805f0106188419d833d1286242c63781388457020c4944139988e211a07dc0fb02f1012633d86b08077012414f801f023a04e4140804904860efc1a784df08de26cc469899f139223544f7860d03b227a418987d9106e225451a82ad056a253c01d851f105233a46b682ef03760eec33d828680770aec15984d90372183402c834f0562162c2c885630892) (q (ReplayFast.packedGroup 6 0x25c445888df02f625dc26a852b0dde317c5f18af3091a1af44b7839d073e00f44be81eb0f0632545d681a703ce1a2c1ae813b192202e20f3c76b03cd07ae304821d0f7e222c3d38add067a08f41af835d082d077e13288df0616247436c84d50a5622c44b8896b035e036419b89511652211c0f781ff12f61b9c41880b708ee325444587a70e1a05bc19e81eb18be2f8c24686bd0d720ffc3ff839f0b921eb43a082190516077a0f5c1af1042206c3ac8837052504364b5897111621cdc68b87350c06237c0e7897502f625dc26a852b00461bbc06786e700f2118423b8b1b020220c440b882110360a6c0ff830b021a28645228759110e254448e897b175a05bc19e835906aa2ebc59840c597b6247203cc0cf12d625c445887371a2e1cd430188df039e25d40bd89770db214ac01182650dde22cc67983bf03d60c2c1e4891d12fa0bb41778079068a0d641af835d12a2079c4bd867516121d84062832683cf13542958bc110ae213c3ac8a0f11062eb45f1816f067a297203cc4d50a561bbc03c88171102317c5f1848d0e1a1af40f3841f0c6e076433041eb877e180c46f84d512de0f344b3897b06162bcc1cb891d103a01643068ba0839f1cd430188df0046345c39b81cf12a2318416b835912ee342c18583bf123a07ac10f80fd059f0cdc47f421f877e11bc26f80391a6225ec1e481d912f907ae23784df06b222cc07f8039094225ec1c883ad12de03d426c80590c1a087a0e7c72b05c207ac0e780ff1c7107ae30180e905c2004412b81ff0dbe1b9c0f580dd059e1b2c3ed867b050a10b4218849c83d707fc46f88b308e21c140f58b7b158603241a284bf002e25da0e7c60301d20b84459883101d611cc3738d210942296c21487db02a621d45b08a6f04aa066c1b240e985c2073c0d280e9106104362da881e80471cd439b8d1712720d3c19f88ff061624e4377891d00460d4c07e897b0dce1974086836b1b46127a011c91d0c06237c49c86ef0e5622c44b8896b12ea14ac26a817b12ee0d4436c897b057a1974144870d12de221c273862d108a16ec011839112fa0f241b6435192ea0b8430188df0c42064c1a88cf91062033c17780511a9629821bfc39118b105ee29586ef0ad2118c00b81090e9e2cec1af835d036e20b441287630f82283c62f80db02f509ce1708193123a180c46f896f06de0d444bb827306950dbe67c883105de16d4147436d87de00f434f8baa86d725ec49c80fd053e0c2c36f86e50dce24740868e250046367424f897d042a14fc2a881e112b21f6a1a9c0fd0dce00e21a8c2e101ce21cc6ff814b1b76155c5b18429086217640b886c903c90d3e39580de868f0c2c48e431185de03fc075849914c220c2086c0390e6e0d1c4bc846108de25dc08684a50a3e0c3446f84cf12f622c44b881090dde15a46308017095620b441288230eb2220c4198d870e1a289c603865d06131f2c1a0410d861a237c1a389790e6e11bc4bb8109099e11cc36584610da622cc2b48c61002e12ac4a88345104620cc51388ff053e0c940f182dc808f19ac0aa4039808e00e439b4047861624741a3830d11be011c534896f079a25f46aa8d0b12ed00e636f88b30c420c2c48e8039021a128464084410bb904361a3830d11be0ed41d583b112de11c424f8511021a16c451c82e505c6348a086c97d021a0c2201cc621061624741a38979061a237c45985b305be1994175820100722fb467c831112de0e4423987030c96016426c895118c20b5c1ac89771a16043427e83bf12b21fbc1ef8227088e0a6435543478e6a0d1c185891d061a237c0238a6912de25f46aa8a8912ed023648e88df0e6a0234680896f069735544be4347861606fc1a343498cd625421a3c91d061a237c4be808d038a25bc121830886870834418433d8de21954386433b88b61aba19cc7030da90cc636d846f0daa0b8c1a842898cba0a22197ca8116f10cb648d82551b2506360028077088a06340bc4317819a20c2189c0d9196d097e12f83248623084c418847318b50c266aa8976808f13c402383b915dd02fe05f87da859f1c0c06e42ab880a103c34140e981d20aaa164c0eb16510af64bd893903ee247215dc21304020e3206fc0df130224e419a8950856b2b5410082130715061e0bf8186856719cc35842b18aa23662155c2e905550a5e0648119031e05c20f5c2e116521b5419581eb1bc504e61d881388527049459e8a26845f35ec6d341e5829632740f2832a845b28840398094845714a4290848502bd029e0bb80a702e5088e32180e1052e1b52110ccfd0b9d087e3f783e0837306e465b420381b2323a0f3c21d0d7a1ae456e8c910bd90776219811083b7158c635406180c20fc20eccadd19222f020ebcbb107c1071e6cd87170c82104400982928093115c167804882f7330c643817b0f2d06e640c8b56836b182470d81f71ac2212a0d2c0f91c71065633d8004832703e410982f082f7076c17e415f840e174209bc6710e2d038638180e08263007c10385d11a1e1732076c7031ab900160028077041a383a06fc4f50329026e216809a80bf335c2ed403b874e0ac200fc527186d0006006805f000211f4384801f023a0da401d8d6b136e037c4a6866f065e255c12d8311059223a206fc001001a017c01d847d0e120ce44db40b985f20bec110821f1605) (ReplayFast.packedGroup 6 0x83441880ad01721c1438187db0cf60a7422a8453084610944bc896f094601bc4ba8bdb11fd02e64c081ef0bc6254419b88ff025e02fc3ed8511017102fe16b86450c961aa41ac82ad0ca102e636586cd0fb60534066817702e636ec13d859b053902b633c886918261bf4041c4250539016e2f1803d12f6007449c805b0106254406f833310d2304c2aa88fe8107087438087050e0626043ed865d036a287c15682c680b7178c01e80390036007402382e105e21b8c02d871710d2303c333850f1429016e01c801d008e0b8437185e3007a08a415e893912f6182410e830d11be260432e8e1b036a287c42582ad0d0a1ea421386a9047a1a0c15580590c8603844b786d5019613c4273847a808f24e44a880df06661c5c43484e911fd00f600d81b10322260449c80df067e0b8447f8cf9032600440a5803d011602241b28c9d06461c0c130403d90e6052c00d88fd003a07943648703017d00e61868029803a237c014896f1a02020a014c05b11be0074458897112d625e4014830b1a022e44375891d12fa25dc1e786c50ad2087408484cf07e60fd41c88447007225d459d882d104a1d643e08a0f1b0e0bf41028c0705b2330c53b40398722133c2b4801d1a0225f448e801b0072127c4bd851f0b521824630858712a2011c41a4029803a006c1858d010dd61b1c056804300520bc200dc01d003600f44b7862d01720c3402d830b1a022e4446f897912ee0f3c0618043015b02b4045845b1a25030e0848569019e0fcc06180fd093623fc43481af196e26043bf8531018b20dc07240c3899e25d453c8463158220945078b1b1506260205cc03d12de139c4bb84fb11be0074278897509ee25e426380cf1a3a01e62318b1b16ae260428f8868807b00f400e807912f6188405c860311be030c53480838dd625f436c808312ed030e188897a817300f43018347007a01e44bd88df12f225d4269862107a2006c00e82ef05da0dbc4b68d630362039c06380c3079a1bac4c088ff09fe2a74262877f0ac602c641b8a2680f300f44bc83d1019e0c3446f807912ee0f2c011897501fa23fc65b877b148a0d1c00d80eb10620c3446f803d12f200746aa897d0dae186468085b9092e17e443485690d0a34dc4c04079861a16fc1e8801d011a01e44ba408d8486137c68083cc80f3007436c830b123a129c18688df007a25e400d80cf17b623fc073883100f22bcc28f852b10d2260203cc1d5072e016430684d912e225ac40b8821103a01e452287590f6225f45de8bad18660f941f086190b72160c1df89890bf20d7470e4079843a16a440b8821103a21343ac87a9142204ec5d68127047e0f6c5dd403d861a071446f807912ea135c01e897b072e15f4067801d116225c404689770db213940ab830b1a0233cc30282ed123a25f4230821d00b216a42458c751ae2205c40e81070eb21ea442687b114222bb411f83e50b9a027c4ce84190215023603c8975007a25ec067802280f300f427681c507a2090c03c8976807b2a244bb803d12ea13b418680798616023201ec30b08fa2a244bb81c507a2247418688df1c760d2a00dc033004e00d400d897900f225bc01e897b0c42177454486c30b6225dc077897d09f2237c041c30b1aaa247201ec0ff12ea009c01a801b12f201e44b7830d11be135c1cb80cf007a260407c88ff0a6a12344108759102e21340e28019003a25c44b58023061625dc48e86d909ca33cc02c8c0d1a021184093897d04d604ec0f9868b160501e627b862d192500f6019803500f2006c4bc80ff12ea0c3402d896f038a033c00e802312ee1b642728acf19e6303c6694023861a237c26b839708c6042463a8059068d006e01a8033019e008c4c08079061a03fc07c88df12ea23fc296801b037225da00dc30d11be006c01e407992f62aa431085e08047008c07f89748047008c49c80f9067e23fa011c03501f223fc011897b00db0c3446f801d116225c44b5817b12ee2e4401ec30b018a25ba011c62116d90076458897112d61cdc39a8d170c06237c01181cf12ea05ec4bb801d000e00f407c8027006a23fc19b895105c20c2c48e86e50dce2db403c897b0d9611d45ed80dd12de21b422983f6807b083430188df12d625c4458817b12ee1b6426a852b0dde2ca417889510dce1b4c1ac82cf000e01dc14b84bf0ac62b0c6f68a66803b1cdc68b87350046073c0868a9310621b9c377860312ea25ac4b888b111be05ec4bb81df11fe0c2c48e86d909aa14ac39588b3016e0b946348477160e07bc372897b0172036c09f803d12a2052c0378dff003a04b408b81e703ca074c16187bb0e0a02c444a8b63010500f646f84d512e225ac01e856314ce08240d381b70e8500f616b88df09aa12fc25d8103077e2af40ec87b912fa292c01e896e803b07bc05b814b00de37fc0968103022e06840f282c303a6299c38288b7012e15b42b3806d048e1d0c3a8876308260bfc3a08c87040e007209fc2e5160e25ec23b891d12ea237c459834506b225440a5806f1bfe35f409685570206068455d85f50852109425d83f7077e25bc02c83970c1a075a05cc96b12e222c446f817b12ee11dc05b88ff09aa14ac37780b9102e208440d8a19148a1d644438bad02de0cf40f38baf16620d7c52e83290a161e2409f41e786ba086c1aa82ff12a2040c6ff40b992d6))) (q (q (ReplayFast.packedGroup 6 0x1d2a056c10914c9028e08381a30249027e2968888811b1c2409a40839036031203cc07701f501be000897c80db1ccc38b4057836e014c2c880a30481011e28b87a480732ee411786fd1ad500a61d683a51b5d0096002897e80470d6407a401d8df630e2002c01d0009006e29a870d111603643aa848c800b006c185891d061a237c02b896f00b200e40028975011a25dc1e584d11aaa04244be86d70c3206fc4bc856918c22544012866b004500960df89790c321b5c18688df01d22ca447f82a7035e1b240948a7b0efe02c44c04023923a35544be8ad118c22544170897b116625c44b58939004623fc14f82a7142e1b2436785b905ba005c25183450561008e2b4810909a2183402c81af196204a415b877b0f0228644118753198a12ac11e835f0d7211ac0128742800b00e44bd830d11be0c2c48e805712de016400289790052011c15e861900da25f2002c03912f60c2c48e830d11be015c4b784d700b2006c0e2802312fa001410e8d550dc21ba44bb806d03de19ac15e80ad12a223fc16b835901b2333c37d82b902061184260406d8b520e5c3068a7d153d008e0e2830b123a0c3446f805712de00e44bd839709ae183402c801b116225c44b586d70c322b440ab897708c6042401180d901b6034c041898100da254433582e105e20a9c2d385d11ae221043ac87a9104604a411e82411582060404f874280db1bbc084846305ae0d6455e8d6718d61ee42d585ad0ade283c5058533090d00e6185891d061a237c02b896f0c4200e4002897d00da25d4078804712f101b64b384df0796050c0c480de80d712cc1e540678c462a0a02bc62d0072131c27384f109ee25dc4ba89790212346c41687590f820c4c6c3862d0072139c4bb84f112ea13dc4bc8057141e0424002897d0dae131c00e897112d601e406d80d300ce01b44a8806b010625dc4bc88b112e225ac0bd898080d72b44347870304460fac353402980de011c23e857d00de00a436c83d1023a006c45889710c4218644bd897d079a2f6c47f806b03de1ba4056406b80b2135454f806b0f4102b65498c6905e220c43698077052e1302014c3d1023a25dc27f8d55005218644be406f92de18b4002897d00de259c4bd406f92de18b402b8a0f0072139c4bb846317a223fc002897d09aa04742be847d0036007445988b112e225ac0848d1b105a208c03c87590f8220cc06d80d31526361c03382f1034a20c4036895119f6052c0378083025a147c0d08487073a02b417e83e305fd02b606980db09aa08643a18cc30ad62034227858880db0b5c60d844280cf04244b8896b05aa0b8458882fd12a20d5c3a14047861a237c02b800512fa1b5c1148039098e006c458897100b2011c4bd806b03de19ac15e895115260bc43688c77077e2dfc37d835900ce1fba035c60d15ea210c50780b8808f11f42be8039061a0f4446f801d00ae00144be82290036259c02380b300d61fe43ac8a9d11fe020c13980ac808f259c18688df00360074023847d0afa04741e884ff1086283c11484c7116225c4170806d12f619ac3068af50173292c5db80d3045501b636b8e3b0b62370a035c47d0afa00e408e83d109fe016402b8a0f000a25f436b84c70036007436486cd016601ac38080b9130223fc036833f12f6259c49c406b80b204744b8896b12a202b42968a9d035e2f6c02d877b0f0225ec50c8967171e24e415b806b0ec902ce203868f0c8a02ca056c8ff0d961b342be80830e0e146c28880df05e236ec0ff81a5062d015e002897d0dae00e400d87b9104a1df43d087f11126346c4bb84e712de016454e88ff015a1b2436686ed01722544049835900ad02e611484c705e20a9c1df84b716fe37fc67c897a815b23fc002897d0072006c00e80ad0d0a1a3c04189810dde1c8c1a2835912a20b846be82f1064e327419287db028e078c59c8195106102b6273896f08fa1b5c11480ad1c7617f44bd82170c1a024c1a4823c815b131c1df84b116fe25ec2d886d50bf60b8410b809312a1020e47f893710d1016e06d8a84807b182c0914005843a178c18688df003600f44bd85a900b62a4c0568a7b1302020c05c800505e2083441880bf0196118423b80ed12ee254408482d70dea031a05fc01b00b602b453d80830172001417881ef007219a42f1803d12f626042d48609003a0c3446f80bf0c92371c35386a9055a2b6c3cf87a10f4e208c5078843107617441c880c3094625d41cb896f09ee139c4bc811f12ed0016334898100362a4c01c801d05c20b944a8883105d60cdc47f818d000a01dc04482850c9a1a9c061c59508be13c45a040b98106178c01e897b00b602b453d898100362a4c2d4821d061a237c01c8ced0b7a1f6c05c80bf05aa1b1c17082e512a220c417583370dea23fc03b82970186143429f84c512ea25dc2318109018f1e6c3e082fc818701dc00d80b915260c3446f85e319da22cc22281790292145c16184c504c625dc0458d5503a613dc4b740b995261b4c23c834305e1020e02d80ad14f6260400d8a930bc600f400e8039080e19ec2de80b912a20cdc47f807b0106006c549818d106205dc17280cb017f1b8c36a40b98cf60074203801b15260c3401c82e11652083437188310daa11dc239829d08aa114c27f40ad8036016c54985e3007a25ec00e830d11be00e436686cb05e2) (ReplayFast.packedGroup 6 0xdb41b781cb091e0df415e83a507ba15ec0a784e181fa05ca26fc17f07b9136e1cc86a6899b05cc01681748987130c2c542f7842e0bdc66d8156899304b42ed42f38d7a0bcc255408d8e660232261c0a10b0d13063428156897b1b440a44099824a026409344bb86ba1c8a25cc1f71c362bf407744b3871a018a174c2e51b71068e10c818f083e034409481a308850546174826902a20252258c741040e07cc16c82190ed10f6e19e8c050e1a1acc2e683db073a115a257c32506560d8c56c44ad863e09a2254c0b50129126e0fc8ba8892f04b40a444958da60b9414e4493857a0c92248c3a50d5d123e0e0836306f912161e5813e88ff06540eb8b4e88f70ee41ec44798a4a116209bc001026e25d2161c2c30d5911d60e181cd012904de18389d4811b023409b446b843a0164077803d03e207d415782b70829117e04583e688bb0e94356440990ca1a32053c705029e029a153c1e305b90a4e28b83e2851b0e640c083b903ae05fc14983d707ea2d34015417f86da07340e1817e83fb11c41e489f6837b11bc0ca81d7054e060414640f1839e03c2010c021024d06c60ca846f081101be0fe806e813302640de400d83620232002c00d000902360468349800225fa0c7c349031d02c61a480b082f70d240bd445986921cf2098c3490261115e1a48a0a82bf0d240af42078692081a22ac3491ad10e561a4839488930d244cc444586923462221c3490e8511061a48cd8837b0d240de443d869230aa21dc349180d10e61a48a5c886f0d243a3443186921f92213c349100910961a4874a88430d243b140878692021a20fc349163910761a487fe88370d243a8441786922e3a20ac3491605100e1c683d684171ccc201408d882e083c1058671082a24cc4a683050e02255c65a8333122a02346a344198f621f1a20bc0010dfe1bf43648417060625fc3ed86291001105e20a86ff0e021b241a38307060a30fc65a89330bbe10a438e808d86f6023220ac6ff0dfa1b241d884150bbe19f400087db060e30fa20ac6fd0dfe0ec43658415082e153c251820101d60bb220bc6fd0dfe0ec420a84170bae004c00a80011062106438e83071ad510663978cb4882f1bf437f83b10d961b242ec85dd0e220bbc25144158dfe1bf436580330016153c2514401880200e2209c6bb05ea17aa208ca0f18bd0fce00089388527075c1dc83ee805313740fe819503ae08945a78028851b0e641a983d303ae089401483ee83d711bc2f740f783120d4c14983ab03d60a341f983ef0416084c07b8d5a881b06240968ab68813075c153440387021c721a4c349060e27120bfc095059e074c357417d82fe05f2077c60b01dd04e6202813888031ccc1a343ff8afa141a1fdc57d0a0107462be81d087f315f42ae43f78afa155a1f5c57d0a090f9e2be845e87c715f42bc43df8afa156a197c5a3065d0f762d0832e87b3167419743d78b4a0cba0e6c1cd065d070e0e1832e87a715cc19743cf8a760cba1e6c539065d0f2629b832e878b165c19743c189b60cba1dcc4e3065d0ede2cc832e874f165419743a588ba0cba1ccc459065d0e4e2bb832e871f15d4197438d88aa0cba1c4c543065d0e1e2a5832e87031524197436f8a8e0cba1b6c739065d0dae277832e86cb151419743578e620cba0e5c1cb065d0d4e275832e86a3073c569434f832a075c0a1434b899e04242574349800225c21a3c00100490d0e224852f0b210b1e1f583e7094106ce07f81b2818b052c06240a7814e0b1c0b94299853224c2198c5b506210a4e14980eb05190cbe197800112f10cbe18389e6835713740f2418f8256049c0d58b02823304640cd818f06f909a615e832681bb08f4134823e8023004412b829b01b903d623781950da902fe07a80be857703d415d432d81ea0cba037c0f500dd00a607a8028804703d401142dd81ea0b72116c0f5045907f607a81fc851b03d4146432981ea3482190c0f512350c7e07a889e862f03d4575431381ea0e22188c0f5071d0c3607a840c861703d41c642ed81ea100a16ac0f5114d0b0e07a82c2859f03d43fd42c781ea2a5a15ec0f51501025607a8094856b0a64113407181ea10942178077028e058c5758da9050e281412a8321063e01c404a42b18ada1e4c2c542a789ba12ea030c63108b6018214ec4ad09810a5e2b1872880df0cc40374293856a01ba0fec1fd00dd06160c2806e851b1c9c037428b8fd601ba142c2a700dd09ee67d806e84e72acc037426b998201ba121c96700dd08c65c2806e845f2a54037422b91c601ba112c95f00dd088e4ac806e843f30b403741eb95aa01ba0f3cae100dd0796545806e83bf089403741d7879201ba0e9c69300dd073e347806e838b16e403741bf8be201ba0dcc5f300dd065636d806e83271b5c03741918c3a01ba0c6c5e30c65062630b806e8303186c03741578bfa01ba0a4c5fb00dd050e2ff806e827f17e403741358bee01ba097c5b700dd04b62d8806e8247178c34a410d8bc60f32085c61300dd03ee2f186dc81eb23440008307116503c633286a681bf1d0406f40ef80b22df2074c1b70b21037e3e68340819707bc5e440c786ea0c9a062c28d02e502fe48d832d04aa0584141406f817e01ba061c2e514e902fe18389f081731bcc291870c81671bec52f40b18d1a21ac2b3856d04621ff42978591036e)) (q (ReplayFast.packedGroup 6 0x1e4059c0bf06420ddc34c819680f30a6c64b8079018a20f203ac00112fe01ac4f6873313ea1bbc1b6800f07e618344d8899b0c0a087410c821b042e255c16b8359066e01d428f82750b82195432d80b30ffa109c00e878b0f5e226c449824f0f821f243cb8319157a030462640b385ae159c059889b11261f043cb8abd08c211a4232810313be06ac4ea4075800225fc4ab836d043a085c03a89df18c2038a03ac915059a0d3c0eb82250da207140ab81a5013a074c34c8421064208b40a28172801f01ac4f6860d136200044bf82330c0a087410b803f0452099407b80750e6627d405388f503ba003c11741dd842e0874302806b13da18344d88229046603dc03a800112fe1ccc19f89f4801f0b8448a800f13be0d3c0eb81c502ae027434f82f11bca0852007c2e1000225fc39989f506da266c00b817b068a275407e829f001e0dec0bc8b35064a00bc0f1883c814f0004182897e80eb01d448a833f02c901d60b2870904ca003c3848265000225fc03a822f05c209a419582d308b6072435881750556191c0ee4075800225fc19a895705c2051c167814f00ea0c840e98d831bb501d60a382cf05c205641be80750636027417781c503d901d60a382cf05c205e403a81cf1b061abc054809480eb0b84053814702220b3c22984330d61003e000897f0d921b343608305069e050c0a4822311ea277c1df81d302120c8412c817305e205e428d8a17005e1c1c08882ed00ea003a12cc0cf01fa0ff44ea4165977227d207bc06b13da18344d8800112fe181410e80f7122a05944fa87331b7a08e637e8d7a82cb00044bf851f13da085c377865d04720d141ac895705c205941b6870d1102208c52282e905260c1447a80c905aa277c12c834e85ab15a42678c7b0d0a0bda0b2c2e10dde00044bf851f02ca1c344408a4505aa0ba619388850d9205241a7868518f6277a16ac163028e13aa11cc9ed0cba147c13a8239045d09d6377800112fe0db43868881148a2d7c39189df0d0a075c0ab42398dde147c000897f060a23d40b2870d002e22044ef8a4503ae1304391416585c20f8c1e78387051a08e40888645039e360c0b242598d9e09ca11cc399079e0e1c35381fd839e044207bc0f70666255a0f3ca3d0e5103de0ac8265000225fc170833f13ea1ccc38080391be2199c5f888730a262d84257815d06c20bc41828bcb04c102be08484cb18e62d5a022c1c50d9e13740d580af008902061e68381022101ce38281cb079e053c0ba84cd00e612b2035c06b043a04b41198605042e08a40f380f70986255c000897f0c0a099411c808113aa04b42df81fd0bba0e441708305051e0bc447a83d1019e26ec2318109099631d20fec26504e9020609681fd079211c404083b50bba00cc251408187921c141b68405063e03d41e5848f02ae02040e9869d0d3611d41eb83dd06d60e3c03284a88473099413a84c881ef03dc10e812d0c0a288c19a83f283cf03dc377806b043a04b4000897f0c0a288c1f981e7045f0cd44ab41e787e604b417088731c6213242ee830505e2194c1c888f5019e31644ea80fd067e2452035c605043a085c0358199825a373c55b83b080d701ac4ea80f7000225fc4cd803f033206760bd80e28333373c10e806b13aa03dc29586ef0e1204b42df800112fe266c3028217007e277c4dd819503ce125c26981490446288c02883f3045e132459c82dd08ee0ba4182870711ea0ffc11c8a451a6e1c8c2b1834505aa032419140f7800225fc302825913e901ae10e821701ee01aa071c30511e901ae096800112fe18141b68dcf09ee04442b0836d071a1ac4167817f025a08bc264842907ba0f5c1c9819d033201ac28181430d8e1b140288e3101c6033227bc12d080e03c41cc805e81ef181410e821701ee373c1d8c22f0762088c0e781950796055a1c5c0150016004c1c543fd89960ff2261ca2307e510860e2831085170a542618420847301643cf88171102016c38686530cb2197c136826f045e08e41c8821909ed0036006828a8a1714ac386450986be10ec2218d0489ff110c17f84ff05f9141630684d7072e283c4218af50a09141e02c860d09ae0e5c63383e50fe2283c4218af50541141615084868a030b341f944ff990e10ea27ec21d05fa081416c835d06be10ec22a8d0687b714ac507884311062ddc05c83da85131bbc269852b03ee0a2227dc567199113e6290848689ef121c233846508ad12ce1cc84b284bf136447a41a78e060b9c12f4107834e0d7c08344f58a622222179ca1910460bcc17e41e5832a079221ec73f087913ce23783c1093d07f61a981fc820f041c0c1856d03150a4e0cc829289e30cf4386865b084d13be25188910c5e0bc2276c12d0216177215dc2bb05e10a8635c8467054204c206fc2d901bd10f621d843c89d70b3c1be44a5874a0f720f2c46f09ba07921f1c36d03960dbc27143ad875a12920f2c1d703ca0f8c5184339825e0ce2153c49f1182129423982a706490f8e0ce83e287e70fcc183894c88db0304084846c89d30c0c49944e78ac60cba272c5a90c0e2f1a185c47306150eb623983ad0615125e10b86050d0a17940ca849682cb0c0c170816507960e6435386af06e22de20b2c2e102ae24c41138d8f02ca0bc2271c35307320f5a270c19f0af5123e1b781cb091e0b3c0a384e0891f) (ReplayFast.packedGroup 6 0xc960e986a88643001435886ad031a074a18fc3d308f5082e1ab820b079a2e6a105c00504160d2218dc475076e1a42105c357047200145f8820b02210c662d586570b9d03f607e82f682831bbc16b835910be1d9c0a0878b09e10c5e51582f6809f11bc26e8d5880570fbc1fa804f00550c265b8800112390186030809485430a5420441cb86de0bda0bec843141e14ac0be848703f20a820adc1cb05ed01ce0ad807285ef001448a42ed86da11d411942e985c636b213dc47104f50b56210813e859b1f44213414580b203040a242cb861210ea039c18f0e2e000437e800512fe01cc65a4039800a00e2163c45f0d550b0e4218a0f15ea030409842c187ae0f7416783930a050afe1eb83dd07a6140a050c0a108a10ae607f82630da2094a159c2e501d6094a155c3d107d50a7e1c682b2853702cc0d2429399962cea124c1f70df618242d4821d02260d6416b87b90f7a0ae457a87b3070a09243b4428786b21bec15c428388b62d5205ec0bd0f29035623380d50911020e0418b5684ff21dc13b84a281cb06bc0728c7f196d09f607f8189165909ee36581b300220c2a13bc25704ee0bc213cc3ad093d09de0c4830a803f0e5c02c84d70f421e9c50788430a0a2bd43c1801f180a2ecc29980c108ad098637e826084eb10ac217849c80e701cc1f9407580ea0fca132c2c307e5098e6ea83f282b7056c1f941b383660fca008c01107e509866ab83f284b709ec1f9424384860fca12cc2650555095e54983f281db03b41f940bb81760fca12ac84707e5094e58383f282bb09940ae424f84ca21ca119cc7d07e508b618b83f284472e641f94215972a0fca107cb7307e5083613c83f2840b094c1f941ff85820fca0fac25b07e507b633683f283c70994341407780ee0fca0eec25707e501fe132807e8357099413041a985060fca03dc07b07e5069613f83f283470a1c1f941978cd20fca0c9c67b07e5063e33c83f2831707fc1f94189841a0fca0c3c2cb07e50016183800483072b741028103173e104a0bec52b141e210c5b38d8a82df283c42184890d722f620a9c0531821051610e805901de11ac01e81f103ea081415b82af0e82061c20d40f79b0e13fa062c50905fd03060698826817f06a41f940b384aa0fca057c27d07e5013e1d4804e810f021c15f407985c63622039c6810e660b342058b9880e30b5c437406b830208c2024c20f07e50116109818915c900fe4418a0f073a2d140b740358cea0fca019c6c10d8e1b0c0c980f513bd00c65228a190ada0d7c625818302fa062a013c819004d006616986aa801f003c1838018804f0424265812680330014007c03300d627b4000897f001e0fcc166860d136208cc302821d042e08a4013895700320c1447a803113be06541a781d708ee01140ab89d5051a1a140e984d5006a0df41b381171a7500d637d8359000225fc0d08321122a03644c6812b02061dec2628a45052d00c600389570df60d6416b800112fe0b3408e8b110f76225401881570d0a1ca42b18569073205fc197837d07ba0d4c5b28cef00860fc2018cb110f762254000897f059a0efc02489d5007203ac23989f5058e0fa45af86b107120f246e84019843a1814119806b13da18344d8800f0066009c4ab835905ae0fcc000897f059a266c10c821b042e02ec01a86d10d8e0b8c632834f0286052400c830513be0efc0e988f504c60424588804900ee00b401887bf13aa24545908783098e0d4c6c381a2806b02ec4ab8359000225fc01a883d084207b41a78253007e277a024c46302122c442658994807f255c000897f059a0bc418280cf11ea04244c684c7099e0e6423a832f06fa067c1b3403592ae0b5c1668009060a23d401a89df03ae055c17881d3005a098a01acb110f7e1e0c00c8009133606941788915019e0a040c784cb13a9009e1f9800112fe0b344cd8217007e0c1417088f5009202ec03980750366275401389df02f6056c4fa402785c202ec03a81d702ae0bc40388035004e1a6c1f84075907a108459b407384f60b341cc817f0d6219e433d89f5022201cc48a807513aa0f24271407588fa01d2024c3f3000225fc18288f505c209ec166804907321ac433c867b13ea0444382815300e60cac48a82770592275403ac28d0a6a036405789de80930fcc000897f060a23d4166821700920df406081a113be15a4267810902521dec50c8823148a12ac66286b505a901261f9800112fe0c1447a82e104f60b341a282bd08b6012435886af022219e4342870502a627d419586ef04ee1c8c1648b291136275406780850eb21354574403380d627b4000897f06da085c10e86050c1a26c400783f300ea00cc48a8079059a08cc05980bf000225fc1ba830511ea06bc06089df099e04242c980e481830d3c23b86c9121203241498272817f02ec0388b28816700044bf873313ea1bbc1b682170ca61a64386827502ae22040eb8823148a0c144ef82d511e901c605d81a9050e00b441e4033800225fc13d82cd053602cc05f80710222053c38280c1107a01dc143803302e1030664e836306c210fc5a9407180f601c40738dee80e30b34573807b053620f416e8033194201c40b840bf800225fc03c827b0e6627d4329867b0d3209d40888345029e35f444284bc81670b3405940798e6627d41b682cd0a3e14c4295891513aa)))) (q (q (ReplayFast.packedGroup 6 0x19045bc832d01c2157c1b881670d5e0fb405a4009885e0db418282e104160014088850d0a22144c28783c9079e2d841958269026e0d841b8837306c60e94197811b0a06009c022800900ba06ac10680b4804f001412780cd041a033c05a804b13ea277c1e6802704050116186810103ba01e40f1401586da1b0436381b9026a024424982d30921002e357800b0a1a143c00a8399076e0e941d3837d057a0a941b382270336071425f8484802b0054005850f0d5e01141f3808b00c2089a022c00d05ee143c28686a901220cec047837d011205ac12c812d00f2011462e830c811f085c00282bd054a0d9c0cd830504e6255c4ef830107990226002833b001a0bdc28785130d52194c28f821706fa07040b5816d012a02bc0ef82eb03120c34066810313ea0b1c3778acc802b002c287835707920184113808b011e0a94044400b81220054113808b011e0a9400686af01561aa41be83b7060a0f7c1f3816303ca0c8c08d80c30266002c1c582d482670014033819681570fdc1db837c802b1abc22386a90a3e003400281c505c6078400a813f0cca02ac1cc83cb01ea04dc182811993ea045e4cd88cf13da26c44998507079902ae1ef831707ed019e11789f480870014088402b858a0c92006c00d0056075c1df81650dfe1ccc0028039041604dc38c8305168e147c1b580d913be15a47118ccc8057059439986ff00861c641b58717032a00e400680670302082c002830507f600ac22d869b02ae0c0c05580091205010e0b286ff0e661c641b5850f00860c0c03080ab801a1ccc0c0820b044e0ad4045808f070202261be830502b101860e281e88087059439986ff0e3214342878717080a00e400680670302082c002815703a61a7434d802b00860c3c1fd82730232001c08b83bd00c1010e0b286ff001a1ccc033803903021c5c0ab869b00561c6428981430da2063c20781c503a606ac195869d0a1a143c202820b000a010c1828119098a0fea021c007077a0fc4021808901560d9c1be4043800e025402181331449059600681810e66079c0b281c70472004c2298677135e0b440e982270e2e1b243608142838f079c0b2800d03021ccc11c801308a619dc353834f0dda1c040e341e78e66079c11c8d9b0029079e0e2800d0e66060436086ed0e021bf400a84530cee098c20082d10d4e071c1f783f1050a04cc1c241c78d0a00e4006820b000a0efc0eb81e682cb00e400687330302082c0028165038e0ca411c800b08a619dc3538685069e1b2436086ed0e02050c1df81e793aa277c4ab856904ba0d640f3434f8e66366a194c7330652114c11c800a865306043998351001619dc16882b50d61071e006873303020654112800b08a619dc35382d103a6071c113834e838f1b2436881c682cb001441e40398e6600e2006c329001a01b600284e8801b0f8c03686ff0e660034002813702ca10ac06c80e282cb1ccc384836b02c910ae10581370a5a082c399800513da01cc0fb83ad193d05be39980730e321c5c28f865302dd01b621586670dfa01b2215c00502221ccc09b8005001a082c33b8b0b08560f8c4f682d112660c145ed83cc85a30644168442b880e1c7219dc1810675106e0c084da88271344597440d867e072a13ac46f04ea07aa1fcc4d700b2310c57641d1829603b20acc15903a10f7e0ac83f88203056408042f782b20f7a03ec15900f905c60b882f682eb05d417b417782ee0bda0b9c17305ed0e1e1c382f6879f0f3c17b41c183820bda0b6c16d05ed01de03b82f681f303e417b416b82d60bda0e4c1c905ed102e2a982f681cf039c17b407b80f60bda204c55105ed101e2aa82f6829f053c17b416382c60bda0b3c16705ed051e0a382f682c3058417b414d829a0bda0a5c14b05ed100638b871d0a221bf4214801300160054189414589ae0512145c2b1051502665ef8098850f0b5c14342a7995a0a9a079c35d01e50a361b684de807f14cc01f41bd837a0a321adc00506b50506002814082cb00140b243fd88ca13e215dc6d305750fd63638494813f135404f42e7800a2ee2008c2e70021011609680448653001420040f1821603c202dc4d700b50216002808486170c2c19441ed8b6607b21f9c0051ba500ee311803a84f70b8413d43eb800a373a05dc00501750236002808c87d300145f840a7800a029a1f1c00513610f4e00288ce879b001447a43b5800a266a1d8c00513e90eb6329865d0e2e27d209cc407027108d60f782351a1a0bc213bc6d304ed0ea624f8cad04ed0e3e221823a870b1b34178417982f20bda1c0c1d3054a055a141c345057a0dc41418722851b0db414643778b92362c410881b0eb220dc606847909e9006e0d784d501b2006c58a83910efa20d40958d2f09e90d6e17089f50e66225c6f88b6117e10506296852b06ee0bda058c883141e1f141ac82d709aa1bec467899b01b2036c06982f707021e5c240837716620d6c00e833d02820a44058437786ee27d21c0c6b90b5a16ac2e187490892121a1bbc73304721ccc6de8bb8858f024c17f8b5d12ad0a661dc83d3065d098e22d8dd881ef373c20640e58a6215a4267810901ca005c51380d701a20d7c419883f14321d6407b41ed83da098a0e7c1cf05320b1c498436f800a26c430689ec8033116c00c436b8a820bda1abc53f05ed0cce002836d0691) (q (ReplayFast.packedGroup 6 0xde2bd84a48063005c07040218df601c200bc06b067e01ac377813f0cba1c2400280a7079a0f4c1da8001004a05b40fb803113aa03f4052811f0e1a02e4033851f0a5e008401b879f1082054c18c85d508620e4421d84a3002e10d201bc00513aa03f417082f1027e07dc11486ef10462914056884b0f52041c0a98037094e15a400b834b052a0d140fd82ab054d00de00289d501fa0b8417889df086a06d425184ef037600dc1dd817702f2108c064837b06f20462056c12b13aa04fc0fb865d18f2175435c8391015a10d4251412b93aa131c2678435093d00864ea813f03ee0dbc306812b036a1dec42089df099e005c084835d06be361c21284390fc616ac2e983a1009a008208fc9d501fa04fc0fb865d1102221c4118845023e0b840958c790baa169c35c8391029202b44ef8435006603d419c84a30e0a05fa0a4c9d5098e133c60e412b86de003c0da89df099e15a40c88016823f1c2403340a5827e07dc377865d1c36287c5938841109621143458687056e041c44384250e1a02e429784268063001409f816d00d60a244d8865d0dde142c44388451c36206c05383cd1102208c445883b023e277c112818109aa0004012814116ee22343d48a45143207dc0d6839f04521c241e983b500ce04ac0188c0500ae10f2018c13f0cba1bbc2858881014e0f3426a888b10762234018875903ee06b41cf839d110e0a241e983b5001e170c052412b85c2075c0ca84d50dde1af46438c5f0516033c2b182f1050a1b24367814902b9029650c84d505f20bf4437835d09062eb4122841504961dba035c005014e0f341e983b50002009409f83b10e66003401c84d5014a06bc0b6860900d604fc00686090e66029406c8005043a09244ab835b0e020d141d6816f155e1ee43be82af05f204ac051845482db00040368024814b0b9c002816d0dfa373202ac1b700aa1134052419b83ca066c0d841b588de06540eb84dd03ca093c14e41ab948a04fc2d585ad040e21fc3a082a109f500e601c89d4828f0df41938147059d069e07e8409076609fa0cdc3570a2e05ca0cbc0050b522b743dc884311061734285870d0722275428f80fd04fd064608482f2830f0e5c0be416182c20c8a0b5c883108608820a8c187045a07fc0a3815102d605c20c7c36b10e105fe204811082db1c5c173836b07d101ae2d48d43072e207450884e504de1732014c46f09ba01ac01484a082d701dc41e416980fa02ba0b2c1db13bd058e00280a711e9056617f86bb001e31e20abc0cf02e50526064827282870ee42bd413f800a27b2090c3dd00121ab2062c0f3026a110c09080c4826b110c043823e81e72eb458d841705961102043c0f3010d009e013827e82331ab43588685031a34dc0ca81bf162504060a3815b09d5010e07e8043039609fc1a980268157102403d8178811f10b40bb402f83520694017807c80df1374037847f03c9010e07e81cb0751009e0dd81788017052c0b94009800a0d24020820b000a27d41b6842f0202002c02180270156002449989ed043a023c1f9855f036a056c604408f8a22144c1e7890900b9002602081010cca0db4217820b0732010c31186af058a11d4047855f05320022047c005011d009e1b683990202009c31183710d5d009e08080ab0016001401389330c1227b2013c34506e60c140218005020202ac1cc800b06da194c105802712660a641d8899b079a0fcc4f6821d143e2abc70d868b056e21044258a190f520be417f849b05b21052020c3050416010409b83c9039600144fa833f07e501061058005008200d44fa83eb067e0f3a044c7b90efa1e840a240418266002c329851f041600144fa83cd13da26c457d839710921d5424680d9079e0fcc25c84e88017194c28f820b000a010c09b81190016181408581910082065c0138305032a04cc4fa899b119e0f3449989ed136207dc00f850500b208f43f8821716fe0efc1354041885e00140888043026e0464005810b04160c14099851f000a0644302850d0a1e0f3c044819513ea046c0208383077e0f3449989ed1362131406c850500b2040c0b44133800a270c1e6411b800a27d44cd88cf079a24cc4f689b10a0a0e5c02c82108113082c004c009011104660218119037a009a08cc181020210bc10580050cca04b41188009022202241e7400b8606010c1b68101085e0464332812d004e065409f814907161444287806100150466182830306da010c09b81010a3e082c002811b0d5e111c08c4117800a045a08dc00504160db402183030a0210bc0f186430c8a0dc40808027032a052400581a700cd002e15a800a8087010c0cb820b000a10344fa4043885e0f240214101885e0014320810107920442080c641085e00140888699026e03841a3830506061a6c34b851f000a143428783cf1336233c1e6893301b204040bf8027065e0a640ca84c71362016419f803506de27b428283970efa1fc41f08c3d024d04061e7851301c2190409182a905460c8c02e40e184160ec2055c63107320db4535408f879e0442022c1230d5d009e1b6804505c200242078d8516f20cb423a8363074a15ec013832e808b082c0228089800a27d402ec33712ad01162178005079e01140cb8110809700144ef84cb07990116105800500cd009e18280050a060e9c1e2842f06da082c1708009081e) (ReplayFast.packedGroup 6 0x3c30289b102f6277c26a82290a561bbc0008017003a1ee45078883009700fc05880438a160cf41a085c90f9e0ff421b401d83ae065400b809312ae0b8417880bb050a0dd40a586c9064d000e0b6801109aa000400b813f004200940018833107e20d450c8759003900960b6801109aa000400b813f1136224c3ac87c1003b283c57a80f28007008409f80030cb619540b6801102f6135429586ef0002005c1588025141e220c57a8b7718be2f8c27886bd0862107422b87d10fce12c41a083c3062a093400e81d90ff9009600880170f721df45d6824506aa0d741a0876705990086001816d002213543778001027e005c06d80d3004220cc41f88351076286452287590f52041c507817d018a17142e5848300a6361c35f82f50479008606980db000605b400884d50a561bbc000813f002e008444d8893112a1f043d4817d0b8a172c24180570f32105c06f402181a6036c00884d502da14ac3778001027e0ac401085ad03e60b6400a879710862d6a010c0d301b604fc32d86550022135429586ef1986115c2b3828a802b1e843dc8011002e015c043838e800705b400884d50a561bbc000813f002e0f6c28587b90efa1e8441a8893110e0ac440d8b77002a036c00180c5089603a200ac0110dde142c443881b02da13540008017027e31641cf80f2800705b409f80110dde142c4438845180a1354295881b16ee0f6c4498835056222043d0877d0f72000400b80db02620314001848300ae1f3c2e380210681004600a8137014e0014000802506da0004012804b02b6005c02182e1010a01941c383cf02221c0c0fa801103a203b40a880bb02ce02ba032c17902e601ec03b814b029e0444008883c808723d400080250096056c00b895706b20b5c021800907e601941cc83dd05320592032c01700860fcc004806b00ca005400080250096056c09982bf088e01ca021c95700d600040128017027e1404038839900861ac442b81810f82044a038c001004a012c0ad80170a020df4035822900ca04cc03984470d5a1ac4038818d070e0f3c0fe4071802a0afc1ee807109c101ce47a89b100b204fc1cb836f0452233c4cd811707ca14cc3fc87f10eb20b0a038c001004a005c28083dd06420e4c1b3404b800a23d406c80650002009400b807106da00241f9807307320c7c02589df0406042440b882110461d6459d81250ac606841ee407380e2005c032816d11ea0fcc0048015000200941b680d9119e266c11485350e1204fc08b813306de26c408d844707aa141415f877d111d01c6000802506da01c4032816d11ea01cc0008025002e04fc28080750732010c35686b1109e18140c088430b52173c0f781a5016607d409140758002009400b850111ea0364467899b02da08a403285350e1204fc08b813306de26c408d844707aa0e5c28286b1064212343dc877d031a0bb440e8c0d0146104c1a28a111312173410d89fc80e70b8406c85350dde00040128017027e194c1b6850100e626c41cc80430d5a213c4288685141e225410189df077201d40408233065e0d1414b40818a0211d41b9831b01662d84107811080eb0004012836d0dde29041ec40738002009400b8501027e0db432d8653119e266c11483d109ae01642838505088e1df43f886b115da104c5bf818d01421f841e3407192ae0cdc032c001004a005c00289f50e660984040821480c3062407c82f080870e6435686b10d0a04ec0c04015802a0d1a017c30b01fe09e200ac3050029007e15e8232802b0054038809900ba0db400a835302da005c09f800504f61404039839907920e240048b170d5a044405f860503021a1432682810b5204ec0d284a1109e07bc1c88154802b0264021805d002e0014021850106da05b4114801507920e24020811103ea096c056802e802b005c0d982e104f6001428089b102c605b41148065003e03ac14082ef13be02fc6aa83f300ea1c1400a80608133005c00289f50e660262032c01704fe06ec13b850102da08a417081b309de01941dd81a9084602cc23a82ed016a0af2056c3a5031a1ac2008c7030021029617e82ff05b61422021c01702b6010a04cc365042901ce1a9827d00e20db428084e3061611d40e6818b040a02bc0d2819300f901ae0368348806f101c0c7403193ea005c00080250e6601ca00bc031067e005a00fc3c106da09d40f58403071a070c23a82cf0641005e002801f13aa01ac00b834706da00c40ad81cb01fa13cc0bc81bb10ee128c19a86cb08e2255c0a382bd06c600da00fc031067e04fc00b803102c60d1c03583e3023a11f40998099072e0f4c1da836d000a19740ad8303061207dc1b780590baa007c46681f11082212c4248153055e208c3ac87f507ca2dfc22380a5094e2cec28184e6814b0f1c4c487e719860fe204cc3d3076a19743038afb1082212c1818a190eb21ea40a2830880d700c400b8347000a01ac4ea833f00e30db40ad81cb09c501ae018833f002e0e641a38163023a0014018813f02b60c0c184806b030206f44ef804b021201c41468563167620b441287590f82210c55e89570132056417d409982b60db41b4834506ba0d7c0808157013101c600b834706da00140048387079e07f420d406b827e07dc00b8399068e0db4018865d0e12287c5938685055a1ab41be8121001209640cf814307ad))) (q (q (ReplayFast.packedGroup 6 0x2027c04f0001025617480008127094c000408d87d60002024c0490001021e15d8000810713b40004081811a000203dc0f1000101de096800080eb087c000407384560002038c10b000101be611800080d708dc000405f80be0002034c2df000101960c2800080af0a3c00040539c620002028c0510001000e00189ba80970954000404798420002021ca83000100fe5788000807b158400040399702000201bc5dd000100d610980008067080400040318c460002017c3af000100a600183a2804f176400040258bbe0002010c5e1000100762da80008037130c0004017806a000200ac3ab0001001e4fa834709d2001c19f801184860002003c001001e03f400381cb02b605cc19a895705c2052c08a400f800203f403c82b304a620f40f68d91034e006a003c00101fa08a412180670002042c096813904860b841788e31049e066407b811107d6073a001c5bf00030ed40018137068e000c0028001000e00e44fa4007800e0174002834709d208740b18011000e06bc170800f1362136400a877b0f3e03bc11a803c802b005c002800f136206cc1a38007002204fc274821d0a021bbc30485a902c6233c50c884d148a36ac51b868b002a07bc0fc81f305921cfc41e8445017e077404b819302d1005602c80150f4e08f2007c347002e001400380110a6204fc274850102c6233c07289df000610d437786090b521374007884111021c3432980bf05022ca406584a0801f0f441a38017000a001c0088531027e13a410e850102c6233c07289df000610d43848609143221346d58bc107861f9c00781d5017e1cfc32981f9093605ac3d0400f909a286426e82e1027e00141a384e90c12001c008802f0502128421483df0a1a2d841a2818280030014018800700ba005c0028163119e0d1c2748011000e03944ef8531035e06cc00789b106de136402c801d059207bc000877b0f3e20cc6458129047a015c20f401d868e005c28082e10366001441e8421017e03d438283f2800329141a38017000a001c0088531027e058c467850100b2136437781af0006005444587a710920cf4386823d0482194c32d821b043202fc41e80b7003a174400086bb0efa322c0d5401d802204fc1cd83950e7e312427d4001948a286400380110a621bbc09f81af0002000c00b85d10d7606ac06b8c8b0e8a1dfc03488370562021a00aca4500b2004426c80070a621bbc09f81af0002000c3c1883b0f0a322c61983430a4a289c06880151086220c0af833d072a0b6443f400f802201bc38281e4800f0d1c1da8007002e003c2058222800f001c036401b86ae0442003c3b102c6006c08e80170006004409f86ef000e1824002821d003a255c1ac82d718c20a1c10481d9032e159c32a865b086e107456580bd08da097c465401d803a0082003c0110dde058c00d811d002e001407e82770a02009c0e081c906f602540e9801d12ae31844ef8033005226c41b7825f00b2009413f8391037605dc064800718ca0eec277842304c9001e09e8017000e062402380af098a091c1df8c3b08320f82012c409004900760e481c1012a03f41b98257000a06cc00e80b3107a0fcc0a68322804f005c07e8005002202ac010895718c2277c019819b13620164013802586de005c07e825704ee00141ab811107e6009403b8167107a319469880c305e2040c25b8abd04d61ef410b87531b65009609781a90346193c17580f4804303f40558257000a06cc1708065107a0d5c0e88110803b07040e4822d057a025405981610351006e0018136801f1c24001801713aa349c5c58261006d000e0028031000a0d1c05388f50022000c06c852b027e06bc04189df119e266c0b68bdb1362007400d8337001d006e09f816d00222f6c06c8071035e135429586ef0c0a18240eb801b0caa0dda00ec13f02da00445ed80d900e21354295889b112622643ac8a0f110620ec6068be3067a116404f400f81b201c400884d502da14ac377813f002e003c507888315ea05f41ed80d517a22f8c19e84f1040e172c35e84570f5e08643b48251052212ea007c13f02da00445ed80d900e206bc26a8001002e1ee43be87a1106a30340518125021e027c0438105083e113c11d8dfb101d000e00e8011014e23d426a88cf133605b4114852b0dde04fc0bd89df000618141b7800f0c1200fc012806b002e024c0298020804b266c00880a711ea13540b68229003a233c001803f027e1824007836f0c0a05ec4ef852b0dde000400b80cf00421ee43df8a0f110620ec025402183ae065400b85010126255c170828305e20df405d82850392052c3648268800705b400884d50a56000400b813f0042000c012818700b2141c22687b90efa1e84021407180221bbc09f865b073a316200ec011014e23d426a88cf133605b42958001002e04fc00e860d030e0164283844d0f721df43d08893008730cc0608087183e04d200ec011119e266c05388f502f6277c0b684d5045214ac09f89b100061814007860900860074035c7b9141e2c542e4848c803b005c049801d00a702144ab40439336004405388f509aa05b44678003007e04fc304800f0c0a26c40bd89df0452033c00e8cf100a500fe0b6800f002214ac3778001027e005c44d88930f82283c441803f0126010a029c0cf027e05b44cd88cf014e23d400880030c12) (ReplayFast.packedGroup 5 0x1dea009c01100da0f34001821d0c160d3402c84d907a60ed400a86ef0e120c1c4ef806705c2004c4ea81410036283c441805b0042142c02982ef04e20374136847702961e7c3d180cd1432015408180a48043283c17880cf01ce03e4000803f1629006e001860b0111004e00180fd043a182c1a689df08de016417082f103de014c54f824f02961e7c3d380c314321e0c081812905fe06841a2800b110a10240358012802b001c0028049003a003c00b85010029006604d8024802b028c012401187c6001e00387330062010a004c47506f20a6a003c3b100120cfc0248003006201a4280803b002e001c0d1807d0116048c00c4009800a0054008806700620ccc0ad801b006a014c177800b029605c41c3800904c601fa008c03100210056182801513ea008447a822f09d20f44170801b0066014c04e814b000602dc10e84d51336233c0bd89df08ee0334081802701b601340938ccf0efa1af4208402780061bbc10e84d50a5600ac3868027102e00a4410402b80060874440888d005328643ac8d870149009e00186ef043a135429586590cbe009c17e87bd0f7e1eec3c1883b112a361c158826d04ce0914345835d0ee1009e35e82d9004e121a00dc00305c200c4034803b02221c140a7801b064e09a41b0837108b60112010c0370041007601b86d1003a018418840218092005c01880510042001c189402799aa00a200ac01513a9006e1708705029e031a00ac01501fa013c00684a308120d5c088800f00ce000c07e800d05c203ec035400d88e6021a001c0050005001e01781890041000e006820b06920c14001807700e2019c00d40038692000c016800d000e01dc1b68071011a017c013802b071a02642148475058100b60018349001a01dc1b6803c8007000c170800700ee01c400d8057049e014a001c1810692019447a800313ea01dc19f801a80071c14207840505c2001c4ea800d02b60f3c025814f02ea05cc134832b064e057401680cf01520244041806306ea0e441e883dd0006158c1498a7680cb0c0c1a4403d873201ec01e8110806f0b9407380928017039c005401186da0e6428080170d61003600683490606001c4ea89f5002201cc4ef833f002200dc032407393ea266c467819c80cb08bc170800700ee01c402b803300a6019404e824f02961c0c0468111004e10a4047403781c60604377800713aa266c467807702f6277c0398075006601e43298037019e0dfa025c0850095028e04d81a280eb065403b818103ae0a1403a4007800a001c006c00d0691001e002800680030cc4000403b8076000203cc0790001028615c8000813f0acc0004099853e)) (q (ReplayFast.packedGroup 3 0xb8400382f101ce03e4000800f0082011a007c2e1000e056c00682f101ce03e40008057000a0274067800f00de1a8c15f808c801f056c00680070722026c259848b02ea0f741eb8461020212d418e809480130db402480170a02068c007805d0006005c0248501034a002405981f5003e048c22e400f80920014003801d001e0062006c2e1039603f40058079001a0bc416e84a280230c14009833f0006004c0368011000e0434002804902c60ed41e980e5002e14044ef81a5034600541ff809b07ea00e401280930d9e33ca00ac16300920014003809f014211bc0008c65107a009404981dd0932033c4ab87850046) (ReplayFast.packedGroup 2 0x347000202041d84001860a004403680090e120c1c033833f0006056c1e68009000e0f8c6aa836d07a60ed4170800d026e001426b801b13be283c00081ef006a0bbc02980ef08ee052c00580cd0f3e1e9c0b88387020628643c1807f012e13f2000c15b001a))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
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
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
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
  intro h27 h30 h56 h58 h60 h63 h64 h90 h92 h120 h122
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u91 := (R u27 Z1341 27)
  have u28 := (R u92 Z1394 92)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u27 Z3012 27) 57) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨⟨(R u1 Z17 1),Z3666,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u90 Z899 90),(R u101 Z1889 101),Z2645⟩,⟨⟨(R Z298 u69 69),Z3873,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1125,Z2124,Z2799⟩,⟨⟨Z488,Z3966,Z488,Z488⟩,(R (R u27 Z1367 27) u59 59),Z2272,(R u121 Z3138 121)⟩,⟨⟨(R u7 Z714 7),Z4077,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u37 (R u1 Z1666 1) 37),Z2439,Z3436⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3715,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u27 Z935 27),Z1931,(R u120 Z2684 120)⟩,⟨⟨(R u7 Z343 7),Z3897,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u71 Z1169 71),(R Z2167 u122 122),(R u120 Z2896 120)⟩,⟨⟨Z548,Z3986,Z548,Z548⟩,Z1493,Z2330,(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨Z758,Z4100,Z758,Z758⟩,Z1734,Z2485,Z3509⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3775,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z996 u28 28),(R u101 (R u71 Z1997 71) 101),(R u101 Z2729 101)⟩,⟨⟨(R u1 Z402 1),Z3922,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1210,Z2220,(R u121 Z2935 121)⟩,⟨⟨(R Z621 u5 5),Z4007,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u30 (R Z1521 u26 26) 30),Z2365,Z3321⟩,⟨⟨Z787,Z4121,Z787,Z787⟩,Z1773,Z2542,Z3579⟩⟩,⟨⟨⟨Z186,Z3817,Z186,Z186⟩,(R Z1072 u69 69),Z2064,(R Z2776 u56 56)⟩,⟨⟨Z467,Z3946,Z467,Z467⟩,(R u121 (R u90 Z1268 90) 121),Z2253,(R u92 Z3087 92)⟩,⟨⟨Z680,Z4058,Z680,Z680⟩,Z1581,Z2381,Z3382⟩,⟨⟨(R u65 Z840 65),Z4145,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1842,(R Z2593 u122 122),Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3675,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u90 Z904 90),(R u101 Z1895 101),Z2651⟩,⟨⟨(R u71 Z320 71),Z3877,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1129,(R Z2140 u58 58),(R u63 Z2821 63)⟩,⟨⟨(R u27 Z503 27),Z3970,(R u27 Z503 27),(R u27 Z503 27)⟩,(R u92 (R u90 Z1434 90) 92),(R u37 Z2287 37),Z3158⟩,⟨⟨(R u7 Z723 7),Z4086,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u101 (R u65 Z1692 65) 101),Z2457,Z3446⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3721,(R u65 Z64 65),(R u65 Z64 65)⟩,Z970,(R u101 Z1936 101),Z2688⟩,⟨⟨(R u71 Z364 71),Z3901,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u71 Z1175 71),(R Z2191 u59 59),(R u120 Z2907 120)⟩,⟨⟨(R Z571 u28 28),Z3990,(R Z571 u28 28),(R Z571 u28 28)⟩,(R Z1497 u94 94),Z2340,(R u63 (R Z3237 u59 59) 63)⟩,⟨⟨Z768,Z4106,Z768,Z768⟩,Z1751,(R u57 Z2490 57),Z3515⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3782,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1028,Z2022,(R u101 Z2738 101)⟩,⟨⟨(R u65 Z424 65),Z3926,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u120 Z1221 120),Z2224,(R u121 Z2939 121)⟩,⟨⟨Z629,Z4011,Z629,Z629⟩,(R u63 Z1557 63),Z2369,Z3327⟩,⟨⟨Z798,Z4128,Z798,Z798⟩,Z1799,Z2553,Z3596⟩⟩,⟨⟨⟨Z258,Z3824,Z258,Z258⟩,(R u30 Z1087 30),(R u57 Z2076 57),(R u120 Z2783 120)⟩,⟨⟨Z473,Z3950,Z473,Z473⟩,(R u121 Z1280 121),Z2258,(R u92 Z3098 92)⟩,⟨⟨Z689,Z4063,Z689,Z689⟩,Z1606,(R u63 Z2388 63),Z3388⟩,⟨⟨(R u65 Z851 65),Z4151,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1846,(R Z2616 u59 59),Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3696,(R u65 Z31 65),(R u65 Z31 65)⟩,Z909,(R u101 (R Z1904 u69 69) 101),(R (R Z2673 u56 56) u60 60)⟩,⟨⟨(R u71 Z331 71),Z3881,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u7 Z1145 7),Z2145,(R u120 Z2836 120)⟩,⟨⟨Z520,Z3974,Z520,Z520⟩,(R u92 (R Z1445 u91 91) 92),(R u101 Z2310 101),Z3192⟩,⟨⟨(R u71 Z739 71),Z4090,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1712,(R Z2461 u64 64),Z3467⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3756,(R u65 Z68 65),(R u65 Z68 65)⟩,Z977,(R u101 Z1940 101),(R u120 Z2692 120)⟩,⟨⟨(R u71 Z369 71),Z3909,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1184,Z2198,(R u120 Z2911 120)⟩,⟨⟨(R u92 Z582 92),Z3994,(R u92 Z582 92),(R u92 Z582 92)⟩,(R u30 Z1504 30),Z2345,(R u120 Z3304 120)⟩,⟨⟨Z772,(R Z4111 u60 60),Z772,Z772⟩,Z1755,(R u121 Z2516 121),Z3536⟩⟩,⟨⟨⟨Z157,Z3787,Z157,Z157⟩,(R Z1047 u5 5),(R Z2035 u56 56),Z2748⟩,⟨⟨Z441,(R Z3934 u60 60),Z441,Z441⟩,(R u120 Z1226 120),Z2232,(R u121 Z2943 121)⟩,⟨⟨Z637,Z4050,Z637,Z637⟩,(R u63 Z1562 63),Z2373,Z3334⟩,⟨⟨Z806,Z4134,Z806,Z806⟩,Z1818,(R Z2565 u58 58),Z3604⟩⟩,⟨⟨⟨Z285,Z3835,Z285,Z285⟩,(R u30 Z1096 30),(R u121 Z2096 121),(R u120 Z2790 120)⟩,⟨⟨Z479,Z3954,Z479,Z479⟩,(R (R (R u90 Z1339 90) u94 94) u122 122),Z2263,(R u57 Z3110 57)⟩,⟨⟨(R Z699 u94 94),Z4068,(R Z699 u94 94),(R Z699 u94 94)⟩,(R u92 Z1637 92),(R u63 Z2401 63),Z3395⟩,⟨⟨Z865,(R Z4159 u60 60),Z865,Z865⟩,Z1867,Z2626,Z3653⟩⟩⟩,⟨⟨⟨⟨Z35,Z3708,Z35,Z35⟩,(R u27 Z919 27),(R u37 Z1908 37),(R u120 Z2678 120)⟩,⟨⟨(R u7 Z339 7),Z3885,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u71 Z1161 71),Z2158,(R u120 Z2887 120)⟩,⟨⟨(R Z540 u91 91),Z3980,(R Z540 u91 91),(R Z540 u91 91)⟩,Z1473,(R u101 Z2320 101),(R (R Z3207 u94 94) u122 122)⟩,⟨⟨(R u71 Z746 71),Z4094,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1727,Z2476,Z3483⟩⟩,⟨⟨⟨Z87,Z3761,Z87,Z87⟩,(R Z991 u28 28),(R u37 (R u7 Z1971 7) 37),(R u37 Z2706 37)⟩,⟨⟨(R u1 Z389 1),Z3915,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1196,Z2211,(R u57 Z2926 57)⟩,⟨⟨(R u92 Z592 92),Z4002,(R u92 Z592 92),(R u92 Z592 92)⟩,(R u30 Z1514 30),Z2358,(R u120 Z3310 120)⟩,⟨⟨Z777,Z4116,Z777,Z777⟩,Z1760,(R u121 Z2529 121),Z3574⟩⟩,⟨⟨⟨Z161,Z3794,Z161,Z161⟩,Z1056,(R u120 Z2054 120),Z2762⟩,⟨⟨Z453,Z3940,Z453,Z453⟩,(R u57 (R u27 Z1250 27) 57),Z2241,(R u121 Z3028 121)⟩,⟨⟨Z652,Z4054,Z652,Z652⟩,(R u63 (R u27 Z1566 27) 63),Z2377,Z3339⟩,⟨⟨(R u1 Z821 1),Z4140,(R u1 Z821 1),(R u1 Z821 1)⟩,Z1831,(R Z2588 u122 122),Z3616⟩⟩,⟨⟨⟨Z291,Z3854,Z291,Z291⟩,Z1112,(R u121 Z2109 121),(R u120 Z2794 120)⟩,⟨⟨(R u90 Z483 90),Z3960,(R u90 Z483 90),(R u90 Z483 90)⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),Z2268,(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R Z704 u94 94),Z4072,(R Z704 u94 94),(R Z704 u94 94)⟩,(R u92 Z1649 92),(R Z2432 u127 127),Z3430⟩,⟨Z880,(R u37 Z1874 37),Z2641,Z3660⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3668,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u90 Z901 90),(R u101 Z1890 101),Z2646⟩,⟨⟨(R u7 Z303 7),Z3874,(R u7 Z303 7),(R u7 Z303 7)⟩,(R Z1126 u94 94),Z2126,Z2804⟩,⟨⟨Z493,Z3967,Z493,Z493⟩,(R u92 (R u90 Z1431 90) 92),Z2273,(R u121 Z3149 121)⟩,⟨⟨(R u7 Z716 7),Z4079,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u37 (R u1 Z1672 1) 37),Z2444,Z3437⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3716,(R u1 Z45 1),(R u1 Z45 1)⟩,Z940,(R u101 Z1932 101),(R u120 Z2685 120)⟩,⟨⟨(R u7 Z344 7),Z3898,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u71 Z1171 71),(R Z2168 u122 122),(R u120 Z2897 120)⟩,⟨⟨Z555,Z3987,Z555,Z555⟩,(R Z1494 u94 94),Z2332,(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨⟨Z759,Z4103,Z759,Z759⟩,Z1735,Z2486,Z3510⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3776,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u92 Z1007 92),(R u101 (R u71 Z1999 71) 101),(R u101 Z2732 101)⟩,⟨⟨(R u65 Z415 65),Z3923,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u120 Z1212 120),Z2221,(R u121 Z2936 121)⟩,⟨⟨(R Z625 u5 5),Z4008,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u30 (R Z1525 u26 26) 30),Z2366,Z3322⟩,⟨⟨Z794,Z4123,Z794,Z794⟩,Z1787,Z2544,Z3589⟩⟩,⟨⟨⟨Z188,Z3820,Z188,Z188⟩,(R Z1075 u69 69),(R u57 Z2067 57),(R Z2777 u56 56)⟩,⟨⟨(R u90 Z469 90),Z3947,(R u90 Z469 90),(R u90 Z469 90)⟩,(R u121 (R u90 Z1270 90) 121),Z2254,(R u92 Z3088 92)⟩,⟨⟨Z682,Z4059,Z682,Z682⟩,Z1582,Z2382,Z3384⟩,⟨⟨(R u65 Z843 65),Z4147,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1843,Z2594,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3689,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u90 Z905 90),(R u101 Z1896 101),Z2657⟩,⟨⟨(R u71 Z321 71),Z3878,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1132 7),(R Z2141 u58 58),(R u63 Z2824 63)⟩,⟨⟨(R u27 Z509 27),Z3971,(R u27 Z509 27),(R u27 Z509 27)⟩,(R u92 (R u90 Z1435 90) 92),Z2299,(R u30 Z3178 30)⟩,⟨⟨Z728,Z4087,Z728,Z728⟩,(R u101 (R u65 Z1698 65) 101),(R Z2458 u64 64),Z3449⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3722,(R u65 Z65 65),(R u65 Z65 65)⟩,Z971,(R u101 Z1937 101),Z2689⟩,⟨⟨(R u71 Z365 71),Z3902,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1177,(R Z2193 u59 59),(R u120 Z2908 120)⟩,⟨⟨(R Z572 u28 28),Z3991,(R Z572 u28 28),(R Z572 u28 28)⟩,(R Z1498 u94 94),Z2341,(R u120 Z3301 120)⟩,⟨⟨Z769,Z4107,Z769,Z769⟩,Z1752,(R u57 Z2493 57),Z3519⟩⟩,⟨⟨⟨Z141,Z3783,Z141,Z141⟩,Z1030,Z2026,(R u101 Z2740 101)⟩,⟨⟨(R u65 Z431 65),Z3928,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1222,Z2227,(R u121 Z2940 121)⟩,⟨⟨Z631,Z4012,Z631,Z631⟩,(R u27 Z1558 27),Z2370,Z3328⟩,⟨⟨Z800,Z4129,Z800,Z800⟩,Z1813,Z2560,Z3599⟩⟩,⟨⟨⟨Z261,Z3825,Z261,Z261⟩,(R u30 Z1090 30),(R u57 Z2080 57),Z2784⟩,⟨⟨(R u90 Z476 90),Z3951,(R u90 Z476 90),(R u90 Z476 90)⟩,(R u92 (R u90 Z1316 90) 92),Z2260,(R Z3099 u122 122)⟩,⟨⟨Z691,Z4065,Z691,Z691⟩,(R u30 Z1609 30),Z2389,Z3390⟩,⟨⟨(R u65 Z856 65),Z4153,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1849,(R Z2618 u59 59),Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3701,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u90 Z910 90),Z1905,(R u120 Z2674 120)⟩,⟨⟨(R u71 Z332 71),Z3882,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u7 Z1148 7),Z2152,(R u120 Z2839 120)⟩,⟨⟨Z523,Z3975,Z523,Z523⟩,Z1447,(R u101 Z2311 101),Z3198⟩,⟨⟨(R u71 Z740 71),Z4091,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1723,Z2464,Z3469⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3758,(R u65 Z69 65),(R u65 Z69 65)⟩,Z980,(R u101 Z1941 101),Z2697⟩,⟨⟨(R u71 Z370 71),Z3910,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1187,Z2201,(R u57 Z2923 57)⟩,⟨⟨Z587,(R Z3996 u60 60),Z587,Z587⟩,(R u30 Z1508 30),Z2346,(R u120 Z3305 120)⟩,⟨⟨Z774,Z4112,Z774,Z774⟩,Z1756,(R u121 Z2519 121),Z3540⟩⟩,⟨⟨⟨Z158,Z3789,Z158,Z158⟩,Z1050,(R u120 Z2049 120),Z2753⟩,⟨⟨Z444,Z3935,Z444,Z444⟩,(R u120 Z1228 120),Z2234,(R u121 Z2944 121)⟩,⟨⟨Z644,Z4051,Z644,Z644⟩,(R u63 Z1563 63),Z2374,Z3335⟩,⟨⟨Z809,Z4135,Z809,Z809⟩,Z1819,(R Z2566 u58 58),Z3613⟩⟩,⟨⟨⟨Z287,Z3837,Z287,Z287⟩,Z1103,(R u121 Z2100 121),(R u120 Z2791 120)⟩,⟨⟨(R u90 Z480 90),Z3955,(R u90 Z480 90),(R u90 Z480 90)⟩,(R u27 Z1353 27),Z2264,(R u57 Z3111 57)⟩,⟨⟨(R Z701 u94 94),Z4069,(R Z701 u94 94),(R Z701 u94 94)⟩,(R u92 Z1638 92),Z2409,Z3417⟩,⟨⟨Z868,Z4160,Z868,Z868⟩,Z1868,Z2629,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3710,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u27 Z922 27),(R u37 Z1909 37),(R u120 Z2679 120)⟩,⟨⟨(R u7 Z340 7),Z3886,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1163 71),Z2161,(R u120 Z2888 120)⟩,⟨⟨(R Z544 u91 91),Z3983,(R Z544 u91 91),(R Z544 u91 91)⟩,Z1487,(R u101 Z2322 101),(R (R Z3209 u94 94) u122 122)⟩,⟨⟨(R u71 Z748 71),(R Z4097 u60 60),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1728,Z2479,Z3485⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3762,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z992 u28 28),(R u37 (R u7 Z1973 7) 37),(R u37 Z2710 37)⟩,⟨⟨(R u1 Z392 1),Z3916,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1199,Z2217,(R u57 Z2927 57)⟩,⟨⟨Z594,Z4003,Z594,Z594⟩,(R u30 Z1515 30),Z2359,(R Z3313 u127 127)⟩,⟨⟨Z778,Z4117,Z778,Z778⟩,Z1761,(R u121 Z2532 121),Z3575⟩⟩,⟨⟨⟨Z164,Z3795,Z164,Z164⟩,Z1058,(R u120 Z2056 120),Z2770⟩,⟨⟨Z455,Z3941,Z455,Z455⟩,(R u57 (R u27 Z1251 27) 57),Z2250,(R u121 Z3039 121)⟩,⟨⟨(R u30 Z664 30),Z4055,(R u30 Z664 30),(R u30 Z664 30)⟩,(R u63 Z1569 63),Z2378,Z3353⟩,⟨⟨(R u1 Z827 1),Z4141,(R u1 Z827 1),(R u1 Z827 1)⟩,Z1837,(R Z2589 u122 122),Z3617⟩⟩,⟨⟨⟨Z293,Z3861,Z293,Z293⟩,Z1121,Z2112,(R u120 Z2795 120)⟩,⟨⟨Z484,Z3961,Z484,Z484⟩,(R (R (R u27 Z1364 27) u28 28) u59 59),Z2269,(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z705,Z4073,Z705,Z705⟩,(R u92 Z1651 92),(R Z2434 u127 127),Z3432⟩,⟨Z883,(R u37 Z1876 37),Z2642,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3670,(R u65 Z19 65),(R u65 Z19 65)⟩,Z902,(R u101 Z1891 101),Z2647⟩,⟨⟨(R u7 Z305 7),Z3875,(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1127 u94 94),Z2135,Z2806⟩,⟨⟨(R u27 Z496 27),Z3968,(R u27 Z496 27),(R u27 Z496 27)⟩,(R u92 (R u90 Z1432 90) 92),Z2274,(R u121 Z3150 121)⟩,⟨⟨(R u7 Z720 7),Z4080,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u37 (R u1 Z1677 1) 37),Z2450,Z3439⟩⟩,⟨⟨⟨Z61,Z3718,Z61,Z61⟩,Z956,(R u101 Z1933 101),(R u120 Z2686 120)⟩,⟨⟨Z360,Z3899,Z360,Z360⟩,(R u71 Z1172 71),(R Z2169 u122 122),(R u120 Z2899 120)⟩,⟨⟨(R Z569 u28 28),Z3988,(R Z569 u28 28),(R Z569 u28 28)⟩,(R Z1495 u94 94),Z2333,(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨⟨Z764,Z4104,Z764,Z764⟩,Z1749,Z2487,Z3512⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3778,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1019,(R u101 (R u71 Z2000 71) 101),(R u101 Z2734 101)⟩,⟨⟨(R u65 Z418 65),Z3924,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u120 Z1217 120),Z2222,(R u121 Z2937 121)⟩,⟨⟨Z626,Z4009,Z626,Z626⟩,Z1553,Z2367,Z3323⟩,⟨⟨Z795,(R Z4126 u60 60),Z795,Z795⟩,Z1788,Z2547,Z3591⟩⟩,⟨⟨⟨Z191,Z3821,Z191,Z191⟩,Z1076,(R u57 Z2070 57),(R u120 Z2780 120)⟩,⟨⟨Z470,Z3948,Z470,Z470⟩,(R u121 (R u90 Z1271 90) 121),Z2255,(R u92 Z3096 92)⟩,⟨⟨Z685,Z4060,Z685,Z685⟩,(R (R Z1604 u91 91) u127 127),Z2383,Z3385⟩,⟨⟨(R u65 Z847 65),Z4148,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1844,Z2601,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3690,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u90 Z907 90),(R u101 Z1898 101),Z2663⟩,⟨⟨(R u71 Z322 71),Z3879,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u7 Z1135 7),(R Z2143 u58 58),(R Z2829 u56 56)⟩,⟨⟨(R u27 Z512 27),Z3972,(R u27 Z512 27),(R u27 Z512 27)⟩,(R u92 (R u90 Z1436 90) 92),(R u101 Z2304 101),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u71 Z733 71),Z4088,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u101 (R u65 Z1703 65) 101),(R Z2459 u64 64),Z3454⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3724,(R u65 Z66 65),(R u65 Z66 65)⟩,Z973,(R u101 Z1938 101),(R u120 Z2690 120)⟩,⟨⟨(R u71 Z366 71),Z3907,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1182,(R Z2194 u59 59),(R u120 Z2909 120)⟩,⟨⟨(R u92 Z578 92),Z3992,(R u92 Z578 92),(R u92 Z578 92)⟩,(R u30 Z1502 30),Z2342,Z3302⟩,⟨⟨Z770,Z4108,Z770,Z770⟩,Z1753,(R u57 Z2497 57),Z3524⟩⟩,⟨⟨⟨Z155,Z3784,Z155,Z155⟩,Z1034,Z2029,(R u101 Z2742 101)⟩,⟨⟨Z436,Z3930,Z436,Z436⟩,(R u120 Z1223 120),Z2228,(R u121 Z2941 121)⟩,⟨⟨Z632,(R Z4014 u60 60),Z632,Z632⟩,(R u27 Z1559 27),Z2371,Z3330⟩,⟨⟨Z804,Z4132,Z804,Z804⟩,Z1814,(R Z2562 u58 58),Z3601⟩⟩,⟨⟨⟨Z264,Z3830,Z264,Z264⟩,(R u30 Z1091 30),Z2086,Z2786⟩,⟨⟨Z477,Z3952,Z477,Z477⟩,(R u92 (R u90 Z1317 90) 92),Z2261,Z3105⟩,⟨⟨Z693,Z4066,Z693,Z693⟩,(R u30 Z1620 30),(R u63 Z2392 63),Z3392⟩,⟨⟨Z859,(R Z4155 u60 60),Z859,Z859⟩,Z1864,(R Z2620 u59 59),Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3703,(R u65 Z33 65),(R u65 Z33 65)⟩,Z913,(R u37 Z1906 37),Z2675⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3883,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u7 Z1149 7),Z2154,(R Z2858 u127 127)⟩,⟨⟨Z526,(R Z3977 u60 60),Z526,Z526⟩,(R u30 Z1449 30),(R u101 Z2313 101),(R Z3205 u122 122)⟩,⟨⟨(R u71 Z742 71),Z4092,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1724,Z2472,Z3479⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3759,(R u65 Z70 65),(R u65 Z70 65)⟩,Z982,Z1957,Z2700⟩,⟨⟨Z386,Z3913,Z386,Z386⟩,Z1193,Z2202,(R u57 Z2924 57)⟩,⟨⟨(R u92 Z588 92),Z3997,(R u92 Z588 92),(R u92 Z588 92)⟩,(R u30 Z1509 30),Z2348,(R u120 Z3307 120)⟩,⟨⟨Z775,Z4114,Z775,Z775⟩,Z1758,(R u121 Z2523 121),Z3550⟩⟩,⟨⟨⟨Z159,Z3791,Z159,Z159⟩,Z1051,(R u120 Z2051 120),Z2758⟩,⟨⟨Z447,Z3936,Z447,Z447⟩,Z1235,Z2236,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R Z647 u69 69),Z4052,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u27 Z1564 27),Z2375,Z3337⟩,⟨⟨Z811,(R Z4137 u60 60),Z811,Z811⟩,Z1825,(R Z2567 u58 58),Z3614⟩⟩,⟨⟨⟨Z288,Z3840,Z288,Z288⟩,Z1108,(R u121 Z2102 121),(R u120 Z2792 120)⟩,⟨⟨Z481,(R Z3957 u60 60),Z481,Z481⟩,(R u27 Z1355 27),Z2265,(R u57 Z3112 57)⟩,⟨⟨(R Z702 u94 94),Z4070,(R Z702 u94 94),(R Z702 u94 94)⟩,(R u92 Z1639 92),Z2412,Z3424⟩,⟨⟨Z876,(R Z4165 u60 60),Z876,Z876⟩,Z1869,Z2632,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3712,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u27 Z926 27),(R u37 Z1910 37),(R u120 Z2680 120)⟩,⟨⟨(R u7 Z341 7),Z3895,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1165 71),(R Z2164 u122 122),(R u120 Z2889 120)⟩,⟨⟨Z546,Z3984,Z546,Z546⟩,Z1489,Z2325,(R (R Z3210 u94 94) u122 122)⟩,⟨⟨(R u71 Z749 71),(R Z4098 u60 60),(R u71 Z749 71),(R u71 Z749 71)⟩,Z1729,Z2482,Z3500⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3763,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z994 u28 28),(R u37 (R u7 Z1974 7) 37),(R u37 Z2712 37)⟩,⟨⟨(R u1 Z396 1),Z3920,(R u1 Z396 1),(R u1 Z396 1)⟩,(R Z1205 u56 56),Z2218,(R u57 Z2928 57)⟩,⟨⟨Z599,Z4004,Z599,Z599⟩,(R u30 Z1516 30),Z2361,Z3318⟩,⟨⟨Z782,Z4118,Z782,Z782⟩,Z1763,Z2537,Z3577⟩⟩,⟨⟨⟨Z180,Z3813,Z180,Z180⟩,Z1064,(R u120 Z2057 120),Z2771⟩,⟨⟨Z458,Z3944,Z458,Z458⟩,(R u57 Z1253 57),Z2251,(R (R Z3050 u91 91) u127 127)⟩,⟨⟨(R u30 Z671 30),Z4056,(R u30 Z671 30),(R u30 Z671 30)⟩,(R u63 (R u27 Z1571 27) 63),Z2379,Z3359⟩,⟨⟨(R u1 Z830 1),Z4142,(R u1 Z830 1),(R u1 Z830 1)⟩,Z1839,(R Z2591 u122 122),Z3618⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3866,(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z1123 u94 94),Z2117,Z2796⟩,⟨⟨(R u90 Z485 90),Z3964,(R u90 Z485 90),(R u90 Z485 90)⟩,(R (R (R u27 Z1365 27) u28 28) u59 59),Z2270,(R u121 Z3136 121)⟩,⟨⟨(R u7 Z710 7),Z4074,(R u7 Z710 7),(R u7 Z710 7)⟩,(R Z1656 u94 94),Z2435,Z3433⟩,⟨(R u90 Z892 90),(R u37 Z1883 37),Z2643,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3672,(R u65 Z21 65),(R u65 Z21 65)⟩,Z903,(R u101 Z1892 101),Z2650⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3876,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1128 u94 94),(R Z2138 u58 58),(R u63 Z2817 63)⟩,⟨⟨(R u27 Z499 27),Z3969,(R u27 Z499 27),(R u27 Z499 27)⟩,(R u92 (R u90 Z1433 90) 92),Z2275,(R Z3155 u127 127)⟩,⟨⟨(R u7 Z722 7),Z4085,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u37 (R u1 Z1678 1) 37),(R Z2456 u64 64),Z3445⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3719,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z964 u91 91),(R u101 Z1934 101),Z2687⟩,⟨⟨(R u71 Z362 71),Z3900,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u71 Z1174 71),Z2170,(R u120 Z2906 120)⟩,⟨⟨(R Z570 u28 28),Z3989,(R Z570 u28 28),(R Z570 u28 28)⟩,(R Z1496 u94 94),Z2335,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨Z765,Z4105,Z765,Z765⟩,Z1750,Z2488,Z3514⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3780,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1023,Z2011,(R u101 Z2736 101)⟩,⟨⟨(R u65 Z422 65),Z3925,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1220,Z2223,(R u121 Z2938 121)⟩,⟨⟨Z628,Z4010,Z628,Z628⟩,(R u27 Z1554 27),Z2368,Z3324⟩,⟨⟨Z797,(R Z4127 u60 60),Z797,Z797⟩,Z1791,Z2551,Z3594⟩⟩,⟨⟨⟨Z247,Z3823,Z247,Z247⟩,(R u30 Z1085 30),(R u57 Z2074 57),(R u120 Z2781 120)⟩,⟨⟨(R u90 Z472 90),Z3949,(R u90 Z472 90),(R u90 Z472 90)⟩,(R u121 Z1279 121),Z2257,(R u92 Z3097 92)⟩,⟨⟨Z687,(R Z4062 u60 60),Z687,Z687⟩,(R (R Z1605 u91 91) u127 127),(R u63 Z2385 63),Z3386⟩,⟨⟨(R u65 Z849 65),(R Z4150 u60 60),(R u65 Z849 65),(R u65 Z849 65)⟩,Z1845,(R Z2615 u59 59),Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3691,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u90 Z908 90),(R u101 Z1901 101),(R (R Z2668 u56 56) u60 60)⟩,⟨⟨(R u71 Z330 71),Z3880,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u7 Z1139 7),Z2144,(R u120 Z2833 120)⟩,⟨⟨Z515,Z3973,Z515,Z515⟩,(R u92 Z1437 92),(R u101 Z2307 101),Z3187⟩,⟨⟨(R u71 Z736 71),Z4089,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u101 (R u65 Z1704 65) 101),(R Z2460 u64 64),Z3458⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3733,(R u65 Z67 65),(R u65 Z67 65)⟩,Z976,(R u101 Z1939 101),(R u120 Z2691 120)⟩,⟨⟨(R u71 Z367 71),Z3908,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1183,(R Z2195 u59 59),(R u120 Z2910 120)⟩,⟨⟨(R u92 Z580 92),Z3993,(R u92 Z580 92),(R u92 Z580 92)⟩,(R u30 Z1503 30),Z2343,Z3303⟩,⟨⟨Z771,Z4109,Z771,Z771⟩,Z1754,(R u57 Z2503 57),Z3525⟩⟩,⟨⟨⟨Z156,Z3786,Z156,Z156⟩,(R Z1046 u5 5),(R Z2034 u56 56),(R u101 Z2746 101)⟩,⟨⟨Z440,(R Z3933 u60 60),Z440,Z440⟩,(R u120 Z1224 120),Z2230,(R u121 Z2942 121)⟩,⟨⟨Z635,Z4015,Z635,Z635⟩,(R u63 (R u27 Z1560 27) 63),Z2372,Z3333⟩,⟨⟨Z805,Z4133,Z805,Z805⟩,Z1817,(R Z2563 u58 58),Z3602⟩⟩,⟨⟨⟨(R Z271 u5 5),Z3833,(R Z271 u5 5),(R Z271 u5 5)⟩,(R u30 Z1094 30),(R u121 Z2093 121),Z2788⟩,⟨⟨(R u90 Z478 90),Z3953,(R u90 Z478 90),(R u90 Z478 90)⟩,(R u92 (R u90 Z1328 90) 92),Z2262,(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z696,Z4067,Z696,Z696⟩,(R (R Z1631 u28 28) u64 64),(R u63 Z2394 63),Z3394⟩,⟨⟨Z864,Z4156,Z864,Z864⟩,Z1865,Z2623,Z3652⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3707,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z917,(R u37 Z1907 37),Z2676⟩,⟨⟨Z334,Z3884,Z334,Z334⟩,Z1151,Z2156,(R u120 Z2886 120)⟩,⟨⟨Z532,Z3978,Z532,Z532⟩,(R u30 Z1450 30),(R u101 Z2317 101),(R (R Z3206 u94 94) u122 122)⟩,⟨⟨(R u71 Z745 71),Z4093,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1726,Z2474,Z3481⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3760,(R u65 Z71 65),(R u65 Z71 65)⟩,Z989,(R u37 (R u7 Z1962 7) 37),(R u37 Z2703 37)⟩,⟨⟨Z387,Z3914,Z387,Z387⟩,Z1194,Z2205,(R u57 Z2925 57)⟩,⟨⟨(R u92 Z591 92),Z4001,(R u92 Z591 92),(R u92 Z591 92)⟩,(R u30 Z1510 30),Z2356,(R u120 Z3308 120)⟩,⟨⟨Z776,Z4115,Z776,Z776⟩,Z1759,(R u121 Z2525 121),Z3572⟩⟩,⟨⟨⟨Z160,Z3792,Z160,Z160⟩,Z1054,(R u120 Z2053 120),Z2760⟩,⟨⟨Z451,Z3939,Z451,Z451⟩,(R u57 (R u27 Z1248 27) 57),Z2238,(R u121 Z3027 121)⟩,⟨⟨(R Z651 u69 69),Z4053,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u27 Z1565 27),Z2376,Z3338⟩,⟨⟨(R u1 Z817 1),Z4138,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1830,Z2580,Z3615⟩⟩,⟨⟨⟨Z290,Z3841,Z290,Z290⟩,Z1109,(R u121 Z2106 121),(R u120 Z2793 120)⟩,⟨⟨(R u90 Z482 90),Z3958,(R u90 Z482 90),(R u90 Z482 90)⟩,(R u27 Z1358 27),Z2266,(R u63 (R u57 Z3116 57) 63)⟩,⟨⟨(R Z703 u94 94),Z4071,(R Z703 u94 94),(R Z703 u94 94)⟩,Z1642,Z2415,Z3427⟩,⟨Z877,Z1870,Z2638,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3713,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u27 Z932 27),(R u37 Z1911 37),Z2681⟩,⟨⟨(R u7 Z342 7),Z3896,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u71 Z1167 71),(R Z2166 u122 122),(R u120 Z2893 120)⟩,⟨⟨Z547,Z3985,Z547,Z547⟩,Z1490,Z2329,(R u63 Z3225 63)⟩,⟨⟨(R u71 Z751 71),Z4099,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1732,Z2484,Z3508⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3764,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z995 u28 28),(R u101 (R u71 Z1988 71) 101),(R u37 Z2716 37)⟩,⟨⟨(R u1 Z398 1),Z3921,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1206 u56 56),Z2219,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R Z620 u5 5),Z4005,(R Z620 u5 5),(R Z620 u5 5)⟩,(R u30 Z1520 30),Z2362,Z3319⟩,⟨⟨Z785,Z4119,Z785,Z785⟩,Z1765,Z2541,Z3578⟩⟩,⟨⟨⟨Z182,Z3816,Z182,Z182⟩,Z1067,Z2059,Z2773⟩,⟨⟨(R Z461 u26 26),Z3945,(R Z461 u26 26),(R Z461 u26 26)⟩,(R u57 Z1254 57),Z2252,(R u92 Z3085 92)⟩,⟨⟨Z674,Z4057,Z674,Z674⟩,(R u63 (R u27 Z1572 27) 63),Z2380,Z3372⟩,⟨⟨Z833,(R Z4144 u60 60),Z833,Z833⟩,Z1840,(R Z2592 u122 122),Z3619⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3868,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1124 u94 94),Z2122,Z2797⟩,⟨⟨(R u90 Z486 90),Z3965,(R u90 Z486 90),(R u90 Z486 90)⟩,(R (R (R u27 Z1366 27) u28 28) u59 59),Z2271,(R u121 Z3137 121)⟩,⟨⟨(R u7 Z713 7),(R Z4076 u60 60),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1659,Z2437,Z3434⟩,⟨(R u90 Z895 90),(R u37 (R Z1888 u5 5) 37),Z2644,Z3665⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
