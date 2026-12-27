import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s2480989 : Store4 := (node (node (node (node (node (lf 141839281831942) (lf 2703438) (lf 141839281831942) (lf 141839281831942)) (node (lf 47832447000599) (lf 15638241481) (lf 47832447000599) (lf 47832447000599)) (node (lf 25841275035683) (lf 11274616839) (lf 25841275035683) (lf 25841275035683)) (node (lf 101716973740197) (lf 105565330604086) (lf 101716973740197) (lf 101716973740197))) (node (node (lf 581639) (lf 909391) (lf 581639) (lf 581639)) (node (lf 990895282651873420) (lf 2007219) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8560118009301034107016) (lf 2080903) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 106115288703129) (lf 126456722931776) (lf 106115288703129) (lf 106115288703129))) (node (node (lf 918828891648401540) (lf 770128) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 106113677910169) (lf 3162383) (lf 106113677910169) (lf 106113677910169)) (node (lf 16040452263) (lf 12483526684) (lf 16040452263) (lf 16040452263)) (lf 106115557073053)) (node (node (lf 7674638256168252833928) (lf 60480119693350) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 55528894308389) (lf 3293515) (lf 55528894308389) (lf 55528894308389)) (node (lf 97318390276241) (lf 17047027752) (lf 97318390276241) (lf 97318390276241)) (lf 17114259615))) (node (node (node (lf 1204359) (lf 1925325) (lf 1204359) (lf 1204359)) (node (lf 2214797321) (lf 827437) (lf 2214797321) (lf 2214797321)) (node (lf 6715398561535624495238) (lf 12080701492) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1098981675520925874) (lf 1597626) (lf 1098981675520925874) (lf 1098981675520925874))) (node (node (lf 22541666230281) (lf 5436416017) (lf 22541666230281) (lf 22541666230281)) (node (lf 10671579287) (lf 17114783975) (lf 10671579287) (lf 10671579287)) (node (lf 1053944579064422562) (lf 98966247473176) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 833265998702641304) (lf 13893173320) (lf 833265998702641304) (lf 833265998702641304))) (node (node (lf 1433745) (lf 15504023779) (lf 1433745) (lf 1433745)) (node (lf 106113677861009) (lf 3227925) (lf 106113677861009) (lf 106113677861009)) (node (lf 35737416622125) (lf 125354795368476) (lf 35737416622125) (lf 35737416622125)) (lf 12953542831)) (node (node (lf 14161240211) (lf 1908841) (lf 14161240211) (lf 14161240211)) (node (lf 99517413499043) (lf 3277151) (lf 99517413499043) (lf 99517413499043)) (node (lf 11879686289) (lf 105564659515436) (lf 11879686289) (lf 11879686289)) (lf 532512))) (node (node (node (lf 1597603) (lf 1925339) (lf 1597603) (lf 1597603)) (node (lf 102814874558611) (lf 17114718439) (lf 102814874558611) (lf 102814874558611)) (node (lf 468400752277372964) (lf 1523847) (lf 468400752277372964) (lf 468400752277372964)) (node (lf 1499191) (lf 15302344804) (lf 1499191) (lf 1499191))) (node (node (lf 110511187370117) (lf 119311441666201) (lf 110511187370117) (lf 110511187370117)) (node (lf 4362346527) (lf 3187075) (lf 4362346527) (lf 4362346527)) (node (lf 846773498580123788) (lf 13892780056) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 106115557187765) (lf 15435874383) (lf 106115557187765) (lf 106115557187765))) (node (node (lf 1187857) (lf 1876069) (lf 1187857) (lf 1187857)) (node (lf 11476967587) (lf 3309873) (lf 11476967587) (lf 11476967587)) (node (lf 35737416605713) (lf 12483625000) (lf 35737416605713) (lf 35737416605713)) (lf 17114341551)) (node (node (lf 434195) (lf 57731273269289) (lf 434195) (lf 434195)) (node (lf 125905692598437) (lf 3309935) (lf 125905692598437) (lf 125905692598437)) (node (lf 12282405043) (lf 17047060524) (lf 12282405043) (lf 12282405043)) (lf 9445602263833815416992))) (node (node (node (lf 1105927) (lf 1695823) (lf 1105927) (lf 1105927)) (node (lf 1286173) (lf 140753461969072) (lf 1286173) (lf 1286173)) (node (lf 6789194545579406164104) (lf 1105999) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 3691298838) (lf 109964048269376) (lf 3691298838) (lf 3691298838))) (node (node (lf 95117487743109) (lf 14832730268) (lf 95117487743109) (lf 95117487743109)) (node (lf 4362346521) (lf 3285391) (lf 4362346521) (lf 4362346521)) (node (lf 7449485359) (lf 92369446043676) (lf 7449485359) (lf 7449485359)) (node (lf 103916399665309) (lf 17047404630) (lf 103916399665309) (lf 103916399665309))) (node (node (lf 10805715085) (lf 127558718603428) (lf 10805715085) (lf 10805715085)) (node (lf 55528088969251) (lf 3162443) (lf 55528088969251) (lf 55528088969251)) (node (lf 11879702701) (lf 11274936360) (lf 11879702701) (lf 11879702701)) (lf 17114292407)) (node (node (lf 434205) (lf 128108608659657) (lf 434205) (lf 434205)) (node (lf 99517413499013) (lf 10200743943) (lf 99517413499013) (lf 99517413499013)) (node (lf 12550824099) (lf 125356405981236) (lf 12550824099) (lf 12550824099)) (lf 12027664488512367419398)))) (node (node (node (node (lf 1106053) (lf 1695949) (lf 1106053) (lf 1106053)) (node (lf 118207768879251) (lf 15638241449) (lf 118207768879251) (lf 118207768879251)) (node (lf 30239321546787) (lf 11275395112) (lf 30239321546787) (lf 30239321546787)) (node (lf 134702591025317) (lf 13893025846) (lf 134702591025317) (lf 134702591025317))) (node (node (lf 1122439) (lf 1712335) (lf 1122439) (lf 1122439)) (node (lf 990895282853224588) (lf 1859763) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 102815948431523) (lf 85772107743256) (lf 102815948431523) (lf 102815948431523)) (node (lf 101716973658265) (lf 17047224384) (lf 101716973658265) (lf 101716973658265))) (node (node (lf 253969) (lf 770080) (lf 253969) (lf 253969)) (node (lf 88521223381137) (lf 3211535) (lf 88521223381137) (lf 88521223381137)) (node (lf 1958063) (lf 105563585773596) (lf 1958063) (lf 1958063)) (lf 103915996946589)) (node (node (lf 1204243) (lf 57181517430822) (lf 1204243) (lf 1204243)) (node (lf 55528894341157) (lf 3342667) (lf 55528894341157) (lf 55528894341157)) (node (lf 11879686313) (lf 98967589650476) (lf 11879686313) (lf 11879686313)) (lf 1144019870683611294))) (node (node (node (lf 1335431) (lf 1794255) (lf 1335431) (lf 1335431)) (node (lf 17593863946248) (lf 24428445740) (lf 17593863946248) (lf 17593863946248)) (node (lf 8486322024707295297670) (lf 12214255623) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1098979476296319140) (lf 13423296584) (lf 1098979476296319140) (lf 1098979476296319140))) (node (node (lf 40134926082057) (lf 1513254010252492816) (lf 40134926082057) (lf 40134926082057)) (node (lf 1302683) (lf 16577781975) (lf 1302683) (lf 1302683)) (node (lf 1417261) (lf 12483493912) (lf 1417261) (lf 1417261)) (node (lf 864792845495894168) (lf 126457259802696) (lf 864792845495894168) (lf 864792845495894168))) (node (node (lf 1302663) (lf 15369789603) (lf 1302663) (lf 1302663)) (node (lf 2617548835) (lf 3277077) (lf 2617548835) (lf 2617548835)) (node (lf 35737416622121) (lf 17046929436) (lf 35737416622121) (lf 35737416622121)) (lf 12953542815)) (node (node (lf 3556974611) (lf 57731273498665) (lf 3556974611) (lf 3556974611)) (node (lf 125906229436579) (lf 3318163) (lf 125906229436579) (lf 125906229436579)) (node (lf 106114751733905) (lf 13087637548) (lf 106114751733905) (lf 106114751733905)) (lf 4362469408))) (node (node (node (lf 873787397950718084) (lf 1053962173398220994) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 120409073885339) (lf 140753462165712) (lf 120409073885339) (lf 120409073885339)) (node (lf 468396903785332744) (lf 12885426183) (lf 468396903785332744) (lf 468396903785332744)) (node (lf 450598) (lf 15436562534) (lf 450598) (lf 450598))) (node (node (lf 92919001391241) (lf 14832853147) (lf 92919001391241) (lf 92919001391241)) (node (lf 2214830105) (lf 3195139) (lf 2214830105) (lf 2214830105)) (node (lf 846773498580074636) (lf 125354526933016) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 106115557187757) (lf 15436734566) (lf 106115557187757) (lf 106115557187757))) (node (node (lf 3288473609) (lf 827429) (lf 3288473609) (lf 3288473609)) (node (lf 1351717) (lf 3178821) (lf 1351717) (lf 1351717)) (node (lf 35737416572945) (lf 105564391079976) (lf 35737416572945) (lf 35737416572945)) (lf 17114341535)) (node (node (lf 3557007385) (lf 7047258153) (lf 3557007385) (lf 3557007385)) (node (lf 99517145063557) (lf 3252619) (lf 99517145063557) (lf 99517145063557)) (node (lf 12550840499) (lf 100067638165556) (lf 12550840499) (lf 12550840499)) (lf 1859779))) (node (node (node (lf 73735) (lf 663631) (lf 73735) (lf 73735)) (node (lf 121508719730829) (lf 1153052362061512880) (lf 121508719730829) (lf 121508719730829)) (node (lf 8560118009301034123428) (lf 15301640199) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 106115288719541) (lf 12885549120) (lf 106115288719541) (lf 106115288719541))) (node (node (lf 95118293082253) (lf 1826911) (lf 95118293082253) (lf 95118293082253)) (node (lf 4362346513) (lf 3326211) (lf 4362346513) (lf 4362346513)) (node (lf 7449468967) (lf 94568469331996) (lf 7449468967) (lf 7449468967)) (node (lf 103916399599773) (lf 126459138850916) (lf 103916399599773) (lf 103916399599773))) (node (node (lf 10805715081) (lf 1099005867797004452) (lf 10805715081) (lf 10805715081)) (node (lf 29140078338083) (lf 3195211) (lf 29140078338083) (lf 29140078338083)) (node (lf 11879702697) (lf 13892911144) (lf 11879702697) (lf 11879702697)) (lf 17114292399)) (node (node (lf 1243022086335823890) (lf 128108608659625) (lf 1243022086335823890) (lf 1243022086335823890)) (node (lf 125906229502117) (lf 10201653272) (lf 125906229502117) (lf 125906229502117)) (node (lf 12550824083) (lf 126455917625396) (lf 12550824083) (lf 12550824083)) (lf 127008023060679)))) (node (node (node (node (lf 1335429) (lf 1679555) (lf 1335429) (lf 1335429)) (node (lf 7896026205551422750854) (lf 15638012073) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 30239724216359) (lf 11543085063) (lf 30239724216359) (lf 30239724216359)) (node (lf 846777897163571364) (lf 17047142454) (lf 846777897163571364) (lf 846777897163571364))) (node (node (lf 1237127) (lf 1958095) (lf 1237127) (lf 1237127)) (node (lf 6375612447) (lf 1108019663920054450) (lf 6375612447) (lf 6375612447)) (node (lf 129205167038635) (lf 92369177608216) (lf 129205167038635) (lf 129205167038635)) (node (lf 106115288604825) (lf 1695939) (lf 106115288604825) (lf 106115288604825))) (node (node (lf 9961593105864873607174) (lf 6308888608) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 106113677893785) (lf 3244303) (lf 106113677893785) (lf 106113677893785)) (node (lf 1450033) (lf 13087506460) (lf 1450033) (lf 1450033)) (lf 864795044787617948)) (node (node (lf 188435) (lf 9076870068535266394310) (lf 188435) (lf 188435)) (node (lf 95119098552483) (lf 3178833) (lf 95119098552483) (lf 95119098552483)) (node (lf 106114751766673) (lf 100067101294636) (lf 106114751766673) (lf 106114751766673)) (lf 1581121))) (node (node (node (lf 1335443) (lf 1925327) (lf 1335443) (lf 1335443)) (node (lf 828750302635278472) (lf 1957999) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1384489) (lf 12214919222) (lf 1384489) (lf 1384489)) (node (lf 1098981675319574692) (lf 1523791) (lf 1098981675319574692) (lf 1098981675319574692))) (node (node (lf 9740205143287027277830) (lf 14027432081) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1318945) (lf 1153061708850118878) (lf 1318945) (lf 1318945)) (node (lf 95119232770189) (lf 105563317338136) (lf 95119232770189) (lf 95119232770189)) (node (lf 12550758555) (lf 17047289928) (lf 12550758555) (lf 12550758555))) (node (node (lf 1433735) (lf 15772475619) (lf 1433735) (lf 1433735)) (node (lf 23092294615075) (lf 3244321) (lf 23092294615075) (lf 23092294615075)) (node (lf 35737416605737) (lf 94569274638376) (lf 35737416605737) (lf 35737416605737)) (lf 17114341563)) (node (node (lf 204819) (lf 7047274569) (lf 204819) (lf 204819)) (node (lf 99517413531813) (lf 3178861) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953460905) (lf 125355869110316) (lf 12953460905) (lf 12953460905)) (lf 12953526449))) (node (node (node (lf 11074084997) (lf 14832771277) (lf 11074084997) (lf 11074084997)) (node (lf 120409073868947) (lf 140753462165680) (lf 120409073868947) (lf 120409073868947)) (node (lf 468400752277372936) (lf 12886007872) (lf 468400752277372936) (lf 468400752277372936)) (node (lf 450582) (lf 2080954) (lf 450582) (lf 450582))) (node (node (lf 110511187435657) (lf 14832845004) (lf 110511187435657) (lf 110511187435657)) (node (lf 4362346525) (lf 3227907) (lf 4362346525) (lf 4362346525)) (node (lf 3288719403) (lf 126454038577176) (lf 3288719403) (lf 3288719403)) (node (lf 106115557187741) (lf 2080847) (lf 106115557187741) (lf 106115557187741))) (node (node (lf 3288604689) (lf 134155989721314) (lf 3288604689) (lf 3288604689)) (node (lf 24741763391523) (lf 3211591) (lf 24741763391523) (lf 24741763391523)) (node (lf 11215908654132681342992) (lf 13087604776) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 12550856879)) (node (node (lf 237593) (lf 7047028777) (lf 237593) (lf 237593)) (node (lf 125906229469349) (lf 3187075) (lf 125906229469349) (lf 125906229469349)) (node (lf 12148170915) (lf 12483723316) (lf 12148170915) (lf 12148170915)) (lf 827465))) (node (node (node (lf 188423) (lf 647239) (lf 188423) (lf 188423)) (node (lf 846764701413228684) (lf 140753059315888) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 8560118005452542083208) (lf 15435874311) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 101717107974297) (lf 13893107776) (lf 101717107974297) (lf 101717107974297))) (node (node (lf 95118293049477) (lf 6376054815) (lf 95118293049477) (lf 95118293049477)) (node (lf 87045020344130017658339344) (lf 3350935) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1450159) (lf 98966515908636) (lf 1450159) (lf 1450159)) (node (lf 106115557138605) (lf 17047519332) (lf 106115557138605) (lf 106115557138605))) (node (node (lf 11879456905) (lf 134155989721252) (lf 11879456905) (lf 11879456905)) (node (lf 55528894275619) (lf 3244363) (lf 55528894275619) (lf 55528894275619)) (node (lf 12953460911) (lf 125355600674856) (lf 12953460911) (lf 12953460911)) (lf 17114292383)) (node (node (lf 30238247673875) (lf 15638257865) (lf 30238247673875) (lf 30238247673875)) (node (lf 125906229436549) (lf 10469212167) (lf 125906229436549) (lf 125906229436549)) (node (lf 1482805) (lf 17047126068) (lf 1482805) (lf 1482805)) (lf 7896134315035445444742)))) (node (node (node (node (lf 1597573) (lf 1794253) (lf 1597573) (lf 1597573)) (node (lf 1253401) (lf 130857656139946) (lf 1253401) (lf 1253401)) (node (lf 56628540153895) (lf 11543830572) (lf 56628540153895) (lf 56628540153895)) (node (lf 9002857885867424759972) (lf 12886425664) (lf 9002857885867424759972) (lf 9002857885867424759972))) (node (node (lf 1368199) (lf 1712209) (lf 1368199) (lf 1368199)) (node (lf 1319071) (lf 16443547829) (lf 1319071) (lf 1319071)) (node (lf 1053937981860438178) (lf 94568200896536) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 864792845495992472) (lf 2080963) (lf 864792845495992472) (lf 864792845495992472))) (node (node (lf 1187975) (lf 655392) (lf 1187975) (lf 1187975)) (node (lf 106113677893777) (lf 3326223) (lf 106113677893777) (lf 106113677893777)) (node (lf 26941189365801) (lf 109961632350236) (lf 26941189365801) (lf 26941189365801)) (lf 12953542839)) (node (node (lf 10403111059) (lf 9076843046387410583718) (lf 10403111059) (lf 10403111059)) (node (lf 99517145063587) (lf 3293521) (lf 99517145063587) (lf 99517145063587)) (node (lf 12953460909) (lf 12483657772) (lf 12953460909) (lf 12953460909)) (lf 532528))) (node (node (node (lf 1597587) (lf 1794243) (lf 1597587) (lf 1597587)) (node (lf 972878685320454280) (lf 201218077605934) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 26940786663433) (lf 1523719) (lf 26940786663433) (lf 26940786663433)) (node (lf 1098981675520925860) (lf 1695930) (lf 1098981675520925860) (lf 1098981675520925860))) (node (node (lf 92919001325701) (lf 14027399313) (lf 92919001325701) (lf 92919001325701)) (node (lf 2214846489) (lf 17249067201) (lf 2214846489) (lf 2214846489)) (node (lf 846773498580123812) (lf 13087473688) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 846779546229620890) (lf 15302516836) (lf 846779546229620890) (lf 846779546229620890))) (node (node (lf 927837191354318982) (lf 15772442787) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11208532131) (lf 3178801) (lf 11208532131) (lf 11208532131)) (node (lf 26941055115281) (lf 98967321215016) (lf 26941055115281) (lf 26941055115281)) (lf 17114341559)) (node (node (lf 3557007379) (lf 7047274537) (lf 3557007379) (lf 3557007379)) (node (lf 95119098552453) (lf 3244399) (lf 95119098552453) (lf 95119098552453)) (node (lf 12953460881) (lf 126455380754476) (lf 12953460881) (lf 12953460881)) (lf 12953526433))) (node (node (node (lf 90169349832837) (lf 14832738445) (lf 90169349832837) (lf 90169349832837)) (node (lf 981886983952621714) (lf 130857454665904) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 468400752277356552) (lf 1695751) (lf 468400752277356552) (lf 468400752277356552)) (node (lf 3691298838) (lf 13087801408) (lf 3691298838) (lf 3691298838))) (node (node (lf 110512261243017) (lf 14832844956) (lf 110512261243017) (lf 110512261243017)) (node (lf 2214797329) (lf 3252619) (lf 2214797329) (lf 2214797329)) (node (lf 3288719399) (lf 17046896664) (lf 3288719399) (lf 3288719399)) (node (lf 103916399665325) (lf 2080975) (lf 103916399665325) (lf 103916399665325))) (node (node (lf 5436219409) (lf 1099005867797004452) (lf 5436219409) (lf 5436219409)) (node (lf 29139809902627) (lf 3227975) (lf 29139809902627) (lf 29139809902627)) (node (lf 106114751783085) (lf 109962437656616) (lf 106114751783085) (lf 106114751783085)) (lf 12550856863)) (node (node (lf 434201) (lf 15638257893) (lf 434201) (lf 434201)) (node (lf 125905424130181) (lf 3219847) (lf 125905424130181) (lf 125905424130181)) (node (lf 12148170899) (lf 105565196386356) (lf 12148170899) (lf 12148170899)) (lf 21744091208))) (node (node (node (lf 319495) (lf 778319) (lf 319495) (lf 319495)) (node (lf 990895282853224602) (lf 2007267) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 8560118009301034123400) (lf 2080775) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 106115288703145) (lf 125357211287616) (lf 106115288703145) (lf 106115288703145))) (node (node (lf 112711552966797) (lf 1576312102153994270) (lf 112711552966797) (lf 112711552966797)) (node (lf 106113677910173) (lf 3227913) (lf 106113677910173) (lf 106113677910173)) (node (lf 1433771) (lf 100066027552796) (lf 1433771) (lf 1433771)) (node (lf 106115557138589) (lf 17047535718) (lf 106115557138589) (lf 106115557138589))) (node (node (lf 11879587985) (lf 1892455) (lf 11879587985) (lf 11879587985)) (node (lf 29140078370853) (lf 3260747) (lf 29140078370853) (lf 29140078370853)) (node (lf 106114751766697) (lf 126455112319016) (lf 106114751766697) (lf 106114751766697)) (lf 17114259631)) (node (node (lf 30238650343447) (lf 15638257833) (lf 30238650343447) (lf 30238650343447)) (node (lf 1368103) (lf 10470088732) (lf 1368103) (lf 1368103)) (node (lf 434212) (lf 12483739702) (lf 434212) (lf 434212)) (lf 119311039013063)))))
set_option maxRecDepth 65536 in
private def p2480989 : Prog := (q (q (q (q (q (q (q (q (w 0xf060dd81ad0261 0xaee00082bd0575 0x42a1e1c14503cd 0xf1608f8121019e) (w 0x80415a82f305b9 0xadc15a43c78002 0xbdc16142b58002 0xade00080450566)) (q (w 0x7a21e4c0b503d1 0x34409443cb8172 0x5fa068c1330262 0x3ec12b412981c2) (w 0x13c01983c4879b 0xf160d281d302da 0x5fa1e7c1070325 0xec03040e381c6))) (q (q (w 0x37e06f817e87a3 0xaf602282bd058d 0x632163c03b0265 0x34c09043d38372) (w 0x41c13043d582fe 0xb0c17b82da87af 0xd4a1ecc0450402 0x4a1edc1a10346)) (q (w 0x4621c4c3890622 0xda208cc1a502be 0x6221eec16302da 0x5d40c343df82ee) (w 0x4f4053804e87c3 0xf8e0e5804e827b 0xf9607681630241 0x4821f3c24904a9)))) (q (q (q (w 0x13a067c11f019e 0xf8a1f4c1d103a6 0x48c0d743e38392 0x76c0ee804e87d7) (w 0xb6e16d820087db 0x13a12bc24b04ad 0xa5a0eac1d503ae 0x8021f7c223044a)) (q (w 0xb4a158c2b105b2 0xfc60fb82d905ea 0x5760b7815d009d 0x5cc0c343f383a6) (w 0x41c08843f58362 0x7c0cb43f784d6 0xa840c743f9803a 0x9e41334185830a))) (q (q (w 0x63e12482ab03f6 0x99e10082b905bd 0x63215cc2dd0401 0x67c0c342dd81f6) (w 0x2d40f542df81ea 0xff60a681ea87f7 0x13a161c2c30089 0xada0abc16502ae)) (q (w 0xb7a1ffc07f00fa 0x6fc0c242df854e 0x100e03b837c8803 0x10160b981b70319) (w 0xf62171c2e30401 0x10260a984078296 0x992205c19f0309 0xafa206c2a90522))))) (q (q (q (q (w 0x30c05142bf85e6 0x24404f440f8076 0x39607280ef0026 0x8da077c311009d) (w 0x4a103c239040e 0x484067808301ee 0x20e0b58033011a 0x5ae102820f0469)) (q (w 0x8de12e829f04b1 0xe42071c0e3073d 0x38e0718289039a 0xbec19881d1009d) (w 0x81c06380bf018a 0x9660e6832a8473 0x97611282230535 0x23c03081ff03f9))) (q (q (w 0x20c0198249081a 0x73c0e8804f078a 0xa0c12e81a503a6 0x232041c2af02da) (w 0x26c04180250046 0xabc0d2816d03e2 0x1c406d83c68107 0xc041ac809b82fe)) (q (w 0x8e412c808301be 0x8da041c16b040e 0xa0c0b5c17f01a6 0x37c071808306a6) (w 0x784027408380ee 0xf3c1d940e383be 0xdc0b683d483fb 0xa0406f8361034a)))) (q (q (q (w 0x7fe1448337077a 0xd840698283046d 0x7d41de80df02fe 0x9660e383948473) (w 0xe8c0ff82390759 0x5fa041c0770106 0x3c411b41ff84a6 0x8e611783d0846f)) (q (w 0x976101820b0469 0xe5214dc0770655 0xf04068429f87d2 0x27411982350412) (w 0x12406381650076 0x802024c2070382 0x5941f1420787e2 0xbd4176828a86b3))) (q (q (w 0x7fc145c20105b2 0xcb216cc39b0106 0x1241f142ed80ee 0x73419043c184ba) (w 0xf0616c83c1078b 0xb6412e8049053d 0xdc2024c3c10622 0x7341b4425d8106)) (q (w 0x12412e808306ce 0x20e03c834a8093 0x3ba12ec1d9070d 0x1e41a140ef871e) (w 0x9660e78258853f 0xe8a10bc2170261 0x6ec20742d987da 0xc541ce804905b2)))))) (q (q (q (q (q (w 0xd411c42d9870e 0x5a40ac804e8473 0xb6616c82ec82b3 0xec051429f853e) (w 0x17e02f813c85db 0x4f60e0840f07c5 0xe52188c1c1081d 0xa7c18883e9027a)) (q (w 0x7fc1d7413d8092 0x64c07f811b0506 0xe940e081a501ca 0xfbc13b81fc81cb) (w 0x3941ad81ff075e 0x73c1db40e5871e 0x12409e80e50706 0xbb41f140e5853e))) (q (q (w 0xbb41f4413d8382 0xa7c09e83950382 0xacc00040498092 0x39403b83308003) (w 0x73404140498092 0xc8a041c29f0092 0x7ec13240e580ee 0x1e41a0413d8556)) (q (w 0x42a024c0490106 0x9c0844083804e 0x21601280848213 0x7e2085c2a70799) (w 0x6c01640218042 0xb610f823e8037 0xa3a0fcc21b0455 0x741ff41fb8442)))) (q (q (q (w 0x7f61628044803b 0x802022c2c10089 0xbd402241ff85c2 0x617b8000808b) (w 0xb5a100c2f705b5 0xbcc164422185e6 0x8fe17582e68457 0x4a0ffc2eb03fd)) (q (w 0x81400941f383e6 0x83e1078012840b 0x4a132c36b0025 0xe9c009428f86aa) (w 0xaae1a28012853f 0x4a159c3970025 0x3c1094013865e 0x1e0038212801f))) (q (q (w 0x82008c0110425 0xc1c1324021843a 0x876181828e8427 0xaaa132c321053d) (w 0xc54159428f85fe 0x4e17d8012853f 0x38619c80e10691 0x182155c179035d)) (q (w 0x83a159c035045e 0x212160c17b02f2 0x44a033c0a900ce 0xe22042c10301aa) (w 0x79a054c011001e 0x3a40c342c5829a 0x1c05442c982ea 0x7e415882e48153))))) (q (q (q (q (w 0xb6e07c818485af 0x6340c281710355 0x7e60fc824685c3 0x5a07fc0ff04c1) (w 0xfe41854017807a 0x86c10f824085cb 0x6fc0de833a8437 0x2bc03f808a85cf)) (q (w 0xbb618f83d885d7 0xb8615380fb05c1 0x442179c1030325 0x21217ac13b0272) (w 0xb4c15d81f70056 0xb1a0fbc2b105c6 0x92408542b182ca 0x3ec07e82128577))) (q (q (w 0x6240c2817702ea 0xcf40e08362858f 0x4260a0810885a7 0x65c08a814f0039) (w 0xac1388107010a 0xbde0df83408283 0x8b60b4822d0531 0x102a14cc0b103d1)) (q (w 0x93415242fb81ea 0xa960598242849b 0xf6207fc28d01fd 0x2ec0f5423d847a) (w 0x70c0c2415382a6 0x41408182b683d7 0x63c084813c85ff 0x2fc02741098492)))) (q (q (q (w 0x5b40cf811a817f 0x2fe06380be827b 0xad20c7c2770575 0x4dc13042bb81ba) (w 0x1bc1e342618272 0xc3c1c6817f01ba 0x5dc0d08188860f 0xa9c07583e08313)) (q (w 0x46c02e811c8617 0x46e09f812680bb 0x2fa07bc0f70241 0x91a188c1f103a2) (w 0x6ba114c2290176 0x5ec00682110236 0x3c132400d812a 0x6ba04ac3b70022))) (q (q (w 0x1c04a411b824a 0xe3c0544007876e 0x2a617382d2812b 0xb1a158c1c10561) (w 0x9e408442c7854e 0x9e61da82ec8213 0x8f200fc01f05fd 0x35c15a421f843e)) (q (w 0x8f61f981f081af 0x22e05b80290115 0xb4e1c281cd06fd 0x6ec04982c107d5) (w 0x28402c80408583 0x50c1434041813e 0xaac05581d503c6 0x441f183ed049e))))))) (q (q (q (q (q (q (w 0xb040dd803f0076 0x46091800b000a 0x4400581590261 0x48c0dd81af0156) (w 0x1dc199401182f2 0x1f603e8196813f 0xeda050c15107b1 0x7341db4151855e)) (q (w 0x8341058203012a 0x3b42054095873a 0x756083819882f3 0x8a41ec826103cd) (w 0xea414c83170432 0x9a413f82850766 0x79c05d840683c7 0xc5c10c820383d2))) (q (q (w 0x2540f1835b0532 0xa9c07d8404812b 0xf0c0a8839c83c7 0x88c04a8293052e) (w 0x6740c54095844a 0xafc00d415182e2 0x83615382dc8417 0x28a10cc0cb056d)) (q (w 0x25a01fc03f042e 0x25e04e80a30466 0xf8a027c095009d 0x2540ae4223812a) (w 0x56604a815882bb 0x38a112c09507d1 0x25402f40e3812a 0x8a604a835880bf)))) (q (q (q (w 0x3a0abc09502ad 0x25405f400f812a 0x8f604a823c817f 0x42127c0950621) (w 0x30c11c4011812a 0x304027409582d2 0x5bc14e42398192 0x3ac07e829e84c3)) (q (w 0x25c055809c84d3 0x2ae0fa83bc812f 0x9a615382690319 0xa1e07e80eb0439) (w 0x3a149c0650329 0x46e0bd80910236 0x62a0bdc0db02fd 0x4dc10c429d82ee))) (q (q (w 0x79c0f4819300aa 0x99407e81848433 0xa6410c42ab8616 0x5a10cc07102fe) (w 0x79a00bc0f90062 0xc60a482990142 0x9d408b40a183ce 0xa8c08541498056)) (q (w 0x3ec0c3410b841a 0x3a410e420d836e 0x84a074c34d01f2 0x3a407680e701e6) (w 0x3e607a828681d3 0xd241b680ed03d5 0x456015811483d7 0x46a0bcc1bd02f1))))) (q (q (q (q (w 0xa9c106411b8376 0x876157823c841b 0x7aa11ec26b07ad 0x5cc10641eb8346) (w 0x9ae07e818a841b 0xa1e0dc81b70675 0xa1c19e81bb06c5 0xde01b83e48377)) (q (w 0x4e00480030025 0xde0d18285006d 0xf1a0bdc17b0569 0x49c0d740cd819a) (w 0xa0c090412783b6 0xa241c8428581ea 0x244093428786ce 0xad60e480be824f))) (q (q (w 0x49609282290261 0xe82098c1b90685 0xade1468291047a 0x7c208ac2710229) (w 0x32411142718192 0x3541e342c183e2 0x6340dc838685bb 0xb9c0b9838685cf)) (q (w 0xbb603883c685cf 0xb6616c80df06d1 0x45a126c2a90499 0x2dc014824700ae) (w 0x44408083c68053 0x22412340b780da 0x4d409b80cc8113 0x7e205bc06d016e)))) (q (q (q (w 0xb44022823f015e 0xb5c0444045859e 0x2dc0228155022e 0x11613982530052) (w 0xcb402282e1073d 0x4ac08683130736 0x11616c83770386 0xe1a044c2810215)) (q (w 0x82c16640af8022 0x15400f80bd0226 0x89c1208247014a 0x5141cd82b7052e) (w 0x44408183c6803f 0x94c0718381003e 0xe6c057829f00c6 0xe8c04c8313062a))) (q (q (w 0x9cc00b8095010e 0x70c1cc8089073e 0xbba00bc2d906ee 0x44c0fd80530416) (w 0x94c08383f705ea 0xc54071401f847a 0x9f400f83a080ab 0x9cc02a8381002e)) (q (w 0x21c04a8089073e 0xb641bb81c3008a 0xb9a00bc3990746 0xb641bb82a701f6) (w 0x7c0fa839e803f 0x9741c04017802e 0xcb403681f70746 0xda414483130736)))))) (q (q (q (q (q (w 0x1ea00fc275002e 0x6e4165826900c6 0xe6c1c3826702e6 0xe7c1bb80870132) (w 0x7c00b83690512 0xda4144820705b2 0xb7a00bc39b002e 0x7341c9401f82e6)) (q (w 0x540304045877e 0x1140f383a0802b 0xdc204835e80ab 0xcd40fa83ab0532) (w 0xc7410683bb0796 0x1141d083930762 0xc41b7406180aa 0xec418e805500c2))) (q (q (w 0x80a018c0450742 0xcd40d1835f0532 0xe841d8831d0796 0xa2a018c031008a) (w 0x5fc12982ed01b6 0xc41bd83b1063a 0x11601780f68063 0xad40f8816f0445)) (q (w 0x8a40f84055836a 0x22615d82b880c3 0x11c07781d90641 0x256186804d0096) (w 0x2407781cd04c9 0x12c023800b0006 0x4c1e58315009a 0x8c08c40138016)))) (q (q (q (w 0x14c0894027804e 0x68404640478222 0x31401180250612 0xc6400c82188047) (w 0x2c0048003053e 0x99c1654025812a 0x21c18c806500f6 0x2540098025032a)) (q (w 0x9c06b8302804b 0x26c06982130572 0x1c418c801902fe 0x4c14780250046) (w 0x4e00580090006 0xc00983c9053d 0xe241e2800b0012 0xe00580030012))) (q (q (w 0xc2004c2770061 0xa44018400b8492 0x6612f80828027 0xc2011c27d0061) (w 0x9fc018402584f6 0x12e1548030804f 0xc2026c1090061 0xf9c0184053831e)) (q (w 0xc612680308107 0x98a04ac2d30701 0xc02740a58042 0x2be0018222809f) (w 0x56205bc00302b9 0xc11240bd8006 0x17e001805e819b 0x812024c0030091))))) (q (q (q (q (w 0xc10740d38006 0x38e00181f281b7 0x2fa077c00302ad 0xc10e40bf8006) (w 0x3ee001824e81ef 0xb02080c0030471 0xc09241038006 0x15600180548213)) (q (w 0x3ba001c00300c1 0x18600181030182 0x9aa060c0130559 0x38a085c19d02e2) (w 0x6c408140e38496 0x3dc06480cc8207 0x39c0cf818a8193 0x69c09040f782ea))) (q (q (w 0x1860d980608223 0x8da044c0890515 0x3d414e41138506 0x17412b80188233) (w 0x3340e881cf033e 0xda202ec0f5054e 0x72090c3270796 0x86c0fe401d8436)) (q (w 0x4d610d82b8824b 0xaf20a2c21b0585 0x86c17141558436 0x56610d820082af) (w 0x7fa0aec21b04cd 0x86c145416f8436 0x50610d8140831f 0xf1a050c21b0141)))) (q (q (q (w 0x86c16e41a78436 0x6e610d82d6836b 0x22204dc21b0135 0x12c06040898436) (w 0xa9c00480828097 0x30609f804e8107 0x2140a3814f0039 0x76083802b022a)) (q (w 0x3d4153802504b5 0x29c06040258016 0x166099812f00b2 0x22202ec28300b9) (w 0x216038817f0136 0x22615381a30231 0x62053c31f0109 0x114085811d02b6))) (q (q (w 0xa9c0d18005005e 0x5d40c5400581ea 0x3d4153800504ca 0x68c14180250112) (w 0xdc2022c0ab004b 0x941de8289006e 0xdc2012c045075a 0xf2c1d1828902f2)) (q (w 0xe52022c025066e 0xef415380f507ea 0xf2c1d1819f008a 0x272012c025066e) (w 0x1a022c3a30366 0x1140d68093007e 0x2fc0e580ef0366 0xe8c057803b0392)))))))) (q (q (q (q (q (q (q (w 0xb6c1648264800f 0x794003403f87be 0x99401e8108800f 0x1c10482110236) (w 0x69a003c1b30022 0x3f4200401185e6 0xf618583df04ca 0x1fc09282210149)) (q (w 0xbdc1c340458102 0x2940d88130814b 0x5e00b8342814b 0xdd2055c0ab0759) (w 0xe5205fc37d03b2 0xdc2060c1e103ae 0x6ec1b340ef855e 0xdc40ec836681fb))) (q (q (w 0x46613783d68213 0xc9c01783dd0509 0x2a40bb821300ea 0xa9c17d818b01ee) (w 0x67c0f2817d01ea 0xabc0818286805f 0x7941ee802f033e 0xbe1b88075064e)) (q (w 0xcec077805506cd 0x102017c19f005e 0x2440068209046a 0xdc40bb8287024e) (w 0x61407480e701e6 0x5f419d80fd058e 0xf2409081a3021a 0x42006c02f06d2)))) (q (q (q (w 0x4241b283050526 0x69a006c00d069a 0x32c0c94011860a 0xd8c0388010805f) (w 0xbc0bf4011801a 0xd8c08483650022 0x15c0dc400d801a 0x2c405d81448023)) (q (w 0xa601481b8805f 0x32020c1b30019 0x36c11a405582ce 0x33c00c405781a6) (w 0x1c6078800c8033 0x64a054c22d0019 0x5ec09a40b18276 0x7600e81d48177))) (q (q (w 0x66413180810041 0x1f406a800105aa 0x1140ea4001820e 0x74000804705ea) (w 0x6083826f0232 0xbc00d814b022d 0x94c0ac82bf048e 0x7d40a981350372)) (q (w 0x760b983d28037 0x32010c1bd0019 0x70400640458386 0x32e0b2800c808f) (w 0x32067c0ed0019 0x58400640d382c6 0x36e0db800c81ab 0x32073c12b0389))))) (q (q (q (q (w 0x34400640e98266 0x3b60af800c81a3 0x32077c1230019 0x4b400640f182d2) (w 0xe601c800c81e7 0x3201dc03b0019 0x12400640bd817a 0x3de10b800c8093)) (q (w 0x3207ec2b10019 0x5e4006410383c6 0x45e106800c8213 0x3201bc0370019) (w 0xc00641138226 0x14e029800c8007 0x32030c0610019 0xfc006405980b2))) (q (q (w 0x1e003800c807f 0x912006c019023d 0x1a00cc21f0372 0xd2c18f83950176) (w 0xe52039c06b00e6 0x43c0cb4007800e 0x51c13c807f05d6 0x3ac026407f829e)) (q (w 0xeb400c801d0772 0xbac08c802b072a 0xd8418f815503f6 0x55c1c282a7004a) (w 0x91a00cc16f05e2 0x1f40da81490372 0xd8418f8019020a 0x90a00cc385004a)))) (q (q (q (w 0x10c0458081005a 0x1fc0ae82e90032 0x6fc01e819b070a 0xd841fe83a3054e) (w 0xef403a834b004a 0x6603b837d0512 0x9cc0fa80d90051 0x91c03681a7031e)) (q (w 0x640128361063e 0x1a00cc07706fa 0xe8c059834b0512 0x100a00ec0190172) (w 0x40414029804a 0xf40cd8385063e 0x6fc00e83bd054e 0x1cc1be80b30696))) (q (q (w 0x2e41d1802906c2 0xe8c1a580070032 0x1e00c80b90166 0xd04152823b0095) (w 0x3a00cc2af039a 0x25c11980690062 0x6040c180a3013a 0x7bc054803b01fa)) (q (w 0x11c07d81a9019a 0xf3c00981cd0032 0x1c04382af00aa 0xcfa007c191021a) (w 0xd0419c81c7079e 0x76064834a8033 0x641a08041034a 0x6617e809b01ca)))))) (q (q (q (q (q (w 0x3a014c05d0691 0xcfc19180018002 0x67c0cd81a10672 0xae00c833d05fa) (w 0xcf2000c2fd0001 0x419c80190212 0xb41448028805b 0x6419e80010672)) (q (w 0x73c19f40018696 0x72000c34b0002 0x600083230056 0xcf400081e50149) (w 0x3ac14740018032 0x65419f810b02a2 0x8ac03d806300ca 0xd0c1e58323026a))) (q (q (w 0xd24153817d0002 0xdc19c40198512 0x65c0fa8107068e 0x1ec19f834900ca) (w 0x5740ec82cb0206 0xc8c0be80190682 0x41a1834b0796 0x66042833c8003)) (q (w 0x5fa000c2fd0002 0x5aa00ec10d01c2 0x76000801d0012 0x600082c500a5) (w 0x6e13983cb0035 0xcf4000834905fa 0xd02000c343003a 0x400ec34b039a)))) (q (q (q (w 0x33c06d81848003 0x68c17e80a10682 0x741a183cb0646 0xbf400c80010672) (w 0x6603580ba8003 0x7940d283db069d 0x1e0038336803b 0x941b0831f0035)) (q (w 0x3cc0d74029877a 0x234159823100ce 0x2bc0658035011e 0xfc15081c90202) (w 0x96400381a1030a 0xa241d183950042 0xa605583bd0052 0xa415383df0555))) (q (q (w 0xe5416281028057 0xe52014c3610052 0x1c0d0802b0362 0x1c01483a2800f) (w 0x29c1be4007804a 0x11c0004007800e 0xd4c0d88350804b 0x28406d83508053)) (q (w 0xd4a014c0290602 0xc6c04d402b802e 0xc61178260805b 0x8d201ac0a30001) (w 0x1a01ec2090422 0x76400340138026 0x64c09b802e807f 0x2fc1b9402f87f2))))) (q (q (q (q (w 0x7641724043810a 0x5640178043061e 0x63a017c1e903ce 0x1a021c14d0036) (w 0x1bc0d3402f805e 0x12e153810a808f 0xa00fc1b1003d 0x17c02c40038082)) (q (w 0x1614180048083 0x1a026c2af000d 0x77c0034053839a 0x1760e8800680b3) (w 0x1a02fc1d3000d 0x76c003406383ba 0x1960488000800f 0x2033c0930001))) (q (q (w 0x30c0004069818a 0x1b6063800080d7 0x201dc03b0001 0x2740004045808a) (w 0x1ce04c80e68003 0x21202cc059009d 0x174027407b8626 0x34019807d80be)) (q (w 0x54074400d8286 0x10a00ac039042a 0x2d40f5835d0636 0x612019c0b90666) (w 0xcc0f44039808a 0x10c0f3403383ce 0xcc18d80a08087 0xe7c02983908067)))) (q (q (q (w 0x46400940338066 0x2dc138407f851a 0xde40f680488103 0xe1cf80030066) (w 0xde40018069013d 0x1341c8839f0066 0x3bc02b4003873e 0x19411a80f7002a)) (q (w 0xec01a800100ce 0xc019802e8003 0x1e40198379005a 0x13a001c03306f2) (w 0x11a00ac00700c6 0xe1a016c17f01ba 0x68c01c4033807e 0x96404a4039819e))) (q (q (w 0x15e1838374808f 0xbc032c0790055 0x1a6017837680cf 0x3c4000406780ce) (w 0x10a000c045002a 0x54c0dc4043861e 0x2d4041c24703ea 0x10e14480430002)) (q (w 0x2841a883c90001 0x8c14b40018602 0x18c05e804f045e 0x7d41cc83cf000e) (w 0xe0403f8289070e 0x6a003c00306a6 0x10c001401b861e 0x603380070002))))))) (q (q (q (q (q (q (w 0xcc001803f0035 0xfc1a8401b8002 0x6e2000c0010036 0x20a00dc05103ea) (w 0x1c0008003015a 0x8e0358014800f 0x91c060801b00b1 0x1c0008003015a)) (q (w 0xd441e48022800f 0x4003832506a6 0x403a802a8003 0xdda000c0010796) (w 0x7d41cc400780f6 0x6e1968007006e 0x3a401d8015070d 0x1dc1bb8045019e))) (q (q (w 0x6c000807507ba 0x91a00dc0010006 0x4605a83fb0022 0xcac074803b0029) (w 0x7d40088039008a 0xc01780cf01a6 0x6c1e5801b0002 0x4614480028003)) (q (w 0x20403e40018002 0x1b403e401b80be 0x3fc14a402383e2 0x11a019c16d027a) (w 0x1040f8403783ca 0x33c076819f0042 0x9402a80228073 0x14c1a84023809a)))) (q (q (q (w 0x10e00081a50083 0x10c022c0530655 0x4400080230002 0x74180802c8087) (w 0xbe4016401d834a 0xc00e802d8652 0x15a00ec0430002 0x4008804d00c2)) (q (w 0x10c00e802d0006 0xe00181290006 0x400ec05306e9 0xb403b8003005b) (w 0x684026801a8007 0x4400180450042 0xe4020401b8002 0x40088003009a))) (q (q (w 0x34401e80348007 0x1f402e81ef0076 0x4008800e8043 0x401b801b0006) (w 0x2001c2510003 0x3d40004011854e 0xb614180008037 0x201ac2550001)) (q (w 0x3ac00040378502 0xee12d80008073 0x2001c003031d 0x3e4000403d8206) (w 0x11e08980008087 0x2004c0090001 0x12c000400b8016 0x13e04480008097))))) (q (q (q (q (w 0x2002c0050001 0x1c40004051822e 0x7e00f800080af 0x612000c0e30001) (w 0x4401481890086 0x13402a829480b3 0xb9404d80130012 0x2401a4013803a)) (q (w 0x4c004c0110016 0x1ac02d81108017 0xe1c00a80d50092 0x26c013805700f2) (w 0xbc1bb831300ca 0x2e12c80090016 0x2c034802f00f5 0x10c0c340098012))) (q (q (w 0x2e008802907be 0x441ef803f00e5 0xf3c0044013833a 0x14c14d8374802b) (w 0xa6008818c804f 0x13401b803100f9 0x5b400682948063 0x2402681a5005a)) (q (w 0x8c0298020801b 0xd42010c02500aa 0x84006805301be 0x2c40fd4021803a) (w 0x2406b811905de 0x5fc029837f06a2 0x8400682e500de 0x3612c8027003a)))) (q (q (q (w 0x14000c0010075 0x13c00d8011005a 0x2400681a100b2 0xd5c00f838a803b) (w 0xca00fc00d0062 0x134006801b005a 0x7c13680410012 0x14c1c5400d8012)) (q (w 0x4e40a0401f8062 0x41c08c8115001e 0x3400f80450012 0x241e7801d05a6) (w 0xdda006c25905a6 0x3e00683130032 0xe1c028803f0355 0xcb4023807706ee))) (q (q (w 0x2940144019801a 0x4400d803b0546 0x34015802d001e 0x3400c832d00ea) (w 0xf200cc02f001f 0xbe400c832b0142 0x2007c00f0796 0x13c002801b005a)) (q (w 0xa7a000c009001e 0x12c0a880130072 0xe1c01e80150702 0x16007800d002e) (w 0x1e017800d000d 0xd4a004c19d001d 0x34015400f801a 0x1c0088000801b)))))) (q (w 0x282006c00d0003 0x4e006800305ca 0x240b882c50015 0xc003800d0026) (w 0x4400240038002 0xf24000800f000e 0x6 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2480989 : (runProg 5 (evenMask 217) (s2480989,get4 s2480989 0) p2480989).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h28 h30 h42 h48 h56 h58 h60 h62 h64 h95 h106 h120 h126 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u31 := (R u95 Z1553 95)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u60 (R u48 (R u42 Z2235 42) 48) 60)
  have u46 := (R u62 (R u48 (R u42 Z2341 42) 48) 62)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u61 := (R (R (R u62 (R (R (R Z3181 u30 30) u46 46) u58 58) 62) u64 64) u190 190)
  have u54 := (R (R (R u62 (R (R (R Z3184 u30 30) u46 46) u58 58) 62) u64 64) u190 190)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u53 := (R u61 (R u54 (R u37 Z2708 37) 54) 61)
  have u118 := (R u54 Z2753 54)
  have u59 := (R u61 (R u57 Z2919 57) 61)
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u61 Z3105 61)
  have u63 := (R u62 (R u61 (R u57 Z3106 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3111 57) 61) 62)
  have u29 := (R u62 (R u61 (R u57 Z3112 57) 61) 62)
  have u34 := (R (R (R (R (R u42 (R Z2138 u41 41) 42) u44 44) u46 46) u58 58) u170 170)
  have u10 := (R (R (R (R (R u42 (R Z2140 u41 41) 42) u44 44) u46 46) u58 58) u170 170)
  have u2 := (R u34 (R u10 (R u1 Z44 1) 10) 34)
  have u74 := (R u10 Z440 10)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have u98 := (R u34 Z1712 34)
  have u38 := (R u54 (R u37 (R u34 Z1911 34) 37) 54)
  have good : Claims4 f s2480989 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u5 5) u33 33),(R (R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u45 45) u53 53),(R (R (R (R u1 Z18 1) u2 2) u5 5) u33 33),(R (R (R (R u1 Z18 1) u2 2) u5 5) u33 33)⟩,⟨Z503,(R u120 Z2685 120),Z503,Z503⟩,⟨Z918,Z3899,Z918,Z918⟩,⟨Z1316,Z4035,Z1316,Z1316⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u37 (R u7 Z1974 7) 37),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z703 u74 74),(R u121 Z2934 121),(R Z703 u74 74),(R Z703 u74 74)⟩,⟨Z1022,(R Z3938 u63 63),Z1022,Z1022⟩,⟨Z1432,Z4074,Z1432,Z1432⟩⟩,⟨⟨(R Z296 u69 69),(R (R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64) u176 176),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z790,Z3382,Z790,Z790⟩,⟨(R u71 Z1174 71),(R Z3964 u29 29),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z1540⟩,⟨⟨Z386,(R (R (R Z2616 u49 49) u59 59) u179 179),Z386,Z386⟩,⟨Z879,Z3668,Z879,Z879⟩,⟨Z1220,(R Z3998 u63 63),Z1220,Z1220⟩,(R u95 Z1598 95)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u101 Z1892 101),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u10 Z557 10),(R u62 (R u54 Z2771 54) 62),(R u10 Z557 10),(R u10 Z557 10)⟩,⟨Z964,Z3904,Z964,Z964⟩,⟨(R Z1337 u74 74),(R Z4052 u29 29),(R Z1337 u74 74),(R Z1337 u74 74)⟩⟩,⟨⟨Z158,(R u48 Z2029 48),Z158,Z158⟩,⟨(R u71 Z742 71),(R u121 Z3036 121),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1075 u69 69),Z3942,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R Z1444 u124 124),Z4104,(R Z1444 u124 124),(R Z1444 u124 124)⟩⟩,⟨⟨(R u71 Z321 71),(R u121 Z2516 121),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z801,Z3415,Z801,Z801⟩,⟨Z1184,Z3974,Z1184,Z1184⟩,(R u95 Z1581 95)⟩,⟨⟨(R u65 Z431 65),Z2647,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z895,Z3754,Z895,Z895⟩,⟨(R u120 Z1224 120),Z4002,(R u120 Z1224 120),(R u120 Z1224 120)⟩,(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u101 Z1901 101),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z631,(R u120 Z2837 120),Z631,Z631⟩,⟨(R (R Z992 u28 28) u148 148),(R Z3908 u29 29),(R (R Z992 u28 28) u148 148),(R (R Z992 u28 28) u148 148)⟩,⟨Z1341,(R Z4059 u29 29),Z1341,Z1341⟩⟩,⟨⟨Z182,Z2258,Z182,Z182⟩,⟨(R u48 Z768 48),Z3318,(R u48 Z768 48),(R u48 Z768 48)⟩,⟨(R Z1126 u118 118),Z3950,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1527,Z4122,Z1527,Z1527⟩⟩,⟨⟨Z334,Z2541,Z334,Z334⟩,⟨(R u65 Z843 65),Z3550,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1196,(R Z3983 u29 29),Z1196,Z1196⟩,(R u95 Z1588 95)⟩,⟨⟨(R u42 (R u10 Z450 10) 42),Z2657,(R u42 (R u10 Z450 10) 42),(R u42 (R u10 Z450 10) 42)⟩,⟨Z903,Z3824,Z903,Z903⟩,⟨(R u121 Z1265 121),(R Z4016 u63 63),(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z1658⟩⟩,⟨⟨⟨Z88,Z1958,Z88,Z88⟩,⟨Z652,(R u120 (R Z2909 u118 118) 120),Z652,Z652⟩,⟨Z1017,Z3919,Z1017,Z1017⟩,⟨(R (R (R (R Z1366 u28 28) u31 31) u59 59) u155 155),Z4067,(R (R (R (R Z1366 u28 28) u31 31) u59 59) u155 155),(R (R (R (R Z1366 u28 28) u31 31) u59 59) u155 155)⟩⟩,⟨⟨Z285,(R (R (R Z2381 u106 106) u112 112) u126 126),Z285,Z285⟩,⟨(R u48 Z777 48),Z3324,(R u48 Z777 48),(R u48 Z777 48)⟩,⟨(R u7 Z1139 7),Z3960,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1532,(R Z4146 u63 63),Z1532,Z1532⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z2590 u98 98) u118 118),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z868,Z3661,Z868,Z868⟩,⟨(R u120 Z1212 120),Z3988,(R u120 Z1212 120),(R u120 Z1212 120)⟩,(R u95 Z1592 95)⟩,⟨⟨(R u42 (R u10 Z459 10) 42),Z2676,(R u42 (R u10 Z459 10) 42),(R u42 (R u10 Z459 10) 42)⟩,⟨Z907,Z3895,Z907,Z907⟩,⟨(R u121 Z1279 121),Z4028,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R Z1787 u33 33)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u101 Z1889 101),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z523,(R u120 Z2686 120),Z523,Z523⟩,⟨Z919,Z3900,Z919,Z919⟩,⟨Z1329,Z4040,Z1329,Z1329⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u101 (R u71 Z1988 71) 101),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z704 u74 74),(R u121 Z2943 121),(R Z704 u74 74),(R Z704 u74 74)⟩,⟨Z1054,Z3939,Z1054,Z1054⟩,⟨Z1434,(R Z4078 u63 63),Z1434,Z1434⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64) u176 176),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z795,Z3384,Z795,Z795⟩,⟨(R u95 (R u71 Z1175 71) 95),Z3965,(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,Z1543⟩,⟨⟨Z387,(R (R (R Z2618 u49 49) u59 59) u179 179),Z387,Z387⟩,⟨Z882,Z3670,Z882,Z882⟩,⟨(R u120 Z1221 120),Z3999,(R u120 Z1221 120),(R u120 Z1221 120)⟩,(R u95 Z1604 95)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u101 Z1895 101),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R (R u54 (R (R Z2776 u38 38) u53 53) 54) u56 56),(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,⟨Z969,Z3905,Z969,Z969⟩,⟨(R Z1338 u74 74),(R Z4053 u29 29),(R Z1338 u74 74),(R Z1338 u74 74)⟩⟩,⟨⟨Z161,(R (R Z2034 u38 38) u56 56),Z161,Z161⟩,⟨(R u95 (R u71 Z745 71) 95),(R u121 Z3039 121),(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨Z1076,(R Z3944 u29 29),Z1076,Z1076⟩,⟨(R Z1445 u124 124),Z4109,(R Z1445 u124 124),(R Z1445 u124 124)⟩⟩,⟨⟨(R u71 Z327 71),(R u121 Z2523 121),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u1 Z814 1),Z3417,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1187,(R Z3979 u63 63),Z1187,Z1187⟩,(R u95 Z1582 95)⟩,⟨⟨(R u10 Z443 10),Z2651,(R u10 Z443 10),(R u10 Z443 10)⟩,⟨Z899,Z3756,Z899,Z899⟩,⟨Z1225,Z4004,Z1225,Z1225⟩,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u101 (R Z1904 u69 69) 101),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z635,(R u120 (R Z2906 u118 118) 120),Z635,Z635⟩,⟨(R (R Z994 u28 28) u148 148),Z3909,(R (R Z994 u28 28) u148 148),(R (R Z994 u28 28) u148 148)⟩,⟨(R (R (R (R (R Z1363 u25 25) u28 28) u31 31) u59 59) u155 155),(R Z4060 u29 29),(R (R (R (R (R Z1363 u25 25) u28 28) u31 31) u59 59) u155 155),(R (R (R (R (R Z1363 u25 25) u28 28) u31 31) u59 59) u155 155)⟩⟩,⟨⟨Z184,(R u101 Z2311 101),Z184,Z184⟩,⟨(R u48 Z771 48),Z3319,(R u48 Z771 48),(R u48 Z771 48)⟩,⟨(R Z1128 u118 118),Z3954,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1528,Z4123,Z1528,Z1528⟩⟩,⟨⟨(R u7 Z340 7),(R u54 (R u34 Z2560 34) 54),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z864,Z3632,Z864,Z864⟩,⟨Z1199,Z3984,Z1199,Z1199⟩,(R u95 Z1589 95)⟩,⟨⟨(R u10 Z452 10),(R u60 Z2662 60),(R u10 Z452 10),(R u10 Z452 10)⟩,⟨Z904,Z3854,Z904,Z904⟩,⟨(R u121 Z1268 121),Z4017,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u101 (R u65 Z1704 65) 101)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u37 (R u7 Z1962 7) 37),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z698,(R u120 Z2910 120),Z698,Z698⟩,⟨Z1018,Z3927,Z1018,Z1018⟩,⟨Z1421,Z4068,Z1421,Z1421⟩⟩,⟨⟨Z287,Z2382,Z287,Z287⟩,⟨(R u48 Z778 48),Z3327,(R u48 Z778 48),(R u48 Z778 48)⟩,⟨(R u7 Z1148 7),Z3961,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1534,Z4153,Z1534,Z1534⟩⟩,⟨⟨(R u71 Z365 71),(R Z2591 u98 98),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z869,Z3663,Z869,Z869⟩,⟨(R u120 Z1215 120),Z3989,(R u120 Z1215 120),(R u120 Z1215 120)⟩,(R u95 Z1594 95)⟩,⟨⟨(R u10 (R Z461 u2 2) 10),Z2677,(R u10 (R Z461 u2 2) 10),(R u10 (R Z461 u2 2) 10)⟩,⟨Z908,Z3896,Z908,Z908⟩,⟨(R u121 Z1280 121),Z4029,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z1799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u101 Z1890 101),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z545,(R u120 Z2692 120),Z545,Z545⟩,⟨Z922,Z3901,Z922,Z922⟩,⟨(R Z1335 u74 74),(R Z4049 u63 63),(R Z1335 u74 74),(R Z1335 u74 74)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u101 (R u71 Z2000 71) 101),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z714 7),(R (R u121 Z2945 121) u125 125),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1058,Z3940,Z1058,Z1058⟩,⟨Z1437,Z4084,Z1437,Z1437⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R (R (R u48 (R Z2460 u44 44) 48) u64 64) u176 176),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨Z796,Z3385,Z796,Z796⟩,⟨Z1182,Z3967,Z1182,Z1182⟩,(R Z1550 u126 126)⟩,⟨⟨(R u10 (R u1 Z389 1) 10),Z2641,(R u10 (R u1 Z389 1) 10),(R u10 (R u1 Z389 1) 10)⟩,⟨Z891,Z3689,Z891,Z891⟩,⟨Z1222,Z4000,Z1222,Z1222⟩,Z1606⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u101 Z1896 101),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z593 u74 74),Z2806,(R Z593 u74 74),(R Z593 u74 74)⟩,⟨Z970,Z3906,Z970,Z970⟩,⟨(R Z1339 u74 74),(R Z4054 u29 29),(R Z1339 u74 74),(R Z1339 u74 74)⟩⟩,⟨⟨(R Z163 u2 2),(R u120 Z2053 120),(R Z163 u2 2),(R Z163 u2 2)⟩,⟨Z758,(R Z3258 u125 125),Z758,Z758⟩,⟨Z1108,Z3945,Z1108,Z1108⟩,⟨(R u95 Z1487 95),(R Z4113 u63 63),(R u95 Z1487 95),(R u95 Z1487 95)⟩⟩,⟨⟨(R u71 Z328 71),(R u121 Z2525 121),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R Z833 u25 25) u49 49) u145 145),Z3471,(R (R (R Z833 u25 25) u49 49) u145 145),(R (R (R Z833 u25 25) u49 49) u145 145)⟩,⟨Z1193,Z3980,Z1193,Z1193⟩,(R u95 Z1583 95)⟩,⟨⟨(R u42 (R u10 Z444 10) 42),(R u60 Z2655 60),(R u42 (R u10 Z444 10) 42),(R u42 (R u10 Z444 10) 42)⟩,⟨Z901,Z3810,Z901,Z901⟩,⟨(R u120 Z1226 120),Z4011,(R u120 Z1226 120),(R u120 Z1226 120)⟩,(R u95 Z1637 95)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u101 Z1933 101),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z644,(R u120 (R Z2907 u118 118) 120),Z644,Z644⟩,⟨(R (R Z995 u28 28) u148 148),Z3910,(R (R Z995 u28 28) u148 148),(R (R Z995 u28 28) u148 148)⟩,⟨(R (R (R (R (R Z1364 u25 25) u28 28) u31 31) u59 59) u155 155),(R (R Z4064 u29 29) u63 63),(R (R (R (R (R Z1364 u25 25) u28 28) u31 31) u59 59) u155 155),(R (R (R (R (R Z1364 u25 25) u28 28) u31 31) u59 59) u155 155)⟩⟩,⟨⟨Z185,(R (R (R Z2376 u106 106) u112 112) u126 126),Z185,Z185⟩,⟨(R u48 Z774 48),Z3321,(R u48 Z774 48),(R u48 Z774 48)⟩,⟨(R u7 Z1132 7),Z3955,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1529,(R Z4130 u63 63),Z1529,Z1529⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z2588 u98 98) u118 118),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z865,Z3644,Z865,Z865⟩,⟨(R Z1206 u56 56),Z3986,(R Z1206 u56 56),(R Z1206 u56 56)⟩,(R u95 Z1590 95)⟩,⟨⟨(R u42 (R u10 Z453 10) 42),(R u60 Z2667 60),(R u42 (R u10 Z453 10) 42),(R u42 (R u10 Z453 10) 42)⟩,⟨Z905,Z3866,Z905,Z905⟩,⟨(R u121 Z1270 121),(R Z4018 u29 29),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u42 (R u34 Z1726 34) 42)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u37 (R u7 Z1971 7) 37),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z699 u74 74),(R u120 (R Z2911 u118 118) 120),(R Z699 u74 74),(R Z699 u74 74)⟩,⟨Z1020,Z3929,Z1020,Z1020⟩,⟨Z1423,Z4069,Z1423,Z1423⟩⟩,⟨⟨Z290,(R u48 Z2389 48),Z290,Z290⟩,⟨Z779,Z3328,Z779,Z779⟩,⟨(R u95 (R u71 Z1163 71) 95),Z3962,(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨Z1537,(R Z4157 u63 63),Z1537,Z1537⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z2593 u98 98) u118 118),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z873,Z3665,Z873,Z873⟩,⟨(R u120 Z1217 120),Z3993,(R u120 Z1217 120),(R u120 Z1217 120)⟩,(R u95 Z1595 95)⟩,⟨⟨Z496,(R u120 Z2679 120),Z496,Z496⟩,⟨Z910,Z3897,Z910,Z910⟩,⟨Z1288,(R Z4033 u63 63),Z1288,Z1288⟩,Z1813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u101 Z1891 101),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z546,(R (R Z2748 u118 118) u125 125),Z546,Z546⟩,⟨Z926,Z3902,Z926,Z926⟩,⟨Z1336,(R Z4050 u29 29),Z1336,Z1336⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z2011,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u95 (R u71 Z739 71) 95),(R u121 Z2981 121),(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨(R Z1072 u69 69),Z3941,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R Z1443 u124 124),(R Z4102 u63 63),(R Z1443 u124 124),(R Z1443 u124 124)⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64) u176 176),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z798,Z3390,Z798,Z798⟩,⟨Z1183,Z3968,Z1183,Z1183⟩,(R u95 Z1580 95)⟩,⟨⟨(R u65 Z424 65),Z2644,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z892,Z3694,Z892,Z892⟩,⟨(R u120 Z1223 120),(R Z4001 u29 29),(R u120 Z1223 120),(R u120 Z1223 120)⟩,(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u101 Z1898 101),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z598 u74 74),(R (R (R Z2830 u53 53) u56 56) u63 63),(R Z598 u74 74),(R Z598 u74 74)⟩,⟨Z976,(R Z3907 u29 29),Z976,Z976⟩,⟨(R Z1340 u74 74),(R Z4055 u29 29),(R Z1340 u74 74),(R Z1340 u74 74)⟩⟩,⟨⟨Z181,(R u120 Z2056 120),Z181,Z181⟩,⟨(R u48 Z765 48),(R u120 Z3299 120),(R u48 Z765 48),(R u48 Z765 48)⟩,⟨(R Z1124 u118 118),Z3947,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R Z1498 u125 125),Z4121,(R Z1498 u125 125),(R Z1498 u125 125)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u121 Z2532 121),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u65 Z840 65),Z3545,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1194,Z3981,Z1194,Z1194⟩,(R u95 Z1586 95)⟩,⟨⟨(R u10 Z446 10),(R u60 Z2656 60),(R u10 Z446 10),(R u10 Z446 10)⟩,⟨Z902,Z3821,Z902,Z902⟩,⟨(R u120 Z1228 120),Z4012,(R u120 Z1228 120),(R u120 Z1228 120)⟩,(R u95 Z1638 95)⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),(R u101 Z1940 101),(R (R Z87 u74 74) u98 98),(R (R Z87 u74 74) u98 98)⟩,⟨(R Z651 u69 69),(R u120 (R Z2908 u118 118) 120),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R (R Z996 u28 28) u148 148),Z3918,(R (R Z996 u28 28) u148 148),(R (R Z996 u28 28) u148 148)⟩,⟨(R (R (R (R Z1365 u25 25) u28 28) u59 59) u155 155),Z4066,(R (R (R (R Z1365 u25 25) u28 28) u59 59) u155 155),(R (R (R (R Z1365 u25 25) u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z187,(R (R (R Z2378 u106 106) u112 112) u126 126),Z187,Z187⟩,⟨(R u48 Z776 48),Z3322,(R u48 Z776 48),(R u48 Z776 48)⟩,⟨(R u7 Z1135 7),(R Z3959 u63 63),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1531,(R Z4131 u63 63),Z1531,Z1531⟩⟩,⟨⟨(R u7 Z344 7),(R Z2589 u118 118),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z866,Z3645,Z866,Z866⟩,⟨Z1210,Z3987,Z1210,Z1210⟩,(R u95 Z1591 95)⟩,⟨⟨(R u42 (R u10 Z456 10) 42),(R u120 Z2674 120),(R u42 (R u10 Z456 10) 42),(R u42 (R u10 Z456 10) 42)⟩,⟨Z906,Z3868,Z906,Z906⟩,⟨(R u121 Z1271 121),Z4019,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u38 38)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u37 (R u7 Z1973 7) 37),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z701 u74 74),(R u121 Z2932 121),(R Z701 u74 74),(R Z701 u74 74)⟩,⟨Z1021,(R Z3937 u63 63),Z1021,Z1021⟩,⟨Z1431,Z4073,Z1431,Z1431⟩⟩,⟨⟨Z293,(R (R Z2408 u45 45) u63 63),Z293,Z293⟩,⟨Z787,Z3353,Z787,Z787⟩,⟨(R u95 (R u71 Z1169 71) 95),Z3963,(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨Z1538,(R Z4161 u63 63),Z1538,Z1538⟩⟩,⟨⟨(R u71 Z368 71),Z2594,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z875,Z3666,Z875,Z875⟩,⟨Z1219,Z3994,Z1219,Z1219⟩,(R u95 Z1597 95)⟩,⟨⟨Z499,(R u120 Z2680 120),Z499,Z499⟩,⟨Z917,Z3898,Z917,Z917⟩,⟨(R (R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58) u154 154),(R Z4034 u29 29),(R (R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58) u154 154)⟩,Z1849⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2480989 ok2480989)
