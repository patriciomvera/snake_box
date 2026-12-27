import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2456843 : Store4 := (node (node (node (node (node (lf 155653) (lf 12953526455) (lf 486444291670442020) (lf 109963377180726)) (node (lf 1204243) (lf 1614019) (lf 132507192107217) (lf 14362001487)) (node (lf 990879889489084556) (lf 909391) (lf 3211535) (lf 990879889489084556)) (node (lf 12282290339) (lf 53332555767837) (lf 14228185172) (lf 12282290339))) (node (node (lf 10000343173) (lf 1024065) (lf 130857387475110) (lf 117660227125306)) (node (lf 117108257235077) (lf 98531217785703672605851654) (lf 8523849851) (lf 123159664394326)) (node (lf 1318945) (lf 5839167571) (lf 3244349) (lf 1318945)) (node (lf 486413501586505740) (lf 121510330736797) (lf 10201096216) (lf 486413501586505740))) (node (node (lf 9731907717) (lf 69823216705583) (lf 7449976939) (lf 126456722931776)) (node (lf 118209782161559) (lf 468418346611146760) (lf 69827176546366) (lf 16913399932)) (node (lf 123705863954585) (lf 47834326425623) (lf 3342673) (lf 123705863954585)) (node (lf 1581229) (lf 140202699612375) (lf 10469531676) (lf 1581229))) (node (node (lf 1302673) (lf 140200551866543) (lf 139104396091597) (lf 16912449603)) (node (lf 7969822190145161576596) (lf 1053962173398220994) (lf 1157564758318907584) (lf 7969822190145161576596)) (node (lf 11476983971) (lf 119311307448473) (lf 3252619) (lf 11476983971)) (node (lf 303125) (lf 141302345441441) (lf 11543273516) (lf 303125)))) (node (node (node (lf 1106053) (lf 105565532897432) (lf 61029942616135) (lf 117659958689846)) (node (lf 1220629) (lf 55531042086981) (lf 9445818464107210014928) (lf 1966287)) (node (lf 4228128799) (lf 1958095) (lf 3326223) (lf 4228128799)) (node (lf 15503646887) (lf 105181121531399715726917660) (lf 15301927012) (lf 15503646887))) (node (node (lf 73735) (lf 1024045) (lf 7047274569) (lf 16107651130)) (node (lf 30238247673875) (lf 8486430125394151096454) (lf 8255266875) (lf 138552827412566)) (node (lf 53328528777241) (lf 5839151123) (lf 3178821) (lf 53328528777241)) (node (lf 7449468967) (lf 1826911) (lf 116558433779736) (lf 7449468967))) (node (node (lf 110511187435657) (lf 106115691405495) (lf 16040960235) (lf 13422362691)) (node (lf 6715326495144419672198) (lf 8560226109437932765320) (lf 140754603065534) (lf 6715326495144419672198)) (node (lf 123705863938201) (lf 51682885550102) (lf 3342685) (lf 123705863938201)) (node (lf 1581201) (lf 53332690051153) (lf 13892812828) (lf 1581201))) (node (node (lf 927837191354318982) (lf 7084410014100092207262) (lf 8855504637150434525356) (lf 13422420040)) (node (lf 87421711769747) (lf 6241755205) (lf 3219847) (lf 87421711769747)) (node (lf 6778298403) (lf 1008925627905540248) (lf 10201653272) (lf 6778298403)) (node (lf 30239992635415) (lf 9445746397715736690848) (lf 13892943916) (lf 30239992635415)))) (node (node (node (lf 1335431) (lf 12752216218) (lf 495453140528414758) (lf 138550679928886)) (node (lf 5704458261) (lf 117111478853765) (lf 811091) (lf 17047347326)) (node (lf 10805829783) (lf 53331750363153) (lf 3326231) (lf 10805829783)) (node (lf 1044936279761125512) (lf 139103053766869) (lf 16912539772) (lf 1044936279761125512))) (node (node (lf 1122439) (lf 35738356244535) (lf 15638257893) (lf 13087801408)) (node (lf 47832447049751) (lf 57729259987013) (lf 16980484317) (lf 16107962464)) (node (lf 53328528744465) (lf 46734814781461) (lf 3260743) (lf 53328528744465)) (node (lf 12819226795) (lf 53332690001951) (lf 126454038577176) (lf 12819226795))) (node (node (lf 95118293082253) (lf 106115691372719) (lf 59930565189677) (lf 14362001475)) (node (lf 17593863946248) (lf 876621) (lf 141304359002353) (lf 17593863946248)) (node (lf 106113677861009) (lf 118761685827734) (lf 3211625) (lf 106113677861009)) (node (lf 450611) (lf 53332622835744) (lf 125354795368476) (lf 450611))) (node (node (lf 2214731785) (lf 4362592289) (lf 13503516619794991923246) (lf 123158724870216)) (node (lf 981886983952621714) (lf 15906513101) (lf 3285391) (lf 981886983952621714)) (node (lf 10773348923200854310916) (lf 14832853147) (lf 12214255623) (lf 10773348923200854310916)) (node (lf 30239925518358) (lf 6778806307) (lf 125355869110316) (lf 30239925518358)))) (node (node (node (lf 1089541) (lf 483357) (lf 130857454854342) (lf 13087752250)) (node (lf 117108257235091) (lf 8412670172895966150788) (lf 2072805) (lf 126458065109076)) (node (lf 12819095707) (lf 132505178546321) (lf 3211559) (lf 12819095707)) (node (lf 129205167022243) (lf 123709890928797) (lf 94568200896536) (lf 129205167022243))) (node (node (lf 1122313) (lf 69823350956087) (lf 132506789388489) (lf 116561118134336)) (node (lf 100615582834835) (lf 468418346611163204) (lf 69827243663423) (lf 139653278580836)) (node (lf 88521357631641) (lf 46734747664404) (lf 3244363) (lf 88521357631641)) (node (lf 1433773) (lf 140202833862875) (lf 94568469331996) (lf 1433773))) (node (node (lf 918828891648401540) (lf 140200686117023) (lf 139104396091627) (lf 15301640259)) (node (lf 119309428007061) (lf 1925325) (lf 141304224686273) (lf 119309428007061)) (node (lf 8265006124671624741008) (lf 123709622509769) (lf 3244399) (lf 8265006124671624741008)) (node (lf 3691405347) (lf 123710025212065) (lf 139648446742556) (lf 3691405347))) (node (node (lf 10805715081) (lf 565315) (lf 132507192058031) (lf 138551887888456)) (node (lf 6241361941) (lf 14832738445) (lf 3178761) (lf 6241361941)) (node (lf 30239724199971) (lf 53332555817045) (lf 12886007872) (lf 30239724199971)) (node (lf 104465954168982) (lf 59930162274341) (lf 139649520484396) (lf 104465954168982))))) (node (node (node (node (lf 286725) (lf 106115288719513) (lf 486445941139210276) (lf 12214460470)) (node (lf 1543675923) (lf 1630403) (lf 16175194349) (lf 15033172047)) (node (lf 990878240020267148) (lf 1712335) (lf 3244303) (lf 990878240020267148)) (node (lf 15503515811) (lf 68725987057741) (lf 14362402902) (lf 15503515811))) (node (node (lf 13221601413) (lf 4362444829) (lf 1908841) (lf 123157785346106)) (node (lf 117108525670533) (lf 98531217821735768159698950) (lf 8523833451) (lf 125358687682646)) (node (lf 35736342749209) (lf 6107603027) (lf 3309885) (lf 35736342749209)) (node (lf 130303739076749) (lf 139103053717661) (lf 13087473688) (lf 130303739076749))) (node (node (lf 10268778629) (lf 69823216705567) (lf 8255283307) (lf 16107700288)) (node (lf 100615985488019) (lf 128107668906183) (lf 69827176415294) (lf 17047617662)) (node (lf 123708011454623) (lf 51682885648454) (lf 3195229) (lf 123708011454623)) (node (lf 1417361) (lf 8265145767599913156766) (lf 13087506460) (lf 1417361))) (node (node (lf 1433745) (lf 140200551866527) (lf 139104396091565) (lf 16913031292)) (node (lf 7969822186296669536392) (lf 5436448837) (lf 3162371) (lf 7969822186296669536392)) (node (lf 93469629776035) (lf 123709622395033) (lf 3187075) (lf 93469629776035)) (node (lf 3355738132) (lf 9445746397716005191888) (lf 13087637548) (lf 3355738132)))) (node (node (node (lf 1335429) (lf 1531963) (lf 61029808365639) (lf 123157516910646)) (node (lf 46730922074131) (lf 55531042021381) (lf 1007715) (lf 16912449615)) (node (lf 6375612447) (lf 1712209) (lf 3211543) (lf 6375612447)) (node (lf 1515687) (lf 105181121517887267174711324) (lf 15436144742) (lf 1515687))) (node (node (lf 188423) (lf 1024029) (lf 7047258185) (lf 138550948364346)) (node (lf 30238650343447) (lf 8486466157489704943750) (lf 8255135803) (lf 139652339056726)) (node (lf 53328528777233) (lf 1744981) (lf 3195205) (lf 53328528777233)) (node (lf 7449600047) (lf 53332690034775) (lf 117657945423896) (lf 7449600047))) (node (node (lf 13490069641) (lf 106115691405487) (lf 16040943787) (lf 13423370312)) (node (lf 1253401) (lf 8560262138234951729288) (lf 140754602934462) (lf 1253401)) (node (lf 106113677893777) (lf 122060287959238) (lf 3211615) (lf 106113677893777)) (node (lf 1974465) (lf 53332690051105) (lf 116558702215196) (lf 1974465))) (node (node (lf 1187857) (lf 9371810785588751483038) (lf 1957999) (lf 13893173320)) (node (lf 102815008792731) (lf 7315497029) (lf 3227907) (lf 102815008792731)) (node (lf 3020201989) (lf 1008925627771322520) (lf 10470088732) (lf 3020201989)) (node (lf 34638307581975) (lf 9445746396616225063072) (lf 116559775957036) (lf 34638307581975)))) (node (node (node (lf 1597587) (lf 12550750362) (lf 468430992672604198) (lf 139650191573046)) (node (lf 5704491029) (lf 117111747289221) (lf 811059) (lf 117661971955796)) (node (lf 12819112095) (lf 12396576851988690042896) (lf 3178785) (lf 12819112095)) (node (lf 102816082665643) (lf 121510733455517) (lf 17046683655) (lf 102816082665643))) (node (node (lf 1237127) (lf 69823350956091) (lf 132506789404873) (lf 109964048269376)) (node (lf 84022336846697872777953286) (lf 40136939708425) (lf 140754468831452) (lf 138553498501216)) (node (lf 53330676293657) (lf 51132995510293) (lf 3342663) (lf 53330676293657)) (node (lf 16040452267) (lf 69825498701855) (lf 16107372568) (lf 16040452267))) (node (node (lf 95118293049477) (lf 106115691372703) (lf 59930162339885) (lf 14362894422)) (node (lf 17593863929864) (lf 876635) (lf 141304359002337) (lf 17593863929864)) (node (lf 123705863905425) (lf 999917878962077846) (lf 3228009) (lf 123705863905425)) (node (lf 483379) (lf 53332488618016) (lf 126454307012636) (lf 483379))) (node (node (lf 5435957257) (lf 4362584096) (lf 132507192090855) (lf 125357748158536)) (node (lf 1286173) (lf 14832738501) (lf 3293443) (lf 1286173)) (node (lf 11611185315) (lf 14967070875) (lf 12214919222) (lf 11611185315)) (node (lf 34088551759894) (lf 1876069) (lf 126455380754476) (lf 34088551759894)))) (node (node (node (lf 2483101701) (lf 1024059) (lf 130857454854310) (lf 109963645616186)) (node (lf 117108525670547) (lf 1630279) (lf 2072789) (lf 16107864148)) (node (lf 14966579355) (lf 132506252353681) (lf 3227943) (lf 14966579355)) (node (lf 1053937981860438178) (lf 139103322218701) (lf 100065759117336) (lf 1053937981860438178))) (node (node (lf 40133852209157) (lf 69823350956079) (lf 15638241481) (lf 117660629778496)) (node (lf 118207768879251) (lf 360328107062231048) (lf 69827243532351) (lf 16108011622)) (node (lf 106113677910173) (lf 50583239688212) (lf 3260747) (lf 106113677910173)) (node (lf 1581231) (lf 123710025195679) (lf 100066027552796) (lf 1581231))) (node (node (lf 253969) (lf 105015911309487) (lf 132507057873069) (lf 15302418532)) (node (lf 119309428072601) (lf 1794243) (lf 141304224555201) (lf 119309428072601)) (node (lf 2617548835) (lf 123709622509721) (lf 3285391) (lf 2617548835)) (node (lf 3691405331) (lf 123709890961617) (lf 100067101294636) (lf 3691405331))) (node (node (lf 1319057) (lf 581699) (lf 140203907735727) (lf 139651399532616)) (node (lf 121506572230805) (lf 663631) (lf 3211529) (lf 121506572230805)) (node (lf 56628540137507) (lf 68725987057755) (lf 13422362631) (lf 56628540137507)) (node (lf 101167352037526) (lf 486445941139456068) (lf 102266795671606) (lf 101167352037526))))) (node (node (node (node (lf 286739) (lf 12416639129) (lf 1062977070777794724) (lf 13893025846)) (node (lf 10403111059) (lf 1613893) (lf 16175177961) (lf 15301640271)) (node (lf 990879889489035404) (lf 1695943) (lf 3260687) (lf 990879889489035404)) (node (lf 12282355879) (lf 53332555702301) (lf 15033171975) (lf 12282355879))) (node (node (lf 11074183301) (lf 8389140525) (lf 7047274597) (lf 125356808634426)) (node (lf 954848892909928580) (lf 127008023060679) (lf 8523833435) (lf 126458199326806)) (node (lf 53330676293663) (lf 5704933395) (lf 3326269) (lf 53330676293663)) (node (lf 1062944631225090188) (lf 139103053652125) (lf 109961363914776) (lf 1062944631225090188))) (node (node (lf 13490004101) (lf 69823216672815) (lf 7449960547) (lf 138551351017536)) (node (lf 118209782145171) (lf 128107668906181) (lf 69826371108926) (lf 139654889193596)) (node (lf 88521223381137) (lf 51682885648406) (lf 3244381) (lf 88521223381137)) (node (lf 1974445) (lf 9371954918371161129118) (lf 109961632350236) (lf 1974445))) (node (node (lf 1302663) (lf 140200551833775) (lf 132507057627309) (lf 17046683715)) (node (lf 7969822190145161576584) (lf 6241787981) (lf 3187075) (lf 7969822190145161576584)) (node (lf 1351717) (lf 1008925627905638600) (lf 3219847) (lf 1351717)) (node (lf 1499191) (lf 9445746397716005191840) (lf 109962706092076) (lf 1499191)))) (node (node (node (lf 1597573) (lf 105015911211163) (lf 61029808136231) (lf 125356540198966)) (node (lf 5704425491) (lf 97926681079912863791333380) (lf 1007699) (lf 16913129596)) (node (lf 6375596055) (lf 53331750395977) (lf 3227927) (lf 6375596055)) (node (lf 1368201) (lf 139103322218715) (lf 1966215) (lf 1368201))) (node (node (lf 319495) (lf 11658900736126495326236) (lf 1621353597059760200) (lf 139650460008506)) (node (lf 47832447000599) (lf 1646665) (lf 2072701) (lf 125359358771296)) (node (lf 53330676293661) (lf 51132995625029) (lf 3211591) (lf 53330676293661)) (node (lf 1564847) (lf 69825498701915) (lf 123155503644696) (lf 1564847))) (node (node (lf 13490135177) (lf 106115691405471) (lf 130857723322538) (lf 14227767363)) (node (lf 17593863946260) (lf 8560262142083443769480) (lf 1153061708313116862) (lf 17593863946260)) (node (lf 123705863938193) (lf 999917878962077846) (lf 3244383) (lf 123705863938193)) (node (lf 1974417) (lf 53332622934096) (lf 117658213859356) (lf 1974417))) (node (node (lf 2214731789) (lf 9371810785588483047582) (lf 69826438324327) (lf 116561655005256)) (node (lf 102814874558611) (lf 7315628109) (lf 3252619) (lf 102814874558611)) (node (lf 6778363941) (lf 1794139) (lf 11543085063) (lf 6778363941)) (node (lf 34088551858214) (lf 6913040483) (lf 117659287601196) (lf 34088551858214)))) (node (node (node (lf 1597603) (lf 532539) (lf 131407277777095) (lf 105565599039546)) (node (lf 5704425477) (lf 8412670172896167502018) (lf 679987) (lf 123159530176596)) (node (lf 14966595743) (lf 132506252353741) (lf 3227941) (lf 14966595743)) (node (lf 102815948431523) (lf 139103053766813) (lf 17046757502) (lf 102815948431523))) (node (node (lf 1368199) (lf 35738356211759) (lf 16175145191) (lf 12885549120)) (node (lf 84023517438318590189256710) (lf 57729796874311) (lf 2089087) (lf 139653010145376)) (node (lf 53330676293649) (lf 50583239802948) (lf 3162443) (lf 53330676293649)) (node (lf 12819226791) (lf 105784551419033653416149022) (lf 138548666662936) (lf 12819226791))) (node (node (lf 112710479093893) (lf 140200686117047) (lf 13429720636300764741676) (lf 15033172035)) (node (lf 119307280507029) (lf 12175328519692063703106) (lf 141304358904033) (lf 119307280507029)) (node (lf 123708011454617) (lf 122060220711062) (lf 3178861) (lf 123708011454617)) (node (lf 417827) (lf 123710025212121) (lf 16107405340) (lf 417827))) (node (node (lf 5436088337) (lf 17248559295) (lf 140203907735787) (lf 126457259802696)) (node (lf 2214830101) (lf 15906480325) (lf 3326211) (lf 2214830101)) (node (lf 11611185285) (lf 122060556427418) (lf 12483354682) (lf 11611185285)) (node (lf 855785096552431766) (lf 55531981545509) (lf 16107536428) (lf 855785096552431766)))) (node (node (node (lf 4630585349) (lf 532525) (lf 1071984270166769830) (lf 12482895930)) (node (lf 86321931657349) (lf 56630687899719) (lf 1876181) (lf 138552693194836)) (node (lf 12819095703) (lf 8265082710607389065360) (lf 3309863) (lf 12819095703)) (node (lf 1417261) (lf 123709890863261) (lf 102264782405656) (lf 1417261))) (node (node (lf 9739988966106397196292) (lf 69823350956063) (lf 16175145161) (lf 123158187999296)) (node (lf 100615985504407) (lf 468414498119122952) (lf 69826438225983) (lf 138553901154406)) (node (lf 123705863954589) (lf 990910679573102740) (lf 3342667) (lf 123705863954589)) (node (lf 1974447) (lf 140202833862871) (lf 102265050841116) (lf 1974447))) (node (node (lf 385055) (lf 105015911309471) (lf 139104127639725) (lf 15436636262)) (node (lf 6789122479188201341064) (lf 1925315) (lf 141303419248833) (lf 6789122479188201341064)) (node (lf 6644080675) (lf 119311441666201) (lf 3309935) (lf 6644080675)) (node (lf 3959840787) (lf 141302345474265) (lf 102266124582956) (lf 3959840787))) (node (node (lf 14027071633) (lf 680003) (lf 9372026984762365821102) (lf 14227767375)) (node (lf 720662262378037388) (lf 647239) (lf 3326217) (lf 720662262378037388)) (node (lf 56628540203047) (lf 53332555767885) (lf 13422878792) (lf 56628540203047)) (node (lf 855785096552431766) (lf 486445941139456036) (lf 105565330604086) (lf 855785096552431766))))) (node (node (node (node (lf 9518817198302440767492) (lf 12953526425) (lf 1892455) (lf 116560447045686)) (node (lf 84672462880915) (lf 55531042054213) (lf 16175177937) (lf 1966159)) (node (lf 2214846487) (lf 1827023) (lf 3293455) (lf 2214846487)) (node (lf 15503581351) (lf 68725987057693) (lf 15033491552) (lf 15503581351))) (node (node (lf 7231862348606289805445) (lf 368669) (lf 57731273498697) (lf 126456320278586)) (node (lf 1237015) (lf 7896134315035445444742) (lf 8523833403) (lf 16107880534)) (node (lf 35736342732825) (lf 6107619411) (lf 3350935) (lf 35736342732825)) (node (lf 1433647) (lf 9298167940976811344076) (lf 10201194520) (lf 1433647))) (node (node (lf 10268844169) (lf 69823216672799) (lf 7449960491) (lf 139650862661696)) (node (lf 118209782210711) (lf 7969930299079227113608) (lf 140754603065566) (lf 118209782210711)) (node (lf 106113677893785) (lf 47834259308566) (lf 3277149) (lf 106113677893785)) (node (lf 16174653585) (lf 1843297) (lf 10469629980) (lf 16174653585))) (node (node (lf 1695903) (lf 140200551833759) (lf 139104127393965) (lf 17047249022)) (node (lf 7969822190145161560200) (lf 7315529805) (lf 3195139) (lf 7969822190145161560200)) (node (lf 3020202019) (lf 977398781112287384) (lf 10200743943) (lf 3020202019)) (node (lf 34638307680279) (lf 9445746397716005126304) (lf 11543371820) (lf 34638307680279)))) (node (node (node (lf 1204359) (lf 12752216234) (lf 495453140528414790) (lf 16107618358)) (node (lf 46731190542357) (lf 112713432342661) (lf 1007667) (lf 17046683727)) (node (lf 10805829787) (lf 53331750395921) (lf 3277079) (lf 10805829787)) (node (lf 12416508041) (lf 123709890977949) (lf 16912449543) (lf 12416508041))) (node (node (lf 581639) (lf 1564735) (lf 132506789404901) (lf 12885450816)) (node (lf 47832446984211) (lf 44535120453701) (lf 68727664902236) (lf 126458870415456)) (node (lf 35736342700049) (lf 51132995624981) (lf 3227975) (lf 35736342700049)) (node (lf 11745452199) (lf 69825498701911) (lf 125354526933016) (lf 11745452199))) (node (node (lf 86321394720901) (lf 140200686117051) (lf 1941613) (lf 14228676692)) (node (lf 13745371906056) (lf 8560262142083443753096) (lf 140203706269886) (lf 13745371906056)) (node (lf 123708011454621) (lf 122060287959190) (lf 3318163) (lf 123708011454621)) (node (lf 16174817425) (lf 53332622934048) (lf 123155772080156) (lf 16174817425))) (node (node (lf 5435957261) (lf 1581121) (lf 69826438291503) (lf 117661166649416)) (node (lf 120409073885339) (lf 14027432133) (lf 3260675) (lf 120409073885339)) (node (lf 6778298373) (lf 6376104027) (lf 11543830572) (lf 6778298373)) (node (lf 34088551858198) (lf 7181475939) (lf 123156845821996) (lf 34088551858198)))) (node (node (node (lf 873787397950718084) (lf 483373) (lf 131407143297191) (lf 12482797626)) (node (lf 86321931657363) (lf 8412634141899923931268) (lf 67076786634802) (lf 125358553464916)) (node (lf 10671579287) (lf 132506252353737) (lf 3309861) (lf 10671579287)) (node (lf 129205167038635) (lf 139103322218709) (lf 85772107743256) (lf 129205167038635))) (node (node (lf 1630343) (lf 35738356211743) (lf 15638257865) (lf 13893107776)) (node (lf 84023517546408279781031942) (lf 44535120437257) (lf 69827243663455) (lf 16107995236)) (node (lf 87045020344130017658339344) (lf 50583239802900) (lf 3195211) (lf 87045020344130017658339344)) (node (lf 16040583343) (lf 123710025195735) (lf 139648178307096) (lf 16040583343))) (node (node (lf 112711552966797) (lf 140200686117039) (lf 13429788191944845393964) (lf 15033983072)) (node (lf 119307817394327) (lf 1679555) (lf 141304224686305) (lf 119307817394327)) (node (lf 123708011454609) (lf 119311441764505) (lf 3211631) (lf 123708011454609)) (node (lf 417811) (lf 123710025212113) (lf 138548935098396) (lf 417811))) (node (node (lf 10805715085) (lf 1153027620231119008) (lf 140203907735783) (lf 16107765832)) (node (lf 6241394717) (lf 13758931085) (lf 3350935) (lf 6241394717)) (node (lf 1368103) (lf 1810525) (lf 12885426183) (lf 1368103)) (node (lf 104465954168998) (lf 57731139018789) (lf 138550008840236) (lf 104465954168998)))) (node (node (node (lf 4630814725) (lf 532509) (lf 127558852591782) (lf 116560715481146)) (node (lf 117108525703317) (lf 98530627489893313900199942) (lf 16913301716) (lf 139652204838996)) (node (lf 14966841503) (lf 8855378520966094717072) (lf 3326247) (lf 14966841503)) (node (lf 7315234859) (lf 139103322218653) (lf 105563317338136) (lf 7315234859))) (node (node (lf 9740205138888510980100) (lf 69823216705591) (lf 1925227) (lf 125357211287616)) (node (lf 118208171548823) (lf 468418346611163144) (lf 69827176546398) (lf 139653412798566)) (node (lf 106113677910169) (lf 1761367) (lf 3178833) (lf 106113677910169)) (node (lf 16174817455) (lf 140202833862815) (lf 105563585773596) (lf 16174817455))) (node (node (lf 9961593105864873607174) (lf 140200551866551) (lf 139104396091621) (lf 1966275)) (node (lf 7969714099905612644488) (lf 1925339) (lf 1157564759124345056) (lf 7969714099905612644488)) (node (lf 3615787041520735256611) (lf 123709622493337) (lf 3342703) (lf 3615787041520735256611)) (node (lf 417829) (lf 123709622460577) (lf 105564659515436) (lf 417829))) (node (node (lf 1712273) (lf 811075) (lf 132507192107241) (lf 14228774996)) (node (lf 990879889489084564) (lf 778319) (lf 3162383) (lf 990879889489084564)) (node (lf 10847144907794593103878) (lf 68725987057749) (lf 14227767303) (lf 10847144907794593103878)) (node (lf 104465886920854) (lf 468429893160960036) (lf 13087719478) (lf 104465886920854))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b1e1a2849503dd 0x1b2605883b1046e 0x1b2e1ca83a505c1 0x132216ec2dd002d) (w 0x4f403446cd88f6 0x13dc27a46cf829a 0x158429c44f5800e 0x1b4600382d509d6)) (q (w 0x1b4e030806304d1 0x7ba36ac1d103c5 0x13b427546d7814e 0x159428046d9800e) (w 0x1b6e003805f09ce 0x186c25484ab05a9 0x17c035806904c6 0x13a427685010a72))) (q (q (w 0xa2400384e709d6 0x15ec1fe83fb02de 0x15f433586690c92 0x13942aa84568953) (w 0x1c19a84e305da 0x115e0b6816f07f2 0x24c25986cb0b89 0x113c221845703c6)) (q (w 0x2c40be817b0952 0x7bc0f68497015e 0x192c324857b0642 0xfb411784ad0cd6) (w 0xd52221c1d1084a 0x744221866f0dae 0x192c154847508f6 0x126c336857d0cd6)))) (q (q (q (w 0x131c23b8675045e 0x110e26584990ce6 0x97c31982150c35 0x132c221860104aa) (w 0x110c10d86788887 0x50c0ab806888af 0x93c11086328287 0x19e422b861b0996)) (q (w 0x13dc28444438886 0x3ac108445780be 0x13fc2b184f88953 0x1a2255c05f007e) (w 0x62420f44e582a6 0x45c04280c889d3 0xe0409683ce810b 0x14042b285368193))) (q (q (w 0x5a096c05f05aa 0x1a2275c6190aea 0xffa276c5810cfe 0xb3227bc3ed084a) (w 0x193c00b4509862e 0x15ee1c0833a8aeb 0x18061b0809901c5 0x18662ef81cb0be9)) (q (w 0x704324c1c50c85 0xce230cc6190c9f 0x6ec034466b8642 0x1b2e12881f48ce7) (w 0x1b5e0d6811300d1 0x1b2a36ec18103e9 0x93403446cb830a 0x1b860e881ec8dbf))))) (q (q (q (q (w 0x5c14082830595 0x1b960c081fa8dc7 0xd42373c4f70c7d 0x156c29846e9854a) (w 0x1bae23b84c88a63 0x1a2376c1890321 0x8bc10846ef8362 0x87411085f68de3)) (q (w 0x1bd611085b48de7 0x1a237bc18500d1 0x177212bc25704b2 0xfaa12cc21d042a) (w 0xe7c0a4831706c6 0x61412d81f48df3 0x1bf612f81f88df7 0x84410981130ddd))) (q (q (w 0x130a37fc10f0ddf 0x92c36f4701875e 0x1c0e12e81f88dbf 0x132a382c1950425) (w 0x1c262698707877a 0x1c2e130826300d1 0x83a386c4370c81 0x14dc16a470f84b6)) (q (w 0x1c4e07680868e23 0x1c3a38ac2a506a9 0x974108470f8326 0x1c3c034871781d6) (w 0x130a38dc0510e33 0x1cc15c471d891e 0xc841a2471f857a 0x46c1b983c48e43)))) (q (q (q (w 0x110422283fa86e7 0x1c9603882728e47 0x11f40db81b3041d 0x10dc15341b38892) (w 0x159427344498556 0x5f40bd86da8e4f 0x1ca60f781ed015e 0x1a2395c3ed07f9)) (q (w 0x106a0e7c1cf037e 0x6f4034472d8312 0x1cc61db834a8e5f 0x1cce23a84590911) (w 0x45439ac07b00d1 0x1ce612482108e6f 0x1cee015802d03e1 0x139239ec0c103f5))) (q (q (w 0x65c0d244e58282 0xb54278853a8e7f 0x1ad426b86c289e3 0x1d060c081f68a77) (w 0x7e23a1c09103c5 0xce23a2c0c1040a 0x8bc0fb47478122 0x1d2e143833a8e93)) (q (w 0x1d361ff84910671 0xd423a7c1330199 0xfb41fd47518182 0x1d5619083348ea7) (w 0x7ea29cc53905a9 0x8bc0fc4757818a 0x1d6e19083368eb3 0x13da3aec18903ed)))))) (q (q (q (q (q (w 0xfb4207475f82da 0x1406280805e8ec3 0xd523b1c0ad03dd 0x125419b47658752) (w 0xa1c3a9476783c6 0x2ac05486da8ea7 0x1dae24683368ed3 0xcda3b6c2a50831)) (q (w 0xa1c19c476f86fe 0x1dce04880d28ee3 0x1dd6034811303f1 0x1dd63ba818503f5) (w 0x7c23bbc311057d 0x14f416a477983a2 0x1dee11086468a7b 0x1062365c2010d95))) (q (q (w 0x138c003477d88ee 0x51408244e38ac6 0x1c6e38c871b0eff 0x130a3bfc0510efd) (w 0xeac1a147818942 0x10cc20d43ab864e 0x11e420d478388ee 0x6540b14187830e)) (q (w 0x29c1d4834e88f3 0x1e1e19083468f0b 0xb823c4c0930eb5 0xa741a3478b8cbe) (w 0x304072478d8642 0x99413380688f1f 0x19ce0e4867284cf 0x946129825100d1)))) (q (q (q (w 0x7da3c8c0a70689 0x2f437b4793830a 0x186237bc1f903ee 0xcc41ff47958452) (w 0x5d40d243318922 0xa941a5479780a6 0x95c23d84cc8f33 0x50e1ec81570286)) (q (w 0x3f20abc2810531 0xebc310425780a2 0x141214cc6230c5a 0xa941a943d98ab6) (w 0x13360cb820e86a7 0x4dc27f85630a25 0xabc1a1413780be 0x12a40e742af879a))) (q (q (w 0xcc419a424f849e 0x144e04887668a0b 0x1e6e019803503e9 0xd40ff479d80d2) (w 0x31c0fc479f8066 0x1e861d4834a818f 0x11c429b85650aad 0x70c034453785aa)) (q (w 0x1e960ca820e8f47 0x8423d3c193041d 0xd641f147a981da 0x11523d5c3bd062e) (w 0xb5429a85630aaa 0x115625084ae85ab 0x1b5a29ac49307f9 0xdfc3b3407b80f6))))) (q (q (q (q (w 0x1b5e14382b88aab 0x1a257c37f095d 0x1c9c28544e789ce 0xf6402f4727800e) (w 0xd123d6c50f07b3 0x2123d7c321015a 0xc1c1b940858066 0xaa614182a886e7)) (q (w 0xaaa153c283054d 0xc1c1e142ab8506 0x11f6184847c8787 0xa5214bc281052d) (w 0xc1c1e242958502 0xc76181831c878b 0x1cda181c303063d 0x10d40c34307860e))) (q (q (w 0x2d601580b4830f 0xa7a05bc02b016d 0xbc150429f805e 0xa8e01782a28543) (w 0xfa01ec0290079 0xbfc1da403f8052 0xed61808470863f 0xc4a146c2790519)) (q (w 0xb40bf431385f6 0x2ce01580b282ff 0x1caa224c2830891 0x13443994471884a) (w 0x1cce22e873e8e57 0x1bfa255c0290955 0xc240d9406780ce 0xc2618085368367)))) (q (q (q (w 0x1da20a1c4dd0285 0x81437b45378056 0x13be27780068def 0x17a003c4f3000d) (w 0x13fc02f44f38a06 0x17e283805e89ff 0x14aa27fc56309fd 0x15942a145038aca)) (q (w 0x139e2b284e68a0f 0x14ba295c5650e21 0x1584286452f8ac2 0x14562b085148a1b) (w 0x154a28dc5610a35 0x156c27745438ac2 0x1e2a7800689df 0x13f202fc54f00bd))) (q (q (w 0x149c28844fd8a4e 0x147e293851e8a23 0x5a292c5270a49 0xb5c00b42818502) (w 0xa0e141801685af 0x5a16dc2db002d 0x178c00b45278c96 0x154e33380168a9f)) (q (w 0x5a2adc65b002d 0x197400b45618b86 0x159632980168ac7 0x5a2e1c631002d) (w 0x168c00b45e38bfe 0x17fe33180168b47 0x5a318c657002d 0x4c17040178cbe))))))) (q (q (q (q (q (q (w 0x3600682e08027 0xa7a00ac01505c1 0x9ec150429f84f6 0xa8e13d82a28543) (w 0xa8214fc2fd053d 0xbf415142a185fa 0xaa618282a88547 0xaaa153c305054d)) (q (w 0xdc14142ab860a 0xb8618284488507 0x153a182c57d0a4d 0x16542a944498ade) (w 0x153e2c4855a8a4f 0x158a2a9c56b0ac1 0x160c2b2455b8b16 0x158e2c085748ac3))) (q (q (w 0x178a2b2c5790b85 0x15a42d1456b8ae6 0x15d62c885fe8ad3 0x5a2bec5870c61) (w 0x19403340178b1a 0x65c009856480cb 0x65c0068637032a 0x4c2b140678c6e)) (q (w 0x160e0e881ee8b03 0x1b622c4c25f041d 0x58a2d1c1d503ae 0x170e0ca81730302) (w 0x178e0e181b90f39 0x29c06f818f01c1 0x1b6a0c7c17703e2 0x5a432a86830b0a)))) (q (q (q (w 0x542c045ff8d5a 0x5400985528b03 0x4c00a84488c63 0x17c2ae83b48c97) (w 0x4c00685648ca7 0xc9419b4657802a 0x192e006864a8cb7 0x19762f485f508c2)) (q (w 0x197e1d683b30259 0xa82331c4630965 0x1b6e27986678a5e 0x14f61bc837d0a79) (w 0x129c38046ff89ea 0x34009856a8e23 0x1c02302c605002a 0x13ca39bc4a70466))) (q (q (w 0x2da39fc23b047a 0x11ac20c47698766 0xa4067479d8536 0x3431840298056) (w 0x195e31b86568c63 0xcda2c0c00d0b01 0x130a3d8c32306f2 0x9fc24b47b38466)) (q (w 0xbfc25f47b584fa 0x42c26147b78602 0x1c9c05b41098212 0x1c9e19083250217) (w 0xcda3dcc3af016d 0x3323ddc32306de 0xc7a091c123021a 0xce22a5c4e70a96))))) (q (q (q (q (w 0x1ac23dec27d04f2 0xe223dfc4db09b2 0xce23e0c4f10a8e 0xf423e1c33705d2) (w 0x148a3e2c2fb05fe 0xb8c19d4523800e 0x134435847c785ca 0x14ee29d87c989a6)) (q (w 0x1f023e5c379079d 0x1eec19b87c18f86 0x91c12285008f77 0x1f3e05381f88f9b) (w 0x118c23386890f15 0x195c23086428f17 0x160633f85808fa3 0x15d233fc3a90985))) (q (q (w 0x1a3400a800d0026 0x1f4e02980268d1b 0x15c23eac35907c9 0x9e419a45718e76) (w 0xbfc1e647d784fa 0x9540fc47d985f6 0x1f561de87d484ab 0x1f6e29c83f10db1)) (q (w 0x104a3eec475098d 0x11b420747df8922 0x77419284968fc3 0x41c08683ce83bb) (w 0x4361928338820f 0x19aa3f1c46b097d 0x1e7425f47e58112 0xebc25f479d8686)))) (q (q (q (w 0x1fa6235840e8fcf 0x139a3f5c2390985 0xb3a0ecc1d903b6 0x14bc29c41db862e) (w 0x7ba3f7c29f0fdb 0x1cba3f8c1d10472 0x5840cd472f839a 0x1ea43d2857482c3)) (q (w 0x1fce0b781e28337 0x2920b0c1af02c1 0x29607280e3028a 0x8b20d7c7e9098d) (w 0xebc1e645238a46 0x1fd614e840e8fd3 0xd123fbc29b0691 0x1fe60568763092a))) (q (q (w 0x7b23fdc4a50259 0xc841a147fd8e3a 0x1fee25187fa8fff 0x2ca400c2a10755) (w 0x940c848038106 0x2443b740258042 0x168c24b48058642 0x6be1d481ae900f)) (q (w 0xb22404c29d0691 0x1f7c1a1404b8096 0x1cc03883d09017 0x131c08f84c8901b) (w 0x1354263480f88ee 0xbe402c4811877a 0x185202cc0ff01fa 0x4ec03442f98442)))))) (q (q (q (q (q (w 0x18540e586288277 0x1cb6211872c9027 0x1db240ac4730835 0x52c09d476d88e6) (w 0x205e0b486d88277 0x1df2375c4d10dd5 0x4443974819886a 0x206e10280e701c6)) (q (w 0x73a376c2050dd9 0xddc259480f901e 0x3041ab8350903b 0x7f605e81fc903f) (w 0x7240dd825100d2 0xfbc3ed4821840e 0x208e0c481fa8fb7 0xfee19c849107f5))) (q (q (w 0x58e0d881b502c5 0x2096246867f06e9 0x18c2087c10f0e69 0x87c32245c98b92) (w 0x6b43d146318456 0x38401080e48e6b 0x1e8e1d984c28043 0x1072413c7cd0a02)) (q (w 0xbd40ab482988d6 0x20ae1c083ce82af 0x11be11d846f0981 0x72403481170e71) (w 0x9240fc81f7030a 0x86c10b85f6822f 0x20be18c82c8905b 0x9960c2826503ed)))) (q (q (q (w 0x20c6019803503f5 0x1324263811f0785 0x13e02780fc9067 0x167a41ac4a1097d) (w 0xd5241bc5b50442 0x4740fb4839823e 0x12341a1411d83f6 0xf4a41dc3af0e02)) (q (w 0xd5241ec311026a 0x6ec09d483f818a 0x96c0fb413b84ee 0x31c0344841830a) (w 0xdc15340c784a2 0x210e218841e854f 0x4ee09d81c904a1 0x1fbe1d783ad0fdd))) (q (q (w 0xb0e1aa82c3069d 0x149a422c24903ed 0x211e34880150026 0xffa424c1970425) (w 0x212e1f68427050e 0x9b2426c21d0bf1 0x34423484f8362 0xdc15446918d22)) (q (w 0xaae01b82aa8553 0x192a170c03705c1 0x1364331464b8bd2 0x1e2e22e878a908f) (w 0x1923b6c4330ed9 0x1e2c32e406580c2 0x109e21387528cbb 0x1c9a3a9c8310ee9))))) (q (q (q (q (w 0x134440747278056 0x4ee100813a8eeb 0x1fba08bc201022d 0xbfc32f47ef85fe) (w 0x1eee17f87ba8cbf 0x1fba393c27d0e4d 0x1ef43dd47ef84f6 0x203e07783748f77)) (q (w 0x65c22d84730899 0x214e077810290a3 0x116e232845b0d19 0x1196109811f109d) (w 0x12a223cc17308f1 0x3bc108484f849a 0x130c0d584be90ab 0x215e22c84b28357))) (q (q (w 0x2166215828707f5 0x196a3f7c7ef081d 0x24419b408b8116 0x2176077870490b7) (w 0x217e00480110609 0x2186233845d0029 0x58c0db81a30899 0x84c08c871904da)) (q (w 0x14400a86df0e16 0x654008885d00ae 0x68e09986f482c7 0x9ca431c1d10ec5) (w 0x128438041a38346 0x1c1408c873490cb 0x1e92382c7a50022 0x8842fe416382c6)))) (q (q (q (w 0x58c0b981a48e6b 0x116c3604163832a 0x58e42e816310c2 0x7b20b9c7850985) (w 0x3ac02c41a58926 0x1c14008800b00d2 0x47442080688017 0x116e0b6847080b3)) (q (w 0x1e160e8823903d9 0x18da2f4c21d0bd1 0x71434485e90396 0xa1c20145e98d12) (w 0x1a261a084128c6f 0xffa42ec13508ad 0x1c7424581e30666 0x1d3a430c3af0e02))) (q (q (w 0xe7c25948678122 0x21ae053834890d3 0x1c820afc3f102bd 0x3d41e7486d875e) (w 0x2bc27340f581f2 0x21be029810281f3 0xb02438c29d0685 0x13d4299407180e2)) (q (w 0x21d6049833690e7 0x1a3243bc2870e8d 0x1a742eb83a10726 0xf3c17283d090f3) (w 0x17dc42886c085cb 0x1384259487b8d7a 0xb7c1c8887889c3 0x21f614d82bc8723)))))))) (q (q (q (q (q (q (q (w 0x13a243fc38f101d 0x1b12440c437054a 0x8842df477b8ef6 0xcf2318c6310bae) (w 0x177a441c0a30526 0x221637986450452 0x3f4082837101e1 0x1cd639a861081e3)) (q (w 0x1af4443c2210c81 0x1b3e2f486ce9113 0x1b7a034c5e900d1 0x17a438c46df8bd2) (w 0x1bbe2f486ee8e33 0x73a272c5e909c9 0x17a438d41cf8bd2 0x1d4e2f487528e37))) (q (q (w 0x93a37bc5e90ded 0x17a40a1424f8bd2 0x1c2e2f4870a8287 0x1ea133c5e904cd) (w 0x17a4128407b8bd2 0x562f4801484a3 0x4a2f1c5e90bc5 0x17a400640138bd2)) (q (w 0x1cbe2f4872e801b 0x206a3bac5e90ee9 0x17a409d481b8bd2 0x31e2f480c68277) (w 0x208208bc5e9022d 0x17a408748218bd2 0x1c162f48704821f 0x19ca0b1c5e902c5)))) (q (q (q (w 0x17a400546738bd2 0x1662f480588017 0x17a60bb822f03e9 0x1f4632184590fa1) (w 0x1222445c0150609 0x223618b84770866 0x220a408c4771021 0x342ad48838742)) (q (w 0x15f2447c013002a 0x2246009800d002a 0x3400980150ac1 0x22561ac83e89127) (w 0x40c088807702b1 0x614034411181fe 0x226612f81fe912f 0x226e35b842b0ced))) (q (q (w 0x211244ec1290b7d 0xd61008117006a 0x45e30a82190b7d 0x18161ca83a50c09) (w 0x211631c82150c3d 0x1a7244fc21509d5 0x228e31c88a18442 0x16f2452c2150c55)) (q (w 0x45c453c21f042a 0x22ae45286449153 0xbe6455821b05f1 0xb8621082e10835) (w 0x1592455c4d3098d 0xa6c41448ad812e 0x1ec010482982ee 0x208e10288228043))))) (q (q (q (q (w 0x1a2457c14501cd 0x12445748b18092 0x20c413386f68093 0x22be03f84888def) (w 0x3400980150a9d 0x22d60a280689167 0x1f4a45bc0130ad1 0x1a23e9c043013a)) (q (w 0x4fc03440bf817e 0xbcc1d3413f82a2 0xbce0c4882082a3 0x7d2078c05101e1) (w 0x22da1d3c2050312 0x190a410c00d002a 0x1c7c01e48b78e5e 0xdcc41f471f857a))) (q (q (w 0x1d4a062c0c5010e 0x5143a9483f81b6 0xa5245dc0db1173 0x22f60828027074a) (w 0x158a45fc0b90e25 0x1582460c097013a 0x15d2461c097013a 0x22e2462c097013a)) (q (w 0x10d420f48c781ae 0x4941e748c98312 0xa1c282874a9197 0xe9402a81048a0b) (w 0x233604f88c080ab 0x233e2f687370bb9 0x20fa43cc87b10f1 0x21e43bf810501ae)))) (q (q (q (w 0x22fc0b1857500a6 0x1bcc110821d013e 0x20fe07984071146 0x18aa43cc0530ac5) (w 0x16f243dc6a90e6e 0x14e22dec5cd0e6e 0x1c043d887c30946 0xc8409282711006)) (q (w 0x125c0eb80b2917f 0x1f9c3808445047a 0xb941bc852b0946 0x14bc28888bf079e) (w 0xd0c150852d0a66 0x179c1d783210e42 0x2ce10e85ed0bc2 0x129415082e30fd9))) (q (q (w 0x20ec3aa83cd0946 0x1942171c3af0e02 0x1382288c27b1076 0xbf436d48bf88ce) (w 0x23461d787fe8db7 0x157c1c582d30769 0x62439e42d38a92 0x4740344549840a)) (q (w 0x6e40e1841f006e 0xd9415684370166 0x101c0f280cb0656 0x158a01bc2050312) (w 0x10dc05c86ed02ea 0x17ac23c81fb009a 0x8140c4884506ca 0x2cc24d883e8167)))))) (q (q (q (q (q (w 0xbe223cc21d0a92 0xdc05984790936 0x1c6201bc549043a 0x18b42fc80b38386) (w 0x85410e80370b2a 0x6243a48700806f 0x12343c881fa88f3 0x70c02c454988f2)) (q (w 0x87445485b91062 0x1bb61028189043e 0x2cc2f74037806e 0x8743c8c6230e93) (w 0x1bb401b8587042a 0x20c408e88b6806f 0xde01b82050312 0xebc2a4c1890a91))) (q (q (w 0xe043c4483f8c76 0x21ec11288ce91a7 0x1aa4436869c844b 0x233e0db82e090f7) (w 0x16e246ac39501fd 0x87c2a948d7843e 0x112402a864a8aa7 0x3b412b806891b3)) (q (w 0xc44584257801e 0x236e10f85cc9163 0x2376015802f0691 0x237e2e9829d0b89) (w 0x23863f3840b092d 0x9f432883af0685 0x9c41e7427b84f6 0x23961b980fe91c7)))) (q (q (q (w 0x424473c075026d 0x23a60d583cf079a 0x1a2475c3810bad 0x6d406e80471072) (w 0x20c40fc81fb118e 0x1eca41cc0c1040a 0x20e23d9c627094e 0x23b619583650552)) (q (w 0x227c1aa825d0789 0x7e40fd818105b6 0xb6e04b809d1062 0x304154820511da) (w 0x174a476c32b06ca 0x87c2e248ef843e 0x10c03d80dc91e3 0x31441888ed0aa6))) (q (q (w 0x7ec0c080370552 0xcac1b280c103f2 0x12dc208407b840a 0x11b432f45538916) (w 0xd5232fc4c108de 0x174233fc48d0cfe 0xce41c082870932 0xaa4478867f066e)) (q (w 0xd9406081f9045e 0x23b4102807b0112 0x112203dc32b006e 0x21840b68017038e) (w 0x12642a78337084a 0x227c190825d00d2 0x25c04e85610ab6 0xd7446380dd0112))))) (q (q (q (q (w 0x7ec0da822f1062 0x484139444983f2 0x23b60fc822f10c3 0x1754142843d105d) (w 0x16f412e80690cd6 0x23b406e80890192 0x6d422488db075e 0x20c40fc81fb0302)) (q (w 0xd74155804d040a 0x1e6c44b81f48193 0x1ec01b80c8836b 0x112639786a68193) (w 0xebc22445bd8e42 0x1e6e10a86208893 0x1a92224c4490b79 0x29c22445bd90da))) (q (q (w 0xcc05e835d0893 0x18c203dc07b0192 0x11c3c080dd118a 0x20c4034822f0302) (w 0x1bec3a281fb04ba 0xf3a064c0c1040a 0x48445d878111d6 0x3043a280c9045e)) (q (w 0xcac1b2807b05f2 0x20be04e88388193 0xd9406087650191 0x32619580370552) (w 0x3743b2c2211189 0x225e10286e5118e 0x37445ac1391169 0x225e02688969177)))) (q (q (q (w 0x231e10f82210bad 0x1c82475c2210d51 0x23ac1d78897014e 0x1ec064835d118e) (w 0x1b94460883880f7 0x372064c20506ae 0xd9241cc047028a 0x1ec06488978936)) (q (w 0x172a463c0370552 0x225c478c357043e 0x1a6a463c07b118e 0x1bec38184ed039a) (w 0x1a4c39b861f040a 0x1ec463835d06c2 0x129c1a28620918f 0x202431048f3891a))) (q (q (w 0x23cc26182330c36 0x85414c42338f66 0x1cbc34d42338466 0x30405e889706c2) (w 0xce03d88c70066 0x6d2064c0c911e1 0xa6610288390e06 0x97403487810b21)) (q (w 0x20e437d8299045e 0x1af23c0c205013e 0x1e0431848978442 0xebc475478185f2) (w 0x3241b28781118f 0xcc03d80370552 0x1e061b088a28193 0xa74478c2210cf1))))))) (q (q (q (q (q (q (w 0x231c44488eb0692 0x1e0406480a70182 0xce03d80370066 0x1bec14c825d00d1) (w 0x1ee102809f1072 0x1b9441c882f1159 0x1bec3a2825d00d2 0x21d2064c2051062)) (q (w 0x185406485bf0702 0xaa4261867f094e 0x1a2064c03706ba 0x27445d47818272) (w 0x1d64064482f8086 0x1c0c39740c9840a 0x81438886150c86 0x25c45d47598af2))) (q (q (w 0x6142bc882f0aca 0x1d6411786dd03ea 0x32431d8365009a 0x21d601982050656) (w 0x8bc0fa81771015 0x1854214829d0e22 0xd8403d863b0c66 0x81443a863906ae)) (q (w 0xcc2bc80370c82 0xd5c064863883eb 0x202e469863a8193 0x124426185e90825) (w 0xa742f4c343091a 0x18e41b086330852 0x16fc064863b1016 0xdc320820503ea)))) (q (q (q (w 0x1c8431d40c98066 0xd84404863283eb 0x30431d81f50c72 0xdc32080c9014e) (w 0xaa41aa40c98066 0xebc31d80c106ba 0xdc01980c90752 0x32610f85ce8067)) (q (w 0x188a0fac0970af9 0x20e43c04809842a 0x7d604e81f48f03 0x18f42c3821d0e91) (w 0x18f4064863d1012 0x20c403440338066 0x20e437d829904ba 0x6e44174299840a))) (q (q (w 0x227c12c87498012 0x1b940628299040a 0x176416d82050182 0xaa40608205043e) (w 0x85431640c586ba 0x3743c086fb0533 0x1cba16dc595040a 0x202e2ca86c3017a)) (q (w 0xb6e323804d05b6 0x6e443ac1c300d1 0x25c3728526913f 0x176416d80d5013a) (w 0x814195821f06ca 0xcc3238037018a 0x165403d8298806f 0x87c2ec407b8d3e))))) (q (q (q (q (w 0xdc405807b018b 0x1892019c0330c8e 0xeb43e54037842a 0x38403c875280f7) (w 0x1a206ac0c101c6 0x38c07086fb00f2 0xb6e035871880f3 0x1f2e19082af0ea9)) (q (w 0x17a2405c3190599 0x237c46845e990d6 0xa742f4486b8b96 0x231e1d788bb8852) (w 0x237e05c809701c5 0x1d44372809d0505 0x23ce10280c101aa 0x21ae46d821f10d5))) (q (q (w 0x1a96352875f0bd9 0x1a40a2844901c9 0x1a4c3cd88410e2e 0x104a224c205009a) (w 0x104e47783ed084a 0x1c8405388ed01c9 0x236c1d7821f0b96 0x202e21e880a8ebf)) (q (w 0x1c841a4829d0cd9 0x1e401880e28cdb 0x35404b88f28063 0x230c0734079840a) (w 0x1a9402381450e0a 0x19bc38b828700d2 0x20c43cd84491082 0x11263518693040a)))) (q (q (q (w 0x20bc01880970a9d 0x210405387170dca 0x1a5c10a86250e42 0x81441884990936) (w 0x25c052466f875e 0x1a44178031008e 0x7e430d825d04b6 0x19b42f480a7053a)) (q (w 0x814418849b084a 0x1c5c3f28030814b 0x19d42de8287014e 0x81405286990f66) (w 0x1cdc33783af0936 0x29645c80e48063 0x2104276880b0d35 0x29c05e87210c3e))) (q (q (w 0x1cdc018804d014a 0xebc155849b040a 0x126c01980790892 0x87c2e840318932) (w 0xa6c0bb8412814b 0x104e060875103f6 0x104c435804d0ebd 0x8140198031014a)) (q (w 0xa0a018c4990936 0x1d5c1d386e50042 0x62410280c10ea2 0x112c07d82128043) (w 0x39c0d9847d09c2 0x9ac02381450e5e 0x4740fb81b700d2 0x20c4010818905c2)))))) (q (q (q (q (q (w 0xcc01880fb840a 0xebc10285488367 0x814418802111b6 0x123423c426b8066) (w 0xc2170c3af068a 0x20aa018c1b304d6 0x126c1a786390752 0x16fc02680e50242)) (q (w 0x3043a880790552 0x15920d9c2050066 0x237c37280e3013a 0x126c31c426b840a) (w 0x9ac0538721074f 0x8bc3ac426b809a 0x3940a28139036a 0xebc45d8633009a))) (q (q (w 0x9ac31941b5840a 0x9ae10283af1176 0x38c30080a10ac9 0x104e02682050dca) (w 0x104c224c0bd116d 0x18cc2bc88d30c72 0x16fc10283af1176 0x19040d9863b04d6)) (q (w 0x8441f41b38066 0xc42bc81b304d7 0xa0a018c2050066 0x18c20d9c6010142) (w 0x38a209c03300f2 0x11e610286e50eca 0x11e4053822110f5 0x222445d88f1009a)))) (q (q (q (w 0x11e647583af040a 0x81407088390ea5 0x6e4112447d813e 0x39c0a280691082) (w 0x11f405e809f040a 0x1a44208232844b 0x2f41128047009a 0x20c423c847d014e)) (q (w 0xc420982050066 0x15d2112c0310c62 0x29c17042338442 0x8410288eb1046) (w 0x81401982251062 0x11240da42258062 0x15e401980790c76 0x15e413586310c82))) (q (q (w 0x8140198031044a 0x1a412d86228063 0x51409c82150dba 0x81407180e503ea) (w 0x126435641b58b0e 0x6d401c82bd050e 0x10a414e8347014e 0x18f434a83210ce2)) (q (w 0x122112c0330062 0x17bc382871903ea 0x161c10a821d0c46 0x1abc31e8205044a) (w 0xcc03c80310d42 0x87c31e40498936 0x12601880490b9e 0x89635982210c79))))) (q (q (q (q (w 0x1d02024c0310092 0x2f42be8069119e 0x10c02381fb0172 0x96e0c48587040a) (w 0x6d405e872f0d61 0x96c31e86ed0b0e 0xc402485870042 0x1c6414c40318066)) (q (w 0x39c0a2884d0b2a 0x170c4264049840a 0x27410a85270c5a 0x176410288df0092) (w 0xc40198647043e 0x1e040d383d88093 0x22440180e10a1e 0x29c1e48311066e))) (q (q (w 0xd0c3c382bf0762 0x13433d8429053a 0x1aac19080490072 0x79406586bf00f2) (w 0x165434785930066 0x1ad410f85d9040a 0x1b1203cc0310c8e 0xa1c3aa837f01f6)) (q (w 0x19ec15388430d72 0x843558049009a 0x87c2ec80790312 0x1ad432385950066) (w 0x86018869f0062 0xc4010849b0ef5 0x35437281b28043 0xc610280c1103e)))) (q (q (q (w 0x1042019c40d0989 0x1792024c4970972 0xcda03cc5f1050e 0x76419281ef0106) (w 0x542041c7d709ce 0x41407e802706e2 0xc0432940d580a6 0x1c7426284a30ae2)) (q (w 0x14c45e40e18fd6 0x14b41be852a81cf 0xa8425184a505c6 0x1444468870105fa) (w 0x146c0bf40fb867e 0x69429c84c10352 0xde424583ef07e2 0x100c28283ff05da))) (q (q (w 0x3bc46a4151850e 0x143400080b4834b 0x41c28084f30106 0x44c1364001907a) (w 0x69e43982a08107 0x22b20d9c0bb0e25 0x239c1e641b5813a 0x126432241d9879e)) (q (w 0x9ae27b815084b7 0x9b61f883ef0dfd 0x7ca011c023052d 0x2172016c02b005a) (w 0x25c0d941f3824a 0xa6604e886e852f 0xaf625184b70fdd 0x197c15fc13504e5))))))))) (q (q (q (q (q (q (q (q (w 0x13dc1438289057a 0x96a15ec3ed084a 0x212400942e186fe 0xe5400942e381da) (w 0x20c07e80ff00ae 0x1ea410981970326 0x1312041c09701da 0x3f637088d11052)) (q (w 0x115a1a3c08d0cb5 0xed4184855f061e 0xf440d4840d061f 0x7b43648343098a) (w 0x123c24684a3094a 0xdc61d782390fd6 0xec633084a10f69 0x18c20b9c1730b05))) (q (q (w 0x8742fe43c9813e 0x36c0dc87808827 0x4e40dc80688893 0x1ccc30281050efe) (w 0x15ac0ba809d00a6 0x8542fd81630106 0x87c20985bb0bb6 0x842fe8573095a)) (q (w 0x9ae215826a8273 0x41aa837711c9 0x29c203817d0552 0x2c46c4413867e) (w 0x61c21a8815039a 0x104c2f985f5034a 0x17c403c826b02d2 0xd7414b85e50932)))) (q (q (q (w 0x5dc3f882390196 0x177406c80db0f0a 0x179c2b685e1042a 0x177c10f85b90272) (w 0x234401980fa8017 0xd942f682ad075e 0x23425186fe8067 0x433f8339092e)) (q (w 0x101c1f6817d0552 0x29c3c2823903a2 0x21f2000c33f0fe2 0xe60c8841f0072) (w 0x17cc01c84350be9 0x5940b4816f0002 0x17c403c842b04d6 0xd7400585e50932))) (q (q (w 0x8e43c281770066 0x177c2f0856d0bce 0x9aa000c1390196 0x18fc0b6800b850e) (w 0xce31786350932 0x23422983790fb5 0x18dc1ff8505012a 0x5b421582870daa)) (q (w 0xd7431984990c7e 0xe62bb862f0c6a 0x131407e840d0c81 0x76206cc3af0dc2) (w 0x10ec06c824505c2 0x234c46885770c6a 0x3f61d787210162 0x131406c840d0e19))))) (q (q (q (q (w 0x1fb2135c3af0dc2 0x13dc20082a108a2 0xdf41bc83330fb6 0x254135824503b2) (w 0x3f431f816d03c6 0x234439080b1015e 0x18ec15683af11a6 0x18bc2bb803906ca)) (q (w 0x32c000821d0c6a 0x17aa000c13903a2 0x431c8039843a 0x13cc39287768003) (w 0x14c40bc817b0546 0x142c287850d09ce 0x49413940fd816a 0x3f611c802d01fa))) (q (q (w 0x9e413f83ff0cb1 0x71444d412581fa 0x39a092c0cb024a 0x10c0ba80e78892) (w 0x58c041885f060a 0xa8e25685c50c36 0x104e18082ff0989 0x25404681250545)) (q (w 0x74410a81e30112 0x29c10f835d067e 0x8e420987850fe2 0x10ac28b8170824b) (w 0x104c01680fd000e 0x153a003c15b0472 0x29401b81630106 0x3f6256801902de)))) (q (q (q (w 0x153a21dc1e10f79 0x29401b81630fa6 0xc9419c8285050e 0x10ec0038081011a) (w 0x1e143f8819d0196 0x274182400782ca 0x186c15181630106 0x3f400385c5042a)) (q (w 0x1fc40538499024a 0x42568021043e 0x1e1ae833f0272 0x64444980db0349) (w 0x9c39982c5051e 0x20c2b0817500a6 0x12b446d879b02c6 0x4d43944037809a))) (q (q (w 0x36e1b880fb0d92 0x1cec0448095006e 0x104c28882ad03a2 0x4963c281770472) (w 0x1e6c01b81631185 0x36c01bc4ad11b6 0x126409286d501fa 0x14443c2841302ee)) (q (w 0x74439d80010042 0xd9415681390472 0x9b41ff4007800e 0x18fc21582870a0a) (w 0x78c04a808d0932 0x36e2bb862f0c6a 0x41c41384a30a79 0x143c05a805d00b6)))))) (q (q (q (q (q (w 0x17627a84ef09ce 0x193a086c08d0219 0x39a003c001000e 0x39e0ba80430012) (w 0xdc42c081210349 0x39c1ae8037051e 0x14c24c80270e66 0x23042b1804302ea)) (q (w 0x5dc2e581630106 0x1fc43c2821f014e 0x193433e82150c3e 0x400386390afe) (w 0x609c84ad0042 0x131438e840d03d9 0x8e41d780fb11a2 0xde04a87f2800f))) (q (q (w 0x39e04a80fd0da9 0x143c0bc82bf07b1 0xd1c08380b500ba 0x1e143f8802d0fae) (w 0x84207ec2390826 0x9ca092c5dd08ca 0x696209853d03e6 0xa640b180830505)) (q (w 0xddc0d285c10c2e 0x6a409280e701fa 0x128c1d48373098a 0xd3c1a8821d094e) (w 0x32c19f849902e6 0x87c00084ad0042 0x29c3c28239005a 0x382073c1390fe2)))) (q (q (q (w 0x4d414e80e18352 0x1c36488d1098a 0x104c01683af06e2 0x218406f40078472) (w 0x230c2b080fd8086 0x17b446d81630106 0x144410e80070f36 0x1fc43c280a701ce)) (q (w 0x8e400084ad0042 0x5e43d640e78272 0x232a05ac05d016a 0x71445f41258766) (w 0xebc00387fc82f3 0x6a40d240078472 0x1ba432041a5898a 0x1b54046805d02f6))) (q (q (w 0x18cc31f816d006e 0x18d406580330932 0x1b840e885770c5e 0xce31d8583014e) (w 0x36c32086e90c65 0x36e0e8815b02f6 0x128c11685250a79 0x1b541fa8497094e)) (q (w 0x2341928347021a 0x126431f803700ba 0x15dc3178635095a 0x7c02e41f383a2) (w 0x24c1a386d50af6 0xcc06d81f30702 0x18bc31a80cb0c76 0x160c05386e10aee))))) (q (q (q (q (w 0x5440ad817e8067 0x10c429e863f0a3e 0x18cc211864103b2 0x36420684a30352) (w 0x1c0405884c504d6 0xcc1d788d311a2 0x18d406586e10b06 0x1412019c5770c5e)) (q (w 0x10943b040d98856 0xd4c14d864101b7 0x1e643204151869a 0x36c0bf41f382f6) (w 0x139c2998519053e 0x36431981f309ea 0x15dc317803702da 0x7ce1a3863b03a2))) (q (q (w 0x7c431980a702a1 0xea425e81f301b2 0x7442bb863503b2 0x5b431d8245048e) (w 0x1ba40c380be82a3 0x10ac03586330c86 0x190424b83ff0ff6 0xde419784f70fb6)) (q (w 0x544046833306fa 0x18fc01b816d0daa 0x18bc31a80cb0932 0x91c0e885790aee) (w 0x89c31d8033048a 0x3bc1ca8374817f 0x2fc32485de82a3 0x2fe07381390002)))) (q (q (q (w 0xffc29c842b0ccd 0x125c19984a309ee 0xdc0b687db0daa 0xde417085df0c7e) (w 0x2bc0ec864906fa 0xc84469872111a2 0x91c12280bf075e 0x18d400080cb0066)) (q (w 0x4e40e885770c5e 0x230407e403381ce 0xa5c01c81630ac6 0x1fc410f80a70b96) (w 0x8e425682150c3e 0x103407040398d26 0x1e1441d84c5017f 0x160c1b880b1026a))) (q (q (w 0x19f4326857f0042 0x18e401c83af0472 0x609c80010066 0xce07783950531) (w 0xe614b87050465 0x1912070c2211149 0x218406a40e78f2a 0xe4021809d02ea)) (q (w 0x1bcc11c863101c2 0x1c47540398e6a 0x1cd401c82390a22 0xe6000802101ce) (w 0x35614b87050ac9 0x600080391145 0x4d405f40398936 0xdc4364883b098a))))))) (q (q (q (q (q (q (w 0x1cec28887850826 0x2fe1d7823903a2 0x1aa207ec1150789 0x2fe39a8221017e) (w 0xe44081411586ae 0x37c1a7837301fa 0x10c02987f1014e 0x27c38281b30aea)) (q (w 0x87c318888505f2 0x45439a832b0442 0x2fc00080210072 0x1f7a05fc0390042) (w 0xa741a4834303d6 0x10ac39140df8852 0x456218841881fb 0xc3c096807107a1))) (q (q (w 0x45431f842b01fa 0x15dc3178635050a 0x1062038c64108d6 0x11ac3208643086a) (w 0xebc432883501be 0xd8431d8633054e 0x5ca07ec64506ae 0x45631d86450942)) (q (w 0x84410780ef00cd 0x8a42ef80d51106 0x1854322822b0b7e 0x18ec08a822f047e) (w 0x37c038406781fa 0x1f9c19f8633054e 0x91c25083af0356 0xa02038c64510ca)))) (q (q (q (w 0xa4444287050f52 0xdec30a833d00e2 0x8bc11f83770706 0x8ac2df886511d2) (w 0xf2407e8067075e 0x15e42bb86350196 0x401c86450942 0x601080bf0bfa)) (q (w 0xbd41d281c509c1 0x12640298027052a 0x7d42be804302ea 0x17bc31180830e0a) (w 0x87c10e82150b9e 0xe601080010c7a 0x224407783950205 0x14c3998027051e))) (q (q (w 0x1c140fa857d02ea 0x17ba033c04d0106 0x840338071843a 0x18f406480010c7a) (w 0x18f440480010072 0x4112849b0002 0x1a441d281788003 0x5d402987330066)) (q (w 0x18b40b180830a4e 0x191c10e82150bf2 0x8410f85d9095a 0x1a7a010c0010c8e) (w 0x843bd40398936 0x238c26140018002 0x159a010c4a5075a 0xae015857f10ce))))) (q (q (q (q (w 0x9e432687470b41 0x5a4393406784fa 0x144c42d80bf8036 0x17c4099877310ce) (w 0x65c3cb40c98b32 0xb8c410856908ba 0x12b40b183a5072a 0x16ac44085b081ab)) (q (w 0x15a206fc3af057a 0x3f612b810500a6 0xa7c1f88425081d 0x220429786d90b62) (w 0x37c2d5873f097a 0x5641e7806b075e 0x2542d280fd0242 0x1f643b380d90112))) (q (q (w 0x16c206cc163068e 0x14e414f88810fc2 0xfdc14485330b56 0x1b642d284910642) (w 0x1d2c19b833b09ea 0x3640f0816f02d2 0x1f6425685af01aa 0x12641a387170042)) (q (w 0xa32010c70f0002 0xadc0b4850b0a06 0xcec39387c7016e 0x216c1e9801b0eb6) (w 0x219c04880d58a26 0x32401081330ee6 0x87400083470932 0x70c2764021824a)))) (q (q (q (w 0x842f5870f0193 0x874033802b0e2e 0x5a430640218002 0x216c24c801b0e4e) (w 0x4cc3b988670a26 0x494010859b0c0e 0x22c06a40218002 0x4cc3b988670122)) (q (w 0x854010859d0c3e 0x2d2010c001024a 0x7443ec85af006e 0x16a41a380070932) (w 0x1fc415f82730266 0x840f282390f0a 0x4033802b024a 0x169444085aa8043))) (q (q (w 0x13dc21580fb0b62 0x37c38e40b587fe 0xccc14381e30b4a 0xdc08687da81ab) (w 0xdf406a80b50926 0x208205ac5a706f2 0x133410880ef02f2 0x16c439683fa81ab)) (q (w 0x11ac2368441065a 0x14e425184c1092e 0x3662d387db0db2 0x2042b480090165) (w 0x7840b7816901b2 0x35411780b503be 0x166c2cc85af02c6 0xdf410e84ad0002)))))) (q (q (q (q (q (w 0x2d61bb849906f2 0x16c06ac7b91019 0x139c27d850b007e 0x75c43b87470516) (w 0x14aa02dc49503aa 0xfd427d84970946 0x36643b8747007e 0x36424687a30e4d)) (q (w 0x1f1443387730e4a 0x78c0b480370266 0x12ec24b40df8122 0x1d1c06c83f5101a) (w 0x5a406f823d0e4e 0x1dcc02d803703c6 0x4cc3e2809110ce 0xf44468876881b3))) (q (q (w 0x14a414682b70566 0x7427384e30a16 0x12540ea81d70e8e 0x7e40c581fe81bf) (w 0x9cc117860d01f7 0x4cc43380a701b2 0x12641bc837d016a 0x5d40228190816b)) (q (w 0x1f6c1ff85690846 0x23419985a50e26 0xdf436a800b0112 0x74401b841306f2) (w 0x6441d482c28017 0x16942518045034a 0x15a41fa8287092e 0x1740408325021a)))) (q (q (q (w 0xdc005816502d2 0x16642d785ab02c6 0x1c0e88499095a 0x104c00081e50412) (w 0x29c3c281770472 0x56c29b40078fe2 0x1c09982728017 0x1e10e80b50472)) (q (w 0x364022c23904e5 0x4cc24c862500bb 0xdf41bc80070b3a 0x322003c2150002) (w 0x181a040c70f0e2e 0x17ac0998081008a 0x8400385a9108a 0x87400080670056))) (q (q (w 0x1c5423788ee800f 0xea446d85c50956 0x6c2468073056e 0xf4c1e7875b0676) (w 0x171c092851310b6 0x29c04881330ee6 0x292010c5cb10ce 0x841be849900ba)) (q (w 0x165c2e5813300f6 0x19c015821f000e 0x16c06f40078002 0x130c091831e8043) (w 0x5a436c854d0e7e 0x1c6403584990d5a 0x195434180010b5a 0x87c2e785870b0a))))) (q (q (q (q (w 0x152a015c21d0bde 0x1fc405587eb02b6 0x7c015860b0f0a 0x1d6c19d848d0646) (w 0x1954045851310b6 0x85431180910b0a 0x130a015c0010b5a 0x151439f838906de)) (q (w 0x1d1c035828b0b46 0x123c24a87190f86 0x1a0c36a81e30c16 0x2442c385850caa) (w 0x1162e782150c46 0x2ca02dc4630d61 0x128c3dd405d8b0e 0x6a426084c5091a))) (q (q (w 0x1fc4139812f0a6e 0x17430582390f0a 0x1ab4022816f02d2 0x173c2f7802b0932) (w 0x1a0c256821f043a 0x85431180910caa 0x1c34a80010b5a 0x78c1be8020800f)) (q (w 0x34c3a786d50a26 0x12aa010c0910266 0xcec1e982b700e6 0x125a015c01b0122) (w 0x140ae80b70642 0x1fec286851502e2 0xb6c11d823d0e7e 0x8ec015837d01b2)))) (q (q (q (w 0x87430881a3047a 0x77c3d8874f0b22 0x163c34580210036 0x24406982210cc2) (w 0x8e40d140058266 0x221417c86b3000a 0x441b82210c62 0x1600388a3000e)) (q (w 0xb8c399805305b9 0x1e38285871122 0x34200dc1cd0e31 0x740854021901a) (w 0xecc1e58773019a 0x75c38e87010e8e 0x1b54247849503aa 0x15dc317851303c6))) (q (q (w 0x42cf863d0122 0x148a00ec0050c72 0xae31f816902da 0x1160ee83f50219) (w 0x18bc07984990055 0x7c015c4ad0aee 0x13f42a0405d8416 0x1f1c15b8313007e)) (q (w 0xcec1e980d300e6 0x185410b8618807f 0x4a42df805d00e7 0xcec045801f007e) (w 0x42cf863d0122 0x1b64054858280bb 0x8b400d85210bfa 0x5a40b7816d0bbe)))))))) (q (q (q (q (q (q (q (w 0x167c10582e10c7e 0x15e42bb862f0002 0x18f41c085bf095a 0x7402e864300e6) (w 0x1cba00dc0050c72 0x74c2fe86150e2e 0xe042df81e30daa 0x167c04885790a26)) (q (w 0x18e432180010c7a 0x82c015401d800a 0x22c00f803f113a 0x7e31e80910676) (w 0x18fc015c16d0c31 0x742cf801f05c2 0x1431e86390002 0x34c06a80cc803f))) (q (q (w 0x139c28585010262 0x18fc0b4816f008a 0x8fc12082430932 0x18d400f8615094e) (w 0x167c04885770c5e 0x4002863d0c72 0x155200dc01d0036 0x18f42cf86450122)) (q (w 0xaa43d0401d8002 0x10bc21c883506d6 0x18fc16a84050882 0x18ec14283f905d6) (w 0x113c40287b10676 0x2443178635095e 0x18e41bf82290942 0x190c0b2863d0b3e)))) (q (q (q (w 0x18e400d8645003a 0x1daa002c001000a 0xcac002401b8f82 0x21a00ec4b504de) (w 0x21c200fc0ed0222 0x10f428440458642 0x38c06082aa80bb 0x1761b1804d00ba)) (q (w 0x1ce1ad82a71191 0x20606180e9010d 0x29c060878d0d51 0xe3c1ce82e2810f) (w 0x14602886ee8117 0x22e076808b01fd 0x5a052c6cf0201 0x3fc08280ed00a6))) (q (q (w 0x4c006888a8157 0x2ae38280aa816b 0x27405bc097002d 0x1294246801a8187) (w 0x884360401b8946 0x8e17b80228193 0x1b6a068c4d51119 0x81437b402f805e)) (q (w 0x366004882e81ab 0x1f6a02cc83100b1 0xd8c03940df84fe 0x38e180830e80e7) (w 0x1ca200dc4a10035 0x10ac31b40e9805a 0x3f645882c681e7 0x162085c3590551))))) (q (q (q (q (w 0x1cc0c4881b008e 0xe841c982e280e7 0x28c2b4401f803e 0x118c43441118136) (w 0x48e1938344822b 0xdd2092c0a30209 0x156a042c355010a 0x4a62f9870505c6)) (q (w 0x14da09ac3af0ff1 0x7b40f7817d02f6 0x400e85a88273 0x5a0acc4b504de) (w 0x1be20aec0ab013a 0x21c06e416389ae 0x15d435e86790086 0x2314045807300ba))) (q (q (w 0x52410286f30e0a 0x56411085910bae 0xbe410f86f50192 0x8742cc404384de) (w 0x87c2cb839f0cc6 0x5642d9805d89ae 0x170c06140738086 0x87431485f50156)) (q (w 0x17540a4839f042a 0x5640218073043e 0x171408a85e4810f 0x7841fd40ab89ae) (w 0x30e143842b01e6 0xcec19a81e10661 0x30c22784b306ee 0x30e26b842b050e)))) (q (q (q (w 0x58c079c1c50b71 0x87c061821d0156 0x1cc0218159010e 0x198c10e85f080e7) (w 0x135c10f85d1073e 0x56402180730d6e 0x16cc02e86f48087 0x7142fb405d82b2)) (q (w 0x1ce0648221043a 0x18a4041870502b9 0x17d40a4839f042a 0x20e10e826f0baa) (w 0x10c02e821d01e6 0x564039821f096a 0x203c2328854810f 0x12cc2ee865d01de))) (q (q (w 0x21c1cf866310ae 0x87404184d7042a 0x9bc02e8073043e 0x10e0218159096a) (w 0x2334082808b10f1 0x10c45040838e0a 0x211404185ea810f 0x524043839f043a)) (q (w 0x10c2d4821f0b96 0x1264021c15904de 0x21e382855a8107 0x1512055c49900e5) (w 0xa2c1c483ef100e 0x1d1c42d87c30f76 0x19c04884c3104a 0x30e1b680cb0656)))))) (q (q (q (q (q (w 0x3bc061822f10a9 0x2ac195849e81e7 0x215c079865c822b 0x179c1cf88690036) (w 0x135c0e285f10b72 0x19c04884ad078e 0x227a079c0cb0656 0x3ac07680170012)) (q (w 0x14c05241598e0a 0x30c17140a58012 0x1b3c080822f00ae 0x64c0528017001e) (w 0x12b40ac82110426 0x19c04886870036 0xe7c1e380cb0656 0x1adc2fa85d50e0a))) (q (q (w 0x24410e802901e6 0x6e055801d022a 0x18a4014c4d70cc5 0x19e12c839f042a) (w 0x9bc00d80e11152 0x3fa00dc21f003a 0x146077810300a2 0xffa014c39f0051)) (q (w 0x128434540a581be 0x20442e640ab8f6e 0x17642e785d50ba6 0x3ce22581608187) (w 0x1a02080c1330f89 0x45617f82fd0ffe 0x1aca0a8c3c102a1 0x182a0aec5d7073a)))) (q (q (q (w 0x3320b8c6230462 0x1b020b9c09104e2 0x920bcc885038a 0xaa40828415082e) (w 0xd3c1ac83dd07c2 0x1c1c1de84cf06aa 0x1ac00c85fe804b 0x224403482d70932)) (q (w 0x65407780eb01da 0x83c10881970326 0x173c2f786d50b0e 0x5cc054821f043a) (w 0x182c0b88235046e 0x8bc03987090122 0x8543c885ce8153 0x161c054821f043a))) (q (q (w 0x2a611780730e12 0x1ac29b816903c5 0x83c075819300d2 0x74411a822f0de2) (w 0x5ce0c5889882e3 0x197440e418783f2 0xea41e08475079e 0x62e26884cb0992)) (q (w 0x5662fa81590421 0x5620b9c1730df9 0x1754117818b045e 0x62c314822f0316) (w 0x2a410f821d042a 0x5c2054c073045e 0x6400486510d02 0x1c142b084990d46))))) (q (q (q (q (w 0x18220acc22f0f52 0x3340538159030e 0x85446d85ed0c42 0x24411780a9043a) (w 0xf0a054c27100e6 0x3cc26784c909a6 0x566268866281e7 0x87403985db0c1e)) (q (w 0x61e048875b06ee 0x5cc12c81590c51 0x29c0568377030e 0x1cc10a80cd0eb6) (w 0x1ce13880910152 0x640b880fb0c25 0x1e940cb869105ae 0x17e405388550f52))) (q (q (w 0x87c10e80cd0bb2 0x854316820f04e2 0x8bc24c86b90122 0x1b1433285950d1e) (w 0x6600d822100e6 0x2252039c25f03ed 0x2a626a8317077a 0x9a207dc4d50f55)) (q (w 0x116435841718226 0xbc418141739122 0x2161e08084830f 0x22ac1f38481030d) (w 0x1c241de87d50da6 0x7440e985fa830f 0x22ac0db82688317 0x1c241de81870226)))) (q (q (q (w 0x42e085834e8227 0xd520c3c43d0e55 0x1c2c366410b8216 0x5d4013419380d2) (w 0x11642fa40278082 0x1a2020c78b0cba 0x1dc07f41958952 0xef408540778206)) (q (w 0x42e1dc887e8207 0x218c05380250d51 0x640cd80530b06 0x82439a88850442) (w 0x21d2012c26f0196 0x942c8826304c2 0x2cc110826f110a 0x8842c8826f110a))) (q (q (w 0x940d186b2804b 0x38411080190196 0xde419980a4804b 0x204408140a586fa) (w 0x2ce05380ad0b9a 0x9613780250c61 0x102070c21d0be9 0x1344434810b043a)) (q (w 0x74401b803e8207 0x64139419b8122 0x3840818070834b 0x65c23a844c81c3) (w 0x42c3c580e08207 0x9409984d310d2 0x71435840e1834a 0x384085c21d0bde))))))) (q (q (q (q (q (q (w 0x235a070c1a50266 0x2cc2c14197843a 0x6410f85bb0baa 0xdc00540b381c2) (w 0x74404886e10daa 0x171c2dd85d10b06 0x87c2ea400b8b82 0x173c0cd85d0834b)) (q (w 0x12cc1bb821f0b76 0x69426884630932 0x2cc0708197004a 0x1b840be80c28167) (w 0x16ec24c800b10c6 0x2cc093812f0266 0x6c012801901c2 0x46c0e380688017))) (q (q (w 0x97c10884d10996 0x3840cb81a50e1e 0x94005825f0f3e 0xdc1bb803e8017) (w 0x2440c584d10cc6 0x19c31186290c4a 0x9400582590932 0x62c3b1403f842a)) (q (w 0x6410a85fb0c42 0xe7c08984b28033 0x4cc00c880909a6 0x2c012826f007e) (w 0x41c05f87728033 0xddc312851310b6 0x134433180cd0932 0x79431186290122)))) (q (q (q (w 0x2c03382590032 0x202200cc215004a 0x9400c813300ce 0x9bc00588a90016) (w 0x660b788168017 0x8742fc81c50d85 0x214a005c00b0036 0x194034401b8726)) (q (w 0xa4c1d08027020a 0x9602981b90012 0x9e0a9813f0001 0x23404a80a50a09) (w 0xfe143842b0e9a 0xba00fc09b003d 0x1961a283430162 0x1c841a180af034d))) (q (q (w 0xee445540678642 0x2ce12587a6815f 0x174137849b106d 0x2fe1d7834880bb) (w 0x191a061c7050b31 0x46c10840e1800a 0x41e38581930996 0x44e2dc82190bb9)) (q (w 0x125a05dc0bb06a1 0x208dc1d3094e 0x49e1a587310782 0xc602683570061) (w 0x4be02684370321 0x3fc02980ed0ac9 0x1c140da8705020a 0x492076c2f9110a))))) (q (q (q (q (w 0x26c045412580a6 0xe6438281250ab6 0x17cc2e98627029e 0x8a4115821b1112) (w 0x3bc094408b8d7a 0x2e441c80d48137 0x94c3394125840a 0x50c07d412984ee)) (q (w 0x40c44740a98152 0x1afc0ac8395074a 0x118c24d8699003a 0x8742e986270be6) (w 0x9bc444821f042a 0x72c32040fb878e 0x2cc0ca40fb81f6 0x27404340b38dbe))) (q (q (w 0xd743c74087812e 0x6600c85388207 0x35e09f80d70d95 0x4fa07dc0fb0d75) (w 0x13406081030d96 0x50e0e586ba8267 0x1a642d8800b0c82 0x1abc24d808a82b3)) (q (w 0x221a045c15901f6 0x13941f341438286 0xee4057847b0902 0x85431340af871a) (w 0x15c029809a82b3 0xe7c043810501fe 0x22c07d86af0292 0x56410e88ef0be6)))) (q (q (q (w 0x85c3134057912e 0x19cc0e0824d0be6 0x1abc0aa858b04ee 0x15c320820701f6) (w 0x15c32084db0116 0x1af202bc0fb0d5e 0x20a02bc0570286 0x21e2b180838016)) (q (w 0x82045c21d0add 0x72c2c640218262 0x22c0e2858c8137 0x44004800f0aca) (w 0x101c15440098136 0x4620382aa801f 0x15a045c47700ad 0x106c02b409b883e))) (q (q (w 0x3fe20e805681f7 0x15a098c42100ad 0x10dc02b41438866 0x5f6218805682b3) (w 0x15a0c5c43500ad 0x11cc02b41898312 0x64e15280568323 0x15a0c1c18300ad)) (q (w 0x1df402b41958f06 0x69627480568337 0x15a0d3c79d00ad 0x1bac02b41b38eea) (w 0x6e640a8056836b 0x15a0e1c76d00ad 0xbcc02b41c790a2 0x756408805683a7)))))) (q (q (w 0x15a068c0d100ad 0x1d7402b41d79192 0x4be097805683b3 0x12a02bc81900ad) (w 0x8ca025c43d0632 0x77600585630936 0xf3a043c49b010d 0x1862084c3b30212)) (q (w 0x2433941df844e 0x1a6004806883c3 0x73a0f1c009060d 0x2412741cf8012) (w 0x7ce004870a83df 0x9420fbc00904cd 0x1f98012 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,139653010686105),(2,1144037464883069055),(3,5132004292755456750469421982785632),(4,135),(5,5704785945),(6,128657491853445),(7,13423403111),(8,14362927207),(9,128657491853459),(10,128657491853475),(11,131952268165252),(12,2150185509078721687468451427401734),(13,8080633273820288024716),(14,123153825833025),(15,554661519984136834711439999123),(16,436900842579345425),(17,125357748953229),(18,64382863901817473080656005),(19,9371729704300569567366),(20,1139543211976794269),(21,6778519589),(22,4161200135),(23,3763460089245669244944),(24,968391031363395737),(25,76472638606797828695203973),(26,12953542839),(27,55531041865733),(28,139654956302420),(30,1188963496839159812),(31,30528955996468540493561862),(32,139104127500332),(33,1026937271796375576),(34,463922444504834121),(36,314468205850267247214774861862),(37,1085478024404041873),(39,5903665253400882323589),(40,66499000594977138003837062),(42,9334975827192111595653),(43,140203907399782),(44,842274297670320272),(45,1139541012886429792),(46,83571407069208),(47,14942214005766452543494),(50,252568180981081323446043262992),(51,16949563708187679802494784191038799876),(52,11678236816),(56,123156845822017),(57,1148520721666203814),(59,990878240020267153),(60,8412616112100734443564),(61,572010485097603104),(64,824246153520513171),(65,1139527262480801857),(66,77077138554231571273400472),(67,9334782164709875376193),(69,140203907735654),(77,127556637737062),(82,141574248110181199457729880137267545161732),(84,77077913344504265040208006),(85,16912474191),(87,5192928284428313661216339629645958),(89,7121285480700498280582),(90,1053962173263970376),(91,8855166824842150453380),(93,972895730300821651),(95,572010484829044758),(97,842262750716854296),(98,139648446742593),(99,64986884076261718455615622),(100,16913399873),(104,9408924974859540832358),(106,140200014717072),(107,8006756223334147629190),(108,6789185531782209126533),(109,60480052568134),(111,250093812170447533423001124868),(112,1144037464883068992),(113,18445188629502782599727253331441336326),(115,16913006656),(116,17115575208504905251150354186911219716),(118,76170444067893170131902528),(120,460565986559529553624057397393),(121,5172640912485407591764984421736606),(122,53332622417941),(124,973047167450103448657668915204),(125,130857454321766),(126,534852968530387177594783252633),(127,1071984267951915110),(128,53331616079897),(129,64987179224166896868991112),(131,9445881516147971588230),(132,572024229395660831),(133,15033172033),(134,5704810515),(135,95668317413510),(136,7859042644861767557144),(137,102266125385772),(138,14361993295),(139,105565599793216),(141,69825565704251),(142,101167352037535),(145,51683154124822),(146,9408663722645611774099),(147,8080646800015084748953),(148,9445602261634724921478),(150,2150158270771006118235229424582662),(151,7416419871233148133478),(152,130855172620390),(153,64987179264699844814643334),(154,4685909891718998056985),(155,1582186419313723367543556622385158),(156,2089281327771814240621441486815236),(157,1153027619761135750),(159,869290396399902854),(161,132506789159014),(168,9408979008708549238941),(171,1067478470241067140),(172,15638012006),(174,9298154421375527026716),(175,3726467505962992566307),(176,128654404575399),(177,9335137992515777699993),(184,7084410014100092207265),(185,9335119977568653639776),(188,16913006716),(190,15638241382),(191,1324114368627269666),(193,11208515686),(195,9408979020804519493833),(196,12282290278),(197,16175145062),(199,65288156192370657375739954),(200,132507192090726),(201,118210990497894),(202,1148550409620865126),(203,11544002625),(205,1148550411701502054),(209,1134990675491168318),(210,127556637876326),(211,70122383560138450300231762),(213,69827176415279),(215,77380660763244851725328454),(217,9408979020801700315238),(218,1148557009375182950),(220,1085496718383169638),(225,1085496717242605670),(227,1085496715363328102),(231,16174817438),(233,869295343665201254),(234,1148550411231879270),(235,132504440201318),(236,104465954168934),(237,72846340934460285912645768),(238,729663412841750553),(239,524317),(240,1581214),(241,14966702241),(247,1148550409084166301),(249,140200551866512),(250,8264871014483444801632),(251,140200551833744),(252,106115691372688),(254,7010591510957521100953),(298,1148524020201087126),(299,463042169349179571497212215443),(300,12483657793),(301,125906967298112),(306,140200082071727),(317,117656267792451),(320,887298196832829572),(321,109412279795844),(331,968376734759198867),(336,179227241021511),(339,14362935495),(343,29319919527919614859747397),(361,8275530160971079356256599788601372),(362,269902968788186869195566759980),(370,53332622811168),(386,900808995714924616),(388,33551602663466231138893870),(393,1513254010118275088),(398,1008921229187940496),(408,3837377677628765667349),(467,139101106503744),(469,53332421566534),(472,138546988474418),(474,1648378493627318318),(521,8523472958),(531,486445391383535689),(545,9445881516150320857160),(554,69827377856604),(555,15089787958356128956422),(557,59380540940333),(568,59380540940324),(614,129205368479917),(627,14499438098204019703812),(629,837758600931737658),(632,14794766178158820032578),(635,56631627382820),(639,14351918195407746891782),(643,3219805),(658,3350845),(659,1144003375592931454),(661,14499618272979467206722),(663,3252551),(666,486445941139071012),(669,141304223744096),(673,3252585),(681,4686026994657910317094),(688,963859390498111574),(690,864780198695960640),(692,729666712316706840),(696,12214222855),(702,1008895386771816544),(704,1053962173800874068),(708,140200283398314),(740,1053962173263609884),(753,855785096552489118),(780,524332),(792,16913006748),(805,1053962173263740972),(811,1053962173263904832),(821,47834460618772),(831,7932991746893222142014),(836,31435871780660140518457367),(838,1135035763589218428),(867,423386197889835030),(868,436896996973273119),(872,2150158270771006118228631549427716),(874,3691282452),(875,3837377677628564643910),(876,14647012050793696116740),(881,574469467638996418572978274436),(882,101167352012950),(883,8412580045369423429668),(888,12550619199),(889,16912842817),(893,842274297670394006),(894,1148520721666203798),(896,572024229395619902),(897,842274297670262934),(898,12550774947),(904,572010484828979259),(907,102816619421853),(909,544750141319921844904694808710),(910,69825297104947),(911,79792941346134117385961476),(912,51682885672982),(917,9408979020804519690448),(919,16174530694),(921,9335110950025413558412),(924,106115422937242),(926,968375087236694169),(929,46732599918617),(930,118210252169369),(932,6789181028182581756037),(934,3837377677627759034388),(937,828762947555868816),(941,50583374045204),(947,50583239426068),(951,563003285440184340),(952,454910297112125460),(956,3691298838),(963,47834460635158),(964,50583374045213),(969,104465954169007),(970,1024064),(979,104466155430061),(980,104466155282579),(983,423386199433338905),(987,8523825231),(991,141304224292960),(994,6510207008),(996,141304359002208),(997,3579091739247999885385),(998,118479416146543790589607942),(999,104465954168855),(1000,1139541012483932224),(1004,6510313551),(1006,1153061708514549982),(1009,131400163344478),(1011,572024230268117079),(1012,572010485164728400),(1018,4058752127208774099017),(1019,109407715909654),(1021,2576170576490284032236265043787782),(1023,51682885673030),(1024,12027736556553041010760),(1030,53332622319625),(1033,12482773050),(1038,140754468831325),(1039,968391031162069145),(1040,1053962173263577112),(1046,16912842811),(1049,9445881514501187780822),(1050,69827377872990),(1052,6789108968389319229585),(1056,102816686727343),(1058,116561118969940),(1059,1139543211641413805),(1061,463926292661215268),(1063,106115422740637),(1066,120409275457693),(1068,486444290798067732),(1078,572010484829167638),(1090,16913006764),(1096,1053965472738410592),(1097,1053962173935091798),(1101,131956697792617),(1107,12483526721),(1108,12886425756),(1111,9445818464107210014865),(1113,1053967671761666148),(1114,783714856385847430),(1122,9297888682611179692156),(1123,55617339782617703767531593),(1128,572010484829167686),(1129,53332153114653),(1134,6308945927),(1136,314473646016451012196487979058)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2456843,get4 s2456843 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2456843 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xa020ffc0090dc5 0x2439742098012 0x6ce00481b2841f 0x31a09dc0090275) (w 0x2408740c78012 0x74e00481d2821f 0x1c6a09fc009027d 0x2445a42198012)) (q (w 0x1460048050844b 0x9a083c009020d 0x2405440278012 0x2ce00480b28153) (w 0x4ca06bc00901ad 0x2405741338012 0x260048128815f 0x37e086809501bd))) (q (q (w 0x354112806101e1 0x186102812504ca 0x1a54359801d0a75 0x84407581e081e3) (w 0x9d40fe81e081d7 0x1efc31e4125840e 0x1ac2078c6b301e2 0x20743b341298396)) (q (w 0x6b40fb826883fb 0x131c457811f03e6 0x13c2be42118992 0x113414b820d0332) (w 0x11d40a284c91066 0x117c358404f820e 0x85c02d85ee8333 0x2244258805080b7)))) (q (q (q (w 0x146359845d08ce 0x11a40778077020d 0xb7c0b940779122 0x1ac203bc4b100ee) (w 0x188c028807708c2 0x1acc078819900b6 0x4a431e801d0d6a 0x1a5404985cf0112)) (q (w 0x22c0c5821080b7 0x1c6038863c80ef 0x47c03081b104d1 0x1f7402784c9089a) (w 0x5d42be404f88ea 0x224402786b080c3 0x1c42598395074a 0x22404985cf00b6))) (q (q (w 0x2c2d686b301e2 0x4a431e801d0d6a 0x184003401d8d2a 0x1c141ca83a5052e) (w 0x8742e786230bde 0x1d6c350821f042a 0x2c2d684b306ee 0x142003c6950c7a)) (q (w 0x188c2f7870503ea 0x87c10a821d0b9e 0x1a5431e800b0b5a 0x3c4094801d000e) (w 0x1f2403b40078d66 0x1acc24d8006803b 0xc4007881e800f 0x9dc0dd810e8063))))) (q (q (q (q (w 0x13e10082490e72 0x2ea028c08b098d 0x80c099405b8326 0x17bc114800680c3) (w 0x1c0e0863c800f 0x6416a40078216 0x1c611087948033 0x1de000805d0b6d)) (q (w 0x2c01c849b0009 0x8bc0d1403980ee 0x1c10a862b099a 0x1c401c80010bee) (w 0x24c012868c8127 0x77402980a30036 0x1a742fb8705003e 0x1dc10a862b0016))) (q (q (w 0x87403880390002 0x1424d86308003 0x600080c50002 0x4322849b01c1) (w 0xc04207400180e2 0x127433e400585fa 0x7e11c84128037 0x87c34581630b8d)) (q (w 0x72c31a40258442 0xdfc00d4025804a 0x6e3ec84990d16 0x2a431a4039800e) (w 0x127433e800b022a 0x1a3c01c80250b4e 0x9424c80aa804b 0x1a1c00284290cd2)))) (q (q (q (w 0x1a142128004804b 0x12643424005804a 0x1eda012c00507da 0x1a2a01cc0050916) (w 0x1de11480718932 0x86c31a81ef0c39 0xa6014868b0442 0xa42e3822b00e1)) (q (w 0x1a3c34380770bce 0x141f686850072 0xfb424e86848053 0xdfc1e64005800a) (w 0x1433e80250d16 0xa400382ff05f6 0xcf404f85c6800b 0x1a2c1e68377070e))) (q (q (w 0xbfc17d83570936 0x1c41bf87d8804b 0x1a1421586d68053 0xa617e82fb0052) (w 0x7bc345821b0c39 0xa9c0cd40398936 0x4042d3802500e3 0x3dc2e380390c6a)) (q (w 0x1a3c014867d055a 0xbec1e680050316 0x9634387c505fe 0xa1417e82fb0571) (w 0x6c3424025804a 0x1a1a00dc0250856 0x12d400080258396 0x19f200dc3c70036)))))) (q (q (q (q (q (w 0x10ac15c82870936 0xbf417d84990d0a 0x75403840298156 0x1a1c0c580290d1e) (w 0x6c00382ad000a 0x140d986868037 0x340ab40298d1e 0x76c22c80af08c2)) (q (w 0xd8c026868701a2 0xa431a800b0b4e 0x1a3c269800502b2 0x6c334849b0cfa) (w 0xe60c9809a8053 0x12340c483430d02 0x18d400f87b70c06 0xbfc17e8029004a))) (q (q (w 0x1400d866902b2 0xa610a861c803f 0x1a1c0da8263041d 0x7c01280050002) (w 0x126401286350052 0x134426b8000800b 0x7e0a780068003 0x1a012c4d7000d)) (q (w 0xd7c0034029872e 0x1de26e800680e3 0x1a049c3d5000d 0x53400340a3873e) (w 0x2ae0a480068153 0x1a057c4d5000d 0xc5400340bb8736 0x3461de8006818b)))) (q (q (q (w 0x1a070c3b9000d 0xefc00340f18776 0x4061eb800681ef 0x1a085c317000d) (w 0xf7c00341158636 0x4ce1ed80068253 0x1a0a4c363000d 0xd6c003414d86b2)) (q (w 0x5560aa8006829f 0x1a0abc38d000d 0x5040034163876e 0x4f609e80068283) (w 0x1a0a9c153000d 0xf8c003417387d6 0x66e1f280068333 0x1a0d1c3e7000d))) (q (q (w 0xf1c18e400787d2 0x6ce1e383688363 0x137a0dac3c706c9 0x136400041d5878e) (w 0x9e03180268003 0x16a004c2010011 0x6c01f405b86ba 0xfe06884c68037)) (q (w 0xb3416582ef0019 0xe60c1803883b7 0x1f72041c32b0105 0x1f40cc418381a2) (w 0x714442407d8336 0x1634380050396 0x6662cc800b0bbd 0x4c00a800d010d))))) (q (q (q (q (w 0x3140b941ef8cae 0x3a600280e883eb 0x17a100c00509fd 0x1422b405f800a) (w 0x836002852a8407 0x4b2108c00509e1 0x143e6412d800a 0x4de00281368463)) (q (w 0x4e2119c0050ff5 0x143684139800a 0x29600280a4846b 0x6206fc00501bd) (w 0x15641da4005800a 0x55c05d85808033 0x2a60548068846f 0x149a11dc4290fe9))) (q (q (w 0x1a211ec09d012e 0x2e404b88390102 0x62c0c481b88103 0x62408e820e8173) (w 0x3040138752823b 0x213c0f041038206 0x7e43c980c68373 0x8740e285f8818f)) (q (w 0x2ac0a4817283f3 0x7e432342418216 0x14bc00c41f98396 0x123425183430542) (w 0x90e1d78701098a 0xf42124c0750799 0xc22036c06d00de 0x90c40682c105d2)))) (q (q (q (w 0x11ac14d80ff0846 0x103407183cd02ee 0x7b40d4848d0686 0x128c36380b10e3a) (w 0xb419f827b098a 0x1be1d78701094a 0xb0401e800302fd 0x8cc27c851d05d2)) (q (w 0x1bc100805f00ca 0x3fc0718423079a 0x5dc0d4829b081a 0x128c23581ed0686) (w 0x1c74058848d094a 0x9ec3638701098a 0x4d41d7833f005a 0x18e40e5869a8007))) (q (q (w 0xc11c802d8936 0x122c20587e680df 0x4d624c863e8163 0x4d40e580eb0ba9) (w 0x12421288d31026 0x23440f381eb0162 0x8e411783af0e42 0x1bc1908003047e)) (q (w 0x126344804880df 0xebc24880b10685 0x12602481f08163 0x6a624a81e70689) (w 0xff40be818b0d6d 0x56c21183b50882 0x1474248817d82fe 0x2374010805f0aba))))))) (q (q (q (q (q (q (w 0x11ac07f8245048e 0x1bc1a2848d0fce 0xc0d481f102ee 0xebc05683490536) (w 0xf44095838a82ff 0xe1409b412b879a 0x3fa0f3c2e5079a 0x7ae0bb81eb0fee)) (q (w 0xb4c29281a10459 0x3d436a41a1895a 0x1b410182d301eb 0x1b62568245048e) (w 0x8fc03680f50341 0x111c037844105a2 0x6a422284970642 0x9141d788dd0972))) (q (q (w 0x4da036c0030472 0xf3c1e6807501ea 0x914123823900da 0xc1d788dd02fe) (w 0x1d612483ce80db 0x14bc07183111001 0x38e2af82030ab2 0x124417682e90801)) (q (w 0x1ffc1a183ab0256 0x3d603a842d0542 0xeac15d82e90255 0x68603a880d0ffe) (w 0x3d40d08341034d 0x150c283820301c6 0x15642ab855f0a5e 0x9ec21184ad076a)))) (q (q (q (w 0x1b41d788dd067e 0x11ac25c81eb03e2 0x108c0378245048e 0x1b61d780030352) (w 0xbc11982b503cd 0x126424d869681c7 0x63c2d740f586fa 0x6d404484990136)) (q (w 0x151c095832b0cd6 0xf4409080f50422 0xab4188842b0562 0xa6c21184ad067e) (w 0x100407a409b80ea 0x14b410682e905da 0x38c03a809b0542 0x123425284a30686))) (q (q (w 0x6a403687e70916 0xebc19f827b11ba 0xc12282470472 0x16ca036c17f00de) (w 0xe9a04dc59f0396 0x10ac0b7816900ce 0x19e46e8207026a 0x5ac0b380f90aa1)) (q (w 0x5dc30c842d0ef2 0x59433b812f0056 0xab424c889a81c7 0x19c46e81cb01c6) (w 0xcfc13d817f0136 0xc11c806f00da 0xac09a4067875e 0xc11c806d00ce))))) (q (q (q (q (w 0x1b624d869a80cf 0x72c07585d50702 0xcd415780648137 0x1b4032c0750642) (w 0x204c1d781cb0136 0x8e411f806f048a 0x192036c003045e 0x18e404a808d014a)) (q (w 0x4d401586d50936 0x19c122806d11ba 0xebc001823900de 0x1ffc03a802e8057) (w 0xdfc0d488d111c2 0x91412383af0642 0x4da032c4a10006 0xa841e880bf015a))) (q (q (w 0x14fc299846d0626 0xebc1008203025a 0x1b60dd813e80cf 0xc3405681230259) (w 0x1d41e68441026e 0x8e41d78455079e 0x1be0018245048e 0x26e3d7837f0b69)) (q (w 0x2c4204840d0091 0x6a41228247005e 0x841a4802f875e 0x4c2024c3af015a) (w 0xa6c3f3846b081a 0xd141a48177091a 0xebc2da80ad0ef2 0xec27340b18056)))) (q (q (q (w 0x8402480cf0462 0x2fe1d783450652 0x16742cb80c30221 0x2fc0ad87788187) (w 0x1b5411480c3015a 0xec4001823f0112 0x7940e885710056 0x2c411583af106a)) (q (w 0x5dc14d8130817f 0x1243bc8349053a 0x20d42358003015a 0x19a024c3af0162) (w 0xbc09b83ab05ca 0x9141238239075e 0x2cc1148598805f 0xec4017806b00cf))) (q (q (w 0x7940e885710056 0x8e42cf83af106a 0x165c001823f0b3a 0xbe058822b0092) (w 0x19c011814b0209 0x6cc1bb833d093a 0x165c01782ad00de 0x2fc024859f0b3a)) (q (w 0xc11f8239067e 0x7442b8802b0762 0x8ac1d7883503ca 0x1f2c03240238162) (w 0x2c401583af0136 0x15740be80fe805f 0x124414d840d0a3a 0xd141a4805f02ee)))))) (q (q (q (q (q (w 0x16a405680210ef2 0x20d42358023005e 0x91412383af0162 0x7940e885710006) (w 0x19140e586c08043 0x1d409b83ce8047 0x8e40158022805f 0x75413b40238006)) (q (w 0x8bc25a82070396 0x12600180210056 0xddc02480ed0b7d 0x9140f28571005e) (w 0x8ac0018239048e 0xac01080cb0046 0x39a017c3af03a2 0xe00182390056))) (q (q (w 0x51c09f81bf0ba9 0x8ac010802f0006 0x126c02140038046 0x8e0e585d48043) (w 0x68c0cd810b06cd 0x98c0a282568057 0x25c3d481f304c2 0x1260ba8732805f)) (q (w 0x51411281f30f4d 0x14c024800d00aa 0xbc00b809d0066 0x2c2d980430d86) (w 0x1754382849b0d36 0x85431485f5043e 0x126406440178192 0x6dc0b84017802e)))) (q (q (q (w 0x131c26581f703e6 0xce12f8854805f 0x1a200bc21d002d 0x1a6a024c1530282) (w 0x14e12a81d500e2 0x158418288c70a4d 0x1f3c3c340558132 0x17e0e98205053a)) (q (w 0x19634d88d30ba9 0x81403280d9016d 0x60406e86a7017a 0x7840dd8125017a) (w 0xd8402680d7040a 0x152030c1cb00c2 0x6d4050800f103e 0x31c0c0818d01ba))) (q (q (w 0x72409280bd01aa 0x74c102806103c2 0x17c353405581ae 0x9d405e80530cee) (w 0x1dc0a7820503c2 0x14e02a87bf0292 0x814029818d01c9 0x14e0928185027e)) (q (w 0x14e02980bd03c1 0x26029806d0011 0x202029c1f70995 0x156102873d030a) (w 0x17e004821f0c75 0x1aa431083a30431 0x87411082150bda 0x32c1f98043013e))))) (q (q (q (q (w 0x173435580090c76 0x1264354405f80be 0x17c351863b0442 0x178c2f6405f8012) (w 0x188437e80bd04be 0x814004863b042a 0x2431d821d00be 0x2314043823c80bf)) (q (w 0x3043728055013a 0x20c2ec4061840a 0x37403085d70b96 0x1a402386fd004e) (w 0xc43a2825d1082 0x81406081fb0312 0x13aa030c21f0442 0x96445380550e92))) (q (q (w 0x81406086e500c2 0x1d242b24061842a 0x85c45485df00aa 0x30437280090416) (w 0x18fa02ac061040a 0x19fc3b8876f04b6 0x3c3198089029e 0x18e408180dd01ca)) (q (w 0x1a40188047004e 0x97411786470312 0x1d1437e884103f6 0x2410280550c2a) (w 0x2602f80610182 0x9e07081570345 0x4da018c0f10345 0x1ec0d580750212)))) (q (q (q (w 0xe2023c3ad094a 0x9642ef403982b2 0x32c01085f880ab 0x3ca010c5df110a) (w 0x162412f80730066 0x22140cb87170042 0xcfc10280550bbe 0x2212010c3f30012)) (q (w 0x8601085f10932 0x17aa019c2210bbd 0x840cc80558936 0xd4010c0330bee) (w 0xce256882d0bba 0xd617582e70581 0x84027813b0225 0xcc2fb85f50002))) (q (q (w 0x9c24084c68043 0x2ac259804101c2 0x2c02140338146 0x3a40b08194809f) (w 0x1b24378821300d6 0x54407785ed020e 0x17742f084590082 0x10c2fc84d1042a)) (q (w 0x16e42fa832b0016 0x12642f88037043e 0x842ed81d100aa 0xc640c3864a8083) (w 0x12cc0838395074a 0x177410f85b90082 0x10c2fc84d1042a 0x154195800b0932)))))))) (q (q (q (q (q (q (q (w 0xcc0cb40418bea 0x134413781990082 0x2c24c80430bf2 0x1062fa80550656) (w 0x1202fc42700ad 0xf4191843f006a 0xe9403583350c96 0x12cc0838377072a)) (q (w 0x1c7c14d805f089e 0x6c0b484e709f6 0xdc08685b90066 0x179403c842b043e) (w 0x17e426881d10082 0x17d424c85f10086 0x842ed85e10ada 0x2c19582150bba))) (q (q (w 0x1613780550332 0x1bca010c0af0305 0x2162002c619000a 0x5b420140338122) (w 0xf603f81b0806b 0x8d2020c13d0151 0x15619a83250646 0x17f431d80030c8d)) (q (w 0x1860d684c880bf 0x19614e81af0089 0x1722003c049000d 0x572024c68d0146) (w 0x1a024c0490176 0x11840f740078216 0x2ec410406788b2 0x1be14e80da80db)))) (q (q (q (w 0x16aa036c15700d9 0x16a403680210f12 0xddc05185970052 0x1ce07b820e8043) (w 0x1cc263847f0965 0x1f72010c0250042 0x94259407580e6 0x38422d805080ef)) (q (w 0x118c22c80051042 0x16bc03b844f08c2 0x1f7203bc0250932 0x1dc036872b0202) (w 0x167a010c0250042 0x842db805d0396 0x1742cf406d8b66 0x2600485fc80bb))) (q (q (w 0x1410b81b90c51 0x1de00b86430382 0x5c03b81df0ba9 0x1de0e28004802f) (w 0x1203cc4630009 0x674442407b908e 0x160e3800480ff 0x15a2032c3ed00c9)) (q (w 0x206009800d03ba 0xa6c0c988d10c75 0x181c005859a8107 0x5404040878bfa) (w 0x22605687788103 0xd9a03dc22700f5 0x25e0b981a302c6 0x8c2df821d00ed))))) (q (q (q (q (w 0x16c0ff40238baa 0xe60ac804d0072 0xb202dc1f9002d 0x72c00b402d843a) (w 0x5c000807f0133 0x12fc0d580188137 0xfc402a836f0db2 0x114c04a80df0916)) (q (w 0xd43a683ff08a2 0x18bc0b6810d1096 0xfcc195804f0aee 0x12ca00cc2870856) (w 0xa1c2158035089e 0x1fc05182410c66 0xfcc195804f0c86 0x12c03440358046))) (q (q (w 0x29c14286fb0e06 0x46c436881307fe 0xc841f9832b009e 0x12c21281d68097) (w 0x4408e404b840a 0x24102833f0096 0xcac02785fd0c86 0x49c0ed404b87e6)) (q (w 0x10f40e181930072 0x57a01cc35d009a 0x67c023823502f6 0x11c4052828908a2) (w 0x23401c842509ee 0x74436a805f006e 0x5b4065804b03ca 0x18cc32185770c5e)))) (q (q (q (w 0x13c04d80350032 0xde1f9805b0656 0xebc0c487e301f5 0x16c01c863b00be) (w 0x190c1f681430916 0xd400c8633006e 0x16c195804f0136 0x224a00cc22707e6)) (q (w 0x131a01ac1570176 0x1d201bc073004a 0x2ec32b404b804a 0xbc0d1405582ae) (w 0x94025805500bf 0x17e012805e80e7 0x55c02487890069 0x1b40a7805f06ee))) (q (q (w 0x12c25680730016 0x12424d88448093 0x88c011404983e6 0x1e404080270082) (w 0x18c012804b08c2 0x8dc259405f8092 0x12c012805f0936 0x54c11b81a280bf)) (q (w 0x12c012805f00e2 0x1264459405f8092 0xd4032c42900ca 0x110c0d180270176) (w 0x1b40a4814f02a6 0x144025805f0016 0x4e2005c049004a 0x104431981e90076)))))) (q (q (q (q (q (w 0xdc31d846b029a 0x21c06680d3015a 0xcac047811704be 0xfb4317806b045e) (w 0x14424c863f084a 0xe9c0118021004a 0x68c09081530082 0x124031800b00aa)) (q (w 0x9426580250096 0x8624d802a8017 0x2c01281330252 0x3140258081010a) (w 0x2c085800f0266 0x18ea013c02500a2 0x18cc1f6823b010a 0x12c013863f0cae))) (q (q (w 0x144085800f018a 0x9400581330932 0x11ac01f8020801f 0x2c0998129001e) (w 0x1bc459400f804a 0x1a408c83751126 0x132c263846b08f6 0x14c007814f0886)) (q (w 0x45408581330932 0x94028800b018a 0x24c259400b8096 0x1f42007c0250016) (w 0x3840078079043a 0xa0c02b400b8016 0x38400a800d0026 0x1184025802500a2)))) (q (q (q (w 0x66c03e802e801f 0x9e07081570043 0x2c02580251166 0x11c4015c46108be) (w 0x1e40b6800f089e 0x94013400f8056 0x9401040278016 0x19405a40218016)) (q (w 0xd2c23d8035000e 0x195c040800b098e 0x3400a80130506 0x12c013849b0b02) (w 0x1e010802500a2 0x72015c47b00c1 0xac07e400f801e 0x114007401d8216))) (q (q (w 0x3dc449801d016a 0xa0c00383a901a2 0x4c04085810412 0x9432b8015001a) (w 0x9c24d800b0096 0x8401581e2800f 0x2c00380bb03ea 0xb2003c1cb004a)) (q (w 0x5b429a800b8e86 0x5b40e8800a801b 0x3e04881fc8017 0x4e31f804f0d2d) (w 0x640b6800f00d9 0x18e200ac05b0026 0x126403b8015043a 0x5600381cb004a))))) (q (q (q (q (w 0x19c00a80290965 0x1c02d80250396 0x10c00c8638802b 0x62404480868033) (w 0x3421280fb02ee 0x4c10e80cb0c76 0xdd40de810e801b 0x1e4227800d02c6)) (q (w 0x126c25984850906 0x55c003805b0932 0x1b2006c025002a 0x1e4009800d0032) (w 0x55c24c84b30936 0x1c02d8025002a 0x68c078820e800f 0x55c00384b3090e))) (q (q (w 0x18ca003c025002a 0x36009804f0066 0x12cc0e784870061 0x1c00a8157004a) (w 0x25a009c00702aa 0x12cc009849b090e 0x540ab8007003e 0x3c40e74013804a)) (q (w 0x7c009810b0346 0x540128157000e 0x4c03d80228027 0x1e003801502ae) (w 0x1222009c3950045 0x1dc00b4015807a 0x18e400ec21d0033 0x86268805a803f)))) (q (q (q (w 0x16a012c08b00b5 0x11ec02d402788ea 0xae131805a8053 0x16a017c26100b5) (w 0x131c02d40318992 0x8e1d280228067 0x195a014c0290061 0x1852009c0230026)) (q (w 0xd740084023842e 0xd60e586448023 0x185201bc0250061 0x1610d8229000a) (w 0x1164000818b0029 0xb640028645000e 0x560e1801d0322 0x1c00180b90bf9))) (q (q (w 0x54002863b0c8a 0x72c35b4005803a 0x5400e863e802b 0xa60178028802b) (w 0x13da01dc17b0469 0x7a01ec28b02de 0x1fc00c403f8936 0x1a401580308083)) (q (w 0x18540098029004e 0x113c10b84b3039a 0x9e010816d08e2 0x47c034802f0045) (w 0x9401b81cd0066 0x740208021004e 0x7432180150032 0x11c4227800e8043))))))) (q (q (q (q (w 0xb3c00882c8801f 0x8411380188023 0xec2a940198132 0xccc24b83cd008e) (w 0x74436a808d0662 0x64212803d07da 0x20743f44021802a 0x4418580210012)) (q (w 0xa14319843d009a 0x114c22886e71096 0x32c0b68471089e 0x43178577002a) (w 0x191401f8019000e 0x4600b81cb003a 0xe4319801b0059 0x5b400c80030c76))) (q (q (w 0x1c42001c577002a 0x16430a81d9045e 0x240c48205039a 0x7432280030bfa) (w 0x4400b81cb0032 0x1e00380348007 0xe00b801d0006 0x174000800f007d)) (q (w 0x6400a801d0c8a 0xc00b816d0396 0x2c02e4009802a 0x6400e80150c8a) (w 0x32005c0170396 0x113c00f81a50106 0x62c00984b30936 0x1402e85fd0002)))) (q (q (w 0x72c00c801d0c8a 0x2400180170016 0x8a400e8017000e 0x126400e8619044e) (w 0x404c81788003 0xe86190452 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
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
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h28 h30 h44 h56 h58 h59 h60 h64 h84 h88 h94 h122
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u90 := (R u26 Z1288 26)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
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
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2456843 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u84 Z1425 84),(R (R Z2566 u58 58) u178 178),Z4038⟩,⟨Z387,(R u101 (R u65 Z1692 65) 101),Z2888,Z4116⟩,⟨(R Z702 u94 94),(R u37 (R u7 Z1974 7) 37),Z3384,(R Z702 u94 94)⟩,⟨(R u84 Z945 84),Z2342,Z3922,(R u84 Z945 84)⟩⟩,⟨⟨(R u65 Z63 65),(R u30 (R u26 Z1513 26) 30),(R (R Z2646 u113 113) u123 123),Z4057⟩,⟨Z481,Z1788,(R u57 Z3106 57),Z4140⟩,⟨Z758,(R u57 Z2067 57),Z3601,Z758⟩,⟨(R (R Z1099 u24 24) u150 150),Z2373,Z3946,(R (R Z1099 u24 24) u150 150)⟩⟩,⟨⟨(R u84 Z179 84),Z1568,(R u37 Z2703 37),Z4074⟩,⟨Z529,(R (R Z1844 u44 44) u164 164),(R (R (R Z3233 u59 59) u64 64) u191 191),(R Z4163 u56 56)⟩,⟨Z791,Z2185,Z3696,Z791⟩,⟨(R u88 (R u84 Z1219 84) 88),Z2420,Z3966,(R u88 (R u84 Z1219 84) 88)⟩⟩,⟨⟨(R u71 Z320 71),Z1594,Z2793,Z4099⟩,⟨Z595,(R u101 (R Z1904 u69 69) 101),(R Z3315 u124 124),Z595⟩,⟨(R u65 Z849 65),Z2264,Z3854,(R u65 Z849 65)⟩,⟨(R u30 (R u26 Z1305 26) 30),Z2480,Z4003,(R u30 (R u26 Z1305 26) 30)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R (R Z1443 u90 90) u124 124),Z2600,Z4042⟩,⟨Z440,Z1729,Z2906,(R Z4125 u56 56)⟩,⟨(R u7 Z713 7),(R u101 (R u71 Z2000 71) 101),Z3390,(R u7 Z713 7)⟩,⟨(R u84 Z952 84),Z2353,Z3928,(R u84 Z952 84)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u30 (R u26 Z1518 26) 30),(R u60 Z2655 60),(R Z4061 u56 56)⟩,⟨Z496,Z1814,(R u57 Z3123 57),Z4145⟩,⟨Z771,(R u57 Z2080 57),Z3632,Z771⟩,⟨(R u7 Z1148 7),Z2382,Z3951,(R u7 Z1148 7)⟩⟩,⟨⟨Z185,Z1580,(R u101 Z2729 101),Z4079⟩,⟨Z540,Z1867,(R (R Z3259 u123 123) u125 125),Z540⟩,⟨Z797,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3749,Z797⟩,⟨(R u88 (R u84 Z1225 84) 88),Z2437,Z3970,(R u88 (R u84 Z1225 84) 88)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1600,Z2802,Z4103⟩,⟨Z626,(R u37 Z1910 37),Z3320,Z626⟩,⟨(R u26 Z873 26),(R Z2274 u124 124),Z3896,(R u26 Z873 26)⟩,⟨Z1355,Z2486,Z4007,Z1355⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R Z2616 u59 59) u179 179),Z4048⟩,⟨(R u26 Z456 26),Z1753,(R u57 Z2926 57),Z4131⟩,⟨(R u71 Z736 71),Z2029,Z3430,(R u71 Z736 71)⟩,⟨(R u84 Z1020 84),Z2361,Z3936,(R u84 Z1020 84)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1554,(R u84 Z2677 84),Z4066⟩,⟨Z512,Z1821,(R u122 Z3201 122),(R Z4149 u56 56)⟩,⟨Z776,Z2126,Z3647,Z776⟩,⟨(R u71 Z1169 71),Z2389,Z3955,(R u71 Z1169 71)⟩⟩,⟨⟨Z287,Z1584,Z2760,Z4087⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R u37 Z1876 37),Z3292,(R (R (R Z571 u28 28) u44 44) u140 140)⟩,⟨Z801,(R (R Z2220 u105 105) u123 123),Z3794,Z801⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3974,(R u57 (R u26 Z1239 26) 57)⟩⟩,⟨⟨(R u7 Z339 7),(R u30 Z1609 30),(R Z2829 u56 56),Z4107⟩,⟨(R Z651 u69 69),(R u101 Z1934 101),Z3324,(R Z651 u69 69)⟩,⟨(R Z887 u20 20),(R u101 Z2311 101),Z3905,(R Z887 u20 20)⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),(R u57 Z2497 57),Z4011,(R (R (R Z1365 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨Z35,(R u30 (R u26 Z1506 26) 30),(R (R Z2641 u113 113) u123 123),Z4052⟩,⟨Z470,Z1763,(R u122 (R u121 Z2977 121) 122),Z4135⟩,⟨(R u71 Z745 71),Z2056,Z3500,(R u71 Z745 71)⟩,⟨Z1067,Z2368,Z3941,Z1067⟩⟩,⟨⟨Z141,Z1560,Z2685,Z4070⟩,⟨Z522,(R (R Z1839 u44 44) u164 164),Z3226,Z4157⟩,⟨Z785,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3665,Z785⟩,⟨(R u88 (R u84 Z1209 84) 88),Z2411,Z3961,(R u88 (R u84 Z1209 84) 88)⟩⟩,⟨⟨(R Z296 u69 69),Z1589,Z2781,Z4091⟩,⟨Z588,(R u101 Z1892 101),Z3305,Z588⟩,⟨Z809,Z2254,Z3821,Z809⟩,⟨(R u57 Z1250 57),Z2465,Z3979,(R u57 Z1250 57)⟩⟩,⟨⟨(R u71 Z365 71),(R u37 (R u1 Z1666 1) 37),Z2839,Z4112⟩,⟨(R u30 Z671 30),(R u101 Z1940 101),Z3351,(R u30 Z671 30)⟩,⟨Z928,Z2330,Z3910,Z928⟩,⟨(R (R Z1390 u89 89) u123 123),Z2560,Z4016,(R (R Z1390 u89 89) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z1426,(R (R Z2567 u58 58) u178 178),Z4039⟩,⟨(R u1 Z389 1),(R u101 (R u65 Z1698 65) 101),(R u88 Z2889 88),Z4118⟩,⟨(R Z703 u94 94),(R u101 (R u71 Z1988 71) 101),Z3385,(R Z703 u94 94)⟩,⟨(R u84 Z947 84),Z2343,Z3924,(R u84 Z947 84)⟩⟩,⟨⟨(R u65 Z68 65),(R u30 Z1514 30),Z2647,Z4058⟩,⟨Z484,Z1791,(R u57 Z3116 57),Z4141⟩,⟨Z764,(R u57 Z2070 57),Z3603,Z764⟩,⟨Z1121,Z2374,Z3947,Z1121⟩⟩,⟨⟨(R u84 Z181 84),Z1569,(R u37 Z2708 37),(R Z4075 u56 56)⟩,⟨Z531,Z1852,(R (R (R Z3234 u59 59) u64 64) u191 191),(R Z4164 u56 56)⟩,⟨Z794,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3743,Z794⟩,⟨(R u88 (R u84 Z1220 84) 88),Z2430,Z3967,(R u88 (R u84 Z1220 84) 88)⟩⟩,⟨⟨(R u71 Z321 71),Z1595,Z2794,Z4100⟩,⟨Z596,(R u37 Z1906 37),Z3317,Z596⟩,⟨(R (R Z859 u89 89) u113 113),Z2267,Z3866,(R (R Z859 u89 89) u113 113)⟩,⟨(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z2482,Z4004,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1447,Z2606,Z4043⟩,⟨Z444,Z1732,(R u57 Z2923 57),Z4128⟩,⟨(R u7 Z714 7),Z2011,Z3424,(R u7 Z714 7)⟩,⟨(R u88 (R u84 Z1001 84) 88),Z2354,Z3930,(R u88 (R u84 Z1001 84) 88)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u30 (R u26 Z1519 26) 30),(R u60 Z2661 60),Z4063⟩,⟨Z499,Z1817,(R u57 Z3124 57),Z4146⟩,⟨Z773,Z2117,Z3633,Z773⟩,⟨(R u7 Z1149 7),Z2383,Z3952,(R u7 Z1149 7)⟩⟩,⟨⟨(R u84 Z186 84),Z1581,(R u101 Z2742 101),Z4080⟩,⟨Z546,Z1868,(R (R Z3260 u123 123) u125 125),Z546⟩,⟨Z798,(R (R Z2217 u105 105) u123 123),Z3752,Z798⟩,⟨(R u88 (R u84 Z1226 84) 88),Z2439,Z3971,(R u88 (R u84 Z1226 84) 88)⟩⟩,⟨⟨Z334,Z1603,Z2806,Z4104⟩,⟨Z628,(R u37 Z1911 37),Z3321,Z628⟩,⟨(R u26 Z881 26),(R Z2275 u124 124),Z3898,(R u26 Z881 26)⟩,⟨Z1358,Z2487,Z4008,Z1358⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R Z2618 u59 59) u179 179),Z4049⟩,⟨(R u26 Z459 26),Z1756,(R u57 Z2927 57),Z4132⟩,⟨(R u71 Z739 71),(R Z2034 u56 56),Z3469,(R u71 Z739 71)⟩,⟨Z1051,Z2362,Z3937,Z1051⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1557,Z2679,Z4067⟩,⟨Z514,Z1822,(R (R Z3208 u94 94) u125 125),Z4151⟩,⟨Z777,Z2135,Z3651,Z777⟩,⟨(R u71 Z1171 71),Z2392,(R Z3956 u56 56),(R u71 Z1171 71)⟩⟩,⟨⟨Z290,Z1585,Z2772,Z4088⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u37 Z1885 37),Z3293,(R (R (R Z572 u28 28) u44 44) u140 140)⟩,⟨Z802,(R Z2221 u123 123),Z3795,Z802⟩,⟨(R u57 (R u26 Z1242 26) 57),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3975,(R u57 (R u26 Z1242 26) 57)⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R (R Z1631 u24 24) u28 28) u64 64) u160 160),Z2833,Z4108⟩,⟨Z652,(R u101 Z1936 101),Z3325,Z652⟩,⟨(R u84 Z891 84),(R u101 Z2317 101),Z3906,(R u84 Z891 84)⟩,⟨(R (R (R Z1366 u28 28) u59 59) u155 155),Z2541,Z4012,(R (R (R Z1366 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u30 (R u26 Z1507 26) 30),(R (R Z2642 u113 113) u123 123),Z4053⟩,⟨Z473,Z1765,(R u122 (R u121 Z2978 121) 122),(R Z4136 u56 56)⟩,⟨(R u71 Z746 71),Z2057,Z3501,(R u71 Z746 71)⟩,⟨(R Z1072 u69 69),Z2369,Z3943,(R Z1072 u69 69)⟩⟩,⟨⟨Z156,Z1562,(R u84 Z2689 84),Z4071⟩,⟨Z523,(R (R Z1840 u44 44) u164 164),Z3227,(R Z4158 u56 56)⟩,⟨Z787,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3666,Z787⟩,⟨(R u88 (R u84 Z1213 84) 88),Z2412,Z3963,(R u88 (R u84 Z1213 84) 88)⟩⟩,⟨⟨(R u7 Z304 7),Z1590,Z2783,Z4092⟩,⟨Z591,(R u101 Z1898 101),Z3306,Z591⟩,⟨(R u1 Z814 1),Z2256,Z3823,(R u1 Z814 1)⟩,⟨(R u57 Z1251 57),Z2472,Z4000,(R u57 Z1251 57)⟩⟩,⟨⟨(R u88 (R u71 Z368 71) 88),(R u37 (R u1 Z1672 1) 37),Z2841,Z4113⟩,⟨Z685,(R u37 (R u7 Z1962 7) 37),Z3352,Z685⟩,⟨Z932,Z2332,Z3915,Z932⟩,⟨(R (R Z1391 u89 89) u123 123),(R (R Z2562 u58 58) u178 178),Z4034,(R (R Z1391 u89 89) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u84 Z1428 84),(R Z2590 u113 113),Z4040⟩,⟨(R u65 Z424 65),Z1712,(R u88 Z2898 88),Z4120⟩,⟨(R Z704 u94 94),(R u101 (R u71 Z1997 71) 101),Z3386,(R Z704 u94 94)⟩,⟨(R u84 Z948 84),Z2344,Z3925,(R u84 Z948 84)⟩⟩,⟨⟨(R u65 Z69 65),(R u30 Z1515 30),(R u60 Z2649 60),Z4059⟩,⟨(R Z491 u90 90),Z1799,(R u57 Z3117 57),Z4142⟩,⟨Z768,(R u57 Z2074 57),Z3604,Z768⟩,⟨(R Z1127 u94 94),Z2375,Z3948,(R Z1127 u94 94)⟩⟩,⟨⟨(R u84 Z183 84),Z1571,(R u37 Z2712 37),Z4077⟩,⟨Z535,Z1858,(R (R (R Z3236 u59 59) u64 64) u191 191),Z4167⟩,⟨Z795,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3745,Z795⟩,⟨(R u88 (R u84 Z1221 84) 88),Z2432,Z3968,(R u88 (R u84 Z1221 84) 88)⟩⟩,⟨⟨(R u71 Z327 71),Z1597,Z2795,Z4101⟩,⟨Z597,(R u37 Z1907 37),Z3318,Z597⟩,⟨Z864,(R Z2270 u124 124),Z3868,Z864⟩,⟨Z1341,Z2484,Z4005,Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1487,Z2613,Z4044⟩,⟨(R u26 Z450 26),Z1735,(R u57 Z2924 57),Z4129⟩,⟨(R u7 Z723 7),Z2022,Z3425,(R u7 Z723 7)⟩,⟨(R u88 (R u84 Z1002 84) 88),Z2358,(R Z3932 u56 56),(R u88 (R u84 Z1002 84) 88)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u30 Z1524 30),(R (R Z2670 u20 20) u56 56),Z4064⟩,⟨Z503,Z1818,Z3158,Z4147⟩,⟨Z774,Z2122,Z3644,Z774⟩,⟨(R u88 (R u71 Z1163 71) 88),Z2385,Z3953,(R u88 (R u71 Z1163 71) 88)⟩⟩,⟨⟨(R u84 Z187 84),Z1582,(R (R Z2748 u113 113) u125 125),Z4085⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1869,(R Z3262 u123 123),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,⟨Z799,(R Z2218 u105 105),Z3753,Z799⟩,⟨(R u88 (R u84 Z1227 84) 88),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3972,(R u88 (R u84 Z1227 84) 88)⟩⟩,⟨⟨(R u7 Z336 7),Z1604,Z2817,Z4105⟩,⟨Z631,(R u37 Z1913 37),Z3322,Z631⟩,⟨(R u26 Z882 26),Z2276,Z3901,(R u26 Z882 26)⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),(R u57 Z2490 57),Z4009,(R (R (R Z1363 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u30 (R u26 Z1501 26) 30),Z2626,Z4050⟩,⟨(R u26 Z460 26),Z1759,(R u57 Z2928 57),Z4133⟩,⟨(R u71 Z740 71),Z2051,Z3491,(R u71 Z740 71)⟩,⟨Z1054,Z2365,Z3938,Z1054⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1558,(R u84 Z2680 84),Z4068⟩,⟨Z515,Z1824,Z3211,Z4152⟩,⟨Z778,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3661,Z778⟩,⟨(R u71 Z1172 71),Z2404,Z3958,(R u71 Z1172 71)⟩⟩,⟨⟨Z291,Z1586,(R Z2776 u56 56),Z4089⟩,⟨Z576,(R u37 (R Z1888 u5 5) 37),Z3298,Z576⟩,⟨Z803,(R (R Z2222 u105 105) u123 123),Z3810,Z803⟩,⟨(R u57 (R u26 Z1244 26) 57),Z2462,(R Z3976 u56 56),(R u57 (R u26 Z1244 26) 57)⟩⟩,⟨⟨(R u7 Z343 7),(R u88 Z1641 88),Z2834,Z4109⟩,⟨(R u30 Z664 30),(R u101 Z1937 101),Z3327,(R u30 Z664 30)⟩,⟨(R u84 Z902 84),(R (R Z2325 u105 105) u125 125),Z3908,(R u84 Z902 84)⟩,⟨(R Z1388 u89 89),Z2551,(R Z4013 u56 56),(R Z1388 u89 89)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u30 (R u26 Z1511 26) 30),(R Z2643 u113 113),Z4054⟩,⟨Z477,Z1773,(R u122 (R u121 Z2980 121) 122),Z4138⟩,⟨(R u71 Z748 71),Z2059,Z3505,(R u71 Z748 71)⟩,⟨Z1076,Z2370,Z3944,Z1076⟩⟩,⟨⟨(R Z162 u20 20),Z1563,(R u84 Z2692 84),Z4072⟩,⟨Z525,(R (R Z1842 u44 44) u164 164),Z3231,Z4160⟩,⟨Z788,(R Z2165 u105 105),Z3670,Z788⟩,⟨(R u88 (R u84 Z1215 84) 88),Z2414,Z3964,(R u88 (R u84 Z1215 84) 88)⟩⟩,⟨⟨(R u7 Z314 7),Z1591,Z2788,Z4094⟩,⟨Z593,(R u101 Z1899 101),Z3310,Z593⟩,⟨(R u1 Z821 1),Z2258,Z3824,(R u1 Z821 1)⟩,⟨(R u57 Z1254 57),Z2473,Z4001,(R u57 Z1254 57)⟩⟩,⟨⟨(R u71 Z369 71),(R u37 (R u1 Z1677 1) 37),Z2856,Z4114⟩,⟨(R Z699 u94 94),(R u37 (R u7 Z1971 7) 37),Z3359,(R Z699 u94 94)⟩,⟨Z935,Z2340,Z3916,Z935⟩,⟨(R Z1392 u123 123),(R (R Z2563 u58 58) u178 178),Z4035,(R Z1392 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u84 Z1437 84),Z2594,Z4041⟩,⟨(R (R Z436 u89 89) u105 105),Z1726,(R u88 Z2901 88),(R Z4124 u56 56)⟩,⟨(R u7 Z710 7),(R u101 (R u71 Z1999 71) 101),Z3388,(R u7 Z710 7)⟩,⟨(R u84 Z950 84),Z2345,Z3926,(R u84 Z950 84)⟩⟩,⟨⟨Z87,(R u30 (R u26 Z1517 26) 30),Z2650,Z4060⟩,⟨Z493,Z1813,(R u57 Z3118 57),(R Z4143 u56 56)⟩,⟨Z770,(R u57 Z2076 57),Z3613,Z770⟩,⟨Z1129,Z2376,Z3949,Z1129⟩⟩,⟨⟨(R u84 Z184 84),Z1572,(R u37 Z2716 37),Z4078⟩,⟨Z538,Z1866,(R (R Z3258 u123 123) u125 125),Z538⟩,⟨Z796,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3746,Z796⟩,⟨(R u88 Z1224 88),Z2435,Z3969,(R u88 Z1224 88)⟩⟩,⟨⟨(R u71 Z331 71),Z1598,Z2799,Z4102⟩,⟨Z598,(R u37 Z1908 37),Z3319,Z598⟩,⟨(R u26 Z869 26),(R Z2273 u124 124),Z3895,(R u26 Z869 26)⟩,⟨Z1353,Z2485,Z4006,Z1353⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R Z2615 u59 59) u179 179),(R Z4046 u56 56)⟩,⟨Z453,Z1751,(R u57 Z2925 57),Z4130⟩,⟨(R u71 Z733 71),Z2026,Z3427,(R u71 Z733 71)⟩,⟨(R u84 Z1004 84),Z2359,Z3935,(R u84 Z1004 84)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1553,Z2674,Z4065⟩,⟨Z509,Z1819,(R (R (R Z3179 u58 58) u64 64) u190 190),Z4148⟩,⟨Z775,Z2124,Z3645,Z775⟩,⟨(R u71 Z1167 71),Z2388,Z3954,(R u71 Z1167 71)⟩⟩,⟨⟨Z284,Z1583,Z2753,Z4086⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1870,(R (R Z3263 u123 123) u125 125),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,⟨Z800,(R (R Z2219 u105 105) u123 123),Z3756,Z800⟩,⟨(R u88 Z1228 88),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3973,(R u88 Z1228 88)⟩⟩,⟨⟨(R u7 Z338 7),Z1606,Z2824,Z4106⟩,⟨Z635,(R u101 Z1932 101),Z3323,Z635⟩,⟨(R u26 Z884 26),(R u37 Z2278 37),Z3902,(R u26 Z884 26)⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),(R u57 Z2493 57),Z4010,(R (R (R Z1364 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u30 (R u26 Z1505 26) 30),Z2639,Z4051⟩,⟨Z467,Z1761,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4134⟩,⟨(R u71 Z742 71),Z2054,Z3495,(R u71 Z742 71)⟩,⟨Z1058,Z2367,Z3939,Z1058⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1559,(R u84 Z2683 84),Z4069⟩,⟨Z519,Z1831,Z3225,(R Z4154 u56 56)⟩,⟨Z779,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3663,Z779⟩,⟨(R u71 Z1175 71),Z2409,Z3959,(R u71 Z1175 71)⟩⟩,⟨⟨Z293,Z1588,(R Z2777 u56 56),Z4090⟩,⟨Z579,(R u101 Z1890 101),Z3304,Z579⟩,⟨Z804,Z2253,Z3820,Z804⟩,⟨(R u57 (R u26 Z1245 26) 57),Z2463,Z3978,(R u57 (R u26 Z1245 26) 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z1655 u94 94),Z2837,(R Z4110 u56 56)⟩,⟨(R u30 Z668 30),(R u101 Z1938 101),Z3328,(R u30 Z668 30)⟩,⟨Z917,Z2329,Z3909,Z917⟩,⟨(R (R Z1389 u89 89) u123 123),Z2557,Z4015,(R (R Z1389 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u30 (R u26 Z1512 26) 30),(R (R Z2644 u113 113) u123 123),Z4056⟩,⟨Z479,Z1787,(R (R u122 (R Z2998 u90 90) 122) u124 124),Z4139⟩,⟨(R u71 Z751 71),Z2060,Z3506,(R u71 Z751 71)⟩,⟨(R u30 Z1085 30),Z2371,Z3945,(R u30 Z1085 30)⟩⟩,⟨⟨(R Z164 u20 20),Z1566,Z2700,Z4073⟩,⟨Z526,(R (R Z1843 u44 44) u164 164),(R (R (R Z3232 u59 59) u64 64) u191 191),Z4161⟩,⟨Z790,Z2170,Z3689,Z790⟩,⟨(R u88 Z1217 88),Z2418,Z3965,(R u88 Z1217 88)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1592,Z2790,(R Z4096 u56 56)⟩,⟨Z594,(R u101 Z1901 101),(R Z3311 u124 124),Z594⟩,⟨(R Z833 u145 145),Z2262,Z3825,(R Z833 u145 145)⟩,⟨(R u30 (R u26 Z1293 26) 30),Z2479,Z4002,(R u30 (R u26 Z1293 26) 30)⟩⟩,⟨⟨(R u88 (R u71 Z370 71) 88),(R u37 (R u1 Z1678 1) 37),Z2886,Z4115⟩,⟨(R Z701 u94 94),(R u37 (R u7 Z1973 7) 37),Z3382,(R Z701 u94 94)⟩,⟨(R Z940 u20 20),Z2341,Z3921,(R Z940 u20 20)⟩,⟨(R (R Z1393 u89 89) u123 123),(R (R Z2565 u58 58) u178 178),Z4037,(R (R Z1393 u89 89) u123 123)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
