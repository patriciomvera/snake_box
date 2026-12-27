import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s2478474 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3522847) (lf 286739) (lf 286739)) (lf 88521223381137) (lf 139101174472891) (lf 1843297)) (node (node (lf 9887797112474236461060) (lf 3457357) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 56628540153895) (lf 14295801989) (lf 1044962122311188646)) (node (node (lf 46731190509573) (lf 3219847) (lf 46731190509573) (lf 46731190509573)) (lf 33538393350187) (lf 1712209) (lf 7449944113)) (node (node (lf 1269787) (lf 117659958689846) (lf 1269787) (lf 1269787)) (lf 3959840803) (lf 136903762043093) (lf 14093884494345342271550))) (node (node (node (lf 4630585349) (lf 3195179) (lf 4630585349) (lf 4630585349)) (lf 11476967587) (lf 139100905906333) (lf 7181475939)) (node (node (lf 1433759) (lf 3391835) (lf 1433759) (lf 1433759)) (lf 8486322024707295297670) (lf 14564253833) (lf 15638241449)) (node (node (lf 117108525670533) (lf 15033491552) (lf 117108525670533) (lf 117108525670533)) (lf 8707709976289488486540) (lf 14698602707) (lf 811091)) (node (node (lf 120409073868947) (lf 15436611686) (lf 120409073868947) (lf 120409073868947)) (lf 103366241058964) (lf 6376087579) (lf 3285391))) (node (node (node (lf 188423) (lf 3408183) (lf 188423) (lf 188423)) (lf 55528894308389) (lf 140200686117047) (lf 55531981545509)) (node (node (lf 10805715081) (lf 3457381) (lf 10805715081) (lf 10805715081)) (lf 97318121824393) (lf 1794243) (lf 1941613)) (node (node (lf 84022336846697872777953286) (lf 16644243480) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 11745452199) (lf 121510330785989) (lf 2056315)) (node (node (lf 1302559) (lf 2031695) (lf 1302559) (lf 1302559)) (lf 104465886920854) (lf 53332555767885) (lf 3162383))) (node (node (node (lf 10268778629) (lf 3547567) (lf 10268778629) (lf 10268778629)) (lf 125905424130181) (lf 680003) (lf 1062975421309026468)) (node (node (lf 14161240211) (lf 3375473) (lf 14161240211) (lf 14161240211)) (lf 10994736874783114616866) (lf 15906513101) (lf 1135037413930401964)) (node (node (lf 1253401) (lf 126455112319016) (lf 1253401) (lf 1253401)) (lf 106114751783085) (lf 119311441748167) (lf 16980598973)) (node (node (lf 12819095707) (lf 16913268832) (lf 12819095707) (lf 12819095707)) (lf 855787295844155546) (lf 8265136760400524181660) (lf 3408153)))) (node (node (node (node (lf 1335429) (lf 3522851) (lf 1335429) (lf 1335429)) (lf 123705863905425) (lf 103916399599773) (lf 53332689952801)) (node (node (lf 95118293082253) (lf 3424597) (lf 95118293082253) (lf 95118293082253)) (lf 88859811120685952352403462) (lf 125908377182341) (lf 7047274597)) (node (node (lf 99516071190675) (lf 3408255) (lf 99516071190675) (lf 99516071190675)) (lf 90673421184014633310388236) (lf 15101206673) (lf 1657385143260479568)) (node (node (lf 50031738724379) (lf 12886425658) (lf 50031738724379) (lf 50031738724379)) (lf 33538930286629) (lf 136903762043033) (lf 17114800321))) (node (node (node (lf 4630814725) (lf 3440941) (lf 4630814725) (lf 4630814725)) (lf 15235113123) (lf 69823216705591) (lf 106993846205060452603936802)) (node (node (lf 1140957193) (lf 3318163) (lf 1140957193) (lf 1140957193)) (lf 31339370061863) (lf 15637979273) (lf 7449976939)) (node (node (lf 7822122132367603810436) (lf 2031751) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3288719399) (lf 1744981) (lf 2056419)) (node (node (lf 15944730714125) (lf 14227767363) (lf 15944730714125) (lf 15944730714125)) (lf 65425170161703) (lf 16846135515) (lf 3424517))) (node (node (node (lf 1237127) (lf 3522871) (lf 1237127) (lf 1237127)) (lf 55528894275589) (lf 140200551866543) (lf 13134568226422340206628)) (node (node (lf 14027071633) (lf 3408231) (lf 14027071633) (lf 14027071633)) (lf 8560081976655523119240) (lf 1679437) (lf 7315693645)) (node (node (lf 100615582834835) (lf 12886179868) (lf 100615582834835) (lf 100615582834835)) (lf 16040452263) (lf 121510330671253) (lf 8255266875)) (node (node (lf 2080595991) (lf 117661971955796) (lf 2080595991) (lf 2080595991)) (lf 31339772715033) (lf 123709890978005) (lf 3293455))) (node (node (node (lf 11342585993) (lf 3342661) (lf 11342585993) (lf 11342585993)) (lf 125906229436549) (lf 1728707) (lf 61029808365639)) (node (node (lf 29138736029715) (lf 3482023) (lf 29138736029715) (lf 29138736029715)) (lf 102816082665643) (lf 15906611405) (lf 7449960495)) (node (node (lf 31338296188951) (lf 12886310956) (lf 31338296188951) (lf 31338296188951)) (lf 106114751766673) (lf 999917878962176150) (lf 16980484285)) (node (node (lf 14966841503) (lf 16913301604) (lf 14966841503) (lf 14966841503)) (lf 1126004372998013082) (lf 53332690034775) (lf 3522841)))) (node (node (node (node (lf 1335443) (lf 3309863) (lf 1335443) (lf 1335443)) (lf 8265006124671624741008) (lf 106115557138589) (lf 12986944728738600517712)) (node (node (lf 112711552966797) (lf 3359063) (lf 112711552966797) (lf 112711552966797)) (lf 100617059377319) (lf 12027736546106338197510) (lf 136904835916005)) (node (node (lf 117110136283283) (lf 3539327) (lf 117110136283283) (lf 117110136283283)) (lf 103915460059301) (lf 6107603027) (lf 1657384043480219696)) (node (node (lf 10404369013426501156891) (lf 1572931) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 11363464596172608782356) (lf 136903762026649) (lf 16711950529))) (node (node (node (lf 13221568645) (lf 3244337) (lf 13221568645) (lf 13221568645)) (lf 29139809902627) (lf 69823216672799) (lf 15772475619)) (node (node (lf 5435957257) (lf 3473761) (lf 5435957257) (lf 5435957257)) (lf 89464347826477860678582308) (lf 1044949476048404616) (lf 109412288176133265261609002)) (node (node (lf 17044108140563) (lf 17046757502) (lf 17044108140563) (lf 17044108140563)) (lf 4228243499) (lf 51132995510293) (lf 8523800679)) (node (node (lf 88521223397517) (lf 15436636262) (lf 88521223397517) (lf 88521223397517)) (lf 93696104703966975552176150) (lf 14967070875) (lf 3547567))) (node (node (node (lf 22541666164741) (lf 3522875) (lf 22541666164741) (lf 22541666164741)) (lf 99517413499043) (lf 9371806279240076607646) (lf 130307766132963)) (node (node (lf 1543675923) (lf 3539303) (lf 1543675923) (lf 1543675923)) (lf 1400875) (lf 7315497029) (lf 139104127639781)) (node (node (lf 118209782161559) (lf 126454307012636) (lf 118209782161559) (lf 118209782161559)) (lf 3288719405) (lf 990909030104334484) (lf 16980599003)) (node (node (lf 6375596055) (lf 16913170516) (lf 6375596055) (lf 6375596055)) (lf 34638710399003) (lf 139103053766813) (lf 3358995))) (node (node (node (lf 24740152582149) (lf 3342663) (lf 24740152582149) (lf 24740152582149)) (lf 8412526037914533249156) (lf 46734412128261) (lf 108203214755541699262988326)) (node (node (lf 46732801122323) (lf 3391859) (lf 46732801122323) (lf 46732801122323)) (lf 129205167038635) (lf 663631) (lf 69826438324327)) (node (node (lf 84628054252200188107194376) (lf 12886376500) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 864788446912512144) (lf 1777753) (lf 69827243663455)) (node (node (lf 53328528793625) (lf 139653412798566) (lf 53328528793625) (lf 53328528793625)) (lf 33539064438813) (lf 69825498701855) (lf 3326235)))) (node (node (node (node (lf 1089541) (lf 3424553) (lf 1089541) (lf 1089541)) (lf 2885984291) (lf 139101174472861) (lf 12986944727638820388896)) (node (node (lf 9961593105864873607174) (lf 3490135) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 127005875298467) (lf 13356277897) (lf 136904835915945)) (node (node (lf 99516071190661) (lf 1572871) (lf 99516071190661) (lf 99516071190661)) (lf 130304007577741) (lf 102157552558725185994768402) (lf 974899)) (node (node (lf 102814874558611) (lf 14228652116) (lf 102814874558611) (lf 102814874558611)) (lf 12617949348) (lf 9150593986187843240088) (lf 3187075))) (node (node (node (lf 13221666949) (lf 3473717) (lf 13221666949) (lf 13221666949)) (lf 29140078370853) (lf 106115691405471) (lf 1876069)) (node (node (lf 82209907429036952849055752) (lf 3309923) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 89464347826477860678565896) (lf 12175328519692063703106) (lf 16846282987)) (node (node (lf 47830836387863) (lf 116558433779736) (lf 47830836387863) (lf 47830836387863)) (lf 7449600047) (lf 12544200348022960848916) (lf 7986798647)) (node (node (lf 8117414157133615939732) (lf 2064579) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 104465886920854) (lf 1810525) (lf 3326217))) (node (node (node (lf 84122371432581) (lf 3309885) (lf 84122371432581) (lf 84122371432581)) (lf 95119098552453) (lf 12953559201) (lf 128108474179749)) (node (node (lf 10403094675) (lf 3457387) (lf 10403094675) (lf 10403094675)) (lf 58826892337187) (lf 7315496973) (lf 139104127590573)) (node (node (lf 6715326495144419672198) (lf 98967321215016) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 3288702993) (lf 103367511432038939215151174) (lf 16846250171)) (node (node (lf 10805829783) (lf 16644751446) (lf 10805829783) (lf 10805829783)) (lf 94905178115550791936065562) (lf 121510330736797) (lf 3227927))) (node (node (node (lf 42333143932933) (lf 3260747) (lf 42333143932933) (lf 42333143932933)) (lf 30239321546787) (lf 11953940561512599404548) (lf 127008828350631)) (node (node (lf 29138736029701) (lf 3539315) (lf 29138736029701) (lf 29138736029701)) (lf 837765199746654370) (lf 1712335) (lf 1144045712428351662)) (node (node (lf 972865490711134356) (lf 16912908340) (lf 972865490711134356) (lf 972865490711134356)) (lf 3557187603) (lf 53332287332377) (lf 14093884496544902529118)) (node (lf 53328528744465) (lf 1423171020843745308) (lf 122610245099679) (lf 3490077))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3178785) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 106113677893785) (lf 103916399665325) (lf 53332690051161)) (node (node (lf 9887797121270329483268) (lf 3227987) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 56628540137507) (lf 15369543813) (lf 1071984270166769830)) (node (node (lf 46732801187861) (lf 3416479) (lf 46732801187861) (lf 46732801187861)) (lf 33538124898341) (lf 6510223437) (lf 7449747505)) (node (node (lf 32437673631771) (lf 16644489270) (lf 32437673631771) (lf 32437673631771)) (lf 3959840787) (lf 119311441764505) (lf 17114718399))) (node (node (node (lf 2483134469) (lf 3244331) (lf 2483134469) (lf 2483134469)) (lf 15235063971) (lf 9298023808194401632412) (lf 6778806307)) (node (node (lf 1695903) (lf 3490139) (lf 1695903) (lf 1695903)) (lf 1384489) (lf 15637995657) (lf 16712016041)) (node (node (lf 117110136348821) (lf 15301927012) (lf 117110136348821) (lf 117110136348821)) (lf 8707709974640019669132) (lf 14430134419) (lf 811059)) (node (node (lf 981871590655615122) (lf 2031808) (lf 981871590655615122) (lf 981871590655615122)) (lf 1499191) (lf 104576584825608357357961242) (lf 3293443))) (node (node (node (lf 319495) (lf 3424567) (lf 319495) (lf 319495)) (lf 55528088969221) (lf 105015911309487) (lf 57731139018789)) (node (node (lf 11879456905) (lf 3506533) (lf 11879456905) (lf 11879456905)) (lf 128104984289447) (lf 1925315) (lf 7315742821)) (node (node (lf 84023517438318590189256710) (lf 16912678936) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12819226795) (lf 121510330785941) (lf 8523833451)) (node (node (lf 2214846487) (lf 2031823) (lf 2214846487) (lf 2214846487)) (lf 104465886920854) (lf 53332555767837) (lf 3211535))) (node (node (node (lf 11342520453) (lf 3178821) (lf 11342520453) (lf 11342520453)) (lf 99517413499013) (lf 811075) (lf 1062977070777794724)) (node (node (lf 945840594210685075) (lf 3408241) (lf 945840594210685075) (lf 945840594210685075)) (lf 10994736881380318609451) (lf 14832738501) (lf 1957999)) (node (node (lf 18143619768341) (lf 16644374568) (lf 18143619768341) (lf 18143619768341)) (lf 106114751783081) (lf 119311441649815) (lf 139105067180253)) (node (node (lf 14966579355) (lf 139653010145376) (lf 14966579355) (lf 14966579355)) (lf 1126004373065261226) (lf 9298167940976811344028) (lf 3424537)))) (node (node (node (node (lf 1597573) (lf 3162407) (lf 1597573) (lf 1597573)) (lf 123708011454617) (lf 139100906021037) (lf 53332555800657)) (node (node (lf 112710479126669) (lf 3473749) (lf 112710479126669) (lf 112710479126669)) (lf 96218610196643) (lf 8412670172895966150788) (lf 57731273498665)) (node (node (lf 117108257235091) (lf 3441023) (lf 117108257235091) (lf 117108257235091)) (lf 90673421238057828838834188) (lf 1008921229322190992) (lf 1657385143260479536)) (node (node (lf 50029859659795) (lf 116560715481146) (lf 50029859659795) (lf 50029859659795)) (lf 33538930286613) (lf 15101272277) (lf 16980582625))) (node (node (node (lf 78582687194285503361908741) (lf 3457325) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1017906985415508131) (lf 69823216705583) (lf 15504023779)) (node (node (lf 5435957261) (lf 3375457) (lf 5435957261) (lf 5435957261)) (lf 57728185999399) (lf 15638143185) (lf 7315742763)) (node (node (lf 7822230218758660702340) (lf 2064391) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 4228259887) (lf 51132995625029) (lf 2056403)) (node (node (lf 85837127537679366701088780) (lf 15033172035) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 93694038668630720082395158) (lf 14832853147) (lf 3449251))) (node (node (node (lf 1368199) (lf 3359035) (lf 1368199) (lf 1368199)) (lf 95119098552483) (lf 140200551866527) (lf 13134550210374361710628)) (node (node (lf 14027202705) (lf 3424615) (lf 14027202705) (lf 14027202705)) (lf 1044928033423917192) (lf 6241787981) (lf 7315693613)) (node (node (lf 118207768879251) (lf 13087506460) (lf 118207768879251) (lf 118207768879251)) (lf 16040583343) (lf 990910679573217476) (lf 8255135803)) (node (node (lf 4228112411) (lf 123159530176596) (lf 4228112411) (lf 4228112411)) (lf 31339638497305) (lf 139103322218715) (lf 3326223))) (node (node (node (lf 11342651529) (lf 3211591) (lf 11342651529) (lf 11342651529)) (lf 6641602578041397330052) (lf 1859779) (lf 56631493189671)) (node (node (lf 46730922074131) (lf 3506545) (lf 46730922074131) (lf 46730922074131)) (lf 129204361732267) (lf 14832738445) (lf 8523735143)) (node (node (lf 84628054252200188107210772) (lf 16644407340) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 106114751733905) (lf 972895731106496662) (lf 16980353213)) (node (node (lf 1318945) (lf 139653278580836) (lf 1318945) (lf 1318945)) (lf 1548349) (lf 69825498701915) (lf 3195163)))) (node (node (node (node (lf 1597587) (lf 3326247) (lf 1597587) (lf 1597587)) (lf 8265006124671490523280) (lf 139101174472885) (lf 12986944728738600517664)) (node (node (lf 918820095555379332) (lf 3408215) (lf 918820095555379332) (lf 918820095555379332)) (lf 127005338443943) (lf 15503909063) (lf 15638257893)) (node (node (lf 86321931657349) (lf 10470088732) (lf 86321931657349) (lf 86321931657349)) (lf 95119232770189) (lf 5704933395) (lf 1007735)) (node (node (lf 10404369013426501148690) (lf 1597632) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 11363446580124630417428) (lf 16711950553) (lf 139654890193120))) (node (node (node (lf 10000375941) (lf 3375413) (lf 10000375941) (lf 10000375941)) (lf 55528088969251) (lf 11732412989545260630046) (lf 15504007331)) (node (node (lf 3288604689) (lf 3490145) (lf 3288604689) (lf 3288604689)) (lf 89464347790445215167578120) (lf 1044953874094915720) (lf 16040960235)) (node (node (lf 30238247673875) (lf 92369177608216) (lf 30238247673875) (lf 30238247673875)) (lf 7449468971) (lf 12544200349672429731908) (lf 8523800663)) (node (node (lf 121506840682651) (lf 2031683) (lf 121506840682651) (lf 121506840682651)) (lf 93696104730989123407757334) (lf 14698569883) (lf 3178761))) (node (node (node (lf 22541666230281) (lf 3178813) (lf 22541666230281) (lf 22541666230281)) (lf 125905692565667) (lf 12953575613) (lf 130307497681093)) (node (node (lf 1812127763) (lf 3359083) (lf 1812127763) (lf 1812127763)) (lf 25841543503907) (lf 5167947789) (lf 130307900350637)) (node (node (lf 100615985488019) (lf 16644276252) (lf 100615985488019) (lf 100615985488019)) (lf 3288719401) (lf 990910679573102740) (lf 16980598971)) (node (node (lf 6375858207) (lf 139652204838996) (lf 6375858207) (lf 6375858207)) (lf 34638576050203) (lf 139103322218709) (lf 3490067))) (node (node (node (lf 24740957921293) (lf 3162443) (lf 24740957921293) (lf 24740957921293)) (lf 8412526040113556504708) (lf 55530505150469) (lf 108203214782563847118569510)) (node (node (lf 15944596496389) (lf 3424627) (lf 15944596496389) (lf 15944596496389)) (lf 102816082649251) (lf 647239) (lf 131407411994799)) (node (node (lf 119307817394327) (lf 13087703092) (lf 119307817394327) (lf 119307817394327)) (lf 3691421747) (lf 53332287348821) (lf 69827243663423)) (node (node (lf 18143888220177) (lf 2064632) (lf 18143888220177) (lf 18143888220177)) (lf 33538661785629) (lf 69825364451415) (lf 3375389)))) (node (node (node (node (lf 872488965) (lf 3457321) (lf 872488965) (lf 872488965)) (lf 2886000675) (lf 103915996946589) (lf 8302034753247350751392)) (node (node (lf 1302673) (lf 3539287) (lf 1302673) (lf 1302673)) (lf 127005875364007) (lf 14564335815) (lf 15638257833)) (node (node (lf 117108257235077) (lf 1572999) (lf 117108257235077) (lf 117108257235077)) (lf 130303739076749) (lf 14430150867) (lf 1007715)) (node (node (lf 120409073885339) (lf 14362869846) (lf 120409073885339) (lf 120409073885339)) (lf 12617949332) (lf 1794139) (lf 3195139))) (node (node (node (lf 13221798021) (lf 3506485) (lf 13221798021) (lf 13221798021)) (lf 24741763391493) (lf 140200686117051) (lf 57731139264581)) (node (node (lf 9731940489) (lf 3375461) (lf 9731940489) (lf 9731940489)) (lf 97318121824421) (lf 1679555) (lf 16040943787)) (node (node (lf 47832447000599) (lf 117657945423896) (lf 47832447000599) (lf 47832447000599)) (lf 11879702699) (lf 12544200349672429617172) (lf 7986667575)) (node (node (lf 8117414157133615939724) (lf 17046683715) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 12752183462) (lf 53332555817045) (lf 3178765))) (node (node (node (lf 92918464454789) (lf 3326269) (lf 92918464454789) (lf 92918464454789)) (lf 125905692598437) (lf 869299194305052832) (lf 1062977070778040516)) (node (node (lf 14161191059) (lf 3506539) (lf 14161191059) (lf 14161191059)) (lf 58827831877675) (lf 100344827939109294114897932) (lf 130307497500845)) (node (node (lf 7895918115861830975622) (lf 100066832859176) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 3288670225) (lf 103367511432038939215151126) (lf 16846119099)) (node (node (lf 12819112095) (lf 16913186902) (lf 12819112095) (lf 12819112095)) (lf 94905178124557991190806554) (lf 139103053717661) (lf 3277079))) (node (node (node (lf 42334217674757) (lf 3293515) (lf 42334217674757) (lf 42334217674757)) (lf 56627600613411) (lf 14295867589) (lf 131407143297191)) (node (node (lf 46730922074117) (lf 3252619) (lf 46730922074117) (lf 46730922074117)) (lf 1053937981860438178) (lf 1695943) (lf 7449976913)) (node (node (lf 972861642219094152) (lf 139650057355316) (lf 972861642219094152) (lf 972861642219094152)) (lf 3959873587) (lf 1549291054346977304) (lf 14093884496544902529086)) (node (lf 10625473221738958618640) (lf 106115557187765) (lf 9371954918371161129118) (lf 3522845))))) (node (node (node (node (node (lf 1106053) (lf 3359011) (lf 1106053) (lf 1106053)) (lf 106113677893777) (lf 103916399665309) (lf 53332690051153)) (node (node (lf 86321394720901) (lf 3375445) (lf 86321394720901) (lf 86321394720901)) (lf 56628540203047) (lf 125908377247941) (lf 1071983720075411622)) (node (node (lf 46732801122309) (lf 3359103) (lf 46732801122309) (lf 46732801122309)) (lf 33538393350181) (lf 6510223377) (lf 7315529777)) (node (node (lf 32437539397651) (lf 16912924726) (lf 32437539397651) (lf 32437539397651)) (lf 1482805) (lf 16711885015) (lf 17114833145))) (node (node (node (lf 4630618117) (lf 3309867) (lf 4630618117) (lf 4630618117)) (lf 11476983971) (lf 1564735) (lf 7181492323)) (node (node (lf 927837191354318982) (lf 3539291) (lf 927837191354318982) (lf 927837191354318982)) (lf 22542605918217) (lf 15638143173) (lf 1117020816129425576)) (node (node (lf 117110136283269) (lf 15436144742) (lf 117110136283269) (lf 117110136283269)) (lf 8707709976289488437388) (lf 14698569875) (lf 679987)) (node (node (lf 981886983952621714) (lf 2064576) (lf 981886983952621714) (lf 981886983952621714)) (lf 34638441930791) (lf 14967087323) (lf 3326211))) (node (node (node (lf 581639) (lf 3473719) (lf 581639) (lf 581639)) (lf 29140078338053) (lf 105015911309471) (lf 59930162274341)) (node (node (lf 14026940553) (lf 3539301) (lf 14026940553) (lf 14026940553)) (lf 792726454291169416) (lf 1925339) (lf 7315742765)) (node (node (lf 84023517546408279781031942) (lf 139648178307096) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 16040452267) (lf 117112149942421) (lf 8523833435)) (node (node (lf 4228128799) (lf 2064463) (lf 4228128799) (lf 4228128799)) (lf 31339772813353) (lf 53332555702301) (lf 3244303))) (node (node (node (lf 92919001391241) (lf 3195205) (lf 92919001391241) (lf 92919001391241)) (lf 125906229502117) (lf 1614019) (lf 1892455)) (node (node (lf 1220629) (lf 3441009) (lf 1220629) (lf 1220629)) (lf 10994736881380318601250) (lf 15906480325) (lf 7449960551)) (node (node (lf 13745439023113) (lf 16912810024) (lf 13745439023113) (lf 13745439023113)) (lf 106114751766697) (lf 118211661586583) (lf 139105067180221)) (node (node (lf 12819095703) (lf 126459138850916) (lf 12819095703) (lf 12819095703)) (lf 1126004373065261210) (lf 9298167940976408625308) (lf 3473689)))) (node (node (node (node (lf 1204359) (lf 3211559) (lf 1204359) (lf 1204359)) (lf 8265006124671624773784) (lf 139100906021021) (lf 53332555735073)) (node (node (lf 112711552868493) (lf 3490133) (lf 112711552868493) (lf 112711552868493)) (lf 100616656707747) (lf 1630279) (lf 7047274537)) (node (node (lf 99516339626131) (lf 3473791) (lf 99516339626131) (lf 99516339626131)) (lf 90673421238059478307602444) (lf 1728595) (lf 1657385143260282928)) (node (node (lf 50031738740763) (lf 16644522042) (lf 50031738740763) (lf 50031738740763)) (lf 93089501971846011145191444) (lf 16711885013) (lf 16980582593))) (node (node (node (lf 10000343173) (lf 3522861) (lf 10000343173) (lf 10000343173)) (lf 1351717) (lf 69823216705567) (lf 15772459235)) (node (node (lf 2214731785) (lf 3408225) (lf 2214731785) (lf 2214731785)) (lf 57727112241161) (lf 1044953874766020804) (lf 7449960547)) (node (node (lf 7822230220957683957892) (lf 2064519) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 7449485359) (lf 46734814781461) (lf 1859795)) (node (node (lf 85837127663781805736280084) (lf 15033983072) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 93696104730989123407855654) (lf 14967070931) (lf 3482023))) (node (node (node (lf 1630343) (lf 3391803) (lf 1630343) (lf 1630343)) (lf 99517145063587) (lf 9371810785588751483038) (lf 13134568224772871192612)) (node (node (lf 7674638256168252833928) (lf 3457383) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1044931881915957384) (lf 5436448781) (lf 7315497005)) (node (node (lf 100615985504407) (lf 13892812828) (lf 100615985504407) (lf 100615985504407)) (lf 8781505959783715651750) (lf 990910679573217428) (lf 17114833147)) (node (node (lf 6375596059) (lf 125358553464916) (lf 6375596059) (lf 6375596059)) (lf 1531963) (lf 139103053766869) (lf 3375377))) (node (node (node (lf 6198790635083801870468) (lf 3227975) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 8412526040113757855906) (lf 1613893) (lf 108203214782563847118798918)) (node (node (lf 29139004465171) (lf 3539313) (lf 29139004465171) (lf 29139004465171)) (lf 102815948431523) (lf 15906480269) (lf 7449927727)) (node (node (lf 84628054252196339615170568) (lf 16912842796) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 797232803100295312) (lf 999917878962077846) (lf 1139548160517701820)) (node (node (lf 18144022470681) (lf 16644882534) (lf 18144022470681) (lf 18144022470681)) (lf 33539064504365) (lf 69825498701911) (lf 3244315)))) (node (node (node (node (lf 1597603) (lf 3375401) (lf 1597603) (lf 1597603)) (lf 1335331) (lf 106115557073053) (lf 12986944728738600452128)) (node (node (lf 918828891648401540) (lf 3424599) (lf 918828891648401540) (lf 918828891648401540)) (lf 127005875314855) (lf 8486466157489704943750) (lf 128108608659625)) (node (node (lf 99516339658901) (lf 12080701492) (lf 99516339658901) (lf 99516339658901)) (lf 130303739125901) (lf 6107619411) (lf 974947)) (node (node (lf 102815008792731) (lf 1572943) (lf 102815008792731) (lf 102815008792731)) (lf 11363464594523139899412) (lf 15101272217) (lf 139654889996480))) (node (node (node (lf 11074117765) (lf 3391797) (lf 11074117765) (lf 11074117765)) (lf 29140078338083) (lf 106115691405495) (lf 15772442787)) (node (node (lf 5436088337) (lf 3514795) (lf 5436088337) (lf 5436088337)) (lf 89464347826474012186542088) (lf 1044953874766020744) (lf 15906726115)) (node (node (lf 47830433718291) (lf 12886147096) (lf 47830433718291) (lf 47830433718291)) (lf 4228243495) (lf 12544200349672429731860) (lf 8523800631)) (node (node (lf 121506572230805) (lf 2031811) (lf 121506572230805) (lf 121506572230805)) (lf 93696104730988573316399126) (lf 16846119067) (lf 3211529))) (node (node (node (lf 9739988966106397196292) (lf 3244349) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 125906229436579) (lf 12953575601) (lf 130307497681061)) (node (node (lf 82814444134824463330082835) (lf 3391851) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 32438747504683) (lf 7315628109) (lf 139104127639725)) (node (node (lf 118209782145171) (lf 16912711708) (lf 118209782145171) (lf 118209782145171)) (lf 26941055115281) (lf 1761367) (lf 17114816731)) (node (node (lf 86441664369572614550798358) (lf 123159664394326) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 94905178124558541550665770) (lf 123709890928797) (lf 3162391))) (node (node (node (lf 42334217707533) (lf 3195211) (lf 42334217707533) (lf 42334217707533)) (lf 8412526040113757855876) (lf 55531042021381) (lf 128108608643239)) (node (node (lf 29139004497941) (lf 3473779) (lf 29139004497941) (lf 29139004497941)) (lf 129205167055019) (lf 778319) (lf 1144045712696983758)) (node (node (lf 720660063086346376) (lf 13893009460) (lf 720660063086346376) (lf 720660063086346376)) (lf 3959857203) (lf 48934106603545) (lf 69827243532351)) (node (node (lf 53328528777241) (lf 17047683198) (lf 53328528777241) (lf 53328528777241)) (lf 1423171021246464044) (lf 123710025195735) (lf 3391773)))) (node (node (node (node (lf 1409359877) (lf 3506473) (lf 1409359877) (lf 1409359877)) (lf 87650737709102135901454371) (lf 139100905971885) (lf 1859683)) (node (node (lf 1433745) (lf 3342681) (lf 1433745) (lf 1433745)) (lf 6715398561535624495238) (lf 15638077639) (lf 16712016101)) (node (node (lf 117110136316053) (lf 1597575) (lf 117110136316053) (lf 117110136316053)) (lf 6936768500368374268044) (lf 14698586323) (lf 1007699)) (node (node (lf 102815008776339) (lf 15033958496) (lf 102815008776339) (lf 102815008776339)) (lf 12148048020) (lf 6376104027) (lf 3227907))) (node (node (node (lf 7231862348606289805445) (lf 3522869) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 55528357437477) (lf 106115691372719) (lf 57731139264549)) (node (node (lf 10805715085) (lf 3391845) (lf 10805715085) (lf 10805715085)) (lf 92919941079177) (lf 1794253) (lf 15772442795)) (node (node (lf 30238650327059) (lf 123155503644696) (lf 30238650327059) (lf 30238650327059)) (lf 12819243183) (lf 121510599237843) (lf 16712016089)) (node (node (lf 8117414155484147122316) (lf 17047249022) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 12752183446) (lf 53332555816989) (lf 3260685))) (node (node (node (lf 9731907717) (lf 3277119) (lf 9731907717) (lf 9731907717)) (lf 99517145063557) (lf 565315) (lf 1062977070778040484)) (node (node (lf 10403111059) (lf 3539307) (lf 10403111059) (lf 10403111059)) (lf 58827831894059) (lf 14027432133) (lf 139104127393965)) (node (node (lf 7896026205551489900678) (lf 12886278184) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 11215841098488869093392) (lf 103367511405016791359471638) (lf 16980599021)) (node (node (lf 14966595743) (lf 139652339056726) (lf 14966595743) (lf 14966595743)) (lf 105015911211163) (lf 139103053652125) (lf 3326231))) (node (node (node (lf 42334217805837) (lf 3342667) (lf 42334217805837) (lf 42334217805837)) (lf 30239724216359) (lf 15369609413) (lf 1071984270166999238)) (node (node (lf 46732801155093) (lf 3449251) (lf 46732801155093) (lf 46732801155093)) (lf 1053944579064422562) (lf 1827023) (lf 7449976881)) (node (node (lf 972865490711134344) (lf 102266795671606) (lf 972865490711134344) (lf 972865490711134344)) (lf 3691405347) (lf 123709622509781) (lf 14093884496544902398014)) (node (lf 106113677910173) (lf 106115557187757) (lf 9371954918370892693662) (lf 3359007))))) (node (node (node (node (node (lf 1204357) (lf 3506467) (lf 1204357) (lf 1204357)) (lf 106113677861009) (lf 139100906021045) (lf 53332690051105)) (node (node (lf 95117487743109) (lf 3391829) (lf 95117487743109) (lf 95117487743109)) (lf 88859811084653856798556166) (lf 125907840311429) (lf 1908841)) (node (node (lf 86321931657363) (lf 3383707) (lf 86321931657363) (lf 86321931657363)) (lf 90673421238059478307651620) (lf 14027432081) (lf 7047094321)) (node (node (lf 50029725442067) (lf 139650191573046) (lf 50029725442067) (lf 50029725442067)) (lf 33538661834789) (lf 14564384921) (lf 17114833089))) (node (node (node (lf 2483200005) (lf 3391789) (lf 2483200005) (lf 2483200005)) (lf 15235080355) (lf 34638576148511) (lf 6913024035)) (node (node (lf 1187857) (lf 3178845) (lf 1187857) (lf 1187857)) (lf 57727112241189) (lf 14564237449) (lf 1925227)) (node (node (lf 6641530511650192507012) (lf 2031623) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1433647) (lf 8043744303020015894674) (lf 13651140118577370775602)) (node (node (lf 1286173) (lf 17047224446) (lf 1286173) (lf 1286173)) (lf 34638307581975) (lf 14832853203) (lf 3350935))) (node (node (node (lf 1122439) (lf 3506487) (lf 1122439) (lf 1122439)) (lf 55528894341157) (lf 140200551866551) (lf 13134568226422340206660)) (node (node (lf 11879587985) (lf 3359079) (lf 11879587985) (lf 11879587985)) (lf 1044931881915957412) (lf 1053962173398220994) (lf 59930565189677)) (node (node (lf 87421443301523) (lf 102265050841116) (lf 87421443301523) (lf 87421443301523)) (lf 12819226791) (lf 121510599237781) (lf 8523833403)) (node (node (lf 6375612447) (lf 2064591) (lf 6375612447) (lf 6375612447)) (lf 31339772813337) (lf 12839352759550854397980) (lf 3260687))) (node (node (node (lf 10268844169) (lf 3227973) (lf 10268844169) (lf 10268844169)) (lf 125905692565637) (lf 1630403) (lf 57731273482311)) (node (node (lf 15944596496403) (lf 3457393) (lf 15944596496403) (lf 15944596496403)) (lf 96218878664867) (lf 13758931085) (lf 8523735147)) (node (node (lf 31337759301653) (lf 139649252048936) (lf 31337759301653) (lf 31337759301653)) (lf 97318390276241) (lf 999917878962176198) (lf 16980484317)) (node (node (lf 14966579351) (lf 16644866148) (lf 14966579351) (lf 14966579351)) (lf 1126003273486385306) (lf 1826911) (lf 3490073)))) (node (node (node (node (lf 1335431) (lf 3227943) (lf 1335431) (lf 1335431)) (lf 8265006124671624773776) (lf 106115557138605) (lf 53332287299617)) (node (node (lf 95118293049477) (lf 3539285) (lf 95118293049477) (lf 95118293049477)) (lf 127004935774371) (lf 12027664488512300269574) (lf 7047258153)) (node (node (lf 117108525670547) (lf 3506559) (lf 117108525670547) (lf 117108525670547)) (lf 97318390292621) (lf 5839167571) (lf 1657385142991847472)) (node (node (lf 10404368998033204142098) (lf 16912957498) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11363464596172608782372) (lf 14564368537) (lf 16980385985))) (node (node (node (lf 11074084997) (lf 3178801) (lf 11074084997) (lf 11074084997)) (lf 24741763391523) (lf 69823216672815) (lf 15369789603)) (node (node (lf 3288473609) (lf 3440993) (lf 3288473609) (lf 3288473609)) (lf 57727112224777) (lf 972891882010476680) (lf 7449960491)) (node (node (lf 1237015) (lf 17046683655) (lf 1237015) (lf 1237015)) (lf 3154468903) (lf 48933972254741) (lf 16779067602)) (node (node (lf 85837127663781805736230924) (lf 15302418532) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 93696104730989123407855638) (lf 16846151899) (lf 3514795))) (node (node (node (lf 1122313) (lf 3440955) (lf 1122313) (lf 1122313)) (lf 125905424130211) (lf 9371810785588483047582) (lf 13134568226422339960868)) (node (node (lf 1204243) (lf 3506535) (lf 1204243) (lf 1204243)) (lf 1044931881915941000) (lf 6241755205) (lf 59930162339885)) (node (node (lf 118208171548823) (lf 125354795368476) (lf 118208171548823) (lf 118208171548823)) (lf 1450033) (lf 972894631594852500) (lf 16980599019)) (node (node (lf 4228112407) (lf 16644735060) (lf 4228112407) (lf 4228112407)) (lf 34638710399019) (lf 121510733455517) (lf 3457297))) (node (node (node (lf 1155085) (lf 3293511) (lf 1155085) (lf 1155085)) (lf 8412490009117514285188) (lf 55531042086981) (lf 108203214782563847118798886)) (node (node (lf 46731190509587) (lf 3359091) (lf 46731190509587) (lf 46731190509587)) (lf 129204227498147) (lf 8707854109071898083468) (lf 8523735087)) (node (node (lf 84628054252200188107210760) (lf 100067638165556) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 864788446912544912) (lf 999917328870719638) (lf 2089087)) (node (node (lf 53328528793629) (lf 16913317990) (lf 53328528793629) (lf 53328528793629)) (lf 33539064504349) (lf 53332690001951) (lf 3277083)))) (node (node (node (node (lf 873787397950718084) (lf 3408169) (lf 873787397950718084) (lf 873787397950718084)) (lf 2617548835) (lf 139101174472877) (lf 12986944728738332016672)) (node (node (lf 253969) (lf 3473751) (lf 253969) (lf 253969)) (lf 100617059360931) (lf 14564253893) (lf 16712016103)) (node (node (lf 117108525703317) (lf 12214255623) (lf 117108525703317) (lf 117108525703317)) (lf 97318390243469) (lf 5839151123) (lf 974931)) (node (node (lf 120407194837147) (lf 1695936) (lf 120407194837147) (lf 120407194837147)) (lf 11363464596172608667668) (lf 16711884953) (lf 3162371))) (node (node (node (lf 11074183301) (lf 3424565) (lf 11074183301) (lf 11074183301)) (lf 55528894275619) (lf 106115691405487) (lf 8634112179769926238370)) (node (node (lf 5436219409) (lf 3539297) (lf 5436219409) (lf 5436219409)) (lf 89464347826477860678582280) (lf 1044953874766004360) (lf 15906726059)) (node (node (lf 30238650343447) (lf 10201096216) (lf 30238650343447) (lf 30238650343447)) (lf 7449468967) (lf 12544182333624451366932) (lf 7986798679)) (node (node (lf 6936696433977169445004) (lf 2064451) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 105015642742935) (lf 9224371956933029675162) (lf 3227913))) (node (node (node (lf 9740061023700435124228) (lf 3277117) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 99517413531813) (lf 12953575585) (lf 125909316706469)) (node (node (lf 10134659219) (lf 3441003) (lf 10134659219) (lf 10134659219)) (lf 32438613270563) (lf 6241755149) (lf 139104127590605)) (node (node (lf 118209782210711) (lf 139648446742556) (lf 118209782210711) (lf 118209782210711)) (lf 3288703017) (lf 47834326425623) (lf 17114816699)) (node (node (lf 10805829787) (lf 125358687682646) (lf 10805829787) (lf 10805829787)) (lf 94905178124558541550665754) (lf 139103053717709) (lf 3211543))) (node (node (node (lf 24740957888517) (lf 3244363) (lf 24740957888517) (lf 24740957888517)) (lf 1368103) (lf 11953868503918561476612) (lf 128108608413863)) (node (node (lf 46731190542357) (lf 3506547) (lf 46731190542357) (lf 46731190542357)) (lf 129205167022243) (lf 909391) (lf 1144045712696787118)) (node (node (lf 7969714099905612644488) (lf 16644472884) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3557187619) (lf 53332287348761) (lf 69826438225983)) (node (node (lf 53328528777233) (lf 17047715966) (lf 53328528777233) (lf 53328528777233)) (lf 1423171021246398492) (lf 123710025195679) (lf 3440925)))) (node (node (node (node (lf 2483101701) (lf 3522857) (lf 2483101701) (lf 2483101701)) (lf 11208532131) (lf 139100905971869) (lf 6913040483)) (node (node (lf 1302663) (lf 3359067) (lf 1302663) (lf 1302663)) (lf 8486285992611741450374) (lf 15638143175) (lf 136904835899561)) (node (node (lf 99516339626117) (lf 1695879) (lf 99516339626117) (lf 99516339626117)) (lf 8707709976289488486564) (lf 14295916691) (lf 1007667)) (node (node (lf 120409073901723) (lf 15302393956) (lf 120409073901723) (lf 120409073901723)) (lf 103366241058964) (lf 6241869907) (lf 3252619))) (node (node (node (lf 73735) (lf 3359031) (lf 73735) (lf 73735)) (lf 29139809902597) (lf 106115691372703) (lf 59930162520101)) (node (node (lf 11879456909) (lf 3424613) (lf 11879456909) (lf 11879456909)) (lf 128104447402149) (lf 1925325) (lf 9224444023324234498218)) (node (node (lf 47832447049751) (lf 125354526933016) (lf 47832447049751) (lf 47832447049751)) (lf 16040468655) (lf 119311307530437) (lf 16712007896)) (node (node (lf 8117414157133615890572) (lf 15033172047) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 12282282134) (lf 51133398294557) (lf 3326221))) (node (node (node (lf 92919001325701) (lf 3350935) (lf 92919001325701) (lf 92919001325701)) (lf 125906229469349) (lf 581699) (lf 1044961022799544484)) (node (node (lf 14161207443) (lf 3285391) (lf 14161207443) (lf 14161207443)) (lf 10994520702001000833058) (lf 14832771277) (lf 1067481769849749676)) (node (node (lf 7896026205551422750854) (lf 125355600674856) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 97318524526761) (lf 103367511432038939215052822) (lf 16980599005)) (node (node (lf 10671579287) (lf 16644833376) (lf 10671579287) (lf 10671579287)) (lf 138001528610971) (lf 9298167940976811344076) (lf 3375385))) (node (node (node (lf 9887652997286160605188) (lf 3440973) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 56628003282983) (lf 15369674949) (lf 1071984270166999206)) (node (node (lf 29139004465157) (lf 3187075) (lf 29139004465157) (lf 29139004465157)) (lf 1417261) (lf 1958095) (lf 7449944145)) (node (node (lf 972865490711117960) (lf 12886392886) (lf 972865490711117960) (lf 972865490711117960)) (lf 3691405331) (lf 14564384981) (lf 14093884496544365527102)) (node (lf 106113677910169) (lf 106115557187741) (lf 9371950412022486253726) (lf 3440927))))))
set_option maxRecDepth 524288 in
private def p2478474 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15ba1dcc3b9057a0e725d6c75904e92eae3968684975310441d04ba78a0a02bc3884ba58b2e1a8c5d1c06b09652e863728a06973f18943138a06973b1c7429a4b9b826e04cc5094b9984822e5e1b98392972b0e4c5c9c7250a6920de2f3856e903720dc40d4b9184ee0ada5c7c28d14d52e3609d873b075d2e2e21c8b89832a0f825c3c69f0cbd2e1622d8b8386d20d84052482f86ba20bc04c4b8183ea18623f4c40f07311f8e47e87e28f631ec43f447c38f8602621c6c37504820f2c1c68b7f906a05c25bec61f0cd92dee2098b79823a0e6a507ca0f07292dde091839a96eb078c0d24b7381220c8a3d6c7ad10352dc614a83ba9433004406b8a19077e0d1c1de4b6f83ea03dc2e186190a6a1c14390864896db035c1cd481991fa20625b5c25f07312da621283bc947705541df487790ee12e2443ca3b110d2d9e39581510ad52d962cb873e96c7181c0b54b4581ba2d125b0c64b0e4214da5afc74d16bb27d43c689a696b705441de4b59884a0eea5abc46d0a752d5610181be96a71a5432e4b5181fa14da5a7c08b03752d3614683ba90f308ec15c47a189721e8443c4b4b81220c925a4c72b08f615fc2a54b478682089417e4b4583be06923f3c8b50fcd2d0e241865e967f0fb459f4b4188160bc41914b3f86ea28b2590c62b0d2a2c8259ec151077d2cee31584930d261a02109c69704252ce639c828107592cde345828105612cd61f183e10eb6077c0d14b2b8b9a2caa599c0fd072d2246483889084eb10d41f2426d84da002413a4b3181b216ac0d14b2f87f60e6242ec7c711be2172596c0c701492cae28e8550965318ac23f86930cbd2c9e13084890cbd17d62fa85210acd2c960a680a4964714742a54b21849e1972482c905120e20ca58fc6b90e5d2c76316865a9637046c2a74b1980c21204259487388f221cc47f88628f331e6443984b8962f1bac2f6877e962b24043cd4b138d661bdc1a5834507c5084e2498abd0e5a1a02106c20d0136084a588c1e30b6217ea587c50f0ab51e0613b829513da187c398866e8eff1e04389877e961b1d1c1ea4b0b8e321c7c3be4b09941e0e3a583c9770482279a19fc349067e0b32444c8fd11112bb61b28aec960b1cd421483ae960714342b44b018f5e029457fc195088a0f923d7c2e90f5d2bf61b1845b15f70d1c1664af988fe196a57bc6eb0e112bd6394876c95e7124c2b748758c5e19723fcc87509711ebe22183e288971ebc3fc44498892112c0524af1907a0e52577c429134d2bb612582c495d70bb41f34ae9822e1f762ed851b0a991e9e3ee84b90f4e21f2573c2f307c52b96375870e955f10dc5574ae38bda1df2570c1d715930f941f381db15912b7e22383bc95bb2adc4ce4adb8b1e045c0bb4ad98e5a153256bc78d128529ce166821f059d231e53988c695ab10d41de4ad38d461cfa568c29101492b3e51c8536959b10941f24acb94720e52564c34301492b1e315865a958b0994561c6d90cb92b061288abe8feb240c3fa4abf883a0e6255ec4930ad52aee23f865e957320f41c94ab78f16269255ac28d05892ace00b8ab188ca119c25944ed863a0c7c2768092955f10e40524aad85222aae21e83c095530a341dc4aa7867a2a960ed80a4906f1eb441c47ab8b8606bc3fb87ab106e22241ca87250a711fee3d887fa905723a44154aa386c60292550c8e3117b240c45e4a9f859e0b3410f8272953b09341cc4a9b88260e6254cc4b5096613742454a978f5622ba540c72d0c5e2a042a74a958a1e14da549c61f13412a461f781ae8fd724043f548279206209a545ca8b106d2a3e2b8873e951b104c1cd4a8b91fa20a2532ca65110d2a26084839a950f1a7439f4a858b1e042c0bd482192022082541c5970b1e273a540c10b002d22fe47e88be94ff25c44bc878d12ed29f62cb858713b11f5647f87d494f71de453cca55115529de0978a6f076129d650d881494e7241c4704a7188521df2537c16b107f20fc48387de94db026425c87c3120221d2535c3bb077e07940ad453f8e5a14fc32f4a698ba61532459c8b51165196639e86590a9d299e2c8873e94cb240c4564a638a3615aa530c70b0ef2297e52a88e094bb04441cd48cb91fa232a424c7b11091296e34f865c94b312243304a5791762956483890494a7232c47e890a94a31d4c3974a4f83be03740ac4a4d8bda184a525c5db0ed92926485884391fa210a523c29507761a04341863106961bda522c55b1487242c520c8fd112928fe28e872e907b1ec441e4a3d8a36159a41ac8351477240c3f04a39911a20ea51bc10b0a3e1532477c8ef0e4d28d604c80570f8223fc3d94a3382460e7a518c7390cde1c8c1d84a2f90e21f2e04c87a70f9528b611c838e9457091c1c74a29844a0a82513c241071d22363d7888c944b0dd41c84a23864a0c8411082fc944314943974a1f8e72187c11e82810c9219bc45d8a1d920e231a50dc907107d286600b829f01ae0efa50bc007002209ba50ac1af035a01dc0c281831427000c04c879b12021f0a3cfc0030f3b1e7c3ce4a118c92283e41c88c191d22302506c3730721282e4818886941311bc503c00309721e7447d8876940b1eac41b4a0383360f9a500c903106920be3e088ff105d27fe12b839893fb088417d84c38986005a4fdc2850dda19ba2e2c5030b8a18624fcc47f0a95) (ReplayFast.packedGroup 6 0x5b441f8a289363211c44c855c935f0d5c38849ad903223924c9c0f70b86186429d84f108ba2b821b6c09b06d925ce09782770425252e39a83ac92630dec13e82d5075a1c4c1ea492583be03740af49238e561532490c43507fa116c5c1814d0779247e1b2845a923b0bb460c8014922b301c00945098a120332489c37311e60e44483ca011081240e3ad85b692030ddc1bc879e91ff13a4608832109ce1542274c4e909ca154247ec75b11d20f9247dc4470eaf1d5c1f148f987fa0d841b488f491ef188447741478a3e051c0ce80e291eb2abc5c480a491e70dcc1d748f186e60eb2474c1a10981239e232855091bf265c178800b132e0bb417888dd8026233246dc00d1431028e2048b00813f027c05148d98e762f5200bc921002d235649688d491a724a446948cd9236233245cc915117122d649288b49153244c454486f924621ba42fc93110bd235e3a88b40898f247c2634467809a119a2fdc34b16dd13ee02585fa892b13ec24a449189e61242247c4f3091d124622f8490891f117c24744c7923a131a00ac015098d002e00584c68027004c2634017935a005a46ac9b9002d234e4da8016919b264c00b48b992e6005a45ac9b1002d22a64a5801690df26bc00b485f937a005a260c4c1002d119e233801688d311a400b44bb8976005a232c465002d11ae23580168f4b217c3d2485b90be216a409c85f10251fc642f87f08f7f217c3df47b990be1ee225cc8a9097102664548098800722a4001486d915221ba3dec8df0f79146647d8518901f23ec40747d991f61f62432c8fb10d91fe648087f88f3724043cd4861920221923d4c8ff0f51202e47f880a843b218410e41d590c2075240fc861103d20b6430882c910723f4441402b91fa00aa440c9031101201648188048ffb240c3fe484d920621323ffc8b50ffd1f1645a87c4913322d444c480791d2201a3e9c8e90fa502e647480b8914b23a447348a391d2233243dc90710f5168e48385a28f9f241c3e747c9920e1f2206ac90701a91c9e47a8726914323dc393489f91f21c9a441c8f30e4d220647887268d63235c358487f91b61ac243dc8d30d61202646e86b0900f2364358480591aa1ac2314c8b90c51168e44f85a2900322942d147ff9146168a3fec8a10b451466441851889b721fc26d47d39102136a25cc87b09710876404821c8fa3201c10e47cf900a08720eac80103a91f363ff81d48f931ff40ea40d58fa203523e2c7d301a902e63e780b88f831f3405c40998f9202623d4c7c101311e8e3e2809880571ea401540038f46000a3d2c7a500052dbe3c186b30ded2c4e2bc8b6e942b0fc450a4a1980262862570c04117351eae08187aa9563118c5cf44ff89fe2c4a051c0a315c12a062358a8095332ac454c4a1f8d16287a51ac03f14692f562ba8c2e93f71ce44fd4bb1886a2f725a0c51d1761084e2c282129633163c58c4b058daa2d02514c37b16090a260218288828301040a0428780860a1a28cc4610a3118a6231862888f3117423c447788ba11da02bc03f00ad015601f805489230114248448f808a123a0a2c0410289050e020814289f313e45fe406d808e01b2285c4f90a15056e024815a82bf01240af4159809205620aec04902b917ee1a08a28853f012c14f429d80960a72150c04b054113f627e85fa8a4f11a429346f589fe1bd237bc4ff0ded1be627f86f88c6f11ac31b45ff89fa17fa2fec4fd0bf91256233849496630d145ea41b5836a2cc2588c4fd1621293e0248a4e986b1bac619c61f0cdd30c6249867c985f143c09d855a9747124c5d147c78f8e026258ac003162a1f5a42ec77b0e160d4c3bc870b03a60d6c219c85d08651e6e3cd8002985b016c1624c2b8e121c44373835b14d930a6460864e90a32184428484b920e212a553c0c7154d309e0dd80d9037d3096317822a98471c8c3244c2182aa0ef260fc723072530761b380a491df241c4774c1b85da0f8a60cc75907c51e760c780030f3a1fb260bc5e70acd30560c7800105c1304e0ab83bc97272e4c1c84c1189d213ac1904c0f84b20b12606c06b02fd302e396872b0d7d30262048c078eb20bc41f14c0583460f920fdc09903f61f0447f880298070a043758672980309dc1d64bff892615b2439c8730971217642e80988f8f237c3e34bfd89be142a5fdc37316712fe62368501091a12c22d4c5a90b560f92245c46509152fde249856690370e4c40d82b097eb10941f1452d8e4214b43254bf3829615a25f8c50f0a692fbe27f84fb0d052b461de83bb029a2b425f3c48d17cd2fb614883ba97170ffc5c54beb8b4e16942b34be9887e10f40524be788da12b25f2c04b009a1a0a5f1c37314592a8e1b58aa297c305440be4bdf80ca03325eec3ff07c92f6e38b85348bcb143c2ae45e38bca12f42f14bd9825e2f5e2f3856897ab1aec17d4bd384c219725e8c24b05da0c725e7c06905992f3628a85e90ab11e5e47f87970005219e47d8866979703f408181fa979301ac16647b791f61eda54bc13b03ea156c3098895952e22525e3c56b0ada14842fd4bc593ba1cec4c34bc3872228e429a487d90fa12e25e0c57901fa2eea5dfc403073d2ef6120868f05712eee0b8883507212ee6360876c976f0dcc1d84bb58bb615325d9c51b0afe15325d8c5cd0b6d2a961df83bd068e2a925d7c5690942)) (q (ReplayFast.packedGroup 6 0x1b8c3854931873a107c09448538dce1fe23e0c73315c51eae2c286af8d2e1cfa0b1c7310dd61dea011c02313a2250c0b1898e8c0b1e8c4328490847704ec2878579106620ec44887e7111a08ea238c2810c3e19c211dc8d916c614d20b1c9f3134a1e243c889e1047629fc238841102c603dc4aa423b93ee0f244e289b7125608ec420860514022cfa11dc4290e6a0dec1e4823a8c0b03f41bd83c908521d1c61c85790e6a21044238a1b108628044268a0b0fce26ac485839300ea1df43bd8231047e17c42f586e71856136c3038c1488e327cc53f816301ca0e6a0b1c9a506f60f243c489f708521d1c61c879113c215e439a816308e208ea26cc6cd00f511c61ab89c5136e24ac4228847108622943f3890b00ea1df43bd85ed0dce276c03d86cd0a061c4434383f98b0a1cfa0b1c9a50f2227843c489f708521cd41bd83c9138a26dc495816304772e3459c8a29075a276c4b989ee82c70dec1e484290e8e30e42bc8735108e286c42187e71356242c03a877d0be21ea404c87c710a620943f783f90d5d008e01189890f1a263205cc6970cfd008e57789a3004610a403cc78713e901c60058b008057241c1c9402392820f244e08927139e26cc4d1837b0f0e1e3c4fa89df0e6a1d1c2bc8c3902c603f40118071167e254c419883b083200ac52a87e70d8a1b343be807500f5008e07e837b07921d1c61c85790e6a270449389b312d6105c11d8a1b1096295451488f10efa1dec09982790bd61b9c03c805306b607e428280750c0a1f843f28a0101720e4c26c8023140d01e62f583c90e6a23c413c8a29026e04cc3a3837b13c601ec26d823f00f211c41f781f50f5518161ad850500ea1f843f28a01114a0e4c153871089b702643e388250fde0b840c783da847703f41c285790e8e1cd41e489c113660dec3ef8833110a01d41c9822d046208fc58389e318561b64421876d12161ca43be86610c0e2d5a0b1c9cf1282268c3c789df0af21e1c4fa87350792270449389b306f625dc209899306ae01c44a9802b0d961b1436689e702c6286c621416387921f7c0b1805303f2141403a87c101ca01bc0df416386f60f243a38c390e6a270449389b300f631243be407b8bd617c4536407580a607e40b840718af21d1c39a83c906f60fc407b81f50b8626ac498816b143205c2015c35706f60f243a38c390af21cd44e089271366181450d8a5514520eb43be877b026609e42f586e70056039407d816302ca06fc4f187a500de141443e80b90b8222c430c402b879228a4099857900e2278c11d802a80e30d5c02981f90a0a05c43f280b900ea01c4503402b879228a409b89e30f96014443e85030b8201ec238802b09b518161ab837b07921d1c61c87351382249c4d9860501ca03ac07d81bf037201bc0c08bab108221341ed82d705b61e943cf89b497570f2451489e302c6059428287c0936b2114421890b0efa17ac2f8887d0f46140c02981f90171181647087df06ae0dec1e48747187215e439a89c11366181411d822f185607e44f18ae1108626d448582af0efa1824388460586f60f243a38c390af21cd44e08927136618144f38bab189324444248c43971a2ce41d689d913da09dc59d4bab91c220543ef8735079227044d9877d0ef617b437186eb13b227b43158bab05620ae4388827900a218246154bab8d0e30c24c9c9a312ee104c3c389f50e8e1cd43c789df0792270449389b306f625ac4c9876d0e5630444a989ab143629545c68b3914521df44ec89ed025e179c57949ab8b8607d41e48c390af21cd43ef8885115626ac2e286130c32210c2f5890b0ef61b9c2f8850514d9264e4b589a30f0e27d43a387350f1e277c1e489c1124e26cc1bd86c10db2279c6218993143629545c68b3914520eb43be877b13b227b409782770bce1b8c2498bab0add264e0fa80f706f60f243a38c390af21f7c44288ab0c0a05c40b582330486014c4c94c4392d625dc608895298570f240b8816b00a62b82302c8e11176221440a868f06f60f243a38c390af21cd4621864f0c92210c2378721121614d43be85bb0be218146154aef95de30ba623c2d70c4e1f3a06ac51302660352622c35500e60c324d5c5790c020f240fa89aa98870f24347864f08ba11d44f1805306b60ae260ac5130a692bbe5778c1498831e3461fc785134d22e600a8013001622e261dc0150026002c4664c1587920dec3c68a150f0a269c39a87471876210c485877d16df1dec2f385ed0dc61bac4cd89a10b0a124c34b8b6e95df1e343c28aee8d5f1d1c4208843109a242c1eb8b0d0efa1dec2d086af182930f637589a098772e3459c8a29075a266c4b989a098731cd413e86ef075a30de524877a985f1e3449a4c11958210741cd8bfd823e04344694bdd81fa0e425edc25107312f56086839a973f04cc0b54b9b8a0629b25c4c5e7091a15b25b7c67d16831cb42b34a75967229d415849e388521cd41bd83c9145226f41d649bf892612ba454c015002622a24d5c0f702e205ac02880531356170c30c853b09e211744de8bdb075926ae4d589bf13c626f44a54b03825e179c58149bd84fa26f2580c0150026234a50ac78d0f162672498c37b0fbe1f8450d884b0fea0eb449881af04f201cc50a4a1f85aa284a50cc05300a20dec50d884b075a24c44dec27915c126e63658a1e936b) (ReplayFast.packedGroup 6 0x5ac645c12f077d322636186210c91321e28885bb0a69320e0f887cb066a1bbc38786090efd2d3e37386c30e15204e4e789410af21d1c4bb837501fa0f2c4e0892713661db43608b4f13ce2c1c3478393106620ec41c8a550fce2234460807516c2192423787150e42187c31086230a6a16ec43e881319060d4c03d87cb190b10b43be4c83872620e4452870b1036304619b8288969f1b044e789410af21d1c4bb837501fa0f2c4e189c1124e26cc49886d90dae25ac038823907da0d5c59f859b106620ec41c813110961f9c446882b12a601d4186830700de0b5c16a81bf0376060406c83d7025610b400c87a90f461eec3cf851309a515964c1898d138625044e789a308261e1c1cd839913ea00dc3a38c110aca1ca43a787510eba01c45a781290022236c1378c8188fa1a4c32d4c7f8d0e314e23e865a969f24a44e18bfd043e0eec1df8be9168a2d3a2b2c399073615943b64a618d1a1bac5304565806e1594094801101b609bc32a872e8acb1b04116892917fa04341118255043e29ac39789e707760efc34784250bf6159434289ed02c6187c629890898231e3c4ef857908260e6c1cc80371252270c5608c1104ca234c4a989e701ae07d42e1868f18fe1d3c3a8875d11b60efc1de8071053611545f4808d144531fe209839b073200dc56088d301b2036c13289e7045a277c4e1876d0d821b5436e80710b6e179c30988ad0e5e22f430e864898fb06bc29d861900de11b428084ee98f71924158861d04ee19fa63cc0a101360dc263bca5f0e1531d6027817092631d3c368876c89b313643c6899889b330bc26c89309877192c46288c3107a22341c9872516a104c611c83cb166620e4415883b188a0c34183807d00ee04c2613c1f102d52fe6186830701020b6c3cc87ba826303f41ba82d705aa0b6c43b887d0f3e1f2c289818502621f125e0c99718752b9634b89a09153002c45448dd808200fc0b644d396a20094269808089b31e3407e83cb142a310448c8991132a26242bc874706ea13641a9835b11ba1a1c34e899f04820e4c419883b1072295444688c116c211bc34b89a10c3e1bac3988ae482af055c2b548dd8f1a13641ab896906b60d4c1ba8c410e8e28542bc89951322246407e83cb11ba267c120868f072620cc41d88391122295444688c116c211d41fc899b0a1e1ccc2f68c490ab623bc21681350c46284a581c61f0dd61cc463448dd942a1e3461388dd1292143c0fa8b03133513661ba8c410e8e28542bc878d132a264448c80fd07961364343869d133e09041c9881b106620ec41c8a550fce2234460807516c211bc34b89a10c3e1bac398827f15cb19243bc86c300f513661ba8c410e8e28542bc878d132a264448c80fd079613644cf82410d1e0e4c419883b107229543f3888d0f5a23044528075177a2d84027846d08de2b944cd850f0e6631244778535085610b431085bb14d92b962c284b3096e124c2808ae5134113661ba8a150af231043c683cb09b2266c28787330bda31d446e896907da2cfc5e088331076013c448888d116615645a88bf90c2d237650a878d0796237461383eb12922f7451c8c4e98eb285462085ed0e66143c1ba87470af21e341e581f51292309c4b48b3f106631b4639c89114aa23bc4d085590ef21874638c48d0dc619f2613c42111b913661ba8c410e8e28543c689951322246407e83cb184e2c0c4b483ed167e2f04419883900a6295445287ab13421a34375873102c61c2c3bc842b0d8a1362581ca150af21e3407e83cb11ba0fac2108bdd129220ec2e187e7111a22cc2c2816b189e2c0c30948dd8db21e344cb876d0e521d3c3a8865b0cba00ec23e825311b9309e1ba8c410e8e28543c683cb03ea25246388391167e0fac613896898e331b4637c7ab134131b641c88a51066295434686eb0e621c3c3048778984f265c36c876d0e521d3c3a8865b0cba00ec12988cd002602446134c6b8e3e0e4a634c8651202123c1c9866d18cf228c41c49758c3e1a2c32448b98dae1b444ba88b898cb08f43244c6387760efc0f28c6181ae056a498c78d1262262262fc8b30c2531765058c4e98b7156c62bc8910fbd314e45e864892631e340118c2f12fe28546208a7f0af21d1c62989a10e621bac62b899b0bda1de44878899161e04bc1de83bf068e0a7c0088009043e24c41cc4c5798821e344d086eb0d1a2c044cf861f18ae10744b48357047a1b2c3248c5995421c2a62bcc410dd61e341cc839b045a00dc62b8b57084a0ef41dd8155043e233262bc61f18821cc43c2878b1212243445e88a30c9219b433786c1091a09dc3b683bf0b0a1cac3a8815782ae13f42b34c5584aa09a446681551895314e50a857918821e343d5899b0a1e1ccc2f68c530f8210941de83bb025e0a642ad88931416313c4a4841f07320e6c01b80d71199314e6208a150bda1ccc28785790f0a1e34484890f14162264587812f077a0efc1a3844d053207846278949083e06ec1cc839b006a314608688cc989f15e407b85c30a6931361ab896898970ef41df8347053d31263a387c0988718ac348865c9757125c32d4b63802200240944b578e8e058a580c69d07f12bbe1328abe95c719f434083490ded2866249862b167619f41a486f7053a1acc10f865c93c710640df49b58ef226ae5218558932716ec2e0887c92e7))) (q (q (ReplayFast.packedGroup 6 0x2ce45248b5692a3062465148b592a2043445a4cff8a2614da67ec62118c933ee0e181d10c2533e61c0862311010e0e1c185131101109e1bd8137084d33de43b86230f3d325e3fc8cbd192e29b267ac633053219fa679c2650fd133c645e8a0b08ea090c5b04ced86f633b2677c4290ef533b621483da99d71b9c3bd4ce988b6304c5c14ce788820ef2672c1c907ad338e0b8853b00a211e2670c4f109ee1c2265dc6231975337e31586930cb9337646e8ca914d9336e290872e8dcb1b943364cd986f610a41d68b8d04ee2cec4ed4cd799aa1e7c43cc05110f1335611782790561334e1d689bd075d3346317846a999f18bc3304ccd80a2090c15c42b78572085c15b4ccb85120ada213c427075d32566448c950d921fe2664c6c90d86191443e87a50a2603ac29b4cc7938e0054005801311a933162f3877c99871d3c3a88bc09983014c0f98170997f0dd45ee4cbd886210bc3e14cbb8466192265cc1f70c31214e38888530a0a1f0a374c79b0f3e1f0c3748876996f16ec3094cb58826107c4a44cb39166185a658c46908d61cba657c353066a0ce415886450e1521661a9870f0e220cdc32282b08007000c42c4cad8a06170430844cf8a6a133c29b4cab8f362032652c511031216fc65285a29953118422e853694331a4c50c4ca78db21db2642c747038e32140b54ca58a22167429a4ca38a2216ec2f585a29943143c2898b15028932163a381d11909327e3d487c310c61e6c28985350a6e133c23c41c7838a071c3be4c9d89ee13d43bc4c9b8e8e17c464248538e221c2c281885299331d1c2158c978dde1dea64acc890c9e11bc3fc4af595ea1982011c02319272594273896299231b8c33f4c7d9106242a5c2c11f04c60e82589c6c910ed139e3c6895c89b31cdc3a386eb1369008e01184d913e626144c784e713a2204c4a18c7d069e0d5c4b689a5081e1e441cc839b08b62784116826504c6094421289e911aa1a3c0868955170a24244878a0b117a22cc5894c7d98fa2692641c5930d5d31f64a1879113c215e464189e9192225540fa85c31602276c2f68c7d1156184a641c68f18da250c3c889e10af224b464989db16da143c63e8885189e255420883990736087c01b8c8299271e444f08747138a26dc49585850e7e1a5c4f786eb0e62187c64982770cde232450e88a3117a23844868c890c921c3c5c287790d921414215807a9927161439f869713de187c3c889e107760efc212845302aa2e141cc839b121200dc45e88d50c920944365896c992310441cc839b04d20954641c10d11a931f62f68733112229545878b85025e2da25b6c3bb077e29ac2298b6c98db08b411e8399081e25b25c2c74716ae1f044f78b038f56276a273c4e7102727dc2b2c7891349139e4d2898f12f20dd44a189d101fa0f2c4c2892d138e1e444f084e7069e0d5c1a9835b12da15944f4881317ba0e4c1f583ef045a116c4aa843d17d20224192831d037e06ec3698c82902715e41ba80fd138a26dc4958833107620f452a888d102515964f085790ede0dd407e83cb138e27144db892b04821a3c1c98833107620e441e8a550fce22344608565190e2d8464489db08de11d443b887d0b0a2c0c3e589ef038207c4249816b025e2f1a273c79113c2263c4bc83751286274407e83cb09ce2e144f483eb18da0e425c2c79113c226144c7874712f20dd44a189d101fa0f2c49689c718fa139c4f48c6d167e0e4c4b6822d188627bc375873119262d5c3bc842519222e12649c9090d3a2c0432e89db0c3a143c4404c918bda304c4ed44e78f2227842bc837501fa0f2c4e289b71256090434784e707261b243618833107620e441e8a550fce22343d68075190e15945de887713b6014458185850d5e27ba63ec9d1128615e44c2898f12f20dd407e83cb125a271c4e289b70d82139c4f48c6d17ba2cfc1c983ef12da08b44aa86db0da631f422d843d17d2022418e81bf0376320e17e80d918ff00240954c7d86322e0c0df81bb01b2065c005812a98db15e41ba80fd079627144db892b106620ec41e8a550fce223403a88138aca2c044ed4565990e1d1c2878733189217b429a889f0ef210b421585c10d5a29b2273c2410d1e0e4c40d883b1072223446088a5190e2d8464486490e1611bc43b861f0c461bbc407828889b3008c26c898d0aca139a3d3c6eb0e621de2273c97706ea25044e780fd0796270449389b313461e3c4ef857909ce0fac20b8419072225ac4a9883b06ae07d42e187e70896223445985c502d606b429a8c87030606142878131028a1b143d344e7939e25044c1897701fa268c3c789df0af21e1c4fa874706ea0f2c4e188130e521d3c3a8875d00e2320c64883931076112c44688b309ce0d3c1ab896b18da254c1f781f50b8631f2636cb4b0122099c12981bf0376036446944e7939e25044bb8c9118fe15e407e84e718d932461168c8d88fa1982636c3cb0726206c41d82770fce3232273c941139e25dc07e81f512a631b4116866109ce121c0df81bb01b204aa636c3cb072631b464089ec990713242bc897701fa0f2c4e089271366279c583868f072620ec41c87e7111a22cc460807516c2321c644846d10fa320c1ab8353162625ac03d87cb12a602440f884ef191f140430b4c8387960e4c41d87e700ea20e4452883314aa206c13b8c83191b) (ReplayFast.packedGroup 6 0x108e3c284470845253614a83bb077e079419e80d7073611342038c830f2922a64a688a89af735ec3084dff8c561a443408ae30cfa0a643ac86b30d761cbc621865b07d2038401d84689bfb1a6439f4dfb8e3a1de26fcc9c30da21b5c0384b2d83ae2cb26fbc69b09261a0a662c50d0e3a33142db4df58ea61d6c6634df386860d1c1154df184aa0e626f7c3f107ad37b629280d90b6d37066e083b09467106c5194deb84820de407483929bd314dc6f3c7210c8d19163228cc90a2214da6f2c5bd0bd6184a67bc62119ed378e375866e9bc30dac1b18be9014a377e0a683c0950b05245424ddd82a2160c5314ddb81ca0e5260fc54b0a9a11b40728c1f0c9513462688dd98f2e218c23b4dd782fe07640bd480f901e1e8a196c32d065219ba6eac2370f3d374e120864e9ba308140fe80a49b9f06e40db84eb012902c605780b10e21347e2498d1e9b9b02c405686169b9734ec4c64dc996720a04391866e9b8f1ec40b64dc58b021cfa6e1c51b0b02153262dc1f10bde316c0b747e583f20d6c0b78711114a1f92509c27d04f2284a6e0c2a502d936fe0f381589b7b286c50e83b10ce236ee097848d0ad50df61be87c29b731df453c861298ef31dc3bd4db7921222f43234db582da03ac07d879a9b670df41d84db182c61bac63b4c378e6a1a0433e82770dc630dc4784daf822e154a6d6c6eb1b57295468b4da98d3e1cfa6d3ca0b0a653696348873e9b131bac6c44da38bde17a45364da18f861e8c3cd890101d20e426cfcc23071d367628084ac9b371a3c12082b09b3311b42a84d978d4636562c6873e9b271bbc3738a6c9b2309640478325063a1adc17e4d8f8d321a0a6c6c783069611326c5c58515a536260b1814194a619ca068c0d10281361e2b483bf068e07a42264b7d8d121cc43758b7c986b1a2461a4d4f8792353a6c2c46d0c8d34ee69d898e9b070a641e14d818eda1ca432e4a6f94de23ca6bfc56b0ace079c06b81589ac3211c4218899121635825e3c56d178e07a46094abf84ae2afa532ca650c2529161dd83bf084a04bc522877e9afb161424a40818f521eec0404d7b94ca14ca6b7c7431add35e6377877e9aef143c2ac4b138d862c4a6bac12f02f935ce28d854a9ae31bac0b1877f0e8601ea6b7c74514d935b608a839a9ad718c439740318236153c018817a9ad317342a64d678e8a1de258dc48116352e6e2828b9a9acb04ec2bb8b8d0e4a156a6b1ca791a2d25d612089749ac3156c38e87c09abf12342af4d5d86e603f411d8bdc9aaf355c3874d5b8d961c2a513c373144d356650585349aaf231c3364d558e3a345a001c00307ed20fe1d8883f02d9354e2e18d518a1e14d42ac8a0b1125353e07e823b1731353644c883a922703f448942a981fa0aa26a5c489006e198a6a4c55b18ae05aa692c68d05021bac1d88d250cdd351e2098b6a9a8b07d40b54d439492058a6a0cc771a2d34fe3b5839a9a7b104c4c44d3b8f1a262269cc25304ce130a69bc74f0e5d34d62c7854e9a670fa41f183ff034534c60be817b040204b2697ca390721340e68189689a5b160451e4d2b90d6123a62fc34118bd349e07c802102e21f845008a0b072600a45a84ba184920e4a010c01f00422e82687c19907c931b65c68d0f11b1317e11282fa843b08743c889a4987711b425742a98796090415487230e422e86567839294ef09dc5ac48b1891e219443b42a9848230ea10ec21d0d2e27ba10ecc5f14ee27842e181f50af203dc34389c5136e24ac30f86a312ca0f2c4bc89a50f1231b44fb86eb0e620aa428185051162184c2f585f10bda2b7c46888c91196282c45e8cf11216313c64487250e3a144c43e807b02c61e9413f833104392b7e337866d04fe28ba458c5c30af203dc45588ad143a282c45e853b189e321c684851317410aa63438619115622c450e88a50cde0aa43874a779a4e1a1c4f0873d14ee261434e89e90d2e27bc0fa85790b8603dc6958c4f111222bc44787b102d604bc30c8171111623044428a1d054614a40d385e302c234b439889f70f12083456f80229a5b1404027861f1a5a11b4257848d0ce209dc1df4d2d8c3e192c32382a50df619ba695c61f0af227144db892b0a1a1c5c28885130a1e276c69488cf11862e843258647048608cc36486c3140d2e8630f847508de2e84247886b0f3608cc64a4ba18ce219b413d8ba09a531f9c459816b17b2184a53bca7718bf1a744f44a7781ee27840fa85c30e7a34a42bc8687138a24ac35189650d2e27bc30f8739050234ac6278d090a1a1c944ed8a7705021ce430f856b0ad212342f3867118be233a695c2810e7222144478a1d0f6227ec338816b198204ec09b8a2f945e123a694c3c91a4f1a8c4b24d2591462112079c05101e605c2691c71f0ef52c965f483bb077a0a6c5924cfd8d8e33f2690c5150a2e281a68fc15114c50df61be837f0f35347623f865f1a371cb42a749478822251a68cca5f0e111f8e3f188ae9a2f1ccc2f687789a2b1ccc4488a550ab231c43bc4d1387923412688c6810cfa1fc61a4829c8d57191c3908532831f0f5c06983d507ae1aac0c787f110f9343e44c884694f729ec3084d0d82aa148c55e4a958aea2a52681c41b1a05342e1e4897e9a1315d45f84d078d5a23ba682c42906f631245248b8c9a070e641cd803704a23142680c37b0852)) (q (ReplayFast.packedGroup 6 0x194e36c865306de032c25848838db20bea3cbc47910c61e64312888306f20ddc3cb4b6d80c6098416748b589c2142a0b3c9d51c4a1a8c45a873f0b2615c46cb8d8b0ede2db44cd8e2113322674628839902ce093412e81f5119a2f544a44c518bda32d420f84070b8607d42118d3b0c2626843a38dad11552db645a86a30e7e164c2b88d971b161e345b6841108a6108c1de812f1c8a27441fd8d3b0e8e276c4f787330bda1bac5878a430ef12db635188b50f1a1cfc2c985711b2e362c1cc839b16d609746288423025200345b64c519c8e0e6a45ac8b51c49253e3c289a49273047c72e48b59b1622d46cb8ad31272393c2c98e4518a238ec4a789a49c771cd43c6899b0bda387465a83989c3b143c70e494f93b614a43b786010bda38ec46c8b2f148234ec485894d8852312245ac97f10df1e344c241678aea0e641cd824d04ba097c0b3886f1c3222d42118bd5129921be437810d129d059e2f687330aea170c0b34e5f8ea6101c1f24e5d84ba0e82723c92d021a047c5c788d482cf184c45588ad1122282c58781671a11323e3718682951f1a8c6478e470e7e164c2b88d8b151e097c6cb834f1c82016c5b6899f1342266472b876f0f2a266c50a8e198a1e386272bcc411349386639b85ed1cba1bac13b8a4496db1e243c68b6d1c8a27dc4f489db13de09dc72e4c8f9c8e2754547834f0f0629fa5d8c3ff1ba2116a3c1ce251b2e393c07e86a31c8208b45d889a50e7e362c50a8e19133617b4399850f00b626846be86eb0f060b3453982771cae233472f8425162e24244878a0b113222cc54a8b0f08da05a464784b09cbf143c39985ed01fa0ef40978b0f1136224c520883d1416242c6278d1712921c7c3a08747072a34ec1f58d0e9cbb1bac39989cb1aaa232c097890b077a109458b4e57845a098412c899f1cae25a23c1c733057a291202dc6a30e7e0a5416684a10d061e0c02d4bb19b2e393c3518e410f1a1e444e38e45176227bc14a8e5b859a01a472ccbe907752ec64e380fd0d46390411687310dd62ec4212843517d234ec034837516ae0b34488890d04ee20f4451839513960fb44f4825b12d92ec63758731045a0eec1de8277043e2ec446a826104b227a44b68e5793961b2c46488bd1c652ec6097857902aa03744ed85ed0a1e2c3c4498a411416242c6278d1712aa1d043a38bb11a7539563c68e53878e2612723ce471b2e393a728c78d11a9393e4cc8e4d8f1a2742725c42916ad39262a6854b02221192723c6a30e7e2a3c4ea85710b261614628c5291c8a391c3c68c511335391e4d287891c753146287878d188225fc2f6873318a238744a44e45942a2782721c34305f53906023804b059938fe4558e3d91222c3a62ecc5d1125314670b824d04ba107c628839a9c7727dc4ed89d113c2261428785ed078e23644d289791126093412e8a0b11aa313c4aa8e3988222f5271bc735197a1f0c71ac5f10ef938ce30f86890c9138c653982a09c5f1b643314a8f951e27526d5c73118692a5e6d58884951f365c54786a3069e0b3c03182c704ee38943b78a971c4238bc6c58399073a101c20f8d3b02521d1c06b89991336285465a87330bda38a40fa85c312fe2da46dc4e2f8d462a5c1a78e0f058e0b3c712873f094e1dbc7108d9700c6012c70b8997051a0a4414a80a5119a054c1de8425088a362c69d899b12e238b6399874706ea26644d08a150a1e2c5c71689090cbe18744404e219c421cfa716c73306ea26644cf89a10a1e187c63e81629c57164c39f4a979c4a2a3c351834f059e018c1638e0f152d38a6399813b0852386c52487c0952f1e346cb8e271b161e444ed89e10e6617b44e8850f0f2227841cc839d0822114c4aa81290b86035c54b83bd1309389e02589c712f20f1c4c2828d0522235470fcbe91c3d38962b28e23934e1e344fb4e218b261e522b2c7850ac9385e70b897e9c3f38540524e1d8b862a5a6aac5ed0dd6272c46788cb1132242c6aa855a951f1a8c5474e1b86f610a41da4e198f1a28542bb899a93ab2b5c49a49cb8c3e1a24337493992721e444cc8935127b15d44cd4939927224ec4e58577139124ee2bc857513a924e649c893d0ae624ea70bc971078e24d270ac1530779384e3518e1180d60b3a707c6a31c1b01a4167470397361c0c43d4e0b83be056a704c67f093e1a12703c1170b1e154a534c87705ba1e8a2bec57d14d1381614c83be9c0705e4016817c9847308c1ca4d8f92ba320e1e58934983b25745f2c3c512fd2eae31586810cfe17ec5d54a478d02380c3414563800e00441384447858e030c1654273809a0efc2b184a114d60b2c166800700220d9c1394423852a291c2118446963f0a5434c8be50b2e29aa211c4230d321cfc14a8bef000e003400883bf0776079458f8d8f0cfe128431582cb059a09cc19e8c1c963f0a543c1c3bb06961e0c1df80df1c062c7c37b4a47852a28ec34c873f1c02320c19f82951c06291c3404e038c620eec3c186f69c030a545238d8e99071a6439f829500b6291e2b183be80b7011c14a869917de363c34087290c660efc1dd8cb103ca0d2c02d80a488471a6439f829517de0efc1dd8423129a158c6c78783148d253614a8447877e012434c8b6514d5108e14a83bb077e012434c873f17de035c0aa8149073a0e6c5b682570846253416684a1148d) (ReplayFast.packedGroup 6 0x270c49488d304c239641b58c2c9523270c4948bae94d704844694781886a0eea24fcd190efd03764d1849f1c5627b437586891c7622ec700896b01ba27643c083bf1c5627b4375868902c238ec45d8e0112d603744ec857706ca187c4e189290c021dbc7058a9107762c7c5358e1917d217f44e78069058a08b432589f308da235c3a78e6f0f2d2a460b08e2b13da1bac34487311c7622ec700896b01ba382c45589d919b61fcc30f876f04ea26343a383751a2e2424440850d0a1e273c0b08e0b13da38044b589d90aee336c13a898d12522e3c1b286890c3e18e44e18c0f17d21cbc31b86b50d7a0c844f9806f01121db44a985b903ea03d45484cdb882e27ca607c60108b61e4c0f581d90c2631842dc876d0aa21b046c247818aee1cc437586891c76238445589c1124e26cc13b87811aaa232c0b481391216184c30b87790efe16e43a087430e8a27cc5cd841706562ee438540dd93da1cc431c89c31252303c14687811196242c3bc877f0e821d1c4f98425131a105c13a8ad5180e2eb460980dd0c6e336c0d14e3b943a29543c08b590efd38ae4e18929052a1a6c1dd8be900d20dac166449f938624a44e089270bda17c44ec8e75093e303c4b58a2f13da2ebe71d836b06c6391a517c6eb0d12380455088bb117e141450e88e516fa39ac517449f8bda27642f38639138624a413b8295051a27b439886eb0d12272c4648a1d117a23847198e010e1608b44b5834f13e6105c24f88d31ce61b5436e80710c6e1d4466d456f9c5615ba24fc1550a462eac5d78569093e0b3a73ac5ed13b217c42f589c3125227044d986c10d961b2436189f312d622c443e8365082e38ec4f68b7d1196303c148828d1ce6242c4698731138624a44e0892702aa387c56a80a7131a32643e54e7385220d9412c8325010e391a715c49f0ad1303e1b289c3125228ec71588d300c6303a715cb4d1c562bb2738ce1712ed22c62f685eb116138ee14a869b1c7539be2eb80129cdb1a8432d4e6b8d960d443854e6988fe2c763508b1c9ccf0f2c4bb4e659196242c5ab4645846e191272dc78d13b52a863658e0115422bda72ac93b14d5394e4cf878d13d1391e5f48c13014939064d08e2d8f1a27ba713c29108860eea712c54b0a9a00e406b846a9c43382c1de4e179c1e29fc1e581611b1e38563c689649c1f058402d4e01848e1b2c719495b92b636b64bb83c71305256e0b08e170f1a36b24acc95b12de0f244ac495b878e0f2c4ad4dad951e25e2648c80712192e3e0088b8e98bb147c2a84bab8a4605542b74b699c021cfa593c409033206f258fc3bf03ca0eea547ce531285291e2108968948b149c3974a0f8d96091c5078e3290272c9c24488130c5a17642e7800a800b0034002800f119924ee024804b077d0dbe163844706dd231e12c82ce90272c9c090872d0aa11e5e28f80d70aa1016e02d8c4100b6204a26cc8c70e15016e02d84d88f0725e4389c78d12e1059e17d8a0280b727541e381671b2e393c02d865395ba09ce3c88e2482cf059c4378e1680b7275402d87471a76362c38e87410e26059c3518653132e269448d899b0e7e17b43c18425088a110c05280691cb6032c3cb8295148e2eac13947979336246c300893b1342125458b84b1121211b45058b508f07180449d83bd025e382c58783e5112610345058c4f1291194e300893b086a1e341de892d138e276c0978bad0bda2c3c62e895480b727540b3805b1c2e395426cc16714fd016e0b38e2700b625c20a9c063090612c202dca8f02ce27547108e271b2e266402d8579132e1a8c48d89a51b161cfc4cd85ed0a1e054c69d84d9133e38644d082951b5a0eec371844508861a0c13980a489b3266c28785ed0e66246c2bc8783134212543758d17148a242414882bb0582282c5a8846d0cbe194c33141539b2e26646c5899b0a1e17b439985790d460dd40a9899f0f06268437584d91a2e24244868a0b110222945a8861d0cce11b438586c10cb51e0e14a862b192236b20a9c3751b2e266402d8d8b1336143c2f6891b132a24644c880fd0af2265c3518b1f12d20d7c1b380a516d222145a884750f2e1e0c0a989a118e70a541df4b698e6623bc30e861f1a2a268258fc3750bda1ccc1f682470d960e546a08c7310651e5e4ca89191322365c4cc85790d46362c39f899b0bda143c3c189a1052a2c7c3718dac8f07143c39980fd0af21bac68b89091216282c4408b51099e321c30f879680b7016c69d86a31c82265c4b88783058e383c1678291051a029403188cd088a385202dc9711b16266c351873f1c82265c6cb89a50f06016c1638e0f059e0a4414680a500c6129c4668e2d02a62da2713ce2113aa059c3c68e651c4e399c7234e5d811206ea723c6a30f1a397472382c69ccf1a8c03182cf1c8f1e0c4bc4e278f1a0d9422a8e4706d61e3471383ba9c8f15e46cb86a3000a018c6c583bb052a0aec72384950906198c258865f0d6a13843704e658f1a398e6cb89d09cc311b4280804f096139763c689791c4e396e3c18e0e9c1703747054e4793a2276c4f48e1913dd38ee7208e5a9c5701a45f44d8d852a19fc1dd83bf03ca3632710ce211c8938963c689e0975b10d41ff83bd07760a441468bb106ca0dac05288f503be2eb417d4e218d4638aa6d6c7331489350634486eb1a81314644089091a2d)))) (q (q (q (ReplayFast.packedGroup 6 0x19c26889db093e2782284c509133517562ea861a8a8303147534509884a27844fb849f92f227a44f78b1714ae25d224ec4090b1a2584176872b07c60c6c2a0800f1d360f9c0f08ea106421b04751821f0e5a365c0048aeb1d3e10945198e991d4a140427080150d66127425986850d0e3a9c284894511f610d44cd899d134e127c4d04945884a14a44928adb128a261e21d89a4928b259426889e113b627bc24fc5ed0dd6127a268c98713d627744a289f10e760a0430f813b09a13a9e55789a4893b127433f84949d431634553833d1d413a9625b84af0d2e1252751c4090b1a258439682ed0e560f8c18d83e703c23a6c007831d1be62a9c750c0a50186032c6ca8697092a12bc2a0c5450a8206fa74fc25313ca0c8a74ec8f913493a6e28d858112c1279636989e488930dcc5c6431b85da003c57584090122022400a8aaf089218d4738875903c2028c2278df306960c6c35f4e9995d610243a985db0eda3a5e36e86d5002928ce1288a3293cb1b6c00a496195d63a4c00a86350eb21cba4afc95f0d1e1a344f2495f92be1a244b04e9586e6387459c4e9388f617642a5494b8852252a748c835072d3a3e21086d90ea21db2575c40903361d6c5754e8d8b1a27e2322c0fd174219141c94e8b81fa14d2744c0eb18293a1e1ad835300f51bee3a285eb0ef21bec3084e85901a0a22741c28f0d3608ac163867f06c61aec37b475788761d5a740c78d130510de21b83e09cff1bac62c486f90de260a73ec19b037539ee3be83390ef139e60fc805302dd39de3ac843705ea0f8a73ac81f057139ce5058b949ce31d641f34e6f85d20c72735c75b1833066c1f24bf38d6e30623edc52317e51f1e3e387db0289399e11f82310f3d39665ea8a9d12722352721c25104c6235271dcb0b1671319e3458c669c3b21244624c678c3e1ce41408b9918ce19c270cc5c30206143c2b98bc29b831cb432d4d5d95f211fc2c78d1a995301940ba47038e6a1c0a650c5731c311f9602987e498ab097c62a4c9f8e763872489c3c7122522c622f88b0993b0f1c6ae4b6988c23282513c69916d105a61e28a2681ab03ac06a400d801a05a22bec51b0af9217664e885c992f32a464f4703993a325a278c4f10e0504c61f981308fcb14143f24d558792370266bc3c919ad1ba627b86e899a70f246694cd98e6a3362657c7371aa92166347885886fb1a3c657403f807e0df2662c717198938762bc8e1c9b2713dc6c94b9b89e22e6a537c3c714dd368e27a8da29427010c5094d658e7635926e4c7391b91349639a8d24804304140104a618e622982652c74b194926d639989b480f713d403d4e1788aa385a015c3c7005522c627a88b09c4b1cb47124e298e8e38a270fc00d1c3d376622e8dd89b2300246c84d2188c23482650c041194138ae151802291eb0ffc47a4aa592762a926f5c3cb1bd52e3e0078b8e97330f145cc49518e962542623c381188d03561bf80d491b7001c46d41698eb605a20a9c6a102a52db63508b6c9c371cd470d4ca38e8a328a640c62b1901027e04d809e9beb399c4b14071938601c20a3c10b028d35f63ac8df4809b01346be4495809a1252284c0890a111b9628885130f4a1b9270bc33b078234ce112829e8dcb21c443e848f0dc90df6029805106f900ae1b980fd00560ec24ddc0d702f925ee6eb815e925f0bc41f344d192ce0f244f5822d125e26ec4bd827106e608541d88841140222f45cc8deb0c96192407c84d09a3320e4636c8c11c01303e23f854e95e304ec2bb8d449523026c032815f02f91c0e3828702931b273c28d89d892b70fa40ef8d3291fb07a42d684fc916b10dc1f3822105f5220e2f68c6c82d306840088007098a23f472183e681bb256c70b8e6712c639c44d180dd13ce2a444c6843502d22d341de8e2702aa234c1308dda82d3256c70b8e71152226344d184351cce258c06e89e7125218043b789d90e6615dc2f68e2b13da125445a8893115a24243d387410e3a27cc2ad8401025e05a41f18aad1552184c2dc893111061db245ac6a113b210d450588b51a32093c13088d315e2303a706c40113e52bc61b580690962032422d84010f252a4670b8e7112b6399c4b180dd13ce24a44d1860102c21d1c5788a9113b21ccc2bb86a11c5627b424a86eb0f4e24244878a0b116622d4127826111a634647068069096612c42cc85010a3e29ec30b85b903ea154408789529c1b098412788d3181e268a68cc46d08fe34644e748b58d4224a40b08d85116a2e3c60788d29a3303f454a4c0f9252270c5f483bb0522387a45ac6a10906054c45a866295232bc43a38e171ce2256c733896301ba279c4d18a9113da303c3d38291051a244441e88511a32376e4e189290d42391c6c2c36b1c1934661ba822d04c2096c469896b02aa148c1f683bd084a0f5c0c08ddb01c52bc673883751c2e256c733896301ba279c4d185e70bda276454889ed181e0a3468c822d04c2096c469896b02aa148c1f683bd0ad210942bf8b57139e244407e8af09a33385c733896312b639c44d180dd13ce17b44ec8a91181e0a444e189291c8e385c733896312b639c44d180dd13ce0dac03486a1059d336e6fc89f2981f27b41ba89c31252303c5a6824f0c5e10945f4822b16ae0dac1688911058a214405d8b0d07d60fb44f9896b185b1b641924c0f9476) (ReplayFast.packedGroup 6 0x20ec41c888d1182313c74589530b72106451e89e70e2b1c545754a3d8c5624c4249869315c521664f9873113da0e1451e89971346273c4f98417162a277c2bc80fd0e6a260c39989d90796058438b8719072620ec4468c4f1d162d444a985b908da21644f386d915ea329c13382530ea6234c7158155040a2a9242cc9cf162a277c2bc87170e3203f41e583931076223474585b9189e254c2678b511072229446087ad0fce27cc39989d90e6227b44d189c10ede058438a868f0c923224360885902d604bc3b6872b0ea21d4c57984fd03fa38aa42cc579190e01d40f8860d10b233725f1c68f0c912e2e4ef8b1593e61e3c4d14aeb8d961a3c6324a3d845a2c1c36c8cde8beb1f6406781448afb15f401c8d0d092611ec46985f500e218cc69b49c393da27644c1898d139e124c4e18a3d02ae16be2d7872e95cf1d4c3b64adb93da276459d89e694b7273c4a985db13e5132e30984cb0c2d295e4e889550bb2173c66348a98bb617342eb88a8938718cc39684930afe2af451e8157009216947124997932e270a522c69914cd271e2f68d60932f265c3c689c69467102c3b64a2f883e35b24f8c6e7100d27862828cb8939b216c1fb49bf8f4a21c24c3c203123d22d645a83e492f30a0461a496187e628b2407c20308b50a2640782889297350c1ef49458e3a1e9a49fcd9b19760a2232cc11d14ce0e7432c825504d2147c23448f5844a0a723c8c239072d1d5e203839a8deb01543db87a28dc309945df456196821a1226fc2810755132612c80330649111e1bd894a887709041e282b487bf0f145fd434d878a2f8a1a5c3fb1be10cfe1bf81330761022e38584f10e11003e19f808b088e1e3461f83df001e1e344b88991132a2464061896913421e2c4ce86eb06960a3471388f5169a0d340538425133e1a24700836f154222ec1a8856086971e344d086eb0ea610343c5899d07be25c44c889951232030c4b4897f09be15541a5843b099217743b686d7133e38041b788bb06b20d4452a8a2f086235c21a5c9a10dd61dbc4c88995123210343a9863505ee39c41f18195084a0d2c22786bf064e37cc36086d1045a267c719868906de22ec55083590ac329542b044df8f1a25fc1ef89711342030c3a9840d002212544cd84df0876131431a872f1b2e149a26fc6a312d217743b686d709ca13844cf84ad174a12c470085710b1a24d402d804f118a266407e813b1b8d111e3c6899686970d2c37c443b818610343a98015033617441f3876d044a0bcc1a686de8117022c1ff89a486df1b2c1b7408b87be25e44e380c312da0cfc4f789b71256003c045861d0e5218bc114863513d20f8c1f38e010d1210940cd88bb002a287452a84c9134a1d5c21a8aaf13ee261405387910dd6058c3bf89fb13c21d0c03d408b811626921efc40515390dbe700868918b10d36127869f06dd022e4e380c312da251419f89ef136e2714495800f07fe2eb454e898512f21ce43c8878913c227dc37586e1127e0d3c1ac8351069a1094557845701160f7c21d8d710ef62384281871b143a2a8433789e904ee093c34f844687bf242445e8e0113d2093c34f8d84811700240088d7d07be022c0dd81b70bb2137c5ef812a869b0ffc0078bb105160bcc1f1834d0eb21bd2370c9c7001e1a1c34489e9049e197c6c2847d0cba2abc5f986e0927f1bac54e897912da251438588e3117a38044f4824f0d3e197c32e879109ca1b844f08bf3084a24fa4a2c6c10d9627a41278a5a927f1bac38588e114aa2c5c379cd8b13b510ee1ff89c7018625b4007834f06b21e444f0843b15ce2ec221dc9b7138a24ac212843b13ee2bdc2b0c5031ae10cfe19f8633051e1a64340867f17de004449f8753081a1cfc39785970ac21e1472a84ff0de524fe19f89a491eb2c7c71380a4867f1a643c4873f0c660a3c340867f17de003c2508e8314e60cfc110836b11e91bce319872b0eda169c2ee801505ee39c435f86f307c60654227491d987a269a47dc1cf02d523e673f8e32906b273407e893e87670a0440d43ab87661c641d5461b892629122ffc299077517ee64487a08a830f144c1449d92121dea18dc83502d505665f28970818712742048aeb05da0c6c74f801101863a5c4e889e913e615045e8831d12ca087c111825112f217fc3ab8b8b13ee1e044c28735130a0f1436081590406116c21285fb017227bc74a897482b326144a1815901fa2e644198839112223044ba89ef0d2e084c34089db091a15d428445ff95d6030c74b89a48bab1a3c73f89748a83003c57582ed01863a5c74e45098a1e04ec2ae40c38812003c176831b064223e406189a489a3287452a8b7d0f4e123460b448b94722e62191cbd90ef9030e176800f0636102419088f90646092c111849d00122bac74f80110ea60f8c19e83710186032c4d1876d0f0a177424580150d7e1cbc37c85270b0a26fa24fc0fd1281034608280f1162a034224ec49d1d3227ca18dcaeb0812024418d891c893b003c74c82ed081216344b0872b07c61cb418d8ea3043e3a6c1f381e11d420c8424f849d08ae269224fc6970bf619fa24ec2ed081216344b0872b07c63a644c38e991b2e25942c6800f00122bac5198e991d36258439582ed08120f8c1f381e106363a7c6cb8ea31d420c8424e85410bfe17544af86c1084a14a42848435155e)) (q (ReplayFast.packedGroup 6 0x361c76b84070ea6312c00883990446088477440318f2a268c767873f0d2e3b3c4d189cb0062266c2f6873f0d0e25c44ae89a10d3a267c120861f036a26243a383750f4e2444484883d117a22047198e010c961434360896908da153c0bb80e518b20e520dac9a10c3e25741208753044e22ec7198e010c961b044b4846d08161ebc771876d0df211142e685d71782237c1f386bf036a346a4e5c9a31d9e1cfc4b88999139626243a383750d2e3b3c39f89a10dd61a744cf861f17ae266c2878c5097af187c0a88bc7091a2df446488cb1102242c2868bd70f4d272e4d18ecf0e7e1a5c4cc873f1342312c4cd8ca10d3a267a24cc6c10e0a370457342278dd6287452a89cb14ee2c5a0bbc117093100c60a8851b02ee00c408582271a613bbe446890e978f05445e34d6b9ad61534712c5cd1c493bb60e7855a9dd705446a98e051da1361e76b84070ea60e6400880090c6608846c38ee98e5e0f9c76dc5b30a4d361e0a88bc71c0a119a47ec8fd07c90d561aa8eda9a63054428d8d870779089e3a981510a360efc49d8cb1044e2942625c1511276312c1df83bd0022002414b821f088a02940238d311d67101c1cc4d5382a205ec0bc80c1154928964c48c591449298e2f6855a8933176c21089230ed905de0a88a630a3615a42a6854f0b4a126427e81dd02ed32de3a9840b1d652b262f58cb6889b35f4564420f8206354a0edc1db041e1132126c24d04ba2332773c7fb116d239e23488e69dcb1c6c3b8866e893b220424e4b939402282c5c94ee387c60eec770c3411a653b7e05a81fa9db7373415c4eb39dbe3b6a023c0471d65333e36c8cce9dbf0f0c11283e29dbb17440dc4edb87860f8c1a0829e9db3095413488cc9daf24ec76ac4070ea60e6c084811919613b4e2f689da97e3170c0818bf096b3266c2f68295112229545ac871d1916156a5acc29516b21f02408c86d102118162f68d7689e713cc3024ed1821204644694ecf8b2e268a71ec12f1c793b3651c839699cb093412e88d2831f33940c74cc78a46055466380e293df2a741cd89ef073135ae3a78d6a929f18cc4a74e5580223952765c6c10db23134388428980860a2238cc4c70e312aae61a829b155527be01b88d28cef1b3403e830c8afb27bc33b857d13da1cc474a457d93de19dc746857c9d930a546f082cc9d8f17fc4694ec58912380e13386608afb27bc33b857d0f1e27ca2bec9ef0afa25044fa873313b2161c7014ec396b62762701c9ef0cee15f44a089f50e6a260c39989d902a22f1c1de843f08ae380c1df86790532234c29185690b5e13f261ac20703fe02924f7c6770f121e3461a89ee9d83019c0be49ef93ee1cc44f74c358cee1eac61a4ebf82a22b5261ac7890f1a30d44fb4ebd975a254a75dc261049e234a561c25b15853ae60bc817f029e019405246778cee268a75bc113020e234a6d7c5db1b5d253e14c8680841f02741074677929e19da02cc05902fd080603382009d67019c0524201840205fa33bc677178b269c39a897e93032f1439a8733130119de33b89a2991f09dc2468c8e8cef26943c5867713421cc44d346779d663ad42c481510e7e19dc5e34eb593361ccc4d346778cee2cf2759c57d12693ac661088d294d7043c5354eaf8daa01c2756ce8d13452e260978b88975b17442ee807080972eb402587809d571b443304ea993b21cdc4f64ea78a9a125c2a843db87b60b4418e4ea58c561cba00bc5d7002d295e29488a914ad3a8e0dc81bd03b202f41084ea1881a0f92749c51b0afe3a4a74fc5230e5d005e009800b002a005a74ec00b04d5121624484851d37131c74cc013002a119274bc31b07253a564fa8e8d8f0e27ca711c62f0e5d15f6711857d13e539c62e785d900e115f62be8e2313ea1e1c7384e5585323952741cca712d139fe24085529ce3388c4d140498092012c1e04e238aca15f47114e47843e0a72716c6d7178138962eb8bc09b8316e430a4dbf9b7e159a5d7c47f1b823a32575c51b15d5265e4cb8bae9547265c5514e1f932e3a5a4f2c99713c9030e4cb80c29763265c5d84b2d932e2cb26f0c9971bc12eb64cb8bac9be7265c70f4dd1932e391a409c99710252f1e4cb8bc69b8f265c6e84b25932e2c92674c99719d1002e4cb800a8027265c0094915932e24525c1c997170500564cb80149243265c4904be9932e2fa2553c997154d2b464cb8ad0954b265c5524ac9932e2b22051c99701452abe4cb8aae814b265c0524a1194220e3a6b0c97f0e76266a6a1c5d1178134de0db81bf0b560692663cb110ad1121e36d8267090e198a65cc9970b52004c00584c7196131664a48c3f87de372a38cc997180e24540058cb08afb1c644d189970e6a1c644c1873113da15f44b1873313b224ec5d74c3d8a9600e42a64c178b9a175c0384719982e1c642c28c358e66276a60bc7190b0a1ccc5f7c78d13351c6639887191c81270e06280cb05991c662be8dfd09cf139c4b2457d97de1ccc38c87350e621dbc4f98529131a260c4ec89ed0afe270c2e9857d0a952fbe38c873117cb390458ac6971b292c0e22b83bc95d715fc4fc4a3d8e9e1d4403847198e621c6451e8e2d147a1c64399878d160528f638c87330e6221664d087ab13351c661e587330e621dbc38b8719134627b44ec89cf01fa27cc58a89df0af221644b582390726) (ReplayFast.packedGroup 6 0x15b44d087db8d222b1c3688e2c82ef00c460e8159133617b44d1895d12fe05047678a2d133e0904401898918922444484883d117a05a459f8c5912d236bc0bb868f0fb528b660e895d12fe15b44d0869108fe35744b0c7670aa5200e1b982410ada268434784df106622ec39387750aa62b9c3edc46d0d82193a3bac7270a3e147439585db0bae25244b0896911be158226fc72d14362954478877f04ee126637180b882b305044d1895d006225fc767851b09be25c40ac8425085226243a9849901ca042c08d88cd14a2122c31782291342267c1f48c671622123469644998a36370c2e685d717821ea458d88cd028e13f43ed415992ba00c476781411346137c0ac897115d2146c4bf877501ca042c08d88cd0932262462c8747064620cc0b48397133e08b411c89690db2200a24cc51b14a2122c31789a1133e1264647477592ba3b3c0a087751345200e621856d13410c8e50d8a55064623ca3bac03109be05644b8851b0eea25fa3d4c63514a11dd62b68d6b13411c9e1f5840b14591abe08e87568ac30f8c77e83e689bf047469f8dc28933286c6288bd909bd122e3198a5082831e544cc8141133615cc2f689a30ac21094018897f0852262476c897112ba0564217843102c212644d08727133e1abc081848b17e11abe3478241086210bc2148989093215cc3a98919132226544a4840d0d5e16e42e085bb0eda1b0477a889311c61814429835b09e51abe2b985ed085e10c43578d87112222dc5878605103e0e9c279835b05611c9e4cc899b0a1e15cc4ae80311db205644b88753123226444ca81610c561c9c246820f0ab22524448840d0d5e16e4498876d0dae1cbc75085b317811c9e348862b0fe22b8c3688c42893315cc2f68753123226444ca82810d1a19bc4198885115622ec47086af17e232b42dc85bb12923bcc206899f0eda329c3608c4d10a505064cc89a30ac21094018897f0852262476c897106e625740a087750f5626843468b01133e09044bc861f11a223244518727107a22f42968b98828315544cc89a30ac21094018897f0852262476c897112ba0564217843118de1d4c48c8991132a0a04375868d0cde20cc45588e102822bdc38786c1189a0d6c2058c1b0f461ea44018b391796126259cc91913222e5c5cc822d1cce267c067869d119a26ae241866282831bac28285030f4635bc43287a7091e0502357c8ab110a20cc3088d870a0a3b5c3d1466f8dd619ba2b0c5610f2915b659c8bfa8ac3268c4cc891b12ba00c44bf8ecf18e2069c2b089710d5e17b44cd873f13561a1c4c48c6f0bce0a043758ee516ae386c486812f114615b424686728d5f069c018897f1b92266c35785730b8624644c889a1162e243c48688991166228c587861312f204fc0fb899f0d3a2f9a6e4c91b0e7e26ac4c487470efa24344518697160226844bc899e9adb1bac58b868d1222243442488a31b9126ae77f80111da915864cc8c7112ba00c44bf8ecf183a040c4d585e70bda266c59c89a1183a25744bf8a190ac2267c647c833173126ae01889a31d9e26aa638c94918e225c465a8d6c98e3268c0188ecf1e1626ae783899b12fe30744cc85731e1204fc4ae891913222fec4d08697191e20cc45588bb13561874315899f04821a3c5cc864b0a6218442828be693571a5c2878573135609dc478884710862264485860518e21dfa4d5c69701721a04371848d13561dfa783c03113463c1c785cc1d12ba25fc2f6899b167231ba784c9c711e5323e2b98a1b112229546474f0792fe257460e8bfb18dd3c166c98d6f0ef53c0e459890b195a3c025f3c50f195a18442808f011212243c50588990a662f9c3024f018efe1df43a28d92982b03c460a4eff8ea6101c76a83990446088439783e307ce148477ec1e103452ce67728efd0e3e2ce277ec6eb0d1a058c7728a531b9129263a3844714921df2772c8431216211445182810d1a3b940b14efb8d2e2d92647c8f10c0a323c3bf4ef9833224bc0094ef5940222f47794bfb9dea2fea77bc753081a329c2e885dd011e099c582800a9deb1bac421890b0efd24fe34786cb1c0224fa3f6c513178502ae2e181031dae14d43f687a30a2607dc0c98619015606aa619c28118653bce1208b9901e204142988cf70c953bc614084469a47348c1d64ee9953200ec2594edf8e8e372a698c2431a613b7612a826911a5158652a8a1b09262ffc09783ab075e09dc38f8b0b0ef6179c371856091fb2ffc55e8b1111f9005e2e68016958b1a4c3158ac49db31d4c203875707320f8c08481190442233276bc103172a14d42898e669c77040c5064dc1883e0e6a6c3c6131dbe1842516ca2d12d126fe4df84909a67066c76e47f18d0219f410f87f09a6311d43254d1b8332343c39580e298a3286c52a8e3a9897026c2274c3b9db20e7a018c031134d2f5e1748d32978f091c1cb4bb58a0230ea018cecf00622b4c4d14a2f8ae6273a337ca1d14aa19bc38d87a6928b25142ad4a11823623324e5c06b127711fc35084b28953045c5da42278236234a018c0311339076e38f871b142106d631686be80631e544d18ecf00621cfc51781db036a266434b869d044e2684251c99f1942266a0edca2f12761cfc08e8d3f0eae0e742a9854d0076147c234821f0776076c254817e844f1cfc0a88bc7077a128c0ed817c836b))) (q (q (ReplayFast.packedGroup 6 0x3f44d186e90b8625242e085b90af2321c1f58991132a220c1d6899b04ee289c4c4875315ce003c44f86c105fe28b657f899f12621b5c5e0819b0a4233142db8b510bce28b43be88630e861e6257fce3304262682516c99f12621b5c5e0800d119a006423c4a278e8e2d5c3bd89a10dc637da44fc96912920fac4c88995079a1d4c57383f71422329c36a8857133e2f043d0819b0e861884662889e926f170c4a485b914aa0fac2bc8991132a110c3a087470e861db44c489930d82003c713885b07ee0bfc443c167133e216671989a11b162d62374c5790dd115b64ae83eb006224d44ce89a30af203f448d891913220e4c5cb871f0e4a0dd44bf89890ea6389c221891112121ec450588bd12c2313c5a885b912922b9c57f800f0d820294053856d05fe059c4cf84751c6624dc4d0816d052a322a0b3c75312621b5c0b38bc08adb0dd44c4875307d624644c8896907ee329c42a899f08ea2402221c7c10ef6058c4cd86e3144e2682051c3eb006224d44ce8999134615e407e8919132226542b680a307e60fb44a4898908860e4c419883b107229543f3888d118201d464386e90b72170457386c110e61c7442c8d2703e2181c78048738ef628b43be48598e361c743a18be310e62d42374c5351a12143438e899b0efa058c2c285e717ee2682221c9990ada1d4c1ab82ff006224d44ce89a30af203f41c287230dd2209c45e89610b722b9c3608be3133e24c436b8bc1033600341f283e708860b4417d8309001201bc09581bc8dd31c7c4848b6f161515b60188935133a268c4bf8373110615b442c40a3806224d44ce89a301fa028c4c48375072620cc52a8b5718922162051c57901fa26541e6875301460e4c419883b107229543f3888d118201d464385fb0a6a14ec286871d0e5e1dec3be81630dde1b9c2f889a119ba18ac237899e8bf725a41f58991132a16e42e185c1194e0fdc4cf88570d1e17ea051c75312d215e407e891b110e028c4a481f50b861ba44b087e11981221e3a983cd12d20fac48d89191322029c37481eb03ea25241fb8a110186022442a8b2912023be400c8cb08dd31d4c1e6896907d615e448c89910dd216e42e18ca707ee267c44388548dd30de41bb871f0af203f44b08db90fc222b448485eb0be205c430c877b00a2140c3744be79b9a05ba28cc9010a3223ba000c579192e00040a285ed152a132c23c4bd980a205c25e9c51311dd221e07e87251202014423a8171110e2d425e5c0751b412ee6447883d172d2ebe36a82f1063d2ce677b84c29653174473e4ae995d221da2d4c5a90bc12c465058c8714021d4c4b083930b72170438f872312021db41f188770d820b44574c6e710091c663a98a1101863024750819b0e312b3e237853a94cf17042818618945b17c46c94a118bba270e36e876c92c328047394231803e03f412080530462325a49bc37706f221fe3cd87b500ad11c61bc847090c31f9c43f480390c211e23f6c7450bd61df2230c46108ba26a45a88936806300c44d347db8d3a198c32e848319a11dd608d8a808e4f092c14782c88d5f18b475545578c5a1b445e945458a3a35a20eec1dd09f913de0f0844e8197362c4cd40319d9e05044d180311bfa13dc24a806b0d462e9425a84dd0a1602740658e31138513de0a08d8b134513d631686d10cb9139610b828689bf041423a8acf073912a60828475073a122e51c853a88e303c43f6439d820a2e821b7ca9d044b3b441cd421581e233fa0c3c4f709ea1dfa0bbc40d1a6505a6375836e82b30d7c7374141933a1e540a089a312ba3b3c0ac899b02ee05a44b881870d2e299a0c3c03112fe1abc4c48429023a153c4d0847f133e2c5c529897882d305dc0ac803112fe05047678169085226240c3848b1ad6042c5084187806225fc767814102b205dc0b4842913120dcc60e899b12ba2684140818701ca042c08d88cd042a2e6463388331436200c2ab83b0842b267c3178a50830f2574018897f13420a04767814102b205dc0b48373183a266c2a7846d181e267c120868b0c3e192c45d8a1b143a200c1d8855708e105a660e84a9133625744bf8187042a0394085811b119a122c4c48c591892244441e8169072e267c1168b28842b25fc4ae8c1d1ad6061e4cd8d6d134105de0ac899b0282268c018897f1d9e05dc4b8811d0d5e299c26f839b073a2624343899f083a1dac1168429189225a42a989090d9611b445e864e82ef050428f851d0e5614343968159133617b44d1895d006225fc2948ecf183a05dc2128429086210bc4c484e501ca045c08d85430a8a252446682150e4e1f6c4cf8b99107220f441588c1114a061c1f1876d09fe089405c41878d1e090448c8991132a0fac2058969189a1b2c18688530c9e076c03e80770b7a20040c38dd88e4f268424a82810eea267c346866f11c21a745d78d9d1d9513964bf8429131210941b98c1d0a3a1cac4ae84df133e09043ba89a10d1e25842a9846d09ca102c393896910721b2c61444e58eda13945f98bc092c31474395872d0bae2f0434b876b07c61aec17a88f50cfd1dd6214898906e61cac2868803106622ec3938775177225d2401c68b0c3e287447787731865137e396847f0d3a258457c4177806230740a0851d02b2266c2f689a312ba25fc0bb80e50a8a200c4cf8b991066137c62889a09007) (ReplayFast.packedGroup 6 0x15e44b088ad047e257424e894903ea032e30985ed0195127626989351346109407e849d13120dd41c9883b111a13d668480ca893b134c49a89a306e2267c0d383eb01fa15e44b088c9123226441e687531a1e003c4668019093a223c445883d11820e4c5cb890112fe21541dd83f709b70a5470089a0893b15e429d8d0908da266c35180630b0a12cc246849316fa26821b8c3eb02ce26241f6896904b60dc411a893682cf1a7c3a98d0f001e23342ab893702ce1db211fc999126a03f44ce857909a6258445687e1134601d417a899f047e25240fa835d8c2617b41ae42f581fa15e44b087e100ea242447188ad102e24644c889950d1e0aa423a846f06fa0bd4447888b107a23041c98c890e4624045f186fb10ed0bd64d1857901fa24644c88995190e2e5429a8d09107620e4286899b1182161464a8d2903e21f0a11fc3eb133224d44d180fd12c224243f084251232265417a898906ea10a41f68c99085a0e4c4b487a310761b643ec888d0a763a24684846d028a05ac0f58e2b047e24da17ac7531a1e0f8c750871903360bd449b8bc105fb1b5c3b642f592361b4417e82f50fb600ec4fe4443926a34241aecb0113350bf6368823f8c5a028e34e865a800700c44ce84d3014624d44cc89a3000608fc2dc85c312920c144ae82fd13120dd465f88331436295444f42fd92ba08fc2e189490b7203f43a9840d001e1db43608167133e08dc124824712d2284436a8bc103360bf438f8d2f06b90bf62dd85c1123226444ca82fd1222243441e8bdd0e4624041f3887705a227c21aec24712d2092411b85c3129210342bc80fd123226444ca871f0e3a1d0c1c88b51132620e432187b90f4a229406788cd011e2ca40f58bbb174e015a182c239148e0c1211fc57901fa24644c8899517261f8448486e9111e20f45ee8a0d0e3e0ddc585897f0ef617c422186ef12ba08fc5e540039346267401884d3014608b44cc893507d60e1c00185b90b862524182895d06ba26243a383ed12d20dc44cf823704920bf44848a0b12ba1d1c11b824905fa24242dd85c10af224644c88995042a33dc440850f019508561c1864104290bf62bc80fd123226444ca877b08861df4373897f0c0e264c53781330f4904ae48d876d0ea21d3c5e0809116e62d2c19d82fd0022002409581bf165a06f21b8c69f0db236021aec99d0006170c4a485bb0b8216e41c383eb123226444ca83cd15ce003c0b3899f046e092412383f710aa215c3cf87a10a261d0c31086e709390c1611682a3048208e44cf8969194e1b644988e8f0ea62f047158b7316960cec063837080070e1c4ce803109a624d42bc891913222654443895d000626243a383ed07de0c1444288891436212c52a88af193632643bd84430efa1b9c4bf85eb173628a41d681330c32085c0fc84da860b25a43a3895d045a15e407e89191322265464385350a763a2468486e90a1a1c84236802913362424487890d114a01fc4cf8237199211bc32187a50f3e21f441885850dce20145a78d2905ba07e41ae407f8d3e38ba001c031126a2674269888712ba15e407e8919132226540018885111e222452a87b1115e01fc4a481f51bca05c430c85c5003e141443980570e861e643d9407f911a1d4c1e6838707d6267448c8991132a00c449a81a7001e0c0c57386c102ce267c11b8249048e25a41fb8a110daa215442b885b17821e7c3de807f0b36144c43e87430c42228203fc889115e222c2bc850308de18643e981f900fd059e36886d71782066c3a98ca707ce059c1a18ea086071d4c11685dd0ba224dc11a899f048e25a45828ef9011e233211ac69f09e9000e0188935133a134c443895d0af203f464385350a763a24684850d0e3a1c84236802913361ba4487890d1226000c2b6894880071d4c1e683eb133a24644c881a7126e2b9c3608235133e08dc1238002846b22941f5822d123226444ca869f0cbe329c315896913420c1418182350dd61c3440387a50a0621f2489c02908da08b448c8991132a1a9c357899f046e2822443c3eb045a15e407e8919132a090411c899f12d21b6462189a10dd6244c29d888708da0f343578af518b224de2ee8d4292271bac3468885111e287452a87b1162e058c3bf80750e3617c456f4887847215e407e8919132214d47448d090a1a1c74733899b0ef62154487856d07ed134e49a838501b9028e4cc80a309a515b60fa85851a51134e0188935166620cc52a899d1346134c4ae856d0e3e0dcc221897e8adb134c4ae899d006224d407e89a3166620ec4198a55111a1ba42e189490b8216e42bc8c871072230450d8991132a227c4c48753081a2b9c007856d0d82221c4bf8913193a0eb4097899b04ee28b2443c6c1001e10342bc8e27110d227e3a38c490886266c4bf8c01144d15b64ce8031126a03f44d18b33107620cc52a888d0dd2170c4a4842109a625742dc8839118215e43a98ae7194e1b044cf8e331342362c4cd8c9d16b225fa269c99d006224d407e89a3166620ec4198a55111a1ba42e189490b8216e42bc8c871072230441587e7123226444ca807510e61c6c38e87470e8626244c9840d15ce1efc36084d317c6267c36c8969189a0c32051c999014625740188935133a268c07e856d106620ec41c883d1436295444688c10dd224dc4bf8373006224d4479812f133a)) (q (ReplayFast.packedGroup 6 0x1bbc13e8d228d3f295450d81cd03922c2c1d744db88de1b2426d436f92c625041b789768d2b1a5434f46e58a1e1b921bec35706f921ce2bb887290b31cd442c420f8afa083a403c739100d22862b98bf08c0b15cc30248058d36201238bc253199d1b9638b86e4913f15f46344187830e3c12191c57d0645221e3988d8890eb1a2447c437d8d160df2439c13918b501260248ce890d310bc61c485b8b2e2b4a337c7310cdd21662148a4888c7118c67b420f8ae6083a418c6891541201e3458c328c0b1ccc30248058b0e2e8a3ecc73112f100ae2be802a8fa7108450847c788162eba279c04509e51f162c78b1a89eb102427a47bd8afe347a3dcc7531d411e962e88e8e8ebf081c65447198afa23ca2e9c57d11e1005e2e980168df7104c54e46e9868223d234fc62b1585190639085388c7f058c30f8db68c7b1ad431b45fb920a32fa2facdbb16f916a61b98bdc8adb098c5df455787763b8c1f0875917ae317a15bc2b7199508c64aa810d046113d677c87590025138e5a68eb089b7379c29c414f829e05f2257c06502fd127628084ae88bf098c12888d28887117c231866c87a32944759875701b600dc2344387898a1d64602437d847a1b2c47c437199ca258a1aec25510e9038e0cc8ea3164e038c048872b0a4a3be2118c23112a90cc65fe8952846b25ac11a8952860b101472c4303880609941cc42fd80821f1a17aca43161508fe07d8bd8846b030c5fe4231823e235210ac2d1060d06ae2ee82fc82cf1794095cc5702d9032e04181aa80ff1d7c715400180021e52001ca6d08662ee464340018002000c018899d09a6266449a857901fa268c03f8989085610b40b3812b129231640fa85c31726032a095c9890852134c215842d02ce25741ba8747045a109449a89990af224644c88995070a08c44cf824712d2108411a85b90b8216ec09586c1047e280410a83cf17b908fe2dd85c1049208dc4ae897f0af203f448c8991132a1f8448482f502d608fc0978b69110a0f04477829515250bd60fc86071b261de211fc8e30fc2092411b857901fa05ac0b88b6916a2190c51a80af10a5085612482370e8e282c10a879f19ee2ba211ac247049208dc4ae842d08560dd43a3857901fa24644c8899509ea2214447888b141620f445280cb03f21f0c417879b0a2623bc5ee863d0c7e0f44651885284632624214897f084a15e407e8371197e20cc41d8a550fce22341be84f482cf26241ba8999126a15e407e8919132a059c4a48c59144a07d45dd883b111a08c20b3c241133e08b411c89690db20c1449b862d0d3a197203fc99d084a134c49a89990af203f448c8991132a0f340b3894903ea170c11f807f133e08dc1248247019628045c983870469032e4ae88ad019508d62bc80fd1416321c29a853b1d12191438e872108de1e7c41188770dce201419882de80ff25742e181f50ea608b4212857901fa08d45c983eb07e601fc7414235915a0d7203fc2350ea60fac1f9896900fe306c2718cb8847f1d4c11682410472267c4b486d90816329c34e866308fa16a20b3c753084a1034687823f12ba059c007899f0606091c57389690daa1b7417a423f9236090411c8305133e25a449b80c31671072e36e8bc08003000c2128031133a134c4cc89350af203f411f85b90b8625244d1849d166620cc41d883914aa1f9c460800112ba072c4c4842912fe0df44cf88590d821b2c52383850ada25a426d83ba86fb26243a3869f06fa26843d3860702d604bc1de437d8c5636320e5c40d02ce155c4cf4001806224d44cc899d09a612745998839114a23043d6883b116622343f3823f0b8625242dd85c10b72000c2bc80fd123226444ca8075039626247158375085210ac21681eb0f961f0c3d18bbb02d621a43ec805100021a3c64a41cb806224d407e899d0af2134c3f38075111a24644c88995081a2b9c22186c1133e1a3c5f182a9191232ec391872108ea0df466e88770f3e072c0e787c4893b2664018899d09a608fc4d185c3129216e40018425126a15e407e838507d612744ae8371133e155c4c4837508520fb41c9897f12d220cc41c88c10ada1b0442c456d969a1db4095875104b20ef44668b4501ae3a8a2abc93501fa26743a98d0f001e2b9c46686c10ada20e44608e3313421a64031855712fe08ec4cd8585092623f42598a4f00723a8a2abc7530aad15b63a98b9712fe155e1f18bf30e32389c17d449d9332267411f85bb0b82000c01884d3126a15e407e8995093a267c34782a90a56155c4c4874706ea10ac2168393106620ec47787e7111a188403a8cdc8aaf00c449a899d0af21a3c154847507d6134c2dd85c10b72109407e8919132226541e6875315ce2c4436087e1102e238c484807506fa155c41c88c10bf632541ab880d197a24fa2abc393172e1c7c480885d0dce21da24ec3eb133200c44ce84d3047e170c4a485bb0b8216e400189350af203f448c8991132a0e1422189891c561d1c1ba842907da10ac21681eb072625a4419883b0db229543f3812b00ea05ac13382531b261e8c4668d170be9110e49884250ea62b9c36b82f598322f0211fc99d000600c42698999126a03f44d1823f166620ec44682f509ea25720b3c40d02cd0bd6018893501fa26742698b33107622344d182f50886267a11fc99d09a6266449a89a301fa) (q (ReplayFast.packedGroup 6 0x203472b86cb0d1e0df4608885c89330a8c6c786cb0d1e02e463289a3118a207c53b8277047224d41ab883d117e23944d2839301ca246c07e87851332269c376837d0e162b6424c89a081731804365868f0546363c49a82390e46268c4d280b9106622ec2a183930c9e0004072891b08da2eba05cc8910c3e268430e86cb0d1e0d5c1518d8f137e20e43d688a514ee09dc4b980b8937f187c31187210e460a8c6c78935047215f448c89910726039407c891b01fa1e144cc89a71b86266c2bb85ed0ab6156409a89be942307d450842b983f2014c30c80b705712dd62ec847b1c0d0b2e035869b05952d4e3158b5293571a844d545b18b622dd2224c13b01fa0dcc2be8885111e286c41e87b108920ec41c9816d02d623ec19a8d55003e02b451a4c578afa0dd43a388ee951708e41ab839515160c32628c523029615aa50fc74707ae2c340c18185143d0ebe0cd83ae988f120423d8e98987309dc2e94c3386ae206a272c1cb12d10a9615284e4928b1ccc4488a5512891bb6300876f0b1a0002269c4d31cad19ce376827f0ce530a63a38cee983b08e41584c198f161e140004c098c021e52602c0f515e1072e36a81ca980322bc52640018002269a5fec0d907c92fee52e88cc97ef383c685895c880b10144a44bf1929210145508bd51be22332126c399049a0e6a5e2c97f1a0a344c707895c956f0d6c1a98a6c8b132fc455b89a50f0a00c475a8bc50b12354a5f8c1090232233455b89a518821dbc01887311d6a2f144d0829916792f7628d872e97b317b42af41cd885a0f5c0e6877c97af0dd412383ed071d2f2e1a382c481c7030c071812111992c5634e8b64945b28b463141a5834a2692501c7850061267617b83e28c370044319861a923703f407a89990bb625223a6c58d150d150e2b289a2866710ac1ea83330ef5088e40386fd166d06963c281a4828305046cb89a2834b1e2c0184141849a25c401b891b034a088c4d281410a86176c2e685d7129231645e083f312d234e42a4c0d90899150e4b88931194e1db44b4826b0dae0fb41f982211782262450189488283269411181a5049a25c42be89a30f1626746208785028224d406e822d01ca09344d1878b12e20e5c41e80c512621db436b8655147e2f02062c5db0a9203144a44223834a2694108c7290e9e1d442428bc10bae1b5c338865b0e7a268a0d2c24d006e09b413885630442088c3a681170186150c4d2874f0ea2387c2ed8bc10122268c3c5832118f2069410881ba8e9b25c4093874d134524761ca88bf0e462f8a3a6c57d0a8626943c5874d0061150e3978a3f0a8613d44d2424d845a093401b8111119a0954128821f044625a44d2895d189a267c36589a30d1e2c5445f88e50e161b8c05c878512392c567198b1513412efe2c08d7297731d642b0424d8222093257ac55b0ab204fc2794a7786ae2bd2518ca1d14aa36ac53b81628a8f287450d86eb0d1a0a0451844f98ef21dfc1958d6e82af048408788cc818b26743b78157126a07d445b85b9149a03120abc11d006215f44b840c59336150c2a385b9034e234445b899d0ede246c0b081f5177218542f38d2d0ad2123424980d713422df44cf869d0f2a055c3b384f9018a352c3ed8ab304aa049a5dcc99b11a214040abc76f0f2a1d9c2eb85cd17822ee435186970d3a25744d0899f0fb22df44bf848d02ad2ee6256848d092626845be899f0c5a2be25d7c58d0aa5038e08780e2974f25ac3c6896897471d4c3a881a492f725ec0bd4b9584d209542344b7f83b2056a5b7c21f07752d6621a89a49673074438c4209841230d401840e38812038a596c6dd1d5d0c6e18d8a0c965303946cc4b2784923752497c11f021a217a298c5c10b7614c449748378a1a20da58dc1bd017a06e2588c5b911e523d64bb896311ea254a567c5c1159d25f61b9837512f928b6516829e9617193423a879c91e70dd45e14211818e08423e9c7d3098f131c4794aff8a2214d2479c01311e52bd6347823d056108be117827b188d2ba62e181ac91f7071447d449d809e1272550c11f04d20e7a549c6bb18bd24be231864a87030e0416b8b0c85170a2c115444d8eb224ba1d7c1bd03720244044844c875b043468d4245848a0e5a141c3ad075e0a141418ae094df087c6314a4d8aee2932473c753080e1db2409c47f12521a844098a6f049e29ac62e88e694df11fc29f8abb0aa218bc5354a4f82223b72201c40314ba117c1cc435d86ba3b744d588d285eb04ec2bb82f49493140465942f58bda0bd2523c58d0d3a01b2519cc3d0a9611ec74d406d88fe12cc25680c500da00bc0168d1c926f1cb43198936945b318c050834718c20ef2513c747030617c45858dee85eb271c5c682f51ac919c6395874f0ea219c2508c0f51421289641e839694232dfc1cb4a09824a044446949f194ba27ba2abc557077925e63ad872e800315f400045579c16155a489c9130a9924fe721896c926f30f472449138a9630f40878464844f042c113477588fe1a8455d87751a3923f63a98a3291f3046c73f403b8076119235ec3751b9519c6242854a80b3046c02c44f59c3e1db2071c0e30bb2173c27a46378246370217ec045008619c2069c1c901a60bf2114c6bd045218da47ac41f17aa27ba070c0e11db523ce00580151961070e0e181c70e3e0eba478ca551436) (ReplayFast.packedGroup 6 0x13945f0872b0e9e330c37680910a9a05040878b4b16e60cec5a380c703ba06ec5a285b103c2072a0eec9df134e077455381d9039715a41e18bc51335031e5d180a5018e06ea071c5db01c62b9c1d781ca84e325a41f580011346269c2be8031070a277c62c8753017e1b640e585cd0a3a1bb461e8545024e00246f680d907ce0f9417480c583d2113c2fe8c8b0c7a294205fc7530002268c4d3838513be23f42eb85cd1c4a1bb446f8a87017e1f1c190803501862b4c13840bf934600044ef857d0062269c3768a8711fa17342eb88df1c4a16e449a894903ea03d42698561017e20ec41e88b3018a29344cd851b0a9e1ea42408465122a331c226833d09ed02fe3a98385172e25fc06183e317721ebc222800706be029413880bf1609158646f8753045a2c1405f8093000e15826c7c8fb1c692a0623f858f150100260088009024d3006207839a8adb04942b643678926323c0088c0086bf0d9c1af80a49aff124c6bf4d8d947610f414f4d89853e0eea6c3c6e30d0908ae14c822a9a3b1a845a144af840e12ba3afc20716490ee6556875f186a2fa41dc817499bf1a6c0358cde93971a5c39f477588fe01ac3ba89cb049e098424a8ab30a36042c2a7453f88fe347429f855098a3124c6284abd8afe2af24efce4513bd005e00b8a329b071b447344d818702287a6b6c06502f935ae3b5845a9ad335a40bf8ad180ca2fa45684d69986a081c21e8ad083e705c40b681f315c132ae319872e850f111c5148287026632aa6b2c37507de0e3a6aec40d1495354e55783e4978f0fcc5e34c1d86ae307259bc45b07ca065455146f5829a02921efc3ef0729028e23e80a2839f1a8c6e240af85020f141b9857d07620f7c0e78b3708760cac05786f49a970a0430f83c506e615f407e802b172e319c40d813b026e20cc41c848f143a1eb4438832d0876014c3e5428b85e60a2a5efc36b17bd030e00882ed01861582630c5ed05ea04ec21784310abe2e84279409f955e029404f845a800b00146304c5d800a3172332c0050cc905ce00281728cb3001432c4209800a08225cac00517290ebe00283ae988f0014623403b800a00ea489c005122524de00289368eeb00143ba43d1800a0f423edc0050fb535160028ed4986b001461a4d43800a3ae2555c0051555337e0028cde932f00144cb4aa3800a2a8a5d8c0051761332e0028cca9a7f00146f04d39800a3742699c0051b8d34be0028d38964b00145924cb1800a32c2474c00511d12e0e0028b8288cb0014232446b800a11aa260c00509812ace0028ab2898700142614469800a11a225dc00509752486002892097d300145f44aa7800a2a9a568c00515a12abe0028aae9503001454040a5800a02924fec00513f9287e1f88a1e9a5b18ac348865e9a4f0fcc3c84d23851e1a0a0e3c5f1038e184a68fc58d0a9d346e39e8ae29a3315fc2b34d1581ea3512688c181084a397a600cdbf0ad519963328c008453199411449a19df626825a9cb53134128b63328a2c85970b2c4d0461b8c3626822abc6650aad24de49b89a08c7b199431e46958d2a2682393c727134132de3328cb69a1b199477147f18fe22682562cac513411ef63de89a09a1738144d04cff9dd6268267bce55134133d63328ea896e32dc44d04aab95562682677cec7134133a675289a0929f253c4d04805900a268266fcec9134131ce63989a08bff17fc4d04a45948a268266cc6651dc12ffe5ff89a099a337f44d0495f8cca257a4cbc9971341333e3328e1695e72bcc4d04ccb9bfe2682662cdf7134132ce70489a08847108c4d0404d8cca013261bcc37134130c661889a095c72b8c4d04ac7958e2682654cd8313411eae3d589a0993b36944d04c979a2a2682647cd1113412c9659289a0991734344d04c558cca3152640cc81134131ee66f89a09887310c4d04c7999ea2682638cc7b134131a666c89a0943328644d048db8cca236a590cb211341084e10989a096772cec4d04abd957a268214dc29b13410a4e14989a08cf719ec4d0428f851e268214cc2991341124e24989a08c6718cc4d04295852a2682348c69113411a6634c89a08d371a6c4d046978d2e2682349c693134113ee33284fa853f199414f42a18cca0a82342c68513411a0e34189a08cff19fc4d046818d02268233ec67d13411be633286f88cf319e44d046758cea2682318c631134118ae31589a0892b199424a46a58cca1a92631cd1914552f9e1f78e3a902312444088286974307e45f3492d81f22e82494c68708da191c34d861f13410016002892d0f1a24a2630c06b02a22b645568c3498bb105c3a989210f5e30d262dc43507c53046282835b0e2130063c08ad5086a24841fe8ee10292080c59a4a718afa29c25f0c42114951f4e21087d30daa292a55ac24f156905ce61a81731559272e2c789ca975f105c6534b819b2613e43854ad98b0e2f82538c7850f1a00c2531c37507b114662be851890f30d5c43c48f1885e23c2513c74714e1280e09d8a6293db04dc0f6816a8e2b22f438a49e38b862e024dfc8891801268672089ec92e710b4513491b884a2d6a244c93109122cac0054543822e278a24cc6010afa02e450189a481731b2c34783570546363c49a857d1232264405c8c651176231445f8a55107a207c4728deb167e29dc43c89a309321c7c1bb83730f36)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a7e04588768ce7022c3d14671811630aa31fc08b156112160458ae084cb022c51a407f947a18fc242801706da2d7c132867103c208b43a9807f03d6127c339812f160625f42a083931066286c6e58ef1130519ce6e589cf12820dd41e585791d2d127e24f89ce8ce309943b08b5f0c7e12141b6822d0e9e1d4c33885411b96260c778884114022e5c59f8d6501ca25ac4a98091175a2d52338c1e116be18fc398848505460db400b87410ce204bc0a889cf13b2143c2b985ed0ab6290448587a684cb09944bb4671877e0ef421e821e8c7f1d746408a3c843f087c14f426b800e00441354485947a258c350875d0e52314a132c4850d0e104c1b6826504be08b45af87531b963b744b1896b15121a4c4a083570ce218fc4c1467186f610a414083c914e918fe46d839a890b0db412a875d0ea21d3c394865b007611f4009436d802e0db424286018f1a30622fec63f133112163a887291bf2323451e436d94fe1d841cc411181420db200bc7510e9e1ca424286010222198436b87651782005c1cc88b882231d3c3a884850e5619cc34f85d70aa217f43388255022212ea338c60112ee005c4d145fd8d3e175c338873d0bf91a7e3a78751090a19cc0098015119a1e3451e46738ea21d3c39580370016175c2a846018d4217f63a78751090a1ca432d87630ce216343394127834e049a00bc74f0ea212141c286010f1a1d3c3a884850e56005c60b8550802f1dd4072874f0ea2004c2eb86710e521d3c3a88485070a1a7c0d386ed0cc208b42948b5f0ea61d0439586930d42005c2bf85fd1bea372c4ec83ef0dd6345c48283968eeb1ca43a78751090a0e1434f81a70dda198401b8529024e05842fe46ed8e9e1d44242872b0dae1d8c009800b0ce215442c781268d3f1d443c68df90f1a1ca43a78751090a1984116872b1152154407286710a522d7c3a98741070a1a4c350801715d612ac2fe8df5147a13bc6e5895313b21bac0488d17174e24441f68a248ce71d446fc463f8f1a273a2fec78d0bf918063a8874f0e52196c32f86d70db2005474e45fd8e9e305c3c689cf0ce2163c4a045b5821a047c4b4841b17b623322d7c81f0f62014c0b68171025e02cc5c883be8b5b16b42d745b38b6616d439745f78d2618ac57c45e3892634622f0cce11701177e1f88d808b971a2c6a542838e720a0a1b3c69706cd172639d8af488930f1c22443338f12346a18dc747066507363a381cc838b0f1c18d41c3838a070a2d8c73511e10bd639d82f48b53163440945998e6a1a7a2cac733138d164e2c78774802f077400b458b878e30122a1c2030a85158634686728abf1ccc5ec454f8b0e314229ec20717bd142e39a8c2889fb1cd451344f7878e16a2104c09d041113962c788f889a71cc44fa44998c021e4a227c6010b31111630085e0881b18042ef440b8c02142a106c60104190ebe30084fc868718042fe433d8c02178a19dc5cb13bd0c8e2e489de8417082c4ef42718b2a277a108c5f713bd07863c789de83bb162c4ef41cb8da22be20a0c6d71901038e2498680818f096c5a940bf8aee02fa062c59313bd02fe09d855e81731e2c538408b81162712000c78b0001022e4e0878d132900063c68785000100c61ba872f0eb6372a004c67d15c61acc56340018f2a277c4d389a30afa00c4269800100121d4c6e5808b0422267c5eb80b9107225744608e010dda3342045c9df0afa00c44d18001011600243a98dcb017e1d444b48421018d002604589df134e268c2be803109a600040048dcb06ea1d1c05f85db018a146c2c087dd12262a1c072899f072220cc2688caa818b1bb4543899f018a03942a287d312d202e40ab40c59336134c49a80c503e207e42f68577178a176c3a383750afa0e44419889114aa326468b87a70d2e1b8c2798c790ab2143448940c5933617b449a85770e8e0dd42698991123215f41c88bbb106620ec4488a551166326c64c8d170f4e185c6e686e7173613cc5e640bf9292163449a80f506ea134c4c88919134e2a1c4cf8391106603144cd851b017d03162be80f506ea0e444198a55193620ec45981f50e8e15dc2f68d17177637942658dcd1b2502fe4d3874709a231ba007c51b064500264d1857d0062277c00089a7028200242ed840d0dda038c543891312d2267c007849912b9002605f81410002268c4d3857d00620e144ef81cb12d2139420586d90b9a1bb42a28c3d0012049c4748ded07ca0f9c1a180c48397268c000858d039502fe4d189a713be02fc4b486ed0397277c0e589a2817f00042058be1017d050604589df134e268c2be803109a6000449a851b0a3a266c2bb85ed0282252407a81f503ba07842dc8e250a7a184c54388b7133e20f43fd8397035e08b4123806f160a25a20f0c8fd12d21bb40e541dd89ca16340e5ca87133e12640abcad312b905064ef89a70002147428f89a30bb61f4c5d386ed150e267c24c895d001e055c73f88cc8117268c4ef8001134e022c1f683f31b9625242ed86ed150e267c24c895d001e055c48985530a3e1204466408b87d6277c4d389a30002264448c857d006225a413885db01c6372c063859b0ea21e9428e8a4b133e1bb4360854b122611b439787470c3a18cc37586890c7e191c1e7842d085622ec45f88e50115031e2be80310002268c4b480e31b96176c4ef89a7126a) (ReplayFast.packedGroup 6 0x7842bc80dd16ae2444484890d107a282c44088a3073a0e4c56782370dc908460ef8963134601e45a388c712820eec4f981e1017725dc21a8dcb06ea11044fa874717d210944f9852901ba08444888909107a214445e80bb12d6105c16083ef12a6296c1028089037e0914535818104960f6a160c37507ae0604122895301ea0e42122c4170bb6081472e40bb886a372c1ba844113ea1d1c5f480a7084a27cc294892713660fb470083d713ce0604122895314b6106410281bb163602ec55a8a6a848b0fb41ba80f5048a022a15dc76f09310846212844116ae27d20efc9631346077c58289ce83bf258c4d181df06e228ec4ec825f13ce2d1c1dd8aa915e9077e55889a280f3268c1a78b4712c60d94551836306d625ac4f98b1f051a0b0415d82c3153625dc03c89e703be37cc469407982d201e20efc43f1bb6005c24189ab14da125425886d71bf21cb42058211077a0cec0ef85b6963f2c7c4b14b4b86e22a6a5a3c9a31682258a58fcb1f15452d0614a869b16e22cd621f8be915462f3a582c9f115f3104c4f94acb81ba0782558ca9b13e52ab641d8839111a23046f44a0f9142040c5654039807205fa463c963000a268a3f5c6d70da2004a0c1c18903061e5237ac05f118d0ee621f8dde82e70dd43f54005877205cc66f806b000a1a8c6cb8b150b2e125477443b98dea080c1dc811714a10ee637a82a302e60ee41b889771d76279c66f861f000a27644e7850f141e3adc125896b1c0222ec5568441086a27d462b8dca955b1bd44e78a0f169a3ada507c6f50406337c0b983b91d76279c00289d91562283c554c441194227d2507c6f500d62ab40a68aa3101e10644f946f5854605cc1dc837112ee00144ec822d12a61bd46e58a0f139e040c1ef883b111a22843344a0f854605cc1dc837112ee0dd475d89e719be14a455480e5141e092c3f5896a9553163c6b446f5877205cc55488d315f200dc2c78e270de92be60b983b91552234c12c896b12a63aec4f382a306e225dc00289d919be273c33488a118da222a556caad186a05d2554c43502e60ee41108aa91c1a2cd21dcc00513b201ac0b9822d07722a140a48977139e2ab461a8b0502ea039408389531142223c41e8af907bf0dd41ef4b1384e627ca43ec38110f92c16035827102f92b462f6866e82e705cc3c3878913e505ce4ef81730cd309cc57a417382e619a414682910dea30d45688b0519be17b45898a9b0f1a25dc1138a0f1d6e28bc4a988a1110a01ac6ba8944962705cc3348291186a2b445828cdf13e636a44f48ca11cc52c1672d89d895a305446b68a068deb30d425786f502f119a669f8ad1058905ce03581731a7e0b120b9ca8314fa337c2cb800519ea09c403581730ae209dc1468669025e05240a688d315462db44f38caf1d2919a6146850f19be339c0ba89f51da23adc4bb8953114222143348c5715f32b546e54af583c227ca507c227139d1fae1f68a0e8a7f1a8429f41938fd6064a573c51f08d12b8628f848108d12b7e319828f01c52ade5a080e317fe09dc0978a24939b27343b04ab184e230320cfc19f07c12a9e05a81fb0c251dce52a87431a0e345a356ca550d5a124468b886b0e861d8a356c77311de19a43568a758922262e432869e928f262c4cc4405928e0fec2024947928e26224fcc58f13f129c605a850f0b9129b61308d1c816b02d430943a784ee0e9c6af868294d318ac32e466994aa22442f687210ab21c6c3348d1694bf101c69e4a5180d6163c0bf40b5816a18423d9c7750f6524be14a878090bf37c45ea892f10be09a45d4419d9aa606740524641820211d43208d30946b30d40bf408786d2021c1924a278d2218ac33f4a258afa2eda50fc4851b6a1cf2509c6a11575281e5f48bed1a71277e5ae89f684132b640a8820915491aae50588bd0d550ee608481490771137625a84dd0965262e1fd898a938f2abc1f149c58c3a1a124e0c0a7050526f613b8b3c932b2bdc52f8b56830b06140c488769327124c5f548a78b0a27222e3c5c70eea229a4bec849145125a603482c8818303040524937844200ea489c06717d22d6a191c51d064627e247cc23b172d23c60f8878a91bf005c49881ab0025219e05d82c48bc7146c2f1447788ee219c34f4083926e2f7200dc01b099a020a1b6c79f0ce5028e32d865d08da08b4766853a802f0db400b82550145236e1e48d008bbf18044b840a38bbe1d741b687510e9e1ca434e80a30cb6004c01d401794fe005c30085de8147177c3ae87290145177e03f89a28117022c2ef41f3811607ca057c08b015d172e04585ca8513022c14444498116112245cc08b162522a60458ab689f3022c27c487d8116287a298c08b0a6121de0458a068507022c14140d38116034a001c08b0005214e0458d6e88c7022c2314433811610ca0fdc08b03f502ae04580aa8dcb022c37246458116191201fc08b007d20be045882e9027022c53447f98116264a3eec08b1c6d1f4e0458d708f97022c5094081811602020c7c08b031d1f0e0458d208f53022c56f47a5811633223d1c08b10a51e860458cd28f33022c65e4131811604c23cac08b14d91e4e0458c948f1f022c5fc478b8116337225cc08b09711dd604587988ecb022c3d0476381161fe23b0c08b10f91d0604587ca8e7b022c3e1409981160262376c08b1379)) (q (ReplayFast.packedGroup 6 0x17a63cd87988b5315cc299459d92ee254c4e78dcb13b20fbc50745438a86104449c8e39153a39422a1c95309ff1e344aa4417882e07a2278c61f08de1b92274c0f5178d12261fe8417131d0be617c861888f717ac6b342f98b3a185a12ec5330a26144443b4201907a22f461141ab8e561d3c3a88c470aa102de127825c800f17f40f480070a8613c44d18201128202dc20c85db08f60be400b847f035624c4244807114d61474655447b8bb63a4c5d9851b147a32ac53542f983d2279c1238941083207843c389f50afa176c4ec82f91b9616a43a98d5d097e17a41f183e509fe317c23d8e0b01ca0f0c4c18637172d11ee23d855309d21cb465946378aee20cc41d88910fce22cc63045e9884a10d417a89828b531e1c4fa841903c228f452586df0d6e316c4c183e3084a0bd217cc5770bda1b2c123857d07da0dd46828bd7130620cc41d8839168e212c52a88b30f5a2304347831b039a29dc65d8355051108062788200816f10643c389f50dd607842ed80b71b960fb41ba874718c6279c00b847f03562bac24489d901ca345c6828911130620f43c88078816f10643c389f50ea6357405b896306ae05a44f3847f035637e4244851d1c4629aa05bc7531aba10640f0878713ea249c4d985db05f2260c05b89e708fe37e42d48b2289e317f40f4878d17ca16343c28a87134e267c0abc37d02ad0c062c68a32816f0dcc2be86eb02d2380430f88310d12318c1ac8351060222ec46288bf0a06287452a81d511ca2df427c885309e217a405b45438bfa150c31b85fc800f17f400385430c6f268c4bb841916ed150e31b8712800f150c00382a319061e3431f4007870a1954003863c8cab0e1402d878512ba24cc56589668a8702e4100c5fd022e176c4d1854315062dd42728201012902de375848f10e2219432a8af70e1602dc281874108621f4a32ac6c50d9a22c46b3869e85f30be421a8b368ca3393c4e7463f870a37d44a0463d870a16de6d6894089c700044b844898bb612244988b2b0aa2237c00a846889a701e44c144cb990e21da24cc759133911062f3812f17fd0f6e2b3872d0e561a1437483e287232a8c5e4427185262f220eac1f108620752105c271041605fa1c3c0f30ce10c8e08e8067146907760ee832286ff368c2e441d5826e16642f881d4856b2e645948dd2804f160c2b4401d803a009c15a42bf8e160afc384437186fe2f4a1a0c01719d1011e0238ad88677076405242f998b634cc1a0878085870a5434d8b34857f02dc41742bd95c2154a146c69b15bd09763178a12838f17ac3a28ac91cf602d40e381fa848b153449185530a3e24dc1f142298d1a300a074c0e90f950846315867d15c61fc43598c4283d32e9c4b641df850228920ebc691158d05ce2e68b22819f143c2b985ed192d03060a885830a3615a45ad8b3d04120d1c0f48046817b01dc03980bb86f621f204fc96314ba2a741b88a090741021e37882db10122144586407993462bd4003896303be268c5a388c700f227cc24a8d471536104c15e82bf04ba27c42278a9880f33ab44fa8007070a258c0ef827713462d1c463894100f2372c3a389f311ea351c2098b4b03ea279c4f88c21139e10942e18941139e15e426989f51b72179c5d5848d0d12221a03cc00712c6268c21a83fb184227ba003c9a31d1a27d44b188c7168e01e44d181df013e273c13b894113e6001c20b81e10176116c060808709c627642bb80bd13ce32bc0978b02817b005c36c8ca71cd2305a043c977118e25044b181df0522268c699895301ea07ac0f080dd168e01e414680cf13b2096420b8a07017a021c160875d0c7a1cba067c01903be09dc4b18079168e231c4a089b30bda15dc5b689e70d1236ac33788cb0fbe22ac48581711bca132c3d38dcd00ae1d0c3d940c18a3e146c5bf83bc800f0a4404f89f30df227d44e7894103c202ec00384191a66116a003c96b013e273c4bb828d1282254c07a83f3000e372c06081730e5a147c28e89e711a63aec6fc8a58800f254c0fa875308020f9422d8c5b0302075c62f838717e6001c3b684e30b7227640d68ee7149903064b5897712a6250407a809f139e0a341488dcb05f205cc4f38017019e116c10880c10ca21cba108c01704221db2067c459019d08460da8c168183005c39783bd0caa076406082ce819f005c04f89cf1ad61da435080cf1d761cbc1de86570f2d033e23f8662813f27cc4a0897701fa14a4146829104ee033c6e584350ea610045d881e10f0e116c04f8c5b07ca254c2bc89f5017a170c06e821105f609141608325045216cc5964245845a096c4b089e7119236aa108c4350ea6100425f84c517e611143b640cf8f0e25dc1ba894101fa15f4146829104ee249c4fa86eb0e8e084421281e10af2037412288d309c6033c4ec850f1a2e2444484883d141622041c98c87099e2a54014c0290c7d09161e680fd16da279c0b98dab12d6234420b8d91107a254c1f78cbe84232504146829112ee03f412289e716da234c6f9897701fa09144f386a113ea361412d833a83bf258c03c89a3118e2d1c0ef8211139e25dc24f83bb17d225044f98425088210d46e5824513ce0e44161896a8723096c43382c0858725dc16189f4867725ac161c3ed03c203742fd8b568583105c616424593ea1d1c4bb83750afa249c4d9861f0d12) (ReplayFast.packedGroup 6 0x2ce282870f01661852312c74319d5057e492815f0136354a2d0c17d01ae05fa2cec72d0f8a2a0200ec281100e0904468883d1092207c5cc801d015d157e36086d90abe1c2a2b0c1fb14cd157e1ab81e88abb124c57144cd84ee1a0a25aca1b14aa111c3bd82771b0d10763c68940880b29bc5164303883a07a2156cc2f12810aae1ab8d5a84b7041467842198d9626ba109cbaf03d108461348693168506b656081e88193329c0f440a987de02643ca88250b7a06243a581ad0fe61fdc4258a0514c60e5c10c82e0803707d43f3844b116605c40d781ad0c261864054801b099a1684064419f8d42096c708416f8a1e15f43d98b0e82db1a3437585050a06224450e8a5508f6059c337877f0ef209fc38d871d0e86214c33687630d5a34aa0b3c68d0dd6141428185ed0be21ea4312807b11621582095c9d914fa124c56c81510a9e2d9c0308d0b196103e621c819e81d30aac34380f9025616740b7855d01d229fc39f816704261a3c108816d114d08462c289d682db16740b7812b01d229fc14081670d0e0aac07c855d0426039407b82a704ee0ab43a3878d07460a8c51382110dc605b4488884918d10ab634784b484270394139821301ee0a9c68289570d1e104442f89ea854f10141cd421393a6344c4a3839a82cf04ac2ae8e4f025605bc3c680f913ee03e41d1828102561a1c0b7873f0b0a26042b882730b3a0ab4155827d042604ec2f6850f10e635240b381f909e5084e095868702de1cfc2c28e5a82db1cd4285877b1b9610941fd8b2f06960c0c1cd826908ce2cc406c83e081d315740b7859d02560ab415382ab050209dc3c6827301d22e5c41d87e71c9e157c2bc816d025e084c4ed40e9825605bc139855d0b3a0a0407c868704ee0e8c15180fd0cae274c4d4862b0422038c24680e91391195e0b0868f1069157e09d857502d91576095828117c903a6155813b0aee0bd42af843111361ec4074416f8b3a0a0409580f9055a0aac343827707460a8c347899f144e195c24689a70e6a2cec4cd813b1b2a266426e850f0aea059c53f855d01ca03dc44d89490f6221240b78a2903d6262420286e118762a8400881991662373c1f0809d18951dce347899e8b3b04ac2ce86378d0e36522cec12b0d0e16745b28ad68b3b04ac2068a7f0c02269226cc50f02762e342ba89b0825704ac112c68f13cd0776319822482ef039409184d9139d04ae31c89f30b3a03e44fa89a3055a0a9c155828104f209dc0218adb03ba273c5c585ed145e05dc2098ac50f0a18dc4a0839f02762364072812a82ef28bc4e7859b13ea268c4d981768e6f07844d1417792ee1cdc3b980e501e20414081879b12a621ac10181770922372c3028a4312991dce1b9850f0e6a2e5c419883b11221dcc4468605099e29d239bc9cf1282127c47c463793e627d44d184130f0a3b744a0800d1a0a372a0eec9f3002e131431589f513461cd4343852903ba147460b8abb08fe2ebc2a889f903d2001c07289410c6e254c69387368b3b0a043df89f31bf21a1c1408ac708da005c31c8b8b01f227d44d182a7055609f413b8adb02821674209878506ba1db44a0844505ea34142128d0f1b95167651789cf0a1e27d42f689a30e6a26cc2ce84010eda16e46bd85330dfe140c2ac88848b3b25dc1b989cf145e27d42f685551346372c2ce894d0832243c3b68899116616e453847bf99b617da129c25303d103e62b28eac81d30ab4155816d1cf203e407447b39b4e224a3cbc0f702cd005600a800b0026119a3c8c3f31c311e162098df115123b4476e83a08e7305044f94737949e25da26ec13b01fa13662ba8166896b277459d89ea88d718cc23544538b1603d4748442382762fbc4ed404b8e7236f201cc68f09b100a62aa8495005226144db892b04e61e244fb80390096250c02d8e63060b0bd42178431027617b4375857311b2251452087df1156242c6568ba110a6345a025c6a30b2e2e94035847d096a102c1038a91137612ba01cc6a313d2365c4e8804b0b2e01ac01c84b509ba102a025c029130a250c02d83051a0a34ea014c6a3005225540028943009609cc3c4857703ea27dc2f68d9513a2170c09aca651141012e01484230e6e2554002894314fe1cfc3c482730ae227dc0fa85ed00b636544e8850f01ee32846a489e9025e2dac22983bc805300144a1892b034e012c69d8b410e6e1e2413989f70aee1d1c2f687a71222242448786a300b6365441e8899116627445878cad0a1e04d4014854314fd00a6505837501fa2d444408393190e00a23c1c83d197d1da630f8c7d0f4d0c162f689b712561da44c28c9f0bc21e0c18289548ed3328449745e181fa17b428787330af20bd409d88d906e6112411d84311a92225c52083930a6e133c3228c8703f2229448586430bc11d8641e8d268e27096c0f444bb94e60a82206c58912690cf62078273067a29747218398867b103c5ed833d1c722e1425d84c108191ab62f78eec8ab317b452a88911a2e11ec3bf871f0e3a1ab42ac470986f610a458646f18c4e09ec6f146df9c0607a2004c62b00111b5e57186cd8d6619f232bc691042119560fa80f713c61f8c0b5463d8e6a10c43cc87cb1b6517f602d895887fb0ff40f440c98f7e1d8201cc4b5153212cc064803889b3136440344878e56148429183e3183632c417884870015))) (q (q (ReplayFast.packedGroup 6 0xe449b8965134a24ac1fd8a7f0afa05843a383750d2e1bac00e89850412143c2f687688413276c489820887f7008c0d2c85b13420df44b2403988b200a42948039134903062f685730dd6228402f81f7110a22240f78a55115e345c58b8cad085e214a032c0650b422a4201cc5890bbd00a64ef81610052393c0608a7f081a2de41398413007219644f4403982c210345bc841300460d5c1fd8dcb0e8e1b2c3478be50dd635046d8803913b610945ad89848183393c2c880c1034a11663c68b1513d110561408007183a205c500834c834b2a1c4cf40c19c9e03045f2411d924a0f9a060c9df0dd6277c0b08029023a10542be81a50c7200a4151895f048215f472789df0f1a26dc4c280c104e6276c1be85ed0cca372c37a874706ea0ce468b87691222242448685150a2e20f445e88a307be25d464486f101fe1b2443b441592561e3448c411d8c3e0f141b986eb1a4a010400ec3c5003900a6727811d005202e44d240298f1a259452280290de504762c8816114fe10345bc811d08262594035845902fd0fee1fd8b78822f045c19c41f3882a0ce2058c9ed065207cc0588264900b07e405881708193005c06447e9890620122ffc5870bfd001e1f9800706710b9e61a85a0852f0a5c1738c248093012471046f5882a080c08b859102f205240a688a71a6e203c0448be88cef0d5c11c867689ff372c1208d64867313fc4a9432b8272364c2ac432986721c2c194832b0ba51b362008c5a8d7f2b9c69a4323813a0c8a31ac51b1579067e1b2819e8bff1a6c035828d0a9e2aca2e5c7cb1b3516d611e8a7705562f8c13b86e3138915963a488f68a2718ac00b8a9b07361cbc06d8b94809b013439f44bb8c56327419986cd1885106e178832087f3071c43b43038ebe21f2177c4350bfd0b363f685eb1cf610ca00ec68b0039098e25d82cc849b03f463380450482172a10fc79f03e219ca10ec0111b11049631a82ef0d7d03be28980ef0a6904660fa8256821315e463b87a30dce2e6c47588b313c5008e18180e5024a194c08c81090aca0874011897f134e2664681824d07322d8c4a4895704c6170c0fa88cd01ae0ef41df8347043e0cf63d5899b04af26fc68440238f1a04644c2878d024a103c4b6833d02120c0c3f4895704c6235406b8ad51606008a10ec9d502130584084878d08190426181810902c224fc3f4840c823308742068119043a103c3c6896d12862a2446a4119843a0c0c08c89d4843b087420d82630fd209341cc421d824a393c10e82570f1a23e44f44257933e26244d2421d8ca615e4181810d01b60e8c072821d0dea25244d285c303ea310448f89af12ba266c2c287ab1a52233c3ec421d8022058418180e50ca61e243c687e913ee08c410e82570b8625941e489af07f2276a27fc4ff1291106e0b08303024a04a420d896d1ca216d2181c977060513c623a84f0860709341cd425d9912193c5b0864b0d9214c4311825c81f711d407d8b60849b0c0c4d24125824a0c0c20789a4824b04943c4824c824b26a44ce8303035a2fec0928263074126a63c6899d933a26a42078a5d127d26be0fa8a4d0fc62bc24d4cc090ca5267632987e918110af615e854c843b250c10e8230926f09cc4d246f597ee10320f4c9370cb900ce01981e8833f067c0f4433d867a07a217fc6f503d1001e17f8006891312240f44487890e07a2160c2c103d1262657781e8930f270c0f449819d8a07a2088c2ff022125de60081e88adb15b40f440c3818607a21afc35f03d109ae17f826a818f031c0f4496d97b607a2393c72703d125ae62e81e88ccb19940f445498a9207a24b3c2ff142d13d627a81e882b305640f44959965a07a24abc9ff03d1100e20181e8889b11340f4495585fe2a4a22fc45f03d123f647e81e88d2b1a540f447c78f8e07a24a3ccb703d11c5e38b81e892732b0c0f446e18dc207a2264c4c903d124de4f281e89243306c0f448b585fe22d2006c2ff00191fa63f481e8923f2afc0f4491585fe317a47fcd2f03d123e667981e8809301240f448f585fe313246fc91503d1231e48f81e8914f2e0c0f4488791fe07a243ec92103d121ce5e881e890cf301c0f447af8f5e07a242fcaed03d120d617f8a9e811302240f442eb85d607a218ac31503d10c4e18981e885cf0b9c0f44319863207a218bc31703d10c3e18781e886c30d840f442f185e207a2177c2ef03d11b5636a81e88da71b4c0f4408f811e07a2176c2ed03d1108621081e886cb0d940f4426f85fe09ba04ac2ff01290bee17f82fa905f0bfc4fe4809944607a2190c32103d1024604881e8811b02340f446db8db607a236ec6dd03d109b617f826c863f0c7c0f44325864a07a236cc6d903d1096612c81e88497092c0f4425184a207a2131c26303d1099e13381e886230c440f4425784ae07a21b4c36903d1105620a81e8881310240f4441b883607a2207c40f03d11fde50588bd0a6a1c8463247b38ea60f8a3d4c4351a1918f631e83aa8e9710944e08aae89db39946d5431d814207fc6a142f38b060bca174c2e903d10bce28d8d73146e30f4232413588021d4c17989c680bf170c2f6813480670c742e98a25084a04bc4c3891f040e13b402f803302f50b1603582c486730cdc19c85d283a7074c59c45938d42164a336c31d03d1195e2a7849300d61a6c1468b191565) (ReplayFast.packedGroup 6 0x278a1a2c45517950cfe218859886571d6c5104131879604c20efc3c503bd0a5e12982968627008c20143118bfa36b20e5c62d039508d60118234836b1d3c0da42e18046117a09ac09d0269084e00b8212855f09844d5402f804600ba14ecbf7134506d636881b4837f1a344c189cf14fe040c0df42258e262e1a108c5d7130d082e3c38e4b13bd075e61a8583044e350a0dfc3730a8208e41ab83b282f303dc0fa81ae80130024346862b02f214743aa872e82f31a343df414f8aaa01ac53e8e11154607fc0a740438082010c512891682ef18343fc870f0d521c420aec409067105362c78656826303d469340e994fe260c6d68a0c80ff228453e403f9cd60ce2017c02f0dea268a018c8d300c225ea017ced112ee268a014c1bf067100260048029044900ae27e84411c3500a601480090ee500a6004878d0d1e27a2004c63713be1a1c34680291346273c004898301d21cd40178941006200ac53f8af91346260c4a083c9006204c43158211139e277c01f8edd11a60e7c5b1807f091a19f203fc13b0aea0f2439a8927136617940bb889b00a60144424833f0c7900fe31582a3002200fc14e867e807f18ac4a085550142057401f83470cfd00fe1938983027615d41e489df0e6a26cc151807f0dd21a0c24685e51136212422383b10756372c21883ad007e1e5c19c407f879201fa098c941130604c41a2807f93e6005c03f41319282260c37b86b90d7627cc03fc9df0826078471482f517ea372a018c62b0c72276456d8c31069200c2017c0290012260c0748637139e268c346862b13be0a8c017807f14fe1504098833913e605040f084190e6a249c4d985730bda21646e5814d084a2abc2e98595014e211c421813f1e05053600b8d0f1cd61ecc0388df905ee0bc42c888d282631504287898313be27cc0988841112622b42e9842f15ea15cc2f685c313c21722098ca0b1142078206fc447120e2f9a03fc02913461e144f940318dee1acc1518e4714d100be50c89d880131a3401489a30c5618dc343803100121b5c246802e801300245348ac70076253c63c807f0dee131435c861a805f00a401886870d1a002431b89cf134618ac4ef86d701be31e433f88d30032120c108865f14fe099c0178035006e053409886b71229053614d89d90c56082c61a85ed02f2083c4f9814d076e0ce46fc85b308321ee469b41318c56197c11686c1139e2764287892713660a8c4a0849f0c7e15d44f980171bf2166c0eb80a702621b346e5413186ae0dd41f688f3167e04c454584d7107220ac3c741d793e605040f0840b089e12da06fc6870d1a18ac36b8029006200244d1867b0d661bdc04e80a1087a2c940ad83c280ff10f4050809d164a0b82018c0290d1a268c31580310a4a01fc397403180521a3439c8029134600c403fc07f13e500c6343868d0c5600a400489d9134618dc4ef82a30e5e038406d80df03ae2a346fc8ac714d211b4018826b0622084c1898b0303c206dc22241d7805227ca018c9cf0a1e18ac546826b082e084c62d81e10b72372c2b985ed0a661d1c64b8884801318ac2498c31129e002446985230e5e1ae42ae40098926120c00440298d1a1a1c15180290926161450c8009129e322c33240298d1a00a40628c9c805300c44cd8029126a18dc4cc868d0c56277c4d28017000229fc10882af12fe2fdc0eb42af934a33dc39788cd07a2036c1cd841f0ed6083471541d78bda341464f8bf11b9500c631b8e4d00522b5c4ef868d04e600a4315803114fe08443c68b0113b6075c4c28cf711aa38e419c811981ee170c08c41d78bda0f246828c9f1b960a9c1a5823080631a3413986370d0e0abc1e580fd005218ac4ef857910b61e344e58b01125626dc67b89db0a1e0cac43e803108da125c29b84bb110a08b463586de806318ac0eb80090cbe1b6c369822d04ce00541c988d50a4a00c243ec9df0bda143c3c689b7125615e41e580fd0c5608e41c98b3f0e3e372c0678b5915aa1f7c4428ccb025e01d40b58c87099e12340f88d9313690cae2f6850f0af20f2c07e857d106620ec44886df0fce2234587874500ea133c195485b8c022612157c57d0d1a18dc15183a30056286430089da80570dcc07483cb01fa04ec2ba802b055e20fa0c9c1930f31203e4a0863f0af2345231bc68d0c6d1e26738833889d329fc6fa84e88deb103c4b643e987d2372a31bc63713e618dc34789e70c5617dc00b8a3f1bf11b7e2f68577192d0c8e2c783228ba3174419c46c78a3a1d443974665890611922e7c5cf06711966209846b151a00dc1cc44b58e5a1d1c25a405980b22c921eac4830dbd0eee4e8896513b6250c4c280fd047223646a68b9685c300440ad8ca884130f541eb82e10312082219dc3bb077a0a6c19d463b8c421b1c324418387aa37bc16a81828bbf20b444d45918906196c3438693050219bc40a8c1c8a2f15f439a896e86bf0d7c12c866c8097012c40a415984b20562091c123067112863c489de86470c8c59244598a3615fc607417982f212840ba42e78f1200a201cc7210c7614da014c0290a5200e4300878d0b1229fa149c83d07bd082625c8824834b01ac5e4872705260b9c559403993be00e40d2885b04122d921fdc9a10dd60072104c9df00720fec53f82091b961a5c4b289a5125605843758665003a2612104c9df0052)) (q (ReplayFast.packedGroup 6 0x2f8a306c50d0975172e2e18241054626cc49389410c7e260c2bc868f06e62e644b082a9095220ec41c87e1102e11bc44688c113da33047448c87191222a42e5421f930609344a040458b86040c3458b9918ce20cc41d8839008a286c44687ad1182190405740b39d1202cc10f86128bff118c32445fd8af21a2430f8b97107620e411d888d11822b3c6438c8901f6227c34f4115882204541cd45f583fa03322f7c06b0d362a0c5288dd7154609c208fc10d023e130a265c5c301ee03bc26545e594fe134c2db849f172d178e0088c7e840f38544b14065800a081c032430b861612da1b7c36f13e50f6608b8a508617111c25089f283530c2c0d483d88bc32bec131426584ca287a2eecb2b098d176e089810711a5176667d85ef161d174e23786aa8b67023c46945ad8546384c26945a98b0e33fa2ccc8c10f2516466cc864a8b13100c30f895f0c9115d6278853a8ad7276453f898308d2273a100c201161d1586207809e8abb2684499455b804600bc4a0420191360804449453788da0dcc256453383e217c46dc430f832a0c3a291c45f0a362ecc20381210ea232ac2604507884a2fa40538561030d133e35a86b31861095636e825488f3066c26b81bb155e0c5618a83e088d303f41e18d088813080c0148175036e17445a244039ca6279a073c81f0f62335466b80e7070d0ec622a809100510cd66a981950149033610280a4806b0c8418f80350125017602e8507019902b617389f280af148c5368468803f04ec51288470fce21045058a0106e627a441f8b9702d608b400f80ad1576015c4e887b50a1e2d442678802854b1fa42ff402181fa143c09d84090bca100c44d8021107a212423c8b970762218c19a880b054909c61388c348a2707cc044808f155e248446a81991aa514260cc88d489eb0dd41b9898f125e2612271c1170842151427a44b18a361f1420385e30a9e11ac2d6444d8afe053422640838afe020c240c993080d11ce21480bb08e6060a1f6ca05117e367a016cdcb07da29fa005c481001612c40168b2a85f715fc22640f998ea12c2050c4c501420bec07c412987322a344b38037025113762f68a2f1aa1101e31a84070bc50dbe53f841306dd13662e881b88687066c13a41e79c16235c0f3834282af1e340ab44d7811206ea25dc5e7025e2bca187c1bb061e0f8225bc9a30967055c4d244ad84822c246e94069896612b4034840a82bb057417680c303360f9a251c6eb0a1624444868849114617d4514436794aa22442be813b0bda15dc1b3855b0dc637ea1b3c891143604ec2f682f506ce2892106c58d0a3635fc6e1415789c608344cc874d041a26640ab8be4889b146c31a85e31afe079c2a283ae82af267c620820d133216340ab8022888b25143ef440d8ad6101e0f383ae867b04bc69243398332113214ec29d0e5d0c9628785a8853b03841f2406180c2044c0bf426f8d96091c5568b9684ab0244192420d841a25c400089a4841b09541068cb513490836106826f018a272a137c40d01ee08342e181f5134a0cf46204255841a008c2c4839b053a0e6412a826f0f5633da137c03704de233406b8c7284ab0e6c1cc8037041a095214ec39b041a0e6401b829d133e095612a88cd01b60d044d2429d87360e64116840d053a25fc0728339153a101c56e820d081a170c4d287ab188226bc4cd4339841a103414e895d004623d436586970d1e25fc07289910672111430e863318ca101c45d88c5134a1ec440f8a15188233542bc81f508ef16c41c344458d0219f413b86e314ee26b41554339841a124c6b0840d053a008c47a86cb12fe083423b84450556225c371833888ef25fc47088910889101e08f810d119910161cd8405073108364d28c41081a2b742bc86eb08ee08344cd85ed134a32d452f85c303ea1d1c6b18612841b11dc56e85890a521614569895d134a32d4203820d0ed638aa23bc0230b1211dc1cd8399094625742028c5506fa267a251c47715ba2dac6c584a288ef2b74375840d0046264448c897f053a0c144cd858515a625744dc8b01133d1116249893d091a124c284899a86731a3c3d688c115ca31c2058c0f50161069e0d384448253069c094412d834e04b2106c1a70419024e0d380928347069c0d141b7836e0ce20ddc1bb067106f60de8338837306e419c442188420ce20fec1fd067102260448338811f023c19c4085810a0ce2089c113067104860908338823f047c19c4205840a0ce2101c2030671117e2ed833887ff0ffc19c441988320ce2208c4110671041e0838338821f043c19c410d821a0ce208ac11506710246048833888ab176419c44538bba0ce20cdc19b067106ce0d98338832f065c19c4195832a0ce20d8c1b1067106660cc833888a31dbc22843af8ede0eba1a1c76f0685113e3b786f888931dbc37b44478f0e277a0c1c3f1030502be12080ae88831c843724415878e178205dc3f101750ea61e2841482db1cc40b641678e62059a1d3c7310ed102f61f880bc810f1d24043436787520e9a068c58506cd010602080d0887b0f1c229405f8ae6017a20fc5790ca9102639d84d8880715f426e43c38aea11220e1c735038505e62e18178876f104c28943b387e619da1d6c45d08ed0eae34884ba84331a3c10c42ab8d1e0aaa1cfc7310de107a612981e884531cc4114434b8af2) (ReplayFast.packedGroup 6 0x1f7207cc4110d1e324c54e80610f1a08c41cd40618822324c54e89f306622a3201ec2e713a900e601e803901f2393c01c830b007a03742018a7f048e15f4365857901fa010c030837d0552117423781f907261c7c3918be31176231446188bf14aa1ec444688e51b1e01d446e8c871b260aaa030ca7f007a0c2c06e8039008603f42bc80f90806091c25b863d00c1010e07e85790806091c18586cb07462e5c1378833107620e422e8a1b14aa1f9c44688c1114a010c08240f9861603740b0840314fe091c25b86cb1366249c4f989cf093e10642bc80f9023a0d5c154847508de07c44c181f916660e4c6f5802d0e460ddc21a875307ca2f8c0c088bb117e328c4728b4f10ed07e612386cb107620e444687ad118222946438c1d19760aac3c983371d0907c62bc82a908ea15f41b98b99103620cc41d883904fa09e450d87e7111a230417c81f10ce104764e7857902c229fc24f892713660c2c06e8403048e1b2c26980790bca20cc41d8839143629543f3888d11822294082cc870c92201419487930e361f7207cc9271366100c123830b0dd60df42fe84d2807300f453f808501f20c2c53f803d08061a2404281050d1e037412384b701fa00e4030c06102920004769811c829300044b2411d8afa000427a898513b60e4c14a82c3106638f41e040618c0226144cb8964807329fc01e80fd0616100c3448085020a1a1c06e8161048e1b2c1d18b97106620ec41c823b143629543f3888d116623044528043159e00e4643846106e20f3403085e7023a00044ed411d8926161455b41058af203e630089d0810b100c344868f0d0e0c2c06e816114fe091c2be86cb1366249c4e7849f09a601e42f28963082a15e4419883b107228144ec8a1b14aa1f9c44688b3118222942498acf00720644326846d08ea018404281050e1a140430480f880c315e42be8061023a1bfc28287790efe1d0c2178431000504762bc8c870e1a185c37786e703f223c2082c6e30eee30e466240858be215e41a883590e0201ec132885305b21ac2030c3590e0e1c0430b81f109f100f653f803d128218044a1403d861612dc0828403023a0a4c089835704da29fc123857d0d96268410189b3124e27cc4e7806113b217b45178355130608041eb8175025e05245878893117a0854327802d08da10d46778b25010a00f210ac20302ea04bc587889b105a106426f8753042a316a26fc419040605d4204812f00de2c3c2ef830c840329fc123857d01ca176c1778d0b005a04bc10043558a1e0c2c2f683570806091c1e2837309be157407885ff177a33543cd886b0f6a124402a8605112a0d522ffc50f061617b42018815102e207444885b1117a22cc2e48531016915761b983c5048e2e6440d8833107620e413e889111661eb41aa85c880c312dc20c820313420d5c2018a7f048e155424985870a9e04ac2a0898306e61274016875300c211ac4698135066a019c0bf80e51732206c41c8277114a1a1437182aa893b0dcc1ab82470d960d3425683ed107211b447287ad043212745de42938616100c1be863c823b1a3c34481138aba258a082ca7f0c6629fc151830b096e047431e869b0976100c123857d000a2684101806b124e27cc4e784d313b228bc20c850f06e617b431b8105072a044c0164105861617b420182470afa1b2c07280f1020a05d40978925161e06e44498891148216e445e82931156242c0e385fe8c7b100c53f82470afa0c2c36588310dd6187c71981690a0a140c45d83511122287452a8b7d05fa110c23d87d30716123c2f68d1709f21c7421886ad09a615cc727438b90d621c43b187410e8617c43d3411d94fe100c3438689097618cc20186890d0e0a8c53f82470afa0c2c25b86cb000a2684101806b13e6273c26989d908320dcc2f685730a1e18dc08e863d005a0e2c089c753022605d40978925161e06e444985b91ab1044e25b820315fa044c41a836b066918f62b9857d072a03940ba812f124a2c3c0dc81b7113622442dc806f105a22ac3088707061904762b98a7f048e15f43658a2b072600b4072875302ea04bc492811d161e06e40db82d1113622442dc806f105a22ac3088707061118de2b985ed136612dc1018833107622444598605161e32b4246812f0ab205d43718d230bb512ee24984bb0c67250400089428977155425b8a7d029e01ac77444b58926064652a8a1b085213f451484b5097503563b288770fde064406a45d38e6a280a239c30b08e6100a149c5c10d9e174a13dc27b1bb108be13b83b88353100c123897503520a4c46241a981da03fc1ba830b0e8e0fcc201824712ea22ec462884b045e20b40d4879f188a0b54045842d0ce516ce4e7811704062a0c0bf83d780ce2c921b8c84b143629fc1b98403048e15f41858dcb005a1d1c2148a2907ae063c1b88381084e2c2a29ec9cf13b226342bf8d7e8743103c09183a114ba0b820d8c1b107c1121609088d2833b07cc1b488a706c206540ce85b3036d10ee12582268847022429e42f980ea2b3c643878b090a35546444223923e324a0efc69b1c2105960b58133090a1e7c402850505f222e2025c37307961a3c120861f0502186c11181df02ca108c21d851b0b02012a111c61f1082211445e87ad1146088c5f1461b8502187c1b9868f04822e6440d88331072287446088070dfa)))) (q (q (q (ReplayFast.packedGroup 6 0x1cc6dc8911020207dc42880ba80ef31dc37785c303ea15e46dc85330bd60422015c4b713e60154209804303ba00aa039c30b08061a3c3658a2f129a013e3fb890880570c2c3a384030d961cd41ab868f085231dc371823d0926161c34282770056205445d88e10566193c10c804f176900ae50d8a55005501564f984b703c2001c4d98927008629fc040852900aa260c1f984030d1e0d5c11e89f3096e1b2c0398dcb08021d4c62d82d1060e20a441388bf013e238c65d8dd301fe03b410c85031bb101ce1ab840314fe0c2c0b480071366249c294805507e615f4347823d05461b2c1ba8077128218fc07a84e910360fb45458839109e242c03988c112e6326465d828880ef0d5c201830b02d2001c4d989270a5201544c184b70b1e0f5c3de89d900ee01f6072875f02fd01de18585ed06ea1d1c1f984030afa1a3c1ab823d0d96027c1ef8a8b109e2394414890b107a01dc03e807312e6022c5a7830719321e541e985bd0a2a200202ac3f308061a3c1ab823d0d960f141a6837300aa0fb4256883901fe03b441487ad076633546ec4081800e29fc1f9804306ae100c11e89f3124e26cc25b86cb139e040c04f8829060e0b4404080e300aa260c04380071366249c081805508061b2c11e83f306ae027c414830d00ee0c1c62283b3109e0c2c3a3837507be0b5416d82d7011620cc41d8839107a0614216888d0f5a0a243ca87411b3614442df8ca5100222741e585f30af5015620186cb047a0fcc1ab809f10520c3403b8307188a0ecc427868f06160f141a683731036076c2568833107209f413c8a1b0f5a23045de8cfd08e60b94411882510421edc3cf809909721e6402a813d031607b40e987cc81c70d5c201823d0d9629fc1f989cf0206027c414830705a2249c4d984b7037e06a4043cdcb08021d4c62d408180860d5c201823d0d96001c1f98103013e20a418382d10d1e27cc49389b3061612dc04381691b960204200875318b6260a04fca051239021e081857d06ea0f7c4198839109629544a888a5039a32643d1408182060fcc34783a3078a0dcc2e58e1914fa2764249849c808727cc25b80430102104c04f4081808627cc25b81e1000e29fc1f98403048e01e4269892713660c2c040808702c210f405ec2fb13b1021e4b189b3124e134c53f800707e6020434d830b06e6100c123852900f212dc4a0858f00d605342f789d901ca042c08d8227072a20d4147883315460d8c1658a5503fe20bc4a6817d1b9624940f2840107c102061858373080620c40b48e0118c6141428183511176287452a8dab074a1f4a021c9f3000e12dc4e78043070a0dbc0f080f70616134c39a8963124e26cc25b84030b8607d42bc8081010e372c3a3842907e214cc6dc85eb01c61fcc44288ab02f22b3c4f080bd1b262134484850a81c71cd40fa87470af2170c2148db90bd614cc1f8884b14aa02f464c862502f22e6c3fa88ad06950356249873503220212043c6fb08261d4c3ab8eb307a2339431880d9116902162bc81f50b8603dc3ef8885115605c429d8e61069502062e1830b096e104c2698963124e26cc20186cb0102372c3a987571d6608b467288751c662ff41a883591176230c2128a55111a2b3c3e9408188061a2430f830b0e6a1b2c3a3842906f60fc4043899509da36e42828503050a01ea021c9f3096e07844b1840314fe001c1f984d306e6091c4e78103072a20e44608e010d360c2c50789d90976037453f89cf010a010a01cc2bb0615001e25b800704e612dc0038af4804b30c426780e306921122003c4b7000e104401c81230735001e01c830b096e001c1738a7f0afa100c5f288310dd6187c34481691c02141428183511176224450e8a5505fa2df4221847b0fa60e2c24785ed1a2e13e438e86ad0aee2752003c40314fe091c2be80390a520c2c25b86cb1366249c4f98a5b0832001c06a82a306ae1a3c1be826d01f218fc0ed83ed11ca20a44858219055630445a78307061a140c37782d100de01ec3be8425004a260c0408177005206f40fe82051c16029414d83c082ef0484087846b0456234a040c57f1916148a012c40306160dcc21884ad004a020207cc5290b1e045c2d985530a8214dc4c140d594fe14a418584b70806258c269807906e603540b080dd18c628ac34d883306ce03ae4ec853d176503564b1894104060f6201cc0d51c9e0c2c25b803901aa0b9c0758c93022a100c07c841106fa1eac3c6892b136e276c0bb886f073633dc11841778a1e0c2c39985ed0af2100c36583c91a260bd42e9813b054e10bc2188893112e1f940728741114a05da08ac41d128503ae2a184b681ab100c18584b7007203e436589f3139e0184151837d06ae04544a080d510de2a6c54689670662196467b829916de124c3c08685084a372c3718747055631dc38a88e281ab15e41ab892713660c2c20186cb0e6a0f2406a89d90bda143c17a85d3027610bc218889b1126225c3f287410ce6207c452817701d6335a0bbc50f0af20d5c3658d4902ee1fda06ac3c90616100c1be86cb0926035440a88bb11c216d206ac30b08060df424983c90e6a0d5c36585b10322372c08e80d5118a22fc0ea88e50f45035618583c90b62100c11e86cb18ca32ec327863b0e3611d423780d4823b29546518d110fd9035652a830b08061e4c06a8105812e) (ReplayFast.packedGroup 6 0x1c01180dd0af226dc49586eb08061a2430f857d0e8e0dd40428909121a01dc44088a308de14ac34484a912c208dc220408586161d1c68b86f28107001c0118a7f061626dc4958403009f1054379403793e600dc027407781fa2444484883d141622f43228de8809f001c03b869b0616273c01989410af2134c49389b308060f1c07e8373082a2764249804f0b86035404284a9010608dc0458acf010e1b9c265408b83ea0f1c44788890f6222bc68a817113c204cc43f408786161cd452a847b080608dc1e383730af2170c25480fd000e313c56780ef173a1e9439084cb164e1dec43d8823085e0b7a041c5c303ea03f41e38579172e258441d87e1115a223468a86130c1a313a027c4d3006625044e7830b096e249c20189b3082a2764146869b000e105c0278dcb0ea6020c12c88d303320ce46a98ebd040a135a041c753082e0d9412a8d850f8e01c4557819b07c9013e26980331282273c493830b080626cc20a89d909260dcc07e83c7070a15e439a80790e8e10a40c88c370fbe20cc44288e10c3a17945678c870c8a08dc027839d010613f43128607173e21da041c7470e6a2444484884910a20e0c21382870f3a21dc16e8cec809f100c11b80fd0af22b3c1858747095214cc60a853b164e190c43b88050dce18944098c90806f0c2c4f986eb000e12dc019894109a6273c49389b306ca100c01b804f00ef088c53f404f8b8603dc0fa86890af20f1c1b985fd095208dc027403786161bac4a08579000e27cc20b807909a6249c4d9840300c229fc2db80fd06e610542fe89d9045a092411b8255006e372c3e38ebd00e2066c290890311fa17e423c820508ae029417483e0809f170c0278c4f0a76321c3d284f111a228743d8884911c202c2027c6890c3e2214447888b111228743d888a5115e27ec0b2403786161bac20186890c3e1cd43a3850b006e242448685c11102228c220403786161bac20186890c3e1cd43a3850b121224345058881114615d2019c4b7040e001c0178a7f006e013c18584b706ca00cc2be816100d61a6c4d082ff179212ec393827109a627cc13b89d911a60dcc20b85ed08b6109403b812f027e05d4083805f1142083c0fb888509e629546bc40778b2a0ed2027c30b096e00140038365005e29fc201806b009e165c53e89b3124e134c4f9850f0bda03041b98417074e080c3a3845b1b96178455784ab0845013e035830b096e00140038365005e29fc0278103010602e43518e13125626dc4c282ff153208b406080770929020e18584b7009e170c003802f14fe040c1b28033080626cc49384d30182276403b822d049208dc16282771b56232446788cb141622cc4858b9d01de27842f481628067001c0178a7f006600de4e780b913a100ce003802f14fe12dc0b08573040e00cc34d89a109762762019c5730ae2001c0178a7f009e040c2e184b70ae2013c01b8007005e29fc019807713b202e44ed4033800a001c1b28571005e29fc1858403045a384c2d682c513e609dc27d84171b560c7c33688d1143a1b0403788490ff623840198af70712183c0d7407780d60c2c25b804f000e1bac01b802f14fe15f403986c100ee1a8c26989f3082e02046e5875301060c74257817b014a2abc0a582e907c21db42d581a281070d94264812d17fa115c2d0408187be2414285407780d60c2c25b8005000e0d940178a7f08060bfc2f08bc9153229cc13b84fb08ce36ac0a588d102f620f406c83df1b9612241f040738806187c18586eb1c6621d445d88bf143a29544728b7d08860bf4196847b15ee123c28185050715013e25b8005000e0d9418581f30406231c035817f02fa17840f286a313e6176c1258255068a28f40ae8450806f001c0b084030d0e1a24089836505fe0692015c545187a049a003c04f006e001c5f2802a806f00dc185404f800e00ac2c68ad31925001e01586530056393c015830b096e013c201837d1342001c2e1878d022a1eac0fa80f700a9013e01584b7009e09ca02ac25713b5013e185802b000e12dc1738c931b161e344e88043928604644ed402b861612dc4f980430546015401581e1009e01cc4c18a9b151a0c8c4b38a090cb233dc363840680e7013c18584b713e6015401581e10806010c3478357124e26cc00386cb0e6a01cc6e5875301062dec4ec89410bda15dc09d83c903ea0bd43f2842f086219cc27980e7113602fa039c3a3009e0c2c25b89f30056078402180731282344c05e4073896e27cc02a8b7b0055013e1858043006f0df4201402b896e27cc0f0830b096e27cc02a841300860d5c201823d0546001c36588750056372c01b8983151a04a41778ed0806f01540158dcb13e61d4c2018043047a1b2c185835710ea273c00385c3096e104c34789b30e6a013c4a080371d660e6c4ec80e51da228bc28784dd04421fdc29a849107c62424445886b084a1fb42cc404f8b8607d407b857907921a3c36587f70fc2205c03a816b047e1bb453b40378ea6104c0ee8a891d66351439782210a420f8c1f38439034500ae2018043047a1b2c185835710ea273c00385c3096e27cc02a84130d1e0a8c015898315362a344b380370252039467785a9084a2764517804f189100ae18587470806010c11e86cb06ae21d44e780070b861a3c49389b30e6a10a403b8941005627642f68a2f129a)) (q (ReplayFast.packedGroup 6 0xdc4c183c906161cd42bc8161124e26cc120849f043e353c1b981f105522e644ec835306b611bc23a8003906620ec41c849314361f9c46081910f42322447d8002806f001c2ad8a7f006e040c04c852900662c1c4a089b313e60c2c25b8403008a25ac6e5874706ea0fbc1ef8a0f106620e434789d91122254446081510f2621ac5188aab02250116003855b14fe00dc08180990b8614a40198b07124e26cc1858403130615045cc8833107620e42d8844b111a22cc46088a50d1e190464484db008a1d143ba87bb00fe025c0f7833f019501fe185874508061a3c04c885311522e6c0fb870f0ee21852022c9f3000e156c53f80990a5200cc2a080371366100c0818983173220cc425883b111a0c2c25b80450d1e170c41c88c109b62c1c64480bf1b961d4c49388a113b2124c4a0807f114a22cc2d88a550afa105c0478793020a100c34782a301320c2c38188a91736029c0fb870f155e185437185e707b5023e52a8099061617ac28885a30fda0604566403792820c2c29484b70406001c2ad8a7f0afa02640198b0713e6249c4d98403006e15044b58dcb0e8e0dd4347808f117a322407880af0b7617043fc879310d6042c487890d1132228c089861f01da192a089c9410616026409584910c09042e201868f06161d1c4a080070ab629fc2be89271366026464c8c9b0e8222a45cd80a7164a187c37587a7021322c46ab40f1840628bc4ec80b592262b62057c0070ab629fc04c85290066249c20189b3011e22f45058941061612dc4f980370a821a3c4b58dcb06ea1d1c1e282030afa2c1c12d8c1504ba02bc487890d113222cc45180ed0256176405a40ed88061a3c185861f073e13c444040b594160c2c3a3857d0806026428785ed161e33e40208534815f001c2ad8a7f013214a401989271366023c18589f3128212dc01b854112d6372c3a383c5040615f464c8c9b015e2764095891b02c502be505830b0e8e15f420180990a1e17b467c8535154e010471f408f811e242418589f31282001c29484b70ab629fc04c8033006e15044b58dcb0e8e080c0578a2f0c061e9c09540af8132023c2e085bb13e62504003830b0a5212dc2ad8a7f006600dc2a0896b1b9615f44848c9b1932238c45688171192100c3478203160e105c49389b30a0e116c1a788a7169e0ee43ca82771b560acc09585ed1b99023e00385290ab629fc04c8033006e023c2a04037928214a425b8203013200cc003855b160e29fc4f98417124e26cc2018037130625ac6e583750d1e02bc2dd85c1016a280445e839d072603c429840b58afa026418588171212326464d80b508b610945f480a7030d02d60038403069e229c1178d9a815f026429480330806250418584b713e600dc4c1868f000e156c53f896b1b960dd43a3857d160e105c0478a01117a0e4c072852d1102187c1eb840901122c92047c941061614a425b82030132100c464808f145e276409589bd1b55023e4f98941000e0c2c25b896b1b96156c53f857d0132242464d8c99115a249c4d981c7154e141c2f68ec2806f001c2ad8a7f06e625041858529096e080c04c8033160e27cc20b892708061a3c01b85b9011e372c68080af140222f45cc80f1073a14c2057c30b1082242408484fc811f1d4c0ae85db01d900de04c8529006626cc49380070ab629fc201868f06e62c1c4f9830b096e00dc51789d9011e280445e839d17320e3c078852d0a5e374c32586c90e36188c231879f0f3617ac3fe88550fae0fdc27e818d1222050c4be408f9282080c00384170616100c42088c912121f642a7810909fa372c3a9815d0bb6234c076819d011e3af436a841a806f001c2ad8a7f06e6100c25480990a5200cc3478b07124e27cc18584b7006e0e3c419883b1072286c52a85b111661eb405781090c26070c5534037800e156c53f8373080612a404c852900661a3c2be8b07124e26cc18580b5141622f44b08c1504ba14b4237810b0e8a00da085c30b0806026400388691102188c231879f0bd621543fe83f709fa063448788b3154d02d6003855b14fe0dcc20184a9013214a4019868f0afa249c4d989f3061612dc4208817115a242405781c7021232b430980b5006e070c43481fa8213001c2ad8a7f1282026418585e70bda276453e854f09262ffc2b3812f0e561484514871912b2372c21288fd12b60bc475e403980720262080c4030d1e0c2c32488bf11ca22ec2be8a5511de0ddc1bc88770dce217207cc1f3061e229a076c029037202440478199033601c405888d281bf0ce446940bf86ea0fbc1858747000e10a406f8709065e02fa043c091010d039e3a987ae81c710d422b8e2a81ab330446e85b113da1e52066c36503bd030e003830b0806187c37589fb057d02fe10d8208817b1cac28e80c281772b9c18040b9881e008c4bb896d141102c63ac80c2813f248c0ae80290aa606e4047819908c9026633484b6811700a41d880879afa144a042c10f02422352041c0230ac101de0878484809f2fac2068566806f001c18587430e8e2732019c4b7040e00dc1858007004600cc53f84b700ee00044a189d1136e24ac201804f00022d044c24077800e00dc0118a7f061600cc0ab89d1128601dc0fa805f0de501de4a184b7000e07cc0118a7f0106261403b8dcb16b2389c56a88c703b2033203bc0fd0616) (ReplayFast.packedGroup 6 0x22e3c684b513b1021e1858099000e020c06e84030d122f944c189631a0a11344ec4085861602640078075000e00cc04180dd0052117c0f9878d0eda260c51e8d0516922762014c45f03e6372c3a9815711fa05744ac807708f2066c22b83150379003e03a80030132001c185840313a224ac4f980b914fe15f404389650d1e0904045800f0b1222ec45f88e515ee01cc2bb816c801f100c045861f000e003c00189d1017227cc53f8075010a021c4b282410d1e0c2c04c80dd12561b040148d3b0e8e0dd4047857713b6146c518883311760e4c32580e508da347a047c4030d861b2430f82410d1e15f400180990616023c0b68705102a20cc45d82b1199a37ac13d864a811f0c2c37584030c3e1a3c04c8a7b1d0e0422014c1f316b200a44338a56810b100c003800313a202e44f98a7f125602641858085010e259434782410116162445d88bf11ca2bdc305816c8117000c025c04b13a101fe5ac807e810f000c73140858b72100c003800f0006274405c89f314fe0c2c04c86c109aa1b0c2e387450bd6167c0148d3b06ea0e9c0018be513a100a65ac802880ff116c102833a805307cc0438097005203e404282ed0641003e03a81610132001c185840300fe003c0418a7f130a27cc4b28a8f0096022c69d8d0513b6160428d84a28117001c1b281f3010e21cc042808b03fa081422b80a505d2056428483e08117001c1b281f310e6023c22d81b714ae10e40cc83dd06be130a025cbe513e5003e03a807f000e100c4c289f3004629fc0258403000e27cc0118a7f04821a3c1858099130a0f240458747085234144ed85810a36003c41988bb183e173c203408b930a001c4f983c903e6372c043809f011607f410288a7155e0294174866d07c206cc2c68244813f001c0118a7f130a0f24151816101320c2c20180e50242043c0428b9908d602f4419869701a20d9c4ed408b800e021c0f980990616022c1d881b714ae35f40ca8631114e116c21282f517ba276a04bc1f303fa08144538aaf014a0ba40d88320811f001c2c6809e80eb01141568075006501fe00189d080eb001c08b845f0b1e06ac27182bc807b1a3c15a40338006194200dc80d0e7a014c1ad82b680070264294803308061a3c18580070036008c53f82410afa12dc3c6892b136e00f42bc80fd07960aa4237800306ea0e4c419883b107229543f3888d118201d2001c403013200f42bc852900661a3c003801b004629fc154847508de0f2c07e830b096e000c3c689b712560e8c1208dcb0f022b5413b812f00fe023c31087430d86322408088c50e4a2ae2047c3cb0d3e24041c9881b107622a43f38c2680ff000c04c85290066001c00d802314fe00f41e580fd0af20c2c25b878d12560e8c201868f048215f43a285bb190e258444787e1121216bc6c782cc807b12dc01e801a808b02b44a14003803601140ab800280eb326464d8075190e32243ca4003880602642bc852900661a3c003801b004629fc154847508de11741e580fd061609042be892b130a353c126837303e22e644ed835306b6000a022c4b700361e34003801b004629fc04c852900660c2c201892b130a0fec4a14037886a251a00dc01b006e026404781f501ee170c185825713b205840038529096e27cc01982a3008a29fc54d8a8d05c2094406d80d7147630841a3829f087e2bcc1d785a501c5011604c8403006e023c29480330d1e07d407b85c30616095c4ec801b074615e40b0892713660a8c12083cb12c223243f088ad101e0d2c6f28613025e07442f3816715e6124c28680af189e1e4c44787d7107a37ac0a2401b811e00dc20180990a5200cc4c183c906161cd40fa80f70b86095c4ec8579124e26cc022801b0e8e0dec6808869092606443ef807f04660e1a00dc0990a5200cc01b808f0b8607d407b830b0806095c4ec80a714fe1cd42bc8927136627cc6e58097003608cc0658b9d017d032e1e48885111e1ec423b40bf880608cc12183c901ee02640fa85c30af2001c18580ef159e14d426587a508c61e7c39286e7104621a416f8861070d029e1e4840301320c2c45d8a1d0fb2124c057401b817e029c777801a817f100c3478c89079203dc04c85c30af20c2c38d8b9d17c6221444786c90f620352057c579118a230c3d8888d116605ac29a8613025e20da053c4030d1e0f2407b80990af20c2c3c9801b110a223c2d887b100ea1f7200dc4030d1e32241e480f70132170c2bc830b000e19040778acf0a6a132c231876509721c9413c8857104a21a41fa82e300361f4204bc0990616321c08e8884811f00dc04c852900660a8c003830b096e27cc04780a71bea15e40b08a7f093e100c583805d1b960dd41c9883b0fce01d42be883314aa3214446868f0552025c237852b0b7216ec71581fd040a029419385650f15029e54d8a8d04a20cc204bc0990a5200cc201868f011e00dc2bc816113e60c2c25b80070afa090424f82a912c211bc3f0890900ea01746e58375190a32641c9883b107222344608c8719121e2a02ec4170ea6039c0ae8275086a0d0c0cc8195066a219c46988a70112081402e8070811f001c25b89f3082e011453f81ad06620e6a03fc30b0e6a02642bc8747085214cc1e4837b10d2100c3478815110a22ac45d82b91d1203ec39e87cb0f2617ac42c4045813214a401984030d1e))) (q (q (ReplayFast.packedGroup 6 0x29fc3528099124e003c20181f5079600a44ec84950aee17b401784350ea609d443389210422305c038876d03421304360800b004625d2014c30b0132100c008868b000e12dc05c8a7f048215f400785550a3615fc03986c10056372c27f874709a220ca00ecbe5000200744a089f3000e12dc05c8a7f0806003c1818dcb06ea0fbc008824100062a0c1eb8029122220f403e83948053001c0018a830052256418584b707ae2a1404c87bd13b20c0c6e587471a2e3124371842519de139402c87c5182e30d41758c0a80531d4428e85451956089a00ec9270002001c185809902c227cc00e89d90aee17b4017802b00522562017c0010022100c347830b0132001c25b80b914fe0f2c00780f503ea09042be84ff1b9620cc41d883907de0dd41c6884b14aa22cc46080530636326c2e28c89015100ae00384b7082e10d43a988fd10ce24841088cb8805305841858099001e001c25b80b914fe00441e5840304820074347841701ea07d4001859b0ea217340f3876d0d8200a427f8dcb107620e41f78375071a22cc46084ad00a2171464483ac8053001c25b84170ea217343b686c10a3a32ac26284bd0132100c05c8a7f002209044bc8275077e187447486790cea2f8c00580239492230a00ec007061612dc05c800f0132146c31a8407092615fc02781550055004625b80791b2e3852000c0030ca200044c2815713050006000802314fe12dc00882e7003a1e3400783c50806250c07a861a803b12dc3c684b7008a00a44b281cf13b500462018001004629fc185800f124e00441e2861b0dd603d400e40118022250418584b70002001c01c841700061bac0118a7f12c60d941b984030c3e145c0078a8300d600bc6e5874707de10a428584ed1222242413b8851117a2204162885f0e121434116822705a238cc25788870d8200d2017c0031506001c18584b7082e008c00085170ea608440178065155e248411380310a8a237a017c007096e105c3a9821106ca003c2aa802f117600cc60b85cd0ece0bc40588035013a075a019c51b000e12dc035800315060d9420182f311fa152c53986c1125100be201868906161bac04c84b7000e0d9450e8a5516fa36ac23d848f04ee219416288b9045a01ca008c001061600e4375802314fe145c01489d9005e00446e5402f801e29fc07a830b07de142c48280e880530c2c04c800f004f15dc2f6858b02761112008ca7f078e026400781f50806001c18584b70d121bac4b18365124e155400888331072287452a88a516fa11ec24788651172030c2f88431026e0cfc3e440118afe146c3a9800f14fe03d41e381610806001c25b84170d120dcc30f892d172e08b43e38c1711fa2ecc2a58c3d0d82049c2368bfd0c8e38743a54001804629fc008898300022612008c02314fe12dc01480110f1a0c2c25b82e7078a003c04c8403128603d45cc858d0d2e20cc1b389db09020832008c02314fe00a41e2830b0a2e003c0018099080600bc4a0801109fe372c41987470852286c52a87190f821df4097898d13b2179c0134011805e2504014802313e60a8c0198753000e12dc20b8003150600f4008813505da057c61a8ec1138d00f60018a83096e001c1138031057a158c0a38c17114e1f1a019c30b09620262017c30b004629fc4f98029001e0264201816101ea2e6441d82fb0fce162c4ec4029804629fc25b802f12c600a44a084b70006001c2f7843b019900be173815712860f1c185800f0132259434c8dc513b6162c1b387de80530c2c0118a7f0132258c00783c7005227642c587df0d360d9a014c09902c20c2c17d89f280470c2c25b80070046156c2b08983079200a468083131b9500a600380231306156c18584b70ac20f24207809913e600a44ec8d1305ea372c212856d0ea6397c3d98211124223a4178807080530c2c04c8007005e0bea00dc30b0806146c2c181511bba15a424685e716fa294c3d3400f896e003c4d9878d136d003e00381f301320c2c2018075001e00f4019845f017200a453f80dd06ea15f43c6892700f21a3c583801b00f638cc2ea88bb118a0d4c1ad8a1d14aa20f41cf8c9b125a37ac1b6407b8806187c347857d06ea0c2c04c86c10eda1cac0418c9b00f5020e4888909107a22f4041839280f7100c36186c906161bac3478747013232643d3847b1d0e01ec5cd870f00a639d4476401b800e003c01e878d006602e403c8b0708061a3c22f892714fe15f4014837506161d1c03a809901ba0e8c00180850d8225643ae859b0a3a32ac03b854d165611b46e984ad1176231445f8a55107a207c4728c9b193224b46f5801b18221e6c33986230a32312468b83cf0dc63a9c25284cd0f9d021601e8007001e1e34019845f03e61db4394872b0e9e1d4451e80910356311c03b854b09de0a64255849b0d01020e0728590807b003c03a80831d020f241858099001e020c00380330052117c03a81f308061cd46808d05010a29fc04386c10dba1b54045868f106622ec5cc803d1ba60394395846d0bb9021e18580991a0a34043c6876d13b21d4420340858066001c1d04083801e3a0403a800f0066001c0148087010a1b0418580990106037453f808f061610a41ba809908062d5c4ca89110a0a20f4424892d0505023e003800f006600a418580750132020c06e8d0508be05840018be501d5) (ReplayFast.packedGroup 6 0xe641cd810d017100065c589a314fe000403c801f047227cc07d89cf004a019c6e5802d06ea00c4507804e806300044f9802500ce372c223874714fe0dd400f802d00f208e407d82a3139e03a406a8073009e033c419839501ca011a012c01f000201e41ab8a7f047203ec15189cf074603a44a0849f0c7e15e401283f30262170c0fa8a1101aa20ec41c80a300a601443f3844b111a20ac360880f15d2313c450830703922da416980d2804b27cc20c8447003e0004018802d004900c600b8090804b035407d89cf128215e453f800100f20a8c31f849f003e08e40748397106620ec4468c870062028c684802513b100c644889f3002e29fc2be80fb139e26cc2dc85c10eda00944ec85ed014a35da00fc9f30e6e268c4f98127000203ec20b811300620c0c01d8b2501fe02741b4801f097e0234404403b80760002018c9f300f603ec4e789410af229fc0008079054618fc24f89f3022616e4093805d0d7a03a406a80d7006208b4236848b0725013e00089d9011204aa01ac0350286013a048c43501d21cbc06a80fb18b60a7461880d112aa0412044c1511555019e00b80fb01d23afc21a84010539011e101841901f603fc592809d0136011c29380e109b100ee06a8419024e25ac07380d7164a045401d808900ce041c204407b81d603ec0f08113003e03fa039c26b01fe035c292810a80e300d40a18028807f10d41ff803e800300045c5406f833622d4597405987e638ea02bc41100c9007e2d381a6800327cc0b889a313e6000403e8963130604744a083c901f6273c06a817713b217b468982f5193e372c2128e5f0336066404580bc8003031c4c18a7f06e603ec4e780e901aa00046e5802d08521d1c02b89d90926009461b801f0b6d015e3a384290e6a143c4a689111212243c428888111321c241c0860505b6124443680728003031c53f89f31346260c07d89cf00ae16dc1e28963000227642b985ed0122017c450820f03de07dc44284f314aa10bc6bc405793e603ac06a80c7130629fc1b980fb1346273c4d98927012a258c11c835702ee2764091850f0ae617b43c889410406015c2dc8ebd0d4e0164073846d064a35ec44285030a0a22442d8837e80af100400b807b0eda01c4360819b00ae06e403780e5172e0f9c41c82d110560c2204ac0c7130629fc1b989a313e603ec4e7800113b215cc2f6812312821e44048c06b0002276407480ef080203ac06a80fb139e080c57e80950b721d9c06d80910bb611b40ba812f02dd0256200807b00e2003404a81091b09048e4ec85ed01f6273c2b9850f01aa260c53f83730e6a15ac1e18367110604ec2e08b510fbe22ac2178431174213cc010400181d20a3400080fe818f29fc4f989830246258c1e289a313e6044c2dc812312c6049c4c180fb139e035406380e713b211b428785730bda0c946bd88850a0a22442d885c8813308d404c417d88ce1fc2065c033019505e6008802882ef00940bb40a58ab21244373898a812b025405281970375007e00f8176818f031c0bb402581d20354012417781d2035424987f101ad05c622389a28193117c21080c881f72f9407d4169930a34144ed40fb81f627ca0b2c01708be10643b640fb81f6022c28e80fe80af0ffc0cd81ba801b0ffc006400180ae000200fc2a50001000e001801e8043000c010415f87aa00020acc1b50001055e1128000801300240004155876e00020a9c3ab0001053622c8000828f0a5c000414384ce00020a0c713000104fe6c18000827b067c00041358b3a0002096c8ff000104a62af8000824f1b6400041238d2a000208ec7850001031e063800082372604000411983d2000208ac2530001044e109800081930324000410b8fd60002084cebb000104162438000816f02dc00041018582000207fc341000103ee2fb8000802f005c00040f98a7e0002051c0a3000103c60e5800081df29b400040ed8b260002075c141000103a6315800081cf2b1c00040db9642000206bcc7b00010356349800081a32cec00040cd9a5a0002065cc810001030e157800080db01b400040bf948e000205ec35d000102e676e800081631f6c00040af92760002056c6af000102a638b8000814f24e4000409f95d6000204cc6e10001025e58e8000812339b4000408f9be20002045cdf90001021e0a98000810b2c04000408391f2000203ecd47000101ee498800080eb000c6714073800618a2032cb6b000101663688000809f197c0004045849e000201ec261000100e61348000806b120c00040338db60002018c65b000100be32e80008057198400040298cc60002011c62f0001007631680008037097c000401188fa0002007c47f0001002e3508000800f1a7400040038c72000625b800113661e344db80018006194425b800b0f1a000402284b68003000400584b705ce007400882a3000e02e453f80991256003c4ed8577005e0ff45ac8556801f0f2c18582a3001e100c00d8dcb09fe1d1c5188832803712dc007800707fa2d643c087a91842304c66c875b03460f82005c01d000227cc00d800b1281006e1858007096e1bac04c89270806004434580b914fe0904007896b1b961d1c1f78375003627642f68d17074e2444484890d107a22f4451839512ea32241cf80ff0d921f0a005c01d000200441518007061612dc4f984170172)) (q (ReplayFast.packedGroup 6 0xab453f8079139e127c15183cb003600dc1a580210ec222da01bc0010b8607d42bc83cb054626cc493816d0a061f7c44288ab00ea203c744886319f61f540a240218002170c2bc834b083e22b40978b93006e30fa00dc0010af229fc03c83cb1366249c003801708321bac346801b04720d5c00e876d0b7225844648817115a238c1cf8c1d10f21c3c13f816d02ce2214059401d800201e43468a7f0796022c094803f11da00b43c18dca803700040038017024e044c2e884531d7a006c0af801d0042130a017c16d06ae1c3a010c147089e049200ec0171d3d003600080030b6e249c4d9894114fe260c4e7849f06e615e400685c3004200744b18d01004a1f7c3f98833110a22ac4f68aff173a21a4055402580021a340fa8a1d02da16c41cf86190fc60e1a010c0010b8607d42bc83730dd60fcc02c8b9308e22f0c0e2883b115a242438e8511026e112c4f0850b007a058a00ec0010016001c093841700420d940a08071004a0402006c00114fe260c1b9849f0b6e00344b1868d1a020a046e58015047230ca00ac0070832005c093811302ba3af400e815f01bd003600080070832273c4c18a7f12820054017808b001a00b46e584f7120a082a017c00b054629fc24f89cf002e1db42dc8ebd003a025c017846d045a14ec51c85e4802b002c00380a7022600842e8801a800700040038003002a0e8c0138927136627644a08a7f00f217b42bb8df5008e07d407a8049149a185c2dc816d022620cc098404980021a342bb85ed0dd622ac45b8a5515a225143d88b171a2e09fc09c8cc10e8e10ca023c00100f203240b283570d82022c530803f1dbd009e00b851b013e17342eb801b0e5d005600080030a52001c00a89d9128229fc4c1896305021a341d48ad101921f7c2c540158002000c0078529000e027c0a680150d0e305c4a08a7f1306258c05688db0752372c20b85490259005604f85d70b9a15fc078801500d9000e003813f008e000415189d9128229fc26980270005011e09f800b001e027c2bf85cd0bae00540344007800e2c4a012c31f004a024a022c2270d7d010e00082810d1a28742a3866f171208a2003c9f305ce001a011cd1714f22932003c0231286001c4e880f70b8607d44f9808500aa1282003c9f3000e365201ec19315d1008e4f982e7004500ee67d8040804727cc139800113e6001c0118411010a013401d84a1007a015c43784e7125626dc4a18e4f13b60f24182403d80020194202402393e6128400089f314fe15f4003892b136e250c06e8085009a276c01d85770bda274407e83050a1e261401181eb040a00f2011c00113e6008c4a18a7f01ba02144ed8007009a00ec4e889b712560c144c280470a1e03f42bb804312ca01141ff8556808b29fc69d802d162238aa021c00113e602144ed89b7128624ac003804d0076274418289850bda15dc5c780430089011e00080dd14fe109421a8b171a7600b42fd40458002116c1f583ff1a760ef465f812f128a20ca021c36306d637cc46a80c3010e1384205403b800e003c2c680bf015e01a405b8063097a12fc22a80ba804700044f98a7f0afa00ec49589b7128627442bc80dd01fa008c0f58205010a276c2f683050a1e261401ecd49025e2a92011c00113e600ec4e889430af229fc02180230292021401e89db084a038c2878b170b723bbc7454043800227cc4a180dd007627444db892b130a0c1404289da807b00040f9845b06c2087401e8049036e178c6c4403d862e0c64058403b800e003c2c6803b017e0084034403b8002003c0038495177e053422a85cf0242043c00d811908cd00d64b1806b0016276453e85a10212053a019c00b0721008e0f9800b06ca05041638d8505222fa42fa88c6801b00340118045007a1302011c00103360034262800b07fe008c05084c11546018c16482a1122a10da011c19b0eb6131400583ff00460a2c19a836b12d224541f34031882213143ad806e804b13ec4b440218282002c019817880371ca400e84c6800702dc03b8789001e03e42a8851f0211000600084b300021e3400084b300021a5c39f84a1018a000c4d080850086012a009c1f500bd000e001801309660002009c0010d2e1cfc074841107320e6c04780130072047c0104003800212cc001869704e612845a08a7f01d22684042801b004a09ac02589430292276c06e80311a761d1c59f80cf106500c60018b4107fe2b5403f811102b5009600084b30006006c116808513421a5c13984a114fe03a4065804b004a34ec1ba87471286276c07e80dd019e20cc1c9402583e6000434b873f01d210d401f8867002a0cca00dc0010d2e0092001c001000612cc000869701d2104404783990026006c01c817c8043119c1994013821a0e6a001c0010966004c0018272802726840004003800212cc2508a7f01f6004c001817712860c4476983ba8007012c000805b010a250c000869709661cfc2b882a314fe15f407480fd130a276c27a888308d20f0c11d8003152a10bc2e08393042e20440104025819a054c24b873e80270004259869701d2032c01a81f3002634ec012817712860c440b4402580021a5c074815706ca050439f84a7059d004e074802506720cac009402580021a5c07480250eb21d6c08c801508ca055c647402582ba32c2000c00113e605544d1401f8822) (q (ReplayFast.packedGroup 5 0x22cc3b683950c4e2c3c2dc803a801f000420c85ed00f21a342be89b3124e005c21a8275007e316c22d81990116333c3b6812f0b723af44a28b0f0d4e126444288ab112e29044698c15195a228c4858019073e0fe2006c0010016273c3758009074629fc2be89b300060584003811312d600742dc8dcb13b20dd43a38a2f0bda143c68b8909121e282c4408899116614d43138b0f0bb20102005c0010dd6002403c868d14fe26cc4938003000e003c2c78027001a006c4ec8dcb0bda0dd43a38d171222243c4868851105a2294005835707661c2c38786c50a0a060c216842b0f2a16f40c485150ffd002e007858f02e6022c09a811b01520112004c007088e00044c18a7f1366249c37580110012258c34682810a820d5c60e88151032287433788e502ce1c3a004c001002229fc37589830012273c1b9857d1366249c0018161000e002c035801513b228bc2f6850f018210641018afd04c60d3c55181c1003e00b46e5820b0e8e10a44888909121e24344da88811092214445988a50cce19ac70d8709195a1c2c16a818f0b762a9a00fc001000601ac00580070832080c57e826306d6005c19a40158002000c035800b05461bac4c18009139e001c00b85550b0e053c01a822d0212080c61a81ff0296040c1b1803302f602042f084fb01b20fa2008c00114fe260c00489cf06e626cc4938003000e005c093813d082e044c4b185411a02372c00a80c10206276453e8043106622145cb822d0042069c00884eb005604043968369114e007c0f18d52804300042dc83730b4e16ac2d2801f08da14e438e83e5084a252a00fc001005200ac2b7861d067900260008003000e14a400780ed0b1e04d44b181730012022c01583a902860454022401d816a0544581401b8002001400b84010f51004e45280010dd600ba006c11708be154a001c669000e000c4a08447000200344e780070826005c375801300fa2a3454d801f011e00e405c81f50b86036413a8dcb0e8e006c01189d8803700046c68eb08027000400386eb001a273c2bc89b3124e260c00981f50b8603dc041801b12c61a341e4802506ae1f7c40a88ab11c203cc0b58cd51bca171438581330d8a21da00dc07d000d004e000841300c2236c6e580990062022c4738ebd1cee113c0ac82f7023e0a9a006c00708262a340478a088007001c2238003003600344ec894114fe004c4e7400d8002006c0018007002e10640068927136627644a08a7f00f2273c51785ed01ba127c28786eb0042007411c876d0b723a2c4b08885115a05b430840218002001c375850f00ba044c6e585b90e8e2a5c745401b8006001c2aa800d0746) (ReplayFast.packedGroup 2 0x96e001c3c6800703c2000c003811d000e111c000800900f21a3453f89b3124e000c003800b139e003400e89d9145e001445088850026222a002c0010a1e17b403c835714fe08e43758005074615f44d98161002e1064101800f1b9600b41ba87471a2e29844888909121e1b0441e88811132)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478474 : (runProg 6 (evenMask 217) (s2478474,get4 s2478474 0) p2478474).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h56 h58 h60 h62 h89 h92 h100 h122 h123 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478474 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3467,(R u1 Z15 1),(R u1 Z15 1)⟩,Z795,Z1530,Z2435⟩,⟨⟨(R Z269 u5 5),Z3675,(R Z269 u5 5),(R Z269 u5 5)⟩,Z926,(R u100 Z1753 100),(R Z2644 u123 123)⟩,⟨⟨Z458,Z3868,Z458,Z458⟩,Z1078,Z2011,(R u56 Z2866 56)⟩,⟨⟨Z599,Z4042,Z599,Z599⟩,(R u57 Z1253 57),Z2252,(R Z3236 u64 64)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3519,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u65 Z843 65),Z1546,(R u57 Z2493 57)⟩,⟨⟨(R u71 Z330 71),Z3735,(R u71 Z330 71),(R u71 Z330 71)⟩,Z969,(R u100 Z1853 100),(R u100 Z2689 100)⟩,⟨⟨Z484,Z3926,Z484,Z484⟩,Z1126,(R u121 Z2102 121),(R u57 Z2926 57)⟩,⟨⟨Z644,(R Z4074 u32 32),Z644,Z644⟩,(R (R Z1340 u92 92) u122 122),(R u37 Z2291 37),Z3324⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3574,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z879,Z1586,Z2551⟩,⟨⟨(R u71 Z365 71),Z3780,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1002,(R u101 Z1898 101),Z2753⟩,⟨⟨Z514,(R Z3957 u60 60),Z514,Z514⟩,(R u71 Z1167 71),Z2148,Z3105⟩,⟨⟨Z705,(R Z4126 u60 60),Z705,Z705⟩,(R (R Z1392 u92 92) u123 123),Z2340,Z3382⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3620,(R u100 Z182 100),(R u100 Z182 100)⟩,Z906,(R u37 (R u1 Z1677 1) 37),(R Z2592 u122 122)⟩,⟨⟨(R u65 Z431 65),Z3826,(R u65 Z431 65),(R u65 Z431 65)⟩,(R Z1046 u5 5),(R u101 Z1934 101),(R Z2803 u120 120)⟩,⟨⟨Z546,Z3994,Z546,Z546⟩,Z1210,Z2198,(R u128 Z3188 128)⟩,⟨⟨(R u71 Z745 71),(R Z4151 u62 62),(R u71 Z745 71),(R u71 Z745 71)⟩,(R Z1494 u89 89),Z2377,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3486,(R u65 Z22 65),(R u65 Z22 65)⟩,Z802,Z1534,Z2444⟩,⟨⟨Z287,Z3710,Z287,Z287⟩,Z943,Z1758,(R u56 Z2648 56)⟩,⟨⟨Z469,Z3882,Z469,Z469⟩,Z1099,(R u100 Z2055 100),(R (R u56 Z2880 56) u64 64)⟩,⟨⟨Z609,(R Z4050 u32 32),Z609,Z609⟩,Z1299,Z2259,(R u128 Z3297 128)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3530,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u65 Z856 65),Z1566,Z2511⟩,⟨⟨(R u7 Z335 7),Z3756,(R u7 Z335 7),(R u7 Z335 7)⟩,Z975,(R u100 Z1860 100),(R u37 Z2703 37)⟩,⟨⟨Z488,(R Z3934 u60 60),Z488,Z488⟩,(R u7 Z1135 7),Z2117,(R u121 Z2939 121)⟩,⟨⟨Z657,Z4085,Z657,Z657⟩,Z1359,(R u101 Z2310 101),Z3332⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3579,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z884,Z1594,(R Z2563 u58 58)⟩,⟨⟨(R u71 Z369 71),Z3786,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1019,Z1905,(R u56 Z2765 56)⟩,⟨⟨Z522,(R Z3965 u32 32),Z522,Z522⟩,(R u71 Z1174 71),Z2161,(R u57 Z3123 57)⟩,⟨⟨(R u7 Z716 7),Z4132,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1402,Z2356,Z3388⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3641,(R u100 Z186 100),(R u100 Z186 100)⟩,Z910,(R u101 (R u65 Z1703 65) 101),Z2606⟩,⟨⟨Z443,Z3830,Z443,Z443⟩,Z1051,(R u101 Z1939 101),(R u56 Z2810 56)⟩,⟨⟨Z552,(R Z4002 u32 32),Z552,Z552⟩,Z1222,(R Z2219 u123 123),(R u128 Z3199 128)⟩,⟨⟨(R u71 Z751 71),(R Z4156 u62 62),(R u71 Z751 71),(R u71 Z751 71)⟩,(R Z1499 u89 89),Z2383,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3505,(R u65 Z31 65),(R u65 Z31 65)⟩,Z809,Z1538,(R Z2456 u64 64)⟩,⟨⟨Z293,Z3716,Z293,Z293⟩,Z948,(R Z1788 u36 36),Z2675⟩,⟨⟨Z476,Z3886,Z476,Z476⟩,Z1107,(R u57 Z2070 57),(R (R u56 Z2885 56) u64 64)⟩,⟨⟨(R Z623 u5 5),(R Z4065 u32 32),(R Z623 u5 5),(R Z623 u5 5)⟩,(R Z1311 u58 58),Z2265,(R u128 Z3309 128)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3547,(R u65 Z65 65),(R u65 Z65 65)⟩,Z866,Z1572,(R u121 Z2525 121)⟩,⟨⟨(R u7 Z341 7),Z3761,(R u7 Z341 7),(R u7 Z341 7)⟩,Z992,(R u100 Z1867 100),Z2722⟩,⟨⟨Z494,Z3938,Z494,Z494⟩,(R u7 Z1143 7),Z2135,(R u57 Z3010 57)⟩,⟨⟨Z680,Z4094,Z680,Z680⟩,Z1365,(R u101 Z2317 101),Z3339⟩⟩,⟨⟨⟨Z155,Z3596,Z155,Z155⟩,Z895,Z1605,Z2568⟩,⟨⟨(R u1 Z389 1),Z3792,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1023,(R u37 Z1911 37),Z2784⟩,⟨⟨Z529,Z3975,Z529,Z529⟩,(R u56 Z1186 56),(R Z2168 u122 122),(R u121 Z3137 121)⟩,⟨⟨(R u7 Z723 7),(R Z4138 u62 62),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1450,Z2365,Z3401⟩⟩,⟨⟨⟨Z259,Z3651,Z259,Z259⟩,Z914,Z1730,Z2618⟩,⟨⟨Z450,Z3835,Z450,Z450⟩,Z1058,(R u37 (R u7 Z1962 7) 37),Z2817⟩,⟨⟨Z572,(R Z4019 u32 32),Z572,Z572⟩,(R Z1233 u120 120),Z2223,Z3225⟩,⟨⟨Z765,Z4161,Z765,Z765⟩,Z1508,Z2392,Z3449⟩⟩⟩,⟨⟨⟨⟨Z35,Z3510,Z35,Z35⟩,(R u1 Z817 1),Z1542,(R Z2461 u64 64)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3722,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z958,(R u100 Z1848 100),Z2682⟩,⟨⟨Z480,(R Z3909 u32 32),Z480,Z480⟩,Z1118,Z2086,(R u57 Z2922 57)⟩,⟨⟨Z631,(R Z4070 u32 32),Z631,Z631⟩,(R (R (R Z1336 u89 89) u92 92) u122 122),Z2272,Z3318⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3568,(R u65 Z70 65),(R u65 Z70 65)⟩,Z875,Z1582,Z2541⟩,⟨⟨Z360,Z3773,Z360,Z360⟩,Z996,(R u37 (R Z1888 u5 5) 37),(R u101 Z2740 101)⟩,⟨⟨Z500,Z3951,Z500,Z500⟩,(R u7 Z1149 7),(R Z2142 u58 58),(R u57 Z3014 57)⟩,⟨⟨Z701,(R Z4100 u62 62),Z701,Z701⟩,(R (R Z1388 u89 89) u92 92),Z2329,Z3359⟩⟩,⟨⟨⟨Z178,Z3603,Z178,Z178⟩,Z902,(R u128 Z1648 128),Z2583⟩,⟨⟨(R u65 Z418 65),Z3806,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1030,(R u37 Z1915 37),Z2797⟩,⟨⟨Z540,Z3981,Z540,Z540⟩,(R u56 Z1198 56),Z2191,(R u121 Z3149 121)⟩,⟨⟨(R u71 Z736 71),(R Z4144 u60 60),(R u71 Z736 71),(R u71 Z736 71)⟩,Z1472,Z2373,Z3425⟩⟩,⟨⟨⟨Z265,Z3666,Z265,Z265⟩,Z919,(R Z1735 u36 36),Z2636⟩,⟨⟨Z454,Z3841,Z454,Z454⟩,(R Z1070 u69 69),(R u101 (R u71 Z1988 71) 101),(R Z2857 u120 120)⟩,⟨⟨(R Z595 u92 92),(R Z4032 u62 62),(R Z595 u92 92),(R Z595 u92 92)⟩,(R u57 Z1245 57),Z2236,(R Z3232 u64 64)⟩,⟨Z776,(R (R Z1526 u32 32) u62 62),Z2421,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3469,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z796,Z1531,Z2436⟩,⟨⟨(R Z270 u5 5),Z3701,(R Z270 u5 5),(R Z270 u5 5)⟩,Z932,(R u100 Z1754 100),(R Z2645 u123 123)⟩,⟨⟨Z459,Z3875,Z459,Z459⟩,Z1081,(R u56 Z2025 56),(R u56 Z2869 56)⟩,⟨⟨Z602,(R Z4047 u60 60),Z602,Z602⟩,(R u57 Z1254 57),Z2253,(R u128 Z3246 128)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3521,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u65 Z847 65),Z1550,(R u57 Z2497 57)⟩,⟨⟨(R u71 Z331 71),Z3739,(R u71 Z331 71),(R u71 Z331 71)⟩,Z970,(R u100 Z1854 100),(R u100 Z2693 100)⟩,⟨⟨Z485,Z3928,Z485,Z485⟩,Z1127,(R u121 Z2106 121),(R u57 Z2927 57)⟩,⟨⟨(R Z647 u69 69),(R (R Z4076 u32 32) u60 60),(R Z647 u69 69),(R Z647 u69 69)⟩,Z1341,Z2299,Z3325⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3575,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z880,Z1590,Z2557⟩,⟨⟨(R u71 Z366 71),Z3782,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1003,(R u101 Z1899 101),(R u56 Z2754 56)⟩,⟨⟨Z515,(R Z3958 u62 62),Z515,Z515⟩,(R u71 Z1169 71),Z2150,(R u57 Z3116 57)⟩,⟨⟨(R u7 Z710 7),(R Z4127 u60 60),(R u7 Z710 7),(R u7 Z710 7)⟩,(R (R Z1393 u89 89) u123 123),Z2342,Z3384⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3632,(R u100 Z183 100),(R u100 Z183 100)⟩,Z907,(R u37 (R u1 Z1678 1) 37),(R Z2593 u122 122)⟩,⟨⟨(R Z436 u89 89),Z3827,(R Z436 u89 89),(R Z436 u89 89)⟩,(R Z1047 u5 5),(R u101 Z1936 101),Z2806⟩,⟨⟨Z547,(R Z3996 u60 60),Z547,Z547⟩,Z1213,Z2205,Z3192⟩,⟨⟨(R u71 Z746 71),Z4152,(R u71 Z746 71),(R u71 Z746 71)⟩,(R Z1495 u89 89),Z2378,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3498,(R u65 Z23 65),(R u65 Z23 65)⟩,Z803,Z1535,Z2446⟩,⟨⟨Z288,Z3712,Z288,Z288⟩,Z944,Z1763,Z2651⟩,⟨⟨Z470,Z3883,Z470,Z470⟩,Z1101,(R Z2061 u120 120),(R (R u56 Z2881 56) u64 64)⟩,⟨⟨Z612,Z4056,Z612,Z612⟩,Z1300,(R u100 Z2260 100),(R u128 Z3302 128)⟩⟩,⟨⟨⟨Z61,Z3531,Z61,Z61⟩,(R Z859 u89 89),Z1568,(R u121 Z2516 121)⟩,⟨⟨(R u7 Z338 7),Z3758,(R u7 Z338 7),(R u7 Z338 7)⟩,Z979,(R u100 Z1861 100),(R u37 Z2710 37)⟩,⟨⟨Z490,(R Z3935 u62 62),Z490,Z490⟩,(R u7 Z1137 7),Z2122,(R u121 Z2940 121)⟩,⟨⟨Z674,Z4089,Z674,Z674⟩,Z1362,(R u101 Z2311 101),Z3333⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3589,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z891,Z1595,(R Z2565 u58 58)⟩,⟨⟨(R u71 Z370 71),Z3787,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1020 u92 92),(R u37 Z1907 37),(R u56 Z2766 56)⟩,⟨⟨Z523,Z3967,Z523,Z523⟩,(R u71 Z1175 71),(R Z2164 u122 122),(R u57 Z3124 57)⟩,⟨⟨(R u7 Z719 7),Z4133,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1408,Z2358,Z3390⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3644,(R u100 Z187 100),(R u100 Z187 100)⟩,Z911,(R u101 (R u65 Z1704 65) 101),Z2610⟩,⟨⟨Z444,Z3831,Z444,Z444⟩,Z1053,(R u101 Z1940 101),(R u56 Z2811 56)⟩,⟨⟨Z569,(R Z4014 u60 60),Z569,Z569⟩,Z1225,(R Z2220 u123 123),(R u128 Z3200 128)⟩,⟨⟨Z758,Z4157,Z758,Z758⟩,Z1500,Z2385,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3506,(R u65 Z32 65),(R u65 Z32 65)⟩,Z810,Z1539,(R Z2458 u64 64)⟩,⟨⟨(R Z295 u69 69),Z3718,(R Z295 u69 69),(R Z295 u69 69)⟩,Z950,(R u100 Z1799 100),(R u100 Z2676 100)⟩,⟨⟨Z477,Z3898,Z477,Z477⟩,Z1108,(R u57 Z2074 57),(R u57 Z2919 57)⟩,⟨⟨(R Z625 u5 5),(R Z4066 u32 32),(R Z625 u5 5),(R Z625 u5 5)⟩,(R Z1312 u58 58),(R u100 Z2266 100),(R u128 (R Z3311 u120 120) 128)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3563,(R u65 Z66 65),(R u65 Z66 65)⟩,Z868,(R Z1574 u32 32),(R u121 Z2529 121)⟩,⟨⟨(R u7 Z342 7),Z3762,(R u7 Z342 7),(R u7 Z342 7)⟩,Z993,(R u100 Z1868 100),(R u101 Z2729 101)⟩,⟨⟨Z496,Z3940,Z496,Z496⟩,(R u7 Z1145 7),(R Z2138 u58 58),(R u57 Z3011 57)⟩,⟨⟨Z682,(R Z4097 u60 60),Z682,Z682⟩,Z1366,(R u101 Z2320 101),Z3351⟩⟩,⟨⟨⟨Z158,Z3598,Z158,Z158⟩,Z897,(R u128 Z1636 128),Z2573⟩,⟨⟨(R u1 Z398 1),Z3801,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1024,(R u37 Z1912 37),Z2786⟩,⟨⟨Z531,(R Z3977 u60 60),Z531,Z531⟩,(R u56 Z1189 56),(R Z2169 u122 122),(R u121 Z3138 121)⟩,⟨⟨(R u7 Z725 7),Z4139,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1461,Z2367,Z3408⟩⟩,⟨⟨⟨Z261,Z3661,Z261,Z261⟩,Z915,Z1731,Z2619⟩,⟨⟨Z451,Z3837,Z451,Z451⟩,Z1060,(R u37 (R u7 Z1971 7) 37),Z2845⟩,⟨⟨Z579,Z4021,Z579,Z579⟩,(R u57 Z1239 57),Z2224,Z3226⟩,⟨⟨Z769,(R (R Z4165 u60 60) u62 62),Z769,Z769⟩,Z1517,Z2394,Z3451⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3512,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u1 Z823 1),Z1543,Z2483⟩,⟨⟨(R u71 Z320 71),Z3724,(R u71 Z320 71),(R u71 Z320 71)⟩,Z961,(R u100 Z1849 100),(R u100 Z2683 100)⟩,⟨⟨Z481,(R Z3910 u32 32),Z481,Z481⟩,Z1121,(R u121 Z2093 121),(R u57 Z2923 57)⟩,⟨⟨Z635,(R Z4071 u32 32),Z635,Z635⟩,(R (R (R Z1337 u89 89) u92 92) u122 122),Z2276,Z3319⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3569,(R u65 Z71 65),(R u65 Z71 65)⟩,Z876,Z1583,Z2544⟩,⟨⟨(R u71 Z361 71),Z3775,(R u71 Z361 71),(R u71 Z361 71)⟩,Z997,(R u101 Z1890 101),(R u101 Z2742 101)⟩,⟨⟨Z503,Z3952,Z503,Z503⟩,(R u71 Z1158 71),(R Z2143 u58 58),(R u57 Z3015 57)⟩,⟨⟨Z702,Z4101,Z702,Z702⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2330,Z3372⟩⟩,⟨⟨⟨Z179,Z3604,Z179,Z179⟩,Z903,(R Z1653 u92 92),(R Z2588 u122 122)⟩,⟨⟨(R u65 Z422 65),Z3808,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1032,Z1931,Z2798⟩,⟨⟨Z541,Z3982,Z541,Z541⟩,(R u56 Z1201 56),Z2193,(R u121 Z3150 121)⟩,⟨⟨(R u71 Z739 71),(R Z4145 u62 62),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1473,Z2374,Z3427⟩⟩,⟨⟨⟨Z266,Z3668,Z266,Z266⟩,Z921,(R u100 Z1749 100),Z2639⟩,⟨⟨Z455,Z3854,Z455,Z455⟩,(R Z1072 u69 69),(R u101 (R u71 Z1997 71) 101),(R u56 Z2862 56)⟩,⟨⟨(R Z596 u92 92),Z4033,(R Z596 u92 92),(R Z596 u92 92)⟩,(R u57 Z1248 57),(R (R Z2248 u36 36) u60 60),(R Z3233 u64 64)⟩,⟨(R Z779 u32 32),Z1527,Z2432,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3477,(R u65 Z19 65),(R u65 Z19 65)⟩,Z798,Z1532,Z2437⟩,⟨⟨Z284,Z3707,Z284,Z284⟩,Z935,Z1755,(R Z2646 u123 123)⟩,⟨⟨Z460,Z3880,Z460,Z460⟩,Z1087,(R u56 Z2031 56),(R u56 Z2875 56)⟩,⟨⟨Z605,(R Z4048 u62 62),Z605,Z605⟩,Z1288,(R u100 Z2257 100),(R u128 Z3291 128)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3524,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u65 Z849 65),Z1553,(R u57 Z2499 57)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3741,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z973,(R u100 Z1858 100),(R Z2695 u120 120)⟩,⟨⟨Z486,Z3930,Z486,Z486⟩,Z1128,(R u121 Z2109 121),(R u57 Z2928 57)⟩,⟨⟨(R Z651 u69 69),(R (R Z4077 u32 32) u62 62),(R Z651 u69 69),(R Z651 u69 69)⟩,Z1346,(R u101 Z2304 101),Z3327⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3577,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z881,Z1591,Z2560⟩,⟨⟨(R u71 Z367 71),Z3783,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1017 u92 92),(R u101 Z1901 101),(R u56 Z2757 56)⟩,⟨⟨Z519,Z3959,Z519,Z519⟩,(R u71 Z1171 71),Z2152,(R u57 Z3117 57)⟩,⟨⟨(R u7 Z713 7),(R Z4128 u62 62),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1396,Z2344,Z3385⟩⟩,⟨⟨⟨Z184,Z3633,Z184,Z184⟩,Z908,(R u101 (R u65 Z1692 65) 101),Z2594⟩,⟨⟨Z440,Z3828,Z440,Z440⟩,(R Z1049 u5 5),(R u101 Z1937 101),(R u56 Z2807 56)⟩,⟨⟨Z548,(R Z3997 u62 62),Z548,Z548⟩,Z1219,Z2211,Z3193⟩,⟨⟨(R u71 Z748 71),Z4153,(R u71 Z748 71),(R u71 Z748 71)⟩,(R Z1496 u89 89),Z2381,Z3436⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3500,(R u65 Z25 65),(R u65 Z25 65)⟩,Z807,Z1536,Z2450⟩,⟨⟨Z289,Z3713,Z289,Z289⟩,Z945,Z1765,(R u56 Z2654 56)⟩,⟨⟨Z472,Z3884,Z472,Z472⟩,Z1102,Z2064,(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z615,(R Z4062 u60 60),Z615,Z615⟩,Z1309,(R u100 Z2263 100),(R u128 Z3303 128)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3534,(R u65 Z63 65),(R u65 Z63 65)⟩,Z864,Z1569,(R u121 Z2519 121)⟩,⟨⟨(R u7 Z339 7),Z3759,(R u7 Z339 7),(R u7 Z339 7)⟩,Z980,(R u100 Z1865 100),(R u37 Z2712 37)⟩,⟨⟨Z491,(R Z3936 u62 62),Z491,Z491⟩,(R u7 Z1139 7),Z2126,(R u121 Z2942 121)⟩,⟨⟨Z675,Z4090,Z675,Z675⟩,Z1363,(R u101 Z2313 101),Z3335⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3591,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z892,Z1603,(R Z2566 u58 58)⟩,⟨⟨Z386,Z3789,Z386,Z386⟩,(R Z1021 u92 92),(R u37 Z1909 37),(R u56 Z2769 56)⟩,⟨⟨Z525,Z3970,Z525,Z525⟩,Z1177,(R Z2166 u122 122),(R u121 Z3132 121)⟩,⟨⟨(R u7 Z720 7),Z4134,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1447,Z2361,Z3392⟩⟩,⟨⟨⟨Z188,Z3645,Z188,Z188⟩,Z912,Z1712,Z2615⟩,⟨⟨Z446,Z3832,Z446,Z446⟩,Z1054,(R u101 Z1941 101),(R u56 Z2813 56)⟩,⟨⟨Z570,(R Z4015 u62 62),Z570,Z570⟩,(R Z1231 u120 120),(R Z2221 u123 123),(R Z3209 u122 122)⟩,⟨⟨Z759,(R Z4159 u60 60),Z759,Z759⟩,Z1505,Z2388,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3508,(R u65 Z33 65),(R u65 Z33 65)⟩,Z811,Z1540,(R Z2459 u64 64)⟩,⟨⟨(R Z296 u69 69),Z3719,(R Z296 u69 69),(R Z296 u69 69)⟩,Z952,Z1817,Z2677⟩,⟨⟨Z478,Z3904,Z478,Z478⟩,Z1112,(R u57 Z2076 57),(R u57 Z2920 57)⟩,⟨⟨Z628,(R Z4068 u32 32),Z628,Z628⟩,(R Z1313 u58 58),(R u100 Z2267 100),(R u128 (R Z3314 u120 120) 128)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3564,(R u65 Z67 65),(R u65 Z67 65)⟩,Z869,Z1580,(R u121 Z2532 121)⟩,⟨⟨(R u7 Z343 7),Z3763,(R u7 Z343 7),(R u7 Z343 7)⟩,Z994,(R u100 Z1869 100),(R u101 Z2732 101)⟩,⟨⟨Z497,(R Z3945 u32 32),Z497,Z497⟩,(R u7 Z1146 7),(R Z2140 u58 58),(R u57 Z3012 57)⟩,⟨⟨Z685,(R Z4098 u60 60),Z685,Z685⟩,Z1367,(R u101 Z2322 101),Z3352⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3601,(R Z163 u36 36),(R Z163 u36 36)⟩,Z899,(R u128 Z1641 128),Z2574⟩,⟨⟨Z410,Z3803,Z410,Z410⟩,Z1025,(R u37 Z1913 37),Z2788⟩,⟨⟨Z535,(R Z3978 u62 62),Z535,Z535⟩,Z1194,Z2170,(R u121 Z3143 121)⟩,⟨⟨Z728,Z4140,Z728,Z728⟩,Z1469,Z2368,Z3422⟩⟩,⟨⟨⟨Z263,Z3663,Z263,Z263⟩,Z916,Z1732,Z2624⟩,⟨⟨Z452,Z3839,Z452,Z452⟩,Z1064,(R u37 (R u7 Z1973 7) 37),(R Z2853 u120 120)⟩,⟨⟨(R Z593 u92 92),Z4024,(R Z593 u92 92),(R Z593 u92 92)⟩,(R u57 Z1242 57),Z2227,Z3227⟩,⟨⟨Z771,(R Z4166 u60 60),Z771,Z771⟩,(R (R Z1522 u32 32) u62 62),Z2409,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3514,(R u1 Z37 1),(R u1 Z37 1)⟩,Z833,Z1544,Z2488⟩,⟨⟨(R u71 Z321 71),Z3732,(R u71 Z321 71),(R u71 Z321 71)⟩,Z964,(R u100 Z1850 100),(R u100 Z2687 100)⟩,⟨⟨Z482,Z3914,Z482,Z482⟩,Z1123,(R u121 Z2096 121),(R u57 Z2924 57)⟩,⟨⟨Z637,(R Z4072 u32 32),Z637,Z637⟩,(R (R (R Z1338 u89 89) u92 92) u122 122),(R u37 Z2278 37),Z3321⟩⟩,⟨⟨⟨Z87,Z3570,Z87,Z87⟩,Z877,Z1584,Z2545⟩,⟨⟨(R u71 Z362 71),Z3776,(R u71 Z362 71),(R u71 Z362 71)⟩,Z999,(R u101 Z1891 101),(R u101 Z2745 101)⟩,⟨⟨Z505,Z3953,Z505,Z505⟩,(R u71 Z1163 71),Z2144,(R u128 Z3095 128)⟩,⟨⟨Z703,Z4102,Z703,Z703⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2333,Z3376⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3610,(R u100 Z180 100),(R u100 Z180 100)⟩,Z904,(R u37 (R u1 Z1666 1) 37),(R Z2589 u122 122)⟩,⟨⟨(R u65 Z424 65),Z3809,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1038,(R u101 Z1932 101),Z2799⟩,⟨⟨Z544,(R Z3984 u32 32),Z544,Z544⟩,(R Z1203 u32 32),Z2194,(R u128 Z3186 128)⟩,⟨⟨(R u71 Z740 71),Z4146,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1487,Z2375,Z3430⟩⟩,⟨⟨⟨Z267,Z3670,Z267,Z267⟩,Z922,(R u100 Z1750 100),(R Z2641 u123 123)⟩,⟨⟨Z456,Z3861,Z456,Z456⟩,(R Z1075 u69 69),(R u101 (R u71 Z1999 71) 101),(R u56 Z2863 56)⟩,⟨⟨(R Z597 u92 92),Z4034,(R Z597 u92 92),(R Z597 u92 92)⟩,(R u57 Z1250 57),Z2250,(R Z3234 u64 64)⟩,⟨Z787,Z1528,Z2433,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3485,(R u65 Z21 65),(R u65 Z21 65)⟩,Z801,Z1533,Z2439⟩,⟨⟨Z285,Z3708,Z285,Z285⟩,Z940,Z1757,Z2647⟩,⟨⟨Z467,Z3881,Z467,Z467⟩,Z1098,(R u100 Z2050 100),(R u56 Z2878 56)⟩,⟨⟨Z606,Z4049,Z606,Z606⟩,Z1293,(R u100 Z2258 100),(R u128 Z3294 128)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3528,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u65 Z853 65),Z1565,(R u57 Z2503 57)⟩,⟨⟨Z334,Z3742,Z334,Z334⟩,Z974,(R u100 Z1859 100),Z2700⟩,⟨⟨Z487,(R Z3933 u60 60),Z487,Z487⟩,Z1129,Z2112,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z652,(R Z4078 u32 32),Z652,Z652⟩,Z1358,(R u101 Z2307 101),Z3328⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3578,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z882,Z1592,(R Z2562 u58 58)⟩,⟨⟨(R u71 Z368 71),Z3784,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1018 u92 92),(R u101 (R Z1904 u69 69) 101),Z2760⟩,⟨⟨Z520,Z3964,Z520,Z520⟩,(R u71 Z1172 71),Z2156,(R u57 Z3118 57)⟩,⟨⟨(R u7 Z714 7),(R Z4129 u62 62),(R u7 Z714 7),(R u7 Z714 7)⟩,Z1397,(R Z2354 u62 62),Z3386⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3635,(R u100 Z185 100),(R u100 Z185 100)⟩,Z909,(R u101 (R u65 Z1698 65) 101),Z2597⟩,⟨⟨Z441,Z3829,Z441,Z441⟩,Z1050,(R u101 Z1938 101),(R u56 Z2808 56)⟩,⟨⟨Z549,Z3998,Z549,Z549⟩,Z1220,(R Z2217 u123 123),(R u128 Z3198 128)⟩,⟨⟨(R u71 Z749 71),(R Z4155 u60 60),(R u71 Z749 71),(R u71 Z749 71)⟩,(R Z1498 u89 89),Z2382,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3501,(R u65 Z26 65),(R u65 Z26 65)⟩,Z808,Z1537,Z2453⟩,⟨⟨Z290,Z3715,Z290,Z290⟩,Z947,(R Z1787 u36 36),(R u56 Z2660 56)⟩,⟨⟨Z473,Z3885,Z473,Z473⟩,Z1105,(R u57 Z2067 57),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨(R Z621 u5 5),(R Z4063 u62 62),(R Z621 u5 5),(R Z621 u5 5)⟩,(R Z1310 u58 58),(R u100 Z2264 100),(R u128 Z3306 128)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3545,(R u65 Z64 65),(R u65 Z64 65)⟩,Z865,Z1571,(R u121 Z2523 121)⟩,⟨⟨(R u7 Z340 7),Z3760,(R u7 Z340 7),(R u7 Z340 7)⟩,Z986,(R u100 Z1866 100),(R u37 Z2716 37)⟩,⟨⟨Z493,Z3937,Z493,Z493⟩,(R u7 Z1141 7),Z2132,(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123)⟩,⟨⟨Z678,Z4092,Z678,Z678⟩,Z1364,(R u101 Z2316 101),Z3337⟩⟩,⟨⟨⟨Z141,Z3593,Z141,Z141⟩,Z894,Z1604,(R Z2567 u58 58)⟩,⟨⟨Z387,Z3791,Z387,Z387⟩,(R Z1022 u92 92),(R u37 Z1910 37),Z2772⟩,⟨⟨Z526,Z3974,Z526,Z526⟩,Z1182,(R Z2167 u122 122),(R u121 Z3136 121)⟩,⟨⟨(R u7 Z722 7),(R Z4137 u60 60),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1449,Z2362,Z3395⟩⟩,⟨⟨⟨Z247,Z3649,Z247,Z247⟩,Z913,Z1729,Z2616⟩,⟨⟨Z447,Z3833,Z447,Z447⟩,Z1056,Z1957,(R u56 Z2815 56)⟩,⟨⟨Z571,Z4017,Z571,Z571⟩,(R Z1232 u120 120),(R Z2222 u123 123),Z3211⟩,⟨⟨Z762,(R Z4160 u62 62),Z762,Z762⟩,Z1506,Z2389,Z3446⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3509,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u1 Z814 1),Z1541,(R Z2460 u64 64)⟩,⟨⟨(R u7 Z304 7),Z3721,(R u7 Z304 7),(R u7 Z304 7)⟩,Z954,(R u100 Z1846 100),(R u100 Z2681 100)⟩,⟨⟨Z479,Z3905,Z479,Z479⟩,Z1114,(R u57 Z2080 57),(R u57 Z2921 57)⟩,⟨⟨Z629,(R Z4069 u32 32),Z629,Z629⟩,(R Z1314 u58 58),(R u100 Z2269 100),Z3317⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3566,(R u65 Z69 65),(R u65 Z69 65)⟩,Z873,Z1581,Z2537⟩,⟨⟨(R u7 Z344 7),Z3764,(R u7 Z344 7),(R u7 Z344 7)⟩,Z995,(R u100 Z1870 100),(R u101 Z2736 101)⟩,⟨⟨Z499,Z3946,Z499,Z499⟩,(R u7 Z1148 7),(R Z2141 u58 58),(R u57 Z3013 57)⟩,⟨⟨Z699,(R Z4099 u62 62),Z699,Z699⟩,Z1384,Z2325,Z3353⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3602,(R Z164 u36 36),(R Z164 u36 36)⟩,Z901,(R u128 Z1642 128),Z2577⟩,⟨⟨(R u65 Z415 65),Z3805,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1028,(R u37 Z1914 37),Z2796⟩,⟨⟨Z538,Z3979,Z538,Z538⟩,(R u56 Z1195 56),Z2185,(R u121 Z3144 121)⟩,⟨⟨(R u71 Z733 71),Z4141,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1470,Z2372,Z3424⟩⟩,⟨⟨⟨Z264,Z3665,Z264,Z264⟩,Z917,(R Z1734 u36 36),Z2630⟩,⟨⟨Z453,Z3840,Z453,Z453⟩,Z1067,(R u37 (R u7 Z1974 7) 37),(R Z2856 u120 120)⟩,⟨⟨Z594,(R Z4031 u60 60),Z594,Z594⟩,(R u57 Z1244 57),Z2230,Z3231⟩,⟨⟨Z773,(R Z4167 u62 62),Z773,Z773⟩,(R (R Z1524 u32 32) u62 62),Z2412,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3515,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u65 Z840 65),Z1545,(R u57 Z2490 57)⟩,⟨⟨(R u71 Z327 71),Z3733,(R u71 Z327 71),(R u71 Z327 71)⟩,Z966,(R u100 Z1852 100),Z2688⟩,⟨⟨Z483,Z3920,Z483,Z483⟩,Z1124,(R u121 Z2100 121),(R u57 Z2925 57)⟩,⟨⟨Z641,(R Z4073 u32 32),Z641,Z641⟩,(R (R Z1339 u89 89) u122 122),(R u37 Z2281 37),Z3322⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3572,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z878,Z1585,Z2548⟩,⟨⟨(R u71 Z363 71),Z3778,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1000,(R u101 Z1892 101),Z2748⟩,⟨⟨Z512,Z3954,Z512,Z512⟩,(R u71 Z1165 71),Z2145,(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨Z704,Z4118,Z704,Z704⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2336,Z3380⟩⟩,⟨⟨⟨Z181,Z3613,Z181,Z181⟩,Z905,(R u37 (R u1 Z1672 1) 37),(R Z2591 u122 122)⟩,⟨⟨(R u65 Z428 65),Z3823,(R u65 Z428 65),(R u65 Z428 65)⟩,(R Z1044 u5 5),(R u101 Z1933 101),(R Z2802 u120 120)⟩,⟨⟨Z545,Z3993,Z545,Z545⟩,Z1209,Z2195,(R u128 Z3187 128)⟩,⟨⟨(R u71 Z742 71),(R Z4150 u60 60),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1489,Z2376,Z3432⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3674,(R Z268 u5 5),(R Z268 u5 5)⟩,Z924,(R u100 Z1752 100),(R Z2642 u123 123)⟩,⟨⟨Z457,Z3866,Z457,Z457⟩,Z1076,(R u101 (R u71 Z2000 71) 101),(R u56 Z2865 56)⟩,⟨⟨(R Z598 u92 92),(R Z4035 u32 32),(R Z598 u92 92),(R Z598 u92 92)⟩,(R u57 Z1251 57),(R u100 Z2251 100),(R Z3235 u64 64)⟩,⟨Z790,Z1529,Z2434,Z3463⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478474 ok2478474)
