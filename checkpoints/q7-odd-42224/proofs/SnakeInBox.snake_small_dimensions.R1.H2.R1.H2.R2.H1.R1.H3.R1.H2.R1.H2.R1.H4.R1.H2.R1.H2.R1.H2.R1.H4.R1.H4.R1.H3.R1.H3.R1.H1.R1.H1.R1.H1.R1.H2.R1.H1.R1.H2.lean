import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2477559 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 11275395112) (lf 57349) (lf 57349)) (lf 125906229469349) (lf 1044949476249747652) (lf 131407411994799)) (node (node (lf 385041) (lf 138548935098396) (lf 385041) (lf 385041)) (lf 3288719399) (lf 12544200348022960848916) (lf 8389615723)) (node (node (lf 47832447049751) (lf 126456051843126) (lf 47832447049751) (lf 47832447049751)) (lf 11437260579116744491030) (lf 123710025195735) (lf 3293443)) (node (node (lf 6375612447) (lf 15034081376) (lf 6375612447) (lf 6375612447)) (lf 106115691405495) (lf 8781695141208057757862) (lf 3408193))) (node (node (node (lf 872488965) (lf 1106004) (lf 872488965) (lf 872488965)) (lf 127005338427555) (lf 1794243) (lf 1007735)) (node (node (lf 3288604689) (lf 126455112319016) (lf 3288604689) (lf 3288604689)) (lf 8781505959783715651750) (lf 6510256153) (lf 1711436586065690684)) (node (node (lf 2214797335) (lf 12885450816) (lf 2214797335) (lf 2214797335)) (lf 12953493673) (lf 12986944728738600452128) (lf 3490065)) (node (node (lf 35736342732825) (lf 16912449620) (lf 35736342732825) (lf 35736342732825)) (lf 7084410014100092207262) (lf 7047258153) (lf 3391829))) (node (node (node (lf 73735) (lf 98966247473176) (lf 73735) (lf 73735)) (lf 11879653543) (lf 14832738445) (lf 2023651)) (node (node (lf 1812127763) (lf 15302230116) (lf 1812127763) (lf 1812127763)) (lf 1466419) (lf 14967070931) (lf 14093884496544902398014)) (node (node (lf 120407060603027) (lf 1597519) (lf 120407060603027) (lf 120407060603027)) (lf 102816351084699) (lf 106993846205060452603936802) (lf 3277089)) (node (node (lf 123708011454621) (lf 139653278580836) (lf 123708011454621) (lf 123708011454621)) (lf 17248559281) (lf 16040960235) (lf 3539301))) (node (node (node (lf 110511187370117) (lf 139648178307096) (lf 110511187370117) (lf 110511187370117)) (lf 97318390292645) (lf 123709085556881) (lf 974951)) (node (node (lf 83418980732527781374738436) (lf 125356405981236) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12550824083) (lf 105180088500219139439820828) (lf 9408965512754617893054)) (node (node (lf 121506572230805) (lf 17047249022) (lf 121506572230805) (lf 121506572230805)) (lf 68723839311901) (lf 9003074085041039229124) (lf 3424565)) (node (lf 12013854883) (lf 125907840311429) (lf 139104127590573) (lf 3375485)))) (node (node (node (node (lf 9518817198302440767492) (lf 12214255623) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 125905692565637) (lf 1044949476249747592) (lf 1076488969238724782)) (node (node (lf 9961593105864873607174) (lf 100066832859176) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 4228243495) (lf 122609976533143) (lf 8523833403)) (node (node (lf 100615582834835) (lf 105565599039546) (lf 100615582834835) (lf 100615582834835)) (lf 11437512784544503480342) (lf 123710025162911) (lf 3416479)) (node (node (lf 12819112095) (lf 15436734566) (lf 12819112095) (lf 12819112095)) (lf 106115691372719) (lf 1908841) (lf 3522881))) (node (node (node (lf 2483200005) (lf 15033491552) (lf 2483200005) (lf 2483200005)) (lf 8486285992611741450374) (lf 1679437) (lf 1007699)) (node (node (lf 10805715085) (lf 12081004596) (lf 10805715085) (lf 10805715085)) (lf 62126769446959) (lf 794697) (lf 141304224768237)) (node (node (lf 10805780631) (lf 13893107776) (lf 10805780631) (lf 10805780631)) (lf 105565331554472) (lf 141302345490641) (lf 3227927)) (node (node (lf 87046200935750735069642768) (lf 126458199326806) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 9371810785588483047582) (lf 128108608659657) (lf 3277149))) (node (node (node (lf 1237127) (lf 10201096216) (lf 1237127) (lf 1237127)) (lf 1400875) (lf 663631) (lf 2056403)) (node (node (lf 14161191059) (lf 17047060606) (lf 14161191059) (lf 14161191059)) (lf 3557187603) (lf 16846119067) (lf 141304358953151)) (node (node (lf 120409073868947) (lf 14362001475) (lf 120409073868947) (lf 120409073868947)) (lf 1126004372998078618) (lf 15772475619) (lf 3227943)) (node (node (lf 8265006124671624773784) (lf 16912449648) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 1614019) (lf 16040943787) (lf 3285391))) (node (node (node (lf 110512261177481) (lf 100066027552796) (lf 110512261177481) (lf 110512261177481)) (lf 130303739125925) (lf 1728595) (lf 8523800631)) (node (node (lf 86321931657349) (lf 139650057355316) (lf 86321931657349) (lf 86321931657349)) (lf 1387141674136125476) (lf 139103322218701) (lf 141304224555201)) (node (node (lf 121506840682637) (lf 117661166649416) (lf 121506840682637) (lf 121506840682637)) (lf 35738356244527) (lf 9003074083391570215076) (lf 3359031)) (node (lf 55528894275619) (lf 1026932878448541828) (lf 1135037413930598572) (lf 3473789)))) (node (node (node (node (lf 1597573) (lf 12886007872) (lf 1597573) (lf 1597573)) (lf 30239724216359) (lf 876623) (lf 62129856913457)) (node (node (lf 1302663) (lf 13087604776) (lf 1302663) (lf 1302663)) (lf 12819243183) (lf 1108003719927611542) (lf 16980598971)) (node (node (lf 118209782145171) (lf 12482936890) (lf 118209782145171) (lf 118209782145171)) (lf 105015642742935) (lf 9371954918371161129118) (lf 3547567)) (node (node (lf 14966579355) (lf 16913129596) (lf 14966579355) (lf 14966579355)) (lf 140200686117023) (lf 7584161895) (lf 3244363))) (node (node (node (lf 11074084997) (lf 15436144742) (lf 11074084997) (lf 11074084997)) (lf 1384489) (lf 7315628109) (lf 679987)) (node (node (lf 11879456905) (lf 1409091) (lf 11879456905) (lf 11879456905)) (lf 62126769446929) (lf 6241869851) (lf 1153060609606975724)) (node (node (lf 720660063086346376) (lf 125357211287616) (lf 720660063086346376) (lf 720660063086346376)) (lf 1531963) (lf 1013431976714698912) (lf 3195163)) (node (node (lf 123705863954589) (lf 125359358771296) (lf 123705863954589) (lf 123705863954589)) (lf 1441187619047702576) (lf 128108541542568) (lf 3342687))) (node (node (node (lf 13745036271621) (lf 13892780056) (lf 13745036271621) (lf 13745036271621)) (lf 102815948431523) (lf 1695943) (lf 1728691)) (node (node (lf 1220629) (lf 12080144436) (lf 1220629) (lf 1220629)) (lf 12282405043) (lf 68725718605909) (lf 140204578824415)) (node (node (lf 51129505521691) (lf 15301640259) (lf 51129505521691) (lf 51129505521691)) (lf 35738222026805) (lf 59930430972003) (lf 3408169)) (node (lf 2617548835) (lf 1613893) (lf 68727060930667) (lf 3457393))) (node (node (node (lf 95117487743109) (lf 109961632350236) (lf 95117487743109) (lf 95117487743109)) (lf 130303739076749) (lf 14698602707) (lf 17114783959)) (node (node (lf 702645114753925252) (lf 13087719478) (lf 702645114753925252) (lf 702645114753925252)) (lf 1387141674136010772) (lf 1135030266232520908) (lf 141304157438144)) (node (node (lf 990879889489084564) (lf 13422690376) (lf 990879889489084564) (lf 990879889489084564)) (lf 35738356211743) (lf 61029942616103) (lf 3506487)) (node (lf 95119098552483) (lf 1646665) (lf 69826572574827) (lf 3383707)))) (node (node (node (node (lf 1597587) (lf 1695751) (lf 1597587) (lf 1597587)) (lf 96218610196643) (lf 1679555) (lf 13577312605488510992432)) (node (node (lf 1187857) (lf 11274977320) (lf 1187857) (lf 1187857)) (lf 16040452267) (lf 794711) (lf 16846250171)) (node (node (lf 7896026205551422750854) (lf 126456320278586) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12282405017) (lf 53332690051105) (lf 3211535)) (node (node (lf 1318945) (lf 15033172052) (lf 1318945) (lf 1318945)) (lf 140200551866543) (lf 7584161893) (lf 3178833))) (node (node (node (lf 11074183301) (lf 17046757502) (lf 11074183301) (lf 11074183301)) (lf 10920940892388331929608) (lf 14832738501) (lf 2007267)) (node (node (lf 14027202705) (lf 1695916) (lf 14027202705) (lf 14027202705)) (lf 106114751766697) (lf 14967087323) (lf 1153060609204256988)) (node (node (lf 10404369013426501148690) (lf 139650862661696) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 94905178115550791936065562) (lf 1153045214430625952) (lf 3440925)) (node (node (lf 106113677893785) (lf 139653010145376) (lf 106113677893785) (lf 106113677893785)) (lf 12953575601) (lf 8255283307) (lf 3375461))) (node (node (node (lf 40134926082057) (lf 125354526933016) (lf 40134926082057) (lf 40134926082057)) (lf 129205167055019) (lf 101553901350691461298487368) (lf 16443547829)) (node (node (lf 46732801155093) (lf 13893009460) (lf 46732801155093) (lf 46732801155093)) (lf 12550856883) (lf 68725987057693) (lf 9445881521099734106302)) (node (node (lf 85837127663781805736230924) (lf 917571) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 68723570860085) (lf 13134568226422340206660) (lf 3309867)) (node (lf 11208532131) (lf 97926090784102505085681668) (lf 139104127639781) (lf 3252619))) (node (node (node (lf 112711552966797) (lf 123155772080156) (lf 112711552966797) (lf 112711552966797)) (lf 1062946280693907596) (lf 6241820755) (lf 16577650871)) (node (node (lf 30238247673875) (lf 12214501430) (lf 30238247673875) (lf 30238247673875)) (lf 1499191) (lf 1826911) (lf 3219847)) (node (node (lf 1302559) (lf 1695828) (lf 1302559) (lf 1302559)) (lf 34638576148527) (lf 131407277777063) (lf 3440955)) (node (lf 125906229436579) (lf 110514274869385) (lf 69826438324327) (lf 10200743943))))) (node (node (node (node (node (lf 155653) (lf 1409031) (lf 155653) (lf 155653)) (lf 125905424130181) (lf 936859236700815496) (lf 140203773485231)) (node (node (lf 647185) (lf 139648446742556) (lf 647185) (lf 647185)) (lf 7449485359) (lf 1761367) (lf 8389615707)) (node (node (lf 84022336846697872777953286) (lf 12214730806) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 11437512784544503578662) (lf 140202833862875) (lf 3318163)) (node (node (lf 2080595991) (lf 15301640271) (lf 2080595991) (lf 2080595991)) (lf 106115691405487) (lf 9076843046387410583718) (lf 3440961))) (node (node (node (lf 1409359877) (lf 14362001415) (lf 1409359877) (lf 1409359877)) (lf 127005875298467) (lf 1925315) (lf 974947)) (node (node (lf 5436088337) (lf 11275206696) (lf 5436088337) (lf 5436088337)) (lf 1450033) (lf 696393) (lf 1711436586065559612)) (node (node (lf 2214797333) (lf 13087801408) (lf 2214797333) (lf 2214797333)) (lf 12953493657) (lf 123710025212113) (lf 3490067)) (node (node (lf 35736342732817) (lf 17046683732) (lf 35736342732817) (lf 35736342732817)) (lf 9371810785588751548590) (lf 7584161865) (lf 3424597))) (node (node (node (lf 188423) (lf 100065759117336) (lf 188423) (lf 188423)) (lf 11879653541) (lf 15906480269) (lf 2023635)) (node (node (lf 82814444134824463330082835) (lf 15436447846) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3691421747) (lf 16846151899) (lf 14093884496544365527102)) (node (node (lf 120409073885339) (lf 1695939) (lf 120409073885339) (lf 120409073885339)) (lf 138001260044443) (lf 15504023779) (lf 3178789)) (node (node (lf 123705863905425) (lf 15435956326) (lf 123705863905425) (lf 123705863905425)) (lf 1153027620231053472) (lf 15906726115) (lf 3359079))) (node (node (node (lf 110512261111941) (lf 92369446043676) (lf 110512261111941) (lf 110512261111941)) (lf 97318390292621) (lf 123709085524113) (lf 974935)) (node (node (lf 86321931657363) (lf 126455917625396) (lf 86321931657363) (lf 86321931657363)) (lf 6863008549520194945170) (lf 139103322218715) (lf 141304359002337)) (node (node (lf 121506572230797) (lf 13422420040) (lf 121506572230797) (lf 121506572230797)) (lf 68723570810909) (lf 9003074085041039229092) (lf 3473717)) (node (lf 8338730055520019054755) (lf 1026932878649893058) (lf 130307497500845) (lf 3391869)))) (node (node (node (node (lf 1106053) (lf 12214919222) (lf 1106053) (lf 1106053)) (lf 125906229436549) (lf 1044949476249731208) (lf 1144045712696787118)) (node (node (lf 1187975) (lf 102265856147496) (lf 1187975) (lf 1187975)) (lf 7449468967) (lf 1108007568553951430) (lf 17114833147)) (node (node (lf 118207768879251) (lf 13087752250) (lf 118207768879251) (lf 118207768879251)) (lf 12819292327) (lf 140202833862815) (lf 3449251)) (node (node (lf 14966595743) (lf 917583) (lf 14966595743) (lf 14966595743)) (lf 106115691372703) (lf 62129454243941) (lf 3547567))) (node (node (node (lf 4630683653) (lf 15301640199) (lf 4630683653) (lf 4630683653)) (lf 8486322021408760414342) (lf 5436448837) (lf 1007667)) (node (node (lf 11879456909) (lf 12215222326) (lf 11879456909) (lf 11879456909)) (lf 35737416572945) (lf 794649) (lf 141304224653533)) (node (node (lf 10268893321) (lf 12885590080) (lf 10268893321) (lf 10268893321)) (lf 100067639099544) (lf 141302345474257) (lf 3277079)) (node (node (lf 87046201075363972919787536) (lf 14362214486) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 9371806279240076607646) (lf 128108608659625) (lf 3244383))) (node (node (node (lf 1368199) (lf 13087473688) (lf 1368199) (lf 1368199)) (lf 1342130966160039970) (lf 778319) (lf 2056371)) (node (node (lf 10403111059) (lf 100067638165556) (lf 10403111059) (lf 10403111059)) (lf 3959873587) (lf 9224371956933029675162) (lf 141304358887647)) (node (node (lf 981871590655615122) (lf 14362894422) (lf 981871590655615122) (lf 981871590655615122)) (lf 1126004372998013082) (lf 15504007331) (lf 3260711)) (node (node (lf 8265006124671624773776) (lf 17046683760) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 1630403) (lf 9224444023324234498218) (lf 3375473))) (node (node (node (lf 110512261243017) (lf 102265050841116) (lf 110512261243017) (lf 110512261243017)) (lf 130303739125901) (lf 5839167571) (lf 7986798647)) (node (node (lf 99516339658901) (lf 102266795671606) (lf 99516339658901) (lf 99516339658901)) (lf 1387141674136125460) (lf 123709890863261) (lf 141304291885248)) (node (node (lf 121506572181645) (lf 123158724870216) (lf 121506572181645) (lf 121506572181645)) (lf 35738356244511) (lf 9003074085041038983332) (lf 3408183)) (node (lf 29139809902597) (lf 127008023060679) (lf 1135037413930401964) (lf 3506557)))) (node (node (node (node (lf 1204359) (lf 1597575) (lf 1204359) (lf 1204359)) (lf 56628540153895) (lf 745539) (lf 62129722695761)) (node (node (lf 1433735) (lf 109962437656616) (lf 1433735) (lf 1433735)) (lf 16040468655) (lf 1108007568553853078) (lf 17114816747)) (node (node (lf 118209782210711) (lf 117660227125306) (lf 118209782210711) (lf 118209782210711)) (lf 9076653868811560468630) (lf 9371950412022486253726) (lf 3383707)) (node (node (lf 12819095703) (lf 17046683727) (lf 12819095703) (lf 12819095703)) (lf 105015911309487) (lf 62129454243881) (lf 3260747))) (node (node (node (lf 13221568645) (lf 917511) (lf 13221568645) (lf 13221568645)) (lf 26940786663461) (lf 14027432133) (lf 13651140118577370775602)) (node (node (lf 14026940553) (lf 1597612) (lf 14026940553) (lf 14026940553)) (lf 11216124826914795094032) (lf 6376087579) (lf 1153060609606975708)) (node (node (lf 1269787) (lf 126456722931776) (lf 1269787) (lf 1269787)) (lf 34638710399003) (lf 1153045214564941984) (lf 3244315)) (node (node (lf 123705863954585) (lf 126458870415456) (lf 123705863954585) (lf 123705863954585)) (lf 1441187619047702560) (lf 128108407095464) (lf 3490145))) (node (node (node (lf 22541129293829) (lf 10201235480) (lf 22541129293829) (lf 22541129293829)) (lf 129204227498147) (lf 1827023) (lf 9224480056518695862450)) (node (node (lf 29139004465171) (lf 13087703092) (lf 29139004465171) (lf 29139004465171)) (lf 12550840499) (lf 68725718605853) (lf 140204578693311)) (node (node (lf 51129237069837) (lf 15302418532) (lf 51129237069837) (lf 51129237069837)) (lf 35738222026781) (lf 57731139264549) (lf 3457321)) (node (lf 2885984291) (lf 55531042054213) (lf 68727060930661) (lf 3482023))) (node (node (node (lf 112709673787525) (lf 13892812828) (lf 112709673787525) (lf 112709673787525)) (lf 792728653582860428) (lf 14430134419) (lf 17114783927)) (node (node (lf 810731505810817156) (lf 109963377180726) (lf 810731505810817156) (lf 810731505810817156)) (lf 12148056213) (lf 1135030266232520860) (lf 3162371)) (node (node (lf 990879889489084556) (lf 138551887888456) (lf 990879889489084556) (lf 990879889489084556)) (lf 69823350956087) (lf 108203214782563847118798886) (lf 3522871)) (node (lf 125905424130211) (lf 5436416009) (lf 62129856929839) (lf 3408255)))) (node (node (node (node (lf 1597603) (lf 1105999) (lf 1597603) (lf 1597603)) (lf 127004935774371) (lf 1794253) (lf 13577312605488510795824)) (node (node (lf 2214731785) (lf 117659019165736) (lf 2214731785) (lf 2214731785)) (lf 12819226791) (lf 712777) (lf 16846119099)) (node (node (lf 1253401) (lf 12483166266) (lf 1253401) (lf 1253401)) (lf 12953510057) (lf 6510338081) (lf 3244303)) (node (node (lf 35736342749213) (lf 15301640276) (lf 35736342749213) (lf 35736342749213)) (lf 140200551866527) (lf 62129454227529) (lf 3211601))) (node (node (node (lf 13221666949) (lf 85772107743256) (lf 13221666949) (lf 13221666949)) (lf 10920940892388331913224) (lf 15906480325) (lf 2007251)) (node (node (lf 7674638256168252833928) (lf 1409108) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 97318390276241) (lf 14832853203) (lf 2089087)) (node (node (lf 102815008792731) (lf 13422362691) (lf 102815008792731) (lf 102815008792731)) (lf 105015911276699) (lf 1859683) (lf 3490077)) (node (node (lf 123705863938201) (lf 126459138850916) (lf 123705863938201) (lf 123705863938201)) (lf 12953575585) (lf 7315742763) (lf 3391845))) (node (node (node (lf 79791760533807327459983364) (lf 126454038577176) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 129205167022243) (lf 101553310987325458780586000) (lf 138554908639412)) (node (node (lf 29139004465157) (lf 12080283700) (lf 29139004465157) (lf 29139004465157)) (lf 12282388643) (lf 68725718556749) (lf 9445881521099733975230)) (node (node (lf 88521223397517) (lf 1597552) (lf 88521223397517) (lf 88521223397517)) (lf 68723570860061) (lf 13134568226422340206628) (lf 3178801)) (node (lf 11476967587) (lf 125907840344261) (lf 130307900350637) (lf 3449251))) (node (node (node (lf 918820095555379332) (lf 125354795368476) (lf 918820095555379332) (lf 918820095555379332)) (lf 1062944631225090188) (lf 5704933397) (lf 966760)) (node (node (lf 30238650343447) (lf 117659958689846) (lf 30238650343447) (lf 30238650343447)) (lf 30239992635415) (lf 69825498701915) (lf 3227907)) (node (node (lf 2214846491) (lf 14362001487) (lf 2214846491) (lf 2214846491)) (lf 69823216705591) (lf 131407143297191) (lf 3522875)) (node (lf 99517413531813) (lf 128107132035271) (lf 69826438291503) (lf 10201653272))))) (node (node (node (node (node (lf 286725) (lf 1409159) (lf 286725) (lf 286725)) (lf 99517413499013) (lf 8560226109437932765320) (lf 140203773452463)) (node (node (lf 647199) (lf 11544100904) (lf 647199) (lf 647199)) (lf 3154468903) (lf 122609976631495) (lf 8389615675)) (node (node (lf 84023517438318590189256710) (lf 138550679928886) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 11437512784544503578646) (lf 123710025195679) (lf 3326211)) (node (node (lf 6375596055) (lf 15302516836) (lf 6375596055) (lf 6375596055)) (lf 106115691405471) (lf 9076870068535266164902) (lf 3473729))) (node (node (node (lf 2483101701) (lf 14362402902) (lf 2483101701) (lf 2483101701)) (lf 127005875364007) (lf 1925339) (lf 974899)) (node (node (lf 82209907429036952849055752) (lf 138549740404776) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 35737416622121) (lf 5704851481) (lf 14020088513050138345532)) (node (node (lf 2214797321) (lf 109964048269376) (lf 2214797321) (lf 2214797321)) (lf 12148088985) (lf 141302345490653) (lf 3178773)) (node (node (lf 53330676293661) (lf 123159664394326) (lf 53330676293661) (lf 53330676293661)) (lf 9371810785588751548574) (lf 7584161833) (lf 3490133))) (node (node (node (lf 319495) (lf 102264782405656) (lf 319495) (lf 319495)) (lf 15637749897) (lf 8707854109071898083468) (lf 2023603)) (node (node (lf 10403094675) (lf 1409136) (lf 10403094675) (lf 10403094675)) (lf 3959857203) (lf 14967070875) (lf 14093884494345342271550)) (node (node (lf 102815008776339) (lf 688195) (lf 102815008776339) (lf 102815008776339)) (lf 855786745484361882) (lf 15772459235) (lf 3195173)) (node (node (lf 123708011454617) (lf 138553901154406) (lf 123708011454617) (lf 123708011454617)) (lf 565315) (lf 15906726059) (lf 3309933))) (node (node (node (lf 92919001391241) (lf 11544002588) (lf 92919001391241) (lf 92919001391241)) (lf 130304007577771) (lf 941365585509941392) (lf 974903)) (node (node (lf 99516071190675) (lf 12080513076) (lf 99516071190675) (lf 99516071190675)) (lf 1482805) (lf 123709890977949) (lf 141304359002305)) (node (node (lf 88521223348365) (lf 13893173320) (lf 88521223348365) (lf 88521223348365)) (lf 1564735) (lf 8707908163813707907236) (lf 3506485)) (node (lf 1351717) (lf 918844288368394372) (lf 139104127393965) (lf 3416479)))) (node (node (node (node (lf 1204357) (lf 12483354682) (lf 1204357) (lf 1204357)) (lf 1368103) (lf 647245) (lf 1144045712428351662)) (node (node (lf 1302673) (lf 105564391079976) (lf 1302673) (lf 1302673)) (lf 7449600047) (lf 999917328870719638) (lf 16980599019)) (node (node (lf 118208171548823) (lf 109963645616186) (lf 118208171548823) (lf 118208171548823)) (lf 12819292311) (lf 140202699612375) (lf 3482023)) (node (node (lf 10671579287) (lf 1695856) (lf 10671579287) (lf 10671579287)) (lf 140200686117047) (lf 7047274597) (lf 3227973))) (node (node (node (lf 4630814725) (lf 15301927012) (lf 4630814725) (lf 4630814725)) (lf 8486322024707362447494) (lf 6241755205) (lf 811091)) (node (node (lf 14026940557) (lf 12483657786) (lf 14026940557) (lf 14026940557)) (lf 62126769446953) (lf 598041) (lf 139104664527069)) (node (node (lf 10805780629) (lf 117660629778496) (lf 10805780629) (lf 10805780629)) (lf 105565331456152) (lf 141302345474209) (lf 3293463)) (node (node (lf 88521357631641) (lf 138552827412566) (lf 88521357631641) (lf 88521357631641)) (lf 1581121) (lf 128108608430249) (lf 3277151))) (node (node (node (lf 1630343) (lf 109961363914776) (lf 1630343) (lf 1630343)) (lf 96218878664867) (lf 909391) (lf 1859795)) (node (node (lf 12013723795) (lf 102266661453876) (lf 12013723795) (lf 12013723795)) (lf 3691405347) (lf 1810525) (lf 141304358887615)) (node (node (lf 981886983952621714) (lf 15033172035) (lf 981886983952621714) (lf 981886983952621714)) (lf 1126002723126591642) (lf 15772442787) (lf 3309863)) (node (node (lf 8265006124671490523280) (lf 139654889193596) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 1728707) (lf 1941613) (lf 3408241))) (node (node (node (lf 6198790635083801870468) (lf 105563585773596) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 130304007577765) (lf 6107603027) (lf 7986667575)) (node (node (lf 99516071190661) (lf 105565330604086) (lf 99516071190661) (lf 99516071190661)) (lf 1387137825643986964) (lf 139103322218653) (lf 1157564759124213952)) (node (node (lf 720662262378037388) (lf 125357748158536) (lf 720662262378037388) (lf 720662262378037388)) (lf 69823350956091) (lf 1892455) (lf 3424567)) (node (lf 55528894308389) (lf 7896134315035445444742) (lf 1135037413527748780) (lf 3539325)))) (node (node (node (node (lf 1335431) (lf 13422362631) (lf 1335431) (lf 1335431)) (lf 88858040197222780681601030) (lf 12175328519692063703106) (lf 62129722695729)) (node (node (lf 1433759) (lf 11274936360) (lf 1433759) (lf 1433759)) (lf 11745452199) (lf 9076798001593970114710) (lf 17114816731)) (node (node (lf 6715326495144419672198) (lf 123157785346106) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12953510069) (lf 1843297) (lf 3227913)) (node (node (lf 14966841503) (lf 17047347326) (lf 14966841503) (lf 14966841503)) (lf 105015911309471) (lf 7047274569) (lf 3293515))) (node (node (node (lf 10000375941) (lf 1106032) (lf 10000375941) (lf 10000375941)) (lf 57727649128487) (lf 14832771277) (lf 2023669)) (node (node (lf 11879587985) (lf 13423181896) (lf 11879587985) (lf 11879587985)) (lf 97318524526761) (lf 6107586587) (lf 1153060609606910172)) (node (node (lf 10404224882845128286226) (lf 12885819456) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 94905178124558541550665770) (lf 9445746397716005126304) (lf 3326235)) (node (node (lf 123708011454623) (lf 15033303136) (lf 123708011454623) (lf 123708011454623)) (lf 1441187619047604256) (lf 1925227) (lf 3514795))) (node (node (node (lf 40133315338245) (lf 117657945423896) (lf 40133315338245) (lf 40133315338245)) (lf 129205167038635) (lf 1958095) (lf 16980549861)) (node (node (lf 46732801122323) (lf 109963242962996) (lf 46732801122323) (lf 46732801122323)) (lf 12148170915) (lf 68725987057749) (lf 140203773386943)) (node (node (lf 85835946946058649289785356) (lf 15435874371) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 68723839311931) (lf 59930430971973) (lf 3522857)) (node (lf 6644080675) (lf 55531042086981) (lf 68727060930637) (lf 3359091))) (node (node (node (lf 95118293082253) (lf 10469670940) (lf 95118293082253) (lf 95118293082253)) (lf 1062946280693907620) (lf 14698569875) (lf 16577781975)) (node (node (lf 810733704834072708) (lf 12214460470) (lf 810733704834072708) (lf 810733704834072708)) (lf 16443154581) (lf 1135028616763637916) (lf 3187075)) (node (node (lf 990878240020267148) (lf 139651399532616) (lf 990878240020267148) (lf 990878240020267148)) (lf 69823350956079) (lf 131407277777123) (lf 3359035)) (node (lf 99517413499043) (lf 114912455614661) (lf 69826572574823) (lf 3441023)))) (node (node (node (node (lf 873787397950718084) (lf 1695879) (lf 873787397950718084) (lf 873787397950718084)) (lf 127005338443943) (lf 1925325) (lf 13577312605488242360368)) (node (node (lf 3288473609) (lf 123156577386536) (lf 3288473609) (lf 3288473609)) (lf 16040452263) (lf 712729) (lf 2072701)) (node (node (lf 1677910037) (lf 138550948364346) (lf 1677910037) (lf 1677910037)) (lf 12953510041) (lf 6510321697) (lf 3260687)) (node (node (lf 35736342749209) (lf 15435874388) (lf 35736342749209) (lf 35736342749209)) (lf 140200551833775) (lf 62129454227497) (lf 3244369))) (node (node (node (lf 13221798021) (lf 92369177608216) (lf 13221798021) (lf 13221798021)) (lf 11342766245) (lf 13758931085) (lf 2007219)) (node (node (lf 1543675923) (lf 14362706006) (lf 1543675923) (lf 1543675923)) (lf 106114751766673) (lf 16846135515) (lf 14093884496544902529118)) (node (node (lf 120407194837147) (lf 13423370312) (lf 120407194837147) (lf 120407194837147)) (lf 105015911211163) (lf 6913040483) (lf 3178785)) (node (node (lf 106113677893777) (lf 15301738596) (lf 106113677893777) (lf 106113677893777)) (lf 17248559295) (lf 7449960491) (lf 3424613))) (node (node (node (lf 84122371432581) (lf 10201464856) (lf 84122371432581) (lf 84122371432581)) (lf 1053937981860438178) (lf 123709085556937) (lf 2023543)) (node (node (lf 46732801187861) (lf 117659824472116) (lf 46732801187861) (lf 46732801187861)) (lf 12282388627) (lf 68725718556701) (lf 9445881521099197104318)) (node (node (lf 121506840682651) (lf 16913031292) (lf 121506840682651) (lf 121506840682651)) (lf 35738221977629) (lf 13134550210374361710628) (lf 3375413)) (node (lf 15235063971) (lf 112713432342661) (lf 139104127639725) (lf 3187075))) (node (node (node (lf 918828891648401540) (lf 126454307012636) (lf 918828891648401540) (lf 918828891648401540)) (lf 1062946280693858444) (lf 51132995624981) (lf 2056315)) (node (node (lf 47832447000599) (lf 123157516910646) (lf 47832447000599) (lf 47832447000599)) (lf 34638307581975) (lf 69825498701855) (lf 3252619)) (node (node (lf 2214846487) (lf 14362992726) (lf 2214846487) (lf 2214846487)) (lf 69823216705583) (lf 9076870068535266394310) (lf 3350935)) (node (lf 95119098552453) (lf 114912455614601) (lf 110621361574202983892762670) (lf 10470088732))))) (node (node (node (node (node (lf 548869) (lf 12080701492) (lf 548869) (lf 548869)) (lf 125906229502117) (lf 1044945627757707400) (lf 1144045712696983758)) (node (node (lf 647215) (lf 98967321215016) (lf 647215) (lf 647215)) (lf 7449468971) (lf 122609976631447) (lf 8523833435)) (node (node (lf 87421443301523) (lf 139650191573046) (lf 87421443301523) (lf 87421443301523)) (lf 11437512780695877238806) (lf 140202833862871) (lf 3350935)) (node (node (lf 10805829787) (lf 15435874383) (lf 10805829787) (lf 10805829787)) (lf 140200686117051) (lf 9076870067985174806694) (lf 3506497))) (node (node (node (lf 4630585349) (lf 15033171975) (lf 4630585349) (lf 4630585349)) (lf 6715398561535624495238) (lf 1053962173398220994) (lf 1007715)) (node (node (lf 9731940489) (lf 139649252048936) (lf 9731940489) (lf 9731940489)) (lf 62125695688745) (lf 696345) (lf 1711436585126035516)) (node (node (lf 10268893333) (lf 12885549120) (lf 10268893333) (lf 10268893333)) (lf 12953395353) (lf 123710025212065) (lf 3211543)) (node (node (lf 53330676293649) (lf 125358687682646) (lf 53330676293649) (lf 53330676293649)) (lf 9371810785588751483038) (lf 7047028777) (lf 3490139))) (node (node (node (lf 1122439) (lf 105563317338136) (lf 1122439) (lf 1122439)) (lf 8560081976655523119240) (lf 1695823) (lf 2056419)) (node (node (lf 12013707411) (lf 16912842876) (lf 12013707411) (lf 12013707411)) (lf 3557187619) (lf 14698569883) (lf 141304358985967)) (node (node (lf 120409073901723) (lf 1597524) (lf 120409073901723) (lf 120409073901723)) (lf 1126004372998078634) (lf 15369789603) (lf 3211559)) (node (node (lf 123708011454609) (lf 139653412798566) (lf 123708011454609) (lf 123708011454609)) (lf 811075) (lf 16040943843) (lf 3244399))) (node (node (node (lf 110511187435657) (lf 98966515908636) (lf 110511187435657) (lf 110511187435657)) (lf 95119232770189) (lf 1008921229322190992) (lf 8523800679)) (node (node (lf 99516339626131) (lf 138550545711156) (lf 99516339626131) (lf 99516339626131)) (lf 11363464594523139899412) (lf 139103053766813) (lf 141304358772929)) (node (node (lf 121506840682645) (lf 13422461000) (lf 121506840682645) (lf 121506840682645)) (lf 35738356244535) (lf 9003056068993060733092) (lf 3522869)) (node (lf 29139809902627) (lf 1026930679425286276) (lf 1135037413930598604) (lf 3441021)))) (node (node (node (node (lf 1335429) (lf 12885426183) (lf 1335429) (lf 1335429)) (lf 30239321546787) (lf 745551) (lf 62129856946281)) (node (node (lf 1433745) (lf 11274838056) (lf 1433745) (lf 1433745)) (lf 11879702695) (lf 1108007568553951382) (lf 16980599003)) (node (node (lf 118209782161559) (lf 13893058618) (lf 118209782161559) (lf 118209782161559)) (lf 12282290327) (lf 140202699579551) (lf 3514795)) (node (node (lf 12819095707) (lf 16912449615) (lf 12819095707) (lf 12819095707)) (lf 140200686117039) (lf 57731273498665) (lf 3195211))) (node (node (node (lf 10000343173) (lf 15435874311) (lf 10000343173) (lf 10000343173)) (lf 8486322024707295297670) (lf 7315497029) (lf 811059)) (node (node (lf 10805715081) (lf 12886310976) (lf 10805715081) (lf 10805715081)) (lf 62125695639569) (lf 6376104027) (lf 9445872513900345131228)) (node (node (lf 10268876937) (lf 123158187999296) (lf 10268876937) (lf 10268876937)) (lf 105565197238424) (lf 1153045214564942032) (lf 3326231)) (node (node (lf 106113677910173) (lf 139652339056726) (lf 106113677910173) (lf 106113677910173)) (lf 11806208975238779502624) (lf 128108474212521) (lf 3318163))) (node (node (node (lf 1122313) (lf 10201194520) (lf 1122313) (lf 1122313)) (lf 102816082665643) (lf 1712335) (lf 1859763)) (node (node (lf 7748434236364146507923) (lf 105565196386356) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3691405331) (lf 68725987057755) (lf 141304358756543)) (node (node (lf 1286173) (lf 15033983072) (lf 1286173) (lf 1286173)) (lf 9224227823600260169882) (lf 1876069) (lf 3375401)) (node (lf 1335331) (lf 1859779) (lf 62129722712165) (lf 3441009))) (node (node (node (lf 1155085) (lf 13087506460) (lf 1155085) (lf 1155085)) (lf 130304007577741) (lf 5704933395) (lf 17114783975)) (node (node (lf 99516339626117) (lf 12214362166) (lf 99516339626117) (lf 99516339626117)) (lf 11363464594523139899412) (lf 139103053652125) (lf 141304291655872)) (node (node (lf 8117288054694580748428) (lf 126457259802696) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 35738356211759) (lf 61029942616163) (lf 3473719)) (node (lf 10773348921001831055364) (lf 8486430125394151096454) (lf 1957999) (lf 3359103)))) (node (node (node (node (lf 1335443) (lf 13422878792) (lf 1335443) (lf 1335443)) (lf 88859811084653856798556166) (lf 1695949) (lf 13577312605488510992464)) (node (node (lf 927837191354318982) (lf 13892911144) (lf 927837191354318982) (lf 927837191354318982)) (lf 12819226795) (lf 712789) (lf 17114816699)) (node (node (lf 7895918115861830975622) (lf 125356808634426) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12282405033) (lf 6510338141) (lf 3162383)) (node (node (lf 8191210140627843104918) (lf 14362001492) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 140200551866551) (lf 7047274537) (lf 3342667))) (node (node (node (lf 13221601413) (lf 16912539772) (lf 13221601413) (lf 13221601413)) (lf 10920940892388331929636) (lf 15906513101) (lf 2056437)) (node (node (lf 14027071633) (lf 1409103) (lf 14027071633) (lf 14027071633)) (lf 106114751783085) (lf 104576584825608357357961242) (lf 1139548161054703836)) (node (node (lf 10404368998033204142098) (lf 138551351017536) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 94905178124558541550665754) (lf 1153045214564843680) (lf 3391773)) (node (node (lf 88521223381137) (lf 138553498501216) (lf 88521223381137) (lf 88521223381137)) (lf 1441187618913386528) (lf 7449976939) (lf 3309923))) (node (node (node (lf 40134926016521) (lf 123155503644696) (lf 40134926016521) (lf 40134926016521)) (lf 102816082649251) (lf 1712209) (lf 16980549813)) (node (node (lf 29139004497941) (lf 12080242740) (lf 29139004497941) (lf 29139004497941)) (lf 12148170899) (lf 53332555767837) (lf 9445881521099734106334)) (node (node (lf 85837127537679366701088780) (lf 15436636262) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 33539064504349) (lf 59930162274341) (lf 3195179)) (node (lf 2886000675) (lf 55531042021381) (lf 13429734148749317144652) (lf 3539315))) (node (node (node (lf 95118293049477) (lf 117658213859356) (lf 95118293049477) (lf 95118293049477)) (lf 8707655931444491223180) (lf 981902380672499858) (lf 16577781943)) (node (node (lf 1237015) (lf 13893025846) (lf 1237015) (lf 1237015)) (lf 1098977826827436180) (lf 1135030266232406172) (lf 3195139)) (node (node (lf 990879889489035404) (lf 688207) (lf 990879889489035404) (lf 990879889489035404)) (lf 69823350956063) (lf 131407277777095) (lf 3391803)) (node (lf 125905692565667) (lf 128106595147973) (lf 69826572574767) (lf 3539327)))) (node (node (node (node (lf 1089541) (lf 688135) (lf 1089541) (lf 1089541)) (lf 127005875314855) (lf 1794255) (lf 13577312604388730732592)) (node (node (lf 5435957257) (lf 125355600674856) (lf 5435957257) (lf 5435957257)) (lf 16040583343) (lf 794709) (lf 1711436586065690716)) (node (node (lf 18143619768329) (lf 139650460008506) (lf 18143619768329) (lf 18143619768329)) (lf 12282306713) (lf 53332555735073) (lf 3326223)) (node (node (lf 53330676293663) (lf 917588) (lf 53330676293663) (lf 53330676293663)) (lf 140200551833759) (lf 7047258185) (lf 3342673))) (node (node (node (lf 7231862348606289805445) (lf 11543969816) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 92919941079177) (lf 15906611405) (lf 2056439)) (node (node (lf 1812111379) (lf 15033794656) (lf 1812111379) (lf 1812111379)) (lf 864788446912512144) (lf 14832853147) (lf 14093884496544902529086)) (node (node (lf 102814874558611) (lf 1695811) (lf 102814874558611) (lf 102814874558611)) (lf 138001528610971) (lf 7181475939) (lf 3244321)) (node (node (lf 123705863938193) (lf 138553766936676) (lf 123705863938193) (lf 123705863938193)) (lf 12953460897) (lf 7181459499) (lf 3457381))) (node (node (node (lf 110510650499205) (lf 138548666662936) (lf 110510650499205) (lf 110510650499205)) (lf 1053944579064422562) (lf 114912724066449) (lf 1040503)) (node (node (lf 46732801122309) (lf 123157382692916) (lf 46732801122309) (lf 46732801122309)) (lf 12550824099) (lf 68725718491165) (lf 9445881518900173848766)) (node (node (lf 86322065875085) (lf 17046683715) (lf 86322065875085) (lf 86322065875085)) (lf 68723839311925) (lf 13134568226422339960868) (lf 3391797)) (node (lf 11476983971) (lf 125907571875973) (lf 139104127590605) (lf 3219847))) (node (node (node (lf 253969) (lf 10469900316) (lf 253969) (lf 253969)) (lf 3288719403) (lf 6241820693) (lf 8523849851)) (node (node (lf 47832446984211) (lf 125356540198966) (lf 47832446984211) (lf 47832446984211)) (lf 65424633159703) (lf 105784551419033653416149022) (lf 3285391)) (node (node (lf 4228128799) (lf 15033172047) (lf 4228128799) (lf 4228128799)) (lf 69823216705567) (lf 9076870068535266394278) (lf 3375425)) (node (lf 125905692598437) (lf 128106595147913) (lf 140203773485287) (lf 11274616839))))))
set_option maxRecDepth 524288 in
private def p2477559 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x28c44288055109a04cc07b809d004220fc55e835306c2211442f8691069a195c12a89f514de1adc2f08858957b0edc3c087090e6e056433d8497099a13742cc859110aa217c42c885b1552195c2f086490d6d2aee330866310b60fac42a4ab7956e04e255cc35d14f118a609c8629156f0d7404e809b004a008c53cc2f114f21d7a55ac68b0d5d2ace4e489cb0d16178432a86ae956319bc36d4aaf94d2040a556c63d0d6529fe50683b694f31c243c083b68c5318a419288068c530154314832511a90ebe1b383ae8c5303dc04c804f003e18a4192822f863e232c117866514fd08be18f88cb0cca23640a788e111b6127c46f822f056a025c0d9813101ea032424b867b11ba294455488e2845f236c465866511b229844728a79012e06cc09880f50192005c1178aa91557125c46e4aa987d619d42484a79843a292c4714a658cc619ea314c325115108f634286a2842b120431486a2832f15ec370413980aa01440128023004e08f4426884714ca04e42d685af10b6216455087bf0e1a1d8c551831b108504e6028823d108e2aa418d88430cca04e40ff8a788273014411e8853009e014411e884715520ae4123831b1086199410a8023004a026407b813314ca0b0c551875d0e261da418183650eca1c3c3d288510ff604e442b885d155a025c0da81970a122aaa556c21d1496216a53bc66514ed2aae24b88549553014411e883e954f1f4c3f4423d864e08f44954a8583e20ad410c8246847b008c012809901ee04cc1938215063e23b43328a4d05862a8c3ae87130ed20c0c1b288111252127c497823d012e06cc0cb850914d7125c496423d803e0264542814f056a29ac11e8295152129ae02a8327124a008c0128a4d063e23b455187650e1e1e943b0870b0e7219945388a6a954b199433d4aa385860bb2550c53d0b1a157254fc38d0ce61b6254ec49f10512a6e00e8a9987920f2c2034a978a7a163417689fb0ab92a563328a9385860c0a548c27304ea110c03d4a8991be135e24f88da8273026c028807f004a008c01380210006000454484d702721202547c385012d250e1488189012d119e1e483cb0832250c2338402951b1c343b14a8b889e11442044a8989ae056439c870b0ec21e8c177863109012a1e3308a4a950b0c9c4574a83893e22ea540c7cd14f71f943dd42fb870e0d2210ac2fb0429299e381872c94af1024203843307d10bfe326864f0a8e007407280ce842b014c44c807f01020144029821505fe00140018001114619ec2c882170e961bfc3958a53892e041217ec49f11310bee03f808100a2014c10a82fb05fe0bf404e809b00aa00940118a6714ae29ec53b8841107e07ec42688590b5e196442e83b50f021c243f1867b0b22216c2a185630b9a178442f8a5309ba0d843534a7f94de239253ec671091d29ee01180250136027403f808100a2014c10a82fd05f6295c17f80050006000433d8a51042e1d2c37f872b020a125c5294a67809e014402a8053041a01fc040821505fe299c426883f108e0ae45308a7990b229de537885c94eb16242d6855d0a7a216a533c05100a601fc040821505fe299c539c32714e324d4537c5990cf529b62c4867a94cf008c012805100aa014c106807f0102085417d8a6705da1d843b2870b0e1e1ce43d28a5914d7013c04c8a5b0266026c028807f0046009c0108003000229542d783271252204445781ff048e0ad404b85050902056409cc497096a0d5c082813914d31c9c3ef873094cf2934532c84706422102531c6550bc21ac2530c1ff0b5e091a52bc35d14ae0b9c52fc9e70f0129760ff88ba94b70c9c4954a59864e249252bc35d075d14164948923099a137426b8937125e19542f085630ad6191c326854507b6109c28284ca94ab0c9c4984a5390a6290c46d4a0d941a1cda528c3250b222392527c1fb118129361928327119d251e4a3801c9497164433d4a49904225e404b47bd8fb61ef2523c90b101a0072522c88d038a2272521c325113129061918325111928fe32b89a0842b001400180010206085439587c90e9528f63f786be8e9f28043a74a3b8322052a51cc089082a1c643ef878e946f28241db47b38f6a1eca513ca070f991f2e51a87ca8ee7289c3f747118e221dca51ac7f10fdd28ce2a185ab0afd28c616b82d5003928be0d083b6945b13e435e4a2b85ba0072514c7f50edb1f6c3b64a278fe21dfa512c4eb09ca109a511c7110ecd288631986a30faa287e3f887e0943b13743514a1b8386025a50cc7d50c651c7e04487070e3d05160a2801c942f06d40e38096942b27b43f34a13858a0baa508c04f0175076e13e827903b6097a507ca09076528363f2878094171a8c504c781140f1f943f14a058cc219ea3e1c7f10f85280e3bf8a018fe21da24ffc00901121bdc3ef87188df7002437e86fa93fb156c4fdc76313f31f4c3df49f785860baa3c4c7110f1127d627184e9084d27ce046808f074127c600484150df61f643c849ef884a13d24f6c70b0ec127ae34286a093d3163433d49e78fca1d7a3adc0dd05d50ace04482b30e2e1f743ad49e5867a09e24f1c6930d2a109a4f0c1bf0362025a4efc1c107852776211801c93b7139c277842693b31264255885493af265c24c899893ab24042c8890293a727444dd8591137927462cc858d1385273e47f85991205) (q (ReplayFast.packedGroup 6 0xc0a282c04f013203dc38380250046007c18f832705e223b4494875d0cca0b0c28287130ed2296c4578a73026206ec5154a73958e038c00e81f104a208bc1a2834d06ca191c181820d03c528ae24f892e8e0f0c9c491450582060144041807f004a008c003800300021414515831f064e24ac17888ed12121d743b082c30d0a1c4c38587750fce0ce435086a3092e16ec26d84d10e0d14161938505125d1c1e38381049457040c07b802500460c7c193892b05e223b448489370eba0b0c55284ed0e261dd424b892d14e62a245154ac58dc62a7628386710db52a2645785e11262166449a4a738cfa1a2c19b837b127128ae35b863b0caa2aa44e9470385b628aa233c157003e013c0138023004a026404d809d01ee119c3818a88866704fc0ad83328e07007c02780270046009404c809b013a03dc0ab846711a6201c3818a7294ff0d3432386990d36078c213824100f209ca117c13b02be08bc04b4731958e1cc41a48a518276025a396c5e10ac6191c2a289db0d6d1c0e00f804f004e008c01280990136027407b815708ce014c028808100fe00140018001063e236c465866505960d9c1da877f0e261da418184970cf60414528872d042e1c0c3a64a73919a2b1c46c81bb02620c7c46d80e31196007433284970cf623742c488a9150a094404b813b0a120d3431f8649091d119e18f8a7906be0d44233880d106e202c3488aa30ebe1c243c0804d10262a941da858906e61024203883908662a7427686e30d6619541f4446786be0c7c5398467151623dc25ac5891549119e56a8097158a14542338a7f158e24144558691096a0ad41278907068e197c14d8a6111fe2b66537890295ab04ec0d6813101c62b5448288f111561a44563801d15af09441a64ad595462a943af85890e122a643c08ac7076a0d941b9873906912b1604b8a7f120a23c447e88ab0d222b1c0dd82b5049e0d34098813f02be0cce199801c94ff2a8c552875f0b121c2454c8781158e0ed41b283730e720d1c1a48257027e0072539c35106be2b4448e8a7f063e23ac55187630e1a1efc3af87090f02243c48581bb09da04c448880e3092e00744898a73012e142429986e3076a0dcc48f4a7383e2093410c82b5150a09d453085890b9a157c48b4a71837604c239cc6910d2e2732397c49f104108be15a827282af040c07b809d0136026401280230042013c00f822f02ae1ce2383c72f082a1c1c3cb4739864e21b2282c49f14b5055e00f804f0042008c01280990136027407b8103045e0c7c1938a4d11da19941618aa3155a0b9c3b0890906c61c2c49b87390d22055c2828a7102611416457892310222b1c4948a5306920d3414b809714e624ac49885af03fe1412538c691064e0c7c47688af12462044563866512522b1404b82b5049e2a440ff8a7112612a7654e8820955b0b141ab82e6951f0e0c5474a7f922a127c488422f863e08bc43787fd10e6219c4348aa30ebe1c243c08a7906be0d44440886b10ca1a445638aad012e29fc1a3834904a20512562c18705fd2ab6127834714ff0d941da422f8e6608bc4544a53958e031400e81f104a20d1c548818f0f4108be403822e85ff0d241a6818905fd1e8615a80968e670d7409cc15502720bc2398c0e3003a0b7c12b8346896b093c1cc834b068e04fc562433383e209ca173c15505ce04e64f68738826b29fc0aa410380a6014409a883d0272221c5208053026a040c44c413980a604d439987650e1e1e9425a8898826b014456a8aad0642211c42981038272027404d805100fe000c00084b514a61e8408187090e4e1e0437c83b7076a1cc4199813495ab0c945564ad388ba14e2564c68d0d1e109a556caad00a2210439987650e1e1e9425a8852955f1fec4258a79076a0d7c1a8836510be21143488ac8955b2ab452687330eca1c3c3d284b514b51cce09c805100fe0094011800300022a8c1768103058a1ca409a86fd0e652ab618f8aad1196236c529c139013a026c028807f096a1e843848781000600041da836714a52ab655787650e1e1e9425a875f0e121e0409c8133013a026c028807f004a008c001800114f20ed41af835106ca04d439886f90e4e040c0828373090621d44d089111346275c34883490dc613b455644b58272014403f8023004e000c0008497020a1c9c37c8731026e12d4258848094a704d439886f90e4e294a568c35111592b3e51a87e0959b0e3c1c88096955f04e4028807f004a008c001800105e20bb41a882c3155e04d2565c35f118d2b261a48ac785c22b1616f801c85ff0a5c04b413980a604e444c805301ee04e402a889305fe127c44e8a6d0cba197c3318a0d114e226c561c50709252916552888885ff014c0288139107a0bfc520813900a6007c02780f700aa224c028883d05fe29144514ac18a861582522c88d029e226424f8a4502620c7407a88890192199433d859111422aa455cc49711350bfe02981391146014c09c82ff113118a60fa82f685ff007c0108023004a014c04d809d01ee04cc09c8051107a2ae444383191112199440088910c52229444282ff157f29bc44f42ff8cae0bfc55ec207156f17842b14a0d8cc2198c45083eb113518a61b084dd076e28340ac41398c5201444298ab710820c5c421866510ba18a40288023013604e424f8857003e1fec4258ab71082) (ReplayFast.packedGroup 6 0xd64442888b158e2a3c12883470c9219f434c869b0d2e2aa421388a7114210a420a85f90d790016011809f00a6221c0a288a5009e03dc01080250136040c028883d05ce218c04e8467111a06e444c831d11122a8c000800300fe125c08287270df21d5c44d849f113a04c43b0870b0fce1d7438987d50eea0b0c04c8081110a200400f889101c600743328897000a0ce44458ac7151e094439883450cfa04ec0af8097056e1a842e6827886731a1419c833704960dec2df88a70c6619c42838469091d119e1af8a7885cf1ccc1b1888d05ce0c741618888845f0bf444e41578c561a8a0a2c09f00a6221c028883d1002225c4488103013a026c04c808100fe009401180270042007c0028003000205144318157037208bc18e888b11122264162866515461d743b187130e1a1da43df8497020a226c39586ff0e9622142338365077a0c0c10b8aa1113e19542f086b10d721a344ed44679002225c233849f1139119e27686e913be14cc15b82578a12025a0abc8871002225c448888d06521c0c53c835111162214348815582aa025c09d839506910516400889711221ccc556888d11162b1c5478691068e0d240a2888482ab093c39d4139849e294204fc05102ae05544238321004e0094028809d013e055c02a884d0272217c2fe805102ae2104011802502aa211c18d884315461d8c38687bf00a2055c332885300a2055c00f804f004e009402a80f702aa211c426849710aa296412b883e85df11b4268848084af1fec42582b914c2217433d859110b62aa410d8473003904e6028815702aa211c190805102ae007c02780270046009404c805502aa210442388510ff6212c426813905de20ec1178845058a095c2d685af10b62a5c42c425790961fec42882ef107608bc422825710a508be563822e84af0bbc41d885110960b1441f82ed0ec61c343df849710aa095c3968a5885df21443fd884b06ae211441f8ac7151e1a441a38349028b093c1288144827301440ab801f0042009c01180250132015404d81551082211c42887fb1096213408181391076119c2d7885914ea1efc386876305de0b04162822f1089119e0ab80510042008c012809b0206210409c883b0e6e0b04233473782ae014400f80210046009404c809b020605544238841027220ec42887fb109608bc42282c508cf0bbc3b1870d0f7e214c0288157003e013c013802500aa2144425884d092e215412b8467107e1cb60ff872c88cf0144013849710aa01544268025009e007c52c42578caa2962117ca8f0d220d1c1a4813f0276007412b809684330fac24a4145828a025a0aac05102ae21443fd884b020603dc04e809b013200940118021009e007c23388411462055439b885f06c20d5441d883f108a07ec3dd813f0276007404b8251043208bc0f1863905ed1eee0fd8a310f760bdc073801d04a229fa3ddca310c6e18ec1a68251003a039c067473780a2055c02a884d0e6e16242d68a0510b51cde028815710a601440ab801f009e008401180250132026c04e810308ce21040aa8737107e212c3fd8a310cae07ec17b80e7003a1eec42c85e10f8f151c2b147bb862e29dc42147378cae1fec4258a3110a220ec1a9849f107e211442b81fb0d220bdc07880c914a60d241a6824f04aa025c4fa81950d6e132c2f2842682ab01440ab8027004a027404f8055109a1cdc42f81550bfb16242d7885d10b2174c53a8a810c3d14163c7841482ab055c028885300a2055c00f804f0042009c01180250132026c04e809f01ee040c02a884d0e6e217c28281551076119c4208083010201fc0018001062e0edc42187810f0a125c33287090e1a041442a87bb0fc61f44394867b0dfa1f1c5268a590bfa20fa30dc2cb06ce0cda2fec7fb109628c40fd82f701ce00742a3856310ba17342c886a10c361a0433f85fc94b3212c42c8a5715420fac42d4a4d8c76196442c83b70f02125c38488550f762aa4550885a8e6f055c02880230042040c04d801f009e009404c809d08ce210418b88430cca29b40ab805110a6027404d805102ae007c02780210046009404c810300aa213423388410a0a055441d83171086199433d849710aa20fc42587fb14620c5c42186650cae07ec17b80e7003a2174537859110b2216c2a3821b07d619d42c145058e6e1c243c0809b013a0eda233c8510ff6212c399883b14f20d7c1a8885f108a20fc56386910a0a04ec23380970b12093c55288430e770e4c1a3450590961fec5638851069a0d24557824f0f02025c38483950ebe2a8c4214467827604fc04b8a8500390ebe28586da86671c3c39d4157864a040c07b809d0136015404c802500460084027801f02ae235452c873310e20c7c4798aa30ebe1c243c083af121a1d7438987690586199440b8965127a29e41af8973116a1a44539833302610ebe1a883ae86672b1c0d682ff012e0ad4127833282af055c2338a4d0a0a0c9c408470787320e6c04b450581ee014403f8003000214141938a5b092e041439586ff0e9628ac00f804f004602641938025063e23b45518a5b092e24b43ae87130ed20b0c33289290e0e06ec09880e3003a2a244848a73115d2a26011802515461d74389876905861994494805301320204027800500020d64457893709da2a942c48a85012e142429986e3126a24e42c8837b042e))) (q (q (ReplayFast.packedGroup 6 0x22344768b0d954a169449a4b0b87d6122a584cad512692c1e1768753046d2c16476846b15492c0e34c8426960301dc0b18ac706992bee085848e95cb07fc2a185648adf2b9457d446b8b1220444948923093e125c253892f125a211c0358ae51266164449a44698d821afc27c856f0c6611a4235892d021e123a550c67f15412bfe0dc81c509e52bf64e1867b0b2e0c9c4514afb8cea0fac57b84f1097712ec25c848a95f3087c37c88588ebf197c3af4ae58cea0fac2df8af7081203ec213852308c61804572849295ef10e421a840095eb19d41f585430afa124c516c5ef14592bce4ca865f15aa0c9c44b4af18b5a0fac203848b07a211a42404aef87160e2404b4ae38dce19c42838537086a118c4f18ae28e171c2c1744aed8c921b5a561c67115852bae4488a2510c52ba61e483cb08010e7e1ce839f012d2b9e231853695cb043404b4ae3959a1b6a558cab10c112b8624b853708a6141c2858825012d1b7e03280ba8dbb1b7c31f86dc93df10744f74adf8c46156a56ec85b159221322b5c56b0c72159256dc21d0c0a15fa56ac5a50cf513de2a1857c89e713dc20d84f29593087c37c4aaf95420baa556c0f7091d2a9e406809695431d8404e86a2952f07c41288272952309440f142158c6a18e410a4a8d8cfe1b02544c075036e05da3c6c7d90f192a1631a86390b5215f238ac7d90e2929fe337854b0ca529e6248849308e2144253ac68514e71364351488391060d7449c4a5b86be24e23cbc7970829296650183b294a70b4c17b4a5183da167411d4a4d841a0c4a39bc53d0b1e17e439b855a94630b141a882ea943f0b0c183423d86b208f250dc35513d5284e07480e300391a96315862f0d4a28163d4855a93f701ac20340fb87d616fc2be8549084d03e607d80f913fd1b161aa86c493eb0d645094753951a1d4a4edc6990d36109a43dc6a10f7f289c30f4385870a04ec1a247bb857a0adc04b47ab8d3e1ea655387be8e97174c35047338d161aa44d147198e3202220c8c19102991aa635487a88e1b1c343a946a98d161924354874b0cf51aa634586a9114e128c4ba8961132a2b2432386370b1216844e085df0e651ea63458497135d1aa634586a90f4b129c19288608f33081c17b4793887a15a23abc3530ead1e4633289068f1f1e4420a475783420eca39bca7b0ea11c4e08784908b370f4c2cd855e8e13032c38946a98eae1a2c4b0868d132a1c244ed8497135e2b2432486470c6e127c253874b1372218422e81bb0a721aa439b475f8cc2271a3abc68b0e77128c4ba472d8b56158a384c68b11d2220c348868b123e0d5c06e82c5092e26bc175875f0e121e044b0899515921a34324873b0eae127c25384a3137221844ba89f50e5a2b4c33d893903320ecc1b38907021e2aa418f89c70b2e229a3abc68b0c92125c3a589ae8e771a2c24b89af0c921cec3a5c4a70946218439589748e771a2c3548961132a2b243238637094625d439bc67b139616242cc89c10e670f6c2b0472d93ea0714569472b8cc219944e389070e53043c55446ff8f52105437f87928e4b01e413e437984220de41814713831a0532357c6550c8e15144fa86ae8e1f0f7c2b3470b8ec21d8c385870d0fce1efc35286270ab51c0e12a827a8dfb06cc50d46f98a8619d41f585a90b051bd6335821306051b1634283670d4228241d846c38086011418346b98cee19e44ce86b5892e26a22fec55b0c4e1a822fcc58f042608da236c43f0b8a109a02cc0a3046e08ec14480890e2e1bd439e87990352016422d42f383160bbe05a809681c3002407086f30fba1c920e6c20903ee007209ac13503990726086848e826b072409a887905de0bcc43b846d10fd16fe280855d88e2122a236c67507d61624439886f0ffa16642d2887b10c6150c2c1821b043a21d4253883b00d61024203846307be025c00e850908e6122a233c37307610ce650f877485df0bbc43e42f3892e21d2177c59110fd0b9e50087e0845f15c435f4215843e160a0e4c1c9026a21e20e4c67b02be220c32e86610cc6199443e887710d2141c0e4883b021e124c1f581cd90ea128c43841c9894e21d20afc65f0cf5051605a8293012d04d624f8874825b0b141a882e8820714f42ad409f8cfe1a8204ec7db0fcd02062e0860b053e0a641a3407f87d62aa4326858280ab072404681cc80a71b1431086c280a31a2419a404f8c4a18ac36040278c4e18ac011c55d13f60ba2010c1b9037624ba00fc7db0f45001e3b087650e161c3c3f387a504290016334837b0609000e35a86370d71000604e809b00a601440118021009e03dc081809f107a000400188a51482001c0028862800f0d8409a400380a6027c0008051107a03dc0278003000b03ac09881bb045d000e000805300a2027c41e83230042008c029809b0206027c028883d0002007c07b809d0132013c4468863026a0d4c44588850d22195c40088911462228c001813105e6039400e8251068e2a4414882be80070c644448665025a0bdc1038abe8003014c028809f107a01544498801112e224408180f7013a026c04c808300fe009401180270042013c00f8007000600044438145114a0b9c4318467111a06e418e888911321994551849f0eba1d94389870f0fde1e94098849701c6041444d801d0e4e1ca437c86fd0f1e1eac17784ff000a) (ReplayFast.packedGroup 6 0x2ce45808908967324a44918a2509d600cc266823d0fda1e2c3b389f501b2211c59c89390ce6278c24b831f125a22342838ad50dc219842ff8932967300cc32f8ad516370c7c4464b0185b21c2e34c8255068d027604e876088db2c3c019893506ca24a44918a25102213942668b010b9a11b42ed89310b32057c49c8397073e242403a82c506b209cc0f2870a960320444948923099a2c0448482c50d0a0d6411e87e10fda1fc43c587750ece0cd4174824903ca09d258cc1ff10b12c3e0198a2b063a2ca2582c49f13692bfe128801c83a70fac499403383a600cc25188b490e31a642e085c510e21b62571c1e10ca521c632283468e2f128c48640338066074c2b2c4a3094e2132019c1d30066154e25188f280671a7438b8aff160a074c26686650586128c4b2893d10e224343428359047a2d243f087ed09d6139451287f10f161f543b3867b13ea0ba42c480d108f60794319853b0aa625b42ed856507ca01dc019816d0e1204c2438c4a3092e25a4161869d15fe133458788710fc619f433f8ae312e92c3e251893d102e259458782b7057a2a3c59c4b0f8946259449e8a25102e199458085db12e229bc4b64b01944a095434c8b0104f12c160e987c8848b091404447c98946127c4b5473d8bde161a38bc1d30a47128c49242458e2e1f7439e41d3960a1f240e98523048a2bf6253883e8a47133431286210cca148c3f181c110d1091626682451692129c42182c3108a2ba624b84a710aa20ec1b180dd0fc62c6c33e8ae38dce0e1c54e4245848a2b862538842848b0b9412282b906552ac615e82b70382025c547813b069609541318a2502da006400880f2848b091425387fa848b0914321c4a710ba2b5441e42458382139427584cd0d3a190c509824515c2277c3738497094e2174430884b10aa211433f823d06f62ac2570c365159a125c253885d10c2212c42a88450cfe08f4558c7e10fe21fbc35f867b0bde17d42c480fb10b5284e2538850848b13940e08643151e277c2958a1307920f2c57482450805284e51282550d320d2c1a38163158e07f4139464388c601a458c41d38d3a2bfc29181d30c862312398c5ff0db1190e1938ad51109074e34e8aff03a6148e3328b1f0f2223c440588f715c5074e34e8aff099a074c15c8b430e6227bc5a485231682203424b8b470c85148e0e982bd0e620ee434e89ef099a2bfc15c8b43056e148c5098b408a471b9c34b8ae10a462ac436e4a1385862bf45a2867f026a1f8e1b180dd155d1cc6266869d15fe074c15c8b43057a0adc151814f0772284c5a084970e621b9c5878ae108ae148c36e8b4f0fca1f8c11e8b4a969f17bc3e6861d15aa164457585ff11411cc624b87309687263456a88969427074c15b82bd07721a7457f811b1686025c50983cb092e252c5a6c10d0a1212325a1c14f10262d0a3adc5090915107e229844f0a6d074e0e9841f0eb52d2e4068b46969308f43f6878b0ece04d406e89f4968f242c57189128c870b0c24b874515e6190a3adc69d15fe0f0c19386e7168213341618afd168a2d1c3f6878b0ece04d41b1875a968f19fc26686a306c604d25a2cad5114d2bf643f89cb06c6037433f8aae883f074c08d814f15fa107c409881d16872c4c512816104aa0d2a57ec1d3064e277c3738afd1683240c59fcad511112bf624b83270e63133416186430e622bce3f087f10ed21fbc33d8ad50b1216642c8889b1116229c450889f0d0a001407b8af48e6308f459e464392362bf41bd89ca883f1a7457f84e503a6277c2958af3064e149437384971682107c398448d891a190c2494731944a2cfc34c80e90e612d061e483cd0796252c201812b09192cfe51282550d320d2c1a38163027604fc56382730062073401e8a710806102c08c83eb0b612bce0338b1883a71a7457f82e5077a074c57980130092002c02380f502612bce34e841713de2b3454787450fda1e2c3b3813506c6037417589f5058623aa3a2c4cd047a2c5448f83630adf19fc35141d383a620d44058327166a20020e9c4eb092e1a741de8365099a2bcc0e988f111ee23ec4758acd0d0a08f448387e10fe21fbc35f867b0bde16244ea80fb8cea03ea0e9c49706ca133434e82c315fa2cfc3f087ed0fe21e2c3b487750ece0c0c361867b15aa16242cc85910ade1a141ac833513ea0ba40e9828501be085c0f787470fbe1d122b7c90f1216244c445891900d615ba59fc23d064e2cf656a888a95fb0b0c24b84cd0d3a246c58789ab0d0a08f44e587e10fe21da43f783050d822bf407b84f9167719d41f5849295e71a741de8387151e107e579898c882f105c20f84f4877b2bfc2318067163212e41de85368f931f245944b319662199459b4b39812e284e09d834b04a2098c509816c966b199456a47c9966e199459a471d8f921c7259bc49f11f92cd6582832716612cce3708605012d2cc624f8b2f913a2cb656a89b49657173413e434b8696192c1a247918cbe1e42594c49f094e215a593c2c30de92c9624f84971349027604e823c964704e413c4b21897a12fc1a44b1f8cc6199447d4b1d80ea05b258dc4a710c2210c33f82c3155d2c6605d844100ea13d21f4c3c907d12c5e1c383c2962b242c512886a9627012402387fd14e21fea588c49711f52c3e41a895b131a125c25389ab10ba2bfc5714b05960a)) (q (ReplayFast.packedGroup 6 0x11aa09cc079074900be09c817702e609cc0a1813f0b8a03cc213802f086e02ea0e9c2750e4a09f4128825500ee00742138ac7027e1a6c1a440fb91da074c07d86650946125c492892d126a19ec56a85990b222234498893304821be213bc7f1143105be2d18aa481f70b0c33286c91212127c4978b0d126a05bc03c84a3092e249449680fb047a1f843f687f10f161da43b3867b15aa27d42cc8591111a0344498893300d629c437c80f7041a0c1a07dc497125a128c492849f125e0d6434282c30cca2044494892308fe11e44fa875d0ec21fc43ed87d50fce18cc33d8ad50d4214ec2a885890b2222342e68931126607fc07d86f907d619d42b1829d0c761d6c04b416f921224d424f8021125e199401984a3092e24944968277047a1fb43c587670cf62b544fa8591111a0344499806b02de29c41f586750b7e1c2213bc497125a128c492890906b21a14161866508fe11e44fa875d0ec21fc43ed87d50fce18cc33d8ad50d4214ec2a885890b2222342e68931126607fc2b186f907d609dc542821d0436172412f4b0d893e0084497807509462494231806701752bfe251853908c62492364c3c1102224a449180330d3a1b2408386eb0d2e27cc544817704e2124a4f9c0e301d2007456383a384a20d1a083c10713e62bfc03c807704ce0e8a57fcb2302e527ce03a8a8904f2038c0748afe8d93127c497866500661b2449a4493827201e424946c9902224a4491867b15aa128c2cc888d0a72249449881ff08ba118c249c10702720e9603b826b07472b1c1a5834702862c0a09cc173027209ca083c27d00ea041a121c699068d041e13e82750e4a01dc127825104aa2b1c04b801d084e04ec071810708ea033a0e9c1d3052223b44088929124600cc1d283a313e60e840c481950326127c49784a3092e14cc2988925125a1b2422e8a7d09260afc326865108e611c41fe8427026203a41218241003a276e12981e2874b0a44408892912460e9404b82bb077d1bb62f185db084d0e960c4818f02e601e41318077158e276c1a641d391da199449489230066074c1d283a30d9e1b34251849f092e24944978021125a14c433d893508ba16242c880fb12650e9647681d3102224a434e83a5037606dc38386ec874b23b40e988111252248c01983a50e0e24d403a8a8904ae038c0e68aa50b3224c21d2c69d0dd50e8e1d280950745298623185308e8b123c326857e8783127c01041d383a60efe586888c84af05cc19e827283a71994019849f125e008440889290cf6128c2998539124a06540358463126a025c2cc829b14c224c2019c03303a6095c45743af9686231212bc31d15f9074e01984cd03a60ebc18e8ab10e8a0efc1e08256882f125c253885484af1a7427984170e8a0adc15e831d07720b6459084f5086a125c253853710aa1fec12b4af1801e03d225ec4bd09721b6a512c43f088209e23a2c31d099a2ac4512867f063a1d1434e84cd05b22c8427a843f088209f40f284a710760d8c06e86a3142a0bc2512c31d099a2894558cb4908d9289618e87450d3a105c27982d9164213d421f844104f2093c3f78a1707861b9c25388608fdf012402588390ce60c4a3a2c4cd071a0e045128ab107020e341b2869d082e27bc27984cd0e8a1f843f387f10fb61fbc3d18a250cfe197c35f8a8d09f22c3c2518497094e213442a883b10ba01a433c80dd0bea2bc442d4b0f87160e241c08b4913bd2ac632f8b49154f19ec48d85a5111528965a4891e93c7128c4b8490b8a0e1b821d7c3af08d7129c42343af88d62234266803303a621b41b183bd075e1a7420b89ef09e611a449c8b491212128c24b82d90d2e24944968507021e1b84249831307d60a7430444698cfe197c35184970fc224b43f8810f0fde11a433d85a1126111ae01984a7063e211a1dec67914d50ebe0e9886d099a0ebc48482c50d0a1f8a1d7c033072e24e41de83af11190ef632f8b08875f197c33d84a308d624920e9c033161e074c1de82b907720ebc485845508a62d2c37386dc921713ac266831d12161b9c5a8490b901a08f43f6878b0ece27d406c884b107a169456a815f0cc6218442a89e315392036253885c875f0ef415c83b9075e11544878b4b0dce19cc34b86d88e2f043c24643af877a0ee41d788130e2e20321d7c3bd05720adc15e83b9063a0f0451284eb05ca025c558890b168e19cc4f183ae93bf243c55343bd899a0ef44ef86e706360c745a58b3916a308f43f6878b0ece27d406c8b4f90ba21845a1883c969726344ca8b43112d2ce62538b38968f247c4458b438b4a057a59cc84510961c5a512c95b12361c5e5808a24877b0d940e084cd077a0b143428359047a1f843f687f10f161dd43b3833713ea04cc06880d902da01d418e88510ff62bba1dec381077a11b62538844877b0e04487880d15de1a741de871683a700cc5878929124628940e98b3888d3197c33d84a3092e16242cb8925125a2bd449941d392522c3c408846d0522278401984cd03a60aec0588935111a16942348909047a125c3f6892d0f161d9c4fa80d1094e211c087813088d30e5c0af893883a70d944088929006613341cf809712720e540ca81930cfe197c484823d058a1f842518497094e1fc4492892d108e1f543f78679091a19ec23481d288db2c3c4948923144a00cc2368b39926a) (ReplayFast.packedGroup 6 0x1b2632f872a8d5f2a6452b4643879e1aba03fc67500fd18a633089e88c1f225c575460d8cde2b6a305c5ab15c918264878b148c0f1774381454185aa18a2002c2cb0009085e0228216878f0f1c2a044ff889613fa1ecc3c507b1016e020805a88b7112422d445988921162082c043020904e61cb8138828b11540a242f388a60bca1f2c3c907c901b6023806c88cb113c23241178092045a08cc049023104560248114845b012c1164229809608a22d8c4550c11089e02582268aab2c944eb451188a6144223bc3cd08ed0f8e1e483e287cf0f241f3451388aa181a249c4550c150fbe22a860c87db114c289422b87960fb207dc04b045500be1e583ee80430084019802f01f6124a29dc463012d124e24f8497026a13745a48ab1122a244c1d5891f0cfe074c161831d11d50eae373825f8a0e14ca07dc02101f60eac1c083c30636129c594883d0dce097c42e43ab81f600bc01084a7165220ec42184dd05862ba21c4c67507d615f207dc021063a00bc1c480fb0cfe128c24b83ab10d223ec479836309ba03740e986a30c62240c3f387db0f4619ec56a84810b12275444483d108d30fac4fd43ab8cfe0b0c0e9813487171c7404443898c4a1884332886903a713743f140fb8042127c19383ab162e1b9c597402f81f6284c01741398ce61a5c370402f805e03ec010803305ca04e424981d307861b9c18d84a7169d097e5a1886083a70e241c58aef00ea05cc0bb80c501e605340078039084a097a09cc02f01f6008401982e50702074c253884a805f03ec50980fb15c203ec3328643058600bc24980fb004200cc29d83c30dce129c42e8861108a19fc1ac837b027211a42e685d313ea21643ae81ff0fe209d43ba824900a1154637b80088a770b9429d8acd07220e3c03a817302ee03140a680f3084a003c0fe825e8a770d941618665094e217443088450cfe04e423489f50eba14a633d82418fe2183c51e402f892603ec010803305ca09041e186e706561e4433d84a71096217401785991631124e07d8b2884bf097c13942418a762a3a0e6c7770fca1fca083c0d102e103ee01980fb089e114c24f8531130103ee010831d004200cc07d83c3064e1b243738791020e2d04120879105862a9c0e6837b07572d144e542418f2209043c88b4084831734251849704820eac09c8b3c87570b0c48f89750d0a0d6457986a08483272c48d813986f61552083c1070946125c1d5824111e223cc47d81390aa205cc0bb86490c7e13240978127091e1bcc3768aa90a5210ec2d8840a84831e44120895b15aa2242120c139092615440b984c9027e2a9437682410e1316842d289bc875701d41d58173086e118c0a1893d0de72c0c2a846c980420c9c59845c58b422a921d5c075151204bc05d41078756041a2a8c9f3027205da1d5c95b11e22cd444840fb804200cc1b283ab159a1e4419385c501f60b140e6c68508d215541ac8685058a27d43ae87610fe21f6c3ba87d50fce0cdc19a867b047a04cc124847902e209d431980e30482154456a89bd12b6073207dc0fb07562b341938791154d171619383ab159a1e4407d83650b9a2a9c2aac2c50d0a0d6435087ed0f161d9c4fa846986b2034423f8171047a04cc3f6833708471e2c3bd43fd8b4219ea1e0c91b14de245a1dec59915490eae07d8365011e023403a8a89075605cc06880e302660534262849f077a1b9c29943bd91fa2454161868506b227d419b82678eba095e3f8877481f71a741c38a8f0f2201d4544825702e6038c07489e501f601d412b824115aa19ec4ad85a1039a26f2120c8891122228c55281cd0b32227a07dc6df152e07fc21b801d0846179a010c26701f60904010886d094e211c26e83bd125220441d28b49093e125c484892f125a0b6437e810f051e0c4a010c02108d50e9605a89428043099c12080b501f620444948021035a242404b82d902aa0e4c147863f02520c4a120c24101f6127c49783fd08d50d162a381e28483127c497824104ce03ec0198345052200cc34e83a7032a1bac2994345902224a41e0839e8483099c14880fb102224a41cb83951272025c32f893505760902133c3a508d5074e16c8b01005e11a403c8267084e050c1a2402f83a604e4017453b80ea095c234c17702e600e409f80f2874b0e9448484690043127c010853a83df00240f786f30fba1d0a29dc86d09ba2d22234c49f125e03ec23483fd87fa197432f86630cc224e44968933021e141c53e848d0ca219240cbc197062511a61d2849f125e03ec408892900660f041cf89390cbe0ff65848b1a8783023c04683a709462bfc49286cf14c10e961d280fb05b2204449483c110da0d8c26e83bd093e125c497892d0dfa043c1c98313063e0a74446846912721a5c48543a581f614ec43684dd06c60ef416c881100661a7417284a3093e125c492892f125a043c1d28313063e223423489390d2e141c298848f091a1b8423983eb07fa0a741148af102610e9624f892f102224a41d2453b81f62044494892300661a7424f892f0a762c04083813902e605dc0a189f3084e1a5c21b86eb0a7114ee24f892f01f6204449480330d3a0e961cb8393072a1bac57f809681f723b407d886d01ba0b0c1b182eb0ec21f6c3f384dd0cca1a9c003867b0b9a15541e88589126215ac49a81ff04832b5444640fb81f6)))) (q (q (ReplayFast.packedGroup 6 0x152c111857e824b049409ec85310a21fec33d84a31652105c32e865f0cca198442688611086216c55d8507091614c4246864908c6044c1cf8b32824b04f45a484a711b62d544cf892b093a265c25689670956266434e81250dd6266c56a865d0cc22674283854307d616a429885bf109611743d14b5986aa0d644674b4996921f16253899e8baf175c20a87c496af209c4a68a38969304f45a484a712562d560af84ab13461b9c4cc46ff895a259a270c6ff09c12d4e0c1833696a3136c2ea869e969f0b5c3b446c38d8620225a5c449089a185a5a4c6850d3a0eb415683550de21bac25384ad093a259c4cb85070a62115c43d85cd0ba622ec4cd82070cb22d144ce8b478cc22b525a2c5430b52158a5a0c98312a220ac51c413d827a2cc259ec4710ca52ce632b86b296632c6c44c4b2f840e221258dc4a71079086633a8218827b04f458cc9a1094e217a07cc30301f20c1257fc077007d294630c85ef0b9520864c8801b002200643bb413d95fe24444298b1b1646267c0af80030b9a214c39989a30d66195451f899b11b607b4092892b163222ec2f285dd11b60b14410897905d20bb41ab80d1027a21d2092c1ed055a04b41a8876313ce1c343c08a51024a0eda58dcb1b164716944cf4b1b96362c860af89a28f4725e43d14b1b8dc612ac4cc4aff95fe129c590815f1635242e347868d10a200444854b1b96362182590c5a510b92c6e594825f082d2c663b189f9161f156c311867a827b05dc09e8b0e962f179458ac98d0036004400c801c95e32bc44624b0f80ea2b341e14b0d8cca232a526c23706ca2932584c1ed15452bfe2538afe92172144346868f12152bfe57f885c960706941d9472583ea1c9400d4aff968621843718b28804b08dc012823895eb039c07787748be7154437d87190be61e3a579c9cb0dc626d2578c5e113792bbe1e683cf0ca5155e1538289051a08dc2ab861892b719d42d4895a86d30a941b483b095d7178432a86b686ff1a240c2837e95d305fc0c086c089fb1a2427e837e95cb1a241be85f70d7d2b1e44b8ac695b717bc2bf473d841a1cf252bc35114ad2b1e008801b00321caa4b0c36d12c1173e3b983b2827b09bc3dd817702e6031409e801101e514fe2e7853f0ab52ac62f885cf0c310dfe1bf86c0954f0f6c2d48560812b025404682be95331f2c30c4a858d1a176435b4a8194be0ba23d1c0110f451d5e1b6875694d30d94530c5ef0db1253e494894e94af28c41b68a568e9300443a44a5794be0eca51ec77f146a014a50cc37506ee02224fdc53d0b1e156a4f9c5df0bb2254e46c895293d317042d849d991ee006c00880190ed1275e540861892c31a244a5495d8afa160c14e849292b70fac2a186f90afa0a7424982270b8207642b1495781aa037c4f8494b8cce17d435f48b3802222ca27dc4fb09fa28e2448c979129622424a3c011128d254e00d801900221d824a7c01b003200443b348d394521afa2dec90f0b79041e09981068eb3193424745bd9296234a125c48d091e0134238847300360f32004c5bd00121d64125494b8d66000c346868f0bca00424a3c01900361c8a4a1c13714d204124a0c3eb0afa24f6326848a924728d435f490b803600643ba48f187d6100a469c6b300061a3434785e51167006c00c8a468e93006c00c874891231acc001868d0d1e17943d1c01b0f4503e6108820f01f121964328353115921be3348302909719bc2ff857c905b26c42d0889c831b225444789fe819706340658118903b01d4139481b8552174451c47b18e3e1ec2409c5ff0a92172a367c5390d9e14c2121c2510486006a408c2e10e160062402c981095621423f1c7e313011ff623180ba8fe327644d2849d10ad1f96161858505d6279c3b547e3893225f23efc2e105be10823eec26b04d200fa3edc2c705921bea3ecc65f0ebe088c39a47af8d361ebc1a447d782760e541a547d585b20e5c3e9c697068d0bee34b82fa857b0adc15e87b68fa3227c2e988a28f6f2a3c04b813b06951ed616f834c8b0b0b0c18245818b0219042c247af829210823d3c97904a2095400887a380321e2a3cac03700f501660bf8058803b20d400e477b90521dea3bbc8370eed1dd63fd87748ed3202c3b4476790221d9a3b0c8070ec11e2e41089468eb720943ad475590621d523a4c7fd0e911d0e41687428e6b20e439a472b90021caa391c8050e451c8640b87208efb195c2a04427903a109a38ec81b0e390f2e02683ca84571144115402f88a200ba213c813084d006e00d84268023004421340198032109a00ec95b00391dee4a7801c8eef257400e4775909600723b4c8f100391d9e491801c8ec3234c00e475b929600723aac95700391d26437801c8e87254c00e473592c20072395c89100391c8e459801c8e4324f400e471d92820072210c42100390f2e1e5801c879b0f3400e4419883200721e4c3c900390f3e1e7801c8de71df4379471b8efa1cd220ac7af082900263d780088e0b1f643a445058fbe14122a8c7df0aa11c0e3c587548e031f943bb44b78f6a12da061c7b5018502963da80a48def1f4c3e846338fae18ca1e3c7b7078d12de3d384b6882b1e5420a40c38e46030a052c7210149022638d808880131c0400446f38e0a002202cc44900b11bb62d48af481f3010c07c415585b20552040c4550101) (q (ReplayFast.packedGroup 6 0x304e59e877f0f0228d453d81031382304633f894a8d4b0d7c35387ed14460ba416186a511fd303e47282ad110d0c360c783a50522025c0588131061a032a606c89d055a26d25cec5db173909c61288015001e0abc16f807900ea006c54787070a9a1ed434c818f02aa0ea4561829f04e2172a5eac5e50bba006a5cec5e30035164e1af8bd48b1f0a44606458b8b16163c4dd85931379163e2c7859d1385162e44f88a30b16228237ac2c3173a1bd2606c2bd0751302e3da801a9813174c2af4c0783b2077c110881d0f6d3016358843f0d65300e31086a098030dec4374ad793ce281c0ab82ea8fb7036c3ed44fb8bc21a3c35b42af82861a6c3ef8ad6854f0abc15384fa97ff16945fec7bd0ab6188c56a47d3870e1f4a5fdc3830695275e2fa89d697f3008447c425b84b61ed25fbc14302e52d3e16a8b4e97eb00cc47c4bf391fa2fc624f88f88f6b1a643da4bef90862fb625388f897b7093c1394bb78d36050c1a44afb8a0e1bee2398afa83d727041b988fe83cf07ac0f386fa848b09140d44a9185be152c0f88a90973b1c443e04b7d8cd22df256dc20d15b52d7e3268b5e84d3023c1344149802605225b2c54d16c917b622884550b0117a62f4841d0bd917ee1588b9c84d3013413445f38cea17ea2f8c44d0be5155e2ce8556804f0d7c013453b889a17c2107c045041d107e20f853a89f7112c27d41038b26040a0c6c7ff0319090e16f8242973f16ac5cf4a7586b629d25cac65517292dde2d48bb682931a6c0a44b6585be2dda58bc2d716c92a9e2a18aa68fb31f643c84af58cf22f6a542c65515092bb60758af4928f177458b48138d26204a425c549109522e645c89469167243c45947958d322bb221ec43d0f2900be026802e8ffb01d43fe4beb8b260ab411b4be9849e0d1a441c1c50376220a5f3c2370ea71d4c1744be584aa0d325e4c35106ce1f9252cc5dd0d6127be52c8a928f5f1a141b38bc8804f174c013448988661192134c5b1005e118c29b852f037e27ba038c5dd00050036038800d007a00c41308269069202ec222815d029509762448402829305241708017001a10943d7825d0699190632086350ac52f8e10f867717112f862d78560971316ac5c4422b809a08aa5efc65109152f762a5821b0afd2f6e239811109292f6609f817496e31a5c1cb86d8945b174c5b88bd0869f17241a74a278ba6135430c8a270d3d17ee1f58389145a122a1bac66706ea17ec35f481b8cfe174c40d4bd788760fa25eac5d30f522f425e9c3eb080d097614b825c97a3174c5e7c53d0b16156a5e6c45508a61b5a5e5c5030d2a1b6a5e4c2cb06aa1bd417386a2978f135435142db85b60f2a5e2c9a510ae12944cc4bc381ba035c4294bbf86c60d7449b4b9f8a86080c0f983cb0b0521ce16983488e9321cc3a44b3d86be0bbe15683b0830f061c1774aed8d221a6c4104ac3852e0a6c0f1491f8d2a19c459e479388a2114c22a867115da1252221c4430f250b8e00d80190022109c1718aee89a7134c5cf446d88da18a448c446d92222efc236888b0b42127c24b84a7122a244c42283eb154a19ec475865f021e2b0c48f446d922211b45df85ad178619743318665122623ac1f5821f0e26160a5e1c67b0b32246a5e0c20d048d2efe48684a312211c16382808881a7034c1754bbd8a8619542b04bb9837a2ee25a4c5a51692087c4454bb1921e139c5d8423f847e10125ddc6f912252d262d1859916912ee60d78096976f150c37c8b6b07112ed601b843d07c92ece32a86b2976313bc4594baf821e2b0a5d6c6611757165c33d4ba985860ba240dc58b17491ea63d4809e84230ac42ea881a841f084410789fe974f10cc1f241938a0e122c246864908e604540c986da95332a6435f4b7b8ba62dea5d2c94b0bea2a62119c2c30f12288c38882330761234e33485830afa08342f788d315252e8e5038750974328d44a54b9f8d061a8a119c30304660ba25cdc67f0ed61db450387f50d46146454641038ba607b408147bf8f7e1a9a013c1ed0abe009c5b8437786ea0ddc51c45d18ba22e6a5cec2a9103628e45cdc6810d4117c62fb85f114711c4e32686410e252e6604f8373141d2e5e16d867704460c4a5cac6b70c8e158a5c9c43907d12e462a4865293f707b44fd4b8f94be0baa5c6ca2912952e2e0fb820913b92e262a18582970f23ac3428904970b0d7c1aa88cc970718ec2454b8196fe1ddc1d1c2df07452dfe170813f06912df6161837306092dee4eb855883c31914327857d0b0e16b40f082268a7714cc29c850b0a752de631586be96ef096c0f142cd859a0b3c2a84a378d3e1a0434187968f9728dc35346178d7a1f2c30b4b758c061b625b9ca270c312dc64fc87e90d412dbe2e981ed0d422db650a82e896d70a74113471b866e030409bc335066e16ec09b871b0f2d2da6105872296cf04442398aa896cb039c17b4a2f855a28ba5b1c49712252d8623a82d70ca52d7e31d8560824b04942d2899f024a16944064b5792fe2d5a4d2c96b07d626925aec9bd12e2270c32c820716892d6e27f86c09693245c37c890c827b13e45464125827a049425384ab133219ec24e865f0a66265c28389a286d70dac5a483b296ab03bc073878a969305ec19b4b3392e226ac37c89c286f30b2c1bc4125824a11b448842a5854a0dd41d84abb8cee) (ReplayFast.packedGroup 6 0xa40c641179522005400782af04a209c460a8a4504a2005400782af04e230543ea8117137a2d0c4e0411784a2005400782af04e230543ea81171396197c61341178d9e1a7400a800f055e09441388c1505be152c11181e303ea19dc08b826d0cb604a409382a303ca1f541c280170f56174c2ce801b0e9e2aec2c383f707d60fec2228477099a194c33e869f17fa1f9a094c251002a003c1578271182a0b7c2a5822303c607d43ea8a9111c227ec443412784a21f5c00a811705be152c11181e304da0a8c00782af04e230540fa81e50cee1f541c28a910d9e1a74375865b0b662aec2c182930e9e051411582bf16422c0405c865306ca121429b8129067e0f9c2e987ab024d0f9e4cf8935136a1354617433f9336127c4d8412991c2239444388e90b3a19fc1f3411785be09442a5822303c607d43ea83851522005400782af04e2305413c8117025208ac2d98abb01022c8414f8b97021e0cba094c11704a209c400a800f055e152c1118a91182a19dc2d98582824f227c44c888d1146229c449835f0f52166a08bc015001e0abc12882df0a96088c0f181f5152209c413c86770faa0e14367869d182a196c08b83eb0b0e02043248729065d045e09383ff05be09442a5822303c607d433b87d704e2005400782af002e11dc329811707260cfc04b8175036e03ca08bc017172e04a408b43ff84a2005400782af144a0574605412784a209c413c86770446152c367869d002a003c1578127144a120c00d86990b82055455d85870c7e0ffc3fe463f802a003c157825104e230545488127144a006c13c85c10b662aea316c0670ff9049e00a800f055e094416f854b0446078c0fa8a9104e209e433b87d70faa305400b817302ee03cc0938393067e025c0408abb0b0e04bc2d983fb0175049e0938b96870b09c41288015001e0abc00b82bd04e607d41c2862d07020c7412180f3144a05da316c25104e200543678a91057a09cc0fa8385075a18b444c8021110d18b631682df04a209c400a800f055e305436782bd04e607d41c287d3075a18fc47088e911961674334867a8c7f00540708bf88c5b005400782af04a22a441388c15096f228c48180e18e122a92015c0e1058616740688177099a09cc0f282790b9a1a7c61987e70ed61f343f987bd1696302461083c50056188c61f80f9060a218405e86c1030a083a070c2c30b3a03440b6813302ee133413981e504f217340a7811b0d3e30cc3f387eb0ed61f343de8b4b181230841e2802b0c4618b461f86c3060a02f407086f3041e0f540c284b70f2d14fe44c85a11335144655288f8890728942784385802a003c1578251057a2a441388c15180e0b7c1c287d30d9e07040dc8bb90a220e0c15083a3048617bc324863f0cfa10a449087f1090614fc5e2848a8a7f14fc44c84a1107914fe13981e504f217344ab87f910b2218442988490b3a1354513869f0fc21f9c51a87bd0a7e308415386230d7927ee61488e892af12844d18c2913352486582899e901f1674128835f18260d941d1867d0d422dbc3f3862f0f7a30821f3c8db0ba6003c46a83e70b36006c3de86990f9e29423d5c7d50b3a174c34c8b010b960d942f78c350c3219fc3e68a9914f62b7a2c7c25104e209e400a800f055e006c12188130b1d1a062ce85d30cfa189c3418681068e156c1b287c11826288c495880f124e2484476895716110f9e46d85d307ce2354222859b099a1eaa4ebc59d13ae27ea620c43f02e530fe317862306052c8634c869709251d3e14984928bf317e43a78b268d9f005400782af0d9e2c845ea89c896431b3c128801504e209ec0f8800f055e3054451870918761f540af89ca8d9f005400782af04a209c460a82df16421a5c3ea834707361e843678c2b113d1b3e00a8b2105be094434b83470e0e09c43ea800f055e30b45ea8279074a02e42cc8aa511f2127c47e84ed0d9d30b62cc8c2c942309e413985cd03ca187c11d845714212c8600a800f055e09441388c15187e311c2d28b21188e169400a800f055e09441388c15188a07d413681f103ba310416f8c49139a1ce41a383a505220afc05880b918960fa400d85cb07de23c624b89af094623c44ba4c4b801e005c27786b702ee111431d80f307ce125c4d786c90cf531265a18c47802a003c157825104e2305462281f1113e310c4534c45802a003c157825104e2305413d8bd5137e2734621c59902bd310600a800f055e09441388c15057a30fe54b827917aa26fc4e68c29114930f638489cb0faa30ee552890298732a944654c37954a23b261ac9c1182624e2619c9e7140e2c2434f8c3181a213340bb4c2f91ca272c1af867f14160ec2616caa5120930ae59a88fe985316840af4c2795aa19ec2d089bc984b0d7c4764271802a003c157807904e2090a548c21b1521291644f88a30b32057c45387d514891e8600a8a9705761e82610c27904e617340f2855a968f30845a388e2984307b46104c1f982a307a611cbad138530865a389ba983f30741cb858b148a162c5d68aa5120130762c58c1a98272cf45ff8782974b2e9449c8c1311d1306e3af867a974b19fc4a58ba50fe60ab453d8bd11261164e443889f114a228c45388a10b26223260cc9330207233c49888ed0dea040a60bc9bb11c62c24480481b913e228c453881b114130560fb8b9d04f5))) (q (q (ReplayFast.packedGroup 6 0xabc1288271182a0e8c1a5869702761e844468889114e0dcc015827303ca07d42c9402b8546206a013c015004e003c157825104e23054118858b1875009e118825104e20b7c01381f504e600ac0f18639067d00ae147822c804f005400782af04a209c460a8b47002a003c157825104e23054367802704f2173401582ad0206203c1af88ff1376084c161875317d500ae118858b126224cc4768c19179e14f4109866b06ca1ee41d187c30d2e15cc2fa8938804f005400782af04a209c460a86cf0546040c01583a30d2e009c49889331272174c4eb40278d9e0054138800f055e094460a82a302060b7c0e7802680570a8c0818365074a30641af8b3d0f02279c50382e905e230c40ab40258d9e005400782af04a209c460a801b048615343da869906ca04ec3d0802504f609e42e581e503ea0a8c15e82910bde00ac07c858b07de1f54153819d18310a9e4e18903137a17e4472419d82060d7c59e87810f0a279c37b82e90c320b0c2e988fe8207238447188cb0ba61cda07cc02504a2005400782af00361ed409d81170b1d00ae1288015001e0abc00d87b5027609c40128279057a09ec0fa87a10a9a090c3678c15111a228c0c28127110d00961388251002a003c157801b0f6a04ec3d0824306ca1b3c60a82df004a0674015889f111a0af43e9838504e6229c45081e501f100ae1388251002a00ac0fa8273057a0b7c1288015001e0abc00d854d005607d40f18243004a06741858b3511d900ae1388251002a003c157801b0f6a04ec3d08025033a0a9c60a810300550a9e00a800f055e09441388c150b1616741c289308207079413982bd126207b4467402b833a00942e68015001e0abc12183650d9e09441388c150056233c0938933174a1f54081402b833a005400782af00361734138825104860d942da86cf182a0b7c0e782bd0fa60e141c0802b151d0a2e480890701f32f4433f8ba10f7100ae01588e111fe26ec4e08b270cfe2e32015c1bd013200ac5e78c210abe261c48088e3133a255441789c70c5e188c31383d707aa0f4c4b78c330ed61d443e687f301f22844360885b054e18b44d9402b8f7228d401588e3182223a2015c7c114461ee412e8901138e305c33f802a84bb28d45008b271822241a0cec025002a003c157801b0b9a09c412887b502761e841218365182a26f449a88a3057a0e141c082730b16270c48181e503ea14f447286f50ab5009600a800f055e006c2e6827104a21ed409d87a10a9a305416f8025137a228c0ce870904ba07d413981e30546083411b875114f62c3a12ec015001e0abc1288271182a1c244728c3d024e1aec60d419d802a003c157825104e2079416f801b0a9a1ed409d87a103c60094451819d0446308a0cec25104e2005400782af00361ed409d87a1182a12dc012c015001e0abc00d827104a21ed409d87a10486153460a86cf004a227c0c28117077a22220c2c89f114206140f281f517a2221c3e0835f144628b431582e8830b0d9412882df04e6078c56182a3045a1f5440d40b9937607b44714025804a005400782af003609c412887b502761e8460f8242804b005400782af04860d941fd8025051602e2061c3090c4a0c0205cc01505be094434b83470e0e0d34337800f055e09c460a8bd7024e045c1c28a9111f2232c0fa8273016a02c405c80c305ee18ec19684a302620c34479825d1615030e0758ae0804b049c08b83851522152c138825105be009408f81f50186232a08fc27303c60a3c15f40c387f6049c0fa80c2804b003c00a82af04a209c436783fb024e045c1c28a9105be023c04683a90746090c1a5867d085210fc21b8133004a09cc0fa88cb018723a43348a6e804b02642a581cf04da02d40f18177041a009409488ca804b174c156859d029e06143b5876f0ee228043b68a070e1a1bdc3bf87f50d3e08e4012861f0c320ed428f8041023e030c55886690bee1b0457484f9095e14c45ab40c381a223a44af89a301d61344430819d0be20b3c23780c2823f047c0be81a90e7e1c541f9805a830b061409488da830b061433483fe830b30fc2e982ad0b3a0c0c184804307fe2a640c282cd089a17dc1e2841311a20e2c2ac80eb0f5a1ee44248a3501fa12845ad43ff825223a2166c043055a2a6422685f7030a14ec38c871f09a20b3451b8ba3004906160be8185076a1dcc54643fb822e005400782af04a209c460a80e111fd0cfe529812981d60cb2093c117070a152c3678015001e0abc1288271182a0b7c093833f03ca07b413d893111fe17341af82c302520d940f5869707450cfe0e782df04a2005400782af04e230543678385022e049c013833e87cf1d8c4f689f90fce17f2013c709154a240c47f835f004e174c3528bff085a1f9c34086a0867f005400782af04a209c460a83851262049c49a811711da0a2e2ce8aa4828b00cc4954127870a2a4408b8015001e0abc1288271182a1b3c44c888d11120b0c1af8a910ffe223c44a854b04a20b7c0e780150fa2228c09388a70d2e0d1c1b28707013204a40f282e90eba27b450087830fce0ec41d986a10d4e174460182a90d06136c2c2817d147104a613981e3054608341d8877f0f0228045038c030605049e161835f0cfe0dcc3348b99013e1f843f68a01146a1e245118b7d06061afc57483b113ee0ba405e828b0562) (ReplayFast.packedGroup 6 0x1e8c524844315dd035e25684a712ce129c33186610236267c06b89a1132e064c4ce455f8cc626aa1f3c3e705d1107e331899683271b8c3458a9d0a0e14541f58b3b032601241ce88750abe107a316c4ab094e26622fec8f910ea22ec48884ef09ce1e9c3ea45f980361c822fac35f06a2114448e873905b2194a2f8c4cd01a22aba2f6c351111516d62d385a512e116ce32f859b894e268a2b9c57312e5164e310874a883f11bc20f458f932e19b447c4573894a26822afc99909da21d2134c04d0a0e2a7436b8269073d15362dd85d68a7b1d8c4f686f70f06187453483b0817f18845394027817e009a012c0bf004914ee05f8bd48a3f02fc5ce4519817e1b3a0c3c0bf030d0b8e05f82e28a2702fc5dc44f7817e1c92008c0bf0021006605f801889bf02fc40844d5817e1eea125c0bf04950af605f82bc803702fc00d43a5817e0e921cfc0bf073d130e05f8706896f02fc56644a1817e29e2242c0bf0c85120e05f86fc88fb02fc50b42ff817e0bfa0aac0bf02a911de05f8a8e812f02fc04b446f817e278222ac9fd05d1114e4e2835f1265018e03183dd17a511466128904889f222448188ff11f203641f744478bc609f201cc07904e6289401c8176888b2b2c45743e18bc60f82221c05f07ba117c20543e184120f842b5442d977e22041af886c8827296c4e643ff817e2c04408801115dd08562d683eb04290fee261865287e72a8417443ef8c4618940f6859d0ba627f41764037806e110c1f243b587be2ef2187c6f9061e2cea11dc6250ea608ea06bc62501ae0d745c78a2e87032bc44e442778c4a2a041db41f18c4218941af8b6e83d322ec575899a833f269c2f088bc833b2bc435b411786da067a05fc19d017e264408b865f0cca265447b86e303e1067e1a883b282af0d9c1d8413981ba28c208ac115092903ce2d1867a817f02fc4948157064e03ca07cc2b9004102fe07c80bf11ee04e44c283bd131903e609c8985131a0d54487859901f219ea0c2c615076104e609c865d033904e60ab813911ee02fc1af831711b104e609c8aa482af061444b4139931a114422a85890b2213dc4c440bf817e061418b8896817f061444b819f131202fc47b821f0bda16b44b284a312f102fe46c898d0272243c3428157130a174c35087ed14461e243f08257058a24fc40c844706ce1b144fb8ba906d60cdc15882a9005207a405f89fe82af067c4c488d9030a225c22884550b56150c2f681570afa083410f866f11ee26541b9827713dd067e543898c827304e44ca819f06e623dc4ca8381131226341c2c59102bd067e46c8139132a19fc4c68185112e067c2e7894b13120e0447b8669173227bc2e9820d076a26121c0c1850702225a0cfc8d9027209dc47b89950cfe26340c28897070a174c0cf89850ade1f8451a894b1312087c1dac5ab0bd90e1633f898d030a225c0ee87e1146a252c4c48381843e17b40d3c58902bd067e0cc8995131a24fc40c84470baa0e040cf81a70a32133c108853b147a0ec21c0c3ad070109de0cc83ad04ee0e064c0869d089e114c375853684ef26543348b9b04ed04e62298455027223dc332819d931a061444b867b0b12168c0ce896484ef2a4c106898d0cf616242c88276867f1754353430d81de0c2603b81748603175426f86a681f3114c22a865f0cca03e44ca42cf8cb21e62166c7db05e1061616688f7030a2144167897d092e25e2167c45108a61c5a166c66515aa2632157c07701d205da153c1e70f1d077e0ef82268517165c55241578cc2055c13bc5ed131109c6276800284bb0d74581405b80b61c5404441f183e22012121c659040e294a116c93d0b0d084e1658c0083e3114422981f0822f114422984550cba197c33086650cc626544c488f712fa1b7408b87930c8e0c442c341938ce2064a0f8c7170fc507761af809e82af19843328156833b2a2c03580f2830b129c4bc41579312087c47b412f85a622ca094c2c306e621ba093c54311a5045e3398bcc81f304e447b40f3942625e2015c4671412027a013c4ef09ce006a012c027024e045c1c28a910a96009400a800f055e09441388c1505be00ac07980f8823f1c2445140f991c21684443402b804e045c1c28a910a960094138825105be00ac079c1f504e609ec08f843f016a04a40bb402b804e049c08b8c38804f005400782af04a209c460a80270faa1f5c3d08c1c804f009420e86cf002a003c157825104e2305416f8017004e0af43e98a9704f209cc51285cd086e07940fa851301f20d9454781bd017605dc06880f300ce00ac481828b11fd00ae015858b025e23844de89bb05860bb412e875c825f04bc47288e311d217d45e7866b0cfe248c3dc412f96121d743b18a0113f22c9c2af899d07a625ba07cc25104e2005415e827303ea07640128279086e2894007801705421edc5dc80bb02ee04bc079402b914e227c44c88a11112228c443867f0cce14f45e782c30f721f043de827714461f9c34f847d1545009e01286cf002a003c157825104e23054013802b01f20e940ab81f10f4209ec09d8c4082af00540158271001e0abc1288c150d9e009401380f9074a222444680f905460d9412888a3030a077413d843f02ee03440ab8129110d055e1af83b10207297c4fb40f984a22a5c139888d03ba0614451402b804e1b3c34e8015001e)) (q (ReplayFast.packedGroup 6 0x22fc48a839705b214643f7875102aa1dea1ffc35d026909a61f48269133626840f8899e84d315541f4832f0cca0ffc47c89990826043c033868b0c4618941f5872916761c4c384863b133607b4174876313f2156c2e686b100ce1974365899f0b0e083413443ff8aaa19944cc88f90cba197c3328067065e0d741a884130d161a7439486510c7611c42fe859f10ea22ec35b83970a3217943f783fe87d30fa43328b3707d22c94352832e8d93043c1f5872916ce16a437c8b3b109611c402582250446143c1e6809708860042352c067093e1f2408783eb0e5216a437c8b3b109611c4025850f0d4a1dbc3b844a58d9e10b42228837072e2e040aac155083f03a402e81b702610fa61978665083e23e44cc83e90c761ca420943e98cca23e403383e9082712a44b343e987d61ca42d486f91096088c202432f84620b9419743b581ae0c2e594885280cf197c06b879110c2104c033865f01ae218433189af0f22043c41c865d0f26120c4418225061627042d081ed0046268c1e989750d920fac32686510b0e0a7c189430b8cbe035c43080670f261e4441c8483044a198c4d786f90e75019e3c8865f01ae218418e865f139612941da865f0f26035c4308663135e1e4408788390cba268c25189750d920fac59d864d032a019c185858680cf0a7c04b849300ce118c20e8131080600ec1f443b5894a0d9432f80d710c21e441da8413863e229a1dac65f1272188431283b508262734177878113ce281c17586a308fe268a3c9c65f0f2626e2252c65f01ae21843c8831f114e1e4432f80d710c2198c4d7810f172e24e441c86250cba0ab42d284a5138207b44d184a312ea1b245b38651079a0c4c030820d0262034458344a58f22197c06b88610cc626bc0878b970f2626e439d865f01ae218433189af0f22043c41c86c916ce2cec1e689a30a120f7c03084a511e10ed632f83b48f27197c3b9c49f13450ed61da873b8e76268a3b8c5a907d60f6c20347318d261cc23b7c5430b521be41c48067053a025a3a9ca050d411d4634b8b7e8e9f03a457f473f8caa07fc55b473980321dd239bc36f05520ec2392c3df08e60f3238cc1b7012d1c562668a0a8be3004400c801b0e85155e12a8812851318845e342698c4a07b4156859d17cd08ee2b483f70ac506a60dd86210c4a118c03385310be229c20bfc10f0a0e1234247864904d1026e2418ae680b71674156823b0046189417489ed0f061d8c37b870d01ae09dc177809b02fe155c02d405786be0ab406b86210c4a0ba411d82770ec627b402b870d0f061f9c11b8b3d0d421744144817f0baa0e2c51c874109a606a2383c2230b05008e311862500451bfe033809688cb2dcc35040b38c42115c059887b08ca173421985688d7b038c3b340d781ae19841f740d781ae19945f6462d8d161b8c36b45b3882e265a06bc0d7043e18b432e85b30d7a141c37a86fd894e1bfa37ac5ad07d624f42c146d38bfe15242c346cf85ca1b3c5ac835f12111b3e36789368a6b14d41ae835110d517d617286470c6e192434586970bea24dc5ac89088d9f0d4448e463f86a2291a2cfc92b06a224422b9c4e709de276229ac90906ae21b2230c5d90ad1113e330866313510bb60c989bd0b3e25c216dc39705b20c4a0c9c5a30b3225b206cc2dd05b5035e32f80d701b2229c3318665113622241c682ed0dce141c54e86490c7e064a176c0d90956227206cc0d7075a18b417684610b66036433280330dea0eb401986e70c42189420f8a9d0d2e266c488835916de267a06cc0d70b66118417680d9071a199422740d98cc203641f7c4a71339036631680d70b661b9c176846101b22a7432585070dba199432f8605089e1fbc23e825e81b3198c4d3899701b20fbc2af446185da18b406b83ad0b661b9c33285730d261a5436786d3071a0e441c7880b13b2025c23e846111f200cc29a46cf8b6615cc34a86930c6e192c332866105da18b406b83ad0cbe197435e86cf00661e8c4ce88f90fde1b9c28386dd0c0a11f438c85368d9f035c31685b30d7a15cc34a86930c6e192c33286610cbe197425386e70a0e1b744ce88f90f4618143f7871908fa14d235ec663094e265a2b9c0d70c5a16cc25386fc894b1be42318225012d0bb631680d70cba1b3c2d986e70cc2198c33282ed120a27144d6838d0a0e2a743248b0b0ae50bb633286e70d160bb42838a9d071a0e441c788f91016129423e809715ce23ca176c68b0cc61b9c3118625134e1c540f685a109d2265c06c82ed0ec627e435e855a8d9f1b3c25387068e33118421b8433012e2b04089857906251c5637386630cc2197458f89a9071a2a7c5e585ff0de519ae32a84e90cd51c1e37e868b13411bf63738665083e2a7437ac38d11f11bce008801900361d6a367c65f139a1ba43998a6311910ed63af85430cc626bc3c8865d0b521be41f58b6712ba1f642ec83b48d7b173400146a58032004400d877a880b1be402583eb0b52150c2388473079a1e8c1ef8aa7086e159c01884048d03006400d866d80221d52335c5df1569196e2a3865281af035c321c4a7113118fe331889b0cba28342454193895a224a06bc4a7125612b425389670b6618b406b84a70cca198420f899f0cba07c44ce850707d62cec24585bf009223e44cd86510c76192423981130b521be442582250446) (ReplayFast.packedGroup 6 0x13c35f84f90bde08b2184c0e906110f4e03083d2894b19145ef40cf81c6033a250c6570b52150c55e447d86c211f2241c0dd13ed11f6507856e8087010c02280c288ab00ec5f8423386be08ca227c0e90d79033e170810b019d06260c483a884bf050c12f41d98b0615f40ec8b6a883f178419740cf88e6033a1fac49f13710fa6074813087a70f7c104874e80770c7c01d41e78932127c4cb41958c56189c22a403b87a6079c4d989990cee20a43e48b2516ce0fac394810f094212340ca818b172e0f340308131007629b420342498492078a1ebc41f012d02263c48a2301110f4e17e849f059b2c8c33d423b82760b320f3c3d3175a2272044c35d0112034e0f382c901a502261528089076608ec1db427186a609c21e9c49f175a22621dacbad110d0eae28d83b2873b1e5417f41ad835a1c62197c6910d610aae1d883b305560912166c1ad02d9011e02386fe84ef004c09f8b1d012d09c629a88cc84bf139c0b8424b81d21d8211dc2ab143102260cd81a30111079e0f382cd05d108de03b878a8453221c1af88a483e32b4445441a98c7e1d820cfc6ef0d6105fe5c286cf11cd05562f688868283038c0748776824b038c074878a821319dc1128393062503d65a9871a81af152c38340238cba035c33086650046113c3af885b1202043c07a89b30a0e1234017809b02fe1b9c011866101ea26cc3af865d01ae216c22786651202043c283848d009a00bc04d89c3138a123c4ce86490c76194432686210c4a24cc22981d310fa06a41cf831f0dc20c4c450829d03e216c411489bb0b82076411d409b8a0e043c2478649091a0134371862d153a0a7c04d839e81eb008c3308067893e2672011c66501ea19740338b1f01ae210c01188890282042207ac155063e035c32e8155043e049407a80670a0e1bd40cbc84d0946214a0aac1250046019c33180d7107a226c08785071676224c2518898819f04fc06740f58046198c06b80f510a9049609286650cba019c58f80231112035c421814111e612a447e414187d601ac2d684691096102421989d90a1a1572092c3b500460c7c44e8023063e0bf207ac31f113501c639f883e8047049407a802300ce01c41d6866501ae2c7c4218905038a2fd41d541258046019c06b865f0cc601c407a831d0dce0e341d6823110aa217c2838a9d0dba192c34b86050fde11f44298033024903d6011806700e21b9c33280d70cba03d458f88430a0e071431685370a6617fc21a84e313b103d6011807100ce1a2c373866301ae0e3454e831d10a901c63328bf3076a0c74011405b8076159a02cc01100361ce2011c0670cca198c1978155004624b44768507021e2cec02bc925094624aa011c155065e019c332865f0cba008c02c805b00e2015c48288ff03e2240a02bc06700b2141c28a810f14fa2cec328805703da266c251896c80e3197432f866500ce0cbc011815500b2016c1188071115603d4084c8f3094623e207ac3eb16ee03d42df851e81eb141c1f585a90b7e122c4258b5f07b62762038c5430cba019c02c8afb0a0e145408786c914fa1234328863b0c92013402b81e50166120c0cb836500e203d417789e281eb1884312878113ce281c175847f09461a8c4b940718b6a0b9431089a1133e0ab459e871500e102ce302839d0dc101c603886210a62115c059887b0262173407a803b0ad101c631081bb0a62115c059887b026217340748ba70ad1015e312865d05d2015c3b189ed0e1a1e0c2da84a312e20ab452682ee80af16d44d08977128a207c4b38057133d016e228810f0949016633189ad00b2269c0f889aa80b3198c3108625132e074c43b835f00ce01640f288bd05122c7c331805b00e2139427586f280e32c7c02d85a90a8606ec331865d13560ab42d28071168a15ac31d83db07be1bcc281853107ea160c1118637099605043ad40718c4217342f1887b0de6115c281853080b716a42ff884b0bb62aec2b583df07f20f2c08480e314e10166310862503a60d7c28a86630cba0ba43b189ed0e1a1f9c35184db00b20a242a185a900b5016631282e913da1e0c3b186f70e1a198c41185ef13560ab42d282ef04ee016430e405b8afe08344d582ad0b4a08da011c155065e019c332865d0d161b8c01185070dae17fc302805b0092043c241825f09c613a44ec405b8a0e1b8c53e848d08e20134241825f09d200441254023865e05540388663104625ec4cb819f134e16840f6802307a60f5c02d855e833f019c371868b0cc6153c32a866b135609c40f2819f168a0a26251896884e3169415680670cc6189432e82e904ee27b429e81990f06115c177853706ca140c39886f280e3019c371868b0cca19741ae835100e2141c36b85ff0c0a09c440588690ae6120c29942718d161b8c54e850706a20d74087839714fa2b44304863b0b7901c637186630cba2c7c43b88bd122613b4038839704e22f2c2f286f284d3127c495415582aa24ac515815587d21994312826902aa17d447f88fd08a224140f68b6d051117d60aa82690aaa0fa419780670cca197c31086250cba043c252849f136e26c45b789b4894b17d41af84a482ab09a42aa83e9065e19940aa8b3687ff0d1c1a4824f0276025a0aac23102aa127c416897f104e26c40f6802307a60f5c02d89b482ab043c033868b0d3a197c1a883ff093e))))) (q (q (q (ReplayFast.packedGroup 6 0x1bfa0c6c25b0a2a05ac133867f0ff2213c152884506aa063438686a0854b007c0b5826710762104169867b0b1216442cc85a310b6216442685430cb208045a282f70ace2bb41ed821b15222d942f542678cfe0d8435287e10fda28d43c486bf076208ce308867a82d7007c1b9867b0b2216640678843064a232a067c31f013f128c42d841715f2213200fc16b094e08cc04f86bb075a1bac00f89591316228c41986c906be096c28a82a5019e15bc33d891b09b6134423f85a1058a28c413382aa84671aec1d686eb013e007c1b6891b094e033e35d83ad0dd6027c00f898b12b2228c119890310661b2443f825b10ba19ec08f85970b6a169c24b89c313562ccc06783eb021e012c1118225003a2d341eb401f86be096c28a860f15aa1ffc44a801f0e26129c0c6471386be19fc0ee870d8a520ec430a867a8a5314a43bf460f894e0db456a888b06e6222416c836504b620f4442867b0b2216642d188a1113e224c386886303762c045db860f15a62b1a386c67f0d4a125c3f08a35113618c608786ec813f027c0b5c8a501cf2b544e4409f8c621c3447289c3094e228c12d8c270cb2027c1b080e710fd027e42e88a3184e196438985430cfe096c38a86a5013e21fc2e680eb0cf616242da84970ac605ac5608b131356082c5bb8b6707911c5633f87e1146a1afc33d84970bde16242da838913551c4e1b9831912051c3625386310d762b54443883d11422afc383c659092e128c44d88930632256a073c355118a039c48d4631949617e2145c28b120517e65d688a2890b1784242873e8bef178c2ed89528903177c45c447d803200442fc433d89c60162178c33d02d906060c0824481cf0b4c01280e6854b1f843f68a350f120a9454642c7866a074e0eb8216831b19fc3f087ed146a1e2435f8a8d07620ecc2fb81810562091200fc35f0cfe037426e81d30d4a11f456b8631058e0b243f687e70346066c3c08a23003e0ec41788481055200b40c646ff804a05dc0b88077027e1d8237ac13f0bda05c2073c0e714a6081400e8013027e17b45ec817100f201d417f869b0a9917b627284eb0a9b17b434c8018855719fc19a854d013d0a9615283b303020aaa364c67f01121fb435246bd8cea2502125c0e304951a961b08a1c8c131344351459f88c6025a12dc6bb075a167a0b0c16104b507e65008a3504262b6c35f416b83f21f1a013c16b09ce009c29d825304f517f60a18ac68b6f11cc088848e83b70a640ed451989de14622cfc03b1651154621f827c81cf039c077801c8a37242c2f2883e8a33177c35b45178d221aca13ac5dd04aa09d2259c4e717ed11862a2856287eb13bc185c5e50d6d08be348869d0a322bac2de84ef09ce17b43ba419f8cee087c51941279652266208bc4ab061500ee01d89a307ea00ee08b819f125e00ec47e8127136e26642aa822f08ab0c9446f422f8f9219fc1b9835f04ba28d454684f90a7a26cc1178aa484bb1d743f089f708fe15ba117c373140228d41178128833f045c01d88fd024e09740cf89b1077a26d20cfc6550b5e22fc39f85e10c8e067a1d5c20d0df1097608b87c91331072e2a2846080f7177412a860704ea0aec03d4117824e00ec08b849f11f224ac4d081cb06be0c9446d41cb8cfe0dcc0e586a30a2e14742e78a8c83971f843f68a350f120eac546418f87460d34561818f075105e616181d2822f049c1928127093e12a44b3806b093224ac22a8945103e236c08b83730236053c0d2835d04ba27bc3bf8781041a28044f38b7d175227dc55280f7017a079401481d101a216240988551048e1c9c05a810502f2072a08bc49f11b6049c254896700d61264495845506e6046c43a85b71222167c259875d0efe2a94096811702ae16240f2851b05462f0430445b7893e12a44b38555024e033c45d806b0d3a14643c5812503fa01dc01f860707ba1e8c27ec14309ce0c22259c3510d120b0c1b98a0104ae28d45be833709fa1b0406084b31285157e226844b00a512be15a8bda824f049c497803b11fa1af4352897f129a22744cc89b70466237c2aa89b7113a0a2c4d984af181a119c1b0835510f2157c48a44af86e61dfc51a8a8d09f214f43e442338cfe0dcc119835f0bfa1fb43fb86a3013e12bc33d8ad50d7e136c2db85a10bad1af609386a50aaa1954093803b11fa22744cc828b1366256c3e446a5905a19ea313c3470c4e0d32335c8b9150a2302328c1a506c20eca027caa907d6013a31fc3df0ad518b63b587f30b0a2a4c35f80f7041a17bc3a24627831e052a304c689042628a436045fd86e608cc3fb8a8c83131a4407182e1027e2dfc1a68255049e06240b6817100f2139c00c45ed85c204fc5f280188b7b1a4457584e709de01dc10486070021049e09382688ae70a041418b790605079e1ae80dd02060eca093c1e7024e0bf2116c6450ae5049e01d8127093e16f42f6822c8beb0b3c45d45ed8cb212a44ad89668a7b28d4500853c8b7b2eb44ce45738582194455683048abf196407580cf05a6090c17b81f916d114f61f58b3b009f03dc0274535840a0bda265ca930e7a014a093c55505fa132c22a8127093e08b2093cbad06e6127c25488db134226744b3867f0cea0fac2d4812689970bf401d849f0952259c5d6899d018608b629f867a818719544ad404f8cea030c182820d0c56) (q (ReplayFast.packedGroup 6 0xd60228035028e2b5411c81eb0efe280412b8a35092e0ef42518a4b0102244c48b890d1232067c33a85430a7a0fac46684f9099502061658689000a2b94040837f0e9a299c19b80c1020908e61a9819f04e107ae56a8147006a011406783b107661cdc0f5888b115a052c33d41eb83362b540a3804505961a2424b867b0b22184435f87f70e22108c0028337010203043a68a670209067e4228325111502061658689058e084a01ac045019e1aec01a877f0f02280451a89e7092e19ec25185a50b2216640a38081009e01ee06e807a809f210440388e111ba235444388e30df2013c234821b0e4902062cc85910b4a1624251869105a6195c0cf8417031a213442d88590402150c5a280810711067e0c7819f064a1c1a0cfc325113d063e19288a0828f19ec2d2809f028d01ee1ae89f6806b027c022803501ba0d741d883b305de066c03d87f7144627dc0a3c843033e222203dc2a905620d7406e809f04b61454022855f0cf6184402986bf0c561a1c175875d092e280427f86c30f6100d601a809f019e1aec1d68ad502be16442cc807b0272221a03dc6910cae0c9444288a1113e081c0c74035819e210432b82d3107e1a440a7809f04b61aec1d68ad5107a08e40fd82b514a600d40f586b70bca099402c834d068e051c1d440358c0e00d403d4139827222a20c7c2d314a60394076872b04a2152c0c74239819e1a4404f825b1086210441e883f03f609d40f58aeb039b0ef442c41818b560b220a5c5890b22166448c82c9122d041e5188107066d04e62c485910b320c3a04fc09f063e011411c81390efe28d40a5849702be1a244b084a30b12169436086bf1142224c44d815589f217bc35e4139847204e412d8515008a05540c08351029506061d883b305de0ac415488950ffe222c12281810d120b1436081cd06d5055611c809f008a0e4c1d8831915aa05521c9c319181d08e609c809f019e096c16c86910cf616942c885990b4608e443188011142227c4498395072606ec27686770caa150c04b8a8504ba194c2318ac7098214c2155c8dd11c62354119c10f167504e604f831f013e0aac2fe804502720ec43bf8a350cf6125c0a584a30b4a16442cc889b0d12224c4508631113d04e6156813911161d743448a3504661afa2fec31904e104e6156888b063204e4607418187660ec4050818080e3033c33d8071031916de33485b6801b106c00645ed8ba62ffa234c5ad08d109c61d6827089f7195427d45b78cea18b2006c08d001914f6334853c880b18ec202407b883a01ea2c2c0230fc9026e339809a80c716b4031456f80462f22294c1c315cd09c60a782708a331a441a440bf86c202fa059c673016513ee27384fa883f19c457d43ff804616121ebc02315a90e0632a841e822f145408b417f875a05fa0e5c6550395042616c810885b719cc16d43778cde1cc21a7c66f0da5035e33b80d6852b153c1c041df852a077a19ec2d1169d0aae33d80cf05560c7c038430f91c2238c164c5430e7d01c62c485910b32216c42c854300e10aae2c4869104b616942c885990b46228444f88930cee19542a1888515d617845318bbd0ac614941ef81f7092e1cac2db889a831b169441e4045819e096c1b2836d06e601140c6884311d621a434884ed037622ac5bf83a304970abc3b4418d831a0db40a5418d849601141b280cf04b61aec33d85890b22166418f82d90d2220ec42d818d10b213b45bf821f0cee02045cf8b9484970db4125814a84cf19ac460825d8caa1462125c25b019e0d9402282d90cf608e634885a50b32218c44f84ed0692195428c8a850bf9035606a82c905d501161b98045108608e40cfc80b04b619ec24b85890b46273c4ea88fb033e23ca11cc373167d01161b68045029719ec24b859112262d2448c4045813e0c7c0a783650295010602080450ffe0ab42d2823882970b64067869104b61aec33d84970b1216942c885990b46226c45086b9113e224c3948543061e0fac5b3838908e214244ae814b069d027e56a883d0cf616442cc809e83d713a419e41138092044c04b418583460eda067c4a7003f033c4e4801f10be096c52589c5030a241424b89ad106e19ec1de85890b4626fc4b9819f80d61be41f58409043a2d342cf41859496271433d84970b32168c4d689bf159225ca0b5c4971359033e25380cf02d623941af81eb0ade133433f86a510fe007c35d83ad0dd6096c42e81bb033e14cc27c8a8d146a09740c2419f819e21740cf801e83d7033c0b588e506be262c419867f003e08c43f087ed146a1e24253885d033e1afc1d883b30506028457482b2833f0dcc0c2c31f120505ae067880d064a007a067c67f02d60d7c067867b055606140ee40cf894e0dcc1b6836502d60d7c33f801f0d76033c47588f511de2024405819f03ba1a945a885d10ade292c2e685d310d222ac268890103d607fc1bb85ab0a8602642b1863d0c6e0ffa0cfc373003e033c421867f0fc228d433d84970b12168c4e789d511f623cc23486f90dda0f7c10d810b0ed1063642d819f10b1033e33d85910b32033a0b5c4a70cfe007c0b5818d0496099c33d82ab0d420616294818485571f843f68a350f120a9635f86110761099e1d6832502fd092e12d82670cf616242cc85a3064a201c43388a911c223540dd802500d60f4c1258a9b0bda) (ReplayFast.packedGroup 6 0xd54350815707660a0430a8235014205f415941cf86ce0b2c33287890e22108c0ab83b306060cd41b58281014208d438281d282670d5408d813311c6007c4e3818f11421a141658665130e255433d8497094626a44b78507083e270c4e989d103fe0f4c3aa81cf0a8e0b1c388822d04910b1e34287ed047a052c5a885d108f210541e38632831f199456a89c28267216c0dd85131186063c16b82d5098a1d5403b813302d9063e42d899d003e271c0c782c7083e1ad20c7c18f10b50b1e28982e50cca230c29e83fd058d14f626282f68a2703ac0e8413386ce0b2c03b813306aa1a1419b82570efe1f84342835502ae144c35044c5840a07d43aa4339866e0ce43504139828604e2248c5d30329123e2478172889f008c5364445894e007a1f7c69b0d321a02143c02301e5084e012839705b22c043a88bb70cd907461f7885a83231b3c2228025089e00940bb817100ee04fc3b3410b8a861cb201dc02308e2122c2df850d007502f62d7863e80a313140c8400988e6042c2484005850e00a41bd80050426014435f80bd03a200220c2c5d109a60c0451c85fb030914d63498b7487cf008c33188dc832b0f9c0ca862f0ea5144e1518b2a89ff03141a443838f1a1e720cfc19f10a5092616584230e220c0c19a820d04910ac631b863d07062fa2154c2b10552091226dc4d307620ecc0cd85fa8997095415e8278891f144c1278bfa86fb07d429d827c850f0df419a82870d7d11be467846180460ff2213c5e30bb600621bac1ff115d048e06280c7020d0486011867a823b1a4c5c8410382060484091858482070dd41d9811d02050fa62ed8460819f07f406743ab8ba6266a1d4c1ff03950e76266806f02b10e561b38a75141219421c9c23d142a27d21bfc1d103dd0dd61d98a0307fd0cfe0118a6e861f0d4448d40cf812e11bc15d80ce82eb05d4054817085e3251c46242c988e2143424742c79376196447142af8c7618d458542a58efe1e045008a07060a18ac3a542998ba61f2a145c2c3058a23aa144ca0f0d4104f609e82f6809f301435885c1009d09c62e482990b61013e2138019009d099e44084eb136d097e34586971239092e4bd824a84bb131451d40ef81de14d212dc65901de082c17b424b9292208c51c415589b60cfa0a5c6830c11042601a88c4820f1a645f2410582ea05c403c80750739030e5ec80790a9901f603e8325114a0d54445407d864a218c07582431109007e32f807d003e0972044c4a311a9007e03e801f033e00d4021808911ca0fc401a854f15e223140828b5c8113010c03e80350186246c344836d131620cc4ac824b0cbe2eb404489c30fee16a424b86bf0d8205544d540c3806a1aec0a58043033e007c03e865f0185041618c828a81870fc4118867b175a162424b89c3166626ac06183eb009608945a6859f021101f603e84a3020d01f6125801f033e00d402188331316228c03e891b06da1a244628181064a270c47280dd1462295c3ae89ed0346066c51a8783020a0ec203ec19f006a052c021801f114601ac2d786550a9e2bc446284850e7e07fc03e852b0a8e15142b584e909c6102400c83df0795092e32f824b04b609762da867a84b7092c021801f033e00d40a586bb10fe06ec1f88231175a125c4e18b331356030c1f58b67044608940878b4d003a011c1f4424b8946041c00f80350086153c0a58af1114616bc43f88c509da07fc5ca4239804a1d520fcc4a312e5073624b8288808708bc01a89bd0086007c614819f029600d432f887f114623140dd84ed0cf616244e982ed092e01ac4d583eb055e1aba021cc29033e00d4021835d11460c944724043839a07e4614819f006a228c19288e501ba27dc3ae89ed140228d43c1855f0086197c1d883b30346066c2b982b28467004c005877483f307e4117c99b0293197c0a441f986e607360e681eb806a240a0e6c19f006a0732084c1090465073632f867b063e047a0cfc03510b906260a4899a8297197c35d83ad0076096c4294109821e14241f58109008e10220a4c67b028f16644cf413d83f60cb209cc8c3004a15343aa410792ce00d44b8410592960dd415940cf80ea0bc440e40ab8cd207e204fc02516aa090a040c67f00461d744f38a35027a16da03ec6910d6d01c63488aea807b00f41e4401f8cbe007a01ac4a70069013e008801b15dd011632f80ce806b197c35d80cf008a027c56a807d006a1dfc5008257146a125c33d8147077a128c2c8807101560c940278129041a04141a88080820b246448b8bbb121902ae2518845082e2164426885b0756084a038c0ab113500d603e803504b6145402280cf026a13b403881bb0292051c192867b02720b0c0a5868906a2062439b81050fee1d7421181068297052c45641898d120d441524105946a157c500804307620ecc158810504890526067809f15aa1aec44484970cf60ef4251889b0b2202ae44f88930186228203ec1cd0d76096c067809f15aa1a441d681eb037613b433d85890b2216642d18189033e1a4446188c1116a099c12e806b04be12cc0a480e90e4607cc10d807d0156091a0c4c88503120094157872a83d700d409a41cd806a20ec0f580cf107e08bc0e641eb8d76096c067809f006a0eb44348843037613b44558189004a092a0cfc189004a2bac1578742820b05f4574862b0609))) (q (q (ReplayFast.packedGroup 6 0x5ec15440a58d0a073c00080a50fda1dac35189e708fe27d222cc659003d10ae0e9867a87b309542ed827a870710ac1ec838308b5102e2d7870e84c710e421a840a80170af426a82630276002a1d5c363075511561ac89ea804f009c07840ed840a03b2004c2fb0011049e22c88df08aa22740938b2d0cca0c6447e4455824e116422a42e9858a0d5c174458b8ce62dc222cc58b113a26644da84a710ae04842d185910b3211644d8459f88ee0d222c5c3d7136915560118a4a88b325ac4cc84970aaa11640f38469074e00241ef821b0ef5161e00b8251004a189a2c1c6b90625123e16f82e10039002e005848e8997002c26541ad801606b201ec00b007903e600580f8820b002c08241878016061a2c0c00b171515fe00587de89ab002c26a43c980160f221e7c00b079d108600584208afb002c54d457b801627721e6c00b07990af600582bc8833002c20c4021801600821d2c00b07490e7e005839e8987002c26144b7801612da179c00b05e50bfe00582fe88ef002c23b40978016025a2bcc10b04250eae26e86a68687002c2838ac50a5212da0aec3ab133d00360058435087e01dc09d815d09aa00e413e89e5049e0d0c1a0800d012d15de2ba8767064609c22bac78b006a00722b6c36313ed09c63ba84a70f15042e2b68270803f042c00f411d823a007a2b9c56d13d10abe157801e815702ac00f40818102007a2afc6bd003d155e5ee801e8a972f8c00f41818302007a0ecc1d9003d1286250801e8a9328cc00f45478aae007a202c405003d02ce059801e86ef0ddc00f434f869e007a06bc0d7003d11a6234801e80c7018c00f4215842a007a2a2cb3b003d086610c801e8a872a4400f453d8be6007a28ecb89003d144e5cf801e8a0b234c00f43898712007a270cbbd003d13165cb801e890b2ddc00f41e183c2007a23ccb67003d11664d2801e88a72a9c00f4423968a007a20fc813003d1056425801e87df256c00f43eb8c1a007a1e3c60b003d0ede53f801e80ff01fc00f43a78df2007a1cacaa9003d0886110801e844b089400f421d843a007a1b7c57b003d086e10d801e8447088c00f42fb87d6007a17bc579003d0b6e302801e858f17fc00f42398c02007a119c54b003d087e10f801e842f15dc00f42138cde007a0f3c675003d075e2d5801e83a316b400f41a98b52007a0c7c587003d054e2c0801e827315fc00f41338b06007a07dc57d003d02e62b689d2812715d400f40918a92007a045c543003d01362b680fa805f15b4017404b85a60bea024c6570d6100560ae834a8027166430e400b809a199400a800b00261e2c33d85890096012424b84a3104a205c03f801f0b2220d2026c80b0172013440580150016004c3c58015063a129c119404d81160cc440580930122012c00a800b0092004c3b3804d0d760e9c18982d1035204ca026c0150016004c39a880b009a1cbc414878b094e1fec24b8baf1049033e24f878a8117202c04980910116033c4ef4133888a1e2a067c0150126024404580cf0466129c52440cf8092012c16d8839063e20045a18834817319e4412849d0cee007c32e87fb063e2eac4004067818a014200fc153003e24cc0e888e3064e0bda00fc9c302a6238c163801f123204e44e2813303cd007e4618139138a019c4d981d103ae06ec1d6815311c6114c08d88310472009437a875500ee05dc11d84e509d6267400f83ef0022271c12a818f0a4a033c1a386450dc21704301827904f6025c15d8b8b0171063e0eb8067136607440dd8239004a1bd43aa807702ee13ac1d6815311c604e4229899d0236007c4e382131202139400882551062033c438827b1716274c55240cf83ae019c4d981d1037608e401286f50eaa01dc0bb84eb075a054c471813908a6267408d801f138e084c480823b10620e640c780cf1141075e4e1815311c60b1c0eb81e792020c7c0e841d7827227141d6815310fa238c229898712aa20bc0eb899d09ba037424181e715ae27b40cd87810fce085a0ebc13902a6238c1d6845306de1e044f381d686df0dbc1b88139138a054c47183ad08a6261c4aa882f030a1fb451181d78906267209cc15311c6075c09c887d06ba0e5209cc8c303a2019c4d981bb09da08e40bb817100f201dc09c439583ae26740e8811b003e271c03389b30dc61a440e888310946125c4b789a9158a141c29484c283af24640eb89c700ce26cc37188c302a6238c09089c300ce26cc2c489d30b4a121445041d782a6238c1a881d10236075a17bc9c3058f0f5c4504285841215a205cc9bb1386174c2a7815311c622842c580b90329054615681508473038c074823884930b141ac82e8845b04ec28c40ed81da0bda0a9c9c3133a08b40a988a0845b129c192885a842f1cdc0c2415382a62cd448041d7803e26720a9c99d094e0c6442d4151834a0d741db41338cca261c4aa882f06ce0d54342867b014a073c24f84a70fda26cc461885b0d4a04cc43e40a58d0a0d541b382cb0cca19ec0e787ed0d461a8421880010ed62804380877f066e0cd41d984b10b7614740a884e080031a141aa86650cf6073c3f686a10d4610c41b382cb060a0c0c0e9877f0f0e095c19b833503060304258828503ae16ec09b89f10a0a28e41ca815102a61d1c3cd8001042e2b542d3823508b202920e9c3670596199418183050d0a) (ReplayFast.packedGroup 6 0xb543c5820b03960f7c209414d91b61e8c16985f502c22d5202bc8db09da268427584e51176214c2668057122201761aa8685128a207c18c88f90f5e1a8c173800080af214c07587a304620b4c12180250a9a1e9c083870b1336010c3c5816313460814077827b04e61f541cc86390c6a17342e082a3044e18a402b8139031e0fdc1f140578f46010c42989a301d61a4c18c88f90d8a244416980250a9a1e9c1a381070f16130c0b1805d007d00f60a6803d051e1954346868f0e660af40aa845300ad055601e814d034e05541ba888c82ab1ccc2cb815e829b1ccc0aa8691034e05345d6824c829b080446d814d110d08061008b2e849b09340d382070e66042608488ba849b1ccc14786550d1a1a3c01e82bd08a60bf20aac733034e1a44172815504620fca0aac2e5049a0d442228a5d113101860308154814b0184052417b80c205ea215c06108550006030800083a701840e942a980c20aa20c2c061030910ce03084da85670184159424580c20912107c061041d03d603080f4826f018409b441180c2175a1fdc0610e3d0e2e030838a84a701843c7421180c20842126c9111116053622281ff03e100f6399803d0cce2eac0a6403d851e195401e845304a60fec209403d851e069c347868d0c8e19543d18019003600f42b081a904990bf604488da829b0bf40a6440f838a14ca206c971080f128c4cf4401843e15220a6c28f034e1a3c34686470caa1e8c00c801b00222b1c01e8be102990bf617e81a703fe22ec14783fb893e094a17ec28f05fa094a1dbc5a31125094e2ce83b6834f069c12988db0d1e1a344a986550c8e27cc2b483db0111094e347868d0c8e19541fd8019003600441e482530ad10fee32386550bbe113c2b143f3861e22641a1cb43133d0c3e2228035061e239215fc4ad10a5069e32a8733057e177c32381a70ac50afe399868f0d1a006400d80110aed0af64a78019003600442ba428f8d1e1a342ef82538bc222e2126c68f0d1a006400d8011029b128c390409588c6100a03cc025003613dc03c8095029a05ca125c4c107f5059626384c90ca502d60b2827d016a09ea08ec9db04a60a3c13d8075057d02de264814c816b025405a824d012d021e283848a810708045274061810601841f988d712ee129c42783251129021623181c7024d020e5d68061931604744c189770822103c2068087010a020c24b84a70946092c427896305f6018438b83bd11e901862088083010e0214206840f12ee125c125849f023a260c4c5859900c2263c2e980b70a0e11244c942b58a0e14ba095c2fb0801047608e82b5025606a417d83a701160e2414e8343057a0e562848097008e118c204434385f625dc2a2810d012e011c204849f08c502de208840f081a021c04280830cbe198c1a18992813714cc05b852e80c3262c03082bd02560fcc46b86570136264c34586710b56141c36d86d7053e15cc358409b81360e521dbc4e900050e56493803512ed0d0e283824a8673168c0af406180c20476225896280c3026c4938977023a018446b809b12ee129c42784110106021c042840d081e125c12581e705f600ec4c98395168206a41a1841506710e56030844d11ad0186208840f081a021c0428083072a01842c4867b154a057c33188f51326092c17d8977094e127c42785070e2d0e560f3812b92f6125c4bb406180c225dc04d8927023b00d44c5406192ee129c42789930822103c2068087010a020c28a811d05ae0b5438e8061092e092c17d848b082a101c28683dd067104764c989770a2a129c427868b0cae1044207840d010e0214041811d0ca60edc24b824b05f60e54004848b02560f3c2868409080e10cc0084515894e213c208840f081a021c0428083092e092c17d8471082a0ce44c5834313060ef418c88f48137026c46b8977094e0c8c427409b9316026c1eb889489b70d8426d40f9875a03e2278c51509e116b628a86ee8a6f145437840558a2a0152279c51509e5049e29b81268a6314c409345338a66049a297c52f024d14e629c81268387070c09341c7838e049a0d8c1b1024d06ce0d98126836b06d409345018a02049a272c4e5024d138e27181268a5b14b409341c5838a049a295c52b024d118e23181268a4f149c09345098a12049a285c50b024d140e28181268a0f141c09345258a4a049a275c4eb024d13a6274812688bb117409341bb8376049a0dfc1bf024d13b627681268b571b8c09345a98dce049a0e0c1c1024d167637481268a530bec20a4013855a004a226c02301360ff444a43438caa177c229409b87e6026c0c088b68673006c00c80110e39026e19c82b5064e026a15ac2b5109d026e493809b0236010a157c1e705f604ca04dc44b12c6264c34586e312ee129c24b884f12f60d0c225896312ee129c427806b13261b8c34583f30426074417282fb08d2141c562809b0076105435783dd0a520abc26182e28897128c4bb444988961134224867f0c2d0fce2aa898a8673049c15ec49f12ed0ad6253897681570dec05541958ba616740f681948247048c2c083e8854f0d540ab415586be279c50380d51752052c0aa85d1054d098615e8272847b098415e40a586be029409041cf85760ad404b4005858a0d643428023047a0e4c1f987e11402095c51a800482eb05d417f817082f71a1436283390512)) (q (ReplayFast.packedGroup 6 0x51c055404b815e0c5405782d101521734025891105ca24ac07680e502ce1964103808b006e096c0b082cf003e2c5c2b4827d16aa22641f2811d016a015c20d807882cf057405440e581da02a42e680e502ba058632c82070845039607680af05a21a7405485cd12ce267c0ae81470cb2081c045801f0ad222645a189a30952039453289970a0e247c04d80fd887213d2072c08b0d720e7c1bb848901ca10e429785070a1608ac04b822505b6063a072c65905a21e8c25e824b0a5d03161b3866505961a143bf878104ae281c19a80c50d46292c55285bb0862163420840af815e23e2062c35b09a500de32c808b084600dc2b440af8cca19ec05485cd028e267a054c0a90096244407e89a10d0a0314057892b06aa1a843f68789133e051c55288f9150e058418b89a311320bbc072836506ee1e8a0b0c92b06aa0db411b40c5818a115c054899f028e03f44d0804b12221a14057892b06aa2a9443d88f9055a059a057c0a9133e051c05740c58152267c06288f90cca051c33d40c5818a21d4054899f028e057c33d89a30cc6265c18c811709d60ad2062c0a9133e051c062804b122203f44d08685133e0d6c35087ed0f1202a40a38aa511f205840b3c3171131058655288f9145e052618c8852828f16942cc85911132266c0fd8458827b076c13c40fd8152195c358803d1336051c05486570d62000c346868f0f4602ac27440bf86321442054c0a9134228fc2f285dd0f461a3c35984e30bc2266c4cf8599015702fc28840a98096244405485e30bb6267c3d180ab11f20c54495831711321694072c68506aa1a843f6878916860ab45d682ef1346119435c83650d2a2982055c66514da19944cf80ab01e6259a055c6650152267c2f185db0f46012c07280ab10a60c9417340ab840e19644888685166a226407e813d0d42127454387e1132e022c055891f134504f61aa8321125503f632c864f05ae0b54205878a81cb03944d1821301db2a1c4cf40e5933e0394429832516862262072c6651496079c0b140c5925602be552831511f102a64cf899b0152266c057843f086e267c2cc83bd11f229944cb8319022e0ad2057c99f0d3a02bc4cd87a30b821a4c2cc83bd11f219cc36b80c514ca265a062c507017f0c6408b40af883610942f3405583ce0bec25d404b809601540a4892a8153310c4d140558096268c32f8055134209743478a630311015602a804b134608bc33f8659040e027c43a83610686226418b801f064a23e42e6885306e6068414440558096268c1c2899e8097012c169899f01520e5c47c817505a6012c054899f0d2e1964103824300aa16942d185911132259c109808b0a86102c32980c90f1502a634b86db068e15e436e4055872e1442025c0c500960b4c02a8503072a041c3d1899f0b1623e4552830d0b4a164432c82070bc6007c44c404b9346031402a8343113207ec02582d3020e0c94429849d0dfa265c28085090f46073c22e853908821542025c04b12560314169818b015e0d941a4834b0d2e080412789a3012e0bcc1b980a911f20c5c0728160815f0dd4025892b00aa149c057887506c2066427c80ed1346173c05f40ed86ea012c49580550a4e02bc43a836103320b4c06281070d2e0e54281850710e60bfc2c587a3132e163c1d280a9038623e4429899f01fa0ecc152899b01cb081c22340bf8cbe2a3202ac1c7072a162c47c80550cb20c3202ac04b018a0dd40e383950b1623e434b82d3069a094405f813d015e0154076878b01ca090c186413d809603141ba81c7072a162c05f82d30d2e0bfc34e84f302ce06dc09e40bf818a012c49584f905a6071c34b834d10e609441b284c307ee21d43288361034a13643c08787140e1ecc05f86a70a42267c309867a87ef2d5458e41c79346057c08b8b23148506d60da81c7012d0dd64d08a3f04ba12e4448404b818a012c0a4c32306420522062c3750189052644c815510a50316062899b0292268a1f9ca4b133d09764d0869104b90dd61ba83958daa0e521f1c5d30bda1f9c34f862114dd0e5634b82d30692267c062899b077a23e418c885309561274283899686eb162c47c80c5061b266c0a38aa484bb268451f86b1180a17743d140c5813e090c062825c85fb1ccc531428386e6040a11bc67f0cbe24ac40f87e10fda28d43c486bf07660ec433d8ae901420a0c59186110565061e05788ba82eb0ef44cd40ef8ce2141c36d40c38d721002057c02505a62d540ba823701861e2c10280ef061a01dc31b813b05fa061c13e82730876093c3ee80af012d061e1d28be9030d0bf63d187a70e160e941394237804a05c40bb813f046d0b9e56a889882eb1a6c0a181748547138c27482bc851f1aec0aa42018d321a6c3d141cb86be11120d3c15510c21dcc0e58201034e16242cb85a712ea268c24b89af049b043c1d382fb091a08941ca4201938216840d3c15510c219ec01181a711d1072e3c88ad51395069e18c879082ab129c0aa41618a7e057a0a6c4e50269017616886b90ca5015e02b814d1341015e46d84cd00ba139427580570f4612b44b381a902c2058e24e899682c30bec20a8155933e2d0c4d1405d89560174429414d89de139c0a684ed022e244426688db02c60554277816082c7236c48884cd09ce058602e89a082ab236c075811b00ae1e8c27885f505ae) (ReplayFast.packedGroup 6 0x69e253884083170e641a341838572020a09bc03d09da2baa054c1b1015104ae2c080828213178404140ef83ce122c252864d0c92063c0ef83468107042404183af1109020e04188af1176129c0774109826e232445d8109118e1aa40e38083115e042446386e51176127c04240ef864e20fa042c50701de021425b4109821222a445d8083115e00cc24f84a70b52141c207883e821322ec04181d5115d020e0d988ab010623041de88c48107020c08481b31156199445d84a3092e22d445e88c5008a23240958183117104ae45d8497117a2a0c46284a3116a06cc455866508ba0f6c536812a8307060c5258528830706cc25a88aa825706cc4558665149604aa041c8c5021206cc45583ad0cca020c33d8a4b0b4622d445d8afd008a125c46488bd04260bec01d4083884a106c08485eb0a9e06cc45586651152292c56a8083110904260c188bb118a00d44648109115a06cc4558665077a292c56a84970946230444288bd116a195404581a7033215fc48f41839176231401a88c9021222b434881b311562a0c2d583bd03b62302084c1b31156042440188b1018a062c4634137917a125c45d40c58cca0d9c165877f14020c143c08a0704ae1a141aa8001066e1a843518183018203142588431026d042645d8afd03de22a40848325110a0ab446241ef836622ac0c588c71162200c05281210b2223120c5ca830662062c27184e909da22e445d8865088a23240f788c1118a06cc1de88aa83df16ac34685d903b71954358418b831623120e1c4a70085062e0c588c9006a22ea0c5c68b0b56231435981c30cae230419f88a8821306cc45582a7118e0cc40ab81f110ca195c45d812d0212232424f84ed031507562538323107d074e16386e0838f22d425188ba81071964041801e838700f45d940d386020d8c26980d30ba2094a0d9c8c503860f5c0d941c3910a22ec18f8afc836706cc45d40bd83a202f20d9c8a906322bf20d3c5d90901062e2d586b282eb0cfc00e414b87da14c200ec01d133d043e0118c2680a7070c0d98096803b014c24f80451396007448184a710ba125c25189ab12e2141c0878545175a0c7c4514053825a014c0a5849f15e5052e25383ad05ca1aec021830f088a06942d6854f06ba21fc276818a825b129c354803d0085014e096849f00a504b62538043034a153c57886b080a7272c253885d092e128c4d5897100a6007448140d588c60bb205cc4e909c62c52029c50700520e7c07740298386118c093401d92b220cc46280530172153c4cf807b10fe007448d8351146204b409080d503ca162401489c9007a19541fa84fb07d22c52014c02902420d441618665014a1a142cb81ef03aa11fc23d8a20803b014c4cf807b10fe129c42e80b9118a00940a58045139604a400e83d313c5052e012803d0caa16f41fa84fb0a9a007205cc6650cf602e40d389aa82531a5c0718b7f09860e641cd81b704ed048e3e2885c8173162405c811f05da048c05e864d08e211cc1e68389133e018c253801100860b1c4e5412381720bb417d81e70916267c24f84a70a0e010c4e540bd8466086c157405380a601fe24f899e80a7199433d81a713561d7451a8a01118a02f41b98b7d025203dc106807f02961afc029867f09f2272414a8122829708342c485ef0ae2079c0ba41238b1226ac0e388a303fe1cfc3208758817b199433d81a713561d7450088c5139619c42838123029602f44e48af31565052e2c480b905da0bec49e81be817b20cc4f687e70f06199433d875d140225640e9891b06be069c0e388a30b1226ac462854f03b616544b8899f094e052c42e86fb017a0074012813502f213741d580dd0b7210442178006817b07fc1e980bd026a17341d541db811610340dfc1bf055d071e4d585970e12169c2da8b33037f151410680f702cd048e0d389ab1396141c332867b13da1f9c3c1875d140223144ac883305f213340df8af30a5a27241af81d30d4e1a8c48d85cd0cfa16e434181231146047c2cb85a10b6a151c208848500aa10a400d4123935619c42c482c30cca048c07b8167060a08341b286e1038e02e417682c700aa0bec57b8b14838f071c2038b32838f07fc2ca810b12e202f42478346824719c42c48a7d0592123431d899f094e128c42e897100d6098c17d8131162a048c05c41bf899a069c4d589cb0a0e19c4332867b13da1f9c3c1875d1402231441981bf13920d7c0e986a3123619f4077836509860ffc54a83b10766026411a828102fa0aca0dfc9cb0b121ccc27484e30dae2c5416385c7175a02e439f88a280ff162405c807f05d9069e24b899e834b195402141a190fe2314005891a818f031c27f419d9482211c190883c8333080c205418b8d2206720c4c1a7114d05d6045813882cf008c50f41478b32124208ec59b10c1040e3d289a2813f0d841aa88751176027c48840ed87ae236a057c04b1222236c01180af133e0b9c02588db0206214c4cf8023103e251433d85890b32266c04580ec8207012c46d8351023a23e41b38102823b267c02588db043e0cfc37e849d13360e9c4cb40ed863e23e405289a10e7e22ea072c27f056502d624d8966815f012c46d802307e502ae0b18852815306fc04b407989c613a43d140578a6610d4093404b917602a42e6804b134228fc00186b10d1a1a3c3d184e9133e)))) (q (q (q (ReplayFast.packedGroup 6 0x7ae47681eb11f1071e5d68a87052d062630181c6830b06ec09a411d8f061f9c39b8301030a0dc42194103823a062408188e90462008c14b82d114de2702168c231052e040c474802301e625d416889a3092e26bc174c2d707be11a2168c23105a10b5e0f381d085a30a5c081855511d104de01e85ad026d034e1b189e701a50b3e09b81348383070409a42b589d20ad2164c46d03da0ba215dc2d50cb507460e8806b017a00242be4247853e014a0f9c1f30436091a081c10303110ae60a18129004a09b42104299909a129c4b342978246228a138c01b04e10a4610b899a84e30064008827084c70ab414c40c9852e0a440cb405f8d1a017a02dc64d0192016c1e6411184c6158a041c111010503960728082856f17dc0414137826e020a094c12901050ad6185808285670bf4041413d827a020a158c3d90105002e0058082854f161c041426184c2020a0e7c1cf010508f611e8082854b150c041429b8a8e020a006c00d01050a56265808285130ac40414285884e020a140c541010509fe257808284fb0ea4041427b87d2020a082c1050105041e083808280e301c404142798702020a13bc3f5010509d613a808284e713f4041426f87a6020a136c309010509ae2a68082807300e40414025804a020a133c3e10105099629d808284c7147c041425d8746020a12dc7a70105095626f808284a3135404140218042020a127ca890105090e3038082844b09ac041420984de020a103c2650105081615b8082840709b404141f18bb6020a03bc07701050786128808283a709ec041412d84f2020a086c5e3010503f613e80828173082404140558576020a01bc7c510ba00dc1918934806f048c4518bad0f8a21744cf8037093e128c4b8849713560c644818045139604342838123114602e4096891b098600a4366839900a6118c29880470d2e03f402a855f09d606a40f08b14821b19c4283824305f61514245810d0c9211c437081d3162a0b6c22e8053008e07c429840fd85f6015407e8094825b0eb41988aa5175a0e8414d82028173048c451810d175a151201bc99f093e090c34e87c510ba267c1918935040a272c0e18445052a267c09686570d6e02e4276887f06a6246c0418207006e0f62102c5ab064624d40968657040a08943594243824617e2112c4e305e1082e1e38082840b1ac4001868d017108062ce803c83f707ec041407580ea020a091c123064a0c9c0fec8e5003a24d207cc0f9010507d600e88e483c7093c041419784e6020a0c6c1fd0105055e121808282a70754420411189aa0f0a01ec03d010503962ed85e31629035e02588da810b129c4958733094e265c4d180850df9034e50380d2818b116c1fd879e8163095404140a7801e19ea049c027093e214a013c0a70126195c01340a78b56167443080a1833e211a049c841004e195442c833f10b9009e0138003004e146c359402789d2009c485805e80db1774041405f94b2020a02cc41710a500fe165836706aa1a1406283b302ae028401f833506d6039201fc6650ef2095c3b687e10855009e27184e900b1003e42e81970cc2198c42a80930cba197c4308027001e00fc0368117044a0bec2a2831102261b8402f846305ee1022049c65f10c2198c049885480e7082c0d4870e80db1984013800f007e089432f88610cc6215417d86490d261a5400883dd00da143c04b805f08be100a036c65d0cc2198c42a82fb0915009e32e86610046210432f88610cc6215418b883d05f6063423c877504020c5406b8223031e211c0d485ef055a216404180270c3201b43e640278eea07d42e685d310be1a2c32b877d004e1ada036c18d0cba198401188410cbe21843318855062e20f423c8775062a211c17d82230402063c2f780d70352216404182d103ea078c1288845055a188c53d8a07022201cc03680a70162054c42f8657123e0df20a9c3550b25044642c83d116f6156442f85cd0d16195c5c986b680e7197c43086610cba198c42a82fb0446063c16d8111098a01cc089411185f60e7c039c117012900fe039802310821dd4102803e80e71984331847910a900fe32f88610cc62154330865d05f600fc0c7864700e61b84049c1170a0d01ce32e86610cc6215417d803f031e193432f8861069e0e7c03980590a1a122a01fc1110cba198432f88610cc6215417d834f01260b6c01f839f0daa01cc2ae805880e7017c330866310aa0bec039403f80462104168865d0626044c02f803f1706247c02c807388be0f74201403f80be1b44286848700b2194c03983dd05ea00fa088c65d0cc2008c420865f10c2198c42a82fb069e0b4409981530c9a0b6c088877504b60c4c089825d0a1a110c02c425d8cc20bec32e848a84b70bec36a848a8223044457a86d50b0508161028082831b198c42a866110ba16640c685a315ba2162129c5e50105092e57580828303060404142278afe194a0f0c2c70122109417d8389069e07840e881df044e107c2c385e883570e2c3a081aa8493081c04142378942020a11ac4e503dd05860b0808283ef07dc041422f8036004400c83ca813b02741244217894e2162101c5a716661c22100c233079d00f601e8a6283ff07fc04141f18872098c10b840283df07bc274826683df2084276874883b71c2c04141d5894e236a0e3c69709861b820d9c2850105) (ReplayFast.packedGroup 6 0x89c07640cd805a030c0d481ff04f502ce01680b3018500560158103042600b4061808b0332027c00a857f0ca611d4152878a802b00ac0818213005a034c28e80c3011606640d480cd132e0eb4488801501da144c3c5801f0ace0fe40f9811311f203641038344822700ac0818945103e02944d084990b5503b6488809f005a022c01581030426251440f84750ca60b7407688f881a700ac08182c7018600b40458199013e084c4a2881f06de086c10f878b11f2034c3d184750ca60b8448880ed814a0802069c1a90116114c1ed8437047e159a066c02d018606a404f808b0056040c10983ad05f60e244cf841507ae22640cc80bd0f16101432982e1019a0054365821881870eb40e480c3113203b44b383ad0392168c55288f90dfa0522061c0c311f219944b383ad01e60722061c967063e0afa04fc02b020600b434986950f4618dc04f896701670434229409f875a00ac0818697002a0724363802d0b462a9447c80c311320f5c46d8319057d02560a880d30f0101c60f1818a805b01c429f802d10a602fc09088da80e300b4429899b00e20c7c47c4071875a0ef40e4402d933600b44d0802b02060eb40e484ab0b560cfc06b402d933600ac08183ad0d3a05d406b81c902ba14dc2cc80711222286c5528a6f150e1f9c3f488f90cba188c25686fd028a1ef437b855b0ab20bec2838545005a0f4424586490166044c04c8095070601a430f82ad113101c634e817501ae0eb429b81c911b600ac08182d30d2e01c41a38187176e027c12d4187875a07242cc817511b604d41b083bd11f20c5c44c8a2f0cf61e045038592813f13ac0c340718056040c1cb83bd11f100ae1d686bb00e21a74015899b02ea027a015c19700e200ac0ee828f0cbe292c0c4849d03be1bf20eec3ad00e21a7435d809f8dd6035a03fc35f013e236a015c19f075a072432f867b075a01c434e86bb0dd6035c1af867f0cbe169444c831f11f20dcc01586110c2a1afc56781dc80570dcc33f865f08ce00ac120877e80e308440fa89111342080c03f88990d220eb411a899b03d207fc03882a300aa09f421e82b0846b0eb462181c8842307d448889a1075a080c0e486910cbe13b453781e8840712ac02183ad0d7626840fa89110b5a09e2038c6bb04f201c40ff82750b5a0a8a100c181134107d61d68331002a1aec2d689a1133e07d45a188990086267c543818083eb26844cf865f00fe22640fa82010fee1e243ab82ce8403267c4b0818080ff197c35d807f0cf507d6537899a83df141c08141df9132265c47c82fb0a95074e342877f0fc20ecc1d886a308aa0aa4267821083970f5c4de41b3821e23820a5c5ab029506b60f0834c82ef05dc09a415583be172a03fc5a5035a24d42d281b311ca169c2cb85a50e1201fc4cf81ad12e2055410089c882ab072c118802104a2055424b885d13560c7403c83ee83970714406407f8b4a01fa0e4c03703f906ee01881348367169401b41ad8b4a065e01b81f483130d7c141416987be06ca0b1c5010a6505162538162819f29ac49540af9262070c4cd408f962223e203cc63b0c6a14240e4404d80f200e624b800c802b02bc495400d89c613a4379400b8c7a0b4c16f82e1001a1d8401c878b009a040c00a800b03961d9a005c2e105be003402681030c7a00e400a82d30ec21e2c0dd83ad0015005620c857b0842053c3bb81ef002a0af2026c2df05c2003401c878b0796125c3ad85070949002e019800b004100e617082df001a033a018c14f046900562ce8516801b0b4c03b80e9047600540b68341031a00340b4806d052a18f4197817709da065c05c85ad05360ed45d68297067e227a006c07701d208ec00a816d06820b6401c8097032e05dc169833b009a00c403b800d011e03be4678145126d023e11e80830a5602ea006c4bf09e20034134404d80ee06341d683288073065c05c807701d200540bb816d097e0d0419d864b0c8a01340b4801109d600e40068293011e14dc36c408f8236040c0218268809b0054074807702da0d04047806d0099023e325864f05e6172a026c2d905a603a403b823b002a05dc0b682df032e023c08181d3083a00c405c81e5097e0d040c6833b099a0b0408d85cd04061704150820d009a13c402181890106149409880f7019603bc17d81ad137a0ce44b641d3804619a446541ad835a06e60fc89a0835b19fc34f87e10fce280418389030bda22220c4c645035a24c2047c41d011e0d0425f864b0c8a193c30182ed0312172c35584f0835b046c0c48103008630a44464189811e062429282ec832f01dc074801502da0d04130823b031a0b4c16c8328831b073c0c68196802b06b413f8239002a05a6325863d04e609dc0084015837206ec1348259047206b415c8103008a005403b81e3017209b40e98143019304343d1401582d2078c05c80c900290ae60db81ad09860ae40f180148573096411c81ad00ee078c05c82b903a60434008425983720962179c29302590bc60118b0c84ff01dc13f42ed898614d212cc2d905a6096433282ed184e227a176c5c505a30ef414b42599196240c482845111fe06544444239835a0964325864f0472172c03681ad036e0b4408184c30376191429a81b90a6d09fe0c6827e85a306b412c864b0c9e08e42e581bb0372046c13481f1008508e60d681c70471)) (q (ReplayFast.packedGroup 6 0x24c40e0899b126200ec4df81c311c203e4021c9bd07ae227a016c367003a0d6434282c500c2010c0bd802d0baa037c518856f07261d74268825701e9018600582ef00c21e02031c13707860494128403b83d224c400a899b137a07a4498808700e2070c39988e1003a21640d9889f0242064c2c884970192269c0cb82d705f60474031803b002106ce0e181b283eb170c2e08388813b0b7c04e41f3828605cc09a8477044a0d2a0dfc1ef037d07a64cd81dd064e085a0f0c4e3038a058a0efc18b026d07760e181b3113d04a60128188821702dc0948347026e042c06441db85a606c20e9c0770e8507462cf813b012d04ae05b8105025506c605b81110361070e14889bd064a227c18c8c2a825704ec1a440b9819a02e409541bd83de04da0dbc07701d205da0d8c1e3068d06be4528973035e26b424b89a0835f26fc1748b18835b18ec2398199079905ae58c85a312e616644df85a5114a26842c882e902d505c60b8888c834b0d8403d419783de030408141958aca012a0c8c0c90255063e25380a0831703b4073809680bb1964045805c831302e40668136830f08cc571417583de14ca0b9c075026905c61eb893482bb127c032409d83c202740a1834c820f04fc083414f81220474081818f03de08aa034c06908c601d405d409b8a66026c0ae809681e3053c078413582e604d20b6c171026905760d8813482b713b409a415789d604d20a8c1af026901d603a813480ef01dc09a40e981d204d20a5c1bd0269038e071813481d703ac09a4143828604d209dc13b026905260ad8134827f04fc09a41418d76124a081c6d7020504de36d810282571b6408141298dba040a092c50b0205047e2d48102823b0b1c08141138c06040a088c399020504161cd810281db0e4408140e7871e040a06cc50d0205034e16d810281a30e1c08140cd871a040a065c397020503261098102818b1a5408140c38d26040a060c671020502e63398102816f1a5c08140b3829614e2042c49d010902ae0c8842c815307dc08840a58352093204fc6590575027616f82a680e7022c03940958016065203fc4e300fd00260f38008811b048c08f40878386000203dc44500010196000892a809b1acc358806d0099016e1ea80c4805b0b0c00e800b00460d9c342802d0efe074c1d9836b02fa1de43b68304805b1a141b382c30016008c5008257005a0c14060861a8087002c5d489ed0fce1d7412b8a010586008c1b38685013a186c50d83050962175407a402d86fe00b2018c4dd01ba002c03d89ed000e0f1408e402b815204d2012c503020500762538000801700c40058001094e0054013400b80620d7409a835105ca046c0058075036e019401286910966007420e824304d604ac2bd804301d2040c02d802a803b0d7409a800b036e01d401882e506a20194259869102360eb404f835d026a00c400e805b802a13b200ec2e506a20d7409a803100160194348802300b629bc00e4065836e01d4046811b010e2ec4127817301c602dc02880150496010c08185ab0a65002e08d803106ba04d41d6806500620d441ae813500160b940438bb106be008c12f824b0781021e0368001002a13b4187800300e316ac081400b823600c41ae8135075a002c038808703b501c61ae8135001600c4348811b075a02540a1813b012e01c404fc103034a09dc15e409586ba04d4005803102360eb428c8087898601960818137008500c61ae813506be0eb43678025010e05040058095013e0194052803102090296012813f02761ddc04b807703c60632032c025028201d4032824f036e01540b680bb028610d4410409f85ca08a41af83d7139100c600a8030812b0eb4367835d026a021c005835f004a008c172841d084a02c4083826b02761ddc03b818d01ce08a2043c35f163101fe2ce868f167100ae0058071049e00aa02dc24b122e0a44012800b00e2092c48b82910016245c148812900561d0c074824e805b0d9c181402b812e130c1164015893e000600083ad150e0722000c3ad0392005409a805b005a000432c88db0caa26840158103128a207c1eb889900fe23e40528911004a021c094826f0f15021e31d8853022e021c0a2407f863e0854055401580b600b4000865911b619544d0863b0056040c4a2881f075a072404a83d7002a22644888087014a051447c831f10a5005604a83ad039200b402d81a90002196446d8655134201fc31d863d013e022c0158103128a207c1eb889907d60a94043814510a60c7c035805311f2047400a876d026203dc06583ff06ca0d22043c21305f6021a04ac3ad0392016c01680010cb2236c32a89a10056040c1098945103e0254255889910a612644cb846907be074202dc3ad12ce072401680010cb20a1c46d401581a204944fb813513da0472000c09f005a00ac08180c3002a236c000808b04260b4c32981a90492055c059805b02ca06b2000c01511b6030c0168001046e2682000c3ad0392244400a802d0116030c46d8073013e251440f807f01721f84500800111f2032402e899708e60e9c111878a8193198c56a849d11320c9442940b98d0a1a842e68160802b0eb400a81c8816702cc05c81f70f160a14229829b0f4502ce0d4842304f6032200ac02305ce00b406181a9013e022c01581030426066405980cd0f4600542ab878b08ea) (ReplayFast.packedGroup 6 0x25c0f1802f0259006631e863705120742009c325031d000602d80008023063c032400182be0002007c09703c60d2a001c38903ea0abc14e81408003006400980010006004401c800f07f900e62d0849f017d003e332800e8023004c00883ad033900be0a4834a8027000c000801308c2135a009c00100260a5c19f88da80530324048811d0271009e064847101b20bec24a401d894e0192007c00f1085006625580028027127c001401182ba000a006c0d30321000e02080130006047c1938027075a0212001c0410026003418e80270026047c0208733019a010c05c81290312004401481b50006044c129849d0de500360208013023e1ccc00680430032007427184e9005204dc31a805f00721e8a014c11f024a149c041401d96720caa00cc00d00260714008c0410e66004c08f83c304a2049409b863501820132006c0410e66004c08f80ed003a0cac03f865700922ce40258c05092e047c02f8265045e00340088019018207bc1e68114803b004c19180410e66047c1dc83bb01ce062c07680d1075a000400e80470052019c0f080c1032e02ac02b8127015a01b431d86ad091604f4017836f00a901b602f82e280cf073405a8996808f0d940f78025008e023a02dc0010b320232023c2f108da016c165811b0132226406b8997103e251416483570eba1d94500833309360c14181837912ce03fc08081ab008e118c10780bb0166036c1ce405b892e11b4178811b0132226c41188dd05920d5c06e875d0eca128c2c28a01066625a41bc804708c602ec059806f099a05640be81aa803b056c00e4043818206f2020c04300260c6c02181230086004c020800080b3060c029404186420102027c07502e6019c0bb40438086190c021804f0f89014601b88e4809f010c009804f062a0f5c0ea404f8086004c08f804f094e035a027c11b05ca0caa021c0430026014402780af063a2412028c889063a20f2027c043002600040288843062a210419f804f0026047c18a8841075a0164036885280b307bc02c405383820f0a028c01300020c8c028805311ca014c0e2811f075a016c4cf806d806614ca02dc1ef063a023a029c32300a60c74465405383da0d8c0a3405180260c8c0e28001023e0eb402883c3063a094410288cb024a23e4019809a80a303341788ad88087004c0008043064629da021c0010086221c19f82968087010c000404f838a2172021cb3508c2239200ec07502ee05cc07180510135004e0098123008601942538001002600740328123094e0ef442140438002004c091831f14de0c94178404185e229ba01dc185025606c40e7809700ea118c36f401380262cc400980010076222414b8319008500ee1688000803b003c537401380ca129c00980010b4203840534013810e019401d801d002601c400080370082028a009c08700ca00ec00e805b0392000415680b1018207bc02780a30e66040c09b8365053e0ec402987850dee004a027c1ef01820d4c06387330cae0ad405586b10206138c036812f009d031e0f7891d05a6042c0658c2c8163000405187330cae1ac4359806d0071016e0008065007600740e4804186c213742d084a3055a174c131867b0d4e1efc0d1819b0c42188c3f687e708ca1e2438187bd05de01042ac828d00b5021e00080650b421184251867b00c3198403082f08077021c000803b08dd02ae038873303de065c2998247026d0076055801d166102ae00e800101560192057c02710bd02ae2d084a70b8a029e0538bee810f11ac032401d803a000404388a50e6601c40ad82970d66166432b8121110d021e043801d030a0724055873300e2056c00186b300da094c32b895302c60f9c56a40ab8002028c473401383de049c0cb84570bde004a051c3bd06322412043c2e500462b540fe40558192030c0a7401d80ca000400e81c900860ef418c888880870cfc443401d8002168400e869d030a072415685d30086021c07580ab03ca0c641de80a302ee01d403b833d00aa23ac5c3835510f619ec22b8b1f03de14c2051c3191012174c15685a10d3a046c266814d02ae276405788eb170e286c1aa887b0fc21fb433d87cb04ae1e2431280a306d20dac12240af81d60c640c282d303b6294c0958107008e18d431d8131023207bc2458a8705f502ae2e982ad0b420f8c2f684cd0fce1f3c0bb8a1b0c3e01d422b8531024a07bc04b81db16c5021e00e81c9010e010a04ac0b70139021e1f88001003a02542d080e1119619ec54380618cc60f9c0f782aa80870004021831909460ef4479405583b604ac04b404380020254044401d911a0074467803b8002168418c8c36803b22340c28001003a24d2018c4a300c900760f6869d028e0f8c26680aa80030774000801d063624c200ec0d5000323fc00081dd14aa0a42000c99b0386238401d89bf000220ac01889bc8003266c24f81c311c2018400e8859075a02bc02a8043122e000447f81cb003a021c42c4043830a070c47080b704ba031c06f80b10085031e06380e90e85037e0b68177027e074a058c14d02ae17c412a80b10e860d2c03b813b0319015602a8917000223fc06ac9bd0386238400e885907ae021e18f889e800300040e188e1007626fc4a8882b005a26f202ac3ad015e070c470801d10b206140828111012e01d40878121113e015406a86de80c3))) (q (q (ReplayFast.packedGroup 6 0x1c000800f0646019401b8003017e154a001c0010006001c007832300ca00dc06480490116020c00680a9018a013458f849715aa226a007c0070002009c001832d001e047c0258565009201cc006801701e20a02007c00f023e0652007c0830382047c06480490116003416a80a902ca0314012814d02e6077a006c09900ae0124041808b0162016c03780730192037c1e4822f018a2d82003c001064a009c00080030642019400f8049011e022c0fd805b0876125c2d9800700be09c2003c06501920314238809f013a1592001c0010006033401b40038006000400781a5001a001c446400d8002000c006400f8002000c0068007111a190c0cf806d00f50036006865f006e0c8c56a8b1a801b2264003cb43006d000e000832100260192000c02705e2000c0078001000e006448289a1001a120c3ae8a01092e128c4d6801b12e500360648bbf06ae047c006891c8033032c01f83630042120c24b875d14020062010c363007e120c3ae8a01092e022c56a84a3154a226c4498589037d006604589ab094625c404181be800f000400780030032009c01088f901ba0d8c00382eb0516125c25182a511f60274479402186c60084241800793da1f9c26e80dd06c6001c1d583d10b9a02b2010c06500aa06d408f80c900420c9c4888bc310a60e4c26681750289000600780030002036433f803f02f2032a000c001003326840fc823107e200e2000c00f0016000c33f800100ca05e44764001801e000c000803b0cfe05e42a94001801e000c178867f064e00040bc8ae080032f0c33f808f011623e403e88530ada0a940a2875d000228d400c400f9196003c4438b3500a1003605b80d1001a0082007c8db001e0222010c1b500c5003e03488da8007009c0078029000602340e4802101ae2412010c1c905e22b540e48065111a223c3ff8889005a222c24b80431135000e0148003001e009c0e0811f075a03240318021005605340ab81bb00661e8a010c08b023a030c02f80208057070408f802a8053000c007888700520bc456a81c88053009c0e0811f0192018c014802b8a66070408f8125009e09440c580528053022c0a68157014a01044a9811d004305540144003801e031c0078003000b01d400581708007003c013802b0062000c06d88a48007020c0e083ad007e00841288003019600fc0028b431571000e03c8002800b00bc4ac883306b20dec002849708fe26ac04089f6807f22641eb899e8063221c5a188e480570cac007c027001e011401f803100b20724015816b024100ae0e4805900ca0bc40158067094623cc40a890d127600b2033c0f3124900ae15280b500ca0154015808f09460194064849712d207bc37d872100ee019c0db8097029a11f202cc08900c900c601f800f00620a62022c00f004e00fc035818500ca0114291817f00f501160328045126e233c077805880d700fc00840598042073c09d8135176a0824056403f864e003c01381530372070407c803b824623e40b78966801f08c401383f1001e016403f803b007e02ec0e4803900ca2c440328a6b092e208c4a4802d122500fe5f78b1900ca08c4253884710921fe4422802d007d00ee047808b014201ac04a803b0c7a0b84048857c8143019404a8417013b032404581ef05f60004245407f80ca01a6253884101762aaa02cc027001e0154015811f03060164034818a801f003c03280750016129c05080bb14d5002e005807a80eb019402288ce801f009c0e08327001e01d403f88f901f22412007c02707e2003a03fc08f00fa0fc411880f9007101f604589a11222214c33f837b093a265c0f382fb0a0901d619381528033022c29e400f83820eb411880190306015c02f8039001e029401087a2801f0534007404d81060bec23880e28087022c041807f071201f404e82211641009e0ae8075004e2fc424f80370cca0b9a013c32100e9006e041808b00fe0e2403e80a7023a08340b380f7004e038400d8043009901d624f8074805f0eb4019891b03420084017800f015501d603a82f1059a226202ac0c901a6015203ac327022d000e00180e6803f01240fd801e803302d40c180e501fa01d400c400f828607cc0a5815108ee003a001c08b0106000a073c1e70116020c17d81d90109039605a801e81c7022c099818701bd023617880c080ab0874046402980aa020c01440e180ae017c4104063823e02dc068806281bf022c0998b6b01f5036e5a189c881b303344e440d782d62a92065c0cb1205035601180c1818219ea05fc0bf154903360b5815e81970f5c44440c782be03062da8297017f16d41db4001835a000205dc2e9000100e601c81ae80bb0174000402d807200b205cc1690001027e04f8000816b07fc00040b382120002058c249000102be0c08000807b00f400040ad84160002055c0e5000102a60548000814f07dc000407380e60002052c2b70001028e052800081370acc000409982c2000204bc2b1000102460cc8000811f075c000408d8a92000200fc01f0001022e0458000810f1384000408588460002041c1a9000101fe242800080fb0e9c000406f84f60002036c07d0001019e133800080bf07c4000405b8ace000202bc10d000101362b580008093196400040478caa0002021c3db0001010606280c312a500e62a78000805f05440a5825108ee) (ReplayFast.packedGroup 3 0x2aac032400780020c74001c003000a00740494003800a024c2558002800b0004002831900020014003831500ca15940418065009202c4037809900ae09c424b80c50b6611c402e4007862a0042002c0050002001c0068065002605740e48023063e030418f80a307ae2ae2009c065119e0724044831f110e00541f8806115a900160008007063e0014006c001063a001e00380650aca001c03281a70026045c0e4800d07ae2cc2006c065001a105a009c011000f000418d8153007e129c41e83d710b900060138001000e003e038809a801b02f404e4007804e0004057800300ca07ac0e48035077d000e2ce803c8003)) (q (ReplayFast.packedGroup 1 0xc640014005800e0004001831f000a002406a8058801302cc18f80470116020c04280b9010e029c1e48009001a0044067800b001d004600a8170801b) (ReplayFast.packedGroup 0 0xe38001000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477559 : (runProg 6 (evenMask 217) (s2477559,get4 s2477559 0) p2477559).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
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
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  intro h22 h28 h44 h58 h60 h64 h92 h94 h106 h120 h188
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2477559 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3900,(R u1 Z3 1),(R u1 Z3 1)⟩,Z905,(R Z1865 u108 108),Z2845⟩,⟨⟨(R u7 Z305 7),Z3978,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u7 Z1135 7),(R Z2142 u58 58),(R u57 Z3110 57)⟩,⟨⟨Z512,Z4045,Z512,Z512⟩,(R Z1362 u28 28),Z2409,Z3325⟩,⟨⟨(R u7 Z714 7),Z4119,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1580,Z2643,Z3615⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3922 u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,Z956,(R u101 Z1898 101),(R u57 Z2919 57)⟩,⟨⟨(R u7 Z342 7),Z3994,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1177,(R u44 Z2236 44),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u44 Z553 44),Z4065,(R u44 Z553 44),(R u44 Z553 44)⟩,(R u92 Z1431 92),(R Z2459 u64 64),Z3397⟩,⟨⟨Z770,(R Z4138 u106 106),Z770,Z770⟩,Z1600,(R u60 Z2662 60),Z3708⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3942,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u92 Z1001 92),(R u101 Z1940 101),(R u121 Z2936 121)⟩,⟨⟨(R u1 Z398 1),(R Z4011 u22 22),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1235,(R u101 Z2313 101),(R Z3234 u64 64)⟩,⟨⟨Z632,Z4083,Z632,Z632⟩,Z1490,Z2511,Z3472⟩,⟨⟨Z800,Z4157,Z800,Z800⟩,(R u92 Z1650 92),(R u101 Z2729 101),Z3783⟩⟩,⟨⟨⟨Z182,Z3959,Z182,Z182⟩,Z1103,Z2052,(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z462,Z4028,Z462,Z462⟩,(R u121 Z1280 121),Z2351,Z3263⟩,⟨⟨Z685,Z4102,Z685,Z685⟩,Z1516,Z2588,Z3566⟩,⟨(R u65 Z851 65),Z1757,Z2797,Z3873⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3905,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z909,(R Z1869 u108 108),(R Z2855 u120 120)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3982,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u7 Z1146 7),Z2214,(R u57 Z3118 57)⟩,⟨⟨Z522,Z4050,Z522,Z522⟩,(R Z1366 u28 28),Z2415,Z3331⟩,⟨⟨(R u71 Z739 71),Z4123,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1584,Z2647,Z3619⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3926,(R u1 Z43 1),(R u1 Z43 1)⟩,Z966,Z1905,(R u57 Z2924 57)⟩,⟨⟨(R u71 Z362 71),(R Z3999 u22 22),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1191,(R u60 (R u44 Z2240 44) 60),Z3186⟩,⟨⟨(R u92 Z578 92),Z4069,(R u92 Z578 92),(R u92 Z578 92)⟩,(R (R u92 Z1442 92) u124 124),Z2469,Z3425⟩,⟨⟨Z780,Z4142,Z780,Z780⟩,Z1604,Z2676,Z3746⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3946,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1023,(R u37 (R u7 Z1962 7) 37),(R u121 Z2940 121)⟩,⟨⟨(R u65 Z422 65),(R Z4016 u22 22),(R u65 Z422 65),(R u65 Z422 65)⟩,(R u57 Z1245 57),(R u101 Z2322 101),Z3244⟩,⟨⟨Z644,Z4087,Z644,Z644⟩,(R Z1496 u94 94),(R u121 Z2525 121),Z3501⟩,⟨⟨Z807,(R Z4163 u120 120),Z807,Z807⟩,(R u101 (R u65 Z1692 65) 101),(R u101 Z2742 101),Z3823⟩⟩,⟨⟨⟨Z186,Z3963,Z186,Z186⟩,Z1109,Z2064,(R u57 Z3012 57)⟩,⟨⟨Z477,Z4033,Z477,Z477⟩,(R (R Z1310 u28 28) u58 58),Z2369,Z3306⟩,⟨⟨Z693,Z4106,Z693,Z693⟩,Z1555,Z2592,Z3572⟩,⟨Z873,(R Z1763 u106 106),(R Z2801 u120 120),Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3910,(R u65 Z23 65),(R u65 Z23 65)⟩,Z922,(R u37 Z1880 37),Z2866⟩,⟨⟨(R u71 Z327 71),Z3986,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u71 Z1163 71),(R Z2220 u108 108),(R u121 Z3138 121)⟩,⟨⟨Z535,(R Z4056 u106 106),Z535,Z535⟩,Z1384,Z2432,Z3339⟩,⟨⟨(R u71 Z746 71),Z4129,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1589,(R u60 Z2652 60),Z3665⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3930,(R u65 Z64 65),(R u65 Z64 65)⟩,Z970,(R u37 Z1913 37),(R u57 Z2928 57)⟩,⟨⟨(R u71 Z366 71),(R Z4003 u22 22),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1202,(R u37 Z2285 37),(R Z3206 u94 94)⟩,⟨⟨(R Z594 u108 108),Z4073,(R Z594 u108 108),(R Z594 u108 108)⟩,Z1447,(R Z2483 u108 108),Z3443⟩,⟨⟨Z788,Z4147,Z788,Z788⟩,(R (R Z1628 u28 28) u64 64),(R (R Z2695 u120 120) u124 124),Z3757⟩⟩,⟨⟨⟨Z152,Z3950,Z152,Z152⟩,Z1054,(R u101 (R u71 Z1997 71) 101),(R u121 Z2944 121)⟩,⟨⟨Z440,Z4020,Z440,Z440⟩,(R u121 Z1265 121),Z2335,Z3251⟩,⟨⟨Z656,Z4091,Z656,Z656⟩,Z1501,Z2542,Z3509⟩,⟨(R u1 Z814 1),Z1712,Z2755,Z3829⟩⟩,⟨⟨⟨Z285,Z3968,Z285,Z285⟩,Z1121,(R u121 Z2102 121),(R u121 Z3037 121)⟩,⟨⟨(R Z488 u106 106),Z4037,(R Z488 u106 106),(R Z488 u106 106)⟩,(R (R Z1314 u28 28) u58 58),(R Z2376 u106 106),(R (R Z3316 u120 120) u124 124)⟩,⟨⟨(R Z701 u94 94),(R Z4110 u120 120),(R Z701 u94 94),(R Z701 u94 94)⟩,Z1559,Z2601,Z3578⟩,⟨Z891,Z1818,Z2808,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3918,(R u65 Z32 65),(R u65 Z32 65)⟩,Z944,(R u101 Z1890 101),(R Z2881 u64 64)⟩,⟨⟨Z334,(R Z3990 u106 106),Z334,Z334⟩,(R u71 Z1171 71),(R u60 (R u44 Z2229 44) 60),(R u121 Z3149 121)⟩,⟨⟨Z545,Z4060,Z545,Z545⟩,(R u92 Z1423 92),Z2439,Z3384⟩,⟨⟨Z758,(R Z4133 u106 106),Z758,Z758⟩,Z1594,(R u60 Z2658 60),Z3689⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3938,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z995 u28 28),(R u101 Z1936 101),(R u121 Z2932 121)⟩,⟨⟨(R u71 Z370 71),(R Z4007 u22 22),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1219,(R u101 Z2304 101),(R Z3210 u94 94)⟩,⟨⟨(R Z625 u5 5),Z4078,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1472,(R Z2487 u108 108),Z3454⟩,⟨⟨Z796,Z4152,Z796,Z796⟩,(R u92 Z1637 92),(R u37 Z2708 37),Z3775⟩⟩,⟨⟨⟨Z161,Z3954,Z161,Z161⟩,Z1064,Z2032,(R u121 Z2981 121)⟩,⟨⟨Z456,Z4024,Z456,Z456⟩,(R u121 Z1274 121),Z2345,Z3259⟩,⟨⟨Z678,(R Z4095 u120 120),Z678,Z678⟩,Z1507,(R Z2562 u58 58),Z3524⟩,⟨(R u65 Z840 65),Z1734,Z2784,Z3854⟩⟩,⟨⟨⟨Z293,Z3973,Z293,Z293⟩,(R Z1126 u94 94),(R u44 Z2118 44),(R u121 Z3041 121)⟩,⟨⟨Z496,(R Z4041 u106 106),Z496,Z496⟩,Z1341,Z2382,Z3320⟩,⟨⟨Z705,(R Z4115 u106 106),Z705,Z705⟩,Z1564,Z2627,Z3593⟩,⟨Z899,Z1848,Z2817,Z3895⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3901 u22 22),(R u1 Z5 1),(R u1 Z5 1)⟩,Z906,(R Z1866 u108 108),Z2847⟩,⟨⟨(R u7 Z306 7),Z3979,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u7 Z1139 7),Z2170,(R u57 Z3111 57)⟩,⟨⟨Z514,(R Z4046 u120 120),Z514,Z514⟩,(R Z1363 u28 28),Z2411,Z3326⟩,⟨⟨(R u7 Z716 7),Z4120,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1581,Z2644,Z3616⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3923,(R u1 Z37 1),(R u1 Z37 1)⟩,Z958,(R u101 Z1899 101),(R u57 Z2920 57)⟩,⟨⟨(R u7 Z343 7),(R Z3995 u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1182,(R u60 (R u44 Z2237 44) 60),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u44 Z559 44),Z4066,(R u44 Z559 44),(R u44 Z559 44)⟩,(R u92 Z1432 92),Z2463,Z3408⟩,⟨⟨Z772,(R Z4139 u106 106),Z772,Z772⟩,Z1601,(R u60 Z2664 60),Z3710⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3943,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u92 Z1007 92),(R u101 Z1941 101),(R u121 Z2937 121)⟩,⟨⟨Z410,(R Z4012 u22 22),Z410,Z410⟩,(R u57 Z1239 57),(R u101 Z2316 101),(R Z3235 u64 64)⟩,⟨⟨Z635,Z4084,Z635,Z635⟩,Z1493,(R u121 Z2516 121),Z3488⟩,⟨⟨Z802,(R Z4158 u120 120),Z802,Z802⟩,(R Z1656 u94 94),(R u101 Z2732 101),Z3784⟩⟩,⟨⟨⟨Z183,Z3960,Z183,Z183⟩,Z1105,Z2055,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z467,Z4029,Z467,Z467⟩,Z1282,Z2358,Z3293⟩,⟨⟨Z687,Z4103,Z687,Z687⟩,Z1519,Z2589,Z3568⟩,⟨Z859,(R Z1759 u106 106),Z2798,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3906,(R u65 Z19 65),(R u65 Z19 65)⟩,Z910,(R Z1870 u108 108),(R Z2856 u120 120)⟩,⟨⟨(R u71 Z319 71),Z3983,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u7 Z1148 7),(R Z2217 u108 108),(R u121 Z3132 121)⟩,⟨⟨Z523,Z4052,Z523,Z523⟩,(R u92 Z1372 92),Z2418,Z3333⟩,⟨⟨(R u71 Z740 71),(R Z4124 u120 120),(R u71 Z740 71),(R u71 Z740 71)⟩,Z1585,Z2648,Z3620⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3927,(R u1 Z44 1),(R u1 Z44 1)⟩,Z967,(R u37 Z1906 37),(R u57 Z2925 57)⟩,⟨⟨(R u71 Z363 71),(R Z4000 u22 22),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1199,(R u60 (R u44 Z2242 44) 60),Z3198⟩,⟨⟨(R u92 Z580 92),(R Z4070 u106 106),(R u92 Z580 92),(R u92 Z580 92)⟩,(R (R u92 Z1444 92) u124 124),Z2475,Z3427⟩,⟨⟨Z783,(R Z4143 u120 120),Z783,Z783⟩,Z1605,Z2677,Z3753⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3947,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R Z1046 u5 5) u22 22),(R u37 (R u7 Z1973 7) 37),(R u121 Z2941 121)⟩,⟨⟨(R u65 Z424 65),Z4017,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u57 Z1248 57),Z2325,Z3245⟩,⟨⟨(R Z647 u69 69),Z4088,(R Z647 u69 69),(R Z647 u69 69)⟩,(R Z1497 u94 94),(R u121 Z2529 121),Z3503⟩,⟨⟨Z808,(R Z4164 u120 120),Z808,Z808⟩,(R u101 (R u65 Z1698 65) 101),Z2748,Z3826⟩⟩,⟨⟨⟨Z187,Z3964,Z187,Z187⟩,Z1112,(R u57 Z2067 57),(R u57 Z3014 57)⟩,⟨⟨Z478,Z4034,Z478,Z478⟩,(R (R Z1311 u28 28) u58 58),Z2370,(R (R Z3312 u120 120) u124 124)⟩,⟨⟨Z696,Z4107,Z696,Z696⟩,Z1556,Z2593,Z3574⟩,⟨Z878,Z1799,(R Z2803 u120 120),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3914,(R u65 Z25 65),(R u65 Z25 65)⟩,Z926,(R u37 Z1882 37),Z2871⟩,⟨⟨(R u71 Z328 71),Z3987,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u71 Z1165 71),(R Z2221 u108 108),(R u121 Z3142 121)⟩,⟨⟨Z538,Z4057,Z538,Z538⟩,Z1393,Z2434,Z3341⟩,⟨⟨(R u71 Z748 71),Z4130,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1590,Z2654,Z3666⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3931 u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,Z971,(R u101 Z1932 101),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u71 Z367 71),(R Z4004 u22 22),(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1205 u22 22),(R u37 Z2291 37),(R Z3207 u94 94)⟩,⟨⟨Z599,Z4074,Z599,Z599⟩,Z1450,(R Z2484 u108 108),Z3445⟩,⟨⟨Z791,Z4148,Z791,Z791⟩,(R (R Z1629 u28 28) u64 64),(R (R Z2699 u120 120) u124 124),Z3762⟩⟩,⟨⟨⟨Z153,(R Z3951 u106 106),Z153,Z153⟩,Z1056,(R u101 (R u71 Z1999 71) 101),(R u121 Z2945 121)⟩,⟨⟨Z446,Z4021,Z446,Z446⟩,(R u121 Z1268 121),Z2339,Z3253⟩,⟨⟨Z661,Z4092,Z661,Z661⟩,Z1503,Z2545,Z3512⟩,⟨(R u1 Z817 1),Z1726,Z2764,Z3830⟩⟩,⟨⟨⟨Z286,Z3970,Z286,Z286⟩,(R Z1123 u94 94),(R u121 Z2106 121),(R u121 Z3038 121)⟩,⟨⟨(R Z490 u106 106),Z4038,(R Z490 u106 106),(R Z490 u106 106)⟩,(R u92 Z1328 92),(R Z2378 u106 106),Z3317⟩,⟨⟨(R Z702 u94 94),Z4112,(R Z702 u94 94),(R Z702 u94 94)⟩,Z1560,Z2616,Z3579⟩,⟨Z894,(R u44 Z1836 44),Z2810,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3919,(R u65 Z33 65),(R u65 Z33 65)⟩,Z947,(R u101 Z1891 101),(R Z2883 u64 64)⟩,⟨⟨(R u7 Z339 7),Z3991,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u71 Z1172 71),(R u60 (R u44 Z2231 44) 60),(R u121 Z3150 121)⟩,⟨⟨Z546,(R Z4061 u120 120),Z546,Z546⟩,(R u92 Z1425 92),(R u44 Z2442 44),Z3385⟩,⟨⟨Z761,(R Z4134 u106 106),Z761,Z761⟩,Z1595,Z2659,Z3690⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3939,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z996 u28 28),(R u101 Z1937 101),(R u121 Z2933 121)⟩,⟨⟨Z386,(R (R Z4008 u22 22) u106 106),Z386,Z386⟩,Z1220,(R u101 Z2307 101),Z3211⟩,⟨⟨Z628,Z4079,Z628,Z628⟩,Z1485,Z2488,Z3456⟩,⟨⟨Z797,Z4153,Z797,Z797⟩,(R u92 Z1638 92),(R u37 Z2710 37),Z3776⟩⟩,⟨⟨⟨Z163,Z3955,Z163,Z163⟩,Z1067,Z2033,(R (R Z2998 u106 106) u124 124)⟩,⟨⟨Z457,(R Z4025 u106 106),Z457,Z457⟩,(R u121 Z1276 121),Z2346,Z3260⟩,⟨⟨Z680,(R Z4096 u120 120),Z680,Z680⟩,Z1510,(R Z2563 u58 58),Z3545⟩,⟨(R u65 Z843 65),Z1750,Z2786,Z3861⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3974,(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z1127 u94 94),(R u44 Z2121 44),(R (R (R u60 (R (R Z3074 u28 28) u58 58) 60) u64 64) u188 188)⟩,⟨⟨Z499,Z4042,Z499,Z499⟩,Z1355,Z2385,Z3321⟩,⟨⟨(R u7 Z707 7),Z4116,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1566,Z2639,Z3596⟩,⟨Z901,Z1850,Z2824,Z3896⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3902 u22 22),(R u1 Z6 1),(R u1 Z6 1)⟩,Z907,Z1867,Z2850⟩,⟨⟨(R u7 Z315 7),(R Z3980 u22 22),(R u7 Z315 7),(R u7 Z315 7)⟩,(R u7 Z1141 7),Z2207,(R u57 Z3112 57)⟩,⟨⟨Z515,Z4048,Z515,Z515⟩,(R Z1364 u28 28),Z2412,Z3327⟩,⟨⟨(R u7 Z723 7),Z4121,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1582,Z2645,Z3617⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3924,(R u1 Z38 1),(R u1 Z38 1)⟩,Z961,(R u101 Z1901 101),(R u57 Z2922 57)⟩,⟨⟨Z360,Z3997,Z360,Z360⟩,Z1187,(R u44 Z2238 44),(R Z3183 u58 58)⟩,⟨⟨(R u44 Z564 44),Z4067,(R u44 Z564 44),(R u44 Z564 44)⟩,(R u92 Z1434 92),Z2464,Z3412⟩,⟨⟨Z774,Z4140,Z774,Z774⟩,Z1602,(R u60 Z2665 60),Z3713⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3944,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u92 Z1016 92),Z1957,(R u121 Z2938 121)⟩,⟨⟨(R u65 Z418 65),(R (R Z4013 u22 22) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u57 Z1242 57),(R u101 Z2317 101),(R Z3236 u64 64)⟩,⟨⟨Z637,(R Z4085 u106 106),Z637,Z637⟩,(R Z1494 u94 94),(R u121 Z2519 121),Z3489⟩,⟨⟨Z803,Z4160,Z803,Z803⟩,(R u37 (R u1 Z1666 1) 37),(R u101 Z2736 101),Z3816⟩⟩,⟨⟨⟨Z184,(R Z3961 u22 22),Z184,Z184⟩,Z1106,(R Z2060 u120 120),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z469,(R Z4030 u120 120),Z469,Z469⟩,Z1288,Z2359,Z3294⟩,⟨⟨Z689,Z4104,Z689,Z689⟩,Z1553,Z2590,Z3569⟩,⟨Z864,(R Z1760 u106 106),Z2799,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3908,(R u65 Z21 65),(R u65 Z21 65)⟩,Z917,(R u37 Z1873 37),(R Z2857 u120 120)⟩,⟨⟨(R u71 Z320 71),Z3984,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1149 7),(R Z2218 u108 108),(R u121 Z3136 121)⟩,⟨⟨Z526,Z4053,Z526,Z526⟩,(R u92 Z1373 92),Z2420,Z3335⟩,⟨⟨(R u71 Z742 71),(R Z4125 u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1586,(R u60 Z2649 60),Z3635⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3928,(R u1 Z45 1),(R u1 Z45 1)⟩,Z968,(R u37 Z1910 37),(R u57 Z2926 57)⟩,⟨⟨(R u71 Z364 71),(R Z4001 u22 22),(R u71 Z364 71),(R u71 Z364 71)⟩,Z1200,(R u60 (R u44 Z2243 44) 60),Z3201⟩,⟨⟨(R u92 Z584 92),Z4071,(R u92 Z584 92),(R u92 Z584 92)⟩,(R (R u92 Z1445 92) u124 124),Z2477,Z3428⟩,⟨⟨Z785,Z4145,Z785,Z785⟩,Z1606,Z2683,Z3754⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3948,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1050,(R u37 (R u7 Z1974 7) 37),(R u121 Z2942 121)⟩,⟨⟨(R u65 Z427 65),Z4018,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u57 Z1250 57),Z2329,Z3246⟩,⟨⟨(R Z651 u69 69),Z4089,(R Z651 u69 69),(R Z651 u69 69)⟩,(R Z1498 u94 94),(R u121 Z2532 121),Z3505⟩,⟨⟨Z810,Z4167,Z810,Z810⟩,(R u101 (R u65 Z1703 65) 101),Z2753,Z3827⟩⟩,⟨⟨⟨Z188,Z3965,Z188,Z188⟩,Z1115,(R u57 Z2070 57),(R u57 Z3015 57)⟩,⟨⟨Z480,Z4035,Z480,Z480⟩,(R (R Z1312 u28 28) u58 58),Z2371,(R Z3313 u124 124)⟩,⟨⟨(R Z699 u94 94),Z4108,(R Z699 u94 94),(R Z699 u94 94)⟩,Z1557,Z2594,Z3575⟩,⟨Z879,Z1813,(R Z2805 u120 120),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3915,(R u65 Z26 65),(R u65 Z26 65)⟩,Z938,(R u37 (R Z1888 u5 5) 37),Z2872⟩,⟨⟨(R u71 Z330 71),Z3988,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1167 71),Z2222,(R u121 Z3143 121)⟩,⟨⟨Z540,Z4058,Z540,Z540⟩,(R u92 Z1421 92),Z2435,Z3353⟩,⟨⟨(R u71 Z751 71),Z4131,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1591,(R u60 Z2655 60),Z3668⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3932 u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,Z977,(R u101 Z1933 101),(R u121 Z2930 121)⟩,⟨⟨(R u71 Z368 71),(R Z4005 u22 22),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1209,(R u37 Z2294 37),(R Z3208 u94 94)⟩,⟨⟨(R Z620 u5 5),(R Z4075 u120 120),(R Z620 u5 5),(R Z620 u5 5)⟩,Z1469,Z2485,Z3449⟩,⟨⟨Z794,(R Z4149 u120 120),Z794,Z794⟩,(R (R Z1631 u28 28) u64 64),Z2700,Z3763⟩⟩,⟨⟨⟨Z154,Z3952,Z154,Z154⟩,Z1058,(R u101 (R u71 Z2000 71) 101),(R u121 Z2977 121)⟩,⟨⟨Z450,Z4022,Z450,Z450⟩,(R u121 Z1270 121),Z2341,Z3257⟩,⟨⟨Z673,Z4093,Z673,Z673⟩,Z1504,Z2553,Z3515⟩,⟨(R u1 Z821 1),Z1729,Z2767,Z3833⟩⟩,⟨⟨⟨Z287,(R Z3971 u106 106),Z287,Z287⟩,(R Z1124 u94 94),(R u121 Z2109 121),(R u121 Z3039 121)⟩,⟨⟨(R Z491 u106 106),Z4039,(R Z491 u106 106),(R Z491 u106 106)⟩,(R u92 Z1330 92),(R Z2380 u106 106),Z3318⟩,⟨⟨(R Z703 u94 94),Z4113,(R Z703 u94 94),(R Z703 u94 94)⟩,Z1562,Z2621,Z3589⟩,⟨Z895,Z1845,Z2811,Z3883⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3920,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z950,(R u101 Z1892 101),(R Z2884 u64 64)⟩,⟨⟨(R u7 Z340 7),Z3992,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1174 71),(R u60 (R u44 Z2233 44) 60),Z3158⟩,⟨⟨(R u44 Z550 44),Z4063,(R u44 Z550 44),(R u44 Z550 44)⟩,(R u92 Z1426 92),(R u44 Z2448 44),Z3386⟩,⟨⟨Z764,(R Z4135 u106 106),Z764,Z764⟩,Z1597,Z2660,Z3691⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3940,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u92 Z998 92),(R u101 Z1938 101),(R u121 Z2934 121)⟩,⟨⟨(R u1 Z389 1),(R Z4009 u22 22),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1222,(R u101 Z2310 101),(R Z3232 u64 64)⟩,⟨⟨Z629,Z4080,Z629,Z629⟩,Z1487,(R u57 Z2490 57),Z3469⟩,⟨⟨Z798,(R Z4154 u120 120),Z798,Z798⟩,(R u92 Z1639 92),(R u37 Z2716 37),Z3778⟩⟩,⟨⟨⟨Z178,(R Z3956 u120 120),Z178,Z178⟩,(R Z1072 u69 69),Z2048,Z2999⟩,⟨⟨Z459,Z4026,Z459,Z459⟩,(R u121 Z1277 121),Z2348,Z3261⟩,⟨⟨Z682,Z4100,Z682,Z682⟩,Z1512,(R Z2565 u58 58),Z3563⟩,⟨(R u65 Z847 65),Z1751,Z2788,Z3866⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3975,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1128 u94 94),Z2124,Z3105⟩,⟨⟨Z503,Z4043,Z503,Z503⟩,Z1358,Z2392,Z3322⟩,⟨⟨(R u7 Z710 7),Z4117,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1568,Z2641,Z3613⟩,⟨Z902,Z1851,Z2832,Z3898⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3904,(R u1 Z7 1),(R u1 Z7 1)⟩,Z908,(R Z1868 u108 108),(R Z2853 u120 120)⟩,⟨⟨(R u7 Z316 7),Z3981,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u7 Z1145 7),Z2209,(R u57 Z3117 57)⟩,⟨⟨Z520,Z4049,Z520,Z520⟩,(R Z1365 u28 28),Z2414,Z3328⟩,⟨⟨(R u71 Z733 71),Z4122,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1583,Z2646,Z3618⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3925,(R u1 Z39 1),(R u1 Z39 1)⟩,Z964,(R u101 (R Z1904 u69 69) 101),(R u57 Z2923 57)⟩,⟨⟨(R u71 Z361 71),Z3998,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1189,(R u60 (R u44 Z2239 44) 60),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u92 Z575 92),Z4068,(R u92 Z575 92),(R u92 Z575 92)⟩,(R u92 Z1437 92),Z2465,Z3424⟩,⟨⟨Z778,Z4141,Z778,Z778⟩,Z1603,(R u60 Z2667 60),Z3739⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3945,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1019,Z1958,(R u121 Z2939 121)⟩,⟨⟨(R u65 Z421 65),(R Z4015 u22 22),(R u65 Z421 65),(R u65 Z421 65)⟩,(R u57 Z1244 57),(R u101 Z2320 101),Z3239⟩,⟨⟨Z641,(R Z4086 u106 106),Z641,Z641⟩,(R Z1495 u94 94),(R u121 Z2523 121),Z3500⟩,⟨⟨Z804,Z4161,Z804,Z804⟩,(R u37 (R u1 Z1678 1) 37),(R u101 Z2738 101),Z3821⟩⟩,⟨⟨⟨Z185,Z3962,Z185,Z185⟩,Z1108,(R Z2061 u120 120),(R u57 Z3010 57)⟩,⟨⟨Z472,Z4032,Z472,Z472⟩,(R Z1309 u28 28),Z2365,Z3300⟩,⟨⟨Z691,(R Z4105 u106 106),Z691,Z691⟩,Z1554,Z2591,Z3570⟩,⟨Z866,(R Z1762 u106 106),(R Z2800 u120 120),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3909,(R u65 Z22 65),(R u65 Z22 65)⟩,Z919,(R u37 Z1879 37),Z2860⟩,⟨⟨(R u71 Z321 71),Z3985,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1161 71),(R Z2219 u108 108),(R u121 Z3137 121)⟩,⟨⟨Z529,Z4055,Z529,Z529⟩,(R u92 Z1375 92),Z2427,Z3337⟩,⟨⟨(R u71 Z745 71),Z4128,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1588,Z2651,Z3663⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3929,(R u65 Z63 65),(R u65 Z63 65)⟩,Z969,(R u37 Z1911 37),(R u57 Z2927 57)⟩,⟨⟨(R u71 Z365 71),(R Z4002 u22 22),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1201,(R u37 Z2278 37),Z3205⟩,⟨⟨(R u92 Z586 92),Z4072,(R u92 Z586 92),(R u92 Z586 92)⟩,(R (R u92 Z1446 92) u124 124),(R Z2482 u108 108),Z3430⟩,⟨⟨Z787,Z4146,Z787,Z787⟩,(R Z1627 u28 28),Z2689,Z3756⟩⟩,⟨⟨⟨Z141,Z3949,Z141,Z141⟩,Z1051,(R u101 (R u71 Z1988 71) 101),(R u121 Z2943 121)⟩,⟨⟨Z436,Z4019,Z436,Z436⟩,(R u57 Z1251 57),Z2332,Z3247⟩,⟨⟨Z652,Z4090,Z652,Z652⟩,Z1499,Z2541,Z3508⟩,⟨Z811,(R u101 (R u65 Z1704 65) 101),Z2754,Z3828⟩⟩,⟨⟨⟨Z247,Z3967,Z247,Z247⟩,Z1118,(R u57 Z2074 57),(R u121 Z3036 121)⟩,⟨⟨Z483,Z4036,Z483,Z483⟩,(R Z1313 u58 58),Z2375,(R (R Z3315 u120 120) u124 124)⟩,⟨⟨Z700,Z4109,Z700,Z700⟩,Z1558,Z2595,Z3577⟩,⟨(R Z887 u22 22),Z1814,Z2806,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3916,(R u65 Z31 65),(R u65 Z31 65)⟩,Z940,(R u101 Z1889 101),(R Z2880 u64 64)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3989,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1169 71),(R u60 (R u44 Z2226 44) 60),(R u121 Z3144 121)⟩,⟨⟨Z541,Z4059,Z541,Z541⟩,(R u92 Z1422 92),(R u44 Z2436 44),Z3382⟩,⟨⟨Z754,(R Z4132 u106 106),Z754,Z754⟩,Z1592,(R u60 Z2656 60),Z3670⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3936,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z992 u28 28),(R u101 Z1934 101),(R u121 Z2931 121)⟩,⟨⟨(R u71 Z369 71),(R Z4006 u22 22),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1210,Z2299,(R Z3209 u94 94)⟩,⟨⟨(R Z621 u5 5),Z4077,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1470,(R Z2486 u108 108),Z3452⟩,⟨⟨Z795,Z4151,Z795,Z795⟩,(R (R Z1632 u28 28) u64 64),(R u37 Z2703 37),Z3773⟩⟩,⟨⟨⟨Z160,Z3953,Z160,Z160⟩,Z1060,Z2011,(R u121 Z2979 121)⟩,⟨⟨Z452,Z4023,Z452,Z452⟩,(R u121 Z1271 121),Z2342,Z3258⟩,⟨⟨Z674,Z4094,Z674,Z674⟩,Z1506,Z2560,Z3519⟩,⟨(R u1 Z823 1),Z1732,(R Z2776 u22 22),Z3841⟩⟩,⟨⟨⟨Z290,Z3972,Z290,Z290⟩,Z1125,(R Z2112 u106 106),(R u121 Z3040 121)⟩,⟨⟨Z493,Z4040,Z493,Z493⟩,(R Z1339 u94 94),(R Z2381 u106 106),Z3319⟩,⟨⟨(R Z704 u94 94),(R Z4114 u106 106),(R Z704 u94 94),(R Z704 u94 94)⟩,Z1563,Z2626,Z3591⟩,⟨Z897,Z1847,Z2815,Z3886⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3921 u106 106),Z35,Z35⟩,Z952,(R u101 Z1895 101),(R Z2885 u64 64)⟩,⟨⟨(R u7 Z341 7),Z3993,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1175 71),(R u60 (R u44 Z2235 44) 60),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z551,Z4064,Z551,Z551⟩,(R u92 Z1428 92),Z2450,Z3390⟩,⟨⟨Z768,(R (R Z4136 u106 106) u120 120),Z768,Z768⟩,Z1598,(R u60 Z2661 60),Z3696⟩⟩,⟨⟨⟨Z87,(R Z3941 u22 22),Z87,Z87⟩,Z999,(R u101 Z1939 101),(R u121 Z2935 121)⟩,⟨⟨(R u1 Z392 1),(R Z4010 u22 22),(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1233 u120 120),(R u101 Z2311 101),(R Z3233 u64 64)⟩,⟨⟨Z631,Z4082,Z631,Z631⟩,Z1489,(R u57 Z2493 57),Z3471⟩,⟨⟨Z799,Z4156,Z799,Z799⟩,(R u92 Z1649 92),(R u37 Z2719 37),Z3780⟩⟩,⟨⟨⟨Z180,Z3958,Z180,Z180⟩,(R Z1075 u69 69),Z2050,(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z460,Z4027,Z460,Z460⟩,(R u121 Z1279 121),Z2349,Z3262⟩,⟨⟨Z683,Z4101,Z683,Z683⟩,Z1513,(R Z2567 u58 58),Z3564⟩,⟨(R u65 Z849 65),Z1754,Z2796,Z3868⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z3976 u120 120),(R u7 Z304 7),(R u7 Z304 7)⟩,(R u7 Z1132 7),(R u44 Z2130 44),(R u57 Z3106 57)⟩,⟨⟨Z509,Z4044,Z509,Z509⟩,Z1361,Z2404,Z3324⟩,⟨⟨(R u7 Z713 7),Z4118,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1569,Z2642,Z3614⟩,⟨Z903,Z1854,Z2843,Z3899⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477559 ok2477559)
