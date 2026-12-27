import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2484982 : Store4 := (node (node (node (node (node (lf 286725) (lf 132504104607889) (lf 1585320401457348688) (lf 3178801)) (node (lf 47830836387863) (lf 96114251527134608856825886) (lf 132506789388457) (lf 3375461)) (node (lf 53328528793625) (lf 5436448781) (lf 1144046262788374702) (lf 139648446742556)) (node (lf 11879653513) (lf 6241869907) (lf 16980484317) (lf 125358687682646))) (node (node (lf 9740061028098951421956) (lf 855785096552431766) (lf 6913040483) (lf 3440961)) (node (lf 153933775577096) (lf 140200551833759) (lf 68727060930667) (lf 3211631)) (node (lf 123705863954585) (lf 53331750395921) (lf 132507192074449) (lf 116559775957036)) (node (lf 1351139265060642828) (lf 53332555767885) (lf 3252619) (lf 1351139265060642828))) (node (node (lf 1187857) (lf 11585104751532957909018) (lf 13208364209916567371846) (lf 3293515)) (node (lf 1279039888305635340) (lf 1613893) (lf 132507057873125) (lf 3449251)) (node (lf 10699552943005631823907) (lf 12470404365078758055954) (lf 2089209) (lf 2031736)) (node (lf 12819226795) (lf 123709890928845) (lf 3260687) (lf 12819226795))) (node (node (lf 3422740499) (lf 35738356244535) (lf 7047274537) (lf 3490135)) (node (lf 4228112407) (lf 4765294601) (lf 62129856929895) (lf 3473791)) (node (lf 56628540203047) (lf 1540282755446259734) (lf 136904768684216) (lf 131953878499386)) (node (lf 35737416572945) (lf 69825498701855) (lf 3522847) (lf 35737416572945)))) (node (node (node (lf 872488965) (lf 3691405331) (lf 123710025212121) (lf 3408183)) (node (lf 10256632915856673923090) (lf 106115691405471) (lf 1117020816129425576) (lf 3506533)) (node (lf 53328528777241) (lf 100344827939109294114897932) (lf 62129856946281) (lf 102265856147496)) (node (lf 32438613270563) (lf 8255168603) (lf 69827243663423) (lf 138552827412566))) (node (node (lf 24740957921293) (lf 136901614297241) (lf 1876069) (lf 3227973)) (node (lf 14563942553) (lf 35738356162593) (lf 68726792478765) (lf 3342703)) (node (lf 123705863938193) (lf 62128917192721) (lf 1085498367919587504) (lf 126455380754476)) (node (lf 3288719403) (lf 53332555702301) (lf 3416479) (lf 3288719403))) (node (node (lf 3288473609) (lf 12953542813) (lf 13208364209366475784230) (lf 3178833)) (node (lf 10805813403) (lf 5704818693) (lf 139104127639725) (lf 3187075)) (node (lf 15369347235) (lf 186922681647172) (lf 2089191) (lf 116560447045686)) (node (lf 26941189365801) (lf 123709890863261) (lf 3227927) (lf 26941189365801))) (node (node (lf 10403111059) (lf 35738356211759) (lf 8121032805) (lf 3195229)) (node (lf 10805829787) (lf 1477237857080344584) (lf 69826572574767) (lf 92369177608216)) (node (lf 100617059377319) (lf 119311441764505) (lf 8389615675) (lf 126456722931776)) (node (lf 91882494582086001678942224) (lf 12913153249393756520478) (lf 3522851) (lf 91882494582086001678942224)))) (node (node (node (lf 1140924421) (lf 30239992635415) (lf 123709890961569) (lf 3522871)) (node (lf 100615985504407) (lf 140200686117047) (lf 7315742763) (lf 3424615)) (node (lf 35736342700049) (lf 14832738501) (lf 62129722695729) (lf 125355600674856)) (node (lf 129204361715875) (lf 122060556427418) (lf 1720444884831944766) (lf 136354743648356))) (node (node (lf 9887797121270329483268) (lf 136901614182553) (lf 1603340847951945796) (lf 3408201)) (node (lf 32437539397651) (lf 1441187619047604256) (lf 68727060930605) (lf 3457393)) (node (lf 123708011454617) (lf 132506252353681) (lf 1085497268139327664) (lf 1523770)) (node (lf 7449468971) (lf 68725718556701) (lf 3514795) (lf 7449468971))) (node (node (lf 5436219409) (lf 16980074653) (lf 66527500755045) (lf 3375445)) (node (lf 1810589) (lf 14228750533) (lf 139104396091597) (lf 3416479)) (node (lf 1368103) (lf 14564368581) (lf 1892535) (lf 126456051843126)) (node (lf 62125695688745) (lf 9298167940976811278492) (lf 3424537) (lf 62125695688745))) (node (node (lf 14295474329) (lf 69823350956063) (lf 66528037642281) (lf 3318163)) (node (lf 10671579287) (lf 181426532859980) (lf 13503584177088541573166) (lf 92369446043676)) (node (lf 57727649128487) (lf 136904298930389) (lf 8255266875) (lf 117661971955796)) (node (lf 106114751783081) (lf 140202833862875) (lf 3326247) (lf 106114751783081)))) (node (node (node (lf 22541666230281) (lf 1396146124410372118) (lf 1013431976714764448) (lf 3277119)) (node (lf 1253401) (lf 105015911309471) (lf 16040960235) (lf 3359083)) (node (lf 87046200935750735069642768) (lf 1712209) (lf 13577312605488242360368) (lf 138549740404776)) (node (lf 59926672416781) (lf 53332555816989) (lf 140203706269886) (lf 139653412798566))) (node (node (lf 1302673) (lf 1116998273120665752) (lf 129757943210180) (lf 3162443)) (node (lf 120409073885339) (lf 12953575601) (lf 59930162339885) (lf 3252619)) (node (lf 2886000675) (lf 6107603027) (lf 811091) (lf 1835104)) (node (lf 91277957943850287122169894) (lf 105181121517887267174711324) (lf 3178765) (lf 91277957943850287122169894))) (node (node (lf 14027071633) (lf 16979959965) (lf 7584161895) (lf 3359063)) (node (lf 6375612447) (lf 179227241136199) (lf 139104127590573) (lf 3359103)) (node (lf 30239724216359) (lf 52232641372183) (lf 25233924200) (lf 116560715481146)) (node (lf 62125695672361) (lf 69825498701915) (lf 3277083) (lf 62125695672361))) (node (node (lf 1237015) (lf 69823216705583) (lf 128108608659625) (lf 3440993)) (node (lf 18144022470681) (lf 15705260236) (lf 132507192058031) (lf 117658213859356)) (node (lf 1333122667527872520) (lf 1117015867454570708) (lf 208915598884972) (lf 136353669906516)) (node (lf 132504104607917) (lf 1144036915530088606) (lf 3522857) (lf 132504104607917))))) (node (node (node (node (lf 141839281831940) (lf 7084346957107568115856) (lf 1585320401457348640) (lf 3260721)) (node (lf 47832447000599) (lf 96114251522628260181950494) (lf 136904835899561) (lf 3391845)) (node (lf 53330676293663) (lf 6241755205) (lf 1144046262788341934) (lf 94569274638376)) (node (lf 15637815465) (lf 8255152219) (lf 16980476124) (lf 126458199326806))) (node (node (lf 92919001391241) (lf 106115288719529) (lf 7181475939) (lf 3506497)) (node (lf 10805780631) (lf 7084410014100092207262) (lf 62129722712109) (lf 3244399)) (node (lf 123708011454623) (lf 7584096337) (lf 132507191877809) (lf 117659287601196)) (node (lf 11879686315) (lf 68725987057749) (lf 3285391) (lf 11879686315))) (node (node (lf 1140957193) (lf 11585104751532957843482) (lf 13208364209916567371814) (lf 3342667)) (node (lf 1279072873855819802) (lf 5704884293) (lf 139104396091627) (lf 3473785)) (node (lf 1368227) (lf 1744981) (lf 2040039) (lf 2064508)) (node (lf 12819226791) (lf 139103322218709) (lf 3293455) (lf 12819226791))) (node (node (lf 5570224147) (lf 35738356244527) (lf 66528037642341) (lf 3539287)) (node (lf 6375596055) (lf 5436399625) (lf 69826572574827) (lf 3506559)) (node (lf 10846928735012546469922) (lf 999917878962077846) (lf 8523849851) (lf 116561118134336)) (node (lf 62126769446953) (lf 69825364451415) (lf 3178785) (lf 62126769446953)))) (node (node (node (lf 4630585349) (lf 3959840803) (lf 123710025212113) (lf 3424567)) (node (lf 10256777031044749778962) (lf 140200686117051) (lf 1925227) (lf 3539301)) (node (lf 35736342732817) (lf 14027432133) (lf 62129856946257) (lf 105564391079976)) (node (lf 58827831877675) (lf 6376087579) (lf 69826438225983) (lf 125359358771296))) (node (node (lf 24740957888517) (lf 106115288604825) (lf 13134568226422340206660) (lf 3227975)) (node (lf 7969822190145161576584) (lf 1441187619047604256) (lf 68727060930661) (lf 3375473)) (node (lf 123708011454621) (lf 12396716473473078755344) (lf 8892402629997261095088) (lf 136350985551916)) (node (lf 3288719399) (lf 68725987057693) (lf 3449251) (lf 3288719399))) (node (node (lf 5435957257) (lf 16980123835) (lf 1071984270166769830) (lf 3211601)) (node (lf 1286299) (lf 6778560517) (lf 139104396091621) (lf 3219847)) (node (lf 15369347241) (lf 186923151433796) (lf 2089175) (lf 117659958689846)) (node (lf 35737416622125) (lf 139103322218653) (lf 3277079) (lf 35737416622125))) (node (node (lf 10537345171) (lf 35738356211743) (lf 66527500738601) (lf 3277149)) (node (lf 10805829783) (lf 1477237857751449608) (lf 69826438324327) (lf 1245208)) (node (lf 1035923583082487970) (lf 136904298930391) (lf 8523833451) (lf 136352327729216)) (node (lf 91882494649641645491191824) (lf 12913288357932669026334) (lf 3211559) (lf 91882494649641645491191824)))) (node (node (node (lf 22541666164741) (lf 34638307581975) (lf 123709622460577) (lf 3359035)) (node (lf 118209782161559) (lf 140200686117039) (lf 7449960547) (lf 3457383)) (node (lf 53328528744465) (lf 15906480325) (lf 62129722499121) (lf 126455112319016)) (node (lf 837765199746654370) (lf 1810525) (lf 1720444884026638398) (lf 138553766936676))) (node (node (lf 112161730035853) (lf 864792845495894168) (lf 130307766132933) (lf 3424585)) (node (lf 50031738724379) (lf 1441187619047604256) (lf 62129722466349) (lf 3482023)) (node (lf 123708011454609) (lf 123159329734800) (lf 1007715) (lf 1572928)) (node (lf 4228243495) (lf 68725718491165) (lf 3522821) (lf 4228243495))) (node (node (lf 10805715081) (lf 12953428125) (lf 7047274597) (lf 3391829)) (node (lf 2214846491) (lf 15302492357) (lf 139104396091565) (lf 3441021)) (node (lf 25841275035683) (lf 14832804037) (lf 1761463) (lf 131953610063926)) (node (lf 62126769446959) (lf 9298154428528259072156) (lf 3490073) (lf 62126769446959))) (node (node (lf 10470228114) (lf 34638576148527) (lf 7584161833) (lf 3342687)) (node (lf 12819095703) (lf 1794253) (lf 132507192090855) (lf 94568469331996)) (node (lf 1333122667527872550) (lf 123709622493337) (lf 8255135803) (lf 125358553464916)) (node (lf 132504104607919) (lf 123710025195679) (lf 3408169) (lf 132504104607919)))) (node (node (node (lf 1677860873) (lf 1396149973036613654) (lf 1013431976714698912) (lf 3350935)) (node (lf 153933775577110) (lf 140200551866543) (lf 130857723322538) (lf 3441003)) (node (lf 87046201075363972919820304) (lf 6510223437) (lf 13577312604388730732592) (lf 1409068)) (node (lf 1351106279510458380) (lf 68725718605909) (lf 3187075) (lf 138555109113976))) (node (node (lf 1433745) (lf 1531963) (lf 1892455) (lf 3195211)) (node (lf 837756402579759250) (lf 12953575585) (lf 68726792233005) (lf 3375481)) (node (lf 3422871587) (lf 5704933395) (lf 811059) (lf 1867876)) (node (lf 11879702699) (lf 123709890978005) (lf 3162383) (lf 11879702699))) (node (node (lf 14027202705) (lf 105565599924380) (lf 62129454243881) (lf 3408215)) (node (lf 2080595991) (lf 1753287) (lf 139104127393965) (lf 3383707)) (node (lf 56628003282983) (lf 1540282755446358086) (lf 3080313) (lf 117660227125306)) (node (lf 35737416605713) (lf 53332690034719) (lf 3326235) (lf 35737416605713))) (node (node (lf 30238247673875) (lf 69823216705567) (lf 132506789404841) (lf 3473761)) (node (lf 35736342749213) (lf 5436448837) (lf 140203907735727) (lf 125354795368476)) (node (lf 11879653543) (lf 1117012018962530456) (lf 208915598884956) (lf 138552693194836)) (node (lf 132503030833297) (lf 1843297) (lf 3195179) (lf 132503030833297))))) (node (node (node (node (lf 1335443) (lf 3959873587) (lf 1585320401457250336) (lf 3309873)) (node (lf 47832446984211) (lf 106115691405495) (lf 136905372803241) (lf 3424613)) (node (lf 18143888220177) (lf 7315497029) (lf 1144045712696983726) (lf 1376296)) (node (lf 8560118009301034123400) (lf 6241869851) (lf 2089087) (lf 131955757547606))) (node (node (lf 10201727113) (lf 106115288719513) (lf 7181492323) (lf 3522881)) (node (lf 10268893321) (lf 9371806279240076607646) (lf 68726792478821) (lf 3285391)) (node (lf 106113677893785) (lf 6510223377) (lf 132507057856721) (lf 123156845821996)) (node (lf 1417357) (lf 53332555767837) (lf 3350935) (lf 1417357))) (node (node (lf 2214731789) (lf 12819325083) (lf 13208337187768711561254) (lf 3440973)) (node (lf 10478164982626875817996) (lf 6778626117) (lf 132507057873069) (lf 3506553)) (node (lf 11611218083) (lf 1531274456545771588) (lf 2040023) (lf 2080894)) (node (lf 16040583343) (lf 123709890928797) (lf 3326223) (lf 16040583343))) (node (node (lf 1237139) (lf 35738356244511) (lf 7584161893) (lf 3359067)) (node (lf 6375858207) (lf 5436383241) (lf 69826572574823) (lf 3539327)) (node (lf 10847144907794660253730) (lf 123709622509781) (lf 8389615723) (lf 117660629778496)) (node (lf 62125695639569) (lf 52232909938719) (lf 3277089) (lf 62125695639569)))) (node (node (node (lf 1170973287317045253) (lf 3959840787) (lf 123710025113761) (lf 3473719)) (node (lf 10256777044239291965458) (lf 106115691372719) (lf 7449976939) (lf 3359079)) (node (lf 53328528777233) (lf 14832771277) (lf 62129856946225) (lf 117659019165736)) (node (lf 10994736881380318601250) (lf 104576584825608357357961242) (lf 1720444884832075870) (lf 126458870415456))) (node (node (lf 42334217805837) (lf 136902151184553) (lf 1603340847951945826) (lf 3342663)) (node (lf 1269787) (lf 175926223028272) (lf 62129722662957) (lf 3408241)) (node (lf 106113677861009) (lf 132506252353741) (lf 1085498367919390896) (lf 138550008840236)) (node (lf 4228259887) (lf 68725718556749) (lf 3482023) (lf 4228259887))) (node (node (lf 3288604689) (lf 12550774941) (lf 1908841) (lf 3227987)) (node (lf 1319069) (lf 11953940565911115702276) (lf 132507057823949) (lf 3375485)) (node (lf 15302230178) (lf 121510599237829) (lf 2089143) (lf 123157516910646)) (node (lf 62125695688749) (lf 139103053717709) (lf 3375385) (lf 62125695688749))) (node (node (lf 14295441555) (lf 69823350956087) (lf 7047258153) (lf 3211615)) (node (lf 12819112095) (lf 1477237857751433224) (lf 69826438291503) (lf 116558433779736)) (node (lf 1035927981531652258) (lf 123709622509721) (lf 8523833435) (lf 138551351017536)) (node (lf 106114751783085) (lf 12913288357382577635358) (lf 3227943) (lf 106114751783085)))) (node (node (node (lf 1677795333) (lf 1396149973036711974) (lf 1013431976714764496) (lf 3391803)) (node (lf 819742003801809042) (lf 140200686117023) (lf 7449960491) (lf 3506535)) (node (lf 53330676293657) (lf 15906611405) (lf 13577312605488510992464) (lf 131952670539816)) (node (lf 1417261) (lf 53332555817045) (lf 17114718399) (lf 136354877866086))) (node (node (lf 253969) (lf 1116998273120780440) (lf 15906709733) (lf 3457353)) (node (lf 10404368998033204142098) (lf 175926222913568) (lf 68726792429645) (lf 3359091)) (node (lf 7084274890716363292816) (lf 131955422757008) (lf 1007699) (lf 1736788)) (node (lf 7449468967) (lf 105180088500219139439820828) (lf 3547567) (lf 7449468967))) (node (node (lf 14026940553) (lf 16980123821) (lf 57731273498665) (lf 3424597)) (node (lf 2214846487) (lf 1630279) (lf 132507057627309) (lf 3506557)) (node (lf 30239321546787) (lf 120960776315076) (lf 2039929) (lf 136351656640566)) (node (lf 35737416605737) (lf 1826911) (lf 3522841) (lf 35737416605737))) (node (node (lf 14228357266) (lf 34638576148511) (lf 8121032745) (lf 3375457)) (node (lf 14966841503) (lf 1925325) (lf 140203907735787) (lf 1277980)) (node (lf 1333122667058085896) (lf 136903762026649) (lf 2072701) (lf 126458065109076)) (node (lf 132503030833321) (lf 140202833862871) (lf 3424553) (lf 132503030833321)))) (node (node (node (lf 2751602697) (lf 12819292327) (lf 1013431976446263456) (lf 3375425)) (node (lf 153933305790472) (lf 140200551866527) (lf 1941613) (lf 3178861)) (node (lf 123705863954589) (lf 7583965261) (lf 132507192107241) (lf 100067101294636)) (node (lf 1351139265060642858) (lf 51133398294557) (lf 3195139) (lf 1351139265060642858))) (node (node (lf 1433759) (lf 11584834533905444192282) (lf 61029808365639) (lf 3244363)) (node (lf 1286173) (lf 12953526433) (lf 110016382146554406048989228) (lf 3408249)) (node (lf 6644097059) (lf 6107619411) (lf 679987) (lf 1884262)) (node (lf 12819243183) (lf 139103322218715) (lf 3211535) (lf 12819243183))) (node (node (lf 7674638256168252833928) (lf 138550948757660) (lf 8121032807) (lf 3424599)) (node (lf 4228112411) (lf 1884359) (lf 8855504637150434525356) (lf 3408255)) (node (lf 56628540153895) (lf 1540282755446358038) (lf 25233924200) (lf 125356808634426)) (node (lf 62126769446957) (lf 69825498701911) (lf 3490077) (lf 62126769446957))) (node (node (lf 47830433718291) (lf 69823216672815) (lf 136904835915945) (lf 3490145)) (node (lf 53328528793629) (lf 6241787981) (lf 140203773452463) (lf 126454307012636)) (node (lf 11342766217) (lf 1794139) (lf 1711436586065690716) (lf 139652204838996)) (node (lf 106114751733905) (lf 53332690051105) (lf 3522861) (lf 106114751733905))))) (node (node (node (node (lf 1327250) (lf 3691405347) (lf 1585320401323032608) (lf 3359031)) (node (lf 47832447049751) (lf 106115691405487) (lf 1117024664621465828) (lf 3457381)) (node (lf 35736342732825) (lf 7315628109) (lf 1974385) (lf 100066832859176)) (node (lf 32438747504683) (lf 6376087635) (lf 69827243663455) (lf 136353804124246))) (node (node (lf 11275468937) (lf 101717107875993) (lf 6913024035) (lf 3547567)) (node (lf 12416458905) (lf 1581121) (lf 59930565189677) (lf 3309935)) (node (lf 123705863938201) (lf 7583965201) (lf 1085498367919587536) (lf 125355869110316)) (node (lf 1433647) (lf 68725987057741) (lf 3391749) (lf 1433647))) (node (node (lf 2214731785) (lf 12953542829) (lf 13208364209916567142438) (lf 3457357)) (node (lf 1279072873855819788) (lf 6778691653) (lf 139104127639781) (lf 3539321)) (node (lf 15369314467) (lf 186923151433810) (lf 2039991) (lf 105565330604086)) (node (lf 1450033) (lf 139103322218701) (lf 3211543) (lf 1450033))) (node (node (lf 1269907) (lf 69823350956091) (lf 62129454227497) (lf 3178845)) (node (lf 86441664369572614550798358) (lf 1477237857751449668) (lf 62129856897071) (lf 85772107743256)) (node (lf 100616656707747) (lf 136903762043093) (lf 8389615707) (lf 125357211287616)) (node (lf 62126769446929) (lf 69825364418591) (lf 3359011) (lf 62126769446929)))) (node (node (node (lf 1122313) (lf 1499191) (lf 123709890961617) (lf 3506487)) (node (lf 100615582834835) (lf 106115691372703) (lf 7315742819) (lf 3408231)) (node (lf 53330676293661) (lf 15906513101) (lf 62129856913457) (lf 123156577386536)) (node (lf 129205167038635) (lf 14967087323) (lf 1720444884832075838) (lf 131956697071716))) (node (node (lf 9887797112474236461060) (lf 136902151184537) (lf 1603338648727339076) (lf 3375433)) (node (lf 32437673631771) (lf 175926223028256) (lf 68727060930637) (lf 3441009)) (node (lf 123705863905425) (lf 132505178579089) (lf 1085498367650955440) (lf 1490998)) (node (lf 7449485359) (lf 51132995575837) (lf 3490053) (lf 7449485359))) (node (node (lf 5436088337) (lf 16980074669) (lf 62129454243941) (lf 3277139)) (node (lf 1286285) (lf 125908377247941) (lf 132507057823917) (lf 3391869)) (node (lf 15302230184) (lf 14832836821) (lf 1892567) (lf 125356540198966)) (node (lf 35737416622121) (lf 139103053717661) (lf 3408153) (lf 35737416622121))) (node (node (lf 14295474323) (lf 69823350956079) (lf 8121098345) (lf 3277151)) (node (lf 14966595743) (lf 876635) (lf 13503521126143666995246) (lf 139648178307096)) (node (lf 1384489) (lf 136903762043033) (lf 8523833403) (lf 139650862661696)) (node (lf 132503030849709) (lf 123710025195735) (lf 3309863) (lf 132503030849709)))) (node (node (node (lf 2751537157) (lf 1396149973036711958) (lf 8302034753247350751392) (lf 3522875)) (node (lf 963870386419851410) (lf 105015911309487) (lf 109412288176133265261609002) (lf 3539303)) (node (lf 53330676293649) (lf 14832738445) (lf 13577312605488510992432) (lf 136350717116456)) (node (lf 59926672416811) (lf 68725987057755) (lf 140203773386943) (lf 138553901154406))) (node (node (lf 148437157003280) (lf 1116994424628641944) (lf 15906676933) (lf 3490121)) (node (lf 10404369013426501148690) (lf 12953575609) (lf 68726792429613) (lf 3391859)) (node (lf 1335331) (lf 5839167571) (lf 1007667) (lf 1753174)) (node (lf 7449600047) (lf 105181121531399715726917660) (lf 3178761) (lf 7449600047))) (node (node (lf 11879587985) (lf 16980123805) (lf 66528037642343) (lf 3473749)) (node (lf 4228128799) (lf 6912925767) (lf 139104127590605) (lf 3539325)) (node (lf 56627600613411) (lf 1761367) (lf 25233924200) (lf 138550679928886)) (node (lf 26941055115281) (lf 53332690034775) (lf 3195163) (lf 26941055115281))) (node (node (lf 14228357272) (lf 69823216705591) (lf 132506789404901) (lf 3408225)) (node (lf 1318945) (lf 1925339) (lf 140203907735783) (lf 102265050841116)) (node (lf 10920940892388331929608) (lf 136904298930329) (lf 1711436586065690716) (lf 131955623329876)) (node (lf 106114751766673) (lf 140202833862815) (lf 3457321) (lf 106114751766673)))) (node (node (node (lf 2751668233) (lf 12819292311) (lf 1013430876934635680) (lf 3408193)) (node (lf 1261025489527685128) (lf 140200551833775) (lf 62129722712165) (lf 3309933)) (node (lf 106113677910169) (lf 62128917192781) (lf 132507192107217) (lf 102266124582956)) (node (lf 1351139264859291660) (lf 68725718605853) (lf 3227907) (lf 1351139264859291660))) (node (node (lf 11678236816) (lf 11585104751532957909034) (lf 61029808136231) (lf 3260747)) (node (lf 51129505521691) (lf 869299194036617376) (lf 110016824868412175078228012) (lf 3424633)) (node (lf 3422904355) (lf 5839151123) (lf 1666398938913718322) (lf 1966192)) (node (lf 16040468655) (lf 139103053766869) (lf 3244303) (lf 16040468655))) (node (node (lf 1812127763) (lf 1564735) (lf 66527500754985) (lf 3473751)) (node (lf 6375596059) (lf 5436399685) (lf 1957999) (lf 3441023)) (node (lf 56628540137507) (lf 1540278906820018198) (lf 25233924200) (lf 126456320278586)) (node (lf 62125695672337) (lf 53332690001951) (lf 3522845) (lf 62125695672337))) (node (node (lf 30238650343447) (lf 69823216672799) (lf 136905372803301) (lf 3514795)) (node (lf 35736342749209) (lf 7315529805) (lf 1080995317913796782) (lf 136349911810076)) (node (lf 15637749927) (lf 6376104027) (lf 208915598770268) (lf 123159664394326)) (node (lf 132504104607913) (lf 53332555735073) (lf 3440943) (lf 132504104607913))))))
set_option maxRecDepth 524288 in
private def p2484982 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xda2ddc5bb006d16ce2df8036801b16cc00645af8b5e00322d3c5a7001922a616188a8915711bc45547e584561f9247fc4510f89212610288489047088c411482d845e20b242cc33701060d722e0c5c1006d000e00188590b8d16762ce80028c2b185436886dc8c2f189c30b46138db6184a0dec05703791ad62b187bf0aed1a9636d86b483df07ec0f7803e8c770bc4277863b0d961a82301c7ff0d75179630186a50bc923f6049836291f7158c2ac87b10aed23e6234855c91ef0f9c1f188028bc7178c01b48f588020b7c1ad45e38b761b242f148f38f6215ea30cc15d09ca111a140c2810c3200da2e0c6a50b8123c6109835e91df0d6422248ed89aa14b2437c0390266091c43743d3817a0f4a475c5630af5234e46985588d7f155c329c6bf0d7a1b0436886d30ca618e42bd48e991ba0c5c019484b909615ea473c337068d2396147828d007d238e12f8870904311d422e8712854307f4410429f853e0a8401f48e1861a0cd246fc6590d752376011805c91b7117444548d98d7e1af436086d10da6194c46bc57b0a6a0d1246ac33706bd234e3d8857e91a30c8c28d48cf88e21562466c56311971efc2bd48c983fe0afa1ebc33d07ae0d6a463c5630b211a0e35f86bd0d821b44369868310d918a635c8628918b06ac10a48c38106027232ec6bf0d821aba2d5c4030b561972460c4d10b0520961118824917f1a3436648bd890a158245dc56911730eac2bd46438c860bc245bc42108aa21ac2f9842c8f33150c3cc48b5845a1582459c3bf072122c619282ea915f118c25587b4915b1f4c2ad48ab8646157c40cc8190d7d22a622c82c911521114220815f09c21f0a454c425084e1f0a453c07f00f61682448c2c71121212e4258346904f020c10b41f785ae11120f6c1f703da00fa2eac109080d174e41385d28ba31b042e845b58b6a1752452c1dd0c4916f62de803691470b5c450c421088117de310860b10e116b62d685f6913f1f542ae489d8d76157244dc10f0c49226629c842c91170cdc2ae8811068d17d636085f48b53222c2d488978d7a157244ac42f0d0e0d2231ec63d05e1224e08382ae9117194c341888a8fd31fa432945f3903e17ca448c4210855223e163846508612236163888b885e14e41a44889874a220a443c1e30569221616387e091070b1c1a54881821221fe00f80a090fb11742ae463f8cd6168e17885a30c7d21ee00f855f10ee027243cc55f013621de36288758cfe174a439c09b05561f3e3e785d090e3057410a486f807607dc15282be90db10b4299857890d711540ae81728fd714dc3f5486982ba11840ba46598db61962433c12d03fa08ac15f4283806e0a0c30cc5c10d4a1862167c2cf05f12196098841e90c703dc157486184da0ab242fc46f0abd217610081f3007d18e629a83468b37166c31c82f090b713941ee859290b31b2c2ce48578ac615e2249c48d092610aa42ac33706b9214e174804b05cd21462b7823e909f14dc2c8484d88ea157a425c6d30cab1b0432a484984ee085a423c4eb0b19211629b857a8387070c0c2483589ca14522eec63b05e116c62d885dc853b20d42ad429b85360a7401f476f84ee1dba144c24d0e350a1e143828890870f742c8429782d20a5c110418d83360684248818c819b0334055484185260a5401f483f8286061241ec49d10770e4c2c1483986260c442c1483786ee15822d6c5ad0d8520d63e882b49067158c25b85788c4b189415a48318ad215ea417c42108a210ba416c13106ee02aa415c42108a210bc414c7af0aad0a26144803e8d0f1a1c3598656904b05a4412416782ce0882413c67f0da906f60de80ed007d20961468220904707c40b481848bbf16d42ef47af8f5e1a0a410c1f1007d207e3688682903b01b440dc147000d206620385ab8b5619e240bc5630b1d1f8619b83488c4b18943f08558902b118c2ac45d78d96175a409c00500e917ee36585fa90231f1c35e480f82961c6a406c22b0e65202e22885589013115c2ac46858d821a12403c1ff0a511fae3f582ac8ceb1ffc33a480584ee1642401c03705e216f4365863a8cfb19fc33e46cf880619de36786d10ced1ab63eb86ac8fd7163c36cc7eb0db11a4636086908c2316d43084801874a043c20147ff8db61b623fec6910d821b7a3fdc6c10d7d03c634686ba80d303c403480948ff30f7420147f7820e0ad23fac3d50b191fce36f860b8d82182a3f8c6df0fdf1b0432e47ed82ba110a3f5c6db0c391fa636885ce8fcf0ec42bd46b58d6a14fa3f2c1ff023e0afa316c4430a7608622e2c62d0b4b00dc2d285c48fc70eac20147e18b6a1b1a3efc115055d1f761dd83c105f11f663ec82ae8fb70454157857b0fb3187c3ebc6d10d9d1f5630386ba8d1b1b6c34646078db6181a3e9c2af0fa31afc3e7c6c10c411f3606380c3005602c405785a1800600dc2ce86cb0b79167e00185a10b3d1f2e35986868f9316d431247c78da2194a3e2c42108591f0e00182f10b3e1ae431e47c18786160a3dfc6cf0b521af42ad47bd8ad215e221bc43706a91eee22887b988421ede2ac86bd0b521a0c21647b58af21ece2ac87b18d9e1ebe36886bc8f5b00dc0f485bb0d9218023d5c129023a00fa3d4c15d08861e9e29d82148f4b0d7429e82168f470c7c1d484068f430e641eb84028f3f09843cec1dd0559) (ReplayFast.packedGroup 6 0x116422049bb8106209c29e835c93731a3422041bf88fe10e418585310a4e06fc28249b78fbe187432c87ff136b0d7429a8842935326a421c49b388a6108432d89b1903e10ba4d7c4410d2a1a4432086df06b614d44c749ad866e0d1c1ad87c70cb526ae3438344862710cc18982d28fd3041c1a387e9013517de0f1826d0bee21824d4c83905a1269e36385b511012696084809a865f0b5c19749a38c821a5233dc5e90cf5268603c83d50c8d267e135899d82060aba4cdc083013518362ff860c93330b4c1aa499787820cb420f4013802602824cac5370b1d108e253842293270cf419f87c287cb0d7c1b0833f0b3e18f41f285b2930f076425688b691db081c104859c865f1184197853b0a7221c44c3835a865f057422286970d2a184432088710a7a0d6a0fdc1fb065e23b2356c8570d5a145a4c8c15d02ed263e1ee858c931b007c434498b896e10b24c4c24100be124611f8241092202d42ed8642930f190430747db87461f6a4c2c27504e616ca4c1c3b111992606301855a92ff1b4c32a834492fb0e8c465497b8c0616424bcc0d501c6100a069c26501a60aba4bbc1b5035e05ca4bac5690fcd034e069824092e706bc31d492b840a01fc49549718a7211124b7c1cf04de0ab24b6c1b7100525ae246880292d31c6c34fc2530de918161028870897b09dc2c741eb8c0a07aa178c4bd05e21a7a4b3c1e10c7f044415a43b58c7e0ed24b2c0db0481258e1d684af0aed046e08d870492c325844a4859e92c305540b9467f842a19fc10b49458a6a15c42b989470c8525063e8855a8237046c3a1493181fe0aba495c275042d046e08d87348b9b078c156411b8dd6173408d87309243132c2c14909924224223ccc55b0d7a1f1c40f8798820b006408280a09243135c17c49098f1e134417c411b88ea046a1c6c73f09961cea08dc11b0b06157c39f86bd103e1f1c265827b8f321cea08dc90908e2157c35d87ff0ade24bc36186350d7a1f1c36385b5128a09ec2de85a50ce60e3449582670e66095412b871b0dea076408d438d88e2157c36385b510fe042449086f482370e34498811a925716442c7893507d2138c19b892a823716f42b7851b0a2e2534271887f0bba0e3408d492184ae2504399490988e2157c36186350d8e1f2435d865912121d1449085828d93076436449218e721274490873304aa1c6c0ec851b0632106c2a689609243078c156854d04c21cba484c4710abe1b1c362867d0d7a207c3e385df1282160c24e873304ae1bd448481091242243a484c73b0dea2264484496187aa1ce439783f510b21cda4afc27f04fa16f24aec01902220282453c51b114e0ca42de495b821e0aba4acc47103c6255e2ac89558d8e1f2415643b7928e0eda4a9c2670d35254600f8174929f0e54201494d85fa0bec1a5494b83a206cc0b94949802605e24a3c34706060d221dbc5a30cd60eda333c9350b761704333866f07d20cdc3f0834706060eda4a2c55b0d8e16d400c80a1009a17e42388178871b0ce4059839d126a0e324a1c93507d1250608a847103c6189249fc0ff04ca0aba49ec1cf04c60ab213dc56f126609ec04d493b8dea24e612c871a926f03fc071809a926b0ce41bf834680070cdc19d8003011909ee2b780e304f524ce06b80d90b21046e2f1811a9263128c25985dc914f146c28b831f114d24be2b7827909d2163a2e6c5cd0e0924b6133859092570d2416185dc9253099c48345cd8b9a1d02493c3d5124b13942c6449f893e108e211842c92470ce41ca834684f709ec2c84921874a030c201891f815a0f541c8491d84ce224a48dc59b0b7124662368178922f09bc13885b286d70dac39c491585d210bc318c81f0c61244e345842e91071f1c44145cd8b9a24462a3872e921f135c26382f8921b15bc133884289ff126427f490b8f8e0d2a484c3a5068d241e2b7888e920b16343f8835a92070e541d0864292030c9418d86d0914f138c2ee488f89ca163a319c6330d5d22360ae887b884211123ccc46d111917362e687308e570c6428d45cd8b9a1d0236dc2550e551b461ec83e110051b2e00c811301411b2600f86c88b9b173437545bf8312109c2df46c988e605e2360c33b068d1ae612b86f48d6f12b444746b3863e200a358c2d506c51a6e0ea82ac8b4f00ac16480170b4d19fe0ac867e8d3319bc1f4466584e61992349c1870b4119fe0aa88a68b9b19c4041867f0b9a007c04e467f810608143038849043205742a087988ce3151439b45c58b8a0b62334c1dd0a3519961028159042919861d5810f0185193e0e984a1100519362d286728c8f0d8c2a782dc8c8b108c352461b88ea21ea2f8c61b0be1176e30d85da85e319c417840378ce200da1a0c6b9068117b635c85ec8b931ae42e4462b8d7218aa2eec6cb0bb91676365859c8c4f1b2c33445bb8d9216ea0a0c6270281039e31380e6801b189c00645f98c4e17e22fec6270bf918ce36086328a7f1b4429f45a78da2169a2d7c67f0b5d190633f86608c6f19fc31b45c38d66170a31ac6b30d6117fe35986928bd31acc31a45e78db6179a1c6c6db071916fe36d85be8a7f1adc29f44978d36125a2f3c699092d0e36332838c868319341a045e18c9e0d02184c6450611170e323830885e3190417841b98bfe06e20a0c5e9028116fe2f3814081cf178407340378b86)) (q (ReplayFast.packedGroup 6 0x78c238860e95bb1bd456dcacd12b52b662358556951b1e24546877a95af075415a4ad580e20de2517c10d145d2b4e07d810b0b652b46138899c959f0f744e44acd84ce1cc2565c31114a52b26391890d0e3d2b1e5618742958b040c2014ac38ac625f2529c2d113cd2626529863b0b1925964b2898891e723cc2af4ac1803a0baa55fc06d000d047e096811f007d07d623d81f4957b09a40e982ac9577016c2944ab980e21de255bc48d12e52ad603580068f1f11bc234878e95670c0c1734ab182a22abe12f8220955b07744fc4aab87862a9a219c4330b050fb633983ec9553101c1bf83ec954f0d5441c82d2954b015402d81848be717cc2174aa388060bf4202460b87ba182a550c083137d2a7e13082ac949b0b5c52649cb822e272a54ec15100f2088254dc7d711d5282e2318a0a8a2314441564a998c261f243eb8241055a034c2bd838513b11ab60ee84b10d592a5e16b835a952b12bc2bf4a93895e2a461d9857e951f12c42bc4a8d87ba2152545c39311d52a2607b811a950f092c39849b3858e0cdc1ee82d713660d6a542c07906c12a0e2c1839311152a06130895a94ff01444014a7d822e169253dc15d043529e61d588cc94bf081452f46838d06156253bc49d10ad29d640f889094e71b4c34288fe94e3076c4014a6f820e0a72536c5dd0396076c2de4829841201ec10c47c588ae20a43e24a6b8e761c14235874094d3038404d4a678dbe223a532c7af105d26d639f81e30e091c3e2b188428dd31c3c38687190e0e1c4c37483dd05ae020c4da4a638e7e223c39e4a61803a22c252fc27704292976301884293d7167c4f54a5b8a5e0c3c2944a598f6220ca52bc469058e283a52ac7fb0aad294e2c881b70b191a9e01b86a6811b17042e5808c94a312d44014a4f896a0e9c2bf4a038ac6284442b857b096a0e5c401484b87620cdc42545e38bc6046234bc42102ba115422286970d22184436f89e1909e21c2434c01f0bf221a247ac63705cd063e0c784c509e6126a36ac377046222f205cc0b9072119561df85828c67079431941bf899a06fa1a2c3a30ac615ec3668659066e0f743698655068a1b5433e88f48c1f0f7430749d983ce2762319c4730c65252e233894a93b715b44f041d183a2276a451c44f114516fe10585be9123114c44849e78996280a0e0c1c1038a126a3f4c3b10fd1225603280aa8693279c1a4481b866e108422982c7112901be037881a916b120c45a49a581062692526c32308b20b9a525c5410e8929160ae8a44949307940b94a478072008c04b80aa948b11843064a3394661cda521c30b066910b621084530859290622c82d7137f196434689bf06bd1b6e36d879a947f01bc0034a3d895612b4411ca390e85009601d8025104528ee03280069473095438d47c5895a1f1251bc4b1101d28d60a5871c94671164272890490f7114c43d45e78316179a2bec7d70af928c61928117080d28be192840483ef114c21081f6945b0b1416587c294570f74421853506b528a62b1858c892f13840c58496944f19043444a2585ae020c45384408cef0eac087867691af1f1c3eb88d68cef19dc203497192e20d7a511c2510de928862588856943b09bc276858e93c712ac4f18a1c943f0924398490784ee241a50ec4ab0f89286e1f0859094331f5c4ba4a17804e02aa4dbc3b111cd1b3e087856307561b3a45cc563117126be1ee89b6920b0b5c1ee89af0a6614e44824a158ab609b44bd4a1389a2130c17c406780ce0e42508c565094a15e2507c3490a7210aa3dbc53b0f6d27b61cc83d908050e7e1cf89ec941b16b42ae4a0b895628262ac8a078f62215a502c5ed0b65280e23b84389403012c023840493ff117c2ac49fd92e20d6a300c0f1088d07d60fa852882b309a413585a50b7618040ac8397074e276432181e913f71594254857882b316ec300857b0afe15942b38159100612ec0f449f9822a0ad236cc0f7057d197e27588028c9f231c36c87de82b312bc327415582b205542d0460d81060b5c32f835f0a7a14e410c860d0889197e331865f0c2217fc10c853b088927de16389b313e5173e2e787c711cd27d629e835e93e7020c16b88d493e3020c04f42a585f6200a079c0f3054918c6215863105cd27be1cb89ed8ace15ea4f5c57b0af20c1c1cb863c93d30ab415a899f04d2045c40149c783c2271a4e8c47f0ac11fae27289d08bef09b42fb84e503c61faa4f3c5ff0cad2796258857e8893054422449e38d0a1b4c42b47c5889e1f124f0c33d07c6139416b890493bf09bc4eec2711005276e22d84e70a31275e25089d693b3074c327880313af15942bc46cf8d9e15ea3e7c2af0f9e027a41ac32308b220d24eac1090fc5274e0a884468cef19dc2bf4633803a0c9c4e686330a31274644789cf8ffa111a45fc4ab114622fc42b49cd88b20b5c17540898b920222451c4e5114526d646387f106c11f6642b826d0fb1229e4d18360812b019404a4679911e14cc220460f8c4219e435786df0566164c4218103022e13a4271856d1006229c19483070801182e307860b0c821b7c4da45b985a210e2017c5bb0b7200ba4e5c1e70569270e2b589c293930cdc1ad462f85ce1104346862e938f045c15a49c589ca223c2c9856b0da1270e2b68802938301e41b149bf8a721102359c56d0b190ca619486b2937b) (ReplayFast.packedGroup 6 0xdbc45e847d0a8a1cdc39f86750e7919a64d886690a8a26c2334c6f50e6e094448686e30c822b3c16b8aea88cb119425683230cd119d642d867510010dbe05e836f15be2baa23ec47d0ac126c639a89b10e65228622888a09363278413680990e82156c45686bb0d7a040c08b810f0c0e1ffc3e386f504a21cc42b78205142a0ff410a89b1042d2b161f08ac49537045c1598051080d26c61a3853515da163c2e581b50b810ca619487388c1326c430448ef84da117c4ff86bb0d8e23bc4fec5f906ad0ca619487328d53118416b89fc89df26842c843298e0a13bc58a8a9b01121cdc39783dd04da01c41948b050c3913be2a28b148653256c37a4321865213bc31d86a90642169258bc6070ffe085c4d088c6962b1c143a0808915361cbc1368b0f109a043c3e94af5877e0b3a54dc73315361c12576c3370676022a55ac5c90d82239c0454a9b956a2a6c4f08af504da2bb4582c76915d52bb6087861d055d2a6e37a8735156a2bd44f08aed04da2a6c3a14afd8ade297c3f9859095db2ad44f082510e6208141368aed10e22baa57ac3dd0ce12bb6303861d16092bae2a1873c95370e8c4638a9b0db927060ae845f088e18b416a89c0956b2ad43994ae982ba297a56ec1ab035e265410a4ab5956a1d02400c3dd10012ad655a89e104da2ae608788ac956b1bd43a08aeb0e0a278413682590e82156c36387c9055a2a360ea871a94fb05740fb4a65820629f24f0c0890e5d1e5641084610f29277602785e291df1a34303815d08be1da453d87a711dd0d5e346860704da0574438876914f61ea410480e309da0d5a3cdc04d15b91e1e48082e68eeb137c0a8844a8ed3181c3ff89e08ebf21f41638a648d9f0b1c41743578116172c2e081e102e50d1621f85188533077414e408981121d1214bc2e902cf17a436140898a8e1ce43b489dd01121e6c2a9878707ba059c36786fe82cf1e6c1a28ab88113154404440cd8d76156a044c9dd0aa60224066816707ba2bb20b3c78914f21be2066c96d0e69022603889dd0aa60d5c1138ae907ba0224011875f019a01e414b803f0532059c55a408993ba154c574808900f21dd42ad86bb0cb22bf454640cd95d20f7457a408986ae089c04480cc95d32ba43b849dd93ba1da63b5855106ae089c3b4855315e61d92517c45d05ae28ba4eec55113b92a16234873a93bb2a142a989dc950b01c42a98357044e2a1439e8b138e6e2bce22e8af2950b1e543c3825115092c46078855695e70b5c1ee8a2f945e155a4eec73707ba1d044ee873c945f28bc35d4a858ef22bcc3984a2f8cb22a1451748a783ee0b5c4534b0f80e21bd2586caf70e790d5e2a3835696171bd4038873495d72b1c39a477595d61dd21abc3571613154439e4b078ab61b1c37a87c912b52c164a98938921b1cc448687369607078408b829c86af0d5c39c471383ae1c4a580c1d50e3d2bfe127871a8f43108422a898a86af1ccc3a083570e6a01c43d086f4908f1f5c45c47a18aa61cdc08783dd0ab60a7435d86c70d8a1ffc3e4867d15a20abc2028aa30f42211a57ec56307ba156c46686bb0d8e1b141d383970ffe1f2433e8a1d14522b442758803022e0ad456ec05108090d5e39987410ab61aec3ff83570e62243456a435795ba0d5c56a4add84a22b1a1abc3dd06ae10ec2ad896d0d8a19f44008add0de12bee18c8406929f0f644a7408981121d1257cc6a109e102262a3808886930cdc163834911452b7e39b87350dea0f7456f4af794661cfa579c90d05ae1b8c3208ace8113022439c4ab1855e0ab402681cb0bc528be3ff8ab0812719f43624089945e02241ee85530ec90226517876b0aa21da4044807901262bcc3b24089945e1dac2a887690112089c2a9876508ba0b5c57785570d762ac632c868d06b614d429c859115621112517ca2f0e812bd639e873715e7117416b8af18aae237c1b04aed80e227743cb86cf0df91d7e576875e95df1174571484784de01444e18847100528be51783dd15ab154c39b4a2f8aa21cf456a855313bb1bd439b82d708ba043c5718557120a1aec36284eb09da196433e8a2b07ae28bc55189dc95ab154c56a4aed8e621cdc22e8ae312192bae561879695d32b0c3c4496d92da1cda573c55708a21cea572c85512f7237c2ad45878a66161c221475f8f2a1d7c2b7826712f6156a496c56f125926ae21082c7135610ba571ca550dbd2b7e16b810f074a16ac567408981122b262a3874092db0d143a140898e66022439c460f855a0abc0f085e28113183c2a8820f01321d1439e87050e86117c2ad86bb0d8a19643ff863712da1cdc1ee870f04e20b5c1ad8a6106c20cfc044891692db1d0c1b48ac30e691c4e50081788c1f1ccc30787388e1b011c2f1460f8e8a154c2a88ac90c1e1c4c378870d021e0f742ad86c70d8a20843e4867d145e241456882af0f422a8c275896c8c1f2b242a985511042157c35d86c50cb219f439b83dd0c1e09c4137873d0dea241416b8a2f021e13ac1eb85a51546190a307c3dd0d761ffc32c87fb108628ac2c9856b0ada183c56f810f05ae1bf256ecae30ab61b1c3e4824f15b92b8e39e871b0dea2b8622f81d511352b7e362867d0d8e1f241598aa3039e0b5c31d4ac98aa6094456487090e1a26044864ac98ab61aec3ff8adf04b22b2256fc55b0d8e1f244a987308c1f))) (q (q (ReplayFast.packedGroup 6 0x146a159c3070921096625a842a83cf0acc43981e70e62183c2ad86c70f92247412c42b390e62b3206dc0db00be023205bc39d016d09660f3855b0d8e1f2415986bb0ffe1af43e385b508fa0fec12c8575076e1442271c6070ffe265441342598a0e138a0f3c62110e625b4366847d07f6141c36b84e304521bfc3ce8259055a0abc38f871d03ce074c102856f0bc6185448946ff8dfe156c37b86bb0ade1ffc49b47e190221f824d5c0d5126614dc10b496d8c1e25044b688730a0e1b5c1578abd0e6226ac4b6860f0a0e1b5c06686070c261ffc56985ed12522786102856f1586297a4d5c60f0a0e1b5c4ac496d8d9a1cba06fc7ff0c0e037c06d884f042d188631087fb0452253e2ad874092271c7c2b789128c2b185406946cd8a0e1b3436b860f08de156435d87ff0a0e1cc42b7855114c524de49789138b2222fe15782ad009a2b7a439c5070d9920060e588009097114c4d544978946125a1dbc563076d0036165800c8fe7116445f47b988aa1ee23cac27715f9125e2b884968e5b05bc3ca46cd8d9a08a423787408d9b138c36b82290e82156436387c90d9a0ab236bc26d0e5e183c13384e30e62154c2a887370e7a156c36186350d761a34138826f12da0aa42ad86c70f920ad4366c1dd15fd1ab60f3862f82160ad2288c591126e1ab2287c1070135138e3a184e30e7d14264a78a9d127113a62a9872289c7158c284850f0c1e156c35d86c70d7a1ffc3e485b50f8e1f5c463858f12c6138c27482b3126e24d440142b38222079c159450f84ce1cc4307855b0d7a1f5c5108983051114262b182290c5e1d04396850f0af21424288450f8d9a1b5c3ff87c90b1e143c156428985121bd2396c5630ab21aec3ff858f0ab21b1c3e48acb0f6918be136826f04e2183c397855b119a0e6c35e87d70ac6258c4ec862f16110ede2b5856d076d1ab62c7859109d2199a1dbc535076d142630e86210ffe1fec2c785090ab118be2b1847d07f6139422b85590d8e1af436187c90fae18d415a87e713ba14622fac6bb0d8e1ffc3e485f50b21183e3a0822984522baa289c14b0e5908a621d82290a2616141a1860f0c5e212c4f4462f88fa08a430787430daa1fcc375460f8452144c23e86ad0a8a151c39b88730e7e1cbc13680830c5e1cc4307892890e7120c48988370dd51ab611485130e861cfc27284590d5a203a289c73b0a262baa317c25115fe1bd40ee810710e5144e28985450a8e27f4397451388fa08a42a289e10e6e151c16b872f0e7e09b4163845308421394194862f0c3a1a04430851311211fce2a385450e5e1fcc39b49fd93ee1cda4f0c6d50dd5174607f85d0935309b4397491384621baa435c3cb151108a61148704907b1cfc2fb873c8c13288c39845f3869620f45074229922608a41a185f308fe132c4d445f38452150c39e89110e7611840ae82c7084217cc38d824f0e62182452f45f3884207542f9886a9227151c2a1888c845308a43a1484b85a206fe17a81be845308a438247f384da158c4f986630cb61fbc3e487d70dbe0ab4157885711d6231c2c78a1d009a12344f0460f8fe62122114c543045117663978a450e6d08a611485470e7a1cbc2e9ca450ce10cbe08385d30fcd08a62a189130c1e11f42a285d90e7a1bac39b837713a208a439786eb0ac611f41fd832f07aa212c37a812708320e4c567857a92ff1e9c222460f8a8617642a3873d0e5e1cec22a83570ac611f41fd82af12de25fc4fe87e70bea2bec307497f858e158c4bf4afb918e0354372861114f527f636689fd0dad25fe16b82ad055e25bc4bf869703c22b7e06c85e2959f1b3436b87ff0f9217d44634acb8a1a0ab2561c23f14e704e40b249138a86244a536c08f000d19ce33983e892271c142a3888d8e7e1cf42fb872e8beb25bc15780d90c1d0d5e136861d0c42181c34687690bea29ec446835906ad174e2e9809a801b00ac00a800d1225299e3488a6692ff0cdc4bf49e98902132c21c49e1875a23da4d8c81b0f1125fe1d8897f0fcd223e44786031011268e19b8a96933f0e6c2bd496d85ae139422c89db0a32145c22082ff064e1094401494f945e117416b858b0aae26fc35d4939945e117416b858b0c0318042ab490385ae23544d184468fb720cc25b8a7288fb11f439c45d1822216f223ec585054e17443ed847c90b71fc442747db8bb21d0c2b180890fb61baa23ec5d108f918e623a81788c472bec29643b7876e18e2295c4cb090214aa2edc1d5123117464b68739133e17442ecc26d122117462ec86f5074a0454157861f0c42188c3e385d10cfa216a2ecc0bd04a224e4398856f022a0abc2a3861d0c461cbc30386130ffe19f4102892b1092297c03d858f129e090442881b5016a062c2ec85db120628c42e0499f92da1ce408a87410ab61b1c35e86c50b6a1f1c33e88ad04ce1cc412886f5074a216a4b6c0890dd524360d9844290b70d2c20382e5014120064fd8a708dc7248456589e686770ce419d80b48cf315b41ec8590811302243a24675933e29b44f44669933e27ec53889e882ab00740aa436f83b60a72044c0890e710ca6272868d0ffe19e2044c73306de0ca404483750462150c45e854516190226044872f0e8209b4583807106df1cd4334836f0a8a25b2334c36f08fb1d0c561874086df1cd439989e104da0ca44d882310cd2) (ReplayFast.packedGroup 6 0xe6c1d681af12d5036e02d80b71306036c05bc0b70e85036e137827100b6156c35e87d7119a0e6c1d6828913f6036c088880281b7016c46683ad0736156c35e87d70d8e1f2440082b4816f016c2ad86bd0f8e1b1c3e486bb0ffe11f41fd8575016e036c39882670ade24fc15682af0b1e01340d7813c81b702dc0d140c18416062442840b7944608ec08d816f00b6156c35e87c70d8e177c2da87c9020e143c0f482af056a0284136827104de01241ab89a90aa2030402f85bd01b6175c05b88e68183030406181990726248439d87bb0e7907a602d855b0d8e16d43e481e7020e0abc15a80a104e209bc02487ac827b0edc33385908237016c2ad86c70f9211f41a1813d0236065449d81a380b6156c36387c9123a1cc208dc5750132068c0f486f10e120f2c1338863023507a62ba81e904ce254c157886b0de507a62ba86f70e3e0f2c5448ad68347041c48e82b516021c2209eca23049e1c1402d855b0d8e041c3e48a8d056902260f3873f014e04f4044805b0aaa248437183930e5a1cf4477872f11162b52044c1e70e7e04f4053808912420f1c38282d113d104f63a1805b130604f40d1805b091e156a0d1c1a305122b3209ec1a3027a02241fd86f10e0607a4133824d0e11068e02d898301120fec0d18089027a1c141fd826f04e2075402d855b053a1b1c2fc870d0c71123e2b1808907f617d209ec0a7091e144c247813d02de02241fd81e98ac6016c0f3855b130607a2247c743027a02241fd81a38ac6016c2ad89830d761b1c3ff87c9055a0abc0ed81cb1266178a09ec05b0dd609b4284813d014e079c51a82270aa210a42ad88cd0d761af41cd83ad0fae215c0a584e90e520bc424781a28a13097c3ab82270aa615443c485090f2d04f613686eb0e5e05bc11385530aa209bc136805b0ab6233435d86bd07361f5c42b87370e7a0d9c0d189390be204f40b141e98d761b1c3ff87c903d1029e05387348233016c23181dd12ad029e39d85c50bca029c307805b01120fec30a88f903ce1aec36386070ffe1f2415682af009a04644d58537118a178a30ac5c50bca029c02d808907f623e435d86c70c0e1ffc3e482af13562ac22e2c5e5014e183c02d81e70b8a23e435d86c70c0e1ffc3e486148b8b029c04483fb00b6079c234855912aa1b1c35e86c50f921f1c40f8637055e22142e24119809a163c49981af0231185615682af021603ec56e87ac8bcb1794397460f8f32016a05cc3930171179639d805b11f21af440f805b0d9e2c222e2c0fb02160b1c23486cf03961714173894d046507a62c782ad055e06bc0268933023307a42f281188c17260c3a140a78e6a09b4397873b00b611a42ac86bb0aa6154439b873d0842029a044c585054e022423e86ec886f26e435d43e581060f741f2405b80b61d021f2c60b104e216c4dd405b8a8a016a037c3d51476191a02dc05b00de0f92114c01b05d501be307822900de0dc41e184370f81183e02d860f07cb151c1f2460f8452183c037443388660d52307c371155516ae12881070de9144642b88eb060e0dfc55b44a1872e0d9a248c07d01390f1642b88eb13f60c1c1da4367897612a4321406f80de1d02119c5bb0c920caa037c743078a016c114806f0466151c250836702961ce42b1872f0e3609b43ef84910c3a187c00a8b170fae081c10489fb13d512862a387390ac61cbc39b826d01060f742d5884288c3133421c423380de016c2a285470a86026423086e904661282230c26d04e209bc383874b0e9a1d4400f811508c112863bf874d148a1e32230c3dd05ae118428884a1120a0c6c192865e8bff123422ac425088108ce22a873680df08a41e2805b04662bac2a3872f04da151439b82d70bee1874157810700de1bd22fbc0830bed08ce11483c500b6151c1b88099054e1c14397823313a2150c41e45f78c0e19642fb43c5878a1d0a277c7ff0c0e15bc2778848878b0f1439d4491822a12422fbc9f5104d16ae30587f1137514461eb83970b551286202867b05d50f162a2854704522bac02d83c500b60f9639b872f0e7209b404189ae878b0dc44f183e501ee041c39f86f5078a265c4cc43e588a61cdc397808305ae09b43ec860d0f9e0abc25a84a502be058400a801b0c3a19641f244918c9e26843e7445587ba193a039c0bd00e5112625a89de873b0dfc19e835a86af079c39f42318106181c2718775043508a611487348407078431741bb89ca26f20d1c25f05ae196434688d5134601e42c584490441029e16b86590d1a268c2c5844080b71d042c282a70dd60d5c02d8231090620dc044405b86ae12443758aeb0b0a0a9c04487050876016c3a183c30a8e2484446405b8876161415380890e0a0e742b184550e7e151c4e8847f0a8a1cbc39b826d02ba06fc05383bb05f2130423082d70942137c294849b0a4e016c0dd81a3040512864e7858e814f0574053846105ae10641ea88c70dca1b8430885ff12fd11562fb8910864f13942b1868d0d221aac36f85170a32249425084af064e23da1abc49106ae1baa0aac01702a90d5e1538585073a1cec044835715561d0a1abc3570daa2bac4f1873e86af2bac38285470e5e09b422a8357055a25bc15781e10a8a01c439b86f501f6158c53e82d70d1e1a5c3eb83e30af2284452844918c1e1cd21cec377011105e6218817905ca)) (q (ReplayFast.packedGroup 6 0x13e439e44fd89fa1cf2279c4f30e7915262a4873c8a9f153c39e447b88f61cf223cc4790e79122621d848882d710ec0b5416d887605b2225c44b0e7913de27b873c8a0710ec281450588761412243c43b090d0b7621d82dc88ef11dc39e46158d4a1aea1cdc1ff090214c219cc39b067116a622b87b48b03160429645438ad22a3a1acc3590c350d7644c835c808f011c1754509874620c20cec18b0339128611783750ac110be35e87d70d8e1f2430a43858ace0e5c2bb430b83b22522159c56f100906ae1d285d482e312dc3da40d38b522ae205fc46b0616225a02fc56904c2081435d86c70d7a181c30987c902e21f5c10b824101a60abc3da857b00be0e1405f82b282e3098410287c90c22185c54f82af042a08fc06981ab009a05c45028a72811301ec04443ff8ab21b0c31a86bd0fae12c44eb87b50afe146c2b383ff0a110d4e2bd84a10af10c2e40f87d70aa10706329855a802f11d40ae82d70d520dbc1eb844707be14ec21384250f4e08640db8085002d04de1d589e4802f298440185bd0636167400b82ea81e715bc1208851015e02c434940278c421cfc39a85470e5e150c39e822f06ea15142a18a4b0ac211fc038854706160d54036844d0a821cec2108737000e1c1416b8a7d0d1e1a5440f8641026e18fc3a181310fba262c38d886f03f2131401382bf105a091c0e080f2826f04dc1e183cd077e1ce417c848b0bea0f5c0428a2d085d0c2e169835310720c2c43286390c7e1e4c3c086fb0c5e1e2a31fc7430e721cdc3828a7d0ffa1c3a31cc7830f1a1e5c37e862f8e1e211c36e4259867e0cf44c98a2d04b1188639a822f06ea22f439f461f84320854070808a8c3b091c3984615957a2a4c307826b0bc5183e4eb839f1526200c4ec862e812b028c04a460589ce056c22341e583ca05da277c27709dd12f62b784bc8bff159425285768a23158c35d86c70d7a1ffc3e487d7118e163c15688570a1a14422fac3dd06c117ce06b870c85e315e42bd83070bfe0bc22f2c5170a36139c4ee445589c211522f1c39f055a0abc07d89d88baf2ae402d41b184f208fc0d8858e88cf119c52a45d18d0e22122e7c58d0b2606b44e145c5875623ca2d4c115075625044fc81ad0ab61af436287d70cfa0e7c2bf857b13aa101c17f856501ca29fa274c2c709d1112623585590d7a1f5c36387c90ac6080c1cf84490f69154625b886c8a1f098430244d5942227ec393442b8ad2156435d86c715321af20cbc5690d761b1c35e86130f921f5c11f80d3055a065c2bc41a98ad215643da86bb0d8e184c3e4823f01a60ab40cbc1a9032e1eb21b7c2d708ba1112152cb1103ed0566181842a82231a9c27840ff8e861cbc15280ff0b0a152c2ad86bd0fae1b1c3e4811102b21c9426a87de82b3156c36385b50f92044439187250106045428741118ab61b1c3e485130d7a1f5c35d865901d604440ac836e8a2709ac498436f8a261dfa088c11106dd03fe07f874287d71b1c2da899a81ff0a942a5871b0e5e0fec2c2855101fe044439b80830ab61aec36386bd0cb21f243eb80eb07d515461fd85850e6e020c2ad829d0d761b1c35e81db039619643e487d7055e09ac1f5451381060faa287c09f053a0abc024826904d61eb21f5c5c10b4a19bc1f5857b0af20d9c19e837f06b90fae29a856707d60d72075c26903960ab204ac0eb01291336266853082b3045414e855b03b61b1c35e87c90fae05643ef4461859e11821b8c3710e71142617e83b489ab27e44e58158879715743ea8826816f11a42ae86bd0f8e207c26a407b816e01ec3a2432f8b9e269203dc32f00f6041c1e544e988d216a205ac39311b501ee2a680b50dea0944398872f065e01ec3a042a381da0a8a26ac469058e17ca05ac7430a9a02d2247c2c3046511f62ad82c70fc102d619780b48677168c05cc66f07d502d605a874106761ce205ac3fb017202dc2a587370e82156c35d86c70d7a1f243eb82af055a036c07f8111016a1cba1e5c0b9115a1d0219dc0b9079102d632c86070106216410d83eb0356193203dc2050172156c35d86c70d7a181c30987c90f8e085c10a892b055e0ab403d81ab022217442d285d7128a090405a833b070a0d1a1e4c115115902e605c80b70e890ede41c84d7087102e605c83ad8a9a1cba05cc2710172098404187310a821d0412886f50a1e21d4362855a86730ce41a3435782ae16fa05cc0b90e85093e2da824e85a3242c35e42718a961cda05cc0b701721d12127c283049b035c534419985121cc205cc54d017104f626a871a81730b4405c872f04d209ac2ad824f0e7102e639783fb05a2097c05b826104d209ac2ad86bd0fae036c398824d0e7e152c39b808315ca06641ea83eb0dea1664337827109ea04f405c82f8865f02dc52542d1816e292c3a042a58a821d02138c32d0792166420d84fb0f55093e08a83a30d8a19f420386bd0fae1b1c3e489f901b615ec46c80510aca0a92126c6c70d7a1f243eb80db13ae046c40189d90c7d07a64bd89c8835f0eb40d1c4bb0afd066619785350fd104f63eb80db0af615fc46b8565060a168a08dc3ad1529036e2b3899e816f016c2ad86bb0d8e1af43ff87c90fae036c15682af009a03fc08d80b681b72b3405b805b0ab61b1c3e480db055e03fc156804d0d761ffc35e87d70237158c46688570b1e) (q (ReplayFast.packedGroup 6 0x121c2a681a58e2a1e6c1fc838f11ca064e198841e829701ac53680f480d7050c113817f054206145648b090aaa0874003808f104a08842a6806b050a0694281821f090e052c21a8193093605ec12e421f959201c41a1855506f1069610e8007044e023c2a68143044201c41a18ac90aaa0de40d2421d8286089c0bf82a100e20d0c5648555043a15341bc879b043e069210ec1470286089c0bf82a1030a2b245848555090d050e10e814282f702442c14169877a0be20a1c169023e089c0bd82be80e301c439a8abf044e050c41f82a102ff0a3c34b40f5844e1a72038c17f00e21b3456481830aaa2c241138007028a051c2a987210ee6121c3b8854d0efa2bcc3ed81310f361dec4728257066203d41fd46cd95922c24113808f0aa62094110854d0ee2047c12f82850efa02ac3ac8af30ade0694447877680e301c435bc54d0e8901c62a9873700da1adc1b980710d9a001a3ccc6bb10111c56098879b0e722392366c13103062b242aa8b09044e05140a384870f36239419888e9083d1ade5648b09044e2bca34ec8250d9907f620f80d111d1069647281fd104a047c11386a711ba069406780f482fb089c0be802311ca088207ac033062e03d231dc73f09021cea2bfc3ab0afd17be2ab87af0d6d0c1618282ff05cd12fe0978121007d0f960ed81cb0b650d6e1bd841886070f5420c40f585e60cb420d80f507f10b56136851080030b543a1800104da1ccc13b87310606156a190c2490de90c0e35e87d7049222e437a42ed8d721cca16ac00104ee059613680cc82ab2bfc398410d88f211dc38a40cd8e6201161258732800303341f283dd0c0e19643ff87a51086164c4278087010a14d42b6856b09be08542ad835b02a206d436282d5087e18dc33e844b0642113420080450b7600dc4e185b70bde0c0c1768155004200040b2404587ba1ffc421855b0d8a19f42b686070cb2164c2b587a5010e213c10a81b50a6a0d6c21f8321080210140a884df05aa112c22686c30c6a18dc36385fd010a1c3c3cc8a01021a011417683030c76168c2cd863d0a3619ac34e83b9058e0b2425f859f0272066a3cdc131057d1e661ee879a83c307844c846998b461a62292c5a30cdd07962928582803300640f2450b88d223ca249c7bf0f79038e16b8421058e1aec35e86c50cb21a3440f8637134623540fb84411122214c17380e3036a124c28581108f2f0984456478d8bba2be23c5c3c30b051e0e1db83c30c5d10de22e887d05ae10da12dc19504b51e062ac86c70f920ffc1564129825200fa3bfc3c70b05119e05880b30f8505e6231855908ce1b1c35e86af0bf2207c25681d902f1046613381188eeb09944ce47518fa615620f7c1ef0a59048e0918133007d1d36301858c8e9710bc40a473d896e1eea39cc33108391a9e19884130d4d1cb616b8ac0835308142ac82610d761b1c02f86070f9221c454f82af009a06a2394c7b3117502461de83c705f100e601c80908dfb015420e41918322126a314c13302461bf2307c0b101851686314863c87ff0ad406b84b10d7a1b0c3eb86350a2e0ffc0db860e80630024180803087bf0fc417c433f85ae0c8c31b8641139a0d7c1b08015067e0f7c2d047278e661c9604487348e470cb420f41c9913e2ba20dcc1870392056c13c84ed03711c7e4d3855c842314ec10884448e3b14ec108836e89cf139c0e685188d7f0e8c35f470d86da23f2384c2c111e91c0e198884080b3106402c84148dff0f0c2658aa681df105420f80ef02661bf601f885d09f214ba341c4ab0d051bee13b89e082e3158c0b841b18ade06c207fc16f01fd11861798460854b114c152460588b6181232fc47314910fee096865e86f30fec1bc43d187f60f42199c3fb0665107620e8738882f105c39c441b88361ce220cc4190e71105620a8738883f107c39c412f825e1ce2099c1330e71047608e87388243048439c412382461ce21f7c3ef0e710ef61de873887770eec39c441188221ce2098c1310e710d961b2873886db0db439c440f881e1ce2209c4130e710cc61988738881b103439c440b88161ce21fbc3f70e710fce1f9873887e30fc439c43f587ea1ce2196c32d0e710f061e08738878f0f1c39c4127824e1ce2094c1290e711026204873886e70dcc39c43c387861ce21bbc3770e7104ae095873882cf11d400f82eb02ce157237bca9711be21f2379c31b074e101a126c24d14351bc62c584028ddb156c46686c70d7a0e5c1d387c90fae2b4440046e992c205dc00c85b28d07118c34146e58ad22a3c3d8885e8dc7156c35e87d70d76184c3038563040a09dc4c1884910ae036c0d789648dc3296447c46dd836e13c2048c091142d138e3e888148437020c136855b0d76181c2fb84e304360b5426f8151087e11ec22546d783fe14b236ac47b03fe130c279852881e7030407946cd823e02aa355c26501f60aba353c8e5057d1a5e04882208c9b1a34272845705ae274c326443386ea10cc250469381062122348c277150d1a1e16b88d5144e224233dc01b1161199e32c868d12e1197e0fe88dc8ca7281c2ad464f828605aa326c2d708ba13945208079155e0ca227fc4fb0526166221dc43b09fd08c6118873c8c7f1b8c39e463988761cb2317ca530e7907d60fa873c831f063c39e462193ce1cf20dfc43b037d185e21d882089f3) (ReplayFast.packedGroup 6 0x190417787351206268c03c83d501561bf450b42ef878610ca172c5410e8a15145198aea85c31cc4338804513e62baa022c5550a821d1402d87330cb61f1c0228743136e0c82022c5550a821d1402d804485bf174421842cd85ae18dc33d860d0106057c0b0833e8563243c3c5424780f61baa0fcc1f90e35090e1e688c083370ddc013418d91861cda09dc73b0a0e155409d40278a8e009a0a6c3230299058e123871a804f1cbc0c68a4b15d6155402d8733077e1c140b187430d22009a0b1c73b0aaa016c39985450e6e29f4347881f0f42058c38d82770c39063639d85550e7e292c09dc05b0e66151439b8aeb02761fcc3a140278e76155402d87330a8a1cdc575802702771cdc39d873f15ee04ec45182430d1e29d439a41638a8a2bac52587370842158c16b80270e7e299c0dd40278a0e206c013413f87562c3a09dc4ad1471038e0668742813f168416640898d8a18dc36385b500360bac027809e81030b5c54b8361067a0204401407180e223e435e881f08d2022439a802f11fe1cf424e878b0e8502261a1808901c501c6234875115aa09c4397826d0e8900be23485570d8e1f24017895b027e072c017810f08d2155c36387c915ae20ac16286c50cfa1af440f86bb0d1a01c4210813b031a2b44072840505be110447f84a70bba1a8436e413b88d2155c362867d0d761a342108163064a04ea0c6c4690aae20ac09f81cb03b60b1435e881f0de2200a09fc02f021e0a7209dc2df088100be23485570d8e1f2401781cb08421aec34681b7055900be41582c5058e108423485570d761a34362867d0d7a1f5c40f802f08820b7c09d8385080e058c2a883b90cd61bc42d1413b88d2155c41586bb0d1a1084017844105be0b14362867d027617b42f8813f0c86058c08181170b65058e3b88406827f155c35e881f0de104ee23485570d8a19f421086bb0d1a20ac16382c506be00bc22082df027e1b1c2fc82e10bb6110c16586bd103e04ec35281630de2177209fc627027e17742b2856b0772101c200810314ca0fb20b1c3870702100209dc13b11da058a09fc3890706100209cc3d90d6500be41582cb058a11a42ab86bb0d1a1b1433e86bd103e1b1c2fc85fd0f9201c409c842303aa05cc48c843f02ae00741728721080a040c1c28111005e17ec4a9818c827301c4234855710560b1416586bb0d8a19f436385fd0ffe0ac417783db0206045c1c28111005e17ec1ec856d0b220aa4133868d084206340cd813f02721a9443d838105be10021edc82b08d2155c36387c900e20abc192c4690aae1b1433e832505de108435d868d09e217b41ed81110b1616241368403080a0e0416f86a510f604ec22243db88d2155c362867d0d761a3421083db09aa100c202838307020b7c352813b10f513c6351891709e10c9651883250ee30dfc20244d581ca09ac20282df08890e1608181170b790ac603884690aae1af43eb882b058a0e1416386c50cfa1b1c3e482b1094e1eea158c5dd0b460ac4350866b03b613c41dc8ac510050e160ca8429096e20cc1c284d50f190d7e23485570d7a207c1af84b711fd0d7e23485570d7a207c03886bb0cb21ffc362867d08421a3441582c7058a0b5c22083d703ee06d41af86f1894e23fa1afc5dd0b46190c350866b14ca13c41dc86f114550186030835e856317742d186430d4219ac53284f107720ac451889de836f06dc48647598366058a390c42110f611040da86d109e2044435083db0bb91c561b284ee8393117c0e4434b8ade0904060846682530b1c1a586570f961b3a08ec11d02511b8655d83328d9b184c3ff85668d7f180c4c7451584be0afa13fc4b30a29040639780010e6d01fe080827f00fd17564b288488acf081413b856f0482247c15944af87561752215c567072e232a12cc53904b10f8607d880281cf10bc46740df84d6085a03fc07f01be0f8407341a98ad2098410281a90f6a12bc215427d80f62a6c4bc8ab50b65029e03d80a6802b11a400086d104fa0f642c7863d036a13b43158829042a0b64103859f145a0054174469d87fa200c2758a288aef17fc2bb84b50c851a5e1d588ca80d301a4323467787aa1bda30cc12d040201722c9c6bb0c0e143c02f458788be1fb2281c47512a113fe27f81230835126e1b28354888b110422281b502c5121e276815b04de28742c3859288cb099c3a8445b88b618621dfc22d11790d065228aea847b08f45754327877e2a9a160c3bf06a90a16272856305ae111c3f5825f04fa0afc0e3832684870f0c553423d899611fc0df85b8844f018c0418340805700ac01480f3840a03ca110c123057d04ae15f812b04b907f61f883bd083505f609781fc828705f404c8143014e1ada10fc7c50e7d050e584814302fa1cec0368007028a1c6c2a6874500b6087c3a183c306e60d54160882a843f1b8402d421d928e24d419d417d8d6e051c003806d0e4905362558677161d02ce51f86f4815f02cc0578802829708f429b824282872b541138b090a8e15343a08af30e8903d639a80890e89029616388890cae1f2c417408f832a0532038c8090cba1192035c06b014a05f2035c55300d603d404780070286089c0bf82a1030a2c245648071029601ac07a808f089a051c1a180750d7e095c4d88792829701ac0a1822702fe0a840c28ac90aaa2c24098814b028e))))) (q (q (q (ReplayFast.packedGroup 6 0x1b1433e86c70bf217f400b84df0b32152c1ea8737010a05cc0ba85bf0e2603844c28495091a167c004819e81d70b8c10286bb0c0e057410c854b0dd6020c39b40198d76181c0ae8a5f00321d12070c1d9035d006600c87430d76181c2878205003221c412f801709be16641f880e107ea117c39b8a83093a243c3dd873a81c31cd407087430e7e284c3c540e18e661cd43a182b10e7609540bc871a80331aec303815d14be199435e87d70d8e17e400b845f0ad2038400c8b0b033615e4286817280331aec303815d14be1b1c2fc801708be00644c686ee80331aec0ae82050c0e0864438827504be297c332850f0d7a1f5c36385f909be00640cd86eb1052020c07583530e3627ec37481af83ae04420cdc569073e15e42bd848d07661e3200cc4df02ba138437585430e36020c00c80eb06a60e7c549880281d7152c3b240e18ad21aec102860710e209d412f815d0432297c332850f0d7a1f5c3638659002e137c4ba80eb01c2258c2a1871b03360d4c399419b802e13843e385f902ba117c3778019064903863eb89750ad2097c10281af0e36066c07082530e01066e26f819b06a716641fa82530dce020c37c41af835e27ec06d878c81d71aec102860710e209d412f86650a1e005c26f80eb05c5066e26f83530b321d941ea8337139210f429f40eb8d7a1f5c3998975026216641ea83f50d3e15a42ba871b0336036c39b80eb0e7d0b8e35d860702ba297c3a240e184c21dba00bc0e105c60aa41c1801705c60db44ff86bb0d1a1ffc2c389c10a661fd2171c15d08be1cdc16b86008553152c3a240e188be227a00bc9ff0d761b1430386590d1a18dc00b89ff0d76181c22f868d0f520e140ae862d01c2111c362867d06ee09a4136815d05c60aa40b942e382ba07842e0866f070e0b8c0ba41e1803a07821c3caa908090e164ff86bb0d1a161c299845f07060e144be85c516150e163a189ff0d761a3430386c50c6e1964399824b0e6207243a2801704e10e0e22f85590dd607ae43486c6806f00dc0f54381846e0afa1bbc45f14190b46234855d058e0b421bac1dd08c618921b8c3ef0831065e24085b881871b1c36287c90cfa0ad40e380c2809b08141308941055e2a7c02681970ab507ee0fd871a86a70fd42cc427d84fa085a137c05b0ab609bc35e87d70d8e1f242b186ed06a6299415a426f8d761ffc2b18a1d04de1442180c5630f6a016a063c37f0769030e1c986228087133c38d4031821221d42d8867d0142031c0618403080e010c01883010716246a1b5c45f0e521d0a1b3c3bb05f10d7e0a1872e86930f342c141a98e9a155a051c999065a028c20b405f8352115c02f434186820e9c466434184ee08142b4855b0d76124c21586070c26175219fc9210c422bd431f433d804e1d0219cc05b0e650bbe236879085cb18a4298841b07e621720a4c1490e350a1644a8a46849314bc52d822f86662a9401d805502db20fc0b6421b8962145a0cdc5430e850646212849681ff187438d40eb804e1d042ad86bd0fae27ec35d8659119615e41c9849d0976200c02080eb0e6a268c2a440eb86e6107c20c806d065a0fdc1f8800705f200fc27a819081b3009c3a0820f032a15d4399822f0336156c35d86c70d7a181c32c87c90fae03ac142873f04921a6c157870501b20b8407f821b0e89036606c80d50f490b8615681db13f62ac42d2839f06ce2a443214249804e1d04399822f0ab61af43eb89fb0d8e1f2407586c50c6e1aec346865904da09ac3a2854908ba0b5c14c88f30af20e7425d88030492011e027804685330b5c299853511e20dba142c55b0d8e1f2407586c30c6a12c40ee846f085e0a6415687810a3609ac03d89dc84930abc15a826b100108be39980270e8206fc22e81a3045e08f61388744845f1af43eb86c70f921aec3ff826d0ac62824463886111d60abc49984bb06fe20020dfc54f0e6d068e013894e8337156c21586c70d7a1f243eb80eb0cd20e9c0d1413b840a09dc4284045943e1bd2013caeb0ce2009c375813b0e7e06fc24282ee804f15043a280450e76066c2a2802706ea08ba0dfc0450e7615043a2855500b61ccc0df86eb03361514250822f8e6e26cc39a41bf82761cfc2aa85410e8a016c39985470e5e011439d81bf0a8a1cdc5228705077e0dc44fb8734837f19c409d873f0aaa15043a2805b0e66151c39780450e76108422983dd148a020c5128705114e137c11681ff02a214bc52d8aa5066501162aa85410e8a016c39985470e5e011457585450e6e0b5c0df86eb010617d433185b50c2221243988249134a1bd20dfc0450a821d1409d873f0aaa016c39985450e6e0f7457581bf08fe128439a823d0b72268c3a1849d0cb6158c1d1857c808b15542a0874500b61ccc09d873f0a8e1cbc23f8045077e15842a28705045e1cdc1a086ea808b15043a285470e5e0ddc1b583710dd61cdc39a808315d627cc33180450c222124398413b95d60b942a08745050a1cec09d836b06e21cdc1a48734850b0a1437585550a821d1402d873305ca0b8439a83710a8e1cbc45a85d30e090b8614286eb0a821d1427285450e6e151c39789f30fde1b7c25e82e0864b0ce440142ef8e0a2914488428588b215043a284e50aaa016c39982e5045e066c1bb81310a8a15842a3873709061cbc16b870502ba116c14286950e86) (ReplayFast.packedGroup 6 0x1aec36386130ffe1f242b382af0b561cc2042c003077a2484042807186e60c9a002c003077a2484025874500e20014008c0a70e6900160258745004e000c1de892100e2001400883d880e31ccc0258745010e0dcc37580030f1607ac24e8027077a24841ec855b0d76184c3ff8b0908ba01c4133856f125a0f541c880ad04821edc39d407180e2041c37a82510f761d72038c0710e75021e00183bd12420c9c042c04b0e8a000c1de892100bb1cd4053873280a70b1c16f401189d21d8a001ca130f16000a007c3d50351000e0258745004e000c1ec8011001e24842658477078e0f0c2dc400f8096000c0078921078603d439940118e6a1d142748004801f000c02984c30f161cd4025874509861e2c00280270ebe0f62002c767014e1dca001c027000611340028a13001e07fc298832d05f21b543c5845301221e42007c027000a000c38b800f05de000c22687831241003e0138638800b000c002861700060014007863f000a000c00884750e2100462348002801f0f0c490847508d21c42002c0030a0e001436a8087000a1b540ff8003089a14c419682f8800b1174001c05309861e2c19e8005001e000c048878b0e6a1cec41d81288007012c3a286eb001e28e4125825709861e2c2ae86c70d7a1f1c2da86f50e0a1cd439881c90b4e007c43f8105013a03e42c18393068e239c360853d0a72000c046818902a60502007c4c30f160bd436a862f0aba1af43e3881f0e0a09ec39a400580a6001436a8a3909860bd43c5862f029d00160298257067a28e412584c30f16012c3a280050dea154c39a872f054e02bc24585750e0a038c048873b0d9e1a0434586890d0a184c2fe820504ee00ac00782c70ade068400880f3069601441d7830880230b1c2d7812900220ebc042400f858e15bc25c834b010a00442d7400580a6130c3c5873500a6130c3c58257067a28e4002806b044a1c1439b804b034a04c417a87450a0e02d442e808f07f21a9c472841b0a5a0e4c26f80410066017400782d711ce26b4328865707ce1a342f4844705d20bac0ad848e816b0894035803d02fe204c0b540059472092c12b86f509861e2c0258745016a02dc3838749012200143a740b780961d14261878b049602d41538575016e1c1407187370ade081419b80910e76108430a855c816f130c3c58734816b1cbc057c1c90e61024626182f5032d021611f8241030e02ba02cc1c70db1014e02982f880af0e2c3cd404b816a016426883df010a012c27f870300ad021e2348908810b02d40484059816a05ea025c04b00a70f1c460404b816a0be402583bd0b05012e04284d10096009c50983f1077a1bfc20a805900ae014c3bc40858a9212743dd84d10996012c05a82f907e20ef437f841500b2015c3b980538632153414d80848097012c1f88a13009610242c1404b80960c641968331081e1534029837300ae0a6c39a808584be24842a480b5004e160c138849d03d60b5c04387910e9e1d74102845d05ae0be41be8391015a21f435d86c50c0e184c31b8217042a052c173808502be062c16482c30f85021e2108453058e18c202bc5990a3e160a029c54b00960cb405a82f9081e0cc4209802706b61e2c0c288b30a3e166414d80cb04b5012e05a804b0b3213ec029803f00ae104407488c107220be202bc0b5016d014e05a80b70096152c2cc84fb0a9a15240138411097e015c02985830dd6147411a816d0bb21c12025c733009602d4043807b0dd604bc05bc0910835021e05a8087064a1cd2043c04b007602d426881eb05f207f408e825b0e6a0914459404b816a012c39a83c30f160dcc20d84d101da04d406488b305f1012e05a80910a92009c05b807b0dd60a7c14d825f016a1614490841b01ee06f415181270b2a230429681a70dea09c4297849d03d60cdc226804b0f221d3c3ae82050aba1bdc35d86c70c0e1f2406f82ab03b60be42e0837d0171012e16b8337004e141c21082c70d0e212c48a863110560ebc0258755010e08ca05bc0270ed605a405b876682d302d4490819502d102d619e854909861e2c39a8271016a160a1edc72f01b21d0a1ecc05b0ed50976187825c811f21743cd40758a921d12002c343017a10a403a8005011d0a16011828486e30ef41b843b983b212c41dc43bf863a14621dcc47311a10ed61598730871708ac38243898ffe1a3424386d0870b115c0ee878085fb0e741da82fd15650e0e36387c90d36075423883fe86ef138c54f436b8ae219121a9c2050cfd0cae3a2855b0d8e17e44c68548809f013c1954349865a1332012c1ff0902088c012822086770d941dd899881bf021c06f41a5826200e442e81a4864b19541a482f8830b07ac3c5416d82da06120cac4d70efd04ae0ca812a82fb06540be41ef83de1c6a0c7c18f0e3507d60fa871a83db07b438d4033832a00ca171c4c90e3509760ca84dc84ab136c38d414f832a053a129c19504b90866262871a83d7134c38d41af89b21c6a03cc87114f601e43588210833f117c0f5855c83370db420c4173917e039419d4145883a238420c40eb828a1c6a070c4e508ae06a200cc4e5002d002622f85590d7a1f5c00c800901c21ae407585090e8503ae0758b0b001300641b5800904aa038635d86070a1e1cca004c71b05c6117c0ae86bb00320814303887104ea097c10c8a5f0cca)) (q (ReplayFast.packedGroup 6 0x210a030c33d08be01840dc874280c30cf403086eb08be156c35d86c70d8a1ffc2fc8637102e164427584ed07c60b5c0b3801f03420bec47b863d00a202244a4807d02e901860308429067a117c0e087430aae1aec3ff870f102e164427584ed03e61ccc22f85570d8e1f2434d86bb0ffe16441f186bd0fae1a3444782d705e107ce1ea833d08be155c36286370d7a1f5c09888eb10ae0e4c183841b11ee0c6439641c1867a117c0dcc1b915c6210a0dcc33d08be000c39f84e503032b8c2c740ed82922afa030c73b084203b419e845f111e1cfc001874303821aec35e86c50cb21a343ff881f0fae18dc40b859109d613b41f1815905ae07dc4298157059628b412c80610d4905661f383e311ee169425a81590aed03b652e81c0818704c4011825703020afa05ec9050e6d024e17b82f5017a030c1258731041628e424580090e5e1adc10580090e5e0e4c2b780ed01ee042437582250aa61cdc1ee809315de14542c840ed88be155c36287fb0cfa101c20181b91201030e17b82f5017a0e4c399810f01da11d442686c50cfa28c4203831b07261b1433e84030d76130c245821701860e2409a40ed85ee0bd405e84c30aea1ccc08781a3023204d4061409388be05bc42e81f30c9e03b435b86eb0212024c2af41758b3e055c0ba4013802621dc2af402d863600b2155c7c308ce15cc12042a384e61f3214fc1a30d8e1f243fb405f867a164c02f804c8527007c47c85ad123104663a1801101e21cec08c805b0006156436387c905260a7c57f8ada853f016c001802f0536175a149cb0f0dd61f7c133860882331cec39f8293053e1cc408c893a853f288c149c73f01e21cec1498aff05290a6e13681c8852b016c39f85590d8e1f2435d87ff0c26181c3988267125e24a448e8751055a2b4c37589b503c617b40a186fb0e5d0a4e02d85590d8e1f240ee81790c4a218438281070e5e050c3754291961e1baa0c3c94100b5023e13e841d0a5a0e3c0c3811c807300e4047428d8852053a145c22501da023a0bec287066205f213ec263067a12741c986b504a109c63cd80b700660a1c19883fa84c70cf4131849d0726000c03a82a904e2236c3c44263862a098c260827b86ce1cd213cc7b900e9098e19e8003093a0e4c131879300ea09c622e88d284c70cf424e825b8f7601d20e2c2050795062e0e2818b02da008c12bc17b02d600fa129c45d04890946001874281a304c400188e5066210741c780d107a60dcc098814b11ca0a3c198841d0aa6061a122c56311e508fe472828d05720cc40c5852e8127024c3fc42359032156a10cc9810b1d082e584820a805b12e41d4802d058a170a10bc003067e132c23b83b709e60272106c3a505a1082e00181fd8e5e0cf403a81bf800206fa0e4cb090e5d0706573833c837b153c08040f9870a03e45118742834f0d940538646834b0ec444541a185ae0ba20cec4df0309066e10c81ee832f137c0948421086d02f605e83d0806702f401940bb817a02ea067c0cf0de9034606886f4824b049437a4195879e1bd20c5c5850a0906262c28500830f16141fc41858b321d120bfc3f70e8905ee14a874482d70a4c3a2416989fa1d120a9c28b0e89052e1488744828313ec3a2413589ea1d12094c4f70e89049e2ca8744823b165c3a240c38186000a08bc44900b5028e1b980a282070a7402d402580d6009207cc107114903d623a871e812315c404840f3942a016a078ca85067903b6112817e81d3228c07888f881bf000c39f40cb87e21d1205cc56f12ee09e42c740b7817a094a057c2f508c101ee05b873500f6068c37587430d8e1f2405c8731015e032c0a1872f150224ea065c70501721cc407a81a30d76181c2a4850f075902be05c87310e6a068c36186350d7a1f1c36385fd0f9201ec37580cb0f3e077439781430e0a11c405784b3063e146a057c92303ba0ab413189cb0eea200c25180ae81971cd40d186c70f9202e4398877501ea1af440f86bb0c0e02dc3a1807b0dd6155439f80df07260e541d089210e76032c08b80e902861cbc54f820504c219d41f2821706d6172457640e98e761c14535893d0846200a06fc7310a9a068c362867d0d7a1f1c36387c90d76181c3978a9f040a09840e5827c8197068c36387c900f61bac3cb8ad7018f1cbc0a1870481731cd40d186bd01721bd41d280c711061cea064caff0e85031e39a81a30d8a19f405c86f5074a043c20383190d8e1f2405b874308522bfc15a8ad7038e0774382873f071a18ec29840b9816e09443a140b78e6a0e8c0e040b588be075431240af856a040c4e3893d033a200a056c3fd018d029e1fa8744813b1b842934091894e179a046c8e505720cc42984077887213e42798123059e0eec1728331007e0fcc1a8841880e3158c35f855a80d30fbc034839080cf0fbc033404b8e861cc42b488ae800b0fbc0cd4003800a012c0018076800b095c0024003867a000c1de808d06da012c4908070811b000c1de8921000a012c0988371010f0cf4038c73b0e6a11f439b404b80060ef44908071010e012c19e408780060ef449082f306ca2662025c003077a2484002804b0e8a1bac125878b093a1cec398873711f21aec35e8607103e1a4c397842d1611021629d820d041600342cf4005804e000c1de804b0e8a0f6400287330e5e09b404286eb0ab6) (q (ReplayFast.packedGroup 6 0x54e00d80750e76021c11583d50e6e0b5c0ac41278e76065c39b411d82c612dc12d40cf867a023e341873a80fb054c05b404b80fa006c12b8133006e05ec150804b0662049c100404b8036054c19e873b00961cfa03ec01b02a601f405b811d01960cf400d873b011e1a0c39f408f82f6095c19881fa80fb006c12b803702f60a8408e80a70266054c19e855502d21cfc198852d011e098c03e82a106f6033c46e416992d21b94398412989261cc2091c22b050903260ec8292806f1d0c01b8704810f114403a4037867a00dc39d84b704f100de382833d010e032435b873b0132155400d8037025206140b48123070207e439f416989be05040b480170ea504a604c855502fe032c0f68381024610340948753028207bc09ec19b027a0be2094c46b12d2029c39b8175034a1cd201bc73b0aaa006c0bd825703da04cc01b875306620954100841b025209f4244853084ab0cc4065811d03f707ec0cd82f8806f095c099804102f607b40a9825f08d60a9c12a855d0d761b1c30385f904d200dc3b0426983ee0cc4100425584be11ac2ae86bb0d8e181c32c85f904aa00de102892b0cca00dc4a4867e81930cf439d846b003612ac064855e84ab0f5405389bb0eb5021e39d828d010e095435b875684ab021c375833d00361cec12a826904f71cbc39f81f904b109a6255872f02c61cc42b485a9161109560a5872e810f053c043412f82f6217409740878e86021c38241a787821c8a097c13102f604bc12b40878e76006c19e808708d609540d3817586861cfc0fb8175030a0f04164827a834f05ec12b81ed0266069a12ac8cf0956032635e87d70f7a03fa043c705067a021c00d873b04aa032439a846b07621cfc0fb8185014e222c39b40c982c6032212ac01b02a605ec12b81ed026603240d3412f866204bc053808e834f1cfc0fb833103f6066c10080cb05f1032646786bd0e6a2864398409586ca029c0d380950831021e4b4801b8e761ccc043833d0036000c3c5873f093a032412a81dd04d20a7c375426980061cfc1e1837303ba118c40a83750d8603dc31a872b083d095657f80bb0dd6041c39881a30d8e1f241578261058902ee3c5825505c62bfc05d40c980061cfc49d8a2303ba1cc41bb82c48037006c162405f858e068a00dc743067a1ccc16f80c901b2156c36387c900be041c4498513056a09a436385b500be041c0b7842f0f5a0aa400d89f10e6d0b7e375873301920d7c3a1873305be0cf439d874b01e201d42ac826b08421aec35e82a90d1a1f5c39b836f14220e7c21b81610f190b7e587808681770be406580bb1165021e15480868287050c1ed412f825e1ce2168c65901060d72088c85f02221af205dc3c306e601b405d4179825207d2088c7c7103e295a064c7050e760cf4399811104a2233c0bc86c70f920b140f18a9f01921cc2143c93d100509ae1d984b511a50446399833d050e1cec168873b058a11ac2ac86bd0fae284436387c904060b7c0e78075002e044407d826b0ea10b7e1018625055a03ec1348111002e01d2168c46b0ab21af43eb8a11073e1b1c3e482030bf217344438a9312960f82128c2510e7d0b2609a817f0816066a143c7050e760a1c19e80bf04a20a1c19e873b02f21cfa143c33d0e6624ec1438742858f1af43eb87bd03310a1e39d8287058b1adc397428788d6156402fc05f03310966112879a84a7029c47e412181060f2c16b86dd137d02ee20c81210175057e0af85be811f023c20f4217823a106a100c41b04fa14b20fbc4df002e04a20f9c45709ca202432e821a83830f540ce4181822a0f24249842b053a06b413284a9097629c203bc4df00061d0c19e856300ee0f544c0858c80ef1cdc1a184df00ee06040e0813103661baa0e0c0030e860cf420c839304a5060627c84f3024609ec20c40778e6e0d0c26f83730dd606cc27c84f3024609ec20d85230a42147c03b81808367000c3a1833d0ac6117416b81a90aae0f9c1f186bb0d8e1b1434687ff137e17e431b88a10882111c40b80830e7610940d9825f0e5e0094382801f02ce068417d809f100601444a4418180060cf43a1873b01e2070450484b70ab2058c4b486bd0e6206043eb89750e69070619e84df00ea108421b823c83030cf40c080f108ea06e640787048303000c19e874309be0cc418c81b904be095c2b181808373000c19e874309be0afc0dc81630ac61cc42ac86bb0d7a1ffc3eb858d097a23ac1ea872f07261064112822306ca1bac382873706b2059a0dcc33d0686137c0a08129026a048c13d82f90552032c39b86b708320b5c43e872f06e61aec55086ea82eb0cf40c280a70e6e05fc42e83d50d6e01d416b81590262015c1b9884d083e0d5436283190e110566397833d0dd6020c578407d867a097c12b81530296080419887310e5e106c20f8205014e04741b987370a5e1bac22683ca80c3097c46383d50832106c1b2837306621cdc37588e5050e1cbc3498730806b0cf422e86eb006a006c1f482eb00c20c6436b8704808f0184382833d00fa223c39f874308ba0b5c2ab86bb0d8e1af436287ff0f92207c3eb86370e1e205c2c884df09d613b41ea83e702ea1cec210815910a6011c163873506e61d443998131151610620bac0990902022439982e1101d022653b880680fb0cf403e8003111e1cfa03ec33d15de) (ReplayFast.packedGroup 6 0x400680950e6e1a4c07f409588f6000400683650e2a0284398833b012902861e0832d01dd0246399805f8e86000451c402392d2000600080230a0e0cf43c7805e80030034011833d0e76000439785530e6e03a458440018e86003408c87330002024439a824b0e62008c19e85070f1e0284375855f0d76181c38a86930e6d028600080910e6a0f0c006833d0e7604c41b9824b08321cc41ea82b30c0623e2000c023001a0cf439d84ad11f21b0c31a88350392003419e80010e6e1cec01184ad001a0cf447c86c30c6a20d42a740918046141c19e878f0bde1cea042c95f118d018e1d7831d0611017e00681710e7500b610282770276017c25e4023867a00b439f873b001a000c3a18023106500be001816f03fe02dc0be8056805b00bc19e80550059017e24a834a805b0cf439d873f0e86082c228802f0ab21b1c2da80a10dd6017c397802d11021c12016c73b001a04643998743041611442ac86c50cfa04244f686c30d761084111824b0e6215bc106802d15e6018c275809080c711442ac86bb084218f42d180850d4a1784031887881430cf400681190e661cfc3a1820b00be1cbc04ec225012f2bcc56a405f801a0cf439d81190e7e1d0c10584510ab21b1431b86bb0ffe184c303802f01c615bc13b8205027606c452f82b3097a19e412080c1092a10fc0588a2d0f0d015639d800d0037158c00d402f867a00bc39d84b7006700340788a08805f003408c82ed0e8500a62ee895e801b00a4006833c80370eac285400d801a00bc07f80330e76006c1d585690a1501360758abe80671d0c0068a39005d00a60068969005d008e36987fb01e21562006c0750e760cf4019833d0e76087c35b801b067a008c39d802f0d721bac397804d150e12e424e84510aba1af43e386bb021210844448735048600340af8028809b1cec3dd833c8053081436385df0d76184c32a858305f20e4c245860f08ce0aac0628029054500fe2948655026a0be2011c73b067a008c019c73d0e85008e19e873b0f8a0cf42aa801b0e76008c0b784890e7e1adc397875f0f7207dc39a849d04860272011c02f0e760cf4153801b0e7e1ae4382880d014a1cd4154802f048607fc00d803305a6008c3f28867057e0ccc01f80a906aa05042c0402383fe01ac12b816b0576008c091861902da0d3c0f2402f805e1cca018c1c302d900be00d833d0e7600c4017807480971cec274833c806f1adc1ed4031809605bc00d873b006e1ccc018873f03d605e449d810f067a11444058aff0d8e160c39887c907261d4431286ab035a1eb4028823480631ccc01b804b00361cec02a804d067a0d7c231810f0dd6068c36386bd0d8a1f2440f867d0f462bfc31286ad055e1cc40e982650b4a127c321839900610156399801b006e1cec026810f15fe1cc4130833d08c61d42026c93b006f1d0c39980370036012c02a833d01a60134162404980920282026c16f009a066202ac73300361cec01b84ab067a034c02f40378e861ccc025801b0e76015401b8469067902560c782f8806f00dc19e86eb02de2c3c2af86c50cfa1b1c3e483ab021e226c4ad87e3146206b4043c0e50f590156399801b0e760cf4375814d00f5012e025870480a71cfc0f586550b06021c49d404b829e014c02587350e66006c49d833d00aa1cfc0f580938caa160c043c3cd01260be202ac73b08d6006c0f1889a80970d0c02540538e0a1d0c029873300aa006c069833c80ab014c399801b0e760cf4235855f0d8e1af43eb87c9017e0a24398896713de2844527893f050d014e38287430e66012c375801b0e760cf442686c70d7a1f242ef87d7161e0eac087895b073e17fc15a89c7149e073c40180dd0cc1012e00d8733006f01ec19e401b806e000c39f8087003603dc35b82a900ea1cec227833d0e5e1cdc1f5855c8037015402580370006006c029878b012a0afc15081f102fe061421d8074812b006c01b8053010e0f0c35b809504961cc4001825f067a1e3c06f408780aa00dc001801b0dd601ac098805306e61e2c1e1841f061e10640538123066900f603581310246103c204803c80ab1adc02a4053803600dc001833d0f1e0aa439d873f147a1cdc029873480ab015400d80370006032451c40558036012c02a80370dd604c415f81c700061cec39780750e0a1cfc51e88b680ab1cec01b801b04961cc451c804b0006097c0a5817b04ae0aec020833d0f1e01542ae86bb0d8e181c2fc87050e5e1cfc185835280ab0aa4375808706e60f0c036841f012e0154055408780061cd439f8a3d0221012e01b800300361cec025873f0456088c37580cf056e0af415480870f160f0c19e878f0e5e1cdc2ae86bb0d7a207c08e83d5030a106c24c825c823b12b41684087803600dc154824b0e76012c398822b0dd6088c1168003010e0cf43c7855d0d761af439787370e6a19643e3820504ea020c19b885506d60872043c741010e1cc406fc72f038a1cda025c0370006006c02582250dd6033c064c73b067a1c14064873e8097012c0138236809700dc00d80cf0e7601d4025872e819f00dc51c801a8097037c4c3838a807b04cc1fd841b062e00ca01bc7430d6e012c19e803700361cec067873f03fe04740938221057e00f40a08185081a04ac0ff852d030a032c09e4127867a00dc067873f00960aa40a981270309)))) (q (q (ReplayFast.packedGroup 6 0xf5452182db062600ec0c4844b02a203343ca872e813f040400a820b015a027c03483690e5e1cc4277889c805f00bc034409f84960052044c0cb07761062034c027161201d419e8015037a027c03486eb0e5e000c04480a5015e1cfa044c003015a1cfc2af86bb0d8e181c3e487370d261c1406681d910c101a61e1849b00d2022402f878a815f0b6c237855f0d76181c39b82310d260592034c36500d1027e057809f0db60f6204fc09f037a1e2a058c84d08ea007c14b40af8aea005201ac0350e7d02b6237873e80030ac400040ab87360002054c349000100960128000813f06bc000400d801a027a052c4790001028e1db800081430034178409b8b720002047c52b000102261678000810b0524000407f9242000203bc90f000101c6006838c80df1304000405f898e000202dc435000101560a380008097135c000404988720002021c043000100d624080008037132c000401596121d0c00a86eb00360f6c019401b803601d2017c81d0001006e019833d0e5e158c00d8705005e0dcc0988b0f08ea156450486bb0d7a12ec25884a90ffe1f5c475839f07260c0c4c4402f867a29e4587401b867a00d41b98b0f005e006c39f4035837e0cf2019c0ed000100563a1801500ea1ccc39782d50345008e4078000802b0cf400a872f0ab61b1c2da801f0a9e063200ac33d002a01d40008705146e194a00dc4b10ca5005619e872f00ea000439f810d015e156c35e87d7037e153c3828077011100460dc8000801b10a4000c33d00020044006873b002a006c08c40018e66000451c8743002a01540084015801a008c19c8001127600cc011805b00de017c0378015041e031c011805b006a01bc00685630dd6156c35d87ff143a1cec008800d0ab61af43eb86c70b6a1f2408a89f915a20124501403580de008c02d873b006a11ac2ac86c70d7a1f243eb8011001a1cec4b789c70095017e006873b08d6156436380110d7a1f5c3e4896f1606012e5688a02806b01bc006873b0ab61aec3ff802300b612ac39f849d00021c140fa84df0536205a00ac001127601c439d801508a20034011805b0022012c39a803500be1baa01ac01500e201bc011805b001a156c35a86bb0ffe1cbc136803509d6205a038c73b002a1144011805b094a12d4038873315b21aec36385f90e5e1a3400687ff090e0044136876903c21b42038c04b0e6a0a4439d802300b612942558015001a158c00880010ab61aec36386c50ffe1f2433e806f143a1cbc136803500fe0ab454d87ac80df008c3994015801a008c02d873b002a11ac39983010046016c39d84b5094a12ac00a800d002211ac2ac86c70f921aec3ff87330ac61cbc13682ad043219e44b9405f827e23ea00ac0150067008c019805a802b008c02d873b00961cd4255873f002a0a4202dc00d02321db200ac49d00461cec25284b50e0a1cec234800d0ac600442ad86c50c6e1aec3ff8607000207d426f881700e206a409c863d0c560b6433d801513be1d1a01ac011074e0e5c39d8421001a156c35e881f0d8e16d435d87ff0ac6012c31e85dd006a016c29f82070412167c165882e80b7089c04d40358022003408983fd0109004619e800d006a0044399802300b600d439a405d89be07ba02dc0f100ba016c00085590d7a1f5c0b189750e61017602f805b801a017401ac00d011e0ce40508b0f0e7600d4050805b01460d0c375846b0ab21af43eb86c70f921aec3ff80010512284403787308147023c39940a180b600d4047800d0e7611ac3998559141209ac36386bd094a1f243eb896f04060e7c39d846b001a200c08b80fb0ea10246027801280b7016c047c33d0146023c000809106e604c4107873f04f6069c05040a3801a017c01a873b08d6156435d86bd0e5e1ffc3eb8a8b000202441b98131001a10640b183d50769024619e802300be1bac01a873b08d6156436385b510fe186c08280d5000200d439d846b001a156435e87d70d8e17e435d87ff02c6282439884a5096a0e7c05c8802811f017c01a873b095600342358a0880b7003408c8732806b00d4006873b011e0464505805a811f024419e808f006b00d438240a191ca03440c94095919a29bc17e406f801a1cec3de8267125a247446684b5015a1d4201ac09500de009c006803507b21cfc12880a101460294006856306be1cdc13680468147028c052c00d01e20d7c16a85588147003439d84510ab21aec35e87ff0fae2a2c05183d51352231a051c3730146191a050c0350e650256037820f006a0d7c399406f801a00d4128802707b21cfc050806f014a1bac1a1809480df00041b2800d0ac603ac399872f00de03ca052c47b05b6003437583d90ab61aec39b87330e5e09b411840a1801a00d401383d904a22c2437583430aa6025639b873b08a2003421085570d761b1431b86590ac61ccc16b843709d6025417e88ca812b041c006873b08a2155c36286370d7a1f5c3a8826b073e040c4ef80510451013639984650e6100d601a8001009900d6013874104a21cfc375800d0e76000407885570d8a18dc35e87d70ac60d0c04a8223161225a413587b5073e284424e85dd0cda154c39b82d7054a06cc51784df036a162c01a88f6812b1cbc006855b0d7619641a1809501421cdc04182d703660d842c585f6814300342ad86bb00021c5407f40958c0e) (ReplayFast.packedGroup 6 0x26dc26f81b28043010c12f828f11ca163c198805c802b0014007845f0ab21b1c2fc87370dd6140c002815d0aa61cba007c00b001e00543828021000a08ac22b84e50262202435d86c30d1a18d416b89db148206ec1948455088e109c12f82130eb20afc2f581c7077e1772010c73f000a000c3828743071607fc2b1879b04be011a00ac00f002a00140108798802b003c39f8705001600d400a855b0d76001432c86eb0e5e117416b89f30bee05642c581b28043001427287050dd62904041872f04461932008c0050ac6139435d86bd0ffe1f5c40b8925073e275c5498010802b0094002823f00de0232008c0e50d31003e002800b0e0a1cdc007802100220054035804115de02e2020c00508ba1d0c2588a08802b0014272845d0e6e002c00a824b0e6215bc020873510fa223c0d486bd0d861fec07287c70c6a06444a18935015e1492020c3c30f1601dc0338072802b00543a14021800a1cdc007845d0d721d0c4b48015800a12c42b181f3111e038447d81cd03be03941bf85a50ce5003e002845d0e0a0b7439f803500061d0c2b18011002a02a4479855707621af439a87d706ca215c039849d00ca201c1b184df001d005600280150e6a000c3a1845d0aae1af43eb80210e5e009442b849d0119008600187430dc6011200ac0550165002e19e80150d6e018c05b8005002a018c02486b90096092c398822b01320c8c397816f1472115c42f86bb0d8a1b0c3fd86590c6e19f431a819109ce016412b8041025a0aa439b828506f229344e682d70686002c1eb8021001a16dc3d180fd0b75016600286c50c6e1af43e386bb0d1a196419186b905521cdc52689cd05ae002c1eb8059001a0e9436088a880b3001436186350d8a19f431b832308ae0c143d180590a35012e002872f08ae1bac2af804b0d89018e0028049002a0a9c3a1872f0646217c35d86c70d8a1b0c303868d0bf219f431a8063013201d4004870504760ee40e8815d0cbe0a241d5840701fa170414085cb10e229ec104871d011501d642f86bd0fae008c37281370089018e002804910be1b143978457002a1bac025c2cd0479012619e80150d6e1cfc002804900fe0e4c00a824b0096028c30b80990d7228e439787310e0a081404987350aba1aec35e83570f8e169c36080628097005435b873f0dd6012c024807f0726005400d86b9006a07fc055830d007e02b411e404980920cf2031c59d0b8e001430388e3000a057430386590d1a187c35482d707aa06742234049802a1adc0248015000a018c3a1873f0e5e0eac22e85570d761af430387d711761cc40b189ef13f6234c42284bb0bba1a8403a8705002e1b744384075800a08ac01a81ff00ea09240a0811e80c7049439f806300eb0014115803503fe0afc12481350315012600a86b7002a012400287430dd61cbc2ad845d0552171435d87370a6e196434682990795012602480150e861cbc03180050ab61b1433e86bd0fae1aec303873f08ba1bac190873102520814495842b13f6127425d85dd015619b4350831902420e1c089880304e6058410a4049802a1adc002801508ba1574362867d12d21d0c39f86eb0e5e12bc19580430179005600a833c8053026c1888048802b005404b8075000a202435d87ff08ae1b0c31a86c50cfa02743758a39014a00a4382806b0e5d027619181ab0d7101d600a8097000a1cfc03886b9017e1bac04e8075014708ac05140bf800a21f4362867d035603d405ec31901561c1204bc33d158e005639a833d000a005404b80bd0c2e157c36186350e0a024c0528a38812701c439f80930d7102f6002845d017a154c51940bd800a1cfc01a807103fe14a426f85530179025e00a8097044a154c0028b130679025e04b8005067a1d0c37587050c2e157435d86c70d7a1ffc2da85f90fae140c0ad88eb000a0e9c1cb85630d9621fc126869c812f00543a080050446025a051c0050e7e00d400d807f03fe14c4186822e805300142728139064620d428c84e70966128c0ef80291389005605f801500eb02dc19e4015817e001419e87350e5e040422e855f0d761ffc00a8075150d005639f8035049601fc051834d002902fe3a1833d0ac61a5c19e872f0682011205cc24b0e5e01d439840a5800a139405240b784960022057c94d04fd02b639a832f0e5d029619181d90a31006600c80048147006c024409f82c6002200cc70500321cba03ac907000901a60b7806386420022025c0050e5e1bac0cf870480130014397870500121cc2016c09f0e690016584833d000a01d2015c04b0efd001600281fd00d2000c01681fd00d2018c00280a30e5e000c05686b90e6a092c39f85590e621aec35e87fb0c261ffc38285a70055028e0fe8069000a000c052873f0146092c04d872f0e6202dc03b80af10bd02de1de8076815f1b3435d40638006001451c802d8e6a1cfc0f38732805709dc016802b058612cc03140a9845607fc054827080d301d403480050c161cd204fc2470e6501a6034807481131d0c372804480d301a4002872680d30c8400287350e5e1d0c39886e312d1017e1ed8022805f01ec39940158e5e13bc3984005867a2c2403a8015037a000c002802f0e7e1ccc397870504da256201dc055000d00060448000800b01d400a820b054e01a404f83c306e61e2c09880010832107c002805f0582)) (q (ReplayFast.packedGroup 6 0x1c11e40178e6a0006000833c800f00140ae81f700490006002800d002e001c1e18013003e007422f8b0f119e006c35d86c3016a1a343ff863501ee03ec0858001001a00140f1801706e6139424385190a2e0c6417f84171386249a003c00d00da001c00e8013003e0d0c00c8084803f00340028b0f0026005c00e845f00da094400385590d8e1af43e487d704060e7c00f872f010a1a6c4fd86b7048a0ecc4ef401f801a002c036800701b2021200ec00d00da00ec382401b801a005c0018aff052a02ea00cc8cf07061d0a00bc33d000a005c22f8019003e006c0ec889b0025006e019800c8033001400b801300322b8400f40198032005c0298742802f001400f801708ae004c08788a50042007c009801d03461b1c57f87c915021cc200bc0050e7e008400d801f00261c1400e803508ba226c2af81c70d8e1f244ad826d002d008600c8742803f2c3c006401d818e003200cc33d001a006458783ab0026043c4554019867a00340058b0f00321ccc002845f0aae1b1433e86bd0fae0eac087889b0ea215fc11a87e3160623cc21581cf01ca0bfc2b288028033003458785750032002c006801d0e650066005801900461c2a00ec1430e0900661d5810f0ab625044ad829d046a1b1402881ad0cfa021c3f1401581320032008c0d70bc9003e00285330ad206dc141400d801600b40058011001e15d4006803680230014008800f067a004c0068743034609443c586c70d86115c0ee849d00ee1f2431a82ad0a2e032c00e4011801e00443a180150dd6004c006829f038e07540ee87050e7e01c401a801780fe0f3401f401580221d0c009800f032a01fc39f86eb03461b1c3e48aac80231bac005800f00260cf400681150792068c06c829d03021b1c0e581db049d003e00680230e0a1adc00a400d801600b400580050672003439f8457001e1bac1a180130abe1aec3ff892901f21cc2007c0050016003419c85550e7e115c01182390ab21aec00c85530c9a1cda006c00b005a1bac00687430006004c08a81a30d8e1f24007870515ae068c36387c9127624740aa400f8dd600343a180030026068c362867d0d8e1f2435d87ff022a003c01185530e6e0f742028aa306322b4415a81c703b6173c26f808e801b002c002800f0a0e0ce42aa86eb0ac6004422e85570d761b1c36287ff0b6a18dc00b8239001a2874382801f0aa61cdc16b8a2f0342059c1f382fb12ba08ca006c00b000a0ce422e85570d8a18dc35e87d70d761a342b183430a0e1c2c00f85530e6e0b5c51781a102ce0f8c010800d0789008600285070141005e005800506721bac008845d0aae1b1431b86bd0fae1aec3ff86590ac60d0c0078023002628744fd85790976154c39b82d7012a076c47b80808023001400583390dd600440118013022a034c382845f05120132008c26f0025003e005802d001e1d0c00186eb00261cbc13681870fbd003e00580050dd60ce4007855b08ba1aec00880170e6e0b5c009872f04da17da00bc00b000a0ce42ad86bb0d1a181c2b1836500261cbc079870504da0f5403c4011801615d402f400f801e008c008801380161cca008c00b000a1bac19c86170ab61b1433e86c70bf21aec2b181150e5e03cc38286f3002e07842758388801f002c2ba83da801b0bec4fd839f0b36003432480908017009c19e800f0d6e003c005800500821cba005c00b001e004401080130e86208c015802880030dcc000402b800a1ae411580c304ae0ae41548031007a016c2c14029800a00ac11585070262219c15f8335054207c40bf8185028a106c21d8373030600a2009c0130072010c3ab80030ea5010e002815d002e137c01282a90f12000c3c240398e7e000c38c4021801600440078020802704c401a822b0e7e004c4644021800a1cbc010803900831c140ae801709be0aa40128736807315d4011808900fa0014115845d02620afc0e382a102fe061426f821b14aa1aba010c0050e5e1cfc010870502ba07dc0128737014e0db40978184804b001422e887d05ae1aec33386070d1a084410a836f04be14e433b8184804304c40b7803503fe004c02b401d84be067200ac0050dd61cbc522823c802707fc12b8331015614bc13182168023001400786eb08ba1adc397887d0d760aa439b82d7010617dc0ac89bf04be0702007c00b001e004c008800504a205bc16e87430032092c11287310ade005435d887c802b00143ff864d124a1cdc1ea870c80230014009800f0016005400881d903e50046002801502de006411289691012001435d864d0021005600280150ac604c422f816f0e7e156401086bb0d8e1af430387ff0bf21f5c504839f13f623ac25d85dd07260ec439a837300c210641ea8591003a1cbc1128038803b00140ae895f03ae00740bb4021800a158c03482250aa61cdc023893904be05441454015800a158c39f81f9002a09645778020802b05bc04f4013800a003c22f80130dd600542af86c70bf21b24411401580160942009c005001e117c2b185590d761a343ff80150026139449283e307ce001422f86eb05ae18cc0b384550c0a16f418e85dc8027001400a800f08be156435e87d70f8e1b1c2fc85b50d76196400586eb0e7e0b5c00f816701620c6417d80250a0623ac0ab839d092227ec3e185dd0026192c0274025800a010c0fc89690a5a) (q (ReplayFast.packedGroup 3 0x1f2403d85070e86001c38289b5001a002c25880b500221a6a005c0130006141c4da870500161cdc1448001002e005400280130006115c2ac86c30c6a1af43eb86c70bf21f240f3807b0e62046c06d85cd13ae221c49e817304ca17cc0f489dd068a05da006c005002e001c38287430026000c22b85590d7a1f5c36387c90d761a340f380e70fce2a4c2f186ad110e03ec007400b802e0004002801300f6000c0f3828900120b7400c40078016003400981430045000e000800b000e000c39f4007800e004c00d86b6800f002c1ed80130036008c39780070e09006e0008724800700bc0014019801a0db412940078e7e) (ReplayFast.packedGroup 2 0xcf40018013001a0004003800903ba00142ac86c70f920ab412f82a90d8618d439b800f0b060e4c005400f893a01dc28b80cb033900260018013000e003457f80230d6e0022000c00100f500360f380168017222c00b400588ae0012003c001000a0054009800308ae156436186350d8e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2484982 : (runProg 6 (evenMask 217) (s2484982,get4 s2484982 0) p2484982).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h26 h28 h36 h44 h58 h59 h64 h74 h82 h94 h100 h123 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u18 := (R u82 Z864 82)
  have u90 := (R u94 (R u82 (R u74 Z1331 74) 82) 94)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3903 u26 26) u90 90)
  have u67 := (R (R Z3904 u26 26) u90 90)
  have u33 := (R (R Z4020 u26 26) u90 90)
  have u97 := (R (R Z4021 u26 26) u90 90)
  have u39 := (R (R Z4023 u26 26) u90 90)
  have u103 := (R (R Z4024 u26 26) u90 90)
  have good : Claims4 f s2484982 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z1228,(R (R Z2456 u44 44) u64 64),Z3545⟩,⟨Z500,Z1577,Z2686,Z3775⟩,⟨Z765,(R u37 Z1909 37),(R Z2856 u103 103),Z3979⟩,⟨(R u82 Z1008 82),(R u37 Z2281 37),(R u94 Z3204 94),Z4141⟩⟩,⟨⟨(R Z162 u3 3),(R Z1388 u89 89),(R u57 Z2490 57),Z3616⟩,⟨(R (R (R Z572 u10 10) u28 28) u44 44),Z1598,Z2755,Z3820⟩,⟨Z791,Z2026,Z2891,Z4008⟩,⟨(R (R Z1102 u18 18) u30 30),Z2340,Z3322,(R (R Z1102 u18 18) u30 30)⟩⟩,⟨⟨Z334,(R Z1470 u30 30),(R Z2615 u59 59),Z3668⟩,⟨(R (R Z673 u10 10) u30 30),Z1712,Z2780,Z3861⟩,⟨(R Z833 u18 18),(R Z2086 u33 33),(R u123 (R u121 Z3026 121) 123),(R (R Z4031 u26 26) u90 90)⟩,⟨(R u71 Z1169 71),Z2366,Z3386,(R u71 Z1169 71)⟩⟩,⟨⟨(R u1 Z401 1),Z1554,(R u36 Z2657 36),Z3722⟩,⟨(R u7 Z722 7),(R u36 Z1822 36),Z2807,Z3884⟩,⟨Z935,(R (R Z2195 u44 44) u59 59),(R (R Z3104 u122 122) u128 128),Z4061⟩,⟨Z1199,Z2392,Z3467,Z1199⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u57 Z1251 57),Z2462,Z3574⟩,⟨(R Z514 u3 3),Z1582,(R Z2697 u100 100),Z3782⟩,⟨Z771,Z1931,Z2860,Z3983⟩,⟨Z1028,(R u37 Z2290 37),Z3226,Z4145⟩⟩,⟨⟨Z261,Z1430,Z2541,Z3635⟩,⟨(R u74 Z585 74),Z1614,Z2762,Z3825⟩,⟨Z799,Z2031,(R Z2907 u128 128),Z4012⟩,⟨(R u7 Z1132 7),Z2344,Z3331,(R u7 Z1132 7)⟩⟩,⟨⟨(R u7 Z340 7),(R u94 Z1529 94),(R Z2620 u59 59),Z3689⟩,⟨(R u94 Z681 94),(R u36 Z1727 36),Z2788,Z3866⟩,⟨(R u82 Z897 82),(R (R (R Z2141 u10 10) u44 44) u58 58),(R u123 (R u121 Z3036 121) 123),Z4041⟩,⟨Z1183,Z2370,Z3425,Z1183⟩⟩,⟨⟨(R u65 Z424 65),Z1558,(R u36 Z2661 36),Z3743⟩,⟨(R u71 Z733 71),(R (R u36 Z1842 36) u44 44),Z2815,Z3940⟩,⟨Z948,Z2253,(R u57 Z3112 57),Z4074⟩,⟨Z1205,(R Z2404 u39 39),Z3486,Z1205⟩⟩⟩,⟨⟨⟨(R u36 Z154 36),Z1355,Z2474,Z3579⟩,⟨Z525,Z1586,(R u37 Z2710 37),Z3787⟩,⟨Z775,(R u101 Z1936 101),Z2872,Z3993⟩,⟨Z1062,(R (R Z2325 u105 105) u125 125),(R (R Z3234 u59 59) u64 64),Z4155⟩⟩,⟨⟨(R Z270 u5 5),Z1440,(R (R Z2567 u18 18) u58 58),Z3653⟩,⟨Z605,(R (R Z1630 u30 30) u64 64),Z2768,Z3829⟩,⟨Z803,Z2057,(R Z2911 u128 128),(R (R Z4018 u26 26) u90 90)⟩,⟨(R u7 Z1145 7),Z2348,Z3337,(R u7 Z1145 7)⟩⟩,⟨⟨(R u7 Z344 7),(R u94 Z1536 94),Z2649,Z3707⟩,⟨(R u94 (R u74 Z697 74) 94),(R (R (R Z1760 u66 66) u97 97) u100 100),Z2793,Z3875⟩,⟨Z917,(R u74 Z2158 74),(R u123 (R u121 Z3040 121) 123),Z4045⟩,⟨Z1189,Z2379,Z3434,Z1189⟩⟩,⟨⟨(R u74 Z479 74),Z1563,Z2665,Z3756⟩,⟨(R u71 Z742 71),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R Z2830 u39 39),Z3960⟩,⟨Z977,Z2261,(R u57 Z3123 57),Z4132⟩,⟨Z1213,Z2411,Z3506,Z1213⟩⟩⟩,⟨⟨⟨Z158,(R (R Z1365 u28 28) u59 59),(R Z2484 u128 128),Z3610⟩,⟨Z546,Z1591,(R u101 Z2729 101),Z3801⟩,⟨Z780,Z2011,(R Z2884 u64 64),Z3997⟩,⟨Z1092,Z2333,(R (R Z3261 u125 125) u128 128),Z4161⟩⟩,⟨⟨(R u71 Z320 71),(R Z1446 u90 90),(R (R Z2588 u113 113) u122 122),Z3661⟩,⟨Z635,(R u94 Z1634 94),Z2772,Z3854⟩,⟨(R u1 Z823 1),(R u57 Z2070 57),(R u57 Z2926 57),(R (R Z4027 u26 26) u90 90)⟩,⟨Z1151,Z2354,Z3372,Z1151⟩⟩,⟨⟨(R u71 Z369 71),(R u94 Z1546 94),(R u36 Z2653 36),Z3716⟩,⟨(R u7 Z714 7),(R (R (R Z1791 u3 3) u33 33) u39 39),Z2797,Z3880⟩,⟨Z922,Z2188,(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64),Z4056⟩,⟨Z1195,Z2385,Z3446,Z1195⟩⟩,⟨⟨Z493,Z1568,Z2677,Z3760⟩,⟨Z759,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2839,Z3972⟩,⟨(R (R Z996 u18 18) u28 28),(R Z2270 u100 100),(R (R (R Z3180 u30 30) u58 58) u64 64),Z4137⟩,⟨Z1223,(R Z2434 u103 103),Z3515,Z1223⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1229,(R (R Z2458 u44 44) u64 64),Z3548⟩,⟨Z503,Z1579,Z2688,Z3776⟩,⟨Z768,(R u37 Z1910 37),(R Z2857 u103 103),Z3980⟩,⟨(R u82 Z1009 82),(R u37 Z2284 37),(R (R (R Z3205 u122 122) u125 125) u128 128),Z4142⟩⟩,⟨⟨Z184,Z1425,(R u57 Z2493 57),Z3618⟩,⟨(R u74 Z573 74),Z1600,Z2757,Z3821⟩,⟨Z794,(R u36 Z2028 36),Z2895,Z4009⟩,⟨(R u82 Z1103 82),Z2341,Z3324,(R u82 Z1103 82)⟩⟩,⟨⟨(R u7 Z335 7),(R Z1471 u30 30),(R Z2616 u59 59),Z3670⟩,⟨(R (R Z675 u10 10) u30 30),(R u36 Z1723 36),Z2781,Z3862⟩,⟨(R u82 (R u65 Z840 65) 82),Z2117,(R u123 (R u121 Z3027 121) 123),(R (R Z4032 u26 26) u90 90)⟩,⟨(R u71 Z1172 71),Z2367,Z3388,(R u71 Z1172 71)⟩⟩,⟨⟨(R u1 Z402 1),Z1555,Z2658,Z3724⟩,⟨(R u7 Z723 7),(R u36 Z1825 36),Z2808,Z3885⟩,⟨(R Z938 u3 3),(R Z2218 u105 105),(R u57 Z3106 57),Z4070⟩,⟨Z1200,Z2394,Z3469,Z1200⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u57 Z1253 57),Z2463,Z3575⟩,⟨(R Z515 u3 3),Z1583,Z2700,Z3783⟩,⟨Z772,(R u101 Z1932 101),Z2862,Z3984⟩,⟨Z1032,(R u37 Z2291 37),Z3231,Z4147⟩⟩,⟨⟨Z264,Z1437,(R Z2562 u58 58),Z3645⟩,⟨Z597,(R (R Z1627 u28 28) u30 30),Z2764,Z3826⟩,⟨Z800,(R Z2035 u39 39),Z2908,Z4014⟩,⟨(R u7 Z1135 7),Z2345,Z3333,(R u7 Z1135 7)⟩⟩,⟨⟨(R u7 Z341 7),(R u94 Z1530 94),(R Z2643 u113 113),Z3690⟩,⟨(R u94 (R u74 Z684 74) 94),(R u36 Z1728 36),Z2790,Z3868⟩,⟨(R u82 Z903 82),(R (R (R Z2143 u10 10) u44 44) u58 58),(R u123 (R u121 Z3037 121) 123),Z4042⟩,⟨Z1184,Z2371,Z3427,Z1184⟩⟩,⟨⟨(R u74 Z467 74),Z1559,Z2662,Z3746⟩,⟨(R u71 Z736 71),(R (R u36 Z1843 36) u44 44),Z2817,(R (R Z3942 u26 26) u90 90)⟩,⟨(R Z966 u67 67),Z2255,(R u57 Z3116 57),Z4076⟩,⟨Z1206,(R Z2406 u39 39),Z3500,Z1206⟩⟩⟩,⟨⟨⟨Z155,Z1358,Z2479,Z3589⟩,⟨Z529,Z1588,(R u37 Z2712 37),Z3789⟩,⟨Z776,(R u101 Z1937 101),Z2875,Z3994⟩,⟨(R Z1070 u69 69),Z2329,(R (R Z3236 u59 59) u64 64),Z4156⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R Z1441 u90 90),Z2579,Z3654⟩,⟨Z609,(R (R Z1631 u28 28) u64 64),Z2769,Z3830⟩,⟨Z804,(R (R Z2059 u100 100) u103 103),(R u57 Z2923 57),(R (R Z4019 u26 26) u90 90)⟩,⟨(R u7 Z1146 7),Z2349,Z3338,(R u7 Z1146 7)⟩⟩,⟨⟨(R u71 Z365 71),(R u94 Z1540 94),(R u36 Z2650 36),Z3708⟩,⟨(R u7 Z707 7),(R (R (R Z1761 u66 66) u97 97) u100 100),Z2794,Z3876⟩,⟨Z918,(R u74 Z2161 74),(R u123 (R u121 Z3041 121) 123),Z4046⟩,⟨Z1191,Z2380,Z3437,Z1191⟩⟩,⟨⟨(R (R u74 (R Z487 u66 66) 74) u90 90),Z1564,(R u36 Z2666 36),Z3757⟩,⟨(R u71 Z748 71),(R u101 Z1891 101),Z2833,Z3961⟩,⟨(R (R Z992 u18 18) u28 28),Z2262,(R u57 Z3124 57),Z4134⟩,⟨Z1217,Z2412,Z3509,Z1217⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),(R (R Z1366 u28 28) u59 59),(R Z2485 u128 128),Z3613⟩,⟨(R (R (R Z569 u10 10) u28 28) u44 44),Z1594,(R (R Z2748 u113 113) u125 125),Z3805⟩,⟨Z782,(R u36 Z2022 36),(R Z2885 u64 64),(R (R Z3999 u26 26) u90 90)⟩,⟨(R (R Z1097 u18 18) u30 30),Z2335,Z3318,Z4165⟩⟩,⟨⟨(R u71 Z321 71),Z1447,Z2594,Z3663⟩,⟨(R Z646 u69 69),(R u94 Z1635 94),Z2773,Z3858⟩,⟨(R u1 Z825 1),(R u57 Z2074 57),(R u57 Z2927 57),(R (R Z4028 u26 26) u90 90)⟩,⟨(R u71 Z1158 71),Z2356,Z3382,(R u71 Z1158 71)⟩⟩,⟨⟨(R u71 Z370 71),(R u94 (R Z1547 u90 90) 94),Z2654,Z3718⟩,⟨(R u7 Z716 7),(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),Z2799,Z3881⟩,⟨Z924,(R (R Z2191 u44 44) u59 59),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4057⟩,⟨Z1196,Z2386,Z3449,Z1196⟩⟩,⟨⟨Z496,Z1569,Z2680,Z3761⟩,⟨Z761,(R u37 Z1906 37),Z2841,Z3974⟩,⟨(R u82 Z997 82),(R Z2273 u100 100),(R (R (R Z3181 u30 30) u58 58) u64 64),Z4138⟩,⟨Z1224,Z2435,Z3519,Z1224⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u57 Z1248 57),(R (R Z2460 u44 44) u64 64),Z3550⟩,⟨Z509,Z1580,Z2691,Z3778⟩,⟨Z769,(R u37 Z1911 37),(R Z2858 u103 103),(R (R Z3981 u26 26) u90 90)⟩,⟨Z1021,(R u37 Z2285 37),Z3211,Z4143⟩⟩,⟨⟨(R (R (R Z189 u66 66) u67 67) u100 100),Z1426,(R u57 Z2499 57),Z3619⟩,⟨(R u74 Z574 74),Z1605,Z2758,Z3823⟩,⟨Z796,(R u36 Z2029 36),Z2897,Z4010⟩,⟨(R u94 (R u82 Z1119 82) 94),Z2342,Z3328,(R u94 (R u82 Z1119 82) 94)⟩⟩,⟨⟨(R u7 Z336 7),(R u94 Z1476 94),(R Z2618 u59 59),Z3674⟩,⟨(R Z676 u30 30),(R u36 Z1724 36),Z2783,Z3863⟩,⟨(R u82 Z891 82),(R (R Z2138 u44 44) u58 58),(R u123 (R u121 Z3028 121) 123),(R (R Z4033 u26 26) u90 90)⟩,⟨(R u71 Z1175 71),Z2368,Z3390,(R u71 Z1175 71)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z1556,(R u36 Z2659 36),Z3733⟩,⟨(R u7 Z725 7),(R u36 Z1831 36),Z2811,Z3886⟩,⟨(R Z940 u3 3),Z2250,(R u57 Z3110 57),Z4071⟩,⟨Z1201,Z2395,Z3472,Z1201⟩⟩⟩,⟨⟨⟨(R (R Z61 u10 10) u18 18),(R u57 Z1254 57),Z2470,Z3577⟩,⟨(R Z519 u3 3),Z1584,(R u37 Z2703 37),Z3784⟩,⟨Z773,(R u101 Z1933 101),Z2863,Z3991⟩,⟨(R Z1049 u5 5),Z2299,(R (R Z3232 u59 59) u64 64),Z4148⟩⟩,⟨⟨Z267,Z1438,(R (R Z2563 u18 18) u58 58),Z3651⟩,⟨Z599,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2766,Z3827⟩,⟨Z801,Z2051,(R Z2909 u128 128),Z4015⟩,⟨(R u7 Z1137 7),Z2346,Z3335,(R u7 Z1137 7)⟩⟩,⟨⟨(R u7 Z342 7),(R u94 Z1534 94),Z2647,Z3701⟩,⟨(R u94 (R u74 Z690 74) 94),(R Z1737 u33 33),Z2791,Z3873⟩,⟨(R (R u82 (R Z915 u66 66) 82) u90 90),Z2154,(R u123 (R u121 Z3038 121) 123),Z4043⟩,⟨Z1186,Z2372,Z3432,Z1186⟩⟩,⟨⟨(R u74 Z470 74),Z1560,(R u36 Z2663 36),Z3752⟩,⟨(R u71 Z739 71),(R (R u36 Z1844 36) u44 44),Z2824,Z3951⟩,⟨(R Z969 u67 67),Z2256,(R u57 Z3117 57),Z4077⟩,⟨Z1210,(R Z2408 u39 39),Z3501,Z1210⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),(R (R Z1363 u28 28) u59 59),(R Z2482 u128 128),Z3591⟩,⟨(R Z540 u67 67),Z1589,(R u37 Z2716 37),Z3791⟩,⟨Z777,(R u101 Z1939 101),(R Z2880 u64 64),Z3995⟩,⟨Z1076,Z2330,(R u123 Z3255 123),Z4159⟩⟩,⟨⟨(R u7 Z304 7),(R Z1443 u90 90),(R u82 Z2580 82),Z3656⟩,⟨(R Z621 u5 5),(R (R (R Z1632 u28 28) u30 30) u64 64),Z2770,Z3833⟩,⟨Z805,(R (R Z2060 u100 100) u103 103),(R u57 Z2924 57),(R (R Z4025 u26 26) u90 90)⟩,⟨(R u7 Z1148 7),Z2351,Z3339,(R u7 Z1148 7)⟩⟩,⟨⟨(R u71 Z367 71),(R u94 Z1541 94),Z2651,Z3710⟩,⟨(R u7 Z710 7),Z1765,Z2795,Z3878⟩,⟨Z919,(R (R Z2164 u105 105) u122 122),Z3052,Z4047⟩,⟨Z1193,Z2382,Z3439,Z1193⟩⟩,⟨⟨(R (R u74 (R Z491 u66 66) 74) u90 90),Z1565,(R u36 Z2667 36),Z3758⟩,⟨(R u71 Z751 71),(R u101 Z1892 101),Z2834,(R (R Z3962 u26 26) u90 90)⟩,⟨(R (R Z994 u18 18) u28 28),Z2265,Z3158,Z4135⟩,⟨Z1221,Z2414,Z3510,Z1221⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),(R u123 Z1385 123),(R Z2486 u128 128),Z3614⟩,⟨(R (R (R Z570 u10 10) u28 28) u44 44),Z1595,Z2753,Z3810⟩,⟨Z788,(R u36 Z2023 36),Z2886,Z4000⟩,⟨(R (R Z1098 u18 18) u30 30),Z2336,Z3319,(R (R Z1098 u18 18) u30 30)⟩⟩,⟨⟨(R u71 Z330 71),(R Z1468 u30 30),Z2606,Z3665⟩,⟨Z652,(R u94 Z1644 94),Z2776,Z3859⟩,⟨(R u1 Z827 1),(R u57 Z2076 57),(R u57 Z2928 57),(R (R Z4029 u26 26) u90 90)⟩,⟨(R u71 Z1163 71),Z2358,Z3384,(R u71 Z1163 71)⟩⟩,⟨⟨Z386,(R u94 (R Z1551 u90 90) 94),(R u36 Z2655 36),Z3719⟩,⟨(R u7 Z719 7),(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),Z2802,Z3882⟩,⟨Z926,(R (R Z2193 u44 44) u59 59),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),Z4059⟩,⟨Z1197,Z2388,Z3456,Z1197⟩⟩,⟨⟨Z497,Z1571,Z2682,Z3762⟩,⟨Z762,(R u37 Z1907 37),Z2850,Z3975⟩,⟨(R u82 Z999 82),Z2276,(R (R Z3183 u30 30) u58 58),Z4139⟩,⟨Z1225,Z2439,Z3534,Z1225⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),(R u57 Z1250 57),(R (R Z2461 u44 44) u64 64),Z3572⟩,⟨Z512,Z1581,(R Z2694 u100 100),Z3780⟩,⟨Z770,(R u37 Z1913 37),Z2859,Z3982⟩,⟨Z1025,(R u37 Z2287 37),Z3225,Z4144⟩⟩,⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),Z1428,(R u57 Z2503 57),Z3620⟩,⟨(R u74 Z584 74),Z1606,Z2760,Z3824⟩,⟨Z797,(R u36 Z2030 36),(R Z2906 u128 128),Z4011⟩,⟨Z1129,Z2343,Z3330,Z1129⟩⟩,⟨⟨(R u7 Z339 7),(R u94 Z1528 94),(R Z2619 u59 59),Z3675⟩,⟨(R (R Z678 u10 10) u30 30),(R u36 Z1726 36),Z2784,Z3864⟩,⟨(R u82 Z894 82),(R (R (R Z2140 u10 10) u44 44) u58 58),(R u123 (R u121 Z3029 121) 123),Z4035⟩,⟨Z1182,Z2369,Z3424,Z1182⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z1557,Z2660,Z3742⟩,⟨Z728,(R (R u36 Z1839 36) u44 44),Z2813,Z3939⟩,⟨Z945,Z2252,(R u57 Z3111 57),Z4073⟩,⟨Z1202,Z2401,Z3477,Z1202⟩⟩⟩,⟨⟨⟨Z141,Z1341,Z2472,Z3578⟩,⟨Z522,Z1585,(R u37 Z2706 37),Z3786⟩,⟨Z774,(R u101 Z1934 101),Z2866,Z3992⟩,⟨Z1058,(R u101 Z2304 101),(R (R Z3233 u59 59) u64 64),Z4154⟩⟩,⟨⟨(R Z269 u5 5),Z1439,(R (R Z2565 u18 18) u58 58),Z3652⟩,⟨Z602,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2767,Z3828⟩,⟨Z802,Z2053,(R Z2910 u128 128),(R (R Z4017 u26 26) u90 90)⟩,⟨(R u7 Z1139 7),Z2347,Z3336,(R u7 Z1139 7)⟩⟩,⟨⟨(R u7 Z343 7),(R u94 Z1535 94),Z2648,Z3703⟩,⟨(R u94 (R u74 Z695 74) 94),Z1755,Z2792,Z3874⟩,⟨(R (R u82 (R Z916 u66 66) 82) u90 90),(R u74 Z2156 74),(R u123 (R u121 Z3039 121) 123),Z4044⟩,⟨Z1187,Z2374,Z3433,Z1187⟩⟩,⟨⟨(R u74 Z473 74),Z1562,(R u36 Z2664 36),Z3754⟩,⟨(R u71 Z740 71),(R u37 Z1885 37),(R Z2829 u39 39),Z3959⟩,⟨Z970,Z2259,(R u57 Z3118 57),Z4078⟩,⟨Z1212,Z2409,Z3505,Z1212⟩⟩⟩,⟨⟨⟨(R u36 Z157 36),(R (R Z1364 u28 28) u59 59),Z2483,Z3596⟩,⟨(R Z545 u67 67),Z1590,Z2722,Z3792⟩,⟨Z778,(R u101 Z1940 101),(R Z2881 u64 64),Z3996⟩,⟨Z1080,Z2332,Z3257,Z4160⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R Z1444 u90 90),(R u82 Z2586 82),Z3658⟩,⟨(R Z625 u5 5),(R u94 Z1633 94),Z2771,Z3835⟩,⟨Z811,(R u57 Z2067 57),(R u57 Z2925 57),(R (R Z4026 u26 26) u90 90)⟩,⟨(R u7 Z1149 7),Z2353,Z3351,(R u7 Z1149 7)⟩⟩,⟨⟨(R u71 Z368 71),(R u94 Z1542 94),Z2652,Z3712⟩,⟨(R u7 Z713 7),(R u36 Z1773 36),Z2796,Z3879⟩,⟨Z921,Z2170,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z4048⟩,⟨Z1194,Z2383,Z3443,Z1194⟩⟩,⟨⟨(R (R u74 (R Z492 u66 66) 74) u90 90),Z1566,Z2674,Z3759⟩,⟨Z758,(R u101 Z1901 101),Z2837,Z3964⟩,⟨(R Z995 u28 28),Z2268,(R (R Z3179 u58 58) u64 64),Z4136⟩,⟨Z1222,Z2418,Z3512,Z1222⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),(R u123 Z1386 123),(R Z2487 u128 128),Z3615⟩,⟨(R (R Z571 u28 28) u44 44),Z1597,Z2754,Z3816⟩,⟨Z790,Z2025,Z2888,Z4001⟩,⟨(R (R Z1101 u18 18) u30 30),Z2339,Z3321,(R (R Z1101 u18 18) u30 30)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R Z1469 u30 30),Z2613,Z3666⟩,⟨Z656,(R Z1657 u128 128),Z2778,Z3860⟩,⟨(R u1 Z828 1),(R u57 Z2080 57),(R (R (R u57 Z2929 57) u58 58) u59 59),(R (R Z4030 u26 26) u90 90)⟩,⟨(R u71 Z1165 71),Z2361,Z3385,(R u71 Z1165 71)⟩⟩,⟨⟨(R u1 Z398 1),Z1553,Z2656,Z3721⟩,⟨(R u7 Z720 7),(R u36 Z1819 36),Z2806,Z3883⟩,⟨Z932,(R (R Z2194 u44 44) u59 59),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),Z4060⟩,⟨Z1198,Z2389,Z3458,Z1198⟩⟩,⟨⟨Z499,Z1572,Z2684,Z3763⟩,⟨Z764,(R u37 Z1908 37),(R Z2855 u103 103),Z3977⟩,⟨(R u82 Z1000 82),(R u37 Z2278 37),(R (R (R Z3184 u30 30) u58 58) u64 64),Z4140⟩,⟨Z1226,Z2450,Z3539,Z1226⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2484982 ok2484982)
