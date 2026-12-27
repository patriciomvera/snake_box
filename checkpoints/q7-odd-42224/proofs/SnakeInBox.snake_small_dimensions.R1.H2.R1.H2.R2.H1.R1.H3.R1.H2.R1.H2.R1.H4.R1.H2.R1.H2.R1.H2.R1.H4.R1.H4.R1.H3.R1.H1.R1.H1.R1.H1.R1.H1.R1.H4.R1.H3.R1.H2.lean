import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2375948 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3424599) (lf 286725) (lf 286725)) (lf 87650737709102135901454371) (lf 57729259987013) (lf 128108608659625)) (node (node (lf 7379454313395251101828) (lf 12080021511) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 57727649128487) (lf 6510223433) (lf 1657385142991847472)) (node (node (lf 83418980732527781374738436) (lf 11274936360) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 797232803100295312) (lf 136903762026649) (lf 210014909087838)) (node (node (lf 120407194820755) (lf 15033983072) (lf 120407194820755) (lf 120407194820755)) (lf 1417373) (lf 778271) (lf 3375401))) (node (node (node (lf 4630585349) (lf 3228003) (lf 4630585349) (lf 4630585349)) (lf 29139809902597) (lf 128107132035209) (lf 16040960235)) (node (node (lf 1433735) (lf 15033491552) (lf 1433735) (lf 1433735)) (lf 1044931881915957384) (lf 679955) (lf 1859795)) (node (node (lf 6641530511650192507012) (lf 123156845821996) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12282388627) (lf 14967070931) (lf 3326211)) (node (node (lf 10805813397) (lf 138551887888456) (lf 10805813397) (lf 10805813397)) (lf 12819325111) (lf 9445746397716005191840) (lf 3424565))) (node (node (node (lf 73735) (lf 3506545) (lf 73735) (lf 73735)) (lf 99517145063557) (lf 1925339) (lf 8389501005)) (node (node (lf 11879587985) (lf 13087473688) (lf 11879587985) (lf 11879587985)) (lf 11068532859376786243596) (lf 121510330785941) (lf 2056315)) (node (node (lf 87421443301523) (lf 16644472884) (lf 87421443301523) (lf 87421443301523)) (lf 34638307581975) (lf 68725987057693) (lf 3211535)) (node (node (lf 14966579355) (lf 16644735060) (lf 14966579355) (lf 14966579355)) (lf 1614019) (lf 55531981545509) (lf 3178821))) (node (node (node (lf 40133852274697) (lf 3539325) (lf 40133852274697) (lf 40133852274697)) (lf 10846928735012479320070) (lf 13758931085) (lf 909419)) (node (node (lf 1220629) (lf 13087506460) (lf 1220629) (lf 1220629)) (lf 16040452267) (lf 1777753) (lf 2072701)) (node (node (lf 88520954929301) (lf 109963645616186) (lf 88520954929301) (lf 88520954929301)) (lf 11585104751532957909018) (lf 139103053717709) (lf 3326235)) (node (lf 10805829785) (lf 125907840344261) (lf 1062977070777794724) (lf 3244363)))) (node (node (node (node (lf 1335429) (lf 3359067) (lf 1335429) (lf 1335429)) (lf 12013854883) (lf 99135164195684672269221896) (lf 136904835899593)) (node (node (lf 42334217805837) (lf 12482723847) (lf 42334217805837) (lf 42334217805837)) (lf 10920940892388331929636) (lf 101553310987325458780586000) (lf 1007667)) (node (node (lf 99516339626131) (lf 125355600674856) (lf 99516339626131) (lf 99516339626131)) (lf 3557187619) (lf 136903761928345) (lf 141304224751841)) (node (node (lf 981886983952621714) (lf 1884355) (lf 981886983952621714) (lf 981886983952621714)) (lf 16980025517) (lf 53332690051105) (lf 3506473))) (node (node (node (lf 4630683653) (lf 3391845) (lf 4630683653) (lf 4630683653)) (lf 55528894341157) (lf 8560262138234951729288) (lf 16846282987)) (node (node (lf 927837191354318982) (lf 1884295) (lf 927837191354318982) (lf 927837191354318982)) (lf 32438613270563) (lf 981901281160872082) (lf 16712130791)) (node (node (lf 7822230220957683957892) (lf 138550008840236) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1387137825643986964) (lf 1810525) (lf 3457285)) (node (node (lf 4228128799) (lf 15034081376) (lf 4228128799) (lf 4228128799)) (lf 860289795624386718) (lf 1859683) (lf 3359031))) (node (node (node (lf 1122439) (lf 3424627) (lf 1122439) (lf 1122439)) (lf 125906229502117) (lf 7315529805) (lf 59930162339885)) (node (node (lf 1543675923) (lf 116558433779736) (lf 1543675923) (lf 1543675923)) (lf 3288719399) (lf 990910679573217428) (lf 8389615675)) (node (node (lf 711652314142883974) (lf 13087719478) (lf 711652314142883974) (lf 711652314142883974)) (lf 1396149973036613654) (lf 68725718491165) (lf 3326223)) (node (node (lf 1318945) (lf 16644833376) (lf 1318945) (lf 1318945)) (lf 1613893) (lf 13134568226422340206628) (lf 3211591))) (node (node (node (lf 79791760605864921497911300) (lf 3441023) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 127005338443943) (lf 1695823) (lf 131407344681134)) (node (node (lf 29139004465171) (lf 123155772080156) (lf 29139004465171) (lf 29139004465171)) (lf 3288719401) (lf 6510288969) (lf 1711436586065690716)) (node (node (lf 7969714099905612644488) (lf 123157785346106) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1532085) (lf 9298167940976811344028) (lf 3490077)) (node (lf 123705863938201) (lf 125908377247941) (lf 9076870068535266394278) (lf 3440973)))) (node (node (node (node (lf 1335443) (lf 3318163) (lf 1335443) (lf 1335443)) (lf 29139809902627) (lf 99135754527527676485861384) (lf 1049465172316979368)) (node (node (lf 774704907479523460) (lf 13422362631) (lf 774704907479523460) (lf 774704907479523460)) (lf 10920940892388331913224) (lf 1008921229322191048) (lf 1666398938913718322)) (node (node (lf 99516339658901) (lf 98967589650476) (lf 99516339658901) (lf 99516339658901)) (lf 3691405331) (lf 1117015867454455960) (lf 141304157634784)) (node (node (lf 15944730714125) (lf 16913031292) (lf 15944730714125) (lf 15944730714125)) (lf 1564735) (lf 12986944728738600452128) (lf 3309867))) (node (node (node (lf 13221568645) (lf 3539301) (lf 13221568645) (lf 13221568645)) (lf 99517145063587) (lf 1695949) (lf 7315742821)) (node (node (lf 2214731785) (lf 16912539772) (lf 2214731785) (lf 2214731785)) (lf 10994736881380318601250) (lf 12544200349672429731908) (lf 141303956299993)) (node (node (lf 30238247673875) (lf 13087703092) (lf 30238247673875) (lf 30238247673875)) (lf 1387137825643986964) (lf 68725718605909) (lf 3547567)) (node (node (lf 4228112407) (lf 1884367) (lf 4228112407) (lf 4228112407)) (lf 2105521) (lf 13060772240729089523746) (lf 3506487))) (node (node (node (lf 1122313) (lf 3187075) (lf 1122313) (lf 1122313)) (lf 8412526040113757855906) (lf 7315628109) (lf 139104127590573)) (node (node (lf 82814444134824463330082835) (lf 16644243480) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 7449468971) (lf 6376071239) (lf 8255266875)) (node (node (lf 13745439023113) (lf 116560447045686) (lf 13745439023113) (lf 13745439023113)) (lf 855784546461073558) (lf 139103053766869) (lf 3375385)) (node (node (lf 18143888220177) (lf 138553766936676) (lf 18143888220177) (lf 18143888220177)) (lf 46734143692805) (lf 130307766132933) (lf 3375433))) (node (node (node (lf 110511187370117) (lf 10200743943) (lf 110511187370117) (lf 110511187370117)) (lf 6715398561535624495238) (lf 909391) (lf 7449944145)) (node (node (lf 46731190542357) (lf 138548935098396) (lf 46731190542357) (lf 46731190542357)) (lf 3288670225) (lf 53332287332377) (lf 17249050875)) (node (node (lf 972865490711117960) (lf 138550948364346) (lf 972865490711117960) (lf 972865490711117960)) (lf 12550840493) (lf 1826911) (lf 3211553)) (node (lf 123705863905425) (lf 8412634141899923931268) (lf 9076870067985174806694) (lf 3375445)))) (node (node (node (node (lf 1089541) (lf 3473761) (lf 1089541) (lf 1089541)) (lf 55528894275619) (lf 119311039013063) (lf 7315742763)) (node (node (lf 1302673) (lf 1695879) (lf 1302673) (lf 1302673)) (lf 792726454291169416) (lf 696403) (lf 2023603)) (node (node (lf 117110136316053) (lf 13087637548) (lf 117110136316053) (lf 117110136316053)) (lf 12148170915) (lf 6376087579) (lf 3227907)) (node (node (lf 10477894764999764770828) (lf 123158724870216) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 4228341807) (lf 141302345441489) (lf 3457325))) (node (node (node (lf 11074183301) (lf 3408241) (lf 11074183301) (lf 11074183301)) (lf 125906229436579) (lf 1794255) (lf 68726792478765)) (node (node (lf 5436088337) (lf 98966247473176) (lf 5436088337) (lf 5436088337)) (lf 1053944579064422562) (lf 12544200349672429617172) (lf 140754200477928)) (node (node (lf 3691192343) (lf 116560312827956) (lf 3691192343) (lf 3691192343)) (lf 12148056213) (lf 68725987057749) (lf 3227913)) (node (node (lf 10805829783) (lf 16913129596) (lf 10805829783) (lf 10805829783)) (lf 565315) (lf 15772475619) (lf 3440955))) (node (node (node (lf 22541666164741) (lf 3416479) (lf 22541666164741) (lf 22541666164741)) (lf 1368103) (lf 14832771277) (lf 1067481769849749676)) (node (node (lf 10403111059) (lf 98966515908636) (lf 10403111059) (lf 10403111059)) (lf 11879702695) (lf 1540282755513466902) (lf 16980598971)) (node (node (lf 10330573015638421454868) (lf 16644489270) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 1107989974220062870) (lf 123709890928797) (lf 3490073)) (node (lf 10625473221738958618640) (lf 55531042021381) (lf 1062977070778040516) (lf 3490121))) (node (node (node (lf 110512261177481) (lf 11274616839) (lf 110512261177481) (lf 110512261177481)) (lf 26940786663461) (lf 1958095) (lf 1657385143260479568)) (node (node (lf 29139004465157) (lf 102265856147496) (lf 29139004465157) (lf 29139004465157)) (lf 11879686313) (lf 136904298930389) (lf 17249050845)) (node (node (lf 50031738724379) (lf 1695939) (lf 50031738724379) (lf 50031738724379)) (lf 16980074653) (lf 6510338079) (lf 3211559)) (node (lf 2617548835) (lf 927851487757353094) (lf 57731139051561) (lf 3490133))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3473751) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11208532131) (lf 40136939708425) (lf 136904835915977)) (node (node (lf 24740957921293) (lf 12080701492) (lf 24740957921293) (lf 24740957921293)) (lf 57727112241161) (lf 53331750363153) (lf 1657384043480219696)) (node (node (lf 86321931657363) (lf 13892911144) (lf 86321931657363) (lf 86321931657363)) (lf 1466419) (lf 136904298930377) (lf 210014909087806)) (node (node (lf 120409073868947) (lf 15301640259) (lf 120409073868947) (lf 120409073868947)) (lf 2072749) (lf 123160269275294) (lf 3408169))) (node (node (node (lf 1409392645) (lf 3309923) (lf 1409392645) (lf 1409392645)) (lf 55528894308389) (lf 8560262142083443769540) (lf 15906726115)) (node (node (lf 1433759) (lf 15301640199) (lf 1433759) (lf 1433759)) (lf 1044931881915941000) (lf 14698586323) (lf 1859763)) (node (node (lf 7822122132367603810436) (lf 125355869110316) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12550824099) (lf 14698569883) (lf 3350935)) (node (node (lf 14832345237) (lf 14227767375) (lf 14832345237) (lf 14832345237)) (lf 12819292335) (lf 9445746397716005126304) (lf 3473717))) (node (node (node (lf 188423) (lf 3539313) (lf 188423) (lf 188423)) (lf 125906229469349) (lf 1053962173398220994) (lf 8389500973)) (node (node (lf 14027202705) (lf 109961363914776) (lf 14027202705) (lf 14027202705)) (lf 15906250925) (lf 121510599237829) (lf 1024123)) (node (node (lf 100615582834835) (lf 138550545711156) (lf 100615582834835) (lf 100615582834835)) (lf 1396149973036711974) (lf 68725718556749) (lf 3244303)) (node (node (lf 12819095703) (lf 138552693194836) (lf 12819095703) (lf 12819095703)) (lf 1630403) (lf 57731139018789) (lf 3195205))) (node (node (node (lf 40134926016521) (lf 3359103) (lf 40134926016521) (lf 40134926016521)) (lf 100616656707747) (lf 15906611405) (lf 7449960495)) (node (node (lf 15944596496403) (lf 109961632350236) (lf 15944596496403) (lf 15944596496403)) (lf 16040452263) (lf 6510288981) (lf 1711436586065690716)) (node (node (lf 119307280507029) (lf 12482895930) (lf 119307280507029) (lf 119307280507029)) (lf 11585104749883086422042) (lf 121510330736797) (lf 3391773)) (node (lf 15100813471) (lf 125908377215173) (lf 131407277777063) (lf 3260747)))) (node (node (node (node (lf 1597573) (lf 3440987) (lf 1597573) (lf 1597573)) (lf 8338730055520019054755) (lf 99135754491495030974873608) (lf 136904835899561)) (node (node (lf 9887797112474236461060) (lf 12483354682) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 89464347790445215167578120) (lf 123709085556937) (lf 811091)) (node (node (lf 117108525670547) (lf 15436415016) (lf 117108525670547) (lf 117108525670547)) (lf 3557187603) (lf 1117015867454554312) (lf 17249050873)) (node (node (lf 1286173) (lf 2031683) (lf 1286173) (lf 1286173)) (lf 16980025501) (lf 53332555735073) (lf 3522857))) (node (node (node (lf 78582687194285503361908741) (lf 3424613) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 55528357404677) (lf 8560262142083443769480) (lf 16040943787)) (node (node (lf 1187857) (lf 2031623) (lf 1187857) (lf 1187857)) (lf 58827831877675) (lf 1744981) (lf 16712130743)) (node (node (lf 7822230220957885309060) (lf 100067638165556) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 169328347856932) (lf 53332555817045) (lf 3482023)) (node (node (lf 6375612447) (lf 15301640271) (lf 6375612447) (lf 6375612447)) (lf 1564849) (lf 7181475939) (lf 3408183))) (node (node (node (lf 1237127) (lf 3539315) (lf 1237127) (lf 1237127)) (lf 125905692565637) (lf 6241755205) (lf 139104127639781)) (node (node (lf 1812111379) (lf 123155503644696) (lf 1812111379) (lf 1812111379)) (lf 4228259887) (lf 972894631594852500) (lf 1007723)) (node (node (lf 819742003734659206) (lf 109963377180726) (lf 819742003734659206) (lf 819742003734659206)) (lf 11437260579116744491030) (lf 105181121531399715726917660) (lf 3358995)) (node (node (lf 18144022470681) (lf 138553498501216) (lf 18144022470681) (lf 18144022470681)) (lf 46734412161093) (lf 13134550210374361710628) (lf 3227975))) (node (node (node (lf 84122371432581) (lf 3473791) (lf 84122371432581) (lf 84122371432581)) (lf 127005875314855) (lf 663631) (lf 7449976937)) (node (node (lf 46732801122323) (lf 125354795368476) (lf 46732801122323) (lf 46732801122323)) (lf 26941055115281) (lf 6510288921) (lf 1711436586065690716)) (node (node (lf 972865490711134356) (lf 125356808634426) (lf 972865490711134356) (lf 972865490711134356)) (lf 1532077) (lf 9298167940976811278492) (lf 3440927)) (node (lf 123705863938193) (lf 125907840311429) (lf 8781695141208057757862) (lf 3539277)))) (node (node (node (node (lf 1597587) (lf 3375457) (lf 1597587) (lf 1597587)) (lf 55528088969251) (lf 114912455614661) (lf 1117020815994978472)) (node (node (lf 385055) (lf 13422878792) (lf 385055) (lf 385055)) (lf 92919941079177) (lf 941365585509941392) (lf 2056439)) (node (node (lf 117108525703317) (lf 100067101294636) (lf 117108525703317) (lf 117108525703317)) (lf 3959840803) (lf 1794139) (lf 3162371)) (node (node (lf 51129505521685) (lf 13422420040) (lf 51129505521685) (lf 51129505521685)) (lf 34638576148527) (lf 12986944728738332016672) (lf 3326251))) (node (node (node (lf 10000375941) (lf 3359083) (lf 10000375941) (lf 10000375941)) (lf 125905424130211) (lf 1679555) (lf 8389501035)) (node (node (lf 3288473609) (lf 85772107743256) (lf 3288473609) (lf 3288473609)) (lf 129204227498147) (lf 12544200349672429731860) (lf 136905775456473)) (node (node (lf 1677910035) (lf 109963242962996) (lf 1677910035) (lf 1677910035)) (lf 169328347742228) (lf 51133398294557) (lf 3383707)) (node (node (lf 6375596055) (lf 2031695) (lf 6375596055) (lf 6375596055)) (lf 2105505) (lf 15504023779) (lf 3522871))) (node (node (node (lf 13745036271621) (lf 3219847) (lf 13745036271621) (lf 13745036271621)) (lf 8412490009117514285188) (lf 6241755149) (lf 130307497500845)) (node (node (lf 10134659219) (lf 138548666662936) (lf 10134659219) (lf 10134659219)) (lf 4228243495) (lf 6376022087) (lf 8255135803)) (node (node (lf 18143619751945) (lf 123157516910646) (lf 18143619751945) (lf 18143619751945)) (lf 1107989974220161190) (lf 121510733455517) (lf 3408153)) (node (node (lf 53328528777241) (lf 2031846) (lf 53328528777241) (lf 53328528777241)) (lf 55530236715013) (lf 130307766132901) (lf 3408201))) (node (node (node (lf 110512261111941) (lf 10201653272) (lf 110512261111941) (lf 110512261111941)) (lf 8486285992611741450374) (lf 1712335) (lf 7449747505)) (node (node (lf 29138736029701) (lf 94569274638376) (lf 29138736029701) (lf 29138736029701)) (lf 97318524526761) (lf 48933972287513) (lf 16980599021)) (node (node (lf 1269787) (lf 13422362691) (lf 1269787) (lf 1269787)) (lf 12550840477) (lf 6510338139) (lf 3277089)) (node (lf 15100813465) (lf 8412670172895966150788) (lf 1908841) (lf 3391829)))) (node (node (node (node (lf 872488965) (lf 3490145) (lf 872488965) (lf 872488965)) (lf 29140078370853) (lf 119310502125705) (lf 7449960547)) (node (node (lf 1433745) (lf 14227767303) (lf 1433745) (lf 1433745)) (lf 1044931881915957412) (lf 6107603027) (lf 2056419)) (node (node (lf 99516339626117) (lf 109962706092076) (lf 99516339626117) (lf 99516339626117)) (lf 12148170899) (lf 104576584825608357357961242) (lf 3252619)) (node (node (lf 85837127537679366701088780) (lf 125357748158536) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 4228341791) (lf 141302345375905) (lf 3522861))) (node (node (node (lf 13221666949) (lf 3441009) (lf 13221666949) (lf 13221666949)) (lf 99517413531813) (lf 1925327) (lf 8389501029)) (node (node (lf 9731940489) (lf 100065759117336) (lf 9731940489) (lf 9731940489)) (lf 1417261) (lf 121510599237843) (lf 140754200477912)) (node (node (lf 30238650327059) (lf 123157382692916) (lf 30238650327059) (lf 30238650327059)) (lf 99517749035156) (lf 53332555767837) (lf 3178765)) (node (node (lf 12819112095) (lf 123159530176596) (lf 12819112095) (lf 12819112095)) (lf 581699) (lf 15504007331) (lf 3522875))) (node (node (node (lf 40133852209157) (lf 3441021) (lf 40133852209157) (lf 40133852209157)) (lf 30239321546787) (lf 15906513101) (lf 1135037413930401964)) (node (node (lf 14161207443) (lf 100066027552796) (lf 14161207443) (lf 14161207443)) (lf 12819243183) (lf 1540279456575832086) (lf 16846250171)) (node (node (lf 10330573011789929414664) (lf 138550679928886) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 9076653868811560468630) (lf 139103322218701) (lf 3522841)) (node (lf 10625756950164884652048) (lf 97926090784102505085681668) (lf 1062977070778040484) (lf 3539273))) (node (node (node (lf 110512261243017) (lf 11275395112) (lf 110512261243017) (lf 110512261243017)) (lf 22542605918217) (lf 1712209) (lf 1657385143260479536)) (node (node (lf 46731190509573) (lf 11274838056) (lf 46731190509573) (lf 46731190509573)) (lf 97318390276241) (lf 123709622493337) (lf 1153060609606910172)) (node (node (lf 50029859659795) (lf 14227767363) (lf 50029859659795) (lf 50029859659795)) (lf 1482925) (lf 6510338079) (lf 3227943)) (node (lf 2885984291) (lf 1035941177349128326) (lf 7047028777) (lf 3539285))))) (node (node (node (node (node (lf 1106053) (lf 3490135) (lf 1106053) (lf 1106053)) (lf 12013838499) (lf 44535120437257) (lf 136904835915945)) (node (node (lf 24740957888517) (lf 12214255623) (lf 24740957888517) (lf 24740957888517)) (lf 57727112224777) (lf 5436416017) (lf 1007715)) (node (node (lf 99516071190675) (lf 116559507521576) (lf 99516071190675) (lf 99516071190675)) (lf 3691421747) (lf 123709622395033) (lf 210014908956734)) (node (node (lf 981871590655615122) (lf 15302418532) (lf 981871590655615122) (lf 981871590655615122)) (lf 2072733) (lf 122610177917086) (lf 3424553))) (node (node (node (lf 4630618117) (lf 3342691) (lf 4630618117) (lf 4630618117)) (lf 55528088969221) (lf 7969930299079227113608) (lf 16846266603)) (node (node (lf 1695903) (lf 15301927012) (lf 1695903) (lf 1695903)) (lf 1400875) (lf 14295916691) (lf 1728691)) (node (node (lf 7822230220957885309074) (lf 15436447788) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 12550824083) (lf 16846119067) (lf 3416479)) (node (node (lf 8117288054694580748428) (lf 14228774996) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 12819292319) (lf 9445746397715736690848) (lf 3506485))) (node (node (node (lf 319495) (lf 3359091) (lf 319495) (lf 319495)) (lf 125905424130181) (lf 1679437) (lf 7315497005)) (node (node (lf 7674638256168252833928) (lf 10201194520) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11611185293) (lf 119311307415701) (lf 8389615723)) (node (node (lf 100615985504407) (lf 102266795671606) (lf 100615985504407) (lf 100615985504407)) (lf 1396149973036711958) (lf 51132995575837) (lf 3260687)) (node (node (lf 14966579351) (lf 125359358771296) (lf 14966579351) (lf 14966579351)) (lf 1728707) (lf 59930162274341) (lf 3227973))) (node (node (node (lf 40134926082057) (lf 3383707) (lf 40134926082057) (lf 40134926082057)) (lf 127004935774371) (lf 14832738445) (lf 909359)) (node (node (lf 29138736029715) (lf 13892812828) (lf 29138736029715) (lf 29138736029715)) (lf 16040583343) (lf 5973385289) (lf 208915598884972)) (node (node (lf 119307817394327) (lf 13893058618) (lf 119307817394327) (lf 119307817394327)) (lf 94905178124557991190806554) (lf 139103053717661) (lf 3440925)) (node (lf 88521223381137) (lf 117111478853765) (lf 131407143297191) (lf 3293515)))) (node (node (node (node (lf 1204359) (lf 3539291) (lf 1204359) (lf 1204359)) (lf 1351717) (lf 99135754527523827993837576) (lf 128108474212521)) (node (node (lf 95118293082253) (lf 1105987) (lf 95118293082253) (lf 95118293082253)) (lf 10920940888539839889416) (lf 123709085556881) (lf 811059)) (node (node (lf 117110136283283) (lf 16644374568) (lf 117110136283283) (lf 117110136283283)) (lf 3959873587) (lf 1008925627771322520) (lf 17249050849)) (node (node (lf 18143888236565) (lf 2031811) (lf 18143888236565) (lf 18143888236565)) (lf 16979959965) (lf 12986944728738600517712) (lf 3195179))) (node (node (node (lf 10000343173) (lf 3457381) (lf 10000343173) (lf 10000343173)) (lf 55528894275589) (lf 8560262142083443753096) (lf 9224444023324234498218)) (node (node (lf 1140957193) (lf 2031751) (lf 1140957193) (lf 1140957193)) (lf 58827831861283) (lf 46734814781461) (lf 16577781943)) (node (node (lf 1237015) (lf 102266661453876) (lf 1237015) (lf 1237015)) (lf 169328347856916) (lf 68725987057755) (lf 3490053)) (node (node (lf 2080595991) (lf 15302516836) (lf 2080595991) (lf 2080595991)) (lf 2105535) (lf 6778806307) (lf 3424567))) (node (node (node (lf 1368199) (lf 3252619) (lf 1368199) (lf 1368199)) (lf 125906229436549) (lf 7315497029) (lf 130307900350637)) (node (node (lf 5570207763) (lf 125354526933016) (lf 5570207763) (lf 5570207763)) (lf 7449485359) (lf 990909030104334484) (lf 1007707)) (node (node (lf 1253401) (lf 12214460470) (lf 1253401) (lf 1253401)) (lf 105015642841239) (lf 123709890978005) (lf 3490067)) (node (node (lf 53328528793629) (lf 15436906596) (lf 53328528793629) (lf 53328528793629)) (lf 55530505183301) (lf 13134568224772871192612) (lf 3293511))) (node (node (node (lf 92918464454789) (lf 3506559) (lf 92918464454789) (lf 92918464454789)) (lf 127005875298467) (lf 647239) (lf 7449976913)) (node (node (lf 15944596496389) (lf 15436316700) (lf 15944596496389) (lf 15944596496389)) (lf 3288703017) (lf 5973286937) (lf 208915598770268)) (node (node (lf 972861642219094152) (lf 15436562490) (lf 972861642219094152) (lf 972861642219094152)) (lf 1532061) (lf 9298154428528259072156) (lf 3522847)) (node (lf 15100813469) (lf 125908377182341) (lf 9076843046387410583718) (lf 3244369)))) (node (node (node (node (lf 1597603) (lf 3408225) (lf 1597603) (lf 1597603)) (lf 29140078338083) (lf 119310502125765) (lf 1925227)) (node (node (lf 9961593105864873607174) (lf 1695751) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 128104447385737) (lf 1008921229322190992) (lf 2023651)) (node (node (lf 99516071190661) (lf 102266124582956) (lf 99516071190661) (lf 99516071190661)) (lf 12282405043) (lf 6376104027) (lf 3187075)) (node (node (lf 51129505521677) (lf 13893173320) (lf 51129505521677) (lf 51129505521677)) (lf 34638576148511) (lf 12986944727638820388896) (lf 3391789))) (node (node (node (lf 11074117765) (lf 3285391) (lf 11074117765) (lf 11074117765)) (lf 99517413499043) (lf 1794253) (lf 68726792478821)) (node (node (lf 5435957257) (lf 92369177608216) (lf 5435957257) (lf 5435957257)) (lf 837765199746654370) (lf 12544182333624451366932) (lf 141303956185305)) (node (node (lf 30238650343447) (lf 12080242740) (lf 30238650343447) (lf 30238650343447)) (lf 12148170917) (lf 68725718605853) (lf 3178761)) (node (node (lf 6375858207) (lf 2031823) (lf 6375858207) (lf 6375858207)) (lf 17248428193) (lf 15772459235) (lf 3359035))) (node (node (node (lf 22541129293829) (lf 3375485) (lf 22541129293829) (lf 22541129293829)) (lf 8412526040113556504708) (lf 100344827939109294114897932) (lf 1135037413930598604)) (node (node (lf 12013707411) (lf 92369446043676) (lf 12013707411) (lf 12013707411)) (lf 7449468967) (lf 6375923735) (lf 16980599019)) (node (node (lf 10330320810210796666888) (lf 125356540198966) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1107989974220161174) (lf 139103053766813) (lf 3424537)) (node (node (lf 53328528777233) (lf 16913318012) (lf 53328528777233) (lf 53328528777233)) (lf 55531042086981) (lf 128108474179749) (lf 3424585))) (node (node (node (lf 92919001391241) (lf 10469212167) (lf 92919001391241) (lf 92919001391241)) (lf 8486322024707295297670) (lf 1695943) (lf 7315726417)) (node (node (lf 46730922074117) (lf 98967321215016) (lf 46730922074117) (lf 46730922074117)) (lf 11879702701) (lf 53332287234073) (lf 16980599005)) (node (node (lf 32437673631771) (lf 13423370312) (lf 32437673631771) (lf 32437673631771)) (lf 16980074677) (lf 6510338139) (lf 3359011)) (node (lf 15100813457) (lf 1630279) (lf 7047258185) (lf 3424597)))) (node (node (node (node (lf 1409359877) (lf 3514795) (lf 1409359877) (lf 1409359877)) (lf 24741763391493) (lf 128107132035269) (lf 7449960491)) (node (node (lf 1695889) (lf 14228185172) (lf 1695889) (lf 1695889)) (lf 8560081976655523119240) (lf 5704933395) (lf 2056403)) (node (node (lf 117108525670533) (lf 13892943916) (lf 117108525670533) (lf 117108525670533)) (lf 12550856883) (lf 14967087323) (lf 3285391)) (node (node (lf 10478164982626875818004) (lf 15436677192) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 4228309039) (lf 9445746397716005191888) (lf 3375413))) (node (node (node (lf 13221798021) (lf 3457393) (lf 13221798021) (lf 13221798021)) (lf 95119098552453) (lf 1794243) (lf 7315693645)) (node (node (lf 11879456905) (lf 102264782405656) (lf 11879456905) (lf 11879456905)) (lf 26941055131685) (lf 119311307530437) (lf 136905708339416)) (node (node (lf 3691175955) (lf 125356405981236) (lf 3691175955) (lf 3691175955)) (lf 1499191) (lf 68725987057741) (lf 3244301)) (node (node (lf 14966595743) (lf 125358553464916) (lf 14966595743) (lf 14966595743)) (lf 680003) (lf 15772442787) (lf 3350935))) (node (node (node (lf 40134925950981) (lf 3473789) (lf 40134925950981) (lf 40134925950981)) (lf 30239724216359) (lf 14832738501) (lf 1135037413527748780)) (node (node (lf 14161240211) (lf 102265050841116) (lf 14161240211) (lf 14161240211)) (lf 16040468655) (lf 1540282755513368598) (lf 16846119099)) (node (node (lf 10330573015638421454856) (lf 12482797626) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 34638576050203) (lf 123709890863261) (lf 3244315)) (node (lf 88521357631641) (lf 97926681079912863791333380) (lf 1044961022799544484) (lf 3162443))) (node (node (node (lf 6198790635083801870468) (lf 11543085063) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 57727112241189) (lf 5436448841) (lf 13577299093589848621104)) (node (node (lf 46732801187861) (lf 13087604776) (lf 46732801187861) (lf 46732801187861)) (lf 11879686289) (lf 136903762026697) (lf 8255299647)) (node (node (lf 10404368998033204142098) (lf 14228676692) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1482909) (lf 778331) (lf 3309863)) (node (lf 2886000675) (lf 1646665) (lf 136904835916005) (lf 3359063))))) (node (node (node (node (node (lf 1204357) (lf 3539287) (lf 1204357) (lf 1204357)) (lf 11476983971) (lf 99135754527527676485877828) (lf 128108608430249)) (node (node (lf 42333143932933) (lf 12214919222) (lf 42333143932933) (lf 42333143932933)) (lf 10920688686960707141640) (lf 6510223377) (lf 1007699)) (node (node (lf 117108257235091) (lf 123156577386536) (lf 117108257235091) (lf 117108257235091)) (lf 3959857203) (lf 136904298930329) (lf 210014103650366)) (node (node (lf 981886983952629915) (lf 1884227) (lf 981886983952629915) (lf 981886983952629915)) (lf 12148121757) (lf 1843297) (lf 3457321))) (node (node (node (lf 2483200005) (lf 3375461) (lf 2483200005) (lf 2483200005)) (lf 29140078338053) (lf 8560226109437932765320) (lf 15906726059)) (node (node (lf 1695919) (lf 1884167) (lf 1695919) (lf 1695919)) (lf 32438747504683) (lf 14698569875) (lf 1126035161941164210)) (node (node (lf 7822230218758660702340) (lf 16644407340) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 1482805) (lf 9224371956933029675162) (lf 3449251)) (node (node (lf 2214846487) (lf 15033172047) (lf 2214846487) (lf 2214846487)) (lf 105015911309487) (lf 9445746396616225063072) (lf 3522869))) (node (node (node (lf 581639) (lf 3391859) (lf 581639) (lf 581639)) (lf 99517413499013) (lf 5436448837) (lf 68726792429613)) (node (node (lf 1204243) (lf 13892780056) (lf 1204243) (lf 1204243)) (lf 8707655931444491223180) (lf 990910679573217476) (lf 8389615707)) (node (node (lf 100615985488019) (lf 12214362166) (lf 100615985488019) (lf 100615985488019)) (lf 1396146124410372118) (lf 68725718556701) (lf 3293455)) (node (node (lf 8191210140627843104918) (lf 15436873824) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1859779) (lf 13134568226422340206660) (lf 3342661))) (node (node (node (lf 79791760533807327459983364) (lf 3408255) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 100617059377319) (lf 8707854109071898083468) (lf 131407411994799)) (node (node (lf 46730922074131) (lf 116558702215196) (lf 46730922074131) (lf 46730922074131)) (lf 1450033) (lf 5973385241) (lf 208915598884956)) (node (node (lf 720660063086346376) (lf 116560715481146) (lf 720660063086346376) (lf 720660063086346376)) (lf 9224227823600260169882) (lf 8265136760400524181660) (lf 3473693)) (node (lf 10805813401) (lf 125907571875973) (lf 9076870068535266394310) (lf 3342667)))) (node (node (node (node (lf 1335431) (lf 3277149) (lf 1335431) (lf 1335431)) (lf 24741763391523) (lf 99135754527527676485877768) (lf 136904835670185)) (node (node (lf 112711552966797) (lf 1597575) (lf 112711552966797) (lf 112711552966797)) (lf 10920940892388331929608) (lf 123709085524113) (lf 679987)) (node (node (lf 86321931657349) (lf 138549740404776) (lf 86321931657349) (lf 86321931657349)) (lf 3691405347) (lf 1117015867454554264) (lf 17249018081)) (node (node (lf 51129505521691) (lf 16912449603) (lf 51129505521691) (lf 51129505521691)) (lf 1135009372759752860) (lf 12986944728738600517664) (lf 3244331))) (node (node (node (lf 11074084997) (lf 3506533) (lf 11074084997) (lf 11074084997)) (lf 95119098552483) (lf 12175328519692063703106) (lf 1941613)) (node (node (lf 5435957261) (lf 16912449543) (lf 5435957261) (lf 5435957261)) (lf 10994736874783114616866) (lf 51132995510293) (lf 141303956300009)) (node (node (lf 17044108140563) (lf 12080144436) (lf 17044108140563) (lf 17044108140563)) (lf 1387137825643986964) (lf 53332555816989) (lf 3514795)) (node (node (lf 6375596059) (lf 1884239) (lf 6375596059) (lf 6375596059)) (lf 17248542897) (lf 7181459491) (lf 3473719))) (node (node (node (lf 1630343) (lf 3449251) (lf 1630343) (lf 1630343)) (lf 6641602578041397330052) (lf 5167947789) (lf 139104127590605)) (node (node (lf 1812127763) (lf 15436283928) (lf 1812127763) (lf 1812127763)) (lf 3154468903) (lf 990910679573102740) (lf 1007675)) (node (node (lf 18143619768341) (lf 13893025846) (lf 18143619768341) (lf 18143619768341)) (lf 100617327796375) (lf 139103322218715) (lf 3178773)) (node (node (lf 53328528793625) (lf 16644866148) (lf 53328528793625) (lf 53328528793625)) (lf 55531042054213) (lf 13134568226422339960868) (lf 3342663))) (node (node (node (lf 92919001325701) (lf 3539327) (lf 92919001325701) (lf 92919001325701)) (lf 127005875364007) (lf 778319) (lf 7449976881)) (node (node (lf 29139004497941) (lf 16644276252) (lf 29139004497941) (lf 29139004497941)) (lf 3288702993) (lf 53332287332425) (lf 141304224768237)) (node (node (lf 972865490711134344) (lf 16644522042) (lf 972865490711134344) (lf 972865490711134344)) (lf 2072763) (lf 9298167940976408625308) (lf 3178785)) (node (lf 10805780625) (lf 7822338331541218279556) (lf 9076870068535266164902) (lf 3293521)))) (node (node (node (node (lf 873787397950718084) (lf 3440993) (lf 873787397950718084) (lf 873787397950718084)) (lf 55528357404707) (lf 110514274869385) (lf 7449976939)) (node (node (lf 1187975) (lf 1105999) (lf 1187975) (lf 1187975)) (lf 128104984289417) (lf 1728595) (lf 2023635)) (node (node (lf 117108257235077) (lf 11543273516) (lf 117108257235077) (lf 117108257235077)) (lf 12550840499) (lf 6241869851) (lf 3195139)) (node (node (lf 51129237020685) (lf 116561655005256) (lf 51129237020685) (lf 51129237020685)) (lf 4228341815) (lf 123709890961617) (lf 3440941))) (node (node (node (lf 13221601413) (lf 3375473) (lf 13221601413) (lf 13221601413)) (lf 125905692565667) (lf 1925325) (lf 59930565189677)) (node (node (lf 3288604689) (lf 94568200896536) (lf 3288604689) (lf 3288604689)) (lf 1053937981860438178) (lf 12544200348022960848916) (lf 1153058410315186392)) (node (node (lf 2080579607) (lf 13893009460) (lf 2080579607) (lf 2080579607)) (lf 99517816152213) (lf 53332555767885) (lf 3211529)) (node (node (lf 86441664369572614550798358) (lf 16912449615) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 140750240481440) (lf 15369789603) (lf 3391803))) (node (node (node (lf 40133315338245) (lf 3391869) (lf 40133315338245) (lf 40133315338245)) (lf 8412526040113757855876) (lf 14027432133) (lf 1135037413930598572)) (node (node (lf 14161191059) (lf 94568469331996) (lf 14161191059) (lf 14161191059)) (lf 7449600047) (lf 1540282755513466950) (lf 16980599003)) (node (node (lf 84628054144109948558278664) (lf 15436529718) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 1107986125593821334) (lf 139103322218709) (lf 3473689)) (node (node (lf 53328528744465) (lf 16913465468) (lf 53328528744465) (lf 53328528744465)) (lf 55530505150469) (lf 130307497435301) (lf 3457353))) (node (node (node (lf 110511187435657) (lf 10470088732) (lf 110511187435657) (lf 110511187435657)) (lf 1384489) (lf 1827023) (lf 7315529777)) (node (node (lf 46732801155093) (lf 100066832859176) (lf 46732801155093) (lf 46732801155093)) (lf 11879702697) (lf 123709622493385) (lf 17249050861)) (node (node (lf 32437539397651) (lf 1695811) (lf 32437539397651) (lf 32437539397651)) (lf 12550774941) (lf 794719) (lf 3162407)) (node (lf 1335331) (lf 12027628456416746422278) (lf 7047258153) (lf 3473749)))) (node (node (node (node (lf 2483101701) (lf 3539297) (lf 2483101701) (lf 2483101701)) (lf 55528357437477) (lf 128106595131529) (lf 109412288176133265261609002)) (node (node (lf 1302663) (lf 15033171975) (lf 1302663) (lf 1302663)) (lf 1044928033423917192) (lf 745555) (lf 2056371)) (node (node (lf 117110136283269) (lf 116559775957036) (lf 117110136283269) (lf 117110136283269)) (lf 12282388643) (lf 16846135515) (lf 3293443)) (node (node (lf 10478164982626875768844) (lf 16644636744) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 4228309023) (lf 8302034753247350751392) (lf 3391797))) (node (node (node (lf 1105927) (lf 3482023) (lf 1105927) (lf 1105927)) (lf 125905692598437) (lf 1925315) (lf 7315693613)) (node (node (lf 14026940553) (lf 10201096216) (lf 14026940553) (lf 14026940553)) (lf 11068532859376786292772) (lf 121510330785989) (lf 140754200363224)) (node (node (lf 3691241495) (lf 15436513332) (lf 3691241495) (lf 3691241495)) (lf 34638307680295) (lf 53332555702301) (lf 3162383)) (node (node (lf 10671579287) (lf 15436775508) (lf 10671579287) (lf 10671579287)) (lf 811075) (lf 1876069) (lf 3547567))) (node (node (node (lf 22541666230281) (lf 3506557) (lf 22541666230281) (lf 22541666230281)) (lf 10846892702916925472774) (lf 15906480325) (lf 1957999)) (node (node (lf 7748434236364146507923) (lf 10469531676) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12819226795) (lf 1540282755110715414) (lf 1135045110511911098)) (node (node (lf 10330573015638421438472) (lf 13087752250) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 11585104751532957909034) (lf 139103322218653) (lf 3277083)) (node (lf 123705863954589) (lf 117111747322053) (lf 1062975421309026468) (lf 3195211))) (node (node (node (lf 7379382255801213173892) (lf 11543830572) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 26940786663433) (lf 6510223437) (lf 1657385143260282928)) (node (node (lf 46732801122309) (lf 109962437656616) (lf 46732801122309) (lf 46732801122309)) (lf 11879653521) (lf 119311307448473) (lf 7449862207)) (node (node (lf 10404369013426501148690) (lf 15033172035) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 2072757) (lf 6376087583) (lf 3326247)) (node (lf 6644097059) (lf 44535120453701) (lf 128108608659657) (lf 3408215))))))
set_option maxRecDepth 524288 in
private def p2375948 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x29040c584ab15fa29d457d82a306760ec409186b900221aa4355827494eb22e44618af914e92bf617b82a315f7090c4668af9955e2bde1bf88d2957b0f8c2ee4ab787f62a86215842907be125253dca7b00ae2af44cf8057156e2a82566c1f30a0e05ba550c057112625d417c812d00a20064151822f002e2b344cb850115412b3602b80510156224c1bd8933132a04b4058801f003a008400d8af7015207840b7850715992bde02b805105f20a84134899c95af2b5c4164af5802e2bc61e083c308512b8640a8594957b014453d80b10156007c00e8021003600645708aad12f304b417c82a3054208bc0268af115162ba456d89791547263455189c092f32a04548897912a22af41828769065e1cbc3d2497995022a944bc8016957b26ec55e89c295e32a045788af395c62722578ca810a122a445718adf0a8e272a570c051025a29ec17c80ab155a0a8c150823b009a25042848ae904d224fa559c82d107e1fda53dc05714f62acc5704a9f84ce2a7c1d18aef8d320d62576c16f02da078408380a9002e099c18f8a9e959f0c9c1bf8acf13412b8602b891b025a02cc058801f003a008400d805100322894570899e95d7098c18f835095c3246c4998ae102de2a440f989a113322af42a0864315cf1bb43b4881d10bd2b862808507132e2b365718998944b224c4ba8327148228920ddc2db037602a253dcaad14f52a7e1d1835094f7014409680190036008400e801f015602c40b98a7b153e2a042df8acd12f22b9c17b8ae092f30f041e1843312f212542134ae7801e013412a829e95c32a045708ae715c62a2c574c16f03c22b940544ae7926e2ae44a04a9f80a204b400c801b0042007400f80ab016205cc53d8a9e95b70bdc13382a095af0cc4568c72b0f452a7e5688a9f15ae2a0453f8ae115c62a2c56d8ab915cb11cc23a842a95c714ec56f4ae1939226a455c4adf833e1d9439387a10fea0cc434784b695bb14245484adb951605bc0f089b5138202a455282f7002e08cc1514a7b955a29ea56cc85d0f3320fc3cc4a7b94f62b5e1e083c3131a14242144acf94ee267c557860b133528964998a7706fe2684557899b152a289419d4ab99502142455c8ace95ab0bdc0544ad38d06173c41c882990b220a253fc9371282142453f8ab895a322944d689cf0a122b3e0b781e101520bdc566c2a30542080c12a4a7b953e29ea557c6470a8e1d9e3b382c0953f013455788ac94f7290453d8acd13c604140b680df09c214242828497096a2a7c4e44acd94820a7c19d8105002e099456589d294f729ec4e08acb8a12183c35f83b302dd2b26301890a958f128c2644ac590f6240c47e890d0a121af453d86a907f62b0e215842908ae0fca560c727102d2afe485860312192af62a0819e95131a842db8a8909952aee24c84b49573142430486bd0d520fec215842908ae12523b3c19f0f3220fc3b34ab78c0a267255ac5470dd52ace4ce8605133d1e5642c879495632aac3d04a87821a2a1a557c2a10a121afc1da816e955b181c30789d29557213c3cb4a4d949a1fca554c60f11a12a7e29d8a9e954f182435e4aa589fe2a82551c4ff002e2a86083816c8f1b214c3c64a9f8fea1c9c3b2819e953b250453d89c094eb29d44664a9b89c6165254cc5090d7d25f64be801694ef24cc53b8996952f142428289c8952b24cc121899a95271c2435f4a918e161afa547c6a1098d2a3644e89a501512a2e28484ff13812a260838016950f129406f482b909e20aa4afc95f1116005a542c37f13412a0e1bf88b89503141453f4a758c1a29d253fc1f302dd29f638685a694f7046427f816c94ef29dc280899e94f3250c385894094ef04640b64a75919a22d445c8243053d29ce35586ba94e31aa42fe86b694df182c35f4a6d8e0229ae522881294d315dc26c4a67940a1e02532c3970e09298e0ac87a98f5221943a84a61812a10bc3a088530fbd297e1a983570386052252ec6990675296e35084bd0bb929662ac84c894af13e42ab84c894ab1aa42fe86b89037207440d4a538d6a17542654a518a021af2527c58f10af215c526c8591029292e50488389493291441b47b38e621eca523c60b0bb52916432886294870c541aa4a4186360c6400b4a3f8aee28f639987fd09b128ee2bb858e947321a43d6c84f0f5928de4348a35909e2002519c4a30d4d1e9e39887a69463056c517c79f145b21643a948458d221b9c4228a2b90ca2152514ca0f0f49289e08384a50991289644989750232045408280170b6e17742ed845f07dd288e42286908e6b0254034873f10a21cd2510c5290dc51d263e78723812a1c8c3a44a1f8a82163a50ec21b0655286e114832a94330f2425a4a1784460caa50ac3070dd6284e1968a1193d2216a507c72f0ff12836183832c941712642594a0990b2215a503c5010d75281643287a89407001c00882529403067c0ce808502ee05d44ffc003012a1c5c429874093fb000c38dc71b0e3127ee2e489f98f4627de41f882c93eb0c1419649f390b21fca4f8c54f0ab6110a4f7c003085e1c6442687e093db155c37d49eb888215b24f4c7270f41279e36486e493cb1ea41a241eb90b21e7a0efc1eb03be02a24f1c2310482005a4f0c96112d6259c1e784b0887f10fc00b49df8d1a0d0a4eec13909d6136a4edc47f0a7e16524ecc3e3098d) (ReplayFast.packedGroup 6 0x1f863f0842e945b057c3c3883f0ead1fce51687f2967b20a43c14b3b8a121af259cc58902b12cde1e785f50b9d2c6e06c8b1a966b03f429d8b2e9667172c34584b4965f13bc5974b31879e2aea597c3cf09712c960e98b24965b1a4c595c5031653182435b4b2789e62c96032815e9647141c35d4b218c02176a58fc0f7096914162828b18963b098c1a947e3843a0a4238ec42f0e3a1f8a58dc1bf03111d6640e875893e31a6c2da89f10df52c5e1f385dc8e4f1e843d187270e56216c4168b158dd61a142e44b0f860e2872557c5b30c022aba585cacb048a0a7c2ed85dd08be00c41f74af38bf612042074aed8d920e5c58a86e495d317cc2e782290446249430288f28753026c17e83a9076d2b9e2e486850dc92b662a88ad88ffb03dc199425790ca1ff2128c2510012095a571c1ef05fe0eda570c60b0e9f091414f41018006040438988510e9d2b6625184cc959f16cc1f185ff0bb92b2e12283ed0bb92b260a280a8945728ac3da4ab994222a0255bc4a3098d2abe11985da9557281442a4aa38c521a9a3eec11709951c5638a87dd085d2a76183832a952b121c3414a9387f6181c1fc4a818d861b9253fc3070662289650886e493f3213c42d49e389321362431c0f709e60cb434784b48feb1b3c1af47df8d121c123cfc9f9065508ee42d819b909e1fd2091c2f9033501561cb834480a71a24373401d80aa048c00c80510036008400e801f015602c4096805711fe014c45a890d0a1205bc0f388d515922a4a091c12d016a02cc058805700a602ac00f801d0042006c028812304762342397c3e30bb108ee46388731182230c3078ab711921cbc45c837d06f622cc11d88b68e5f230443988c70c1e2adc4648b0f06621e9439787f915b22a4435f88d30e1e232c29c879e8ed316dc2ed47658fbe10ba1dac72f0ed107a627e86bc833708bc14c41998aee1c12091c123025a02d405980b100ae02ac00f801d0042006c0288019033207a40968acb03360dec48d8acf1449066e5658327076a22b454e837b155a0dfc49389d70a8e2abc0cd89cf0eca090c39382a30fea0bdc4318ae8876b1424307897902de0ed44f1486389c2141425c853b1391066605a80b100ae02ac00e802100a206640c58b0a870f1b3c2bb873310c61c120ccc123025a02c402b80ab003e0074010801b00a200641c3819892f3183c54c419992ea2654449893311c6267c566899903321d9439387a115c6265c2808aed1296166e1828330870f048c05a80b100ae02ac00f801d0042006c0288019161604b41c38979095613fc0b7859b136a22b455181e101520bdc589860713a5166e27f816f0c1e2a642cd804d076a0a822cdc4ff0c1e2b94578859a92f304b44bc89c115022bca4bcc12d0a12183c0b68af115ca04a4006897915710e1e4988937110625043078a7f15022a6455b893d127629e449c853b033618ec573412380aa0e1c091890c83430f8c267412380aa014c1c388b500ae23fc284812311aa04b4028816d034205ba1c3c12300a62c5c1c3837d116529de35084c89483183c28187258e1e1afa1c3cb17024604b405a80b30162015c00f801d0042006c0288019159607a6088816702da07a427083870a122a2c4e48ad907161fcc4eb87250a722b821c3c11102da13841938975112629dc520833b07160e1c54a84991342246c32384b505822aac3fa4acb91c62b2c4774b198916169a58bc123025a02d4058805700a602ac00f801d0042014458588c3118221cc46388b911a2183c5878ab711922c5c55f8ad8962f014c02880ab00ae230c4608873118e23443078ab7119204b458780b50162007c00e86bf15221c3c46988cb0a721e7c1984b158e0a2c465228854961704b4585899f11de079c540816f139213845458ad90fe61c9440a85770b252c2e0968b0b11c62b340f3899902de13842808997093212d43f98725102a2c42589c2a104060a8a588cb11070a2682588c5390b292c2e09685090c1e2b940b786bf03ce07841da8877161602a2587c303060a0c1c45d88bd0d562a6e1d083548f3f1e7c392881515352c363078ade84cf099c0544b0b854209a44764b078a022c1a584ca2909692c1e089816c95bf1aac35e4ac3847e0a8a55fca290661048e56180550246015c55f88fe958b16cc2ec4ac380aa014c09188b500ae23fc09680b10156007c00e80210036014400c8a928ec721643b14a93921a21ec48188fd152624142cdc50902de2b0c35f842908560f8c2cd8aa095272434284887b120623f40b78a9311ea2b1435f86bd155210ac2cd8b0095272b7c5718547120e2a4c4874b0588be117437d4b0384d60a7a580cae5085210ac1f0849495ff1b0c32386e495fb12942654afb8a8e2be636486e695b3138455d4ac38d7a2aa635483fa95432a845614a7b8d2a176a4f1c2a1009a0a8c0b6810515e2278a091c05700a629ec4618aa900a629ec00c80510036008400e801f0156015c02a80b1016604b40b9812311862344463887311822b644648ab789fa1afc35e870f0d522ada56ccadf15c6151c46588d30a062a42091c12311a129d61608ad90dc91d9e41f885c84770dfc46985470c861d9a091c873118222e452088c30c1e29d44648123116e0be411d82a294eb183c27e86bf0d7a0ec434b82a313c60ce406f41239186183c43988c11172)) (q (ReplayFast.packedGroup 6 0x17cc466863f0d05238610f8290918304b402a41bf861a09741a140d9837e03640a5489d8d3a132241ac259106a0d1a447c30510a60cb443fc1eb0f5521de2da86a690cb0c2418589fc818b118c22f84cc80db01b406248598d4a1332429c3050689214618283428bd717ac34a85ee909f0e44426c577173d212e352832307821332424cb011541211e3648a7e802f228400b482591622092411c873104520864568820903b221c40e48119106204241fc89d12f92036454880c901721dc4054809914a2022402c87b10091fbe43f87ee8f7b224c3de45278dae149a41ec4751525110e44c84428787013c1e1483388ea2aa21fdc47507f50fe623a83f887ef11b41dd83f68887223c2214015802a110a005c00b0885004e0098442802f260400b48259322005a411c8c1002d20864c68016903b252400b48119262005a406c989002d202e47080169013261400b480591fa005a3f7c919002d1ef64ba8016887b10f400b43c38786005a1e2c3c5002d10ce219801687830f0400b43c7878e005a390c7bd0e411e4e3de87928eff1ef43bf47618f7a1d82217c811085d025640880948007204400147cd90221fba3e5c8110f991db6426876c8ef721343bd47c3909a1f2a3b2c8530ec91c5e42987168f7f214c3e1472d90a21cb23bbc8510eed06de3df81b68f171efc3c5479b8f7e1e6a3f2c84f0fc91f5642787d48eeb21643ba47b790b21eda39fc81d0e7d1c7e40e871e8fd7207440247d9903a1f62015c83f00551fa641f883c8faf20fc3eb461f90ca187a3a6c8650e990806432820081a32194068469190961a423f2c8490d211dd642386908c3f20cc30f45b1904616c23b6c8210b611dae41285b08a37202c28d474d9012146a3a5c80d0a3511563f484548e8f1fac22a442f8fca10ba100c775040106de3b681b68e871dac0db40d18e96034239fc74d01a102563a380948e5b1cfc04a47298e860252015c72900551c7e396802a80071c7c00147218e42000a5e8c6210cd12bc62748bd095432bc45504b6580862d92585c00b16152d162778b4495130f1c544473580821cd25f8c4e717e127c61e389f08a4f128c2934a9387862a4a02ac30d00a90986022826084bf011412f45b1877e16c21eec3b907b90f6e1dc83da80d3010403440678082019a1fbc04707ed1226235848894871aac5214aa987862aa21f7c3c107dd0206024808080fb012403e407f809201fa249c473092512562398494892311cc2484149809605220a5c04b029509ce026827284e301341384275809a09d2254c3c509510fc61e083f08cd311e4334458588ee16122c1c4770b050fee1e183fa87f30f0c1fc4bf396d21b9a5f8c499027213623a2c74501292e9e2a38ba697df0c2c184822113f92fb612c8139068d109e21389948e2f1c5c0014beb80da0a625f4c7b710b2219a5f3c6790d0619841788a608f77216c37247b58f7e1eea0ddc8650f69030606081ba97cb16dc1054be38d1a17225f0c2fb0151288e4328a2297bf000c2d887210f7a20920a0c141094e037a5eec2b304151d7607f871b82fa000c38d875c95a32b441964bdb94220cca5eccb5d0dcd27e64b289f897af01ec0b84bd5916a088c466420984121a9a5e9c5810afa2982256c4ad09611dbe3b7809497a316341ff84d6979f02540ec876f8e7e21443b74ba781fa2e9a5e6c47708e616925e5c6c30dcd2f2621884390ad920d6096816a8e8b20d43a24bc78cbe17ba5e2c22312452f0e2bb8968875302640fa836b07512f061c88b9e87e70f041f94bbf865e1e1c14444ad8d1612b42e54bbd88f211d42f7426786aa0d4c0a282669777050c0b347a18d861e825dcc391176f197c3814bb5874a0e8c0544bb38452086c4844bb1809a013c2f74baf860a287256ac2ff15a92eb603a80c493d710dc4f54bab8932136a5d4c4810d0515be2d985e68ad315bc21a85688e9f01cc3a74ba78f420cb24fcc88b01511e863d089f90dcd2e9603c82a097470c1c1984ba1893e15cc26b4b9f8d861c12389c8510e26000a3e2c84d0f892e76164867a973704e40ad4b998aee16325cbc07b05411ce642687388ff31fe440e885f172b1b0c3714b93880e135c12b87d0972304e40e984d91583163c400cac110012e260778b88971f0cb45c6ca2909652e2e36485410dcd1f9e3f3842e97130cb45178154970f088c2fb8290970b057c517832c97070c141a34b818d2e131a293c5510a4d2dfe1a8829306752df65b6823b0dcd2dee19d8b798d4a132a5bbc8170b292dd6344868d0dd62dce3b385c896e3126427283cf096a2acc2e34b6f8a12183c03d842896db14e42594b6b8a061afa5b4c68709652d9e182832a8e3302543a1873f109a214438c876f0006038c0ed4b65826a04c44ff4b638446166a5b0c32f15a31a3c259478795a21e1a5afc6eb16bb08ec2594b5b8dca2d66525868296af098c52f4b5582720d1217ec60b0bb90bd617e82f501512d4e3b385c6905b074c2ca47678ece20b25a0c4f516812d4638786ba964b13d4592475b8c761b923aac84f0ea91cc6398875a8e831d0404a49e583d61f4a0e0ca2f02bd06260e081888e671ccc09c89e4969f180c35b4b4d8a061aea395c72b0f0d2d2e135835296931a4c5a3c70b0d711e164278784968b03c45924b43825a0e441aa4b418902165259fcab30969) (ReplayFast.packedGroup 6 0x18bc327864b0ffa1e943d1879905820afc1c28c51128e22144a688db1866309404480850a262514097c0f7060e0aa415382ab0fc21f9c4fe8723093a05dc097873e98ab31444894c539296314635586b8989f1a4c35c4c4d8be226c2625c4f30b11312624c8bf49803002c6004bc584362f12623c7a5141e2c7a622c0430082056a621c787052130f61fa865f0bcd2fde344832e945b28b45c34b3f8e16046c13f8c3d0d560dfc1c189110d761ae4270838511b203c424c8c430a0624cc49f85fd17ee2cfc49e4c438a1a3106301893e967f087c1e78b3f166d30de3c58731186d30fe55985c8987b0dfc4954c3b8c9e192c60fc937183d30e610f85c8986f0c54148828f041a096419d835701c204b40ad4c3586a60d5c0e180d3029130ce4a780150016004c40e4c3189b2306e12b875097eb13c4078853b09652d162d985fd0bb52cb61f385d89553179c2f6838b85c619a213fc8bd117609fc385838b119a2f5424c83070d560e0c45b86bb0d720bb42708aa9165a230a59cc0eb01fe27ba554c63f166e0f3c418882f0f361e9c50782c1066212c40cb8aa896671c0451b84d695a70bb431f848115a52aa61c288b2871314ac29b87e684ff22ec45c870b0d561aec59988cb0a06230c24c84e104fe0e24203c8cd071729544674389879e101c5548b37106220bc3cd8a0f096a12c41c4838b116e22cc0cb82c096671ae435d85870a1a2cb630188ce84ff0bb413f4aa9843e09fa203c63f04ff0e2445b419d8b661f5c3f486830d0218bc32f85d90bce0f241fa840682ff180c35e411b8236270c469897113ae067413f817e91fb04e4186879d0f4a281412b875916aa136c0ad83950726019402f87638e521f0c1fb432982721264278879d0f4a095c3ac8a0f06511d7e3ea883a86532fc459c84b284ff03dc194827f139516262fc83cf16650ca61cb86cf061a0ca42d085710e0a21bc3d3832f13aa088c53889d082ff250c0bf83b581e20d961be88f082ff25c41cb86cf061a05fc1cb86cf065216842b88705146e2fc2194c4e10a062fd213fc9b7131e22bc19487ab04fe07ac5874329872e2d1213fc0f7061a0e5c36781bf09e21eac3d88a050f5a07ac3db89f30eb21d8c434832f17fe1c143818211044215ec2ba866106520d942c48c20833b275c18683970d9e1c3c0bfc8fd1395046e08d896f12ce22f41c18aa9122a0c1407b821b065e1e743d287a3140a1d641da8a0f10361e6460d870b070624544b18889073e0e741c288dd02fe25a413f862f0c7e1bec4b58b2d0272258403284f302b505fe2788bff03a614ec3a281590b1e06743af81310aea05fa617c4e109e61adc301896098370e0c48a821b060a03dc60d832e8237046c1cb88d113820dfc61189409807002c6014c2d90fe0cba615c383124d0d9604a87450f221d7c157817d06c9309e2ba857b14c12ffe02f81d702bd276e03285fb05211d8e29d81d3037e13c43a887f110262ffc4ed858f0b2a1eb42ba88690e0619842bd848714c10ca60af815900be2d9208dc11b0ec60e5c194427f89ce04e4613834702b609fc1604c2980b20a32613c4e7093204e4259819502b13096175808305810ca61868c250706247c10d83290f562d52194c1eb06520e1407788e6984b0c3460d8c1c97ff13c42c381d317fd303e0058c0e984703dc09c888e984312742594763872e0e0c1bf89390e160c343678a0112762d541bf89110f5a21a438285710b420e143b14c1f802a004c005881094030c3436788fd870e2d52368c78b0fb50e1e3d68869033106fe12e86650686067e51c870282370dfc1cb88b9070622dc18688c9143a1e8c3f4872b0f4a283c3ce8a05118a21c445f81bf119e0e1445980fd0236067c29d88cb0436231443888bf05da23f42708503118612642fd888f10a212d4148813f070d067e3d283b50f3a06ec0ce819f02ea05e404180890e4628043f382a90da20d7a08dc383116e0c3450e879d140a1e8c46780fd037e1fa439587a5141e046c465821b118a21c445f82ed11fa138428188c3093217ec4478851096a0a440d38387827a096c1e8806313fd046e1c3879c8213046c0848820983b03dc1964c1b8e661e7260cc63f166d305e23f8a60982b1874609c0030f220aba608c6a9169d303e00980150fdd30363678198968b0c345aa4a7f83a614ec2788a7f1689302e40d8c099786163a600c0150026202a5ffc0f102be056402c805f180214ec2ca84b908d60ee45ff4c0192fe269c5ffc98d06852fe603284f515e5263612e8bf88ec73024554830d09c223c4457898f136e03c44c68503139614ec0e9813902b21d443a98c01140a1d8c1c98bff068d302655484e1181226342818499180a14ec2bb8b9098130dfc46c498d81e213844c68bf597ea26824c6c0f109c22632603c393037d30161bf893a98070054009882098030c343a88753140a1d8c1a181bf17ff067c12d808314012ff615389fe97f7180c4ea4bf984b62d925fbc63f06fe24f25fac06516ef04e44c84aa992e22a861bf892c95271ec43f584da931b04e44c6875102b601941bf8932931b04e44c64a7f89021d545bb499182b61d444c6ca0500a926261768682930b1a0c4c0c785107525f6367870492eb04e40ac49498bfa16cc498c5dd0bb6117c1f7491985521fd247ec6a90e12169c35b8a7108f6))) (q (q (ReplayFast.packedGroup 6 0x1b92670c6e5149619e266fc63b044633763728a11065530f612b8a4509ae30f43804cb581e2151c65a8afa99b731b466cca1115f1335e3238c3899ab1aa42f685e719a70b8c1384cd1896a1fce3f9815a8ec3171c34584b08c330d84067817d86be0d8430c817d0ec21f9a5b5c60916d5333e32182ed16b533363f587b096571c3c5954a6d94da1632665c4e70a721b8c42a885b10be095c0cd881b19753326490838111d1331e46c838112212aee2738aba998b0c5419d4cc386360c644104cc189ce282a65fc61b144532f62208668997714e424c857716da13640a7858e94030e5c5004c41988224ca642c4f300ca18ec1e786e510b621743ea819b10561fa4206841118f6173c65685c71926011c1dd847d044a1a2c25884b50a62321265cc4f116d932de253831b0d4d32d642d819b09710b7e16f82b89967216c0cd84b082a305441a34cb18b5630e2657c1cf02b917062e08a22995b16ac2e34395861a04d41ca466385d2198a655c7e1195316b44fe46918eca31fc3488a60994f18e448a4ca58d5a16ec13685e899470e5c3814ca1893612c264fc1cf026a057264ec6610e05326e1be837b11ad32660d68360992f150c64ac6410dc5207618d881c992711ac238867898f716b463d4c918b6617fc2ed4c8f84ae136a3f1c0590fc5083e107825b051126361a1898d068932362db85de99170164112829099130a440fc828e990f0984147408f811e119a331c6630cf50e561ca834484ff31a413f863d0ec9321607389ee8c6318f431885c50fce1c8424e80e70969320e17582909903017c0e8815e98ff0e7c1ce874098fb21943f04c7b8426172263ccc47061a251a63bc3c5078e1a9a16ac2e90d021a0c16a85c50511203e23f85370b191c76259844b0969152e38e880f0a9531ce24d81790a6631cc3a64c758d9e06ac631815898e7126c28a84b298df126c29585750e99318e36781b318c506ae0d481ab0e091dbe3b781da989711c42378700988f0ef41df8a2297f71b3c2bd8c6297eb1b3c1cc86918cca1c0a13fcc690b9e0f543b2411b8236243c48688f904fe23dc1bf8397120a22d461188f4876b197c2f4427f91f209fc1bf88f486cb161c286427f920a22d4385838311e61aac35d84e118a20c1c13f88ff09320d9407b890917660f3c623833086cb2954485427f81ee18242818bb3120e0cc424c87a5141e2fd41c288d48237046c13f89d712b625c434889c306ca234c63983b50d561aec35c8c6f0d9e13842f983150d5630ac5fd89cb0a06268403283cf093212d43f887fb0fee29143c587d713ee0a2c2088b3704b219b41a983910e052fee27085f317f6312a639c2ed169905fe281817e9897268403283cf090210443e989f31052312a1b2c8d30e1e272c278849918e61fc45fa836498e715dc12b8a4513c630340968391148531c618a8c6b875a0d4a615c21f169b0dec494469192b625c44e1894318d6234c63687a313ee1e9450780f7169a0bc44ea8a5513a2088c3488c4b1342140c6084b4d98da1e8c3958c2b13962d34637c9d114aa27525a6c6ab0446276c5a689a098db0c1c60e4691939613c418380f7136e263c4578223065e1e743d287a7148a283c3484c6b8e1e272c4b88943060e234c4e180f718560cb2630c5770e0130ae278830701ee26dc4c788af0f3a1e943d38a450eb2283c5ff8690975317ec5d4469198ce1b3c24c8c0d0aee12cc348870107360e6429b861b14c127c63bd826084ff046c13f896f06fe31b446889c118d630ac4e48941060e03dc1c18385065a249c47787a304361cac4ed899f18c2273c63789b513e21bec36a86d71806317c4e94c6f936a26cc455898b0c5e193c325873f0a26300a630c32d0f461fa44fb8799043617dc31f85cf0b921a0c61283d50b5a318424487cd0ef930ae1768c2a98d7270446884f112820c1c07b8c6a98db250418388d1138203dc38689c909e231ae1c2832d11de1e9429d8a0f141531a631885ab0b91319e24d852b0965319633086310cf5318e1cd870498c30cbc3d187e90cf62efc16a826098bf0f842ff85d898bb172414485a904b217a262bca490cf5314e4cf85ff13a52cfe35689d284ff046c13f8967119225441bf8939060e1c2c62889390706247c10d82ed06561e8c39589db132e180c4df427f823609fc59f4c338b9620c441787a7141e0cbc3478b1e8e7f086c3fe87a30f321e9461282c1057e0224042812e8e2b0b0415f808b05561c5439d427f84fe1c2c07b838318662f1419987a50f46283c4fb873f05da244c49186ab18961aec48d8503070a315a39fc27f01ee1c2c1c18c33178a0ccc3d189f70f321cac3d2873f13b6314c62dc96118b3180c4b64c53978a17cc148805f00b20a2402289db070a314c30189570d561aec2818a0f11da312662489c698af235c624892098a7283c2f980f71336184448d899312e6238c31f85cf0b921aa415f83d50d161aec09784e10a6612ca619c70b07061cfc2fe8c3305da2492619c73f0bfa30cc10d892498671cfc2fe860901ee30cc4b089db189f1e0c0f5833298670c1c60e87a30e56276c4ce473f98aa086c176873f0ffa1e943d18a0f0e5627dc3f489db18a60bb410d838518a2236c4aa85f70c7e2e1c34185cf0b92014423d83c90d1610b45fa850312a51cfe39f8c4f0df51cfe62a82ed0436) (ReplayFast.packedGroup 6 0x22244ae896318d6075c0e78d671502215452287011adf19943308a609acf04ac4b886c3111225744b186331b361f84530892d0cca1c0443787a717dd31ae09589711ad21b0c5be89671a4a22f4444895d12c631ac54086330c76366c3f0896b125a359c3d28bef86662fbc1964d678aee349445e8d690eb2206c0af8d730b2601444b0847b18b213f46b74c6b8aee2154430885f148a1cc440d870102b2164c3328661026e305a5bec4990a722df2527c49901ee2db22f7ca4f0dcd143663585ef12ce126469286ab0d7a161c28688bd1ad204ac4b88c71178624b407b8b6d0fe2359c4b64c6b98d623e42c386ab025625c444585f317861b0c62c896107f212044b685fd12d618ec524865f0be216a43518d7906a6209c1c88a45173d17be355888b0d7a13f41fc8da10bdd369e3d3832a8bdf1aac1a983a312da17b42f78da58b7219a2604c12b12e21b0c6048da390ae1b9a6cfc02d00720a7a65dc031007a0a7a635c6ab1a5a1af42c38d25117a35a4095897111162f0c6cf886710da27cc3f5881b1976259c27e83f918d6368635185ed12d9367e09589710d861aac5cf8c610722197c1a9896d0d4618142f44d9d821604744af4a1f83a6287a6cdc12b12e2190c6ccc37b1229365e30285ee9b2b18ec2fa8b5a9b27215c3764d8794122a02692c70f1ad21aac095897112d2361c28486b50a0225844b3853909322f0c36184810b1a204c40a89f312da34942d98c3c9b2312644b4853917861b0c373885510b6217c12b819b1b1f206c57884b09b0f1aac35e85f31ad204ac4b8896d0c0617f4302896112d623e431d8d871b1136363718d8b90ae16326c4c969090204ac4b8888912ba258c3728ce116b6215442e885f059a29143f4881b178606646b9858d035214f42968be69b0f04ac36189709b07200426b4d699b0635a26c2c63b12d535a63878d6912d1360e27086ab18b21af26b3c12b12e21b0c52281990722095c30186a909b2359c61e4d818c061aa435e4d7f92d204ac4b886c3148a095c30186a909c213f45e189670932066426c8c3d0722359e0968d669afb15045e54d7b8d5634826bcc12b12e2335c2e48915044635de1bd892c9aeb0c7c356826d06b535ce240859294c7298c4294d718f66207a6b7c3e30859351e3d887ad0fd621a46a34d6d84360a42526ca4d0b1d1cee5a283ef87de1762396c72d0e76022a6b5c17101a6052a6b4c4e912c1359e35183549acb29146304d638a6e0f2c4078d61949a12c23a4c96109fa259c28488bd1112258c6b089e307ee04dc3a44d578d96355a6b0c4fd12ce357e24c84d69abb1b346304d5b84d625b26accd2d11f1355e3668a609aab16e43534d53822e132c018816c9aa30f943ee4c17890e305a6a7c1391a9b13ac5aa868f09b1352e0778b249a8f136434381989a8b0fd426e4b398a5614dc59c43ef807a0fba6a0c8f91a7f348c4b64d2b860a3502691c6a90c0a1ae268cc4810bf61a025a7c63f0cf5285e1828a168d671aa427e8b4e825704ac45e86b312d20e1446e81d306fe24b40778383122a13ac691896d0bfa1814301896b11f225841768065145904ae385812b154334644b5412b9a8a23e4095850112ce348c6a387f713ee2a8469f8d2a9a932f0c2c64aa184462a826a3c12b0a02259c28485bf0d6625a4692853b070a23726a2cd231a5b18144b6412b8e1634b2092c125000e04aa691c70b1a45350e18287a902b609643a985ed03d616cc5b1896a9a8303dc1948c1c8f530d1c3d4815a9a7b14ec69dc4990966135c697c9f30ffd30be07b832916c51ace3848d230e1234ec4b58d2f12ce17cc69e86b30a0e140c45e8961079e25b430288f9185e2a8269fc3830c7e245269ec7091a5934ee3848d189a731fac3d24d3785da276a69ac5f90d520f3c6174d33941e1ec2698c78713b534be38484f91a5b344435d4d2b966e316a694c8310f16276a617cc2f186703dc6194d2794461e72692c4990956258427289e09a47344435c411b8392046a690c4f90d75347e26c8c1b02b1347618c8b569a37074c0ac4d1994aa25b268bc7d71031292e19d8b7b06360c645254d158b6617b2689c6bd1a231aa44b64c0992d213846044d0f8d4a1322686c0650821342e27f84ca94970fb41e046e98dd2292c33f418586ce0db40c24b5d81e2151c5ae8afa9a1308b41974021803e00846844ccd96aa33345f84b4d969a243c30289d490c707ac4f9886298570c541a94b4d969a27442fe89d495370c7454d4b4d81e217cc4ea8603134213cc1e78c331286342c4178c2b166e18fc5a64d0b81e2283c55d4c33844630cc346868b1a132c241974c33844630ca683c53b1a07074c2788a3b0a7603c468149758ff61cc44ba4d018a7603c46808cc09a0b0c546628a4306ae080c1d182729a0720544f98cc09a0313c43fd873103a625d267fc5590226132267ec03b07e133ee02c80ed02bd33e6344870295932ed41a9835504de2b22658c637196133de24f84a113dd15fe26d84dd094227f42bf4cf5863e0c841e0457f8fc215fc3944cf3826e04cc4ff430f861e0c4438b4cf187c6177435084ca958313c45608bf099d333a445e4cef86fa2372524c701149219e2674cce912cd33b65408ceb949619ea674cce912d617f44b64ce98d8617cc6428c5a99cf1d5440b4ce599ae191c671c9f710ba)) (q (ReplayFast.packedGroup 6 0x1ae43878bc312d21b0c6cd8749068e09645b68961149e13f40eb89670a722b025b6c3fd090217ec1fc8bc71491293e286894513c225b435486b90e1e35341cf839d1112258c39487c318fe1d244b486bd09c20164095897112ba258427e89670a7234ba3a4c50d128a27844b686a90d721c3c6a6839f073a25a45e186bd09c204e40958971111225744b187b11a6a1fac032805f0e9127fe12e825b13fd054e4f0896d0d52293c4b38b6d12d213ac2868945027201640958971111225744b18bc31a9a0e741cf8c2f01e603940a98d35068e096c38b8c7f090e075c2c98ce702b934d636184eb0f621eb43ac87eb103621a40ae84d918c2075c24f86611ade305c29e858c82a72784275850d128a04e402c888912ba258c02f815318fe1c5c0fb825b1af235c41a34c2f8a1a25144f0896d0d52293c4b38b6d1a9a0e7c1ce8bc312d213ac09c80591112258c617806500be1ca43e183f709ba201c3d387b3065e09ec1a34c2f93c225b43548a4f12ce2db44b484eb0a1a251409c8d4302b60fd43a8825709b92db638784f90d6d293e286894513c204e402c896d0d5204ac4b8888b09ce03dc617896b149e25a4595896107f201946a14a4f81ee139c24c813916da293c19487fb065e1cc413d815a985f25b435489e10a1a251461789690e1e1adc69a850312c129662ac8a5903da131c2d3811d08ae0fc202cc50d128a0c14496868f12da1aa44f0813900b21c3c0bf8a550d7625844b584e109f201944b383cf19a236b60788cee80b314344a289e102720c14496868f111225744b1896909d62f0c26c8d4d100e1cc4699805900be0c3c63f4d3382ba074c6774a4f82720c145278d33068d36ae1e884b49a5f04e41a3825b07ee36445d58d2f1981353609589710d8614344a289e1027225a45e1819910de21b43d987eb1a9936a6398886e9b4704e40ae4c5798ae1c0a6ccc28f14ce0d226c8c0e701ea1c5a6c2c6830ebe1042682c0e313f9316634486e4833f17b42f382590cbe067c42849e193c2258462c88bd13c225846888b3a93c322f44f08d0511f1257e3638ba112be1b9a689c12b12e2182c6c24d059a0a344a6c4c60b0d7934160958d0512e1344e6968d129b07079c089816a9a0b13846824d818a5a35de36386e69ad31b9c37284510a5a1f82682c5070a0236444b349e1917a09dc1fe850d11160fe44b686a91a0a27845a8896912da14341fe827711160fe4682896b025625c431d84e90bf21b0c6c449e192d604ac4b884e10a0e14044b4896709322782682c6a90bfa16cc64285ed19aa140400482031261321635485fd0d79316e1e78b9295431b8c4afca090ffd1fe66c1858c8a1b14346288c5b025625c44af896b0d8635a447c850d0ff224b462885f3025625c455089690902333c6cc4aa19b462a8445e8d6911f2143462885f30d561aec095897109f2259c6c08c850d0a2dc24afc7f9125a14346288a551aee08e4124824d0baa257c48a87f9125a33bc6b488f905da368c55088bd0a1a1fe44968c510be61aac35d812b12e236a40708d811a0a259c06d84f9099a25a4294848116b135de3fc892d1ad223e466280e11aee2454176837d11ba36a66d1850d18a217cc35586bb025625c46d4896709f225a4240854116b136a66d18aa1117a04ac4b885470dda216c0cd8cc09aef1fe46bb4da38ff2366c4964aa18d56143435d84e1025625c450385090a0e259c4b08969093227845504d7f85da2d626b4c50d1a7d352632f8c60838307041994ce98d56281a604c7410e521c5c43280e506592e565f1832a8ff31fe44b3850d0d5604ac4b88a73140e13e445e8969181224541c088dd0a82074c5ca4c098ff2259c2868a7309f225a427e896118a204ac4b886c30be612046968ccf11f12e5627c8c088ff304ac4b8850d172a1fe44b58d6711f235242838c51095633a26b3c6ab1ab7182c35c4d499a9225845ca84e1025636444b84b5996b21bb26a4c7f912d6143435586090d711fe65ca84e1025625c431d8d4912c2142428188bd12d2293c29c87f89a9317d40958971172a1384286849913c225a428388bd18d635024f0c3cf0bea0ff431d85bf095614e44f087f7033627dc42d85c71a4b1a143714b8d81ee2e34430885b0f4e066c5684b8d81ee014c3738c1d0d0e2e3231ac6350fc131ae1e78c32972b143453945739056216c540450d8a1a1c3c4b4450d9a4a22f46b4812b12e2161c286825917861b0c635852d0ae636044b38d5b11f2359c4b0848100ca17ec2c68a6d103e20543c58a09051e19bc5ca4c6b9a92349445e8c6b1afe259c6c0c0f701e233bc4964d7f825625c436185871ad21aac4458d5b11f2359c4b083f90bf625b46c4862f0c7625ac2fe85b3168a1af42f38aa90bb200f431484bd19ea1a9a6a4c5871ad204ac4b8853d0c8211fc5ca885f103635225cac12b172a25c22b9cda312c204ac4b8852d093e15cc36385871ad236046bf8c6110ce27cc5b68d6712cd35fe355812b12e219b44b686e30c0621546bf86bc9b03161c6b4858d102625b46bf8d809b4704ac4b8852d0ae61b1c6b484811b461632635cc6b1ab623e26d0c60f03d1367631986c50dc935e609589710b1e35cc4b084fd1af1356e6ad850c9af314a42a088dd1b3a133c26483e5094a257a6b3c6ab18b207a2635c577025625c43618d25117a) (ReplayFast.packedGroup 6 0x302e0b5802d02dd30065f1833097e700c41f94be18f4a27a4507885b17e52ec62a38cc095930c7c1e143af89e617e463542db853602f414f417f84d6181469186bd09c22b2416d83af06a60d443518303063e0c7402585ed078601641fa83f9083614246d0817f053e083411e870b15c22ec445988e911ce2364478857701ee14e469d4bb197622f84488893d127229e445c86cf0c7e332a5f0cbbd06621e944f48a0f10b62e2c4e1853b14152ef607e80ef11912ec646589211396271449d80ef0c7e211a1d7c6050d7a2ec4691826b05ca36942f6804f08360ebc1504bb184d618146cb85e917620fe4351850914bd0b6e56486050d7a09ac5de8007001a0044190835706a6070c6008d970bd2106c2d9829f0542095416d8be0980309ac5e14bc78d8615042f74bc386420d4c172835701b63694551caa30cd12bbe2d9824504660f0c2f64ac984d631c4691441b88360fe2472c8e518012b0e6b0858c86cf0c7435485b30bfa17b455485e704da1b6c310862b0d4e2d142ec836701ba00f41e24aa58d52181435e435195de0d42527c6870e0128fe4da864b0c9e300a518c06509ea057a510c01300160482318c4b50d16171a2e2c5c50c62126c25a49e1890216321acc5ab19550bfe17f82f7176a02a40a2835892df050c552496396e62bfa4b0c5351aed18d6199832b01d203e4344830900a627f437285350a9218d247cc52f0aea1632444c6ad15911ebe38987c107b506e60b881b902d91b163bd87288c7303a4196458b86561a342e5450d8446173a05ac05912dd02ce05980b50d0504ae05a80b10b25024e398815a80b3016447c8d2d0126014402c88f9025625c428686430c7624544b582f91585143609589710c721b0c37288550e1e25a44b08969025625c436189e10a1a25145e181390b1518e602c8d408aff1b1431c86e48127016447c80931a2615fc4b48961025625c436189e10a1a2514444895d12c62f0c09c8d4d073e0e742c58751102621540ae8a1f0dce075c46e852d0a7a0e046538a608b17281412b8a4509b21374630868f07ea197c1a382590bd625b22bfc05911f21c3c69f4093812625a4387812b12e21b0c37288610e6227842868945027215fc35f84e109f2056c3d78966812704ac4b886c30dca218439889e10a1a25144b08c9f12c204ac4b886c30dca21843d38855140a14344a289e1111225744b180930b16075c0e988dd06fa0e044968915060a0cb419580f3029e0854429839d1811162e2c38c0b10bd024e4b0812b12e21b0c372885d0fd22184398809313c214344a2888912ba258c296853d1b46075c2c58d6f0cfd1ebe07b87af1259258627589e0911718ec54047f38a7213c45c640938126278428689450272139c331892d0f5e1fcc3d789e1025625c4660854719dd1ebe6d689e08cc7139c09c830501ee28c460e409392ce024c331471981e6039438b466392ce25a427c87250aff01646ac42d590aa2a02049c05911f2024c6888da081270b9c2c389e109d6344444583f90a1a251409c809300b223e40a6812b12e222244ae896317863534165896d0c0a34d416a84d90d1e0d1c12c829b054217b46cb802f0b7219a404d807e85ab1b0c3ff8a35141221a4540866f18c1024e02c88f913c2024c27084ed09d625844b4860f0e49054e0e7857918620572049c50d128a024c182892d0d1e278409a815302ba1d4412b8a2082a727840e58cee812714344a289e101262d543d68869025625c42c08b9e812714341cf894480b30b544f0896d02a6180c4b084ed00ca14344a2813900b222244ae89630f5e121404987310f662db438c409392da054c30189610f5e121423e812b12e217f44b5863b13c213b42f9850d128a04e4444895d12c6201c418884310c221bc63d8093147e0f4c1ff857f09b6198c67b4a3f8c76171c65686850d161b8c26c85150d21024e4188807025625c44b681530bfa25ac31d89e10c06258427685f30a1a251409c80930afe171c3458a218b0213622bfc96d02a617f44b585f3025625c431d883118f62184403860312c21ebc242847d08f60b544b4870f13c213b42868945027222244ae896307a60ffc1e784dd0afe259c2b886c509f228842ce47af85aa25a4387896d02a617f44b585f30c0625844f084ed00ca14344a280590d5228fc17887af16da1f6c5274b6d82721cc43d9815d03522d5251fc2d512d21c3c095897112da054c2fe896b0c7617cc301896113c213b403286a9147e36123d7c2d512d21c3c4b681530bfa25ac2f9860312c2278427680650a1a251409c80590d5222244ae89630f5e1f5c527c411147f0f3c69089668f5f1ebc3ab8719868e056c0ae825d04b61c64076876e85ab04ac4b8896d02a617f44b5863b13c2180c4b084ed00ca17cc286894502720164444895d12c612043a48a4f039e0b543d7885d068e09743a086c30aee292437186610a5a14f43b242d593c2258c444850d128a01640a985f312da180c4b085fd12d604ac4b8863b149e073c09c806509da12043a4895d0e561f5c4fb87e9082231ec1e982d50e821c5c2508a3f0ea2056c0728d33125928fe09c8a3e949f04e403284ed090205743a887570eaa28143f4881716aa19e437f8d728e93075c178815d0d061fa43ab41538a1a25144f0813900b225b4354812b12e2222c0a9892d0d7a)))) (q (q (q (ReplayFast.packedGroup 6 0x3dc27384991c7e259466d8a730a0626545c780650a52046c5c24cdb887210ec239847708622d7472a8cda9c7f10e421d843106de26e43618ba706da239204ec8c704ee029c052809d08e610c41818307060a02d44a78e3707421aac6bd8355134a0524003801100fa09cc2b789ad07e60ebc71f89949c2b199470a456f8bfa15ba731c6031329396e2838e5a9cc3050c1ab4e5f84360cca626c6930d3611d423c8259189938761868e1c9cbb37d41484e5b83e62f3272cc475014e11e435485e715e216ec1384e5788ea027423984fd08462b941f2807c884f0f24213456f88ea11e4354856e9cab14a447281ed0b45291e1888131068d024e09c80928b6f16dc5234e53846608bc32c4e518a0205c2523c233148d393e0f483f89c9b2cdc2fa882b1076120433c4e4b83620562724c9bd01ee2332723c63b139939164e68223127d390e2fb822507b23882720c7a313d227dc42d8ae69c7f140c301842c9c7b1ab4136835296c303dc29c84f10dc6218442d87a703362d8271dca2f02b126064c0867a9c73216c346882b0b9138de3558dd49c6b28a45b142dd85ba19a2719c0f711a138c64e7863b13ad38be21684250c060fea716c9db09022612714c64d1c5138ae1828b549c53194c00a4e278b9e209c4188a450f4e389c5b181991275389e0cc89529c4b242c2fb89cc9c4717dc2fd899a9c4318ec2e74e1f8a120fe238cce0502b61c643a04e1d872e0d0a029c1eb1412014c1964e1b81f2219270cca2f0665385e27e89d88b8b03dc68485c5065d19b617882e9184d165633686650b2a16340eb8c269c2b1de41304e13907619ea708c3cf15a5383e1f6885895ff27a457f4e0d8a7212e2705cab9066538261838dac9c0f191c10f8a74903b0c6440e42d78e0a0b5c3804e0583ae017c0ae4e038a0e1afa700c647079e1d826ffc7a5141e33026fec9f316c137ee32382290d922e8c50886ea97b3151c24c84e517b137e663b843f087a1b7a6fbc6430a8e0f3c27287609af71c3c6bd4df5844208444fe4df3843e238431f8b3d166d23862fc88e0876b09641da4db38a7603f424c84e3171d35be35085d89ac701d40b3474980be1d2239dc6a90e752b4e10f8ad297d7003c5f5417f8d5a05fa578c47508f217aa32ec5390d861b9c42a8a4518c2138c12b84990aee135c42d819b0962217c40d8af103320b5c4f181b108e2010c2c7858d01721d8a32bc657086e1972348cc4b0d212f9e6498be68e93121c3a44ad38bf62b4a68ec3b91b652e462788b9097871ab45e14cf788e235ba60bc46b182d27fe02289fe99e713bc6b14c73808633ca010c0ff00412f4e2378bd28da71b4c6394c2788de309a424cae510910e1e3678386828f00340a34b7d89c62df23d7c3b90f5d2fae0088d1c96170ef467b474f8e9e2c2a577c60115dd2d5e0078b5690970c9442542fb85f62faa5f9cbf315c9365e3548d9698df1b346374c5f8b66317a67fc4fb19fd37c664d8cc6981f24746074c03936a300a20dc04f083520f6027883c9067013c41943fb809e0fea616c30501ee30b41a34ae18b4a14742c242d984ae2e8213ac06f15c20a8c16c82749bdf0454120833a9aa7140400386ab0d2e045c0378d530372052a6f6c0bf00f937ae1f184ca9bd304e42758d1a9bcf0f4c11685ca9bcb0dec1294cff8d2e33fa6f1c457092519fe2bb8ccc816f02e405b867e9bc30edc1b787109bbf1d3c1a98ddd864220826edc26b0d5a372a6ecc11d1041375e1e784b49bab0e8418e83529ba70e144eb4beb847a2faa3a7c60d0e9d37461d686fa9b9f18342ec4dcd823a042c4084dcb8c0234526dfc48109ea1b0c31d8dbe9b931b0c31d853d0a5a35bc5244a198b521a2c50c85dc9b8f0e0c48f45c5843217126e2c7a7103d2b6e0e78d7280ff028c54f807f000e052252fcda314bd1cee2d985e7155210dc310873a87f3013c1fc407f813601fc56d4dc3875a0d5216dc2db00fe0a7a6e0c81b1ae536fe2bb8d8c9b7b15dc6b94c4194f231046284dbb8c761b8a161c2c30c42196a653cca710cd2d5e0088b569b730f242ee4db78482331401682a28907120c2c94db5900213726d9c3cd07a627ba0e1c35703860d4a6a1c6c30e010dce1b98d429b6312642a380f116bd34fe21b8d3e9b5f12a43534d9389ea12046c947618dd6216c0cd882b0ec136b611483309ae308c412083c48aa72b2c1f68d710b6a158c2a9800a9a87350c372445d8996132422e83f09b47012c02683569b27074c2a08d930b29366e106833a9af30a6c01782a096af0c7c5ab4d77847a0a8a58ec31f163935c6565811d1acb1a842664d61894a034c2664be197c22f626acc6431501353627185390aee1b0c42d881710d21b8c2c6866d18c1350e3648058972312645c84d41872e303269fc4410acd34ee6b2879c97c31a3c5f083309a6b1c2c4e14aff90b62bfa699c70b139534be12b89e29a5b126407885470c8e2d7a2f7c6c30aee17ba689cc7f0e8234462bd870496272c4c13a4cad8d8615dc6568c610ce619bc6c64cad90ce21b4504881b0dc619dc2c6438782720e5c1c38c9e828f0c840a34cab8c76332a0a3cbb5028e02a22f7c54103a617ba653ca0915fd2e4629d8b90993f0c341cb834a97e710c4239847517e6108a0a3c14706a931c63078c6b80f60a8a618c31f04da0d5a617c08102dd) (ReplayFast.packedGroup 6 0x348c4d842938e421f3a0c2c0e501e61c82052c0a51369029e24c823a814b027423a8479014e24dc4d8856f0c6a365c4d6894f04b218ec1828a8110aa218450287a71c3a286c0528964814f061405389ad0c76027423a847308f21c6410689b11b2e18142f382930b522a0442d882b0b9217342fa84268e33027438c860513611c6605389ad0c7611d423c8a8110aa291438c86a30bce26c238cc6b90e1e26a41b489650d920cec0cc809d06d22594370889907220e5c4a78a43163a0c5406983b11b6e37e204ec09d12051b1627e8cf08c6b0274481826b0c0a2bc2234c6410dd9027604e89b4887719042a486ec887327fc1a342738c861b92130ce1b0665081e3628260813b027421d8207129e26c41398937060a15bc4d686c319bd10c61b680b4840f10e413b8431040e26540538ccd1cae2fca103c6350aee10e446384eb040e09cc49b809d12ee225423485fb090226c42b7870b135a26e411186c30a5a14f431d8a490cca19843b28719103e210c437859303562f9a38cc06509d6225423487310f16276c1788741026e32ba218c273126e10e446386ab013a09dc23a84790d6a10c438c8e57132a17ec03289b10ade2bc42f389ad04b216a411185c9167a0a3238cc635040e02744d28539087518d631a809c840f027410386358e1e26a2103c2070872231c2bb84eb086209cc49b86ab08f217dc111871913721b0c65686e31b1a218442d848113621e2c41589950c063172218c431014e26b431f8635123910e6355809d0872138435a85090a02141c4ca89a5135212641398937090217ec2188977112a11d423484790aee26c4679856f0bce26b42d482231c220f3c48e85cb1586209c417852b0c6a095c3ec881b1c9a136420885930cca19840d3812b14c118d631d838d137110e604e843908771c2c4dc44398d5609cc49b8431013a1c3c4d4865d134a360c35e812d014e26b411185f30aee18ec54089b110aa216c3018257105626542e484e90d161362218c20704e624dc21884390876239438c89b912ee225423485f7044618ec72086351c720caa38cc70b0139135608c850114a2292c529847784720934226c4a5078909ce1bd809d0e1626e4361870f1352061423a8479123a029c4d685f719ca333c4d885a90902398c2f340a78ade26c204ec09d126e10e421d8431014e0df447240a784e6231c26a89a509ce029c4a7813901e21134032815b13621d4c2b789f3135a0f3c55d444d84e6231c26a89a501e2113427380a7129e11cc23b89950a0616942ce81c90a5225d466044d5889a0614690444d84e6231c053894f013a24dc4d4840d94020ada139ce5b04e626a215bc3690169029e53982b7118e396c28489a9014e265215bc09d126e314421c843b08620adc4d4837d11ca33340e9809d126e314453982b7135213842f986ab132a01941bd8577123a35cc1768c37103d0ade04e893714e631442f98d7b0a06265403289b10ade26b415b81c91af626941e786ab09da10e421d843103da23940788abb0fe21fec3fb8a450e621f5c0ab840d025a13545218a9b072225f44b242b788e611dc2d1837f06fa2f22139cbcd014f029c4d28185140d029e04e80a7126d08ee1e7863b0962046e11d86e2814f26c42b789ad1c220dec48e409d813a231c72d8ae5135102961b5891c813b027408d80a5014e26a428184f9132a26941d78207936215bc4d640a7929e0e7c1ce80a700ca265427e8d2b1349029e4a7830509c209dc4bb889508ea11a423c81390aee26c4354856f1cb2180c4d68e23132a088c15b825904b617c438c85a90ea21d4c12b882909b231a42e48de70b96113458540a58236053404e839104ee029c0528c510be6081c181831f064205241a8825904e615bc30189ad132a088c032828d0f0607ac19542078be609dc0a686ab09c2029c052843106aa0d4c0a48259000e0044139856f0c0626b41f88995044601941d7828d134a1e2427c8d61103626a4294857713c1046e539811b030b1aa44d8411b813a253c1cb80b5060a046c1c88277027226c42b78e59135a17cc3018223132a13b403283af134a081c15b8c4d030a001c22e80e10647056c5178b62856f0d1c533828c840f11d405384790d460c8c13885f0830b26c421c80a7014a10ec35381850b760dac15b411b813a0e4413b84750872029c05284790d421a9434b869d14e6253c1cb80b5136217c4138811b0022061208dc20704e1027604e89a90236231c572cae5179b26546668a9895cb15dc21c843b0862120427489b10d5215bc50389ad134a12641e78ac30a7614e447283851371046e04e89a9023626544d8856f135a01942758577087210ec2188ae510de21b43c5881b170e35cc17681d3123a0e04472411b813a26a4275814d0aee09dc4bb889508d2046c4a78ae510de219c43687a714121fac5e689650d9e0c1c66d89b9141a0cac6ce8d6901ca37d266dc6ab168e333630189b0979b1aac05380a51c6e2a6c096814913c600444d286b304e52b964268c0d137205561b780b4823715dc1828ccd134a1acc4d8409d887210ec23984770862396c463809d0236253c5aa81390f561ec40f58759179a265428185a5039207b447280ef16c605544d680510c122b925e6ce5b118e13b4032815d02b6072407b8bcd09f2269208dce5b013a231c13b8d7b134a)) (q (ReplayFast.packedGroup 6 0x27ea71ec31f1c79358e0f78d62820704440814e4f8d523a625e4c55717910e9e18e83a69a8f1ab46a34e039066393a230c70f1c0500de2308036903b0c5440e4edb81d63b66185832c9daf04b45d54b3189ca27d45148b309dab1c242838979154a2672769c30518393b462728b3091cb1b5436b88e4991f1e7424c84e7191d3b3e24c846d08e211bc5994ecd8d562c8a643cc89190d07f60fe825e9d970ee41df85c698fb0f2425b486389e62e342a180f710c60f445048d9d18f9399607e8e649d930ddc45b4ec7805a0a62671c5f519c53b1601781709b6f0fcc2124d5f9b6e23ba081c1031abd3b0e2838c8499c70f3c31d8ce31c413b0629886e69d7f2044136893e96971ab45a543b5940a291470e83b50e051da611c87689b7728246dd4109821223ba75eca370fbd306e5d58c1b02b53aee0bf88ec9d730c3c4c6401b80361cb275bc3290b353ad667b8c609d6704ac0ae4eb1920a348c4df449d893a288a63ec1eb00a60cb42988c7c9d5f243c69189d49d5b241c69189c69d5719744694ea98c0a09ac14d4ad195a22052753c5b50bb537f60f58dfc9d4b03dc6604ea390ca0caa3dfc7bf07b9112e22584510b9d3a1e34e86dd0db63a1a23bc3e3159e11dc2654ea1822e2a2274cc6050b763a6272bc06313fd2dbe5b789c89ae3151c4744275801209d25b7c427138d0a76117826505392bfe18d8105067509d63058274889b2bfc50d442b823211346b884a50676090c72b40c380f6183c5b7842b07be030a589c5291d29231e0cd88171d29030e24a809b01862c4c4634e9f8bea171a74ec1f904bd2c2607f83d9161203fc6844e9b88e211bc3834e9984ca17b20b6c1b9029605b274bca1113e93a562bb84e913c13a4e3d38a169d23008c08045e187ce1782747ccf71aae1c0a610c0eb18413a365048d7c94731b3c70e8a390e0912b627784ac9d17180c59d4cf987f23a12657cb9f195e219a1a1ccf906850dd61ba80b4979315445e44e8981fa27d25f3c48117cd3a1e59e84cc806f00dc1f84e858d5217f4742429385260fda669c5ed0bce080c66949378fee1a1449b4e858b6633542f6800904062522741c923079e246a740c24d0472208273fc45d007a132a717c47b1c5d37be114833296070c542268b031ae1113603d806f0092046419d82310486113422e4d71823205b419d8def009608c46b883c1099539f627189c0960704140a1816c95df09ac356860115de2c0a73dc07b07c618342144e79822e20824bbc6890d0a25da73bc65d13a118e629184a884c3098418586389cdb150402942eb85d639b273ac6430dd939ce23988e69a7b03f469e4e718cba27020f2c115067507760ee81e49cdf19744ea4ad183d627cc5684e6d82560a4266dc04919b5282e29d80fd1415357e08788108907075424142619bea0982618c7cb0ef92ce62bb8d5e8ec711b43b14b2f8086011c5d5426184c20caa256c3cf105227cc11184ac8b131ab461844ad8b9612b42c485ab0b5a2ce2256c3cf105227cc2568b2e9cd7041408a88209ccf00bc7334e698ece173a733c09901010b9613586ad1c3e18141724e658d862f622c5c86f10ce1e9c414858a9b1f1264433886d13e61fac6c74e638206043c4124d2f825a34ba39dc5fd0e75396e1958e5993d2216c6ac43a78d5a09bc1d3835a993308c412088208c33326430c4e578676090422e4d558daa35526a3c5bb1a8d299e0088a6698ef043408f8c769cab01440b34bcd8d4609ac3a78bcc840f011410340c184d603046e58ac906ad393613583508fbb0fb43ee42ff84d60bfa5acc64316b138fe3228089058138a613582ff0541386e1f6824b0bbd07860f781e10151379e2658ddf806211726eec6530c9a300a0f2c1e5015120260058013002a20226ecc5fd1a2936de08188209a8f09b42f64cfd90ee2cf2679c4e309d2265a675c06b02e1333603b8ccc99b701dc0544ccd83ca05c2659cceb0dc90306037826b06a20d5c61b8d9f0182059a3a7c6010e9d0b962f685eb0d460d4c1728da4995f28245e54c5d99662f2a48ec26b06a60c8458e8ddf123920f62f8883d0bd131360858dd8986f1a8c13585ed1af22b225f9c4c9082a13325e4c56117912f361358dcb15930c845644bc98026002c00a8016976b002c1274b3d87da0fa4585c443002600541e04af180260054005880c95cb0e144774ad59c820caa533c26d14bd294e18f8ddc920714e44814a2f93a20ebc4e14a21879226e24fdc5b3047e17724f8c3c9082109c610182708e7b27c439e49b98a52133a4dac4ed133926c65d98bc511e526b62e886fa93530f8c6b78e16813b027456a49a5813a38a217fc09d05fd265604e8a20828f02740a34553813a154a444c09d1111002e04e800a8027027400942f5813a0bd200ac09d002925f604e8bb4818302740604267813a099a054c09d0151077e04e81de92ef27ec19549758792133a48ec601123900ee263803b099125962a885611805253e26384c9160a33f249bc9f70b8d24762d98aef0e9e0b6a481c11b1971231e05f80c3054122661708668912b18142fe89088f9f181430188fe8e431e8419547198daa1b5c6014635945230722b7c5f70b9111e627e81a088eb2704477856513ad11ce2b285510ac2239204ec09d1369109e30286a914a102962bb8d46813b02944dc870b013a) (ReplayFast.packedGroup 6 0x141c46780f109320da41bf837b12da275449286c90a8e190c5af44d589aa26fc1bf8e6e8c230e6c6a744d586fe0df447686ab1152275426a8da1133a18444678beb1e362732308c501160513564ea86ab062a22a4485836906fa0dec4b688ed124a335c467850114a2281c08c84d5075a0ecc19d81710c22280c79180711019335e2a086c90d5626bc4c388a705da30bc321885510b621746c98a4510561fa44ce81e90be61824341867b139a121c23f86650cc2335c5fd8c2714c21a2c0bc874c94570d8451586e48d8b18243624e998d862f2c74c8854934b26946464ae7941220a410f8ae69d3b18ec74f4b159052282458a4e8d81ca3b62303c07b0c0e0a7a590c5b31641178630685e08efb04e407b83050fe21fec50287a70e6238ac1a3832f02b6056472582d3016202543be827a9563086c176833115620b02617c5411ce92ff636783610fea05d40bb8bfc9817302c617451b8fca146a653cca710990ea61d489249cf7271c4ea861d11d92c6622e84cb000e3d0a30ec84d1d1a219a061c4270a022c34061402785a2009c3fa83610e0618740fd80cb182503261688027072e015470e87f50e0603240fc8c14960b251419547c79d42183473d8acb04660f0a3c9c1391dc909461288203107906f62ab84f7160a2c6424581bd098d19261ed82b10f261f1a221c443002a002c00983c1078a131a227c6490582113c2e7427b84f63a72147c2f1051d328e3678ca28513086c1444f53823a0fb42674f51860a11327a7c06103ae05727a6c0ef1bd110e61868395087134fe27e85031a7d3d2e40b8a3a9e932ae44fa4f3d86621e945078ed09e2b27d46d7c9e91e7932e678a8dae958314e436185770932029409c8ac117e20e7c1ce81d7100e1ffc3a087b313e632e407a8d909e8f074c5e34ee98db63ba25a9cb530dc53d162408cce9e8700c40b642c387d60b0c1514f4185e20ba45304f3f89aa281a745c6a91d153cf642d8d7c8fdb1f143f645218db61a9a0dec59d037a148279dc57709b93ce61cd8361035e1c1279bc30714353cd63048b3a9b5f03c46f44b29802216ec6d7483389fa0f7c4198b288733216c44542d187320d7c16887029e670cc4415868d0add3cc642f881b14753cbe5598ed09d831a5c2ab84c6827f136426b813f008d355e1768ec0971f0c145d342cb8e021c1c1658d568aff15fc6b441db8932139c18280f71e0e308c3318b8f035202c42a381da9e5b1c2c4934ae78c8e2b9a795c24d04720f12794c14302d53c9e5678239049a0f0a792c11909f605c2791c203040a0d4a0d9c1b310a53c8611182909a7b11f42428d3c819b03345114d6f897a35ba78fc26b16961a8c2f64189834a06242d04ea78c9a3a9a78ec63b1379187e508875a8b5f13ac0ac42ad8e82298438b86c91b3a18cc2d782ad0c3e215278dc63b1b253c6657c8eff94222832682c0ed1a0938ee231865a90cb219419680e51dfd172e71d89f4895f14dc29584af0b95298e09c8a629e2f1b8c342856e8a4314842c24f158ea627cc5d8c0f117613c4e4e28999075e241a788c229166d251618283071289349e3648d269e1f24fc61189569e1b0c1c5c74f0b893612ca760c5f7043e0a22725c1a91c9536466c8830f1d821dd2784c98b115626cc601844514c13c1e07b8ed309ce38ee09c8e3a9e0b1e7412b8bf09e073774493462b8c4218ac1634ec183fe0d1a234c54308d11b1e3638ec09897312c36189b68b970d642e54919862624621f7c3ef0bb5349e1838d2714193c0611383329dff27f44328215065532862988ca09dfb03f41994efb801a00144114ef98a5228ee2758a3a9b4f08346d34ef7821a3a02585c7691d02178441040a5827213ac2bb80a487bf13f43048cf0807700ec26383df161533c61f18429084602fc03e802f005a33c251eca3d10253bc66be80ef17b53af644589229a9f1b3c0ba857b0fbe0d82052c0a516aa3af46a74beb8d562fac7784e9b8d3a1b5436b8e9a838303bc0e04ebb9d76236a77ac7091a41047e08f810d10413bce11489629de3182c56f8243198a131408f810d078e1772777c11f021a005a776c4ed09d62662775c6dd0d4d3ba636e8b3c86ef0ddc4924ee7921617ec4ce4ee581de223a71cc5f515ab2a0471c8ad48a2b145424f84d692c7191c4b14e79820e39e2750c3e30c1a2af47508cf09dc73b8451388209c7b208471e89d29dc30fb408b84ce9dbf1a5c2644edd807a0f0274dcb3d098d3a6652282d69caf017472b4037806e06924bac0e112e93a3e08b8cea9c53281c34b8693129d363e11186c30bee337c31d868d16e72dcc5404c7987da093a59fc6ab167d257608a824d067518e64ae86cf18f1037606e863885cb0b9455243459676388a0d3c1a703561a241a24343948a2814332825d068506b65228a05035e06b43ef83448d5b09ac356869b1079054e3568e28808313ac0a9401b8082006a13ac24504e9030635680c09417138c5054b3989c62ce2533c6ad14cd2f9e2fd8be69a7b3a6c74745958cc21652256c5f9095928e62748d8e92bf14b44af491d8d5a24720a9c13702a506fe1ce81be815b0e5c51c401b815a006a1acc3bf06b130de2718d3c8183180406042ff8d5a0bfa533c31f14cd1d8e34c8c368e9f16cc3a74047808e1d8a6a8c4ff1aa12f3634c8bcc935318244d449fb8c02))) (q (q (ReplayFast.packedGroup 6 0xc49f80e501e6274c16589d50fe626fc1fd8577034226bc4c388a704ee07544e683df164a2674773896d090201945a186410c660ab4174852d1b162f2a174c7e113de37d4644878715390ab632085770d860ba41788cad0cde14b463082ad10da073c6e04b4389021b0c3728b5b19c2363442a885d059a14f42968a450fd22fec5f341d58c760752592c2cb13aa05b446781a10aee3d1c575c36d11d90b2e001893f02da233c4e98b43137e0b2c27e838511da03bc1b7896d060e26740d08aeb16492d0e001893f06de25b4183858b9b660e1447642cb93a605b4467870b06de29cc5d0896c82db274c16589bf024a14042648697092e1a940d08a070e1627540b6858b10aa35f4586ca8111da1a0632183811249162e2bb8257148a13645a1884c82db04944e98003127e0b2c4df850109921a5c503870b13aa1b0c52885f3092e133c1e48a27034226bc4c3895702da0c14028841f00622674406848103ee10443e887d3144628246ce888b0eda35a2165c003127e19744ea836f12da0e144768a0b0fe229141658b3f1a82255a165c003127e274c32e89d50e160e144768a0b0336205c29d86bb0a122c8a0d0c4eb119e0b2c0d089cd0c7e18ec492838313a9068627084e9133a04940d042cb89c213a44ce8125059627340d0c1a109c626fa165c4e9133a13844e981250b0e0b2c0ea89d50e161aec2718697099226fa165c60f00f62c340b883fb02da07bc003884883ab16fc001893f121638947228ad4839b120447c8e950aee14fc2c98483039a33dc165868082cb07840b28a9e824b04944e9412b99ee0b2c33d412580060754095812513e207544df812b119e000c3f9893e825707544df8e6f0256242c00181d5137e038449f836f070a0e0c4b688ed124a0c1c505821b157d04ae0ea89bf0cba27542c58979133a07544df8b8b0c1627341e784ef0be612040708ed10fee1f5c208819b102e1fc45228257029a26fc27789af114e15dc74a836f13c635cc095853b12da318c5fa8bce9717162c4bc899d03aa26fc628836f12ae25b41c2857711da117429d8a388b1707542c589be8b5f1b0c5c7458b8e1627540708e9e84c7190c6bf41d583aa16bc2c581d513a6098c4b680e1000624fc08988ed178e1c2c4ea8b8b10c213a43d3899d1b422e8c60b8e451215305e30481e8978f13844e98587167e1abc4ab8397152239ea2c5c1d509c2098c4b689d3000624fc5e38ce912ae13a44ce89791216281c34b8b8113b215dc22e83c9139a3894722858a978f07542d7c4eb119d07562d7899d13a6098c4b680e1000624fc0ea88cf178e27543648a0d13d2216c372875b0c5e26a44e64bc789fa1c2c5398ba19402255a0eac9d30b5e267427e83fb04c625b407085870006261c453811311da030c48586cf03aa275456e870b0be618245038ce9139a39143498b8112ae1bec1e483970c5e389a0eac5770d9e15045c5861d178e3a6442a885f0736075412b8a451036011c630858d1742198460b45af84c625b40708003127e16bc4e68c8d13aa1b2477f875a9b731e9c5064daf8a823a52646c5af13a6000c49f826312da0c1c070838511da2c961fe870b0b6e233c2808e288b6f000c49f81d3065a1e9440d8dbc8b5f12044e9826312da03842d788cf15d623b408e810b101a16dc4f8c38513a916de1fe8003127e0c1c364832d0f4a27a43ec885b0dca09cc31789250b6e08dc4858ee7191a01944f84aeb919e274c0e98aeb13aa15045c5885716812bae46781d30e1615dc6b98813103e2914398845d164a255c6b3890a8b5f274c131896d022623b428085770b5e275474d8a910e161bec50385d1170116be2a08b8b10ae2782131caeb12ae2cfc001893f06de275413188cf01c22a6c096836d11da074c2a080530ea616ba575c003127e0dac492836f13aa190c0708f4884c70dac49280e1000624fc08988ed04c6255c575836f13a92bae74b8c2e84c7045c083880d022623b4070858711522bac131890a95d7000c49f821b066627a442d8c2f13aa274c3858ce884c7098c71b83a115d605140b0809d1bc12c8e74a899c945328a45d148659b5e0caa162c2c5006a09521b1c30706c515fe2bf886501e63c02588c5010d7d070627a806503812a1e1828db294cb0c6c54347e38c86262226ac2ed0fc50d0e1ce834288bb1b3c53240fb896216a46dc400386f624941bf89d506fa23b41b4896d09aa255c1cb8003138e30bc588884c800713544ab836912da3d2c1bd892506fe27541be88ed135e261c4538b23000626fc27d845c80070e5c32186c9061a151c24c8afb108a31745768a2b16be21542be817701f606ec3fa89190556000c4f783d50b612c8e7a581f306fe27541bd89250c860da44b686c909aa255c2708b23137e139457689d3133a15c43878461148216942f9890b08f6333a591c4e11e9611764e981f31e4a0464387846116461a6434b833b099600f42ea841f08b93d2e1bf89d506d225b41bd892509aa255c1cb8643119e0c34540873310a9015e02b802a9e871404772c65d137d3b667978c189d431b5c36a8af09d3f1b0c5be4d4f8b5a096c154820099af028c1804c498a7620b25f5c9c71892074c29d8bbb83363d2a581c105177513564e984d5138e2c0c6bd89be960713544e386ab0e1e1aec581837d11d92c0e26a89c709c2) (ReplayFast.packedGroup 6 0x27d4361861f139905b6046890b00a6271c520818906da25b40b689bf09f2348439286970c1629620b6c08d1216233c02989c714822674001893f01ee31b43d28a0f02da3b444e6416d8312000c6b3826312ad04ce0018ea5127d023613b812f13aa014c4e38133011a2cfc595816c811b07744df8003127e04bc4ea8189011a255c4fa89e910b6233c02989af130e1b0c64b86c71b3a1d943b881da83bb000c49f812f13aa0624046895713ea27a442d813304ee20cc44589cc826706240468003127e233c02989c7133a019409989bf1af6255c4fa87a50eb20772099c8cf133a01940c4808d04ee000c49f812f13aa26bc4c388a709e63b9c0998957060a27d45c2879d0f4a1e8c4f486c3148a1d64395885b192e1b1c0d5815b1b3a04c47a08e5d0fc104ce001893f119e13cc0328189011a04bc4ea8053135e261c4538b3f04ea151c29885430d86218c3a98867164e056c0d5812d02662a6c4b68c6d17ea1e944f4876f141e216c1788abb1b3a0f441744275825e27544678003171a24fa0eec1dd119d077e2798b8c83bb26d45cd418980a61c3c4e3408d919e000c49f80f7137e038402989c701de23b42ac84f90992129425186970d4a29dc44e84cf11521adc0ee820d0436391436289250ba20fa47a98b3d101a0ddc1598bdd0c5a0b8c0ef85a70312023424941dd919e000c49f80f7137e038402989c701de23b42ac84f909921a5c35b8497099e07b46bd85a70b42255c20e8571060a04e44da832b1a721362097c053138e233c001893f025e26fc6bd895706de25b40ee869714ae04e41cb80e1111d077602989c7025e3bd44df412f80a6271c384812f0a0629cc4ab8a411216233c001893f01ee26bc45384e709320dbc4b688fd13e904be467899d09e6000c49f80f7135e261c45381dd121601941b7896d09320c1c3678f0d18da2e143ce87a5070a06ec507838311da2aec38e89250a6607440c783d1025e0d8a0eec8cf000607744ab836f12da098e1cb8f0e83bb014c4e38709119e000c49f80f71ace0dbc4e6896d1da20c1c31a41d5800624fc492863f15d104961b7896c81f7205474a40a78e161aea029c1250a52014c46780a71216274c07d81dd12ae2cfc13a89d503aa273415682f30d7a18244ce848104c60dac49242f380a6233c4e982751e862752156c5f316763b9a13ac36f01f50776001893f060a03ec1b781250a5227543d080a7000624fc4858a1d124a0dac07dc0a7000624fc4b6830701f62754092852915f221843d3832b041a217c40d8f1901c207544e689d303ba1b1459141dd81f63b944ea40fb800624fc4b6830713a6014c467870b01f6255c67481dc81f7000c49f896d060e03ec0eec58b137d03ee4e98053119e000c49f870b060e04942948b11070615dc492845d10de21b43d3881b14363a544e686091339030e36780c8814f029c4e9402786561b3c01340a7818626fc07d89cd014e275402988cf024a14a4385897909c612644ce83cf0343231c25840c38186274a0a7ca1b045218fc5f140c380a6233c05389d5024a03ec4e685290b0e000c49f870b018633a41c1899d12ae249474a83051b8a286a07dc0a713aa014c46780fb13a61c2c3058b1081f7274c00180a713aa014c46781250a5224fc385860b12f2356c6b3899d0d2a255c13a8e95060a24c46d3881e814f014c46781250a52161c001893f0dc206844b68f1901c2029c0a789bf0ad203ec4e9899d0c1601ec2848ccd07f62c020a7c1a112da04942948af910be206c029814f119d03ee0538003127e06844b681250a522be443087a7153a083442d819b0d920c1c27789d30c16126407d8844814f049429481a112da1b2402988cf139a274c0ee84e10a0214244df80a7133907764548587024a014c46786e1000624fc29481a112da3c640708af910c21e9c54e820d060e273450d892513a607744ce885f10362c4c09241dd80f631c4061817105e607742b441a18b0e014c46781a113a6030c77241a1933a12041b581250a52249432186ed10be206c02988cf029e26fc2778b98829f274c09285290b0e2c8c061c60f1c06030a029c4eb024a14a402982ad13aa2f2c42a885f04ae206c0d081d7039e053c33783fd0aee3cec74c80468cdf04942948b2283433be40924053834204942948003127e274c38589d500a63c645e5875312da21843d389f512ae2cfc54d812d02b2074c57545b7890e0bc4341456590be20bc78b42cb941e2da2156c003127e03bc07b82ac834315944df89d309d604940d089d50ac2154457882cb11da074c001893f01de172c4ab836f14e625b469f83070b6e26722b2c2cb11da161c5f542cb834227c2156c9bf0aca23b20d0c003127e1fcc4df81250a52274c0d0899d055a23b407781d300a620545a042ad800624fc3f989bf13a606844ce85871dda04942948987114e0e0449286430cde1bb20d0c4fd0d7e183c304816d83aa2732092c2cb13aa274c3618003127e05b446781a1130e229c3f989bf07f6049448581d5055a27341ef8b25133a25b403283071e3228345c2853d0a5a1e740eb81cf148a3ad2092c2cb13aa05b446781a1000624fc4e981250fe615dc7a388ed137e1b0c4c388a70d021b94337899d09fa3b7c6d0466f8d8621545228c6110be206c2bb8e951ae614f429681d7039e33da156c16d119e)) (q (ReplayFast.packedGroup 6 0x345668017090215dc27481fb0a0220fc1e78e1109322b0c3f78539070622c20fdc00f000a0034456804b00922b3400b816f014e079c458880b0d8618ec2a08d8c83bb028421b8669009e01340edc5eb00050756027804d0be617ac45441bd8be622b4027804d0bf222a445286a91a29049e0c9815c8207079c024800f0096040c0b3412587ee30c412f40bd83ae3aca046c0f31a11014e31d86788067221c01988ad017a049402986cf011a220c1838887009a003c002804b001a1c2c6bd86bb002e0d4427084fd072215dc0cc889310de21b43d387b510360d846b981bd031a049a0dec32d1105068e385816d9a46000a092c08d1106014c183800f001a001441f80bd024a21cc0b688ac8313038407e816703ce202a0b6c04b0092003c002800d159a005c6d98127870a202a092c88700960134046888300a6003c0068005107e0d441c883570d461b3c027816c817b014c458808d11061b24443804f009a012400780050096003405e86a30d4a0d441c888ad024a049c41f865d11422b3477d816d82da1c0c32f817d8be2000a0b6c86f0f4e31b2093c887009601341a8839100a60c1c3648049111a225c0078005001a35ec00b861d033215dc405886f10ce21b458387b514121fac40d8efb06c21b9437384eb0a2e114430c852909b2132425084fd02fa2b6c4494125910e012c02683510722014c44186c90142027c04b800f000a00340708125151a35ec00b81991b7221ba092c0e100920014025800d09562df40938acd114102f66d18886811b221c002881d1b45014e44380a1013e025c026804b13f20c7402983a106b5014e44380338d5622b2016ca0f096d000e0468053138e000c49f802d006626fc05e80e113a611841c185f3093224940b6890b024a086c3ce87a50f46095c507872b03122734304899d05da139414884b500a2100c76b8acc831300b4001893f13a6023402989c70e1a3b344ab816d121600cc1c18925024a1e8c3f489f70e56086c23085f3017a03844df82631662267417681d50c7e0a4434183c900a238ba0b6c02d13a60e0c4928053011a271c05e80e1006626fc001893f1daa07744e682291db102f6001893f006626fc0168053138e02f42af88ed01fa1c34131808d03e6274c766816b12ae04b41b7896d072e223a05ec053138e00b43868263011a07cc53e89d308c21aec0b884210d2602fc37d845b092500ce02989c7005a1c34131808d0aae00cc2648697017900ce02989c704c600b4386808d03e6155c2d0857107062494001893f01c200cc2828ea102da27341b7822912da0c1c198879d148a11744ab8d7b13a500ce046811700a6271c131802d03e6155c53e8189006611844e94189805a014c4e3870d04c6023476080bd940e274a019c053138e1c3422b8ea1135a0fc2016c263011a014c4e38003127e261c45389d5005a26fc4e981891af6281c4ab869719fe0c1436188ed006607740ed8d53139a2c643ad80e1020e2154430880d037629143d381f7066236b4116892506d625b41cb8bf519460d841af866102ee304a019c003127e014c4e3802d137e274c6bd8957060a02340c48a070d2e11844ea826303e6242c01981710992132c0188529083e1c84040821b075100ce02989c7011a00b44df89d30312281c67f88ed13aa1b0c6bd895708c2000c49f826303e6261c45380e113ea1e744f48a4510b62f2c54089610a5215242d385a11702107422b8571173e1c041cf8617092602ac348402d93a6000c49f89d5011a014c4e384610be600b423d80bd12da1b240d1803305ce2d6c3218925037a0e044ab8b8f11d9068e57d8b0c8067014c4e3808d03e606241db8391017a25b43648003127e0c1c23d84610be612ac1318987114e21544308a0503761e9c1b0835f054a068c492838111da03f40bb8ba3041a07ec1398acd02e2034c094801900660b1c3178ce116b60b3460a4273800624fc13180bd12da215450288610f4e1b240d18925070223b407e808d00a6271c230842117b226720d1c391000624fc0468053138e07cc45481a301c205ac0b8812d017e25f442989568347000c49f8e091746273410d81dd121502f60468053138e11840c48003127e07cc1b6836b11da24942a380bd076e1b0c1d08b8f12ad02f623d85f305ce2d62016c9d5011a014c4e38461031212ac13181f30b4e1694294857104ea00b41b581a3076e09cc14b80bd19ad068e1c88cae805b09d40c48053138e02340f982630b4e169428e85710a5227544b68af910aa218452287a7005a05ac0e281a317820eda0d1c96d000624fc45482f5013a2494587890a805b25b4046818900a6271c0f98003127e038401681a3174604a44f5856d071e0834008846308ca0ab417c80bd121602045b58e44855b0edc16f82c684eb014c4e3808d03e6098c0c485a5159a0714139c18900a6271c04681f304c62b842d34263811a014c4e3850713a50496001893f161e04920eec08d00a6271c0c4850714dd076e046818912f106f60468053138e0624766416d80a6271c4f6864b0aae023427d81bd13b2128c578408d811a274a099c6c904e504be4ba8410811b233c001893f025e27540c4808d121605b447680ef03b626fc2a381330ff6066c3d3885b183a3b4c34489570dd6359c72341db800624fc02989c709f235ec39289570c16) (ReplayFast.packedGroup 6 0x2e74428484988b62cfc18f86a6902309640be428985da0a223e3c9cb0e161f1c4e589bb05e62124465884b13320dbc02c8811110f0ba4628484b87fa05b47894849938a0dbc02c8307106626641c18385124223a411480fd1e7920ce2848844904737fc744481192a620161cb8c228f8f272c69987c717920e0c49088051022232c2288d5b120e20cc4cc806504360e1447480ef05da17ec6218e5e902314045038b111d3626b45c04805938a3ab41c1892106de016422885e9140e266446580651e6e1e8c39582ed11c11f1e36a8383070a248447485e91332201437d864b138a05b44838451140e232c07780650f8d20164cc8451070624841c288e9140e232c077816d120e01943e389c50c96141422b84c30bd91f1e11483330f461cac2fc82ed1e411ef6114863b157219ee3fe88ca8b7309b42b48bb906a5012632f80488aff00e409045119682345c5fc447781de3c521adc5770b0e029409c839d073e137426c80bd008e125c1fe8511098d059659f835a800b00140b2443f800a3cfa21ec0051e5510ce0028edc884b00143e343f3800a11da17fc00505fd078600281e082a700140a940c1800a03021f8c00518ed0276002809c878f00146fc4367800a0d9a1e2c00519e90f0600285b885bf001452542ad800a212a13ac0050781099e00283c684c7001421e41dd800a2bd20eac005087d06f600283c48357001421941a1800a25f20c4c00504cd040e0028a888153001405440a185ea115c2ee409f84ca076a04bc57b0356163a027c4fd0995013635a85f0809703bc68d404985da19ea01fc0ef13e900ce361857e801f14e42fa83cf0c7609d4343868b16a5001600288ad0142013c02681fb08a200362f38603075100160ee88ad012e013c024800f000a003402580330f7a13f417488488067003c006800503ba005c0c488250902040c025809f100a06f401988ad111a225c01f86c30aee11441568a070c76208c6c68a4902720294296853d0cc219943a4839f14c106260818033001e0034002804b115a077400b8451140e208c50081548207003c0068005115a040c38588248207012c04f8005001e003440281bd07fa22b40ee801703aa013c02684810d8615dc22882df055a0fc431d8d8d0a52292432f81db02fa1ad4547409f801e001400681dd09d2005a025c005001e0034050809f012e2a3402581030f7a22b40078005001a1c2c41286c3001e001400681dd002e14e4277849904760ab2081c0970142027c546800f000a00340ee8017115a00cc4468897007e1c2c41281030a122b04411410383aa077404b8495115a013c0248005109218246db404b801e0014006842510462014156800f000a003404b80a1013e2a3413187bd0096040c408404b806601240078005009600340c48e351da1040e007800d000a12641e781dd002e13bc1938103101614ec0d04263915a075400285091532098c30483f2884b003c002800d0066025c050809f151a077400b888d112e00fc6808ac110160e14412426383ba075404b804f0092125421241dd915a00cc050809f012e003c002800d110e138427c85030a0e2a343de88230272126413181dd1009221e456870f04a3114435d400384a2000a441ce8b000521ee59080028c0f181c00148739652000a431cf270005214e78f8002876b0ed400148459822000a172c2e500051ab63568002907b2d2c001481d9bb6000a406cec3000511de23b80028ff73aa4001429d853a000a3f7ce4f00051f3e57780028f43334c001477199f2000a39dc73b00050e9e1d380028b13162400147639aaa000a17fc2ff00051d3e53380028e4b2f3400146b3923a000a354c76300051a4672680028d0327ec001466f9a8e000a0a9c1530005030606080028ccf1d3c0014635907a000a30fc7cf0005109e21380028c2f22540014605954a000a301cda500050d9e1b380028c03372c00145ff9292000a2fecbc3000505fe0bf8002833f067c00145f19552000a2f6cac5000517ae6ba80028bd31acc00145e79b2e000a2f2cc850005178e61e80028b77335400145b99112000a2d9cc5f0005162e64880028adb2d140014569994a000a0cec19d0005147655780028a2f2b3c001450594e2000a137c26f000509a6134800289271794001426584ca000a136c26d000511962f1800288c3199c001445b8b76000a135c26b0005115e2fe800288a31aa400144218c02000a20ec5ff00050fee2f48002875317b400143778bce000a1b1c5b900050bd62d9800285e7295400142ad85be22920eec065055a22941e783af1106334407881dc85d3180c00142df800622b4027804d0d523762156c3fd115a00cc19e804f04ee3a1445442979d0a000a13ac3cf09de14e411d8273926e12c20eac1d510f610dc45680a1009e01343348d971151098e456870f02da22b20fdc605000507761be880a83ab10dc45680a1001e19a40ee88a90d52180c2fe8893114a07ec77d826309da2d440ea4263915a22a43018893001e17f445281fb1df6019401986a9009e01342f886a304ee001400684e10d6a0754690883f02720f3c1d7849919a2220c0708de506750756019800f115207ec77d81d50142027c04b888d112e00fc002800d002e120409c8577140202944fc839f06de22c431d8dbf0e9237220fdc8ad0d52012400780050096))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29441e488cb00ca276c146867704b2102c1fa83a8829f27241ed89070df22a7410680170d920c1c66f89c50a2e0bd40a7845108ae3a9c1fc85f08c0f2fbc6fa80ff1d45005e00b85538aa625a200bc9c913761be4364814f0576005c49d8307174e3322024cb75009117f639d8e1f0bc9171e2fe85e6832f1fdc3428196896f03f45ec43db896e23a437c855312d21b241ed893b060e2e9c4dd85c710c21e9c50680ef16de232a2e3c6f90aa625a40a789e7111618bc4e28573847e21ea2a9c36b029d12de1c0814e873327a41cc40c9860e1b2457c8f190e42215450281bb148a0322226c119067510161908e60829f053c1ffc93b07b7005c4e44373967e37521b8c31904620cea19cc44707b61fb4244433584ca181a18bc60d162d0bf618a8a9f1ac607840d08b7f02cd053e0a789c883cb2ab403d8152829f053c0f289530d560bf44e2830b9e6a179470f85010e750bf649081e512a6053c17e89990bea08a437c86430d561b0c5408ce310b621744dd882b0fd229442138ae9120e0fe43f1840510210bf628486ab05cb0ba435e414f83ca1be44908643029e0b944cc82fd138a08a471c42fd85ca266437c86431392232c17e860b120e086c17689db0f0607ac5048c5914390bf64e48adf12a50b964a989c90d560b9455389c485cb254c11486f90c862b542fb890704d638dc226830712d1053e49089c905ca053c4cc860905fa27120a7c14f08ae27120a7c3fd0be60c2c0a786f90c8615ca172c92113920b944e282fd06160bf44cc86f90c8615cc2fa814e861726642fa82290df2190c72042fd8df213f43de89ba85cb138437c89210c862724465897f113e16fc17283fd09fa26ec07b84990d862a045af886110b6150c3d3819b0cf62aec1068227042a0f7450c87c10fca0c2c38942e5939224840f2895305ea266437c86430d560fe440e83770752241c32f825905da17ec4c08288848f079c1db41e5860a1be4490864303ca272412389c51572286a123c6f90c860c1412382c395720caa123c8cb0df2190c182820d0436241c3058a8110aa218450287a7065a307407080ef13761b14474855317da0b6a0f2c9c90df2248432181e5120e2ae45d741e5924207944e28235884e080e2f28e1f0a121cea0f2c229084e26ec37c86050a121b0c671899882af0bd43534111828a302a024c7270661005e0ab88cb0df2005c18c84511106116c08889bb02321404215843f0676241c4e28e23046a080c31d892107f22b9c0be8839009104460ab88cb1106005c00484ab0222271411c85fe82231be40ab88cb1106266400b83190c760f3c2fa81e510b6066c4158b370b8e0834345833b01c204446b884b683cb1be417286ec802f055c465824715fe005c0f28115198a1a6435186f90dc20cd44cc8317138a10fc16185e51c3e0a5a161c60b00de0bf41fc887b05860dda19ac1571106232a18bc1571196091c57f801703ca1a6408a8cc500320c5c35d837b0766248419a817100de241a18bc5f50df218ec0ab88cb048e2bfc00b81e5062e016436484e10a0226ec1e787610a8e0df4474424782ae232c37c820d07fe271431d88831332091c21386051376138459b83cf19c620bc4158687141e216c25882e586e635c2123c2e507fe27140ab88cb1106266448383710032091c490833585da254c2fa86f90c76227c4bf89a70d862a046728b5b10aa0da41be868d0b5a12140dd805911d20e5c5fe42e582ae232c441899907fe271419a8339041a1be41728371005e1b0c67183c103de39444dd437182ae232c441899907fe271419c820d0df2094c00b837100b21b2467189bb0a02129473f43ff8486093400b81571196114444185e505e610fc70f829702860eb4521415782ae26ec1bd89210df20df447486c30637190c08d419793ee3a7208dc54702362ec20cac5471c01055e0ab837b1241055e0ab8605120e114435e82ed06362714174899900ca1be42f98ae70f0623820abc31b138a1be427e899907f2224c0ca815702da1fbc77783ad06d20cec1bd85f5107a0164106892112a6258c09c85a91119055e1bd890712420bb44908451032a0c6c4e289070df2191c27e89990bf2224c1fc84e102ae116c44b83770f0a197c7094195912613f41fc899909c2114437c831b138a05342f981fb120e18ec032815708b61d3c4a9813906f6248417688e10f021e0c3c28a0504ae20a441d8c390d1a1a2c1a384db04b205f432f821f0b9e0ffc33e4157920e0c6c4e28eef0676379419d820d00ca1be431d897f134e0064123892105da0da41be805911d2225c3c187890f2a20a458a8759184a0afc1608c7b032e06541538c7302ad225e03288e090230bb431d8ae7196633943c1865f0b52204414548938df20c6c4e28315062e254c02c81390c761be402a8d870f5522364a984510636271437c83a904b2222c5558c9e8637179427e83f908a2115c17a837705e6224c44a86a7062a0c6c565888c912b129421e8a5a91271144314804c911b0bd422b845109fa0fe43d085bb01420c64262833a86370c6418d801690c7218c08683f28df3272c37c8c049113087c60c48519a522cda3e3c31512b91be63e389c8898324645fe44bb8df20eda0c4c6a50d2e12ec260885102e201d40d0818890a31a5c35281e103de0e8c0c4442589fe1092425c39d0cca) (ReplayFast.packedGroup 6 0xc1c07e83310f3a1e8c0dd8057072e13744ac405780a622ac4c5836106be24640ba8179054e0aac78489ef01060f4402b45d387c2373a26ec3f910390fae36a86d70056174c327801307d630ec5a48e8087d700ac34986d70daa193c00580150ca21bbc193824f1ab628fa015c02b0de615b2015c6d9016a00ac1cb895907221c6434d86d7147e177c1f0899f07d619ec486812113821374349869f070a23bc1c180fd124e148c468867d86aa050c71e402b8e321a6c36b8a3f0bbe0f844cf83c9088a1374090867b121a270436c80b50d82014c455898b060e0e141c188ef124e03f410d83310f3a1e8c0dd836106be24640bc8177055627bc042805d005519ee36b86930b1228fc43d467789e603f4240853b15a231222c4c70b1ab513761bf86d70d3630ec4a084570bb511ce4b380fd11b9048636b86d50d362cf423986d50dae2cf434e85890cf6158426686770242043611c810d0355048626e8121128119de22b86768cf71b5436b84dd02420dfc60f46778daa1b5c59e86930d36176437786b9147d162636b86d50d3a00e400585610999137636a86d7167a1a6c21086f30bb111ce37985de824311cc36a86d7167a0c9c26e867b08ae19dc0904473870a1b5436b8b3d064e11cc2c484dc88e71b5436b8b3d0d3611cc472864f0bb2162622b88ee88e71b5436b8b3d0d361a7423984cd0d2616242ec85dd0c9e1bbc7298d5b1899162636a86d7167a1a7423984cd0d36115c2c48a3f0bbd16261198c4c82430c9c0c585890aae048427d8e9a8b13234436c80b50daa1b5c59e869d0d36259451f8e9b099a177c0b180e11cf208342c4833312b21e745228d408cef062c193814d024219dc48641218daa1b5c59e869d0d36155c26689950242193c2ef80390706093a33bc6d50dae2cf434d81d30cee177c10681c08cf7115c62946778dae28fa291c2ed043634c472f44dd8dae1b5434d85d90bba193c3288471802a2ed2237c5230a4a1a9a236c81b1681014e02989b288d7078c05443ab862a1084121883d04d60eac14d442384862bfa029c4231326014c4d184e500a6268c33e89b70d863b3a211c053134619f44db846f08e211ac21187270a721b0c2718a6c88470ba402989a3093219f44db846f08e211b440684e10d862cca029c9b308a222344c989b3084619f44db8677118a014c35c867b09ba1e1c48044dd918a26cc33e84dd136d014e33b88c5084622344c984e9136619f44db847108da11ac2f981fb1202019420784570faa26ac41d80528cef108c446899309d226cc33b893508de11b423585010232294421f85f31126125c5c98a210ff1224e08c8501163239fc662488d9366204627e82e588a20b92211c4230e4f1c3c4d944238cfa26dc21189ab136613e440685f30c7619f439389b6901b1afc4d9442983e605aa211c42313650a7e132829e87e710741f9442389f214121f9c4f710c60f8c28b83f30852108c121824d023237b23f6c41d05ea1cba33ec67d06fe24d23dec70b08ae1ae2095cc930255159631d85648ec31b2451542d18d9e0b423afc6cf1e71069e0d481a6895b19f42564217842e353a388c4f51e9d169631f8f108b0f161c388450b8b0e142a287c5870a1d15ae2c3856a8acf161c2b344958b0e1252248c5870921160e2c38582802f169400b459f8b3e005a2d1c5a3002d16862d080168b3b167400b45a78b4e005a0f8c1f1002d07d60fa801683c7078c00b454f8a9e005a2a6c54d002d07ce0f980168b2f165c00b448d891a005a2ccc599002d123e24780168abb157400b455b8ab6005a245c48b002d15662ac80168abf157c00b44fb89f6005a2abc557002d141e28380168e1f1c3c00b44f989f2005a0f6c1ed002d1c2638480168e1b1c3400b44f789ee005a37cc64b0e5d1b1632785b28cfb19dc4d9467b88de11c436246778df2231433e890108da1d8433d80170e1626dc33b85f305d2115c4c989ab0c762fe43af8c928cef1be446287610cf61c2c4db86771346005c33e890108a211bc23881e913261b143c3c46d17f119de33d8677002d1d8622887610d71140e28180168ec319f448082f31356088c37c88c508a211bc23682e913260ebc4d18d21002e3bb45fc87d10fb6095c3d384d70d1e0caa37cc45108de11b42358761136e2d1c2f982e908ae1c2c05389931356281c27086f913451d8633e8901061626ac31d85f70e4f11bc238846b0d862922185c45106151c4e79a8a510bf91be624c8c5a8cfb11440fd867d168e26da33ec6f9118a05b426ec6e10cf6005c26e89a30cef13c433e44dd8cf607ec228846f08da07a47018eed0cee13740968139129a09ac1ab86a3075119de51a86768cfb19ec33e80168df31144237846d08d6109c4d187131356362440684e10df11c4e0b6842713461b8433d80170a721b0c6258dbb10cd1be600b853909321fe2362c7d1148a350a33ec46f08e211ac29c86c314d919ee38789b28cef21a462545538f0e0a2220cc5e907f1104e18183070d4e1b7405a440b86ee17c431085ec87ff392c68843db8832104c26543b588a21ae20a7c3970769040e1f184ff0205048600880090241005e1ff85530df2005c1ed89070d920c1c66f89c5029e1e943d189e90fb21cac42d86e70dca14a431789c9135226641ed89070bf618bc00b82f50ada114422b820d0bda)) (q (ReplayFast.packedGroup 6 0xa56556899f09da02d4367809b08420be414a80bb054218d41b182b9058e18bc1c1838113ae19544778db1018a2702150c62b0cd101e617c8b3f04d61aa4150835303420e8c03c83f90752180c0ed4255967e2d5c1fc881d04a90bf6001890c848f193c325801284830fe40be423182f205d439141e580de35da0c4c65d11e105863618be082a707cc27d817081831c3c35d407580f62a5c0b7406d8cba00d673c89c0800709ac17f80030ff60a640378075000b294c1e0400385fe000c03a82950d520f02001c26b167e001404d800305fa08c41208162800700140f7809b018209ac59f816106ae050c01a822f08b6000c32f866908821884314806d0312054c0fd85f301820dcc0f2838f022605c427d89cf048e0b1644589d6848f275c42e87e90c7619e4240899e847b250405a89d71c62211a0c4c83d167e1d8c0c48dd080db12a4424403584d6058459f8357028600140f7809b02a607ec060820d05fe0dcc0f2843302c600e401a823d00da05c41238669086e11042488b1b09f6165c0d289cf1282267c4e0892711de099e07e8ed8848f07bc0b8815303f603041358b3f03ca1ab431a85a906c6091c32c84910b32165c37d815303f617cc06089cf13ae18ec5b942478d42116424684cd0a15058e0ea82670cd218d20b0c31f06421a8c00281ef013609ac59f863502c20d343348167007207520b0cb3f0d4609ac31a8321063e10cc00281ef0136054c0fd80c105fe07943488ae3058a2eb40b0817100720754334416182c61664285849108b22162002c15303f6030410682ff06e609ac59f81e50782068435186a506420c7c34884330c6a197c0b080051c7a267c05a89cf00721b3c0b8824713ae161c67184fb138112ee4458943125216944e142478e1a12ec42c850a800b054c0fd837303ca07cc0f3800482c31a440a981fb05fe0dcc0f283b7048e07cc002c161000a132c67988ef133e02d44e086cf0aee14ec2408a6c817f133c6f180bf02e106f625281bc87cb12941f281bc835702c40d5498d89f6155c5134987952e2f5a3f3cdf50cf509c617a81db06ee09c453d44a1894204f426c458f81721f9c2c746fd948a1b2c65f8c608c37291430d83f718c21f2436587188c371bf430d8a22930322f476488b28c37186c3e1c3f70f861b024bfcbf10a72234a4bec36919dd25e617a84211596027c131497589fe27624b6c38511b10c5e1228316817302e42c7496984b20d046a281da92cf0bd42ed495d839a1f9c6b9495780f613fc0b8495385560a9c39140b9817216324a6c37d11b524ee323893a86e709ac1b9494987f2076a2b2c4f10a7203dc5b08689157e2da2165c4f10a7203dc111863b0aca0b2c5b0493f844a30a249dc22915a924de22b82f507f50a3e02f828e85fb04140a182fc926b155c37d47cf8a5a1c8a19cc7e913ee173c19c8682818303040a187ce8b3b15c423d859c924b233c28182968a6b2704179853492430da44b3491d8ab61bea29ac53506fe270a449c60f0e9b140c35f4535938226f41bd891f113625ec1b4896702662154430885b0f3620ac75880af948a06ec361863f043e0bb42fb8ccf19ca381c6588c7b089e173c676868d0d1602bc5fa80250ebe33dc3968893121614d437f874c921705dc0bc888c920f0fe41bb49018492162a0e2c1c50b41078e0f181f5015123f66a4837691d31b2450a40238d9218fc11488471b2a29d4011847d090a1cb2472cbbd11fa23a447248fd8c1231444a888ed9192074c5de85cb89d6172a474ce6d1a69239630488c903a61d4c40a88e512a2314469a8541147523967a688c8919f140c1fc40cd885e22342d880cc8223026408848cb823239fc0b88ddf16f5231e251854d13b11b4610d82ed0da123160778522916307142c246d193b61b445fc48ad862a2cfc35348a993fa19ea1c9c307065a1e74502839506522d547838663072602c439f48a78932139425948a587f21cea02bc0fd00ad228601584c18e160bca029c0530981073602981cc8067014c019489f80a62b02103c053040d1df6029877c912f014c7a0443980a610e2449c05317f9152e029854a895f014c257488d80a627ba406c0531cad1fe60298eb88037014c00d435980a60d623f3c053179d171602985c48fc3014c68e438980a60e223c3c0531b911dbe0298d128ecb014c4ff474580a63022396c0530e59186602986188e83014c639473f80a61dba39ac05313191ca60298c7e8e4f014c39f472380a6298213fc05304fd1c560298714885f014c217471980a61d9237ac0530fcd1bce02987228de3014c3a246ef80a61d0204ac05301291b6602988fc8d83014c3f0467b80a61ca21f5c05316c906ae0298734824338cc4e0405786621e945078a0a805706ac13b812106fe0fac015820d0dae1b5436c86c1070a0e0c2388445016a2704493894111de0c1c07e83310f3a1e8c0dd867b12b20e5c2d98361133e05dc02b467b82420dfc4a086d9016a0c1c015820d070a23bc4e080fd06621e945078383124e1b5436b81ab04ee11c437a86f107d61a7c2d9899f0cf6148c468467b878207bc5058099091a16142d1447386560ccc1838472835706ac48645d3800e004412741ab86fe1c641c18385088a04841f5802b041a1b5c36a86d90d821a6c12282330356031c2e980b51382249c4a088ef133e) (ReplayFast.packedGroup 6 0x13d42408f1b1682364c49188170c5e1f540bf84570bda23cc1e485fb1a190bee408892685ef0b24494865d05710b2e17b891b124e0b2c49186090d7e13f41db891e85970bdc48d892705960bec10182c9125218ec361811a85970bdc48d892705960bee2f4891e85970b24494863b05f623cc15c8203059637c21dbc2c912520ae41018927122e21f444f8c5485f70bdc48d82c912520ae410189270c1e1afc27e891f09320bec46b836d122a1b246f880f712050bee16489290572080c4938cb918a90bde49382f702da23ca17bc927059224a417b881514120bcc75e42f785ee0c9c164892905720bec2a08df085f73a5415c42f785ee244416482ff12510bde179892685ab115c2f642c988520e1446b82030572074c16482d5136223cc49386e105f60bdc62a81c108b10bde17b820301de0ae40e985ca8593249c37082fb05e50ae6493870f05e6249c15c84f9123e0edc494870f059223cc10182c71236248c1d78428871f13e435d42b9924e1c3c539891308d61a4c236838f076e24a41bf82b912210e3e49383b712521c3c539891308d61a4c236820306de0dfc48a8911072e308c48f838f152111b61db8929124e1c3c101893506de247c48a837f072e308c488446b8182249a1c7c64f071d1166174891a876f249c3878251124e1c3c17983b711e6249c1edc70f02d90ede491863b124e140c48d85f509f2247c10183af1be22ec42a380f103362dc442d8d24846b13e435b4203924e0edc3878235116e249c1ed820312450f6e1db82fb124e22dc11a891f001e220c48d43b788da116449383db046a22dc48f846b1226247c2bb836f122a350451c83b688db116449383db046a247c45b86ab0d761384284891b09320bcc74184810aee2b0c235c53b05ed116645b89270a0e0f6c21fc451014d10a61bf891087b722dc49383db0a0e09421edc92707b60bcc49143db925208d448f88b7124e003c1dbc83312350e962a886d70946253a1c7c64b0ba2303c1abc551156d08d645b8235124e0d362288a06846b22dc17d8927046a1b0c387834d1222326c2a083570d5e10fc491875b10be206c4418e9512350d5e2288a50869b140447985e505ff363c49142fb9e5a24a211ac92705f608d449142fb924e0bec48d85090c090bf624c84e30aee178a17dc927084e247c0fd82fb05aa003c49442fb924e141c38786be85ab3cb416442b98dee0ae447982c982da249a15cc923124e1bdc3178917178a0bdc16a87a50f461d6439589f706de245415c88b701de0bec17e85f305d231ec48d806507a6276c14682c905e21d04276815a85fb1e8c4fb8451124621f435b8c5509c217dc2e4868b0db10bee45b87a313ee114443e8ae90b9a1adc62a868b09c21b6215cc45112460ae45748b4685ef0e1446b42d59246285c4898bc5124e3bf4199891f01de33a445b42c78a06211215cc4511066281c741891e815f222c42a886110b61e6c41580ae854b13ec21442a1810a020c14cc30d00a507d61cb82b683871c340e1846b076d070e0fa870d076d058e1c088ee80f313ac2f7407389ce34b2011c90d05fa01e4039899f09ba008c4e7816303862cfc13582990c42188c31a42998cae259432c845f05320d5c6b08a5e8533294c42c80391d8d070e59f826b013a0bdc0e186a317a218d2039c079124e0dcc05a8b3f04d62ab40288c2b107a0d4442989410d460c0c3528a530d5204b431a801900e6367c65d82e70cbe0a6435989ce85330fd44688229053204844e08c8f06610a6611483f5131612ac1ed8bf3085a14a427084f7053211d407783310d9e34ea14cc2290c7e1b246fd86ed01de2184374895f0f36121c23f871480a30e940d0809d1749008e48682fd167e09ac1fe84dd139e058c15c8023062a30d4662402380f2249c1fe84dd06e6234402889d7016a25044e78229060e18fc011405184d6273c4a08229054a0d44096883d0d3e0dcc05a830705421bec1c283b10e1a0a6447781d300a22e22150c9cf128208a41b980b5060e0a8215cc90d05fa0ff426e89cf02c601e44938373167e09ac468820d058e30ac41e8b1d06061a941908a53086600e426682a1816a273c31f82a113ae008e01182d4854314a425586e10572155c23a87a503a611b2011ca45037602d44a089cf0bea18fc45589d7054239046d682d10ebe0bbc0778022858f083448682fd07fa13744e781630bea01e4493863f06e602d459f826b11a20e4436782a506fe275c540896310aa16a45228bb70c690a961b980b5034202ac1c889cf0bea18fc4a0830705420ae4152879c85732504183833101de2b92152c6cf037629141af836105a21d7c3818705054a0aac0b9865f0ae214642938f090daa0d8c31642a1939e250405a83071156262c4eb82a1150208f42d6885501e603940dd8a4513fa0b443af867a82c70bf446889c109e6243403c892706e602d40b18941057203c4162c37d11dd0ae64a08f2f079e17d431f863103360dfc42d82c4852b1e943d18a0f13ee18c20b1c9c1060e08a40908ad70b4901e61b980b5167e09ac46880790842058c0d08c2b107a250418183830702275c71888ef01de284c4f3416386e609ac59f82fb14a60d5c04d8079084217cc17c88d116ae058c61a80db052a0a6415c8aa30c690ae610680b50b520e0c150c9cf13ae38c42e4876713cd))) (q (q (ReplayFast.packedGroup 6 0x85c1e48401067e24f41c4c2f508150d4e2f883498c420dda19fc4510d86085c240863b1b7e292429485410cbe23641bb8dcd1ac90c4610b848109ea0cf4497888104ee17ec0528577061e0e7c49e863b1b7e1d243c3430f88a2115c17b42a38c160be4340823f054600c42ff42798a721b8a11dc765069217341a3422581e23b4210bc92f110224cc2e5821709fa140c45c89390aee0894495889f02722fc44a188070f6601540aa42259266089449e86090b9613f449c84990a06085c45c84e118a229e46a686c30a72066c66584b10c5e0f242f64225844a250c2cb85cb126613f449c84990a0615dc10b88b909c224bc440823b125604e45f888070ffe095c51a87310f6627cc4098869014a203c63080bd05ae0e7c39486610de61c8c1c4848d1e160f646c8423b988208962e5893309fa24e410b88b90a061b0c6554217926614242e540f5890218ec6c98df10fc62b9c41c40e7879e12644f988291da212c46508e9d01ea039c2a1835881a336d46b940378a0e00da012c02509f224e424c85071172138453c894301a2375c3fb816d13ee23d4444849c81a303c44b6402594f216fc4a1803714e622e4495822506de24b41c18025047623d2012c065061a155c2fa892f1102080c1c2863f05da087c46c88e10f021e0c50282170f2a20a4603844f184a0afc16085cf055600941e4890b07d6131c2678439092e03840684225928624e42df803711720e0c101823b11ea01941768df2816f00dc45c85cb047623d4032812f14e624f42fa892b125e220431d80b70cca19841878311044a2e7c27685810afa134c69e84111b0a1f441788a050ff21bba112c63b0bea21bc433886b0f6620a43f48e9d0b9e1a344ef82250e6a09e422c4311927a22e44978881079e24e41e683c90c7601942fa8139067e16042be8bd3112e12143418d9910861ecc12d8b5506221f8219fc6c3173e36a41a9430f816e199449e863b12561b0c2fa88b9125e0e5c37f80b509a60c3c3a887530eae095c4148a090e5631ec371833f0a5216741e483cf1272131c24b851a8b3b24f445c86ff1d3a1a2c28dc4ed09b1134e03285f5044a0f4c7108831105e1e2c3ec8c8b0ce613b4208430f8dfe24f431d86c311720194495830f07920f3c49c835389da04e40ad80e10996133c24b852915421362187c6ff12560e7c3308665127a18ec36188b900ca17d4497888109da04e40ae815b0392134c6c2847b090a11f42d387290e461cfc2ce8529061e127c0c685ad0a3502de49e863b0d8617d449588b9125e22041a987550f0a1eb43ea882b016d134e176840f86d6080a19fc341051e24fc1f540b78bea31ec03284ed0272056c0ae80b716aa315c1a4868d04f2172205bc4ed00ca17d41ce839f0b3a121414782f1016e103c5248411067e276c41b84d30b81167639f8d050cf50d4e361885b107621a437186790e0214a42ce423b82da04be38785cb127a29e401b88b9125e220400789391b7e14a424085f50c0a23d42bb812f039e075c3c3419784da0d4a097c06509ea12046b9881f102e1cc43ea812f146100de49e80370b961aac35d8a790e1e003c49c84810c761af42f983fd0d860fe427485771b1a292429485410cbe289c46c81e7022629dc687817102fa0f040358ebe81b3139424c83cf0962065c11d403784a21c3c2e5893d04a229e40078939090218ec1fe86c309d215dc6c685290a8223640f38d830226036401b84ce8b9b0c3c39445cb85ca24ca2ccc36d11b1165e36781548b0f2504477857b80ae27022aac2750bb914ae1b780b506fe0bd420e85db041a0dbc2a8854f0aaa14ac46d892b12a2251402b452b86fe0bd420e85db041a15442a7855508820c342958e731272270441988ec8a5714ac46c857712822e4441988b88a5734ac02b88b3106623ba290c70f071d142e1c08202818723bc1ed80c306fe23c447586c90eb62154522884d07220e5c46d83151079030e47780c311d513ce31f849c8187030c254c1a311e112761c182028187236431d89e7018621842f985f50f4e238c0bf84511b42236c4738ed3167622ca061c63b13ce21843d38855148a06ec502830711be21d449d8a9d065a030c75d449181de37ba246c52b0961121e3d38829180111de1778a9486b713ac3ce87a504ae1d6440d835a807713f401d447583f62d1a236c63f130a276a235c02312b1053e367814e88b31214341442984d22e5a09ac1cf073e04d21f2ca9703e605c2161c5411059052e252814a836f0bd428b872f041a18bc16141ad89ee231a09ac135035a15ec0db43b78ef619ea17fc0c315390b9e188849c82af22840ab405184d62ab40284261887625841308d9d0d810b2e2d88a2285930f9426742b9967e0d8c29042038596326c17382030572074c16489290a823cc2173c2b9059235f449442cb8596244c16489290572080c48882e708ee235a17dc0e50ec90bde17a83770be21e84310856c85cf0b2c48982b90406280421842cb924e1aac164892905ee247c17d837d12220b2c0f48da10c120bfc47942cb859224a417b891f05f60df448882b9124e1b0c48d84810596248c31d85f51b1e365456a88f305ce08343fd42cb86fa249c16586ab08ae0bd42f28e03009a20741bb866f0c4215b463c85ec85f7249c17b891f059224a415c820311ae15040e982fb1236) (ReplayFast.packedGroup 6 0x2cca1dac5f30e1e0ed21f5c4990d8615dc2718b32805300a41b5c5f7139d0b161cb836b01690a4e24c813916aa139c54941db953a0324296829282c702d4016c397194d00a6140827d0be6096c02282f5005210d4220802d0dc21b0c2fd899f03b60aec321865b0e5e27041f582c502c50fae361898b0a8e2e3c16582b71281076e2f9820306d602d41bd830d0b7e262c4a08a9d036e27a44e0885b093236740ed4381860a21921a0c11b11a10b2e1cb86ed10aa21840dd879b05420b02149c9e910b61e740dd8a05060a1b0c1cb8af913ce015429e8618805b275c014827d04b601142fd899f005a2704165837f1cfa2704289898b05250b2e4eb88a11316011419e870d08020dbc1c1837f0c5e02d41018941070a0c341cb8b0f11de1e7407e81bb05422ac2149c941052603ac07f80fd0e2e23bc3e4837907ee02d459c8a371a810a4e18284990b361e743d282570dfa283c59c871d0f85023e50080b4805b17ec4cf89d708820bd42f981ad0946259455e83e3070613344ba820301c223441ad8e5f070100a6014802d0bf6275c4cf8a3f0fd900b601686c3005209f42fd899f0fda3774101808f02c72504182840a811f1fb41f182f50be62af43708239049a06f408f84cd018a0df42b54029805a262c12d80451382023c29c85fb0aee353424c8e7d033628d425984b1167212840148292811f275c016827d06fe250418283850b0d00b6140827d0be609741f589c10bf61264047894102c6275c38688a1147e17b437d836f079214a42af88ef08e603f401687a482c70c14361840b171e058c10141db8d860c140648a9d0a8614c4165879c811f17cc4cf808f1806185424c898b03b617b448083c904060dfc1b4837d13ae02d4477864315da151c1a084d118b9076e30a898b0be609643178a3f1bba18844eb820303b60fd416283418d86126402285471cea29d442a80890106095c5228bd309be0d04382408f85ea122c1f086c513ae1b0c04789410bda177431784631d020df4477811b11a207cc54b81050b3e22c40b5408f860a2e3c477855d0816080c6ee808e8817190c66e43eb8be617ec4cf83f30fda250451f8305036e275a00ac43507d600542ee42cb885e0b2a17dc5fb132d08de11b820281e70a0c0ad8e0501e60bea00ac2490cb5002e00a800b00260f0a200c52b0df50fae65b8b0a87b3336454e43b1886a0bd44e08a8b0fda2af4251865b1bd608dc01a43819dee250219fc13901ee139c60d43119e9a03bc70c42ad9022268212ac21f0bf20bb4240846c82ff268424083f90fde15dc274817f12b612ac24c873b13a217d41e78ac30a7623c412a882914120df41c084ba84ab14ec47884e90ffe1f4c4f1897f082204b40f38e631ca905fe12a817e851f29345054255800607ec135837d07020a3c35487fb1af220f40288254851f07ec35583b10d71085e1838db2842703dc2bb849909e2029409c8bf1060a1df4194839f1a3e200c51a832f096a1c742e28c6703ae1fa443485c3025506a611f8202826b1c9441e40f58af206a42c940e78aee291412b8c611aba1c1c34486870c36135a06cc0251281034629e8c94816f0c341cb87f4806f0b5c05c86ee804b018438782f3042e0184387816d11ea17ec4978881127a00dc01288b90d8618ec03280b709c213e449c80d902360f3c07385290a8614c446c87ff0fa620e443381ed082211ec24285a30ae2278c09b812a80c303d403088b9042e0ff409a80d10a0224e42fe800f127904d622880f500c222e410b82f3140e24f4007893881eb018445c8217128629e4228816d05e6281c47a893d1272384424e406181ea236410981350d9e03d446c8061127214e414786e31412018449c853901f6085a147c6430a150a3629c84f517f214443e987d5039e282440b883b192e1b8c4f086330b2a15d444b8d1884270e144a14135816a166407ac0611272085c27a848103a614ec0788c491026207c40a82570e6227cc0af84b908062ce2030c21709ea1204497857708a20184495813505e61ae40b6893d0be623d403280f5125a1b3c1568943070a23640e985931026207c52287310f160b5c382815d19f60e44096835104b20a3c14682130e810ab607a892d042e0184495813502da23d4179893d125e22046df80af0a82331a07ac21700c224ac09a816d11ea114435c85f305e624f41b780f51285018609c8a0100c202d209aca790d8615dc10b83fd07f20534240874f01a21ad419f812f127a17d431d8a490cbe076c13580f511e904be25e86b508a20bd41f6804d06ee0f14314887681a31794097406180c2085c24084f5067a0ff4497888107f202942bb816d073e23d418780650bf624f406887510eae1d5412b8a450fae205c26c84111ae61a1c24f83cd03ae3ad2068c21702da23d42fd8065090213d449788810e2205740e988d906f2250c3c38dbe80c3085c497888114f21b0c03087d10fb61f5452281350e62205c38880a518c23a541ce86610a7a1f3a030c6c3042e13d4497888100c202942bb8f3b073e034412b8a3503ae204c4348e9518c214f42968cf680c30fd418888f507ea085c497888108a218143f781fb014a15dc1cf83d9067e12f426284c300c224f417a8acb1dd20ab43534061890213d42fa8dbf082201843c3433f88a2085c1c4893d0bea0cfa1ecc45107ea)) (q (ReplayFast.packedGroup 6 0xfc63868934859b0f8c27f811915fa0b320c4c3f11b35010617c8040822b3b6c36384691b3a181c360406f822a01bc0b840c3831223c406182f386fe0092061c18911e2114426386b905d2238c17988eb0aa6239c1e786bb018623541d788b30a0e2b4c24e4553898e0bcc4758451031223c406188d51022238c1c78a071166095424e44c783121c2c4784189898e23ac2f2851108ae0bd42288189004a0dec32180c30d8604bc473827905fa2152097c2f30bca115c2288e03025e0c3a288c50309f2233c39d44c7831200941bd80c311aa237c43a830b815e25f20c4c0c311aa06246c788ea851b141c06041898186235446f887508ae1794179818901420c2c459855f0e1e0fd470184150d86239c14688e28313115c228871311660bd422b85e503120bcc22884c711ce380c097c12f0711131e17986c30e1e179410684e111be21d407b85390aca37f4320881510ce1654630418988a2030c3d08e1f1c06239c459818911c6236c26384a98e1e0b1a0c4c0c311aa237c43a83af11d6115c18783f5031223c4361828d0e1e14420c4c4570e161444368849c818712a475d8189018623ac4be88dd0aa6103a0c4c3db031223c42288588831315740c488e68abb182c2ae8e030abf114417a85e505e601341a4856c83131b840c4455d8c1615744788451168d157675d8243004a0c140d4820d1cb5154e7a88024825719742df8e2319e60efc34686c91136265c78e888b090215dc42a885d16b636340dd8a450fd20bc429e852d0ebe04aa1e3c63b0eb61d9c2b7434f8b9215bc035c5f511fd018631d806b10b620ac0304197881e02d2035c4510d761c3c37089e7016a0c7471b8a9b078209b40a181ef02e2103c0358197185e202a030c4510d7a17cc35d870f0c76000c3708e210b920f242d4868500c2079c0b5817102860fe42a98197069e05f432f8cb305da142a0cbc3c100d60db41e383ad032d154e31d88ff001e12042bb84e9120a26e46c6406188a21af42f9863b0b921a342df86bb0e1e094c03080031b1e219446a425388a21aec001837b062a33141e083ad07663c8c675825285ef08dc17b452b9e0a3b4a28dc8070ffe1e9c50480328a23114411a83ea872703dc1c945058c5e36c2263c875098d070610d81c089e70dec01244df9a562332269c5bd056618b2268c1d317763302263c8df113d131638589a089872d046738a30897b074c51d8ce71bd1118e1fa87d115e50b2616484c88407117c23184c68083010410142c5858a080a151c2a3040507960f2820288e3386c10142bb857611c225dc2bb0ba512ce2b98202853b0a7410144b1857638ea246c2bb14050a3e147820288e73a9c10141238246080a159c2b3040511b615d865a88731934101438d871a080a17cc2f90405094e15d8252849f0aec127409185760242180c2bb06010ad615d82b4880f194c10144018ca2080a117c22f0405092e125820286f70dec10143b580be320a11dce0504750a3e2de8bdc845b03ac3ae41c183a6070210cc53b0aee0a3a0dac219045a304a0d9c1b503650e0e3658c9c84fb0e0c13e85530405034e0b780d302e1040e3508d5102050d1629a893885ef269410142cd82322dec21e84ca84fb0e0c50e820284c3282413041d9890218fc1248a49106e210c42086610cca06ec522879b1036184461281d8814f08fc468870b014e314417488c309020b343de827d119a17cc27088b510e222fc279838511660dbc2bb88bd0d9e292433086650706080c1768249106e210c41c8841037629143cd882910361844612844f03b10b360d188d085070bb45a7427d97aa2a0a124c63f1311076624086f1184e1c8c3b98d7311f2076211fc23f11a104d60288134847f1c24203849d087e13e428188c311920dfc45c8385045222cc5de8ed883b70924101415b849a107458b40f389ee2762049c683059a19e2020c60d047e31aa014c5f3005211440ed83b501e6009435c80410e1e024c0788a0112f9024e5008920808300a422885f30d7a138435c870f076a076c1418259008217dc1a2809310dd010601484510be61af40ad83fd09c21ae438781db0506097409c85770932010468f8c1b03ae011a0adc029076a0cf413b87711c4503ce1da81db00520a0c13e825901e61c3c17b859b0bee1e743d28a450eb2056c1a2c451137a34d449b86c31a910bde01480f30e1e0ed40ed84510be60cf413b80f708da25ec17b83f5068903ce1da81db005211442f9833d04ee100421c80f708da25ec28282f709c20fd40794439805210e428284e103b60a0c13e859b0f4a1d645cd4439876a076c141827d0b361e943ac85f7087110061da81db005209f419e827707d611b4200859a88db05342fb8e48887326f40adc13909ce056a200c7a50eb2076c141840109c22e6a200c02908a217cc35b43eb924a14121dac029067a0ed41f542358e1e08d21f5c4510be609dc70182f71c4503ce182828302723cec403873116da03ca1dac81100510d1609c84eb014a3cec1cf88070e6203ca0edc029068a114413e85f3008a09dc52888bf0bee17ec1da88cd11860f7c2f484fd0e16218c46980250d860c141c0840b03b626021a2c02908a217cc12c82770bee0ed41f5834511990fae228833d126e0c3c32f83eb1c3e1af21f5c33d061e0fd4464849907d615dc27188d30b2e) (ReplayFast.packedGroup 6 0x3b4071839f1026207c502873104750d6e59f85170fda0834317835b07e606b451f841b13ad0d6e3f683e3167e256434b869507be275c37c8401147e259456c897501c22344500835b016a397c206c36901b10f7e3f68517167e25641ef82cd081a23421efc62f041a106a0f4c451025e17cc0f443c38aee13ac2f1404f87c60f7c17a85170fda08dc1258407087206f41e1800b1c2e013c06a851f146504be711843f04ee04ba205c21b081510fe2fd899e8837256406c8ab916cd0ece16082bf0112254a1c6c84701b10b7e08c84fb05bd0d3e18e8eea83cf24d4327864b03cd0d3659f8003006207840f7826f07821a8c35283a90fba00dc3094031822e3a3c0b883c100622de217fc30505fe2832185c9c3121e234c4ad80f704362fc469c859a855f00440a485ea80c70d7c1b082af02f2018a17dc26b167e297a17bc2a905562232179c26504150a761fc809e84d316ac31b85c884a703c4369423186be0d84153823083cf155c27d844283b3086c72d41a5928635b44874049921a012448281a5102223fa0d2c90d06f60dfc487864306d202d41be80c30092241401b88b51b2613e43878a7311ee05ae3218aed0aee059e3878451071d052e01b88b4812f0f8c0d682f680c305ac20d8166809324341bd837f121e190c1be8369018602d42a386c90dd6216c0cd8037176222d201bc0370e1600dc179803706de01240308037012e052c11180b5060e07620a5c8330956025c6798451168e05b42df861f09020f3c24c8577158614ec1b780c3016a079c1c6409788a2141c38486ba80c710bc3c8403784a60184031863b00921b0c13c885f1036216c415819b10aa291412b800f0a72069401284ab04d2052c2f982e90c3e3b2c4488cf31c8631ec2bb8c21012e1c5c01b4269829a138459780970aee282c16b858e8297114435e406384a60124030814b04a60124031817f05f207ec0f2850900f62e5c14e82690aea2092031c88304a6012403081a5004a22bc4c7890f134212b43e985f7079e13bc4338839102a12042088063029a103c05a8bf517f60bea0d3c1b3034e35ca17dc57712b90b7616e829a851b02bc05d41a5834a094e228828c834b0dec32e814b91062684708812b82fe243a030c0490956018427085090a0e04ac1bd814b0bfa266c4e884810aee1b0c29c86431b19052e1bf812b829609dc024802500c2141c0d2812b06de02d424e81e7860e2ecc0ecc0570229069602480610a1212ac2fe80610a0e39dc024414b80920184283812b121207ec2288b471ced04ae0248509095617f208ac385018503063ce885502290186441845100c20302089c37d018502ee21880c280c3012432e843f009212ac2fe89d08093012409581a50a020184012837f05f609dc2df850102960942030c1a5025609dc0ec830b0b7e018412983fd0a0202ec0f38d83022614a40b8812d1bce125c2bb84e9147a3a52129c049069e07640d2812b00c20c2c061834d016a1b3c240898f115e17e411185bf07fa14041fc857709d20ecc2288a171746256c070825302d605c40968de7092e1364213c80304ae28d43f4881310d20732129c577039207840f7859304de0f0440986a3148a094a1a6c0c303b20694095806106160d3420743b389d21e743d287a3148a206c3f481cc869b12042fc822304ee18fc1a68248869f0694228870b140d0d36274857709020ff4421883910821e9c414881b069e3a542c9868d03260cc2185c1a50a0210fc0d2850100920bee2f289d083b30694024834d102213120d2c049138606941748adc834b012469a8345138604ac0a6899705f611442fe86bb137a138428382230aee371c4de897b11360e1456980c306de0f3405a86cf03b104ae024812b1a6a3ac2095c501087e0124213890e80931b0c02484e10a12140470f8507132e12042bb84510bfa26f478e85f51b1a29242a0865f018604ac48281fb06ee16a41be80251de6142a095c0490a0e138436185010a12265c2fe857709023c746c68541137a25ec44d812b004a0c2c1bd412b809214042838509132e17f44de82230d86222c1e381a5025602d2024c0490e1e0942030c70f069901261288605009201841d980b4883f0db406143b3920a17944de888b034a0b944cb41a590ba1fa42ae840e80c301244bd889b034a00941bd8605120a02bc03041a58c0a01244828d8f00c317944de4049883e16fc21381a50d8618ec37184511022217c528881b0be6052c012844d0766088c0248060889b109c2df814b004a18ec36181a50dc6217c40d88610f4e204474a88ff142e252a024c0e100910ece74a88fe84a735240be414b902204642c483b302e205ac12986a50296399c22645898766232a20fc427034a16242ca40bb822602ec26741a58a5215e405d8541018502ee08981e71b0605c42648ac700621a5c528841f010202ec0d2836d1635165636185950dc5162621386c30c861624373859590be206c74a812f1022266a2c4c54102bd15e62948541099e044c061415f8a16030a059c1d70166057a212c3e3084a041c2528d0a86f30de4061457583c2034a2acc559018515ce3478687144a0cb22b5c0ef0185159618386c90815157617686431751154e2a380fd009109860f58260898f0bb410d8e3e83db07b406141378c86364a061c0c311dd039e09b8cf701cd)))) (q (q (q (ReplayFast.packedGroup 6 0x2564015806d02a90186182806113ad00be1be802f018501b670e887f1d1100be005800712b200a400a89c106fe275c1bd85471cea215450283691c3a02d2015c5af13ad005e3218e0a8023123c2164007967e002c17a80150be6001c00b835307ea004200bcb3f12ce17b403684330cde15a400b8669088218a443940118016001c2f98b3f002a270417a80110ad20fec410801907ce056c2ee80d9049600bc01c802b167e0bd41f28577025e30dc051c11513ad00ae17a85dd041a18bc4e084991156262c468812109ce382c4eb8a3f0a2600ac055815500670bb41838f0d161e1c9c55884530f461e6438a402b8c5e0bd42ee820d024209dc70589d70d8a09bc0d0830103861254287842c802317cc17a8b3f06a618bc0058007002a270424c88ab13160ff424986210cd2026c05183a305c230ac06c80110bba083400b8821049600bc01c82ed00562344090814909ce05941d38303016a0cbc786879d0f4627a40738ab108a6095c3cc885b0a2a0afc54087270556152a015cb3f13820f041f28303025e374c2c340178746028c04d800900660aba008c3e7078a175c5f28820800f051c1fa83210022002c59f801513820bd400384a708de0d3c35380b50056275c097801701ae23441e081f3152e01dc06940d78932139c5ae80c302120364209806183b2142a00bc3210932037c096814311a2139c5ae8bab0186201c1be87a701b22c3c28540078016004400385f3167e00544e082f504ee005c36283e10b66275c2ee862f1e061b0c097824f06fa030c08d88d103e62a5c0828f28802f002c0a380110be62cfc00a89c105ea004c030801700561b6c31289d7016a259c2f6812f041a0f2420a841703c6037406989c111a2035c2738cb50212036206ec9c107ca234406b84e7196a036e08980d881af2704468812114522aea00bc5f305ea004c030800b04ee005c51f80f512cd018659f826f08c20fea00bc2f5167e002c2f980151382275c09783210d4e036c06b8013028e078c00b858b08e633142ee862f01b2105420b821b02d22a040908bda802f002c17a8b3f0be600544e089d7025e078c36183210d4e036c06b81470022001c13b80170bda18bc781824f06fa01841a080c2802f2cfc00a83210d4e03741e48016828f0c8400585f3167e005417a827706ee0ea413783890be20f2422086210c52259c35380dd01ea005e00b85850132051a00bcb3f002a27044eb812f03c60c8435380db002e123c0d081c7015103d61bf84bb0939005e59f83210d4e036c00a89c10932275c09781e31b86005c2d184e10a523172005c451006e00542f984a90016226c4bd88c90aee13ac5a389c30d8606dc49c88e5018603d44098815148a2824630866b039d03d636184eb0aee114417a85f301ea1e7442a80d1039e18bc33a863312ce1634106852d0dea0cac19983090309073e4f3843081eb1b0c27585770be629142f18c61109a127c335867101ea164c6c681d70a7a33da0e4ca810d1e0f0c42a41b786f60df40618c2f10ae287a005c4a908a200dc17a800b025e1ef4469412f8a721b0c2f984e30aee0bf440988550b1a19d413c400b8952002c012837d1a0e030a005c4a90be604343f980f708a200dc17a83fd09e204bc628870b05ca22bc4c7874f0932039c0db800b0792105425a855f0fe208345fb83c28017114417a82d5071217742038439041a092c005832f104a129c20941b78aee1264628870b131e22bc27880f708a20bd410d832f161e1a2405a82fd07422a6c3a887f106ce04b45ff815918ce1c741fa81cf19ee2cca073c577093213c407b879d0f4a095c1e18759141e278c3668bff0e3a039a097c277061e256c1fa849d04362ce469c8332821b0c1401480f70272139c61682850f5101f6273850480db1a8c5968a52802b07a409785f304ee005427b806d11a2043403e848b180617dc1b189cf0a2e1fb467888631e061be4106862f01b2275c2b286c30dca02d443087a706da15ac199410d835a0daa076c49101b101f6076806d025e005427b81e90be609dc2fb89cf07c6145c3f68cf110c63c0c21684bb005e208403e856901362f42076c1e900da04bc00a84f70be609dc4ac85f7139e1fb4678886301d901b60f4806d12b2005409785f7139e1fb416681ad01db28fc06c8f0313ae031618281d880db00540f481f3025e13dc2f9803114a60f042478077085a0f8c1b5403395920f0200ac1e90476275c076812f0be617dc4e783e30a2e1fb41c4820d0c5e0fd400a869d0c4a00cc468806d086a1b7428f846d016a13340ed80e1071901b627585770c5e22ac4c58f03180603140708039021a03642b9851b09ad00ce3f684ab09fe0ec41018c02802b07a409785f7139e17cc07683e30aee1fb431785170476275c3618277002a3c0c01988d1059a13fc2bc80d909762a0442a886110be29143d3881b18c22ebc32f867112b215a42c8882100da072476240338a2e0bd436188ab131606dc3538497094a0f0c21e879d10aa00cc06c41b785ea0c0c0db815b198506de20580d881ab081462680d4802b0bd41f189d70882128c00a86a701b20c0c0db423b81da07a409785f30bee273c1f182f50a2e1fb445086f9147e25941c284a315b225d435380d581aa0cdc2bf40ed83d204bc2f9835b06d5038e2a0857709d604e425e80a5143e) (ReplayFast.packedGroup 6 0x58a140ca470262097c38883b684f7191c07e8ab5142236b2139c4e114d108be03b8004823b047441041e1845e39e20dccaad18d5069646989a100ca13d400e8139064505d646988af0066256a045c30d02ea0d2a015c9050006254200dc5f705da18fc13b822911a63cdc0c0879d0f461e5c502872b13ee00ac16082bf089e06946ab84d5076a0a9c00d808b072a1cf204ec07b155a2a2c4ab81b9013a0782061c0c31abd099e3528d50847f243406c88c5133d085e132811e82eb0d7c1b082a701be05d41db4127827207f4276812681230244461807317621a1461f4203844617dc31d8552838301ec54b8d6b00e9065640384870ffd041611482668123151c0ca86870c8e0f3c1398e0080db08fc469406b803a388c035401d939e024400e89d10502273c254899b00da23344e781c1012200744e8827b127a1aac387838f020a26f20e0c9cf042e2554048827b127a00dc0e0820311990a0e3878892842f2554048827b127a273c16280370f2623320efc06503f904162a381de81230a0c10b8277012209ec49e801d13a2057c4e7806d0382233442a87f3148a26f430b8e03109e0412141c217012209ec49e815f139e1aac0e080030e1e2184466838f0f4e26f420f8c6d12d5085e0af827b127a2ecc0af827b127a00744e88565083e25aa048c21712aa057c048806d119a273c0e0885504ee09ec49e861703cd024613d80911279085e4aa815f042e156413d893d038221843d389f501c2273c38784f91dbe0e3a10bc27b127a01b4466815f12aa0c144de8c1d13d2216c0e0c01d1ab22742048c305003a27440ec8908803b007438589ce803b00740b689ce8077151404483cb0e3a11f40cd8454806703dc01d401d921209ec49e806d119a12745d9801d0c5e273c1768217012225545398033137a13f44cd89db00c2313a019cc510be629cc270827b127a260c45180f70ffa1e943d18759141e1cac5ff8c6709aa0a2412c8e3712d612640194091842e242424e89cf00da233404889bd022a09ec49e81c10bd2266a10bc909093a273c03688cd04f624f408a88c5058e266a0c3c80d0521024613d84df127900ee0a38cc0803b273c01b827b127a273c00e86d50df614a408a849d088210dc466803b137a061c10b811504f624f446680ef0a0629cc4118954807723344e7836f12d6007436a811507e200ec4cd84fd14e628044aa403b84f624f4048849c803b09ec49e82831012045400e89bd0ac21bec24e869d139e00dc01d88cd042f266c048c8c502da242200ec01d139e0dbc4b5895504f624f408a8a7318a2024401b8503093a23344cd88c50c2d024613d8217127900761418809093a0dbc4b583970d9e09ec49e8115060e03f4222898311460a142ad8e89111e1e743d281bb0fea0d8415089190556242c1188019044e02ac00e80910e3e0f241e884670916266a142c27b150e24f2141c2830dae045413d893d06de25ac18386fb0aa236cc4de42838dae153c37d427b84f6273a140c03700f2233213dc37b06fe27441b4811312d609ec01b88cd00f21c3c27c8a7302d6255213dc37f13a20da44b586c902260dec32189bd0a8e1bac42d819b06fe274401b8bb1119909e62028b0304de336a0f5c4bf07da0f1467e4159939e17d44cf40b186ee18840264069806e275a00fc13917061ec43ac87ab13e607ac18289a113a21ea42cd8159041a007c0588abd00d2270c39b8499163e1c743df402181ee126409c829317560cfc40380210f4e1ecc1ee859b068e1f04169877704f5078621481e0849f0c1c182897106e6256a124c2d10ebe1d12122c39705320f5c118418193d220ac5ca414185ea22b2009c01303020502120c3c50781082622d8208847709bc15a422d86fe036210cc45108ae0d2416a420584461e7c286420390c21e9c01f42018a9a2b1a0fec4ed173507c60998c2f12f907a6314866883cf291412b81390aee13ac0f384d90cbe293a0f3c257140a04e42bb80a512d22e0a0f1c4f500ca088c2fb80ef03a6352c51684c30ea61d5429f8829102e31a43368d7283b7074c26141d7862a09ac2e382fa839f1c2c42241c780e2030c0b841c38c7e08a414a859a836f215443087a7004d062e17a845708a20ea41bb85bb05c619a43108768819b311c06641878316159a094c18b025102460c58090821f062c0c340c3821e030a08ec11d0185042e08580c2836b158c0614185863e16e20b4c0fd0459059611481b4809f1144027415b877e2f7a0a4c4e304310136358804c828f139c3be412f9142079a08dc4570abd04362fb8248821317dc1414105967e214a081c31d057103d62da86f880ff000c03f40e7848a178206fc2cf03f9037617a83f3048103560818424808b03e4074888c804f29140dd8307004e283201ac205095600d406a4043808601145c1888481af111c22485ce80db00dc4e7406181de0452017c0ef1cbd00ae10f85ad05520c4c63d820105020afa014c4a309f615342644015952e01dc0f8817080170c343f24007800e0dac0038e230952001c00a85f7137a00dc014800b01b217cc086895518a21c2c3f989d0801700dc003800b005317dc466400b86f6001c2288e23002a17cc2548b470bee27444de86c30c86332a003c015000e229421f80078016001c4ac8029002a270401780d90056030c1c280608057)) (q (ReplayFast.packedGroup 6 0x56404982ed0d0620e441488430f4e20dc13b8613043e15bc5d785a90d0a1a2c4ac8b3f0aee13a42f14093802a275c004899f02b2007431f846b06fe03640498229060a045405188d101de0cac0ca87a50f461d644fb85cf0b921a2c276813903fa100c26d40a38aae1c3418281f309f60dbc2d385a1016a15c404a833101c202fa04ac79d148a1172049c009133e11ac0ac88ab1316007431f80d90452028c04985cf0b9231a41e683d30b5a15dc27480950a5e0d6402281950941025600e82290c7e3a540c088168127267c0ac88ab1316209c417882b148a206c41d84e90399022e0cc8a6b1d29022600e8481060a08a431f84f5065606044bb879d0f4a1e8c40b883b10d228143ac89f708ee024c0d385cf0b921dbc1e985ad05021c5a00ac01d0012267c4e080150d8605646fb8015003a00244cf89c10d86036c1148ce2802b275c1168009133e00744e089d7020a0452004c00910220052028c08f12b5005600484a90012005401b80510cba020e03c88c8802b002400a84a880eb34d429a4015801201441748451006e2d1c4e18d0711a5002602883fd003a18fc4c588ab00121b0c3ad886110b621743cd882b0fd200542558075043e0bb42fb80af18f6042470382bf1962173c2278665010a192203ac0090d860074028875b10c21e6c42a8a4503762814455898b0c7e2434235808300ea01bc1b488d1016a0e5c186836117ea0a8448c81770272022c64f82ef04be0b043bc822b0e2d020e2358009003a058c03ac00900e703ac235401580121b0c00e80510eb621743f4885b105621843cd88551156262c1fe863f1382005410f82ed0bee02bc6678c251c8631ec08482bf089e09a433282b10f1e1e444fe87cd012a10bc0bd8c6f09110056028800913821b0c00e890d08d6005403a80d900de01cc468406f955a07cc54b807b00de034c4108c99053d01d6182827a802b270432e800993ae0dfc03a89d71156262c02883fd01b204ec255814b12b2022427b836f0aae02d404180e101de0b24267806d001200541204083860e00742fb82ed043e18fc5d18ab10f4602140418338811301d409d89d702aa0bb400e80d907fa01444c588ab0956052c2fb821f0c7e0c1c04488d101de03b45df818115621e8c3dc8869010627dc3088bf518f6081a044c3fd00a2262c45584ab0296256427f8071011203840b881ef0782099c00240898aee0c1c367801d0bee0bb410f863f027e2e8c55887b910761e5c43487a7010a0224041861100a6319415f8bf50e460d74297849f0e95052e00e85f705da087c31f8baf060a019c0c082050f4603e407487970e56131c10787ae8277036403a89d713820554028898b115603f400e863f043e0bb409f87970582021415f8c25098e1ee4367830717460a9c15582a900a61e9c485839b0e46126c299857d0e95019e00e863f043e0bb409f87970582021415f8c25098e1ee42fb8baf060a2efc4bb82050f3a1e8c12e825b140a1cac4fb8b8719620914158878f0f221e3439c89fd012a10bc3948067027605ec0e581b30e8504fe4f48f3280eb275c1bf813f004611ac48689d700a203640a5870d06de155c05a83970f2613dc03681f300ea07140e0414b80a2036400e822908d60c44486846b01b20c1400e82290956234404e80e106621e745228d4102a904fe4eb837f138211ac4eb8051003a0364114830501fa0cc43ce8a050296243423583fd035604fc46841ab83e60dbc03a88c10169052e00e80d900a211ac18282290af504fe182801d093214ac61186631e0e139c5848581073a06aa028c051095204fa028c13f102201440a580db0347363c00e414b827e014408986c3003a0364114875b10c21e9c0d189050fe6052a0d1c0370aca2d9c00b80b506e6254407b88ba827f014400e898b11560a34028846b022603ae00e8f5101b102e605782b680a3014425480a280a3014440880a280a3044c06c80b90146014469a80eb110e2542075c01d060a286c059c2e903ce1e72028c0eb0172007406c82290c7e13c407b80b300a230cc1dc83d5027e0cbc344868d0ade209c418882f105629143988a0f10760ffc5ff8c4518ce33dc084405181b202e407580b301ee13c4051801d045211441748050816703dc278801d045218fc19e859b03861e743d287a3077228145228759141e27dc3f48043016504fe114863f0f4a1e8c507872b13ee1fa4633828918f6042413f8e148167319c2e480b3109609fc342876e81d702e400e85f701d6114409f89c308ea241209fc0d901720074075813f08a217dc2f9822901ee068c028c1cf0aee01420e7cb47121d01462288475049e256c197826b00a21e7469783508347036405c80f7003a08a475b413f89c213c40e789c281d700742fb80d9131622ac4e0821308d502e606c83fd003a068c15c814b056a234443888bf11a6232422881cf014e138405c88ba80e300dc038822e817312642bb82ed003a08a41828b09059e03ac05c8b87041e1c5c3e4873707ee019c59c880105d502e624c8577003a1e043c1878904ae0d0c414881b027e12bc05c42cf860a08a45b18bbf0f3a1e943d1825d04ae206c39582eb027d0ae62fb814b829624320d1c2b511a2068c46942b5806e028a157c549079a39a4375429584da30aa149c2f7016d0916122801c850b350405a416386d2) (ReplayFast.packedGroup 6 0x6e2017cc8118ea1c8a001c02f006e000c004801b00120dec0d180d8805f0024017807280870e5c186806509da04e45bb8b550f561ec43db875906c206340ae402f803a000c6c78009003613cc004801b0e1e0b1c004801b0112057c03680ef0006388c00e8009010e2d8c182879d0f461e9c50281bb13ee010c05180b50c7200ba043c49d12b500be00e822318d21b3c004839700aa387405b8c070262096c60980630c7a0f5c22580d7010e1d1a016c2f108b1000e001802d005d02360838143054900be00188b500121274487890d011a0dec01288f7014a057a001c003012201ec01b800903e6261c0178e78814b00741cc803e8007024401b815909f6002400e801500061274718898b115611ac4cf89d701b20c14361888b10aa216c0dd8a451056028c05a8397016e2fd43b0838302ee05e40b2823d055e172407c83588147002420740918012024424e83db13ad0246004837b0121024e085811c81230234004801d1116215443087a7081e03645028043148a06ec0048945016a18e419682ff117603bc0af408d804602263558520805700ac044865d1192002403c815e811300241bd80d90056011c4e188d3002a01d60e9814880e70dec06c402b806e00ac235800902be0b1430e4067893a243a023c009093900be1328122805b00dc486402b801200dc00dc49d13ad0056004815e801f13144cf4003800610ac08c86a51631002600e863f00120054007821f0bee006c228802b0e1e00b406c803704a20e3c27085350122044a016c00f003a006c2fb893a8057006c361801d001e17dc7a2802d001e0074015801a805b006c00e800f0bee24ec06c402b801222444b980b88037007400785f705da087c13b801500561c3c00d802d01b200dc128806d09f201d40178065111220c43c5828b04b2011c4ad86ab062a30d452f848d1989011e00a802d01b200ac387800f04a213e403a801d005e22244178a0f006e01b41128114805f00240168a8501b100b600d801500561c3c004802d09f229cc4a5804712b500b600a802b001e00b40238a2f017d00b600e801b002a00ac387800f05da002431f89a1112225cc4cb894b022a1aac01b80a714e600bc270879d0f4a0dbc50780b504a61c9a00dc01500561c3c00782ed003a087c004863f003600dc128806d09f201d44288a8480370054015800f003a036401b806d005a011c462801b017500b601684ab001e00244d0889112e6052c08a402d801e00740168047138622247498830808f00ac0078015022a231405f402d801e00244d0889112e6265c08a80fd00cd00ae00e800f0bee0bb410f8015005600b401b80470902043441b8843148a1e2c1bf88d312b60194355828b04b230ac6ea8391181a02d2023c08d005b003c00e80d9005a1204086883b003a17dc10f863f030100b600a800f003a036401585f7043e002431f89a1112225cc262894b14e613840c0897706de20ec434857718c2066405a810d08ee0b5c1cd8f3708fe33dc02382d90f3900ae00780150056036401b802d15ee095400e402d802a00dc01580d9001226844618a0106e900ae00e800f0bee087c31f802b001e00742fb821f001218fc4d0818106de21a4142402b890204340c0883a801f0054039804907b602240398049002a0024007803703e2215442f8a45103600ac01684810c0a07ec2708e0303ae22ec161894c805b252c18a884f107900ae00e808900e6005400781f110ba1fa442d882b0092002431f83f9005617d4240867908a207ec3f7865f06ee16a434d86a303121722015c037118605ac03c897c801f02240398049002a002400e8093001e00b401583650c0900b6039801d0112024c007802d1241024e00489970cba02260398049002a02241ed408d80122a12044c07300920054004801d0c7e022401b8a850bea02340b681fb0e16380c0eb895a811b2a14240803707f205b4385836911a602d42bb86cf070e292412c865f0bcd0226039801500ea01cc0248015001205b4385817e80e7007403980d90452002407580890bea24ea044c0d911fe252c1b98565016901ce057807302ce0052039c015015e00240448073121e256c355807f83f600361358e0300fe0032039c01500120364039801d045218fc385808d02da13a447d88790302205c41d8869039a0452046c0150e1600240494089802a00dc00480d900e60074114863f060a0224457898f121e268446984f503f615dc0f38139014a1d443ce8813104e02f41ce839f065e02342e4867b01ca32a2044c015006e002406c80730e16028c0b688fb10f2022445a40af802a0364057870f1d5e00543878009003a045406d816d020a2412057c0af01b20054004801d0e16045406d816d120a16945598b3481b71c2c04940bf806e01b2057c009002a04ac4e140a3802a0024262809382da23fa039c01d0bea01ac22884751341005600e898b1156005403980af016a103400a801d1b1e01ce00a86c3003a00244cf81591156262c31f846b00e6044c1b48a81016a215442d8397061a06ec522882b0ec20d7c48c83830ebe0b440bb81791a7a1f846ca82bd1c4101ce039801593ae0dfc00a89d7014604542ab870d012609dc00480d9047e01b40f984fb0b420e941b78571016a02fc4ac81110b0902fe00e8095142d028e4eb822d003a18fc004899f0902))) (q (q (ReplayFast.packedGroup 6 0xacc105846509a5040609a813f05f203ac14d802904ca39e2063c959007e003418280c7041a0e0472d815e818f003418288ab029a04d4255810d133e043c32181d91cb62a044868215044e218442f813f013a04ec3d3881b011e27d4035846d0c420a7441080c71b5e0402087c8ab02be1504079c0c9032d03ae04780eb017d00fe01f89d6810f086c69b403f81e600344ac88d1010e396401f4087801a03cc4ac830511a2190c5408855010e02ea079c9d7001a22ac4ac88d1060a043c10681a5032a06a448681bd02be219413087210ea614a4079899f00ca049a087c00d12b22344086899f02be00fc07787a513d21d6442d8a810c5e06740ef890c810f0e5c399400d826a0034012810708a201e456f831502e2380c06e86a680f3041c701811b0086062a006c9d7001a0364089831500f204640b183c1198a0da404c8087037a007c0a186df021e047c0ea414382c61494131811f8286299203cc8d10e9e047c662820d00f1037659f813507520ddc13781e880f30564024837b05da190c0038b3f1ab233b403c88610cbe059c3c580dd133e0964032828a80f301e4089400383d6000a0a0c2190005007e0a080028013002400f402180120082097c12f0005062e0c58002835b383c00140dd81ba000a027c04f000506ae288800281ab0354001415b8012056a08dc11b0005025e04b80028353092c00141a58352000a020c0410005068e1518002833f3c0c001419d8966000a0ccc4710005065611b800283270b5400140f381e6000a0c7c3eb00050636123800282af055c00141898fda000a0c0c8a1000505ee0d6800282f325e400140cd801203320b8c895000503d607a800282d70c5c001416787e6000a0b2c4790005058e3e3800282bb1b1400141598756000a0a9c4c10005052e14b80028293199c001413f8842000a09dc87b000504d617a8002826317b4001412b8a3a000a091c58b00050476300800282231074001410d8a2e000a085c56d000504263b88002820f115c00140a18142000a082c5b3000503ee743800281cf039c00140f999fa000a076cd6f000503ae239800281d30fbc00140e59dc6000a071cee10005036e498800281af296c00140bf967a000a05eca3f000502e6004876c816700242d840af80121daa051c19d0005027656580028123192c001408f8bba000a044c2330005021e11c800281030f9c001407380120f72036c64f000501ae1f4800280d30fb400140678bb2000a023c5df0005010e1218002805f0f8c001402b8cd205f200ecbf51796279c4b085490c6600bc38c819300da318c0ae401589460d3a007c003026a1372006c9d70006036400686c306f623441668119001e005416f84fb02a6093411c8081037a012404d84cb0bae17541fc82710cbe25640fa80070c860bb462b401580060364006837b11a2003c166899f121a044c617885d0fd21572007c00302320bd42108acb0486108c1b88554801b275c00680d90006044c4ac86c306d202d400783f30086267a007c0b912b10036001814d05ea036448684211596090c66185170676085c16d40098b7e000e004849d0006011c4bd898b006e00241bd8025131e02cc0d180668007011c006800901220024023800d13820dec0128003034600aa006c009093a003c035800d102200dc00e800906f603640338223002a000c03988c300d218ec2a08b1501f501ce00e8009001e0dec06c8067044600540018ef1115e078c4d0406b8012006c004800f06f6036400e8015081e02d418386cf1156019c11180031afa2154430885d037629143d387e905a22fec19880f901d217dc1e3863b0b5a16dc4544067804600dc004806b102222d447f8067002a000c78d801c801f011c0078015001227041bd802512a2000c015801d04460e04048400f8112036400a8003003a003c442807312b2021c11181e31de2252c4ad870b0bd1021e4ac845100e6005400188f708ea01e44ad400f8112036400480bd001e021c24e8037002a000c00e88d301de02ba043c009017a006a007c0bd014602d4007803708a2021c03484751169021e5008002801f022406c8015014602d41cb86cf017a0c14001890d011e23442bb8d4110de21b43da881b06c2021c007808b09d2063c6b94087808e002404e81e1010d023e00180a3011d02f600a80031afa215452280a3050902e645580e2816700241bd8025128e0c1445f8003077e0ef41dd898f0d861dd43ff89dc80ff067c0a784f500ca118a007c00f11fe05b44cf406b8d56368403f400d90221aac2f9800d00d502be5b180b3034902961b08be91a8101ce4ac8037117501b63bc86ef00be0bc4643404780060024036837b004a005429d80fd09a2002424e804680d301a4469404780da011c01b88d2808f1974001c0090006011c03980919b8e270a039c047000627043878eb10006011c4e0800906f6068c012404780da00dc023406d8012103c004815f00120dec05a806d01b2007424e820313ad01b6455898b00120dec06c846b072e12744eb8e31036e279a023c00902be0024207801d016a011c036808904060362036c0b5008e00240368073003a0ebc24e89d713421c3c5a6874c808f007402385470112036407e863b11d10226004837a808f0074004806d00e631b43d28a0f008e03c448789d705063b444d0408785f2) (ReplayFast.packedGroup 6 0x27041fe801b016a1b3c1cb84991a8221bc433886d0f6a1dd43f580b712322ce415583f70f9602ca00dc36f0025005624e801393ae00360018e70800f010c09d4003802a00dc0068181002600b405e83f1001a004c59f8035133e007c0c083f9005a02f424084e9026a15dc00d80b50d9e001c294800312ca29b404580470cbe0e44791802e800f22ac4c5800d0302004c0118007167e00d44cf83f9005a02f408a8029002a1bec1d6801d00d2045c1a681ad099a0d5424b812d04e500a6274842680370dbc0064013802a003400d80130aae13ec071802901b2263400f89590e1a07cc097836f0b4208041fc80b50ae20384015890d012a397a00dc37f0019004e014899f001a0364240801f12b2262c4558013022a00f4486800705da006c68c86830cc219140aa85770d9e0e5c6a080ad011621bc12d852f006100f600680bd022a00a406c8305133e262c455801f027e04c405f861506de15dc27480b50d9e0e5c6a0808b10de21b429f87b51036120c1184013801a00a406c899f090225644c588ab003e144c2bb8013121a001c176801b1a321a0c3308645022a0dbc05a8d41015a21bc12d80318f4e011472f401b85da086c2748577106e210c4208a0504ae29143c5881b0942069c0c38288802700a41fc844100261a6408e838b0035004e09a813f013a00a41fc8441001a0364182801500260994044809f1132082a009c441086a39e441080130b06149c0b98183016a1b3c1cb80a4805f18b411d817c805b2cfc0c080150946154442481570642098c08b81ac8053005406a8028805704fc220826302f2099404482dc8053007c0068015005e13fc088810d02ba03d41ab82ba803f1274006401d94a619f200dc13f002a035409a8906801b006c00a814d095622ac4c589d700460034361801d0436007c27d808d03e600c471e882107220e840fb80b5060e190c1768761108e29d406581911d21007e01180070d860054667847b0902267c01784ff022201c4216401d802a006c59f8135003a13ec04681f30062294c00288210136025c1368195051e0fe4015401d93ae006c00a86c3167e007442a885f02be291440d85411d2a267c27f8111021a01c40c281a912de077200ecd7d02bd006e4c58028802b006c0c0801508a2041c09a8475007a1c2c35b84190f4216ec1d480d70411006e00a801b004a00f400f88bb060a234c361801d0c5e013c45a840b007e065a00ec015007a007c46986c3020e114411a8135003a190c54088551c06291447e401d802a042c0838451007a04d4016801c807b1144083813518a2380c35e811b06ee013406e84410c420504076803d078a03e200fc015003e012c028801b009e18bc0838451046a0094487821b05da0ab42fd8e2c80a3041c228813500a21884701837680a3006c012810708a2013c09a846d096201ac050820d0f42005c1fc80e102c9013e2288107026a05b470180b10d79012e00f801508a2041c09a810b003a042c0c9803d041a041c228801b046a009409a816d0256380c35e81bd08660ddc02684410c5203e418183251cb6014200fc015005a013c20780b50d9e006c012802d003e041c2288235026a012c4ad89a1121e0e5c03f404b804a251405a802d0c5e041c228823513ce00fc42a886110ba22144a3894b11ee06ec52287a70fd217ec168875f00962c1201fc451020e04d44f3814f10a900b608381a51c06046a00fc10708a204d4085819d003b380c3d0401b820e01e456f8e0302e2037400f40159316006c59f833d002a029c235803506fe267c06c849d00c2148a00ac01b067a00344eb846b11a2005410d80170aca03bc05d401580360cf42358007001a234445589d7167e04d401f801d0c5e067c251817b002a104c4cf80b513ce2154430885d037629143d387e9153a00b41108211049100764688189133e13b4468801b067a11ac0c4899f00ca275c00680071156103c05a815f01de098450687530f06219c4f4885b003900fe19e846b000e22ac59f8135007e18bc0cf8015016a279c42a886110ba29143d387e917ea2fec54e804b9d1a16dc3f3403f867a11ac00386c3167e04d40c48199133e294c27a8065090200fc1068195037a1a9c77880930096133407d83c9016a10444f28a9c809714a428f81b507b2300c36d80b4807f06244cf8481067a11ac00388ab026a011c1e484110fa21f6c3e987a71412034420780b5060e2a745068d9d1b02088410880cc8037262c00d4035805e062408680bd09462b6401a8156803700a400d895911562344025803f022a0dfc4cf836f01b2018405a8397027213b47158a6313221eac0e8805b0f6e0a62025c02906fe00a4468895900360364031899f0096234411f8114809713d409f81e7027228043a8804b06f202d2031c0d911a2256401781890222043405e820d15b2079c070879d066500fe2ab818902f613dc0ae80910885006e00d898b0dc200a64eb803f12b2031c0f984fb001a0c1409a80290c86076472d8a81121a083442a8861027e035409d8a050f4e023c4fa806b01c211b441a8621129100a627d830502be00a410681950e4214a40724029860a1b0c080890d037e00a40708e7913ea07dc3ce89e90376216c6ce843b081e02d41cb8062805313ec45581350052067c0758047017e043c29480f2821f04d40728d0f113a)) (q (ReplayFast.packedGroup 6 0x40128107026a25444e1899711920c14321848109ea076472d8a81120a083442a886110b6028408d80db140a1e9c3ea83c907ea05244fa840904b20542005c0070013000400181a30211001e00080250006057c00380090016234c45d80c51169002e3f985770615002600383fd1d56000408384510d7a138413b8025026a03dc3f988af12b6093c33f8033028e0ca40048abb073a14dc19781f9024a0082003c001004a1144083800312a2270c1828e5b041a0016050811b082a1af2000c00106fe003405a89d70002001c1bd81130016267c011898b11562cfc361801102c6001400e80ab0722190c17685fb1502333c659885508fa199433081bb148a08c45e987de8017001c000811313ae002c008c9d70d8600041bd81130006270418d88d0801b0da4000c00d0002005c0038023000604544e080d901fa0bb410d8181131622ac386836f016a0c1c5d1879d0f4606ec3cc80110df618bc05e8ab1184a144c042805307360eca008c0d9000e008c006821b00060004008899f022a270407e836f016a2e8c3d28a0f0a52229a008c015001a001c0118001002e0bb406c80031382262c455870d06de02d4009862f017a144c393801111a1004e003802304ee003400080130222005c0c08b3f000604d409186fb00ce153c040843314a621ca00bc0d9000e008c006821b0002000c4e0836f016a0c1c02b8015822a0002006c49d0003275c06c8001133e000c4e08e6501b2275c000800d000e008c10d899f00062704455801507220e840d080b501561b0c18386430bf60bb45408ccf18ae211c53a885508fa199407f81bb148a1d7c396401581b2275c000800d002a001c011821b133e000c4e0898b11562cfc00e801905da17ec32184e50d862a0453a8ccf19da215423e84850cca198412b8a450e5a2f4c5cf81b113c5005600380230436267c00189c111a21ff43d1872b010d0036000899f13ae036400189c102be03f420780b50d92000c5ec89c0800300044eb800d0023001c0388a9703e605bc0a280d30222005434f83c101360044040827503d215a200aca97000e01c40f980d307ca04440018135002a04a40408039011d0056003807107ca07cc54b8111167e000c0e380c314a600142b48873013632f2008ca9719b60044054400193ae006c06c80170d3a005405a80d90006048450689e910b61e94507879d0d920c1c46883fd1382262c54086330c821b1c360842f0f8a126455d8a2300e60004059401b93ae006c06c80178006001c011821b0242005a00dc0d9000e000c0908111167e04d400d8a530d4e125c20780b51a4e036400380230006048450689e910b61e8c395879d148a06ec18388d11382262c4558a810ebe1b1c2348d9d05a218bc36088970e46048c05c805f041a07fc143401b810206a40474015800e2cfc09a834f0206067c0828c0280272cfc19084bb02ae048c253818c80171b0c18a83c103de02640b18b3f022201dc13c800b0a8e1b9c42a8a45030a077432e8a968017058c1938b3f00060d1441f83ad0529001e4ac898b1156004c0018135000e1c3424e811500560dfc06c83050016267c00a80bd18060dbc0748615016a17cc09f83970d9e2434176821b143a09f43ce87a304b606ec395879906c20a44263805d12150056005899f0026001c24e811506fe036400189c101fa25643868181131622ac289854f06de1bec05a862f0932139401d839709ca126407e8e89111e1e743d2813d0376283c6d582928017004c003837f001607cc24e811501b2000c4e080fd12b20c140888a97002a243450e801b0f4a14a42a78a0f017a126463e813080371c341b785a1016a15c404a401583e600a2005c0d911a2001c4ac800313820dbc40280b4800f256400a8369016a0e5c186837b000e24344eb86c3000627044c588ab0c860bb409981130ec2215442d84990a8e05dc0dd8a4500160b2c48c8383043a056a003c015002604d409f8043000e023c22f837b08da1884313802d003623440378e6b07f229741bb401b802a044c00189c113ae1b0c03e8006802b275c3618003138225644c588ab01b20c1400a890d003602d41cb81d901822e9c0648a050376009c298854300aa27a430c87ba803703644ac890d060a0764207401581b2275c3618959000627044c588ab002a00c405a802f003e0e5c13b83050d86006c321813315da1d8442a88610a3206bc50281bb148a1e9c05b8919070605a419882270e36033c1738c9f015e1dfc06f403181b21b0c20f801f933e000c25b89c0802b007c4eb86c313ae004c01881f300520052018c95901b2000c4e088d10062190c3728a111da500c60cf819c803f04fc0018135086a110400f8035016a00bc018801a805f25641cb802f01b100d62208435027e000c09a840f006311b4074401f93ae256406c83050d86000c4e088ab003e01044688ba7081e0e4c05a401f888210d406c80031382275c4ac80130c8611b454080e710c21e9c76988d103e6007c00a402f8006270461188d0805b010c09a831905e500ae0c0806d123900a6001813502d6007e54b807b130e034c094401b827e000c09a82f9034a079406d401583da04fc54b807b01a6071c0ee80890669004e009837f003602d43678959072e000c4e08015133e007c29d808a803f04540094015802a256406c83050006) (q (ReplayFast.packedGroup 4 0x6ac0038883001214ec32e8d0311a500260008883020e114435e81ab000e000c04189c2800b00042288107000604d40048c510d7a001400a80050002041c22880090d7a13840d5800f004a001c0018bbd0016003446981cf14fe2682006c53b000235f40b0885b041a066c05083c91c19002e0008025000e000c5de89c3132e2324482854103b50016000810708a21af427081ab004a001c0018037000a2ef4106800b0a76058403a88d28017001c00189c31de22322004c001000600340008025001600440048013000e197446986771341004e00380010006270c4cb88c9118a190c4828d9307b5002600480118002009400084a9000e002c008853b02ea000432e84a88023000425480070006002c5de89511e2a270a003c113000e00042288107000604d462886bd0022004c00ace1f06ee013421b862101d1004e0088001000e041c628870f000611441b286bc80230004003810718a21c3c007802508a204d401b874f000a08340af84bb0866064c31780110cba073c20f80590d9e2c3c17e879c8023000c0008451020e04d44e188c90d86072472d40058002041c2288004800f044c00080030016001c006c70f02da063a005c0370001001e0018001004a001c005800d0cba234c4d080110296243c1fa86d0802305fc000400d8006) (ReplayFast.packedGroup 2 0x40a9800108a2041c00181350d721af40048015001200040838451000a1af427081ab00060dec003800b0a76197446989a101e2074c2408b41102a20644f984b907920284021804905da17ec051400b9386265c09b88c88013000408384510d7a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2375948 : (runProg 6 (evenMask 217) (s2375948,get4 s2375948 0) p2375948).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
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
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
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
  intro h28 h43 h51 h56 h58 h60 h63 h64 h92 h94 h96 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u43 Z3011 43) 57) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2375948 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3719,(R u1 Z6 1),(R u1 Z6 1)⟩,Z833,Z1821,Z2677⟩,⟨⟨Z190,Z3903,Z190,Z190⟩,Z977,(R u56 Z2028 56),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨Z462,Z3988,Z462,Z462⟩,(R Z1231 u120 120),Z2265,(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨Z638,Z4090,Z638,Z638⟩,(R u96 (R u94 Z1540 94) 96),(R u63 (R u43 Z2401 43) 63),Z3508⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3769,(R u1 Z39 1),(R u1 Z39 1)⟩,Z878,Z1863,(R u101 Z2729 101)⟩,⟨⟨(R u71 Z328 71),Z3926,(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1021 u92 92),(R u57 (R u43 Z2080 43) 57),(R u121 Z2942 121)⟩,⟨⟨Z487,Z4010,Z487,Z487⟩,(R u121 Z1277 121),(R u101 Z2313 101),Z3327⟩,⟨⟨(R u94 Z690 94),Z4112,(R u94 Z690 94),(R u94 Z690 94)⟩,(R u96 Z1580 96),Z2484,Z3566⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3831,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z904,(R u101 Z1901 101),(R u56 Z2767 56)⟩,⟨⟨(R u71 Z368 71),Z3947,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1102 u30 30),Z2150,Z3105⟩,⟨⟨Z520,(R Z4031 u60 60),Z520,Z520⟩,Z1358,Z2345,Z3384⟩,⟨⟨(R u71 Z746 71),(R Z4137 u60 60),(R u71 Z746 71),(R u71 Z746 71)⟩,(R u101 (R u65 Z1692 65) 101),Z2551,Z3632⟩⟩,⟨⟨⟨Z159,Z3879,Z159,Z159⟩,(R Z943 u51 51),(R u101 Z1938 101),(R u63 (R u56 Z2808 56) 63)⟩,⟨⟨Z440,Z3967,Z440,Z440⟩,(R u71 Z1171 71),Z2223,Z3158⟩,⟨⟨Z573,Z4053,Z573,Z573⟩,(R Z1470 u30 30),Z2372,Z3449⟩,⟨(R u96 Z790 96),Z1750,(R Z2593 u122 122),Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3733,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u65 Z851 65),Z1840,Z2687⟩,⟨⟨Z267,Z3907,Z267,Z267⟩,(R Z992 u28 28),Z2033,(R u57 Z2925 57)⟩,⟨⟨Z472,Z3993,Z472,Z472⟩,(R u57 Z1244 57),Z2269,Z3302⟩,⟨⟨(R Z651 u69 69),(R Z4094 u51 51),(R Z651 u69 69),(R Z651 u69 69)⟩,(R u94 Z1544 94),Z2439,Z3514⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3776,(R u1 Z44 1),(R u1 Z44 1)⟩,Z882,Z1868,(R u101 Z2740 101)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z3930 u51 51),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1028,(R Z2112 u107 107),(R u121 Z3027 121)⟩,⟨⟨Z491,Z4015,Z491,Z491⟩,(R (R Z1309 u28 28) u30 30),Z2329,Z3334⟩,⟨⟨(R u7 Z713 7),Z4119,(R u7 Z713 7),(R u7 Z713 7)⟩,(R Z1605 u127 127),Z2488,Z3572⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3837,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z908,(R u37 Z1908 37),Z2772⟩,⟨⟨(R u1 Z389 1),Z3951,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u7 Z1135 7),(R Z2166 u122 122),(R u57 Z3112 57)⟩,⟨⟨(R Z541 u107 107),Z4037,(R Z541 u107 107),(R Z541 u107 107)⟩,(R (R Z1366 u28 28) u59 59),Z2349,Z3390⟩,⟨⟨Z758,(R Z4150 u60 60),Z758,Z758⟩,Z1712,(R Z2563 u58 58),Z3644⟩⟩,⟨⟨⟨Z164,Z3883,Z164,Z164⟩,Z950,Z1958,(R (R Z2856 u120 120) u127 127)⟩,⟨⟨Z446,Z3973,Z446,Z446⟩,(R u56 Z1189 56),(R u43 Z2228 43),(R (R Z3182 u30 30) u64 64)⟩,⟨⟨Z594,Z4058,Z594,Z594⟩,(R u96 (R u94 Z1527 94) 96),Z2378,Z3456⟩,⟨Z797,Z1755,Z2642,Z3674⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3756,(R u65 Z31 65),(R u65 Z31 65)⟩,Z866,Z1844,(R Z2696 u120 120)⟩,⟨⟨(R Z294 u69 69),Z3915,(R Z294 u69 69),(R Z294 u69 69)⟩,(R Z996 u28 28),(R Z2058 u120 120),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z478,Z3999,Z478,Z478⟩,(R u57 Z1251 57),(R Z2274 u107 107),(R (R Z3311 u120 120) u127 127)⟩,⟨⟨Z657,Z4100,Z657,Z657⟩,Z1553,(R Z2459 u64 64),Z3524⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3783,(R u65 Z65 65),(R u65 Z65 65)⟩,Z892,(R u101 Z1889 101),(R u56 Z2754 56)⟩,⟨⟨(R u7 Z339 7),Z3936,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1049 u5 5),(R Z2138 u58 58),Z3084⟩,⟨⟨Z496,Z4021,Z496,Z496⟩,(R (R Z1313 u30 30) u58 58),Z2335,Z3339⟩,⟨⟨(R u7 Z722 7),(R Z4123 u51 51),(R u7 Z722 7),(R u7 Z722 7)⟩,(R u96 (R u94 Z1647 94) 96),(R Z2511 u51 51),Z3578⟩⟩,⟨⟨⟨Z141,Z3866,Z141,Z141⟩,Z912,(R u37 Z1913 37),Z2797⟩,⟨⟨Z410,(R Z3957 u60 60),Z410,Z410⟩,(R u7 Z1145 7),(R u43 Z2175 43),(R u57 Z3123 57)⟩,⟨⟨Z548,Z4041,Z548,Z548⟩,(R Z1388 u92 92),Z2361,Z3432⟩,⟨⟨Z769,Z4156,Z769,Z769⟩,Z1727,Z2579,Z3652⟩⟩,⟨⟨⟨Z182,Z3895,Z182,Z182⟩,Z964,(R u37 (R u7 Z1974 7) 37),(R u56 Z2865 56)⟩,⟨⟨Z453,Z3978,Z453,Z453⟩,(R u56 Z1201 56),Z2236,(R u94 Z3188 94)⟩,⟨⟨(R Z598 u92 92),Z4063,(R Z598 u92 92),(R Z598 u92 92)⟩,(R u94 Z1531 94),Z2382,Z3470⟩,⟨Z802,Z1761,Z2646,Z3707⟩⟩⟩,⟨⟨⟨⟨Z35,Z3761,Z35,Z35⟩,Z873,Z1849,(R u37 Z2710 37)⟩,⟨⟨(R u71 Z320 71),Z3920,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1017 u92 92),(R u57 (R u43 Z2067 43) 57),(R u121 Z2938 121)⟩,⟨⟨Z482,Z4004,Z482,Z482⟩,(R u121 Z1270 121),(R u37 Z2291 37),Z3321⟩,⟨⟨(R Z673 u30 30),Z4107,(R Z673 u30 30),(R Z673 u30 30)⟩,(R u63 Z1568 63),Z2478,Z3531⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3827,(R u65 Z69 65),(R u65 Z69 65)⟩,Z899,(R u101 Z1895 101),Z2762⟩,⟨⟨(R u7 Z343 7),Z3942,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1075 u69 69),(R Z2143 u58 58),(R (R Z3100 u92 92) u122 122)⟩,⟨⟨(R u43 Z503 43),Z4025,(R u43 Z503 43),(R u43 Z503 43)⟩,(R u94 Z1331 94),Z2341,Z3353⟩,⟨⟨(R u71 Z736 71),Z4129,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u37 (R u1 Z1666 1) 37),(R u121 Z2525 121),Z3593⟩⟩,⟨⟨⟨Z155,Z3875,Z155,Z155⟩,Z917,(R u101 Z1933 101),(R Z2802 u120 120)⟩,⟨⟨(R u65 Z424 65),Z3962,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u71 Z1161 71),(R (R u43 Z2193 43) u59 59),(R u121 Z3138 121)⟩,⟨⟨(R Z569 u28 28),(R Z4047 u60 60),(R Z569 u28 28),(R Z569 u28 28)⟩,(R Z1392 u92 92),Z2368,Z3437⟩,⟨(R Z779 u32 32),Z1732,(R Z2588 u122 122),Z3658⟩⟩,⟨⟨⟨Z186,Z3899,Z186,Z186⟩,Z971,(R u101 (R u71 Z2000 71) 101),(R (R u56 Z2880 56) u64 64)⟩,⟨⟨Z457,Z3983,Z457,Z457⟩,(R u96 Z1219 96),Z2261,(R u94 Z3200 94)⟩,⟨⟨Z609,Z4084,Z609,Z609⟩,(R u94 Z1536 94),(R u43 Z2389 43),Z3500⟩,⟨(R u1 Z814 1),(R Z1813 u107 107),Z2663,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3721,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u65 Z840 65),Z1822,Z2681⟩,⟨⟨Z261,Z3904,Z261,Z261⟩,Z980,Z2029,(R (R u56 Z2885 56) u64 64)⟩,⟨⟨Z467,Z3989,Z467,Z467⟩,Z1235,Z2266,(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨⟨Z644,Z4091,Z644,Z644⟩,(R u96 (R u94 Z1541 94) 96),(R (R Z2433 u107 107) u127 127),Z3509⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3773,(R u1 Z40 1),(R u1 Z40 1)⟩,Z879,Z1865,(R u101 Z2732 101)⟩,⟨⟨(R u71 Z330 71),Z3927,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1022 u92 92),(R u121 Z2096 121),(R u121 Z2943 121)⟩,⟨⟨Z488,Z4011,Z488,Z488⟩,(R u121 Z1279 121),(R u101 Z2320 101),Z3328⟩,⟨⟨(R u94 Z697 94),Z4114,(R u94 Z697 94),(R u94 Z697 94)⟩,(R u96 Z1584 96),Z2485,Z3568⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3832,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z905,(R u101 (R Z1904 u69 69) 101),(R u56 Z2768 56)⟩,⟨⟨(R u71 Z370 71),Z3948,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u94 Z1117 94),Z2154,(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z522,Z4032,Z522,Z522⟩,(R (R Z1363 u28 28) u59 59),Z2346,Z3385⟩,⟨⟨(R u71 Z748 71),Z4138,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u101 (R u65 Z1698 65) 101),Z2557,Z3633⟩⟩,⟨⟨⟨Z160,Z3880,Z160,Z160⟩,Z945,(R u101 Z1939 101),(R u56 Z2810 56)⟩,⟨⟨Z441,Z3968,Z441,Z441⟩,(R u71 Z1174 71),(R u43 Z2224 43),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z576,Z4054,Z576,Z576⟩,(R Z1472 u30 30),Z2373,Z3452⟩,⟨(R u96 Z794 96),Z1752,Z2627,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3737,(R u65 Z23 65),(R u65 Z23 65)⟩,Z859,Z1841,Z2688⟩,⟨⟨(R Z269 u5 5),Z3908,(R Z269 u5 5),(R Z269 u5 5)⟩,Z993,Z2048,(R u57 Z2926 57)⟩,⟨⟨Z473,(R Z3994 u51 51),Z473,Z473⟩,(R u57 Z1245 57),(R Z2270 u107 107),(R u96 Z3303 96)⟩,⟨⟨Z652,(R Z4097 u60 60),Z652,Z652⟩,(R u94 Z1545 94),Z2450,Z3515⟩⟩,⟨⟨⟨Z61,Z3778,Z61,Z61⟩,Z883,Z1869,(R u101 Z2742 101)⟩,⟨⟨Z334,(R Z3933 u60 60),Z334,Z334⟩,Z1032,Z2117,(R u121 Z3029 121)⟩,⟨⟨Z492,Z4017,Z492,Z492⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2330,Z3335⟩,⟨⟨(R u7 Z714 7),Z4120,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u96 (R u94 Z1634 94) 96),(R u57 Z2493 57),Z3574⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3841,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z909,(R u37 Z1910 37),Z2784⟩,⟨⟨(R u1 Z392 1),Z3953,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u7 Z1137 7),(R Z2167 u122 122),(R u63 (R u57 Z3116 57) 63)⟩,⟨⟨(R Z545 u107 107),Z4038,(R Z545 u107 107),(R Z545 u107 107)⟩,(R Z1367 u59 59),Z2353,Z3401⟩,⟨⟨Z759,Z4151,Z759,Z759⟩,Z1723,(R Z2565 u58 58),Z3645⟩⟩,⟨⟨⟨Z178,Z3884,Z178,Z178⟩,Z952,(R u37 (R u7 Z1962 7) 37),(R u56 Z2860 56)⟩,⟨⟨Z450,Z3974,Z450,Z450⟩,Z1194,(R u43 Z2230 43),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨(R Z595 u92 92),Z4059,(R Z595 u92 92),(R Z595 u92 92)⟩,(R u96 (R u94 Z1528 94) 96),Z2379,Z3463⟩,⟨Z799,Z1757,Z2643,Z3679⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3758,(R u65 Z32 65),(R u65 Z32 65)⟩,Z868,Z1845,(R Z2699 u120 120)⟩,⟨⟨(R u7 Z314 7),Z3916,(R u7 Z314 7),(R u7 Z314 7)⟩,Z999,(R Z2060 u120 120),(R u121 Z2935 121)⟩,⟨⟨Z479,Z4000,Z479,Z479⟩,(R u57 Z1253 57),Z2276,Z3317⟩,⟨⟨Z665,Z4103,Z665,Z665⟩,Z1564,(R Z2460 u64 64),Z3525⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3801,(R u65 Z66 65),(R u65 Z66 65)⟩,Z894,(R u101 Z1890 101),(R u56 Z2755 56)⟩,⟨⟨(R u7 Z340 7),Z3939,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1056,(R Z2140 u58 58),Z3086⟩,⟨⟨(R u43 Z497 43),Z4022,(R u43 Z497 43),(R u43 Z497 43)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2336,Z3341⟩,⟨⟨(R u7 Z723 7),(R Z4126 u60 60),(R u7 Z723 7),(R u7 Z723 7)⟩,(R u96 (R u94 Z1648 94) 96),(R u121 Z2516 121),Z3579⟩⟩,⟨⟨⟨Z152,Z3868,Z152,Z152⟩,Z913,(R u37 Z1914 37),Z2798⟩,⟨⟨(R u65 Z415 65),Z3958,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u7 Z1146 7),(R u43 Z2181 43),(R u57 Z3124 57)⟩,⟨⟨Z557,Z4043,Z557,Z557⟩,(R Z1389 u92 92),Z2362,Z3433⟩,⟨⟨Z771,(R (R Z4159 u51 51) u60 60),Z771,Z771⟩,Z1728,Z2580,Z3653⟩⟩,⟨⟨⟨Z183,Z3896,Z183,Z183⟩,Z966,(R u101 (R u71 Z1988 71) 101),(R u56 Z2869 56)⟩,⟨⟨Z454,Z3980,Z454,Z454⟩,Z1209,Z2238,(R u94 Z3193 94)⟩,⟨⟨Z599,Z4079,Z599,Z599⟩,(R u94 Z1532 94),(R u43 Z2383 43),Z3472⟩,⟨(R u96 Z803 96),Z1763,Z2647,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3762,(R u1 Z36 1),(R u1 Z36 1)⟩,Z875,Z1853,(R u37 Z2712 37)⟩,⟨⟨(R u71 Z321 71),Z3921,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1018 u92 92),(R u57 Z2070 57),(R u121 Z2939 121)⟩,⟨⟨Z483,Z4005,Z483,Z483⟩,(R u121 Z1271 121),Z2299,Z3322⟩,⟨⟨Z674,Z4108,Z674,Z674⟩,(R u63 Z1569 63),Z2481,Z3534⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3828,(R u65 Z70 65),(R u65 Z70 65)⟩,Z901,(R u101 Z1896 101),(R u56 Z2764 56)⟩,⟨⟨(R u71 Z361 71),Z3943,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1076,Z2144,(R (R Z3101 u92 92) u122 122)⟩,⟨⟨Z505,Z4027,Z505,Z505⟩,(R (R Z1338 u92 92) u122 122),Z2342,Z3372⟩,⟨⟨(R u71 Z739 71),Z4133,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u37 (R u1 Z1672 1) 37),(R u121 Z2529 121),Z3596⟩⟩,⟨⟨⟨Z156,Z3876,Z156,Z156⟩,Z919,(R u101 Z1934 101),(R Z2803 u120 120)⟩,⟨⟨(R u65 Z428 65),Z3963,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u71 Z1163 71),(R (R u43 Z2194 43) u59 59),(R u121 Z3149 121)⟩,⟨⟨(R Z570 u28 28),Z4048,(R Z570 u28 28),(R Z570 u28 28)⟩,Z1393,Z2369,Z3439⟩,⟨(R Z782 u32 32),Z1734,(R Z2589 u122 122),Z3660⟩⟩,⟨⟨⟨Z187,Z3900,Z187,Z187⟩,Z973,Z2011,(R (R u56 Z2881 56) u64 64)⟩,⟨⟨Z458,Z3985,Z458,Z458⟩,Z1220,Z2262,(R Z3205 u122 122)⟩,⟨⟨Z612,Z4085,Z612,Z612⟩,(R u96 (R u94 Z1537 94) 96),(R u63 Z2392 63),Z3501⟩,⟨(R u1 Z817 1),(R Z1817 u107 107),(R u56 Z2666 56),Z3715⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3722,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u65 Z845 65),Z1831,Z2682⟩,⟨⟨Z264,Z3905,Z264,Z264⟩,Z986,(R u56 Z2030 56),(R u57 Z2923 57)⟩,⟨⟨Z469,Z3990,Z469,Z469⟩,(R u57 Z1239 57),Z2267,(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨⟨(R Z647 u69 69),Z4092,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u96 (R u94 Z1542 94) 96),(R (R Z2434 u107 107) u127 127),Z3510⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3774,(R u1 Z42 1),(R u1 Z42 1)⟩,Z880,Z1866,(R u101 Z2734 101)⟩,⟨⟨(R u71 Z331 71),Z3928,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1023,(R u121 Z2100 121),(R u121 Z2944 121)⟩,⟨⟨Z489,(R Z4012 u51 51),Z489,Z489⟩,(R u121 Z1280 121),(R u101 Z2322 101),Z3331⟩,⟨⟨Z700,Z4115,Z700,Z700⟩,(R u96 Z1585 96),Z2486,Z3569⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3833,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z906,Z1905,(R u56 Z2769 56)⟩,⟨⟨Z386,Z3949,Z386,Z386⟩,(R u94 Z1119 94),Z2158,(R u57 Z3110 57)⟩,⟨⟨Z525,Z4034,Z525,Z525⟩,(R (R Z1364 u28 28) u59 59),Z2347,Z3386⟩,⟨⟨(R u71 Z749 71),Z4147,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u101 (R u65 Z1703 65) 101),Z2560,Z3635⟩⟩,⟨⟨⟨Z161,Z3881,Z161,Z161⟩,Z947,(R u101 Z1940 101),(R u63 (R u56 Z2815 56) 63)⟩,⟨⟨Z443,Z3970,Z443,Z443⟩,(R u71 Z1175 71),(R u43 Z2225 43),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z579,Z4055,Z579,Z579⟩,Z1473,Z2374,Z3454⟩,⟨Z795,Z1753,Z2639,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3741,(R u65 Z25 65),(R u65 Z25 65)⟩,Z864,Z1842,Z2689⟩,⟨⟨Z287,Z3913,Z287,Z287⟩,(R Z994 u28 28),Z2052,(R u57 Z2927 57)⟩,⟨⟨Z476,(R Z3996 u60 60),Z476,Z476⟩,(R u57 Z1248 57),(R Z2271 u107 107),(R u96 Z3306 96)⟩,⟨⟨Z653,(R Z4098 u60 60),Z653,Z653⟩,(R u94 Z1546 94),(R Z2456 u64 64),Z3519⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3780,(R u65 Z63 65),(R u65 Z63 65)⟩,Z884,Z1870,Z2748⟩,⟨⟨(R u7 Z335 7),(R Z3934 u60 60),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1041,Z2126,(R u121 Z3040 121)⟩,⟨⟨Z493,Z4018,Z493,Z493⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2332,Z3336⟩,⟨⟨(R u7 Z716 7),Z4121,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u96 (R u94 Z1636 94) 96),(R u57 Z2497 57),Z3575⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3854,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z910,(R u37 Z1911 37),Z2786⟩,⟨⟨(R u1 Z396 1),Z3954,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u7 Z1139 7),(R Z2168 u122 122),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z546,Z4039,Z546,Z546⟩,Z1379,Z2356,Z3408⟩,⟨⟨Z762,(R Z4153 u51 51),Z762,Z762⟩,Z1724,(R Z2566 u58 58),Z3649⟩⟩,⟨⟨⟨Z179,Z3885,Z179,Z179⟩,Z958,(R u37 (R u7 Z1971 7) 37),(R u56 Z2862 56)⟩,⟨⟨Z451,(R Z3975 u51 51),Z451,Z451⟩,(R u56 Z1195 56),(R u43 Z2232 43),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨(R Z596 u92 92),(R Z4060 u51 51),(R Z596 u92 92),(R Z596 u92 92)⟩,(R u96 (R u94 Z1529 94) 96),Z2380,Z3467⟩,⟨(R u96 Z800 96),Z1758,Z2644,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3759,(R u65 Z33 65),(R u65 Z33 65)⟩,Z869,Z1846,Z2700⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3918,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1012,(R Z2061 u120 120),(R u121 Z2936 121)⟩,⟨⟨Z480,Z4001,Z480,Z480⟩,(R u121 Z1265 121),(R u37 Z2278 37),Z3318⟩,⟨⟨Z667,Z4104,Z667,Z667⟩,Z1565,(R Z2461 u64 64),Z3528⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3823,(R u65 Z67 65),(R u65 Z67 65)⟩,Z895,(R u101 Z1891 101),Z2758⟩,⟨⟨(R u7 Z341 7),Z3940,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1070 u69 69),(R Z2141 u58 58),Z3095⟩,⟨⟨Z499,Z4023,Z499,Z499⟩,(R u94 Z1319 94),Z2339,Z3351⟩,⟨⟨(R u7 Z725 7),(R Z4127 u60 60),(R u7 Z725 7),(R u7 Z725 7)⟩,(R u96 Z1652 96),(R u121 Z2519 121),Z3589⟩⟩,⟨⟨⟨Z153,Z3873,Z153,Z153⟩,Z915,Z1931,(R Z2800 u120 120)⟩,⟨⟨(R u65 Z421 65),Z3960,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u7 Z1148 7),(R u43 Z2188 43),(R u121 Z3136 121)⟩,⟨⟨(R Z567 u28 28),Z4044,(R Z567 u28 28),(R Z567 u28 28)⟩,(R Z1390 u92 92),Z2365,Z3434⟩,⟨⟨Z773,(R Z4160 u51 51),Z773,Z773⟩,Z1729,Z2583,Z3654⟩⟩,⟨⟨⟨Z184,Z3897,Z184,Z184⟩,Z969,(R u101 (R u71 Z1997 71) 101),(R u56 Z2871 56)⟩,⟨⟨Z455,Z3981,Z455,Z455⟩,(R u96 Z1210 96),Z2241,(R u94 Z3194 94)⟩,⟨⟨Z602,Z4080,Z602,Z602⟩,(R u94 Z1533 94),(R u63 Z2385 63),Z3477⟩,⟨(R u96 Z804 96),Z1765,(R u56 Z2659 56),Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3763,(R u1 Z37 1),(R u1 Z37 1)⟩,Z876,Z1856,(R u37 Z2716 37)⟩,⟨⟨(R u71 Z322 71),Z3922,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1019,(R u57 Z2074 57),(R u121 Z2940 121)⟩,⟨⟨Z484,Z4007,Z484,Z484⟩,(R u121 Z1274 121),(R u101 Z2304 101),Z3324⟩,⟨⟨(R Z675 u30 30),(R Z4109 u51 51),(R Z675 u30 30),(R Z675 u30 30)⟩,(R u63 Z1571 63),Z2482,Z3563⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3829,(R u65 Z71 65),(R u65 Z71 65)⟩,Z902,(R u101 Z1898 101),(R u56 Z2765 56)⟩,⟨⟨(R u71 Z366 71),Z3944,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1077,Z2145,(R (R Z3102 u92 92) u122 122)⟩,⟨⟨(R u43 Z509 43),Z4028,(R u43 Z509 43),(R u43 Z509 43)⟩,Z1341,Z2343,Z3375⟩,⟨⟨(R u71 Z740 71),Z4134,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u37 (R u1 Z1677 1) 37),(R u121 Z2532 121),Z3613⟩⟩,⟨⟨⟨Z157,Z3877,Z157,Z157⟩,Z922,(R u101 Z1936 101),(R Z2805 u120 120)⟩,⟨⟨(R u65 Z431 65),Z3964,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u71 Z1165 71),(R (R u43 Z2195 43) u59 59),(R u121 Z3150 121)⟩,⟨⟨(R Z571 u28 28),Z4051,(R Z571 u28 28),(R Z571 u28 28)⟩,Z1461,Z2370,Z3445⟩,⟨Z785,Z1735,(R Z2591 u122 122),Z3661⟩⟩,⟨⟨⟨Z188,Z3901,Z188,Z188⟩,Z974,(R u56 Z2023 56),(R u56 Z2882 56)⟩,⟨⟨Z459,Z3986,Z459,Z459⟩,(R u96 Z1222 96),Z2263,(R u63 Z3226 63)⟩,⟨⟨(R Z621 u5 5),Z4086,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u96 (R u94 Z1538 94) 96),(R u63 (R u43 Z2394 43) 63),Z3505⟩,⟨(R u1 Z823 1),Z1818,Z2675,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3724,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u65 Z849 65),Z1839,Z2683⟩,⟨⟨Z265,Z3906,Z265,Z265⟩,(R Z991 u28 28),(R u56 Z2031 56),(R u57 Z2924 57)⟩,⟨⟨Z470,Z3992,Z470,Z470⟩,(R u57 Z1242 57),Z2268,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨(R Z649 u69 69),(R Z4093 u51 51),(R Z649 u69 69),(R Z649 u69 69)⟩,(R u94 Z1543 94),Z2435,Z3512⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3775,(R u1 Z43 1),(R u1 Z43 1)⟩,Z881,Z1867,(R u101 Z2736 101)⟩,⟨⟨(R u71 Z332 71),(R Z3929 u51 51),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1025,(R u121 Z2109 121),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z490,(R Z4014 u60 60),Z490,Z490⟩,Z1288,Z2325,Z3333⟩,⟨⟨(R u7 Z710 7),Z4118,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1590,Z2487,Z3570⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3835,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z907,(R u37 Z1906 37),Z2771⟩,⟨⟨Z387,Z3950,Z387,Z387⟩,Z1125,(R Z2164 u122 122),(R u57 Z3111 57)⟩,⟨⟨Z531,Z4036,Z531,Z531⟩,(R (R Z1365 u28 28) u59 59),Z2348,Z3388⟩,⟨⟨Z754,(R Z4148 u51 51),Z754,Z754⟩,(R u101 (R u65 Z1704 65) 101),(R Z2562 u58 58),Z3641⟩⟩,⟨⟨⟨Z163,Z3882,Z163,Z163⟩,Z948,Z1957,Z2845⟩,⟨⟨Z444,Z3971,Z444,Z444⟩,Z1182,(R u43 Z2227 43),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨(R Z593 u92 92),Z4056,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1499,Z2377,Z3455⟩,⟨(R u96 Z796 96),Z1754,Z2641,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3746,(R u65 Z26 65),(R u65 Z26 65)⟩,Z865,Z1843,Z2693⟩,⟨⟨Z293,Z3914,Z293,Z293⟩,(R Z995 u28 28),Z2055,(R u57 Z2928 57)⟩,⟨⟨Z477,Z3997,Z477,Z477⟩,(R u57 Z1250 57),(R Z2272 u107 107),(R u96 Z3309 96)⟩,⟨⟨Z656,Z4099,Z656,Z656⟩,(R u94 Z1551 94),(R Z2458 u64 64),Z3521⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3782,(R u65 Z64 65),(R u65 Z64 65)⟩,Z891,(R u37 (R Z1888 u5 5) 37),Z2753⟩,⟨⟨(R u7 Z338 7),Z3935,(R u7 Z338 7),(R u7 Z338 7)⟩,(R Z1046 u5 5),Z2135,Z3083⟩,⟨⟨Z494,Z4020,Z494,Z494⟩,(R (R Z1312 u28 28) u58 58),Z2333,Z3337⟩,⟨⟨(R u7 Z720 7),(R Z4122 u51 51),(R u7 Z720 7),(R u7 Z720 7)⟩,(R u96 Z1641 96),(R u57 Z2506 57),Z3577⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3861,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z911,(R u37 Z1912 37),Z2796⟩,⟨⟨(R u1 Z398 1),(R Z3955 u51 51),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u7 Z1141 7),(R Z2169 u122 122),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z547,Z4040,Z547,Z547⟩,Z1381,Z2358,Z3412⟩,⟨⟨Z765,(R Z4155 u60 60),Z765,Z765⟩,Z1726,(R Z2567 u58 58),Z3651⟩⟩,⟨⟨⟨Z181,Z3886,Z181,Z181⟩,Z961,(R u37 (R u7 Z1973 7) 37),(R u56 Z2863 56)⟩,⟨⟨Z452,(R Z3977 u60 60),Z452,Z452⟩,(R u56 Z1198 56),Z2234,Z3186⟩,⟨⟨(R Z597 u92 92),(R Z4062 u60 60),(R Z597 u92 92),(R Z597 u92 92)⟩,(R u96 (R u94 Z1530 94) 96),Z2381,Z3469⟩,⟨(R u96 Z801 96),Z1760,Z2645,Z3694⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3760,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z871,Z1848,(R u37 Z2703 37)⟩,⟨⟨(R u71 Z319 71),Z3919,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1015,Z2064,(R u121 Z2937 121)⟩,⟨⟨Z481,Z4003,Z481,Z481⟩,(R u121 Z1268 121),(R u37 Z2285 37),Z3319⟩,⟨⟨Z670,Z4105,Z670,Z670⟩,(R u63 Z1566 63),Z2472,Z3530⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3826,(R u65 Z68 65),(R u65 Z68 65)⟩,Z897,(R u101 Z1892 101),Z2760⟩,⟨⟨(R u7 Z342 7),Z3941,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1072 u69 69),(R Z2142 u58 58),(R Z3099 u122 122)⟩,⟨⟨(R u43 Z500 43),Z4024,(R u43 Z500 43),(R u43 Z500 43)⟩,Z1322,Z2340,Z3352⟩,⟨⟨Z728,Z4128,Z728,Z728⟩,(R u96 (R Z1657 u92 92) 96),(R u121 Z2523 121),Z3591⟩⟩,⟨⟨⟨Z154,Z3874,Z154,Z154⟩,Z916,(R u101 Z1932 101),(R Z2801 u120 120)⟩,⟨⟨(R u65 Z422 65),Z3961,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u7 Z1149 7),(R (R u43 Z2191 43) u59 59),(R u121 Z3137 121)⟩,⟨⟨Z568,(R Z4045 u51 51),Z568,Z568⟩,(R Z1391 u92 92),Z2367,Z3436⟩,⟨⟨Z776,(R Z4165 u60 60),Z776,Z776⟩,Z1731,Z2586,Z3656⟩⟩,⟨⟨⟨Z185,Z3898,Z185,Z185⟩,Z970,(R u101 (R u71 Z1999 71) 101),(R u56 Z2875 56)⟩,⟨⟨Z456,Z3982,Z456,Z456⟩,(R u96 Z1213 96),Z2260,(R u94 Z3199 94)⟩,⟨⟨Z605,Z4082,Z605,Z605⟩,(R u94 Z1534 94),(R u63 (R u43 Z2388 43) 63),Z3498⟩,⟨Z811,(R Z1788 u51 51),(R u56 Z2660 56),Z3712⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3764,(R u1 Z38 1),(R u1 Z38 1)⟩,Z877,Z1860,Z2722⟩,⟨⟨(R u71 Z327 71),Z3925,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1020 u92 92),(R u57 (R u43 Z2076 43) 57),(R u121 Z2941 121)⟩,⟨⟨Z486,Z4008,Z486,Z486⟩,(R u121 Z1276 121),(R u101 Z2310 101),Z3325⟩,⟨⟨(R Z678 u30 30),(R Z4111 u60 60),(R Z678 u30 30),(R Z678 u30 30)⟩,(R u63 Z1572 63),Z2483,Z3564⟩⟩,⟨⟨⟨Z88,Z3830,Z88,Z88⟩,Z903,(R u101 Z1899 101),(R u56 Z2766 56)⟩,⟨⟨(R u71 Z367 71),Z3946,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1098 u30 30),Z2148,(R (R Z3104 u92 92) u122 122)⟩,⟨⟨(R u43 Z512 43),(R Z4029 u51 51),(R u43 Z512 43),(R u43 Z512 43)⟩,Z1352,Z2344,Z3382⟩,⟨⟨(R u71 Z742 71),(R Z4135 u51 51),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u37 (R u1 Z1678 1) 37),Z2541,Z3620⟩⟩,⟨⟨⟨Z158,Z3878,Z158,Z158⟩,(R Z940 u51 51),(R u101 Z1937 101),Z2806⟩,⟨⟨Z436,Z3966,Z436,Z436⟩,(R u71 Z1169 71),(R (R u43 Z2196 43) u59 59),(R Z3155 u127 127)⟩,⟨⟨(R Z572 u28 28),Z4052,(R Z572 u28 28),(R Z572 u28 28)⟩,(R Z1469 u30 30),Z2371,Z3446⟩,⟨Z788,Z1749,(R Z2592 u122 122),Z3663⟩⟩,⟨⟨⟨Z189,Z3902,Z189,Z189⟩,Z976,(R u56 Z2025 56),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z460,Z3987,Z460,Z460⟩,(R u96 Z1225 96),Z2264,(R u63 Z3231 63)⟩,⟨⟨(R Z625 u5 5),Z4089,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u96 (R u94 Z1539 94) 96),(R u43 Z2395 43),Z3506⟩,⟨(R u1 Z827 1),Z1819,Z2676,Z3718⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2375948 ok2375948)
