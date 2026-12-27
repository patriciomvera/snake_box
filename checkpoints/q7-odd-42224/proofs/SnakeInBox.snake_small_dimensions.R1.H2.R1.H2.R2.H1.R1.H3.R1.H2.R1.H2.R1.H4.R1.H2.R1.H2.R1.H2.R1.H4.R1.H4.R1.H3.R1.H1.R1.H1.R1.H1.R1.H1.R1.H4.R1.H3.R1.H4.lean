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
private def s2375948 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 12214362166) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 92919941079177) (lf 119311307415701) (lf 210014909087838)) (node (node (lf 5435957257) (lf 138553498501216) (lf 5435957257) (lf 5435957257)) (lf 12148170899) (lf 139103322218715) (lf 3359035)) (node (lf 18143619768341) (lf 17248542881) (lf 128108608643239) (lf 3482023)) (node (lf 123705863905425) (lf 1794243) (lf 7449944145) (lf 10201194520))) (node (node (node (lf 10000343173) (lf 116560715481146) (lf 10000343173) (lf 10000343173)) (lf 10994736881380318601250) (lf 6510288921) (lf 3326211)) (node (lf 14161207443) (lf 105015642841239) (lf 6510338139) (lf 3162443)) (node (lf 32437673631771) (lf 46734143692805) (lf 136904835915977) (lf 3539325)) (node (lf 24741763391493) (lf 13758931085) (lf 2023635) (lf 13892812828))) (node (node (node (lf 1122313) (lf 2031683) (lf 1122313) (lf 1122313)) (lf 7449468967) (lf 1117015867454554312) (lf 3244315)) (node (lf 46732801122309) (lf 11585104749883086422042) (lf 141302345441489) (lf 3539285)) (node (lf 51129237020685) (lf 8412670172895966150788) (lf 15906726059) (lf 12080701492)) (node (lf 125905692598437) (lf 6510223433) (lf 140754200477928) (lf 116559507521576))) (node (node (node (lf 7379454313395251101828) (lf 15301640271) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 3288670225) (lf 68725987057755) (lf 3326251)) (node (lf 117110136283269) (lf 16979959965) (lf 1876069) (lf 3539297)) (node (lf 8191210140627843104918) (lf 119310502125705) (lf 130307900350637) (lf 15301927012)) (node (lf 100616656707747) (lf 679955) (lf 16846119099) (lf 16644407340)))) (node (node (node (node (lf 1597573) (lf 13893025846) (lf 1597573) (lf 1597573)) (lf 792726454291169416) (lf 990909030104334484) (lf 141304224751841)) (node (node (lf 11879456905) (lf 2031846) (lf 11879456905) (lf 11879456905)) (lf 12550824099) (lf 139103322218709) (lf 3350935)) (node (lf 1677893641) (lf 565315) (lf 8781695141208057757862) (lf 3391859)) (node (lf 2885984291) (lf 1679437) (lf 1657385143260282928) (lf 125354526933016))) (node (node (node (lf 11074117765) (lf 16644522042) (lf 11074117765) (lf 11074117765)) (lf 1053944579064422562) (lf 48933972287513) (lf 3514795)) (node (lf 29138736029715) (lf 1107989974220161174) (lf 778331) (lf 3293515)) (node (lf 10404368998033204142098) (lf 55531042021381) (lf 136904835899561) (lf 3441023)) (node (lf 29140078338053) (lf 663631) (lf 2056371) (lf 15436316700))) (node (node (node (lf 40134926082057) (lf 13422420040) (lf 40134926082057) (lf 40134926082057)) (lf 16040468655) (lf 6241869907) (lf 3277089)) (node (lf 117108257235091) (lf 1532061) (lf 9445746397715736690848) (lf 3473751)) (node (lf 4228128799) (lf 1035941177349128326) (lf 9224444023324234498218) (lf 12483354682)) (node (lf 99517413499013) (lf 101553310987325458780586000) (lf 2056315) (lf 16644374568))) (node (node (node (lf 9887797112474236461060) (lf 2031695) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 97318390276241) (lf 68725718605853) (lf 3522861)) (node (lf 1237015) (lf 4228341807) (lf 13134550210374361710628) (lf 3375461)) (node (lf 53328528777241) (lf 7969930299079227113608) (lf 1135037413930598604) (lf 2031751)) (node (lf 127005875314855) (lf 981901281160872082) (lf 208915598884972) (lf 12080144436)))) (node (node (node (node (lf 1597587) (lf 15436529718) (lf 1597587) (lf 1597587)) (lf 1044931881915957384) (lf 1540282755513466902) (lf 141304157634784)) (node (lf 7674638256168252833928) (lf 1387137825643986964) (lf 139103053717709) (lf 3342661)) (node (lf 119307817394327) (lf 1614019) (lf 1908841) (lf 3187075)) (node (lf 11476983971) (lf 5167947789) (lf 1007699) (lf 92369446043676))) (node (node (node (lf 13221798021) (lf 1695811) (lf 13221798021) (lf 13221798021)) (lf 11068532859376786243596) (lf 123709622493337) (lf 3162383)) (node (lf 29139004497941) (lf 3691421737) (lf 1843297) (lf 3244369)) (node (lf 981871590655615122) (lf 125908377215173) (lf 1117020815994978472) (lf 10200743943)) (node (lf 95119098552483) (lf 1712335) (lf 1126035161941164210) (lf 98967321215016))) (node (node (node (lf 110511187370117) (lf 125357748158536) (lf 110511187370117) (lf 110511187370117)) (lf 16040452263) (lf 14967087323) (lf 3326247)) (node (lf 86321931657349) (lf 16980074653) (lf 6778806307) (lf 3539291)) (node (lf 4228112407) (lf 99135754527527676485877828) (lf 59930565189677) (lf 13422878792)) (node (lf 6641602578041397330052) (lf 1008921229322191048) (lf 8389615675) (lf 102266124582956))) (node (node (node (lf 1433745) (lf 123159530176596) (lf 1433745) (lf 1433745)) (lf 3691421747) (lf 68725987057741) (lf 3424565)) (node (lf 3691175955) (lf 12819325111) (lf 130307766132901) (lf 3506533)) (node (lf 10805829789) (lf 8560262142083443753096) (lf 1135037413527748780) (lf 92369177608216)) (node (lf 6715398561535624495238) (lf 12544200349672429731860) (lf 208915598770268) (lf 13893009460)))) (node (node (node (node (lf 1409392645) (lf 13087752250) (lf 1409392645) (lf 1409392645)) (lf 32438613270563) (lf 6510288981) (lf 3227907)) (node (lf 10134659219) (lf 99517749035156) (lf 9298167940976811278492) (lf 3408201)) (node (lf 972861642219094152) (lf 1613893) (lf 7047028777) (lf 3416479)) (node (lf 1351717) (lf 14832771277) (lf 679987) (lf 102265050841116))) (node (node (node (lf 1122439) (lf 15033983072) (lf 1122439) (lf 1122439)) (lf 4228259887) (lf 136904298930377) (lf 3293455)) (node (lf 46732801155093) (lf 171527438139416) (lf 12986944728738332016672) (lf 3391829)) (node (lf 51129505521691) (lf 125907840311429) (lf 109412288176133265261609002) (lf 11274616839)) (node (lf 125905692565667) (lf 1712209) (lf 141303956300009) (lf 13087604776))) (node (node (node (lf 110512261177481) (lf 14227767375) (lf 110512261177481) (lf 110512261177481)) (lf 3288719401) (lf 16846119067) (lf 3522857)) (node (lf 117108257235077) (lf 1417373) (lf 15369789603) (lf 3440993)) (node (lf 14966595743) (lf 114912455614661) (lf 7315497005) (lf 14227767303)) (node (lf 8412526040113757855876) (lf 696403) (lf 16980599019) (lf 116559775957036))) (node (node (node (lf 927837191354318982) (lf 138552693194836) (lf 927837191354318982) (lf 927837191354318982)) (lf 3959840803) (lf 51132995575837) (lf 3359031)) (node (lf 100615985488019) (lf 12819292319) (lf 1062977070778040484) (lf 3375473)) (node (lf 10805813401) (lf 1794253) (lf 131407411994799) (lf 102264782405656)) (node (lf 3288670245) (lf 121510599237843) (lf 16980599005) (lf 15436513332))))) (node (node (node (node (node (lf 1106053) (lf 13087719478) (lf 1106053) (lf 1106053)) (lf 97318121824393) (lf 990910679573217476) (lf 210014909087806)) (node (node (lf 5436088337) (lf 15436906596) (lf 5436088337) (lf 5436088337)) (lf 12550856883) (lf 139103053766869) (lf 3391803)) (node (lf 1677910037) (lf 2105521) (lf 131407143297191) (lf 3506545)) (node (lf 15100813465) (lf 1925315) (lf 7315726417) (lf 13892780056))) (node (node (node (lf 11074084997) (lf 123157785346106) (lf 11074084997) (lf 11074084997)) (lf 129204227498147) (lf 5973286937) (lf 3449251)) (node (lf 14161240211) (lf 100617327796375) (lf 6510338139) (lf 3195211)) (node (lf 32437539397651) (lf 55530236715013) (lf 136904835915945) (lf 3359103)) (node (lf 55528357437477) (lf 15906611405) (lf 2023603) (lf 116558702215196))) (node (node (node (lf 40133315338245) (lf 2031811) (lf 40133315338245) (lf 40133315338245)) (lf 7449600047) (lf 1008925627771322520) (lf 3277083)) (node (lf 83418980732527781374738436) (lf 9224227823600260169882) (lf 9445746397716005191888) (lf 3359063)) (node (lf 14832345237) (lf 1630279) (lf 16040943843) (lf 12214255623)) (node (lf 99517145063557) (lf 53331750363153) (lf 140754200477912) (lf 123156577386536))) (node (node (node (lf 24740957921293) (lf 15302516836) (lf 24740957921293) (lf 24740957921293)) (lf 11215841098488869093392) (lf 53332555816989) (lf 3391789)) (node (lf 6641530511650192507012) (lf 1135009372759752860) (lf 55531981545509) (lf 3228003)) (node (lf 1318945) (lf 128106595131529) (lf 139104127590605) (lf 1884167)) (node (lf 127004935774371) (lf 14698586323) (lf 1135045110511911098) (lf 138550008840236)))) (node (node (node (node (lf 1204359) (lf 116560447045686) (lf 1204359) (lf 1204359)) (lf 1044931881915957412) (lf 990910679573102740) (lf 17249050873)) (node (node (lf 14026940553) (lf 16913318012) (lf 14026940553) (lf 14026940553)) (lf 12550824083) (lf 123709890928797) (lf 3547567)) (node (lf 84628054144109948558278664) (lf 581699) (lf 9076843046387410583718) (lf 3424627)) (node (lf 2886000675) (lf 5436448837) (lf 1657385142991847472) (lf 15436283928))) (node (node (node (lf 13221601413) (lf 138550948364346) (lf 13221601413) (lf 13221601413)) (lf 1417261) (lf 53332287234073) (lf 3547567)) (node (lf 46730922074131) (lf 1107986125593821334) (lf 778271) (lf 3342667)) (node (lf 102815008776339) (lf 97926090784102505085681668) (lf 128108474212521) (lf 3473791)) (node (lf 55528894341157) (lf 647239) (lf 1859795) (lf 16644276252))) (node (node (node (lf 84122371432581) (lf 13893173320) (lf 84122371432581) (lf 84122371432581)) (lf 11745452199) (lf 6241869851) (lf 3211559)) (node (lf 99516339626131) (lf 2072763) (lf 9445746396616225063072) (lf 3490135)) (node (lf 6375612447) (lf 1646665) (lf 1941613) (lf 1105987)) (node (lf 125906229502117) (lf 123709085556937) (lf 1024123) (lf 138549740404776))) (node (node (node (lf 9961593105864873607174) (lf 2031823) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11879653521) (lf 53332555767885) (lf 3178801)) (node (lf 1677910035) (lf 4228341791) (lf 13134568224772871192612) (lf 3391845)) (node (lf 53328528777233) (lf 8560226109437932765320) (lf 1135037413930598572) (lf 16912449543)) (node (lf 100617059360931) (lf 1744981) (lf 208915598884956) (lf 13087703092)))) (node (node (node (node (lf 1597603) (lf 16644489270) (lf 1597603) (lf 1597603)) (lf 1044931881915941000) (lf 1540279456575832086) (lf 3162371)) (node (lf 1204243) (lf 12148170917) (lf 121510330736797) (lf 3227975)) (node (lf 720660063086346376) (lf 1630403) (lf 7047258185) (lf 3219847)) (node (lf 12013854883) (lf 7315628109) (lf 1007667) (lf 94568469331996))) (node (node (node (lf 188423) (lf 14227767363) (lf 188423) (lf 188423)) (lf 15906250925) (lf 136903762026697) (lf 3211535)) (node (lf 46731190542357) (lf 3691421721) (lf 12986944728738600517712) (lf 3293521)) (node (lf 981886983952629915) (lf 117111478853765) (lf 1925227) (lf 10201653272)) (node (lf 99517145063587) (lf 1695943) (lf 16712130791) (lf 100066832859176))) (node (node (node (lf 110512261111941) (lf 15436677192) (lf 110512261111941) (lf 110512261111941)) (lf 16040583343) (lf 16846135515) (lf 3408169)) (node (lf 99516339658901) (lf 1482925) (lf 13060772240729089523746) (lf 3318163)) (node (lf 6375596055) (lf 99135754527523827993837576) (lf 8389501029) (lf 1695751)) (node (lf 8412526040113757855906) (lf 941365585509941392) (lf 1007723) (lf 13087637548))) (node (node (node (lf 1302663) (lf 125358553464916) (lf 1302663) (lf 1302663)) (lf 3959857203) (lf 53332555702301) (lf 3473717)) (node (lf 87421443301523) (lf 12819325103) (lf 128108474179749) (lf 3539301)) (node (lf 10805829785) (lf 12175328519692063703106) (lf 1957999) (lf 94568200896536)) (node (lf 8486285992611741450374) (lf 12544182333624451366932) (lf 141304224768237) (lf 116560312827956)))) (node (node (node (node (lf 4630618117) (lf 109963645616186) (lf 4630618117) (lf 4630618117)) (lf 58826892337187) (lf 5973385289) (lf 3252619)) (node (lf 12013707411) (lf 1499191) (lf 9298154428528259072156) (lf 3424585)) (node (lf 972865490711134344) (lf 46734412161093) (lf 136904835916005) (lf 3441021)) (node (lf 55528088969251) (lf 15906513101) (lf 1666398938913718322) (lf 10469531676))) (node (node (node (lf 1237127) (lf 15301640259) (lf 1237127) (lf 1237127)) (lf 7449485359) (lf 123709622395033) (lf 3178773)) (node (lf 29139004465157) (lf 34638576050203) (lf 12986944727638820388896) (lf 3424597)) (node (lf 15944730714125) (lf 125908377182341) (lf 16040960235) (lf 11275395112)) (node (lf 125906229436579) (lf 53331750395977) (lf 141303956299993) (lf 109962437656616))) (node (node (node (lf 110512261243017) (lf 14228774996) (lf 110512261243017) (lf 110512261243017)) (lf 26941055115281) (lf 9224371956933029675162) (lf 3162411)) (node (lf 117110136316053) (lf 2072749) (lf 15772475619) (lf 3473761)) (node (lf 10671579287) (lf 119310502125765) (lf 68726792429613) (lf 14228185172)) (node (lf 1368103) (lf 6107603027) (lf 16980599003) (lf 123156845821996))) (node (node (node (lf 1187857) (lf 125359358771296) (lf 1187857) (lf 1187857)) (lf 12282405043) (lf 68725718556701) (lf 3424567)) (node (lf 711652314142883974) (lf 1564849) (lf 1044961022799544484) (lf 3408241)) (node (lf 10805813393) (lf 1925325) (lf 131407344681134) (lf 10201096216)) (node (lf 7046766629) (lf 119311307530437) (lf 17249050845) (lf 16644472884))))) (node (node (node (node (node (lf 1204357) (lf 109963377180726) (lf 1204357) (lf 1204357)) (lf 128104447385737) (lf 990910679573217428) (lf 210014908956734)) (node (node (lf 5436219409) (lf 16644866148) (lf 5436219409) (lf 5436219409)) (lf 12282388643) (lf 121510733455517) (lf 3440955)) (node (lf 2214797335) (lf 2105505) (lf 9076870068535266394310) (lf 3539313)) (node (lf 15100813457) (lf 1925339) (lf 1657385143260479568) (lf 116558433779736))) (node (node (node (lf 13221568645) (lf 125356808634426) (lf 13221568645) (lf 13221568645)) (lf 129205167022243) (lf 53332287332425) (lf 3457285)) (node (lf 7748434236364146507923) (lf 855784546461073558) (lf 794719) (lf 3244363)) (node (lf 50031738724379) (lf 55531042086981) (lf 128108608430249) (lf 3383707)) (node (lf 55528894308389) (lf 14832738445) (lf 2056419) (lf 123155772080156))) (node (node (node (lf 40134925950981) (lf 16912449603) (lf 40134925950981) (lf 40134925950981)) (lf 11879702695) (lf 1117015867454455960) (lf 3326235)) (node (lf 86321931657363) (lf 1532085) (lf 9445746397716005191840) (lf 3408215)) (node (lf 8117288054694580748428) (lf 12027628456416746422278) (lf 16846282987) (lf 12214919222)) (node (lf 125906229469349) (lf 5436416017) (lf 136905708339416) (lf 125355600674856))) (node (node (node (lf 24740957888517) (lf 1884239) (lf 24740957888517) (lf 24740957888517)) (lf 11879702697) (lf 68725718605909) (lf 3440941)) (node (lf 7822230218758660702340) (lf 1564735) (lf 13134568226422340206660) (lf 3309923)) (node (lf 53328528793629) (lf 128107132035209) (lf 139104127590573) (lf 1884295)) (node (lf 100617059377319) (lf 14295916691) (lf 2072701) (lf 100067638165556)))) (node (node (node (node (lf 1335431) (lf 123157516910646) (lf 1335431) (lf 1335431)) (lf 8560081976655523119240) (lf 6375923735) (lf 17249050849)) (node (node (lf 11879587985) (lf 16913465468) (lf 11879587985) (lf 11879587985)) (lf 1482805) (lf 139103322218701) (lf 3178821)) (node (lf 88520954929301) (lf 680003) (lf 9076870068535266164902) (lf 3252619)) (node (lf 11208532131) (lf 5436448781) (lf 1657384043480219696) (lf 16644243480))) (node (node (node (lf 11074183301) (lf 13422362691) (lf 11074183301) (lf 11074183301)) (lf 26941055131685) (lf 123709622493385) (lf 3383707)) (node (lf 29139004465171) (lf 1107989974220062870) (lf 123160269275294) (lf 3440973)) (node (lf 120407194820755) (lf 117111747322053) (lf 136904835670185) (lf 3506559)) (node (lf 55528357404677) (lf 778319) (lf 1859763) (lf 138548935098396))) (node (node (node (lf 92918464454789) (lf 116561655005256) (lf 92918464454789) (lf 92918464454789)) (lf 12819226795) (lf 6376087579) (lf 3227943)) (node (lf 117108525670547) (lf 12550840493) (lf 1859683) (lf 3539287)) (node (lf 2080595991) (lf 44535120453701) (lf 7315742821) (lf 1597575)) (node (lf 125905692565637) (lf 123709085556881) (lf 8389615723) (lf 98967589650476))) (node (node (node (lf 1187975) (lf 16912449615) (lf 1187975) (lf 1187975)) (lf 797232803100295312) (lf 68725987057749) (lf 3211569)) (node (lf 2080579607) (lf 4228309039) (lf 13134568226422339960868) (lf 3424613)) (node (lf 53328528744465) (lf 8560262138234951729288) (lf 1067481769849749676) (lf 16912539772)) (node (lf 127005875298467) (lf 46734814781461) (lf 1711436586065690716) (lf 109963242962996)))) (node (node (node (node (lf 873787397950718084) (lf 138550679928886) (lf 873787397950718084) (lf 873787397950718084)) (lf 1400875) (lf 1540282755513368598) (lf 3187075)) (node (lf 1812111379) (lf 99517816152213) (lf 139103053717661) (lf 3293511)) (node (lf 7969714099905612644488) (lf 1728707) (lf 7047258153) (lf 3375485)) (node (lf 15235080355) (lf 100344827939109294114897932) (lf 811091) (lf 98966515908636))) (node (node (node (lf 319495) (lf 14228676692) (lf 319495) (lf 319495)) (lf 11611185293) (lf 119311307448473) (lf 3244303)) (node (lf 29138736029701) (lf 3691323417) (lf 12986944728738600517664) (lf 3342673)) (node (lf 981886983952621714) (lf 125907571875973) (lf 7315742763) (lf 10469212167)) (node (lf 125905424130211) (lf 1827023) (lf 16712130743) (lf 102265856147496))) (node (node (node (lf 92919001391241) (lf 16644636744) (lf 92919001391241) (lf 92919001391241)) (lf 1450033) (lf 14967070931) (lf 3424553)) (node (lf 117108525703317) (lf 1482909) (lf 15504023779) (lf 3375457)) (node (lf 10805829783) (lf 99135754527527676485877768) (lf 7315693613) (lf 1105999)) (node (lf 8412490009117514285188) (lf 1008921229322190992) (lf 1007707) (lf 109962706092076))) (node (node (node (lf 1433735) (lf 15436775508) (lf 1433735) (lf 1433735)) (lf 3959873587) (lf 68725987057693) (lf 3506485)) (node (lf 100615582834835) (lf 12819325087) (lf 130307497435301) (lf 3359083)) (node (lf 15100813471) (lf 1695949) (lf 909419) (lf 98966247473176)) (node (lf 8486322024707295297670) (lf 12544200348022960848916) (lf 17249050875) (lf 123157382692916)))) (node (node (node (node (lf 4630683653) (lf 12482895930) (lf 4630683653) (lf 4630683653)) (lf 58827831877675) (lf 5973385241) (lf 3285391)) (node (lf 14161191059) (lf 4228309015) (lf 9298167940976408625308) (lf 3457353)) (node (lf 972865490711117960) (lf 55530505183301) (lf 128108608659657) (lf 3473789)) (node (lf 55528894275619) (lf 14832738501) (lf 2056439) (lf 13087506460))) (node (node (node (lf 1368199) (lf 1884227) (lf 1368199) (lf 1368199)) (lf 3154468903) (lf 136904298930329) (lf 3490073)) (node (lf 46731190509573) (lf 11585104751532957909034) (lf 123709890961617) (lf 3473749)) (node (lf 51129505521685) (lf 7822338331541218279556) (lf 15906726115) (lf 11543830572)) (node (lf 99517413531813) (lf 5436448841) (lf 141303956185305) (lf 11274936360))) (node (node (node (lf 6198790635083801870468) (lf 15033172047) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 3288703017) (lf 1810525) (lf 3244331)) (node (lf 99516339626117) (lf 2072733) (lf 15504007331) (lf 3490145)) (node (lf 12819095703) (lf 110514274869385) (lf 59930162339885) (lf 15033171975)) (node (lf 10846892702916925472774) (lf 5704933395) (lf 16980598971) (lf 125355869110316))) (node (node (node (lf 5435957261) (lf 15436873824) (lf 5435957261) (lf 5435957261)) (lf 12550840499) (lf 68725718491165) (lf 3211577)) (node (lf 819742003734659206) (lf 2105535) (lf 1062975421309026468) (lf 3441009)) (node (lf 15100813469) (lf 1794255) (lf 7449976937) (lf 13087473688)) (node (lf 89464347790445215167578120) (lf 121510330785989) (lf 1153060609606910172) (lf 138550545711156))))) (node (node (node (node (node (lf 1335429) (lf 12214460470) (lf 1335429) (lf 1335429)) (lf 128104984289417) (lf 972894631594852500) (lf 210014103650366)) (node (node (lf 9731940489) (lf 138553766936676) (lf 9731940489) (lf 9731940489)) (lf 12282388627) (lf 123709890928845) (lf 3522875)) (node (lf 2214797333) (lf 140750240481440) (lf 9076870068535266394278) (lf 3359091)) (node (lf 1335331) (lf 1053962173398220994) (lf 1657385143260479536) (lf 123155503644696))) (node (node (node (lf 10000375941) (lf 15436562490) (lf 10000375941) (lf 10000375941)) (lf 837765199746654370) (lf 53332287332377) (lf 3482023)) (node (lf 1220629) (lf 1107989974220161190) (lf 6510338079) (lf 3260747)) (node (lf 50029859659795) (lf 55530505150469) (lf 136904835899593) (lf 3408255)) (node (lf 55528088969221) (lf 1695823) (lf 2056403) (lf 125354795368476))) (node (node (node (lf 40134926016521) (lf 16913031292) (lf 40134926016521) (lf 40134926016521)) (lf 12819243183) (lf 1794139) (lf 3178785)) (node (lf 99516071190675) (lf 1532077) (lf 9445746397716005126304) (lf 3424599)) (node (lf 2214846487) (lf 927851487757353094) (lf 16040943787) (lf 12482723847)) (node (lf 125905424130181) (lf 6510223377) (lf 140754200363224) (lf 15436415016))) (node (node (node (lf 42334217805837) (lf 1884367) (lf 42334217805837) (lf 42334217805837)) (lf 11879686313) (lf 51133398294557) (lf 3457325)) (node (lf 7822230220957683957892) (lf 4228341815) (lf 13134568226422340206628) (lf 3342691)) (node (lf 53328528793625) (lf 8560262142083443769540) (lf 130307497500845) (lf 2031623)) (node (lf 127005338443943) (lf 14698569875) (lf 1711436586065690716) (lf 102266661453876)))) (node (node (node (node (lf 1335443) (lf 125356540198966) (lf 1335443) (lf 1335443)) (lf 1044928033423917192) (lf 1540282755513466950) (lf 17249018081)) (node (lf 14027202705) (lf 3557072917) (lf 139103322218653) (lf 3227973)) (node (lf 119307280507029) (lf 811075) (lf 9076870067985174806694) (lf 3449251)) (node (lf 12013838499) (lf 6241755205) (lf 1007715) (lf 138548666662936))) (node (node (node (lf 13221666949) (lf 13423370312) (lf 13221666949) (lf 13221666949)) (lf 11068532859376786292772) (lf 136904298930389) (lf 3178765)) (node (lf 46732801122323) (lf 9076653868811560468630) (lf 122610177917086) (lf 3457357)) (node (lf 120409073868947) (lf 125907840344261) (lf 1049465172316979368) (lf 3539327)) (node (lf 55528894275589) (lf 909391) (lf 1728691) (lf 94569274638376))) (node (node (node (lf 92919001325701) (lf 123158724870216) (lf 92919001325701) (lf 92919001325701)) (lf 16040452267) (lf 104576584825608357357961242) (lf 3309863)) (node (lf 117110136283283) (lf 12550840477) (lf 7181475939) (lf 3359067)) (node (lf 6375596059) (lf 44535120437257) (lf 8389501035) (lf 13422362631)) (node (lf 125906229436549) (lf 123709085524113) (lf 8389615707) (lf 100067101294636))) (node (node (node (lf 1302673) (lf 16913129596) (lf 1302673) (lf 1302673)) (lf 1466419) (lf 53332555767837) (lf 3375413)) (node (lf 3691192343) (lf 4228309023) (lf 130307766132933) (lf 3457381)) (node (lf 10625473221738958618640) (lf 8560262142083443769480) (lf 1135037413930401964) (lf 85772107743256)) (node (lf 127005875364007) (lf 12544200349672429731908) (lf 1711436586065690716) (lf 12080242740)))) (node (node (node (node (lf 1089541) (lf 12482797626) (lf 1089541) (lf 1089541)) (lf 32438747504683) (lf 1777753) (lf 3195139)) (node (lf 1812127763) (lf 12148056213) (lf 9298167940976811344028) (lf 3375433)) (node (lf 972865490711134356) (lf 1859779) (lf 57731139051561) (lf 3391869)) (node (lf 8338730055520019054755) (lf 14027432133) (lf 811059) (lf 100066027552796))) (node (node (node (lf 581639) (lf 15033172035) (lf 581639) (lf 581639)) (lf 8707655931444491223180) (lf 136903762026649) (lf 3260687)) (node (lf 46730922074117) (lf 3557105689) (lf 12986944728738600452128) (lf 3375445)) (node (lf 1286173) (lf 125908377247941) (lf 7449960491) (lf 10470088732)) (node (lf 99517413499043) (lf 1958095) (lf 16577781943) (lf 11274838056))) (node (node (node (lf 110511187435657) (lf 138551887888456) (lf 110511187435657) (lf 110511187435657)) (lf 3288719405) (lf 14698569883) (lf 3506473)) (node (lf 99516071190661) (lf 2072757) (lf 15772459235) (lf 3408225)) (node (lf 12819112095) (lf 99135754527527676485861384) (lf 8389500973) (lf 1695879)) (node (lf 8412526040113556504708) (lf 1728595) (lf 1007675) (lf 13892943916))) (node (node (node (lf 1433759) (lf 16644735060) (lf 1433759) (lf 1433759)) (lf 3691405331) (lf 68725718556749) (lf 3522869)) (node (lf 100615985504407) (lf 12819292335) (lf 1062977070778040516) (lf 3285391)) (node (lf 88521223381137) (lf 1679555) (lf 909359) (lf 100065759117336)) (node (lf 1384489) (lf 12544200349672429617172) (lf 16980599021) (lf 125356405981236)))) (node (node (node (node (lf 78582687194285503361908741) (lf 13893058618) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 10994736874783114616866) (lf 6510288969) (lf 3293443)) (node (lf 10403111059) (lf 11437260579116744491030) (lf 1826911) (lf 3490121)) (node (lf 1269787) (lf 55531042054213) (lf 128108608659625) (lf 3506557)) (node (lf 29140078370853) (lf 15906480325) (lf 2023651) (lf 109961632350236))) (node (node (node (lf 1630343) (lf 1884355) (lf 1630343) (lf 1630343)) (lf 7449468971) (lf 136903761928345) (lf 3522841)) (node (lf 46732801187861) (lf 11585104751532957909018) (lf 141302345474265) (lf 3490133)) (node (lf 51129505521677) (lf 8412634141899923931268) (lf 16846266603) (lf 12080021511)) (node (lf 95119098552453) (lf 6510223437) (lf 1153058410315186392) (lf 13892911144))) (node (node (node (lf 7379382255801213173892) (lf 15034081376) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 3288702993) (lf 53332555817045) (lf 3309867)) (node (lf 117108525670533) (lf 16980025501) (lf 15772442787) (lf 3514795)) (node (lf 14966579351) (lf 119311039013063) (lf 139104127639781) (lf 15033491552)) (node (lf 10846928735012479320070) (lf 745555) (lf 16846250171) (lf 15436447788))) (node (node (node (lf 2214731785) (lf 16644833376) (lf 2214731785) (lf 2214731785)) (lf 12148170915) (lf 123709890978005) (lf 3227961)) (node (lf 1253401) (lf 17248542897) (lf 1062977070777794724) (lf 3457393)) (node (lf 10805780625) (lf 1925327) (lf 7449976913) (lf 109961363914776)) (node (lf 97318121824421) (lf 121510330785941) (lf 7449862207) (lf 102266795671606))))))
set_option maxRecDepth 524288 in
private def p2375948 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x28ae2cb84e6945309a403c48b18e4a22c2513c00109a6188434486e6944b03cc1f380a48447088c0cb4a238182186609480010c321902510c9cf0bd527de40f89f6943f016c08e4a1d8ee206943c44193832616c250dc4ab095223721f6c3ed07dd0d36259834d081d191e035816f0c621c443234a19876a0ec42644a178b9617aa37bc37506fa126a31bc6f70c6d28562b9850c942706943ee4a11894a208a507c2e513e10d06188834087db16541f684e8941b0edc1d9850c92b30aa415380f712b1282e07a811294130bdc1534a0785ca28162b9860294070be417b8078940306ac0cf87c493ff00f401f850c923709ac48d49fd80aa024244cc37b113127ee1ec841293f30f042c6449d89aa141224bc49d06f2125a31dc0530c7527de3a4807893eb016410849f384e60a42250c3df0942103a4f8c5cb0c09184e388861300011a3e386868e93df129425949ed80b6084235fc6bf0dbe1c7c2e585e692270d4420781d90d2d1b1e48986c6888b1254222840a93d7174423a85ea8d571aac1b949e98b42100a22dc48308b5080615282010531279e4eb89730bd5279614c89e38b5e101a4f0c02506c6017a4efc5930b2e17bc4eec6ef09cd276e1ec841b063e0fcc49684e493b310fc296805b06d9275e23683f093ab10e42e349d38b220fc24e8c5ef139f25cc1f849cd8bd2272e465858c9393078446d49c78a5213ea335c2630cd601aa4e2c6ef09c924f60b484ba8ddf24f437749b9885626e231fc5530bd118ae315863e8c6718cc03549c38a4216fa4e0c1e9054d26fe2ce89bd8c16170232ac70f0ca926ee07482e5055126e61e084ba936f0d0c28546a58d4a0dca4dac52d136710fc2e249b1863e144c2764135813e04d24d7c0bf08de26a24d6c4e90b2a0fca4d4c425135126ae18f891093530c7c1fb49a7887a170a4d2c51f09f11a9e05c83f2887710ec4b3467183c20a9a30ec3730c3a1a9a09ac15b026918f636f863c8c4f0cd427d46238ce219cc31186270e361bbc4d1c5ef0b1e139a4d0c98d038e083c27c84fb073e009419e499f8a320f041aa49658ba20b9c4b285e8933b144427681ab034a1f7c29187ae9337172c252846d0c0a258c2f5499989ce163c2f449918b620b0c1f1815b02611b0e241899083b31c9436141d383a6001c0ec499782fe09ac18349958a5218ee0e3820e8187000406186130e2218ea4c9c337080526461f18408931f1354198851d09f526360e3833b09f5262e0e384fa931303dc03c48b7916e1a024c3c3e30805261633c8714930715142d846a181b2101a30ac6150d420dca4c0c3490a4a0d1a4bfc5cb0bd125f61398291115a17a24bdc3d9082125e62eb82bc92ef164c30249758ff6069444249738e361aee38786ba85eb099c17a4971866213da4b7c4d909f11a8e351837292db10cc2e242f583620822179c2f305e91c8e25286048c5b129431687230c0925ae296890292d316ac20249678796132a4b2c60512c7231438a496184220634109495f88da12ea4aec2f10551256e296895492b3079403c4957886e035408c49558b6a17124a9c8b50521254626a84f6929f0e7c1ce85fc929b07a4107494b92420db41b7832f07a925262e5855b0bd1251e1f28406928b11ec4a1c5d10bd524de2d98348922b24dc48a49418b66222a49fc59f09f12476118891d0bd124f6380871c92770b5c3c74939866213ea49bc36f06da0cb41ea4935830610f408d493389d2248e49186ee92630054497c31106260db217ac2f500f124b637787010d79249e0f2892705ee24ae2d182ac9253078414282a482af091c0ab8078924f0bdc152492584ca079410849238522189c339492187620ecc1b7491f887e23fa48ec71d0ccf1c04333491b84ca01e248cc58d09da1bec375c7190dd5245e1f18404922b0dbc1b683970681244e31186d891ef16ac26c88f7080d24461ec83f2921f148c429490d88f617ba331c7190cc52336466867091eb033c47a490b882e1712484c5250a5a2222466c70f0cc91ae646686b8920f10d40648118920b07043e64903887e171a41ac8350029240621f843b10fd23fe30585c691fb16ac20148fb8eb6216c03c48f9887e10d443b48f78192005247ac3e501491bb638786ec903320643a4801491e70b5c42b48f185ae1dd2477c60d099523b63fe860b0ff523ae2da85c291d316cc28d85be91cf14a42e348e58c02238e46286d491c3129420848df85ce181246ec06b06e618cc38986a291b70a9c155815d01f523662d1829891af16ac1fd84fa91ab16cc28d85c08dbb1b7c36e48d38b7a13cc20348d1886e1712467c4b50e2f1c5c466c7190dad232e45486fa9193231437c48c78a221712462c7250e45230e13d82a8918318b43618410917f129425a467b8e1e19ea45ec41111771ca445cc70f0d8d19de31586768e0f166c2f58707116f1c9438a48b58c5219d2459c0c907ca1012458c7070b3522be23a84b4915b225c38d46298c521afa455c3d907e122a638c8716914f10dc2e146798e4a19e2452c005001e0752451c00100d6185c38986328c37000430cc61b0c31228638086ee913f1c6435c489d80020dcc30c870d0d49226e24485fc91330e1424d48978c4619c244ac5d10bd119ae31887110cd5224e40d882510420c7c1f7438387060052448c0ef0842104a447c3310805) (ReplayFast.packedGroup 6 0x209428d882695a3172c2888a9114d12b3e357858c959b296c2ad8acb91421c742f44ac98bd2232c2c246b583b2231420786b50c012aa6059847b1552251252dc55b14b52b1e38f86dd0e361aec38a81d9084e0402562c5b30a161414561c25103e11aae272859507dd191615f80970a6b0af415f85350252191435549d58a4e2752560c55704ba2732472c8e509652afe20e846d0bce2af638a871b0e3e076435d86dd02012aee3ed8ab985b21e9255bc79505b21f32488c41d12212ad6213846d1552179a559c27b05312ac6140827f0dc92abe20e88aa92bf109c1e3816d12bd2ab61c2857a820311b41ec84a513ae104408084b4954711b41e085e706ae1a6c38d4a6194c21fb2548c4290092154c18f85e90e361c7434d86bb0dda1abc1a98357151e13b455184e5152a00dc18583bd034e16541f783f308ca2a42555c3e7050216c2554c71b0d760fda126c24d04512a9e38d86bb07dd2a962678a5a9547133c2724aa18d4a134430d4a818d160bb454088dc953f16dc26e81ed0a0d2a76173860295370f6c1f74a998aea180a54bc2d505a61e4a0a6c14d057d1b8e14086e2952b0ea41d78584951f1344547441383b2104a549c4d909f92a46055889c85db0bbc1768632951f066c2734a8d8dba12e2545c315062e16c2544c3bf08d612ca1c7c3f1071e0fca538c3db08be128c22741538bae054c538414b8292052c3024a87875e0eb43004a858bae129c5384a838bae0ba4540c5770c0529fe258844294fb0b743c84a3d887228f253dc27b05fa0a9a53cc4a50c0129de28c89f894eb0adc3fd454d8a9a133c2734a738aea15342c34a7185d61812537c32f0a3a13da536c8c90b0d29ae2db88888c2b08c41178069043a18543174a699036299e290882694cb0d1c2874a638b6a1702423c009108d284e0cf8a128d6b0d0c2b985048c43188435a4a618a421fe252fc92d09cd29762b1855f0cf71fc433d4a5b8346139a52cc2a70556057404c80fa94ab227c52a4a578dba1c0a52ac427016611bc1f84a5385ca24da528c4d50a3613e2527c35b09ed293619a84f6949714142858a4984a215ea523c0af01822272522c6011176103a48cc25d0aaa0f0448c4a43852202fc520c2dd0edd28fe3c488d50f150d4626a869d0d5e16342c5854b0ae613dc282831906860d4251ec5210b891a4e30f8693068928ee34d86fc935b145c18f89ac94730ad43c64839801220e251bc4a3094e237212dc25b00c608c251ac3dd07e119ee009801100121b7a06ec67b0e521c8a065c0dd01961b924cfc555136126061df88dc92fb14dc10fc0010cbe087a4a5c5b3138524de2eb8722922b284425a4847802600443684843809210ac4cf483f85ae1fd241cc01300221b9241ac217114520be16b87e6900709742c647eb88321e1a3e9c5d70c091ee628d84d50f3b13ec27c839f06791df610c89788eb7056c04f80fc8eaf135c2d8474d87460e7c2044091809a0242095c28b07ca03cc09580a48e7b17c42f4846908fa173435247378b4e101a392c5af08111c663c881a50f4d1426284859f0a191c4e1728711894a27c2387c94b12291c362e8897c802b1d7c00a46f58eda1bd2373c7330dcd1b963b486e48dc71d1437146df8e821b7a385c75b10691b4e3b286d28da31cdc36846cf8e761b3a359c73d0d651a263a8868888b7176c22d4709876626021c3c757070d0c4e01f83128e03094c49746ff876624da1a4c3b306910d1e1d98346868b0eac1858344870f1d341c3401380260e1a004c009070d00460088386802b20e400a46f5908e0052373c77d00291b9642180148dc7200c00a46df8fd60052369c83f00291b463ce80148d9f1ee400a46b38fa60052344c82f00290e061c0801486270c4c00a4315862a00521bbc37700290c461888014862f0c5c00a46218d121882330c6890cc1194634486508c8b1a2432243738da60dca035c6d300d5000636980008d531b4c35946958da61a52351c70d0d5119fe386867e8c9b1c3432646938e1a1a4a345c7130d45185e38986168c4b1c44312465b8e22196a32cc68b0cb119a634586688b371c3c2cd469b8e1e1a6a356c7190d591b2e36f86ca8d3f1b7c34f46318e0218c200fc701003d1abe38086fe8d3b1c0434e45398e4a14e2227c725089d166e385859a8d5b1c242cd45398dea14e2269c6e509a51aa637184d28c731b9c269444f8d9e113a31ac6d1089d0e5635683948c631abc1ca43738d520dca035c63900d51896318806a8c3f18d4035401f8c4a007a000c61f000118863108000925f14ec2bd434d883e0d3248ac92f1229268600489a091ef0c5c47b4a31883a28c222dc3e308b52606189898083bf00d40ef41dd806a0772269c30f09a50cae184832a868b00dc1a243c987520f224f0c03913c1230e2da88c2926f0c4c49b433d86220cf2030c03900c1017601c805c80bf00e402f43d387620f4a1eac3b107a90f461d883d081f700ec07d40fd807603f20f9c03d03e507c601e81f083eb00f40fa43e9862a0fa219fc311067d15ee1db857a895f0ed425744ad876a12b21a4c31306910d1e18983469467274c2f54a3187b203bc20846378c6e01aa353c4e30d4d185e30b8000945f013410446838d061c6439346878b0a16342ba826111b91a06345868682af1c94340408d811a055a516c4d9032d)) (q (ReplayFast.packedGroup 6 0x1712449c82f112620aa583c82f105627c458885c70c1e2842579cb1115e52bde0bc80d5022d2ad623685ea9127105c4494a918bd617a41c984610d49224e21e8437166e2082343c77903ee0d2c2a18749068e209c2d98a9111261a1c30785c28d0f208c4138543069607dc3a4834715222094417882b0aa6107c28b85cb0d0d224e412882f1056105c21e8437104620841ec8892952316cc28d84d514d2142c5628437000e06343ce4a698b66146c2e24819863e244a363c8a90d891afe36384b28a87150c5318a69105e20ac40c88250b962c1c3da85430d7e1f9c5318511105e20ac548882307822b0455a4a9196a62bdc3bc8b070f6a150c53185110b6a170c417882b085e20845a38a9115c7163c4ed48198d7e1f9c2a18a6311aa2d540dd81cb039e13cc40c87d10d7e1f9c56b8b070f6a09745a98af70ef2150c35f87e714c614442da85c3105e20ac5ab80a7168e2b8c41080a1085e1024411845d0782272a5aac6bf0fce2c1c3da8ab3014e2d543e8825d05aa1e645abcb530a86298c28885b50b8620bc4158b57104210bc4118b59878211d44e54b5796a62bdc3bc882f105611ec2f8871b0d762aba5aac6bf05a61f9a5a9c6bf16972c743f34af78b6a150c2e18417105e20ac453843f087a208440d882307b2224c57b4b4184ba272a583c543160d2b462b98a78954716d445346bf8d7e20842a185b5105e20ac47588a7085e1de44118ad10fa20b643cc847502d22a8a568c6bf1042150c475842f104610cc40d8a63105e20ac2e5851107822c4456087b4954710bc55146bf905e20ac2a18b4b0d7e20945a887b5168210f453183eb15a12d462da8b4f8a5217025a0cb4110362d2c20b882f166e20aa4e5c9cb0be12d0635f88250a8616d429385c08d7f2d2c20b882f1056154c5a7881b087e10e43bc8823168211b435f4b4f905e20ac5a584170a860f644498823087a1de415b8b0891270c7c289834b0aa613841f5846d11261af435d88a10e3613945a6c58f0bcd2d2e2a188ea96931bb438d897e968f02e40598ad70fcd2d161fd8adb0b611736296896c8a9f153c2e685e8968715dc2ba88dc93cf0f6423689e696830f6405c89d6919f233c2f54b2589b615ea551c82f1056172c48a87170bd52826010802d041d205e0128031041d150e40b87790b6a2a8c53d87e7056e1ed45888b250c1e208c40b8779105e20ac5088aa30b6a1d2453d87e7056e1ed45a08727113e1cb436586dd020220842e28433068e209c286850b0a8616b4504857a968320bc41585cb0b6a27c453c82e50ae60a9c41385ad0a46141a59fc5290382082a551c8170ef22cfc3f382b715452cfe417882b0b96183c5088823102e1de45928b1d0bd21c7c36e82d50f322cf60b488ae963b20bc4158557156b0b4c3e84aa3963a1ed2286c5230a1904262a9831f0a262ad40848aa29677154c28989cc96731c5c2f84aff92c625fa40bc60f164a16d4417882b1046205c21f85bd086e206c410846d07b228442e583c109661b5436b889f104e2bfc26a86b4966f0f64411846d1422172c2f587150e361c7c0ec86bb103b1b741a683ee902f16d42e28511164a20bc41588270a42146c291881b104a1ed42a98b370d0d1d1e2f3871709651a1e41183c1105e20ac3a38817103a17a456489cd0e2a1c7438f823b118a1abc36e8a110e462cb4259814908e211843434b37905e172c41546c78d8e103a592cb370c1e2c944114b37882e16d453385c4917729e445d8414966b10e42e24b3388ea285a598c5b515f52cbe14285b703da0aba596c3c109711ae635c84b4917b0a9c15582e501d222f43034b2b94a20cf619e84f68c4b189431780689653144c26a8824964f047404c80fc964b107c40d4b23863213da544c8c514f111ae235831b15122c8635c83ee9637174c58d4b1f87b2103a58ec1e9104d2c6e2ea88dc963317543914b1789b616c258ac0d9080e009408c4b1386661a824c0c3c71301291e22f846b148d0cf6018833c96131ed4583c827160716cc29185c096030f0428c858a95fb15542c349c38b6610cc4e1482f905e1de416b87e715fa209c29182b70f6920be305882f15ef2bdc412482f96261ed4581843710422bf458386bd114220bc5848b00905f06944174b07960610dc410843f09c22c1c4118aff08de0b743cc4b1395fa2c4629188269607182c5814afd8c162bf2587c46f161b0f641f8840f1617227c3624b078c122bf4583843d0ef2209c29187b5056e20ba584c2db0aaa1f42583c60916052c1649683ee96072bc42e14b01936229a257fc3d907d6206c20d889295fb2bc42e04afb885e170a57cc27f13911cae1a8872a95ef235441348cb85322794140827f11952bd626a850a95e71714578c5b3104d2456411841712292bbe2d7840495db01241ab4aeb886a101a465c33b062117b62f688cb0b1104c616182c902612ba629685c4939f02cc23d89cf12892b9e13d82a692bb0a0c4ae4ae588de2b860b48427117e11bc0598ae095c709ec55988c30556063417b81f295c31b5c44f8aae95bf122c06a8404805f00bc19f498994060a9c15481ef13112a962a88aa495bb0f7c1f0889c95b70a14143831081d703b407588a295b30cc427d85ab080d2b46568877895af0b543cc48c98c0223242c24ad195a2208256ac97f15a7232c2c34ad195a2) (q (ReplayFast.packedGroup 6 0x2ddc25284190afe22e44bd80e913360b9414e88c30eed15fe20c846d094a172c38d86d90e52179c259857f14f106f62e881008207040c29689550872105c53185b50b9a26f416a82c5141a04042eb81bd10ea2b1c44541bd90e22e2c3d283d91739040e2968103037a2ba45aa880d157a202c423cb9b0b9906f608185cb0bca14b44a081bd058a04041738ae9108e10cc2e6859f12722d8a423cb5d05aa211a574c52d1745211e3d1887102d22dba0dec52d037a17342e08b5d0c1e2e3a0dec52d05aa0b1408082e7037a105c219843916fe21c20dec5b3037a07142e58af3171a2d843d488470e452506081852d07d62d745d185cb157a0f645ce8b98820714b408189410b9a17045748b9108722e845c5494185ae25025d1c43915e52e862528a31058a22e4080872916170b9c49b41038a5a205447f8b0b086610e4405880d02d2040a5cfc55315a92e76059847b14412e6e2d988108207129420e810308de2c2e16f879693af0f645cd8107020a2c2c4eb4b9b884211b4081c4b50daa1b5c0ec889f12f6040c5574b9985aa1e92483c6290e36241a544ca890cdd2e5e2da85cd009a21d25cac5991465013629685b50b8a07a410883610a122a840264b858b6a14b45c2860b10de222c0f482110046016450182a7050a0a1c37a4a3394660a42585cb0b12f52e4e2e685b30ff12d6e296833112e2223c1b68367074601645ad4b918c1621e25c7c87105aa2dfa5c6c5b310f92e2e3058880957b11b42e58abd0bd52b1e2368ac7142d2e2640582b30fe52e1e3fa82b310192e1601c803d04212e0e2968a6297030f64059847b0ab627425bfc7a316fb172c5bdc4a5119d2de62e58b7294ab29543624b778f0a2ca42e642ed85da18cc253860496eb07a43c5496192c207d25b9c4a503b223144bd829d0e452dc6581878a969714b45a54b6f90e221e43d184a508ea299a06ec0ef05ce03745af4b6d807a21bc3fe82b3102a07840f286f516af0a1c5ab4b6b8fe61fd43fb8553157d2da63f882b310112d5e5018b5700f1233e23a8169119d2d9e40882b30ff12d96454894896c716cc2da881111fe16cc159888310fa16cc25287f91116154c162896502012d862d9842110f92d7e13a82e7053d2d7620b8af30fd71fac20e842110e11fae3f5878496b72bcc1ea4b5781f20aa25aac4170eee2bcc210880c96971714594c5b30f152c862968b1d80b6084a588c52d00b2084a586c15b01f52c2614281ed05552c1e030811a949f045c010811a945728ac1484a338cea225c314871b14651c0626a850b0a0e1c04527834695e311ec5574a3d850a0c4a514c20b0112083a508c03f115e236c1078211000a003c13481d6941b07a42918b030b8a105c5088a0d14520a9c15285ad04de0a14141803b0a160c4c0808343068e22bc21f85cd147a083c0cc81bf0c162654578876f0f4a1e8c3ca87ad094a02e42368b0c95e32bc458387cd0fee1fcc47687750bae155455f4b07960a0a4433a88970c521c6c4f5887908de22aa582c0bf01621e12578c7870fb6220443d87f5016215543864a298a4617144ff8b0303d2094c592850b007e22bc17f821093ff07a4291850d0a0e27fc1a385ad087e236a506ca110a4617140f48a0d000a002c007828705560a9c0ae8af10a1a141c45784d5041e08440eb824714512bc60f48aa095bb172c23a88ce95430a1c1538253055602845928983930615ea53dc4d5038e06d4189850a809b00e40f48523141a143428585a50b5a137415582a715160574129804d00f128460f48a7b160522be1b08346908f172c393872d11521b7442389490bd611d43ed48478f1221ec0b484a5115d1e863d0884693a7165418f8b051361262659084b2925716cc29185c4854b24ac152491590d6157c2b18838920f274c2f3482f87e61654272482b878212ca40dc4cf15410ab61358265140601e407b82ac8fff03d448347e793ba25223dac463094612ca346c5b71311184e309868d06551d2608e815502311b1e326861e8d0f067430d417b834a13b2040c17b010105c60808828810305c403c407f810201fc25c454395ba22c2080c82f1056172c34386c70f6a150c12a826710361f443078557104617a45aa87150e361c7438f81d9118a1aec35786dd020116262ba85888a871b1c3da8b110a861ffc3438b0705ca2ca436b882f1056172c3a485e90e361aec48a860f10462d5415987e705aa1e645088b3c922b150c3ff868705661f9c417882b0b8e0c1c16a81630f322bc4410842f122a11d44114b078a861ffc34382b30fce20bc4158b07163a25fa583c5430ffe20bc415868705661f9c36387b50e2a1c6c46286bb13e22c1c5a58b0910452d2e2588a10965320bc41585cb11521d242f44b09885e2bc441047498a861ffc34382b3169504063a481011041206e3638b088e931d2436387b50c1e208c417882b0b9629e44138573162216cc2e6881b068e0f042828b290b192d56210868696a7154c4bf4af195e21a1c417882b155e11ec56b4af195e21a1a5a3c71512fd2bce30785c6942b0d2c1e08519068e28544644af181662b5a536c5b31479299e30288e3096928ee53686029127163451d83568d8f1a1c2a182b50ffd1a1e343881b14ce1de4343881b15e226ca343c7790d0e224c3da45cf8b9e128436385ea9127224c5794b378a52) (ReplayFast.packedGroup 6 0x1ff43fc88d50fee1464024842b020a15cc2ba844903360b9417881010bae12ec271c3c10b1a18b437c419b91aa1fdc224851907820d2c25d8893063a066c18f87f2833712ec46a87f70892163438286590df216d42e187410e7e1fa43f78347094a0b2c08085d70a0216b41378285050e143c36f81db002e07f4271819b0a8511262aa84488a030a9c154850101d216c41eb83f9082217f4364854b159d041615b81e5078210ac29c86f90e06076446286dd094a29e425c8591020a104229ccb0109770974224c2db0f99079610d81e5089212ec29c841708661fcc55e88ed14c2298a29cc1e50436112425d8a6112aa086a25dc5b5056e1f1c29085c5137a105c21984a50f96275c3e044498f760adc3f641e5843616d407f804d03ca215c48789bc83cb03fc02685cb0ea216d407f834705a2079457f8a790ae6214c0f4850c83cb152c2a9855710a21f54294826703822cfc10984f909fe0794012805f09ae021c11b82c70451086e07f899b05de013410d870085df1fec145c2b31025086e1a5899b01fe262c4db89bd1282172c3a187e50e822d9c10d8b89068e0a2c3fb85530b961d0414587f70a26129439f87e90fde0f0421588c90ae615d42bb85050a1a13342d5819505de139418c874708ba11d422484090f2a037c18b444988ba11d420480cd0f290bbe07784a50b961ba437881d9118a1b742088723096612e422482ef08e2128e0b688dc851713544c6850b149614140ed81e30706151406e83e50b620a2c080421b8e7e1fa43f785cb078210ac084846d0fee135448285e70e2a1c6c38e871f118a1aec35786dd096612ec4af84a3094e041c1fb83f106320c8418d859507ba13ec5408b430382162429c86030f9a08e410d88a2920b152c2ab890514a11d0e5b38743133603fc4c589b7137a250415989c90b96179c1e0842b0e3e1b744f74743856620043a1880701fe262c4db89bd1282172c1e0842b133611c423084a513fe1c5438f88c50dba29e425c816702da2d0a4ffc2b312fe27262a9880f0a96155c52881c10f9d26de4cd852316cd266e4cd87e5056a1ec24cdc2b3056e1eca084c42b0b9604224c5c5b316cd250616787fc9217154c2f34233846614ec2b748bd89ba078c283484796ca1c9a168c00f05a10f0e1e184b88fd70c74191889c82bb0aac0ae82a6859f0b3c3c747338b961802167c2b3102906f616781bc8e03201415987ec8d570f6423d80b313a11a9e1f485b086d710ac1e0836a8ce317bc38d86bb0dda1aaa249c1ab05210a3e289831f0d761bb4417828f136112160d981c30629040e4c6833b0206135c2498485001106f60de85e8873b101c202839d067d15fe01d803d05550dae0b48475167212ea1b0c19905310bfe105802304210b4614289c8848f06fc10941ff850a19c2081c98d01be16ac20440f987ca0264204404d820601342e585d7020203e416587fc81f301342e580f90a5a0acc12385b50b9a0b440ff852d15d226f444042d1937a21e2123c04d0bae04042e582cb102907fe07c804d0b96175c08085910a5a0a0c2da841d05e226f415480e9059212944bd8a550f59013607c8103009a07fc12382b3108e2e242968ac7102a2e6c4de424781f2040c026824717261fca123cac711da2c0c3fc4203972a28820ffcb83009a03e408183610afe109c0ff8203157a14b41688b850415080e2968053042608440cc81e9170a1fe42138273040507fe29685b5137a099c17f81ff04ca09ac213852d0b6a26f455e876d10de2db45ab82a7050a1bd20ffc4270b6a1734296800300a62b1c3fe87e304e602e41ec86a7054e07a40ff824706920cd427f836b09f614f41cd856e8d4f12942d686a7052219bc35a888a8d4f16b40cc81ab0c4e221a2bfc52d0b6a26f42e688790afe0a1c2e28b9704ce1f642ab897f0e2a231453c857313fe21d22bfc57f05fe2e5a2cfc55712fd15fe2da85cd054e07a443a43618a5a16d448581010b6a0a0c17882a703d214b44de85cd009a03e41648361157a222a1b0c87916f61e8a168c52d0b6a26f45b68b851621027e04f8b0c848f21d444584b116d602e44f34203817211b4519404d848e16d407c81030a5a2cd42da852d0fea21f450682c9137a040444089550b6a173443883d9082e07a429682d110f61354026850704062a8453d820e85a309cc05c855312fe1c3438a871b11621aec353424781f2040c2968ba3170d03e629680f917461e1a07cc1030afe0d842da80f90b96175c3c781010f160b4450640f98f1607a42da85cd0f0a12c43c187330a5a171402687eb094a0f642cf85730a0e27fc28485ad14220aac15380f9048e01e22cfc8bd148a16b44db43618eee2dc4305878f0f1616cc2e683610f0a1c544a0457f8a5a15fc3bb87010b6a17145ba859e8e0316b414282870dce0cd44c5459f8e660a9c380878a8aff15fc29682670ee6167c3c78b291379167e2ab897f0e2a2ca41b0457f82061dd4399857f0b3e16842da86ff0eee266c520878508662d6a520c27107b210645b9866f0d6e1c544a0878f148611bc5204a4387e20a3c521499b8b96175c3c782cb020115fe29685cd0f0a15fc38a8941137a1e3a4a0c5cb156915fe1b08777009a1e2a1b0c4b10a5a17344de87850fd62de43c7420386c2080c2854103820624ec081857f0f0e10e45a5457f8206)))) (q (q (ReplayFast.packedGroup 6 0x268618f88ae932b0cec392498b88da0fda4c0c2730925257e2ad81a312391b8e13f86e2848718141218600928310f42e349258ab60c7c33849218ab606ac2e889f3115a17ba48cc47b07b2106c510490f95160e0c1c085e2920b155c23d831f083619c246dc60f1661233e2d584f69177015408944e38b66138a457c1a3115d1c2600687088ae316dc506440f87660edc284434d88da172c2f58715118a29e420c81d907b21294207871b0d760fbc38f86dd069a1c8c121897b02a20ebc01984b50966020c349456b8ad60dec2b848af8a3224623f5c3090fd5228e20c8b72912716dc5504839875e2d0a414c3a9130111ae212846a81d700cc07547e5875a286a3dbc3ad146d1c3e490870e81bb175c06e474380162d5a395c41913cd184e18486128e13003c57c419b83362682221c51f14f50b4600682d084d309a4221450d8b6614322eac5d514e11c0626a8a6e843710c410d46ff94ea1f22370ca97156d19b6435883882570324095463b807e22ba316c03f0e110d2601f86fe83e700fc1a44191832207ca122c4c908a212ba0fac04f132a084c12281f48b13035c0e18298868f10dc00285b50b4203640278b150e9203f2161c08b00b9098e19884068437168456f415b872e0f4a098c2c302b604c2083c30705961842040c08103ca086c53a87c9020e22142528263068d14e60cd82a708930a1c37243478ed20d1c444826b83d216dc0824107894a09ac083842b0e5a1b7459681690f560b2441482730891037e06f86e4889310ac39686dd165a05a43d582d9089206ac3f0410784d6041c3f082c71052294c1638829111216dc0f482a70b5a14e22bec0b90a870c7c1f945398bae22241a587690c0215cc532410784d622240f485b7020e20a4222c2f105060a9a083c555035610ac2588445020e2cb2222c2730aaa06ac289834b01fe1b8436b86d90cee1bac454828f052213b44a48877014e02c418c888d088a1eaa083c169020e1eac386850185ba2232224c42b0e5e1cb433b86dd0522041c5964443837e28ba135c855094a098e444886b0ed207a4292842104c6280c02c826b0421098e2db82a5054e03a42d682830a16141c41483430ae6175c45d41e581021fea0cdc52b0c7505b617e85fc82cf14ac27b41058a3e2bd2040c21b096203fc2da81e5069604140cd80810e76059c3e3851b089229a20b3c3c1085605b40b389ee82db1f1437086d70cee22a40b68b530f9505b6165810104e60b7416d87910f5e02c4500829082cf1f1428987b70e721ef41e0842b094a12e40b3816d04c605a453e87ca84c7172c2a9847108c22d0c464410385b61f62040c1e50696086c07f8081013e1402040c081033604140f2821b078210ac0818529107a1d8c4328883094a110c13187df035614e444582dd05961ea40808169016209cc25c82910cee1b8229cc3c10856172c3a38949119211c42308b3b0e3e097c36e8b430947059c5964263894a219441e83c1085608ac16d888b0b961d1c464847108c215d42bb868b0cda2cec4bf82630e3e05b454644438aa6155444582db0fbd040e29c834b01fe12c42da85c5088626f41e0842b107a1d943b1886510ce222c16884a50b961b4c46787a90592040c08088830aa623243a3897f0aea15dc23884610e2a1c7c46286dd150a128c596453981fe0d2c02f85b5137a0f04215800b10ce222c2528b570b9601ec46787a9059204042e588650ec620f416c87df0aae23243a3897f0aea15dc23884610e2a23744628a8480bf01dc493805f000a03ea280c5b50a4607a428585090b5a2a84084c57f11b5020608281e50696086c2da80ff0a22144c04087c511061d840f483470211020610d85b50a2217140f28105069612c407f80810e7611243e344e389aa1414525837b0a762caa224c4d508860d1c2828a4b0a8a14ec27b833b168902060f285110696086c2da808103d21354285809f807e0d1a040c1e5069603fc10d85b50a221714258842b0336110c2e083c10eca219c4de82d1094a222c224845d08ea1ea4164810302021b4c066805f010206640e087df0aae1c344bf8107151a1c7a02fc07100be2492040c28701022d5c1358213010e051404f84bb85fa0aa2224c5cb0e8e15f447241f99452017c107419b820a079410d80ff0f621d041a585b5068e1fe429181e9021314242858aa10b5a236a082c1e50856086c2da8049056e146408289bd0ffa172c08481f904ba1f343a083c106960d1c3fc819b09aa1cb4525869f0ac22c8c1ab41f982120adc10d85b5020a26f43fe85cb0e82079428c83c108560d2c1a3819b0e561fe20cdca790ff215cc24e4109843616d408282b7137a1ff42e587410e7e1fa43f781e50a3201241e0842b06961fdc08485530fe612ec22e847508e211841a38795094a1fe44648a150ae607b428284cd0b5616b40cd84e311260b9418c82a901f2102406f86de83371464215826103f22d0c27381670de21b745964105856e0794215810508921fdc2a984bb08ea14040cd4449856e1122280c25d156d12ee2e583c1094a1d1a224c51b0ff1066e15b81e50b960f0459d87f6820b0adc0f285190782086c2da88ed0ffa1fe446a87f7020a16a42e484bb03360a9c0ed804908560b743ca816905b612943e684b903461b8432c81fc83370b9422484e2820b0adc476821b03ca) (q (ReplayFast.packedGroup 6 0x2bce0e781bb0dc92b7e1ce8031080d162613d840d15be1212206c05b009e00e406d829903660714206839c890b036c08c82990b1200ec0d984850622101a56fc0c701ea04624a6c1e90b6e147c221894c95a7016c198852b06d92b3e06c86e4957b0d344434ab788ae0fa255ac5570be12a9e05f8b0e95430d3443b4a7181ae0a62523c34d1115092e3d584370f450646125819090df00e443748ab88de02fc45549fb81a21b7a1e1c16b078526b62528b1e8d270eac3494033806600dc4fd49a981aa29c21f6c31f0dd6227c0d283ec89d316dc58443ed89d20fb44d684cf09a2291a1f6c31f0dd6227c1f689a8951b031c06b86e49503008c5404a8b8dde13b2540c06f00c1094e0f485b71392148c1294a7d8b96246240ec3d90e4e1cb444f86cb103929ee06280d10de929c606280d10e15138e28d84e28c8b06cc0e186e4829b05343224a6f8532070c1ce4a6d8bb22c5a4acc4dd12b11f5e00787d694cb033c0708a8a83bf01040894035806a077a046c1e9011a041442d82aa94af07a415246a186761a82156c1e90559272e2ab89ca8ab31564033823094a707a4156821082e705fc0b98078947b0474519c407143300941ce4a13838e06d437245678ace15843364a038a362bd24ffc0c50dc925660f6850a92371d5c41848d38832107c42648a3809604720bbc05702ed21be02b807882ef05dc08e486b95a617a2046c04f03d20a9415588671412023408942538a1614242d682a704a62c92316c8a9142d14e65538a16833707a4153828703fe14e40cd40df8a1e18b428340cd819a037a433c5ad03d2142c17f885a90c710141ad840890bf147c26a898d0b6207a4082885b850e28f2425c00903a120c619d8337070e207e008801306212026008801300121b4a3f8c2dd0f551f5e0f681088f7f0ccc2054449850a11223d0c3190f0507c60c681f08afb10a42be478388ba102a3a9ca0114261eba3a1c4ef0bf9051e0a3891a8def051c4ff42ad828e0ab2363c1470e851a360a3868c8013051c0044011828e0042009c14700251a7e0a38a02811b051c046449d828e2562179c14705e501e60a38078892b11140b8419b8a3e066a235c483092219b2017c403080a253c017445f914213920cdc4d50886066c0fc440f8116023c10843b7849e15ea1dac7c7166e220a1d9c5230a421eea1d8c5d90bb619b21d3c51509cd0dfe43b87ab092a22320a3c14710d50df629185b311a1051e1be886f0c16051c581886686fb21ac4338147093a0df42d9852310c620242a98b030b8a183c2e5897f10be1c5446288a30e46216c173881f058a10dc5b48782828f051c3df437d828e1efc0f48523081d051e0a3886a86eb155c2f441df8d8e077a0a3c14710120ed415887f085bf0b240b84147876a1fc40a382b70f05051e2da82df06fa105c2de843f086e10f4425885b10be0f641da87f1078214641ba88310ea60ecc1d383b7094a219c235849d0a0a218c26681a513420c7c3eb84e913121ba4378845f06fe076434f86dd146610441ab84b90aee15d40a3807f11b90dfe2a982e110dd0df616f837d0c1621ba1bec5b5076a1fc41ba82df0c1e217c1a6885b15ee171407483b110c6069428884a50aa625fc43387150e3614840ec86ed1096139c20f859508210dd61da87f105be0df41bf83750f421bdc437860f10be126423a85cb142e1c8438d86770dda0adc1588783101216d4433849d10c60694469834d0a2a275c053885b063210dc20548d38aa61cac42d84370b8a14443e9c9df05211bde30582de8d83036c21b88d11196234c315c1bb039e10361f28314876b0b4c16f860b10de172c307885f14f60ecc1db87d70762218c28a8acd1582219c26683c114a614121d8c49d10cd0d4e162817085bf29943f882df10be28643c182b51012236c52b884b00921464433849d10c60ec40b188db10b60c7c2da842306fa0dfc1ba817d0f4202cc48886b70d821af4462862b0d3a042c1a980e9081a230c4ae82e50fa6207a1d8c3b1076a131c16b82d50ded286616f8a1910bd295e16f885f14da219a16fc2df10120ad43c18a6f14ae216c53d88a694af299452b87f094c30c7c2a983ef12e725cc2f34a5790ce127443189a105a61f5a16fca6305be298442542df894a29943f88a630a2216d42e18867093a218c16f83c1082e0df41bf83750f060b4c16a87d70f4209742aa81690b1a295c59642df90ce127443183c1094a16d42e1841706fa0dfc1ba8aa310b60f6418f898908de11b43d082df10dd29961be837f06ea0adc158878310122864551885f10b629c4252884b08320f641e08867093a218c4d0831f0fae26242378a6494f716cc4334a71887e23aa537c84b14c2240a532c2d90f412986290886694ab0b2c0b8449d8a361272529c5211095286621e8a18948703d41554a198306286224ec3b3076e16cc24e4a41886e047251bc96d013d28ce4d885130dda1bf41e085848653220c0d287f8834f14540d3832913ad28be339889711421c6c4cc4a298b6e07b41534a218562204a120c241047607f250dc5b508890926124857a942b02e43c64a11910a154c4464a0d8a5e17120f2c1e50ee927fe2b08567002527be27686e9118a27bc15887230fe927be391880c93cf145428c885093af154c27649c9887e027a12cc26104b21eda4dbc6fd0b0d) (ReplayFast.packedGroup 6 0xb9c2e882d50f5212ac43e8475094a05a453344ab85aa1ea416b888b058a209c2e882d30fbe155c3c586ab10ea2224307842f064f2bec2e385a30b4214bc40882e70ba2155c3c5888901de09d4432883d0ec625fc4b288b70e2a1c7425484ab024619e40ab88c516be25e413c823f056a077410e87c70c96193c294804d13b21a2c30b806b1106214c0538067035a0c9c021c043003d296e1a68874949f181c4cf4a0b8bb6176440448bf8b961caa136c07704d91c2635d88be8d83031c505452f911214bc43e86c111b621d2360c52f10fa16d430785c30d820b543d446c18a5e21f420b843d0f1602cc1ec82c505ae0b4c413888b0fbe174423d855713a114be297887505ae291a2c4c2eb170514be16b82d50f5216d43b2888b0a5e173442985890f161c245c988828b1310dc2c4452f911616d413d87650f8e0b1416a82d3104e1ea43ef8a4f0f1610dc46888a701b61b0417e83050532047429788a5172e01443694a4f88ea17442da8865107a1d8c12e895b0aae1c5438d871d06d6231437686af10a625b428885270b1a161c44183c7077e15dc2ba8a5b150a1edc46e8595024a113a45bc2bf116e17a250bc5cb142e2c5c38a46f78dee2a4a51ec8a90dd6068c5d249a58aa62c7a4d1c6eb1152268a292c05b0a4a083a4b3c4d5134923360cf825d05222334118495b88ea2ad241ac5d7057e25e409081231069253e5278b06908f211c388481f90fa222c34887a884670e74203800504651a463888b090e4d0f2e06a81791479023e1be843712b6023a196c333065a207a189cb2b0a562b4c4c681b50625074e0e9818d01bd0566244842d129e259c1e581590805198619582210cc21a421c3c387002600240088311062a100a1c8c55d04620e442764a9d8bae2a7245fc6d9117d2c0614886750c5226aa4e2c9c50bcd1ac61e08ac08467009408c4213867208cc109468f8d82229a261c5b31601115634786b082b3130c0ac845497570bac15f814f0c091a9e29389b285d3003c26e86a6847f0ba415e823f0c052ea614886ed0b2e0e9a58dc71f0dba22fa303c92d135518062d08489080508e6300860704722c6a5d3c60b0fc12e962ad89989747073c0dd8314974303d408b4b9d931e06ec0e7831282ab055407d4b9b81b610c408e4b97831a063c1534aa7877a0f1455348cf87f6233a598c1e9138216b428545618ac22cc25cac55310e52e4e2a9836a8d0f06bc3434b8f8bce163c1d3445588aa12ba578c0b315e12e3615b87c2971306ac4d84a8790821d9c434866d071223722b3c5670fc1151e29d8547046d1df654385cb10d909e613c877c867b0cf427c4a9b88ca2a6a56cc00b00061b9a45fc421117d13fe4b78af309fe1b9202ec33106da0d9c045805d0046008456c48c191821b525c1c5d70242129c4bb82be8e1316d43848b8296db169c2ec85db16d920ee41d879681c3038406786e4970b06ac3f34b838a5225540e28ab308020384067831709f52dfe07080cf00292dee2118421109d2de62f085b096ef0f941ce47e78ab61f9a567c0c9159d2cae198852b12722cac56c4b7596ea1b923dfc0d90f7d2dd6514888896e70cec06c840a96e300c41884b6f8b4e177c2f08b6d9062100a58bc8c5048500ae0158144962b03644514b13914e16842ce802e93bb27744bf4b0d80b6013c1ce4a6b8b6a29aa55bc0d7039e0a62051c0a3156d094e129892a8b6f07a42db85a501bd294e2db8a5283eb071c0fa408d8b6e0232455c419115526b620c89ac8faf16dc3eb4aa7962e2c321f6c51707d9207620f881c8b9f11842e7419b8b6e066a40dc30f1035219e20c8aa690bf16dc42f408d8a3e0232156c5b705591f5e14287d68d27168c43343b58b6a0ed2242c4d5090900de01b8692946f10d45894a29850a28a245dc17f1175031606980c492b316cc58a49418b6e25621a4c349146d0e86307894080570e8401546e384f61b8a5b5c609087a25ac495885296d30acc40249ab883626aa209c66f07b210742094b6787b20eac1d783ad14892d962da89a68317062c0ee430986120c3c2724b63817e29f25b0c02104112b2e2898aca96bb154c18f85e90e361aec376882e96b7008c08e4b5786820da24ffc055023927ee4ff87aa818b03144fd4b55887a29a2565c31f0aa62b2c4eb4b4b8dbe07b43fc49c18b6e27025a2cb4510fd25be0dd896e921722a448540cb81961eaa5a2c1370ae221f241dc5710f5113ae187830909d620ea5a1c7c1160621d21eec3dd11612cfe3e58b0311152ce63e18b0310f92cd629181e904152cc626b84f88c570cc44c7862b080d2cae06c88f6962b148c26e8b14965311ec3d241f5800e07d2106c1b103c60832591c281018e0a620fac52903e9121628f84fa881b036c206848507ca2762537c1db16bd276614c81c514dd0dbe1be87a8811f016c29689d906de0cb4047496188ba2c3a207c6bb0db22c3a047c3d500e2023c4b0840e963f144c2724b17875e0eb43034b1583c6142a08cc74901fa0462588c5530a2a179c377817a961f129420f882a8187006406144ff866a13fa586c8391636180a51ac0af14692c264548b3287db10941f64b018a4226ca316c9f10c5a1c9a015c02b067d2bfe2d9851b15fd2b0e2858505031a2b0a22fc6bd0b1e117a57fc4d5158a142c003818d0f712be63ee831f0fa9))) (q (ReplayFast.packedGroup 6 0x21f40c180bd0ff2029c010814313e6039c44c849b05c6066400783a3074a093413380890f8e01844ea8328849b0c1c1268236865b00dc43e808f030607cc05c84c9126a057c122c0b9006e21f4047818303e6091426541f3811e00dc43e843d11110656047803710fa02e421e88e68323023c05c896a82d7023c01b887d01722d920acc03710fa226c2af8489011e10c40ac888f07c62022083c5d106e902e601b860f10f9023e3c5803710fa02f43fc82b3056e222430788110f8e01342da8afb16a2214c43a888301720c7c047888b137a26ac35e88a105b605aa047c513085202f43fc80b90b962d7201bc195096202f43fc810710220ac444487c7006e25ac047860b065905ae05e87f90fbe15544ce403790a6041c408803708ba1294587816b0daa222c46283270596209a0b5c1071022172c1e0803708ba107c2528b0f0e8e1b542ab88c50fbe0c9c1638826820f222401b845d020e10dc21f887510a605ac445840f017a1fe445582dd0f5105ae01b8107087e214c22e816b02ef1b5c587416b806e041c21b84b10bca125c22e88a912860b2441341078b6a0a6c07f8865107a08e444581070f8e0ed42a989550a5a06440b582b90dae1ea433f88a90e7905ae08387c712aa14b442985b504720ed40b5841f166e222c0f983cb0daa16bc1eb811882d7222c2a9803708ba02f43fc8875084a0a3c38d85f0820f16d446380bd0ff212c42da82391116041c1a5803708ba1d8c2e185c50a4e220c19485cb1622154c2f383190e421c6c33b86ed074e2a3c2cb816b0f52125c1f58291014e02ec05684070c260f8c1c4849882d716d40bb80d502d508e630585c2820f214c1e0803708ba041c3ef82c7104e08e44a1432d94b6222a180c40f07dd08e6429871f0dba258401b41f3806e11742588707011f14b41a4808e832300dc22e870682cb0f1c130858c80831c7c3788b8e806f0654444819110ea00dc21b84050b420f5c2d78165114e182c445804102321c5459981eb92fe1ea42ab82d90fbd046625281d9118a10444dd8710808300dc44480bd0ff2064443a8437080a1684453860b1116172c468851107ae102c18c88b302ca219441e8811023209c40208363004a214c36983c1030e0d5c34b8699116222a42a78b530d462a420c8c0bd0ff20d3444582cb104e0b743d488ab0d6e23140c88a6b161620420c8c0bd0ff222241a6888b0c160b743d488ab0d761b6423785c3087e1c1a0bbc76502f205dc08e81170d3e014407a80f70da601e4142819082cb0594210878b083e214c20b8889006e1d9420587bf080a22cc2d785a1062a170c2e28363023a04640b98301032307ac1534165883221d20a9c3c10f6a2c3c252847309720f0c0b288390472162a088c1730222249a01bc037111101fe41c82390b0d00de0ca803710ea291c03f87c7017a00dc43a80a70ff20b2c16e82db104e1ea43ef82731156067c4a9407f806e21d41a6888b032225ac429803710ea07cc2948883063e109428883c1014e26ac35e869d06ae1aec36c86b7118a076407f8875084a21943b184a5161e0b2c4bd8b2d00fe11bc41381531506191a0f9c19112d6214c01b887514c60b2c408882705ba12943d4832708de20720c8c03702d721d4305888b014e22fa083c557168100de01b816b032200dc4448107104e029c05e87f901aa1ea40f9860b111627ac390841f0cee214c2e689f3065a0ca43e3432d8a4e25b20f9c417111212c453585b910220b9c47f881e832300dc44480bd0ff206445518811083e214c4b581e185621f1a0c8c03702d710843c54037832a22240c88853086607cc0838827096202f441e876301aa1ea404787c70bae00dc445891f0c16144429388a71546220c194859d13d220442fe831905ce152c4f74037894a175c23a89eb0d222b7450b87150e3e0bac0b581d9118a1b7401b8a79096612842ba88288323041c41381e11106064444585d10c7e1c7c36e819501aa1ea4144c475161d06460f088890696182c0c8878b086e2c4a0f0c1951112041c41380d50f5210dc25281e111162db447f860b0bfa229c27789e883c311d44f587171055041e08381958f16064605e8080820f036406486d30512035416380a709621d9445a8811020e222453582f1086e286c1548191032a26442d385e10bbe2dbc201832d1419041e0f08a1b05e224a407b810d028e041a45ac6d30f521f7c05e87f90eca09c415887c7111210dc165888b08ea256c390871f0cee1b74249888309b20c4c383cb0f10a514be45a89f2846b08d401481d6858309cc16044ab850223d21cec55710050c9e2eb88de817b0b4c3ef82d711160b543d482c5104e14bc40882e7017a21f44ad89630e2102f62978811058a209c19382d30fbe0b5c44582d50f52219441e8763095602f443a8431073902f617385570ba209d423d83d9128a1c1c29c8965116e274438a84a9024602f40ab897904f20874000889d064a134a255c32703060b5c44582d30fbe155c16288270ba214bc4088417095621d420d89651112214c24f860f07422ba426485110f8e0ee456044ab882e0c9c1cec88903062e6c06d860f0742269c2d185a10532101c01884f306c60e72193c2d30fbe0b5c44582c5104e0b543d4878b111212ac20b8421083a21f443a860f064d12ae16b888b0f1614bc40882c5104e) (q (ReplayFast.packedGroup 6 0x148e2db80008a432704000426b84d6000228fcb550001147631580008a372cd40004485890a0002106c20d0001143e4ac80008a1b2534000450b95860002271c4e3000113a627480008a1329b400042ad855a0002283c7d70001066e0cd80008a0b1a4c000450394ae0002277c85f000113764a0800089b7294c000408d811a000206fc0df00010ece1d9800089ab28a4000437d86fa0002251c92b000112865928000820b041400044438886000224dc7b90001125e4498000891f15c4000445f94960002228c9510001112e59780008877270c000440f8a1a00021e9ca6900010f2e35a8000876b2b1400043a58d1a00021d0c70100010e6e5288000872f2a7c000435186a200021c9c98f00010dd6474800083df07bc00041e783ce00021b2c5030001078e0f1800083db07b400043478af20002196c4dd000107a60f480008653146c00042af8b660002136c51f0001093628e8000848b141c000421b8a160002103c505000107d626d800083e7135400041eb91aa00020f0c1910ec106562908000832300043b4803f007a16cc501418995fe00020b5c31f084a11b4530815988be0fba01dc03b0e760dec3b48075007e00f42bd850d0ec9050e3b4860f01721da2072c523000100ee3b480e50eca14843a8800d0a361d8401d8ad9056a009a01dc7690b6600e400680030076002c49a80150782129420f8143086e1c2c18f89a107b22624359846d05b61db20a1c00d0006002c3b4803b007224d400a811b047205e43b686d10b96154c23a874681cb01d41bd857b007e00f4062c5090001023e2888769007e00f428b87650ec216cc57a408982f200e4006803b018a044a01bc5530b09009e3a280270ed2023c01b80890e8a0034001800b0c16236c55180e5002900de0448741001a023c01b8ad9056e1da439d80bd8c1602e65818000806f1d1401d803d006e003400580030e160a9417285d7011e00e43b4860b11d624d421f80150ea21294391881d08de0b74368408f806e1db404487410ba21d1401f803d00720034001803b0016023c2d685af054a0b943b480b9017a1c2c1ec834d0ebe183c49a88eb15b210e43a881430c0615cc0a6c50f0001050e393889f0afa0adc3b08b4f0e7502f63a2803b007a0a94172803704e6174401c874b0eaa0034001800b11b600543488723094a1b4439787270e5a255c34088a90d961b7456c82bf0bd217ac210844b0726053422e8411080a0f84219853509461d4205cc745007600f415282e5006e174403a807300da0034001800b017a23ec46d8015017203960408ad8817b029c01c80030076002c1f5872b01ca24d43af40b9801a000c005834d0d2226a4368408f8afe1d12044c74500061b8c2bf40378e8a01d4039806d007a00ec4fb8283006e0bc415740378e8a009e2da87688003023c01b887d017a1fe4000860d11122d9440881e10002222416d87df006e023c43e8089014e009c43a80bd0ff22dac0ca88830356293a044c0bd0ff2009c43a8001006e21f4044848f0f5202fc22e860d011e22241d08b6505b6144440887df04e20ac43e38b6b032a106c44181ab063e15544e98932811300dc43e80010c1a07cc047818311de22241d085c3023a0d942ce808b0bfa0e6c1e94027806e21f4000860d03e6023c2448027080a16840444027806e21f40f980010c1a023c0c18489098a127c16d87df017a1fe405380270876282c0ac8883059606ac4138273052219bc46283271022236c4444027811e036401b887d03e600040c1848911de02e401383a1111102e6000803710fa18340f9808f0c0202264538888804f00dc43e860d072e282c3a1833e800307cc047803710fa02f43fc883d0ec6222c0008875111202e446d88a71022168410d82710b961ea4013819503220d1c44182330c7e029c06487150e421b4c0ab88c50cee061c1488493035e1f7c163882705ce2a0c54e82bf057a15d4091821e804f02f43fc803710fa000443a888911b60622000c889017a1fe4445808f006e21f41d0851101120ee40a188270ba2009c0008255139a154c441819502d606263e382b11021009e4a281ea800300dc43e808f030602e418382e50286209c2e880bd0ff209cc1dc83a10a220fac0f9883d0ec61c54390867902ae19dc15f82bd042a00043ef82d90f5202fc09189f3033206240fa8935023a02640738017004e08dc2a58ac9139a08ec4be41f5817a1fe40f98143104e1c5433c87210cee174413982e502ae0af400087df05b21ea405f808f006e21f41d083651232214a000c2e5017a1fe4139808f006e21f40c1883d0eca1d8c10b821903ea029c06080af022e047400080e90116193c34f8811053e0ac40c541f5817a1fe44c089f31106067c0ca87c68287023c01b887d074202e41f580bd0ff207cc0c1876505920b1c3d487df08f602fc0a183070b960bc417985eb1022022c3908271126a047433b84930562026444187c703ea039a0a1c3b90a2209544e540899116023c01b887d074202e41f581f30306132c264845d093e0cb40a182c7049a0c1c1228207011209b2126c2e50c59050e19680b9006e21f4047818303e6132c2648451093e1174445882712861c5439088c50cee050c08b815f049a283c183424d811e02e405e87f9006e21f43b281470f8e0ac45b288108287209c04780b9006e) (ReplayFast.packedGroup 6 0x7cc2d8410194fa129a069c0f7129d00e65718670806b188c1484015806a1e1c253801504fe0abc261832d01a621c406d8437081a0e9414c87c310f6279c0db818d0aa61f6c04f8a3d029a1bec01c40d3806a1e1c2618015000e0fac069887b0376126a069c4a7006a1e1c261884f002a09fc2a9831f0a26040438d86bb0dda26c427281990b2a0a6405380d316520fd2080c4a7037a17c200ac0350f0e0724591801514e2035c55985a30b5a129c2f28253109e040443d83a504260f4c4e48188842714a402789c7013e15f4109820684a700d42618786820300d43c381c91646005453885a301ae2acc00b81010b860b4c18287db0526047402787c28483128c3e141018a26129c2a980350f0e0724591801514e209f408085d1082e10dc438831f0ce211ec5cc41c9806a1e1c2538199048221ec2a984c3109e07241be84a310e2105c4d8831f15961bc437685910c521c6c1f781bd837a2ca20e4c253048221ec01a87870986213c3e18281002e07243ed829384ba203428984a70aa61d7441b885d0b9625fc56689cd0e2a0b1416a859709a20f140ab81010f4a0b9c41a4253806a1e1c261884f048221ec14982970332129c12982810046172c565831502fe29044384281806a1e1c261884f048221ec14b8199094e075400a82cd020217445658871086e0f9456f4241838a073c00a80350f0e0abc26183d303d60e944e4818901ea0bf44614035806a21c416987db094e0b543d285cb0283155c085413f91422692085c47b12e62bc2075c47b124900d601a82d30fb500d609f84a30f8600d413d810a806b04fc25187c3055e171412e828110f6068c0ca884f0092129c2a9851110ba03ac0c38a3d0ca61bec39381fd073a161c2e589490fce0ad40ed83c504821c542cb880d143600d40ab8bab020103ae09f82af0b8a0654427851109462dec075413f850221ec2538433109e027c2c9813f028202e42878b7f05fa0b1414c82d30a26148408081990fb620343f380ef099a10020a0c2d30f861f6c12e87db055e04fc140887b0f86068c253855b0866213c28b8593013e105c075800f065a16cc10386550ae626da09fc5930866213c20b82af01fe144407287c301d6141c085c2b5101903ae3e1828110f62dfc14c80eb05a60752075c299033201242538553106e2174002801703921f6c12e82c505aa04043d285b30ca6195c33186eb134618f412d822f04622a3c0a0813f042e03ac08545b3809203fc0fe82b503b60424406451d84ba154c51e886b159a194c2b984cd0a3a07f22c9c433013e16b413d827d101a0404077840101ca0ad43e14401901a0abc140887b094e086c0ed8b53130a2d7a140c3d30866027c157832903e6081c0f585930b3216c413d8281131a10022ccc3e50706235a2c9c2af0a8a00ea200c1f306520abc219809f0a160ed4036827f08020a62140c27f050200522bcc579019e0dda253c881094e20fa2c5c1a3133d15fe13d8ab6894f129c43f43ff84f220d21fcc5fb060d02262d785a107f20ffc2bf811d00aa023c044457f8b4216bc0b9817f05ee0222189c4350625149e1968a6b050a16c228ec1db0299129e440860b094e220443881eb093a21ec165810104e6136c42782db05ba1f6c3d281ab017e2c0226dc43f0a69129e5c582af114e12763c382b716710f563c382b7009a1f0a088c1ed072e281c15340398ae600e2071c02d01c5000e0018110874b000c347438380062e8a1c0c00316e10c4e001831286ef000c28e42ad80060ab20b9c00302e50da600184da811b000c0464341800629920a3c003028d0cfe001890e862f000c56d431580060e92188c00311950c06001831085e7000c18b41e180060e020c8c003126105ae00183828297000c18a414380060dda047c0030d3d0226001849c80f3000c1794075800623da039c00300f101b60f9832909f500fe0f180c4807b129c0a584b4807716f422f403984ba161a013c47b017e009c1488675112e241a013c5930b322742006c46d0a260c7c2a9816b0b2216544e2400380061da403a803f007a0394157800b881e128410d400382861da4036803f00720034001800b00e6009c3448433032a1c3a013c03b004e0034005800300e61da436782af114e0d0201dc00d0016000c3b4803b0c161bd201dc0730112000c006800b0d9e023c1a587690286005401d803f007a0f042e584a5055e06440f0833f0aa61d1c22e88c90ae603140a685bd11f9022600680030016050c20f801480e7000c006800b0d9e01d4039806d11f6022418086890ed20034001800b0c161bd42e5800d0006002c0a1801508da10941ec8a6103c10c06006800300161da40138301087e0d0615a86e6860300ec0a1806d07aa1da401f803900061c3c2938b5681130034001800b0afe1b9c36781e1001a000c005806d00ea01cc47d83410d120c0404486de86030ac40134089801a002c00183d9063e050c00a8425051a0224368846f06010d063b4803b000610fc48183690a4e0d022bfc00d0006002c2c5802686d3050c01d806d007e00e41ea836882871da4013800d0006002c2bf843d0dce050c2c5c2b50d9d15fe3b4860f03a70abc2e1400183a60002261c4c3000115f64b380008a4b149400042e985d200022bccb9d000115c659880008a9f22f4000453592960002129c2530001))))) (q (q (q (ReplayFast.packedGroup 6 0xc840214167865e059a009c09f04d500262ec85db003e13c42b18011001229744df8af28013007c2ce85db0bb2158c00480130aca17cc14681d1169e245200fc01f0bee0e6a00fc5dd02e2007c173881305ca0ec42d285db122a13f419c83a90f920d9c2ce85a9056e1e34022c2a901ea2dd200fc3b10b4a176c48a84fd065e215418c838906ce0d7c1d487c910ee17740b885c9006e1d9c420827305ba0b6c3d587e1017e067c148866f0ce6055c15f82bd04f20494091821d113a0194022801e8753176c2ce8377122a15f21bbc60b169d0d9e16b85db0b4a29743fd832909f10d7e2ed85d90b4a20c41b385d90bb620c42d383a9075a124420483ab06be033e0dd80cf02850d7e1bb835f0ff50eae19483aa875b17642ed837706be0b5c33d43ab8bb2176c418859d0b4a13dc2f985c112290ea62ed85d90b4e00b4004849108110dde2ec85db1062169413685f709ed0d9e2fb84fc86bf17642ed8831051a0d7c19483670f9217642ed88310b4e1e34510846b16da102408784e9159d0d9e15b87c886bf176c2ec85a509ee13ec2b1856506b3004c425435588ae11642d842fb8dba26e201bc03710d10a4e13d826d038a14840f482fb04150a060e28b22806f0a04424803710b2106c01b8859087221b42e58b66850300dc42c843910da0eb41d783a90502109c23685cb08322392140c195006e21641ec843910da0eb41d783ab06ee105c2e58a44806f21a415785b7109221a41b3843910da0a4c3c080370b820d7c14083590f790a063c0886908720a04436403785261e041b385b71092107c434843910da0ebc1d583a90a2203943de804906aa0ca434d88610dfa00da149c3670b6e212420f886905261fbc1d683ab075210dc06d88d1074a14442f483d712261e8435f45e981b610dc1198adf156516de43484338866094e157825286cf0d9c213c51d10d10d9e21c886d06ce2184434842f06ee14442a98439084e21b21bbc5c710d10db60c1811686cf0d9c434420f83c6083a161c24d05850d9e2178374858710b42bc833107260ddc1b68367038a073c06d82c28b6709340f98970887310e416b87ee8b27182c19485c080ff2a5403f40418aa60102292c5d1116d08fe2eb823e8a3f175c5d543ed88720fb2264c555171112c62588610888312c42204499896212621e8c4b107a112b625884ac802b132400a44c7898e0052262c4c50029132e26580148303060400a4185830a00520bac17500291206240801488ff11fc00a41838306005225ec4bd00290f361e680148983130400a43cf879e0052243c4870029123624680148917122c00a44bf897e0052218c431002912262448014887b10f400a451d8c1e0052217c42f002905f60be8014894f182400a449d8c1a0052216c42d0029125e2af89708877158c1d04439852621a21afc3ad075e0d7a1acc3ab10850b0621c801485270b043de8293056e1e02149c2af075a0eac1d4829310da26f428881950652182c11c884910c2229c20b835910b10a4e16087bd052621842a98515084f0eb41d783a90b962322149c2af0525105635388d108010d661ec881885830abc07282c1137a21b2160c43b0f0202e4140c5e5058200541408859084e0d62140c2c101ca0abc1d683ab12da0d245bd8281082a03a4077880703d20aac2d6821a850322e4140435985820d6400a443b855e0eb41d583a906fa216424b8861166e147c20b843a892f02e41be88590bca0b0400a846d0b961df448587268877005423683d90d7d0d7e34b88c50e650d661d683af075211b42e588e48583183c43442818e521df20dbc43b013d0406103845f0a76114203ac35f06b2101a01ac331086a01d2013c9df0069005643f80270f8600543fa82b1101a16d415b8787036e08ac25382c710462aec1408871128a02fc390867713e6069443d86a70202213a140c87f002a1fd401387c3056220342da82b70f0e23441408511094e00543fa82730ba2009c3e181b70456217441b875d034a154c5a98a2f13e61c5438d8195017602b40ab88c50dda213c11f89d70a9a2a3c10f87eb024a0b02200c4e313920f4a01cc497081d009e0138ab9036d009e43f8401036e099c1be8871039221ec00a87f5017e129c23d8401093a154c01381991642213c18f8513007104fe35e858f027d139605f891888031e1c5a28401170d127643f841709450fd618f83f50b2a269224dc0db053111561438a42836f06dc3fa8401802a21fa1eaca6b08890e2e13f81b305310cae1c5832b08aa0f22166c1e30a490a5e295862684fb05fc4ff420184f6249c45d8173011e080408941b7836e21fa120c90900b60da20dbc241036e20342da827d10f60a4e35383d3139210dc271427d8fb606dc406824104fa213c28981ab094e155c2da85cb12fe2b2c38d871d10e21bb435788d106fa26743e1809f073a0d3c28e427d887e16d4129c1950b89090643f82530f0e0adc120425390fe09f41294281865221ea13ec5bd0939094e3ed81b710fe2034129887b07aa213c25385570b6a1e1c04f8b490a2606ac253855709ce133415b821b03d21f0a129c87f07aa06dc3c3880d013e09ac5c6421382f20c1a0dbc1b705661e1a0dbc87f036e0ac43e141b78fb606dc43d81c986fa06f61e989c9087e138a0dbc1ab06fa21c425384a3087e172c565884e831b) (q (ReplayFast.packedGroup 6 0x16428980210fc215541ea817114d607a43c682e50bae02d416b888d12fe1f9c38a84cd118a281406f40b587aa05c4047807b05ca221428985550ff609cc05480c5016a19ba062c7fb04e60a4405887f0816b175c0ab88c5057a0afc11f851f0c06181410a821d023e15cc24f844d08b62a1c2ec81f50a9102a644287fb02e209cc3b38841111a08144bf815b09a21c5405a80a902ae231430d823f0a3e059a02cc2470f1a21dc21487c900421f841ea817100b21fec06280b305aa1eaa062c7fb0c0e0c7c2898555105e1aec16b871b0541016643b82730356010c49184c880430f540b88a6b03d21e341338059121209b442a8885018a023c5738521054a1fec2d78287089206fc10489e100420b6c16c888d14221eac1b5810f02aa0c1a087c8950e36043c43b8407097e1022087c429051d03161ea81e914d609a422482ab00e20164136851104ce1e34168810f14b2028406282090422260c06f4211833205c426682db040b22144468a1109ce1bbc44a40c59212215421181710bae01c41368267040a021c06280df03ea08a411b854b05b60b6444685690f561aac3a68876818b151c2bd405984ce29ac0f4850504220a9c04782f700b2027c10d84a10189075e53582d1013e09ac0eb424780021f22120c09f0299080e0f480de8403049409083b08387013c12341b3869a1eb20b6c5cb040504360c18431023902460b581e1028612641c3408d8a3a170a044c05b1202046a02ac34d00532b3c43b400183d20ab4000851b0412013c02a800388920c52000c2ad000201541028505062900060f48a6b000601c400082010366070c0874001800605fc038808d03d229ac08682ab01ea00a40d8832d000215cc2bd83850a761514048808906d20394288808d07aa090417180d5023a10c4442816d05432d4c446416d911a1c7435785530b0a0f0442a415b8ff605c44468a110e1902262908a6b0a1202240b6409187d2149a014c1e9021a29ac15580f5000605fc038836901ca02340cc82ad07aa09041c0810f005a00a40df8091023a056c2bd837b070a0f4409a8431097a051444287fb10aa21dc3f087ab046b02fc527415b82fe04741b480e5011a07a453582410a46037c26681f502b615b41e884c1097a17f41b480e50a220234442888d0aa627720adc5ab07320f342048440821f05ac179857b01bd043614282870b5a000c0bf807103d229ac06f810d054215ec089802d02d5043653585ad03d2037c14382850702000c0bf807106d2039404682ad0482140c4cb823513fa043408e802d02d615ea086c10f098211041e883990e49000e1b480e5011a066415683d503d229ac1208315011e16b42d78287050a140c1c080df0ae604340018b7510aa05c4442802d0bae04740ad888d09622b2c218887684272d4c3fe87e3099221e20adc49d07f21c94220400386d203941ea8241030605e4001410d8a060da407282ad07aa090418382130306000e0868003080e234c3d5885502e221dc2eb84a508de0f04472408b8816056c045811c82970f940a5433387ca0ccc0a544b58862122445943e19202287a0f8c1f3018a081c0f8893e81e30f8407884108923020c24884b48c4b28c4236878e8c470b1456b461f83e609b44c6803f03c1187621a888e852f0b743ca41c7838e0a5a041c083096918560f984f88c23054c2488b2c8c1f016c21a811c8c1b087410b83b08107020c259460985aa1e5a300c0a709250f560f483d48bff079c04f80c48a5714ac49c4201818e03d4100450d891217f2195c6af114213b4195858c811b023407a850c831317cc160818888d321dc0f584688a5b0b14410448d891a17f2234c46905ae21e227bc52d0582171a234c87710e60b4c3ec875910660b1441081070e2a1c8438d86690dda2d0c00dc8c502ae172c2aa81a304ba14545608acd12be2a94547839109da2b542cb859500fa2a0c00d851f1072109c27b85fb08d217fc22745fb824604942784185813e081a0afc15f098905d60ba818500e517e656882068bef0adc3e045f58ba215540d5870d1676247400c83bd078a109a2f9c2c1013d034e03780d28bd3036c56f811d143227922eec3e308fe223a2e4c27b14d616c22dbc61b02cd0fc61ec841b07e1167604f84e2803f02fc00f456580120ffe30581ea806f00dc1ff4153806e054a27bc037106913c601b889c89d300dc40d4491806e191a22bc0370cd510e601b87ea85db00dc1764427806e18921d8c03711b90ebe01b861486e700dc1b943ad806e18721d5c0370d150ea601b863686bf00dc319406b806e01aa19cc0370d49059e01b861e8087285443b401f852219d431488aa8013059c0fb835f05ae002400f81990bb617642ee85c905ba0b6c1ac838902e221dc3f087fb0f5609cc05f82910cde19cc0ab833910260b9c1d082bf10aa048c021433986be0b5c3fd85dd02e209cc00f819905ba1eac43b80bf052219d431482db0bb2176c0b381f706b217e42fa85a906720d9e15b878c86730c540bf88ab00de0f3425784c682cf059c3e44321800a003c0e8416785ae0ec416d82dd07120d7c004801f0332176c2ec85dd0b9216940e381b50286024c0b3817110ee1f843fd87ab10aa09cc05f82910cde19cc0ab804305ce004c4094043806e1d9c42082bf057a09e40908125042e0874543889d00c6) (ReplayFast.packedGroup 6 0x23b415780b903d6229c3d887f70fe6268404943cd87f616f415781f3067600ec10383170a8a1d5a1bfc3d306fd04060f98100878f117c1dfc53b040d0856157832904290ebe23685e686db02cc4d541e5809a266a05bc36d0fda0b040f287ed087e0db2055c31f07b2227c37589ab07de2a6c4d280b7015611dc27443998aa627e2015c43d00550a5e1cc842f0fe60f6421e8775082e23b43fe82970a861af405c88a10f62162c049429781660a5a1ccc4e100561dd447688eb0732266a1d6c02b0eea0e641bf88eb13350e9616380de873302e41bfc51d00560792153c1ed054d00ae3fb802b06da16d42e188ed0a3a00343f983c10aa61714288834b0b96027c20f84a50e8e232422e84750ae622cc3ca817901aa25a4577811d029a0c540258b4a827f106c1ec831f07de04fc530402b83a614741b687f703a623b400687f30782154c1a585cb083e12943a3845d08ea1e540bc8af701aa1d6c015840a86db094c3f643698ff61eac199c01f10ed0c9618084fa860f147410842fb85b2037a042c7ab03ea021416b87ad0f4e174431f8715118a1c4417282e70f2e09ec29040858f5602143d342f98aaa024a042c085025302f43d6409385b6037a042c795010a1444289879f091e0abc3cb82b313661dba042c5530bca09cc44a87210e3619dc376808501be124c24780a70f2e0acc3b7837d0f4613243cf805b03660952042c2670456154c44a871d0d5e1c6c3768715118a055c2e882730f361cd40fb851f150602142b98575091e039415787970a9e0b9c19382b3057e11343b7837d03861e8c3688093025219043218687075a0c944eb42f38bae0afc13c85fa85c719dc3758a2a85a31e1402685f6855b0a34155c6ff0f190a9614682a185de1e32147c0e5137909de009881284d306ac276426583ce27b212ac90103060472123c475127903f61f280fc846f10b42ee42298c9a059a042c587010a1612102c27707b906362b2818c816b07a448480b483ff14c40c24085810a115a087c333081503e626c852a81bf07fc54b8205021e037c0b480f90fc611d458d420581be03e459987e283ff08143e781ff021d08560f9820708be142c29d839a840b037c087820505aa0202102c7e1040a1f6407c87e301be043c3c9847502d208543ea842b07822e4c4dc836b0fba1b642a5869b091e0ca422887af06321464576421588661f82102c0f90fc6037c563810e837b0ca422840f9840a043c07c82b70f5d037e3f081bd0fc6147406f87af021e0adc1024211885e170a0ffc2b30f9906f63f0851d03a61f8428e81eb037a1ebc3f081f58a3a02e20dec7dd0aa61f8416087d50a2610bc3ec810f056e1b84578847b01661aec4ed871b1699066e21785be821f1f840fa851d021e1dcc3f0819b037a1f720cdc1f503361f843b9810f0fb2003426187d483eb08a410887e103fe043c3b987d9042a1f3c3ec84a505961f44585881d03e908a610887e103fe043c3ec87730b6a170c20b843f0faa0f640f58af9078212944c4821588de0b743c942118ee61f8421e81ff04130abc11c420585ae1f320ffc7730fc207fc21e81d283ff1f840ff81eb0fb907fe3f1810f0fb21dcc3f0800d03eb136c3ea402f8906176c1f1802e837f120c4c3410f8ee6043c3f0815d855e229a087c773033605743f0810f0b9614740df87cd152e11d40fa85b9074a1f7431f871f0dba130c58787d483eb0abc46841bf8a3a10dc3d782af07a623443ee81950aa61f541e081bf05621f3a0bdc6e90e2a05ec3d085e6837f0abc46881950faa10dc1e987dd0b96129420f874708ba101420585af07ae0c6408c86e91339066e5d387e282bb03543c980db0f9a029c3f08437021e1ebc28e847516661c8433b82b10f9e16d4468851107a61f743a985530fa5043e3f0810f03921f72087c7e1021e1f5421f84a282ab0f6420c84a50795043e3f0837d0fb2039408780f9001a1f8a087c7e1087a14742e340f9974e037e05c87e0818b0b0429a401b96a61c54390871b0cd21bb400d40a988620db203ac06500c609d401b405985ce0d4a029c42116f9008620e8b8080271f24123802100a6215400980a9110a016403a8a6b03d2031429d853d01bd03162b5846b0ada0e7c06282ab01f20422062c4490e4a00b45b0407594d607a40a3826502ba16b449780de80a700843f083d502e229ac0f48909016a2b9c29082a50ae21fec2d6826f0b5e112428280e901be005c0298a09102e09542b980750336221203ac3430f1a06ac03a804310ee104c148407583560d0c42083eb00ea218c1b8845d082e10b4062837f01620a442eb8a88818b06ac2aa85d1124217c405887210bda173c33483c7077e0eba05ac2f9011e051c4fa40a98f92091c53581e90696004c4428059021e02a413d8a59156502a601087e10696004c1ea878d016a22340b887fb110a06ac1398555015102d644287fb035602d429085a9018a17f4040849c818b22143fd81ab07aa05c413980c4821f1f24123834b0026221402c80210fc20f5453581e90f1a06640878ae70a4207fc13785af050e11241c0802d081203160b888850aaa031444680a981522d1a062c45d07d61794062848906fe19d40b482fa815323140ab81710ff6221428985550ece22340548a2f092608fc28f825f016217d2087c1990f92091c1a58013110a))) (q (ReplayFast.packedGroup 6 0x4d622e8313010e11d4020408781aa05e457b811d080a245c01285a111a20d8c0308087028a0b2409a43418b960d042f3433f86fa172c2ab833f0bd60d0638f86dd161e05242198850867f11d415c431388ba11d420582db81aa010215cc2fb00810a9e198831301920f94575426b82e6026207cc26b04da07a40f98a6b09de263407c42a389160102130c25d0aae29da12cc47b017e009a125c25d033e15620bec17d008108ee2ab836a808301043d54215893a14320f5c331086a036c4a382da81af0d041b0408581ae013c08e404180821eb4042817b85ae00aa042c0410f5a0abc0bd85c1032a1e7c0f587a7042a1e8c18f85c3010a1e4415b876f087a22bc049421582f60abc0428791042a229c01582b70edd085602082d70f5905ee020860b0f5901060bd87a707a6075419481f3055e010401582230aae02142e581490f460ebc0aa8714829307ac1e98329055e0d240a4821483ab0b0421785f309c505ee020802b044602143c8879b0e6a04a600d8622808305ec3d380850f221c642e5812900821e8c56584c30f3d072621e808c82f70ca41578415025105261e68100825304a43b740c58a3a0312094c085056e1e42042c1f5025205ec3cf81490f4e00343d1808506de1dba042c149010a188c040417b82520abc21987a3136a2b1c3b7414983ea05243d682af06ed05260a4817b0f4505262948149069206ce15781f307a607ac01d83bf073505ee2f281b2829320ec0e2802b056607243b7407f869a13844f388d3061e165c2e88759109a2e545a983c1094a1c5438e89cd0e8e055c46286af04c211c4230851f00fd050e2a9863f0dde0e9a048c4e7074e012e28987ba803b154c15784e10b86171428e851102320dfc02587210e3619dc37684e7003a165c3868493074a05c2025c2af0b8614742f2889502e20a0c50d895d062a07b407a817f023a0e94025814312b61b4200ec2af0b8a14442e1851d0aa600042f289d709ce0c64266858f003a05e408b811d01ea027c0488143054605342b9886b04ba0bea0a1c31500960b2419f82fd054d02462a987bb001a0f04252841f0f821e0c3a3401d855e1714288855309ce13444eb801d09c213ac14d85c30a3a04641bf800101fe024439c8791015a185c33e82b882330abc2e18001044609ec559831505fa0c145cb88a303a9024615785c50a22154c27384d1099a275c00e831909c213ac2a685c30a3a17944cc80910e2a1c7438f8475015a02fc46286af0dba04641e08399063a161411d82610ae6050c3ac861b087209640b38b19029212da0a1c2af0b8614742058407013e16bc1f183e5029a0c5424c81ed02fe2c540a1411986321d3c4268613086e0e24203840b07c61262048c5e5008206cc3d14041834a0fac15887ab04961e5c551851d0c161eb42a98041014e0364064870d01221e6417884d480831eac15887971546182c3d685cb0aa6145428e85b507d6092c0bd804108ba2bbc20283d70232107c1fd4041834a010436e8433161e1e7a1fdc4330f3d0be60dc82f887f3152c35543ef84721dda1d1c1690e122aba1acc60b10ad043e0878404858f0e7c1d1840281bf0b1c06f41c38386037a115c22b06b10c861158320841b083406f43e98456229210fc21f01bd0f762b080de85eb0bd406f42e1845615ba169c2e101bd099e13380de83ab08ac0ea41d184560742113c22b044d06c60d880de839b073406f422385a6037a10fc4df044506be0578a22827f11bc252813e833b06740d7821e87ab174c54c40998236026408e40358b5628dc01a43ad88d21fca17cc6f701bd0b6e06d89e50706101a0b7c3c10aaa0ea446486f90e0a1c0c2ba857702ae231433486dd0b12096c0b7423986be1e34305823914c606543bf83c107aa164c1d687890a22105c3b887310ef60be416e876f059612943bc85d7119215d42bb82db01be09741d486f90e0a1bec3818157118a19a437586dd0b12096c1c8816e87ab02f43c643d184ba2bf21d6ca1d11e10ea62aa880282df0f041d487b70762192459687b502dd0dd613a88b086bf1e342538a3f0126082421782c10efe1e1416b877505ba06ac3b78b05149d072e0e580de8607073c126862681f30f940a5809f088603e211dc58d047616120c4c18906e9066e28e819a85ff145444242c785ce0b1c0b842d982e20a5e173884684c7042c3c641df85ce17c438a872102ae19a403a823083af0de40eb81df09f5084e28c884c837306e406f41df839615ba0ebcaab09fd07061bc81f310ee23e42d9893907c615bc13181b9005102d642b83c1013e143c252841f016a20541f583d909c6221c289831f131211bc3d681c10dd622a416a82d90425070623787ad083e1b1434c897b0c4a0d5c074817914f6077a05ac0b5091d04fe35c88aa816b000407281e905aa0b6409f85050a360bfc29080b503ad04fe07285b506061702076c1c101bd02de01587fa815709d417389788107090c041835e80570dfc28e81eb016e0dfc28e80b90f6214643f4873f0fee00ac14b87750b96154c02483ad082e10bc3f9813f02160c7c055845d08ee11943ca86c50d321bec393817d06ae0ee41e284c7093e25ec076807e86ff0f440408775016e0d2c1ea837f086e1fcc200800d0fed0f5615783d101021dd405b81eb114e1fdc00687f287a302043ba80b70ffa) (q (ReplayFast.packedGroup 6 0x256c38b8b3c82930314157801d03e605240aa85930f1d055623685cb0a22106425281550daa1c542598583075d052606282b700560b545728040819f10741fc405d8b5a29342244055846e052428881f700aa10b4067878d0a2a221402e85790dfd038e15a8812819f08dc06781490a2a22140f5820c819f015411b8183029210b4288802508920c541e7805706e20cc417f40cd90b60c5202ac23701c622340a4851103ee14544428331072616cc0cc854b00aa169c29f80cd0f1a033c1bc85e108a60b840b884090396029c10040cf8cda1d3401680cf0dfd03362d983eb086a0704163866c80ab08dc0a48515110a14441218331094a16cc2a5839301c622342e581f703ae159c066878d03d610d418980b7064225fc38a871f118a1b7453c82b10ae616044098397096e1b9402a816316b503361c981f303ee03342d883e507061bfa066c1f314ea0c0c558409b831e033404d41d783e60cc41f583850382075c15540e3848608dc0a485110a2a221419881f3072616cc2b28497122a11ac16e83e30d8618742d8809b81360a540714243846e052412182fe84930b1405b424394d6204c10681eb147108de15781490a2225b20a4c9e7042607dc0a442138a322152106ca21016d0826118822f00ce1832100c70d016d079e06d8431062107261418b7881fb14342b1855f01f905ee5358001004a05cc0bf81ef062a16b42d7821b0d420074298402581b22c5408e8315004a278a0aec487132503ee00780fb089505160f48a6b021104a60f181968233027c01f4113899e15442734103857a0afc10b820081fb12242188386804f1f2401387c101fa10cc3dd40fd8f92088c16b87cb0aae0b140b882d50082009c3e0801d0ee20dac217851d11d61ecc06ac55712ca1294041c51d055e0842023c01d0ee100f6198823705f100ce08b863b0225009e3e4822305ae1f2c2ab82d5058a01040b8847b0ba217bc38d86bb003a2bc43b8401d8066182c019817b00660b2c00e8027006600f402381a502e209cc081404789b60fac01e88d3055e26f405c84e107660f0418f83d9094a262423782cb008205c408c82d2807b0abc21e84a70b8500ce0948027008e154c00e85cb075e1c7c36e871b0dda1aec38a88c503b2003423680fd00560fac01980d50a2206541d983090e9e234c0d38a8f094a28d401e8617010500ce07f8417006600f425288ab0486124206ac2af0b89011e094801d004e0354094801d008e02d413380e5038610fc02d89ed041a079c13586f4808f130c094801d004e03f4015876b108a1f2c42b83ed0d32145418f84250e4e1bec36b83c106ae011c07f83a502e22a0c54284a50c2104f6124820a826b006c03f40fd81fa04a615781c881fb088c1a680d58986215c4d08091816a1f2a013c01d07d6009c20b843f087a024411180d50802214444383c1094a172c23685570e8d035616b809181aa07dc00e802b004e10f407e8091059605c4049811984e62804081c01f011903f600e8027087e0fac2008027087a2af400e40d5803a009c21e80910f8a039415789bd1579024600e843f07d61002046c2dd0081009e26182af004e0232043c2d5008101fe16f8040804f00741a68209003a0fac2008886803b007403f8103086e009c01582d7026a07dc270843701fa074a013c10300fe07dc094814509c2009c048834b086e021c0bc8af701aa117408e80e914660f5c252841f11822c3a048c01d027a04a4081807f004e0514020809102e2175c1e088450ed6145c0d284e1069610dc04f84a5083e057415782b113e620540538119022e04740748a3307ae10440b7c6c903b222e435786d50e52054a08cc4a502c605cc0bf84b903de0c5436a85ad118a0462048c0410252040c03f8027028a02441d2415d883e19bc33a8673118a1b74357815281230f0428b81a503ee155404883a8827b040c157860b114d024620f84a507820d2c38286fb0e0619dc37586dd01222c3c25c8597027a0a420a2c103086e08240818437003a04d61e988868253040c00e815d08660d62081c01d10f2040c0ca891e820700745c883ad10f201fc07f884d04260abc20085c310e6105c21e81a5094a040c43988330eb20b74457804105960c740b885d702dd01fe00e807f17222d0a03fc437041200741be87ca803b172c00e8417087e10dc4e4843d109a0f0425282af080221cc5ca85130e8e232423a8573008201fc3e080e5040e133416a802b170a0bea03fc01d087a105c2e58437087e213420084a507822e543a3847510e620cc3ac807f005604a4111407f803a10dc21e843f109a100443981a50b962d4c0a1813500fe05c200ec01d0a3a074a013c51d02b900760e984a3004e00740a2817084a70b2402041458f820f4c4398b53026a094c42641358e3a1abc13083a4803b009c4198759003a00ac11184a30f82006c09a401d8946009c3e0801d026b0f4c439401d804e154c28a81a5145e0ac44f9880b014e130c00e4027828a13841be81350b96154c2f382af08661c7c46886dd0a2203f4015833f060a0694013801c867f0df427080fd0056154c2e581350bce1c7c36e8433161e1eec1588804804f029c0134305961e1eea08ccad1029903f621980db067e0c1408e8117023216bc07e8a8109350cfe18285e8828b0df409a833f0681021e06a80870815) (ReplayFast.packedGroup 6 0x10b40e581830112057c0f240bd816e09dc15987c904ee02dc138805503560fac3c68147014e0a4433788c516162952034c88d05ae21dc00982770f9222340238055016e06ac13880bf052219bc33c890900d20a840c1890100b60b2c1f08089013205c407380e914de2822034c055016e011c13b827103560cca023c149018a011c02a88410ece04d40348013017a03fc04382a080d321dc0438767108205240be80470b9601542aa80b7035618fc390871b0e3a19dc33486ed0d5e08a412e8515034e2a3c552839d014a006c48e822f072215dc03e80690442196c3174229816e1f2413b822904e218041f04149829210cc0a48047003a02741a682d08293011c02a88410ece04d40a480bd010e0202113c01b06a505265508047808e031401940bd8f921e340a48226808f021c04080b7017a011c137878d0f1e0abc11c82b10eed014600e80510481011e02387c8817b09bc3c680bd0f1d09be00e803284d711f418e8a8b0bdd09960f68ae684c7175c1ba424f84ea0b9c055824f15390966585817084a30b1416c424f8a6e0bca122c55b017e243445684928487105c470424180ae000a0d8c1b1159d08f64848b1c824309d4090829e846f1f04000880a82e70254227414780b6242447c860f0e92051c0b9423596d21dfa114c0130541089e16d860e842706cc42a8b591119010602089fa841b16bc51b420183c60382090c2bd057e085c04d8121045103ae075877f00422bc42c78a5e83f7069428a855304b1079602d8901164e02220ebc6cd05c61b120acc1ab046903ae23d80eb0b22156c18f81591249072e1af878e809701544f3804a8393147427b4055839201540e581e50002075a0f2c1cb03ea221202ac1c90fee203c159805483af02043c4405580aa1e220e8c47900ce0c6c1c783bd0d760e520e5c7c503921fdc02a82b70f110726442822305ae221c1628087104a072400e878900a6147421788eb01aa203a0e4c2d7110e0b1441285d1010e088c2ab887308f617bc38d86bb05ae221c00e8af10f11070622a86c103de21ba0dec3fd06760c5c48d418b8776062a0d9c8850a2621520d7c2070a7600ea0cec01d111905ce1328172800b00145bb411785ce040a079c11701e617fc039412d83e61722008c011025a28920c9c3170629063e1968192831715742398067063a18c20c0c1ef044d05e616b80b682eb0abc19483bf0379058e2a5855701da13e20b0c2db0546102a0aac10712b6188a0a2c5450af500e613d81e90072051209bc05100820472099c1f306520abc10d8207076a09442bd853b12dd039e09b80e681a304dc099404181a201020a4c179008104461428110827f02fc0d7411583560672080c29b051503f61878a2681f7106409f403b8b7600ea066c56501f9032e19481b2818f14541d440a58a2a0f42051c1e505dd028626b849680bf000402f409b847a062a03bc1f30586090201ac035054d017605d80ad09e100a60c783eb0052026a02ac01d1109010e1f1843108fe1012011c90100ae060408e401584ea166a004c00905fe002400e8023002a0adc05b4015803a002400a80238a2a1e2200ac22300120abc4f380550a2203144de8515110e21cc2e58557157d002602a80090b3a084c004c1490012083416a804102920024409805510ee1d9c42082d7111a088c2ab847b04ba0b140b881fb03bd003e1e78370801329ac0a481f300aa14440048015078e0d0c007401594d61854228805d070213741cb80150af60e142a282e8801f0524004851100aa21dc0f9800f072e1b9419a830309f602dc011802d06ce29ac0f98255094a05544338033811a2232007c51103e629ac1e38149001201540fb83650a7615ec03882f7049e2b9c05b800f09f6066400a86e5004600b41568a6b10ee0c5412a826f02aa14041b4401585ee01dc0388007019a03ea007c335062e13d451686e480130a1c007814914d6015443b81f3002a0f9c1aa81c90b6205c4004888d02aa00cc021878d062a060c48080570131010e1ec81f7083a273c06586fe80670a1c1ec81f7014a03d43c6841d139e010416a86fe802b052400780050a2229ac02a887703e607dc00a843b065e0e8444684fb0a96159c2e5815503a20b54020810b0f1a060c48080c7174100560a48101001e1444535805510ee07cc0088033002a00242ef853f111a05c430a845102aa066418c835b06ba05d4050809910ee1e34021841d1552032c05b40a190ee09543c68043083a2aa404ec087016d010e43b878d008614bc48840158a2207cc0088033029207dc00a891502c61852019ca6b03de0d1c122401583e629ac0a4851100aa21dc4468155050e16c4050809d020207dc0ba8015156613ec05b835b06ba04541564015829207cc535851100aa21dc446815502ea172c14385b101420274080800f000a07dc00a84510a96159c0e882d50066098c020401594d6015414385b101460c6400a4101850e05242888a6b00aa07cc0fb8207043607bc080845f06320e1429d85450c2a16c40518163002b0054257806f0d8d0056535805510ee22340aa8175050e16c40508015079e023c0b0807282c70b5c1908092802b29ac14385b10142015443b83d9111a05540ba84bb002a131c20b845d0a710526157801d00aa144406281490f0a129421089bd10f2020411182d50082)))) (q (q (ReplayFast.packedGroup 6 0x1bc4314801d03960db40464047800e00cc47980b6806700bc0068005056e013a017c055001a145412e81a3000a0084017801d00660f0406386f90e0a231432c82d70f1e205402485b503fa076c573844505ca24dc0b84033806600be0108005055e0074017803981021e3a017c08107dd00860068005004202dc00e82b512750086158800d800a008401381f5005e00840138005000e003400e81550e2a1c7c46286dd008e01741e084a301ca105c1a480390eee091c304405d900a09ec3898520808f01540178021000a00340aa871d0d5e1c6c3768027000e155404f80470a260f042c282af01ca143c2b98207099a16942d680d709cd011e00e877f01aa014c311400d805e00840138005000e0154023800d00ba08dc53f84a280bb008402a802f008e003414b852c808f001c426834d005f00840138005005e07d2019c00711e500be0108027000a001c02a8555005e00744798513006602e4072860b069200e440a403391e60f0400e809f0172182c162878f02e212942eb80dd1192076c2b9840e805f008400280230042009c00280070172182c05a4021800a001c02a80b7005e172c15780330a3a084428e8021008e2d0a019c00500aa00bc2e580b7055e001c2aa801d0066017428983c1170a2b2404084cd0ae61ddc101877080bb02043bf403380aa155405b81ab12fe1c6c37684eb000e0a6c04082350e62144c019402f805e0174041800480bb0014017800700d601743e588150b6a017e072800b83d20d2402f800a80d7001400e80b705360b3c02ec005003a182c05c80810ee100be00280b7005e147459f80050a3a001c02a808d00ba02e40ac87c0805f00bc05b8005000e0154305808d00ba02e43e084c9125a26ba02ec60b0041013e00e81ca805f001c002809110f1008605c87ba800b01544208767005e001400d8171049200bc02a800504ba07dc00381b3170a2e7c51084cd0ae629ac0ff4005805e172c02a800710aa06cc3b388410aaa09dc0028087058a25fc0b887150e360b9c13a8157118a1bb429282bd04f20f5428f823f024604945538439167608b44eb400580ba00bc3e4827700260154010800710aa06cc3b388410aaa02dc15081ab04e210c4517897f09261c5438d80a702ae2314376810d015213b418c831d064605842058737049e11fc24381710cda09f403c804f000a2c3437285af044a04c202ec02f04ee172c02a85e5000e21540d98767108215541e08033016e021c0aa82c504261c5438e8ac902e2097c0ab818b0aea09d408b40338782172c02a855503562e14138897f145e2cec2ca84cf09a21c5438d849304ae097c46286ed05da13b418e83230f6e0eac30b846102e500be44682d70042223402e8489093a00cc0fb8007016e1bfc0e581830862131401782b11026034c257405d911a05e402a8555000e21541e081b3006609742c686fb0dd61be40fb853103460e9c15884cd0b1e16544098a6b094a107c1e5403380422234003805504ee004c16b80b7006606ac1508489093a09c40c184310596132c2628171093e017414880a70115017633788c5064d00ce003885504ee06cc3b3884100aa155405b81ab006601ac27684e70a9a0c74191858f0b2a1344252841f00ea118c274805d03ae03c203ac41f094a01a458786d503b20a74208406b90aa06cc3b388410dd21bc437688c50dba1bf420f815280d31c8c4718b0e80430154003885510ee00842e581b3120a008402a800710aa21dc2e5809d008f06ac5654021911a05e4003885500aa21dc44681590119001e0038433000e03140038021003a011c1a6806380a61e12010c00700420312011cb9108d100860038047032a0abc00e89bd10f22b943c74007808e0d2c02a855510821d9c00385cb0c7e1c8438d871d0cd21bb4357802107d6008c0d1825d0a2a006c54780a512be08bc55284ed072215dc03286608047001c2e58055008e18fc39086690e2a23140ab86790ece21042aa87c904ee018c0118067058a1e340b882e704ea0afc541807504f2048c077812116be097c0ee82310c9606b430b406384ee001c02a82510047001c3e48277002600841f585cb00aa18fc3908677016e0a841388601028d008600385cb00aa011c31f871d0d5e1c6c37687210cd21c543b388410696155443b80210346097428a801b1582096c0d38a8f014a08bc1c881130aee088432e865f0c361aa40358373024e17541e44021808e001c43b85cb00aa1f2413b802300c602dc03380210f19019e48481831202016c04280990dca1914107406384e20912011c877069a001e44682d700d22234023834b016e02f41f582b11026019c21682cb091205c403180a70162043c20581cb000e008c0c9406384e6015428a825d034615544f988cd0ce60194031832a80cf01a405e888d14aa02dc0fb82ad008e21043b382b1102610d40288067014e04740bf8315041a000a033c4a504e6175c02a851504ba068c2aa808913e6233434286fd0cca1ca433b806500ce018c2c4803714e608bc54183b10576118c1ef8634817b02dc034888d10ee295402388410ece02fc02a855503460974044866504620194117825b04961a142eb827313e6085c10e8219006e19dc2fd82eb07620f6c23384a90c69022644b8ba880d3223416b8069002609dc3e4888d016e02f424e84890202) (q (ReplayFast.packedGroup 6 0x58c000411d82ea000208bc12d000104560ae8000819b0334000411382660002087c995000101de03b800081fb075400040f981f2000201ac0350001001600280fc8197032c000403d807a0002086c1cd000103b60768000821706e4000410983120002082ca13000104060c6800081f716cc00040f18aca0002077c61f000103ae2cc80008143028400040e5838e0002071c2c30001037e2bf800081bb10ec00040d78526000206ac3ff0001034e1368000819315f400040c783e60002062c451000102f608280008177093400040b187260002057c39b000102b6194800081531214000406d80da0002053c91b000102964678000813b0f740004091867a0002045cb73000102263ce8000810b235c00040839062000203cc915000101d600286a280d700142694061800a18e202fc351000101664c6800080ab13ec000404b836a0002023c1bb000100ce19a8000805f158c0004023866e0002010c33b0001006e27e800080330714000400d86620002005c57b0299001e4468001016e001c2e582230f1a07ac06d800b001a079c218810d039e06ec030814b004e01c420384f509e6027c0f8857310260164004855704ba28ea006c001016e001c111878d001607ac42a87c9010e256c38e86af04c1002e00080db03e609b44c681c505020e2c192400781c6000407f81f3016e1f24136898d038a2ac41c98299040207e2002c4e1000300140498001005e20cc420801d0ef60014111802b0046017a000c005005e001c43b82230056000400d82b7008d001e0028093000e00640058433003a01540028223016e00840d2800d000200cc3bf80790aa611d44d18176806700140038223016e008e15b80208033001400c8005000e088c05b8055001a0e940b882730bae1d9c01081a500022ccc38a87210e3a055c46286770d5e08fc5428291017602b428a81430aa613440b285b68043004c00e8005009610cc3b887bb006600340008b9300a9001e0178007000a21dc111802b10160004158801a800f008c0008007010201aa003c023016e0ac401180b70106001c00e82af056601e41478770800f008c05b800d00ea05c417385d7010609c400087c9010a1e342528b0b0e5e1cb434086dd057e00840038069083e04e45964021805e00140a381b10041021601182b3016d020e006800116661c54462807504b1017e002822300562004138877b00020c3c186830b108a172c35686c51121001e00387bb01722152025c5b50b9a017a005c4330b6a1444005804a80fb0afc3418b0a808f011c3c2406b902600743bb402f8002001403582230056003423780bf07460014049802e80f306743c7402f80d600bc00e878e80d7001400c802f869a0006017800110ee14745a18001005e21dc0358785000a088c15b802a80d700040178047803a21da017c005008e1474035802f039602e4111802b056e00ca017c06b000a011c111802b00aa172c2a982b9017e11ec486871b0d761bb41fa802f0392042c3bf402f808e01e4002806b057211ec02a8223005602fc2a985cb121a1c6c35d86ed07ea147401787bb0b6a0b042e14079800a011c111802b00aa07ec15c406b803a011e00280190b961794023878d1422042c0064047800a00640028223016e1d9c420804704ee003405f807502e20b9c13880550aa62d4c29287150e42055c4628677015608fc1ea806a808f001411180b714420e944ba85cb0bca01540ad8acb014e21540288254805f0014111802b0f660acc3b84023800a088a010c2670479000600282b9004200740c184310002001400c85cb000a088c05b801d0ece21044ba80550aa62d4c0a187150e36165c2688a2102ae231404483a5004a02ec05681710006186c541851f00f6059a010c005008e00040fb82b1055a0adc017877680030004010802280d727cc091811480bb032407a80a8804700043b880050f920174111802b05661eca000c00100d6016c00e800503060f840118ace800301ac00e81b30862001402a800d0002024c50888410ece09dc42a888d016e09c42e58b530e2a1c6c0ab88c50dda01d40b882e701562a0c29283d50246049408a815b04d6139c05d84e880eb00141d2406b800a017411181f505410176009802f8b6a0c1a00dc01b005e0d343c2800500a60ae2017c005044602dc00d802f10f21e3c006804f82d203ea023c223016d006e00e801b04ee001415c80df0d2100ce04987ca805f0014049402383c60bd2010c01d0f91006e002801d0033024c446400d800a0ae2003c35910a90006000840d01b616bc119400580aa15540038005001a068c28a8021055e008c28e8019016e00740e98211082e11a4075808680330014011851d001a015401082af0b96145412e81a3000e15545c282b10b2e0c3c268897f12be2b0451e8a2f04220a4438d871d071a01f432980190dda09a401784c9069e1d6440581fd0036076c24a402f8e9e0cac1e480af0c41008e01085cb00aa003428a86b1005e003402a8023004100be01085cb00aa003428a8005000e020456083c1003a1dfa011c0070e9e20b4113402180aa003428a825d034607dc002802f0a3a008401980b7003a074c0e5842f0046011c024858b0de619640fe81db009e20542da827b14b204241f48ab2809f001401980b7005e147400681d3085e008c02a80470b16) (ReplayFast.packedGroup 6 0x2dc0008877057202fc1d281710ba2000448c887680170034446800b001f001402889010306046c07b8099017600442d4831500e2003c0198301028a0e5a008c901000a01440c1809904aa02ec00080c70022039c019802d00a90046002805104aa060c48080bb14d6000409b80410892000c1cb82e900e22ab2007c90110de003c039400d816e002600283670025001e2e5827b062a05fc03780df14d602ec02b81c1000e11ec2f58715118a04440c8834d1201001e06f828d14d600041d6870b05fa0992002c813001a00040638005093a00a416b80b70012001c03c809101a60042003c00910aa00340028093011a0b5c05b800110ee02fc4098271093a03c4420844709020b2c2fe81710a960f6420d81d1000e19bc35b829107e6066418c80a90021001e1738157000e098a004c00d000a0b5c150808d016e204c008818300490016409801b058a05c41738275044600243e4888d0b96000443b88410ece155c12e8107010e149438a871b07b211ec0918157118a00540ef827907aa068400240098036003406380d30032002402a839f04460b8429d8541005e00843c68067151a027c46c82068043006c043800110ee22342e580cf0011006e40980b7002202dc44685cb1026000443b88410ece006c01a8171054200c417381f704e2172c0108557020e259429287150e4211340a7867902ae231433b80ab04f20f5409f82910352186404b820516be0184328809a806b02dc2e582530063215400084e510ed006e00682a10306009400d402f8032031c13f8128805303c4017848c804b000406380e51202016c1f0809901cd00860698001018e099c07681c30111006e0be80d31202016c04c81370322012c166400d801a0b5c01081710bae204c173800110ee006c42a802508de01a2012c08d0019001e0558279043a001a00dc01b102602dc138800110ee0d2c01081710bae0b9c1ec8b0b0e5e1c9c39686810d5a1b2c0558279135a08741a2869500d50086165800c8037024c006c88d00170004550400980320322003c07506710006018801d000e03c4005803500f20854003800b14d600a442a802501e2027c01a80790782107c06384a5001a05c42eb800908ba000423588e500d2006c2b982e5172e010a004c7671082001c078800b00260024535802910aa027c01a8079011a00f401885fd05fa008c01080d902f6043c20482a907ae03a4121403d883e05ba006c2cb000d002e0188007007e002c24484310116003405b84b510261274066809f007a004201fc2d7000d002e05b8813001600440038079011a003405b827110aa21043b3802501a6031404185330596129420f81710bae0b9c58580690e5e1cb423986810dba0f0c081400b816e204c005801185621f22005c00d013e0e1400885a3017a29240054011818e034c02c800d013e0e1400380b704e200c400881e3009600fc1db819680230e141bc8acf0dca0044256845b023e04bc0b885d705ce01f2021c5490302053201aca6b01e200c41f184830a4e040414381e101b2043a006c031006a003201ec0d3070a078407781e3009604f2006c025000e00c40068435017602c406e80a1037e08aa012c093000d008e22480448017034c0188035018e0612003c023006203fc1f587671082223400980070b96002c0cf803d086201740c1802516ea1b9417282f1030e05c4139855704ba1494386891d012a04ec061403d802600242e5803115820ee41e08855001a10d405d805106e1002e018802314d6031c021843100ba060c012844900061b94038803d03da042c10f809f0015010e44680230062172c53580430e2a1c7c15c88c50dba11d45878855086a02ec0588051022204343ff819080872ccc15c4031808e03c402182af015a031c14780310c1616fc0db850b076a086c042818e808f010c023802b006201fc3bb8049013a014e15887708093010c03f878f0b9602b4157819b018e01242ab897f0e2a0d2446285f88093010c05780ad055e00c40638077009100c615780ad018e298c1a485c50196081c01d8053070a14ec08e80a500620c5c053409d855e02b406380b9069206bc2e2407f808602b415780470102066a03bc0ad01da0d2406540498692142a023c0ad008e25541a480eb00a6045a021c04314d60124078823901f20b5c37f404980860a6c003836704ed00a600680fb016201e41f186c300520402021c02305ae0a82011c88d0092001c063881300fe10c40c18a210f92034c02c812112fe1c544628077013a15cc54e81710046012c0828acf029604ac021827d022a01cc1a3866c8047034c06380c900aa14ec01182e0813b00d406380d300b204643728acf04fa03ca03bc0ed018e034c13380770416010c0f18ace80ff204c024800714421f2401a8855018e034c090897f0e2a1c7c46286dd05122c2c03f407780aa02740414049854a001e0638007005602b4157804712aa09ec075834900a616c2023c0ad0692032c00c8112800f223400380b7010e09ec02480db01be0c5455982c500de011c0a5811701ae178c068807702d5035e06f845903c201de07a84aa80931e3428380e115660664024405394d6031c10d820703de0512024c0d7004e088c12e8557001229ac2cf8ad500a61c842b980e30cb201dc42a81db009207f2029c053010d00060de80008243))) (q (ReplayFast.packedGroup 4 0xc015800700120d343c7800b056e1f2a005c0b50005002600080030056202c1598784800f000c01580070146014c3bb4007809a000a002c06d01960d6c2e2400380120b5c0058171111a00240028223010e001c42a801310821d9c53585cb001a037c001802300f60b942ab825d0a3225fc560886b0e2a0ef42bb857502ae231408187e512ed001e0028009010e2234003800d911a172c0048223010e000443b81410f19002e1628009801600240068005002600040468877016e02fc12e819f01e221043b3849d059605c413989f30cde19cc0ab8667001e17f42a58079119a096c2238065006e0bac104400f816e0014009800b033e0004004800f10aa023443b80bf059605c44f986750c5211741f8400f800a004c00680b7056e003c3c6400d816e0014009800b033e00240008877059605c4139801f011a0022005c0930013223405b800b10aa000443b8b63016e2234005800d000a004c0cf8855000221dc3b3800905ca0bc4047817100f6172c13985570a3209744bf8ac114761c3448e8715077a15dc0608157118a147c2134009816e2234005800d00120014009819f10aa000443b88410ece29ac011801704ba14642ab841b0b9625fc48e8ac115aa1c541de83c50aee15d40ec88c5084e1f944f8815112f500360058855111a) (q (ReplayFast.packedGroup 3 0x2b415785c501fa0024000806310f1001600182af015a0004063800714c617140028011000602b415785c5082e03f4015800900022c14005803908de000c599816d0e36066435d806d0632262a005c00101021e12002c003015a0abc2e2841701fa00ac0048001003a00145828199001611bc0b6804f0f1d0026043800900060abc0568001018e298c2e2800d001e00464e4820700760dec29d8090801f00340018009015a298c28e8001055e29fc2e2400d800600240568a630a3a00ac00e800b069a00e2005c00105a2000a002c003015a0abc0024009810e001e00180010012001c28e80b90211002600e8002800f) (ReplayFast.packedGroup 2 0x180d500060abc0568001018e17042e280070022001c00180ad055e00142e2841701fa00041118009001611bc1a6878f10ae02cc0b483c113721b5c36d889f07ee0c640368019004e097428c805e801721e4426823b0f09001e00180ad055e171407e80090986001c237834d15c21e3a003c0030986))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H4 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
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
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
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
  have good : Claims4 f s2375948 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4036,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z999,Z2158,(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨(R u7 Z341 7),Z4151,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u121 Z1271 121),Z2358,Z3589⟩,⟨Z547,(R u96 Z1642 96),Z2624,Z3830⟩,⟨Z802,(R u101 Z1898 101),(R u56 Z2865 56),Z3949⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4056,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1049 u5 5),(R u43 Z2230 43),Z3327⟩,⟨(R u65 Z428 65),Z1379,(R u43 Z2383 43),Z3661⟩,⟨Z602,Z1727,Z2681,Z3879⟩,⟨Z876,(R u101 Z1938 101),(R u121 Z2937 121),Z3970⟩⟩,⟨⟨⟨Z141,(R Z4097 u60 60),Z141,Z141⟩,(R u7 Z1148 7),(R Z2270 u107 107),Z3445⟩,⟨Z460,(R Z1472 u30 30),Z2478,Z3715⟩,⟨Z670,Z1763,(R u101 Z2736 101),Z3904⟩,⟨Z903,(R u56 Z2028 56),(R (R Z3100 u92 92) u122 122),Z3990⟩⟩,⟨⟨⟨Z190,Z4120,Z190,Z190⟩,(R u56 Z1201 56),Z2332,Z3525⟩,⟨Z486,(R u94 Z1546 94),Z2541,Z3764⟩,⟨Z754,Z1853,Z2786,Z3928⟩,⟨Z945,(R u57 (R u43 Z2080 43) 57),(R u121 Z3150 121),(R Z4014 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4040,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1017 u92 92),(R Z2168 u122 122),Z3302⟩,⟨⟨(R u71 Z366 71),(R (R Z4159 u51 51) u60 60),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u121 Z1279 121),Z2367,Z3613⟩,⟨(R u28 Z560 28),(R u37 (R u1 Z1666 1) 37),Z2643,Z3835⟩,⟨(R u1 Z817 1),Z1905,(R (R u56 Z2883 56) u64 64),Z3954⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4062 u60 60),(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1075 u69 69),Z2238,Z3337⟩,⟨Z443,(R Z1390 u92 92),(R u63 (R u43 Z2394 43) 63),Z3668⟩,⟨(R Z621 u5 5),Z1732,Z2688,Z3883⟩,⟨Z881,(R u37 (R u7 Z1962 7) 37),(R u121 Z2941 121),(R Z3975 u51 51)⟩⟩,⟨⟨⟨Z161,Z4103,Z161,Z161⟩,(R u71 Z1165 71),(R u37 Z2281 37),Z3472⟩,⟨Z470,(R u96 (R u94 Z1529 94) 96),Z2486,Z3721⟩,⟨(R u7 Z713 7),(R Z1817 u107 107),Z2748,Z3908⟩,⟨Z907,Z2033,Z3105,(R Z3996 u60 60)⟩⟩,⟨⟨⟨(R Z269 u5 5),(R Z4126 u60 60),(R Z269 u5 5),(R Z269 u5 5)⟩,Z1220,Z2339,Z3534⟩,⟨Z493,(R u63 Z1568 63),(R Z2565 u58 58),Z3775⟩,⟨Z771,Z1866,(R Z2800 u120 120),(R Z3934 u60 60)⟩,⟨Z952,(R Z2112 u107 107),(R (R (R Z3180 u30 30) u58 58) u64 64),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4045 u51 51),(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1021 u92 92),(R (R u43 Z2193 43) u59 59),(R (R Z3311 u120 120) u127 127)⟩,⟨Z386,(R (R Z1313 u30 30) u58 58),Z2372,Z3641⟩,⟨Z579,(R u101 (R u65 Z1692 65) 101),Z2647,Z3866⟩,⟨(R u65 Z849 65),(R u37 Z1912 37),(R u57 Z2924 57),Z3960⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4082,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1102 u30 30),Z2262,Z3382⟩,⟨Z452,(R u28 Z1396 28),Z2435,Z3691⟩,⟨(R Z647 u69 69),Z1752,(R Z2699 u120 120),Z3895⟩,⟨Z891,(R u101 (R u71 Z1988 71) 101),(R (R u121 Z2945 121) u122 122),Z3981⟩⟩,⟨⟨⟨Z182,Z4108,Z182,Z182⟩,(R u71 Z1174 71),(R u101 Z2304 101),Z3506⟩,⟨Z477,(R u94 Z1536 94),(R u57 Z2497 57),Z3741⟩,⟨(R u7 Z722 7),Z1839,Z2760,Z3916⟩,⟨Z911,(R Z2058 u120 120),(R u57 Z3112 57),Z4001⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4133,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u57 Z1239 57),Z2343,Z3566⟩,⟨(R u43 Z509 43),(R u96 Z1580 96),Z2580,Z3782⟩,⟨(R u96 Z787 96),Z1870,(R Z2805 u120 120),Z3940⟩,⟨Z964,(R Z2140 u58 58),(R (R (R Z3184 u30 30) u58 58) u64 64),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4052,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1028,(R u43 Z2224 43),Z3321⟩,⟨(R u65 Z415 65),(R (R Z1338 u92 92) u122 122),Z2379,Z3653⟩,⟨(R Z596 u92 92),Z1712,(R u56 Z2666 56),Z3875⟩,⟨Z864,(R u101 Z1933 101),(R u57 Z2928 57),Z3964⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4090,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1137 7),Z2266,Z3388⟩,⟨Z456,(R (R (R u28 Z1419 28) u32 32) u60 60),(R Z2460 u64 64),Z3708⟩,⟨Z656,Z1757,Z2722,Z3899⟩,⟨Z897,Z2011,Z3083,Z3986⟩⟩,⟨⟨⟨Z186,Z4114,Z186,Z186⟩,(R u56 Z1189 56),(R u101 Z2322 101),Z3515⟩,⟨Z481,(R u96 (R u94 Z1540 94) 96),(R u121 Z2523 121),Z3760⟩,⟨(R u71 Z740 71),Z1845,(R u56 Z2769 56),Z3921⟩,⟨Z916,(R u57 (R u43 Z2067 43) 57),(R u121 Z3136 121),Z4008⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4138,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u57 Z1253 57),Z2347,Z3572⟩,⟨Z531,(R u96 Z1585 96),(R Z2589 u122 122),Z3826⟩,⟨(R u96 Z796 96),(R u101 Z1891 101),Z2845,Z3944⟩,⟨(R u28 Z981 28),Z2144,(R u94 Z3194 94),(R Z4029 u51 51)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4037,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1002,(R Z2164 u122 122),(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨⟨(R u7 Z343 7),(R Z4153 u51 51),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u121 Z1274 121),Z2361,Z3591⟩,⟨(R u28 Z549 28),(R u96 (R u94 Z1647 94) 96),Z2639,Z3831⟩,⟨(R u96 Z803 96),(R u101 Z1899 101),(R u56 Z2871 56),Z3950⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4058,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1056,(R u43 Z2232 43),Z3333⟩,⟨(R u65 Z431 65),Z1381,(R u63 Z2385 63),Z3663⟩,⟨Z605,Z1728,Z2682,Z3880⟩,⟨Z877,(R u101 Z1939 101),(R u121 Z2938 121),Z3971⟩⟩,⟨⟨⟨Z154,(R Z4098 u60 60),Z154,Z154⟩,(R u7 Z1149 7),(R Z2271 u107 107),Z3446⟩,⟨Z462,Z1499,Z2482,Z3716⟩,⟨(R u94 Z697 94),Z1765,(R u101 Z2738 101),Z3905⟩,⟨Z904,Z2029,(R (R Z3101 u92 92) u122 122),Z3992⟩⟩,⟨⟨⟨Z261,Z4121,Z261,Z261⟩,(R Z1203 u32 32),Z2333,Z3528⟩,⟨Z487,(R u94 Z1551 94),Z2551,Z3769⟩,⟨Z758,Z1860,Z2796,(R Z3929 u51 51)⟩,⟨Z947,(R u121 Z2096 121),(R Z3155 u127 127),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4041,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1018 u92 92),(R Z2169 u122 122),(R u96 Z3303 96)⟩,⟨⟨(R u71 Z367 71),(R Z4160 u51 51),(R u71 Z367 71),(R u71 Z367 71)⟩,(R u121 Z1280 121),Z2368,Z3620⟩,⟨Z568,(R u37 (R u1 Z1672 1) 37),Z2644,Z3837⟩,⟨(R u1 Z823 1),(R u37 Z1906 37),(R (R u56 Z2884 56) u64 64),(R Z3955 u51 51)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4063,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1076,Z2241,Z3339⟩,⟨Z444,(R Z1391 u92 92),(R u63 (R u43 Z2401 43) 63),Z3670⟩,⟨Z637,Z1734,Z2689,Z3884⟩,⟨Z882,(R u37 (R u7 Z1971 7) 37),(R u121 Z2942 121),(R Z3977 u60 60)⟩⟩,⟨⟨⟨Z178,Z4104,Z178,Z178⟩,(R u71 Z1167 71),(R u37 Z2285 37),Z3500⟩,⟨Z472,(R u96 (R u94 Z1530 94) 96),Z2487,Z3722⟩,⟨(R u7 Z714 7),Z1818,Z2753,Z3913⟩,⟨Z908,Z2048,(R u63 (R u57 Z3106 57) 63),Z3997⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4127 u60 60),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u96 Z1225 96),Z2340,Z3545⟩,⟨(R u43 Z497 43),(R u63 Z1569 63),(R Z2566 u58 58),Z3776⟩,⟨Z773,Z1867,(R Z2801 u120 120),Z3935⟩,⟨Z954,Z2117,(R (R (R Z3181 u30 30) u58 58) u64 64),Z4021⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4047 u60 60),(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1022 u92 92),(R (R u43 Z2194 43) u59 59),Z3317⟩,⟨Z387,(R u94 Z1319 94),Z2373,Z3645⟩,⟨(R Z593 u92 92),(R u101 (R u65 Z1698 65) 101),(R u56 Z2659 56),Z3868⟩,⟨(R u65 Z851 65),(R u37 Z1913 37),(R u57 Z2925 57),Z3961⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4085,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u94 Z1117 94),Z2263,Z3384⟩,⟨Z453,(R u28 Z1397 28),(R Z2456 u64 64),Z3694⟩,⟨(R Z649 u69 69),Z1753,Z2700,Z3896⟩,⟨Z892,(R u101 (R u71 Z1997 71) 101),(R u121 Z3027 121),Z3982⟩⟩,⟨⟨⟨Z183,(R Z4109 u51 51),Z183,Z183⟩,(R u71 Z1175 71),(R u101 Z2310 101),Z3509⟩,⟨Z478,(R u96 (R u94 Z1537 94) 96),(R Z2511 u51 51),Z3756⟩,⟨(R u7 Z723 7),Z1842,(R u56 Z2764 56),Z3918⟩,⟨Z912,(R Z2060 u120 120),(R u63 (R u57 Z3116 57) 63),Z4004⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4134,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u57 Z1242 57),Z2344,Z3568⟩,⟨Z520,(R u96 Z1581 96),Z2583,Z3783⟩,⟨(R u96 Z790 96),(R u37 (R Z1888 u5 5) 37),Z2806,Z3941⟩,⟨Z966,(R Z2141 u58 58),Z3186,Z4025⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4053,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1030,(R u43 Z2225 43),Z3322⟩,⟨(R u65 Z421 65),Z1341,Z2380,Z3654⟩,⟨(R Z597 u92 92),Z1723,Z2675,Z3876⟩,⟨Z868,(R u101 Z1934 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3966⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4091,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1139 7),Z2267,Z3412⟩,⟨Z457,Z1461,(R Z2461 u64 64),Z3710⟩,⟨Z657,Z1758,(R u101 Z2729 101),Z3900⟩,⟨Z899,Z2022,Z3084,Z3987⟩⟩,⟨⟨⟨Z187,Z4115,Z187,Z187⟩,Z1194,Z2325,Z3517⟩,⟨Z482,(R u96 (R u94 Z1541 94) 96),(R u121 Z2525 121),Z3761⟩,⟨(R u71 Z742 71),Z1846,Z2771,Z3922⟩,⟨Z917,(R u57 Z2070 57),(R u121 Z3137 121),Z4010⟩⟩,⟨⟨⟨Z334,Z4147,Z334,Z334⟩,(R u121 Z1265 121),Z2348,Z3575⟩,⟨(R Z541 u107 107),(R u96 (R u94 Z1634 94) 96),(R Z2591 u122 122),Z3827⟩,⟨(R u96 Z798 96),(R u101 Z1892 101),(R (R Z2856 u120 120) u127 127),Z3946⟩,⟨(R u28 Z985 28),Z2145,(R u94 Z3200 94),(R Z4031 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4038,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1012,(R Z2166 u122 122),(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨⟨(R u7 Z344 7),(R Z4155 u60 60),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u121 Z1276 121),Z2362,Z3593⟩,⟨(R u28 Z552 28),(R u96 (R u94 Z1648 94) 96),Z2641,Z3832⟩,⟨(R u96 Z804 96),(R u101 Z1901 101),(R (R u56 Z2880 56) u64 64),Z3951⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4059,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1067,Z2234,Z3334⟩,⟨Z436,(R Z1388 u92 92),(R u63 (R u43 Z2388 43) 63),Z3665⟩,⟨Z609,Z1729,Z2683,Z3881⟩,⟨Z879,(R u101 Z1940 101),(R u121 Z2939 121),Z3973⟩⟩,⟨⟨⟨Z157,Z4099,Z157,Z157⟩,(R u71 Z1161 71),(R Z2274 u107 107),Z3449⟩,⟨Z467,(R u96 (R u94 Z1527 94) 96),Z2484,Z3718⟩,⟨Z700,(R Z1788 u51 51),(R u101 Z2740 101),Z3906⟩,⟨Z905,(R u56 Z2030 56),(R (R Z3102 u92 92) u122 122),Z3993⟩⟩,⟨⟨⟨Z264,(R Z4122 u51 51),Z264,Z264⟩,(R u96 Z1213 96),Z2335,Z3530⟩,⟨Z490,Z1553,(R Z2562 u58 58),Z3773⟩,⟨Z762,Z1863,Z2797,(R Z3930 u51 51)⟩,⟨Z948,(R u121 Z2100 121),Z3158,Z4017⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4043,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1019,(R u43 Z2188 43),(R u96 Z3306 96)⟩,⟨⟨(R u71 Z368 71),(R Z4165 u60 60),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1288,Z2369,Z3632⟩,⟨Z573,(R u37 (R u1 Z1677 1) 37),Z2645,Z3854⟩,⟨(R u65 Z840 65),(R u37 Z1909 37),(R (R u56 Z2885 56) u64 64),(R Z3957 u60 60)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4079,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1077,Z2260,Z3341⟩,⟨Z446,(R Z1392 u92 92),(R (R Z2433 u107 107) u127 127),Z3674⟩,⟨Z638,Z1749,Z2693,Z3885⟩,⟨Z883,(R u37 (R u7 Z1973 7) 37),(R u121 Z2943 121),Z3978⟩⟩,⟨⟨⟨Z179,Z4105,Z179,Z179⟩,(R u71 Z1169 71),(R u37 Z2291 37),Z3501⟩,⟨Z473,(R u94 Z1531 94),Z2488,Z3724⟩,⟨(R u7 Z716 7),Z1819,(R u56 Z2754 56),Z3914⟩,⟨Z909,Z2052,(R u57 Z3110 57),Z3999⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4128,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1231 u120 120),Z2341,Z3546⟩,⟨(R u43 Z500 43),(R u63 Z1571 63),(R Z2567 u58 58),Z3778⟩,⟨Z776,Z1868,(R Z2802 u120 120),Z3936⟩,⟨Z958,Z2126,(R (R Z3182 u30 30) u64 64),Z4022⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4048,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1023,(R (R u43 Z2195 43) u59 59),Z3318⟩,⟨(R u1 Z392 1),Z1322,Z2374,Z3649⟩,⟨Z594,(R u101 (R u65 Z1703 65) 101),(R u56 Z2660 56),Z3873⟩,⟨(R u65 Z853 65),Z1931,(R u57 Z2926 57),Z3962⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4086,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u94 Z1119 94),Z2264,Z3385⟩,⟨Z454,(R u28 Z1402 28),(R Z2458 u64 64),Z3696⟩,⟨(R Z651 u69 69),Z1754,(R u37 Z2710 37),Z3897⟩,⟨Z894,(R u101 (R u71 Z1999 71) 101),(R u121 Z3029 121),Z3983⟩⟩,⟨⟨⟨Z184,(R Z4111 u60 60),Z184,Z184⟩,Z1182,(R u101 Z2313 101),Z3510⟩,⟨Z479,(R u96 (R u94 Z1538 94) 96),(R u121 Z2516 121),Z3758⟩,⟨(R u71 Z736 71),Z1843,(R u56 Z2766 56),Z3919⟩,⟨Z913,(R Z2061 u120 120),(R u63 (R u57 Z3117 57) 63),Z4005⟩⟩,⟨⟨⟨(R u71 Z328 71),(R Z4135 u51 51),(R u71 Z328 71),(R u71 Z328 71)⟩,(R u57 Z1248 57),Z2345,Z3569⟩,⟨Z522,(R u96 Z1582 96),Z2586,Z3801⟩,⟨(R u96 Z794 96),(R u101 Z1889 101),(R u63 (R u56 Z2808 56) 63),Z3942⟩,⟨Z969,(R Z2142 u58 58),(R u94 Z3188 94),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4054,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1032,(R u43 Z2227 43),Z3324⟩,⟨(R u65 Z422 65),(R u28 Z1347 28),Z2381,Z3656⟩,⟨(R Z598 u92 92),Z1724,Z2676,Z3877⟩,⟨Z873,(R u101 Z1936 101),(R u121 Z2935 121),Z3967⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4093 u51 51),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1141 7),Z2268,Z3437⟩,⟨Z458,(R Z1469 u30 30),Z2472,Z3712⟩,⟨Z665,Z1760,(R u101 Z2732 101),Z3902⟩,⟨Z901,(R u56 Z2023 56),Z3095,Z3988⟩⟩,⟨⟨⟨Z188,Z4118,Z188,Z188⟩,(R u56 Z1195 56),Z2329,Z3521⟩,⟨Z483,(R u96 (R u94 Z1542 94) 96),(R u121 Z2529 121),Z3762⟩,⟨(R u71 Z748 71),Z1848,Z2772,Z3925⟩,⟨(R Z940 u51 51),(R u57 Z2074 57),(R u121 Z3138 121),Z4011⟩⟩,⟨⟨⟨(R u7 Z338 7),(R Z4148 u51 51),(R u7 Z338 7),(R u7 Z338 7)⟩,(R u121 Z1268 121),Z2349,Z3582⟩,⟨(R Z545 u107 107),(R u96 (R u94 Z1636 94) 96),(R Z2592 u122 122),Z3828⟩,⟨(R u96 Z800 96),(R u101 Z1895 101),(R u56 Z2860 56),Z3947⟩,⟨Z993,Z2148,(R Z3205 u122 122),Z4032⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4039,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1015,(R Z2167 u122 122),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨(R u71 Z361 71),Z4156,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u121 Z1277 121),Z2366,Z3596⟩,⟨(R u28 Z558 28),(R u96 (R Z1657 u92 92) 96),Z2642,Z3833⟩,⟨Z811,(R u101 (R Z1904 u69 69) 101),(R (R u56 Z2881 56) u64 64),Z3953⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4060 u51 51),(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1070 u69 69),Z2236,Z3335⟩,⟨Z440,(R Z1389 u92 92),(R u63 Z2392 63),Z3666⟩,⟨Z612,Z1731,Z2687,Z3882⟩,⟨Z880,Z1958,(R u121 Z2940 121),Z3974⟩⟩,⟨⟨⟨Z160,Z4100,Z160,Z160⟩,(R u71 Z1163 71),Z2276,Z3469⟩,⟨Z469,(R u96 (R u94 Z1528 94) 96),Z2485,Z3719⟩,⟨(R u7 Z710 7),(R Z1813 u107 107),(R u101 Z2742 101),Z3907⟩,⟨Z906,(R u56 Z2031 56),(R (R Z3104 u92 92) u122 122),(R Z3994 u51 51)⟩⟩,⟨⟨⟨Z267,(R Z4123 u51 51),Z267,Z267⟩,(R u96 Z1219 96),Z2336,Z3531⟩,⟨Z491,(R u63 Z1566 63),(R Z2563 u58 58),Z3774⟩,⟨Z765,Z1865,Z2798,(R Z3933 u60 60)⟩,⟨Z950,(R u121 Z2109 121),(R (R Z3179 u58 58) u64 64),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4044,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1020 u92 92),(R (R u43 Z2191 43) u59 59),(R u96 Z3309 96)⟩,⟨(R u71 Z370 71),(R u28 Z1302 28),Z2371,Z3635⟩,⟨Z576,(R u37 (R u1 Z1678 1) 37),Z2646,Z3861⟩,⟨(R u65 Z845 65),(R u37 Z1910 37),(R u57 Z2923 57),Z3958⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4080,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1098 u30 30),Z2261,Z3372⟩,⟨Z450,Z1393,(R (R Z2434 u107 107) u127 127),Z3675⟩,⟨Z644,Z1750,(R Z2696 u120 120),Z3886⟩,⟨Z884,(R u37 (R u7 Z1974 7) 37),(R u121 Z2944 121),Z3980⟩⟩,⟨⟨⟨Z181,Z4107,Z181,Z181⟩,(R u71 Z1171 71),Z2299,Z3505⟩,⟨Z476,(R u94 Z1532 94),(R u57 Z2493 57),Z3733⟩,⟨(R u7 Z720 7),Z1831,(R u56 Z2755 56),Z3915⟩,⟨Z910,Z2055,(R u57 Z3111 57),Z4000⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4129,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1235,Z2342,Z3563⟩,⟨(R u43 Z503 43),(R u63 Z1572 63),Z2579,Z3780⟩,⟨(R Z779 u32 32),Z1869,(R Z2803 u120 120),Z3939⟩,⟨Z961,(R Z2138 u58 58),(R (R Z3183 u30 30) u58 58),Z4023⟩⟩⟩,⟨⟨⟨⟨Z35,Z4051,Z35,Z35⟩,Z1025,Z2223,Z3319⟩,⟨(R u1 Z398 1),(R u94 Z1331 94),Z2378,Z3652⟩,⟨(R Z595 u92 92),(R u101 (R u65 Z1704 65) 101),Z2663,Z3874⟩,⟨Z859,(R u101 Z1932 101),(R u57 Z2927 57),Z3963⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4089,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1125,Z2265,Z3386⟩,⟨Z455,(R u28 Z1408 28),(R Z2459 u64 64),Z3707⟩,⟨Z652,Z1755,(R u37 Z2716 37),Z3898⟩,⟨Z895,(R u101 (R u71 Z2000 71) 101),(R u121 Z3040 121),Z3985⟩⟩,⟨⟨⟨Z185,Z4112,Z185,Z185⟩,(R u56 Z1186 56),(R u101 Z2320 101),Z3514⟩,⟨Z480,(R u96 (R u94 Z1539 94) 96),(R u121 Z2519 121),Z3759⟩,⟨(R u71 Z739 71),Z1844,(R u56 Z2768 56),Z3920⟩,⟨Z915,Z2064,(R u63 (R u57 Z3118 57) 63),Z4007⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z4137 u60 60),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u57 Z1251 57),Z2346,Z3570⟩,⟨Z525,(R u96 Z1584 96),(R Z2588 u122 122),Z3823⟩,⟨Z795,(R u101 Z1890 101),(R u63 (R u56 Z2815 56) 63),Z3943⟩,⟨Z970,(R Z2143 u58 58),(R u94 Z3193 94),Z4028⟩⟩⟩,⟨⟨⟨⟨Z61,Z4055,Z61,Z61⟩,(R Z1046 u5 5),(R u43 Z2228 43),Z3325⟩,⟨(R u65 Z424 65),(R Z1367 u59 59),Z2382,Z3658⟩,⟨Z599,Z1726,Z2677,Z3878⟩,⟨Z875,(R u101 Z1937 101),(R u121 Z2936 121),Z3968⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4094 u51 51),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1145 7),Z2269,Z3439⟩,⟨Z459,(R Z1470 u30 30),Z2473,Z3713⟩,⟨Z667,Z1761,(R u101 Z2734 101),Z3903⟩,⟨Z902,(R u56 Z2025 56),(R Z3099 u122 122),Z3989⟩⟩,⟨⟨⟨Z189,Z4119,Z189,Z189⟩,(R u56 Z1198 56),Z2330,Z3524⟩,⟨Z484,(R u94 Z1545 94),(R u121 Z2532 121),Z3763⟩,⟨(R u71 Z749 71),Z1849,Z2784,Z3926⟩,⟨(R Z943 u51 51),(R u57 (R u43 Z2076 43) 57),(R u121 Z3149 121),(R Z4012 u51 51)⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z4150 u60 60),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u121 Z1270 121),Z2356,Z3583⟩,⟨Z546,(R u96 Z1641 96),(R Z2593 u122 122),Z3829⟩,⟨(R u96 Z801 96),(R u101 Z1896 101),(R u56 Z2862 56),Z3948⟩,⟨Z997,Z2150,(R u63 Z3231 63),Z4034⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2375948 ok2375948)
