import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s2215457 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 4362477609) (lf 53332690018385) (lf 3228003)) (node (lf 14026940553) (lf 103915996946589) (lf 15906726059) (lf 2031768)) (node (lf 51131384569877) (lf 8560262142083443769480) (lf 8389615723) (lf 51131384569877)) (node (lf 6641602578041397330052) (lf 12617996333166656897094) (lf 3359007) (lf 6641602578041397330052))) (node (node (lf 11074084997) (lf 12148170899) (lf 7181475939) (lf 3482023)) (node (lf 99516071190675) (lf 565315) (lf 139104127639725) (lf 16644407340)) (node (lf 10551960966121102983190) (lf 15906480325) (lf 140754468946156) (lf 10551960966121102983190)) (node (lf 10920940888539839889416) (lf 136904298930391) (lf 3522871) (lf 10920940888539839889416))) (node (node (lf 40134925950981) (lf 16711590041) (lf 1062977070778040484) (lf 3383707)) (node (lf 5838659603) (lf 112713432342661) (lf 1657385143260479568) (lf 13893058618)) (node (lf 106113677910173) (lf 53331750363153) (lf 3195139) (lf 106113677910173)) (node (lf 90673421238059478307651596) (lf 6376104027) (lf 3408201) (lf 90673421238059478307651596))) (node (node (lf 918820095555379332) (lf 35738222026797) (lf 57731273498697) (lf 10470227996)) (node (lf 32437539397651) (lf 7896134315035445444742) (lf 2056403) (lf 117661971955796)) (node (lf 11476983971) (lf 8043744303020015894674) (lf 3244303) (lf 11476983971)) (node (lf 16040468655) (lf 68725718556749) (lf 3539285) (lf 16040468655)))) (node (node (node (lf 1204359) (lf 106114751783085) (lf 12986944728738600517712) (lf 3457381)) (node (lf 7674638256168252833928) (lf 106115691405487) (lf 68726792478821) (lf 102265050841116)) (node (lf 88521223397525) (lf 12175328519692063703106) (lf 1007675) (lf 88521223397525)) (node (lf 3154452519) (lf 9076798002144061571222) (lf 3457321) (lf 3154452519))) (node (node (lf 13221798021) (lf 12685058227) (lf 15369789603) (lf 3424627)) (node (lf 86321931657349) (lf 1614019) (lf 139104127393965) (lf 1597620)) (node (lf 14966579355) (lf 647239) (lf 140754468831420) (lf 14966579355)) (node (lf 1400875) (lf 136903762043033) (lf 3195197) (lf 1400875))) (node (node (lf 6198790635083801870468) (lf 136352328220840) (lf 13208364209916567371814) (lf 3506559)) (node (lf 711652314142883974) (lf 117111747289221) (lf 1007715) (lf 16644571200)) (node (lf 106113677893785) (lf 123709085524113) (lf 3293443) (lf 106113677893785)) (node (lf 130303739125901) (lf 14967070875) (lf 3539273) (lf 130303739125901))) (node (node (lf 1302673) (lf 35738221912093) (lf 7047258185) (lf 12483493946)) (node (lf 102815008792731) (lf 44535120453701) (lf 1728691) (lf 126458199326806)) (node (lf 55528088969251) (lf 12544200349672429731860) (lf 3375377) (lf 55528088969251)) (node (lf 16040452263) (lf 6510338139) (lf 3490135) (lf 16040452263)))) (node (node (node (lf 1597603) (lf 864788446912512144) (lf 12986944727638820388896) (lf 3457383)) (node (lf 10134659219) (lf 105565935485086) (lf 7315693613) (lf 117659019165736)) (node (lf 846764701413228684) (lf 1053962173398220994) (lf 16980598971) (lf 846764701413228684)) (node (lf 783718705347707014) (lf 1777753) (lf 3309867) (lf 783718705347707014))) (node (node (lf 319495) (lf 846776247694688404) (lf 59930430971973) (lf 3375485)) (node (lf 117110136316053) (lf 1613893) (lf 7449960495) (lf 14228553812)) (node (lf 1318945) (lf 1695943) (lf 25636585566) (lf 1318945)) (node (lf 102816082665643) (lf 119311307448473) (lf 3440961) (lf 102816082665643))) (node (node (lf 42333143965709) (lf 11585104750433446281242) (lf 9076870068535266394310) (lf 1474567)) (node (lf 10805780629) (lf 8412670170696942895236) (lf 811059) (lf 2031811)) (node (lf 123708011454621) (lf 5839167571) (lf 3416479) (lf 123708011454621)) (node (lf 6936768500368374268044) (lf 53332555816989) (lf 3293515) (lf 6936768500368374268044))) (node (node (lf 1187857) (lf 106115557187757) (lf 136904835916005) (lf 13423018056)) (node (lf 120409073868947) (lf 99135754527527676485877768) (lf 16577781975) (lf 16644833376)) (node (lf 95119098552483) (lf 117112149942421) (lf 3277077) (lf 95119098552483)) (node (lf 35737416622121) (lf 6376087639) (lf 3318163) (lf 35737416622121)))) (node (node (node (lf 1409392645) (lf 417827) (lf 1153045214564909216) (lf 3375473)) (node (lf 46731190509587) (lf 175926223011872) (lf 68726792429645) (lf 16644374568)) (node (lf 6375612447) (lf 7315497029) (lf 1711436586065690716) (lf 6375612447)) (node (lf 57727112241189) (lf 1549291054346977352) (lf 3408183) (lf 57727112241189))) (node (node (lf 1368199) (lf 12953493657) (lf 13134550210374361710628) (lf 3473789)) (node (lf 117110136283269) (lf 55531042086981) (lf 7449927727) (lf 15436513382)) (node (lf 53328528777233) (lf 5436448841) (lf 141304157634752) (lf 53328528777233)) (node (lf 129205167055019) (lf 136904298930329) (lf 3547567) (lf 129205167055019))) (node (node (lf 95118293082253) (lf 9224227824150620029082) (lf 9076870068535266164902) (lf 1695879)) (node (lf 14563942553) (lf 98530627489893313900199942) (lf 2023651) (lf 14227767375)) (node (lf 8265006124671490523280) (lf 14698586323) (lf 3227913) (lf 8265006124671490523280)) (node (lf 7449485359) (lf 68725987057749) (lf 3375445) (lf 7449485359))) (node (node (lf 5436219409) (lf 139100906021045) (lf 7315742819) (lf 14362542166)) (node (lf 33537319477275) (lf 8560262142083443769540) (lf 16712016089) (lf 16644882534)) (node (lf 99517413499013) (lf 117112082825364) (lf 3195163) (lf 99517413499013)) (node (lf 26941055115281) (lf 1004422578034032798) (lf 3440993) (lf 26941055115281))))) (node (node (node (node (lf 1204357) (lf 3288670225) (lf 53332690018337) (lf 3375461)) (node (lf 11879587985) (lf 139100905971885) (lf 9224444023324234498218) (lf 16912679036)) (node (lf 85835946946058649289785356) (lf 8560262142083443753096) (lf 8389615707) (lf 85835946946058649289785356)) (node (lf 8412490009117514285188) (lf 12617996333166656897046) (lf 3375401) (lf 8412490009117514285188))) (node (node (lf 11074117765) (lf 12550824099) (lf 6778806307) (lf 3506545)) (node (lf 117108257235091) (lf 581699) (lf 139104127590605) (lf 12483723322)) (node (lf 12819112095) (lf 13758931085) (lf 1153060609606910140) (lf 12819112095)) (node (lf 10920940892388331929608) (lf 123709622509721) (lf 3359035) (lf 10920940892388331929608))) (node (node (lf 40134926016521) (lf 16711688345) (lf 1044961022799544484) (lf 3408255)) (node (lf 5838725143) (lf 125908377215173) (lf 1657385143260479536) (lf 16644522042)) (node (lf 123705863954589) (lf 5436416017) (lf 3227907) (lf 123705863954589)) (node (lf 90673421238059478307602444) (lf 6376087579) (lf 3424585) (lf 90673421238059478307602444))) (node (node (lf 918828891648401540) (lf 35738222026781) (lf 57731273498665) (lf 11275534376)) (node (lf 50031738724379) (lf 8486430125394151096454) (lf 2056371) (lf 125358553464916)) (node (lf 8338730055520019054755) (lf 1744981) (lf 3260687) (lf 8338730055520019054755)) (node (lf 12819226795) (lf 51132995575837) (lf 3359063) (lf 12819226795)))) (node (node (node (lf 1335431) (lf 97318390276241) (lf 12986944728738600517664) (lf 3539301)) (node (lf 1543675923) (lf 106115691405471) (lf 59930565189677) (lf 116558702215196)) (node (lf 86322065875085) (lf 1925325) (lf 8255135803) (lf 86322065875085)) (node (lf 6912548903) (lf 9076770979996205891734) (lf 3522857) (lf 6912548903))) (node (node (lf 7231862348606289805445) (lf 12148170901) (lf 15772475619) (lf 3252619)) (node (lf 99516339658901) (lf 1630403) (lf 1067481769849749676) (lf 13423247432)) (node (lf 14966579351) (lf 778319) (lf 8255299679) (lf 14966579351)) (node (lf 32438613270563) (lf 136904298930389) (lf 3350935) (lf 32438613270563))) (node (node (lf 1155085) (lf 136352328122520) (lf 13208337187768711561254) (lf 3539327)) (node (lf 963857191810515078) (lf 125908377182341) (lf 1007699) (lf 14227767363)) (node (lf 123705863938201) (lf 941365585509941392) (lf 3326211) (lf 123705863938201)) (node (lf 97318390243469) (lf 14698569883) (lf 3162443) (lf 97318390243469))) (node (node (lf 1433745) (lf 68723839311917) (lf 7047258153) (lf 12886147136)) (node (lf 102814874558611) (lf 44535120437257) (lf 1126035161941164210) (lf 16644751446)) (node (lf 24741763391493) (lf 12544182333624451366932) (lf 3457297) (lf 24741763391493)) (node (lf 16040583343) (lf 6510338135) (lf 3227993) (lf 16040583343)))) (node (node (node (lf 873787397950718084) (lf 864788446778294416) (lf 141302345490593) (lf 3506535)) (node (lf 10403111059) (lf 1581121) (lf 8389501005) (lf 123156577386536)) (node (lf 846763051944411276) (lf 1679437) (lf 16846250171) (lf 846763051944411276)) (node (lf 1035923583082487942) (lf 53332287348821) (lf 3326251) (lf 1035923583082487942))) (node (node (lf 581639) (lf 20804157478) (lf 59930162274341) (lf 3391869)) (node (lf 99516339626117) (lf 46734412161093) (lf 909415) (lf 14362771542)) (node (lf 35736342749213) (lf 1827023) (lf 25636487262) (lf 35736342749213)) (node (lf 102815948431523) (lf 136903762026649) (lf 3473729) (lf 102815948431523))) (node (node (lf 24740957888517) (lf 11585104749883086422042) (lf 9076870068535266394278) (lf 1474695)) (node (lf 10268876937) (lf 8412670172895966150788) (lf 679987) (lf 116561655005256)) (node (lf 123705863905425) (lf 6107603027) (lf 3482023) (lf 123705863905425)) (node (lf 8707709976289488486564) (lf 68725718605909) (lf 3342667) (lf 8707709976289488486564))) (node (node (lf 5435957261) (lf 106115557187741) (lf 128108608659657) (lf 1245263)) (node (lf 981871590655615122) (lf 99135754527527676485861384) (lf 16712130777) (lf 138553498501216)) (node (lf 99517413499043) (lf 118761551708356) (lf 3211543) (lf 99517413499043)) (node (lf 3288719401) (lf 6376054815) (lf 3342687) (lf 3288719401)))) (node (node (node (lf 2483134469) (lf 417811) (lf 1153045214162190496) (lf 3408241)) (node (lf 46731190509573) (lf 1441187618913386528) (lf 68726792429613) (lf 138549740404776)) (node (lf 2080595991) (lf 7315628109) (lf 1711436586065690684) (lf 2080595991)) (node (lf 26940786663433) (lf 123709622509781) (lf 3424567) (lf 26940786663433))) (node (node (lf 1630343) (lf 16711688373) (lf 13134568226422339960868) (lf 3506557)) (node (lf 7822230218758660702340) (lf 46734412128261) (lf 131407344681134) (lf 2031796)) (node (lf 53330676293661) (lf 6510223437) (lf 141304157438144) (lf 53330676293661)) (node (lf 1053937981860438178) (lf 136903761928345) (lf 3211591) (lf 1053937981860438178))) (node (node (lf 95118293049477) (lf 9224227824150619963546) (lf 9076870067985174806694) (lf 15033171975)) (node (lf 7969714099905612644488) (lf 98531217785703672605851654) (lf 2023635) (lf 15033172047)) (node (lf 11208532131) (lf 14295916691) (lf 3326217) (lf 11208532131)) (node (lf 7449468967) (lf 53332555767837) (lf 3391829) (lf 7449468967))) (node (node (lf 82209907429036952849055752) (lf 103916399599773) (lf 7315742763) (lf 15033630816)) (node (lf 15944730714125) (lf 7969930299079227113608) (lf 1153058410315186392) (lf 138553901154406)) (node (lf 125906229502117) (lf 118761551593620) (lf 3244315) (lf 125906229502117)) (node (lf 3288703017) (lf 1843297) (lf 3490145) (lf 3288703017))))) (node (node (node (node (lf 1335429) (lf 4362477585) (lf 53332689952801) (lf 3391845)) (node (lf 14027071633) (lf 139100905971869) (lf 1941613) (lf 94568469331996)) (node (lf 85837127663781805736280084) (lf 876621) (lf 1007723) (lf 85837127663781805736280084)) (node (lf 1368103) (lf 9076798002144061571270) (lf 3408169) (lf 1368103))) (node (node (lf 13221601413) (lf 12550824083) (lf 106993846205060452603936802) (lf 3359091)) (node (lf 99516339626131) (lf 680003) (lf 139104127590573) (lf 12886376512)) (node (lf 10671579287) (lf 15906480269) (lf 140754468946108) (lf 10671579287)) (node (lf 10920940892388331913224) (lf 136903762043081) (lf 3391803) (lf 10920940892388331913224))) (node (node (lf 9740205138888510980100) (lf 16711491737) (lf 1062975421309026468) (lf 3441023)) (node (lf 10256777031044682629126) (lf 125907571875973) (lf 1657385142991847472) (lf 125357211287616)) (node (lf 123705863954585) (lf 6510223377) (lf 3252619) (lf 123705863954585)) (node (lf 95119232770189) (lf 104576584825608357357961242) (lf 3457353) (lf 95119232770189))) (node (node (lf 253969) (lf 68723839311931) (lf 7047274537) (lf 11543969836)) (node (lf 10404368998033204142098) (lf 8486466157489704943750) (lf 1859795) (lf 126458065109076)) (node (lf 1351717) (lf 46734814781461) (lf 3293455) (lf 1351717)) (node (lf 16040452267) (lf 68725718556701) (lf 3408215) (lf 16040452267)))) (node (node (node (lf 1335443) (lf 106114751766673) (lf 12986944728738600452128) (lf 3359079)) (node (lf 1812127763) (lf 105565935583406) (lf 8389501029) (lf 16644276252)) (node (lf 6936696433977169445004) (lf 1794243) (lf 16980599019) (lf 6936696433977169445004)) (node (lf 127004935774371) (lf 9076798002144061472918) (lf 3195179) (lf 127004935774371))) (node (node (lf 73735) (lf 12685058197) (lf 15504007331) (lf 3449251)) (node (lf 117108525703317) (lf 1728707) (lf 1957999) (lf 1474639)) (node (lf 14966841503) (lf 909391) (lf 210014909087838) (lf 14966841503)) (node (lf 10994736874783114616866) (lf 123709622493337) (lf 3375425) (lf 10994736874783114616866))) (node (node (lf 15944059559941) (lf 1531963) (lf 131407277777095) (lf 1245191)) (node (lf 10268893321) (lf 7822338331541218279556) (lf 1007667) (lf 15033172035)) (node (lf 106113677893777) (lf 1008921229322190992) (lf 3350935) (lf 106113677893777)) (node (lf 130304007577765) (lf 53332555817045) (lf 3195211) (lf 130304007577765))) (node (node (lf 1433759) (lf 68723839311901) (lf 57731139051561) (lf 1245251)) (node (lf 120407060603027) (lf 99135754527527676485877828) (lf 16712130791) (lf 138552827412566)) (node (lf 55528357437477) (lf 12544200348022960848916) (lf 3424531) (lf 55528357437477)) (node (lf 8781505959783715651750) (lf 53332690001951) (lf 3359067) (lf 8781505959783715651750)))) (node (node (node (lf 1089541) (lf 1466419) (lf 1153045214564909264) (lf 3539303)) (node (lf 7748434236364146507923) (lf 35738221944865) (lf 8389500973) (lf 125355600674856)) (node (lf 846764701413179532) (lf 5436448837) (lf 16846119099) (lf 846764701413179532)) (node (lf 1384489) (lf 53332287348809) (lf 3391789) (lf 1384489))) (node (node (lf 1122439) (lf 20804157462) (lf 13134568226422340206660) (lf 3416479)) (node (lf 117108525670533) (lf 55531042054213) (lf 909359) (lf 15033860192)) (node (lf 53330676293663) (lf 1958095) (lf 141304224751841) (lf 53330676293663)) (node (lf 129205167038635) (lf 136904298930377) (lf 3506497) (lf 129205167038635))) (node (node (lf 42334217805837) (lf 7010609527555859234970) (lf 8781695141208057757862) (lf 12483354682)) (node (lf 14563877013) (lf 1630279) (lf 1666398938913718322) (lf 125357748158536)) (node (lf 8265006124671624773784) (lf 5704933395) (lf 3547567) (lf 8265006124671624773784)) (node (lf 8707709976289488486540) (lf 51133398294557) (lf 3178833) (lf 8707709976289488486540))) (node (node (lf 2214731785) (lf 103916399665325) (lf 136904835915977) (lf 1695896)) (node (lf 1286173) (lf 128107132035271) (lf 17249018089) (lf 126459138850916)) (node (lf 125905692565667) (lf 118761551708308) (lf 3277079) (lf 125905692565667)) (node (lf 4362477615) (lf 105784551419033653416149022) (lf 3375457) (lf 4362477615)))) (node (node (node (lf 4630683653) (lf 12550840499) (lf 1859683) (lf 3441009)) (node (lf 1243008891726479364) (lf 175926222913568) (lf 139104127639781) (lf 12081004588)) (node (lf 6375596059) (lf 14027432133) (lf 1711436586065559612) (lf 6375596059)) (node (lf 26940786647049) (lf 136903762043093) (lf 3473719) (lf 26940786647049))) (node (node (lf 1122313) (lf 12148088985) (lf 130307766132933) (lf 3539325)) (node (lf 1237015) (lf 55531042021381) (lf 7449976937) (lf 16912908412)) (node (lf 53330676293649) (lf 5436448785) (lf 141303889002688) (lf 53330676293649)) (node (lf 1417261) (lf 9150593986187843240136) (lf 3227975) (lf 1417261))) (node (node (lf 112710479093893) (lf 9224218816401005428890) (lf 1908841) (lf 2031623)) (node (lf 1269787) (lf 98531217821735768159698950) (lf 2023603) (lf 2031695)) (node (lf 11476967587) (lf 14698602707) (lf 3178765) (lf 11476967587)) (node (lf 11879702695) (lf 53332555702301) (lf 3424597) (lf 11879702695))) (node (node (lf 11879456909) (lf 139100906021037) (lf 7449960491) (lf 15302066276)) (node (lf 33537319477269) (lf 8560226109437932765320) (lf 2056315) (lf 16913465468)) (node (lf 125905692565637) (lf 1761367) (lf 3326235) (lf 125905692565637)) (node (lf 4362477613) (lf 53332690051153) (lf 3514795) (lf 4362477613))))) (node (node (node (node (lf 1597573) (lf 97318524526761) (lf 53332555735073) (lf 3424613)) (node (lf 14027202705) (lf 139100905906333) (lf 7315742821) (lf 12080873500)) (node (lf 85837127663780156267462668) (lf 876635) (lf 1007707) (lf 85837127663780156267462668)) (node (lf 2751782947) (lf 8191327264458147414166) (lf 3424553) (lf 2751782947))) (node (node (lf 13221666949) (lf 837768498751226002) (lf 15504023779) (lf 3391859)) (node (lf 117110136283283) (lf 811075) (lf 130307497500845) (lf 1474627)) (node (lf 12819095707) (lf 663631) (lf 139105000063164) (lf 12819095707)) (node (lf 11879653543) (lf 119311441666201) (lf 3522875) (lf 11879653543))) (node (node (lf 110511187370117) (lf 105565197238424) (lf 1892455) (lf 3473791)) (node (lf 118207768879251) (lf 125908377247941) (lf 1657384043480219696) (lf 126456722931776)) (node (lf 88521223381137) (lf 101553310987325458780586000) (lf 3260675) (lf 88521223381137)) (node (lf 130303739125925) (lf 14967070931) (lf 3490121) (lf 130303739125925))) (node (node (lf 9961593105864873607174) (lf 33539064438813) (lf 57731273269289) (lf 1474712)) (node (lf 87421711769747) (lf 1646665) (lf 1859763) (lf 16644735060)) (node (lf 24741763391523) (lf 12544200349672429731908) (lf 3326223) (lf 24741763391523)) (node (lf 12819226791) (lf 1826911) (lf 3424599) (lf 12819226791)))) (node (node (node (lf 1597587) (lf 864788446912544936) (lf 12986944728738332016672) (lf 3424615)) (node (lf 82814444134824463330082835) (lf 105565935583390) (lf 7315693645) (lf 12080971816)) (node (lf 846764701413228692) (lf 1925339) (lf 16980599003) (lf 846764701413228692)) (node (lf 127005338427555) (lf 9076798001593970114710) (lf 3244331) (lf 127005338427555))) (node (node (lf 188423) (lf 12148056213) (lf 15772442787) (lf 3219847)) (node (lf 99516071190661) (lf 1859779) (lf 909419) (lf 1695924)) (node (lf 8191210140627843104918) (lf 1712335) (lf 25636585582) (lf 8191210140627843104918)) (node (lf 10994736881380318601250) (lf 136903762026697) (lf 3408193) (lf 10994736881380318601250))) (node (node (lf 24740957921293) (lf 11585104750433446281258) (lf 127008828350631) (lf 1245319)) (node (lf 14563877015) (lf 8412634141899923931268) (lf 811091) (lf 2031683)) (node (lf 123705863938193) (lf 1728595) (lf 3391749) (lf 123705863938193)) (node (lf 130303739076749) (lf 68725987057755) (lf 3244363) (lf 130303739076749))) (node (node (lf 927837191354318982) (lf 11658900734477227884572) (lf 7047028777) (lf 1597592)) (node (lf 120409073885339) (lf 99135754527523827993837576) (lf 16712130775) (lf 126458870415456)) (node (lf 55528088969221) (lf 12544200349672429617172) (lf 3195157) (lf 55528088969221)) (node (lf 1450033) (lf 6510338079) (lf 3490139) (lf 1450033)))) (node (node (node (lf 2483101701) (lf 483379) (lf 1013431976446263456) (lf 3285391)) (node (lf 1220629) (lf 175926223011888) (lf 7315497005) (lf 126455112319016)) (node (lf 2214846487) (lf 5436448781) (lf 2072701) (lf 2214846487)) (node (lf 22542605918217) (lf 53332287332425) (lf 3359031) (lf 22542605918217))) (node (node (lf 1237127) (lf 20804059158) (lf 13134568226422340206628) (lf 3441021)) (node (lf 117110136348821) (lf 46734143692805) (lf 7449960551) (lf 15302295652)) (node (lf 35736342732817) (lf 1712209) (lf 141303956119745) (lf 35736342732817)) (node (lf 102816082649251) (lf 123709622395033) (lf 3522881) (lf 102816082649251))) (node (node (lf 9887797121270329483268) (lf 9224227824150620029098) (lf 9076843046387410583718) (lf 1597575)) (node (lf 10805780617) (lf 56630687899719) (lf 2056439) (lf 16644636744)) (node (lf 8265006124671624741008) (lf 14430150867) (lf 3211529) (lf 8265006124671624741008)) (node (lf 8707709974640019669132) (lf 53332555767885) (lf 3342673) (lf 8707709974640019669132))) (node (node (lf 5435957257) (lf 103916399665309) (lf 1049465172316979368) (lf 14228324436)) (node (lf 18143888236565) (lf 128107132035269) (lf 17249018073) (lf 16644866148)) (node (lf 125906229436579) (lf 972894631594852500) (lf 3326231) (lf 125906229436579)) (node (lf 35737416605737) (lf 1008928926708908190) (lf 3408225) (lf 35737416605737)))) (node (node (node (lf 78582687194285503361908741) (lf 12148170915) (lf 6913040483) (lf 3457393)) (node (lf 86321931657363) (lf 141300197744801) (lf 130307900350637) (lf 102266124582956)) (node (lf 6375596055) (lf 15906513101) (lf 141304224768237) (lf 6375596055)) (node (lf 10920940892388331929636) (lf 119311441764505) (lf 3506487) (lf 10920940892388331929636))) (node (node (lf 22541129293829) (lf 16711590057) (lf 1062977070778040516) (lf 3359103)) (node (lf 2080563219) (lf 117111747322053) (lf 7449976913) (lf 13087752250)) (node (lf 88521357631641) (lf 6510223433) (lf 3187075) (lf 88521357631641)) (node (lf 90673421238059478307651620) (lf 1794139) (lf 3342663) (lf 90673421238059478307651620))) (node (node (lf 112711552966797) (lf 1548349) (lf 7047274597) (lf 2031751)) (node (lf 32437673631771) (lf 127008023060679) (lf 2056419) (lf 2031823)) (node (lf 15235063971) (lf 14430134419) (lf 3211535) (lf 15235063971)) (node (lf 12819243183) (lf 68725987057693) (lf 3473749) (lf 12819243183))) (node (node (lf 11879456905) (lf 139100906021021) (lf 16040960235) (lf 15436284006)) (node (lf 51131384602653) (lf 8560262138234951729288) (lf 1024123) (lf 51131384602653)) (node (lf 125906229436549) (lf 52232775720983) (lf 3391773) (lf 125906229436549)) (node (lf 35737416572945) (lf 53332690051105) (lf 3539297) (lf 35737416572945))))))
set_option maxRecDepth 524288 in
private def p2215457 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x2261a48088841b0894111830c80c314540308258841309c4104820d09b30a2c03780e904a91166111825c88ab115426c845880c303c41864025804a0182009c64f0025173632f85cc8b57194c2d543f7804e0fda188c65906210aae01d82aa866307ac3b642e586620b92170c33105c10b8e19882e285bb0ca416e42db86520b6a16cc32905b10b7615182dc85b70a8c16d42d985460b62188c657062100460088310800f001c188400f801e0c42009c66f0025173636880128b571aa4009430d861a004a155c2ab00250ab6156801285530aa400942af855e004a2a5c5ab0a9515f62d5857c8aef16ac2bb455b8b56156a184c5f10611019e2f88066800317c400045478c2e151a153c62b054d171e31585ea8b7b18ac2de45b98c5e17322a0c62f0a8116a631785a88adf18bc2b7458b8b72162a26ac62d09a9023e316808e8b8718b42e145658c6a159200fc635003d169631a85a48ac317f42b045c58bfa17a22c0c5fd0b8d01ee310807a8adb188430f456b8c4218422b4c6210b890f1632083c48243190409044d58c5213522b2c62709a90a9e30082a6878b17b41e245618bde0f12184c5d1061104862c08120811f15b4047407b8ad601ea2a7c56900f5019e2b280668a931584033401f8a9e007a000c5490001151e2a380008a97152c000476d88fe12ea212c3950fa50cd619a8794863b1db418e43f785521e7a1fac3a50f250d3610f87748697085c11a42a7854e10921a3c32b07e90116016804485bb00cc16e42db80660b6a16cc03305b10b361938346818b00bc062404985520b3201ac03500910cbe197834a81970cbc1a64037806e032a064c0370191064e01c8192832300e40c8433386660fda1b0c2ad06c10b3e15482ce85a30aa416844bb866a12ea1fcc33307f10b9615582e485c30aac17042e385560b8a094c33302511cee01b873a84b7096c0334797818a00043cb85728a831504000476b831606822d3c5b90b4d168e32085a28c4b020c3b545938c8218922bdc1b304ad150e2898256851f039400085430af50a36147806d051915360d683090a9a164a3ebc3f307e21d323eac36506cd1f4e20482e907010e3621384f108b50e1e1c384db07191f4627f851c8ac713c416f838c84b7185c2b1425584b6138c12a42d385520b4a1b2c4cf06ca10e23e7c0c707111f3626583668f9702f41c447c9817a0f9c1c447c782e206cc0e847c58366058a3e1c0eb021d1f0627f8530828f01640a381148ab318ac2ac47bf87160e341ae83f68ba7174c1844275843a09d411847bd883e118c3ce87b1086d1eee24285268f730f641b447af856a1eba2afc55f00cd0de6270837301aa0de23dbc5b10b361e822c4c47509f5154e2a985888b0f18b42c347b582f608c23d9c33f0821173e2e783088f6318142c247af883e10d23d6c2b508d210ea3d5c439099e0daa3d4c397056a0dba3d3c05f02291e9613082968e53131417684ad05aa116a0a2c1450e511e8e21384f105be11cc22b479389da11d43c947a1831608ca3cfc37105991e76231818b033d1d5626687548f3711c422947998316119c0d045e38c82178a2e5c427058611cc221453f8a7e172c18447978c5e150228dc4ff0a351e5623f84bb03d6079412b479385be1dcc272845682b312cc232870882ab05540348158825304a41e483f687070d441c1479185de01dc176478f8a12093a3c6c4cd0a61177631685dc8f1712cc2604789885211022e6c5cd06111e1e0d9825c8f0b02b41ab83748f0715dc184854d8a9a174a145c28905151e061f585308ef7096412e81230ef5081e103806e8eff0ec405680da8efb13941ba477b83c601ba3bcc4b308911dde213843e8eeb0a0c0b982308aff18d42bf477385be13c41c5449b89fe126c28d47718586110a3b7c0130edb0aa415582fe85170a2c03746098c1218842ef476b83be048c0374769898e10ec30d86058c6a18123b3c35906e90c7618082ff063a0b4a39ac5730af318bc2bc45958c6a16522edc7350bb51c7e38f86048ecb129429147638ae61636317858c8ec3138c29345518c0a15443afc61b098d1d7611f86668eb708f435d46bf87760ec437346078c5a181a32ac6bf0caa004a3acc241047a1a623abc3bb074e1baa3aac63f052d1d4e276847109f51d46307829a8e9f1d042fa474d80ce0c242af862f0b991d2e1d583748e93144429247478b6a17ee2fe85fa8e6b18d42fb472f8c66186a30cc7410c3118fe297860f8e5e18fa2dbc5b70e6a14c22d0c62d0c1d15562aa85a08e8b0f6c09d840a8e87180c3a0c6410c7d1cfe307862d0c891cf628884ea8e77049404980c88e7312cc261473787d6102a39ac5550c951cce322859b8c5a166a398c6450bcf18b42f3472f8c8216b2396c0a30e570d6c1ba43e587ca1472394c15300dd189631284d48e4f02dc11847258b7e159e033854d0acd1c8e02c806e8e431c6c14c471f8c6a16ba38ec51d0e3716bc319c6350c651c66301860d8c82183238bc5ad0b2f19042cb47158002019c2a0862f0abd151600085438a8a150a389c6210c111c462aa85b68e1f18d42ed470d812e08c2385c0010612150c31585ce829f03bc12e4143829e050c037470983161124383c4d104650fb606183ed0e0b0e0c26982348e070cec1ee84108e030b0c1b946ff8d861a8413081fd052d) (q (ReplayFast.packedGroup 6 0x1e843998738878b038c1e246db8c6e17741b3465b8db6196a3b4c4210ed120161f387c09007076c0ec819e8847173c21185449003173c2de874d07e60b62366c6050e1e0af40b787aa8cb7196c366874c87c3046c12842a587c2124c28c42a1854a0a841b3416782ce061c0cf47ff88521112015c05b00551fde3fb84528ffb085c12847df890e1f7c24785b88ff70f9c29845d18a1e143433a80070ba118b6286850f0c591fe625484a10c59174633a850d0a1e17423fbc1850feb05940cf4685898e1a141a2855e8fe7098c09d8298802f067c00b81a28fe302940598012896315042a2855f0962173a157c2ad055e13aa3f7c19f0866130a19dc33b07ae10223f6c2a505420daa39ac4f108e61cd20f8c1f1052d1fae25285268fd30d4c1e08368878b0d4c1e683e907891f9e284811f0a611f9608c85308fc714241f785308b2705a421183650b251a1626384c306761a123f0c2bd0a811f7e243843b057216e2025c04b0cc51f7628685268fb712b422944d589aa1912243c487084210da3ecc4af090e130a036c06d00d208423e9c61909851e96286849d0a4d1e7e0d481c08f2f0a1429247958b5a1d043b14793894612743164775891e131a3b6c7630d6518b6357862c8ed305b421b41ab89de06aa311c5fb0c451d8e28487808e77109c23884408e73142432c473788a2115c0f484ba8e6b0b7c21387a308a207a425d819108fe056c22047258e620e02386c1fb09220cfc3b446d18a961b061e683d70ba51aa628482970c1e1962344c6050c361ce2342c4af0b7119be21385690ada131c2628485095a10fc22882b105aa0bb232cc4b30a5d195e2a485bd05b5195623682b50f55193e01181148c830cdc26345f188ea114a025c04b0d0117a637b84270bd117be00385ee82d71b7c0b585f08c6b0fa41f7874c8bd313c422e846f08a20b7c36b404b809617a20fcc1f9009e070a316c011001e001c2d54629895e1c2a308c189096a08cc399852e8bd319ac11d86668097012c149824a8b4b02cc05285cc87430e8427d428f8d820a3a025c04b0d05113e24887ac835711d406fc3a509f5012e02580df035619a2147c16b051d06ae14386670cee06ac02d80b3022906ae14386750bd213dc10085090a6a19ec33a86730c9a19b410b82870c5a16642cb859b0b4a1c3c2d68645053a14bc298813d026a12b425a84b3095e0f9c1f583e908060ffc2b3867f0ba619e42f683130356113c27a8610889f037439d8253070e0e2431481a9089e138425084828c230c4c0878111012e01641b7803501960ac415983030ce106ae29784b30a6a19ec29883eb0bda19fc25682870c221cec08780a5002610b40d5462d8402142429a867b0ce619343368217037a1e841a582330cfe02f40c28189030e184432586490c8e1c442d385810b8a15b414e813d026a019c12d85670a9216442ba85bf0c5a0d44060839307d615141c082db0c5f11bc19f8041056e0bca316c0bd0cf203141fa808d0ce2094c237833f035a11ec263461189da14d433d852f0a6212b41f383eb0c2219e22f4c16b0bd118ae19d874c8c530e1c1c4803b06ba0d7c00882ac8c230e2427281ab89ea114a06fc6690096085c333866d0c9a19d4330828301be098c00a816b0a6a19ec2848201052e16b42cb85a30e820d2c11982510a62047c046818707d61e5a0b5c5250a52143428784a9000d049627685888097049433480f5042e1994333866d0c9a17f414285ad0b2e1d0402585350c51012e2fe85ad0e82168c2cb8261042e03d4292852909fa1214308834b0096023408d816b035518a633d8509069614c4308811f07d60fa404680e50e6a0312313c3f50d55188627283848c3f080414e46178f620692025c1f704c2184414b80dd0b5e04442ca804b038518460fb8261052e09442d285ae8c03059438645fd83ee1e92092c64f024917c629285290a1a143c25485ee81c3061c071854c81bf0a4c12581bd0d0619a43338661042e0a0c13185e90a6a19ec2848201052e16b42cb85a30e820d2c1198251049e14bc2988189030e038406f847d035a0fac3b180c48bd31494294850d0a1e12a42e8c011001e004a147c5250a52143428784a90022003c32a41258cc6199409286770cd2199c3308681051e08ec335428f84ce07dc14b85b50bf60e4414783b5074a19ec33c83db02761cda147c21704ce07dc14b85ad0b2e1e8433f84ed0b6a17ec1c886710ba219ec1d0867905c20d441198185051d007e04d8053056e01040b5801e851f1d04284852f095a116c20e85928357085c284878f04a214c40d583c3051d049609285e88bdf004400785cc8bd3199c335823b0d01106e194872505b9049633b85e90bde198c33281f70d0619a43408217052e16b42d985970ada1e8433f841b0cf60e5c1c98671024a19e22f4c5e90d0a098434445ef8cc2198c33286830cd219b432686730d0207dc10b82970b5a16cc2da85970b461d042b685fb0f42024c33f841b0cf60f6c09d87030822102c284878f07de0fa4297834508fa1d322f6c4ed09de1ba22f5c471084e110c2208321009117a613182690d3d17461ed813b0f65106e2768535083613ec3a9833708ba19f424884c6824b0d2c11980bd030a0fd2049c217031208ca01bc125012600da1a4c27b00b20742186c4e106e909c60d985430021) (ReplayFast.packedGroup 6 0x2c00282030366088c24183ab0692138412b81eb02ea129c27284590fae1c0429b847682eb05d413981d68a6f088c0d9825704ba049c00583f90a6e18940ef8417010e01ba29bc1b3044607540e8815b085d11de23b85370d4a1a3c35c82010d6e20e435e47db8e8213fc32c448388b21f5c38082230366002c002820304f6120c05683b306921394270825704ba07ac09387db0fe207540e8827302b62002418c8311067080434748318d6e1a3c3de86b890030ecc217847709f6090c29d47f1824e18940ef806f00fe00dc06d47db83d606cc13d800b0dea1f1a24fc4ff0f01120e11184a70ccd11661ab839d021509ce24f8272885f13ac19a845b06ae0b820f5c1b300160014101827b0446017c02c8011051610bc22c8513024e0a4415781eb039e120a3ebc00b000a080c13d85110a4e1e1e25484a100211c0626d84f30215129e0b9884084e7129c008410b8366002c002820304f6088c1a48273002209c421784590a26049c27587010dea042c3c381d502ca05cc25087c7021607542428373056213b422f86bd09fe1adc21d86030e821f3e32c86b88e47117c35a86bd09fe1adc21d86030e82217a085c10b06e91bd60ef872288bf117c23584650de9117e34a845f0d2d1e1e0d9827b0446002c15781d10e47082414843498366002c002820304f6088c1a4878702ea10a41578373058e004424f845903ae049c391478786920dcc0d9827b0016001416783210646075431281df0412044436ac12705210d2613d857b061a02b405b8666857f11ac23786d484e70afc1b9418f82b605840c7834904e51d861d483bb05c108363b08230840709ec0778515041a1e1a0f9c20303e61182168c2b505a1116628984588a8712042a147c586be1f3a3d7c0a104ee052c3e14715906616b21e7c4ff1062146c28e8499079e1d3230ac41f0316118c22586150b421554322870d8f1a1e8231ac223085a05c43e2436b8bc2182c1b58601087117be0c287da85470a8c2f742d182da0b42001c00900050e6e1ab839a84270f6427f851d0c621d043c0420f841e01ac109431b87d60c6a2f7c32b100112c619684b085a311bc386404980920b421a2c32d10690c9e19383448a1700c438a433b872e0cea26cc32b0fad1186195863488370654025427384e61362138c22304e10f1628583c48007145400143c788c21eba052c221014900ce019841a866702ac3f8430f8dbe17ba012c32300490b9601d82e485c700ec171408980b202220ddc58b033d04b60da825c80c304b41e38332800703c4112800d00060c3c03081bb04b91306260853285c300ec170485f8f021aca2c9c4850b252176274838490b70d0409e841090b30d04207485784f603ac089438187d61e04265838090ab04a41c74853892a146a397c48d07b2130c397851890a312e4297484f863e032a40fc13b07b6207a41cc4ff091a20e226ac5090ec6085c26a484d86420b4a0ddc1e30375212e24081ba90931234423c41f08be10da40fc81f0815211633b867b072619e2417c1fd0cc90e6e1cd83748f570ad423484c50c361c3c30287aa881320bc20448438dbe127425185ee855f078c0f3816284cf099c12842278022003c0038311044e0aba420c2810e4d133e267843487a30f441f4840a88470cfc204414d8842108a0a0c14d02811b0e40d86c282830504037483f86ae0e741ba483988be20e2402c74110091c560c481870e2914de29b83ab09f520f632586470aaa15ac0ac483b8c26157a3a7c5310e9e102a281c2b10a051f4e3e9852e9073196425987d2906f02b41bd45858c661612311c623096608043aa4835896a12bc3a648338e821f02418c4890a35207e40f85f6884b17ec2128366904f09ac14b444182ca08c2095c4ed09f5012602484a30a4e137c22040c9867e103a048c38b070a04ac04880c88c3314cc30c882490171eec263431b8b6217e430e8645053a14cc3c08135027a12d425785070e9a1a141a2831b081110fe213830b093a1cec413843e83eb12d40fa880b0a650cee1eb82b3067620be2ed836690571414415482d86a20e02415c5070e9920a609e829c8c5710ac2754345868a18aa30bc617086d209e01480488e8f1d1c14e4825867e11bc2624823867e208234fc4910985162627683af0b110a3e147869e90430e5c208481f8e1e0da206fc4ef01bd17961a8836907021c3c2f243a188e20e8240dc81b0d451ede10082968c4708043db82968b3f0f6c19f83970276188a16bc2d70b3d1c5e3d087170539207629a85248c47104431184c6903709043344819826a0a6240bc2650d4520562b685b290270ad423687a90c1210ea2bdc2230af5204611280eb04b11de63068778901f02b41ba4769899a14ba245c48b0ed1184e10c821b0a81167e233861309a2133c3d0859f0701184e0c5844b0c2a184c2aa85c50f42134c1c046db816209d2281c4e506ed140628c85010a06174a260c6190981164e2b684c686cb0e5c1ec851d0c6e181c2ee8631056a11b43d4857d0db60d9c24c848909a60d541b285d30b2605bc2a5480d89da115c22881e983d206421d0c4ef074115f615a846d086a133c1b3447b84a20234127825108f603942be85d28db70d4c1e986db0a39167e2e2859e9017186426240a58502029411848098442087c2e648078d5611d435c4739842e))) (q (ReplayFast.packedGroup 6 0x1faa0c7c6f90dd61b5c3d186f682eb1444293411f823e0a72043c0870dbd05c602d811282c70ae421a4101820203f4205415f82ee05fc1ad82ac82a30804354414986a20fac40f4141891a0222043c0870d5d047e40a84c4823305ec13a41178c42116a088c13d0acd04260e2825c81a7062c11b40bb842e08ca044c2970e36146a043c2410ce9020e2ed87a880eb11a419f855080d313b421682230a2213ac13f851104460cd42708526805b09ac413871b0935002e0058089005a1a3c3ac8662805b01a400580bb0232034c03a802d0d4901d6005806901760904335800b00d2046401680d280d3002c05d8089085a04240d9827b04461aec0b981d100d2020c08a80ab049501b634488468017042c13d800b000a080c0d9810902ea01b410481d503a212140b28173028101b6085827b0016001410181b3021205d40368075023e189408b808701d2044208bc00b04f604240028203036605d4085806d04f6045a08fc7c7022d01d6036810b04f6002c0028203036604240ba825501d2021c03a811f03a101b60ca827b001606cc0848223029205cc0e8806d02a2058c26f81e082a307740c94149821609ec0058005040606cc084817502a2052435c820110721ada0a8c27b0016001410181b3021205d4085815f03aa12140b8820102a105c60ca845f0d8a1b1c423841f03161de4301415f84f6002c0028203036604240ba810b03de054635b86b9091a1ef20a4c27b02ca074410486a482831adc0a088470d71050630187db0d71045e08b811f82e61a3a08bc1b303a201d60f782e4805b046405d8089085a04240d9827b044600b403a806983a2058c0ee8210805b001413d800b040606cc08480370216046405d822300d601a4148857b04e213f4189831f005a074403ac17300ea1aea016c071085a07340418163022a061404b848d040211ac08b85990b3a165c2cd870f0c66154c2b685ad0c8a14640d184c709860a74203802d0fb212d429887e507ce0f0432d8417068a0e443f686ca822f045c35880ab0ced045e246846b046608dc08b86a7015619b208bc02f04021f4c19684b5022e0d142af856707a6184c2808585002d045e08b811f0e2a0a7208cc27b0016001410181b3021205d435b817304ea02ac33e40d389da04240d9827b03ae056c0ef407582b602ec2768074817706cc084827b001608240e881730d7606cc084827b0016001401b820903a205cc06980ba81af13b42f840d384f6002c002820303660824044810902ea00dc0c7810b02a205240a0828903da15ec13884ad09fa0c4c33d866303a205940ea84850c9a19f433b866d08d60f6439785190c6218dc3a08607090e07cc29640bb801a045412180ba80eb042401b815f02e605c413d800b000a080c0d9817503be213403a847508a6115c23f82df00220c7c12383bb05f6035c069811480eb00dc085816502e605c40ef848508d6194435386ad0d4a1ac441986ab09fe1eb43e986030c16181c25a84af0e821c442c586370f820a740d28519054a04641e080750e99078637a825683bf05cc0d9800b021209ec0ea820902e201b40f78447006e0014101815f02ca042c37a857b04e213fc289818d08a61234189845d0ca21a9c35286b1100e1eb43e986030c16181c3a087110b1618dc3e0829d034a146408c83c100ea0d12085c00b000a080c0858787036609ec08481df03a205cc35e41df800a002c101810b0f0e073435e827501561a0a085c27b036604240eb817302161af20d3c7c90a6106360f084ba821709ec0d9800b0212075410485110446095c0ef86d504b904260058005040609ec02f81eb04e102260c68634810f002c3e3820b040d00de11184a7006e1aea03fc6f7091a1bf201bc223094e06cc0058005040609ec38087d708b209cc1d7810b09ca138412b825d03d6049c0ba81a7055e05940ad807f03aa1214043803702120dec158808909f60bdc1fc84150e45022638082730016088c25387d7036609ec1d7810b09c2095c27281eb034e0abc0ad845904ba049c03f81d5010e00dc14f853b0296091a043c4750662114a01bc00b000a080c11184a70fae116413983af021613840d9827b04ae097409381eb02ea13940d382af02ca01fc0ea8037010e0fe420b80890d261a4434a869b0d2e127c3a18848811309cc1d7800b000a080c11184a70fae116408584e1036609ec12b825d024e07ac0ba84e5034e0abc0b2807f03aa00dc04383f9082e00f422f816505161bb437484ff01121962145c6bd09fe022424f86590ddd0226325858b0ed61ae2043c081051500de13d8273075e042c11181b309c2095c0f583710016116412e812700fe075424282af02b6059438084e5034e00141018175094e1f5c17d8337063e004423f808705fe116c22e828b011200dc3bf82f50de61bb437d83eb0966130217ac6b30cf613fc3c086470ada1e2c35c428b890a0a2c41886a485cb1a5441c8696810f0bd422982e480ff0ebc31281df00de01fc043837105f70c0c17d847505c90abe13d8273075e042c27282230366138412b81eb034e09740938459094e002c0e882af0c4a0824037807f06910dc61b88114869300dc3bf8246834f06cc11181710f8e069c0b14273836609ec111800b09060eac1a484e509c2095c12e81eb024e09cc0b887c704160abc037427384f6) (q (ReplayFast.packedGroup 6 0x36404a443d82321b0c13287b688430ecc35d41f383e6005a124c39f07661baa0f9c3b107660364124828503e60c0a203c1f700590ef621086d0819f13b423880ce85df0894063828883370bbc176819b080e0a721a4c6c3064b144418142e582460a420b4c2b50e1e0bf43d4836702d205bc1aa82878a8e15c404e4017802e0a1c157c2410d690a1e00b86f0845307dc41341e981de043a074c45708a2056c0f440d58f6a138c21e406b843a1cf200bc391002e0ea41dd8761048213cc27b84f90d1e1ac403580cf0d661aac06a80e90d6e0b4435e810d850e1a7206ac0e901aa1af2074c3eb07b20b2c24f40d58a4a137c2868736819f109c4068457000a056c2f5406b8d660fac35c82d70d55005e364869904520df41de80170492033c06c80d507221b7436786bf00d6085410e88090d86005417287630186192c388855508aa07fc414406b84ee197436786dd05ce111c07a82af0dee01ac074809502131b0c10b8108812b002c2e68095046104261a883eb0ec6135432586430c92108438785c506520b6c2aa84730b760f5c1a4409581d6025408684e1021103a60bc823080d71bdc13b86a10462193c0c1815d00d61b0c3b1860f0bf901ae35081f7005a1bf4288825d04ae018e074829100d60454293832500c511ce1a88469057a0d9a234c233046a061c06085410a8e16ec2b882db013a179222ac233046a030428542af84ee0fac23987b504621a840bf817703ee0e3c14b85ad0b2e178c3a083290f1a14cc16a8233095a061422a42298492036406a82af042a08a410e88090d8611a41e086a088d314242fe82610b5a168c12880dd021d0abe00b8249019e036406a87570dce1bac36b827708d21bdc23b82d10d4213c432e86cf0dba08c40bc81730b9a0d7c144809501da1b0c28483650dfa0abc3d3800e88ef1b9c13b82d10d420826278823102f205cc2e6835f0512025436180ed04ca1bf4157820888d313c4213846884ef097c13b828505021b0c37e86a10a1217f41ec871c88d31ed411886a102fe05dc0fb85cd071e0a5c1af82890b5a025427586c30b46037427e87fc88cf184c1194441857a10e21e0c05b022906861f783e9056a181421c82fd099210841eb83ff0a5e16e414e880303fe157a00bc6f90d92005c12486990342085410e86c30f421ccc3b141a1802e1a641be83bd04920f0422082e707d6035436e865d0d7e1bdc1098463083e062c21286fd0b0616b43018285103207c414c8231027a05942a481a10872156415e804488830df41de83eb01aa0e4435f86f706a2107c26a86c3084a160c2ec85f50c0618c422086fd09fe0f6428c840b06ce0a54219879c8883107c231825f0a2208c40b287bb086d0f0634c824901b203541e08622884b165c3a0870c8783097c3da823102fe05dc1c7c25f0b9a1a8413087c30d85005e37c80170eae1b5a00bc249019e036406a839105ce0ef400b86c90c461a6200bc6c904be005c26e823102ca11a434c836b88ce1b74367865d0dce1bdc15a841f0872180c30585970c1a1d042c587a10e121e6410c821b0f1a12e402080430781005e17382e308ee1a6417382e304be0e3c233825f0dba1b3c32e86e70dee0ad420f80170c06110421c40178316107c2cb860d0e821e840698709084a086c3c684b907de03142b9857506d6184c12d858b03fe005a23dc17f02ee173223bc25f08ee0e3e274821d0442087c1c781290d8604342e6826100b61a8223bc23102fe05dc2e6835f10aa0252234c25f0f6a08c4350817f02ee09842e686c305130d7c144445f83160a7438b85b1042a161c3fa823082fb155c022402b858a05f40154087861a021a22cc3930e89114e13e869c885702b421542598eda1a8a030c06104b110f629e876488570a1c1868526884b0d3c26587fb071d0fe6264852b089109c6288827087c31a341d9868a878315041f7855e871b12943ff438384d21a1a1bcc0a90b5504e609c8858853f0a7c1c64371826604dc2a44349879a16e2194c3eb10590c8e1948656860714f429241f3815a0454286850f06060de40f98323059d0cc635e826b0d390c7e35182610d390c0e287850d000e017602e8114853f14f414f42fd856a181438787d50f510bde09a840a85eb097c14182790d421b0c0fb87510ec502be05080af0b990a6e37883db0d9204ec29e820108de1ecc2cf85ff090a1c4414d825f04da098c37e86c30a22148a172c3eb0ec61cc41c142cb86a2190c324870f0b8a1092164c7950fe506ee0c281bb0bc10b1e1f0847a855f143431542a9804200a417e429f8a220cd4291428981d60252008c00700220a22145c52909521742015c0a900550a26007801284e70d7c156427184fa148a125c20108de154c2b6819f0bde0842123c0a9013e1732113c4350c120db2108c2011049082e1d482df07ea115422b80c7019a10ac216876f06020bfc25d82c1019701ac0654209822a017c187420784fe0a1c36185fd0d41080e1af84ea83e70b2c1638311001e0044154408786f610f4290400b810e002a0f7c0870f0d07ae04387f08217021c0854037810e00da0f0c087044d001e0438006801f021c0074011810e00420efc0870f7d0516043814483bb021c3bd406f810e01ba0a1c087028502d605a82c906f5073613f8748838b0dcc013837483471ec421c41938a22) (ReplayFast.packedGroup 6 0x8d436180bd04f20182015c6eb0dce0f6c09d82810dfa1aec32e86cf084216b42d785b50056165c38785fb0d421d1414183e707de00e410486f9022e1b5c23682fd0c021ea200cc0150dce10842da85fb003201061f5845880330054373813b084216b43a085970b66197436786dd0dd600641cb86d70e6a1be421287a101a60fa41f78401099a086c2978851018a12dc2b985750aee174c309825b00a207fc01fc03f00f500663758015002e1b9c1ed813b05021bf435d84210b6a17ec2d7870f0b5a165c3a283e7007200ac350828302f61ed404b80af00320dba015c5b50bf61b9c3a283ef07ce04ec1ed841107a21bac2d686cf0dba07dc134802b0df2045c0f9402b8b5e1c3c2d685970f42034c269821b0eaa0d9c06284b7062a1e0a00cc2b107190056346869900561aec05580150dce006436e86cf0dd61bf437b83eb07260d4427f83d90426127c3a7864b0c86192409a813d052a15542c5870f0c6617143dc83670a321c14045801d086610c4285819e80331bac37e821304ca09ac36181190d410056373802b0d7602ac36e86cf0cba1bac1f5839306a204fc37b807f0c9619242aa85c50e0a030400c8215043a202411986c3002a061c26a83bd033500661c983eb00fe192c2aa86490b8a1c1406083ed0c8e15ac32186050b161d04055813f0dee197436786dd050a08c40b280d500320c9408440198c0a1c3c23682b502d2195421c843b07ae0f3423c87070b72174c0a681890abe0444020801903fe0d042a740d588c6107c3d0870909721e7406a81ff107504fe142807f0c961c4409f823109c60c0a0cdc64b0aaa1e841c982cb08d104fe0bb817b02fe1a840fb8297053a04c41c7407f850a09cc3c0402b80561a6201cc4dd025100ae35d80ab002e1b9c13b802b0dfa13fc1ec80390dee01fc3e083e7027e13c43e2819b07b213fc32e86cf0dba1f441b28631022e1b5a0cdc26504d61b0c35082750016066a03fc6fd0c8618cc03f8518807302ac12486c304ca1f4431e8711045210f4350402b8dce1aec13b80ab002e00ac37b803907ce04fc27887c5033a1b5c16f838509c20c0a0cec65d0d9e1b741cb846d056a09bc2cc859d0b2e166c0b485530ad216b432283ff07fa068414e819d05e509be1f38129046209bc1a6819b82f2173209fc3ef07d20f9c37b86e70cba1b3c37c818b08c6107c0cd82090b3216742cd86050aa615ac32283f90892112c42884b705aa04fc21b8439033e0c640ff82a28413107c231818b06fa1e84069821b017a03141c3857305aa184c225871901a9066e173836b05c604fe0b2839e80731bdc37382770cba1b3c36e837d015600e437c819b0dae0a2409f41df863a00a417f413f85be13c4373827701560a7c3618509069614c405e864b0ee6077c38884e9027e1bfc10487b6853f1b9c13b8324833709dc0cd82898b361914144419b856a11b41cb86f909e209dc32e86cf053e192c32186490e2205a42c083250d8602ec1a5819b017a0b5418184e107150a7e13b82898a6209ce284834884df0b4435040398a2e062c231841f084a18542d6860300720b642dd85bf0b52035430987a10b3a166c2b58645089214c425c85090222117c14c81f704dd03560b7844080730dac1e38165090a0832015c6e704ee197c055801700720f9c12486c3005613c406a86a10bfa16b42cb834b025202f4118838902ee05fc139402b84921b0c05586f90512165c2d685fd0d420d343da817b014a1734177802b05c5092605582af043a11ec11840398dce09dc05580390df20a242cd864504910a260c587a101a602ec10a80bd0d8608c4144847a807302ac01c80d50d861a8428485b70bf9045e3a08597022d04a610a84e90f9608d208bc2df0ac602f408b4039884e13c414280ab055e0874035823102ee05fc15582ad00720a7a08bc4f1046e08d40c284cd0f1a14bc1f384ad022d01862b18773025213a40304171815205c2015c04700550e7e11882ef89ba2172157c09f05dd09262598532802f09241d986f104920ecc00b86c882730fac09c87410bc6165c38287810f1a14cc21180c30466076c1ee882a802f09241d9869904920ecc1cf83b1002e0d8c1f086d70dd60e4409d83eb019308043a380c88493092415783ba881f05b4227871f074d0eee12486f0875307fc09b829c874f07dc134829684930924364838184821a92124c2490d320b5e120868e8493005c16b824885d30fac22c85ff0e22187a140c26d05010b5e3b083bb07520e4414d813b074e1b2c36c86e10da60fac16b86e5019e1b8c23684210b5a16bc2da85970bc61d0430285fb07da1e041c0878d0272103c22a84c905d205bc21c44218276187a1d3c3a70b6a17ec3a283eb079f090435943a782760a741208832853709043434111826a0442140c7210fa1092600b83910dba1b3c373868d07b604ec12486eb07d60d4422c874f0bea17fc26685970bc61c4440f83ed053a026c0ff84548493005c34686e707220e9c0f9c29b0dad02563e6852e8063026c04c850b08cd00be0178031046d005e00b83b30de2005c1d986c9002e0ecc0f98699076602b41c8842104920fac36e86cf0cba1bf424f864b0c86192438885550c66171411483ed0e0a1a8405e843d0dee036414080950d8503661328093052e07fc1e74095815a0ecc10e827502f2)))) (q (q (ReplayFast.packedGroup 6 0x16342aa85a7030e0d2c12782510182028a003c2410d3a194c0568375006e09ec05684e909c20d641ad80d3055a02d402d8007036a09740f581d100520dea072c0851035034e01b827b09d213841ac835b055a095c05a81b5000d028e0728307035901fe00680ad107e036201fc03f009b0b5c06c403f814603640068017007e206c02683cf05920a6a026c81b101e0d6412082590c961c442fe869d0ff210aa01fc2410d66194435386ad07d601fc09686870b5a16cc2da813b0b2e1d042fd878d0f0214cc11982350a0a141c25a8201030e03040618327081a0f741a285cf0a8a013401f407f84821444407883704fe01fc27284e909b60d642938793066a0c8406a84ab0d72150c240825d024e0a440f380d7085d033e12b80cf04b901fe41b851104fe149c190880f06b201fc250831080ff203c215803700fe0d6415684a90942001a051c0d90482003400b878501b213bc1ab812d0b5a165c3a080d30d7220fc0e280a30b56043440d8509034e0d2a069c597084a1f24069412d8d0e04ec419829c821b10b4111873c81b3003400b810d025a1a6437e86eb0d76127c32586430e22155431980d90d1a04ec136829881b308a435080b10cba1b3c36e843d0dee04d436182651032036209ac0b10db600dc0bc872b0b9904b634c810d001a005c37586bb025a1a3416486c3025a1a3409d82f5064904b640784e10a7a1e5a094c13b07be0a02086c00d002e0d5c35d80b106e90406238842709da03a439b849d0e7500561cb83d90f82190c324870f02d217ec08087a8801b00540068380821311d427680d708ae12b416a87250a6503ce1a2882b0a5d0106102829d0b62170c3c8400d802a003416b40338a6614c4283834480570d441aa80c4801b005400b800d005600cc1f583e702760f6c02382410d721acc419829d0b5a16d408b85fb10461aaa019c02b01aa04ec100829d0b5a16d42cb87410bf600bc3c68041046a08cc05e8185048200cc35940cf824e03ca023c10d019e13343d0400d801a0a6c00a400d802a00ac0068015008e005c08440a987b213fc1cb80a90b3217dc42d81290a3218dc2ee86070af904a61f583ef07d20cac244849908c2174c0c48577046608dc10d80c482130fbc1f4832b040214ec03084ff07b2033c01c82410ca21a9c35b846b091a1cbc28c84b50c7215b434240cf8966119432c810d0e7e1c22023c00d008e0052054c39708da05a2042c50901761ccc298406184821af2023c01701aa14ec12086bd0d7213fc1ec87c10c8618cc3a98519091a1ada01cc75300c10036006801500570904358400d802a005c006802b07d60f3c40d82170a12184410083ef07d20cac01c80470b3a165c2cd856d0b5a191414e852f027a101425782410ca21a9c35b874d08d61dd2023c739005e0d2c05e824107ce0e1c16a86b90ac60afc10086a70d561adc1cb833f056a0bb42e485c10e2205a41ff829c80730fac40d87390bda08041f380a9008e16742cb85ad053a100c20282410d721aac2388038808f206c2848085008e12b431f85fc81531cd4030c2410d71011e023881b069602f41c4835d09c20e1c04282e3089a10fc12081e1031a12ec3c9869d00be07940ea402b801a0fac00a801704fe144412086510d4e1acc41981090d6e11ac03085990b2e04342d6802b053a0e5c1ff816880c3090413f85110d6e1acc1578833019e00ac168869d001616ac02d80a9067e11ac13f806082130fac35984ef10660f9c084859d0b2e16b414e8403080a043435c84710e6a00e4355410d8b3619142ce856b031611941fc8658821313bc13f85110252033c35c842709d60d743c98174819f111c3d08159099a168432287ce810b13bc1a580bb017a06141c3838905c613943cd4061822a144413f8131053a16cc2c98526807311bc337400d802a003401c881a808f0a1408640398a1214c43258555017606141a580bd042e1e84049802f0c9217142c0871104020a7409a813d04821a9c35680330d660e4c19484550c5e0c8a019c6b900660fd41cb86aa80670df410086a70d5a1ae40198626801b005400b827f0482194435386ad1066035435c80610d660e4c1a8800d0d6e11ac18d85870b36179c30383ed0e0a0ca4060804705b616ec028869d001601fc01c85aa80a311ac0b6849102ce1f8421d404781920cfc15a8619067604f420483cd0689003613f8241084e0334023805100fe003400181810f261cea028c4ed04fe144402885aa808f11c421380a9058a011c3bb82fb0886213c042864e819b0b8406740618a2204b41be86ad0d4e194410080d5021200ae35c86530d56201c16f806100560334065c31d06020bfc00282c101960642096c37d0d5a1a9c328883301aa1ae439a86ab02130e5c01940d5896620f4299403388de032419f8619026a04f40fa84b3095e00cc2b3833f0d82108c2fa85f90e82170c29882ed056620aa03fc51104fe027c11280eb102209740d882e5021d01a611280eb025a003a028c22300d213ac06b836102c2053a01cc51104fe149c0b884a9094203bc003402b89de11d410540158d92005434c40198ed208ca00ac01502761b9c17480190dee005409d80170d761b9c1ed82810dfa197436786eb00560e5c36b84210b5a165c01c83e707de045c10486f880731d042cb84250a621e3437c84fd0a12) (q (ReplayFast.packedGroup 6 0x98c3f982c90b5a16d433c85970b461d041e285fb0696024c05d87a10f1e1f8c29780bd030a19fc23e83f5064e2084338400587b604ec1498085047e198c00b816506c608741188201053a16d42fd80271046211433880d90009009e04b83db02760a4c0428663002a1a0c1b180270cfa010c0a486710cf200161d280048087020c4114015802a0a4c02140158526021434083d90a2e005c0b28293010a0d8c11f86630252005433085ff0bee1c4431982290fa21994132881b00160ccc13a402b8d420104346401d8526027200bc29306c60274021823f010a198c04280170d060f6427f809d008604a433080150bfe17dc38886330452147428c866504ca206c00583330232123433e4015810a1a0c29d8015108a0e5c0244015825219841ec864d0cda19cc03c80150cf20fac1a88213093e102c13582650c96190c324813d0cca206c2aa870f0b8a002c1b387b90e0a0ccc00e808b0232115403f867c802b04a4330864d0cda0df4015826b04ca199440d800b0666046433e8015009319c40d58074802b02a423680148087021433340418016169201ac04d01e500862928511051d005e042867b0cce027411f866300420e444228397002e19c2010c0850cce19ec04e802107b61984142864d0cda19cc1008035012e0ccc059803f0cfa11ac0208671006e19fc276842d08ea044c39b84510a1a11fc293404188d608041e683d7067e0ad43d584b5096612bc36085cf022216f406483eb08c20b74020403f843e06543d28177085200dc33f84ed0e7604042f584a305be1744008867909d60fac1a88109079606140b0825d01c900d61008195010a199c33d809d00420f6c3308285079a0f5c06a867d006e11ac33f80350ce211d408980ef040219f423580370cfe044c23a84ed032a03a426f85250a4e121401f8179024d00d62358201032a19ec326866d0a2e0cfc16886650146012c09880c9053a047c1f785b1068a161c02181a480430274042867b0cce01241c88845072e19c411f801781b2005c002c66309de00dc33f847505be0244272880d08ae1cdc00280cb0616025200bc67d047e198c33d864d0cda005c15882b90042097c142828304f2034c3308665103616b42d784910a121d041e285950181008611f8663006e19fc23a82df05fe0be4040884f006a00841064017847e198c33e846b01be0a0c06986650b5e124400b40df89de08fc331867d08d6080401b867f08ea0b7c06f80ef8462139c10f880c81bf077c074803d083a068c0d240d98cc61cd403ac0370cfd012604e80850cce043406f8097013a021433d864d0cda009c33e846b00ea19c4339866d0c9a025c10080490cf20e9427780370cfe11d4089809109ca0d3c22b81bb06d101d6409848f00e901261a8831b0bba0da2013c195010a19ec3338517045e03640ca8097006e19fc2388101084e0b5422182b1004e0dbc02485d90e6a178c194867881bf0274042867b0cce03bc086867d0c9a19b406f825f050a0a0c13c80d30cc2199440d85ad0b5e16d409d83c5092214243a085950bf61c0c060c1f90181037e33e846b04020654326866d006e19fc06f823109ce138c10e821f103614240918485091e148c03a84f50ce2044c406412389da11ac10081230fa619c425684750226114206fc0370cfe13b433e846b04020654326866d01be121424780750ce2044c23a80e909be149a04ac2d3006a020417c407588d60bf42d785f70c36190c03a8079012a0d1410840df806e19fc276867d08d608040ca803f02f2048c3388113024e11d407480df0e92107433c881b06a21352093c4ed032a13d427b831d01d200f420e861682470cfc17e875e807f19f4332803f0ce211ac1008195006e19fc2768475022603a420e842d086e060c30382a90c3a1902089c64d0cda19cc16a82df0cf20ca42f3831a81df0274042866701de043611f866281df0274042867b0cce145c0ca80d501b30a1413c81550095035606a823109ce137410e8221043e00dc40d80130cfe1cec23884a5088619942fe85b3058a092c33840d5840206540bd817f02ee199400980370cfe13b42388101084e0b5406a82970b5a16cc2f1824b065219c439a867881ab109c276822104c209a440d86610a2201ac0758811069e0d7c12e81e30cf203340c883eb0211034e12f8283105e0a5a062c55b0bad0306297853107de0d1205ac1af037d028e28885270952128400880ef008e044c02c81c902ae048c12a409d810a1a0204ac50707d214c2017c2c30b96057c1bb402b87b21f4431d85fb00f218dc2ee82a109fe18c43a0852f009a18f43888597005e0a5c03a81d90056157c26986130f7200741b34085800e09143ad8006805708cc015823480ff134c10c836906ce0af4143407987de0bda03ac13d053a01e4208402b809a01d41b484cb005614bc2ba81db04b501d6026808b018a15cc2ba856f04b602740ed801d01290136196832b0a65011e13f81e8807f12440fe8075089d00361008140800f001c35a8241001900de02380d4801b1bc4003c00d000e0e0200bc605087500363648007809a00fc06c800700c204a414d4007807e036403f8061000e16b43a0849f079d001e00b80d9007e003403f806109fe03d41148007103609940f88297103207fc12082170d661944356825907d6157c32580850af2) (ReplayFast.packedGroup 6 0x4cc02780670dd600c404b8099013608c40b280410dee11ac207805102fa0692020c4f1084e080c23d40318d9e19742c3851100620154082804100a60f542938485066a018423585e880cf0fcc061812080c3059c31484c280ab086c1aa80bf011d013e3a08597023a046c3c68234806709e410e8511026e013c0188097046205943dd81f88063144408180dd0a4e0974242879e80071b3c32e85ad0e8201342cb855f006216b43a0865d0d9e01b40de86f90d0208f42d7870f00661174237846b0dae1bdc39a86eb06a201a421382790eee110c421800308f500ce2d8858702ce00ca01ac201096a06243aa823280671b3c32e85ad0e8201342d78595049a0fec033859100da01542d687410066013403385910b5e18142ca806100690156182849700aa06bc0e040358b5a1d0402685490b8e157c2d7870f105600d4183835307e21fa4153836d0732159415b861280db0f541f1803480c312440b6848b0169012e030826904be00141fd8017001e197436786dd0d761a84015820107520a7407c80fd01fe064c37b846b0096192c32186490c8e15542c5870f0c0a15b43ec806d0122062425a8233033e130c269843306d9024609983710b8e0244415874d06a61582036c2b9091e01b2048c09d0ace17cc048874c8097003c00b81930dee11ac100804b031212d429784cd099608cc2cc859d0e1e154c2b687ef06d9012e0078005002e03d434081930dee11ac09980370df21b74367865d0a220fec1b8856700fe171c2f985990e1e18140258093013b0d4c1f887e906da0ad41cc4093806a02461a382b906a20db203fc6cf0cba01fc29880330992132c15c848f044d01fe10e86dd0d9e19741fd83e700fe0efc1f886eb074613c43e28043019e09d4041c1b3015d01fe2b385f30abe00d41a382b9091e0d441b685df0e261f7c21a816f09a21152030c00f052e0804015c02b0d3101761ca813880a307ec028404984f20122005c27b0015012610e804880b709ec041404b8a6200cc264848f02c501061f18055020d00fe0db81b9048e173402e830e8017002c32f8257102206c42e681430781005e00b800f00571aec11e8680802f003c00b86fc804f08a414b82650055005e007869904020104007801704d60994136802a802f003c36e86cf09fe0a5c2d685af0b2e168c3198027007e0a9428d87d1002e00aa020c00f000a1aec37b8681001a097c135826504da1a84361868d0082052c00587af0073045402d85cc80571aec35086c300560462010c4530041003e00782450eb9007603f8670801f003c02580050a6a01841da81250072012c0028061076a0b9c00e85350122097c40e80930a52025631684a9063d024640d8535076a0494173809102a2090433f4093876a14d440e84d7048213ec23a807481230544048404582da07dc23584910bfa16bc2d885b30b2a161c2b681f9038606942638053062e011406282cc803b14d4288852504f209f435b88330d3a11ac00e8091900e04ac35c408b84be07341c1802080ff09043554061800a012c29a836300c201fc01cc075000a0ee429a80370071007e2d687410a1214bc25785af08de01e400f84970e1501fe1d080cc80c3012c15f8061048220cc35b86ab000a14d403f825f01161a7440e8529095218b2010c24d0041022e0de840f063e0734343407f852e1c7c35686510d4e001429a8059103601fc0b6869d04fa008203fc7ad089e1214138869c80c30afc00285350c9a19b433986670ce219f4030866900b2097c130866505162072030c5350a2209e4292404b80961a0c025806080b3085c2848201052e16b42d785b30b2e168c3a086050ada1f6405d80930696093c128852f0a62061c3f383c3011a016424784910a9901663d684c702de0d0c19c84b08097003c02c8005001201fc12f826b04ca09b440d829b0296090434e800b0096020e0058115021e016c07585aa80ff080427f82970b5a16bc2d887410c66161c297851b095a121424684bd00fe020627680808013020c12f826b04ca09b433386650cc2206c10e800b066609d40bc80090025020e10084ff09da0a5c2d685af0b621d0431985870a5e146c2568485091a12f433e808188e2109c3fb873a80ff090435b406985620db202cc059001f1a3c120866280130024007405980fe090403a400f81d6215c087805f00b2077428a80690a26003a03fc0370d7101e628487d30b5a16cc2d187410ada099c29884c701c604741a18339068901b6267836c80d707f434f404b813e0de2024c51100d6033c1e5825c808705e40b985cc807f09ac429402784da0f9200ec16d092201b2002c0050526021433d401787a6085c163834a802b05dc3c4400585260214333801d047e0054149808506c61a0c331800504f20a140aa841a800b0a4c042823f0cc6005400b816506c600143308201004e206c021823109ce00fa021c81b006e19fc1008363066610b401fc03f053a04c420d403f8a12085c30880370cfe13b4336864d0b5a16c42cb87410b860d2c05d87630fc614bc29880bd030a06640cb8679095a12bc1f483f508b60c9c33882d5072e0bc2013c293010a08fc33180150d06001433080370cfe005c0b28363043a08c419980b3021619940b6867d0bd60364422803e800b0a4c042823f0cc619b4326813b07b6001440d8509042e))) (q (ReplayFast.packedGroup 6 0x14a404a8524800f11ac1008293010a1ab435382970b5a16cc00385970b461d0400c856d00421f6435182170a1202ec128824f0a62061c1f383c3035a106420a859102a60c24189832e801b091434784070d3a0034007c81704da1a1c0a580ad00b5002e01b868e8003000c00086b080130ee404240058cce000e149800100061b9c340823d0eb2001414980850162197c32e86cf040200dc37c80090dee109c01786d708de002c37e87670736210c1ba830d06f61bac29384db0562097c1418279050a0a5c35086c30d1a16b42d885b3042e14242cb87410b8615b403c8233046a14bc29884bf030a0dfc394400b806e1be432f80b1005e1b5c23782010526021428b853900161a34013814b0b5a201420c400b8526145c29c84ff04021b74367826d052e16b42d985970b461d0400c856d0f8214bc1f384af0016124c24a86a102321b0c10b80bb049e0384128400b898e0cdc20a400985260214058846b00121bf4396837506f613a415880110d4205b4248800f08761a34305814b00161c4401140118506010c118400f88d605b424883a70e3e10ea004c201001a00b4132826d0d421b0c09a868c8007090433b80110482003c33d80090d0608fc331802500ea13b42388101084e1d4c01d8003005e20fc1704003800608bc11580150ee2110c251851f07ee13aa008c2410cfa006c007867b00121a0c11f866300ea00943b380170cc20a141ba830d06f61df4274835b0a4e1c9c19080290022004c167847f02b6035a00bc24100121a0c00d800f0cf6009411f866300ea080409d829d003e1994141834d06ea13a41ad80170461007e2d7860508d605b4248801f0a0610ea012c241047e198c03a84ed04020e4427b84f9073a0ebc33c867105c20fac0648619027612b4330845109be1e5a00dc241001e19ec0048683047e198c05b8003045a08ac330813b040201d414e84ed085a16b42cb87410036007c332802509c20d640f78526804b1cf4275866909fa0b241a585310f9219e200fc5b30ada16c42c3846b040205b4003806b033e19c4256818501ad006e2da85fb0b5a19cc336864d073a0ebc33c805d0ce1003e12080090d0608fc33183fb075614d400d822d050609e4142874b0cca19a433084db09f6003c043867c8037149429484e10ba20c841b94009848208fc0048662802f05e40094009801201d2007c1f704c611ac14b8045000f12440b685af0b6216cc30285870ada10ec0d282eb098d00161d68006800702e405380128003000c149801f051a000400b800f000a1b0c340865f0d1a085c284814b004616b42cb85a30e8202ec2978185095a009414280ab022a043c06e825104a609840d486a1028e0d3400d80a501ce072c0f6806e80471bfc10386bb01560454087834d00be006c05280ed039e1f74187401f8002001400b800f05261a04346800b0d75006e1238038801709fc0a58511043a1ebc055801b04ae149c0238231001600fc0ae884a803709fc288821d0156149c08a8231021e008c0e7806280030004001c00f0055000600186c304c6142400782170dba1b3c32e82010c220a5c2d685af0b66165c2d187410b2a02ec1a5824f04a214bc0c387e7011a11f4071801b013603ec07b850b0a9600042e98591067a06b403d8497032e07e200dc00f00061b0c284826304020a5c2d687410a5e009410b85a304a2038c06e824f08fa06a42cb834b011a02ec30880370d020a4c1468017000a006c00f4025801e1aea00dc46b0035007e37c80f50dee109c00f86a1050605ec252844503ae074c03e8024803f14242d687410a5e12b429883e70fce02f40c381850b5e1c3c0ca82170dba1b3c32f865d037a007c107818f03da0dfc0a2812f00de01c428584d900da0aec1b7401b80061b0c284826304020a5c2d687410a620f9c297800f042e168c127847d04a2165c1a5808d0176061c2d780370df2184436e86cf0cba1a0400283fb00b21b5c02283b7022e06b4375858f06fe1b342a24003801e1a0402585b30ada16c42c385ad0e82165c07a8017000a1aec10e82790056080401b86f9000609a4350819302d61bdc2358019003604cc02780670dd60e8c278803d014202bc0d9842d0091006e007801704f2064c37b846b04020874367804d0a2200d40078005002e09e40c986f708d600dc37c82010a2200c400d8527090a12a425084c7061e0cdc1a180f107921b5c02183b704ea034420b401b84f20874288825d036602bc11881c70a4d00663a08597096a062400c4003801e005c35d8279005600dc37c8201043a1b3c340804b0b5a1d0402685b30ada16c42c385af0c0a15fc2cb8511000a0fec00186a1032605ac37b846b0fb200cc0328133009e019c37583a309e2006c04b803d8462059402181a5018e1f1401e841301b5006e081810507aa0f8c293853f090a15742ea84c700ae0b3400d87ac8067003c00b827903261bdc2358201043a1b3c0268511006600d604b8099013608c40b2819f034a142c03b880a8067003c002801704f2064c37b846b006a00dc37c8201043a144401881370a4e1214263807700e60694081816501ba09d4041825c806311ac367865d01ea01b403f4003809616b42cb800f002e1aec13c802b006a00dc37c8201043a1b3c32e8741009a16cc2b685b10b0e16bc30285950afe144400280330006) (q (ReplayFast.packedGroup 2 0x1635d82390d01000e12186668003000c35d8005048a001c0008003000a0a4c004868f010a002c35c87530a6a20cc35e800d001e0cc2006c4ff052e16b42d887410b0e14bc2568089090a12f404040078006001400086b7048a0a4c042800d0d7a14d400880090d1e002c35c8589000e0072008c25f0116) (ReplayFast.packedGroup 1 0x8003000e0012001c6c90cd6090400140078476000e00180010d49001600280010d91)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2215457 : (runProg 6 (evenMask 217) (s2215457,get4 s2215457 0) p2215457).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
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
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h26 h27 h31 h56 h58 h60 h63 h64 h92 h110 h122
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u27 Z3012 27) 57) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2215457 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u56 Z1200 56),Z2440,Z3769⟩,⟨(R u71 Z367 71),Z1543,(R u101 Z2736 101),(R (R Z3957 u12 12) u60 60)⟩,⟨Z671,Z1869,(R u57 Z3110 57),Z671⟩,⟨Z911,(R Z2191 u59 59),Z3460,Z911⟩⟩,⟨⟨(R u65 Z64 65),(R u121 Z1271 121),(R u57 Z2493 57),Z3830⟩,⟨Z469,(R u37 (R u1 Z1666 1) 37),Z2788,(R Z4014 u60 60)⟩,⟨(R Z728 u31 31),(R u101 Z1937 101),(R (R Z3205 u110 110) u122 122),(R Z728 u31 31)⟩,⟨(R Z994 u28 28),Z2255,Z3579,(R Z994 u28 28)⟩⟩,⟨⟨Z157,(R u92 Z1436 92),(R Z2589 u122 122),Z3881⟩,⟨(R u27 Z509 27),Z1751,(R (R u56 Z2880 56) u64 64),Z4055⟩,⟨Z787,Z2029,Z3319,Z787⟩,⟨Z1100,(R u37 Z2278 37),Z3653,Z1100⟩⟩,⟨⟨(R Z295 u69 69),Z1502,Z2650,(R Z3939 u12 12)⟩,⟨Z605,Z1813,(R u121 Z2940 121),Z4132⟩,⟨(R u65 Z849 65),Z2112,Z3385,(R u65 Z849 65)⟩,⟨(R u71 Z1165 71),Z2346,Z3715,(R u71 Z1165 71)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1210,(R Z2456 u64 64),Z3780⟩,⟨Z386,Z1581,Z2758,Z3964⟩,⟨Z679,(R u37 (R Z1888 u5 5) 37),(R u63 (R u57 Z3118 57) 63),Z679⟩,⟨(R u27 Z922 27),Z2219,Z3512,(R u27 Z922 27)⟩⟩,⟨⟨(R u65 Z71 65),(R u92 Z1315 92),(R u121 Z2523 121),Z3837⟩,⟨Z477,(R u101 (R u65 Z1692 65) 101),Z2799,(R Z4021 u26 26)⟩,⟨(R u71 Z746 71),(R u37 (R u7 Z1971 7) 37),(R (R Z3210 u110 110) u122 122),(R u71 Z746 71)⟩,⟨Z1023,Z2259,Z3599,Z1023⟩⟩,⟨⟨Z188,(R u92 (R Z1442 u91 91) 92),(R Z2616 u59 59),Z3885⟩,⟨(R Z540 u91 91),Z1756,(R u57 Z2923 57),(R Z4076 u60 60)⟩,⟨Z796,Z2055,Z3325,Z796⟩,⟨Z1112,(R u101 Z2317 101),Z3660,Z1112⟩⟩,⟨⟨(R u71 Z320 71),Z1514,(R u56 Z2659 56),(R Z3944 u12 12)⟩,⟨Z628,Z1819,(R u121 Z2944 121),Z4142⟩,⟨Z868,(R Z2140 u58 58),Z3392,Z868⟩,⟨(R u71 Z1174 71),(R u63 Z2385 63),Z3722,(R u71 Z1174 71)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z1233 u120 120),(R Z2461 u64 64),Z3789⟩,⟨(R u65 Z415 65),(R (R Z1604 u91 91) u127 127),(R u56 Z2766 56),Z3991⟩,⟨(R Z702 u110 110),(R u101 (R Z1904 u69 69) 101),(R u121 Z3138 121),(R Z702 u110 110)⟩,⟨(R Z964 u91 91),Z2223,Z3524,(R Z964 u91 91)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R Z1339 u122 122),Z2553,Z3873⟩,⟨Z482,Z1712,(R u56 Z2810 56),(R Z4025 u26 26)⟩,⟨Z758,(R u101 (R u71 Z1997 71) 101),(R (R u63 (R (R Z3234 u31 31) u59 59) 63) u64 64),Z758⟩,⟨Z1051,Z2264,Z3616,Z1051⟩⟩,⟨⟨Z262,(R Z1470 u31 31),Z2641,(R Z3903 u26 26)⟩,⟨(R u92 Z584 92),Z1762,(R u57 Z2927 57),(R Z4098 u60 60)⟩,⟨Z800,(R u57 Z2067 57),Z3331,Z800⟩,⟨Z1123,Z2333,Z3668,Z1123⟩⟩,⟨⟨Z334,Z1528,Z2675,(R Z3948 u12 12)⟩,⟨Z644,Z1843,(R u121 Z3039 121),(R Z4150 u60 60)⟩,⟨Z891,Z2152,Z3417,Z891⟩,⟨Z1187,(R u63 Z2394 63),Z3756,Z1187⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u57 (R u27 Z1250 27) 57),(R Z2484 u110 110),Z3826⟩,⟨Z447,(R (R (R Z1629 u28 28) u31 31) u64 64),Z2770,(R Z3996 u60 60)⟩,⟨(R u7 Z714 7),(R u37 Z1911 37),(R (R Z3179 u58 58) u64 64),(R u7 Z714 7)⟩,⟨Z974,(R (R Z2248 u12 12) u60 60),Z3574,Z974⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u92 Z1432 92),(R Z2565 u58 58),Z3877⟩,⟨Z486,Z1729,(R u63 Z2824 63),(R Z4029 u26 26)⟩,⟨Z773,(R u56 Z2023 56),(R (R Z3312 u120 120) u127 127),Z773⟩,⟨Z1064,Z2268,Z3620,Z1064⟩⟩,⟨⟨Z287,Z1496,Z2645,Z3920⟩,⟨(R u92 Z591 92),Z1787,(R u121 Z2936 121),Z4114⟩,⟨Z810,(R u121 Z2096 121),Z3353,Z810⟩,⟨(R u7 Z1139 7),Z2341,Z3707,(R u7 Z1139 7)⟩⟩,⟨⟨(R u7 Z344 7),Z1533,(R u37 Z2706 37),(R Z3952 u12 12)⟩,⟨Z655,Z1865,(R u92 Z3098 92),(R Z4159 u60 60)⟩,⟨Z907,(R (R Z2168 u110 110) u122 122),Z3443,Z907⟩,⟨Z1194,(R Z2434 u127 127),Z3760,Z1194⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u56 Z1201 56),Z2442,Z3775⟩,⟨(R u71 Z368 71),Z1544,Z2748,(R Z3958 u12 12)⟩,⟨Z673,Z1870,(R u57 Z3111 57),Z673⟩,⟨Z913,(R Z2193 u59 59),Z3508,Z913⟩⟩,⟨⟨(R u65 Z67 65),(R u121 Z1279 121),(R u57 Z2497 57),Z3831⟩,⟨Z470,(R u37 (R u1 Z1672 1) 37),Z2796,(R Z4018 u26 26)⟩,⟨(R u71 Z739 71),(R u101 Z1938 101),(R Z3206 u122 122),(R u71 Z739 71)⟩,⟨(R Z995 u28 28),Z2256,Z3589,(R Z995 u28 28)⟩⟩,⟨⟨Z160,(R u92 Z1439 92),(R Z2591 u122 122),Z3882⟩,⟨(R u27 Z512 27),Z1752,(R (R u56 Z2881 56) u64 64),(R Z4062 u60 60)⟩,⟨Z788,(R u56 Z2030 56),Z3321,Z788⟩,⟨Z1102,(R u37 Z2291 37),Z3654,Z1102⟩⟩,⟨⟨(R Z296 u69 69),Z1503,Z2651,(R Z3940 u12 12)⟩,⟨Z609,Z1814,(R u121 Z2941 121),Z4134⟩,⟨Z859,Z2117,Z3386,Z859⟩,⟨(R u71 Z1169 71),Z2347,Z3716,(R u71 Z1169 71)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1220,(R Z2458 u64 64),Z3783⟩,⟨(R u1 Z389 1),Z1582,Z2760,Z3971⟩,⟨Z683,(R u101 Z1892 101),(R u57 Z3124 57),Z683⟩,⟨(R u27 Z926 27),Z2220,Z3515,(R u27 Z926 27)⟩⟩,⟨⟨Z87,(R u92 Z1317 92),(R u121 Z2525 121),Z3854⟩,⟨Z478,(R u101 (R u65 Z1698 65) 101),(R Z2802 u120 120),(R Z4022 u26 26)⟩,⟨(R u71 Z749 71),(R u37 (R u7 Z1973 7) 37),(R u63 Z3225 63),(R u71 Z749 71)⟩,⟨Z1028,Z2261,Z3613,Z1028⟩⟩,⟨⟨Z247,(R u92 (R Z1445 u91 91) 92),(R Z2618 u59 59),Z3886⟩,⟨(R Z545 u91 91),Z1758,(R u57 Z2924 57),Z4085⟩,⟨Z797,(R Z2060 u120 120),Z3327,Z797⟩,⟨Z1114,(R u101 Z2320 101),Z3661,Z1114⟩⟩,⟨⟨(R u71 Z321 71),Z1515,(R u56 Z2660 56),(R Z3945 u12 12)⟩,⟨Z631,Z1831,(R (R u121 Z2945 121) u122 122),(R Z4144 u60 60)⟩,⟨Z876,(R Z2141 u58 58),Z3395,Z876⟩,⟨(R u71 Z1175 71),(R u63 Z2388 63),Z3727,(R u71 Z1175 71)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1234 u120 120),Z2471,Z3791⟩,⟨(R u65 Z424 65),Z1606,(R u56 Z2767 56),Z3992⟩,⟨(R Z703 u110 110),Z1905,(R u121 Z3149 121),(R Z703 u110 110)⟩,⟨(R Z968 u91 91),Z2224,Z3525,(R Z968 u91 91)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59),Z2560,Z3874⟩,⟨Z483,Z1723,(R u63 (R u56 Z2811 56) 63),(R Z4026 u26 26)⟩,⟨Z761,(R u101 (R u71 Z1999 71) 101),(R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64),Z761⟩,⟨Z1054,Z2265,Z3617,Z1054⟩⟩,⟨⟨Z264,(R Z1473 u31 31),Z2642,(R Z3904 u26 26)⟩,⟨(R u92 Z586 92),Z1763,(R u57 Z2928 57),Z4105⟩,⟨Z802,(R u57 Z2070 57),Z3335,Z802⟩,⟨Z1124,Z2335,Z3670,Z1124⟩⟩,⟨⟨(R u7 Z338 7),Z1529,Z2676,(R Z3949 u12 12)⟩,⟨(R Z647 u69 69),Z1844,(R u92 Z3088 92),Z4151⟩,⟨Z895,(R (R Z2164 u110 110) u122 122),Z3424,Z895⟩,⟨(R u56 Z1189 56),(R u63 Z2401 63),Z3757,(R u56 Z1189 56)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u57 (R u27 Z1251 27) 57),(R Z2487 u110 110),Z3827⟩,⟨Z458,(R (R Z1630 u31 31) u64 64),Z2771,Z3997⟩,⟨(R u7 Z716 7),(R u37 Z1913 37),(R (R Z3180 u58 58) u64 64),(R u7 Z716 7)⟩,⟨Z976,Z2250,Z3575,Z976⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u92 Z1433 92),(R Z2567 u58 58),Z3878⟩,⟨Z490,Z1730,(R (R Z2856 u120 120) u127 127),(R (R Z4031 u26 26) u60 60)⟩,⟨Z774,(R u56 Z2025 56),(R (R Z3314 u120 120) u127 127),Z774⟩,⟨(R Z1072 u69 69),Z2269,Z3644,(R Z1072 u69 69)⟩⟩,⟨⟨Z290,Z1497,Z2646,Z3925⟩,⟨Z594,Z1788,(R u121 Z2937 121),Z4118⟩,⟨(R u65 Z840 65),(R u121 Z2100 121),Z3359,(R u65 Z840 65)⟩,⟨(R u7 Z1148 7),Z2342,Z3708,(R u7 Z1148 7)⟩⟩,⟨⟨Z360,Z1534,(R u37 Z2710 37),(R Z3953 u12 12)⟩,⟨Z657,Z1866,(R Z3099 u122 122),Z4160⟩,⟨Z908,(R (R Z2169 u110 110) u122 122),Z3445,Z908⟩,⟨(R u56 Z1195 56),Z2435,Z3762,(R u56 Z1195 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u56 Z1202 56),Z2444,Z3776⟩,⟨(R u71 Z369 71),Z1545,Z2753,Z3961⟩,⟨Z675,(R u37 Z1876 37),(R u63 (R u57 Z3116 57) 63),Z675⟩,⟨Z917,Z2217,Z3509,Z917⟩⟩,⟨⟨(R u65 Z68 65),(R u121 Z1280 121),Z2511,Z3833⟩,⟨Z472,(R u37 (R u1 Z1677 1) 37),Z2797,(R Z4019 u26 26)⟩,⟨(R u71 Z742 71),(R u101 Z1941 101),(R (R Z3207 u110 110) u122 122),(R u71 Z742 71)⟩,⟨(R Z996 u28 28),Z2257,Z3591,(R Z996 u28 28)⟩⟩,⟨⟨(R Z163 u12 12),(R u92 Z1440 92),(R Z2592 u122 122),Z3883⟩,⟨(R Z515 u12 12),Z1754,(R (R u56 Z2884 56) u64 64),Z4073⟩,⟨Z791,(R u56 Z2031 56),Z3322,Z791⟩,⟨Z1108,Z2299,Z3656,Z1108⟩⟩,⟨⟨(R u7 Z304 7),Z1504,(R u56 Z2654 56),(R Z3941 u12 12)⟩,⟨(R Z621 u5 5),Z1817,(R u121 Z2942 121),Z4135⟩,⟨Z864,Z2126,Z3388,Z864⟩,⟨(R u71 Z1171 71),Z2348,Z3718,(R u71 Z1171 71)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1222,(R Z2459 u64 64),Z3784⟩,⟨(R u1 Z398 1),(R (R Z1601 u91 91) u127 127),(R u56 Z2764 56),(R Z3977 u60 60)⟩,⟨Z699,(R u101 Z1898 101),(R u121 Z3136 121),Z699⟩,⟨Z947,Z2221,Z3519,Z947⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u92 Z1326 92),(R u121 Z2529 121),Z3861⟩,⟨Z479,(R u101 (R u65 Z1703 65) 101),Z2806,(R Z4023 u26 26)⟩,⟨(R u71 Z751 71),(R u37 (R u7 Z1974 7) 37),(R (R u63 (R Z3232 u59 59) 63) u64 64),(R u71 Z751 71)⟩,⟨(R Z1046 u5 5),Z2262,Z3614,(R Z1046 u5 5)⟩⟩,⟨⟨Z258,Z1447,Z2626,(R Z3895 u12 12)⟩,⟨(R u92 Z580 92),Z1760,(R u57 Z2925 57),Z4089⟩,⟨Z798,(R Z2061 u120 120),Z3328,Z798⟩,⟨Z1115,Z2330,Z3663,Z1115⟩⟩,⟨⟨(R u71 Z330 71),Z1516,Z2663,(R Z3946 u12 12)⟩,⟨Z632,Z1839,(R u121 Z3027 121),Z4145⟩,⟨Z877,(R Z2142 u58 58),Z3405,Z877⟩,⟨Z1177,Z2389,Z3733,Z1177⟩⟩⟩,⟨⟨⟨Z35,Z1235,(R Z2482 u110 110),Z3792⟩,⟨Z436,Z1620,(R u56 Z2768 56),Z3993⟩,⟨(R Z704 u110 110),(R u37 Z1906 37),(R u121 Z3150 121),(R Z704 u110 110)⟩,⟨Z970,Z2228,Z3528,Z970⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59),(R Z2562 u58 58),Z3875⟩,⟨Z484,Z1726,(R u63 (R u56 Z2815 56) 63),(R Z4027 u26 26)⟩,⟨Z768,(R u101 (R u71 Z2000 71) 101),Z3302,Z768⟩,⟨Z1058,Z2266,Z3618,Z1058⟩⟩,⟨⟨Z267,Z1494,Z2643,Z3908⟩,⟨(R u92 Z588 92),Z1765,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4108⟩,⟨Z807,(R u57 Z2074 57),Z3339,Z807⟩,⟨Z1126,Z2336,Z3689,Z1126⟩⟩,⟨⟨(R u7 Z339 7),Z1531,Z2681,(R Z3950 u12 12)⟩,⟨Z652,Z1850,(R u92 Z3096 92),Z4153⟩,⟨Z897,(R (R Z2166 u110 110) u122 122),Z3427,Z897⟩,⟨(R u56 Z1191 56),Z2404,Z3758,(R u56 Z1191 56)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u121 Z1268 121),Z2488,Z3828⟩,⟨(R (R Z461 u12 12) u26 26),(R (R (R Z1631 u28 28) u31 31) u64 64),Z2784,(R Z3999 u26 26)⟩,⟨(R u7 Z720 7),(R u101 Z1932 101),(R (R Z3181 u58 58) u64 64),(R u7 Z720 7)⟩,⟨Z982,Z2252,Z3577,Z982⟩⟩,⟨⟨Z141,(R u92 Z1434 92),Z2579,Z3879⟩,⟨Z493,Z1732,(R u56 Z2860 56),(R Z4032 u26 26)⟩,⟨Z778,(R u56 Z2027 56),(R (R Z3315 u120 120) u127 127),Z778⟩,⟨Z1076,Z2270,Z3645,Z1076⟩⟩,⟨⟨Z291,Z1498,Z2647,(R Z3933 u60 60)⟩,⟨Z599,Z1791,(R u121 Z2938 121),(R Z4126 u60 60)⟩,⟨(R u65 Z843 65),(R u121 Z2102 121),Z3372,(R u65 Z843 65)⟩,⟨(R u71 Z1161 71),Z2344,Z3710,(R u71 Z1161 71)⟩⟩,⟨⟨(R u71 Z363 71),Z1535,(R u37 Z2716 37),(R Z3954 u12 12)⟩,⟨Z664,Z1867,Z3105,(R Z4165 u60 60)⟩,⟨Z909,Z2170,Z3449,Z909⟩,⟨(R u56 Z1197 56),Z2437,Z3763,(R u56 Z1197 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1209,Z2450,Z3778⟩,⟨(R u71 Z370 71),Z1546,(R u56 Z2754 56),(R Z3962 u26 26)⟩,⟨Z677,(R u37 Z1885 37),(R u63 (R u57 Z3117 57) 63),Z677⟩,⟨(R u27 Z919 27),Z2218,Z3510,(R u27 Z919 27)⟩⟩,⟨⟨(R u65 Z70 65),(R Z1282 u91 91),(R u121 Z2516 121),Z3835⟩,⟨Z476,(R u37 (R u1 Z1678 1) 37),Z2798,(R Z4020 u26 26)⟩,⟨(R u71 Z745 71),(R u37 (R u7 Z1962 7) 37),(R (R Z3209 u110 110) u122 122),(R u71 Z745 71)⟩,⟨(R u92 Z1001 92),Z2258,Z3596,(R u92 Z1001 92)⟩⟩,⟨⟨Z182,(R u92 (R Z1441 u91 91) 92),Z2594,Z3884⟩,⟨Z523,Z1755,(R (R u56 Z2885 56) u64 64),Z4074⟩,⟨Z795,Z2033,Z3323,Z795⟩,⟨Z1109,(R u101 Z2313 101),Z3658,Z1109⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1508,Z2657,(R (R Z3942 u12 12) u26 26)⟩,⟨Z626,Z1818,(R u121 Z2943 121),(R Z4137 u60 60)⟩,⟨Z865,(R Z2138 u58 58),Z3390,Z865⟩,⟨(R u71 Z1172 71),Z2382,Z3719,(R u71 Z1172 71)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1230 u120 120),(R Z2460 u64 64),Z3787⟩,⟨Z410,(R (R Z1602 u91 91) u127 127),(R u56 Z2765 56),(R Z3981 u26 26)⟩,⟨(R Z701 u110 110),(R u101 Z1901 101),(R u121 Z3137 121),(R Z701 u110 110)⟩,⟨Z956,Z2222,Z3521,Z956⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u92 Z1328 92),(R u121 Z2532 121),Z3868⟩,⟨Z480,(R u101 (R u65 Z1704 65) 101),(R u63 (R u56 Z2808 56) 63),(R Z4024 u26 26)⟩,⟨Z754,(R u101 (R u71 Z1988 71) 101),(R (R u63 (R (R Z3233 u31 31) u59 59) 63) u64 64),Z754⟩,⟨(R Z1049 u5 5),Z2263,Z3615,(R Z1049 u5 5)⟩⟩,⟨⟨Z261,(R Z1469 u31 31),Z2636,(R Z3896 u12 12)⟩,⟨(R u92 Z582 92),Z1761,(R u57 Z2926 57),(R Z4097 u60 60)⟩,⟨Z799,Z2064,Z3330,Z799⟩,⟨Z1121,Z2332,Z3665,Z1121⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z1525 u26 26),(R u56 Z2666 56),(R Z3947 u12 12)⟩,⟨Z635,Z1842,(R u121 Z3028 121),Z4148⟩,⟨Z880,(R Z2143 u58 58),Z3413,Z880⟩,⟨Z1182,(R u63 Z2392 63),Z3739,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u57 (R u27 Z1248 27) 57),(R Z2483 u110 110),Z3823⟩,⟨Z440,(R (R (R Z1628 u28 28) u31 31) u64 64),(R u56 Z2769 56),Z3994⟩,⟨(R u7 Z710 7),(R u37 Z1909 37),Z3158,(R u7 Z710 7)⟩,⟨Z973,Z2234,Z3572,Z973⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59),(R Z2563 u58 58),Z3876⟩,⟨Z485,Z1727,(R u63 Z2817 63),(R Z4028 u26 26)⟩,⟨Z772,Z2011,Z3309,Z772⟩,⟨Z1060,Z2267,Z3619,Z1060⟩⟩,⟨⟨(R Z270 u5 5),Z1495,Z2644,Z3914⟩,⟨(R u92 Z589 92),Z1773,(R u121 Z2935 121),(R Z4111 u60 60)⟩,⟨Z809,(R u121 Z2093 121),Z3352,Z809⟩,⟨Z1127,Z2340,Z3696,Z1127⟩⟩,⟨⟨(R u7 Z341 7),Z1532,(R Z2696 u120 120),(R Z3951 u12 12)⟩,⟨Z653,Z1856,(R u92 Z3097 92),(R Z4155 u60 60)⟩,⟨Z899,(R Z2167 u122 122),Z3430,Z899⟩,⟨Z1193,(R Z2432 u127 127),Z3759,Z1193⟩⟩⟩,⟨⟨⟨Z61,(R u121 Z1270 121),(R u57 Z2490 57),Z3829⟩,⟨Z467,Z1642,Z2786,Z4001⟩,⟨(R u7 Z723 7),(R u101 Z1934 101),Z3186,(R u7 Z723 7)⟩,⟨(R Z992 u28 28),Z2253,Z3578,(R Z992 u28 28)⟩⟩,⟨⟨Z153,(R u92 Z1435 92),(R Z2588 u122 122),Z3880⟩,⟨(R u27 Z505 27),Z1749,(R u56 Z2862 56),Z4052⟩,⟨Z785,(R u56 Z2028 56),Z3318,Z785⟩,⟨Z1098,Z2276,Z3651,Z1098⟩⟩,⟨⟨Z293,Z1500,(R u56 Z2648 56),(R Z3934 u60 60)⟩,⟨Z602,Z1799,(R u121 Z2939 121),(R Z4127 u60 60)⟩,⟨(R u65 Z847 65),(R u121 Z2106 121),Z3384,(R u65 Z847 65)⟩,⟨(R u71 Z1163 71),Z2345,Z3712,(R u71 Z1163 71)⟩⟩,⟨⟨(R u71 Z366 71),Z1536,(R u101 Z2729 101),(R Z3955 u12 12)⟩,⟨Z668,Z1868,(R u63 (R u57 Z3106 57) 63),Z668⟩,⟨Z910,Z2177,Z3452,Z910⟩,⟨Z1199,Z2439,Z3764,Z1199⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2215457 ok2215457)
