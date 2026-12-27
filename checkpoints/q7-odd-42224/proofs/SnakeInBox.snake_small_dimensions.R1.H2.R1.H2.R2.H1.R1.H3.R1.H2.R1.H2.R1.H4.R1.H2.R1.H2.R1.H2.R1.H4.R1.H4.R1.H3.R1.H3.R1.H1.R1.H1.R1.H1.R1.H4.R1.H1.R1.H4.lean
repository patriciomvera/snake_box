import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2464635 : Store4 := (node (node (node (node (node (lf 57349) (lf 100617327796375) (lf 1062975421309026468) (lf 3440955)) (node (lf 118209782210711) (lf 105015911309471) (lf 139104127590605) (lf 1409031)) (node (lf 55528894308389) (lf 14027432133) (lf 2023543) (lf 12886310976)) (node (lf 3154468903) (lf 68725718491165) (lf 141304359002337) (lf 14362894422))) (node (node (lf 1122439) (lf 9224227824150620029098) (lf 62129454243941) (lf 3211601)) (node (lf 14631026843) (lf 106115691421881) (lf 132507192090855) (lf 14362402902)) (node (lf 100616656707747) (lf 1712209) (lf 16577650871) (lf 647220)) (node (lf 62126769446953) (lf 105784551419033653416149022) (lf 3285391) (lf 15302516836))) (node (node (lf 647199) (lf 106115557187757) (lf 16175145189) (lf 3457381)) (node (lf 14966579355) (lf 1679557) (lf 62129722695729) (lf 12214255644)) (node (lf 10920940892388331913224) (lf 1810629) (lf 17114816747) (lf 123157516910646)) (node (lf 132503030833297) (lf 12986944728738600517712) (lf 3227927) (lf 126458870415456))) (node (node (lf 3288604689) (lf 69823350956063) (lf 68727060930661) (lf 3219847)) (node (lf 12953329809) (lf 127557309071496) (lf 1007715) (lf 102265856147496)) (node (lf 129205167022243) (lf 189122443157590) (lf 2089087) (lf 138550948364346)) (node (lf 1387141674136125476) (lf 15369789603) (lf 3195179) (lf 1387141674136125476)))) (node (node (node (lf 9518817198302440767492) (lf 9076653869361651925142) (lf 108203214782563847118798918) (lf 3408193)) (node (lf 1515671) (lf 140200551833775) (lf 9298240007368016167116) (lf 12214255623)) (node (lf 125905692565667) (lf 15906611405) (lf 974903) (lf 1695916)) (node (lf 11879702695) (lf 16980353243) (lf 141304358772929) (lf 15302418532))) (node (node (lf 1122313) (lf 9224227823600260169882) (lf 62129454243881) (lf 3227993)) (node (lf 10478164998020239958042) (lf 9445602264933595545776) (lf 140203907735727) (lf 15301927012)) (node (lf 127005875314855) (lf 132506252353741) (lf 966744) (lf 15301640244)) (node (lf 11216124835161333678096) (lf 123710025195679) (lf 3482023) (lf 16107823216))) (node (node (lf 1302673) (lf 105565801365676) (lf 1925227) (lf 3309933)) (node (lf 1318945) (lf 1630279) (lf 132507192107185) (lf 647196)) (node (lf 6789194545579406164104) (lf 52232775720983) (lf 16846119099) (lf 138550679928886)) (node (lf 132504104607889) (lf 141302345474257) (lf 3326235) (lf 126459138850916))) (node (node (lf 11879456905) (lf 69823216705567) (lf 132507057873125) (lf 3441021)) (node (lf 1008911880453079184) (lf 876635) (lf 13651140118577370775602) (lf 11274936360)) (node (lf 130304007577765) (lf 14967087323) (lf 14093884496544365527102) (lf 13893107776)) (node (lf 1387141674136125476) (lf 59930430972003) (lf 3375413) (lf 1387141674136125476)))) (node (node (node (lf 872488965) (lf 106115288719529) (lf 131407143297191) (lf 3547567)) (node (lf 101165808402568) (lf 1581121) (lf 1957999) (lf 12885426183)) (node (lf 1368103) (lf 663631) (lf 7986798679) (lf 15436447846)) (node (lf 12819226791) (lf 16980353229) (lf 141303419248833) (lf 16913031292))) (node (node (lf 11342585993) (lf 68723839311931) (lf 7047258153) (lf 3318163)) (node (lf 2080595991) (lf 581699) (lf 8855513644349823500462) (lf 16107233392)) (node (lf 6715398561535624495238) (lf 15101206673) (lf 8389615707) (lf 17046683700)) (node (lf 106114751783081) (lf 140202699579551) (lf 3162383) (lf 17047347326))) (node (node (lf 1433759) (lf 35738356244535) (lf 16040960235) (lf 3342703)) (node (lf 35736342732817) (lf 8486466157489704943750) (lf 9445818464107210014896) (lf 15301640220)) (node (lf 8560118009301034123400) (lf 103367511432038939215052822) (lf 1711436586065559612) (lf 13087752250)) (node (lf 3959857203) (lf 9445746397716005126304) (lf 3522845) (lf 131956831289446))) (node (node (lf 1812127763) (lf 106115691405471) (lf 130307900350637) (lf 3359103)) (node (lf 15235063971) (lf 1794253) (lf 2023603) (lf 125355600674856)) (node (lf 130304812884133) (lf 16846151899) (lf 140203773386943) (lf 126456722931776)) (node (lf 34638307581975) (lf 13134568226422340206628) (lf 3506485) (lf 34638307581975)))) (node (node (node (lf 1105927) (lf 1531963) (lf 9076843046387410583718) (lf 3244363)) (node (lf 10404368998033204142098) (lf 1441187619047702576) (lf 69826572574767) (lf 1695751)) (node (lf 56628540203047) (lf 1712335) (lf 17114783959) (lf 12214255668)) (node (lf 1450033) (lf 69825498701911) (lf 3195139) (lf 14362992726))) (node (node (lf 13691617421) (lf 35738221977629) (lf 128108608659625) (lf 3539297)) (node (lf 10805829783) (lf 1630403) (lf 1974385) (lf 17046757502)) (node (lf 26940786663461) (lf 5839151123) (lf 17114833147) (lf 13087719478)) (node (lf 97318390276241) (lf 1843297) (lf 3293455) (lf 131955757547606))) (node (node (lf 3288473613) (lf 35738356211759) (lf 9224444023324234498218) (lf 3539315)) (node (lf 10625756967207516225552) (lf 114362498449544) (lf 9445818463007429755056) (lf 17046683676)) (node (lf 102816082665643) (lf 1108003719927611542) (lf 1153060609606910140) (lf 123157785346106)) (node (lf 12550856883) (lf 6913040483) (lf 3260711) (lf 139654083887216))) (node (node (lf 10256777031044682629126) (lf 140200686117047) (lf 132507057823917) (lf 3539327)) (node (lf 8338730055520019054755) (lf 1925315) (lf 1859795) (lf 139649252048936)) (node (lf 3288719403) (lf 68725987057755) (lf 9445881521099197104318) (lf 1695811)) (node (lf 11437512784544503578646) (lf 130307497435301) (lf 3424567) (lf 11437512784544503578646))))) (node (node (node (node (lf 155653) (lf 105015642742935) (lf 1062977070777794724) (lf 3522875)) (node (lf 963870386419851398) (lf 140200551866551) (lf 139104127590573) (lf 1409159)) (node (lf 55528894275589) (lf 15906513101) (lf 1040503) (lf 1409091)) (node (lf 7449468971) (lf 12839366271999406604316) (lf 141304359002305) (lf 15033172035))) (node (node (lf 1237127) (lf 9224227824150620029082) (lf 7047274597) (lf 3359063)) (node (lf 51129505521691) (lf 106115691421873) (lf 140203907735787) (lf 15033171975)) (node (lf 127004935774371) (lf 12396716473473078771788) (lf 7986815065) (lf 1695796)) (node (lf 62126769446929) (lf 105785658223678075989245982) (lf 3350935) (lf 15435874383))) (node (node (lf 647215) (lf 139101174472891) (lf 132506789388457) (lf 3359079)) (node (lf 12819095703) (lf 15369609413) (lf 13577312605488242360368) (lf 12482723868)) (node (lf 128104447402149) (lf 14765670596) (lf 17114816731) (lf 125356540198966)) (node (lf 106114751733905) (lf 12986944728738600517664) (lf 3277079) (lf 131956428636256))) (node (node (lf 5436088337) (lf 34638576148527) (lf 68727060930637) (lf 3375485)) (node (lf 15100813457) (lf 647245) (lf 1007699) (lf 105564391079976)) (node (lf 103915728511147) (lf 6376104027) (lf 14093884496544902529118) (lf 139650460008506)) (node (lf 1387141674136125476) (lf 15772475619) (lf 3244331) (lf 1387141674136125476)))) (node (node (node (lf 1335431) (lf 9076626847213796245654) (lf 108203214782563847118798886) (lf 3440961)) (node (lf 10805764233) (lf 140200551833759) (lf 8855504637150434525356) (lf 12214919222)) (node (lf 125905692598437) (lf 15906480269) (lf 8523800679) (lf 14362706006)) (node (lf 12819243183) (lf 15101305037) (lf 141304224686305) (lf 15435874371))) (node (node (lf 22541129293829) (lf 1548349) (lf 7047274537) (lf 3277149)) (node (lf 10478164998020239958028) (lf 9445602264933595545760) (lf 140203773485287) (lf 15435874311)) (node (lf 100617059360931) (lf 123709085556881) (lf 7919698008) (lf 15435874356)) (node (lf 97318524526761) (lf 140202833862871) (lf 3514795) (lf 16912449615))) (node (node (lf 1433745) (lf 138551150198956) (lf 7449976939) (lf 3211631)) (node (lf 35736342749213) (lf 12027664488512300269574) (lf 141303419347177) (lf 1695772)) (node (lf 8560118009301034123428) (lf 48934106488855) (lf 2072701) (lf 139650191573046)) (node (lf 8855301943827497320592) (lf 1153045214564942032) (lf 3391773) (lf 131956697071716))) (node (node (lf 11879587985) (lf 69823216672815) (lf 139104396091627) (lf 3473789)) (node (lf 2886000675) (lf 12175328519692063703106) (lf 2056439) (lf 13892911144)) (node (lf 103915728511117) (lf 14832853203) (lf 14093884494345342271550) (lf 117660629778496)) (node (lf 169328817643556) (lf 57731139264549) (lf 3391797) (lf 169328817643556)))) (node (node (node (lf 2483101701) (lf 12953526455) (lf 9076870068535266394310) (lf 3227975)) (node (lf 1269787) (lf 35738356260913) (lf 69826572574827) (lf 12886007872)) (node (lf 30239321546787) (lf 647239) (lf 7986798647) (lf 16107536496)) (node (lf 16040452263) (lf 1135030266232520908) (lf 1157564759124345024) (lf 17046683715))) (node (node (lf 1384585) (lf 33539064504349) (lf 7584161833) (lf 3342687)) (node (lf 6375596059) (lf 680003) (lf 9372026984762365821102) (lf 16912449543)) (node (lf 8486285992611741450374) (lf 16174948497) (lf 8389615675) (lf 102266795671606)) (node (lf 132503030849705) (lf 8265145767599913156766) (lf 3211535) (lf 123159664394326))) (node (node (lf 1695919) (lf 35738356244527) (lf 15906726115) (lf 3408241)) (node (lf 53328528777233) (lf 15638077637) (lf 8892402629997261095088) (lf 15435874332)) (node (lf 8560118009301034107016) (lf 1108007568553951430) (lf 1711436585126035516) (lf 12482895930)) (node (lf 3557187619) (lf 1153045214564843680) (lf 3277089) (lf 138553901154406))) (node (node (lf 1237015) (lf 140200686117051) (lf 139104127639725) (lf 3383707)) (node (lf 11476983971) (lf 1925325) (lf 2056419) (lf 126455112319016)) (node (lf 6936768500368374268044) (lf 14967070875) (lf 9445881521099734106334) (lf 131954281152576)) (node (lf 65424633159703) (lf 13134550210374361710628) (lf 3522869) (lf 65424633159703)))) (node (node (node (lf 188423) (lf 94905178124558541550665770) (lf 9076870068535266164902) (lf 3260747)) (node (lf 10404369013426501148690) (lf 1441187619047702560) (lf 69826438324327) (lf 1105999)) (node (lf 88858040197222780681601030) (lf 1695943) (lf 17114783927) (lf 12482723892)) (node (lf 35737416622121) (lf 69825498701855) (lf 3219847) (lf 15033172047))) (node (node (lf 253969) (lf 68723839311925) (lf 16175145191) (lf 3375461)) (node (lf 12819112095) (lf 1728707) (lf 62129856946281) (lf 11274616860)) (node (lf 57727112241189) (lf 1761491) (lf 16980599019) (lf 12214460470)) (node (lf 132503030833321) (lf 53332690051161) (lf 3326223) (lf 138552827412566))) (node (node (lf 2214731785) (lf 35738356211743) (lf 1941613) (lf 3252619)) (node (lf 12953329823) (lf 1044949476048404616) (lf 1007735) (lf 11544100904)) (node (lf 102815948431523) (lf 1108007568553853078) (lf 1153060609606779068) (lf 125356808634426)) (node (lf 12282388643) (lf 7181475939) (lf 3309863) (lf 139654889193596))) (node (node (lf 12282224791) (lf 140200686117039) (lf 139104396091597) (lf 1105948)) (node (lf 1351717) (lf 1925339) (lf 1859763) (lf 1409076)) (node (lf 3288719399) (lf 68725718605853) (lf 9445881518900173848766) (lf 1597519)) (node (lf 11437512780695877238806) (lf 1062977070778040516) (lf 3522871) (lf 11437512780695877238806))))) (node (node (node (node (lf 286725) (lf 7010591510958326464662) (lf 1892455) (lf 3350935)) (node (lf 1319063) (lf 140200551866543) (lf 130307497500845) (lf 425991)) (node (lf 95119098552483) (lf 14832738501) (lf 974951) (lf 1597612)) (node (lf 7449468967) (lf 15101305051) (lf 141304358904033) (lf 15033983072))) (node (node (lf 1368199) (lf 9224227824150619963546) (lf 57731273498665) (lf 3490135)) (node (lf 51129237069837) (lf 141300197744817) (lf 140203907735783) (lf 15033491552)) (node (lf 100617059377319) (lf 15101206733) (lf 7919698008) (lf 14362001460)) (node (lf 11215908654132681310224) (lf 123710025195735) (lf 3416479) (lf 15436734566))) (node (node (lf 9961593105864873607174) (lf 139100906021037) (lf 15638241449) (lf 3424615)) (node (lf 14966579351) (lf 1876165) (lf 13577312604388730732592) (lf 12885426204)) (node (lf 101716705222823) (lf 1761367) (lf 17114816699) (lf 126456051843126)) (node (lf 132504104607913) (lf 12986944728738600452128) (lf 3195163) (lf 138553498501216))) (node (node (lf 5436219409) (lf 69823216705591) (lf 68726792429645) (lf 3391869)) (node (lf 15101075617) (lf 745551) (lf 1007667) (lf 11274838056)) (node (lf 97318390292621) (lf 6241869851) (lf 14093884496544902529086) (lf 13087801408)) (node (lf 169328817643570) (lf 15504007331) (lf 3309867) (lf 169328817643570)))) (node (node (node (lf 1597603) (lf 9076653869361651826838) (lf 108203214755541699262988326) (lf 3506497)) (node (lf 1319049) (lf 7084410014100092207262) (lf 9298240007368015970476) (lf 12482723847)) (node (lf 94569275629730) (lf 8707854109071898083468) (lf 8523800663) (lf 15033794656)) (node (lf 16040468655) (lf 16980386013) (lf 141304224686273) (lf 15436636262))) (node (node (lf 11342585993) (lf 35738222026805) (lf 7584161893) (lf 3211615)) (node (lf 2214846491) (lf 9445602264933327044768) (lf 140203773452463) (lf 15436144742)) (node (lf 127005875298467) (lf 132505178579089) (lf 8523849851) (lf 16107044916)) (node (lf 106114751783085) (lf 140202833862815) (lf 3547567) (lf 16913129596))) (node (node (lf 1302663) (lf 138551351550124) (lf 7315742763) (lf 3285391)) (node (lf 53328528793629) (lf 12027736546106338197510) (lf 141303419347121) (lf 14362001436)) (node (lf 8560081976655523119240) (lf 103367511432038939215151174) (lf 1711436586065690716) (lf 105565599039546)) (node (lf 1466419) (lf 1013431976714698912) (lf 3440925) (lf 138553766936676))) (node (node (lf 14027202705) (lf 106115691405495) (lf 132507057873069) (lf 3506557)) (node (lf 11208532131) (lf 1695949) (lf 2023651) (lf 117659019165736)) (node (lf 130304812916909) (lf 14832853147) (lf 141304358756543) (lf 123158187999296)) (node (lf 1499191) (lf 59930430971941) (lf 3424565) (lf 1499191)))) (node (node (node (lf 4630585349) (lf 12416639145) (lf 9076870068535266394278) (lf 3260743)) (node (lf 32437539397651) (lf 35738356162593) (lf 69826572574823) (lf 1105987)) (node (lf 30239724216359) (lf 778319) (lf 7986667575) (lf 16912842876)) (node (lf 16040583343) (lf 1826911) (lf 1157564759124213952) (lf 17047249022))) (node (node (lf 1155085) (lf 68723570860085) (lf 132506789404901) (lf 3490145)) (node (lf 6375596055) (lf 811075) (lf 9372026984762097385646) (lf 16912539772)) (node (lf 8486322024707295297670) (lf 132506252353681) (lf 8523833451) (lf 105565330604086)) (node (lf 132504104607919) (lf 9371954918371161129118) (lf 3244303) (lf 125358687682646))) (node (node (lf 927837191354318982) (lf 35738356244511) (lf 16846266603) (lf 3482023)) (node (lf 53330676293661) (lf 14027366537) (lf 9445818464107209818288) (lf 16107044892)) (node (lf 1342130966160039970) (lf 999917328870719638) (lf 141304224653533) (lf 13893058618)) (node (lf 3557187603) (lf 1153045214430625952) (lf 3211559) (lf 139653412798566))) (node (node (lf 47832447049751) (lf 106115691372719) (lf 139104396091621) (lf 3408255)) (node (lf 12013854883) (lf 1925327) (lf 2056403) (lf 131952670539816)) (node (lf 8707709976289488486564) (lf 9224371956933029675162) (lf 9445881521099734106302) (lf 138551351017536)) (node (lf 11437260579116744491030) (lf 13134568224772871192612) (lf 3359031) (lf 11437260579116744491030)))) (node (node (node (lf 319495) (lf 94905178124558541550665754) (lf 9076870067985174806694) (lf 3293515)) (node (lf 120409073901723) (lf 1441187619047604256) (lf 69826438291503) (lf 1695879)) (node (lf 88859811084653856798556166) (lf 1827023) (lf 16577781975) (lf 12885426228)) (node (lf 62126769446959) (lf 69825364451415) (lf 3227907) (lf 15034081376))) (node (node (lf 385041) (lf 68723839311901) (lf 132506789404841) (lf 3391845)) (node (lf 14966595743) (lf 1859779) (lf 62129856946257) (lf 1409052)) (node (lf 57727649128487) (lf 1794259) (lf 16980599003) (lf 13893025846)) (node (lf 106114751766673) (lf 53332690051105) (lf 3490065) (lf 139652339056726))) (node (node (lf 3288473609) (lf 69823350956087) (lf 68727060930667) (lf 3449251)) (node (lf 15100813471) (lf 127556637982856) (lf 974947) (lf 11274715176)) (node (lf 129205167038635) (lf 9076798001593970114710) (lf 1139548160517701820) (lf 126456320278586)) (node (lf 12550824099) (lf 15504023779) (lf 3326247) (lf 12550824099))) (node (node (lf 14429708439) (lf 140200686117023) (lf 139104396091565) (lf 11274616839)) (node (lf 29139809902627) (lf 1053962173398220994) (lf 1728691) (lf 12215222326)) (node (lf 4228259887) (lf 68725987057741) (lf 9408965512754617893054) (lf 1695939)) (node (lf 11437512784544503480342) (lf 1062977070778040484) (lf 3359035) (lf 11437512784544503480342))))) (node (node (node (node (lf 548869) (lf 9076653869361651925158) (lf 61029942616103) (lf 3375425)) (node (lf 1237129) (lf 140200551866527) (lf 139104127393965) (lf 1105972)) (node (lf 125905424130211) (lf 15906480325) (lf 974935) (lf 1409103)) (node (lf 7449600047) (lf 139103322218715) (lf 141304358904001) (lf 15301640259))) (node (node (lf 1630343) (lf 9224218816401005428890) (lf 7584161895) (lf 3211609)) (node (lf 10478020867438799962124) (lf 7121298999747529801888) (lf 132507192058031) (lf 15301640199)) (node (lf 127005338443943) (lf 16174948557) (lf 966760) (lf 15033172020)) (node (lf 11216124826914795094032) (lf 140202833862875) (lf 3449251) (lf 16107044943))) (node (node (lf 1187975) (lf 139101174472877) (lf 16175145129) (lf 3506535)) (node (lf 14966841503) (lf 15369609413) (lf 132507192107241) (lf 1597468)) (node (lf 128104984289445) (lf 52232775721043) (lf 16846250171) (lf 131953610063926)) (node (lf 132503030800529) (lf 123710025212113) (lf 3244315) (lf 139653010145376))) (node (node (lf 82209907429036952849055752) (lf 69823216705583) (lf 13429734148749317144652) (lf 3416479)) (node (lf 123708011454609) (lf 876623) (lf 811059) (lf 13087604776)) (node (lf 130304007577771) (lf 6376087579) (lf 14093884496544902398014) (lf 12885549120)) (node (lf 169328347856932) (lf 1876069) (lf 3178801) (lf 169328347856932)))) (node (node (node (lf 13020446854) (lf 9076653868811560468630) (lf 131407277777095) (lf 3522881)) (node (lf 1515681) (lf 9371810785588751483038) (lf 9298226494919463764140) (lf 12483354682)) (node (lf 125355869642914) (lf 1695823) (lf 8523800631) (lf 15302230116)) (node (lf 12819226795) (lf 139103322218701) (lf 141304224555201) (lf 16107724912))) (node (node (lf 1187977) (lf 35738222026781) (lf 62129454227497) (lf 3293535)) (node (lf 2214846487) (lf 9445602263833815416992) (lf 9372026984762366017742) (lf 16107044871)) (node (lf 127005875364007) (lf 16175079633) (lf 8389615723) (lf 16912449588)) (node (lf 132503030849709) (lf 140202699612375) (lf 3383707) (lf 17046683727))) (node (node (lf 1433735) (lf 1564735) (lf 7449960491) (lf 3309935)) (node (lf 53330676293663) (lf 15503909063) (lf 9445818464107210014928) (lf 15033171996)) (node (lf 8560118005452542083208) (lf 103367511432038939215151126) (lf 1711436586065690684) (lf 12482797626)) (node (lf 3691421747) (lf 1153045214564941984) (lf 3490077) (lf 139653278580836))) (node (node (lf 7674638256168252833928) (lf 106115691405487) (lf 139104127639781) (lf 3539325)) (node (lf 11476967587) (lf 1679555) (lf 2023635) (lf 123156577386536)) (node (lf 103915460010125) (lf 14967070931) (lf 140204578693311) (lf 125357211287616)) (node (lf 30239992635415) (lf 13134568226422340206660) (lf 3473717) (lf 30239992635415)))) (node (node (node (lf 2483134469) (lf 12953526441) (lf 8781695141208057757862) (lf 3195211)) (node (lf 10404224882845128286226) (lf 11806208975238779502624) (lf 62129856897071) (lf 1597575)) (node (lf 56628540153895) (lf 909391) (lf 17114783975) (lf 17047060606)) (node (lf 8781505959783715651750) (lf 69825498701915) (lf 1157564758318907584) (lf 14362001487))) (node (node (lf 13691388045) (lf 68723570860061) (lf 15638257893) (lf 3514795)) (node (lf 10805829787) (lf 1614019) (lf 9372022478413690945710) (lf 17046683655)) (node (lf 1384489) (lf 8855446076609906966672) (lf 8523833403) (lf 12214362166)) (node (lf 106114751766697) (lf 9371950412022486253726) (lf 3260687) (lf 126458199326806))) (node (node (lf 1187857) (lf 69823350956091) (lf 15906726059) (lf 3359091)) (node (lf 53330676293649) (lf 127557309087940) (lf 9445818464106941382832) (lf 16912449564)) (node (lf 96218878664867) (lf 1108007568553951382) (lf 1153060609606910172) (lf 117660227125306)) (node (lf 3959873587) (lf 1859683) (lf 3227943) (lf 138554572243056))) (node (node (lf 10256632915856606773254) (lf 106115691372703) (lf 132507057823949) (lf 3441023)) (node (lf 15235080355) (lf 1794243) (lf 2056371) (lf 138549740404776)) (node (lf 8707655931444491223180) (lf 1810525) (lf 9445881521099733975230) (lf 139650862661696)) (node (lf 11437512784544503578662) (lf 13134568226422339960868) (lf 3408183) (lf 11437512784544503578662)))) (node (node (node (lf 581639) (lf 7010609527555859234970) (lf 1908841) (lf 3342667)) (node (lf 12483543195) (lf 1441187618913386528) (lf 110620845065368920025317422) (lf 14362001415)) (node (lf 96218610196643) (lf 1958095) (lf 16577781943) (lf 1597492)) (node (lf 35737416572945) (lf 69825364418591) (lf 3252619) (lf 15301640271))) (node (node (lf 647185) (lf 68723570810909) (lf 15638257833) (lf 3424613)) (node (lf 12819095707) (lf 1613893) (lf 62129856913489) (lf 426012)) (node (lf 57727649128485) (lf 14698602707) (lf 16980598971) (lf 117659958689846)) (node (lf 132504104607917) (lf 53332555800609) (lf 3211543) (lf 125359358771296))) (node (node (lf 5435957257) (lf 69823350956079) (lf 68726792478821) (lf 3187075)) (node (lf 123708011454623) (lf 127557309087880) (lf 974899) (lf 100066832859176)) (node (lf 102816082649251) (lf 6510288983) (lf 1153060608667254972) (lf 131953878499386)) (node (lf 102266796662946) (lf 15772459235) (lf 3457321) (lf 102266796662946))) (node (node (lf 14429905047) (lf 105015911309487) (lf 132507057627309) (lf 11275395112)) (node (lf 29139809902597) (lf 7315628109) (lf 1126035161941164210) (lf 12483657786)) (node (lf 7449485359) (lf 68725987057693) (lf 141304359002353) (lf 14362001475)) (node (lf 135802505339063) (lf 1044961022799544484) (lf 3391803) (lf 135802505339063))))))
set_option maxRecDepth 524288 in
private def p2464635 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb82446c5330aa1218e29c883c8cab195433542f58b1e0aba14bc11b00e6004c00a8029052e0bd4462821510b61cd445e85ef0b521904431843f088a1dc440f876e90c700a400a801300ae01cc14b82f50236231410a87350a12216c45e85ef0b5219043498765001e041443180f702461dc440f88930edd218e4468862823f04140d5811f0299231634987650e3a231420f8447087e11143b987710ede0f64282881f0c7619042d785a90c8617bc20584950eee22f439a851b001e231e09081db0415231634988b7020a053c0a98121024621f439a87710a12215a461c11f02910cde16f82dd05820cda460c53f044522fe2848526917b073c0f3481f87b2108c1f942f5852e01cc02b80291176111c21f80370d62227c356417784f2146c2ba4037888e10fc22288bf042e21340db88bd028600dc090877c806f207c0b982470122036c02a82ed05ea00dc2448176917b085c45e48bf842e213402788bf023e1df245fc217009e22f642681b7029204143bec77d001d22ee10b81b702a605440828025116d22e62118524916f003c45ac2b705720b72400c1e710020fca459c50910f7073c0fb430b842e1c7c391868710f6024400780db116505ce0b98175061600da459c11f00a909c6138805491630494452c8a504ea22be278820c915b024406d8055001e04940ed88a4915704840ed82049153062c453c0bb00a91df615b82b905de1df419b82d8914b09d410248a38122036c2e88054914306c409281508ba30c6418d82de8b5b16b42e8429780e6015c0148297088e10fc3898711113f141442b42978d061c140f8829691370b1444883fe852f1a0c3848701042e07bc0d8888283e706c402a41f1858a22441ff8107001d07be0a9815101da043a08dc05d00b600ac01e803b002600140f881ef023607cc14b86dc913311f42ac4893858a0ffa0f9c02b007600f400281ef03e6016c009801100521b6c36e889303ce17b42d385cd11121b7437886e311321bbc425889b113b0cbc2c882e106820f5244dc88b0de9226637586e7112a1bdc1238527085a1bd42c6847d112f15642af853b0ff5225611f837f0155224e015803b007a00140f98889005619fc37382c511220ffc084800e91230f840074881865e164426c411b8126046c440488f847a154a08dc01300b6017401d803d005600140f881ef052e07cc08880290236217e42f8447087e222c3f687d090bf1c7c34386fb11161cb40dd88670299217616782de82cf14641ab411b807600f4015800503e6222401481110026016c02e803b007a00ac00281f103de0a5c42e81f30022053437d87290a4e217c39583dd0236059c1fe488586be14a2440c029002a004c02b802b00e6044401d803d000a07cc0f7887b1102079c2f785a90c82221410b888f083e10fc1f983d90ee1223e44282170e021a4c3b2800f020a22360a6887d111710b42934885910a222620f8526910b053c0a88885110f1d9434988670e0122160db81b10d061c24441c05501b60242440c1110052015c431487f8b7e19842e2480f901e18f243ec87d036e06ec3b9487d8e020714389487b90b61bec38e81b70292041443cc71f0d0e003a43bc4830ab121d6085844502990a5e11c829710e70784438c7eb0c11218e431886910df042c436c10710d71c14341800e90d31c3c354878910cf0414007486390c611140a6814f042e1d943b48701058a06ec20183ff05c2114c24284f9066e204c1a1429784720a5a2f0c6610bc121961d4837490c71dbc387821710cd046e36e886910ca218c1bb885d0e521114162811b09f20ffa434c85b10ba1c7437d8867836e0522432c22b045e08f438d885d0e521cbc37d84450a7e120c11384fb07f9218e055829710c3203c2e5485f90ba107c0a686fb084e06ec396485d8e52042c37d485b842e1c7242cc32f05bd215e213852690ab13e41a14853865e0f52428c65d0c7d1d463a8868f001d213e4258090909b0394048484b8dc6039437745d9838a135a08dc343058a1ca2002c0050006000403b811b0b8619342ec48498ce21592423c0c10141211613285669087011417585b30cc2185a420c2fb072520fe40381f8907b15642ad84730ff520ee29c85589073203414f46358c6e18d241bc33b06b120d63328652904b209433846458cba19122fdc5ad0bf520ce33986709063191432e8676905f14fc27f482d87ba10e420a482b872a158a414c33b06ad209e33b85f98cba17e2412c6730c0d17ce2d685f29047038c02a482186760d4a32bc65709d116ee0e280db0559168e02285a30b75207e0798134903b037c07380549037071c0168150903304040f148178fe619a240ac1d103c9204e1c2838b05f92046406829a901f199c304480d8c12199633386649017141429348098ce6190a403c607100b19cc2fa4599801201142cc86610b65167e004859d8b3e1672401c3f1100317bc3ffc6550c811ff60e781e48c1f16b430747fb87120e4417e47f9870e0e3c17e47f780120bac2ce865b0c311fd61c685568fe7169c2f647f18a66153a3f7c335038e135a3f6c4230a4d1fae33385ea8fd301140d387e78b62197c2f3452b883e14aa3f2c5410a860bf224bc43d0252054217cc2f9001d046608c849708151f8e16283428fc31cfc1af87408fbf1f743e484270f951f7621684230fa1) (ReplayFast.packedGroup 6 0x16c009801100521b7401b86f7014e1aec0a2823f0dc6078410981cf0dbd029e35d8145047e213c053837f0b9a173c2d385ab0bda19b40f4818f89ca154201bc00500561b74000805b00ae004c00886bb0cfe1bac3738145006e1b8c370818f007a14fc1218221115a1b6a137c15904dd130e16283fa8617160c41d429d87c20ff2138c61705d509be13f822082e716ac2e7415f8a3608220abc0030d81047e142828700a902de3b784750ee5025e1d585190aed017e3b7842d0ee501760ed800e8077107c45f400789be14a2002c00100e6017402d8057002600440148007012e00a4008801300ae016c02e80730002001c0028215042e216c39a81cf006e07843a6822b047e1dd429f87010eca1a4c0c7876902e6230a002c0290022004c02b805b00ba01cc0008007000a0c2c38e40058052004400a801300ae016c02e805f00e6000400380050d2e009434e8693006e1a3c01d822b047e1ad4341853f036e054443a841f088e10fc35486b10d5a207c41e863d0b06169435c8653092a130a01dc0370d1e009405385cd0b4e17b445e81e90d1607341368204806f074411981e0800b00a4008801300ae016c02e80730002001c002822b046608fc01b85eb0076024201ec26f04e100ee01d87050e021c540c7884d01b614fc02a826f03620884154815f0b1a1df201dc03b0e3e1d9201dc18f02ae02dc29f877501b601540ac826f043d00de3aa874d0dfe220c3a68037023e22da002c02900220054009805700b601740398001000e00ac01e803b014e17342d385ed117a07a400281cd03a20a7404885eb0b8a1d94382871f806e22d22f5c7090ed200dc2e845c58b8a13ac2f5871e90c70e642b3471f8dfa212c38045eb918a00dc45d45c58bd61bf42e2805501b61c022f5c1570482231214ec7550e661d344588882800f228c10a80070d8e19ec35f86c1117a17ac2d286090c2a08ac11d822d0dae1b0c35e853f031e0a744568220853b093c14e4007828a1c7c3918687000e08ac117823d0df61c6c397853f119205ce0c7800f020a056c1108173017e218a464c71f0d0e063c461c227115b056c00748a391461afc365867b0d8e1854115823b045a1b5c36186bd0a7e055a433c8670d99055e0c7809102ae02de05b8055001e06ac08288c282af088c11380bb02ad228e0a28687000e1c7c117871b031e08bc38d823d0e5e14fc37d822b01221c8c38f800f020a056c1138173016e218e0d58054828b08e4053814503d516be2d786710acd1716092827f0409078605381e1028b1fcc2e64007828a029a000c02b000e000435d45bf864a0f522cdc53b0a7a0bf20f8c50911090006000800700e6015c0148097812e085c36241e78676234204bc6c70cf61b2c36288ad01221b0400780db117e015420f81b1112901e622281f08003000400386be80071424294400183ce17ac2d28609000e017402d803b002600a400180010c2a0a74115823b045a025c2e2859b0b7e01dc03c8509117e0974294841f06be22d42e886cf0dae1b6435e858110c507be0dd86bc8237174433d86d70d9e0cbc06e8861023607bc02a489d9066198a44bc27b04fa015244ac15101da054a425c26d041118fe090820a8597049402a41e7800e00ec0098003000207ac0f3822d039e0b2c04b463b8366054214bc23b0e2907be0d981ee831f07740074157831e0152095c107029d001e0ab802b000e1bac373807300b6004c00a801100521b7431d86e30256110421d86f10de6207c31f86410b4e16a42e685ef117a1b7c109884f112a1bdc44b86da8257001c015802900e6055c36e863b0dc6107c33f86eb00ae04ac45f86de8257084c42680910efa036c095805482af00a400880130056016c00382970dc61bac37386dd02ae1b6c44b86f7047e07ac2f685a70b9a2254377884b1139225e2c6847d048e225a0abc00700561b74003802b005201cc14b86e30022004c02d86db0dea19fc37381570dee08fc0f585ed0b4e173444a884f04261b7c00785090a4e10b43788109113504ae09588a482af001c01586f50052015c03982970dc61b6c123815704261b7c2848527085a109c37886f3058a120c19bc3dd07f5055e37a867f0dd6213445b88a3035a055c0b981090de20cdc21688c90a4d0a5e003802b0026016c02e829691a7120c1fe48c98a0a141c37982cf0dd90a5e14b86dc8b97199c2e548c188b6134a43fc47507f9219e283852890c306ec23e84d890bf0c1c18285568c8704a40a7429784721852003c297000e18ee11c805d00b6004c30ac1eb0b87217c2f543f98a72155a1f9c7d70fb214e42418556869712942ba42cb90fe01da0a2c861053d046e19782df063601540d9815102a6064c1fc4007823600fc01d8013002a001c0018001028a107c21f84450e561ca428283d907e618ec2d78643081a14941a580790596170c326861490bf1694304829e828b1a1c0a2480f885a14920a2c2970126017402d8013002a00a437d871f1192085438c850911a6219c007880f028a217a407c14d024603d439588c1101e207a433c71f10cd234e38f81f10e51230614f829d045608bc11e824f0e36230439748d1859e14741ac48c991a21ca445b81051192053a468c71f03e1233e21688cd8a0e1492465c5070a4d232645b812102461c6439585090fd90fe619784d307f2)) (q (ReplayFast.packedGroup 6 0x7c166431186220c8a424c2831091169e18f85a68b4b0c742d240838046020a099c025026512c618f84b0826300940984135804a04d21dac31d076912be18f84ae89670c7c25944b5863e12d21dbc31d076d0ece18e83b285a30ae416844b7863e12da49ec2790b0e0ab249dc58912730eac1e749378a3a0b3c2094835859e20d22dbc5b70089212628d85450af919ce1678756897719cc25d8848926b10c421987ca8c2310c445f46038c22180a499c4310a4d22a621688be8bfb19cc2fe406b80d622a22d7c3950b5d24c619783ca8caf19cc32b45c7838206bc02a459d82b60882004c0090b3a171a30bc2eb093e185c330864a925f0cbc1e6492d872a0d4a040c52101020822495c4f70aed24a603f83548bdb1d542f64927886616aa492c1d90a8e0574110492384f20832490c505084e149248fc4230edd247623c8402873f151c2288457073e15d207ac0f509fd0e7e2788220873b158c1cf839d1085246e2c384a509a124662558574922f23dc36d484d863a0c641e9435b80460084426435586aa13bc1ad49158a5a1542326c50911ed16de32685b6922723dc3e1491180061bf2112c159043f089427b821e9177140c45d490f82021c3a486c5070a121cfa479c52d039e23ca482c47f09a923fe47f8904921710ec25284d69213128c23684d485970824103807b0595241e0928206828b14b40a2490589ae1364184845105f90dae1b5836906a5228e28188a290571244415490384ee09d402a490189ea15ca47fc2b705720b5a0f9c1c303e523f6144828b00a923ee03f809090bb00cc42e457b805a01ba2bcc57b09d615e247cc31f0632135a47bc4330a4d23d622083fa91e705140f245ed8d1e01520a2c5ed028a1542478c15b01f123be296856691db00cc0a848eb8a2e129420948e98a2e0f9427f48b1842222c2473c35906b60cfc1da48e58a66238e1bf855091c308ec3bb461f8c3e0baa46fc8070535237622884d691b7074411681e491b3073c0fd48d789de0d0a46ac38906e9229e10582090322229a446c23511192326127820e8c8319041f8483580660b7240ac23510291f9e039839506b9131641a84c48cab06f40d68054834b06943f380448c83195432048c588c2153a461c609053516ce2d980448efb0f6420445df8c1617e43be45a98b52177a45ec129040d22ee284874a8c33186417548b580fe0d62456c07f0411228e28287d4913701fc10a82088b9f10e41fe408b811605222cdc5390f2a1ec42cd853b09ea173a441c07f11a118ae09082068c370b1c20045a18c560bac2d0861a84c7045413181f68ff313cc1ef87f90aad219e1ee84391079208e06e882290b701fc105481387ba1474167843708311df6289811703ed19c621c814a8cbb006c00e81fa8ca7159c44e85508c470fc4270854e8beb19cc311436d86da02822f5c0e10386085c15645a5817a01ac02a415787ba0b1421b83fe80bb169432e805d02ae17ac36a84270da60b3c43345eb8b4a197402e85ea82af169432e805d0bea169432e805d02ae17ae329852882af169420f86d5085a10cc36886bb07ba17ac20c812902ad17d636985050a5117ae280852883df11ac26740798a0614a202ec6cf083e1b2c363877d00ba1b34167851d00f21b5419782d702360b0417e84a107c6104a08dc3a5011f0cfc1a940798a3a0b3c20f842d0da20cec41082c506860f1c16b405d8d8e19ec02e86d5085a10cc03c405d8efa148c367841f0d961b1c33d885b0da210c435d805d07ca003a02ec67b0d8e1b2c367832f00660b84160888305fa226c08d86d9011e1b0428f821500ba10540a8820b094e071c0f4c07b00a9046e28b84a50bd616141d38572811f1b3c19786cb0d8e00cc441881302361b1444d808f04ba07bc33985f48237164407283d4811f1b3c197803303d214b41ea80e3011e046a0f7c5e90d7e22f407d81ef029917d62fa86710ace0d240fc81cf0d7d226e363867b0246003a44cc25d0531220e250888303de134a441c46d0d7921d640b81e090b70f7416283fb08ee11a440982fd067a0d0a3bec6cf083e1b2c363867b0da6109c21186d50da20cbc3be82d1109f0b1416b477d8d9e109c36a84230da2107c36586c70ef920f608383fc9077079433886730bd1207e40286628ff706cc02a47e5880e15923bec33b058a0d0c409871f88d21c161ef83fa8cbb197438286d48cbb169420f842d0866109c36886bb0da60f7432e85290a02141c28486cd0d820b3c09484188cbb109c369835f0cba1b32382c5a50d8e19ec329852906be1b3432e86d30856108c03cc6bb00f21b4232ec41f0d8e19ec167851d001e0f9420c812301da1aec44d84310da1194e20f85010a06141428385090db21b4c36686c1094a0b3c209841b07ba04a436884310d7518f625281290829173e3fd85ce869714e41a545eb89ea1f941c585cf85820d0a0dac1c9036a01522e6c33300a9171619a83d28b57140c29345a780d6063402a45a58a4e140428285070a121b4c36686c1067601fc16783588ad7074411681e28ad30f641f842f5887e0b420f4c58b0b0a1b5c29686d883c314b42a741458cba19a2053c2cf11a213e420c405b8ad6136c2b440378a6e086a015c4df09ca159a014c4a90366135a009c50f04ca07e2008c0e505e900162c58898800300ac002800100e6) (q (ReplayFast.packedGroup 6 0x124425284f90ec609744d387e700b5274e25083e3082927462c8832f09ad273e1ee88130b9224da45ac3dd08f2042c1fe45cd92161e442e645a784f2146c15582a9116a169a4e6c5e713971d7429389c98a121ccc2838757138f0b3c4824819875616142b94791894a145c2b980c70ae9179e28285df8856149a298c75507160e144a1437d839e078a0d3c1bb09a1045612c825b0b62179c08a837906fa26fc0d341158b62179c2a885530a6204540d345998346045623187908227045408985988937045c12e850f0a5a073c11d887b0bbe04e42fb866f0cf21fac2a785510aca23bc40c82ff09360d8c1754139839e183c2f985fb02720a624e2c379138714c42a8413983ee04e40f149c18a5a17dc2fc86650cee15441de88ee92570a6414f89b104b2035c42148b5817202f449544c5898a154a22ec45d116926fe0ce8791108622d6297854e8933126424988428b830cec3f1433980fe22d41aa84fd0ada082203bc3390b8201da4dec35704160644063828e8efb108428584950ef926ee0f0825d10210fbe16c82bf07dd24ae49582089373076c28f812d041d239e1aa835911ce13f40638080936f0cec1a149b381aa0f1240cc1cf1031268e29e83890ab5138e27189a28bbf068412e85df113125164db894508e626ca4dbc5590abe14ec4d9c755071226ca4dac3dd083126ce1c8894290ff110c43f49b184b6033c14d4327847608c438d430d864e0c322cec1dd0b391fee0e387fa935f073c12e81f89097076442549ad865e0b824d5c38b06520f524d4c385074e0f3a4d3c50904ba07e44d2c4e50ac907a61098903040e082409781e8920b148403f8836838307041968904907320e42a9466b8ffe19ac2a749a38a1a0e642b1481788c2040430fc54f102e078a2e4c1930261026610d821d089a02642e4861e8c9712442b1425588621c3a056c255015a0a6a2f0c5e10c960e8a056c0ad043926860bf861687b70f6c1f7499f8f72204c3e8426383ae098a4cec19b04be0a624cdc43b1333147c1f2812d0829192611882350e39119e132856485d7119c17586488b431f2c3df85850f9d0e0e2d0838282bf09e40af49978f3e1e1c35388428353179c0d4499587c210024c9c7ad001a19824c8c4750aad263e29d853d129926364a6847b0ee5254e4a9898b88fa121c4c3498988ea12044c3c7a9001a003a4bcc98708fa25e24c3c71308ea1c3a4c2c53b0a7a253a4c1c5090e312606117897f81aa0a6a4bec97b0fb2162c3e3497b8b0215fc3e1497989061f2a4bbc2bb057a13fa4bac58f0b1a1f0a4acc51d086e25624b9c79b0b161e9a129c19b04a60a6232bc4830ab90ad618b83150ac50ace15982b50cad25ae29b839b12d525be375896e92cb08b44b2497184ae159a4b7c00d0c492096412829a92db1254285856292d709a42b348f5858623d24b4c2c3086e0fea4b2c8db04ae25924b3c8710531170e46d822d0b852596438829a92c7181c419805a92c3097c13085b492bf1204237894f8e46253a4aec73d001a197a4adc1910265256616783dd1026104c0c984b30262114407683fc90c7143443145ff8a1612542b242b18b6a17fc1584957848e25124aac24708fa157a4a9c7090e2611ec4a449518e46157c2ad846b08f614f44a7c00d10f125363b4800d0cb525163aa89448c9f193c1d1494b86aa0d5c013833f001a0aea4a4c00d10d5251e27c8352928b156c2af853b0a7a121c4a1c00d0ea125060068630927f1af411786fe91ff143c0fb48a18a2e12ac20948658f7e10c437747958a0220a44864791833a1174421478f87aa15b41e6478d83b2056c082812101f213b4105820700f609fc02a802d037205223c2c26d0482084c3c482a7035a195403d87848f1306dc10b82a68f0b0764102820909d6147c110815b02651d963b2879c8f03073c20d81e50fd617da3bdc7c706be1ef23b2c35f0f311ce60ee82f68dcf00bc199806e8d8f074c0ea859e8d3b15141104697867a152404e838510c919ee2a9854f06f60e0429786188837073c0fc4417882e13b420d400f8d62003a333c6a50ccd198635a86608cbf1a2c32f465b8d26196a32cc6a10cb118de35686368c6319ec318462f8d5218ba314c6b90c51189633f86248c0b14f445042f586360bd217ec69d05f90b4634d86048573009c15c42cd86360b42158c31305620b3217ec69705f9003600682fc801f1e3c00746678f0a003a330c791001d197e39c800e8cb71d9400746598f02003a31bc78d001d18c6363800e8c5f1e2400746298f2a003a312c6e7001d18163bd800e85ef0bdc00742b98572003a15dc2bb001d0bbe177800e856f0adc00742bd857a003a2eec6050bb9172630285c885d718c417540458c62011230ec6310c5d184e32d86288baf196c2eb45c18cb617022ffc65b0c2509c633082708b63197c2d845bd8cce17fa033c63700cd16e631b862489d3196427442eb8c3a0baa033c5bd00cd01162dc80448b6316c402245b58b6a0112165c215059523e647c88fe8c2f0c5c30b4891857a2242466c35f11991fe615e87f8814f147405345138a0a1fb208cc513023116ee10b85ba91ab111c40d48a1867a23522b4c4230ad10bd615c82f484df0764137401383ae004a24fc211114101de00d8076823b007408e43a3862e127a1d0c31507450c8e18a83a0859b) (ReplayFast.packedGroup 6 0xa4a4fac899101a07824f9c4f906b927c628987a493df065425a482b818620ac02a49ed926a1bd24f5c72908621b724f4c5ab0fa9279e43887fc83fb1f24080872a83eb07f426f81f48c4717bc3f987ff0cd2188a4f2c51f025a26e4044820693c710b42d549e19176149a4eec4310b5523c611d873490c7048c478461b92661f22217c109090a186a214c52d10c5109623884850019108621084250f9210a43e54425884a10bc3e844218de21bd421086f293ab099447f49d18fd619940c781e490830bcc42049cf87120e444ae469d84e61a72181c4d7060613422cfc46b0abd061e2b381870ac503fe3e7825d0e8503f607f80fd0b3d190e28b8417082613cc1f281770c8604c24e6c213041123c60ee83e5020a23c24d7c50f135d272e0ae846d094211624e4c54708ae08a24dfc59b12870e242ab478d80161e322dcc5450a82150c4a1429386360c7c20b41a3834626fa08ac2930229144628e85b8869f14441a74499862e1262089c01d02250d2e2bf834a8f1b08543c648a78396229a365c4390d95239611b88e4938710dc4e749b58a0e2212144c51b0511206628c881892d30f744b448f588ee23d24d3c43b134d26b623a89d4931711cc4c5498988de26224aac58d12a922861f188a092931c244a449438eaa250a17ac02705e90b3601382cc92ef11cc2ac495788ea130a46fc8df10f5251622d8552809301240168083012125061c2838b0019248e3d8800d0c51246e22283fa92030b14382c4450e0922be21c89b4910311bc2ac40819206020402a482b83b2049413f82068cd70f9409184148c8f19942a940c38416030c10341cb804600941054069829601a40e54289824a0a2410344e388c219ac271462b83b618aa2dcc2cf126e20ac1a9449d8a16097c24e856489c711841ec842107e1125618f831d0ae50d3e1cc84951102191c32285b90cee138c1a7488187b2108420548618066054a42ec1db025a082a329c3950ca51fbe0ed82b880d3052c034814e8ea308fc11c87748e9f14b447146cb87ba041c15c84188d1f1b2c4a04531847614be0d08298840b22bc10243d786360c7418f851912020d720efc00d05fa077c4bb41cd888e134205cc52f08be153a04dc75101721d3437f81b707ae1d6410b8531013607340198525083e108c0a881290eb914c639985090d1e14c43b080b90e9a1d3c2c6888b0ebd1a3e3a880b90e9a1a3c28487330422026a347c68f0a4d083610b81c30362240c02a807b04191a3e29887610ea202e43a687550d1e107c211842d0eba1d7c2c681c510ba1ccc10b80330fde05442f48111024e201443d824f0bd616ec02a485d838a084401984968137140428285070a061d743ab8763025201fc49140098012026a0e6c7550d1e0d7c3ab803300fe0732298c53110c107360e6809101c2240a298c3d70eb20dfc11f875101721d3420f8423085a1d743af81c50a6219bc2f987ef838a085c0198153092e03ec1be87328a63154c2a8845b0a5a246c3b143d781721d34298858f07ad190e28b86428a631d4405c874d07ce1d543478861083e108c216875d0ebe0cbc2c881c51102274429884a1094e123c40e830907a914c63a687550d1e107c211842d0eba1d7c19785911102274423684a7103a14c41ea437b86f6270a3f3c23f03d5004610b8247036e00423a8c68d0dc107a628f81e88b9b128c0bb434b8a721e4428b834b036a09ec2e6474f8456251437f468d88622732321c4ad04f615d21ebc38d12ae1bfa05cc0b9047203ec08086e10a261d7421f8033073a1ccc0e786ff03ca10fc019839d0e6627243aa868f0bd22014293842d0ebe06ec0a68111024e21ec12e8763094a0f5c3f380550eb216143f743d7939210fc4ee89ca873b085432140078c121fac00381e4839b085403f88ab0ea102e643081cd07ae08e4216875f08461d7421886e1083e1fcc30585ef0ffe17a441987550d1e1a343a78753006602e44e489cb0ff61f9c3ac832f135a0b7c15f82cf07ea1d5c22d84d909a6162c2c28491094e1d843b180550a5a119422f856504be015c1ce47e7939217a44198805110a14a43ab885d059e0ccc48285ed0e66049c3f349cb939200cc2f488330d1e19cc39988b70246272c3ac88850eae01f405349cb865e26b41a0892f07aa0e541d6858b0ec61d8412e88ee8ce7085403d8090817310c43708033085a1d7c211875d0ce6272c05c80bd13ba06643ca89df842a125a339c4310dc200cc216875f08461d7420f82910eaa1a3c3fd89e101d2277c19985070ce60b7a4f0c32f135a208c15f84a711820fd24efc2910eb203a4199885d0a51277606e80bd0eb214a41af8757059e276e28e88209397032414f41cd84721d5434781e3039a073c39989cb083e10c4211842d0dc21d743af8215025200cc28f820b02a201ec3fd49cb89be149a430c5270a0a272a1f4c5d70b690f5e1ec875d07ae10fc43086e087af0f643ae84dd07ae0fa43ac88610dc214a41af87570a3a0b3c20c81230ea127662bf85170695218626e893287d321843af832f07d1218626e888a87d30fa43b084dd0dfe21844ebc9330dc121761af885d0ead0fa6270823913b2153c1f489d693b31374273866f0be6078c1f5852693af0f644e548618b162182081c1030d8e07924eac435066d269e25083e3126d1f9e28e84170832)))) (q (q (ReplayFast.packedGroup 6 0x283607080db00a9212e03f884a834f10f40d34a0b8a860ebc2b94a0987ba10d449b48d38216234a0cec259033a0a62503c00d0c5d28161228558892f1eb424b49fb895a0bd24d0c07f075620a2036c4cf00da1342464c1cb0f3a0b2a095c121025503a602580e8805f00bc02a43bd847203541de441189221044464805a883b112c4d042f5883a0bd420a4417894a105a324c9fb0c9208ec3a649fb93f61dd24fcc9f9140308e411686c293ff160c29c85a693f708b43b049f98e9a08cc36249f38a0a141c3db49f18456156c2ac86fd08e6273a4edc4fb02521fbc20c49cb8afe156a4a6c3911299270614181d9041d22be09487ef115d26ee1638342931b0e2c2df4963801a19624a6c00d0ccd252e283890d12521ee2163c2c712830bf4496c00d056d24a62c384a502ed243e006863692070b141ee8437135a130c3dc898906760e243f146438b0e0b3c252843b0c852066252881891fb1edc3dc832f11d523c631181e291d7129421d84ce91cf093c4ec48e3883e23ac49a48e18476187a453c54503b213fa30fc4db09be10dc1ee8157098603ec22d861e91371dcc235898c86b3008c013835887631e742bb85750762225e25480548b4f169c0bb487380460094102484f89b6137c40b484d894a1052415c2470df9208e1c8894c903b137c40ac7eb03c9200e48786da90030b3c49647fb89b6238a029c053105507ce02981f2884b014c21247f980a62502106c0530419077e02981de8103014c04047b180a6239a1a5c053069507a602981e88f5b014c3fd465580a619523c6c0530f191e96029894a801b014c006478580a61e123d0c053120501ae029806a8f3b014c47e411f80a6047a3ccc053112d0b2e02982ca8b8f014c2e3477980a6229a0dac05303691da602987f88ecb014c411475580a6207201ec0530079015602980548e7b0f7423c84c28e47200c0f147098fa608ec3b846eb91e21d2236bc54503ba23a214bc2970e011a663a886d704761b12347c8e10fb519c618c815d0d7917fe36586708ba3077432f437186e213fa2ccc4dd09be16641a14145828a078a2dcc3e30a8e272a2ccc2bf100112664bc871508f21f5a1dec4df10e60a7a18ec4db09be08ec40b431b89061c2a18cc38907221a3a149c2570525082e0ec820a852708b414d405385261eb402983190b020ef43d8405380a60c6c18e84990f3220844ed85190f4a118c3d8449980a61e741af88cf09321e8218cc2930f5a0c6418e89f086bb09142ae431f84a20a62176c52103b2226a149c35d077a1ec4149876905da0c7418f850113f2141428487a50e7a27ec2dc435d8a520ef43d882930ed20d742c4884c877b0ef424cc2ed06360c64222884e877b014c4f187a085270a4c11d872285db1744375429380a61c8c17687550a660a4c3d084610a9e0c3e33785f310290a4e18787a50e461744375831b063e10e41ee8293140e104c08881290a2e1cf43d8825d0e12237a187c89f00a50bb639182ed0f620c3c12e873d0f620ef43d2805308c7109c2d5430f8e460bb43d8852d00a61744375830f104a17fc3d283bd0e7a143c4dd88df08c2044424c87a0877b17441de86ea861f1c8c17687090e7a1ec429680530ba21bac2318461061e1e8448a8663106617fc3d28129093310e414944638a5a014c2e886eb13ee198c41985ff0f4a0ef6094829306f3107c2d5430f81921ec402987790d320c3c2318765019e035c1de83790b3212644b182988ecb0a443b2470981920a4438487658eca1e72424c66f0f5317cc3fe47658a96014c25c8319063a164c1e947098f62143c4e0876485db0c7418f88490e7a142418f831d10921cf417687fd0bd220143b242ed8e7a1c24176476590f604440298527083e109c502470980a6140428b88570f49174602985d10c9a1cf22e8c05311ee141c49487988b7309e42be449588c60e042a943d786be14921aec7650a321252029ca0106ba0c7c18c80530f52134c4ff83190f520f5c18d82d7058a24cc3d0435d86ba1c2224ac31b063a16e21aec7a91402014c18c831f09a6133c2e884950e7a0c6c18e81bf0b2a0d7400185b990421d921aec1bb0dd6145c1ae42ed863a0bb418f85b8892b27cc24a852893e70c6c18e831f0a02141428387a50f32104c03f89f2940f14144fc8a0585261e922e8ca0100a61ea418c831f099e15fc2c587b100f20c6c18e87650ba2021c1aa48ad8a4222b2501c251130125fe11c897e92530c6c18e8928928f251c20e43d78a060f5c2c287b09403107c3d485270a0a10ec3d249ff8dd606ec38449fb86360c7c27984eb083927560eb89d493b70c6c18e89da892b0c6c18e89fa80a71ea402984cb11120f5e18d831d063e140428185050a12141c3d887a50e7a1e642bc849507ae13cc101841c93e30e341e5435d8bce1e92029c9f113fe1e8421881370f520c6c029831d063e28043d885130f4a23ac149851709e613e41f2857d0262080c1ae88cb0f3128064f889ff13ba1e824ffc7a908f21c224fdc9290ec92136072884c93ef08ec0f049f18f521bac38489fb08f21e844fb89f093f71ea438486eb037627e44fd831f063227f644484d693f71ea426589fb0dd5207e40f81e093f3141428489f893f700cc2e849f98f4a04a439e48ff839e097447f45b9849e09442dc857c892b146c24a49f7887a) (ReplayFast.packedGroup 6 0x137e10484df0daf186c4da8527086210cc48187b48c3726d43db44df8412148403f883706760c7415c8357072a186c36b805d045e137c303860910661fac2b3802b0a6e079438d46d7849e095c4f2875c8c3720bc1f283e10c3516be3da87b90e7a1c2a2b5c66f0e9d12762f9860f0d561e2c3d183f084130824217c5e70ddd0fc611c83f101fb03f40ea81e487e326741f8829b085e0a7a104c5af0ad61274104805d01aa188c26ec75712ca1c92117c22f09b90826290807f06760c744de82088ad71274202856b136a179c376456b83b2148403f833b041608242b5835701ee0a041da854909fd1b1e162844105ad1b0e1af870a8c9326d4376449d893a16be2f386e2893b127404486490dba1c6c215853704ae233435f872509be148419d86070b5e0d5a324c5e70dc2259406a86ba8c871bb4311c35f00f10c9e115855b0aba0c9c37d449d893a179c36e449d83b2179c37486e50cfa022435d8625001626d437685210676188c41786f706fe127410785130a4e03b4378863f883e224a311c3e10a261bc224ec23901aa093c140827f05360154303860900ae20cc2e587eb015607940f5801709ca00ac363849d073616d230fc105029206ac2e1c1b900a903a605d80e9051d169e50987248b331e34385456f8a6e25c22b5c1d90416256c104452f8a7e2812017c021005d13f623d894e87fb11d422083fc89bf03544c0829b09bb27e438d44db8df608e435e42f5832a0bd2256c9b50f7910be0cf896087e3032c06885b481fb03f40f543bd88f21efa158c31305610d662ad855d064f11f42cb431b8a3e2172180c6dd04761bda0fec3270c921cba0b3c53f0ab1025e0c386170ac5023e0478505012e1f04451850113e614244d08744812f023c4f985050a121d1403f88a30a02025c13c83f0812f023c4f985050a121d142808097025b085403f89050fde18fc31b4097811e1414379812d0f9207f43b880970fa2137c0b387d30d32078c3f986690ff61b4a0b3c08f13e6228c28085050a121d1403f833b06ae0ebc1ac84310a7215fc2cc86d307620e441de833303321c44484890e825b023c2828771011e141404b87d113e6140419d8359058a1104388889108f20fea04bc08f0a0a1bcc0d0809703fa0ef436940978a0a14240478745114627cc280833b06b2224445386d30eba03542e1408f8a12023c4e380971422141c28086ed042a059c13c812c811f1404508890d012e1b7c1678033087e20d445082df060225741d7808e845b0ae44824167812e2844283876b0dda059c12782830eae08b40948215006610fc1ce815101f606644b3856a82cf141c04b86ed042a1404096c62b0cb1025e0b38097026e2844284812d121a1d2418d842f0e86213c3218746885f187c18dc509047e1b02096c0971422140413c842f1422025c13c821310e6141c280831b09ee15042a1820712c604b4177431b8a0e059c3dd84db0636137c04b8a111296205c30f87b48637141c04b8167142209e418d8501085f01fc1f8c9cd063b1fbc482431b8f7608fc3664167812e284428484dd09be059c18d831d085e1d0c218810103c617bc3ff83f108b620ac185442f942214e404b85830a121bf41238876863b284404b850104f201fc4e684fd11050c6e50880970b0614e4284822b13e209e4109887313fd059e50880970b0614e4283890d04f2084c43985a7048e1c2a04bca110a12141c47380970ed6059c39a409791ce284428484db09be140404b831b07561a6421784ad0e921d0c080831d03c61d1c3f984a50b0a20643348a0b0a8215444ae837706520f2a256ca110636059e1d5807f0676059a217c09711ce0c6c34c84ad0a121bf41ee850114220eac19d8795103a01f432f8609085e188c40c856f0e8e093c29746238a82150c006456f8dae15f4255809f001a1fe41ba44ad8a0228442b7831b8a0e1eec11d8a110a0e141426f88e10f6a10c4080831d03c61ee4311858508b623f204bc8e71422142428085390b02025c1d58573095612b418d802300fe1d9449c8387071e257218dc3ab0b020d54013876512720e3c3d2409791ce025c50885810a72141c26e84df0fea116c18d87b508620404391431b91ce284429c85810fea141c18d40979422142411c88e90d8214e42c08097045a08e414186c291d3141c36648e789b6137c4dc88e70eda1dbc08088e90eea1a640f187f30cd21544362c37f0d8923a647385090e6a141c3b58a110a720cec48282b90fde23a2473ca151372142426f88e70d32271c3a187410e9204040f187f30cd21fec02e48e7942a26e4508850909be285c4e387430e8204040f1805d077a1fcc06a81a10c160a6c4738746942f28542848239138e1b0250ac9b90a0e1ed408085070f66137c50a87bb0476078c3f986690ff61b3250ac1011422141c26f8a1303c61fcc30586cd01aa0ef414d81a1049e27643dc4a099106204c012812d057526e650885090a0e14044dc876b0ade1cd24dcca150a121404508856f0e821b044dc8747094a28224dcc1a1077a03ec0ab456f86760f7403f890506ae1fbc27f856f13720ae250ac50714262854481861f0f7528560d085070f66141c0ab80fb077a1b32509c2390d9922961098a0d025e2292508c5030a0e1ef44e388ba941f0ccc48549198a822462106c129041a0542320c6410a9d)) (q (ReplayFast.packedGroup 6 0x198c1be8899117e27dc20f84c107da1f0c3df88b50e1903ce12e88051066106c477807303ce1ecc1a4852881e308ec07885e90ff903c629688bf04ba201441987e511fd00ae00380090e820824019803b117e00ac3df88a908461f0c3e0870d0376199c05bc10502460532015c0330f1a00ac3e08157020e199a015c405084e0b343e1833b0fc611d448086148013001c00487350e3a1b1400485a70676001c0048735041200ac32d83f10ffa17a440288330066149c20f80b704ca1d34078814f024603dc3b88893123d03c619d810701e21dbc3218423102902de20f887b0c3604443b8814f0846041c3b7402b80120cec10480890cb623442938771083e109c211876f016e0f8441e40098012001c01580f304ba14a41af87bb0b920172079c7e100f100ae00380090d76001c004820900560cec34587490dd61b041bf80d50e9e1724337866d04c2097c30785f30c6a0a7c293841f01e61d0c1628891044e0ffa079c0d50e761cdc34480170a2601943a283c50a3a2002004c0070412002407987190d0e097435f80d5136a0a6c392860706762014419861b0e56144c39482c50fc6224448d838912bd03ce11586870d7e08bc29f86fb064e0e241c8894f08e605742978597037605d408282f88057204402e40098056002412e878300b900ae104823904561af44fc853f06b219c418c84730a5e165c0dd8175020a18c2004c0070f3600ac360852900121ec402f402b800e1e6c10486c10a5200cc004824f00be14fc2e8865f044203cc0b080ef139e156c2ae8597099a132c0a640178b6a040c0f5400992fe181c30488330fd6079400483bb005500264bf86090fd607940ea81d301aa25940f585cb0c0e20cc39b8689102e0e5c1cd80ab0152005c0044817805607923d8c2450df91e6e11c86c08f07279c4bf46a38fd61ff230bc3e110fd126e18b831500b5089e083865e8413089c39382270eda1bbc003874104ba1a8c3c1879b04121f14296849b04761ec409c866f0cf227dc48a856508960bfc1b1861901fa1fcc3058531133a185a104c2270dde179c10487c08d8b1dd4362869911e5205628e877087e308ac4fc87010a7e07741ac815b071202fa113c00707e2169c37185e70a4e1dc4218876f1386055c0768812817f088405f82268ef70f94321c1dd105d0fc61f886430ef51fee06a823d05351dee31187248daf0e641af83c28c87190c1f880070d771c6412e86bf0e5e172606a837f0b91186e46882cf0c35190e1f886dd000e0fc432189eb0a4d190e2f383fd0e550fc600383f10dae190c35d877b0ea326d43dd46d787e21b5c44286ec8daf0fc42f386d68d7726d439f43f1800e1fec1f886df06021bdc3fe86bb0fe619a43a743f18ea20fc23bdc25d04761ec409c866f122a0eec294475184ba017406a87510ef50fc634487370e761d241f886c08ff7001c3fd86df0d76204612e81cf01aa08e414d88150c111fee00387fb04ba017406a823911be0a6c30487eb06fa04ec29347fb8bce149c3a2843107fa1d0a05fc0bf01411fe629b89d5104e159a3d8c25d027219e4477479582f605fc4d281f68ef7279c14d461b80e614740fa81f9022213940158565072a12444a343fd859e147421b83dd12b20bd41fe4615871225322e4c23d1022245224ec01b003a07d209cc23b02710bd620c841301d303b42e4405f84ba095c3994007800e017c3e3849d0959017e02f8007138e1dec294405f800e1be42f387d4800f001c10a805f0d4a186c28f81290f2a0bd429380e900f6185424b87c30d9b10b43df40e981d2024217ac1290a3e1a9410a802d0d9a01ec333805505ea18aa366c31b0ccd186e02f80070f82186c10a852100fe231c333461b859a00cc3c687ed0f7d169e442876a893b0854290849c80bf001c10a85a70d26186c28f87950ed60d7c29280330d9a01ec30a849700bd186e0038771045a0b343b5835f00661e3430d46cd842a231c32d461b91721dba116c2150a4208b22d3c5a70c351856094851f08721b2c1ce45a7800e1e5431185a685eb0f9417a45a7825208542d386cd0e4a0354293841f00660e740a880fb033218523cac51f042a127603f849d118e0ae230dc9b50f2a186c29087ed0f6d1e96019878c8f2b186c29082cd000e00cc391878d858a111416e461b8f2a1e34289861a8f1b1e3400340e9841603a41024795800e08542d7878d0e4604ae0198215088a04ac45b478d842a08b603f88c704591c8e4da87b48b5f008c012804d009e21cc105828e89bf1394270872289bb091437d449d80fe1ec2104c49d0ddd001e003876d04121f0439384dd0f8a08ec293841f10ca0f740ab84c301f6116c4fb866f0be607aa26ec0070dde08243e0849d8a4e107c432843307ba255c3e144118712208a003c00704121dc4294835f138e1daa1f8c2390e9e19bc0fec60f0be60fc2003c20903fa1bcc36e80070dee0c0435d862501aa0dfc0ed89e513a2093c461400783fa1b7410486f30a3e1aec31280d50472076c4f283e512ca093c370829b105e001c19d835f0dd907f610484df0b5e07f44da8527083e10c4219805d01aa137418e849d08221caa2d7c1d9136a149c20f84310866017424e856b8e56271c392449d81aa1a6424e85af0823148403f883706760ae41ab839513322794208824f104912763e9849d0ad5) (q (ReplayFast.packedGroup 6 0x16f4303821d04360a6c1b2844d077e028c1c140018a6608c4284852703ce19bc2a7855105fe09440eb81f903ee02bc303860d0bfa087410d80b100e20d940c080eb089a02643fb82711086200405180a50baa1884000811d11ee04f41888066815f09440eb850903ee07e429982310a9e0c7c14d817b098204f403080af0fd1079e12881d70a12183c2fd8603063e0a6c0fb821b015a05ec030813d07d2079a2f0c5e102a9212e3e98803847e1b4a3c0c46109bd1d3645180068d0713d41a182f305e21ab41a84641811e2222302c30907f5173e2a48547121d109621289948b7f1f54003852d071a1f4a278c6f30d5a149c20f84310f9211e404444ef8f92108621888230e55103e25c86ad08661bcc3ef810b0ce10fde019843f029d0cfe1ee85ce83ab023c0ea411b811e0cfc1a9811b075e001a158c43d056203ca1f8c2af0552038401e439781c20aba1adc429047e19d4332874e834711741bd84951086068c1cb4351858224b216ac74d043d0a86437867083a704444594177811e141c39240a18a0e222a041c59b03a6181404187310fb20e343f087cf0fc613e4050846f09020bf2050c08f1112130a046c38d10be16fc1928343136e0d42041c38d0b021fd42ad86410106092405082fd10be16fc19284ef136e038c04682d905c2009c166840f023e15d2050c5810542037407180a102ed0a861ea83cf06621d340bbc1770d06047a0bbc4510aea13c44e44083871a16043fa86410ab608ac072898d05fa11bc22880830542085c1f88575084213bc15f86fb08b6200c0f585ef0ffe0fdc387408381ca0e3449d8581079e0eb40bb808307aa0cc41ad80910f320b5427785748c8316041c6878108e60bf2302c38d07720cf43f1860512fa1604273c4e70f9d18161c6833d0fc60bec17881d30b361fd42ad848b048a19041d389a90c0a037404f46418f9e1f64273c7e10e61074e1c6859b0b161fd40e9846b09ce0bf617e800d056e0aec1a144e78b360e342c5832f0fea11f41e583a70e2d137e47884df09ce1902233c53708cd211e07d887d02a520f619984d6906b0fb40f5479b82ae1f8c08382ba8dd717a433186eb03c50d461e580bd0f3509a61cc8350815308e412e80a8840f146c10340b384d20874059856682cf090c0b3426786f60a6414d80cb0345060e133821b03061592417c71d1057023c4994827887a209628b884c9047023c293481d8a7e156a247c2f105f6123a277c4ef071a0d0a40cc1210c2918f628d843d0c79194e281833507aa0f4c1bb8652902f049c4fd47558a2e0bd216dc637084618ba144c1c5127a039c3aa82db09ee0a2240ac0e3141a001a0a0c101028114be122852f0ab60e244c5481187420f1201ac377006a02aa403c44702160b1448e480184a2239440687fa88ef0b1c23b47f9861e22323f2c29b100e106a3f0c08f11151eb63d681bb001621aa3d9c98b12a611ac38947b1867e0ebc1ab479b86de0eda3b4c47d0e190b6e28d879d0ed1074e23d81d2806300c416d478d81f6247438842078506081a3c1c5e712dd1e061c7848707f11cde3cb87368ed316142bb8575075a225a3a6c373108d1cf611e805c8e6f1dfc34f8842856b0ad429687aa812f0e5404b40f18a5a19bc33c81e101e21592375c3ed03c102a63fe85e90fe62014419860b0936127428182990536034406587950fd1024e04980a88db30d0c362c2c112811b0629688c48d7f13d429d853d13751aee29d84ac883b078448a82ff06c61072347c335079911de23b83fa8b9309742e44671888a197e448889286bb14fc1ae45dd888e1eb444a453181ba19ca0cfc19f072d0bb6296823b011e07f4337867913ee15441bd856505fe112c30c80fd0fe6182c29882ea8207085401982ed01e6040a0c2c1d7100a17f441989d5006e15940c2844f04120e8c2ee86508c8700cc07b420983ae14dc10489d4873710e41cd420d8a3e08321d8c50f0761014e0ec80528ba3146c2e8461f887e20d2117c291045d165e29085968273023c09c420d842208321d8c2650ff1072e28d83b080a7072c02943398a420ce230dc08f0f01185e04785288c2b002c30f45d1842a2322158c4f113b504b6290812c803f007c15845cb8a72272a2d3c4f1115d165e109884a8abb10d439e454d80460af220dc08f0835132e04788f6895b0e3430a44998a32282a1fec51b13810fc628b891887770f9c24c439b87ba234a1cbc0d1053d0d66290885a864f120c3b488d2863311f4297425f89022522113c38f090e157a104c21b03cf03ac08e41d3871e155a081c2cd01ef111c42c40f38a3e22f2078c491118100ae44e854c8013121c2ae400780121cc40048777000e1d2c01587db0d1e1f1c07b80f30f9e03c43e381d3020618243f5866506fa154c0eac3ed0a4d074e38b86f904a21d8c28981618faa218c314410392fe1b62078c0f301e103de1bf86d881e71c5c35c82c5112218a40848527083e0ffa015c00900561cc2078c6110f9d022644884c28057001c004874b0eee1f1c078802b095a1b6406a86b9067600cc3fe87f30c160a7c45f8199083e22dc44a808911a21f54289889f0f9e1f64083861681e300243e38007095a1be43a585e7117e1f5421883fd0f9d00ae3bb82390db100260048727001200ac3e2876d000e1d04104823b01e21f0407985e90c0e) (ReplayFast.packedGroup 6 0xf9c0bf40938e5600143e982910e1202243e086ad0da6024c126809d049e03443a2828304fe0a043ea876500aa14b4112865306221f42068c0930522001412686d3062203443e8409d85220014049824d0da60274081874501a3057437981950f92110c0684195800a1cac1488709109200143e9872b05221c2404487c1011e1e8c3c5837b0172149c29483bf059a0d141b086270c2609c4232867a8207027404487c103b2065408186f2832b001404e8291012609340aec4ef0e5602960478527083e034204ec7d1000a0a4404983110499024e38886d30e5602243e0808f0d5a024c179809d0716089405283510a4e103c3e8847f0805029608f80e306561e3a04ec0890f820e2c341859d0c6d024e3698005052202243e086ad0b9e06540ae822501261f542c980a504ba1d140ec826f124a088c3b2890f013a0e143478054812702243e0872b011e024a112c24f0e5602243e0808f014a024e2c280930fa1029600287d30e560a44384808f0f461e2c3ea85930a5a12e429380a50c0e182441987eb0cca15941bd891503c2112c1c0883505d5029639580050fa60a443848079011e0294293415d832a00143e9872b0da60a44384808f072a0574127856d0faa164c47784b90a4e01e433c860f014b0a6c052829882bb173c356815d06e61ce4111419581121f0418887d106da0b540ca815d044a0e1407183d4832b02243e082910e56001438487d3011e1ab412780c70b8e065407183d5070a243c48487d50b7e194a0cac72b011e1ab402a819513f90b5604487c106220cbc3e8422581121f04356815d0d2e0dcc112805482bb243c0ae82d486db02243e083110fa21ab41c1832f07a60f2c3b280dd02b20db410f438381121f04395808f0d5a149c20f832f12620f4c1c2806b11f10c9e07185c486230e0c395400586221c44122853f01121f041c680050cae20743ef858113d10c463ae84b506221f5404487c10b021c4439588230fa202243e0841f0fbe10cc19386f2896b0c443ea871101121f042c0853908fa1fd2201c41f065e133a188c7110e5602243e0838d073e1f442c5847d0aae0c444d580c912c90e7e39587110707023c0494351832a12da113c08907061f020bfc4ef0de505be38880890f82163c0b78247044e0c420b7c0890f82091c297822706a2156a0b3c03300fe23ec4588a0c811302241cf410f848e14fc3c2826f14190226395810f01121f4c0b783890722243c237890081131c442a5816f01120ee4356816702fe0c244208671091105fe0b3872b011e05fc44482c5080505fe395810f811e022408787d082cf02243e8872b02ce03ec08587c908c21f7426f416782fe059a1cfc72b01121f44185c4cb0de505fe0b7839102fe05bc278822b0e561b4c11987110eba0c2c1c4890e861705bc044847302ba0c2c17d80bf09f611644f784b5043e01441b6430b8b0609cc1cf830a82ff1cac0bf877089e31cac29f84f08b4709b40ec82208a5f091c4bb452383420472210c033042e054a01ec2af055606f401e438f8456156c2af838f062105be044872b011e185c1af87b70a4e17043ef410f91161f22049c40f0a4d022604986f308420222049c6ad01261dc40b7810f04560714291841d0eb9148e087872b04661b4a20ec21707e1052e2ac83890f65043e29187d3021e1d140b780930ee2071425c841d042e1cac0e78137011e1ab41f882a9055e1d740708a0d0f3206443ea8537030a17a40f1852701f6107c0a545238da6043c3a2872b02de073c0498771038a1ab410b87110a4623943ae824107e1148e395808f0cde17cc0f1852701f6107c430416f8da605bc08787450e56024c3b885870faa16343e981cf09720dfc0a28033088e085c423418584ca0612224c08f0dd6149a0b7c0930ee216340b3c4490fa5043e049877104221cac04786ad021e09e43d08275102a00b446a82030121043e35680930ee208440e2808907ce00cc2238153112a127c50682a7021e1b9c3398054821f05bc08740898f92022404987710e5611243e984750b1a059c278c6d304661d72224c8030e55022636980890f911076123871081131104356841d08ea022220ec441058a1e3439586ad0fa60dfc114c1eb11221fcc1fd86691289024e049872b02ff08e4369409381261d14395808f136a1edc09684f10e21024e395817f13ce024a0bfc291077205fa049c7d50da6024c2bf85390e5612e44bf82510eba14bc38840938e561b4c4bf872b0fa6028c36980d5049e0dfc3ae8545039e1c4439581e50c6e17c40ee815b02e6024c11443f98afe0fe21f4c44109850efe21886430de50e8e29b8844871f121c3884383871e0e1c1888881121d0d461c3890e862314f429d890e85d314cc296875d04e61f5214ec1b70e21060615782ab04ee07ca0bfc5610e99047606a8239053d034623c8180814b15842918291000e0ee414a80cb01a2032429687c10a46107c3d186ad0d561f440528663106623bc2b2839502fe168c3198651074611241748323068a0b34197892f05ae0e141a840a5847a14b420f878b06f615442a782ff08b61c440528679030217cc3e480b90239060631b81090539047611e87a30f160bac41a872a814b14b4477841d0ac9028e3d1878b0d56019e299823104a2075c28485270a52079c33785510a9e0bfc00085f7100a))))) (q (q (q (ReplayFast.packedGroup 6 0xa74137811f0f5a0dca0c5c41f08460574036c5750ae6134403680c7023e062c253828c887b085c127861b00e609ec25284ed087700b404843f18f860fdc1f8427583920aa413a84ec886f12ac15641c984260aac15781c909550a9610b82a503e610d603d820487ef023c42b43f1904610b43df839b0e190f8602b805481e708540794307842a04a41fb41c380f601520c0c23f0e9d00f601e83f101b612d207cc1c30af502fe0c0875f086a1dcc3eb843d086e1f6422d872d001e115405f8987091212342a483e10212056c2ce85a301f2093c3a38111103e22ca05fc30706120bc421b800f068613d421d80be88ab08fc36a4435886a1154007851302dd11563e583e1001d10d60c087d90ebe1dcc4bc8503086a14fc21b84550c461ee222ac33b09fe0f9c0a780270a4d10f621b845708aa0bec05f443993da149a21ac7c312ea0e3440e41818ee61d7c21a843d0871000e001818082cf000c0b3410f8006043a01ec00300791076001841c8453000c11445178006197a288c0031029001600180048543000c15043f180060fc2278c0030ce113be00185dc8257000c09544ed800628321b6c00306d90d6e001835a8397000c0e5420d800608320f9c00303e50206001808084db000c13641e9800607a225bc0030e7112d60018654856f000c15b42bd80060af217bc00305ed12c600188b685f3000c17c42bb80060aea177c00305dd12be00187848957000c3d0406b800601aa253c0030f39047e001811e894b000c3cc42cb80060b2a250c0030b8d06d600181b4892f000c2d2443f8006224202ac00300a910f6007843b82b61c4a21cc69d086f077400744358ee61d7c12087128833000c14882ef05ee0be420bc5610a06001c20ac3b9095a0bf2018c447066600c2209c23f0ff900163cd8004881f1d540024405902e001219fc33f00090fde1fb800485630ac400244038c7a00121fec82700090f96412800487c7277c00243dd8cd60012079c0f300090e6e1cd8004816f02dc00243bf8ef6001217ac2f500090e7e4e3800486370c6c002439d941200121c7c82d00090e0e2d3800486e7283c00241a7834e00121b6c49700090d8620288a286b72294002435591d600121a8c92900090d2e30f8004841b0834002433791c60012195c5ff00090c9e2ae8004862316e4002430b90c60012179c51100090bb6441800485d31b2c00242db926e001216ac33700090b3e4d38004859b274c002429d93b20012144c9ad00090a0e1ce800484df1e44002426d869600120f4c1e9000909364b48004844f266c002422592160012111c8670009055e0ab8004814f029c002420f90260012105c8d1000904be0978004824f049c0024123824600120ffc2cf000906562538004831312ac002417f894200120b7c3e5000904a6094800482bb145c002414f8a3a001209ac43d000904ce21c8004825b10fc00241038a3e001207bc4370009034621d8004814b101409940a3880a12c204ec4050269024e20a800481131064002404f88260012026c405095d009e20287de804b1294002402387c60012010c3dd0009006620282cc801710d400240038016000c00c400b809a009c00580230042199c1af86a1067620dc1aa88d10a320ed41b485c105b6208c34340218032142401080250a4d00863438027004219fc411841f0866028a012c41f004e008416e82c501ee1aa421686b080331a2c02780930432006428d804d004a0a3c044404786be248200cc019004b1a2c1098687004e2414350809d0c2d006634580190ac216bc28180a48033006401280830d4900963458027120a26d435040198d6a0064349868702061a2c0128023008e081412782790d721a8401080230122002c072866706b618c204ec02100460d7c04880e50d49011e109868a80331a2c34386b501260a4434a869b0032002c02386b90b5e095c10a867f0c6227741764047808e009434580230d0e023c013800b01a219fc2e8821509f60814318824f013a208c20f841881a3023c01380250a4e179c47b841f0d5a105c35840938d16013c02680470bda024c0684103804e008c41b40d1804600941fe86b903b2083c13685030416029600382150cfe140c01380210a4e249c20f80a390b21ac2049c68b009a011c02785ed0016147c049824f04da07fc32d850109da002c318809d8042002c011809101921a1c11c829b0c121fac0f5852701f618fc16d40938d160226439851f000a140410a85df0cfd0016002877102de02243e080050ee203941cf87d10b22214c1bb839f0fa21cac3e98093011e1ab41a0809d0de6149c20f84310f921e34114409d81121f041c28377000a1dc41cf87d10b221cac3e9809301ca085c0e282ad05d2154433785f3013a1ff43a2409d800a1dc404487c101ca16440e28217055a1ab41448277025a1e841db832681271cac42580890f8200143b8858f071e02243e080050ee2163c04986f304561cac35682270da61f2411987110eba043c3088744812700143b88217045602243e080e5053a0aba002c0050fa21cac04e87c9014a1c42002c72b061600cc049875d000a1f4c04e87c901461d14388810b01121f0435680d1042a14c40a781530312170a068c6410e55027604487c107ce00143e980930eba1cac047809d0066028c3a2822d059a03dc3ef8526813b) (ReplayFast.packedGroup 6 0xc4c09182d0821700ac08f40e98c2e1c82041c42d10461c82015c721058a06ac0ab80f70042004417382e505c6010c020803f0a520d7c39b831305b60d2c1ce80e8802300ac00882870885004601580110f5e0a2422140118ece004401585610b2616ac0088503056a19d433286790be61eac39081ab047627dc22d857b106a1e7a015c0110f56020c3cf802b02ea1c840d5810b0f4e0cbc06882970dd20cfc11284d90f5e116c29682b50cea199427f854f13ee1d4c115841d0ecd0a5e19781ab00221eac21881010b561ebc1b9822506aa06d4250845b052e137a187c32f073607fc16786c505ad020e221802b058a110438f830f01060ac442a88f4861f0da41b7834282eb0b9c17282e30086010401f85030a0e0f4c3d7402b8056110c187832f058a11041d3871f070a020a015c011005614143cf842307b205d43228677056a1ebc221830f065e0e9c00383850106128c2bc806b12121c1a015c0110f56110c18780d1065e0e9c0038377070a020c47c82cf02fe01ac3cb84cf0af2141c22d87af0a5a00ac15a430f861e0ac41d344438f4e1c84085c2e705ca0b8c0218041007e06ac4118433085a1ba44cb815702161c1a217c0f7082b0084261440983fe0d4a1eac32f09b10f4e18a87368023004439043d18e760e7c39b43cf849a156a1e6c3a7074a02f407383cb80aa06d41e4c19509ad0f1e07283a484cf08f4133420984ca08220c1c537030502ce29b80b2862f0bc423b406d842e01b213ac21304e909a6286826881f3111c18b40e181c203e21d1c50f08cd084628783a282cf084c0b340038422000a025c04b0a21008e2c6802287730ee42ca439387720e4a1dac3b907690ece1dc83b2800f0f4c00343ad879a001a1d5c3d1000d0ea61e78006874f0f2c00343a587aa001a071c0e3000d039e073800681bb037400340df81be001a1cdc3a5000d0e1e1c38006870b0e1400340e581ca001a1c6c3c9000d0cd619a800686630cc4003432f865e001a1c5c3c7000d0dce1d6800686530ea40034325874e001a18ac3ab000d0c3e194800685630e2c003429d864a001a144c585000d0a1e2c88006849b0e3400342438b16001a0f7c581000d072e2c48006814f163c003408d82fe07ba011c57f0b161152008c08f111206ac0088023011a029c3cf408d88de130a008c0110dd2023c046811f92661e7a053c08f002224cc374408d80221ba40d58021011a055c16284c301060a24241853d067a1e9c086843308ae22fc39d408d89020932008c1ab00220e6c3834083801a0b42008c011000e06ac096808d0e76029c3b3811f0ea609440418a030d91020e0d58607100a22cc20d89b50222020a08fc011014e11543cf81ab011e222c3d3829d03960a742bf8373023d072e14387ac814f1e7c04780a70ea6072c44587a68397090c2c681c50839029e046873b0f3e06ac0968315011e222c3d3826d038a1ebc1d881110a3d02363cf81ab011a06ac0948011000e1e7c04784550a72222c44287a70f2e15fc0e5821511a9023615887e10f4d020e03980a70f2d0046008876701061e7c0d5808d02061cec36481cf061e08e441d408d87720ef41688561035602344f18972877b13d429d853d08b1023609683dd071a00cc04687f50ab6114420a833d077e09240b6c16d016d0c4e0a781ff0111004600887068357023c0d587ed0f3d06ae0d583f70f4d06ae0d583130dd10cfe0dd8706862f071428f43138886041a187c25d093506ae215882282eb0c4c18b840882b70cf417e4007800e1c9a01ec2410079001e0ad800710ca208a0adc15b02ea1f0c193870c830b040426f4175800e1bbc265872682b7001c217408b837206ac02a406d89da049404588b0800f001c3e185bd0f7e10b42dc8526800f01b4003876d0b3a1efc393808f042e1294293406d8e1a05d42dd872702ea12e43e386cf00da056c3ac8137061e1d0428781d7046e14cc2d5818508910c3e0ba87c7000e1db42d58423056105d63e3806d02b61d643e18727061e01b4367815b0eb2023c11b870d09fe1b0422d87bf0216215c19f415b8e1a001c3b681b70482199c185810502b6077434e81750f8e142c3868527113e108c1de87c2830b108c0c240078e4e001c3e1870d0fc213c43df40078e4e001c2dec70d09e3042c27843fd8d4617da003c7bf011e0a4400383f107fa199a2ddc8070f7d16e604787268b5f06ec2d245a7832602722d2c44710c1168e05785268b3b201c386457b80420fa21fec16f02460ff2252c41f084610b43e180330b0e07140a88373024e12942dd80548adb04b4179455d81c207a2106c12d00660832298c4f713990ac6094821111aa12ac1584107806613c408384b08a3f085c476400b801600841f2451d82ba00942ba44ff846a1fc213ac275095b036c0da406d80da1c9a244c0250ae501b6036870c88b312b436c43f98a76008c0bf84588657040c094832a80db1f1403683f888af05bc08181db09fd0fe63b6845707f21bbc3e1808f10ae149c1cd86cc88af091c2c6847d12aa1aec2ac428d83a208cc0f1406d8f8a0a34377806d07f3023c489406d8ed21bbc2f384b905220fe43e3897d0a72057401280d100d90fe62b08456851b1f14146870d037611f425c845712f60fe425684a30399115e1488455811e001a1f8c42310450a361f887c484df)) (q (ReplayFast.packedGroup 6 0x1c2a018c2b70062107c036839d0f7101b6385889f0252036c026c06d042a146c02680c310321962018c06d010200c206dc1db0cb10206019821501b604a4040815081b700cc00c82dc810306e4385406d8e4a01b409587b480db000c3b5806d0fc2003a036c0030ed61ef410a803300da1d5c4b288230192108c339836c80db166432c404d805a00c632c81db0ba1000e0198003006100e613b84348063127c27682150ce612c40f9889480070834282841f02ce00c4026800307ae1962001c003041a041401c404d841a059c00c82d9042a0394198829d095602041c688d70c560be417b82fc8063111c0b380030286051c20f82b705a60b0407781050062059c10680398a0a1b0c2924031841a03943398341074a0eb401c81cb076e038417d84ab00aa01340cb4003800601b421b40038006049401880da800700c40368003042a103c0f982a30869036e03d82030bd60152036c1c900d9020610a82ad0ce607ca018c20d01b60a9409284ed01020064090803102a60bbc3de4081842a01fc21d808085df085419c865882a70a9409284ed006210dc043821500f607cc0a9841f041a1414090862907ae072a018c2a5024a10e403d8055010e01cc20a8121022208341a28019056e0be417b82ef00620b644c3812b066218bc1af834e88730a9409284ed086f085420ec03301211056152812509da048406d8215082a024401680810cb11056152812100fe1962152c215054a0ece019814884030da41d940db842a00cc06d814900da080404840db806607cc06d8672881f08540a4806d005a10da1fac2b10fc502be07180dd00a9003e05787470e260fd4007882287eb1bd41fa85e701ee0d721fac08f0871003e20f83c100660a0c082800e815f02bc0e781e504721b521f9c17b058d0f0e0b78123062502be3898509015e1ee4293841f06760d7401389ed041600cc03e800f011602da1aec51702db042400740af936a1c4c28481ed0a4e0d743ec83f5078605b405787d68787107c4f682c50a2e0fcc16e40af8e26142429386af0fe619a430585e9100a02bc1e1875e88130c2c00743f5883e00cc37a89ed085610fc28b840f07e7042415c43c3801e0c2c1e0c41f020e009a1c1c7f30c1617a4402841b116601d414c829b02f60184163416d883e00cc2a5897d049a0ef41f9855b0aae003c013816c86bb26d42f48833100a1c4c284825d135e01e41a488ef04221f5c3af824d06ba1424293854b077624d4054805c86570cbc1d241c9836213b2031c063078506a60e481a886331b743d2872885d322542d3406380c60f0215fc0e5055907ae0118318831b056c37c4161811e2362099c54b026605843bb41338e2e063409980fb02021be40db8823083e10820c6c4610fb21c5c047818c82c3023c3ed871702c211843ec818d82b6149c37c841f0846063431441618fb6023c099888b0fb2040437c80fb0fb61e4c35b8823088e108c01982830e9600440b08762831b06ec01980b6826708fc0f5823f09be10c437c841f021a1f642f787f30ffe19a42a7855309c20dfc1fa832f057e00cc170410d885a1e02034c10302520434099832b0706030c0c687ad01160ba403440818a4212ac4838080870f0e1c49143ef864212f41f743ff888e0cbc17043d591f601fc0258778824f049c31d43d38486155a09ac13502520b321e8c24d0aad0a4e307860305320a4c01b80ad00c205e60bc82c687970c941724367888e071447c432383ae14dc104821d0bb60d9c30e8322856b094428481d70a66181c30485fd0cca086c1e5855110ae22fc22682ff08460ad21e5c23706f50e76405813486d7053c0ff836a8737140c477438f8942135206fc0df01ce01521b8c10b13210dbe19782de86c30cd40034355888e0f521a5c23f06fe0512086c10302190b9e17f844b0569083e0ca84d282b704dc10782e702b6107c21584330fb203a601082c5061e055c19388f50e3e03a2173c7cf0862056e0ad83610a4d056e0ad839f11961ef20adc5e7117623dc3ec820f01a222ec29384310f9e008416282e70e3e23d40ad87e2841f0d2c294835f0f7a179c29384310f9e18a40ab80ed041d0bb619d85e705d90d2e0478730867f0cbc194c28701ce037c1e5430f867a0e143f142eb8676053c0ff835301a20c3a173c2b109860e14234892285cb057424442e3883e109c20a42d7829e0cec204406785620e144ae40118022019a168c0110b45079e00881e68003004400040af802202ba0d1c0110345099e0088266802f004400b42c780221fa20fec01103f9069600881a48227004408942c3802224aa08ac011022902660088098856b00441754271802209c214bc0110b6d09d600885b2808b004402241c9802216c20d5c0110c3105d600885b4823f0b0c48d410d82520e3a085c10b088a14ec29e82c709e6047c1fd410b8a7614f4163810b01ee1114086411f8a7a14ec24084831291043629d853d0d7e0e443c1410b8a7a14ec27983fb07fe120424180e9801a0432041c2750391010e19483ac80830dbc1b8403f8662039c003402b865e0b5a008c2e705ca0b8c0218041007e004428285070a120f42008c02b0f2e2214008402b805613e439081ab02de1534105402b80561e7c07480830f4d03a600882e705ca0b8c0218041007e03a41af873702161ba422387210356) (q (ReplayFast.packedGroup 6 0x107c2118431065e1b6c01983ff013200a41bb8385122a154c362871708b6128c14484ce8053013437e80370e1e001438a88a90e260cbc11e850900521c5c47780f1072a06cc05783ac80530cbc1448029015e0caa04cc04d0dfa093c12e80bb0e2d01c635e804d0dfa00dc38780050e2a22a4389850900e20dfc04c824f04ba1c5c14487ed0a39026602686fd006e1c3c002871511521c4c1bf832f06ee08f4284829b01920cac1d68289072a1c5c47786790be61ff437d40718e16001438a823d0d02013437e80370e1e22a428481f100e20a6414d8061019602640bd819b0df60e0c459837d0bee0754323409992660b1a038c04d0dfa00dc38788a90e261424127825d0e2e24cc14486db0a3a006402540378d7a00dc09482070542051c3894037858a01c401b804d0dfa1424158894907be02641f48705122e1c4a04cc03700e20ac44a48377000a1c5411e804d0dfa142422d84690aa61c4c33785f310ae055c37d80fb06f901c601b800503860d7c38582c50b8210fc103841f0c0a0e4a01bc04d0dfa1424294830f067a00dc389835f0e1611043f1836b020e059c103403785f60bc4002804d0dfa142425c848d00e1004612d81f8800b0044002871300461bea002c0370df60044411841f084e10cc01086db098615540024037809a092437e4011809a1bf40088249006e013437e80110a1201c61718526806f004402686fd006e022c1244037802212e417882fb07120cf43f1848a8023002c37f86bd0a7e013437e80110e2e00dc4bc87b30712156c26e882b015100de02686fd00221c5c389800b0dfe1af429f855909ba208c0c880a880231c4c00586ff0a7e158400889bf01de128c00586ff0a7e0a4402686fd03720262008c00b0dfe036c26e87130a7e25e441586db0a2609ba005c219127e013437e801104a2075c2848607100a07dc41985fd00e2002c08f87170746060c01b849301d605542f185d711ee082208fc071009a1bf4008800b11521c3c01086810e06000438a825103ae1424303880503ee04440fc807302ba062c29388f70286107c36d8093023e06244a4418b82ba022c0a1c04d0dfa142429487b10e160d7c187400b80e21a04381804d0dfa0044000871504a2075c2848607100a07dc08888330bfa0a44389818b0e2e14e42bf802505ca002c3d983250932050a0c5c1d70746060c01b844f01d61782005c04d0dfa14e42bf800b004a0266387818b117d01c602686fd04a2075c0088607100a1a0438180010e2a14240fb88330a4e215c21184070e261c3c1d187170afe06e2000c50904a2075c303880503f2182433285fd0a6608c4000821d0a9e15440588071056a0d9417f809880231bec02686fd03421c5438186810022208c21185e7083e1c3c112c1070db5068602686fd0342280c35e41a1849a0ef40d087130486013437e8251079e08ac14d80c90655068611281a10db608b437d424991521c3a116c82307ee10b4002870e844f14e41e84225809a1bf410c893f063d083611f86bc840f013445f86fc840706540cb41c9872a0eb20e1c04d1221059e21586da828f10cc36d404d8df6051c38b804d0db6249c0b341b986e21104162839107121c7c4a441ab850e0d520b3c713011e059a0cfc33b01210646218842b0af61c3a0b3c6db0a4e095420f86db0bce03a41cf8142828f051c026c0030099051e0a3816681fb125407e41678db6054e265871281fb08fc1bd80fd08ba06aa0a3c147009a054c4a4858704f2059c38781910a3a179c00186da8323023c2798889062d059e02683f106a213cc201882b0db5054e2c385410b99052e158832a828f01342c3851b04f2023c2a18577064a0ebc0a1c8850e1503be3d989490722155a026c04d0e2603bc38786fb02861c541dd802306e20e441c4894907be0fa20a1c7010df6013438984db01de1c3c0a18441058a145c07d82288287013438980ef0e1e0ddc094c441058a1f8c38f843f067a0c5c4a4412583a2198c33785fd0c1e17cc0568253033e03f40ba404d809a132c37d40ef809a20ac37d405385120892026c04d0e1e04ac36d404d8db6085402681d901de040c094812d00a6081c40d871713c61c4a077c3f10df5013636d80ef0e2a0134095870e809b1bfc299870100620d1437d81d1127e023c026871704ae11244f188330e2610a42b2804b09220064113886a809b1bec04780330a4e10b42118713009a071c1f140ef8db600c44da83bd0df6085404780ef00461c4c2938857085a01a438740ef84920f3a070c5c10e15036e29c87130afe052c2e540c3825a0f0a05dc2890a3902460ff820b104203141da408b88de097a040c07f120a148419d83570fde22b41ac83d50322031c017404b888e012a036c0d107c90136094810300620d1410a85d1094e13ec1028405038500b610a8879006600b403d806c805b00cc43c802d042a024406e806c809700cc1b7402d825600c41af804b00f60854394808b00aa00b4040836d0099022e018835f0a0e012c03d852b0066049410a815101161bea040c72900620d7c28388b880db206437d404b809608544558878809700c41a28215026e012c028835f10f20c6c00c8319006613bc026c8cf0e59012e43c8215118e140428d804d05020154016804b012101360018215051e02ec20e4031845a00c40ed8121009a) (ReplayFast.packedGroup 6 0x1eb41e441cd860a0e1a0adc4e7021700a409b810b044e1cc431483f70445042e085812b0e62008c0e6412b824e01a439881ed011e2784442842301861ef2093c2a10f9d01a60ad86f90e9600c44da812b024e056c37c874b00d2095444f897c84ab1d2c0ad86f9024e04ac085806904aa07341134069842a000c034425587ee1cc2093c7cf0e6204ac0ad86f90e96023c10a8527083e10b4211822712fa00cc126832f07c60cac1d38127092d04ae39887db02561f3c099c13300b904ae0ad86f902561d2a07ec23f0fd603f2129c1b90655094604d81010519092e10b86dc84930784296856507360d8c17342478d3204f450042458676082a120c11f06a908d614e83a482a70a1c0a941d783ae07642ae41c78212071a05ac0b5074108c612d8259058d08b608b843f07f5004603a801082a300c439f409d813a0542115c6890d22000c33e422781161bd20bcc53b02f100162d7800480130024002422586ba001201ec03d000902de05b800484330c2c002410f821e0012106c3110009069e0d3800484131e2400241f3896a00120ebc4af000905ae0b5800482cb0594002416382c600120d7c1af000906b60d6800482d305a400241bd88e200120ddc485000906de236800482e305c40024105820a001208fc1bb000903360de80048117033404584090009033628283c10a4d022e04583c110461cb2045c72d0116030c06687b88117003c04580030e8d022e396875f0daa08cc0eb800f03ca17a4402821701ca022c3ec801300e61072045c08b087a047a045c1cb011603940db81f304960dcc12683a8801f1cb40078772832f065c0acc1590009081e15b89b6810f021c04782070dbe0a843f68742840f179c043c35f0e7e0cec1058087011e04a410380d101ee1d1c4458742840f0d7c39f833b041601f40a781ff011e0b7416f804f01120b140c9874300aa0ccc4458746818700cc09680c30961057e30a8004810300c4376807f01020c740af41eb8e6a00c437141d5894200120b6c00503aa05b420041d588e212144c341cd88ea0f420e3c4250009070e158899281fb199407e41c18196157a0dfc473000906ce12681b283730cbc068832882f314bc00240ad81b2090c113400183ae0944118853300020a6c18f80610372086c05681788373142430085fd0bf2198c16841b392aa00120d8c47f000906960e08004834311ac23d8416833f071c19a84d28323121c002413d83d6001209dc2450009045e23c8004820f0cbc08340d988fa001205fc38f000900b6016871881330a5c2e980d88127045c20f84310322024c49a81f1065e02643b78287065202fc074c38501da23e205fc1f1050e0caa04cc1910862024c04c87cf03e204f409d819f01d20ef43e680bf0e51067e0f88377049a1f3402e823d1132203448a40e9832210c404980990f9e07c449a813d02761ca405f80050f9a11f41e940bf839e08ec0f188711131026604989350222045c20f812907c9024e0c88433033e044408b841f01d2008428484c30342024c3ec872d039e02641158235017d024e01084c302ba024c0c48005090a261c442830e8343003c396419f822e062a074c117032210cc20f80e90fae0084261898903e20c3a074c117083e064409b81f101d1064608b81110322066e218841f0f6a0c4c0b7862e8323045c2198111133e062e193800482cf10c40ff87b482a70cbc1e34147839e0d2a084c1090009050e00682b8825305bc15e409d912a027208fc21701ca072c1564107815e001a077c24f11dd03b60df800481c311ac27e40db84820012069c37f1365033e1bf80d5107103361af86168117085c04584ed04f606c415440cb848e0012045c2ab055e09f40f94071836e0012036c3d10a7614f420b859a809b00c448286ec806f033c06b82748053120c002c08b0e2a001410686fa800b001437d400b897221f40e6400580521c5c02686fd0a12002c38a80370a4e0014380858303721c4c065843302ae21b436d403780161c540148717000a1c043878207084610b41368712801700a438b804d0dfa14242a581c3006e1c3c293842d00161c4c1af80710e1500de0e180290e2e013437e8509058a033407d8527083e00dc1bb8228806f17043f1870b09f221ac1af886d01da00dc36d806d02a5033602686fd117e107c28b402980521c54045c207083e0014380804d0dfa032c045870f085a10c438986db019a07c438583c310d503362c6824d067e0caa045c04d0dfa0b1416a808b061e0e240f880e081970014380842708461c4c387858d037102ee0a7819e8153034c06681a4805316ac014870f009a1bf40e7841f013210ac11240998042055c26180fb08b621d40f14037883e109c00c8713058a00aa014c52d009a1bf40e78509089220cc014870b067616ac20f842308621b6c10583c30a9a15b2014c54b009a1bf40f885ab00170f9c0028701083e10b421184310e261b6c14381c5065e0d54194848f06ce0caa002c00b009a1bf401b870f000a1c5435e88a90e26142401485c90e2e149c038c519083e108c21880250db60f7443540298016013437e80370e1e22a438985090fda0baa005c70b00161bfc02686fd005213d42a38549129207c415886d880531c2c02686fd006e1c3c00287150d7a22a4389823d0a1201c430386090c1e20cc3328527110a)))) (q (q (ReplayFast.packedGroup 6 0x1b4007850311161ca2009c29100da003c28180c50d4e1ca43ad809304ae14dc03c81d108c6149c4938419083e1bc40198105016e0a0c0cc87430532079c3038679100a17f400940c5852201b44f1800e80bf017c08d813d018a26d439240c58a26010606282d7029e12dc0948040827b0a44411842d027a003a08dc7230e52017c148811b104604f4013405f80be1ca43ad86d101aa259202fc5030522017c2938513126626d44f586ed023703140ff814f023507ee2898933136a0e7c376405f80be077e4da803080bf017c0d1c7190287021c03c405f80ba07c402f8503045e035414d85270c12108c3f580c30eae236c3924117801a06aa003c00d000e13541b4826d042100360068385061216ac07f81430862077a015c23f0056045c0a1c1b70095045e21886a70f0e07f200bc67d0dca005c378402b822e1b8a006c385001a1324263832f027223e2006c139061200340d184f503f607dc102400d870a0c2400681b712c500360db8309001a107c465400d801a0adc0a1802a840b050c05d81f506a5077e0db8a06834702ec0fa826a830b179c01240558492091c02a415f888e0cbc14385d8826307bc11c826681130cbc06882e0809f057427981fb03ee050c0274083810605742c6859b004a0994124823b047206d412380550112032c4d1855908d6077a044c47b065a1352041c0cb00da16344d1815f072202242ac846b018a258c0f88083139d031612280c505ad02262c6815f0722268c068806d09e613ac29d8143001a02240278193030a273c09881f1018619620c2c58d0105057e4d1859f0ab61b1427a834281c325441c88389130a03842ac414981a220f2090c77300da1dd2035c1210066057c0a4807b0ce601ac102416383ea02ec414411789961dcc08b882b0af61dba08bc45b09961dcc0b181170edd058e0b18775086206120b1c7730046058c1b8882b0edd058e3b9802307220e24208898f1136068c0bf855901a2058a062c0c504e509ee1c580bf836e02fa13cc22504c909de1128054817b0cbc1958447074e02f40b087ad11ba1b1213ac561077109ce2b083b484df1584259426d8ac20eda034c57d00d109ae2b9806884cf15dc03442658aea01a212fc57900d109661b980688397072c0344189831201a212ac28500d1092613e8068848f09ec0344243851601a211dc27300d108e613c8068844b12a40344223894601a2012c02500d108462b880688417161c03442078afe01a2101c58300d105760ae806883f7150c03441f78a8201a20fac51900d107be28d806883cb1514034405381a2014a0e6c4bf07dd02061098080838f09ac3ca40cf847a033a008c5150021024619b80908373024c3f241678856059a0d5c1c5035506ce049837c8073084c01c4135820604d20d1c46b07f1066e04589ec82c30c9403440098722002209fc1ef00d1024e11c805c803b007404888be803b0a4412388bf0316057400e81cf027e07943f9860b03360a7a00ec1cf0a12078c45f85e90862024c40281fb136a01cc3da8167106d006e00d801d02c21a220bdc5030add00de32e81f702f600da07ec52301fa18220cdc0d500b905be296850304ba1ea43378679049215420adc25d0a5a140c44c89f50976181a09cc28900d103fe18782c5065e1104363871f02860c5c27c83f481d3023c29981d10565014e197805309a6192c03440bb862a01a201dc03b0066085c3178071112900ee001803b0e8502462158091031602ca048c433086210ac048841f0ede02ec3e5832f03720a1c074832a817704dc4f580690862140c05d88850f6902ee034843101761f3429685030856107c1a2814f03fe066c07f839f022220dc33c874300e617ec46c40ff80d20cec10582f301eb05bc2a640bb886203fc3a181f1085610c43da814f03360cec05d853d025203d431740ff80d210c4281842b110a0e7c3da409180d210ac21884330a06024407f81390f96056c3e6888500d9056e03486230e52056c3ad87cb065e01a411d852d0f0e1a9c281805d03fa19bc33c81a10a9e24541bd824905ce093c2b18395075a02bc09781af02b2080a0adc0690f0e1a9c02e812584ae08ec296850303fa04940d140ff81fe04e6219842b0522062c00740ff812201a42198431026e1f2c3a180ff03e201b44f587cd0f0e140c148815b027219bc0d1c679049224520d0c3770e7a2452048c069086610c421581b30346024c12e81c7029e06843e5833b04160b5c175809100e60e541b581f5076217e43ad867707361f341df8206834310ac01081b3038e053c20f813703fe06820e3c433086210ac0e341b3886610c421581b3038f1ee40c587b4836710ac1cf41a3886210ac20f81370e7e1d0c0a781ff0042068617a8892816710cc20f8137044a27b2009c265002627540598183074608441a48407064502b6296850312e20744419844880db06cc056824305e2036403640ad848602b403481b30342068a0b1c16309a1068e1de83d0833b108c21586f0809700344b782b900950636047898282b71dbc11d87cc82670b1418781c682570e144b74053865e014a093c3cb00d1042e1bf805c811b182c334819d092a068c12d826680d30634093873100d204cc3ed40698256056c4be8137044e042c3e7806903da278420f842300660cbc1ff808d039a0e9c1d280bd015e) (ReplayFast.packedGroup 6 0x14240e58291049e08ec1248055048e1d8412881f300ae08cc2f485f1100a05cc131841b00e6058c3dd807501320cc401783c7006a01ba00ac0010396003400a86dd0fc2039411380ed000e052c027825f0752088c095404f8002072c0a5816112de0116028832a800f03940e58249000e015200ac00d00ba000432680151056072c396818501e50056218850903960a44127823b049201540f9805701ce01f411f81cf04a2026c2f485ef0a6603a440285fd0b521ffc10e821b093a22cc20d8263012a02c40758045022606a42f2814102aa00540274007866a01ac05d800680fb1cb40c28335034a02fc09e8161129d007602f81f304b201ec298813080030074000800d1116022c09c80bc80d7038c1b0404f88be0f6a01dc5070a1207aa011c025034d0006006802300021bdc0368227085a00ea000c00d00461b8c0008139044e22a405086df014e1bb2000c0010dbe029c37685070142089c293841f08460094197804f03aa135a000c67d0dca22a411380010dc222fc0f2842302ba049c10680910d8a013c017808880470034218802280a3088c12c827a809f0144083403b90461b72011c527003b05dc053818c801b00ec0068023003a01ac09f4023804600ee01d801c804700740068729011e008c442803080471d0c02e872900461f34209800d0e52008c3b787cd009e1f2c4da87b503ea0174400875b03ca1a9c3c3801d026e17c43f986350c1619a43fd811d022a093c02b80d7105201a403e82768123079412a8278809f003409d8728803b0034378801d0b5626d42f381670f6a091407a8090803b007439486f109961f2c0c280ed0bce009e10580d102920c0c027401d8e52023c00686f1110a1ed4176800d0ede1a9c3c3872900461f34378805d01fa1f2c3a18823033a0072006c09f004e1ca400686f109961f2c06f828701da023409a85aa81bf008c3e6800d0a5a1ca402e823f011e1e1c353876f0bce07f441184cb0cde19e420f893513ee24540d0837b065e116c1738563072a0eb406e80af03aa083a04fc00d0e8601ac01d800d0e8601ac39486f109961f2c14380ed011a04d445f408d865e0e141bc88f880d7008c3e6872900ba08fc04787870ede149c3d4809f02b619bc26089f6801b00340928027842a21a4035862e801b1d0c046876f0396049401381ab02be003411280df0655009e394808d024a208c20f80270ede01c428f81230c5d023639480230f9a017411f87870d4e053c04685a0829f04940a780bd848200cc00680bd07fd053e39480230f9a017411f87870d4e1f2c046c08d0fe6104a092c6f10e52132c2d087cb011e149c09281af03aa041e12c8106814f01fc0b1409f812605ba011c09f0e52029c011813b0f95029e053876f0a9600442cd8729011e053c3e5897902b2155c1c88a07044605ec08f888909a105ee2a580a70ede00440a787cb013e25e40ac859b0aae0e4450382230e52023c378817b0e8607bc132826b0486149c100819d073d05ee2f3801c829f1ca404f813b89961bc409d813f83be1d0a09dc72909961bc445f842701861c8a04fc54b014e1dbc008859b027e09341e783d1027606fc0c88a07067a05841ba83a901ba027a053c14f014e066437880030e8607c43da858d02f61f2a0ccc14f0b1a1f2c493820282ff114c22882da829f032c0a781bf0322268c503414f82f2053a0bdc89f0185053e0a78a07072207020acc53d1285053e06589a2829b06d41cb4007800e0e9209ec3ab001a135209ac42b04a5049609c8137083e0674197802509ad016e0f2825500b5035e03280d7072a042c1e2410382061dbc047817f0a4e107c21886e3059e04d43b5873503e204f2081c08f0022149c0928933029a152c0bf82cf0d3e1bb40818275036e069a0a6c08f024a24cc0088527083e05fc4da813d0cfa040e20f817f09720cbc081813d0dca1b7c000820d0dc104f619781b7023e134a081c41f011e040c09a82cd025e0834057813d13ae19bc33c817b03420722092c011012612e4353878702de1d0c09a86f100ba0494106875a827b024c25c80c50dc21ea409a873281e7097c12c81b502c20cbc26a81b70362253a027c15d004a015402780f282370e140e1410583ba21e2079c02504160992064c7d70026149a030c1e903b6198202fc23903960ab202dc1590441004e21687cd08660a8437b40118a06004c3e6852701921d8439780930d660a442188423085a1bdc007803301861eec02f805b0cf2183c2fd829b0532066403083e30e92073c00883f31165017e127825d0e920764079405b8e5e10c437b8423052210b400780c30f7600cc20f80c90ec2024c35985030a5226d4197810505360a640cc806107c61d2402d85650ace124402f84d280b7073c049853507fa140c00881f9038e0d24022864f00b5041604986070c1220143f5810509ca078c08f80fb07c605340e98748820b140c2b2856709220d2402f84d3135e067c3d687490502076408182ca81931cbc04986b30a060a4412b853703a201e42938933083e108c21686f7001e00cc06187bb06be0cbc062867902f615941a3805f092213a426983eb0332259c0f140c583a214dc12b80930525017e006839506920e9c1d684cd01920f8c0dc874880270a4402f806d001e004c06284190a06222c4118027126a086437840c58522)) (q (ReplayFast.packedGroup 6 0x13200bc0010a0600341a2882b01010056005801b000607b4002800d105608ac00b86f701060e7c00a88cd0dd9005e006805d03ae026c0e8823300020014415800303da140c1bf81810cc619b42fe85f5106618d4013818312d602041af8063002d006e002800100ba007439780cb021e00bc012872d0a6e006c00f80470e49007e000800d0676148403f890506ae0b241ca877d106225b200ec00d00061b742188005003a2334392401d80061b7410980050002140c006805d068a0cec290807f00460d5c47283950cc60c7441980ef1159006e0028001001a000c36e84310a0614941af856a802f00040028399003e05d413480770699002e002800b002e1cd40f8876b001a20bc41186e30846030a00bc00b001a20ac0008503001a1fb4000800b002e140c041801c802f001400081430002140c00687ed000a07c402e80170dee1bb41bf87f900661b8200bc001000a07c402e80c30f76051c07d8016801700140008503001a006c1af8933001a144c0054033800a0104000402f8b1a0382015c0050dae0002013c00500020e541cc82d70dd90096017800c8017002c36e40238e4a165c346401d802a149a00bc071004d001600e8005001a278c0004005806600dc1488227065e008c0368001001a1b7418080250846040c00b800503aa0374021832b075a1b1402584cd072a031c060830d015a05ac0b2821f0dc10016113803700020a4401986dd001a00942118103002e01b41808023000a017200bc3850562012a002c67d0002140c113832f083e00e4370800d08461b9400286630cde20cc00b87a9006a1b7a00bc5f3001a108c148832f0002140c29680af075a0e542b3818700a609840d8802b002e010c1f04035832a04bc01a4005801a108c20f80010a0614b448a81e101720dec1c0845b07da134c3f381950bd202bc41980048073089c00080c504ae03c201bc0330dc6089c01986dd050e03b41978001001a208c20f8423011a0f32019c227001a047c223803307fe144c05b82b6806b09fc0cb40258b560002011c22700da000400881210dee045c0a9401b80f20002005c0c30e49002616d817f0626064c1374005812e0eb2000c00d000210c4293880b02ee0e7c0c6400180ba002400d800d006a1b74000802f0476036c10484ed020a016a000c005001a000400d80350dba002c1138461002a000c0c6871900e21a141bf8291046e14cc472880f0cc619a4336835f1012214431a8725006607d406183d909c6046407d83b30222103420582c9039a2084262839501520f12005c00300e20a4410580230066111c07c85a5004a02740c98171001500d63f0822707e20092004c0090036208c1254009803600342118025002900160068009006a006c004800d000a00da013c12d0841001639786f7042e03ec0478005004d00de004872f00360174006808f006e082c01340378dee000c10b8071011e0a4401e8761051a17bc3ff888b044e00e42b4845b006603e4005844705d1009e44587d68013006c10181790196268c2cd8009129e023c2ac80370f65009601280ed004d00e601286f7038a009a011c023055212b415540238492053402a401b8072003400d8049011603641038513004500de445800c805b221c183401b80720004006801b0a26030c3a8401b807600e4000800d00920114211841f0116047c02e801b005a08f406a808b004a047c09b85090d0a013c22d845f08ca134c190852906be014401b866f0c1e16b43fd89b1007e0a7a01bc37f0a1214a41af823d138a063c138862d006e18e406983a1016a26c412d883e806f08f406a837f0c1e16b43fd829f006e0452027c23d019e013c337860f0b5a1fec4d8803f82fa0b1c11e80d506fe00de02c80aa8037015c047823d06fe022c2118025083e07b40e7803f08b6117c23283ed09a606cc19085e90be21fcc29488050c6a182c334835f003626c44e28051006d00fe400809b03ca07b4045802502ba04dc067804f0cc619bc33688050c1e18d400d87fb049e08c40348065007d00de13882c30c5a00dc4084057811e26d42948031010d0146061877e808b0114293404f86fe223a01bc295006d012601c800d1116011628285070a12030c0a8403f872a034a01dc0390002003409b803b0a4e26d421180c30ed500e6000801d001a1b740478527083e108c00a80250c9204a416d403590561cba00ec00d003a003421885e70a4e0e7c0bb401d88620634293400789961b8a000c0070b3600040e580cb079d0056006842d0335001e00080070006005400e8001000e072c03882be802b000400381cb00aa005405d803e805f026c38d401581ce005200ec001042e001a00ac2170091001e00a800103960074003874901ca07bc11c8213055a03340f981ad00c201ec01c80a503b6273200ec1cb0dbe07bc11c821301ca0072003c0150002003402e8007005e03940e5803504be0ea402282130262017c27b81f7019a06b407680a303d101163a3822300cd00d607281cb04b205840f982ad04261d1c0a5804512b900be07281cb005e1c64109805f019a07cc44f81e904b213dc098402f820208fc0864007847206344458747049206d400340158002003400a86f701ca017401781cb009e179c01a404f809e046c1d4404f82c2264c1588234806b05740fb818904c900be39780e50d66) (q (ReplayFast.packedGroup 4 0x3a002c0010016000c006808f001e001447b86f6800b0014001c007000608e41098023003a05a40b882a7010a0d6a003c003003e004c00e40038006001c0068009001d001e0058003000e00340078001002b008c01080150032132c4b7400780060016006800f00160044000801f003a042c00380fb0126006a001c005073e00340058003025200a4008802d0042009c26586248053140c00185ab110a02cc37640258052008a009c0250056057409482b905e9001601880048013004c2d540058e92002c004808f000a0322004c1f100121eea018c00d001600c43a3801d0056132c36f40318016073c00e80fb004a0aec02e823f028a0ddc15b834280030a84000402f845a0002016c133000100ae4378000805300a4000402782da0002012c1090001008e217800080430c3c000401f81ee000200ec1570001006e1148000803306f400040178882000200ac1bb000100461628000801b062c000400b8002055c084887880130004010842f01ee062c004400581fe000600580050002140c006805d002208f406a837f0e9e19b431a802b002a00c40fd4015802a00040d18004802b0004008805d0b920012005c00d002a1c741f8801500161c74006882b005a1b8a00ac00b002a006c00b8019001a108c00280010a060f5c000800d13ba) (ReplayFast.packedGroup 0 0x444f80010bce089c0088017005d0006012800300020034002800b002a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2464635 : (runProg 6 (evenMask 217) (s2464635,get4 s2464635 0) p2464635).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H4 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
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
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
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
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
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
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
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
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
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
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  intro h22 h28 h58 h60 h64 h74 h76 h100 h106 h108 h122 h188
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u73 := (R u106 (R u76 (R u74 Z470 74) 76) 106)
  have u78 := (R u106 (R u76 (R u74 Z479 74) 76) 106)
  have u66 := (R u106 (R u76 (R u74 Z481 74) 76) 106)
  have u90 := (R u106 (R u76 (R u74 Z482 74) 76) 106)
  have u12 := (R u76 Z546 76)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2464635 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1381,(R Z2592 u122 122),Z3593⟩,⟨Z538,Z1591,Z2796,(R Z3901 u22 22)⟩,⟨Z879,(R u101 Z1932 101),Z2999,(R Z4002 u22 22)⟩,⟨(R u7 Z1141 7),Z2349,Z3293,Z4088⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1495,Z2648,Z3690⟩,⟨(R (R (R Z647 u69 69) u73 73) u78 78),Z1633,Z2833,Z3924⟩,⟨Z945,Z2011,(R u121 Z3041 121),(R Z4023 u90 90)⟩,⟨Z1200,Z2404,Z3324,Z4121⟩⟩,⟨⟨(R u7 Z315 7),Z1528,(R u100 Z2685 100),Z3780⟩,⟨(R u71 Z746 71),(R u106 (R u100 Z1749 100) 106),Z2872,(R Z3963 u78 78)⟩,⟨(R Z996 u28 28),(R u106 (R u74 Z2161 74) 106),(R u121 Z3142 121),Z4043⟩,⟨Z1224,(R Z2456 u64 64),Z3425,Z4148⟩⟩,⟨⟨(R u7 Z342 7),Z1563,Z2764,Z3868⟩,⟨(R u76 Z801 76),(R (R u100 Z1870 100) u108 108),(R u57 Z2923 57),Z3983⟩,⟨Z1067,(R (R (R Z2245 u12 12) u36 36) u42 42),Z3211,Z4063⟩,⟨(R (R Z1309 u10 10) u28 28),(R u121 Z2523 121),Z3519,(R (R Z1309 u10 10) u28 28)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1390,Z2615,Z3615⟩,⟨(R u76 (R u74 Z575 74) 76),Z1597,Z2800,Z3905⟩,⟨Z897,(R u101 Z1939 101),(R u60 (R u57 Z3003 57) 60),(R Z4007 u22 22)⟩,⟨(R u71 Z1161 71),(R u106 Z2361 106),Z3300,Z4092⟩⟩,⟨⟨Z141,Z1499,Z2654,Z3727⟩,⟨(R Z675 u10 10),Z1654,Z2841,Z3928⟩,⟨Z952,Z2051,(R (R (R u60 (R (R Z3075 u28 28) u58 58) 60) u64 64) u188 188),(R Z4028 u90 90)⟩,⟨(R Z1206 u22 22),Z2412,Z3335,Z4125⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z1547 u78 78) u90 90),Z2700,Z3816⟩,⟨Z758,Z1765,Z2889,(R Z3969 u78 78)⟩,⟨Z1017,Z2177,(R u121 Z3150 121),Z4048⟩,⟨Z1228,Z2475,Z3449,Z4153⟩⟩,⟨⟨(R u71 Z366 71),Z1569,Z2780,Z3876⟩,⟨(R Z808 u78 78),(R u37 Z1885 37),(R (R u57 Z2929 57) u58 58),Z3988⟩,⟨Z1115,(R u101 Z2304 101),(R Z3235 u64 64),Z4069⟩,⟨(R (R Z1313 u10 10) u58 58),Z2542,Z3563,(R (R Z1313 u10 10) u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1425,Z2639,Z3620⟩,⟨(R (R u76 Z597 76) u108 108),Z1606,Z2806,Z3909⟩,⟨Z917,(R u37 (R u7 Z1962 7) 37),(R u57 Z3013 57),(R Z4012 u22 22)⟩,⟨(R u71 Z1172 71),(R u106 Z2372 106),Z3310,Z4100⟩⟩,⟨⟨(R u100 Z186 100),Z1504,(R u60 Z2662 60),Z3756⟩,⟨(R u7 Z716 7),(R u37 (R u1 Z1672 1) 37),Z2855,Z3932⟩,⟨Z964,(R u100 Z2055 100),(R u57 Z3111 57),(R Z4033 u90 90)⟩,⟨Z1213,Z2427,Z3382,Z4131⟩⟩,⟨⟨(R u71 Z330 71),Z1554,(R u101 Z2729 101),Z3825⟩,⟨Z772,Z1817,Z2907,(R Z3974 u78 78)⟩,⟨Z1021,Z2195,(R (R Z3181 u58 58) u64 64),Z4052⟩,⟨(R u57 Z1242 57),Z2485,Z3458,Z4158⟩⟩,⟨⟨(R u1 Z398 1),Z1582,Z2786,Z3880⟩,⟨(R u65 Z847 65),(R u101 Z1891 101),(R u121 Z2938 121),Z3993⟩,⟨Z1120,(R u101 Z2316 101),Z3257,Z4074⟩,⟨Z1358,(R Z2563 u58 58),Z3569,Z1358⟩⟩⟩,⟨⟨⟨Z88,Z1447,Z2644,Z3665⟩,⟨(R Z621 u5 5),(R (R Z1628 u28 28) u64 64),Z2815,Z3918⟩,⟨Z935,(R u101 (R u71 Z1988 71) 101),(R u121 Z3037 121),(R Z4017 u90 90)⟩,⟨Z1182,Z2388,Z3319,Z4117⟩⟩,⟨⟨(R (R (R Z298 u66 66) u69 69) u78 78),Z1512,Z2677,Z3764⟩,⟨(R u71 Z736 71),(R u101 (R u65 Z1698 65) 101),Z2859,Z3938⟩,⟨Z971,(R u57 Z2080 57),(R u121 Z3132 121),Z4037⟩,⟨Z1220,Z2435,Z3388,Z4143⟩⟩,⟨⟨(R u7 Z337 7),Z1558,Z2748,Z3841⟩,⟨(R Z783 u12 12),(R (R u100 Z1866 100) u108 108),Z2911,(R Z3979 u78 78)⟩,⟨Z1051,(R Z2220 u108 108),(R Z3206 u122 122),Z4058⟩,⟨(R u121 Z1274 121),(R u57 Z2490 57),Z3503,Z4164⟩⟩,⟨⟨(R Z515 u12 12),Z1586,Z2792,Z3886⟩,⟨Z859,(R u101 Z1899 101),(R u121 Z2942 121),Z3998⟩,⟨(R u7 Z1132 7),Z2332,Z3261,Z4082⟩,⟨(R Z1364 u28 28),Z2586,Z3575,(R Z1364 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1384,(R Z2593 u122 122),Z3596⟩,⟨(R Z545 u73 73),Z1592,Z2797,(R Z3902 u22 22)⟩,⟨Z884,(R u101 Z1934 101),(R u60 (R u57 Z3000 57) 60),(R Z4003 u22 22)⟩,⟨(R u7 Z1145 7),(R Z2351 u42 42),Z3294,Z4089⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1496,(R u60 Z2649 60),Z3716⟩,⟨Z656,Z1634,Z2834,Z3925⟩,⟨Z947,(R Z2032 u36 36),(R u60 Z3060 60),(R Z4024 u90 90)⟩,⟨Z1202,Z2408,Z3328,Z4122⟩⟩,⟨⟨(R u7 Z316 7),Z1530,Z2686,Z3784⟩,⟨(R u71 Z748 71),(R u100 Z1750 100),(R Z2884 u64 64),(R Z3964 u78 78)⟩,⟨Z1000,(R (R (R u106 Z2164 106) u108 108) u122 122),(R u121 Z3143 121),Z4044⟩,⟨Z1225,(R Z2458 u64 64),Z3427,Z4149⟩⟩,⟨⟨(R u7 Z343 7),Z1564,Z2767,Z3873⟩,⟨(R u76 Z802 76),(R u37 Z1873 37),(R u57 Z2924 57),Z3984⟩,⟨Z1104,(R u37 Z2278 37),(R Z3232 u64 64),Z4064⟩,⟨(R (R Z1310 u28 28) u58 58),(R u121 Z2525 121),Z3521,(R (R Z1310 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1391,Z2616,Z3616⟩,⟨(R u76 Z577 76),Z1598,Z2802,Z3906⟩,⟨Z903,(R u101 Z1941 101),(R u57 Z3010 57),(R Z4009 u22 22)⟩,⟨(R u71 Z1163 71),(R u106 Z2366 106),Z3304,Z4093⟩⟩,⟨⟨Z153,Z1500,(R u60 Z2656 60),Z3746⟩,⟨(R Z678 u10 10),Z1655,Z2843,Z3929⟩,⟨Z954,Z2052,(R (R u60 (R (R Z3076 u28 28) u58 58) 60) u188 188),(R Z4029 u90 90)⟩,⟨Z1209,Z2414,Z3337,Z4128⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z1551 u78 78) u90 90),(R u37 Z2703 37),Z3820⟩,⟨Z761,(R Z1787 u36 36),Z2896,(R Z3970 u78 78)⟩,⟨Z1018,Z2179,Z3158,Z4049⟩,⟨Z1232,(R Z2482 u108 108),Z3452,Z4154⟩⟩,⟨⟨(R u71 Z368 71),Z1571,Z2781,Z3877⟩,⟨(R u1 Z823 1),(R u37 (R Z1888 u5 5) 37),(R u121 Z2935 121),Z3989⟩,⟨Z1116,(R u101 Z2307 101),(R Z3236 u64 64),Z4071⟩,⟨(R (R (R Z1314 u10 10) u28 28) u58 58),Z2545,Z3564,(R (R (R Z1314 u10 10) u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u76 Z1426 76),Z2641,Z3645⟩,⟨Z599,Z1608,Z2808,Z3910⟩,⟨Z919,(R u37 (R u7 Z1971 7) 37),(R u57 Z3014 57),(R Z4013 u22 22)⟩,⟨(R u71 Z1174 71),(R Z2379 u78 78),(R Z3312 u124 124),Z4101⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),Z1506,(R u60 Z2665 60),Z3757⟩,⟨(R u7 Z720 7),(R u37 (R u1 Z1677 1) 37),Z2856,Z3935⟩,⟨Z966,(R u100 Z2056 100),(R u57 Z3112 57),Z4034⟩,⟨Z1215,Z2430,Z3384,Z4140⟩⟩,⟨⟨(R u71 Z332 71),Z1555,(R u101 Z2732 101),Z3827⟩,⟨Z773,(R u100 Z1856 100),Z2908,(R Z3975 u78 78)⟩,⟨Z1022,(R Z2217 u108 108),(R (R Z3184 u58 58) u64 64),Z4054⟩,⟨(R u57 Z1244 57),(R Z2486 u108 108),Z3472,Z4160⟩⟩,⟨⟨Z493,Z1583,Z2788,Z3881⟩,⟨(R u65 Z849 65),(R u101 Z1892 101),(R u121 Z2939 121),Z3994⟩,⟨Z1123,(R u101 Z2317 101),Z3258,Z4075⟩,⟨Z1361,(R Z2565 u58 58),Z3570,Z1361⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1469,Z2645,Z3666⟩,⟨(R Z625 u5 5),(R (R Z1629 u28 28) u64 64),Z2817,Z3919⟩,⟨Z938,(R u101 (R u71 Z1997 71) 101),(R u121 Z3038 121),(R Z4018 u90 90)⟩,⟨Z1187,Z2392,Z3320,Z4118⟩⟩,⟨⟨(R u7 Z304 7),Z1513,(R u100 Z2679 100),Z3775⟩,⟨(R u71 Z739 71),(R u101 (R u65 Z1703 65) 101),Z2860,(R Z3960 u78 78)⟩,⟨Z974,(R u121 (R u106 Z2093 106) 121),(R u121 Z3136 121),Z4039⟩,⟨Z1221,Z2436,Z3390,Z4145⟩⟩,⟨⟨(R u7 Z339 7),Z1559,Z2753,Z3854⟩,⟨(R u76 Z790 76),(R u100 Z1867 100),(R u57 Z2919 57),(R Z3980 u22 22)⟩,⟨Z1054,(R Z2221 u108 108),(R Z3207 u122 122),Z4059⟩,⟨(R u121 Z1276 121),(R u57 Z2493 57),Z3505,Z4167⟩⟩,⟨⟨(R u76 Z525 76),Z1588,Z2793,(R Z3898 u78 78)⟩,⟨Z864,(R u101 Z1901 101),(R u121 Z2943 121),(R (R Z3999 u22 22) u90 90)⟩,⟨(R u7 Z1135 7),Z2339,Z3262,Z4083⟩,⟨(R Z1365 u28 28),(R Z2588 u122 122),Z3579,(R Z1365 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z1388,Z2594,Z3613⟩,⟨(R u76 (R u74 Z573 74) 76),Z1594,Z2798,(R Z3903 u90 90)⟩,⟨Z891,(R u101 Z1936 101),(R u60 (R u57 Z3001 57) 60),(R Z4004 u22 22)⟩,⟨(R u7 Z1148 7),(R u106 Z2356 106),Z3298,Z4090⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1497,Z2651,Z3722⟩,⟨Z661,Z1641,Z2837,Z3926⟩,⟨Z948,(R u100 Z2048 100),(R (R (R u60 (R Z3073 u58 58) 60) u64 64) u188 188),(R Z4026 u90 90)⟩,⟨(R Z1203 u22 22),Z2409,Z3331,Z4123⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1535,(R u100 Z2689 100),Z3787⟩,⟨(R u71 Z749 71),(R u106 (R u100 Z1752 100) 106),(R Z2885 u64 64),(R Z3965 u78 78)⟩,⟨Z1001,Z2170,(R u121 Z3144 121),Z4045⟩,⟨Z1226,(R Z2459 u64 64),Z3443,Z4151⟩⟩,⟨⟨(R u7 Z344 7),Z1566,Z2770,Z3874⟩,⟨(R u76 Z803 76),(R u37 Z1879 37),(R u57 Z2925 57),Z3985⟩,⟨Z1105,(R u37 Z2285 37),(R Z3233 u64 64),Z4066⟩,⟨(R (R (R Z1311 u10 10) u28 28) u58 58),(R u121 Z2529 121),Z3524,(R (R (R Z1311 u10 10) u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1392,Z2618,Z3618⟩,⟨(R u76 (R u74 Z583 74) 76),Z1600,Z2803,Z3907⟩,⟨(R (R Z911 u66 66) u90 90),Z1957,(R u57 Z3011 57),(R Z4010 u22 22)⟩,⟨(R u71 Z1165 71),(R u106 Z2367 106),Z3305,Z4094⟩⟩,⟨⟨(R u76 Z184 76),Z1501,(R u60 Z2658 60),Z3752⟩,⟨(R u7 Z707 7),Z1657,Z2850,Z3930⟩,⟨Z958,Z2053,(R u57 Z3106 57),(R Z4030 u90 90)⟩,⟨Z1210,Z2418,Z3339,Z4129⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z1552 u78 78) u90 90),(R u37 Z2710 37),Z3823⟩,⟨Z762,(R Z1788 u36 36),Z2900,(R Z3972 u78 78)⟩,⟨Z1019,Z2191,(R (R Z3179 u58 58) u64 64),Z4050⟩,⟨Z1235,(R Z2483 u108 108),Z3454,Z4156⟩⟩,⟨⟨(R u71 Z370 71),Z1580,Z2783,Z3878⟩,⟨(R u65 Z840 65),(R u101 Z1889 101),(R u121 Z2936 121),Z3991⟩,⟨Z1117,(R u101 Z2311 101),Z3247,Z4072⟩,⟨Z1341,Z2554,Z3566,Z1341⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u76 Z1428 76),Z2642,Z3647⟩,⟨Z605,Z1614,Z2811,Z3913⟩,⟨Z922,(R u37 (R u7 Z1973 7) 37),(R u57 Z3015 57),(R Z4015 u22 22)⟩,⟨(R u71 Z1175 71),Z2382,(R Z3313 u124 124),Z4102⟩⟩,⟨⟨Z247,Z1507,Z2674,Z3762⟩,⟨(R u7 Z723 7),(R u37 (R u1 Z1678 1) 37),Z2857,Z3936⟩,⟨Z969,Z2057,(R u57 Z3116 57),Z4035⟩,⟨Z1217,Z2432,Z3385,Z4141⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1556,(R u101 Z2734 101),Z3830⟩,⟨Z774,(R u100 Z1857 100),Z2909,(R Z3976 u78 78)⟩,⟨(R (R Z1046 u5 5) u22 22),(R Z2218 u108 108),Z3198,Z4055⟩,⟨(R u57 Z1245 57),(R Z2487 u108 108),Z3500,Z4161⟩⟩,⟨⟨Z512,Z1584,Z2790,Z3882⟩,⟨(R u65 Z851 65),(R u101 Z1896 101),(R u121 Z2940 121),Z3995⟩,⟨Z1124,Z2325,Z3259,Z4077⟩,⟨(R Z1362 u28 28),(R Z2566 u58 58),Z3572,(R Z1362 u28 28)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1470,Z2646,Z3668⟩,⟨Z641,(R (R Z1631 u28 28) u64 64),Z2824,Z3920⟩,⟨Z940,(R u101 (R u71 Z1999 71) 101),(R u121 Z3039 121),(R Z4019 u90 90)⟩,⟨Z1191,Z2394,Z3321,Z4119⟩⟩,⟨⟨(R u7 Z305 7),Z1516,Z2680,Z3776⟩,⟨(R u71 Z740 71),(R u101 (R u65 Z1704 65) 101),Z2862,(R (R Z3961 u22 22) u78 78)⟩,⟨Z977,(R u121 (R u106 Z2096 106) 121),(R u121 Z3137 121),Z4040⟩,⟨Z1222,Z2439,Z3397,Z4146⟩⟩,⟨⟨(R u7 Z340 7),Z1560,Z2755,Z3861⟩,⟨(R u76 Z791 76),(R (R u100 Z1868 100) u108 108),(R u57 Z2920 57),(R Z3981 u90 90)⟩,⟨Z1058,Z2222,(R Z3209 u122 122),Z4060⟩,⟨(R u121 Z1279 121),(R u121 Z2516 121),Z3506,(R u121 Z1279 121)⟩⟩,⟨⟨(R u76 Z526 76),Z1589,Z2794,Z3899⟩,⟨Z866,(R u101 (R Z1904 u69 69) 101),(R u121 Z2944 121),(R Z4000 u22 22)⟩,⟨(R u7 Z1137 7),Z2343,Z3263,Z4084⟩,⟨(R Z1366 u28 28),(R Z2589 u122 122),Z3589,(R Z1366 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z1389,Z2601,Z3614⟩,⟨(R u76 (R u74 Z574 74) 76),Z1595,Z2799,(R Z3904 u90 90)⟩,⟨Z894,(R u101 Z1937 101),(R u60 (R u57 Z3002 57) 60),(R Z4006 u22 22)⟩,⟨(R u7 Z1149 7),Z2358,Z3299,Z4091⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1498,(R u60 Z2652 60),Z3726⟩,⟨(R Z673 u10 10),Z1653,Z2839,Z3927⟩,⟨Z950,(R u100 Z2049 100),(R (R (R u60 (R (R Z3074 u28 28) u58 58) 60) u64 64) u188 188),(R Z4027 u90 90)⟩,⟨(R Z1205 u22 22),Z2411,Z3333,Z4124⟩⟩,⟨⟨(R u71 Z319 71),Z1541,(R u100 Z2692 100),Z3791⟩,⟨(R u71 Z751 71),(R u106 Z1755 106),Z2886,(R Z3967 u78 78)⟩,⟨Z1009,Z2171,(R u121 Z3149 121),Z4046⟩,⟨Z1227,Z2463,Z3445,Z4152⟩⟩,⟨⟨Z360,Z1568,(R Z2776 u22 22),Z3875⟩,⟨Z804,(R u37 Z1880 37),(R u57 Z2927 57),Z3986⟩,⟨Z1106,(R u37 Z2291 37),(R Z3234 u64 64),Z4068⟩,⟨(R (R (R Z1312 u10 10) u28 28) u58 58),Z2541,Z3545,(R (R (R Z1312 u10 10) u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73),Z1393,Z2626,Z3619⟩,⟨(R u76 (R u74 Z584 74) 76),Z1603,Z2804,Z3908⟩,⟨(R (R Z915 u66 66) u90 90),Z1958,(R u57 Z3012 57),(R Z4011 u22 22)⟩,⟨(R u71 Z1169 71),Z2369,Z3306,Z4096⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z1503,Z2660,Z3755⟩,⟨(R u7 Z710 7),Z1658,Z2853,Z3931⟩,⟨Z961,(R u100 Z2054 100),(R u57 Z3110 57),(R Z4032 u90 90)⟩,⟨Z1212,Z2420,Z3341,Z4130⟩⟩,⟨⟨(R u71 Z328 71),Z1553,(R u37 Z2716 37),Z3824⟩,⟨Z768,(R u100 Z1799 100),Z2906,(R Z3973 u78 78)⟩,⟨Z1020,Z2193,(R (R Z3180 u58 58) u64 64),Z4051⟩,⟨(R u57 Z1239 57),(R Z2484 u108 108),Z3456,Z4157⟩⟩,⟨⟨Z386,Z1581,Z2784,Z3879⟩,⟨(R u65 Z843 65),(R u101 Z1890 101),(R u121 Z2937 121),Z3992⟩,⟨Z1119,(R u101 Z2313 101),Z3253,Z4073⟩,⟨Z1355,(R Z2562 u58 58),Z3568,Z1355⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u76 Z1437 76),Z2643,Z3663⟩,⟨(R Z620 u5 5),(R Z1627 u28 28),Z2813,Z3914⟩,⟨Z926,(R u37 (R u7 Z1974 7) 37),(R u121 Z3036 121),(R Z4016 u22 22)⟩,⟨Z1177,Z2385,(R Z3315 u124 124),Z4116⟩⟩,⟨⟨(R (R (R Z295 u66 66) u69 69) u78 78),Z1510,(R u100 Z2676 100),Z3763⟩,⟨(R u71 Z733 71),(R u101 (R u65 Z1692 65) 101),Z2858,Z3937⟩,⟨Z970,Z2061,(R u57 Z3118 57),Z4036⟩,⟨Z1219,Z2434,Z3386,Z4142⟩⟩,⟨⟨Z334,Z1557,(R u101 Z2736 101),Z3833⟩,⟨Z778,(R (R u100 Z1865 100) u108 108),Z2910,(R Z3978 u78 78)⟩,⟨Z1050,(R Z2219 u108 108),(R Z3205 u122 122),Z4057⟩,⟨(R u57 Z1248 57),Z2488,Z3501,Z4163⟩⟩,⟨⟨(R Z514 u12 12),Z1585,Z2791,Z3883⟩,⟨(R u65 Z853 65),(R u101 Z1898 101),(R u121 Z2941 121),Z3997⟩,⟨Z1125,Z2329,Z3260,Z4078⟩,⟨(R Z1363 u28 28),(R Z2567 u58 58),Z3574,(R Z1363 u28 28)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1494,Z2647,Z3670⟩,⟨(R (R (R Z646 u69 69) u73 73) u78 78),(R (R Z1632 u28 28) u64 64),Z2829,Z3923⟩,⟨Z944,(R u101 (R u71 Z2000 71) 101),(R u121 Z3040 121),(R Z4021 u90 90)⟩,⟨Z1199,Z2401,Z3322,Z4120⟩⟩,⟨⟨(R u7 Z306 7),Z1519,(R u100 Z2683 100),Z3778⟩,⟨(R u71 Z745 71),Z1712,Z2865,(R (R Z3962 u78 78) u90 90)⟩,⟨Z983,(R u121 Z2102 121),(R u121 Z3138 121),Z4042⟩,⟨Z1223,Z2448,Z3424,Z4147⟩⟩,⟨⟨(R u7 Z341 7),Z1562,Z2758,Z3866⟩,⟨Z794,(R (R u100 Z1869 100) u108 108),(R u57 Z2922 57),Z3982⟩,⟨Z1060,(R u60 Z2229 60),(R Z3210 u122 122),Z4061⟩,⟨(R (R Z1282 u73 73) u90 90),(R u121 Z2519 121),Z3512,(R (R Z1282 u73 73) u90 90)⟩⟩,⟨⟨(R u76 Z529 76),Z1590,Z2795,Z3900⟩,⟨Z878,(R u37 Z1913 37),(R (R u121 Z2945 121) u122 122),(R Z4001 u22 22)⟩,⟨(R u7 Z1139 7),Z2345,Z3292,Z4087⟩,⟨Z1374,(R Z2591 u122 122),Z3591,Z1374⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2464635 ok2464635)
