import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3482023) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 29140078370853) (lf 98967589650476) (lf 29140078370853) (lf 29140078370853)) (lf 46734412128261) (lf 53332555800609)) (node (node (lf 112710479093893) (lf 3506487) (lf 112710479093893) (lf 112710479093893)) (node (lf 10994736874783114616866) (lf 14362894422) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 5436448837) (lf 9076870068535266164902)) (node (node (lf 117110136283269) (lf 3539301) (lf 117110136283269) (lf 117110136283269)) (lf 106114751766673) (lf 12544200349672429617172) (lf 132507057627309)) (node (node (lf 2214846491) (lf 15033491552) (lf 2214846491) (lf 2214846491)) (lf 102816351084699) (lf 14967070931) (lf 8389615707))) (node (node (node (lf 4630683653) (lf 3178773) (lf 4630683653) (lf 4630683653)) (node (lf 125905692598437) (lf 102266661453876) (lf 125905692598437) (lf 125905692598437)) (lf 1630279) (lf 9445746396616225063072)) (node (node (lf 3288473609) (lf 3260743) (lf 3288473609) (lf 3288473609)) (node (lf 11068532859376786243596) (lf 125357748158536) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 15906480269) (lf 136904835915945)) (node (node (lf 10268893321) (lf 3482023) (lf 10268893321) (lf 10268893321)) (lf 3959840803) (lf 12617996333166656897046) (lf 1076488969238724782)) (node (node (lf 35736342749213) (lf 1245251) (lf 35736342749213) (lf 35736342749213)) (lf 139100906021037) (lf 68725987057693) (lf 208915598884972))) (node (node (node (lf 1122439) (lf 3244321) (lf 1122439) (lf 1122439)) (node (lf 6912532515) (lf 12482797626) (lf 6912532515) (lf 6912532515)) (lf 57729796874249) (lf 59930162520133)) (node (node (lf 5570207763) (lf 3391829) (lf 5570207763) (lf 5570207763)) (node (lf 7449485359) (lf 2031823) (lf 7449485359) (lf 7449485359)) (lf 12396644407632502292496) (lf 7315742819)) (node (node (lf 102815008792731) (lf 3506557) (lf 102815008792731) (lf 102815008792731)) (lf 12148170917) (lf 123709622509781) (lf 1007715)) (node (node (lf 106113677893785) (lf 102265050841116) (lf 106113677893785) (lf 106113677893785)) (lf 105015844126878) (lf 139103322218701) (lf 210014909087838))) (node (node (node (lf 110512261177481) (lf 3457325) (lf 110512261177481) (lf 110512261177481)) (node (lf 10920688686960707141640) (lf 12885549120) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 8560262138234951729288) (lf 1892455)) (node (node (lf 10182981046450943836164) (lf 3277151) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1450033) (lf 125359358771296) (lf 1450033) (lf 1450033)) (lf 14430150867) (lf 68726792429613)) (node (node (lf 10478164982626875768844) (lf 11543830572) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 12953395353) (lf 136904298930377) (lf 1728691)) (node (node (lf 2886000675) (lf 98967321215016) (lf 2886000675) (lf 2886000675)) (lf 9445602264933595480224) (lf 6376054815) (lf 1157563658807279808)))) (node (node (node (node (lf 1597573) (lf 3383707) (lf 1597573) (lf 1597573)) (node (lf 55528894308389) (lf 13087637548) (lf 55528894308389) (lf 55528894308389)) (lf 112713432342661) (lf 12986944728738600452128)) (node (node (lf 918828892453707908) (lf 3440955) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 102815948431523) (lf 15302418532) (lf 102815948431523) (lf 102815948431523)) (lf 7315628109) (lf 57731273498665)) (node (node (lf 5838659603) (lf 3457383) (lf 5838659603) (lf 5838659603)) (lf 132503030800529) (lf 117112149942421) (lf 139104127393965)) (node (node (lf 6375596055) (lf 1966087) (lf 6375596055) (lf 6375596055)) (lf 9224227824150620029082) (lf 1810525) (lf 1007675))) (node (node (node (lf 13221568645) (lf 3227927) (lf 13221568645) (lf 13221568645)) (node (lf 125906229502117) (lf 109963242962996) (lf 125906229502117) (lf 125906229502117)) (lf 98531217821735768159698950) (lf 6778806307)) (node (node (lf 82209907429036952849055752) (lf 3424585) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 130303739125925) (lf 138551887888456) (lf 130303739125925) (lf 130303739125925)) (lf 647239) (lf 132506789388457)) (node (node (lf 119307280490633) (lf 3473779) (lf 119307280490633) (lf 119307280490633)) (lf 12148170899) (lf 8191327264458147414166) (lf 132507192107185)) (node (node (lf 53328528777233) (lf 1695896) (lf 53328528777233) (lf 53328528777233)) (lf 106115557073053) (lf 68725718491165) (lf 141304224768221))) (node (node (node (lf 1122313) (lf 3326247) (lf 1122313) (lf 1122313)) (node (lf 127004935774371) (lf 13893058618) (lf 127004935774371) (lf 127004935774371)) (lf 99135754527523827993837576) (lf 13134568226422340206660)) (node (node (lf 12013707411) (lf 3539285) (lf 12013707411) (lf 12013707411)) (node (lf 11142328842871013457958) (lf 123159530176596) (lf 11142328842871013457958) (lf 11142328842871013457958)) (lf 123709085524113) (lf 7181459499)) (node (node (lf 102815008776339) (lf 3408255) (lf 102815008776339) (lf 102815008776339)) (lf 846776247694688404) (lf 123709622509769) (lf 811059)) (node (node (lf 106113677861009) (lf 109961632350236) (lf 106113677861009) (lf 106113677861009)) (lf 21475368992) (lf 121510330736797) (lf 210014909087838))) (node (node (node (lf 7379454313395251101828) (lf 3211569) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 10920940892388331929608) (lf 123158187999296) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 12175328519692063703106) (lf 61029808136231)) (node (node (lf 99516339626131) (lf 3408225) (lf 99516339626131) (lf 99516339626131)) (node (lf 26941055115281) (lf 138553498501216) (lf 26941055115281) (lf 26941055115281)) (lf 14430134419) (lf 13429788191944845393964)) (node (node (lf 86322065875085) (lf 12483354682) (lf 86322065875085) (lf 86322065875085)) (lf 105565197238424) (lf 9150593986187843240136) (lf 16577781975)) (node (node (lf 11476967587) (lf 13087604776) (lf 11476967587) (lf 11476967587)) (lf 811075) (lf 123710025162911) (lf 3195139)))) (node (node (node (node (lf 1597587) (lf 3211535) (lf 1597587) (lf 1597587)) (node (lf 55528894275589) (lf 116559775957036) (lf 55528894275589) (lf 55528894275589)) (lf 125908377247941) (lf 123709890961617)) (node (node (lf 1302673) (lf 3408193) (lf 1302673) (lf 1302673)) (node (lf 129205167022243) (lf 2031683) (lf 129205167022243) (lf 129205167022243)) (lf 14027432133) (lf 132506789404901)) (node (node (lf 118207768879251) (lf 3178861) (lf 118207768879251) (lf 118207768879251)) (lf 1466419) (lf 990910679573217428) (lf 7449960551)) (node (node (lf 10671579287) (lf 16912449543) (lf 10671579287) (lf 10671579287)) (lf 106115557187765) (lf 68725718605909) (lf 16980599003))) (node (node (node (lf 11074183301) (lf 3244315) (lf 11074183301) (lf 11074183301)) (node (lf 8412490009117514285188) (lf 117659824472116) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 8486466157489704943750) (lf 15504023779)) (node (node (lf 11879456905) (lf 3195211) (lf 11879456905) (lf 11879456905)) (node (lf 6936768500368374268044) (lf 15033172047) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 1695943) (lf 136905372803273)) (node (node (lf 14563877001) (lf 3449251) (lf 14563877001) (lf 14563877001)) (lf 1482805) (lf 9076798001593970114710) (lf 132507057660081)) (node (node (lf 10625756950164884652048) (lf 15302066276) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 139100905971885) (lf 139103322218715) (lf 141304224653533))) (node (node (node (lf 40134926016521) (lf 3457321) (lf 40134926016521) (lf 40134926016521)) (node (lf 1035923583082487942) (lf 125356808634426) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 119310502125765) (lf 13134568226422339960868)) (node (node (lf 29139004465171) (lf 3473751) (lf 29139004465171) (lf 29139004465171)) (node (lf 16040468655) (lf 16644735060) (lf 16040468655) (lf 16040468655)) (lf 8265082710607389065360) (lf 16846282987)) (node (node (lf 981886983818403986) (lf 3539327) (lf 981886983818403986) (lf 981886983818403986)) (lf 20804059158) (lf 119311441666201) (lf 2023651)) (node (node (lf 7084274890716363292816) (lf 117658213859356) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 106115691421873) (lf 8265136760400524181660) (lf 141304224686305))) (node (node (node (lf 42333143965709) (lf 3424565) (lf 42333143965709) (lf 42333143965709)) (node (lf 11879653543) (lf 16644571200) (lf 11879653543) (lf 11879653543)) (lf 1925325) (lf 13208364209916567142438)) (node (node (lf 99516339658901) (lf 3539297) (lf 99516339658901) (lf 99516339658901)) (node (lf 11215908654132681342992) (lf 138553766936676) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 51132995624981) (lf 139104127639781)) (node (node (lf 121508719763613) (lf 13422362631) (lf 121508719763613) (lf 121508719763613)) (lf 1531963) (lf 1794139) (lf 141303956185305)) (node (node (lf 12013854883) (lf 116559507521576) (lf 12013854883) (lf 12013854883)) (lf 1859779) (lf 1008928926440472734) (lf 3285391)))) (node (node (node (node (lf 2483101701) (lf 3326223) (lf 2483101701) (lf 2483101701)) (node (lf 99517413499043) (lf 126455380754476) (lf 99517413499043) (lf 99517413499043)) (lf 8412670172896167502018) (lf 8302034753247350751392)) (node (node (lf 1695903) (lf 3522881) (lf 1695903) (lf 1695903)) (node (lf 1417261) (lf 13422420040) (lf 1417261) (lf 1417261)) (lf 15906480325) (lf 136905372803303)) (node (node (lf 963857191877664902) (lf 3244399) (lf 963857191877664902) (lf 963857191877664902)) (lf 3557187603) (lf 1761367) (lf 132507192090799)) (node (node (lf 14966579351) (lf 11543969836) (lf 14966579351) (lf 14966579351)) (lf 103916399665325) (lf 68725987057749) (lf 1135045110511911098))) (node (node (node (lf 73735) (lf 3391773) (lf 73735) (lf 73735)) (node (lf 56627600613411) (lf 16107601972) (lf 56627600613411) (lf 56627600613411)) (lf 44535120453641) (lf 15504007331)) (node (node (lf 7674638256168252833928) (lf 3342667) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8707709974640019669132) (lf 15436734566) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 53331750395977) (lf 8855486620552901755048)) (node (node (lf 32437539397651) (lf 3391869) (lf 32437539397651) (lf 32437539397651)) (lf 1387137825643986964) (lf 53332287348809) (lf 8892402629997261095088)) (node (node (lf 106113677910169) (lf 16912679036) (lf 106113677910169) (lf 106113677910169)) (lf 9298023808194401632412) (lf 139103053766813) (lf 1153060609606779068))) (node (node (node (lf 92919001325701) (lf 3260715) (lf 92919001325701) (lf 92919001325701)) (node (lf 26940786663433) (lf 138550948364346) (lf 26940786663433) (lf 26940786663433)) (lf 119310502109321) (lf 1062977070778040484)) (node (node (lf 46731190509573) (lf 3227993) (lf 46731190509573) (lf 46731190509573)) (node (lf 12819226791) (lf 126458199326806) (lf 12819226791) (lf 12819226791)) (lf 6107603027) (lf 68726792478821)) (node (node (lf 51129505521685) (lf 10470088732) (lf 51129505521685) (lf 51129505521685)) (lf 16711688373) (lf 123709622493337) (lf 2056403)) (node (node (lf 1335331) (lf 16107405340) (lf 1335331) (lf 1335331)) (lf 12953559217) (lf 6510338135) (lf 141303956250817))) (node (node (node (lf 86321394720901) (lf 3359031) (lf 86321394720901) (lf 86321394720901)) (node (lf 1400875) (lf 1695811) (lf 1400875) (lf 1400875)) (lf 1925315) (lf 9076870068535266394310)) (node (node (lf 117110136316053) (lf 3375461) (lf 117110136316053) (lf 117110136316053)) (node (lf 132503030849705) (lf 2031856) (lf 132503030849705) (lf 132503030849705)) (lf 12544200349672429731908) (lf 132507057823949)) (node (node (lf 8117414157133615939724) (lf 14228185172) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 103916399648923) (lf 14967087323) (lf 1153058410315186392)) (node (node (lf 29139809902627) (lf 126455112319016) (lf 29139809902627) (lf 29139809902627)) (lf 55531042054213) (lf 53332690051105) (lf 3391749))))) (node (node (node (node (node (lf 1106053) (lf 3514795) (lf 1106053) (lf 1106053)) (node (lf 24741763391493) (lf 102266124582956) (lf 24741763391493) (lf 24741763391493)) (lf 55531042021381) (lf 53332555735073)) (node (node (lf 112711552966797) (lf 3522871) (lf 112711552966797) (lf 112711552966797)) (node (lf 10994736881380318601250) (lf 15033172035) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 6241787981) (lf 9076870067985174806694)) (node (node (lf 6641530511650192507012) (lf 3359079) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 132504104607917) (lf 121510599237843) (lf 139104127590605)) (node (node (lf 2214846487) (lf 15301640199) (lf 2214846487) (lf 2214846487)) (lf 138001260044443) (lf 16846151899) (lf 8389615675))) (node (node (node (lf 78582687194285503361908741) (lf 3195157) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 125906229469349) (lf 105565196386356) (lf 125906229469349) (lf 125906229469349)) (lf 56630687899719) (lf 1859683)) (node (node (lf 3288604689) (lf 3342663) (lf 3288604689) (lf 3288604689)) (node (lf 97318390292645) (lf 126457259802696) (lf 97318390292645) (lf 97318390292645)) (lf 8707854109071898083468) (lf 128108608430249)) (node (node (lf 14563877015) (lf 3359091) (lf 14563877015) (lf 14563877015)) (lf 3959840787) (lf 12617969311018801217558) (lf 132507192107241)) (node (node (lf 53328528793629) (lf 1597592) (lf 53328528793629) (lf 53328528793629)) (lf 139100906021021) (lf 68725718556749) (lf 208915598884956))) (node (node (node (lf 1237127) (lf 3359011) (lf 1237127) (lf 1237127)) (node (lf 6912598055) (lf 13087752250) (lf 6912598055) (lf 6912598055)) (lf 99135754527527676485877828) (lf 59930162520101)) (node (node (lf 1812127763) (lf 3424597) (lf 1812127763) (lf 1812127763)) (node (lf 3154468903) (lf 16912449615) (lf 3154468903) (lf 3154468903)) (lf 132505178579145) (lf 7315742763)) (node (node (lf 102814874558611) (lf 3539325) (lf 102814874558611) (lf 102814874558611)) (lf 12685058213) (lf 119311441764553) (lf 1007699)) (node (node (lf 123705863938201) (lf 105563585773596) (lf 123705863938201) (lf 123705863938201)) (lf 1581121) (lf 123709890863261) (lf 25636585582))) (node (node (node (lf 110512261243017) (lf 3522861) (lf 110512261243017) (lf 110512261243017)) (node (lf 10920940892388331929636) (lf 13893107776) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 8560262142083443769480) (lf 61029942616103)) (node (node (lf 86321931657363) (lf 3318163) (lf 86321931657363) (lf 86321931657363)) (node (lf 35737416622125) (lf 126458870415456) (lf 35737416622125) (lf 35737416622125)) (lf 14698586323) (lf 59930162339885)) (node (node (lf 88521223397525) (lf 12080021511) (lf 88521223397525) (lf 88521223397525)) (lf 16711688361) (lf 123709622395033) (lf 1126035161941164210)) (node (node (lf 6644097059) (lf 102265856147496) (lf 6644097059) (lf 6644097059)) (lf 565315) (lf 105784551419033653416149022) (lf 1157561459784024256)))) (node (node (node (node (lf 1204359) (lf 3178761) (lf 1204359) (lf 1204359)) (node (lf 55528088969221) (lf 109962706092076) (lf 55528088969221) (lf 55528088969221)) (lf 125908377215173) (lf 12986944728738332016672)) (node (node (lf 253969) (lf 3522875) (lf 253969) (lf 253969)) (node (lf 129204227498147) (lf 15435874371) (lf 129204227498147) (lf 129204227498147)) (lf 6241755149) (lf 57731273269289)) (node (node (lf 5838725143) (lf 3506535) (lf 5838725143) (lf 5838725143)) (lf 132504104607889) (lf 121510599237829) (lf 8855504637150434525356)) (node (node (lf 10805829783) (lf 1966215) (lf 10805829783) (lf 10805829783)) (lf 9224227824150619963546) (lf 53332555817045) (lf 8255266875))) (node (node (node (lf 10000375941) (lf 3277079) (lf 10000375941) (lf 10000375941)) (node (lf 125905692565637) (lf 12080242740) (lf 125905692565637) (lf 125905692565637)) (lf 127008023060679) (lf 7181492323)) (node (node (lf 9731940489) (lf 3457353) (lf 9731940489) (lf 9731940489)) (node (lf 103915728511141) (lf 14227767375) (lf 103915728511141) (lf 103915728511141)) (lf 778319) (lf 136904835899593)) (node (node (lf 14563877013) (lf 3506547) (lf 14563877013) (lf 14563877013)) (lf 12550824099) (lf 9076798002144061571222) (lf 141303419363561)) (node (node (lf 53330676293661) (lf 14228324436) (lf 53330676293661) (lf 53330676293661)) (lf 139101174472877) (lf 105180088500219139439820828) (lf 139105067180253))) (node (node (node (lf 22541129293829) (lf 3375401) (lf 22541129293829) (lf 22541129293829)) (node (lf 127005338443943) (lf 116560715481146) (lf 127005338443943) (lf 127005338443943)) (lf 99135754527527676485877768) (lf 13134568226422340206628)) (node (node (lf 10403111059) (lf 3359063) (lf 10403111059) (lf 10403111059)) (node (lf 11879702699) (lf 125358553464916) (lf 11879702699) (lf 11879702699)) (lf 132505178546321) (lf 16040960235)) (node (node (lf 120409073901723) (lf 3441023) (lf 120409073901723) (lf 120409073901723)) (lf 20804157478) (lf 136904298930391) (lf 679987)) (node (node (lf 123705863905425) (lf 10469629980) (lf 123705863905425) (lf 123705863905425)) (lf 175926222913568) (lf 139103053717661) (lf 141304224751857))) (node (node (node (lf 7379454317793297612932) (lf 3309873) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 10920940892388331913224) (lf 125357211287616) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 1695949) (lf 13208364209916567371846)) (node (node (lf 117108525670547) (lf 3440993) (lf 117108525670547) (lf 117108525670547)) (node (lf 35737416605713) (lf 126459138850916) (lf 35737416605713) (lf 35737416605713)) (lf 14698569875) (lf 132507057873125)) (node (node (lf 121506572230805) (lf 12885426183) (lf 121506572230805) (lf 121506572230805)) (lf 136352328220840) (lf 8265118743802991411352) (lf 136356019618006)) (node (node (lf 12013838499) (lf 109962437656616) (lf 12013838499) (lf 12013838499)) (lf 1614019) (lf 122610245099679) (lf 3227907)))) (node (node (node (node (lf 1597603) (lf 3244303) (lf 1597603) (lf 1597603)) (node (lf 88255274378863047984037892) (lf 117659287601196) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 117111747289221) (lf 141302345474265)) (node (node (lf 1433745) (lf 3440961) (lf 1433745) (lf 1433745)) (node (lf 837765199746654370) (lf 2031811) (lf 837765199746654370) (lf 837765199746654370)) (lf 14832771277) (lf 136904835916005)) (node (node (lf 118208171548823) (lf 3195245) (lf 118208171548823) (lf 118208171548823)) (lf 434227) (lf 972894631594852500) (lf 7449927727)) (node (node (lf 12819095707) (lf 16912539772) (lf 12819095707) (lf 12819095707)) (lf 106115557187757) (lf 51133398294557) (lf 16980598971))) (node (node (node (lf 13221666949) (lf 3277083) (lf 13221666949) (lf 13221666949)) (node (lf 8412526037914533249156) (lf 123157382692916) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1646665) (lf 15772459235)) (node (node (lf 14026940553) (lf 3244363) (lf 14026940553) (lf 14026940553)) (node (lf 8707709976289488486564) (lf 15301640271) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1827023) (lf 136905372803241)) (node (node (lf 7969714099905612644488) (lf 3187075) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1387137825643986964) (lf 1777753) (lf 132506789224625)) (node (node (lf 10625756967207516225552) (lf 15436284006) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 139100905971869) (lf 123709890977949) (lf 139104127525053))) (node (node (node (lf 9740061023700435124228) (lf 3522857) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1384489) (lf 126456320278586) (lf 1384489) (lf 1384489)) (lf 110514274869385) (lf 130307766132933)) (node (node (lf 46731190509587) (lf 3490135) (lf 46731190509587) (lf 46731190509587)) (node (lf 11745452199) (lf 138552693194836) (lf 11745452199) (lf 11745452199)) (lf 8855446076609906966672) (lf 16040943787)) (node (node (lf 981886983952621714) (lf 1245191) (lf 981886983952621714) (lf 981886983952621714)) (lf 170427658059798) (lf 136903762043033) (lf 2023635)) (node (node (lf 8264866511433774596240) (lf 123155772080156) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 12953575601) (lf 1826911) (lf 141304224686273))) (node (node (node (lf 24740957888517) (lf 3473717) (lf 24740957888517) (lf 24740957888517)) (node (lf 11342749833) (lf 138551351017536) (lf 11342749833) (lf 11342749833)) (lf 1794255) (lf 131407143526599)) (node (node (lf 117108525703317) (lf 3228003) (lf 117108525703317) (lf 117108525703317)) (node (lf 97318524526761) (lf 16108011622) (lf 97318524526761) (lf 97318524526761)) (lf 46734814781461) (lf 130307900350637)) (node (node (lf 6936696433977169445004) (lf 13422878792) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 1414197357163462698) (lf 6376104027) (lf 17249018089)) (node (node (lf 15235113123) (lf 117659019165736) (lf 15235113123) (lf 15235113123)) (lf 1613893) (lf 1004422578034032798) (lf 3293443)))) (node (node (node (node (lf 1409392645) (lf 3375377) (lf 1409392645) (lf 1409392645)) (node (lf 125905692565667) (lf 16107536428) (lf 125905692565667) (lf 125905692565667)) (lf 7822338331541218279556) (lf 9445746397716005191840)) (node (node (lf 1695919) (lf 3547567) (lf 1695919) (lf 1695919)) (node (lf 59926672416811) (lf 116561655005256) (lf 59926672416811) (lf 59926672416811)) (lf 13758931085) (lf 132506789404873)) (node (node (lf 963857191810515078) (lf 3285391) (lf 963857191810515078) (lf 963857191810515078)) (lf 483379) (lf 52232641470487) (lf 132507192058031)) (node (node (lf 14966841503) (lf 12080840756) (lf 14966841503) (lf 14966841503)) (lf 103916399665309) (lf 53332555767837) (lf 2072701))) (node (node (node (lf 188423) (lf 3490077) (lf 188423) (lf 188423)) (node (lf 3154452519) (lf 16644472884) (lf 3154452519) (lf 3154452519)) (lf 48933166964745) (lf 15772442787)) (node (node (lf 1204243) (lf 3457357) (lf 1204243) (lf 1204243)) (node (lf 8707709976289488437388) (lf 1966159) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 53331750395921) (lf 9150666052579047833768)) (node (node (lf 50031738724379) (lf 3416479) (lf 50031738724379) (lf 50031738724379)) (lf 1387137825643986964) (lf 53332287332425) (lf 9445818464107209818288)) (node (node (lf 123705863954585) (lf 92369446043676) (lf 123705863954585) (lf 123705863954585)) (lf 106115691405487) (lf 123709890928845) (lf 1139548160517701820))) (node (node (node (lf 110511187370117) (lf 3309867) (lf 110511187370117) (lf 110511187370117)) (node (lf 57727649128487) (lf 12885450816) (lf 57727649128487) (lf 57727649128487)) (lf 8560262142083443769540) (lf 1044961022799544484)) (node (node (lf 46732801187861) (lf 3359067) (lf 46732801187861) (lf 46732801187861)) (node (lf 16040452263) (lf 16107880534) (lf 16040452263) (lf 16040452263)) (lf 5704933395) (lf 59930565189677)) (node (node (lf 10478164982626875818004) (lf 11274616839) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 12148088985) (lf 136903762026697) (lf 2056371)) (node (node (lf 2617548835) (lf 16644276252) (lf 2617548835) (lf 2617548835)) (lf 12953559201) (lf 53332690001951) (lf 141303956119745))) (node (node (node (lf 95117487743109) (lf 3408183) (lf 95117487743109) (lf 95117487743109)) (node (lf 32438747504683) (lf 14227767363) (lf 32438747504683) (lf 32438747504683)) (lf 1925339) (lf 9076870068535266394278)) (node (node (lf 99516339626117) (lf 3391845) (lf 99516339626117) (lf 99516339626117)) (node (lf 132504104607919) (lf 16913399932) (lf 132504104607919) (lf 132504104607919)) (lf 12544200349672429731860) (lf 132507057823917)) (node (node (lf 8117414155484147122316) (lf 14362001415) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 105015911276699) (lf 14832853203) (lf 2056315)) (node (node (lf 55528088969251) (lf 16107503656) (lf 55528088969251) (lf 55528088969251)) (lf 46734143692805) (lf 53332690018385) (lf 3416479))))) (node (node (node (node (node (lf 1204357) (lf 3522821) (lf 1204357) (lf 1204357)) (node (lf 55528357437477) (lf 105564659515436) (lf 55528357437477) (lf 55528357437477)) (lf 117111747322053) (lf 12986944728738600517712)) (node (node (lf 918820095555379332) (lf 3359035) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 96218878664867) (lf 15033983072) (lf 96218878664867) (lf 96218878664867)) (lf 6241755205) (lf 1908841)) (node (node (lf 7822230218758660702340) (lf 3408231) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 132503030833297) (lf 119311307530437) (lf 139104127590573)) (node (node (lf 6375612447) (lf 15301927012) (lf 6375612447) (lf 6375612447)) (lf 7010609527555859234970) (lf 14967070875) (lf 1007723))) (node (node (node (lf 10000343173) (lf 3277077) (lf 10000343173) (lf 10000343173)) (node (lf 125905424130181) (lf 12080144436) (lf 125905424130181) (lf 125905424130181)) (lf 98530627489893313900199942) (lf 6913040483)) (node (node (lf 5436088337) (lf 3375433) (lf 5436088337) (lf 5436088337)) (node (lf 103915460059301) (lf 16107765832) (lf 103915460059301) (lf 103915460059301)) (lf 1695823) (lf 136905372803301)) (node (node (lf 10805780629) (lf 3391859) (lf 10805780629) (lf 10805780629)) (lf 12550840499) (lf 122610110881991) (lf 141303419363565)) (node (node (lf 53330676293663) (lf 13423018056) (lf 53330676293663) (lf 53330676293663)) (lf 106115557138589) (lf 51132995575837) (lf 1711436586065690716))) (node (node (node (lf 1368199) (lf 3178789) (lf 1368199) (lf 1368199)) (node (lf 88859811084653856798556166) (lf 109963645616186) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 99135164195684672269221896) (lf 59930430971941)) (node (node (lf 10134659219) (lf 3473749) (lf 10134659219) (lf 10134659219)) (node (lf 7449468971) (lf 16913129596) (lf 7449468971) (lf 7449468971)) (lf 132506252353741) (lf 7449960547)) (node (node (lf 120407060603027) (lf 3359103) (lf 120407060603027) (lf 120407060603027)) (lf 12685058197) (lf 136903762043093) (lf 1007667)) (node (node (lf 106113677893777) (lf 10469531676) (lf 106113677893777) (lf 106113677893777)) (lf 175926222913568) (lf 139103322218653) (lf 25636585566))) (node (node (node (lf 6198790635083801870468) (lf 3359023) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 89464347790445215167578120) (lf 116561118134336) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 8560262142083443753096) (lf 61029808365607)) (node (node (lf 99516071190675) (lf 3342687) (lf 99516071190675) (lf 99516071190675)) (node (lf 35737416622121) (lf 16107962464) (lf 35737416622121) (lf 35737416622121)) (lf 14295916691) (lf 68726792233005)) (node (node (lf 88521223397517) (lf 12080701492) (lf 88521223397517) (lf 88521223397517)) (lf 16711688345) (lf 136904298930329) (lf 16712130791)) (node (node (lf 87650737709102135901454371) (lf 105564391079976) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 581699) (lf 123710025195735) (lf 3162371)))) (node (node (node (node (lf 1335431) (lf 3227913) (lf 1335431) (lf 1335431)) (node (lf 29140078338053) (lf 11543371820) (lf 29140078338053) (lf 29140078338053)) (lf 117111478853765) (lf 12986944727638820388896)) (node (node (lf 385055) (lf 3350935) (lf 385055) (lf 385055)) (node (lf 129205167038635) (lf 1966147) (lf 129205167038635) (lf 129205167038635)) (lf 7315496973) (lf 57731139051561)) (node (node (lf 10256777031044682629126) (lf 3539303) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 7084346957107568115856) (lf 121510330671253) (lf 9298226494919463764140)) (node (node (lf 12819112095) (lf 2031623) (lf 12819112095) (lf 12819112095)) (lf 9224218816401005428890) (lf 68725987057755) (lf 8255135803))) (node (node (node (lf 11074117765) (lf 3326231) (lf 11074117765) (lf 11074117765)) (node (lf 125906229436549) (lf 13893009460) (lf 125906229436549) (lf 125906229436549)) (lf 7896134315035445444742) (lf 6913024035)) (node (node (lf 14026940557) (lf 3490121) (lf 14026940557) (lf 14026940557)) (node (lf 130304007577765) (lf 14228774996) (lf 130304007577765) (lf 130304007577765)) (lf 909391) (lf 136904835899561)) (node (node (lf 10805780617) (lf 3539315) (lf 10805780617) (lf 10805780617)) (lf 12550824083) (lf 9076770979996205891734) (lf 141303419363505)) (node (node (lf 53330676293649) (lf 14362542166) (lf 53330676293649) (lf 53330676293649)) (lf 139101174472861) (lf 105181121531399715726917660) (lf 139105067180221))) (node (node (node (lf 40133315338245) (lf 3408169) (lf 40133315338245) (lf 40133315338245)) (node (lf 127005338427555) (lf 117660227125306) (lf 127005338427555) (lf 127005338427555)) (lf 99135754527527676485861384) (lf 13134550210374361710628)) (node (node (lf 7748434236364146507923) (lf 3408215) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879702695) (lf 126458065109076) (lf 11879702695) (lf 11879702695)) (lf 132506252353681) (lf 15906726115)) (node (node (lf 120409073868947) (lf 3473791) (lf 120409073868947) (lf 120409073868947)) (lf 20804157462) (lf 123709622509721) (lf 1666398938913718322)) (node (node (lf 123708011454617) (lf 13892812828) (lf 123708011454617) (lf 123708011454617)) (lf 175926222913568) (lf 139103053652125) (lf 141304224751841))) (node (node (node (lf 1155085) (lf 3375413) (lf 1155085) (lf 1155085)) (node (lf 97318121824421) (lf 126456722931776) (lf 97318121824421) (lf 97318121824421)) (lf 1679555) (lf 13208364209916567371814)) (node (node (lf 117110136283283) (lf 3490145) (lf 117110136283283) (lf 117110136283283)) (node (lf 35737416572945) (lf 16107995236) (lf 35737416572945) (lf 35737416572945)) (lf 1744981) (lf 139104396091627)) (node (node (lf 121506572230797) (lf 12886007872) (lf 121506572230797) (lf 121506572230797)) (lf 136351522816152) (lf 9150593986187843240088) (lf 17249018103)) (node (node (lf 15235063971) (lf 11274936360) (lf 15235063971) (lf 15235063971)) (lf 1630403) (lf 1008928926708973774) (lf 3252619)))) (node (node (node (node (lf 873787397950718084) (lf 3260687) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 95119098552483) (lf 123156845821996) (lf 95119098552483) (lf 95119098552483)) (lf 125907840311429) (lf 141302345474257)) (node (node (lf 1695889) (lf 3473729) (lf 1695889) (lf 1695889)) (node (lf 1053937981860438178) (lf 16912449603) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 15906513101) (lf 128108608659657)) (node (node (lf 118208171532435) (lf 3309933) (lf 118208171532435) (lf 118208171532435)) (lf 3959857203) (lf 990909030104334484) (lf 13503516619794991923246)) (node (node (lf 14966579355) (lf 10470227996) (lf 14966579355) (lf 14966579355)) (lf 106115557187741) (lf 68725718605853) (lf 16846250171))) (node (node (node (lf 13221798021) (lf 3293467) (lf 13221798021) (lf 13221798021)) (node (lf 1368103) (lf 125356405981236) (lf 1368103) (lf 1368103)) (lf 44535120453701) (lf 15369789603)) (node (node (lf 11879587985) (lf 3260747) (lf 11879587985) (lf 11879587985)) (node (lf 8707655931444491223180) (lf 15302516836) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 1958095) (lf 132506789159081)) (node (node (lf 1269787) (lf 3219847) (lf 1269787) (lf 1269787)) (lf 169328347856932) (lf 53332287348821) (lf 9445818464107210014928)) (node (node (lf 88521357631641) (lf 1966232) (lf 88521357631641) (lf 88521357631641)) (lf 139100905906333) (lf 139103053766869) (lf 1153060609606910172))) (node (node (node (lf 9740205138888510980100) (lf 3195179) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 26940786663461) (lf 16107651130) (lf 26940786663461) (lf 26940786663461)) (lf 119311039013063) (lf 130307766132901)) (node (node (lf 46732801122323) (lf 3539287) (lf 46732801122323) (lf 46732801122323)) (node (lf 12819226795) (lf 123159664394326) (lf 12819226795) (lf 12819226795)) (lf 1728595) (lf 9224444023324234498218)) (node (node (lf 1286173) (lf 1245319) (lf 1286173) (lf 1286173)) (lf 12953493673) (lf 123709622493385) (lf 2023603)) (node (node (lf 8265006124671624773784) (lf 125354795368476) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 12953575585) (lf 53332690034775) (lf 141304224555201))) (node (node (node (lf 42333143932933) (lf 3506485) (lf 42333143932933) (lf 42333143932933)) (node (lf 15637749925) (lf 13422362691) (lf 15637749925) (lf 15637749925)) (lf 1925327) (lf 135805726941383)) (node (node (lf 99516071190661) (lf 3260771) (lf 99516071190661) (lf 99516071190661)) (node (lf 106114751783085) (lf 16644882534) (lf 106114751783085) (lf 106114751783085)) (lf 51133264076821) (lf 139104127639725)) (node (node (lf 8117288054694580748428) (lf 1695879) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1414197357163462682) (lf 6376087579) (lf 17249018073)) (node (node (lf 8338730055520019054755) (lf 123156577386536) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 46734412161093) (lf 1843297) (lf 3326211)))) (node (node (node (node (lf 4630618117) (lf 3457297) (lf 4630618117) (lf 4630618117)) (node (lf 125906229436579) (lf 16644407340) (lf 125906229436579) (lf 125906229436579)) (lf 8412634141899923931268) (lf 9445746397716005126304)) (node (node (lf 927837191354318982) (lf 3211591) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11068262641749675245580) (lf 117661166649416) (lf 11068262641749675245580) (lf 11068262641749675245580)) (lf 15906611405) (lf 132506789404841)) (node (node (lf 10268893333) (lf 3309935) (lf 10268893333) (lf 10268893333)) (lf 417827) (lf 52232641372183) (lf 1080995317913796814)) (node (node (lf 8191210140627843104918) (lf 12483493946) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139100906021045) (lf 68725987057741) (lf 68727732019293))) (node (node (node (lf 319495) (lf 3522845) (lf 319495) (lf 319495)) (node (lf 6912548903) (lf 138550545711156) (lf 6912548903) (lf 6912548903)) (lf 57729796874309) (lf 1876069)) (node (node (lf 1543675923) (lf 3178833) (lf 1543675923) (lf 1543675923)) (node (lf 3288719403) (lf 1966287) (lf 3288719403) (lf 3288719403)) (lf 53331750363153) (lf 1925227)) (node (node (lf 10404368998033204142098) (lf 3441021) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 169328347742228) (lf 1549287205854937160) (lf 9445818464106941382832)) (node (node (lf 123708011454623) (lf 94568469331996) (lf 123708011454623) (lf 123708011454623)) (lf 106115691405471) (lf 139103322218709) (lf 1153060608667254972))) (node (node (node (lf 92919001391241) (lf 3326251) (lf 92919001391241) (lf 92919001391241)) (node (lf 57727112241161) (lf 13087801408) (lf 57727112241161) (lf 57727112241161)) (lf 7969930299079227113608) (lf 1062975421309026468)) (node (node (lf 46732801122309) (lf 3277149) (lf 46732801122309) (lf 46732801122309)) (node (lf 16040583343) (lf 16644751446) (lf 16040583343) (lf 16040583343)) (lf 6107619411) (lf 68726792478765)) (node (node (lf 10478164982626875817996) (lf 11275395112) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 16711590057) (lf 119311307448473) (lf 1859795)) (node (node (lf 2885984291) (lf 138548935098396) (lf 2885984291) (lf 2885984291)) (lf 106115557105825) (lf 6510338079) (lf 141303419248833))) (node (node (node (lf 95118293082253) (lf 3424567) (lf 95118293082253) (lf 95118293082253)) (node (lf 32438613270563) (lf 14228676692) (lf 32438613270563) (lf 32438613270563)) (lf 1053962173398220994) (lf 8781695141208057757862)) (node (node (lf 117108525670533) (lf 3424613) (lf 117108525670533) (lf 117108525670533)) (node (lf 97318390276241) (lf 16913465468) (lf 97318390276241) (lf 97318390276241)) (lf 12544182333624451366932) (lf 139104396091597)) (node (node (lf 8117414157133615890572) (lf 14362402902) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 105015911211163) (lf 16846135515) (lf 1024123)) (node (node (lf 29140078338083) (lf 16644374568) (lf 29140078338083) (lf 29140078338083)) (lf 55530236715013) (lf 53332690018337) (lf 3449251))))) (node (node (node (node (node (lf 1335429) (lf 3547567) (lf 1335429) (lf 1335429)) (node (lf 29139809902597) (lf 11543273516) (lf 29139809902597) (lf 29139809902597)) (lf 125907840344261) (lf 12986944728738600517664)) (node (node (lf 918828891648401540) (lf 3391803) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 102816082665643) (lf 15301640259) (lf 102816082665643) (lf 102816082665643)) (lf 7315497029) (lf 57731273498697)) (node (node (lf 1237015) (lf 3424615) (lf 1237015) (lf 1237015)) (lf 132504104607913) (lf 121510330785989) (lf 130307497500845)) (node (node (lf 2080595991) (lf 15435874311) (lf 2080595991) (lf 2080595991)) (lf 9224227824150620029098) (lf 9224371956933029675162) (lf 1007707))) (node (node (node (lf 11074084997) (lf 3211543) (lf 11074084997) (lf 11074084997)) (node (lf 99517413499013) (lf 13087703092) (lf 99517413499013) (lf 99517413499013)) (lf 98531217785703672605851654) (lf 7181475939)) (node (node (lf 5436219409) (lf 3408201) (lf 5436219409) (lf 5436219409)) (node (lf 95119232770189) (lf 16644636744) (lf 95119232770189) (lf 95119232770189)) (lf 663631) (lf 132506789388489)) (node (node (lf 10268876937) (lf 3424627) (lf 10268876937) (lf 10268876937)) (lf 12148170915) (lf 9076798002144061571270) (lf 132507192107217)) (node (node (lf 35736342732817) (lf 1245263) (lf 35736342732817) (lf 35736342732817)) (lf 139101174472885) (lf 68725718556701) (lf 208915598770268))) (node (node (node (lf 1630343) (lf 3309863) (lf 1630343) (lf 1630343)) (node (lf 96218610196643) (lf 12482895930) (lf 96218610196643) (lf 96218610196643)) (lf 99135754491495030974873608) (lf 59930162274341)) (node (node (lf 10403094675) (lf 3490133) (lf 10403094675) (lf 10403094675)) (node (lf 7449468967) (lf 117661971955796) (lf 7449468967) (lf 7449468967)) (lf 132506252353737) (lf 7449960491)) (node (node (lf 120409073885339) (lf 3383707) (lf 120409073885339) (lf 120409073885339)) (lf 12148056213) (lf 119311441764505) (lf 811091)) (node (node (lf 123708011454621) (lf 13087506460) (lf 123708011454621) (lf 123708011454621)) (lf 21475369008) (lf 139103053717709) (lf 25636487262))) (node (node (node (lf 7379382255801213173892) (lf 3178801) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 10920940888539839889416) (lf 117660629778496) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 876635) (lf 56631493189671)) (node (node (lf 117108257235091) (lf 3375457) (lf 117108257235091) (lf 117108257235091)) (node (lf 35737416605737) (lf 16644833376) (lf 35737416605737) (lf 35737416605737)) (lf 14698602707) (lf 13429720636300764741676)) (node (node (lf 121506840682651) (lf 12482723847) (lf 121506840682651) (lf 121506840682651)) (lf 16711491737) (lf 136903761928345) (lf 16712130775)) (node (node (lf 11208532131) (lf 11274838056) (lf 11208532131) (lf 11208532131)) (lf 680003) (lf 123710025195679) (lf 3187075)))) (node (node (node (node (lf 1335443) (lf 3162383) (lf 1335443) (lf 1335443)) (node (lf 55528894341157) (lf 13892943916) (lf 55528894341157) (lf 55528894341157)) (lf 125907571875973) (lf 123710025212113)) (node (node (lf 9961593105864873607174) (lf 3375425) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129205167055019) (lf 1966275) (lf 129205167055019) (lf 129205167055019)) (lf 100344827939109294114897932) (lf 1621353597059760200)) (node (node (lf 87421443301523) (lf 3228009) (lf 87421443301523) (lf 87421443301523)) (lf 8855301943827497287824) (lf 990910679573217476) (lf 1957999)) (node (node (lf 14966595743) (lf 2031751) (lf 14966595743) (lf 14966595743)) (lf 9224227823600260169882) (lf 53332555816989) (lf 16980599019))) (node (node (node (lf 13221601413) (lf 3195163) (lf 13221601413) (lf 13221601413)) (node (lf 6641602578041397330052) (lf 116560312827956) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 8486430125394151096454) (lf 106993846205060452603936802)) (node (node (lf 10805715081) (lf 3162443) (lf 10805715081) (lf 10805715081)) (node (lf 130303739076749) (lf 14362001487) (lf 130303739076749) (lf 130303739076749)) (lf 1712335) (lf 128108474212521)) (node (node (lf 14563942553) (lf 3252619) (lf 14563942553) (lf 14563942553)) (lf 837768498751226002) (lf 9076798002144061472918) (lf 141303419347121)) (node (node (lf 10625612834976808796176) (lf 15033630816) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 103915996946589) (lf 123709890978005) (lf 139105067049149))) (node (node (node (lf 40134925950981) (lf 3424553) (lf 40134925950981) (lf 40134925950981)) (node (lf 783718705347707014) (lf 123157785346106) (lf 783718705347707014) (lf 783718705347707014)) (lf 114912455614661) (lf 13134568224772871192612)) (node (node (lf 1220629) (lf 3424599) (lf 1220629) (lf 1220629)) (node (lf 12819243183) (lf 16107864148) (lf 12819243183) (lf 12819243183)) (lf 8855446076609906966728) (lf 15906726059)) (node (node (lf 981871590655615122) (lf 3506559) (lf 981871590655615122) (lf 981871590655615122)) (lf 170427658059798) (lf 136903762043081) (lf 2056439)) (node (node (lf 123708011454609) (lf 116558702215196) (lf 123708011454609) (lf 123708011454609)) (lf 175926222913568) (lf 9298167940976811344076) (lf 141304224751809))) (node (node (node (lf 24740957921293) (lf 3391797) (lf 24740957921293) (lf 24740957921293)) (node (lf 11342766245) (lf 16107700288) (lf 11342766245) (lf 11342766245)) (lf 1794253) (lf 13208337187768711561254)) (node (node (lf 86321931657349) (lf 3514795) (lf 86321931657349) (lf 86321931657349)) (node (lf 11215841098488869093392) (lf 16644866148) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 48933972369477) (lf 132507057873069)) (node (node (lf 103914654638229) (lf 1597575) (lf 103914654638229) (lf 103914654638229)) (lf 136352328122520) (lf 9150562459341049888920) (lf 16712130777)) (node (node (lf 11476983971) (lf 13892911144) (lf 11476983971) (lf 11476983971)) (lf 1728707) (lf 1008928926708908190) (lf 3260675)))) (node (node (node (node (lf 1089541) (lf 3293455) (lf 1089541) (lf 1089541)) (node (lf 125905424130211) (lf 125355869110316) (lf 125905424130211) (lf 125905424130211)) (lf 125908377182341) (lf 9445746397716005191888)) (node (node (lf 1433759) (lf 3506497) (lf 1433759) (lf 1433759)) (node (lf 1053944579064422562) (lf 16913031292) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 14832738501) (lf 128108608659625)) (node (node (lf 711652314142883974) (lf 3211631) (lf 711652314142883974) (lf 711652314142883974)) (lf 3557187619) (lf 990910679573102740) (lf 132507192090855)) (node (node (lf 12819095703) (lf 11275534376) (lf 12819095703) (lf 12819095703)) (lf 139101174472891) (lf 53332555767885) (lf 16846119099))) (node (node (node (lf 7231862348606289805445) (lf 3326235) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 2751782947) (lf 126455917625396) (lf 2751782947) (lf 2751782947)) (lf 40136939708425) (lf 15772475619)) (node (node (lf 14027202705) (lf 3293515) (lf 14027202705) (lf 14027202705)) (node (lf 8707709976289488486540) (lf 15435874383) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 1712209) (lf 136904835670185)) (node (node (lf 32437673631771) (lf 3375485) (lf 32437673631771) (lf 32437673631771)) (lf 169328347856916) (lf 48934106603593) (lf 9445818464107210014896)) (node (node (lf 106113677910173) (lf 2031768) (lf 106113677910173) (lf 106113677910173)) (lf 7084401006900703232156) (lf 121510733455517) (lf 1153060609606910140))) (node (node (node (lf 110510650499205) (lf 3244331) (lf 110510650499205) (lf 110510650499205)) (node (lf 57727112241189) (lf 16644522042) (lf 57727112241189) (lf 57727112241189)) (lf 128107132035271) (lf 1062977070778040516)) (node (node (lf 29139004465157) (lf 3211609) (lf 29139004465157) (lf 29139004465157)) (node (lf 16040452267) (lf 125358687682646) (lf 16040452267) (lf 16040452267)) (lf 5839167571) (lf 1941613)) (node (node (lf 18143888236565) (lf 10469212167) (lf 18143888236565) (lf 18143888236565)) (lf 12953493657) (lf 136904298930389) (lf 2056419)) (node (node (lf 8265006124671490523280) (lf 126454307012636) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 141300197744801) (lf 6510338139) (lf 141303956250849))) (node (node (node (lf 42334217805837) (lf 3522869) (lf 42334217805837) (lf 42334217805837)) (node (lf 8560081976655523119240) (lf 13423370312) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1794243) (lf 131407143297191)) (node (node (lf 117108257235077) (lf 3342691) (lf 117108257235077) (lf 117108257235077)) (node (lf 132503030849709) (lf 138553901154406) (lf 132503030849709) (lf 132503030849709)) (lf 48933972254741) (lf 139104396091621)) (node (node (lf 8117414157133615939732) (lf 14227767303) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 11585104749883086422042) (lf 104576584825608357357961242) (lf 16712016089)) (node (node (lf 1351717) (lf 125355600674856) (lf 1351717) (lf 1351717)) (lf 55530505183301) (lf 53332690051153) (lf 3350935)))) (node (node (node (node (lf 2483200005) (lf 3490065) (lf 2483200005) (lf 2483200005)) (node (lf 95119098552453) (lf 138550008840236) (lf 95119098552453) (lf 95119098552453)) (lf 8412670172895966150788) (lf 9445746397715736690848)) (node (node (lf 2214731785) (lf 3227975) (lf 2214731785) (lf 2214731785)) (node (lf 11068532859376786292772) (lf 123158724870216) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 14832738445) (lf 136904835915977)) (node (node (lf 10805780631) (lf 3342703) (lf 10805780631) (lf 10805780631)) (lf 417811) (lf 12617996333166656897094) (lf 1080995317913600174)) (node (node (lf 1318945) (lf 12886147136) (lf 1318945) (lf 1318945)) (lf 103916399599773) (lf 53332555702301) (lf 1711436586065690716))) (node (node (node (lf 581639) (lf 3178785) (lf 581639) (lf 581639)) (node (lf 3154436131) (lf 105565599039546) (lf 3154436131) (lf 3154436131)) (lf 48933166948361) (lf 57731139264549)) (node (node (lf 3422724115) (lf 3375445) (lf 3422724115) (lf 3422724115)) (node (lf 3288719399) (lf 2031695) (lf 3288719399) (lf 3288719399)) (lf 12396576851988690042896) (lf 7449976939)) (node (node (lf 10404369013426501148690) (lf 3473789) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 12685058227) (lf 1549291054346977352) (lf 9445818463007429755056)) (node (node (lf 88521223381137) (lf 98966515908636) (lf 88521223381137) (lf 88521223381137)) (lf 105565935485086) (lf 123709890928797) (lf 8255299679))) (node (node (node (lf 110511187435657) (lf 3391789) (lf 110511187435657) (lf 110511187435657)) (node (lf 26940786647049) (lf 109964048269376) (lf 26940786647049) (lf 26940786647049)) (lf 8560226109437932765320) (lf 1062977070777794724)) (node (node (lf 10182836931262867980292) (lf 3244383) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 8781505959783715651750) (lf 138552827412566) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 5839151123) (lf 68726792429645)) (node (node (lf 10478164980977407000588) (lf 11543085063) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 16711590041) (lf 136903762026649) (lf 1859763)) (node (node (lf 6644080675) (lf 94569274638376) (lf 6644080675) (lf 6644080675)) (lf 17248559265) (lf 6376087639) (lf 1157563659344281824))) (node (node (node (lf 95118293049477) (lf 3473719) (lf 95118293049477) (lf 95118293049477)) (node (lf 58827831877675) (lf 14362001475) (lf 58827831877675) (lf 58827831877675)) (lf 1679437) (lf 9076843046387410583718)) (node (node (lf 117110136348821) (lf 3457381) (lf 117110136348821) (lf 117110136348821)) (lf 132503030833321) (lf 12544200348022960848916) (lf 139104396091565)) (node (node (lf 1302559) (lf 15033171975) (lf 1302559) (lf 1302559)) (lf 138001528610971) (lf 14832853147) (lf 8389615723)) (node (node (lf 55528894275619) (lf 138549740404776) (lf 55528894275619) (lf 55528894275619)) (lf 55531042086981) (lf 53332689952801) (lf 3457285))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23fa408c811011d32ae3ac8caa995b1d64287812b0a2932ae31084910a1d32a6449887d18e5329e34f8778900320044284ca5892a124c3de484f9262213a651c22906913286348865896532ca442748b3916611a264fc8fb1099327631286489937036c64cc59b1929325e326874709f9325629d8c9497930fe45e44c9587f21402649c2210cb132462b08c8f8d561de2646c3ab0f9e1ef2645c6970cb13226041817c990f0c1c39f4c858e061962641c4110cb922d646e87f188d21fc445a4c8181060aea63fc2d303de0a5a58cc7570c662c643da47fd90e221cc3fe8801127a23fc3d287410c9531f62a98b9c98f70e8414682b898f30c545a841cb8376072a63bc6310ed210ac34a867e98eb1d9434f81d698e708f41a54c718d0a19243288625041e082450c86a113bd31be3c187a1166e0f1a636c03b007a0d3a635c64b0e821e82634c689047a098a5bac74516e9302611e868b04cd301e60387b7092e3022631c5b518c5319e2de85570a2d232e4a388ca90431274367847c81c3000407087e512662082632c4110a1d318e271851498c30e9c3dc4c5f8c62102c34a865a98bb089420b865a98b71c5c39a4c598dda1cd262bc7170c6e19e262ac19f0791314e0fb833498a32d0461f4c4f89c6143a4a2c945128e21b2626cb2b126d0be617c809c98971bac3198656989303dc28948af86160bec04e47e78fce22bc2344c47862a0cd2622c6250c95310e1a6834b0212090c1208b24988324d43f44c3f8efa1e8261ec931127930ee365871f05ba0b5c1c34c078f7a1ee437686fd180d075e2158be50eba19fa0eac1d50122075a61cc0a1013e0f3261bc1950b0a17ba61ac4d70a4130ce3c4837298631d143e24c2f8e821d14616c64d18572c8c19a4c29947608245774c27927a230e49888c2984b1f445e74c238e8a1e8a610c40b0cad307e2158530983b18d432c483b916211a2401c8031075306e53586f714dd3066144838c982f03cc2e584e10a211fde41684690fee22e25eac3bb17a930562ec87c497ef0e241c6818d17ed304e179809c98230e8c3dc429d8aba03cc0994283853a0a843618282981f1ac43bc4c0d8816145a605c75d0a2130263c78c078f2211f2602c5cb18070eb43dc4c01898e158c3104bff96fe24da5fecb6309f92fee189833897f32d8c19d4bf785aa02725fac64d11fe2004439833c97e718c432b4bf1876208641a44839927620e25f7c6f70cb12fb62c487b497d70bfc37f873e83a3185c310818f03a12fa624c84970f692f9e1e7833391220c4c19948a1923622825f2c42b0ed214b25f1c77d0dc21e825f0c7830f452f7e3b2876708612f763a8865897b7248449f4247842a0bcc123827697b30fac1f6846097af2c8c3264bd5877a02725e9c8ff124223125e8c2cf031a027241ec80110e5201e403883c90c3248443048fb927623ea5e7c6ff0f6d2f3627185109797118c2308491083d2ea63ae86351752144a5e4c4d709f92f1e2d387a4978b209c417c935105d217e49d885e970b2e144604bc386c626da5e0c36513f92efe38287b6977b2c2c4484855926a21525ddc75b0f752ee6192838c976f0d744cd4a7d94fa00525dac4c708c52ece1b3835b14752ec62b3856315cd2ebe1b3836114e12eb626386209757159c2ae8ad09753039c00a4ba789ca033247ec93111f9290e521896900292166419891b10b12e965118a3d0f9e28ea5d1c35f06b627f25d0c5670aa22b72332c6650f852e7e33187c296eb2dd41e34b9d8eca1a4c3bc4b9b96da0f2a5cccb7f11cd2e5e595884a90f3023c2348811126a22c2404c80910f114163ae85050cb520264048b95911e0f225c9c5bf0a212e463528778971f155c5c44b8d8f262e2e2e587b8971316f42884b87912e23b647788ec970b24ec4744b8389c214b25bac7c316db2db44a2489991322dd43e249079262241a441c80711052e062cd81ab0c0d2dfe4a3894496fb241c498894a96f71e4c3b14b798c621a5c33d486f8322032c08b47fb8bb2181a199c7fb10de0cca5bbc5d30f812dd6403895096e7252c43ec93110f92dc64a588cf9262233a5b7c4e30ec52db64a3888e815b1bec18282bb015a1cfa5b5c80710ed2da6270852696cf1c9c30e4b658dae1e82491c74d0f46248c4a3893696c7231c43a4b6181ce13942884b5f8b4e1e8a0e5c1cb01392d7640484d516b7248c3a64b5981fe0d225abc07d05752d564518819811e1fdc40c4b5380fa02725a8c20106692d3e03e80b8969b083c19a4b4b821e03325a3c6a5168d2d2637d82290cb12d1e37d8658968b082419a4b43862a1e9419b8b41961e24f2463c803118d2cfe18a8336967b0aec15b81e9052d2cee59b83c896731e8c59bc891127324ec49c4b3589d61d8a599c8f91207251c4814b3185ce2cbe11e83c506962cb64478b2b928e21e2594c93111252c9e0b0815b00e604e409b8b258002023c3f4893510211fb600087eb8fda1faa591c8731643248447f4b1f86260cda58ec80711312c6e49d88c0963316c42e0847c962f033c1a44b15800211a43f5892f11652c4e2de87b496230e9c3db4b0f8ffa21c2586c7830f412c2e49d886e86fb0e7c1be82b6961329145288a4b07f213e223cc47900292c1e11e866d160b1d241a545db8216176c581c5210e960d32580c58f0baa181a57fc40b0a1d) (ReplayFast.packedGroup 6 0xc044b04149865a2e9a087c32d09ca043c0a480cc92c32f5404e814107092576195838c92b31d6428949478ec2145249dc9bb0412275249ac313069924ce189834a8cfb19f43a886809263053423b4929802224a2497c3eb0a29211637d86ef0026238a109c7e50fda211445986df042524b615b82b10dde1bec0098009046524ae18d8b30802b262c00a49219302248248dc9931235244e4aa8912921f263c487490992da242247ac96511e924a64bc8a7c91e725f447948ef92b223ba471c98511c5236e4ae88da91b3258446c488d92e62232493c791197511f64ba847c87db011c1f6492585ba339a2f7c4b10bdd10c62588430885b12c4216442f896210ba214c4a90851109e2548426884b12a4212442987ca10a2213c3e5084d10961f2842488fb25bc23e4013802611f2004c00908f90046008847c802b2a3c00a4921950a005248dca970029244e4d18014921f2a4c00a490994ba005247aca27002923ce540801491df271c00a48e39512005246dc9e9002923665048014911b29dc00a447788ee00521f6c3ed00290fbe1f7801488db11b400a43eb87d600521f8c3f100291fd644687f490bb223442e4849911a212241bc88d106d20b6446882c88d3238c234408f91c6023a000c8e3000120d64718834902f246c40b47ef92361fba25fc92f097d234e497890e917724bc46c4829925e20a244fc92f113d20ee49a883a8fd324d43f4489b926a244a411c9351045201649988048047226c01148539136214a431c89b10c52076498881c915324c4454481b9276206a3f9c93b0fe5221e49d8886902723bc40948b791de234a456c8ef1159123e490848e8153248405447f992421fe2455c9211211219649088aa8aef251c2bb42c9928e0b220f2c94703c91d36494874c908724ac3a6481f925a1d3240ec9270e99206e492874c897f23cc25f481791ea12fa2bbc8db0aed123e45d848e88d322dc23442c990ca0b220f2c84303c902a640e80a89027207c054480f903602a2047c817011d2016407808e8fff204c0474023900a008a3fcc7ff00451fce3fc802280031fcc00047ef8fde00023fac7f50001339e36587250e3d33966758cfe99b314e46894c3b99ca339a458c4ad116118b61f4862c980f0fac6034bd9896a30ea5d4c3f117512f2e5ec8bca995716ec6554b1987e22c620ebc76903ad32ee2718cba98eb153c63a4c7b8dea31ea5f8c32717e118be18d834c848b00f412244bf87d218ba253c4a7097d1c5625687148bc712ac2f1405580720152029c03900a510a601f8428884f00fc2134425807e1092260c4a70981043601d810c97bf12d466c45ef87da2f7a20dc3eb083501a6020806880cb010403240678082019a268c4af09a1134e25784d2899f12bc267411b8086046a08bc043022d0466021811884a30114128424f808a093a259c4b30bdd10661f58418883b0fac20e471d896a1c7238fc4b50e3d17ce25985f28be312cc2f845ed896617b2218c3ed086110b61f6842c8e4312d4390442f87da10ba035c04100d51b4e16b86d2986f12cc61b486f808621ba69ac6250cd934ce3b4842b0cf134c6415838b8716023a620c10d000231044134cdd8b4e33723f4c7e9000134be14582b29117226c4454d2d86ea21b4442c94711092f4605a8bd09a571d2419c4b5b928e2d6a17bc30505ee027247bc0010c5e1fd444688f69a5303545924d2785120e1a692c795070d2d3e02f8b4e8fd704f400087eb106122c62348715116224d448b4d238a561d7433d485190a20cda690c49d093e0ada613cc270f45347e4cb820913613476249849d0e75346e1048aec9a331bec32f41f183e21d8a68bc5e10bbe21e268ac4f309f120fe41f808e9a27181421a851e9a2318c43b48682835f023c0d7883f901e24cc41f4cdd81b63372297c1130bd214a629487530a5d343e3be87a29a1b08d41a54d0b8ed210ac2974815809204ca1c5c91b10290e161c5875b070934261048a169a0f0c4c6394d058afa15fc1c44d03949e17645264b4f89962d3a680c07d02e533de3be831319b9339e6738cf690ef226c1898877066d107e1f5841e99ff1ce433d82f7049d33f6634883d067113ce3a384f30c9933ee088852a99f3135c27d4cef884233ba438c77d10e133de39e873f093a1b2c23e4cf58e1e1f0a679c57b0af2149a678c4970926116a5bbc70f16ed33be1f9845a997332e43fe833499db083c10089f699d70114023868099d30c4c5a84ce787d60fb422d4ce5896a12bc39e4ce38e8613e2670c6310cf1337e353865699bb21c419b4c3d820e14aa438c871187a1e8a66dc1070ba614aa66cc6310c661c82369c6d30529335e112865899ab085414482b099a70a240fa4cd1828605da667c3150675175626e85d50a3d33363be87c48fcb24cc3f28000918324ec1f988c109f12036497880c90431d641f787b90f6e15ec4104ccb8dfa1ed2664c52d0a5e139c2f74cc7866e2d8c27d4085893e0212662c7830b421e8a45cc8b908d1330e192839906913306312868918d2327c3254cbf8dae1eea65ec5cb0a2132ee2da858699731d143a487a511fe192a316c62b0c5a2c5265bc59909f532d63a184fa99670c4c19a4bfb84122fea64ec3f9193921463a584fa907b20f44284cb18f4a309e61384fa995f108c3374bdb86020bd404e48ff97b6)) (q (ReplayFast.packedGroup 6 0x35926e2c6ff1b89372e50d86f7142d37263c7879112a9371e38486f512a935364d4878f0f2235326dec1f704c516b60d583c884d336f427d84850b590066131801904d103ee07480fb122537163828aec91bb0fbc1f88762890b13ec24284fc8b5b1fc446e85ac8fab1f543e98ae48aef136409d85931b7a15da6e1c3e707c613f26c0c7690d2a36026e0c2e5078d36fe38287ba9b7b13642b984fa9b7713642c585d70aed36e60c287c49b6f12b425587c09b6b0f9c1f48b5a9b671e246d8c5dd0f8936be0fd862909e62d6a04ac095132d236e4f788da9b5b0f0c1b44dab8f9627ea6d4c70f0cf5369e455866a9b4b20744a548db8012004c00888da9b471e245ad4cdf880e337a6d0c4070d2a195a6cfc09701220c3a6cec78f0de21eea494c0091251366e1d987b88f17298c3c54d99967e2c2c44883c891df00244774d09840234226cbc4211b2b1c3c33c4be784022f9a6c9c88f16fe361a6c8c6250d12192a253c4a70fce22f26c7c7030de225526c6cd871461255651689549b1708143254d899652098a6c3c7891829361631886930cb1360e33c867f05b61c7a6c0c42b0c6231dc33c82db0e3e093c36581e70cb135fe06a8d7d81ba2c526bdc7c116e2147a6bcc4f91aef1fd46bac58b0b2e22e2694c1ad03f2081c6944095812a26e26b9c23d0c4a19ba2a7c54f191d35c634683f9192d025604a899c948700245214d6f8d3e19ea04ac095136d35b656087bd0dda1bf46a08d6b8f221ee26b4c3ab1aaf1bfc3de4d41801235020a9cac102a6355a0adc5d70bba21e204ac09502b5359e174806f054134f655683ab02a634f246cca0f14361bf400488d89acb00444714d4389b613ea593ca2d0f7a1ee437686fd0f2225560098011001223d23fdc3f90d1a19423c5c01300220024484436f8aea04f20d1cb730f85056e4cf835913361f3c1b78999063626ac5a8886d110a2cac4d489a712a626844aa8c7314ee26cc3b287fb132a036c0d1815b0b36350a0adc875100621b4442815b02c204dc09d806f00ee206459388b904fa1e2c1b941a38f9e0dbc4cc831b16a221b45958c7313661d944aa81a31a8726bc4da8a970a9615844d6842d09ae350c49941a390da2cac4428a7716fe269c4a981a903460e2c415831b0f1218bc3e283750bb204e408647fb875a1ef43dc877b0f1e1e441ba813502ee05e401584a1002204121b7c9a907561fea04ac09507860dba6a7c0fb01d2243a04acd4f0129358e2a587789ac32c2c6aec891078d217e524885e9aa722445858b509a9f0f0c198836890b304f442c8280812b02544dc4d498a9e1de21bbc7890f860ddc1628ceb8d8e339e047891d0e292a3e34c8afa90bf054c6a447fb82a6353a04ac095133626a41d88d531aa2054a3f5c6c70407000442d828082a71ee43de878f0f221c240044095812a054c1018a21076603ec0be802d06921d6c6a587b8840726644cd89a112a62a3c1d987750405054e4ce8095000626644d589950ff6339a04cc765194d025667587eb08d6025404c8473145a021c1d9817d02f203a40a947eb8fd628846a583b30f721ef43c7879114861bf452a47eb82aa0c6c4cc899b1342254c6ad83b3111e2cac5bf82030f9a3582101cd5b111e2dfc4428b2b063605543dc87bd0ef61b5c6ae862f10be030c0c382030fd52366008801311b12a3e0aa8999133a0b9c18d83c7111e2cac5bf8c7313662a3c6b0c9af0f1218bc3e28d5d031217642eb80c3178b04f45e2810c9abf1d74293485f85ce35741e38135112205e442f806d0541357617383c706ea221c4484b1783ee2c5a6adc2e7078d35665bf87c299d725546754d578f721ef43c787910e1235026aac7cb159d354e1e1836f1372266c1d88d4f1aa31f2c4da4d4f8f721ef43c787910e12353600980111225352e3e58a549a931ee43de878f0f221c24521c0130022290a477c013002223ba6a3cc731a8b2b3454b8ace9a7b1ee43de878f0f221c24494c013125133ae4cb899919d626ac4ce899b132a26dc3fd8359133d1fee17383c7112e23b42998d3d0ac2153c4d789ad0b3606ac3fd4d3d86360b9c1e3888f165631cc4d98765110a29dc44b88ed16fe14cc4d28d3d135e152c4d6842d09ae0d2c6a1c2351a851fce06c807307f6013c10187f29a872dfc3c487c30e1e1a0c3118b5a9a7b26842cd81ab0c1a181c25c831b0f1230cc3e185d704fe22c23f5c31b0f1230cc1ba87c504fa15d43f54ceb99d634f26a0c0130022243a69fc7cf0f9a29a269ec99b133e0d644db4d3b84f62c92622c205188934e61028cc09a6f1f4c57c4b5589522d542144d258eca1d9c56c4d1393ae2a5c4ec4d0d8d2618c432d86590932106a675cceb132d33fe13e8c3299d726e44db8ce793322674173831b078e223c5958c73197726cc4da8a978eca1f2c549c6990ef12a3e3b287cd0ef22a2634c89b4902701bc25e8812950b08141354a81820e18ba53ecd0d0cfd29de18d823b0695046e4f689e71649032e0c880cb023529761cf807d0561289e3ac85109413049c13b49e98512349400944c9899202e24e3c313126a0cdc4d1cb0b10f5262e3cb8586930b14a42958769085d2606319876292fb0cb4195847692f3017c26580b892eb0c5c18c87ec92e725bc69082b7093614524b7c49d09321452498c79712620e2217ac39305ea) (ReplayFast.packedGroup 6 0x33d24b4c88110fa22dc4a589689d433614745ce8b0cad2e165c284f89d331e1474c4e9f89ae147a74ec4430cd6240c4524e9b89c2143a74cc78710f13a5e0d683cc9d2b18dc3b14e938b6a1442748c40d189102d605a899c9d1f1d1c3274e818d4a195c2488e798e7e1cd416887209ceb1ac46224bdf8e7e1cd41688bde9b231b5c524c2091b2125a62908743182902d652a80b5148a1ac41b385670ef2278c54b835f0ea2294c510831318e63a0443d8a5116161bdc6298658816b295405a8a4f12d2259c5208a47086629245298a970a66154c2af836706be29342168a4b13c6288426b83131cf2294434683f9168a0824617886d10ea21cc5ad88c7164218a43138e751ae235fe2c585971afd39e634c87650dee18c46c2867f1cb3079c70e4a4994aa2924525855f016a0d9c4f18e590ef21a947408a509cb3293c3b38e5894932924738c36713c5292652a8e7114a21a945248e6506be39e45104e8d8e9e195c32c8be91d1700d420d4e79862639e4744c86d1d072cac6394e7999d20cdc50180db076a2702738c6250d0e0fe41b3835f13c628841048bd716892e1e5c383cc879f06ac06d83cf177a0cda737cd61168b0c4c5a24e638f2216d43dc4ca78eca156c653485f90be280a72fc53b0c19352658d84fa98e31e3c3db4c678d4a2952622c7671a912f4e104864c919b166c14bc4d709f6147c58d88cc816b02d40b7c365133902d60b787cd016a294c3b28e70816b02d4741829714a1290e5e984f882df02d40b782978dee29520b7c0b502de1bfc52a416f82de292c52880b50dae28fc501829712022dac5218a2106ba278c10282e719823a2a521c20f19650a5e5018685052e0fe452286b70d3e278c6228a52852f280c342865118e208147318a2083a3083c19e416f9cc21f342de80b50eee05bc3dc8a510d0a1b5c52489e3133a0d7c510820906260cd44398b210ca20fcc633850f01e6138c1db87090dea290a0b7ca490eb21e443c7850f0932290a05ac7cd1492397c7378e791496155c2de87b50eb21d3c3c8878f144e143c3bc8a43068a104c24d8491195604940b781d102060edc04980b5001e0a5c15a8275046539e672f8a511cf23a24510835f13393a267448e8b94a61a6452a4e899d12278c3598a549d131894342820914aa1ac452283f91d0f19344808e8596d632ca73cca510f9a39e452285610ef21d945298e83933a3a061b3835f13c6288473fc2091cfb08f473dc3130696268c19a4e798f9a358c52684d707f226741b3856506be278c3bc8a210d1a08243b28c2f0626294c19a86251cef2d6c4364e7589ae13b45228537161139ce3588a549cdf29243db87bd0f221e3c2e08a429cbf1f345248e5f163239bc4f186ad0cb2088c11083b70b8a1ed43a78e718ef215944ce4e6f8f9a292458c8a550d4a19640fb8e6f1442094c189833510da2cac1b48565173a31cc5294e6f8f9a0d0c72f4e6d8d56195a735c35f144139a62b087789ccf1f346b14e658dee1edc60387570cad397e5248e650f221e3c72f8a430b821ef2732c7b90f6e16c472f4e6386ba278a730c367133911e610d822b08f1397e52486f10e06290a72ec6310cfd396e08385d3130939665268d030a72242e211890a9caf1d842884bef8d522fba72ac1a50791394e5b183369ca31d9c2a28b689c9f130c2514e4d87f21a3464a8bd30ca10c2616983089c97084419c4d278656349a724c32d02860e22723c0db138d0c260f7829485f30c2417c4e458fae1de434c86b1085d227e212889f1165390e26384649c8315643b08e3f8b7e03cc2884e3d847a31cc3388e3b915621fa71cc033083938de2dd84c50c4138d64ac8497144d362e36d8d8a89bb137426f8b149c670a440fa4e31863a0c7c3f4490b8d16242c3a4874718e6384428f490b847a19bc486890b110622dc639874b0a3d38be07c8cc29c5b102c32d8e2b8eba144a714c68b0846112422583f3096e195c39a86230e1e19aa713cb51040221cc4008c089c4b0c0c711c3a907c124fe590893f0f4138863d08b410669365e4658b7f0a3e365c3e04daf8a7616643d1893d11fa230c49b83f90d1a325470c8e1309f21b7c36c874b09b613cc45c8daf04161fd270fcb4117c138763b2867f0cf2386e16d824e9ac71d9c6b14e1987f21a3470bc6490e8e13e270ac7d7098e1584310483786ea030c1b983750d8604f441b88b89c2713642c88e070f45384645b88809c1f0ebc07483489c1b0ca4193890e9c17033c27e4dbb827636ea704c49b02f9381e49e88c309f138163188b4896af0c045ab4e0389b613f26c5c6271b1538060c181890c0d37ee6fd83c89bff215448b871486470c8c26d881a9bfb0b1c16082629bf706041ba4df9858222c26fbc6270c9137d63a3866e9be722cc31487ec9be322cc44f88790bc210926f7c855102137b60fc87e89bd71afc43c49158dce11a448a48b593122a3443c45ab916a16aa6f4c18706e9379e1f383e309f1307e3b48c1e9bcb18d432e4de380fe00da6f0c31b06e9377e38786d49bbb2b1400980090022246a556c5d30f8924a655689289a9b1e443c789a9001235326edc6f70f6937663c787910f15375e3c787911acb373c6b24dd585d209aa6e9c78b0dfa29ba6e8c6ff0e1237326e7c6f70e06373655e80130012004400a4d6595da2ad437e80130012))) (q (q (ReplayFast.packedGroup 6 0x10ba47bc6c111ed3d160d687fe899301f42644f438ac6390a7a0c3a71cc93cfe441881e9e7b1f2c5e74c539616314a761c22d1d86195a79dcb5b11f13ce6146838c9e6f02cc0324df58816144a468c6f50f6d148e1a788d110fe148c4558df49bdb0cdc19a80d71bd920264048932989b1e0c6264f3584620d22799cb410f4d38fe2d785bb002524c61fe82110c99128e3a98e3e85532b442708adc854b1894343864a80f701ec0028035004e0a9415182a9071202e42518167029d066e0cd858109650b561dd838d03d20a520a6c14d065a003c002847b12620b541c64f3181fa243a797c3f909f9227e2ec85d7113d397635786568d2f1a5c72e4d3d9a7a2842750c6310cf2360c23886cb1d4110b6023842c9e5b30545184f2b875a17343de4f298ec2149a793c623046a19fa792c4bd035a1832791c4bd0c1532be3438625195d3c863a18a469e3f0fdc1fe8b149e3b176460a87430a3d3c6e61b8530908722dc4214e178f4a24f446188fd1c2d3c66107833a80f301e40b941498286052278bc5c90b6e002278ac5130a220fcc2c4864911fe1e9a789c5130a22125c20e4b77885634cc5bb85269e231c4c3e144d3892a134a5bec1ab0b362df2787c7891b0e0c6c6d24f0d95d21f2c5724f0b8e1e19f26aacd5515a53c2678487d90f9e2bea784ca6f0f9629ca783c7d70fb629ba782ca650f9e2b4a781c93d17c50b5616a82949b6336c44084b7d96fa181a780ca690fb22b9277fc9ab135e14d44d641dd835a0dcc0ee82bd1649301e37b8c070f6e1d5c32e4efd81e6157428b4b898a822e22626c31b18e631343d14efb8052107a77cc9f113ea14d44f94ef7800a003c1194ef581b626aa4e6cb0b12720cd43a287a491df27344774ef3970a18123e0c7430f8134b618a87831a5a0cd2778cac10de21c0c6a04eef95821bf43768d408d031da4351842b0d013bb63c987971bb93bae16a82d903e92eb62aa8bac9a5f1bbc6974ee9996a1e7a773c3af16b13b9627e87470c91163e2c785d70c0d37ce3138df28edb16543b64d2b9a5619325fac5110a1e033c1f98bf49dc70b0415f866c9dc3018c2314edf8fa22faa76ec0d1066d3b6e19a87490c993b660ff87ec9daf1a445f94ed584121942702c6911c093b4e2e686fd0f753b360e28ecc9da31c5c31b8d329d9f1c5c31b867a94af02d452b4ecd836e0272765c63118ee386c6994c938c621bec6494ec99bea147a763cbff0f853b1617f87369d87106c2388e809d7f13842a285108eff1dfc36e87a09d7b08ec11b8b249d730cdc75c87a29ce70c0c37d86570cb21cfc1158491083539c61f9850e9cd738ec33748d191aa234444188ab069e1d243374e61963a235272cce3110212e662b087d7098e116c231802900ca02bc0588e150c3e294e2bc8c3a949b1b5c49c8c3e948f1f145cc8606948b13842a287671ca22e0c75181990a2229062bc84b293c72c741e345d58fae358a05ac5d5148a39cc05a8a4c82df292c4a187a2816b02d452c816f147e39844f1899d1482291c7358a51847a1df41898933149621ec4a1895116161e843d187c3199a2d145a884890e2215cc48a4a4d82de28fc05a8a590efa39844f1899d0baa29142b38a4114a61d941af87791442292c4a189510f421e8c3e18ccd09121afc2b98a4d0c622944681cb4514ab22c458788931b8129360b78a3f016a29643be8e6113c626742ea8a450eca0d7c5108a4b12a2068c2158a4d182a293c3eb8a5494970c4c58e8b6b1106292c1e341a38cfe19e411a870f034624ca63ec69f085631dc3188e591b09319e07985168bab26742ea8e7096131d4c289479d8b1a1db63c087a28bab267405a8a5906ca0d7c51f8a21062617543b687730f3a29543eb8a4f12ce0f24447889116562c2c525c34b04aa0cd24b3c77d0626292c1a58255066a21b45878b7f127a259a525c77d10f621f449c894b12cf1e8c2fc8ccc8f3b0f1c189889116162d1419a8a510f3a07dc11a823d14a618c46c2867b0e4a29523cec88f0c832cac49945d5933a0d7c510864114a2319c1af8a210c8229445848a530d161e741008a0303ee08f42ea87790ea2196437d8a548bab02d452c8967148e14cc2a985650abe29345278a4b0846166426b85d50f4e1e8c36b87410cbe19bc1f98905163613e2584c0b514b231f45ce85330aca157c6818a4a8f3b0d7c73e8a208c830c4c05a8a590d1a08245a2886d10ea21cc5878903118e2004590893d1612157c75f879d0ffa190452a8ebd1d8308f460484370cdd1e7675f83f3016a29642c4850f09aa3b04325879d16b53b0605a8a590e8219043d04ebf8c9a189452a8ebd94a63aee3b28a92961318f421980b514b2292c1fc864d0e8e189452a8a530eca1a643bc85330aca2c242cc8a4e9d2f0bb474b45d589ae14e42118937127a232c48188c30a46175433784f902120fec1fa862c9d73033c2c485109d6f156c6074eb58e821e7a759ce150b12343a758c8fd127a30fa49fc2090ca230bc49f4eaf97fa0cf26a4c6d9187d2df66a488e88ce32df43384d03949a135c52785991a061df43d18937127a250446588c319b323b466c84f89d5b16846874e698d6239a2755cb3b187d3aa60fb83489d4f1d943bc4ea58f761d5c32c4d4b8c6a196c32c8703083502d66a580b49d4714b42938199018b031408b4cf596fe) (ReplayFast.packedGroup 6 0x38d47cf875d0b7e3e647ca8f5714ba1ae20b5c21b02d60ae252ec32b05120e1c1c68193001a17cc52e8bd1059e186405b809c94bb0a2419582b70562079c52e46b98aae1ae43bc8f0713f62aec57d8a391f4b2a347d0ca5115e5019e7cc8f951eae0cac71a8289001a001c60c839f00ce03cc2af8b530eba1d641c3838d055e064c7cf8fa11f460adc158816b03ce3e92742ce85128527367d389cd146a27846608a36939b0f1c4e688909f4f27fc5788cc115ed3e962af8a5d0d721de41b287e09f47064c5e882cf013a02c406581329f430abc144839f001a3e2466a4f9f86560a241cf8387071a064c157800d000e306417b82471e59019e1958e35051200340038c19073e019c4f48385010605044da82f719aa3cb2641c21b0e0e320a033c289001a0abc0338bd105ea3e5c0c982f714de0abc033800d17a23e5c0c982f705c23e647ca8ae5078e223c5bf8adb1f3b2bec7cdc77d18293e66270854502d13e5e144800d000e30641cf817912ba1724009416b8de605aa7c0cae113ea28cc7378a6880cf0abc7ab832b1c6a0a24006800718320e7c0338247056e0ac4796865503ce07b435c8a5d0eb21ddc0b44a5d8ec62f6434184e108590abe144800d000e30641cf832b010601f40098bd50c7625743ca8193077e3bac16e82af0da9091e144800d000e30641cf832b042a335452e8083002618ec4ae8eeb1f2d019e144800d000e30641cf8f81042a335452e808300ce004c123895d1f2f064c04e4f81800e01ac1958e350512003460c839f06d20f545ea807d056e3cb47c080b89f2b00340038c19073e1e4c2e587bb1f1b1c2437a80129f0312542674f578ea61dbc0b44f2d856e1c044964e3584323b9a0b5c707002505a6144800d000e30641cf832b16a63e0400989e90c7625743ca81930ec61d9c2f98e351f1205a47c582b703ee086437a86ef19aa05a415b86d702d60fcc3b387651f1e3cb425185bf1726033c0b1861b0fb6265c7ab8f910ca224045b58bfb14713cb67c782b70dae3e342c48511019e27ec7ab877d15da194447c890116fe2dac5fd8f2d14653e4e7c789fb1eae3e4475886509f2328d45598a8715d62944535416982da05a42884f89859e3e227c6c2b7125a1b5c7c68f8f93f62bb43448af29f1b27ec7ab877d0f3e24dc49e8b2b11fa194451a8d0715d53d5e51e8af115ee19441898f5718e53e2e144839f0656003477582b11f130bd41df416b8a1e05ac2894e3588163e2a5a9c289001a001c60c839f065638d47c4821b0c6a3bac7c5841100261bcc4ae82b903262d4a7c5c6350436143c32e85c90de6004a7c4ce35051200340038c19073e3c4c7c4850f0b9205ac4ae80129f130a241cf800d000e107424c849709360adc5e882cf05ea05e47c3c193077d38d6144800d000e30641cf8d2713d20e1471a85c901060504079850f09320adc17b89b49f0b2bb43468aa49f0737047af4f81880a17242874f7f881a03f42894f7d8aa6159c2164f7b8f6e12743dc4bbb97760d227bccb0b1272308c19b4f7781ae25d27bac4b30122063c034813298330e7c0a3879712fa30627b9c55b15fd3dc61dd83849edf124428b4f6d8e7a125439b4f03961e3c0a7b5c6ed0f7925763ca895c9ed31b843be87a49ecf1bac32c4f658f2e051c1c44f638dda1eda67dc4e919f53346072839b038633427b0c6df10f1303e5678d55181d3d7e3be8d49187e1e8c36f858d10f13d762d081ab0bb214e45234f5b8b4e135c29b8c26921b081c0fc87ec907f1be43758ddc836320fc0d849078c4a08f4344866f121a241c441894b1eb330c46394cd3865618e410a8cd29e2f144478b8f12950b1a345424f519ea228f41af89b89d4713845b48ea303323c4c00281169ea33d643528af10d322bdc35989ff0d622aa43428f51020e08243128313047a0d3c43d887f11f620044558ec19d8219327acc7670ef13d5e44189009eab01945e54f518ece303c3b38aa91ea22e0c2968ad309aa1de434286a50d321acc5788af713fe18941fc89b906be28f41898b45041221b46178b5a9ea7232448084fd162e19327a8c767152610ba6d4c2351b513d3e38086ef1bb93d3614686ef0e2e1b527a5c59b01b6135c29a8cc69317051c4c54f498eba195a715ce2b0cad3d1e610840b0aba38aa6e1c5b50f6909a66e182689be30f946f84ea18eca3a82740c6f91d01227e1f2889e9c2717bc709414d801605325c4c4e1171138ce31d8e329e3f12c425a867c9e0316643be87a3126e2dfc60a4b778ed22dda134c4ab04d137c62558df09d831a2c7604e278626389a75ec3e31e3d345e01e8ebc8f1b12ac68b45778f1a15da0adc4ab02b5227e255889e99271a446494d4b800e352a26ec3e709b922d655d88b49d97094c04a48138352204a422c701108925861ca89608237256c08d49e9865627a2722c6951d952e663588b989c27011c72247818f02384a6ddc78d1b7505363cb814c993b1a1c64e4ca18c623282734c7d71cd138ce1958e329c1f0ca47074da18c62368266fc6f919bd2d5e1d48b5696ab00fc5aa48d99b9e2362251c55909453b5e7838f009da31a6c7684dd18dee3b5a07dc0f101f5373e37a8dd09b971bc46e74dc59b8a372a2a7c7670a9d35a63e98d689a832b046a0410f81ce043a776c7951dd917be02385ee8863011c218442f808e)) (q (ReplayFast.packedGroup 6 0xa240b4863b020a02c415781f513c208641bf82b883eb07d408282af0c76091c1878701147207d41af81050c76091c18787011369091e422810483eb0414157839f051205a431d8a3b04320ae43808af882d7067c1e641058c7611c4033839f001a001c60c828902d205ac00781f505ea335415b82b11a421b5c380849503ee086438e824717aa071405c817d019e041402f89fb1f1e2bb41678a3888bb356447c42cf97f621b44398b2b1642341c3288acd07f22a8a123c289073e05a400682f5056208640f3863b056e12546908067000e003c16f89611d9a02e40be8127020907d631d839f001a0a240b481f5059e11745e8895d042a091c15c81410fc9257600682cf073e05a4144863b03ea11745e882e113ca27ec17b870102820ae40b98219019e27841e3884d977a2c7a22ec28919aa1172167c1f50c760e7c006828902d20e140a08247059e117615b837f8e0227ea167c2f713f507d61388289073e0cac006825306fe2e5c1678d27070a1d5c0a081f505ee086422e437f84a618ec138839f001a001c60c828902d205ac15b82b10dae1c040fb82191f1e2bb452e8a38859f094c31d839f001a001c60c828902d205ac1708bd1059e0dfc15c86d7093a1c040be8aed15e603c40658cc086ff00345e882e104a618ec23f827100ce0e7c0038c19051205a40b581f7043225747cf877b06fe05e40b985890b86033c7c0884d144629ac536831319f92136129879b139a314451b8a2f146a1b644264c519ef23572426c6250d1208f4634884b109a240c5bf8b1b0cde1f1464a889e859f00345e882e10c76019c1cf800718320a240b4816b001e0b3c15c81f7043204144ae817302820bda167c2530e020b3a5cbc2cd04a125765798aed07aa28e2396cb9718d118ee31d8289073e00340038c19002625740a0872c8c7700340038c1900261bbc1cf8169051225740a0824713f609c40b58aed0dae18ec51c82af15e627a67588a488c770e7c0b48289001a001c60c801312ba05044f4863b04323e2a609caeb041228da422c2af073e00340038c19051205a40b5800f146a086415c884515d90abe157839f001a001c60c828902d205ac576827118260abc57c830f0dae31445a24a5d968a21cc5878b21127a31aa187c76502d20a241cf82b903ce0c3a157ca5d01620cc40b48289001a001c60c839f1f3e3cb43a7879505c20bdc00981410e020e1415c8bd103ee079c0b982af019e29c46b0833c98272974058839f001a001c60c828902d20cc44f2831318263e7c796879505c2004c1e387011122314c15c4c13816227ea5a9c365136929761448169073e00340038c1901620bd415882191e5a26d44b9c36515f124963b28d6e84cb0b1c1608264901725243e1430f851205a41cf82b7001a0bd415782e104320c3a396c28902d20e7c15b800d000e30647c489e8861f28e47378a6e855f0a2400682f5042a08640f686990cf619fc39687791efa0da2138c169051200340038c19073e0c3c157827105720adc0fb81e703da086410a82e105ee3e7c0a0874f0ef61e4c1c28afd147a27fc5e883d502e62bdc067869917f619ec67a886c861f001c0068c19061e3e3457d47e5893a05e235cc4fd0c332d8c5fd45098f2a1c7a269cb2b16fe24d466d87c4861f134c57d42cf859e0c3c0488f8889a70e7c144800d02d20adc17a879306560e1c1678f87071913266f380d50fd1115e3f2880a87ab31a45cb8d06855f3e347a74271873e00340038c19051205a40b58af115da1e4c6e78f9f04320ae2124c5c902f905a6006800718320e7c04182af13d102c61248cd280cf019c144800d000e30641cf80b113d20e14041814102d227f4123c00d19aa0bf4609416985120e7c05883850282349c0068007183227a43ac806702d225cc17b8af882d3019c1958e3501e6094c1b640cb93f6346c51c40b1865638d415780b11f2e0dfc7cf806715f102c61cf800d000e306414482af00ce0cac71a8bd1048e3cb457c4067865638d4144800d000e30641cf8f571f2a3e64033855b02d21d743ac8387071a3e7c157819302d609c406581f703ce02c415b86d70992115c0b381630a2e0fcc1ea8f9289931a7c65389250cf5115e033855b001a001c60c832b1c6a3e547cc81690eb20a241cf83871f3e0e340c982af02d61d7413880b1056e142422b84c90be6134c26a8adb15f61df45728a3915da2bcc7ce862506263692269c5bf0c31132605984d288bb2aec51c8a8d1f4229ba22bc39f00ce156c0b4832b05121d641c382af0a1200347cc838d032602c415b86d70196079c7ab875d04e2001c60c816b1c6a3e7c7ca845d092a004c36584570d06134c26489fb15f62b6c572877d182a25444a48b6b11f624e43cf858902fa033c35c8a3914922bb235ccaeb17f628da269c55b09a617cc2df861b1dfa3c1c51c899715763e9457d445788ae19ec21840b18ab62f44167809d016202dc284845d88ca117434f843081970e7c033855b02d21d7419582890eb20e1c1578271071a064c7cc8e35001a0ac47758bd105ea027405880ca8a131424283817c8197032c14e836884e30a24195821519aa09c40fa406785120e7c195800d00ce155c5a9875d0eb20e1c1c682af03261ae410a8cd505fa3bac04e46b9873e00340038c1905120cac033855716a61d641c382af02d6) (ReplayFast.packedGroup 6 0x25245b588fb1db53f765de8c4699b3135c4a4894f163622dc66c4ea18d263a827edc3150f122b7c54a899115862b4c6c38951163a2dac44583c9078e2cfc62380d501ba07727ecc0e301de246a7e8ca3b15a23c047e84fd79b2616b27eac4d71f8d262e271898a9c13050c0b94d998eb21e543cb8d410b92382428a4be79faa276c0d580db0b36366452b8c2715fa0e8450e82e717cd309e06d877d19ba1d2c6134fd59faa3f4657e83b50746287452b82011fa13f564c68a91157e16643be87a31286250458e88ed1b823c9405f8201040e28747ea839f14ad02fe3be85990f46250c5b5893716fe0cd419e80bf062e03743f488110bba33327eac77d0b321e8c4a18b6b163a24dc44283150792311c59f83c71fa703540ee4fd1988e2ef46ad4fcf82fa00dc2e684189e8b1e2418a8375111222144438b0f111e252419a8dc1079236cc4868f449bd31d642738eef0f7520de6f488369f9b16dc2e489549d2b1e3c74a4fcb804e00d422f4bd98f262f643db4cc9999214a40ca818f02e53f260a180cc9f8f036c5be4fc58b8e3ed27e1c3ab177d3ed600480131f69312620b8c4888972d542254fc181b6276a7dfc30b0e7d3ef624b85ce837307240dc809c9d8b1a747624701943a1c043778d409f771be43758d409f733e844ed4fb7881235026f1c0ef1bc53ed600889129f6713a41f74fb18b12168475f80f31385238e00480110026238a7ccc3a10f6d21164ea8a170b72211437a8f9898cf03bc071890e969f172c6334305860a06fc5a74faf816e1cda7d6c5190b322b4415485471f4d3eae2dd8d409d631bd47584fa99f5214d429d8a9c9f532b1c29c8a9a83bb06940ee4c7d80be02720facc7d0c621c940fa46b78d421adc2174fa78b12168428880f313b53e960d58d989e1708d42108f0a9f4735246fc4f799ef2250a798c0eb1e613e862dc85cd1a81114628884510a293e7e208865a9edf3dbc31048f38012004400988f292430044004801312413e763848eb19d623e66008800911c53e5e25b873a9f2b00241174411882e10447c9c47d1f1f004400983ea882717242094f8d8f723dec2da8d409f1717047c4c5b11a81374e53786ed1ba5011e37e84c30e69010e02180470a593e1e3dc86f50b7224a25e7caa9179e282a7c0c1e7049d3de65b58b509eef0ed45df4f578b8e1e2a7a8c5890a2d3d3e7a089eb0d0e27e27a0c68d0d122a8a751c4e11d4614b2796cced1a12277a78fc75d0a0e1972329c5170ca61ed278bc5891d7d3bf63ae86d70cb112562058f491ee5026e04d849482d3026c0b4410581360412422c09b10890abe04d82ae9dd7026c78b4ecd81363d02758c09b1f19399604d8f2c9cc3026c7d14e3f81363e2271cc09b1c7d09c604d827080cf026c0334c078136301a710c09b1d99369604d8e6485f3026c17c400981360022008c09b00212f6e04d8bda85eb026c17a492d813624b24b0c09b12c1004e04d801285ef026c17b4cc981363322410c09b104122be04d88ae9633026c58c41cb8136072a5fbc09b17ed2f5604d8bd4813b026c04e4d6f8c621bec6104d6181060ac4690803102f9104e07e84130a2d357e0ff82129abb0e8c5c64d278a1e00cc2884d1b8b6a171c6a04cfd8a1e14445f48e3899eb2c843244ce18b061d8a438c8710669335631b87951e99334e3c787911a8133063c788d0997f1a942ea4c9f8dae283c52b4c6b993e193260cc7d71ea11a7e54b869f15492cde6e28a1f0df62bea562c83302792b063ca8af7143e2bec31b8f4c957b2bd456e8aa718ee2bba55ccad113b6172c57e44838c0e120c3054ab58f261eea53ccad313ba17242db8ddc91df172c2da85c711dd298e57e8a1d15f21e4c37f87ba92d317644b44a5d8f9e0e5c3db4a2d8fea228a4f7c1db164905ee03f817a85ab0b541c449a98b1232fa38ecf77067912d6486897501aa0cda257c21d045a13941f744a589ae17645be446b83de093a1eac9511106341a04dc4af096a2af42358ac10e3a2ad44d4836706be27bc516809b04122ae4252873b05c20f52252cac113520d9c04d8ab906be28b44f78a5d14c62af453c84a50f9629445624a5d94ba2b0204dcac1157a1a6404d471d958230642358abd095e12d456086a50e6a1f6438e89ef0f962b145318b37157229e42528a50972f080419e4a0f8b8a0e8c3de49e98452330a4e6cd5f0d051c360d68818854f0a9c1c64475847a0d42239c31b069511ae5608b970dae2af4239847508d62ad46b286fb107e283c3be870d145a08041898e208e1b257438644b19cc2147a235cb970dae2af44f484b108d51c361ac8a6289631a6455c8a0f0e1a12c41ac82e714c51c365078a2d139a2922258cd39141d11ae31e847508d61c343e58a0f040a094c36b84af096a1cf4170809b19822ae204dc4b1013612d463549e9972e094c55e84b108e6026c25a8dcf1e9e27a455c869918d71d9433c8f1f0c72093a4f4c6d713d13146104826693d327a460cca2d06be26a25e8c23512652e5e38e89ee966f12c425a876519c11c7638e8ac0939b24044e68a6314bb0d944d449cd90a608141738c6892bb0b9c3f2c3c7166e30fa094c129004a019238ec367135118ee1048c2b149112562e685b900250dfe10b82150e150c3e04983be859f15842a5842c848f0f1c59b8be283eb1a7c6994169873e)))) (q (q (q (ReplayFast.packedGroup 6 0x2dfc74f8c310f8e10841a5833f8e1e08d433e414580aa0dac098812f025614cc0a283110eb60cfc1928341157e2a445d08e0d14ae2a9c00b8c89143a212c7f584e899131e246ad888f112e2cac4428b7f11da0d2c1a683751b6604d406181771a2e162479244e980fe3f3a0a2c0550cc20dac091812f025614cc5488ba115a22b745538b391bc22bbc6c58a1d0ed226345488abf0692089c10c890f09d23f24066814514ae1e246d78afd1d2a3e8464480109b171a341fc82e7040a0f1c447889116fe23ec68a8d8b0c9a165c2c587411fbd37f60b4890e9bc31da43188de096730e6c1d983af14ae2bf450e87891ab6166459c4de199460d2450e822d043a0b9c48783c709d23f2444780cd0ec6295c44281350ef637826dec04f04b238c41a54d8988061932425c07f02fa05cc01b857f1f7920362ee85d707f223ec3268d150e82189c2cb85f90f8620ec1e68dfd05da204202ac05515e9099e11d88b080ab29c46c4836b13fa0154188832514ae31cc5b98d8680ab36244fe85190ad20dac6de84330bb204ac55f898d17562bbc78086890c4a08f47548afd1096223c47c83b31caa37041e48349035a07dc3ff82670c9a203420180549b7b36244fe836b0a3215a42ec812b17563c0457e8af9076636f41e38f59911e3aa65958b7f1eb1362657a8d8917422a9a6c4c123025e04ac2198569085e29c41b58d8913fa415c82c87551d51416682b8ea90ec214c461b8e8302e6223c1e382e720b2383282bc3af202a2bbc1028a1c9d533aa480a4d8986d627f434590570eaa2b4411e8af920ba0d246de81f71b120f1a830c3b11945415e82b833f1d06223c82fc3c71b7a2be282bcad120ae41761cd83b314ae2bf42cc8c4ca02b1a2c55f8a91131a2b4457783f90c4a193447c89011656240c5bf885318e62c1c604831d063e30c4389804f00a2405200cc38b05da006282dc22d043a243a82cc07f14393a0e1888e82a0af0d24116821d121e3c6e2748f1b01993f262748fc89b7b0b841738a1d19461bec11482bb00fe3832597c23d079a2cbc4498311109e36f41a44f139e2600d42895055803e076c0704de3881e08ac6f150538a6a2b4265ec0f3197940fe35a903ea0a303dc4874653944e194a827c00908354136623886d161e22144498dfaa0970b9c1234e77862a39da705c8c71c15412629a8b80a08f2bc45598983150e40ec4ea4eeb8eb21e5477541af8c6e06ba822c0f30b9614442718dcf2055410e1d08a00a0830f24447889116fe2c2c6188334a05703cc815503f8996118a7e3caf11e022b5a7d4c5d91f52135c7e389d8a07b3a542888f578b6a3d5a7f9c0f3076a172c8158a271fe540ee7569039928640de58e8b6b1db940ce10083338666356a818caf7206240ca81acd5b143136366c68a20a067250c756503196d62c744c38a8b156e3b720cdc19b07113fae5df8feb0fc540460a090109dbb35f438ec71d06323b726becdc11afa0f2260dca6f14d6306c7a3502f89062c0443c502d88161a9c22d502b8b960ed451387ba97a718943448bd29e8f1a9c7a35029937a3ab450f4fd3862a2c745b5888b1fa60f22813c5fd079134a66c38951163a2dac1e48dc11caa34a4623502581b6166c1e488511121408e40e88889fbb3f741e448cd81b62332810c3c9078e028c17181b0a03f007c070492f87de24ba405c7c31e221c440ad47bf8e821efc336462b8c561c4440d880a984f169c6134e779cee311a490c3b50f963cf437f878f0f221ef42e68920a03b1bec17b82ba921b3c0457b44c992f62abc53f8a9d15be2b643be85991a1e24dc4a1893d12822dfc58e88c311da3c4472a8f25017e20443ff81f9040e243426484db196d3e663c98f98a037276c2af89ce90a32c2c58d8850a0332b742af8ac6a02f0b9c1e3888f11222dfc5858c3116a140563f485dd102106be14686d4814b02940d75013878e0f2417681b087cb0f941f38a7f0bb2147a808c1b502e5403e3dd87b90dee1f8a806c09f036137ee3c48315079237046fd81b101460f1a805c74f1fe93fce7f987b8894f0f34241860b05da129a63ec04118f940266ad8a129a03002c0a18d010139401e37b86a70cb140163828de4a00716e40bb500185ce28527ffc3c707920b9c0d589bc9ffb1f0c3e3877d0bb22b7a791c59b01b633e26f7cdef0501344605e80e0835306a47914bd98c6234445ec867e9afb06840d387fe8e3b243438e4317862e0c646be4ffb8b1620ea74fc5d91d3d2ad63848ab48e3b1c7419a49c193a2361c4e04feb9fd636fa64cc59b1636326468a80d301b207ec3f64feb9fd63fe624b8b9a9feb3fd43dc4ff795be361c52c4a039426361c5014fef8b9603cc0be878f0f223fbc6568411093610727fac7bb1fe71bfc3f14fd3988e2cfc1e382071fa535fe1fc88fb163608246bf4d299a522cfa7f8c1dd078d3fbe3c8878f00123fb62e6808102f92f6634887e317b135fe3268d151ae2189c3148d7e9a2b0fe447d8b1b1a2a32527f5cdd10fc62efa7f4cdd10de23f9e3f187b69fcb06943034b9b9ba21bdc20d8035194103d61d8839d143a295c1738b9b1b0d039607280f5121d3f8e3c987b69ebb1df47ae4c358bb2361c5b88c3491ff23fc3284fe1812201a2757c20907f23aba7eac9f313e226ec2ec8fd49fbf1f0c594c8b11b822ca46fe4edb92a2) (ReplayFast.packedGroup 6 0x2bbc7af83af1ffa295a7afca77078e0bb47af4ffd81e6157c1928cc3044e04bc1534fef9c0a2be24b8c55f147636742af897115f9128625080549b3b151c2af8adc98c7403c6ce87590f22104428a4b8b8f263fd2250c5cb01e615742af812f06d60ecc7f787bb02fa2e2c80784a10fc61bb47fd8c630a2a0044009847d00120fba7fdc02f08393c9e34c8f269fd712242b98df2919f27ac4f98d0d13fe27ec3e588ce9aef189c6bb4fc792862c746ad4a8f951e28a46868a3c951f17641898f011fce2a545618aa913062bdc2648fc7151e0cfa264c7650d2613227f3c03b12d231b25d5cbab1431029630380a50c093f7e19681111f913d365a88a04945b28b42134d798f263fd47d086370dea3d347f34ce595fa05be3be859902dd2f9e3b4851917cd110e224844304b2180c1e645ff9e4a38045aa84490886096425c83cd1d3217fc3e24be794760c4c6a98a1d17ce2a9c4c68a91157e33945778c290d1a0fe46bf887b11d224d449982371fbe21d443988c71642325c32684f301aa03743138d789fbf26345488c4717f6295c06a80dd0f261fbc7fa882b0b1238040864ce58626354c50e898d15222afc31887051fd61dec3c987910f1e295c7d08d411fa6054c4a887e30f861a446e88ca10e1e12446724d539aa6356a7edc7c70f0a22c20c6c18d077d20961fc8b1b1a2a325427c81fb0416136c3f7882501bd339610d8ce49b9317346e44fcf95a2176426b8abf1522263451d8af51a0e3aa443e8969111e22fc473894b021630543e387850f0e1c4c2538fbd835a206474c8d750c0a120427c4be794762f9c5534f8795ea386e3458aa69c2330a457a9015154d1cae31e8a3b15ea0c4c683887b165621f4443888f1296356c50e8a431b8a403c57c85cd1f421cac31986590cae08ac20d4a43931a2a443bd87910f1e1f146a083c908fe06b4405472b8dee3ddc807872b1f4218cc36a8279051a1dbe6198a5680ab14cc02a8a691c22154c2b38f7d06be1dbc3ba877715aa28cc56484d7153e27d470d8ae309922434570868d07f23c9c5748a43076a40047374f2786261df40d18a4b0c46207a521c7b70f721b5c2c48a431da9386e5418ab11a0e29445958ae9111e2b946ad89211429384602a8ae699eb051c8014a5986361e242398f271035284633f867903ce386a505c32501360d2431181f70c990c76651875b1fd5026e1928b7a8033240c595823d18e63aa423a8b07063a0c7c0c48713021a209c41580190fd1015629980550aa6159c7be835f0ede1dd43bb809b1446299c53285d914be27944b58a5b14c2260c53684c9067e29aa4c1c4231a0e384474f409b813627c44f989e109ae3c044ff88cf0992260c1d183b5016a3cb43c48e770c46068a4c1c9e1121a05144fd490d8eae1dec0d148cf93d627cc4fd89f908463a7c467894b1b0e305405a877b074605163dc8f7b0f6e16e437688da8137026c5178ac70bb2405c508890d13060e7c0a2498395a625c652589511f35243605a8d87108b292c4a841459f321e4c3848f8681370514264890d0bb2026c514897114ea2a647808d29155202d41d187930f723dec3db85b9202e282c0b486f500220024446409b8cc2026c4228a2507ca292c46a48459a1a21146c5898319ea28f47ed839f14b1260e1d183b5016a28044af8a0d1a51211651a8ab313063f1c69483a30169026e6868845152a2a1c346809a908b34342ec8155108a1a3404d8a3d13222b0c19f4d0d8bb2166466c8f9a867f1a346bf887b129224cc19f87c699eb3c046c58a1e81372b5c3ab877b0f1e38740d18d8301362c9a56bc3f909ae17643dc87b70b121b5c66c84f9182a23143a08cf4908b176451a8ab313063f1c69480b50f261ee47bd87b7202e2112486ca31155e25ec53f8a9d15ae1a346bf889110f625248048933046a19fc33e87570e1e3ff456d83b51e7913263188e1d0cfe001c0f38d0c828b05142ec84c9121a28a45518aa11d5230d64368b44921b1764485898715162adc51b890d15d634a47a78d7f016a22441d18793206a2eae79e8af289931764264890b1d5228a44b88a751532223c7808d5b1a522aa450580b516db1c147cc44c98bb2261c5458ab7146e243469480b507461e4c6d28bbf0683405c50d414594622b64557897b14fe2a7418984c918e61a2c43d8b2b1afe223c56b9009076a369456d405594e227f40a285190ad201541b58123025e04ac2998abf15222eac1a08311064a383452b8017186a361c0858951163a220c74b8c8886832ce44c68a91157e10cc330833102aa0d04577802d16da0a9c6f0ca5706363782153c169121e0a9c1a44de189ae17646c38f0f12a225244a78627163622dc74f84271106378444e85971ff50a9e0a180cd02e61d641534b6d844e0d22016caef167226345488661066228741a4802d046218e40f482dd14ae361c5b68d5a85bb2874173824715fa1e4c1c68387028e05041df809305ba3ef404d86d51dde2be27dec17d0f7612840434de189ae0a5c20184f8805b135c2ec8155002e00b40be85891bc20a5c18e831f18621fbc4a488251636037c27d429786960d3411b81090fd21fbc44e8825084e037c14b4de189ae21ec4408969163622dc08484fb1d3e037c21388a1104932261a5834d0212345a1a0cb390bb21a546518a1d05ce0f1c4478b2b1196)) (q (ReplayFast.packedGroup 6 0x3c418e8af511322a9c21588a310fa252c3e2877b0f12295c192819b069204844e68a0b979600d423048a39146295c239862f046a041c0eb89cd8d362be2451c42b15de2b4459c8a91157e1e4c6bc819b143a041c09082e7069a27341a88749063e25444a48b1d11f60f340d281ad1a2e005c10586851795226657a87691672263454883310a761a341fc88a310f621f447d8825129616243e288990f12295a451c3f90d1a14ec57a8769167226345488331084a25444a4894f163a23ec41288ad0b12226452b84731ab618bc2218a1d020e10847fa87590a5922663c98a0b0f7237a43f1442587f21a3429d8af51672263455f87c518621f1c3a087430f121e141a58a5704760c946bc8f53143a2c7417383cd0e2a1c3448f431d847a1a243128ea9120e223c47c831d084a2274451820b1c6231cc43f88ab0cda1c4c38683c88417082c6c4431d8d120cc429d9015193a07dc36b834917760c442c48c73104a21ea022cad11672263c0788055008a174c5df8a5711321da4253831d143a356c4478b2b0c5e2a7c08383490a5608741168fb2913303c457a88991656223c6ad8a1d17e2328c1148e0f121e10e42a9842e977f03c41f2832516fb416c1a4404595a22ce40228af51d52223c5be4899847a31cc23a84730622041c52b83491f92416a022c0f1094e011418e8a57143a1e2444c8d5a96fb2b4459c80f120bd290e5bf8b2b14852a7e1888761187a0d32521c42b1a161cae08389cc889717e42fb83cd05da096422540458c621da41d980f107ca0c9404d8349043a08b41f683ef008a2f621b7c9fd06de2afc548898d15a22b7451d872b1fa234a47808a5715fa35e45688add0a6a176457a890b1f9d0dde2cb88b086df27f41b78ad119ca28ea1b7c9fd00aa0ddc55f8a91131a2b4451d872b0a760ed45538a4315de30a41b784f78d12341c312887b161623ec5fd84f70c99290e1da898f14850dde1bb83b50e5728ec50e83131aa50dde02a872b157e2a444c68ad114762bbc61483131aa6287454f843315aa0dbe57a842b06de35e452b436f86261e246238fdd1fa639bc43681a5035a25441728b2b110a0e2c1bb89cd0f8a20cc061836e95ab08f43448d070c4a21ec43f8881165621f458d88fb115623b4447894b14921934337866d05921afc1ff889e953f2b445f38e10939b1da41a8834d046a1d1461887c30ba61c3c4e6419b9a162f9461b8761033505ee077817a8e57263c51d83131aa628743958a43894e2bd4683887b165621f4585888f1296290c8078bbf1f421f8c319900703ee11e462383e514ad1cae5688be70e55154e02d8de2894f10ac3b486950c623604508900689070d2421cc7551e510f960718fde85931f143e387430f0a1e1c38984a7034a3ef202ac2c90abe2b9c164855f00aa29c2133c23d195d09962ec81a916fe232c5958b03182a30c43e3826702160d2c163859f1d310156164855f13fa015416484ed0a8e15742af901b04ca2b745538f5d15f9099629982c90abe151c2ae805509da406c1f280f9154e14cc1f28add0bb2242c57a85330356176455f8a91131a03d42a98aef0d1a16b44478893112e2cac4658b7f109e23b42ed8f1d182a30c43e381a90c16120c64484391d32082c132455398c6142c68d878f1fd10f965538add1476176448581ab1496202446a88f112a208ec1f2858f09063f6c60a42c980aa0b244e98b7d0a66159c7be8ac90aa62b5426b8a9f1d070d7c5194b2d965a11ca6cec6a51b492a7e54f89f51592036c58f8eaf10da2b8459584c91a0e2b8a5bec2c915cd2a6e17681a707990b2602a85330592270c53885530ace3df453385d915362cee1af8a229537297c53289e51e46036c46688c908462dac5368bfb099229aa250c8bf118623ac133cb7f16561f147548c310f8e18143c28787069612e413342c980aa14cc16489fd0aa63f5421ac35f13c10b2602a82c91efa159c2a98533086a12824e4c35f146110d60d589c914f62aac5638a9b0bb2242c56684c915961a342d6888f1122225c59588cb16fe23ec47685db182a3c7461881a90c1632243a08435041619324e4c5ad1122225c58588ed170217641af8a310fe7036c58f44a19efa159c2a98533203627444e485d91216275c264835f09411c360d2870c894327244ea89d10bb2242c4eb89c51396255c4df8fa90d320cfa164c05505922b4457e89db0b3606ac220cb3b1a1d0b2602a8533157e2a4456889db0b3606ac1648add0bb2135c8248a4711ce23c43a28b2b11962c745be85db079a03641768c88859301544ed84a115f21544553851903562b442cd898d15222afc29985ad111e22444498897163623ec42788ed0b1e2e043068f250bba12e421e8a1d076204ac2208aef0d1a326470c87ff11661afc36182e504760b22220ca1d1c0a328c7418af4887b2c6c5538ad10b360b9c3f9843d15de1a341028d14887b2a9c5688a91157e1bdc6ce8f87087a110465084f903ee136c68b82609b3b1bdc4c7898d15222afc00c8af519422e6c0fb821d045a11b413180bb1a2d25c667187c2807700ec01e8350894314cc5688a3b13b606ac812405580aa157c57380550abe29c402a855f094227f42af855d0a6625c46ce85d9157e2a444c68aa715fa242c7cd8af512a225244a78b1d110624e445b8d5b0bb62c0c50e81071fde) (ReplayFast.packedGroup 6 0x17ee51b8a971471176e1d983b51401066e00d83a30f26066c2c7c35f068228e2232c42d09910d063e58ed30f721edc2dc86ed12a9066e3c983a30036015480b819b0682119429a84a794263cf456d446586260cc43c983a3094e05a479e84bd0b1e06340658a8d15da2b6c00a85db0866119456a88e715e62cac4658b7f0d3e17de4998e9f1e161f1a2edcadb15da2a342c78313097a10b47c28aa513062bcc56b8773067d06363c983a301c60cb40a18e49071a0a34143818d02e605dc04185b90021163e25484ad155e3a7c5b887c6897b3f9c4bd44a7a02e1e4c1d18a1b0f961ee43db85b90dda23621a0c01b074610f43c9834102d236fc25385cd0b7200541bbc32d02863ce40084341874610f41a0419ba02e0cc43c983a30ece0f9425e83770a76163c0b48f3d154a032c00a8aed09ee066a2c7cf2d142e13dc2c7437787ca12f43b3851906621e4c1d185db02d23cf41bb8aa501960054546898915762bb456a819b800603bc0cd8af288cb1e4c1d184650b121eec0bd87090dea051c004446580b601fc07783a30c0e18140cf84b702fa17342dc84650011066e0cd811f00fe1e4c1d1817d02e617342dc8c370282002437a828d0c6e0adc36a8e3f0e1e0e1c3e38b73153d0dde2198abb1f0a2a344c48aed07f235fc448887b114e23a44a48d07126a24cc3e287c704761e143c383770bfd176e80b8f2d140e257c5068a170bb62b542c745dba02e28344af8a070d1a35fc43d8d070b1f286454b8a1a896b12d450d44bd874610f41a084b582d20054253c793074636fc2dc85cd00fe08ac63d800889031df42cc87a312862c746e08b6b0ffe12d405f44658dea31ec7cc80350ee61192224c4db198d10f63e58d9c884b1e243e28fd312a1006e00d8a7085bb08f469a42a7847a11ca052ce010149006e00d89fc808b029c047886b05dd006e00d81ab15222b440228aef054e176429a80a981520b745c342a7808a2bbc00d81ab00aa0a5c568859b08822bf44c68a9115ba0a9c29d8aa70b5a223c59584250ba6177452188a315e910965bf8b2b1d521f146188af50ef61e241a68a57020e0e740cd42a795ba2b442cd81ab08822bf414b898d152216b44478891112e0a9c5958b1b11da28745c083b10ba6177413188a315ea290c553868d1a2a2c5c64a436f8d1a32641fc887b114e36f422442dd85ca166c0d58b81148e239c47487430f0a1e1c5bf8ea916361f1c27c83ff1161011600d8ad10b5a225c476804501531764824404580362b442cd81ab08822bf42d6888f16fe2cac44a898d15222afc56e80450a762a9c2538af51d5231cc23a85d70bba17ec3a2831f0f863c440868711104e20ac41688b91c620e2c03882ed009602a2022cadd00360154568859b0356110457e82970b5a225c47688911636223c5958b810ba6098c1538a1d076208a465180cf01ca011428042a7912e23b45688b810bba174c0d5859b0c1a163c56e8893109e2244447829708822bf45488abf05ce0a9c57a8a43154e2be4792843c854f224458d888f165631cc23a874b063e2dd427c810d0e2212043fb429795a228ec147c0db03db21341e4404587e6401200dc9db13fa011400d8ad103d32b74016cf0115f9006e568804506de03c41988abf1522263456e85d90a6a135c1478aef03d225444a78883116e2c0c084801b06220c94706834b14ae005c11b8f0f1aee0a5a00dc5350bb207a44a88883129e22dc58181090bb62534455894911f6214c58e8b7f01e20a3c577898d15222afc1d98331069207dc0f68af5003600b46bc8de0805b14d450e802d04630b9c0b5401b91f62c6c34683f9104a35c432686510b2e162c3608b05107622e46f9823b10221c34027801b05da12f440741ed8d1218946398b070e2631a410582ed1cb107a60788535051e2bbc1d980551b0e305452b877b064a0d242fb842512d2041c0998027054e08c40f681e905b910961d98d8714ae30543bd83250bee176461880f10a6a0a3c5778c7315ea10946bc802c8bef263c0df8bf7028e059c3dc84398f760efe77787e2851f17645488abf07660a3c4a8894f163a220c45b88ed0bb62c0c08483bf06920c443ad8e0d0696403c00b85891a2e06b4303429792a2220c639853519b20a5a1dfc2291ab62872147c5d90766361c60a87c714ae1dec387832513d2403c1a485cd1f42087411686330de21b54487828f028639241df818d0122021c0b94045808a27f2131c755153d01161b780f100aa2b4459c804515fa1df42cc825f15de0c7466685d304c616643be898d15222afc6878daf126e290c553431d95fa252449c87a284bf2efc52b8c4d1a1e2bd44a18b1d1ab63fbc50e404595a20dbc59c80f100aa0114577831d0ba6098c330876919f6097c553842b0872149c1a4875d139a284212fc98d15222afc198853b0d1a0fe4336887b10fe2cac43e882510022194447894b0bf217dc40683cd04be1132336c53b0ba62a4454f83490906362c50e448397e2089c48742638bba175c2e98aef15a226345488af5047a1a243128899114621ec43f887d11f62004455894b0f7e19b43378f110e221084241864b0c9a098c24382ed1be1228e3128689047a14646398475063e041c0868529104e1084718866f1666082a44cc433202a10bc241c1f709050c765778ad1167226345488abf0a32))) (q (q (ReplayFast.packedGroup 6 0x2d42138d871e1e253c33388b70a3d014e22581ad034a1f2c330831312b6279c4f687790d0a1a9435889f713d610bc31283f90a76233c27b84a10b2e180c2a9886d114a23e46598337089a24c40ff80d508ae014a2a9c31316562d6c49982431d31128629d84a1117e13e227bc4d50e8614b43e28107096b25444418934894314ec0d681a516562dfc49987c504861d0c74c84b91de5112e3e5844b0ef21d3c3b3814513e60e8c1e48d930169112e3e586a50d6227dc4f583f90a7605bc2c490411e5a0ed46ab416f948e181c3a18b84802f006c02a801702de112c4bb8a7b15562b4c81d8712889706ac2cd828f08820cfa0b7c16f0e2616b4447836f9656341c6a2416f83560a3c0b7811285cb14ec0d583cd15360b943ff881116aa0dba1e7c0b505932cb42d6416f83560a3c2cd816f0f962a5c1af8a37047a17642ee85d312c6289451887670ef21a1435286b1146a12d44518e3b0f7d05be0b785ad111e3aa46a2419387f214ec2508f2109f105be0b781931d5219b20c9c1ab172905be0d58313079e410412a8808829f064c0a740178036015400b89cf0592112c4ee816f06a1112e1a88d130bb227443b3880d13b22754212c7cb17210b2600b801b05920d461af89be8593273c4e289cb12ae0c4c0b784251aa6277405a89bd03371e4c1d08f3d13b1005e00d819b002e2b4c3be82c9199a1f0c38985d715a62aac53d8a511496250c61f8d0f0d7e16742fc883b1012245c11d8714859325445258712802f066c00d82c90bb2112c4e4844b002e044e1af8a38802f01542258017067e0d7c3b385d319f61df42cc855312c628944b28a3709ee28d434c8351022628a21a8c5990efa14ec35c887b11d23c941a8879f127a230c47e8e1886a317642ee85d709561b6436f815b117208ec416834b06a20c7c08645538d4a0d7c4b28a3709ee1bec650855317e513de5008fc70f45005e3b385d90bba175c25585d3067e1df42cc835f12c6289451c84b50866005c51a8689114621ec43f893911561e7c6b986d90dbe227a00bcc4d016a0d7c3b38cfb002e041627b887a802f28944b1866118e611d418f8107021a14ac413875d09ce38c466f801712aa23d435e810510762804372895c896b28944b186610ba628a4217853b0a52149c08384d508ea21ec440887d163623b44a584f91e4a0fd4405444b8bb205bc56f83131aa605bc50f899313222a542ee85d70ba601543b38cfb15f612d457b86990c0a2bc42258aa9022710ac1828d0b0a4e044c3ae809d1c3a093433f444b8bb21774255853b07f21a342ed889110f6229c4748949126a24cc11d844a8c0b18f43188b370cb2195c2a9c22b04360faa25ac5d30ece33ec1898d53143e1984683880d10fa2bc44a58553016a1e2425a87c28aa7264c0b4839f123601fc1158553203a10bc08985288bff181427c8e9f096e33ba164c19b059217fc00d46b98a761a3441245ff867e1664666894909ef24e468744278f1211cc5b987c4867f0d7c51e42c980360cc41898d53101e2a544c88ac3143e2bec21280b5067e2b7c29a84d705922bdc56084f715e217fc21984b1084e21ec5858b44884f0c4c49a89330212042c11b84268963037420186b8884f32243f482ed035a22741e68427096117fe29a842d151d13de3b281690df6119431885531b42246c7768ddd08870cb459a42c98a6a242c6838ea910fa223c45f88e712960b2219fc80f0626354c50f801b1586264454a8425016a05a47ec839f15f6015428c876707ca246c03f877315e213dc57b8699067e2aa4215805b1992282c08f884a867f13dc29d83f90d1a0cfc2ed8421112221ec45388e9129224d4499823b088617fa27bc2091a0e1a2427b887b0bb62b523b9cafb143e1bec3b9822b19422bda407ca4b12a233323b9c6a50c7a1d9c3308d0710fa252c66687c51326287c59b8789016a0f941cf8169123601fc11585530cb24074217875d022614b22edc53b1afd066e00d80550f36066c2ed80b50f12203c4a887c51b0e2b1c3b3835f145e35545678c0f0ef22a5c3528acd0ee62b2a407c31b1106351a389c35f145d176e0cd801b0f360e8c3c98d55159e163e3dc8f7b0f6e16e437689288337006c02a819b0b1e02d418d87131656223c6ad835f0bb6280451c87cb1e7a1fde6e48b268e2731cc336469f86be28da2c7c19b0036129e1d187930b1d066e0cd85d90bba175c255801b0626129c05a8789149625443e184b5007618bc2398a7718e608dc34f881f07ce136c5e28f448d3f1b1438a8919123e12fc38682091fb912d63c483131aa621ec5958b0b110e223c59f8cb306ea0dcc6e080d503f21b1c42c44a78626354c2ec801b00aa0e8c3c984a70f260e8c1898d530ba61d9c1f284b50e261fdc219880d17562a5c34f842b1436149c0b4875d1c3920361048313047a341c344862510f621fc58588fb11562fec3df84f310351fde1898d530f361fdc55287cb179d1fde104853b07f21a343fb887b11f634544d486508fef1a341fc853b0ece1dcc2ec85dd0956174c01d89351266041c11d8529085e2a5c5468d7f1122229c47489490897112c2ff47738626174c330823d1a0e10bc43d887f0a4e22ac26a86890c4a1efc40d471395da3cf450b44b5874610f425a419b803601540cd80b506361e243e28951110631cc525866d86be) (ReplayFast.packedGroup 6 0x2a7c595888f078d04161898069111e22442698b0b0efa2d4450f40699ab60f1c1e48967143d006e00d8017010a015403489f3086a17644ad89e713da04144dd81ab0b5a20244478891112e2cac5bf8b0b11da24d460a87c70212042c3c28787058e32cc58f81db003e1fb408d88b30b3e12ec3044105862603cc5a785cb020a02d43c48d8712a22c74441888b079224d41ba819f020e04d4099817702ea00a405583b50337126c0434105874636ac5c64069982e0d7c4dd806913c1006e0828085002e015400d819b016a06bc4e48fd706a106be65e84e306be36344a88b1d1ab628046e3902a83370d7c51885d9094e10e44478ea90bf5006e0828085002e015400d819b016a292c4a88d87138206ac4048adb047a2a5c56c419b8626354c5258951208a280a00dc4530f260c4c00d819b035616b44048a4b111e224401e823b047a23c44a88b2b161624d458f8335168a02f406781f7090614442c485b50b8e13cc0d787051d6113ce2ee85d9021a29fc6f68826835f1f143e386090c0e1e143c3870f095a06bc0858539063a29d45458c5f150d06be47981af15b1120e1d087930ec2138c272814f051a208424187bb1b7e3e72241c4e30b8e1ec478f88e2829f0e1c0a7838c80370c4c6a989bd1ffe284c0d5888f0bb23aa48208a1903ee3cb454b8c5f085a006a229c31307462e343e584531aa6286a229cb4f0f260e8c2e587bb093232f427184530dea11f2229ccbd2056019c0c684e307de1c2437a8008820b02141af801700aa305c042876709c2041421c888f04be17ea21cc5ad137d097e5958ea919b611d2082c055002e021460b8767020a344c034c76709c206ac1e4888f11222cac5858935163e041c067852d0a563afc2898579096602440c781330052114c03441498c72026a082cd0710f62cac585888f1ffe04143e586ff0ef23e6435280b50b5a24ec623410593b226245468abb1db9026e1958b7a810b005c02a8105013602144fe8afd15ba28ec7cd85d912a2252458e8883127205242d689da8293356c50e80f9131a2a4455f814915ea3fbc577825f14ae39547af425f875e03e41928e2f00ce089c48784e5028614445d385c90b6e047c6cc8376829308f46398475084e0c440838a571dce38d41138149121d021604289fc81eb0b1c334831c810b026c082801700aa2b7451d85d904be276c0d580f51fae295c0428f5904be276c0d580f501f217644c68a91157e1e4c042888f112e2cac47683bf16fe162468d8c150f8e30c430486bd0f0e0d341a5810b04760c721dfc5110f721eec27183be863b1c54458891f09762062042c7931ab60f3450e82e11fea021437f8af884bf0ecc65e85cb0eb2138c21c8d9a813727f404d8017020a015412f430f96562dfc1a68e5b1999097e2708afd14761df416489db1f4e0c7466685d304be295c6268d0f15ea24dc3b48b2b150214aa12fc30f04be2bbc07c898d15222afc2708519064a2d646878f13126e250c521885315ea1a2400c430f875e343c7e38a1c859306ac2d08440821f2f94215872a813727f400b8055020a305c2708a3b13b603e40d585111a3613cc577810f15ea1da431b8e950136295c3c485ad111e2cac5bf8aad153d043e2da89db035603e411e868908ae28741d88dcf165e0b8404282c914ad02161d88d1b0f1e03e47178325051a120c1138387056e043c187808489e7138407c85111a361e3c2898c49081638344c0876915ea3e1c22b90611439115e173892b165e0e7452b41f58b6a1042082c33106d502965398a051ef21e8a00dc6930c621d945088d830de2361200bc01714ca006c02a845714e6166453780a514ce176429a84d71f3634344a4894f14be2c6c45b88ed0d6217fa052c01714de299422b801b00aa2cec3b38a730b321df44f2896b14b6298418980a50ba6175c3018699020a29ac10481f5161623ec49c8bfb0f3e035406e86df1be6206c26a84f30a4e1a342158a5e83eb21ec4a4893512661f0c08382350e1e348a082c69914e61df43b38599173a07d452f853b020a18c449a8933020e08d4295867b09aa1c3c39287c317e623044a4460394e629b42a9c1051a0d02963be831319ba16644b58a61199a25444a7888311da24d46838933020e29b411a823b18ea297c29d80a488af006c00b8b3b002e299400d89e500aa115c2a945f790da2fea2a9c553002e299406d89e5003601545378a9714da3aa42edc86d163d154e00d801713862cec00d879b002e279402a855314de3c2454b8a6d047a109c51f83a30f261ee43db85b91ba5154e53289e508af176453387670f3629bc7848a970ef229b4352880d14d505164b4893480a714d459588cb16fe17da00bc01b002e27c402981ab051e10d2029c01713e2006c02989ff086a16643be87a3126e250c49e8b2b16fe2c745b588c3126a24cc66687c30792395465982c7035a17f40ed845680a7005c4dd801b00aa014c21a89f10ba617644f989fb06261d9c3e58a970ef227e434286a50d6227dc4f5842f0c4a0fe42948527020e13543ac8935028a21ec1da881b1e5a30ba029c01b002e10d400d801713760154029851f93f22a5c4fd4053802e006c02a805313f5128626b84db0219115e4ad89ed0ffe20a4225811b021a037467c444b81aa350a029c9f10f96014c3a78767028a27cc77c83a309ae)) (q (ReplayFast.packedGroup 6 0x21d4587870f16fe231c44987c70f860f24052c5f919c5026e57c8661085e146437b86a9157e02146598b1f03ee036c4ed898f17ba196432f8d4b0eba1d7c31985311e363e8461b83f1005e05d2042c98d10da2c3c5958893126a24cc72a83c7046a090c17082eb0ffe09dc4148225042e043405d890e80ab0e8c67a40298bf23a643e24017802e0154519835f0051015604284ed002e29a44fa897f15062ac402a8ae90efa29444078a4b1286254461f8d0f0f861afc2448573116616ac52a871c80ab00a400b8a6913ea0154052897f15062ac46838ae510f62cac585888f1ab628544908edd13a5021600b8029010a3a0c5648ae90efa29a44fa8a831562292c5288313128625446a98c3f1a1e1f0c35f84890b221f9c4888d030dcd021600b80291d06005c0148ac914d227d402a83131aa62854042809b15c1021600b8a6913ea0c4c6a98a150052015438280a50626341c572808510f61a946298bdc8137026c052cae3152e2b9204dc79b047a20345728f0d084e1bfc7cc8a4e810b1e6c5728f0d172100a600b8ae68037214c00c401780aa005c00d89e5021e00a4539877d010a0d7c511831307aa05242888589014a026c535820910e1026e28985110eca31245ce86930c62102c3f086fb1b0a284410d842d1212026c2bc8cfa82930d7c51183d514e60c4c3be84e114ce17640a48a6b186a2dfc3e2414989ca138c3b2896d173a1a4c3f081490a0e104420b892f0dd63b3c0f38d84810b006c0878085167506be45b88ab035d021600d89e514da00a45398017021e0154131808487ab29cc07983510b42270a131c26314e60c4c5368fb106a2144c15c83f314d60824344862518590d460678cf685731d9c75f8513081610bc728852d03322902131ca7314da1384042c08514cd052628b8f490b121bec052408587aa3e6a014c10f00362cec0428029021e006c00b805513ca052453385d914da10c411e8d0714de21ec43f8881161623ec45588b7035e297c3588263019e049c5fd8461081629aa131c51318360fcc5e941af8a721a2c2118ec8810b006c0878b3b003600a453385d9021e279400b8055010a28fc213823d035d02162718759010a06be5368149952e29ba042c3130f363aa47848dd310da02143db409b89c2312420581af121100a600d89e500aa005c087835f14461d9c2708029019e039c07b8909013628fc3c484d310da2d1419e8a6b03ee080431a8a050e0a098a04dc4e10136052431a8a6d14d6097c2fb40298036279402a8017021e0d7c511876709c23afc28985b50b8e1e2c3c78029147e1e24269886d168a29ac624840b0c66260437881af065e07ac131c6590d4a29ba0d7c1111eea33ea014cebf0b6a171c3c5835f14461d9c014886d06262d440428a050f1e3cf4537402989c2144c595825f126a29b4083903d029214ac19684b31212063c0148132821f006c538408587423d32033c4b31309006e033801b13fe021416489ba810b019c00d89ff010a005c2768155021e27cc7cd895116d6220c1af811b92b6279c4f08313066a24d44998b1f03b6042480f410f81e627fc3be805509c21d9c75f858906be27842698069926e1e8a033c01b010a01a4033833f05920d42033c06900360214087833f00ce223c5bf8f9b1391019e02a8085003601a400b810f067e1df40aa8d5b00ce02d46e083c71caa0bb41af831b1462258c5158d8d0bb220444a88427105e2154441888b046e18bc1b98375021206ba082c35f1401019e3be835f146228047cd89491272019c1cf896501e6041428885130b1217242db8fcd0f3e1e5414686d706ee0fac03f803505710416033839f01e61d843ac84e309ca04141f7841300fe0024146838d1cc20df415886d7006a3d443cf410f80aa005c042801b00d203cc27087671d7e010c2e485b706be255451e811b111e2cac5bf825f199a28dc2e98637021e098c187876306361e5405a411b81e63afc2db85c912aa1af451589630b12138428987670086356c50083c7079237041708a390e1a247c08d80b5086b1df462687a30e2a3b1a08dc3e5073e019c14683eb00fe24b2034c01b00d20c4c042801709da015408d888f11222cac5858939007624d44998b45046e341c5a88335208e40a421a81f7087240c46c28b9d0df61f8208dc5ad02362772082c067073e1d843ac84e309ca0fbc1c38413051a0022034c105002e055400d808509da01541898069111e22445958b0b007624d44998237086a10e61898335163e081c6884435952a1df46da4069862605546ad811b13222b0c56f80690bb202d47fb8789084e37041e483c71caa254411b8255035a2dac441888b067a0e2c047893506e60dd405e883310b606be09e84670501046e1e38967079101a60348067073e356c0798155066213b44c98adf0bb2046c28885130b9216dc53c8eed06ee0fac7bf8aa90a72242c560411b9326019c1cf80f30ec21d6427184e507de104c03f8009051a0e1c1c68e61125a2bea082c01701e6021475f85b70b92162402a84e10a261d9c0218155003613b4082811b016a1e24269886d111e24dc5a283c917c2067c53c8af115f620fc3528f47082e18cc32c8479022233ec0998fe10965046e07984e10a26010c1f2839f00ce0fac6248f7f00fe002401a8eeb051a0ae415886ef0d9a0b846cf87630966) (q (ReplayFast.packedGroup 6 0x42c0228a1c806f0a5c50e843913b6083c1d18cb314ae029c4364001800228ea014c34b01be0d32000c001002e0c4c55f8a91131a0a5c4ed802915ba176429a84d7028a04240858107008a28740528aef03b2014c436888f117e239c0a485890b2e162c01b811114ad052627d84f90c0e033c1fc819f154e018c0994053802e029457784d70a6a17644c68a91157e2cac4658b7f12663a7c3e287c71b0e19a43c28787058e295c18e8243006e2a9c2c483f91de5011629a85d9131a2a4455f81491656232c5bf805312663a7c3e3866915ea1a7457c4029852e276c00080170a3200a40c68a1d008a13d430081ec831b14ec55389db131a2a4455f8313002e02941218aef14ae029c436888f19662c7c19c83c7079239540ff80d50fd206b42fe8811057e109a053c78906262cac4428b7f126a0dd46d987c5018615d45e24045931a2a4455f8045010b21b44478b1f1caa03540a440458a7626345488abf16562dfc49a804515de083c6598875161e231c44983c70792395422482eb05c617f406a84db0f8a13fc1ff8e98808b2cac4998235126a041c5538063131e2afc31e86af157a02146598b1f03ee033c13b8133036a0be457c4029852e276c4c68a91157e0c4c0008017005228740528aef008a16242cb858b014e21b44478339006e295c59f84f101aa04463c48df32046044201bc0a50f36090c138818d121e016410f80ef00fe00dc55a8418814f402c00b80a515de26345488abf06262cac4428935014e06940ec8df301161dec7fa41d981ba100c5fe8338834b029457780c3034a090c52b878906e9069606a8aa707f202344648b6b167e2e2c52b40a789aa1d0c269408b86262d74269404595de287428c829713b626345488abf0626075c045886d111e229445f88e7089605bc053887b008a221c121811114ad029e49a80a7126505be2ee8fe482231e241e48ff1188d011643e894b10f6221c225831315de075c50e829713b6263c4c68a91157e1e6c1298aa707f2325479284f9019e13543a187c50f86174c4c28111008a067c0b7890f03b209c43f48a571b620dcc15e83c682df016410f84e8808b0f3430682c10089022e1898aef03ae287428c829713b62cac5bf89351266022c47888e911d62c745b58b1b1152112c05385dd034a36cc0b78a5707f2090c55340a7931a2a4455f810d104e20ac41487e9114208fc0ed82410ffe311c21481ad1872295c1e68243014e2a9c1fc844481172cac499893516fe0c4c57781d70246022a0ebc0dd08060ce45b1850082470c4c209408b9c0208d40838519131a2a4455f808b07e209047928af5154e1a8c0eb40298a3226345488abf02462bbc1078cb310da21d45878b2b16fe231c4498935078e0f2472a844905d60b8c06a84db0896121401441238a3218f421c8589201e1d643a7877b0f22134c778886d024607dc6594439931a2a4455f8313082610e44478e55029110e61898413131a2afc5958b7f126a24cc2248891112e214447680dd087111261e38e5505d60b8c698810c887308d44c68a91157e380404583f104823c9455e441381aa11221f8c08b021a08fc69843d5835a0f34053860c86730374725400180022ecc00b40df84c6037c27d874309421f0c41582c70715037e13180bd021a209c41588230716037c163802112e100060008ad08137067c02a4001800229c2046c0d51c05022e3fa87ef0fd220ac086808d011638046d887851ae9000604d8313066214cc00b80010ad212f455f8a9117420a5c0a2810913b60294577824303bb295c3c48d87021e25441088b1d11160f1c0ee83c884870ed4031879b04e20634487821f00fe31ec7d0817b028e03bc7db8036821f311c4a28d86814b0884121400181360cc400b85190aa22a444c6810f03ee0a5c4ed824315de07fc10880a5000224cc43d8b2b1616223c58f8e5501aa3102000caa715de0fe44c68a91157e14cc1298001163e21b443a8b0f16fe231c4498c9509fa0f242fc87430f89000618980d500021fd43f788471056043404685dd1caa0694122816f112618942788d750f0a2072052caef042207fc55383f9131a2a4455f8533126a21ec595887d1636223c4a589c71caa0f1c1e480d5035a1fb43ff82c10f8e02943e1429783560a5a121c705076a048c7d0878f0c660f547bb410f8aa2146404d8533002e0fc41218e7b154e2bbc1fc898d157e14cc6598875161e231c4498e55078e0f2415f81ad021d090e189879b1c8e24d44ed887b076a2c2c19c8c47019e295c138818d121e016410f824287e3263455f87050442104c1f88933196621d458788c7112616b472a83c70792276c15f81ad076a1ffc09188290b12112c0864413926a0fc643d8b0b19650f565f787e284c712b425587c6848704bc27441239d4a1ef435487e281372b4400b8a1d14e20c4c299809b0ad212f455f8a91174217640a2810b0212052459588cb16fe014c4998e9f0f8e1a8c091414990da223c58f8cb3078e03740fe82eb05c62c92029c5d91656232c5bf805312663a7c3e381238cd22bd204dc551154e1464299809b157e2634577820f07f232cc4368875161e2cac4638893126a24cc72a83c705d60afc087c38b1056043425080d509f9026e2a88533025604bc098812301362be437b8af5194237443b481f704de0fcc6598b7910da) (ReplayFast.packedGroup 6 0x1ef43c8878f0b9a236a172c7b90f26217a15ec15319823e8214eca390f961fdc1a042718f523b2a054c0010052266c4da81e9015209c214bc5d9135902a63e58297135e064c4ca859b0152033c1a2859b0f9610f44d884a5135a39d44d2868d1a2a22442d64297935e3bfc29d8e751349064e1d9820c81531f2c4d7895313421e6c05483b3073a0a3c0ea8995016a3b2c447889703561e247eb87b316fe23b452389ad0f86183473a870f096e269439a8f2509721a6440589b281531f2c4d789a1087a26c4106899503560a5c4d98a970d32064c62289ad0bb202a20c9c9af0356254c4d089a7134a15ac3468d150326146444885dd05c90a5e1068995035610f44d887cb0d1208f422b89990dfe3e641e7420d8f9608346a685cd0dfa1ef2147c3b1078e0b9c4cc40858f660212138c35d132d00a60008029133d098e5958d06848717342dc878a84831e4c6084029800200a44d540458412080448a4029808a00a205fc5a7088100a600089af13721664687894111da24f44618943163a24dc5bf877d12a626844d38ccd0f8617741208253034a0f1c22583d5058202fc408880510ce00a417742418b32343c49b8b7f199a17744a088ed12862c744a989a1134e265c6e081a507aa02fc103848082e32c7c0b88cb2808b000402289aa847f1e4c1d1858e808b000402289ae82f7376c7fc8dd0808b0114000823f076a0e844ca817b133908fe02281e9000208fc4ce817b132a26d43e58f3d0dfe1ef42e68d4c82f73bd47d240a78b9a16e47da40859b0a26ca022c001133205ec4ca8085074626744a989a1134e0112042c00103d226640bd823f133a254c4d089a7136a10f44d8820f010a043c053423f800207a411f817b132908fe3c989b5041b1f2c0feced30f721edc2dc86ed1f6907b62e687090f7507a600089b683bb1e1c2eb87c4837f1b847994171803e24d405e8170836b102c62f84af0a2506b606a8e530119066e0288d1682ff1cb46394171878e0f2449980a3057e27ba0b7c77d16562dfc07a89350a3633320aec4e117ca0c3a0a4c40101b213fa088ce31188501c63be831319ba18ac07a886d111e24dc6598b1f00e230fc687801f01aa16442d182130c5a076c40f8883126503d61898b2b16fe2d6c332893281bf21b449b8b1f09ea343a052cb2b16fe2e7c4994071879240840c184b51b71000600b83670001019e5958a5880b3335c20d400180022b9a029cf03169900b62718e928003005c1b38a71002e0d6c00b836700a6000402c8a3b09da2a444c68afd15ba0b247cd895116d6220c0168cb280b328ec00084e10a32014c02c801706262bf44c7877d0592276c07980671656029c18784d3126a295c03187550e9e041c288829d037e05c40b38bf680cf1df4189805d90da24dc75c40599476151c29984ed062612f45488afd20320b247cd814512a204245b5888319660cdc82a893280a7005c1b3801706b628ec00b83670002014c02c805d157e2a444c68add0bb214e4553806703563f5c2d68809111e22445958b7f10722c2c49a8c150f8e042408587850f0e0b1c8208b1f03b6035c3f487ed102220c4459813f0b3e01c40ae40678f3613b44ed8ab901e62d3c7f98a27077e102c50e83a315de295c107810e80bb01640298001182e2a444c6898f13b606ac2d68809111e22445958b0b126a041c270851909da32cc58f81db019e034406b85110fd216d441388d7021a14f40bf843300cd00b64998935005a2c7a02cc0530626000400b80a5097a2afc5488add0bb20514085810700b206ac2d68809111e225c4658b7f11da305478e87c71602182c3c280f480b31e6c27689db157203cc5a78ff3144e0efc1d18a570f12361c4a88b1d11160f241ba819f026a04cc0ba805900ba066a052c51909c2305c548898d13b606ac40485ad111e2cac49a889711da22445858cb3163e076c00f80cf01a21fa428888270b1205bc0864053800213b42998547062612f455f8a9120321574553809b20360514084805307460ed452b8a1d1b0e043c10681fd12a2038443b409b828a042c2ec80a480a714cc00084ed0a8e40640a281090bb22a4455f8313097a1e6c80d8ab901e6318c57c8aef03ba1e6c3c98a630f76083c777809b208100b605e9054805308340fe87e88003005c000836715a1000600b83670052000400b8a71176600b40d683310222014c0bd839f029100a600b836701bd00862cc8d0f128223b40b7893d1186379c3be893716fe1f0c1318943163a2cac01d83c707aa0b0401488110e9638c465b802109f105ee0d5828e81bf000400b8a7102f6037c0d6cafd0353166468781a5926e250c5bf8b1d204e333206fc0df03d106367808adc81bf146457e89db0b3206345d983130292343c43880df128607dc02c80ef10962c7462a418d82222eca0bdc1ab051e2eca088cafd1e0204420a4cafd0efa16643d18a57014e24da088c31315fa16644388a1d041e10e206fc3e51bf9000600b8367000102960d585ad1012223c44b8b7f11da30543e381a90f0a0b1c817400180022b4201bc1470b7205ea000ca71002e0d6c51d8001002e00dc29a8abf1522263414b8053031a0e8c50e8a57014e021201bc037076a014e14b89da806f00dc2cd8abf1522263450e89db0746295c022c789010a2dfc60a80a6806f0c4c2098037028a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3aec01089970aca27b44f3895b0bea27e4217807109aa135c4f987670a4e174c27b43178042038c18b8041898e158435887d7055e384c2318041025a12f470a861f128615e458e82588983384c25d44bd898e1ac43eb8c3f1a1e1b5c2c4873f0e6a385416881ca8977131c2b086b108b6118c0968efb19e2385218bc0fb062e038a255c4d310d912a6255880e88bb223c240431780421f5c18b854b0baa384c34286990d4a117454c8a7514a22a8a22ec0210a960cc41e1845d1f2208241fc84a90b1212ec2e9880e897714a408f861a89531df443887a30e9224f447e864c88bb1df44d98d1f136218941fc864d120223f45b5893d066a0cf4687874b09ea117218bc42d062e2a6453a8a9d09ae294455187651e4d0c5e3be80210fae13b424284d70a6e0c5c3b2869908ca1de42b2845c862f1df426b8537095212ec18b83e90626292c40f44a9895212b42558d7a862f0c5c5288986862f14dc613877d004217d425c8c3f1a1e168c2c88317122a1afc42287c289771df41048f4f07f23b6c3e184bb07d23a1a25dc77d04120fe476d8db7127e1b6436f85370f02294459444858fae26b45578a7f0aca29446928a9315b111764d389a112a6347c4d8868d07f23abc49f878101ba035436f86d91be622cc32689751e750c5e8198d530efe0c5a07dc0fb13c20d7c4cb444d8efa206c491881d112225242d1893d078e3e8c3e142af8ac2384c5cc4259898e158435887d7078e0f24170819f1876385207dc02101c61f5c27680fb0d4a175412c87651922119212cc0e301f61a9401085d50fae113451b899b14621594157825914510abe11e8a2b12c6266c3be80210bea1a2c29b890b0ba6177c15789bf0386186c2c484b90f45113635280210baa10c41af8b990efa00842fa89b312a6269c4d289ad047a1a2c21185371216177c15784810827223c595890308032c1433742af88462d7c2008f5b126e0fec1fa80d3120618b433740fb81c600843eb82af0eca1a6407d899b068315943bc42598042131c515896313361f5c2fa8259137e12e40e18eb284b31df42d38b5f0682250c17089e281f71a643b2877d00421f5c1af8e690ef217544d889a5085a14cc4d683f908021a341fc8413133226544d389a112a619843be80210bea1e0425c8c3f1a921b7c3f388bd01f6267425a888f114a0f1c24082ed084e130412c844c81f70ebc330832502d203ec70e83490c4607dc3268b2908b90abe07180210fae121451b8a2512c628ac51a868908ae0f1c1e482af05c2067c5148e150d62131c2c48340855f1a2422b877d004217d41e48dc1055e006c5af84810976404a157c3f90efa0aba242c0e300421214734835f0bde2e62242c77d004217d41af89b312a626844d389b1090a1a2428c8457078e0f246e082ed00362d7c24081b1097733340c18951110611d200dc9370036250a242c77d004217d44d989531342269c4d889a5135a1a2422b83f9055f108c1e383c91b82100448382ed030b06140d840e395f612145468abb131227ec3be80210bea26d41af8a39089627640e184b9187e1e8c36b858901c636140fb880f19662ef424040e393b228e455d898913f62bb4065904b1436038c82680b5073e0abc0bb817d028601fc00a44b9926e250c5bf8b1d0902333225ac31b0efa2cac4428b7f14ee0dd43e18ccd0aea22c212ac77d0f4231bc49b893d165623f423982550ca112be1b981e10489129e1678ea08907050c2418176894b0d7c51a448595f627ec55d8a8d15e612145288a38890b0d7c4da44838b66170c1bbc3770f2a0042240cdc1079206148094457911e224c59589031d52213c229c4751ae6147400c40e393b22aec4c489b5019e03bc071833d002a21b45878169110a224c6fd80b488971df481b894316bd11265f4841e888b1cf439f86ed0e4111063da861d0f2217ca21ccd6d0b8216c46a08eef18e10a3e3e8828e8803135c29b840088532f8c370893d11fa327202cc74f0ea21f4435486f7044e2fa402c441995ea10cc342868715de2be43e886f7044e2c6466b841b08e2131473c42278fa21aa437b8b190cad08661138219121d104e5f186e1040a23fa200c5a71c0e2d7a175c1a705d50f2e3e8877b0f12295c1ce8d6d0f6e16c477742eb85d60f2a1f8c6b517690f962ef8adc87ab1a2c4fe43998f4224f447e8c9d15dd0a3e37b8b1917dd07a601280331c8507564ce83991331008601083c3000226ba054cb2b16fe11cc6d487c2810b087460e4021878600042768029133607a41ae8021015207dc1e1800109da26e44cb83d5073a0a3c1d883b3016a223c4cc81d506362cac1028ecb18e602144d843d58786000401089b907aa265410689b487ab0f0c000835d132e269c4d089530356166c1ea80b50f120c6c2d68fd7111e225c4d68b2b110a2dfc6dd88ed0c5e29dc2398c73186636cc3e18107046a26cc3638c75063a397c4d243d5878600041ae8997004226e40548793136a3cf421e89b1040a26621e7c02f083500863cd83c309da00820f4c3c303d102a61e184ed01510d063be873d0e7e1c3c36b83410f8506a6651875f169102a60548021800226e40108f011359008600089b9059200a428c8021000206a44dc43cd8cee1ce21dfc1691a9d0d065ff879e85af348424f8d1d05ae2cf2177c9bb13be27ec3e58f3d0dfe) (ReplayFast.packedGroup 6 0x361443d8a4d137109ce033803f004213b433083230fae32fc2188333051e1bdc1138225163209ca199c02100ce0c8c65f803f06ce0f9c12980210bea26e44a989a1134e26b426b807084e703ec20d856104e60fc2033c067007e0d9c4d8406786660f9c191844100cd049e37f8f9880cf008401f86b31cce1f3423c8433085a0d9c27689b306820c4c3b284d7094a036c4ca820d024e0ed405a89990f12083c0338e7710da188c5958a7c894b14dc58f8b63179111060108333007e0c8c3598e670f9a0d9c1f384ed0cc210c425289a50d661f3422044a587f21a1c31289ad1d0e108c29b820f13321bfc17f8beb0e6e12dc3878e9c88f3008401f83670f9a26cc23c89a486831f3456c8d25135a1a841a044798ac20262220c561098e0fc4734845b0e9e2fa477d4121a08604821f3c03f06ce2eda105c20b13490cce01f8367136200fc1b3833313710cfe2558b1e86670c8c010803f06ce0d744cd89a71342254c3be86b30fae094c2fa8d63135a0c4c26b807113661d947348779134a10b429983f903461e04311844c864700fc177c36713690aae1b3899a808314dc5e4403f804213b41e18041007e0aac02f82af0645017e35286f70f9a2c6432c843d0aca384c19184c700bd00fe01f802100821f344cb856513ee13b41558a971c2627e425d862513d63d3c1fc835f13c23a1c6768f2d048202d419989bb076a0bba199c789007e008418985651c8e036c0838b3f10da2d6c26a84d713e61d9c29642ab807e27ea120c79307423e6406586f50f7216c446d40c78dae34e201fc04100421f3401f856101320f0c0638c910d561d442f78241098e0abc21e86f7200e017e23187350e7e017c15582d10619090631e80210f9a26d42588112818f008401f856109da031c26082ae818f010401087cd007e158404c80c7016a090418a8aed0412311c7448af2818f1f3409380c715da0ccc4ec820901b60cf44398b2114362bcc6c88f988667276410080db0665031e3e68793024e0cfc3dc87b71ef616c41f38121018e1bd41af8fb4818f1c2c36780c687cf0a6438586cf1472031e192838d029e001400780c71e690cfe1ce8a3884d31e446e540cb8b821c243de403f8042010427680cb007e0c8c1348565152e0cfc5508e7f15450cfe19887cd0bea0cfc4c38ab715162bac609868d07f22d1461783131d0e21b443a8873161e1d1c31486271656221446388011642224c49a89331daa08ec36b831708f2286218bc3f905ce2a1437183c500a2060c0d8887901b60c5a19fc7cd0626341c43d8b0b168a32cc58f8b511e5a036c6e284a713a909a627680210082032c01f832304d22692191c7cd0d4a1bdc65f8b190cb2195c01a841b08e211947404269934e26844a98021008213b44d88d1f0d1a0fe4617806710da21d443988c716423b5432686230e921d1c31289b30eca2a5c34c85330a9606b427c81d9135a3fac6cb40678f9a0cf46238ef504d202d201fc0cb004201043e684ed00ce159401f86a50dee1de458c8e8c807f01040108565152e1a7c01f820b86be28a20fdc2e7040a34e40bf86d706361edc1ce80b4807f00fc25241058f6e1ee47bd86ed0b62238a01fc68b047a00843e683f90c4a0cfc08286ff1f3202d43c4831b08e621ec43f888711f6206c19188ab06e63274326820b07ce35cc16e82c50d8607ec01f820280cf032c01080410f9a13b44cd80670d4a1bdc65f8b1908ca3b0c32c4067804201043e680cb133613a44ce8193132a12f44cc82e7134a269c4d083c313621a341fc8205067e26cc3b28a970d320b3c2a589ad09ae0c6c03383c5033e069c0d084410dae194447c89011656218c279cc8900e60a82220c4410b8216c43088c5b1f6911063da87571a9a19e4262871b08821cfc048830c80cf223c033889089d31e4c1ce87b70f723dec37685b11f6912f61d886ff184a1ef42e08d4c867f1894173820518d631a2065c02100821f342768241019618f419f84b195e60c4c683887b16162c7c5a880db1b8a286c4ec84a78b8a0ed43de433f894e2e72065caa50f9a3e1419885f513122a3457680cb06260fe45a28e87185e21b443987470c52189c5958885164224d44998ed504761b5c19f8a1b08f33e6405a837306ea0a040c380c310ae20a43f6810d0a6e12c219fc23b168a2c3c4498873100221d446383f9151a2aec4c482e70dc62a141e2804f00a2060c68b81b1116a035418bc59309fd0b965a2886d165624cc11d8e6f0f8a1f0c176818919cd09a609389948483044c4da412194020dc43c98f9905ca3dec37a8120824f171412041218b622552071c1f704022d1c50f4041808226e4020899313fe008407187d709da159460c833f04d21ac42638313062e32445ce8e130ea21d543a98af708c6337c6838127024204b443d8e150c3e2c2c2bc85f316a220fc6ee8195143e2f740668478862f159460c84bb08621ac42b287d71d4d09a601080e3008227fc19f856518322b7c26b8ac3152a26443eb85f5155214dc189831715e21a945ce8af70d16341c11e8423121621ec43f8b2b1c7a148c5858b1b10ca22ac4478711020e3b745a8826913ba2cdc06781c3102a38a218bc0410042038c4ff833f1552159460c8adf0fae0c5c75d8af6862f14dc406890a81f711c47404041862e03ec01080e3008200844cb85650fae)) (q (ReplayFast.packedGroup 6 0xc6c1458ddf1c79023e1488e330daa0b6c1284067805a16f43e88eef0087289c589403b87860cc400e8019136e0004568835b00ee2e8c8258a1d0076276c0e185bf075e0c9c5b0806680770cc400e8019136e2e8c8258a1d0efa2b441e1835b00ee03e45488043111e224449c8d490f461e842c4848916c2144410c84d51c5e295c18d803b0969010e3be8331003a006456889b717460f0c1ad807700022afc4c68a9107922a6c6e081a1011e247402185890b5e16ec6878d41126e250c35e8b2b12062dfc4298ccd0f861c54344845280870f240d08dc115360f1c8258a1d0efa03e455f898d15222d842888517043213541f98e2f14ae0c6c02187a104aa24dc12d8b2b160a2d6a021c08f123a1b7c36c88790b2a10d201dc6251e7e31ca00cc35f06ba26ac4cb8019137200ec4d781a9136a1f2c0c986a5087a1bdc0c4899506862f74021877883530d7c01d89af003226e41ae8997134e26844a989b1136a064c4ca818900862a5c4d9868908ad06260c985ad132904fe3dc80f18dfa353206cc70f046a2492021c89711da223c4d389a112a615142ad89ad04ca269201dc35f003226e41ae89970aae1f342de803b068a0ec45c78a2713321d4c3bc80430ca626c2021c1fb151226ca01dc7b90f7a1d646a684990a1d00661af835d132e1df401d89af01e226c409f89b50d4a00643b286311c0a26646ad888f11222dfc49c8f9b135a15142708ebf00862ddc2c48c23061d006635289af1366036411e8019133206a41148b4703aa1d7421382b9052d00664d389a112a6356c4ae888f11261b5c5bf884f1c563e6c00c840b0d16269209fc35f01fe0b244ca40f1935e0b244ca80ff01e226d2080c5c90b6e0dda078c2c9132a412c4cc877d134e26844a980f11f3633344d685d30a8a13843b38ebf0a5616242e485b7020e1e8c7da89371656097c31789b319aa2672078c95112922c7449c8e971caa3e0a01dc35f06ba265c2ab803b136a0abc3eb86a5197e26945ce8779135a26cc3a88423047a1a2c5a489990826356a01dc55706be0d744cb803b136a0abc3eb8ebb136626c44d2868d209626642fa877d134e26844a984571b820f241e3819f05da12ac08084e309c23ed44d686bd04ce108c4828907127203c424041018a223c4c2c48cc3189a267201dc35f06ba265c4d8904b1332155c3be89a71342254c080803b068e0d144da82cf055e1f5c4d2868d027e223c22b8b7f13661f0c3b286990c72365209fc3c9078e067c1708e371a5e10747da8e39189d03c63d185a90f1903662ab89af0a6615142ad89ad134a176448540778ab2005a01dc10101da244a010c38b011e20ac42384a1048a078c40e401d807e26dc51d8af90042007457e8319073a0ec452b8a1d00ee00ec5d14077807e008457c8319073a295c18d83b1143a0ecc4ed83cb157e2a444c685f500ee02fc44782eb07920f1c0d082e31032023c472891f108e03644a88883111612ba06cc7c30f8a1c5423386c70d8a178c61984d7204502fe18d8b2b110a2dfc2398c330f860b1c36384af0e2a212448f40778636356c4478891165622145bf88390c5e11cc53b8c3306ea1f0c3e28189046e1b1c09c813b0e2a22c448c891f0b4a01dc3f6881901b2069c0b0403b863632a46ad401d807e2afc548898d136e28ec57c80210bea1df400e8a5706362e8c01d89db021a12e407881c315ea1e8c2c485a3027e28741d78e0502ee2bbc09a8d4906ea12d4443888f129209ba01dc03b017d04fe6ad877f096a223a05fc31b0efa02fc5af81a1034e24dc4a18b2b110a2dfc58e847318661f0c1e382bf19d5043618d823d18e6109c595845c803b00fc55f8a91131a26dc51d8af900420dc45d1810d15ea00744ed80f10736070c09f8a1d19aa05a40a4c43900ce170c2d98d40827f276c3be8abf131a26dc2fa82e7097230fc12387a30dae2bbc2c48ca119a2416a086c03f136e2e8c55f8a91131a008401d89db01e2070c0868a1d08721302086c9db073626dc07883250efa2afc4c685f505ce12e43d182470b122bbc6688b7c80771df405f85a716be06840d38937128624f45958b7f1d522c744618c7308ea1f0c7888d7d063e1c44414803b021900763be80210bea02fc2d38b5f0342069c49b8943127a2dfc58e880711861f0c3e283c705820e2c047881111c220cc48e871508ce1b142f184d712460c7c718813f01b213fc00e815e8077204426b803b02921e32274c00900262372260c219198506c60d88183830636e43a2834c80cf319c03344af86361e242578472829b053482d418587920f1c051818484cb14e4132407b88de01ea25ec5351e4512b629a8e9e82231f4c766403b8076044203dc09100f50c76256831c89771d3c48641058fa204121f4c3e91be512c629a88cc89070e7c6804439873e120a18cc7d108710af61da82bc806f0e7c01b41ad863206b211fcd5d047d0b7634482dc895716ec7b741ed876a07b224ac55d1d2111e6030903e86ef0e7c1bb446b8d561252220c6911add0f9e31a8c828683153429743378f262972193c3271c690b3e1678e128667126c7fd432385a611aa155c74709fd035606a8319066d09ce14382de84df12043e2403980724032033c17d00fe243a01fc021007e019c191835d0fae0d9c13982ab13661d945ce82cf0d2e08d41378933051e) (ReplayFast.packedGroup 6 0x6e02f805d0786031c578807700362bac54b8aec8037006402e801d0036017c1e18001018e2bc43e683130b7a17d403b8d0715da21ec5858887005a295c3c4837506e600e437f8b130f1e1e44513811d11c500e6683887f100221ec585823d06262acc50b8d0905ce2cc413d833d04c206040ab803880870c4c2de8b51163e37140678042805b1e4c0828b1307421bb46848d65067a033c016405f80ba0d9c00c805d003a006c06383c300ee043c02f851f13fd017e1e1807704120f0c000805f14ae1e2418a8c4710da2c3c5958885112631b41ba837302ba1f5c75d8af70b7a24cc49a80c3030e046c7a0825b02d6300208dc2370412311c4368b2b14ee1f5c75d8ab7161e224c4398801062a36d408d8627024e0f14135819f02423854551415d862a0824623886d110a0dcc1ba8b2b18da21cc4008db515f62aec57987cd0b7a24cc49a8a77194e08dc0618187154a3e1408d8627025b0484135812785ce0bb46f74121809e066a02fc2090786000427681210fae0b3c75d8af7156e2a2c3c9823f00be0c4c5a28b1313ae2b6443688730dae1bfc5958861143224d46b382e7021613ca090c20915f62aec5468af30f9a16f43c98d5d06262d146538b130f7233f44ec886d10e62a947c286d70742138459588611642286c56d89351ace3b5408583fd1911043e063801900ba007400d83c3000201dc3128e7f13f627fc3eb85bd021e048458987b90dfa1bfc37688db076e03cc01641218b7a1f5c3c78791144e236c08ec1251c6d046e73b84d517e9043e2de82410f263cb45898cb30dae1bf4376887311b62c842718e710c9d031e063836700b9031e00c805d0786000403b80c7021e2bac01f8aec821f27dc1e186611f21031e00c805d003a006c1e1800100ee031c08787d71d7627e44c38ab7024d043e4fd801b1576262409340c78032017400e801b0efa0f0c27680770c4a031c189806913e605bc436888f126e2c7c1e48d0f1d72056426a8f3f0235031e312820909521a2452883e31d0d026e2c485bf0f4640e44ec401b946a0d9c1e18001003628f403b85fb078600043e689e10b7a01dc11e8a39059e017c518809b144211cc43f88ab04ce28a43588c01098e04b4231409b8f26048458982e7018d017e3b38b89023a2e0a00dc367078601dc00d8a37147200fe3eb8eba803727845158a2512c61a2422b8a390fae0f1c6e083c905da067c00d8767094628c44df81a1007e28a460085af04b100fe3be82670846241448389390bbe1e846a48f60803727844b18a2b144a1a2422b8a39078e0bb46e082cf0fae17d475b820b0036099c2118905120e24e42ef85e1030a343c6a485a910f1006e5158a2512c60f0c03b8a3100362e0c687811d1e2d00761e1805d00ee0074000803f021e026c56983670786017c567409b807e0f0c000809b007e29ec5558a51159a1d940478ace821f00fc1e180771596043c569809b007e2d141b7886c821f00fc5558977021e026c093c77d168a292c436894312a22cac6a482e51269043e01f8a7b1556294404dc36713e1007600c801d145d01de2b2800080bb00644cd8077132e057402e89b9021e049c4d686ad007e26ac4d389a112a605c44d789b50f961bdc21287510e9e30846ed89a50b9614e404d899482e31ab401f89ab0f9a16f43bc874f1bb626d2093c767084a26d2087c019133601dc4cb815d00ba26e44d88cbb007e26ac0b889af031226b42ec89b50f96043c4ca81ab1fae41044ce820f024e26620c4c767148a1adc6a8877882e3189401f89ab0f9a16f40b887790ea61d3c5c7850f0f6a033c1f986d7163e21cc590864f041e26d437f899882e31acc4da405d82ba01dc4cb899b007e26ac3be805d13621ab403489ad028a2cac5bf816f12661f0c4d982350e1e1d945bc414586261df4436893719663ae461f81f71df901a63b3806880bb266c0ae8077132e00fc4d5817100ba26cc3b28069135a05147cd81a512a2343c58e819280d31df4270818909a61624034405d933601dc4cb815d007e26ac0b883130efa18940d489ad09c21d9c045805c8353266c0a2816f034a223c68781938c020f220c4c77d09c23afc067833e82e30c4c3be803f135626bc4da86b30fae3aec2ea8779136626b43a9816f00b9057603b8997133600fc4d589a71342254c29985570a8a156c4d789ad085a26940ae89b9013626542e5817113621ab44da87cb1bb61d5c6a684bb01f505c64a989a1134e14cc01f89ab0aae26bc2a289ad0ab6269404d8995136a043e3e5803f047e08344ce83b5021e083c4cc415d807e26ac2ab89af0a8a26b429981459336269c4d08953028a3e6c0858951163a2dac4418170821b1b5c235408f8fae2e4203bc2531b5900ee07580fd122500661e18331003a006456889b7131a2afc07c835b174601dc00085f515f2019c57e803b15de023c4ed85bf172639045b0851709c6416c2088b590dd60e6c6508a57021a2bd2047cad101f20f0c03b800115f2019c57e8155011e16242d785bb1a821af40ae8a1d1c0a27a457a8c4d14ad05763be898f1522356c447889116562dfc49c8ccd0f861e9c61186e506960d34639823b020e2bd4458815d07c9023e56880f9131e2d842888a270a2e302c82d876109c60aa420b840b08220d241f78aa70dd60214650868515ea108c0478a570772))) (q (q (ReplayFast.packedGroup 6 0x83c50e86ff17d63b1426684c50e2e1c6c04e8d41039616c42f387bd0c360ed42a689db15ba036c252402d803626dc00c8a3b078600045688af9007201744fe8aef154e0fe401087d115ea1a744c7801d10da21d45958b7f118e24cc11a8043005a188c3a0874700d21da4767867b0e1e1c6c04787c9039613142e98d410b62186a034caa70fa22b7421685370cfa19fc27c808f0e9e162439387b4805b010c00c801b147626dc1e1800115a22be4010801d10da2cac01c805d13fa24d40838933046a21cc5908875118e2dfc1898aef154e0fe43e88af50d3a193c36b806915ba1da4767808b16b600b43bd89db01b62fb427f408b931e13543a189850ba617942f487c91a820be43878f6c80d3006c00c8a3b15a22bbc55383f909ae12940168fc08087006400d8a3b15a226dc1e1800115f200e402e89fd004200744368b2b126608d443a88c716fe2bbc55383f90fa22bd434e898f0a66153456e842d09ae129433e84f901b61c3c38d858913b6072c01686230e8219fc3e4874f0ba62d9c3da402d8036006451d89b7078600045688af9004200744398b210fa22bbc327802d193d008600d8ad115f200e457a805d13fa1a74577801914760f0c4db8001157e26345488afd062601a40fb820f143a0bfc01086d70c8a190c0218647154e026c03184c707e20f3413b402186261df461f87e51d5624dc49e80a316562dfc499893503060afc010404380362b44577803915fa006451d805d06262a4403483f9013607fc108820f0efa2bd455f898d014a2b743b4808b10da23e449b80df01aa19246a48042814b0fe426b85370f02113204dc019003628ec108877d078626dc0008abf131a2a44299854d035a1e0456e84d7089a190c31f83e90b46385a034c77d062632cc438886d161e16442d18b2b16fe224c49e89330f860f1c6a482bf1161017600d803915ea2bbc5688af9003228ec1e189b70002082402e8afd0fa20074587889300d22a9c2b184c70d36023c39a8eef0dfe16c450e82311801023e3e8898f0e2e1c6c0e58f8b0c4101a600d8019147626dc1e1800115a22be4577820900ba2bf400e8b0f112621cc590880110ea231c4368885165600e457a85f5157e2634548868d07f230bc32880690dae1d243a386270c5224cc49a823b062e28740478a5706ea0dcc06181870259023e3e88cd50742032c7c487bc80bb006400d8a3b15de082401c8af515a22be41e189b7000217d455f898d1522112c4ed904d2096070c52b8a1d19aa0e7c0b48c67029100e600d8aef15f2006451d83c3136e00044c786610c4a00e402e8afd0fa2026c04780630d6a131c7218beb07e628741078cb310da21cc5958b21126a193c08386d70e6a39e42388719083e072c0f48132811f006c00c8a3b136e2b4457c86610c4a00e404d83c300021f444c78aa7085e10641fc808f1d0e2b741078341143a0be437f80a510da2c7c06d84a713b5029600d8ad115f21bfc00c8a3b078626dc00087d11656240c5bf8933126a041c29485d3018e19ac3e487430f12029452b80db141e276a052cb1f014a21d4463843b09f9031e29485e50fa21c3c39d84c50c1e02de6a0878f0f69029637f8b1f10ea22b446380a50cd21f243a1878909fe295c2c483a10f79029633584470e1e3e5a04dc3c300022b442b1854d154e2b7420c808f87f21f4474384a5041e036c50e89db0dfe129a034c64d1646007202ec01b15de00e41298ad115f2006451d83c3136e00042fa8abf131a2a443be807109ae2b742a6805d00c61ad41f88e4308420fcc03480a510da24dc6598645187d01a63128e8703ee083c50e82ff04ee08d4735893280bb006400d8a3b078626dc00085f5157e2a444c6807109ae2b742a684db09b21354189877d15de18944c78aa7061e1a1c1fc8399085221b474386d90672357a021c781042500e600c801b147639fc4fe402d8f1239da00ec7d1188e0cf452b80cf01b6276c0e18a0f00aa3bba00dc05d06ce006c00e83c30032017403b802d0002010c01c89f90eca2e7434986310f9a27fc3be814500d2068c5958b7f085a24cc06c87c280730f0c016800100ee026c3eb86a5197e023c75d8ad909462a2c4eb80b715ee16f401c40b78efa203c0a28a4b0bbe2cac5bf894312661f0c61f87a304761afc2d488b081370f0c000807701361f345ce8af281370f0c016800100ee2bcc57d809b0eca1a4c318877d00d2292c0d18943085a043461f40438032017400e801b005a0f0c0008077016e1f342de803913f618f402140398f9a00e2021cd0710f62c2c02140b78032017400e801b005a0f0c0008077016e27fc1898d0710f62bec585808f0ea2038c19a40b78032017400e801b005a0f0c03b80b700d227cc0b781450d4a27ea05bc01900ba007400d802d0786000403b80b70d4a32fc242816f028902de2548a8d14a1026e4c48a8d15761df404d405f8822143a016c3c300ee00040168a370eca023c51c402d8786000403b802d147a1f342de81130073023c3a78dda805b19841e1800113c201dc3be8a390fae1a9465f808f14621d443a9874f047a03ec01685af12aa1bac5ee8c2114521a2c21180390e1e1cdc36a8735016e0b2c151830c807319c43e1402d847a3dcc2888a29024a1a2c211861b0ba633344a8894d110622ac200401b80ba017c00d836713ed) (ReplayFast.packedGroup 6 0x39fc536416b81e6267a0aec373058a1f0a0acca7102af0d9c4cf40018062000410b890901ce267a000ca6f14e227941a38a23019e07dc19e886d1656055c000801d1a0e29b20abc34706d105262a2842c828b1e4c3dc412d8a8a3a6a093c7590a1d049669f87b6823b0c4c66e411b9e0e00044cf411398be087411683ec821f1be439f404588220112086cbe116822cfa082cf631f1903ee10782a481ef084476c40f58b0617ca030c06108bd03c641e826081c70c5466340e197d21c0c5f940df9ef61edc36580d988fa004427440d59522263455f8d4108fe21e2063c2f90d661cfa060c3e90c9902fe1908cfe81671bdc3db40b189360f3a052ce8b0cb1028e07887bc81371d2432740258ab61aac012408b8f9639d2038cd270a1e10147c940258816118422d80b300ca009c0128e2c80d31f2c75b406797c6083c74240638f961a943b28a971ba2315c28584110f22376a02fc7590f1e1e4402f405d8a6221bc2c3405b8dca1b7445c40458df2195a021c797082100fe07e817c803b155c01f401b8a8a1d9c75140198786006400d8a3b136e000400e805b15f2010c02e8aef1852011410789fd098e287435a8ede80bb16f403440458ab2019c04580f70fa216f40fb898f14762bbc614805d041e27f43ac878f0f2228742878d4105fe32ac05282850395010e00d8af900b607dc4db83c3000200742ac898f0086018c20586a7008a2ea432d40638086006c57e877d003228ec57c805b03ee26dc55f898d15222bbc614820f13fa287403186b505fe09dc11a8933101221ec595887d1272223c4a58c3f0f4635241e38ccd0f8636e436f80a30ae60b0443c404380362bf457c805b03ee26dc1e18001003a15644c7807100861aa404780b1005a18d432d865908221b5c2718c3f0a2224dc595809b14121cbc39882f90376188204dc01900362f4451d408f8c663d9a021c07104a6006c57e877d003228ec02d89b70786000400e855909da17d44c78abf131a2a44577808f14ae010c5958b7f017e18bc666816f020e174c56e82a91309010e18a81ff04221df4436888f126e2cfc1e48c3f0f46190c0ac804301c2030440d408f80362be400c8a3b00b62bbc1078a1d003a0f0c4db8001011e2bd466a809b016316bc7d5409b803626dc00e80710162022c57c869d00322bf43be8a3b078600042ac8c0b0a221d4c270842d0345023e00d8019136e28ec1e18001003a016c0fb807115de083c50e8af905fe2bf42fa8abf131a189404784d50136001c14480a5018e162471c8d0f1c6624dc065c2350c81031e00d89b70786000400e85590a1d0296199841d09320ad204dc019003628ec4c68abf078626dc00085f515fa01c400e805b03ee2bbc1078a1d15f20bfc312808f09aa2a9c343855901162bbc28885131e2a16bc2dd83330dae350414682b4811f0c4c3be80f51246206c436888f00862c7c0ac83c88117039c828407180362bf400c8a3b15f2016c0fb8abf152227f46148201143a1bec6508a5115e900b60168b61121d016e00d89b70786000400e855900b616f4038808b15f21f440338125175901c6038801b136e00741e1800100b616f42ac8b61005a243c10b828f15f1022e00d8071003228ec18989b7003a0f0c000805b0b7a15645b08af900ce0c6402e80f301ee32cc3ac87930f5a243c436850f14ae0edc10a888506660bfc6198279056901c61e1801b00320daa034c0690f2616f42ac8b61005a243c033831900d203cc1db878f0f220f9c6a040698fa2376a016c417005901762de87d119fa2c4c2718eee80b7006400d8a3b078626dc00085f5157e26345488afd0efa0c4c659887110da2c3c5858b2b16fe224c49e804312661f0c1e48c3f034e06843b685a9058e37aa016c0f70a2d008601a83ea803b006400d8a3b078626dc0008ad115f200840168afd0dee1f4400e81f7051e32844fe8af5040228745b682bd14ae276c02cc0db167e00e6131886c803b006c0168afd00422b4457c801914760f0c4db80010fa21bdc58c898f003a21b443a8b7f118e00e42b186a7098e195c39f873507e60b4438781cb1802187c2c485c50ba6276c06d87c109fd00e600d802d15fa008457c83c3136e00043e886f71632016c354828f044e335c02c841b08e2131439f87351cf209b404780390d2d016e00d8019147626dc1e1800115a22be40168afd003a21b459580210fa21bdc58c89fd1a0e2bd43488b9b194205ec262874f0e6a284404780398a9a10b2016c0210c7a006c568801914760f0c4db80010bea2afc4c68a910efa00b401c831319ba010c5858939163e035461f87a309e2037440d807103be23da021c89110f625241e383c91266028c15f81b0807300b4010863d003600645688a3b078626dc00085f5157e26345488043007100b600d89b7003228ec1e1800115a217d455f898d00590116353805b081e3d0a021c77d0e92337410084b9187e1e8c24486c10b22245201cc77d0626337452584b912a2207c61f87a30f86136424486bf008900b63be8313196633744368b0f16562dfc44989330f8a1f0c16381848043006c57c83c3136e00044c7803915ea01744fe869d00421f440168563098e023c39a873d1dde0be42d881bb180100b600d801914760f0c4db800115a22be401087d100722bd402e89fd0d3a2bbc4c78aa7005a)) (q (ReplayFast.packedGroup 6 0x2b4402f855d136d06d62c08ce082270b8c23a845a81f30ae420e811308160bb40da846108b6088c11680f91e6d13c615c8285184113a622287bc89ab119439f418f894612840c781cf09a702741bb82db0e7913465d881cd094105763c4815c808b11bc02244cf8b6e262a266c7d307e113262fa87de898f17d42b641d38bea074a262c5f50ba113062fa85ce897717d43f144b98bea134225ac5f5099d12ce2fa84b2895f17d42f844ab8bea17b206ec61f01b912a630e80dc894f186c06e44a38c2e0372250c62101b9073e0e780dc837b06f406e44938bca0372244c5b301b912162d880dc890316bc06e41cd839a037223ec54101b911de2a680dc88eb152406e446d8c2a0372235c61101b9119e26680dc88cb131c06e445d8bd2037222bc5e701b9114e26280dc889b16ec06e444b8b860372222c5c101b911062df80dc8387070c06e443b8b8a037221cc7dd01b910d630980dc8863156406e442f8b7a0372215c7d101b910a63ed80dc884f152c06e44258aae03720e3c1c701b910762aa80dc8707025c048838288330b3c62c44138e060c12207c30707c1101616082e3052d08862028abe83d308840f44405880a269a206c56101b910161b2801914c1100619b8a5682930c5c0a4877887e300640d240298f221e3c208802885fb1154227851285eb0e4c17a82b085470a8c17a42f390da2cac239410d85fa0bcc04e41018286040200fc3150f062f840868871126e2cac4428b7f003d046e18d811a87df036c2d38cc687d70afc1648b6f029d0f9e00c8ed68227044c07681b487cb1bdc18c40dd81ba2b9a1f1c78f05160b3c36a43cf857a1f4c18386ed059e1cda0edc0bf03b50f363e98cca822f045c0c5c19703160f821c4c2cd07110f2e2b380988793101c73640dd803229a41b289ae811b023406e83e8878f006453743c591361ba20a7c00f051205a40a743b98aba09921dbc4e105821d8a0b1c7cf15f1000e00181628483000c1204231800608c20b7c00302dd05ae001816a83ab000c0ea402180060082063c003018d0ece00184e8836b000c0da41b9800606e21d8c0031c410ebe001897c873b000c5ed439b80060faa1ccc00308ed0bd600182f48717000c2364383800625821bec00313090bde00182f686ef000c45742cd80062f5204ec0030139097e166824e84330a14163865a80f70eb42e58c051bae1ef2030c003073e124c24e807f0282059c5ed8d6105760df41438383070201ec04e400d8d6a132c030400b8b4e036c005833b10ea2c3c463893d1dd1002e3a2874b1961000e4c7800d0006002c12f8365122507ee0fd821883d307a410c411382260862070c0e10431018e0318218815302a410c43719d7608621b7c6610889026604c8218836b06d410c417b82f608621b4ca1104310d9e232821886bf132410c435d973608621adc44104310d3666a82188697307c10c43458d0208621a1c6611cf10d0664982188347068c10c433f9a66086219ecd8304310ce65f98218864f391410c43219da2086218fcecf04310c666508218862f329c10c430f9ba20862186ce1d04310c166d0821885ff361410c42f9952e0862176cc5f04310bae63b821885cf2f9410c42e5973a0862126c24d0431092e125821885c710ac10c42db8e360862167c71704310b2e3398218859318e410c42c78d260862160c76904310afe3b28218857b1a7410c42b98d2a086215ac69b04310abe3418218855319f410c42a58cf6086214bc67f04310a4633c8218851f19d410c428b8c6e0862142c631043109c6330843084df1984390426d8d220862133c6990431099633086ba84c719843b542618dd61cd212fc00d0016000c00c890884b30eac468416382c605aa12ac77d023909463c983970f9e1ee2123c8771285067e0cf8334848b1bf4795424183820c145ea8e24847f2dac5a24101820205da118ce2102d60a1c0b282b6845307dc43842278b961bdc3e983ad0f79086657a801914da0d944d9421588be04c422d4213809a1fe2106c79b04e1082e6ff8280807f01fc01f41fb8d361c5c39b41e98c62322a0f1c02f0936107a0efc3151b4504166b681050f1e346a0edc78906ea30cc09b81391a7506be2ec887f035e220205ec3ab1e79007e0ae801f0c5e11cc61987c3017a076c3f541d5881a10147c741cb88fa004c004801107d60fbc28741bb8eb21e443c7851512de002420e41a580ee29c20acc7890f8501de03b81a482371e0c5ad4077866205644f28a6f06d206ec03b811a83771a1435286990d6229ac5368a5f04122d14312886d10e6240c4008b211d8106c6292842c835b1a9c6d241ab80ee0da208dc11b14de267c1af8367144627940d58a6b173a1de453687511cfa07dc1008b47140906ae4cf835f14460d9c4f28b4510da2cac4cf835f1446046c1b389e514de341c0d5401b8036151475d842e83573aec53641a5834a288a0d4cbd70675069e58f819f961e067a0d2c35f133d068631a8b4680871e54021419f927a3ab20cdc4cb0e79064e0b489988313060c3dc4185872e3f8a0c1c5b51f8906063e98c0682e30c545a6416f851a0bd415b416b873e38841438f7080531d5c3ac878f1bb23d5c38185150002197200ec7cd0051005e2ad80250bde323a000c347144600045358a6f006205644f28ef702d6040c00b8a71003a) (ReplayFast.packedGroup 6 0x60a20dc4530835147e16683e082cf059c0b5451d8172027228cc2c70a270a141524511846a0c7a285c46503862ec425044fd885e1ed226ac6b109a913e6025826a89ef0c6c1018c3289d30604206835e870f0b341c344d3836e0ef41f041bd837a117406e44758d6a0c1c61d443d827204ec26e40ad8d4a02b21e4c2f70e75073e0de81cf01390ee600c8a64876b13a46ed435b872e3d8a176c26915a102ce1d384e9016509a61b289aa84cb109c3bc4261872a071c1f042438f062d0a0d5c6b509a9060620684270859055e000842b02f503e6142840b00be0bb407c835b19be312c1dc41138b0a12ca073c465056a11d41718095022612842318cf11df5025621c81cf037a134a047c08f1f3d017e271848115fd00a61678260803b135c29b84fa800313a400c800106c6055a000c4e9003201dc000835909d10006000801d04ca0004134879b09d200647828a650f1e1e4449487570cae125c24887bd07b21cfc567401d89d20064000874f00be00a44f28a23003a02540d58778812b13a400c8001003a1e4c05a8269058e039c3de83b50129039e3c780190f2602d4121809580b2270a014c02900be086c07384e9075610f404a89fa81cf13a413480290f221e3c3ab86ab0792195c0088020812b02543c984e9016a0c5402f8269191a00a40fb878f0ef606040738365014e254c4d081231329039e22280e683030d944d2409589d2017c1d5843d1471017e3c984e9003209a401480010f221e3c3ab879b077206045d28a2300be025227ac365133506062748019030227941b28996830313a40c08019140a0d944cc418180521e3c3c883b909ea09a400084e9003a1e4c05a87570f360604163809586ca195c24b80950f7906060c08c7889eb13a4279c01900ed0f2627482690eae0f22274c0bb0443006453841db8442076a046c2210119016e110805a89bb088458a40c184420302090c22102410fa611083e888d3088475e44618442345a203c221106d0fee11084dc87bf088443c438b844224521bfc22108d10d1e11087f0860b088441d427584422062116c2211021035611088b28177089406a80bb005207dc3c98a57054e21ec5858c46844b03b451d40d599a603b451d8269060a035405d8001005207dc3c9877b0626083452b8ad115222634553812313b6088c79541238a76311c06d859b1e9621b443a89c702462cac44288c708e60dd42808237026e0fec62040d58176094c00080ed04d200a40fb87910f1e1e4c3bd83ad07560ee423f8a5715a2287451d89db062a036c19d886d10e62cac44282a7060a0dd4553813901a902561ed8094842f114c25040bb93fa03b4669822d07560eb423f800104d200a40fb87910f1e1e4c3bd8757044a085c1c580bb04ea295c5688a1d1476276c553831501b60cec4368873110a0356110898d15220dd41b980bf026e04ec13d827f01aa2c5403783fb042509d62038e5c845b00a44fe827504d21d5c32b84970f7a088e2668af8841b1f5427440ed86ae26da014c7910f1e18f46b2802881cf0d946a64029800200a4076801d01ce1e443c787570cba19643de86ab092e413a00ec7cf0039039e00087570f5a196413280ed0eae1eb432c86a501ce08344fd421d87b61282106c02901da1d5c3d686590d4a0bfc3c98a570032016453783ad13b106064d182a681db334c3ab87911de219742038aa707e611fc014800101ce27f400c8a7115a21e4c52b877b01da060457c40ed84420064538898d15220c541d683ab13b6287406d8201067621b4439888506ea0dcc05f813b027209fc58a8073009e1fe2073c75717de039c1b18af881cf00643c8878f0eae03b2014c0190f221e3c3ab802901ce0d54076ca710f161ab464240e794460d8c51d40298f221d5c0148d8f1476196402fc6a5147100a600087910f261d5c1f883a706b20d5c7788cd313fa197424b87bd07be083200ac473133900063c8878f0eae104400080150cba1c0c00c878b09e6363c1ac8ef0802b1e3c3c884110eb2005411185c70a2a00a402f821d01da0e2a02fc001147600642798a708053088c2e3805f01ce195400080190d4a1dc401487bd09e60e9c51c42238f1e1e44208801501ce195400080110026006448484f312aa0e9c11187bd06b2346a111c7cf19a5039e000878f0f2210443ac87570cae196c23087ab068e145200ac7910f1e1d6401880090b8e1452000c78f0f2210443ac8757045a195c32d8c5d0e061bdc3d5837f0446004428a8d8f0032000400a80e682070554081422d8f1e1e4420887590eae1aa413a865d0e061eac00880130012145400a801912120d546c780e78206055411640158f1e1e4420887590a2a039c00a44f38f1e1e44208833108c213cc27a422d8f1e1e44208875911de14543ab863d1aca197432b8031045a1aa410b89d91b9a03ac1c5422d8f1e1e4420887570c7a359432b875911de14542768331045a09b44da80f313b113d64db878f0f22104468d8cac89e713b419886ad045a0b1a132cad10d4a2b3a116c7910f1e1044230822d0d4a2d4a116c22d099a26dc082878f0f2210443d78cac845b26dc3c78791082211841328759045a15743d78afe88c31e443c787570cae196c38187050773004c7ca422d8f1e346c3c8878f045a1c0c37b89291a9a017c1b283b8845b1ef43e787d304ca)))) (q (q (q (ReplayFast.packedGroup 6 0xa7c51d827907222ee2036cad1044a0c4c19a806d161e071c49e8bc713b501b6189833510e62c3c430893d05422f1c036825c80d70a1402f848109c601ac20b865b00621452035c4810f2e10e423783af076e10b405582a901120b6c3948727039e1284254843108ae01ac28e407b85321e5c142813d14760c4c19a8873161e218449e829f0f4a09e42c483390a4a00d41d7828308ca119c03d82cd076e0e3c216814b05520b6c04e42838872025439f84a908ae0dda12ec9db028e0e540bc414d8532295c3be85710c7a00645388a910d0a1b5c02d86dd0dca217406a88d3097e1a3c219813d14760c4c19a886d10e62d6c43082830f2e11bc142801914e20ce429280a5006a0ebc1db8add01560fec03989da827b0e440a68524819b055c07c877d010a15c411e82851522097412d82570d0a08dc01e831b027a24dc4a18b2b110a2dac431862f188e041c51d8b49099a0dd409a80c3074a0a8436b805b067214943fa83f320b6008c19484eb019e033209ec31b02ae03e43be80850ae208f4142863d1522097412d82570d0a08dc11d803d09322cac442862f091613345a48a3b188e30cc1ba88730186061c1a387a50d860e2c14084f7090e123442d87f9106a035c09e434796fe1df400c8a710872133437d83030e6e1c3c3e485d305b6073c39f8465050a2d2451d85710c7a2a442c484a7068e1b240ef851b15ba11f47394347830e030c3be8281068e216c2d488350279122e595862f110a0c6c3be85710c7a00645388a9101da30cc1ba8a3b04fe061c623887310c20d1c37282a109161e921a3cb7f01aa22c41a384bf0f9223840ef851b0bc5126600c8a7104ae21b46238224874b00645388a91097a0e940e389da874b00645388a9100da12f44ed83a5091205e20abc0f9010a0064538825701da055a0d8c4bd0541055e5488a3b0626067c4ed8157066a15c44368b7f07de06c452b43ef961e24f4436888516560c4c3be8be1161a18bc0dac59d080d06c626785d3199904462cc887081f3021423d846f047a0a1400c8a7104ae1a1411a8afd15f21f4c08883b50dee28ec68d84850b720c4c05282eb05390216342823d046a021457c80e5850a3eec61084e4810b021456880e51e02021456880e50b321df407c415795a2166451d831310e103e63d18add126e06d46ac40e5810a00645388685047a2bf40008af90fa60ed46d280e10931021612b823d046a03e4142801914e21a1457c84391f7615546a08cdf0872114c39f8377012a055c57e8ad1050a0ce429283f3092e126c25484a108ba06640ca853303622b742b7829709ae1d543a983ef1476021482d80e501990fbe18983ef066a276c43a8e0b02e9155614284710052119405240f98d0a08f411a825315f203e47dd84e58672104424ec31f059e0b0421682a881f3107407c421b843613321d9cdf5181a1d8427284e3093a0eca2a6c013001200441f6425184a21ee405a83ad0a8e26522a5ce1f188d151e18a8f4a8a830cf451d450f863630ca132c76704c913d668c84cc82f700040bd44b98f120a9c5b987c889330eb4262441b860613321e6c5c707990f2e1c984cc85ef0bdc732433d89ea006451143059f321332176c18514ad0a7651d89db15a2098c56e41bb84c626541e589da82c70eac266412d8db61b8c18240ff89b6136426e40fb8f120dd405f843c80f7119420d40719f5e12e201dc0fb007629c41d68540807703fc07d803b0b9601dc1d687cf06c630142a387bd06261d643c787910dae01ec096855b00e104b64f5863b154101ee3e78c050f221e3c2e583ad0f7a0c5c03d80fd01d6223419e8013085a126409640ff81fe01dc1d68359053903fe1128a7081f70bb4532403b80762b4401d826914c900ee01d83ad034900ee21981a50076058c07d87cf00f603fc51c4163834a00ec2198af901f7172c3e98b2701fe01ea01dc1a5007610cc03d87d302c501ee2e585470f7a06ec602403b834a172c21984cd0a8209443e780b50a8e1ef460286d70f1e1e4401d801309321bf4096842d067a01ec439817115d901ee59080fb00f50cf62e587cf180a1d643de878f0f22004c24c850f0dfa1d3c3ab8777067900ee079803a8a83103c57c40a98f1202a2105c2c10a81017e20e805e82bb0c6c0ac815d18661b1c0f0820a8a93015407783ae8227065408940ab872a02aa0e4c1c9061602e22a3c0010f71150627085430a81128e2e985d9085e10742158465094503de07b80d48a830b8c1738b69033212ca29ec2c7067114d621287788a5f16d43c884e319f9144e2da8c4e899b266450e801906ca281204cc40d013112f6039806f0636076a207c4cd02090b560c8858684ef21d443988c716423b92131c4bd01b62fe20f9c43915f106d611a86850e1e198c160851281eb119425040ab815611040e380f506ee05040bb80ff01e60db207ac4390882071c26983e1059a119c25484a10be610c40a3836d01fe05da055c4410872071c183840f09a60b3423384a90be603d423d814702ee05e407580fd00fa02ac1cc83af05aa0e340f981ef036a09dc13182bc881f10e4207452d812a12a2294c14b07090a4614282a905223e045ee452188ca1cd226fc4df021214820c9c99d132a064c01d452782ee00ac0bc4525850a1962291c0011bb505161cb89ab136a1f4c0c281450dda) (ReplayFast.packedGroup 6 0x1fc266428985121332117c299045d021e14c808685270a6414a428785320a4a139c2b70999020e04184cc84bb1c1c26642578e121332128c2b30999092615d84cc848b1bbc26642418dfe1332115c3a10999087e10f84cc843b08ac266421186021332102c3a9099907fe1cf84cc83fb0d6427941f588ee129a0ebc2ef15f1020607e8081049106ee0cf89b481ff1e0c2d385011192230c5b5893d199e03fc3218bc6833f25cc53740ff918624f445f81ff04221e0c18a8bc716b61b6436f80fe831300047e141839202232406d8d7083030a1c26640fb85621332065c39d1c45031e23286a70e7d028e204844880471d3c0114069846a0aa2011c9b50302133400089b10f1e1d5c3e980231356060c051899b041e26dc1b18069132e006c73e8ce9085a099c43680cb052d008e4db8059031226542cd8181099a1e4c4ce831b1a9a11fc00089b112a626841b18997040a067c4d2853b07f2031c72685010db622fc4648885097a03ec0278022818f036c063419f800226c40c084cd06c6265c1028d4d0dfa1f4c3c9899d03120c6c3c780590d6239d426189ad06860d640dd899a831335344da87d3048906063c98d4d0f1e26d40b5c70907561f4c18182d71ad105761d58259031104fe1d681fc824b124c25340f78e8e13bc26d84d901ee06a202cc0591369031e1ac899a80b310ac00c899f00b235a426680a31336031c1d68397132a26744db812506c60f6c4cb813f06e2128473f8453136235346ed413f932e26942138425135a26ac77a84a503020d9c4d8412588ca103410e40c78856016409f87bc814731841d380a280b326dc02c815d0dda10bc21d8995088a353400c899f0856049419b80bd074e2674266899b1dea05ac0c08997018e1acc183809706dd06061008039199d05ae133841880b30574376842f135610ec4ca84451a9a00644cf842b08d626dc1b18125066e0dc44cb83a7133a01644cd41678d5202920aec485088a3ed20a6c6fb099903a61de8528800705a40b381c5076205ac00182870286059417a8021128e14543ac8386819b0c0c1c983e0812b11945d88095015705642bc80dc814f0c3c1da81f502f502661ac833c811313a4172406b885214d201ec06d03b100c601e8031003226d41b28076807b00c4279803106b208d411e868500621f641b282bf067a0c4c01e89b905f2022404c831702922694031806a81331a143ec8365057e0c7c1348099052e108405389ad188a26940bd806a814f1f642ec84b1132a0eb405380a304a102663ec8757050a26c434689a5011626b41288f4b014e2652044c25303021034212835f134a01ae34689b0807b00c411e86850fb20afc01e877880ab25143e4403d846a08f434280310fb20d943be833d0626268415f8257046e00f429980550c460a144d8868d134a39d475b8099135a09a42ec84d70b32075c42180cc80ab0cf43ec82bf052e05240c0811104d100c612b8685047a00f400c8a7100d62bbc3468af9154e01542668303006201ec51d8313136e022457e80ab08ca07345d8815914a60372055c313099a00645388a91033e276c0ec824114ad02261818d6907561bfc044840f03f61cdc39f8fa105b6130c26581b91a8202741f0857b0af2065c1a5829c8063095c0358aef15f2006453884390fa62bf41298235047a1a143468aa700aa13340ae803113b601b40554031803229c41c9834d060605a412e814d01d235040a3879704e6243c03f82bb006205ca139c393065a39241c483bd07762d5c24183bf1ded03a61c98303010632041398ef701d23822139c303072632040418169121e00840188e4f00c205ca0a6c01914e209cc3e98afd0dae053212ec39306060972139c3930fa62bf421c83030b1216842cc89db15a200fc12ec23107620f5c3928272807f05a4798803f0202243a12dc5330a01057600c8a7115f21f4c57e843900aa2a4412b823d007a295c0ae80ab03b3311c00f858d07dd05766628937110a2dfc0ae41b180320d5c538415988ca13420abc78f1ec505363be801914e210e43cf893716fe3e6c3e18add0e1e0b8c154413d859e350207ccb710f91015602a80ab947601ee00c80ed14e1015614c806b15de1a345538af9003229c412d82570d0a08f411a803d062601ec57e87d300aa2b74160840505c61d5c3af82c905521c3c36980ab169a21b45bf815914ae0e5c1c6857f01bd02ae00c8a710fa62a446b687b5075a0e5c36b8b4513b6295c4368873110a21840d84055847a01ac5778af90d1a2a9c03d8afd06260a6400c8a711522096c12b823b007a0154568803b081e128c4ed8397169a295c43688730f1222145bf886106e61f241ba84bd04fe04ec15086e31161015600c8a7100d62bbc57c823d0d0a1a34553807b15fa1f4c1898a91046e00f427684d7136e02ac0ec80891e96276c0e085d9075a033446a8b6b02e22fec52b80cf0f26015477787b6819b12b426f8a2c81131f4c23281cd17620222055c7d30a66414c23281cd011310642508085890a11146a0407b80ce2bba035c06b15f101b6189819e80d703e4042823d050a0064538825b04ae1a1411b823b046a00f412981570872033452b806b099a2d2437d830307261cfc1b68467039a147a035ca570f2e1df400c8a710d0a0a640a6807b00d601b42c4857f0f4a250c5b588631966)) (q (ReplayFast.packedGroup 6 0x10ec2bf82990975009e0ff80ef00fe404403b809d021a009c10e81af02fa05cc2bf8381064a03ec14c8761088212540408f13096a157c1b582a3017101860ff807f01de40440d7817300ee0274086817d06f600641a0802700fe018453882a3019611b405c40618afe13040308a7080ef07fc03f80ef035e05f40b9857f00ee002403081a880ef06bc07781ff00fe05cc1c08133053a01da099c75b0ebe075c36a4077864a07fc077807f202206bc0be8173021a0d04013857f070203ec14c837b0b120c4436b829f0d960b7c11a8077078e032c21a8133020e2bf43be879f126e2cac1a74077868201dc1b5410d83fe01fc07781af02e60e0417a81a881f7043410f80fa806f1d6c01b81ed001108461a08a7083af0b4413941d1802a08820d7c1c103530d0411041a3802a075a0d0c2cd0709064e27085431be9028e22d846301463bea02dc783111224f41b983750f4a09ec09d813700b5002e107800a82d30fe419d81a910ea1d1c4638f2e801b003404e415d86c227f20a2c37f10b5049606d81d08247070c05640f381e602b2087c2050159041632089368203121409240f7888202b605689da81eb1f5427e40bd87963794144832b00860e1c1088250816b053418c408b8872056203bc3e106ca1322034c0150209018e229810e80370ddc130401589e600540318341024626e200ac06300d2081420d834100ee1f641b18359067a022c00a801b02aa254c4d08d1f03b202d40c981690006134c08084af1226133c03f808101ed01a61a08359067a0054189806900a626c2034c063011613b41e1803b002f0d044dc40158fb2022c07a83630682005c2168063044e1a941ac833d04ca01dc4d689a513721df4034823d035e005473e8201029a02f2034c2bf050a068a031c341132a01a43ec808b01ea0d8c1a08017085a1a941328359067a01dc0a28063050a08c41868201034105164d689a5047a06bc4994069811609941ac833d0fb20d040568069062e39fc4d8406981160d043ec801b13620d6419e8313085a022c27682650fb201dc1a08209135a08c42ec802302ba05145a68a571cfa21b43c48b2b04ce2dfc3e489330e1e01a2118c06d137102b61a08994803739d400d408b8682022c0568994817b0e540fb82010576106c166823107c102b603b8341024626e41348599017a0e541ac833d062609941b187d91e0221c44d681f71a3e080418180ad0d4a153c0a684f508361d7c31982cd05623d9482740bd868201dc1ac833d04ca09a41898a57017a254c4d081231372166400f813f840221c2091c7d90682008c09f40bd86822654045c34106b20cf4134808b04aa26e2045c359067a0d0477a826900ee166c13289531342008c18980bd1e9608045cb89ad10ea022c46389a5192a14ec4d88cb50dee048c200426586c60d044cb40f58ece15145c8405b84ea016a044c36309e501de1f38341003201dc1ac8363067a265c04489ab084a0dc407a81c7840239f207ac341011226ac1f3842506e2006403b836301ea26c44cb8b910ea20d6419e830303ee39f207ac341011226ac1f3842506e2006403b8359067a0c4c1b1899700b226e431d83370682006403b8363132e02244d583e7084a0dc4344862506b20cf4104823d06262d1431d886d10e61b5c4818801164213543378c510c9a10dc4d240898682022407a89b081ef3ed4146829881130d0400c8077069a106c2768359067a0c4c02c89b906c6265c3be83e70d4a02240a6826509aa1cdc4d689a505de1c3c26b84230d16188c6d3874c81eb0d0400c8077069a106c02c89b906b20cf41b1899707ce08245a2886d10e62c3c5958885164224f41a380f7132a071c16b8e7f126624d413382bf046a00c418f835f0ffa3b542c483f901ea26921afc341003201dc1ac833d062601644dc877d13420f9c36b873f08ce114c1668fb514ae15c420340f7868201644dc801900ee0d6419e8363132e2d14587893d041221cc590834710ea231c5b5834d08360c4c3be89a112a60f9c2d380db178e1b5c36c84d5134a0fe4346818301ee13fa1a6c4ed068201644dc801900ee0d6419e8363132e1df46748b0f127a0d7c4d886e1069a2f1c0e3899486bf0d0400c807706c6265c1ac833d04020f9c73e8088869b0d0402c89b9003201dc1ac833d06c6265c6748b0f127a21cc59082010dc23da42c480f50ff6269207ac3e7081a03d2046c08d03bd026e10786e1119223145b58b2101363c620b8c17114ad0d1e36f83ff0b463ad4327400b8dc2002a1a0c36509e5068610d81a0866f1b8420d41d783ae27ea069c4db01a613ea17bc78f04b106260c484cc8197032c266416b82d613320aec15d0999000e00184cc819b0334266403f807e133214cc2f7099900ee14c803a86530f2426640ad815a133218dc3eb0999053e0a784cc85eb0bd4266410d821a1332151c2a30999040608084cc83d307a4266425984b21332118c23109990c261a684cc80c30184266416f82de13320d0c1a1099902f605e84cc83db07b42664037806e1332181cb4709990c061a084cc82d305a426642f99cca1332177ce7309990b9614c830885af389426642bb96ae133215bc39d09990ace6b484cc82a7054c26642b199021332156cc8d099901f603e84cc851b0a34266429f855a133214ec6f509990a5637984cc80ff) (ReplayFast.packedGroup 6 0xb6415440d3806200fa065c4670e7d031e23989a30fe5030e2658fbe817708fc4a140b394ae150401fc2f31689000e0568205131a2a442a08c2903b200fc0018a56807f01b4056898d15220764102803f14ad027e21c833905b60b3c0e7841109020a0c233809d08ae129c218801506d9026e19186d4811b3e1400a8aa70d1a2bba043cb650631020617d82d30e72113c15440798b7202b203bc5b7015901ce22e809c80df1134632406186e60dd4140813b0289009e10481d10036005401b8afd05160b3c3be8061059a295c623805910da09e40138b2b0daa24cc3a7851080c3119c185873a80b301dc6234027802a0ad45538685059e0a2c10483130d7a263454882790daa1d3c3ca8a57188e21b443a8873165622144568801126624d453b8375046a08dc0c380c3055e0484210826b05c21cec25b844707fa009c101405381b62b4200dc01508720882005c015001621b42ed80cf136e036c05681c30912016425484670442014c52b87970036051c1ca838880a70cc431e801500a6311a02cc4890b0a05dc1108205072a05c2020c49303e9002e00a8aa707f200dc57e898d15222cac4db800b0b1212242bd8579015a036c020822100b2295c07f85330a6e2b74540837c80b300540e680cd06c20b344fe84670626082434680dd0a6605a2020c0db0dc2083c092809b10e613fc5908e8e801700544db804114ae1e5c0e881cd001602b400d8147072a0e240bb846702561282005c015006e2bf406d800b0926129456e400b8952129c2338533059a002c0664041802a088418a8015136e0cc431e804100a60cd2020c015136e0734198863d0082014e614815c80832c3c49e8873164221d44638015006e2bf41fc8571131a0d1c02984a709262b7426b80410a6e0232029c3f9131a14cc23b8add09ae02340204037806e0162025c2db0e6d00de01b8791085612140e88c0300c211dc2158037090a07440ac879118c2005402582b3076a014a030c42b006e12140e88159039a1e44630801500960acc1da846f0202128425384670b0a0184029c0ad15de150456e8aa700a62b42030c3ad02f2149c043405381b604945b18040809707442158015006e12141da805902b210c4297403b84fa09fc26e4037802a08842158015006e1a14777803b060e018439f8aa708a6350466983cf01ea1a1c0378aee8077005477780370d0a10ac4fe803b00962bbc3468aa708ca01cc39f8d4107b20832025c0370d0a10ac00a83b5017603842178d4100e60d7201dc685085600543448e1b15de11940d680c7030a02cc1da818906862f7c1d6837714ae15042c4842f1896014c056831515a20fcc06d833b10ea231c28084ff0a66135c0de8adc806f00dc025803b015901ce2158078809710ac21d83ad1ed500ee01b80150076012c4fe836100b101be37684710c66059a025c42b0dda1e3c5888541002a0204577825900960fcc625830f0d4e2a9c21f8e26809710ac376878f1622150407a801515a2036c12c8201030a295c6678873100221d4463880310da1ed42c483c309fe135c025807304020ba40378161013e09aa039c8850a820c5400a898d1522076a025c0730ff2057c0b0804f009604dc0d9853f11762102040c42b0dda1e3c588854101ea005456880db0412020452b8789062a333c4368873110a2c84065862507c609e41b940cb83be13bc326408188561bb40c2403b885600dc376803b05d901e623282b5083101de43688850a1d018618381aa807710ac01b86ed0f1e2c4401d805880a70054030403b806e1bb43c780f5002a2b44215854101b600ec57782590c66014c667806183ee08045f789fc80a71e3c21586ed0f6a162400a886d10ea2cac463850107e6312c18786a9054e27f201dc0370dda1e3c07a801515a2150406d86bd085618f401d82b30b120d8458f80e313fa2dac26b8c29030639fc56e8321154d00ee31e8541062a005456880db131a2a44107833b02d221b443a8873154e231c5908465176205642bb8c970b1211d41ff840301a613ec4fe80d50fda0fa426b827d03ca2b7411c80e6806f10ac00a8eef1a8211141068f2b076a0acc1cb83a7015a2bbc52b8541041e0c5402c81cd02b2085c553853308622b4406d8168805f189c36d864a80370cb4195801b0682243a013c1211baa118200dc34100360e8c0d7854901de3fb4004822307461d6c3db86ed15f1006e00c8341004e06bc07783250622006c538802f0b120d8403c401b86820c9400c801b004e06bc0778a7114762bf45688395006e00ec1f08baf019627f41008ce9161e24f4188805310e230fc577858915f21b5c254850b0e66018201dc341003229c40138361064a28ec06581f2805f251c0178076803700641a081af01de08441ca803b006e02040bb814115f210e400d408184220d04192803b06c2009c1888589087601e201bc395006e0b3203cca3b13fa04fc57e403b84220d841a08027007601e404080cb862227f457e8201022102061a080ef035e08441ca875b0a923fb400484b307061b3c69b87b680f30d041928a3a80770d041928a3b004e00ec0d7821106c20e541a0831113fa2bf4100811310e21624293407782fa0de40ba40618ebe195c20a80a4806f0dec03c402786820c940ff807f01de40440d78173070203ec0138061006e0a740b7830502fa))) (q (q (ReplayFast.packedGroup 6 0x1e4400287b90afe01e43db82c10ea61d5423d8053005e06b415a8037002a01a426380a309961c9c1c482a918fe01941aa8033000e3d52034c0090fa61e4400287b900f20b043aa8053005e00dc00a835700ca341416683d303360d5c00487d30f2200143dc857f00f21edc1608755005e06b400a8053056a00dc39380ef014611640f181c90712019202bc0c714ad003622d8efb08c50016004879108f61f4c3db87b9048201e42bf857b001a0b940028011006700bc3e9801500a60ad401b824f04be024c04b80d507c20e140aa8357025e047c173806480230b240f84005801a00243e987910f7215e42bd8053005e06b401b8015049600142988011013a11e41b084c680231f4c3c887b7048211ec17287b900f203a400a803706aa0192002c307000a00440c5809c802302441b08118800b0c1c2378cf30aa20012006c0090fa61e443dc85790af61edc2378053005e06b415a8037002a0aa416d87290e4e028c0088361098e0d2c002c117000a045420f800c802300243c8802f0fa606b402982b50f6e0aa439380a30f7215fc14b875f048211ec16482db05260e3439485790af601e42378037002a00441cc8033013a015c1ab81170a62131a02bc057032e14c4032cad115ba295c2a3854080af0f840dc836c80673f2c04880570782117c1f0803303720d241b64011800a107c22f8011012202bc1e083e08023001404e806502522d2a004c02f056a1f4c053800900d2055c00884c30dfa011c0b582db049e1edc3ab874f052d01a60538009005e0ad43e981570022130c37e8735017e1dec03440a78fa6029c0ab8f7b002500fe57789fd007e295a053c2c9005e1f4c0d68015056a1d3c3bd87930f1e004c26186fd0186060c0b5873500d2116c22f829706d204a411a80e700e32bbc05989fc80d31c3c029802f006e005421082e301810026029802f0fa60ad401b801500d201c405381570012130c37e87350e1e02fc3ab874f0ef60a5c21080c195a22b742ec80f9095902fe3e98f7a814f0ad43e980a7098600243c782cf0dda05641ad873705a60a1c20d40a7856a1f4c20c80090dfa05ac12f873e80e300bc3e982b505820c8400484c30dfa1cd40b582db00e2093c20240718eae1d7c06f4069802a243a029c7d300d100be029802f009b1f4c2a083a700d100be3e9807100a600dc00a8a91131a2bbc5538169072e058c0d48a57041e0c540178685011a27f41e78d1b014e013406087910f6a1b5c5a685710f1221b4439888516fe21842878375097a02fc13f827b026a04e409b82a108d2249c2e987c91bf20c742cf848e818300541e78d1b02d20e5c52b8307062a1e240b1820f0352263454880370fa605146a0816b0e6e11fc248870f0a2a033c19d886d10e622145bf850f06ea12f405f87c904fe09ec09c813b087a056c2348212814f00541e78d1b0fa601c429781451a8205ac3da8491024d00be00a80530fa601c4577802f154d01363ac84e30a0605143da402f82d20e5c52b831502c6083c0d48015131a2a4401b8b4d0f1221b443a8873110a2c842878375017e00bc13d8139026e04ec23486510dc60a6c060812d009a204a038c0370002029c37b826d01c20b3c038405380a600544fe8015024b0d844db4053822604943e9817b002a02341128015006e1f4c0ef81ed00a62b4429d8aef03ea05d2029c7d303be07b400a805283db06a403c87bc83bf1b5c12081df019e00545778ad1136e0fe406d81b11daa06a403c890102ee2dac0a38c7914ad077e36b8037002a2bbc56883f90a7609dc5fd412582261f4c09286ed006e1e3c58883cf002a05ec2a08aef15a227f40ef81ed0c3232520facb6b17f507b6376878f0fa6036c0d487b6824b04940f2c357021905ae15e8c86824b044c2a0801515a200543e9817b15de00546a083f9006e1f4c37e81e51936036c46488c516d62c84092816b04560acc20d8ca5093e1cfc124868503ee34aa092c0370fa61bf40f28c9b11922dac09241e58352061c3de41df8b12166c0d487bc825b08b41ef812d1bed066e15a819a83b31f4c29141d7856a14820e9c2470f4d07461048c2b1da9071607980f70a2d017e02f8289029e051c1c6415582aa074a0bcc155098905460aa8150815b05e4056417782ee02b20e1c43b0159070622580ac837f122405641b7836e02b203ec07d015901fe03f80ac81fb03f405641b3838a02b20d8c1c1015906be2e580ac83570e5405641a9875a02b2075c0eb0159020e04180ac8313172405641878b9a02b20a3c147015905b60b680ac82cb05940564143828602b20c1c7b70f7a15f43c7849700220024009839a82fb10e42964095887202520bac209030505ce195831a817b086c05e40a7802a029a0b8cd3d077105be3cb844282d711c40b5414f8656053a0b4c015081d00a61368028829317bc0a44167802a1c020b0c0151f75057e15f851882b31bb41f14145802a3bba0a0c1fd036104ce13483b882430b143f54113954e00545524111931a00544c4410d936e040600a89b481ff2a4400a8a8c81f70bc41e2886881eb083c0df8cb281570d5c1b0854119d227f2037c01b176211940e680aa80bf07fc056404580be107420584650d4e40b4625854d008a1d74037407180e21cd2077c7270e460852073c75b0691038e0be80ac81bb078c22f40d585b6) (ReplayFast.packedGroup 6 0xfc04881410a8200bc57c841b01a601f42338e7f12f20724184800b026235040e084a0807f019c0868141012230a400c81a50a8200bc06d8bfb10da21d44398b0f1206231c590893d009a1df40dd85a7178e106c21c80470dae00fa026c067003206940138afd0faa013417b8084809b00640d287d500ce0f2c0a9402780ce00640d2805d021e04340a08a57012230a42a083150f122a440e6802f011a2bf46238059015e21b44398b0f04f22cac4428b21127a18bc1a380c315f2106c1f0804d0f4a1b5c203802704e615c405c404d805e295c08681410a82023457e80911852311c587893d15f221cc590834710da2cac317888500ba0c543c48a91003206942c485910116101c026408d80ce00640d2805d021e023202eca57021a05042a08a910032017457e8037033d017601780db0fe6169c4368243110a1b6436f805c8107038c0bb808300fe050c0a38d410182243a046c7d50386054a02ec3150f12019c063850f0586037a01fc4650e761cfc38782dd056900361f8810d068200fc07b800d01162be201fc10d0682024457c83570a8200bc5a2886d16560174683803e80bb00bc0488067021a0d0405f843106ae15040e68b4510da2214595831301862be402e877d152230a40468aa7016603542c484811972350436c80dd14ae01642398a7701bf078403040dd9a0e0c2206ac02f168a21b45bf888516560c4c3be8067094e12842e9846701a6295c02c847314ee1f240f086c700c102ce36f80b281a70b3406640cf80961502061c42903e502fe57e81630faa02fa060c795029d02fe217815280f703ac03d40b981063502006c067021e048c0064069830e01a205bc96906a502ce2d483f711fe1e92033c10d003206941ab8066807f10e421881cd00ba01bc09e803e80cf02cc01780670a8102ce05380170a8200640d28af9000a0244057ce7f005d014e57c805315a1029e1a0810c814704cc568409386ca0432048c01900e20692040c165070901ee07e890e80e301945e189968073036c01c8bfa80d301e44944017802e2bf2032c3611781017e0d787b880bb113410b404d805e2a9c04683f903a1012e0fe807a808f00bc046811307f20aac326403f88ca0ad40eb8007031d003607b843101e60032019c32b00bd00be577801515d9006e3c88dc2801f062404180e2801b071419980e2800f00dc00a8afd000e058457781670b1208840f280f50a81001e00d80150442003400781e515de001c2a0400f802a00dc57e86d70b12058424081bf15a2003c0f28540801f036c0e9400d801a003c0b0400d801a003e037810c801b005457780150b1200dc57e81e50a8203d40b34007802a12040058ad0800b1f4c01782b50012001c0238005002a051405b4005800e00240ec8005074e06a41cb802f056a1f4c00a800d06ee066c39e809d001e01741548235049601c2007c037002a003c125834500c9003e15a8037002a019417182a9046a01c2006c791001200141d381a9072e00dc00a800f03320644006892709ce0192007c03309c6139c0074033800e001401782b50066003c025803f009a043202ec44f08aa144a026c7d30aba144c22783d90e79012e1b0810c807f001c01782b5055208d40048033001e07640028397002a00fc02640338bd60d2a007c005074e06a41cb8037002a0192006c19905a9001e3e9802f00120b3c00384c30e4e00cc00a8d40800f005400283a7000e0db4003800d001e001437e86d7059e00240ec8397005e00542ae81cb0a260fcc026831315de295c4fe80d303a1001e0068005001e1eb437e8009074e06a41cb802f056a001c086855d1dc1001e167854d051e0b2c271836108a21d8c0648103000e0cba006c005074e005400787290f5a1bf416d82cf001207640d48397005e0ad401b8d41001a012c0868091037231f406e80b88097005401b802f000a06a41d3842105c62b442a08add0bb212c2006c00d05c60192006c00d00961544032404b813a131c16084e70bd60172019c7910f69003e3e9802f056a00141ec873e8013001401782b50fa600543d980090026003c20c8d1a80270bec025400f805e002415a87d3000a1ecc0618163072e005404e800f050e056468d400f806600dc01780090b6a082c25585c7000a1ecc0d48397056a1f4c00782c900260544167815903f607bc1e883dd05520a940ce84551612041c06789c7009900ce00485b5000a1ecc0b18397005e0ad43e981d50a1a141c16781590832020417e828703de0aa2004c02f000a0e9c0d48397006e0054004841307ca0c3c0bc81f707e616245688a570a820c5406d8ccf04c621d456e88c705820b8c12d8cf2801300140d4802f056a00dc00482c105c600cc2a8810c806733cc67881788013005456e8005074e06a40b18397006e00545778ad114ae150418a820f04c50016034802f000a0b8c004879100a61f4c01b801503ca00ca034c02f000a0024049806901261e4415a87d318c20c942bf857b1a0a0e243b183d309960b2c39e40938f221f4c3aa828f0f7215fc682838907a6066a034c02f000a0b8c00487910fa60054029803700d20c443dc807915a22b747a5854080d300243c880690122052c1c44069805e00141bb80090f221f4c03482cd03360b2c6b5857b0ec501a63c887d31a0a1ee2019c7b900ca01e2002c0090fa6)) (q (ReplayFast.packedGroup 6 0x33a2003caf9009a001a005c9b706ae26dc57e854100160046008806480172b440058af88023000c2cc85528017013400c855d01e601fc05d895916120382004c7510eae1d7c01780d8800b3bd40d34003821a0d040028003006e2be2001c22101da2bf42a0800b0012004452b89fd136e0c4c3be800315a20884548898d000a2be405180130b4e036c3f980c7048621b44398b0f047608dc01888851002143c1ba86c3027204ec00a800700c2080c55383f500ea013c10387f8802b080402d86e5053613e401d401395f2039c0518221000a000c05c8015002607040404013844200140618af90146039c00989fd0efa008421680c10e1e0b3c6a0845300c605f420d85d300aa33a200ac00501862be4232808b005207046a04011801227f42a0800315a208840028af90186028c0738013039e0db40088aa7002a33a443a88c7005a3504229806306ee00ac2d380db003a2b7423b81bc8057039c008802d1a8200140d581c1005500b605180b9059e12743ca809a8057001405180e70026073c010842d01820b3c6a08453042e018c0be812b06ee06540bb4021839e11dc03940158836032c0694011800a02e4232802900d23502004c5410022295c23789fd00062b44110800501722be406180a3136e025400485a701b600541214009814600141108095039a295c2b8800315a206fc0208add09ae0084674820110da01646968b2b023609f413f862f0012042c0848ac48043028c00180b900d9004623785410efa000c5688221000a02e457c80c301460db404a80110fe62c3c49e8bc7002b1b5c0404011839a028c3cb81bf0356021c0a38177005604ac1d7818f08ce0e22005c1250441001e21c84650836009c39f4005800a0884076812513fa1504189800315a22bf42cc813f15fa04940018ad10efa04741898599021e002c57c80030146009c20d8229000d002e548898d00062b442cc801f14ae1df408e818d017202cc057833f014a038c019824d016a1422003c05f01620922001c0070682000a003c3f1000e000400182bf012202e41b187cf0ef205241b4830d052e01dc00840078006001c005801703fa0cf436b877d0f42250c5b58ce90345002e003800303fa0afc04880150172035405080df006a0224117836903ce07ac0a4842d017e1dd427083b700861b443cc871f0afa160c5e68097018a14aa003c00301220afc27980b9000e011c02e8363001600840218797010615341b4400b800e005c52b86d7001500860108363057e024405c83cb02e60c341f6816f0a99008601f80e90105002e15f809101722c340548936800f024415f81fd09e601ac19e80b901aa028407280df03ee038c1b48021029210b43ba8007076e010c52b8015151a2bec4c4803c800f03241968e5714ae16242a580168007000c002c0050441000e1f88afd15f226dc06783310006028c05c8431039a011421c8007001600b4042842d06d21d4c038822f03ce03741548481013e1c9c2504085800e10c405180b909c201c411781eb03ce0edc06e857d008100b61e18bae801702340054007808a10c405180b9010a023c003802d0942129c02084670e4e115c216809d049a0aa2001c0cf06261df400181f7196621c44368fad16fe305456e4003816a000c4a18b6b015501ce21c80a3031e129c2338072810f06ac0a380ac8007021c0014045808a000a04fc09f000502f605e8002816b02d4001406380c6000a075c193000503a610e800281cf058400140e583d2000a071c21b000503861d9800281bf14f400140dd81ca000a06ac4f100050006000800281830a44001408f811e000a014c029000502fe0af80028177312c00140b9850a000a059c2b9000502be1938002814b0bac00140a384da000a050c2ff000502461638002811b0c0400140858632000a041c2190005010e0218002810302940014025804a000a016c02d000501fe7a3800280ef141400140719892000a036c2ef000501a666f800280cf372c00140098012205a02fc4f50005017614a8002809b1a9c001404784ba000a01fc417000500e632b8002805f18cc0014027829a000a011c6f70005006620580028017000c21c826d029a106c04f8736801318f4001c0090146012c2a083f100ce006400a81a300061f3c0b180231cc60bdc6e640038006002c017820900da005a011c3f100ce095c2e382ac8033019c1f8804b0a82008c57e81630031008e01783f10006002c756894316d62d1403840198012014a001c3f101fe000a007c41b021e020c0078245051a09cc03e816d0341003e041800f00ee3502006c10f036e06cc15b82cd013a060404082728007003408680190682012c00b811102ba002c2a080670362043c079800f0682094c614800315f200f403b841b14ae35040b3828d0182094417c807f0465006600480a2801b019c087800d003226dc6a8802300bd0066033810f00120d04029400d8f3600240338ad11aaa05c417b80688013029c0258541001200340488afd003206940178039000b001457c400980320694033804b0a8200340488c2915fa00bc1898af9056600247dc86250d1208f435e817f1a0e21ec43f88fb100222ac524864d18a23b8c1ff80a101f5003608680910282150400585990efa00bc05d87a28017003405180a70032069406180670032069408681cd004e) (q (ReplayFast.packedGroup 4 0x143c1ba80d701a2237c0fc8121026e04ec25c8e3d0846178a003c00700120192003c00315f2030c18981cd06c2009c20d810f13fa341c43d8b0b110e0cd40fb824904a201f413c80d30edd00060038541001626dc00080028017001c57e8541002226da003c003000e26dc2a08361000a26345488aa713fa014c18981a9072e058c52b8201054e21ec43f8b0b110e20045cb8c0901ae01440ed4007800604940038afd0a82002c4fe4007800600340928afd0a822b444fe823d0012001c57c4009838e000a003c313000a2a9c548898d0012295c00f80071f5a2b72006c12506d90026013800d017a01ec0074007800e1df429c8c15016e25444a4888b1272343c0da8c3e800f07745ff879c800b024c4db83570a82000c0038ad1136e0014000caf906c21f4c01189fd0002061411e8056800300040d487b90f6e01e4033400795f20064002804d00021f4c01183cd0072006c004400581262bf44db8357000a001c3be8541002604745684013808a2be2002c0130682005c0098099000e004c00280030b420054138835101d500561b1802480272bf44db8357000e150409289fd0006002e11e81051d59001e05389b706ae002c4db854100062ec4003806515f2030c045806f08ca013461d82e106ee06f413884630092000c100823d01e2) (ReplayFast.packedGroup 2 0x3f10096000c1a0800080070404000c003000215044db800506c2071c4fe40058006001c57c803715fa030c18981cd000a2a9c548898d06c2009c20d89fd07aa002452b80cd01a60f2c1dd83bd08ce341c194887b04de2c2c146833503ee0942004c0030efa0c4c153887b1616221c58f871d188e)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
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
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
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
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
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
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h27 h30 h31 h56 h58 h60 h63 h64 h92 h122
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u27 Z3012 27) 57) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3335,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z875,Z3999,Z875,Z875⟩,Z1730,Z2448⟩,⟨⟨Z291,Z3578,Z291,Z291⟩,⟨(R Z1046 u5 5),Z4088,(R Z1046 u5 5),(R Z1046 u5 5)⟩,(R u37 Z1906 37),Z2645⟩,⟨⟨Z486,Z3783,Z486,Z486⟩,Z1222,(R Z2143 u58 58),Z2795⟩,⟨⟨(R u7 Z707 7),Z3926,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1490,(R u101 Z2313 101),(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3412,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z903,Z4018,Z903,Z903⟩,Z1765,Z2487⟩,⟨⟨(R u7 Z340 7),Z3647,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1102 u30 30),Z4108,(R Z1102 u30 30),(R Z1102 u30 30)⟩,(R u101 Z1941 101),Z2682⟩,⟨⟨(R u92 Z580 92),Z3830,(R u92 Z580 92),(R u92 Z580 92)⟩,(R u57 Z1253 57),(R Z2193 u59 59),(R Z2858 u127 127)⟩,⟨⟨Z761,(R Z3946 u12 12),Z761,Z761⟩,Z1535,Z2345,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3471,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u27 Z932 27),Z4051,(R u27 Z932 27),(R u27 Z932 27)⟩,Z1837,Z2547⟩,⟨⟨(R u1 Z396 1),Z3708,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u7 Z1139 7),(R Z4127 u60 60),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R Z2035 u56 56),(R u37 Z2706 37)⟩,⟨⟨Z628,Z3878,Z628,Z628⟩,(R u92 Z1316 92),Z2250,(R u57 Z2923 57)⟩,⟨⟨Z796,Z3964,Z796,Z796⟩,(R (R Z1605 u91 91) u127 127),Z2369,(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩⟩,⟨⟨⟨Z186,Z3531,Z186,Z186⟩,⟨(R Z991 u28 28),Z4068,(R Z991 u28 28),(R Z991 u28 28)⟩,Z1868,Z2594⟩,⟨⟨(R Z462 u12 12),Z3754,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1182,Z4147,Z1182,Z1182⟩,(R u121 Z2093 121),Z2771⟩,⟨⟨(R Z678 u30 30),Z3902,(R Z678 u30 30),(R Z678 u30 30)⟩,(R u92 Z1437 92),Z2266,(R u121 Z2944 121)⟩,⟨⟨(R u1 Z823 1),Z3981,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1656,(R u63 Z2401 63),(R Z3314 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3341,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z879,Z4004,Z879,Z879⟩,Z1751,(R Z2459 u64 64)⟩,⟨⟨(R Z298 u69 69),Z3593,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1054,Z4092,Z1054,Z1054⟩,(R u37 Z1913 37),Z2651⟩,⟨⟨(R u27 Z509 27),Z3789,(R u27 Z509 27),(R u27 Z509 27)⟩,Z1227,Z2152,Z2799⟩,⟨⟨(R u7 Z723 7),(R Z3931 u56 56),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1496,Z2329,(R u63 (R u57 Z3118 57) 63)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3425,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z908,Z4022,Z908,Z908⟩,Z1791,(R u57 Z2497 57)⟩,⟨⟨Z360,Z3654,Z360,Z360⟩,⟨Z1109,Z4112,Z1109,Z1109⟩,(R u37 (R u7 Z1971 7) 37),Z2686⟩,⟨⟨Z587,Z3839,Z587,Z587⟩,(R u121 Z1271 121),Z2218,Z2889⟩,⟨⟨Z773,(R Z3950 u12 12),Z773,Z773⟩,Z1540,Z2349,Z3187⟩⟩,⟨⟨⟨Z141,Z3506,Z141,Z141⟩,⟨Z947,Z4055,Z947,Z947⟩,Z1842,(R Z2562 u58 58)⟩,⟨⟨(R u65 Z421 65),Z3715,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1151 u31 31),Z4133,(R Z1151 u31 31),(R Z1151 u31 31)⟩,Z2055,(R u37 Z2719 37)⟩,⟨⟨Z637,Z3882,Z637,Z637⟩,(R Z1339 u122 122),Z2254,(R u57 Z2927 57)⟩,⟨⟨Z801,Z3968,Z801,Z801⟩,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),Z2373,(R u63 (R (R Z3237 u31 31) u59 59) 63)⟩⟩,⟨⟨⟨Z190,Z3546,Z190,Z190⟩,⟨(R Z995 u28 28),Z4072,(R Z995 u28 28),(R Z995 u28 28)⟩,(R u37 (R Z1888 u5 5) 37),Z2613⟩,⟨⟨Z472,Z3759,Z472,Z472⟩,⟨Z1194,Z4151,Z1194,Z1194⟩,(R u121 Z2106 121),(R Z2777 u56 56)⟩,⟨⟨Z683,Z3908,Z683,Z683⟩,(R u92 (R Z1441 u91 91) 92),Z2270,(R u121 Z3039 121)⟩,⟨⟨(R u65 Z843 65),Z3986,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u37 (R u1 Z1678 1) 37),Z2415,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3384,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z884,Z4008,Z884,Z884⟩,Z1755,Z2472⟩,⟨⟨(R u71 Z320 71),Z3615,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1067,(R Z4097 u60 60),Z1067,Z1067⟩,(R u101 Z1932 101),Z2674⟩,⟨⟨Z523,Z3810,Z523,Z523⟩,Z1235,(R Z2166 u122 122),(R u63 Z2817 63)⟩,⟨⟨(R u71 Z742 71),Z3935,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1527,Z2335,(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3445,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z913,Z4026,Z913,Z913⟩,Z1817,(R u121 Z2516 121)⟩,⟨⟨(R u71 Z366 71),Z3663,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1123,Z4118,Z1123,Z1123⟩,(R u101 (R u71 Z1997 71) 101),Z2690⟩,⟨⟨(R u92 Z592 92),Z3861,(R u92 Z592 92),(R u92 Z592 92)⟩,Z1288,Z2222,Z2901⟩,⟨⟨(R Z780 u12 12),(R Z3954 u12 12),(R Z780 u12 12),(R Z780 u12 12)⟩,Z1544,Z2358,Z3198⟩⟩,⟨⟨⟨Z160,Z3512,Z160,Z160⟩,⟨(R Z968 u91 91),Z4059,(R Z968 u91 91),(R Z968 u91 91)⟩,Z1846,(R Z2567 u58 58)⟩,⟨⟨Z446,Z3721,Z446,Z446⟩,⟨(R u71 Z1165 71),(R Z4137 u60 60),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2059,(R u101 Z2740 101)⟩,⟨⟨(R Z650 u69 69),Z3886,(R Z650 u69 69),(R Z650 u69 69)⟩,(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59),Z2258,(R u121 Z2936 121)⟩,⟨⟨Z805,Z3972,Z805,Z805⟩,Z1634,Z2377,Z3304⟩⟩,⟨⟨⟨Z262,Z3566,Z262,Z262⟩,⟨(R u92 Z1001 92),(R Z4076 u60 60),(R u92 Z1001 92),(R u92 Z1001 92)⟩,(R u101 Z1892 101),(R Z2619 u59 59)⟩,⟨⟨Z478,Z3764,Z478,Z478⟩,⟨(R Z1206 u56 56),Z4156,(R Z1206 u56 56),(R Z1206 u56 56)⟩,Z2124,Z2784⟩,⟨⟨Z694,Z3915,Z694,Z694⟩,Z1447,Z2276,Z3095⟩,⟨⟨(R u65 Z851 65),Z3990,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u101 (R u65 Z1704 65) 101),(R Z2433 u127 127),Z3324⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3390,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z895,Z4012,Z895,Z895⟩,Z1759,Z2483⟩,⟨⟨(R u71 Z331 71),Z3619,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1076,Z4103,Z1076,Z1076⟩,(R u101 Z1937 101),Z2678⟩,⟨⟨(R Z544 u91 91),Z3821,(R Z544 u91 91),(R Z544 u91 91)⟩,(R u57 Z1245 57),Z2170,Z2836⟩,⟨⟨(R u71 Z749 71),(R Z3941 u12 12),(R u71 Z749 71),(R u71 Z749 71)⟩,Z1531,Z2341,(R Z3155 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3452,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z921,(R Z4030 u56 56),Z921,Z921⟩,Z1825,(R u121 Z2529 121)⟩,⟨⟨Z386,Z3670,Z386,Z386⟩,⟨Z1127,Z4123,Z1127,Z1127⟩,Z2022,Z2696⟩,⟨⟨Z605,Z3874,Z605,Z605⟩,(R (R Z1312 u28 28) u58 58),Z2228,Z2908⟩,⟨⟨Z790,(R Z3958 u12 12),Z790,Z790⟩,Z1550,Z2365,(R Z3207 u122 122)⟩⟩,⟨⟨⟨Z181,Z3522,Z181,Z181⟩,⟨Z976,Z4063,Z976,Z976⟩,Z1859,(R Z2589 u122 122)⟩,⟨⟨Z458,Z3727,Z458,Z458⟩,⟨(R u71 Z1172 71),Z4142,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u57 Z2070 57),Z2758⟩,⟨⟨Z665,Z3898,Z665,Z665⟩,(R u92 Z1433 92),Z2262,(R u121 Z2940 121)⟩,⟨⟨Z811,(R Z3976 u56 56),Z811,Z811⟩,(R u92 Z1643 92),(R u63 Z2388 63),Z3308⟩⟩,⟨⟨⟨Z284,Z3572,Z284,Z284⟩,⟨Z1023,Z4082,Z1023,Z1023⟩,(R u101 Z1899 101),Z2641⟩,⟨⟨Z482,Z3775,Z482,Z482⟩,⟨Z1215,(R (R Z4162 u56 56) u60 60),Z1215,Z1215⟩,(R Z2138 u58 58),Z2791⟩,⟨⟨Z702,Z3922,Z702,Z702⟩,Z1479,(R u101 Z2304 101),(R Z3099 u122 122)⟩,⟨⟨Z866,Z3994,Z866,Z866⟩,Z1726,Z2439,Z3330⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3337,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z876,Z4001,Z876,Z876⟩,Z1732,Z2450⟩,⟨⟨Z293,Z3579,Z293,Z293⟩,⟨(R Z1049 u5 5),Z4089,(R Z1049 u5 5),(R Z1049 u5 5)⟩,(R u37 Z1907 37),Z2646⟩,⟨⟨Z487,Z3784,Z487,Z487⟩,Z1223,Z2144,Z2796⟩,⟨⟨(R u7 Z710 7),Z3927,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1493,(R u101 Z2316 101),(R u57 Z3112 57)⟩⟩,⟨⟨⟨Z61,Z3413,Z61,Z61⟩,⟨Z905,Z4019,Z905,Z905⟩,Z1773,Z2488⟩,⟨⟨(R u7 Z342 7),Z3651,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1103,Z4109,Z1103,Z1103⟩,Z1957,Z2683⟩,⟨⟨(R u92 Z582 92),Z3833,(R u92 Z582 92),(R u92 Z582 92)⟩,(R u57 Z1254 57),(R Z2194 u59 59),Z2886⟩,⟨⟨Z762,(R Z3947 u12 12),Z762,Z762⟩,Z1536,Z2346,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3477,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u27 Z935 27),Z4052,(R u27 Z935 27),(R u27 Z935 27)⟩,Z1839,Z2548⟩,⟨⟨(R u1 Z398 1),Z3710,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1141 7),Z4128,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2049,(R u37 Z2710 37)⟩,⟨⟨Z631,Z3879,Z631,Z631⟩,(R u92 Z1325 92),Z2251,(R u57 Z2924 57)⟩,⟨⟨Z797,Z3965,Z797,Z797⟩,Z1606,Z2370,(R (R u63 (R (R Z3233 u31 31) u59 59) 63) u64 64)⟩⟩,⟨⟨⟨Z187,Z3534,Z187,Z187⟩,⟨(R Z992 u28 28),Z4069,(R Z992 u28 28),(R Z992 u28 28)⟩,Z1869,Z2601⟩,⟨⟨Z467,Z3756,Z467,Z467⟩,⟨Z1184,Z4148,Z1184,Z1184⟩,(R u121 Z2096 121),Z2772⟩,⟨⟨Z679,Z3903,Z679,Z679⟩,(R u92 Z1438 92),Z2267,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u1 Z827 1),Z3983,(R u1 Z827 1),(R u1 Z827 1)⟩,(R u37 (R u1 Z1666 1) 37),Z2404,(R Z3315 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3351,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z880,Z4005,Z880,Z880⟩,Z1752,(R Z2460 u64 64)⟩,⟨⟨(R u7 Z304 7),Z3596,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1056,Z4093,Z1056,Z1056⟩,(R u37 Z1914 37),Z2657⟩,⟨⟨(R u27 Z512 27),Z3791,(R u27 Z512 27),(R u27 Z512 27)⟩,Z1228,Z2154,Z2802⟩,⟨⟨(R u71 Z736 71),(R Z3932 u56 56),(R u71 Z736 71),(R u71 Z736 71)⟩,Z1497,Z2330,(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3427,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z909,Z4023,Z909,Z909⟩,Z1799,(R u57 Z2499 57)⟩,⟨⟨(R u71 Z361 71),Z3656,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1113,Z4114,Z1113,Z1113⟩,(R u37 (R u7 Z1973 7) 37),Z2687⟩,⟨⟨(R u92 Z588 92),Z3840,(R u92 Z588 92),(R u92 Z588 92)⟩,(R u121 Z1279 121),Z2219,Z2890⟩,⟨⟨Z774,(R Z3951 u12 12),Z774,Z774⟩,Z1541,Z2351,Z3192⟩⟩,⟨⟨⟨Z153,Z3508,Z153,Z153⟩,⟨Z950,Z4056,Z950,Z950⟩,Z1843,(R Z2563 u58 58)⟩,⟨⟨(R u65 Z424 65),Z3716,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1158 71),Z4134,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2056,(R u101 Z2729 101)⟩,⟨⟨Z641,Z3883,Z641,Z641⟩,(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59),Z2255,(R u57 Z2928 57)⟩,⟨⟨Z802,Z3969,Z802,Z802⟩,(R (R (R Z1630 u30 30) u31 31) u64 64),Z2374,Z3301⟩⟩,⟨⟨⟨Z191,Z3550,Z191,Z191⟩,⟨(R Z996 u28 28),Z4073,(R Z996 u28 28),(R Z996 u28 28)⟩,(R u101 Z1889 101),(R Z2615 u59 59)⟩,⟨⟨Z473,Z3760,Z473,Z473⟩,⟨Z1196,Z4153,Z1196,Z1196⟩,(R u121 Z2109 121),Z2780⟩,⟨⟨Z685,Z3909,Z685,Z685⟩,(R u92 (R Z1442 u91 91) 92),Z2271,(R (R Z3050 u91 91) u127 127)⟩,⟨⟨(R u65 Z845 65),Z3987,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u101 (R u65 Z1692 65) 101),Z2421,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3385,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z887,Z4009,Z887,Z887⟩,Z1756,Z2473⟩,⟨⟨(R u71 Z321 71),Z3616,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1070 u69 69),(R Z4098 u60 60),(R Z1070 u69 69),(R Z1070 u69 69)⟩,(R u101 Z1933 101),Z2675⟩,⟨⟨Z526,Z3811,Z526,Z526⟩,(R u57 (R u27 Z1239 27) 57),(R Z2167 u122 122),(R u63 Z2824 63)⟩,⟨⟨(R u71 Z745 71),Z3936,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1528,Z2336,(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3446,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z914,Z4027,Z914,Z914⟩,Z1818,(R u121 Z2519 121)⟩,⟨⟨(R u71 Z367 71),Z3665,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1124,Z4120,Z1124,Z1124⟩,(R u101 (R u71 Z1999 71) 101),Z2691⟩,⟨⟨Z594,Z3866,Z594,Z594⟩,(R (R Z1309 u28 28) u30 30),Z2223,Z2904⟩,⟨⟨(R Z783 u12 12),(R Z3955 u12 12),(R Z783 u12 12),(R Z783 u12 12)⟩,Z1545,Z2359,Z3204⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3515,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z970,Z4060,Z970,Z970⟩,Z1848,Z2579⟩,⟨⟨Z447,Z3722,Z447,Z447⟩,⟨(R u71 Z1167 71),Z4138,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2061,(R u101 Z2742 101)⟩,⟨⟨(R Z651 u69 69),(R Z3895 u12 12),(R Z651 u69 69),(R Z651 u69 69)⟩,(R (R (R u27 Z1367 27) u31 31) u59 59),Z2259,(R u121 Z2937 121)⟩,⟨⟨Z806,Z3973,Z806,Z806⟩,(R u92 Z1637 92),Z2382,Z3305⟩⟩,⟨⟨⟨Z264,Z3568,Z264,Z264⟩,⟨(R u92 Z1010 92),Z4077,(R u92 Z1010 92),(R u92 Z1010 92)⟩,(R u101 Z1895 101),Z2632⟩,⟨⟨Z479,Z3769,Z479,Z479⟩,⟨Z1209,(R Z4158 u56 56),Z1209,Z1209⟩,Z2126,Z2786⟩,⟨⟨Z699,Z3916,Z699,Z699⟩,(R (R Z1469 u30 30) u31 31),(R u37 Z2278 37),(R u92 Z3096 92)⟩,⟨⟨(R u65 Z856 65),Z3991,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1712,(R Z2434 u127 127),Z3325⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3392,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z897,(R Z4013 u56 56),Z897,Z897⟩,Z1760,Z2484⟩,⟨⟨(R u71 Z332 71),Z3620,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1080,Z4105,Z1080,Z1080⟩,(R u101 Z1938 101),Z2679⟩,⟨⟨(R Z545 u91 91),Z3823,(R Z545 u91 91),(R Z545 u91 91)⟩,(R u57 (R u27 Z1248 27) 57),Z2183,Z2839⟩,⟨⟨(R u71 Z751 71),(R Z3942 u12 12),(R u71 Z751 71),(R u71 Z751 71)⟩,Z1532,Z2342,Z3158⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3456,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u27 Z922 27),(R Z4031 u60 60),(R u27 Z922 27),(R u27 Z922 27)⟩,Z1827,(R u121 Z2532 121)⟩,⟨⟨Z387,Z3675,Z387,Z387⟩,⟨Z1128,(R Z4124 u56 56),Z1128,Z1128⟩,Z2026,Z2698⟩,⟨⟨Z609,Z3875,Z609,Z609⟩,(R (R Z1313 u30 30) u58 58),Z2234,Z2909⟩,⟨⟨Z791,Z3960,Z791,Z791⟩,Z1581,Z2366,(R Z3209 u122 122)⟩⟩,⟨⟨⟨Z182,Z3524,Z182,Z182⟩,⟨Z977,Z4065,Z977,Z977⟩,Z1865,(R Z2591 u122 122)⟩,⟨⟨Z459,Z3733,Z459,Z459⟩,⟨(R u71 Z1174 71),(R Z4143 u56 56),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u57 Z2074 57),Z2760⟩,⟨⟨(R Z675 u30 30),Z3899,(R Z675 u30 30),(R Z675 u30 30)⟩,(R u92 Z1434 92),Z2263,(R u121 Z2941 121)⟩,⟨⟨(R u1 Z814 1),(R Z3977 u60 60),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u92 Z1644 92),Z2389,Z3309⟩⟩,⟨⟨⟨Z285,Z3574,Z285,Z285⟩,⟨Z1025,Z4085,Z1025,Z1025⟩,(R u101 Z1901 101),Z2642⟩,⟨⟨Z483,Z3776,Z483,Z483⟩,⟨Z1217,(R Z4163 u56 56),Z1217,Z1217⟩,(R Z2140 u58 58),Z2792⟩,⟨⟨Z703,Z3923,Z703,Z703⟩,Z1485,(R u101 Z2307 101),Z3105⟩,⟨⟨Z868,(R Z3995 u56 56),Z868,Z868⟩,Z1727,Z2440,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3338,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z877,Z4002,Z877,Z877⟩,Z1749,(R Z2456 u64 64)⟩,⟨⟨(R Z295 u69 69),Z3589,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1050,Z4090,Z1050,Z1050⟩,(R u37 Z1910 37),Z2647⟩,⟨⟨Z490,Z3786,Z490,Z490⟩,Z1224,Z2145,Z2797⟩,⟨⟨(R u7 Z714 7),Z3928,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1494,(R u101 Z2317 101),(R u63 (R u57 Z3116 57) 63)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3417,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z906,Z4020,Z906,Z906⟩,Z1787,(R u57 Z2490 57)⟩,⟨⟨(R u7 Z343 7),Z3652,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1107,(R Z4110 u56 56),Z1107,Z1107⟩,Z1958,Z2684⟩,⟨⟨(R u92 Z584 92),Z3835,(R u92 Z584 92),(R u92 Z584 92)⟩,(R u121 Z1268 121),Z2201,Z2887⟩,⟨⟨Z768,(R Z3948 u12 12),Z768,Z768⟩,Z1538,Z2347,(R (R Z3183 u30 30) u58 58)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3488,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z940,Z4053,Z940,Z940⟩,Z1840,Z2554⟩,⟨⟨(R u65 Z415 65),Z3712,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1145 7),Z4129,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2051,(R u37 Z2712 37)⟩,⟨⟨Z632,Z3880,Z632,Z632⟩,(R u92 Z1326 92),Z2252,(R u57 Z2925 57)⟩,⟨⟨Z798,Z3966,Z798,Z798⟩,(R (R (R Z1627 u28 28) u30 30) u31 31),Z2371,(R (R u63 (R (R Z3234 u31 31) u59 59) 63) u64 64)⟩⟩,⟨⟨⟨Z188,Z3536,Z188,Z188⟩,⟨Z993,Z4070,Z993,Z993⟩,Z1870,Z2607⟩,⟨⟨Z469,Z3757,Z469,Z469⟩,⟨Z1187,(R Z4149 u56 56),Z1187,Z1187⟩,(R u121 Z2100 121),Z2773⟩,⟨⟨Z680,Z3904,Z680,Z680⟩,(R u92 Z1439 92),Z2268,(R u121 Z3027 121)⟩,⟨⟨Z833,Z3984,Z833,Z833⟩,(R u37 (R u1 Z1672 1) 37),Z2409,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3353,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z881,Z4006,Z881,Z881⟩,Z1753,(R Z2461 u64 64)⟩,⟨⟨(R u7 Z314 7),Z3613,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1058,(R Z4095 u56 56),Z1058,Z1058⟩,(R u37 Z1915 37),Z2663⟩,⟨⟨(R Z515 u12 12),Z3792,(R Z515 u12 12),(R Z515 u12 12)⟩,Z1229,Z2161,Z2804⟩,⟨⟨(R u71 Z739 71),(R Z3933 u60 60),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1498,Z2332,(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3430,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z910,Z4024,Z910,Z910⟩,Z1813,(R u57 Z2503 57)⟩,⟨⟨(R u71 Z364 71),Z3658,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1115,Z4115,Z1115,Z1115⟩,(R u37 (R u7 Z1974 7) 37),Z2688⟩,⟨⟨(R u92 Z589 92),Z3841,(R u92 Z589 92),(R u92 Z589 92)⟩,(R u121 Z1280 121),Z2220,Z2894⟩,⟨⟨Z778,(R Z3952 u12 12),Z778,Z778⟩,Z1542,Z2353,Z3193⟩⟩,⟨⟨⟨Z154,Z3509,Z154,Z154⟩,⟨Z956,Z4057,Z956,Z956⟩,Z1844,(R Z2565 u58 58)⟩,⟨⟨Z436,Z3718,Z436,Z436⟩,⟨(R u71 Z1161 71),Z4135,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2057,(R u101 Z2732 101)⟩,⟨⟨Z644,Z3884,Z644,Z644⟩,(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59),Z2256,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z803,Z3970,Z803,Z803⟩,(R (R (R Z1631 u28 28) u31 31) u64 64),Z2375,Z3302⟩⟩,⟨⟨⟨Z247,Z3563,Z247,Z247⟩,⟨Z997,Z4074,Z997,Z997⟩,(R u101 Z1890 101),(R Z2616 u59 59)⟩,⟨⟨Z476,Z3762,Z476,Z476⟩,⟨Z1199,(R Z4154 u56 56),Z1199,Z1199⟩,Z2117,Z2781⟩,⟨⟨Z687,Z3910,Z687,Z687⟩,(R u92 (R Z1444 u91 91) 92),Z2272,(R u92 Z3085 92)⟩,⟨⟨(R u65 Z847 65),Z3988,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u101 (R u65 Z1698 65) 101),(R Z2429 u127 127),Z3322⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3386,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z891,Z4010,Z891,Z891⟩,Z1757,Z2475⟩,⟨⟨(R u71 Z322 71),Z3617,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1072 u69 69),Z4099,(R Z1072 u69 69),(R Z1072 u69 69)⟩,(R u101 Z1934 101),Z2676⟩,⟨⟨Z532,Z3816,Z532,Z532⟩,(R u57 Z1242 57),(R Z2168 u122 122),(R Z2829 u56 56)⟩,⟨⟨(R u71 Z746 71),(R Z3939 u12 12),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1529,Z2339,(R u121 Z3149 121)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3447,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z917,Z4028,Z917,Z917⟩,Z1819,(R u121 Z2523 121)⟩,⟨⟨(R u71 Z368 71),Z3666,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1125,Z4121,Z1125,Z1125⟩,(R u101 (R u71 Z2000 71) 101),Z2692⟩,⟨⟨Z599,Z3868,Z599,Z599⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2224,Z2906⟩,⟨⟨Z785,(R (R Z3956 u12 12) u56 56),Z785,Z785⟩,Z1546,Z2361,(R Z3205 u122 122)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3519,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z971,(R Z4061 u56 56),Z971,Z971⟩,Z1849,Z2580⟩,⟨⟨Z450,Z3724,Z450,Z450⟩,⟨(R u71 Z1169 71),Z4140,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2064,Z2748⟩,⟨⟨Z652,(R Z3896 u12 12),Z652,Z652⟩,(R u92 Z1431 92),Z2260,(R u121 Z2938 121)⟩,⟨⟨Z807,Z3974,Z807,Z807⟩,(R u92 Z1638 92),Z2383,Z3306⟩⟩,⟨⟨⟨Z265,Z3569,Z265,Z265⟩,⟨(R u92 Z1011 92),Z4079,(R u92 Z1011 92),(R u92 Z1011 92)⟩,(R u101 Z1896 101),Z2637⟩,⟨⟨Z480,Z3771,Z480,Z480⟩,⟨Z1210,(R Z4159 u60 60),Z1210,Z1210⟩,Z2130,Z2788⟩,⟨⟨Z700,Z3920,Z700,Z700⟩,(R (R Z1470 u30 30) u31 31),(R u37 Z2291 37),(R u92 Z3097 92)⟩,⟨⟨Z859,Z3992,Z859,Z859⟩,Z1723,Z2435,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3395,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z899,(R Z4014 u60 60),Z899,Z899⟩,Z1761,Z2485⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3644,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R Z1097 u30 30),Z4106,(R Z1097 u30 30),(R Z1097 u30 30)⟩,(R u101 Z1939 101),Z2680⟩,⟨⟨(R u92 Z575 92),Z3824,(R u92 Z575 92),(R u92 Z575 92)⟩,(R u57 (R u27 Z1250 27) 57),Z2188,(R Z2853 u127 127)⟩,⟨⟨Z754,(R Z3944 u12 12),Z754,Z754⟩,Z1533,Z2343,Z3166⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3458,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u27 Z926 27),Z4032,(R u27 Z926 27),(R u27 Z926 27)⟩,Z1830,Z2541⟩,⟨⟨(R u1 Z389 1),Z3689,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1132 7),(R Z4125 u56 56),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2029,Z2700⟩,⟨⟨(R Z621 u5 5),Z3876,(R Z621 u5 5),(R Z621 u5 5)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z2247 u12 12) u60 60),Z2910⟩,⟨⟨Z794,Z3961,Z794,Z794⟩,Z1582,Z2367,(R Z3210 u122 122)⟩⟩,⟨⟨⟨Z184,Z3525,Z184,Z184⟩,⟨Z980,Z4066,Z980,Z980⟩,Z1866,(R Z2592 u122 122)⟩,⟨⟨Z460,Z3746,Z460,Z460⟩,⟨(R u71 Z1175 71),(R Z4144 u60 60),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u57 Z2076 57),Z2762⟩,⟨⟨(R Z676 u30 30),Z3900,(R Z676 u30 30),(R Z676 u30 30)⟩,(R u92 Z1435 92),Z2264,(R u121 Z2942 121)⟩,⟨⟨(R u1 Z817 1),Z3978,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1646,(R u63 Z2392 63),Z3310⟩⟩,⟨⟨⟨Z287,Z3575,Z287,Z287⟩,⟨Z1028,Z4086,Z1028,Z1028⟩,(R u101 (R Z1904 u69 69) 101),Z2643⟩,⟨⟨Z484,Z3778,Z484,Z484⟩,⟨Z1220,(R Z4165 u60 60),Z1220,Z1220⟩,(R Z2141 u58 58),Z2793⟩,⟨⟨Z704,Z3924,Z704,Z704⟩,Z1487,(R u101 Z2310 101),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z869,(R Z3996 u60 60),Z869,Z869⟩,Z1728,Z2442,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3339,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z878,Z4003,Z878,Z878⟩,Z1750,(R Z2458 u64 64)⟩,⟨⟨(R Z296 u69 69),Z3591,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1051,Z4091,Z1051,Z1051⟩,(R u37 Z1911 37),Z2650⟩,⟨⟨Z493,Z3787,Z493,Z493⟩,Z1226,Z2148,Z2798⟩,⟨⟨(R u7 Z716 7),Z3929,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1495,Z2325,(R u63 (R u57 Z3117 57) 63)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3424,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z907,Z4021,Z907,Z907⟩,Z1788,(R u57 Z2493 57)⟩,⟨⟨(R u7 Z344 7),Z3653,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1108,(R Z4111 u60 60),Z1108,Z1108⟩,(R u37 (R u7 Z1962 7) 37),Z2685⟩,⟨⟨(R u92 Z586 92),Z3837,(R u92 Z586 92),(R u92 Z586 92)⟩,(R u121 Z1270 121),Z2217,Z2888⟩,⟨⟨Z772,(R Z3949 u12 12),Z772,Z772⟩,Z1539,Z2348,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3505,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z944,Z4054,Z944,Z944⟩,Z1841,Z2560⟩,⟨⟨(R u65 Z418 65),Z3713,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1148 7),Z4132,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2054,(R u37 Z2716 37)⟩,⟨⟨Z635,Z3881,Z635,Z635⟩,(R u92 Z1328 92),Z2253,(R u57 Z2926 57)⟩,⟨⟨Z800,Z3967,Z800,Z800⟩,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),Z2372,(R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64)⟩⟩,⟨⟨⟨Z189,Z3545,Z189,Z189⟩,⟨(R Z994 u28 28),Z4071,(R Z994 u28 28),(R Z994 u28 28)⟩,(R u37 Z1885 37),Z2610⟩,⟨⟨Z470,Z3758,Z470,Z470⟩,⟨Z1193,(R Z4150 u60 60),Z1193,Z1193⟩,(R u121 Z2102 121),(R Z2776 u56 56)⟩,⟨⟨Z682,Z3907,Z682,Z682⟩,(R u92 Z1440 92),Z2269,(R u121 Z3028 121)⟩,⟨⟨(R u65 Z840 65),Z3985,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u37 (R u1 Z1677 1) 37),Z2412,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3382,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z882,Z4007,Z882,Z882⟩,Z1754,Z2463⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3614,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨Z1064,(R Z4096 u56 56),Z1064,Z1064⟩,Z1931,(R (R Z2668 u56 56) u60 60)⟩,⟨⟨Z520,Z3795,Z520,Z520⟩,Z1233,(R Z2164 u122 122),Z2806⟩,⟨⟨(R u71 Z740 71),(R Z3934 u60 60),(R u71 Z740 71),(R u71 Z740 71)⟩,Z1499,Z2333,(R u121 Z3136 121)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3443,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z911,Z4025,Z911,Z911⟩,Z1814,Z2511⟩,⟨⟨(R u71 Z365 71),Z3661,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1121,Z4116,Z1121,Z1121⟩,(R u101 (R u71 Z1988 71) 101),Z2689⟩,⟨⟨(R u92 Z591 92),Z3854,(R u92 Z591 92),(R u92 Z591 92)⟩,(R Z1282 u91 91),Z2221,Z2900⟩,⟨⟨(R Z779 u12 12),(R Z3953 u12 12),(R Z779 u12 12),(R Z779 u12 12)⟩,Z1543,Z2356,Z3194⟩⟩,⟨⟨⟨Z157,Z3510,Z157,Z157⟩,⟨(R Z964 u91 91),Z4058,(R Z964 u91 91),(R Z964 u91 91)⟩,Z1845,(R Z2566 u58 58)⟩,⟨⟨Z440,Z3719,Z440,Z440⟩,⟨(R u71 Z1163 71),(R Z4136 u56 56),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2058,(R u101 Z2736 101)⟩,⟨⟨(R Z647 u69 69),Z3885,(R Z647 u69 69),(R Z647 u69 69)⟩,(R (R (R u27 Z1365 27) u28 28) u59 59),Z2257,(R u121 Z2935 121)⟩,⟨⟨Z804,Z3971,Z804,Z804⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2376,Z3303⟩⟩,⟨⟨⟨Z261,Z3564,Z261,Z261⟩,⟨(R u92 Z998 92),(R Z4075 u56 56),(R u92 Z998 92),(R u92 Z998 92)⟩,(R u101 Z1891 101),(R Z2618 u59 59)⟩,⟨⟨Z477,Z3763,Z477,Z477⟩,⟨(R Z1205 u56 56),(R Z4155 u60 60),(R Z1205 u56 56),(R Z1205 u56 56)⟩,Z2119,Z2783⟩,⟨⟨Z690,Z3914,Z690,Z690⟩,(R u92 (R Z1445 u91 91) 92),Z2273,(R u92 Z3088 92)⟩,⟨⟨(R u65 Z849 65),Z3989,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u101 (R u65 Z1703 65) 101),(R Z2432 u127 127),Z3323⟩⟩⟩,⟨⟨⟨⟨Z35,Z3388,Z35,Z35⟩,⟨Z894,Z4011,Z894,Z894⟩,Z1758,Z2482⟩,⟨⟨(R u71 Z330 71),Z3618,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1075 u69 69),Z4100,(R Z1075 u69 69),(R Z1075 u69 69)⟩,(R u101 Z1936 101),Z2677⟩,⟨⟨(R Z540 u91 91),Z3820,(R Z540 u91 91),(R Z540 u91 91)⟩,(R u57 Z1244 57),(R Z2169 u122 122),Z2833⟩,⟨⟨(R u71 Z748 71),(R Z3940 u12 12),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1530,Z2340,(R u121 Z3150 121)⟩⟩,⟨⟨⟨Z87,Z3449,Z87,Z87⟩,⟨(R u27 Z919 27),Z4029,(R u27 Z919 27),(R u27 Z919 27)⟩,Z1822,(R u121 Z2525 121)⟩,⟨⟨(R u71 Z370 71),Z3668,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1126,Z4122,Z1126,Z1126⟩,Z2011,Z2693⟩,⟨⟨Z602,Z3873,Z602,Z602⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2225,Z2907⟩,⟨⟨Z787,(R (R Z3957 u12 12) u60 60),Z787,Z787⟩,Z1547,Z2362,(R Z3206 u122 122)⟩⟩,⟨⟨⟨Z180,Z3521,Z180,Z180⟩,⟨Z974,(R Z4062 u60 60),Z974,Z974⟩,Z1850,(R Z2588 u122 122)⟩,⟨⟨Z457,Z3726,Z457,Z457⟩,⟨(R u71 Z1171 71),Z4141,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u57 Z2067 57),Z2753⟩,⟨⟨Z653,Z3897,Z653,Z653⟩,(R u92 Z1432 92),Z2261,(R u121 Z2939 121)⟩,⟨⟨Z810,Z3975,Z810,Z810⟩,Z1642,(R u63 Z2385 63),Z3307⟩⟩,⟨⟨⟨Z267,Z3570,Z267,Z267⟩,⟨Z1019,Z4080,Z1019,Z1019⟩,(R u101 Z1898 101),Z2639⟩,⟨⟨Z481,Z3774,Z481,Z481⟩,⟨Z1212,Z4160,Z1212,Z1212⟩,Z2132,Z2790⟩,⟨⟨Z701,Z3921,Z701,Z701⟩,(R Z1473 u31 31),Z2299,(R u92 Z3098 92)⟩,⟨⟨Z864,Z3993,Z864,Z864⟩,Z1724,Z2437,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3397,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z902,Z4015,Z902,Z902⟩,Z1763,Z2486⟩,⟨⟨(R u7 Z339 7),Z3645,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1098 u30 30),Z4107,(R Z1098 u30 30),(R Z1098 u30 30)⟩,(R u101 Z1940 101),Z2681⟩,⟨⟨(R u92 Z578 92),Z3825,(R u92 Z578 92),(R u92 Z578 92)⟩,(R u57 (R u27 Z1251 27) 57),(R Z2191 u59 59),(R Z2856 u127 127)⟩,⟨⟨Z758,(R Z3945 u12 12),Z758,Z758⟩,Z1534,Z2344,(R (R Z3179 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3469,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u27 Z928 27),Z4050,(R u27 Z928 27),(R u27 Z928 27)⟩,Z1833,Z2545⟩,⟨⟨(R u1 Z395 1),Z3707,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u7 Z1135 7),(R Z4126 u60 60),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R Z2034 u56 56),(R u37 Z2703 37)⟩,⟨⟨(R Z625 u5 5),Z3877,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u92 Z1315 92),(R (R Z2248 u12 12) u60 60),Z2911⟩,⟨⟨Z795,Z3962,Z795,Z795⟩,(R (R Z1604 u91 91) u127 127),Z2368,(R u63 Z3225 63)⟩⟩,⟨⟨⟨Z185,Z3528,Z185,Z185⟩,⟨Z982,Z4067,Z982,Z982⟩,Z1867,(R Z2593 u122 122)⟩,⟨⟨(R Z461 u12 12),Z3753,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1177,Z4145,Z1177,Z1177⟩,(R u57 Z2080 57),Z2770⟩,⟨⟨(R Z677 u30 30),Z3901,(R Z677 u30 30),(R Z677 u30 30)⟩,(R u92 Z1436 92),Z2265,(R u121 Z2943 121)⟩,⟨⟨(R u1 Z821 1),Z3980,(R u1 Z821 1),(R u1 Z821 1)⟩,(R u92 Z1651 92),(R u63 Z2394 63),(R Z3311 u127 127)⟩⟩,⟨⟨⟨Z290,Z3577,Z290,Z290⟩,⟨Z1032,Z4087,Z1032,Z1032⟩,Z1905,Z2644⟩,⟨⟨Z485,Z3780,Z485,Z485⟩,Z1221,(R Z2142 u58 58),Z2794⟩,⟨⟨Z705,Z3925,Z705,Z705⟩,Z1489,(R u101 Z2311 101),(R u57 Z3110 57)⟩,⟨⟨Z873,Z3997,Z873,Z873⟩,Z1729,Z2444,Z3334⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
