import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2467866 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 13893025846) (lf 286725) (lf 286725)) (lf 1368103) (lf 1053962173398220994) (lf 140203907735727)) (node (node (lf 9961593105864873607174) (lf 138553498501216) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 16040583343) (lf 9076798002144061571270) (lf 16980590828)) (node (lf 7896026205551489900678) (lf 549473242755448858) (lf 9371950412022486253726) (lf 3260747)) (node (lf 18143888220177) (lf 1613893) (lf 7047274569) (lf 12080840728))) (node (node (node (lf 4630585349) (lf 126456722931776) (lf 4630585349) (lf 4630585349)) (lf 11879637129) (lf 663631) (lf 1085498367650955440)) (node (lf 3288604689) (lf 132504104607917) (lf 1008925627905540248) (lf 1148555359906676926)) (node (lf 1269787) (lf 4362592287) (lf 123709957996704) (lf 3342687)) (node (lf 123708011454623) (lf 1630279) (lf 7315742763) (lf 12080873500))) (node (node (node (lf 581639) (lf 1966275) (lf 581639) (lf 581639)) (lf 128654538793122) (lf 132506252353737) (lf 1859795)) (node (lf 1812111379) (lf 12282388643) (lf 68725987057755) (lf 3195149)) (node (lf 103914386186381) (lf 140200686117047) (lf 1876069) (lf 11543085063)) (node (lf 3422855203) (lf 114912455614661) (lf 68726792478765) (lf 100067101294636))) (node (node (node (lf 13490069641) (lf 15436734566) (lf 13490069641) (lf 13490069641)) (lf 3288719403) (lf 14564352197) (lf 8523833435)) (node (lf 47830433718291) (lf 30239925518358) (lf 69825364451415) (lf 3227943)) (node (lf 3468267126628559306774) (lf 106115691421873) (lf 57731273252903) (lf 14362001415)) (node (lf 11611185315) (lf 8560262142083443769480) (lf 139104396091565) (lf 1597620)))) (node (node (node (node (lf 1204357) (lf 126456051843126) (lf 1204357) (lf 1204357)) (lf 10847144907794593103878) (lf 7315529805) (lf 9372026984762365821102)) (node (node (lf 1302663) (lf 138553766936676) (lf 1302663) (lf 1302663)) (lf 35737416605713) (lf 9076798002144061472918) (lf 16980476092)) (node (lf 17593863946260) (lf 106115557073053) (lf 53332622934096) (lf 3211601)) (node (lf 53328528777233) (lf 55530505150469) (lf 15638257893) (lf 13087473688))) (node (node (node (lf 4630814725) (lf 13423370312) (lf 4630814725) (lf 4630814725)) (lf 127555161342116) (lf 1712335) (lf 1007667)) (node (lf 10805715085) (lf 16174686353) (lf 8255152219) (lf 3187075)) (node (lf 87421711769747) (lf 69823350956087) (lf 6913040483) (lf 3244399)) (node (lf 106113677893777) (lf 98531217821735768159698950) (lf 4501501009324950700074) (lf 13087506460))) (node (node (node (lf 1630343) (lf 17047249022) (lf 1630343) (lf 1630343)) (lf 59926672416811) (lf 8265082710607389065360) (lf 17114783975)) (node (lf 3422740499) (lf 103366241173668) (lf 53332555702301) (lf 3260687)) (node (lf 103364831715468) (lf 140200551833759) (lf 468429893160960036) (lf 12214255623)) (node (lf 11208532131) (lf 128107668906183) (lf 68726792233005) (lf 109962706092076))) (node (node (node (lf 24740957888517) (lf 16913129596) (lf 24740957888517) (lf 24740957888517)) (lf 7449468971) (lf 1720516) (lf 17114833147)) (node (lf 47832446984211) (lf 105015642742935) (lf 105785658228184424664121374) (lf 3178801)) (node (lf 14966595743) (lf 869299194305052832) (lf 495453140528414758) (lf 15301640199)) (node (lf 125906229436579) (lf 876623) (lf 8855504637150434525356) (lf 14362771542)))) (node (node (node (node (lf 1335431) (lf 12885450816) (lf 1335431) (lf 1335431)) (lf 15503581351) (lf 14027432133) (lf 132507192074417)) (node (node (lf 1695919) (lf 139653412798566) (lf 1695919) (lf 1695919)) (lf 132503030849709) (lf 14564384921) (lf 69827176546398)) (node (lf 88520954929289) (lf 139100905971885) (lf 53332488618016) (lf 3293523)) (node (lf 53330676293657) (lf 125907840344261) (lf 132506789388489) (lf 117657945423896))) (node (node (node (lf 11074117765) (lf 14362894422) (lf 11074117765) (lf 11074117765)) (lf 127555161325704) (lf 1712209) (lf 67076786634802)) (node (lf 11879456905) (lf 450611) (lf 6376087579) (lf 3260675)) (node (lf 119857371898002) (lf 4228309023) (lf 6913024035) (lf 3342703)) (node (lf 123705863905425) (lf 8486466157489704943750) (lf 15906726059) (lf 117658213859356))) (node (node (node (lf 9739988966106397196292) (lf 16107765832) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 486415151055323172) (lf 5839151123) (lf 16577781943)) (node (lf 10403111059) (lf 12617949348) (lf 12839492372788972978204) (lf 3277077)) (node (lf 4228128799) (lf 1581121) (lf 128108474179749) (lf 548871)) (node (lf 11476983971) (lf 114912455598217) (lf 139104396091627) (lf 125355869110316))) (node (node (node (lf 95118293049477) (lf 125358687682646) (lf 95118293049477) (lf 95118293049477)) (lf 11879702699) (lf 52232641470487) (lf 17114816731)) (node (lf 100615582834835) (lf 1107986125593821334) (lf 123710025195679) (lf 3195205)) (node (lf 12819095703) (lf 565315) (lf 9076870068535266394278) (lf 1966087)) (node (lf 12148056197) (lf 1679555) (lf 69826438291503) (lf 1966260)))) (node (node (node (node (lf 873787397950718084) (lf 13893107776) (lf 873787397950718084) (lf 873787397950718084)) (lf 8486322024707295297670) (lf 13758931085) (lf 1085498367919587536)) (node (lf 5435957261) (lf 12953460909) (lf 15101272265) (lf 140203773386943)) (node (lf 118757994471574) (lf 1135012671898615964) (lf 123709622460577) (lf 3277149)) (node (lf 106113677910173) (lf 15369609413) (lf 1080992019110461640) (lf 16107372568))) (node (node (node (lf 1105927) (lf 15302418532) (lf 1105927) (lf 1105927)) (lf 10994736874783114616866) (lf 12396644407632502292496) (lf 2023603)) (node (lf 14027202705) (lf 417811) (lf 14967070875) (lf 3178761)) (node (lf 414348759850500116) (lf 69823216672815) (lf 15772475619) (lf 10200743943)) (node (lf 8264866511433774596240) (lf 468418346611163204) (lf 9224444023324234498218) (lf 16107405340))) (node (node (node (lf 110511187370117) (lf 15033172047) (lf 110511187370117) (lf 110511187370117)) (lf 8707709976289488486564) (lf 1728659) (lf 8389615723)) (node (lf 15944596496389) (lf 30239992635415) (lf 53332690034719) (lf 3326235)) (node (lf 6375596059) (lf 4362584096) (lf 1062975421309026468) (lf 13422878792)) (node (lf 1351717) (lf 8560262142083443769540) (lf 139104396091621) (lf 139649520484396))) (node (node (node (lf 918828892453707908) (lf 139652339056726) (lf 918828892453707908) (lf 918828892453707908)) (lf 11745452199) (lf 51682885550102) (lf 8389607532)) (node (lf 118209782145171) (lf 34088216248346) (lf 140202699612375) (lf 3342663)) (node (lf 35736342749213) (lf 1614019) (lf 9076870067985174806694) (lf 17046683655)) (node (lf 125906229502117) (lf 1925327) (lf 140203907735787) (lf 12214362166))))) (node (node (node (node (node (lf 286739) (lf 117659958689846) (lf 286739) (lf 286739)) (lf 56628540137507) (lf 1679437) (lf 140203773485287)) (node (node (lf 1187975) (lf 139653010145376) (lf 1187975) (lf 1187975)) (lf 8781505959783715651750) (lf 8191327264458147414166) (lf 139105000063164)) (node (lf 7896026205551422750854) (lf 106115557138605) (lf 1843297) (lf 3293515)) (node (lf 35736342732825) (lf 55530505183301) (lf 7047258185) (lf 100065759117336))) (node (node (node (lf 2483134469) (lf 16107700288) (lf 2483134469) (lf 2483134469)) (lf 11879620745) (lf 647239) (lf 1085497268139327664)) (node (lf 5436088337) (lf 132503030833297) (lf 1794139) (lf 1148553160883421374)) (node (lf 1946378259) (lf 8523358271) (lf 1013431976446263456) (lf 3309933)) (node (lf 88521223381137) (lf 56630687899719) (lf 7449960547) (lf 100066027552796))) (node (node (node (lf 1122439) (lf 16912449603) (lf 1122439) (lf 1122439)) (lf 1417261) (lf 123709085524113) (lf 1859763)) (node (lf 3422724115) (lf 12282388627) (lf 53332555816989) (lf 3162383)) (node (lf 87971467575436) (lf 140200686117039) (lf 59930162520101) (lf 11543830572)) (node (lf 2886000675) (lf 119310502125765) (lf 68726792429645) (lf 105564659515436))) (node (node (node (lf 13490135177) (lf 1966159) (lf 13490135177) (lf 13490135177)) (lf 3288719399) (lf 14497235140) (lf 1040507)) (node (lf 30238650343447) (lf 34088551759894) (lf 52232909938719) (lf 3309863)) (node (lf 10805829787) (lf 106115691421857) (lf 61029808365639) (lf 14362402902)) (node (lf 12148056227) (lf 8560262142083443753096) (lf 132507057627309) (lf 13423247432)))) (node (node (node (node (lf 1335429) (lf 16107618358) (lf 1335429) (lf 1335429)) (lf 12282290339) (lf 6241755205) (lf 9372022478413690945710)) (node (node (lf 1433735) (lf 139653278580836) (lf 1433735) (lf 1433735)) (lf 1369121227842879504) (lf 9076798001593970114710) (lf 2089087)) (node (lf 13745371906056) (lf 139101174472877) (lf 436900847076114464) (lf 3195219)) (node (lf 53330676293661) (lf 11953832472922519257092) (lf 132506789404873) (lf 109961363914776))) (node (node (node (lf 2508919334607006007301) (lf 1695811) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 1044931881714614408) (lf 1695943) (lf 811091)) (node (lf 11879456909) (lf 132504104607889) (lf 6241869851) (lf 3195139)) (node (lf 120407060603027) (lf 69823350956079) (lf 7181475939) (lf 3260783)) (node (lf 123705863938193) (lf 127008023060679) (lf 16040960235) (lf 109961632350236))) (node (node (node (lf 1122313) (lf 13422420040) (lf 1122313) (lf 1122313)) (lf 26941055082509) (lf 8855446076609906966672) (lf 17114783959)) (node (lf 5570224147) (lf 12617949362) (lf 68725987057693) (lf 3293455)) (node (lf 1302559) (lf 864796144030826654) (lf 486445941139210276) (lf 12214919222)) (node (lf 11476967587) (lf 119310502125705) (lf 13429720636300764741676) (lf 13892943916))) (node (node (node (lf 42334217805837) (lf 17046683727) (lf 42334217805837) (lf 42334217805837)) (lf 4228243495) (lf 1769668) (lf 16980599019)) (node (lf 47832447049751) (lf 855784546461073558) (lf 105785658223678075989245982) (lf 3326257)) (node (lf 10671579287) (lf 106115624206496) (lf 468430992672604198) (lf 15301927012)) (node (lf 12148121765) (lf 876635) (lf 9298226494919463764140) (lf 15033860192)))) (node (node (node (node (lf 1335443) (lf 13087801408) (lf 1335443) (lf 1335443)) (lf 15503646887) (lf 15906513101) (lf 132507191877809)) (node (node (lf 927837191354318982) (lf 16913399932) (lf 927837191354318982) (lf 927837191354318982)) (lf 12953460911) (lf 123709622509769) (lf 69827176546366)) (node (lf 119307817394327) (lf 139100905971869) (lf 123710025179345) (lf 3342675)) (node (lf 53330676293649) (lf 15369576645) (lf 16175145189) (lf 123155503644696))) (node (node (node (lf 13221601413) (lf 15033172035) (lf 13221601413) (lf 13221601413)) (lf 1400875) (lf 53331750395977) (lf 2056439)) (node (lf 14026940553) (lf 3691405347) (lf 6107586587) (lf 3285391)) (node (lf 1286173) (lf 8523341879) (lf 15504023779) (lf 3252619)) (node (lf 123708011454617) (lf 1646665) (lf 16040943843) (lf 123155772080156))) (node (node (node (lf 9740205138888510980100) (lf 138551887888456) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 486415151055323148) (lf 12470404365078690807826) (lf 16577650871)) (node (lf 12013756563) (lf 1499191) (lf 1826911) (lf 3227927)) (node (lf 6375612447) (lf 35738356162593) (lf 1062977070778040516) (lf 1597447)) (node (lf 12013854883) (lf 128107668906181) (lf 132507057873069) (lf 126455380754476))) (node (node (node (lf 112711552966797) (lf 126458199326806) (lf 112711552966797) (lf 112711552966797)) (lf 11879702695) (lf 51682885648454) (lf 2072701)) (node (lf 100615985504407) (lf 1107989974220062870) (lf 140202833862871) (lf 3227973)) (node (lf 14966579351) (lf 581699) (lf 8781695141208057757862) (lf 1966215)) (node (lf 15369412773) (lf 1794253) (lf 13503516619794991923246) (lf 16912908412)))) (node (node (node (node (lf 1089541) (lf 117660629778496) (lf 1089541) (lf 1089541)) (lf 11879637157) (lf 15906480269) (lf 1085498367919587504)) (node (lf 2214731785) (lf 11879686289) (lf 15101272217) (lf 1148555360443678942)) (node (lf 118757524684936) (lf 1564735) (lf 123709958062288) (lf 3211615)) (node (lf 123705863954589) (lf 13758931077) (lf 1925227) (lf 138548666662936))) (node (node (node (lf 73735) (lf 15435874371) (lf 73735) (lf 73735)) (lf 96218878664867) (lf 132505178579145) (lf 2056419)) (node (lf 7674638256168252833928) (lf 12282405043) (lf 14698569883) (lf 3211529)) (node (lf 414348759850500108) (lf 69823216672799) (lf 15504007331) (lf 10201653272)) (node (lf 8265006124671624773776) (lf 468414498119122952) (lf 1941613) (lf 138548935098396))) (node (node (node (lf 13490004101) (lf 15301640271) (lf 13490004101) (lf 13490004101)) (lf 8707655931444491223180) (lf 14698602707) (lf 8389615707)) (node (lf 1243008891726479364) (lf 34638307581975) (lf 69825498701911) (lf 3178785)) (node (lf 4228112407) (lf 35738289045536) (lf 1062977070777794724) (lf 1695751)) (node (lf 55528357404707) (lf 7969930299079227113608) (lf 132507057823949) (lf 12215287862))) (node (node (node (lf 647185) (lf 125359358771296) (lf 647185) (lf 647185)) (lf 12819226795) (lf 122610110881991) (lf 8389607516)) (node (lf 118209782210711) (lf 67074370453546) (lf 140202699579551) (lf 3162443)) (node (lf 35736342749209) (lf 1630403) (lf 1908841) (lf 17046757502)) (node (lf 125905692565637) (lf 1794243) (lf 132507192090799) (lf 13087719478))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 123157516910646) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 56628540203047) (lf 5436448837) (lf 140203773452463)) (node (node (lf 1302673) (lf 126459138850916) (lf 1302673) (lf 1302673)) (lf 1450033) (lf 9076798002144061571222) (lf 16980590780)) (node (lf 1253401) (lf 106115557138589) (lf 53332690051105) (lf 3342667)) (node (lf 53328528777241) (lf 42336097181701) (lf 132506789404901) (lf 105563317338136))) (node (node (node (lf 2483200005) (lf 138551351017536) (lf 2483200005) (lf 2483200005)) (lf 15637815461) (lf 778319) (lf 1007715)) (node (lf 5436219409) (lf 12953460881) (lf 6376104027) (lf 9408965512754617893054)) (node (lf 6107144219) (lf 35738356211759) (lf 123709555343520) (lf 3162479)) (node (lf 106113677893785) (lf 98530627489893313900199942) (lf 8255299691) (lf 105563585773596))) (node (node (node (lf 1237127) (lf 16913031292) (lf 1237127) (lf 1237127)) (lf 26941055131685) (lf 132505178546321) (lf 1728691)) (node (lf 5570207763) (lf 819754100241744018) (lf 68725718605853) (lf 3211535)) (node (lf 103364831715482) (lf 140200686117023) (lf 486445941139456068) (lf 1474567)) (node (lf 3422871587) (lf 119311039013063) (lf 68726792429613) (lf 11543273516))) (node (node (node (lf 7379382255801213173892) (lf 1966287) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 4228259887) (lf 1769682) (lf 1007723)) (node (lf 47830836387863) (lf 105015642841255) (lf 69825364418591) (lf 3326247)) (node (lf 10805829783) (lf 106115624304816) (lf 61029808136231) (lf 15033171975)) (node (lf 15369281699) (lf 647245) (lf 139104127590605) (lf 1474639)))) (node (node (node (node (lf 1597573) (lf 138550679928886) (lf 1597573) (lf 1597573)) (lf 15503515811) (lf 7315628109) (lf 132507192107241)) (node (node (lf 1433759) (lf 16108011622) (lf 1433759) (lf 1433759)) (lf 11879702701) (lf 15101272279) (lf 69827243663423)) (node (lf 17593863946248) (lf 139101174472861) (lf 53332622934048) (lf 3227987)) (node (lf 35736342700049) (lf 11953940561512599404548) (lf 16175145191) (lf 10201194520))) (node (node (node (lf 11074084997) (lf 1597519) (lf 11074084997) (lf 11074084997)) (lf 127554490237064) (lf 1827023) (lf 811059)) (node (lf 14026940557) (lf 8855301943827497320592) (lf 6376087635) (lf 3227907)) (node (lf 86871888846994) (lf 69823350956063) (lf 6778806307) (lf 3285391)) (node (lf 123708011454621) (lf 7896134315035445444742) (lf 15906726115) (lf 10469629980))) (node (node (node (lf 40133852209157) (lf 123158724870216) (lf 40133852209157) (lf 40133852209157)) (lf 59926672416805) (lf 1728595) (lf 17114783927)) (node (lf 5570256915) (lf 12148162724) (lf 68725718491165) (lf 3326223)) (node (lf 2214846491) (lf 1144019871287591070) (lf 130307497681093) (lf 12885426183)) (node (lf 12013838499) (lf 119311039013061) (lf 13429788191944845393964) (lf 117659287601196))) (node (node (node (lf 9887797112474236461060) (lf 17047347326) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 7449468967) (lf 1761367) (lf 16980599003)) (node (lf 84022336846697872777953286) (lf 1107989974220161190) (lf 123710025195735) (lf 3350935)) (node (lf 12819095707) (lf 106115489988768) (lf 495453140528185382) (lf 15435874311)) (node (lf 11611185285) (lf 12175328519692063703106) (lf 1957999) (lf 15302295652)))) (node (node (node (node (lf 1597587) (lf 109964048269376) (lf 1597587) (lf 1597587)) (lf 127005875298467) (lf 14027432077) (lf 132507057856721)) (node (node (lf 1187857) (lf 17047617662) (lf 1187857) (lf 1187857)) (lf 16174686383) (lf 123709622509721) (lf 69827176415294)) (node (lf 119307280507017) (lf 139100905906333) (lf 123710025179297) (lf 3195229)) (node (lf 87046200935750735069642768) (lf 13490495621) (lf 15638241481) (lf 125354526933016))) (node (node (node (lf 13221798021) (lf 15033983072) (lf 13221798021) (lf 13221798021)) (lf 3020251171) (lf 53331750395921) (lf 2023651)) (node (lf 11879587985) (lf 3691405331) (lf 14967070931) (lf 3326211)) (node (lf 18143888236565) (lf 8523341871) (lf 15772459235) (lf 3187075)) (node (lf 123708011454609) (lf 44535120453701) (lf 16846282987) (lf 125354795368476))) (node (node (node (lf 9731907717) (lf 139651399532616) (lf 9731907717) (lf 9731907717)) (lf 130304812884133) (lf 1761491) (lf 2056315)) (node (lf 945853788618670227) (lf 34638307680295) (lf 53332690034775) (lf 3277079)) (node (lf 2080595991) (lf 35738289045536) (lf 1062977070778040484) (lf 1105987)) (node (lf 15235080355) (lf 119310502109321) (lf 139104127639781) (lf 16107536428))) (node (node (node (lf 918820095555379332) (lf 16107880534) (lf 918820095555379332) (lf 918820095555379332)) (lf 12819243183) (lf 51682885648406) (lf 68727732019293)) (node (lf 118209782161559) (lf 9076653868811560468630) (lf 123710025162911) (lf 3227975)) (node (lf 14966841503) (lf 680003) (lf 9076843046387410583718) (lf 16912449543)) (node (lf 15369281669) (lf 1925325) (lf 13503584176538449985582) (lf 17047126142)))) (node (node (node (node (lf 1409359877) (lf 123158187999296) (lf 1409359877) (lf 1409359877)) (lf 11208532105) (lf 1062963875027648652) (lf 8892402629997261095088)) (node (lf 3288473609) (lf 16174686381) (lf 14564270233) (lf 1148555360443678910)) (node (lf 972865490711134344) (lf 4362592311) (lf 1013431976446263456) (lf 3277151)) (node (lf 106113677910169) (lf 15369543813) (lf 7449976939) (lf 139648178307096))) (node (node (node (lf 188423) (lf 15436636262) (lf 188423) (lf 188423)) (lf 95669055742114) (lf 132506252353741) (lf 2056403)) (node (lf 1204243) (lf 12148170915) (lf 16846119067) (lf 3227913)) (node (lf 414348759850450956) (lf 106115691372719) (lf 15772442787) (lf 10469212167)) (node (lf 8265006124671624741008) (lf 468418346611163144) (lf 68726792478821) (lf 139648446742556))) (node (node (node (lf 10268844169) (lf 15302516836) (lf 10268844169) (lf 10268844169)) (lf 8707709976289488437388) (lf 14430134419) (lf 1024123)) (node (lf 1237015) (lf 34088551858214) (lf 53332690001951) (lf 3227941)) (node (lf 6375596055) (lf 35738289045536) (lf 1892455) (lf 1105999)) (node (lf 55528357404677) (lf 8560226109437932765320) (lf 132507057823917) (lf 12886376512))) (node (node (node (lf 647199) (lf 126458870415456) (lf 647199) (lf 647199)) (lf 12819226791) (lf 135804653084887) (lf 8389492828)) (node (lf 6715326495144419672198) (lf 67074370453530) (lf 8265145767599913156766) (lf 3195211)) (node (lf 53328528793625) (lf 1728707) (lf 7047274597) (lf 85772107743256)) (node (lf 125906229436549) (lf 1925315) (lf 140203907735783) (lf 109963377180726))))) (node (node (node (node (node (lf 1106053) (lf 125356540198966) (lf 1106053) (lf 1106053)) (lf 10846928735012479320070) (lf 6241787981) (lf 8855513644349823500462)) (node (node (lf 1433745) (lf 16107995236) (lf 1433745) (lf 1433745)) (lf 35737416622125) (lf 9076770979996205891734) (lf 139105000063164)) (node (lf 18143619768329) (lf 139101174472885) (lf 53332555735073) (lf 3178833)) (node (lf 35736342732817) (lf 55530236715013) (lf 128108608659657) (lf 10201096216))) (node (node (node (lf 4630683653) (lf 139650862661696) (lf 4630683653) (lf 4630683653)) (lf 96768164659336) (lf 909391) (lf 1007699)) (node (lf 2951695242168969035784) (lf 16174817457) (lf 6241869907) (lf 3162371)) (node (lf 10404368998033204142098) (lf 35738356211743) (lf 1859683) (lf 3211631)) (node (lf 123705863938201) (lf 98531217785703672605851654) (lf 7449960491) (lf 10469531676))) (node (node (node (lf 1368199) (lf 17046683715) (lf 1368199) (lf 1368199)) (lf 26941055131661) (lf 132506252353681) (lf 1126035161941164210)) (node (lf 1812127763) (lf 103915996995749) (lf 68725987057741) (lf 3244303)) (node (lf 103364630364300) (lf 140200551833775) (lf 486445941139456036) (lf 1474695)) (node (lf 3615787041520735256611) (lf 114912455614601) (lf 59930162339885) (lf 13087637548))) (node (node (node (lf 24740957921293) (lf 16912449615) (lf 24740957921293) (lf 24740957921293)) (lf 7449485359) (lf 14497235140) (lf 1007707)) (node (lf 47832447000599) (lf 105015642841239) (lf 105784551419033653416149022) (lf 3195179)) (node (lf 12819112095) (lf 106115624304800) (lf 495453140528414790) (lf 15033491552)) (node (lf 99517413499043) (lf 745551) (lf 139104127393965) (lf 1695924)))) (node (node (node (node (lf 1204359) (lf 139650191573046) (lf 1204359) (lf 1204359)) (lf 12282355879) (lf 3984911095072614285324) (lf 132507192107217)) (node (node (lf 1695903) (lf 138553901154406) (lf 1695903) (lf 1695903)) (lf 106114751783085) (lf 14564384969) (lf 69826438225983)) (node (lf 17593863929864) (lf 103915996946589) (lf 53332622835744) (lf 3277139)) (node (lf 53328528744465) (lf 13758963909) (lf 15638257865) (lf 13892780056))) (node (node (node (lf 13221568645) (lf 14362001475) (lf 13221568645) (lf 13221568645)) (lf 127555161342088) (lf 1958095) (lf 679987)) (node (lf 10805715081) (lf 1466419) (lf 8255168603) (lf 3252619)) (node (lf 119857371906203) (lf 4228309039) (lf 7181492323) (lf 3309935)) (node (lf 106113677861009) (lf 8486430125394151096454) (lf 16846266603) (lf 13892812828))) (node (node (node (lf 40133852274697) (lf 125357748158536) (lf 40133852274697) (lf 40133852274697)) (lf 59926403915789) (lf 6107619411) (lf 16577781975)) (node (lf 3025491222364862709779) (lf 103366241173668) (lf 12839366271999406604316) (lf 3227925)) (node (lf 2214846487) (lf 1144019320927797406) (lf 125909316706469) (lf 12886007872)) (node (lf 15235063971) (lf 128107132035269) (lf 132507057873125) (lf 123156845821996))) (node (node (node (lf 86321394720901) (lf 123159664394326) (lf 86321394720901) (lf 86321394720901)) (lf 7449600047) (lf 52232641470535) (lf 17114816747)) (node (lf 84023517546408279781031942) (lf 1107989974220161174) (lf 140202833862875) (lf 3178821)) (node (lf 14966579355) (lf 1597507) (lf 9076870068535266394310) (lf 15436144742)) (node (lf 15369347237) (lf 1695949) (lf 69826438324327) (lf 15436513382)))) (node (node (node (node (lf 1597603) (lf 12885549120) (lf 1597603) (lf 1597603)) (lf 127005875364007) (lf 15906480325) (lf 132507057660081)) (node (node (lf 2214731789) (lf 139654889193596) (lf 2214731789) (lf 2214731789)) (lf 132504104607919) (lf 119311441666201) (lf 69826371108926)) (node (lf 87971199107208) (lf 864795044384964764) (lf 123710025113761) (lf 3244381)) (node (lf 88521357631641) (lf 125907571875973) (lf 16175145161) (lf 126454038577176))) (node (node (node (lf 882795696314450053) (lf 15301640259) (lf 882795696314450053) (lf 882795696314450053)) (lf 7181017131) (lf 53331750363153) (lf 2023635)) (node (lf 14027071633) (lf 417827) (lf 16846151899) (lf 3350935)) (node (lf 144131132739452940) (lf 8523341855) (lf 15369789603) (lf 3219847)) (node (lf 7084274890716363292816) (lf 40136939708425) (lf 16846250155) (lf 126454307012636))) (node (node (node (lf 10268778629) (lf 14362001487) (lf 10268778629) (lf 10268778629)) (lf 6936768500368374268044) (lf 1794259) (lf 8523849851)) (node (lf 15944596496403) (lf 34638307680279) (lf 69825498701915) (lf 3244315)) (node (lf 4228112411) (lf 4362584112) (lf 1044961022799544484) (lf 1597575)) (node (lf 8338730055520019054755) (lf 119311039013001) (lf 139104127639725) (lf 138550008840236))) (node (node (node (lf 918828891648401540) (lf 138552827412566) (lf 918828891648401540) (lf 918828891648401540)) (lf 16040468655) (lf 47834259308566) (lf 68727664902236)) (node (lf 100615985488019) (lf 4228210715) (lf 140202833862815) (lf 3293511)) (node (lf 1318945) (lf 811075) (lf 9076870068535266164902) (lf 16912539772)) (node (lf 99517413499013) (lf 1794255) (lf 132507192090855) (lf 105565330604086)))) (node (node (node (node (lf 2483101701) (lf 125357211287616) (lf 2483101701) (lf 2483101701)) (lf 15637733541) (lf 1695823) (lf 1085498367919390896)) (node (lf 5435957257) (lf 106114751766673) (lf 123709622395033) (lf 1148555360443547838)) (node (lf 118757994471560) (lf 4362592303) (lf 123709958062240) (lf 3318163)) (node (lf 123705863954585) (lf 8412634141899923931268) (lf 7315742819) (lf 94568469331996))) (node (node (node (lf 319495) (lf 1966147) (lf 319495) (lf 319495)) (lf 128654538801323) (lf 132505178579089) (lf 2056371)) (node (lf 1543675923) (lf 12148170899) (lf 1126021967331868826) (lf 3178765)) (node (lf 103914654638235) (lf 106115691372703) (lf 8634112179769926238370) (lf 10470088732)) (node (lf 2617548835) (lf 468418346611146760) (lf 59930565189677) (lf 12081004588))) (node (node (node (lf 110511187435657) (lf 15435874383) (lf 110511187435657) (lf 110511187435657)) (lf 1433647) (lf 14698569875) (lf 8523833451)) (node (lf 30238247673875) (lf 34088551858198) (lf 69825498701855) (lf 3211559)) (node (lf 6375858207) (lf 4362469408) (lf 61029942616103) (lf 1695879)) (node (lf 1315075282931302404) (lf 8560262138234951729288) (lf 139104396091597) (lf 1474627))) (node (node (node (lf 647215) (lf 16107962464) (lf 647215) (lf 647215)) (lf 16040452263) (lf 119311441649815) (lf 139105067180221)) (node (lf 7895918115861830975622) (lf 67074370387994) (lf 9371954918371161129118) (lf 3244363)) (node (lf 53330676293663) (lf 1859779) (lf 57731273498697) (lf 94568200896536)) (node (lf 8412526040113556504708) (lf 1925339) (lf 132507192058031) (lf 12214460470))))))
set_option maxRecDepth 524288 in
private def p2467866 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x186a36dc6db0101294631c848a8db71b0c39a86da949f17740f7855a891310b421485228907120c31b84888d931cb43644a4d8bc6187a525c58b0bfa1882524c04b07c1291e017855692c30bbc17680f312c1291607881169487083c1764a41863617b43494a3f8bda2382491c33f067a024a303c2a5124516d632686a10d3e10bc31f85b505da084c3034a3d868e0d240494a3b81ea047251cc84108011a8e02e80ba8d431a8c31986a0946f164c51ac5cf0a6a1552519c42f08521882518c5c5110d28be0178226945b08443028570945716442a94a298cae19ea513c533142d2896153836a944714cc29a860a94430aa450fc061045d287622784d508e5286e32b86948d4f1cd435380048de71ccc3794a1980c608ba35ec7330d79285e32485fd0add28563198a138bbe1a02508c4870912116c27f4a0f85320d92506c243062d282e234846b08aa1282504c65d140f132c33d47058e0a0fb2502c5bb0cf9280e158831d13d5280631b846293ff1154247846493fb10dc1de492985e20bbc13e892893f7119c32282ce93f30aec16649f7859a191423349f5860a0b424f9c63305d927c62978531116927be07180df0d5d27ae07382de93c30e8c2b5429f841623c2147c29f051e024a362c6c5010119fe334867f0fe925a629485668cff19a433f886d109225a431e8469082e1a2418388270cd218f4436884912d211a41cc888b070218fc16681d9126e22444f083588cff19a4436884912d218fc0bb867f0f3a27ac44189ef0f7a062c41389150fe927be334884910da25a431e8469082e1a2418987f48cff19a431f867f104e060c3de87f513db0c4c16549e987020eea33fc669109221b44b489ed110619fc34483070fe919fe334884910da25a40bb89e9091a19b433f841306ce14840ba850093db05dc0c281910f7a209c4e5830d083605224f4c63d13d127ae31e849b13d31494208846282df05bc09849e78562279618e82dc93c709c411f49e18c7e18cc18d831d101e084c17649df83160d7a454c31111512776153889493b718fc4ecc1f3059107e60fc82ce93af16142aa49d582da04ba37fc6ff07d9274e0c1835893a303d424349c181a227024e7c31d06b12736269850a93970c3434449c983de15524e3c0f905e1271608882269387082c17647018e321ace1f686b30e01074613c81d1048127060b58130937f0aec17849bd81ea0bc24ddc03d007e0b824dcc65712dd26de2a386250cf126d60d782a506d526ce1cc84629363115c23449af860e1a122c3c5330726161c2ab49ad83ea0e742ab49ab8bf2174430c49a98bee14e42b749a781e6024a4d2c45708c5268e14a80929343173c29a8552933f01641ca83de933b18ec34e494d8cd225324cdc5970c451bee155829701251aa635486fb07d926662948546932f0ec42c783ac932b195c33c499382da04b24c8c09d01360d724c7c59d0b4615124c6c16f097213fa4c5c3bb013e0ee24c4c5290ad1261e33182fa930b18a434a49838c020a54310498186660b7a4bfc5ef0d2125f613e822e92f7194c17749798a6e15524bbc6fd07d925d615d82ca92e70ccc413497188aa11924b7c4db0d2925b6293854892d7190423249698cd619b42004967861a1a124b2c343068a024a4b1c22f039208c24b0c20f0125257e14a822e92bb0a740f7823092b7079411649598a66154a4abc31112ab079c16749538bb215524a8c1eb053a08c24a7c64d06920bba4a6c5fd0d39252e334868092930eac3278486928f195c4a2c5c50cf1250e22c84669283197433d493f8c6a155249ec937103d24ee1c985569273082c16082f0926f14a42be8548926b00641bc837b07bd24ce15d82c89263083c493c927067a24be31c82f2925b082c16082ea925709d4494c1670125249e19e82ea924b0a4c107822e92470a4c0494921846208bc0e481fe923f078c164491d857a0b2248dc45708c924663258484922f165c3f84915860e0b2a489c91305320a7441149138f860a9c3ea4911853207ac113490f8a521522373c7370dcd243631f8686921707ac3e8490983e6156a483c64108c5241622c80d4920707cc16849018c7e0b2a47fc2a70c3523f624e811a91f70a9c31048f98c720b2a47bc3330d2923d604083ed0d8a23ce39b86fc91e30bb4178817101fd23be1c0846691db1904230855691d70ca41ab48e988aa121a473c2bf0595239629985890ae103f60b580d101f9238e0c1835e91c3134c34848df88aa121246ec4570c8d236e22a848091b316ec33c48d788b21192458c34111612356153819d06d51be604080530d861cd435c46cd8df21ade04086b70d99234e265850c91a3074410c48cf853a08a2466c1a1036a024a465c2a70451232617d867904920d5a458c345054e024c02e88b0918f17740fc8554918b06441ac48c383e60b32460c4470a4122fe18e88ba917b0c1c1b248bb83160d6245cc1cf0a7d1abe00280810d561cdc36246ad800a1abc35648b7810a021c1a548b5800a0fb435687330dfd22ce1838682916308bc11881c904311ad600286b70d6922be32e8678915b0a7430d48ab81020a2c36187350dd122a60f582c8914f06ac0cd8092914b1634109822e87fb0ff400c48a381ce11da450c0eb09ba0c9c44fc4750c5e0b7a44ec4c309aa143244dc39308c52266443857d1119) (q (ReplayFast.packedGroup 6 0xda61508368960f136c34846d985420c0c1b64127860a0b2a063c2fd018e0bec17e85a1024e1b6438243098f420c243df4b0583fa1c922d1c5a30c612c0e1998a9686630cc419786b0960317b43484aed90b22bb257fc2b50c610536190814d06b11c4e27385f30e261c720a6c14d05f92bf613386fc95af0ac40718ad695f718ac2b54af98bf219bc34d452d8dfe14b43564af78e7a1e9c47a4af5806a0b42579c2b106012bc6199869286030ccc18045cb8b962bbe1f6872295db1d9441988f495d71ee418787d48e031c042674ae9860a0c0c3cf4ae782aa0bf2572c421084a1422571c2bf0f5126ee4dd874895c3216c41b876911e92b7e22d864695570db4555836695bb0ac416f4adb831a1ac256cc5370ab12b5e19882de95ab193415d834105dd2b4e4348017001a00543e348b189a61a523c7c66d0cd61e3c00688b095a3176434049978cd619b44cb4a878bca2a1a51cc9970bbe208a2f3c5e10bce28e22f2c5d90bca28e64328a38950f221c42e85df002e00345434acf8cd619b4541481390261f0a566c33b06721b12565c15b021122c63c7866b0cda22c2564cab505621fe2563c03d00760432562c30706261e92561c31106261e7a560c37d06fe191a55fc421084a143a55ec17b06420d6255dc71b09cd2ae60a881530d292ade21384250d212ad61ba83770c6128ae33184df14552ace2f68570956307dc1684aaf8b761a02556c3230d292aae19f86fa94570cdc34a4391872228aa554c12109a612fa553c66b0baa1a1a552c32313a52a8e189868495430db41b3833f051d265e40c8996909300344244a9f86560cb43584a9d8cc60c8c4b74a838fce2a0a54dc19103061eca54cc801002e003400a87a8952f198c4b74a9592de200a549c43708662a22548c5290ad52a3e0e78646951b05b40ba84be95170c2c2f086889513135c26f88f4838f08d429881c692ef1f2c3ea85df001a25da543c0150e592a163f386890d0a17442ef866d1507005c00a800d0e7d265e00b8015001a1d4a409c6850cda1a242f385d71032265c00b8812950318ec34d4955857a255253fc2bd0f8d265e34286890cd619b42f3800c92ef005400b87249163005c00a87889093005c00a87328daf08dc37e46cd8dae049a1d4c4230d9a0ea2422c16b01a2040a420c63d08c91abe41988590eca1aba1b7c36f0e2a1aba41ec483090a193c1d748398a6a191a41ac41708d120c608f81170922040a416c64508d115ce2b986350aed20a61bc846880eb00cc03a4813802a1d4a3fdc343116100663b980188fc31d9c3fd47c78eee1f823c4c73b0f111ea63a587c68ea71d3c3d4473f8e8e1d4a39bc7630e6d1cd63b787348e671cfc399472d8ed61cb2395c77b0e551c963a187248e3f1d6438f475f8cda29fa3abc42b132d10063af84008e2b1d7438a46ed80721bb21bdc04906f50dbe3aa836e84f3011c13c43b188560ec21d6c42b07590ebe21583ae8753108c1d443a788460e9a1d2c42307490ea61b983a8874f0dcc1d343a586e60e92200c7570801005e00b8400801b00342004015802a100200cc84100311fee41a80188fc3211400c47898f1200623e3c7fb00311ea640980188ea71f8400c47379062006239ac83d00311cce3d480188e5b20e400c472b90920062392c7c700311c7e41480188e2b20b400c46ed8ea600621fdc3fb00310dee1bd801886df0dbc00c437d86fa00621f8c3f100310de61bc801886ff0dfc00c46eb8dda1baa372c6ed0dc91b6637686d888a71c7c22943ed8e3e0fb2040c71f01011bde38f86f6800b1cb400247138e5a1caa385c7330e151b8639986e08dbb1ccc36e46d38e661b4a367c7330d9d1bd639986f48d8f1cdc36347118e6e25da355c7370d551c3e39b87148de31cdc37846c18e6e1b02361c7350d851c3639a872488a71c44229470b8e1a114a381c71308a51b2e38784528d8f1c2c22943ed8e060fb2040c6cb01011b0e36180808d631b1c04040058d6200124f7c03d13dd1bf621386fc93e30ddc4f846f980761be2510c597144128b63248a2c94ff115c25f499f893a267a511c57d1331265e1bd899692af0af44ab4981856226024aec59312b9081e01f820681db00f40764209807e0822229c37508a517d621385f48be7109c2f944eb884a13aa273c42509cd13a621284e8871b0dc41c6438b86e20e2a029c03b00a5014601d8050875301041d443a780820e9a1d2c041074910e6210843881df00f407748d1885e288a032c04300c911262148448889710a422540ff808a03fa081c04502050406022810084f309e44684219808e086227fc42d09fd0e7e1bc839e8c1310bc30448b986fe22e229fc37f0a7d1406216850089fb10b427e43b186f60ec21d6c37b0759182e217860a875f0dec1d7498d885a263207ec04501f929f6221809294f713cc28f4a7986820daa53bc64f075615ba364c6c901010da6184836894eb14cc2aa48f387da23cc38d46ab8d560012539c65d05f924ae05a892a94e314dc0eb4a6f8c7615c2536c62d0a8d29ae07c82ee892713cc22084930a3529a630986a085230a8c14880928dfb0fb42f986fd0e6e1c9a533c0570239299602e811e94c7194c07d82ee94c318fc1764a5f81ea120a52ec5dd0ab5296e15584470c3d296602e811694af164c3114a5589ca138447a4a538bfa) (ReplayFast.packedGroup 6 0x2e9e21588610b7610a421788fb054e15ec5d383070fcd2e9e45e863f05961f9a45ec5290fce22f4616863905762ee45d34c2d985a0b22619c31b06ad30c62c982a7146510ae2c6842a98570ac46154c2f8cba2362616c1d90a8d079e0f38ba2952b2a54402490d921a0b3a615c33305b930a631f8bbe984f0e7441647a98fb627d40f181f111ce1ea2209c6210826186a5fbc469141616445fb4c2589a60c6c50d4c238ba21a22571c2bd15c5308634a826f0d21307e040872e817f02fc08640ef821a043c05f80ee983b170c263867c9837195c5d089950cf6170c26088f498332fd417681d704f60d3236dc5db0b9e2b4a0cac6db03292ace1008ab29803178c2e98ad297ef19042a94be38cfe1a02598c01116612ebe22a8bae9527011c0248572885710ac217857294fb0dc45fb4a55884a2a4a26ac42509a929362128a4c8ddb109452a4489891229f21b7c6ed06dd2a262128a8897a307d45e84bb7801e2eda4e4c58513912e661b88b9896a3002c5a84b3180262cc2588c37516212bde3d68af692532fa449448498b12212214fc011053d2f2e2ca8bca838f0adc0e34bd58b2a2f525c1c64d17c52dee3258b7a93a3194c4e849d78a66275a1c8c5db07210ea602083a892ef175c4bb492f8ca624ba5c0c6531801179e2c58b808bcb17645c1430995d20c222ebc5d70bcd17562ea85e4879701241e54075883201d23abc0490ead0ec602483b0875f01241d74c1390da00346094c17860a304260ac1f105992cfe02b8b3f1726040a597c0e7165d304e4368017002a1caa608c8e7123e2f0c3954bdb8a5215fc2a34b43968611da5e8c595072e2f6c5e8855a981f084c3288b2a981b0a945da4c0b85820b0c39f4b2b8b122caa604c925041e0a4c604802d045123c65f488f0875b01241d64c09810e01944924a639246298c04940b1816201941164a0f8616283a02ac2a500aa08c2603c53b041a15c2548c57f15210a7e009829e980b08dc2d44c038cae1a4a600c45d01f2122a5ffc437032614425fec4370a1d27862bf852913c12d765d08b5c97f707c44fc4bf9886e0efa5fbc383070e22d25fac2f102e20bb25f9c6570d212fc616180fe97df1a7434d817509f92fb622c8beb0c8a0b325f5c1e303e20df25f4c045008e0bc25f3c2bf05992f96265867c97c7083c1a382ec97c308a4016822e97bf16cc323429f85820a7a4e1c2c113852f7622c846895f72bec23b4bdb80b60e5c1ee4bb384260bc2068c0d117652f6619585f10d252f5e07b894e97ab016c5e9c1f504612f46209844a979f105c3114bcd8b7626525e5c1f312752f260f181f10e55247e15e891e978f1e8c1898bc591ce0b2c15e87a9178707c4168495383e6254a375c6eb0e092f060218047045d2efe1a186010d392ede1618923176d2ef615f875297770c3c1684bb7976e024a5dcc42f085a1a6a5dbc0f705dd2ed60308230976705ac07f43c98ae20f242bc4bb1893a11aa5d7c48d08c92eb627786710d3d0856160821505e12eae160837a816308a4058822c938f195c503492f8586271a424c53303ea07941bd857487970f2c1d647af8f5e2122175c92f05d52ea61d184db0ace189434845778c9e163c1d58576974f023c048834e95bf19c43258ade974b005c00a800d08020b145604ba3861e0b3a5d0c6590b7a19e25cfc4c309ae1432296c52b0a590bce15282931246024c07982f2973b03c447e4b9b81ea194c24888e8972f19245cb4b5f898a2d7a4d3c651134d2e6635386ef07152e5e30283430d392e56079811c9727047c0b2811a97231b843584b8f84ce098c2b44b8d87022abc2a24b8b842619441764b898b1a285a5c3c06304612536324894c970b1a1434085e1062d2e0e2c289588483097412b85d304812e062fb853914ed2dfe2fb85390ae1272629985dd13912df60d2836c871b00841c64a278b0a289a5bdc4f30d352de62fe864916ef1a6c0ba869c96eb027c04d850e96e72bec2394b718b2e18825b6c06107b91ba619283270d6e1b0c3748b6d0982131c382828b16df19642e0867896db1b0c374867b0cfa196432d88f50b920a2a5b5c19106bd2da61d1847896cf1c6c2744b658982131c3884b638c5e11da5b0c4c116bf196c33d4b5d8cf619e420684c10dfd2d6e1ab835f163a0c940c988f489ab137426a88f496b30aec0934b5786560cb447a4b55870211a25a9c02f006a08b25a8c1ed00e2097412b85b104812d3e1d183bc969b0c0c499499d8c9217f44ce85789423120c2438a110c8a05d453146bf8d861afc0364b4b87e60e7a5a3c65f168d2d2622a8462968f198447a4b4588e62d0e3158566968314e43234b3f88ce00bc08d4b3d872a119a13bc6230c3209dc3054b3b8746159a59cc66d0d092cde152836c966b0c1c4ba4b33860e2762598c2bd053d2cbe0c28108965b07c41fe4b21859a27dc15f82bd16412cae299857496530374269883c964f19142324b258cfe2b42591c59312a52c861ce8378963f19744064b1d864e2c6e0bf8358963305dc08f4b1784fa09fc34e49a38552268a58ac2bb05d929f628f852509ee29f2589c6290d25269e49182ed05de085c4d34b11889e114445a4b0f85820b0c1bc4a4d8dfe138c35846f185660ad4355443f87161bc435d42a3854610fc5264b0d8726241c2ab4b0b89e6236a584c3290d29))) (q (ReplayFast.packedGroup 6 0x7c43f0498d857621f41d7884d131a21bc1d182cd03b2078c0f581f103e61f3c3f0887b120a2a4449b894704020e0444082eb105626c44ea498d8ca624e415d898d182a1f825eacb730fd52f461ac835701420a1c0ca406f872e01bc5e889a317a92ede35586df040d2dce5b982bb19362edc07882cd1953078c0f88752976f326c10a882116e6124440d84db093a206c15d881507460b340f9881f08e62a443138201176e1a52653c1e303e21cda64dcb7309220aec10a82cd03b2078c0f881f31936326426d873710e2329622c8c9d96aa24da5b9cca516e6136c248881a96e7329410a882116e6037407a881b093a2da440a4bb988e6189c3158695177215aa5b9cca5042a2084248849d103620542c083a3152e0c6c175820116e52d1e02b8c9c92ff0cac0528b4712fe23d2652cc9909b612443f44ca38cc61a52650c3a3077520a61be8828993f01740d18116993b045c637c19718dd2636161898c99372a744394c4d986231341754c998cc62ab264bc50506b1325636a80ec99270e8c3d54b2d807a010423c46098bbe2a0a10ac651042a0aec5f48213137e0bb45fa80f501e204546358c910eae0a0430489f903c62cb2648c53b182a0dfa646c1f70fc10856646881d104e0854630c81b0cc62ff210ac2130ca203d449782150ea6001c630858d104532363f587f5191a323e54e87e8991b084c32880f5125e085439f800718c216343f84bfd89b6084c328896f0d220c6c2f682ed0c861d5a0c4c18917f91bde37b86e296370cb458d4c8b953a1ec210ac651042930860bf850c95cf308437e8690931b117407c80d5131a2e02063cae7018d322607a849117360ebc643c0630235317e1dd898b00a113ee27d869e9657190c62f8b2a990b03d42488b9b14ce2eaa638c00d002e31c2641c66f0ce2005a640c3810c3a10c41dc4927833a085c493494f81e6253a179c21305e513ee27d809298ff124423241fb873a07ec2ac4c7d84260baa0cec1af033a024a63dc431077d02ae0558142915b16344564c798ce213e434d4c778422024a63ac31b06b131ce248897098e300543c44c6f8346024a636c00d002a005c3964c6b9346229261ec6050ead02e630c80b90c35179651385d90bca0eb41e08c3c98d319c46224c6797d228f44b0495b8416256a037c1f500de00da632c087037520e641c8c4498c70c6c2f684d30d41017e02f81a3023d318602b821305d60bc462d892b022d317e2c489ac98bb015c08d4afd8b3a2bf2537c5fd0b1a29ba3abc5790eae15c25bdc58d0bfa15ca537ca6f16f5180e30185390af1316e32182130aea2f845d54c598cde20e262bc465078611a262ac5890a6626b4595864698a7221c2c1885098a3102c1dc4b2b84262eac5954c4f8cde17e43524c4d841e024a625c45d0c8d2eae1618baa9893003400a80170e6d311e00a800d002e1f82622c39d07321004621c015002e0de2620c015002e003439a4c3f8a6e191a61ec5fd0b16186250bc58b142d30e61ca846a9867005c38f4a399046174451c4487808a01242434489914e1222618c045008e0baa600c67f0d09056e0ad810c977308045dbc31b05d52e9e2fe8570974b06440864b338e4213aa303c511094a13aa2dbc5b703ad023e047860685e7023c1794b23811e2e92578c08f176d298e0478a629423023c5084aa1811e2a824d3c08f134d268e04789a29557023c555400d811e003200ac08f00290a3e047828e802f023c00b4923811e248a495c08f125528f60478a3c92cb023c4b24961811e2582148c08f052124a604789288df7023c37d48cd811e23323fdc08f0ff5024e0478092914f023c45340b18b1214cc42489ad016128ce05980b9045d22f6247889a90db1434203850e90d30c8c1ac486585762cca42ec66315e120ae1898974900300d41cf47e7874611ca3e5c071028d10be266867c885b11641be442b81ba11e2214c1f31645107e07882f0811f107c0478865085210bc30c441f8f96107c4348429011e10bc432861f050a10b42158c3c885b10a4047842f10ca187c1428801085a0d5a3adc329117510ae326842a883f1f9c3e588bd083e2002216c42d085e0c6c1948ba6883f20ac3ad841f10ba21b432b832911d61a54349899514520d642ce8267081a129455c80a111e922f615d808f10ca10a4217861f10c30894166485d811e2194214842d085e187c3508285186520660c986b68aa311a42328551006a0f4c1cf47cb811e2194214842f10321b6e153861e87f307ac16843f7864622ea1f7c1d91445023e432808f07ee175c6178c0081230a2447a408f812216ec43283f908520fbc217808f10320a9c618862110ba17ac2bd858d043e21843f38307059218fc45e408f90ca02442dd83f707f2023c42e8a870db6164c5dc408f8f960fe41f785410bd61f9c51983510b76163410f8861011e27e44004a3394660a1461c842b187b21b461dc32306ad30e610d8639059930de18e835681231f2c432809107f20fbc2f58869186220642c985bb17732ee45194c358b2607cc4654c2d8e220a1c14486c497730a14216842f06ae265418d8ba78d4221b2048c86507ee0fe40488a86885719a45dc4091974e10ac43085bb0fce15f4047880105760b340ec8998811f2064048808f085a10bc16982b1063a0d2c350886d0cc60bec1ab82451445) (q (ReplayFast.packedGroup 6 0x319a673c66912cd00ae1c3802a886b109c21a4cc197d23302204c421081114b61bb852c98ab194462a4b47800e2d1a5eac01117a90bce32882f298b718e462d4a6f8c9629ba66ac2c319a933963348684965718e459547cb861e1f2a5e2c305178929660d78a5898f3192c63c46038c92180a5b9c307123d0fe618183f883cf0af40f3441988322dca571c2bb15c5338e02e822699c31bc416f4a758b1229d24dec6531379337e15889ea99bb16b429f4b19963227e2619c015001a30ca66dc66b0cda1eba0cac15303292b6e0bd8ada99b30bec66bc1c3041101a61b883770a8900ae03481dd009a00aa5dac59713462ed4107822899ab03dc09480d4976b165c4d18bb50125334e2dd8a2299a3078c3e34ccf83d62eea666c37306ee159a665c1f10e6533260f581e303e21c92048c28701212ace6158ab30d2525e60f48978998f07e432188c6998b17743114cc383e2078c00c4cc197ea268c1134c97923e0b4416581f103d60afc39248a9857622a2616c19110d12d962ef868896b7078c0f88788967f09ac2b4409196de0242576cb75021908ae100804b0455255e03381368ef31aac35d80528ecf198426b8694870b102c5b2406f963a30b45ad405980de220c4138385112e016440787f512ae132c26384c10f7a21ac423877918220c3c3ec8767186d255e03783851282225a3b3c287085b2c745b7809116b50e1603787f500b2203c41388831822085618988bf0f7901be02c8215103a01bc4408c7310de195c402832914361a4c27284e1065228a44758359132a0284133840d0b3a2bb2123c63708c904d632182cc80df016410a88050fd62074194813512e2091c216806e848f1d9c5f682bf057a2cfc3f041359916255c3e787b30652124424e886f075a213409a887d10fe198c2c68c2b14221a4a09ac2b10cc60ca43b2883310b230ac4c0898705fa05345ec869306ae0d6410180dd01d2169c1238245024a04d41448177022e1abc47a804b070a00aa645c313152b239c4ea82d0842b085402c875b8fee0ccc54a89710eb52a56248875b952e206a381c583131d1ad635a8702842b01643ad8c73152a325c10a887696530b44473891f03e21f1a54ac80d0cae0c8c54a4397885a235c1cb475b99862ca44b88059198a33043ad8c8a998b0c8c33189711529330e02c87db165225c43f4821589b60852660c31319852ca6248805919820ca454e8b2899871a14344863f0c7a19b4335883505962a0a660ca9d1005254e2c68952997f0ca41ac49538a66254a65ec5ef0b5125a62be89689843137c6104cbb814a1442646c91f11ce2f0c3a94b298fd22ca445d87b096530c4c4738ca705a124fe0f7893e92af0c444ab82d111ce3232577cb290d2901de20c8076886b17cc37e8731086a1ada204c40915dd325e32b83291452325c5844cb982ee0d6a18ac313062a1efa65ac26304ce2c4c16e4cb3810a01da1aec28906b932b60f481fd0e692bbe57785cc903305fc40c4c878d0a2a9c630c63d0cda3066622846896e700cc1cf4b65881a152a58cc1d90a91274605089d0961f29541dc4a118bda08042b942158cc62c2202cc059042a24d43fa497f889a11924adcb6f0cf62d943624059842a016449ac2bb085a32cc1cb442d80ae010c16681e3085a11921cbc11b059a305402281e317d60de4233405980b21faa037cb1906b1016610a806f072e30644128059138e1e9202cc8210e9e085402c83b11036136c5b9842b01e203cc49a8814872f08545088cb512b625fc1cb87e892ff194458780dd12fe1fa2508ca11191d2c3e08d8119193e015c4948645161e119a5dcc9c70fe501be10a806f177230664ad8c60977308544108a1107622ee440d4bfd80c623f25dcc4db085620543a78c8701e203cc49ac93510452dce26d842b102a018c08e81a3032e313418d8a969423085402c497f89b611d43138bfc872f136c10a895b04262ff4313847501ba0e5c08c406f842a01bc647895b8426194407a8a11125e24e462e837a926b018c2cb89a3133e24d2037c06f0c6e085423243df8086046a037c2151772018c03783df07621fa43d084db0316143c218891707c124d64b1893487bf32dc5dc439796e60baa037cbb900c601bc2a08cb5042a32cc2358cad00be2e4c08f8465108225ac1ca838f0126191422b8ac1041e258400b8c19125609ec14081d9124216e42bd85bb08d60e042a5406f996a08540378bb9196e0ec41cb888510b61da441b87b512fe21c21cbc0630b2a256c1f083df072e24d458780f1023a02dc4944cb780c603d447e406f996a08545dc87ed00c632cc2ca895b126a01641d88b9300dd32d6044808b18630d346184cb381e2046a658c84f195f136c215c581074610aa5dcc215075e2844647442b88562ee2508c0f5142132b618a88410d09016632980f5142232ac08d8059075d2eae1c9859107b1016602c8baa9957194c07a8c9b82360464057892892ff062c26d835f16360d64287886d113a25fa4e8c0a50a1d26363228bab13a108564c68215092222443fa82bb093a21e4441886b108e21542c083a3059a07640f581f30fb2222c2948a1d13c2159c2a48a2304da0e0c2df871118cb1c9c2fa4bd583c2089c146829b01252dce0b38c65069926365b98bd50576263407889d5059926365b9821517aa12744c649d583c6) (ReplayFast.packedGroup 6 0x348c1138abf04fe1a94269886d0a1a27440e681c9115e19d41268ab50dd21f020e4c05f158105060218057105104a605d82cd105a106424882cd057a18e43218bbb17ce27d402f81290282010c0238083044e08b43ab8611055905064148c6f19e62d1a094c211187902ee24883ad0936017c09980bb070200d40f98419073e0fcc2018417082205040e48305061e078c2308649114e12ac2c687730252023430284fd15021d5a255c05f114e078c25585730c0a04a404182ad178104a64148c6f028621140948c9f0125229e023821d042231bc2a8c143108a045a255c5fd0c3a086c2b9446183b207360e687d1126e1f4a0e6cc1f039a201441988591102348c15884aa839b2c7c4a0865d0cf2347c2608ac90b8a201c3b4885b00dd07264738149028e065c09841418cd2349205dc82d08d20b2c18981f308b22fb46688cc916821daa02fc2bb0c9a2fa402f8bed08d102ae0fe8d2080bf193415d8be9059a017c0f4854f19ee116462c405f85760b34165864d17d22b2c1c7805f19ee2e0c4538bed19aa11942a88093091e12741ea8499079a02ac109821b096e02ec0a0890515b60ba400a8c4f0b6902ae178822f01a202aa02fc38f0c9a0aec5f482cd002607340e48a8f069228f4178845508c2017c07f4acb85760b3401a8419073e0fcc20888a7159532ce24c846498d305140a485a1006232ca62cc46918b231a43234d2183d20df268fcba116de1f42682c7350afa1cb2641c5c50cf916ce2d9869a951f320c5474c7786b2307e41287c3103e2d062e288ae963f222449b888e961719bc5a048a796b2193415d8975170634a4166813f18de229c5f681f103c611942348829120a335407c81bd094202d405783d3071e08bc1748213096e16d456d8c4f00292b6e33884be896f13f425b83ff1a412b2e32682bb0286270417782f117d228f410d821d0175168622c8457026112ae32e867905f60bf433d85a109563412455c65d0cf20bec0a6835704c209244554a7b8936047a4adc1f30b2608c20e6c1c9039a0bb248cc1b1033a0162464c3a30b0215aa0adc15102b51d2615f8b8b04262dec51e892f14420eb238ec40b0a89124e2138c1f0be905ee0bd8493101a1224440449382f6124c3e0880516d60a1c14487ff0e921fe458f895a892705ec46487cf09130c74462417b82f620343eb8baf10ee039c3ba8867091205dc18e835716c627ac171889f050e0acc2698adb0a3e1b8424c8acb0411122643b80e70eea210c433835f021a04241ac889305120a1c00e831b064e1ac43628d1f0de20ecc17083ad0402267444783a3040611dc22886ac82f7124c24487bf0fb6140c3458a7b02f606343f480e712320c943a2871c94f7140c34587e901ce0d7c144828706b22b1c19389190e3b1c74211842508f124661b9837508ed122624984890faa2324405448989121f0450187cc8913140c32e8919030623243a587f90ffe200c3d18489075a1ff45b7867b0cf217142e488070e02289c67d83a31011232632e82b1063a232248cc65d139e1fe43a487ff06be0a241438abd0cf21adc2dd85c51a06201c25181f30b2628d4622855a8e3b1b2435b871d123219ec33c8d03089e129423a49198c4e196c2748474864b0c9414383568927124c48c8a6f939e202a48cc17714f5124e24684f308aa24643258487161629ec249851b02ca0ebc2238c7714dd256e55e895a9a7f176c3114d3d91ce332269dc63f0d4929ae1618a6a9a7307ac4fc4b5182c606f4043829b16a134de27c875e94f7123453d44898b2e110424c84889a6b165c0f7839314b9154e622855296f7084c5bd4d33843e24ba698c1e5045134be31b84689a5b1a644604b0b891a2c2a244c983091125de2c9822c8baf175c4bb85d10fa90a7e32684f9096a0a7c66e86469a3b19344e1869f19ba34724cdc4451335342e22d84f91a15311e62385d110fd17562ea8a870ba2221a695c91f1786239c00c4d2985762fa2693ccc90591349618986868f5f177c3d74d23863a2012690c53f0c8d347e04e86f89a3b12d4323497b880225ea565c3a310a52b0618e880c92f70054560482f82a22b2a036c85700d91d8607c897a84a3064455f406d905e1d8447a402384a60944011806c9a3719344e147518b9219f2375c5c30cf90a2e455828b0ea21baa68ccab70cae219a11ac2b7046a261a68bc5d90d0534560ec89369a2709141248bda9a1f165c6874d118b8e1512678ccf10d111e2600780070f11343e031895095772adc3888abb15cd343616e82df040a080c4f74d0b891603f425f4afd932a28a420684a515f934262608d029a0f26545148b6f1a0b10343804d038b9217043824d01883211a267fc6c30e0e10e22a9c5db0aa514be2ce852f0acd1b1e27386c70e352d8e0738b6299fb1bb43484aef8cc62bbc4c04b6396c627aa67dc4a5089e11ca508c0e7162628441714cf988320e7c20b825a99ef00d41bc4c95800a325267ac2c10e7d33ce422814299e3177c3c74cef83fa0b32676c5810afa213a668c1f119a10106020803f0ad533ae06a8637125133a62e1854485eb194410982f4978f198c5644bb38ca22eca589cb1313d52b06006801715812ae65e387da829f053c55c862905bd3366158866319b230aa4c2c15902aa261416f419586b20d5c0508194805703640154c678c9a)))) (q (q (ReplayFast.packedGroup 6 0x42c26e846f0ac2063c084810d003a027c28883d304c6080c3618bd51a091b0e315844d0eba00e45a1846907020e4c3b5898f0a8a103458843d387a6091a2b0c26b0eba00e436186b902b60424086801d00a5056e0088007001e1cac0c881850a0a21cc3a7410b811618bc4f580e705c209ac228862b089a0044003800f0fc2100439583b308f21dec2b08203110a056c1b7882f0216043401280270ef120be00e801f004204243bcc54903221d1c3b5874f10fa240a0adc755007220bc0ad801d0ef122160c78aec8053288c01485448ef7091c3b783d3911a2a4c1e984688803022c07384db12ee11d4317862705c22c1c2b285ed0ede163c54943c98116039c023863b0c66195444284010ef62c1c26d89770bda11d41e4862f04c6159417044018c7a19c4200838f08d12216045866f110920ee41d877a911f0c7404548738e66339c439488d8bfa1dca442cb030ef521f60088007001e0c1c182877714121cca439c9410eed219618d88f90d3d091e00881290f122194420887d048e21ca43ec76319be022a439c91b002204a43c4808b10ca1d8c073808909fa0c6c0458011000e003c4c0869f0e55219602480450906134c04588e90c96217e2ed877a9077176c045482192fe11d23f7c63d0d091d2e2bd82c98bb22422045c74b01161fbc326808918621d2c02387ef0c9a1dec021874712221d0c16487770ee630d44a3876a85931d2c3f78639060e2194164876b03b21d2c3f7865104c618cc66986829013115c20047ef808e1d2c02289bf0e8d1f4e0f9876a8f6f0a04305473580c603d439a89310339026e04d83bc8f2f067408989308e6b125c51d44fb8c96259427d4731861a2df2389c2a714f219344da819d1852319a37ec05717a5148e1058d3084c7098c3f7429f881a1442131c26310fa148c410829f10120c741588baf10e61bf44f587968dfb126c0a042638a46208414f8809063a22ec13144b7857e2412131c52310420a7c40482630f6e223c18984b68be7196c26086768bb7198c47b44358be61cc426b84df086a1bf42638511031e1ada291c88d096e0c1c447829f10120ac418187d3060a1edc3b785db0f2e1cd443e81b3107621cc24a852311220ccc32e898702b209a417e8a1b0d2608dc09287128a4713cc291483b8e6a21f42ed87971076224424d876f0bb61e5c39a887d0366148c27b86fb06d629944b2483b853e202425b83050f6e0c1c44783030fa60ccc158883b1436138432e8693130e09a411b86fd099a28a239ac4b7060e223c1828a090f6d176e25b8307111e197418287b7140e12dc18187d3060e223c18287b7053e202441d85db11220ccc32e82b11452133426289eb15ae2dbc55d45db90fa1cd42ed88848a47148c223896514d20daa2edc4b710be1dbc2ed88c10d421804466836b0c261482460c51509ee2eea2edc76f06c6259452d88c10bb6173c2778c4090bf1dbc59088d719591cd625b8307111e197418189450fa512de473891f17861cd214fc4b7053e2cd444745b386da0d9c19f808e896f19744fc81eb03e61f4c4a28884853f12dc15d829f10be0b3214fc7cb096e017c14f887d057619a43408b910b66174444645b38b6631025c8c5df111916ce334864d09de2eb422b8c3c896f208425b88910b662a943db45b39042224415d883b13da16ca25bc29f10fa1e5c24d8934853f208441d829f096e16ce4fa888e896f208414f82bb13da0fdc3db429f91222e4433f829f0a060aec166864d0ede319c6448bed0f96078c0428647096e16cc29f429f911a224433f805f0c9a0aec5f185df0ba2176462084571a3a0a7c61ec64706921d7c29f801302592e464478a0900be1eda42fc05f03d6078c0f887350632239a3b6c2c10416338c63342fb81e20b0c64f8c6684c7217c3b6814d8cba0c741588c3706b20b7417d814d04c602845c88cd697630e4c5d84c1f8cf6342433c4a8f8b020e8c547454b96aa152a585c64916152fa6031858f04592f7e253863097ab0e4c234416f897205ba02ac1f500a92f062c68c5b171504d61ce81fd026a15625ddc6fb06d52e9e228844f162229f46744a5b92ca34b452d4b698cde2f7c34e4b51872a0e3c6214b1f92362c5e2008017001a00541bc837d08c52bf648d846512f718dc4bd4aef8c7a19b43358469106a00341cf4adb86662bba565c65d0c612b262698b6888f711ec1d64ab5870226c2547c0e716c62d0c6318478950324cc4738ca894c319642de867694b3111431049f5864626ee32b8a1b0d262bf41ab497789b611e2453c31307ee1df2297c6790cf6103429785ca866f0c140a44159866e0bf40ac8694908b19f426386fe8f970aec461433580e21f2c5a8814884d30cd417d82690d251d863248ba68eaf0fcc1ff85ea8dd3082c5ea46058b2633122a8c64d14c21a72255c00902062962230c109021a007406d80c5018618c21efc2bb0ec10e5e69e8932855b2d043ca41cd852a2c5c11341c98b8a26da05dc0bb028311943228396825301141ef40bb81760b345f382bd105a04a41ce83790086011c4bb8772825302ec166882d07020af45f384910936017c20c8129028215440bb811305a20c4c5dd89f5183e0b4418982cd057a2eec5f381c90e4a1cb45a087c683932eec4fa8b4700be0b4418982cd0c7e18e4157813306be31dc4dd82850636) (q (ReplayFast.packedGroup 6 0xf24466c69d0d36186c05c817504ea1f4c1a548c18eaa017440448b990120daa389c3410e2522b607982ea8eb3084c3ac48a581ce2602451c04f13f909ce1b3827302ca02d4049489988aa0f7432345b3932a2252003c0070b651cd600387348f2f001c3cb44fb800e13ea389c0070e25224600389188157001c055488f800e2d423a4c0070e9122360038ada910b001c67b487d800e2ed2361c0070d8521ce0038bec85e7001c179419d800e06722ffc0070bfd17de00385f690cb001c5f5485f800e298a424c007154114fe003853e907b001c4d1483b800e2c82417c00715550a3e003828e86f3001c1bc437f800e0dfa1fdc00707f50ff600383fc86fb001c1be43f1800e0fc2414c0071079202600389228ff7001c49547d3800e28f23dbc00712c91ea600389608523001c14846fb800e1bea1e9c00707a5024e00380928f13132c502408f800e023a3bdc3a318bd1de63fb87778f521e8a3b9c48f09011dbe0038828888b165c2228b6c84130f241d3821304111dae183836c8ec718041a186a08abb15743db42639712098a3b0ca7504c51d7658582628eb32fa413147559782098a3a4c74904c51d3e3b082628e972dec13147479566098a3a1c9a904c51cee508826285eb0bd413146f7980e098a368c55d19b91b0e64882628ceb2ecc13146519716098a327cc0f04c519264a9826285e70bcc131463391ca098a305cb2b04c5180e45682628bff31ac13145fd98fa098a2fbc92704c5179e30182628bcb31541314599942e098a2c7c5e504c502c605882628aef15dc131458d9092098a2c5cb9704c509de2ae82768b132724131458794ee098a2c2c95904c515e62f382628aeb2dfc131457393ae098a2b8c94d04c515be5bc82628ac3289c131453f934e098a29dca5304c514e651682628a67292c13144878b0e098a241c94904c5085e10b826284230844131420d841a098a1d5c3ab04c511be2ff826288c317dc131443b8a76098a109c21304c51006324826287bb193c13143d38aba1fea1e4c58d04c50ec62c48262875f163c13143a78ca2098a1b7c58b04c509e62ae82788433157410c42d58ae6098a123c57104c508262ba826282b715bc13141298aba2262085c5fd04c502ee2ae88b88117157429f40898a72098a041c53304c501262ae83b0808f157430540458aba1662021c55d075d0076452826280231614131400f854e295a003c747003a001c39d849b0251001e0458007008a280c3b14007808a1d8c00e808b008600443a780bb0f12039c0038777135e260433f4007808a1d8c045801100860074044874f01761e240738503000e003c08584d302b6011c0d681450562260409889eb0e5619c443240478e9e0044003800f0e66022c00e85030022010c05d8789008a1d8c073810b02b6011c3aa875d000e003c15889810cba2b5c3958b5f0cf6012427484cd0e36020c38886451222276468f415b81161d543ae8011000e003c18183050e861ccc4c0865d15ae2dbc5af867b09d21334479410b808a1d8c04580110086007405d878901ce011c23a862702160c0c33c87430b8a1dcc61a876a821701143b1808b0022010c00e80bb0f12039c23a844d10760ac40418049808a1d8c04582b10022010c00e80bb0f1227ac18d8049008e1dbc4ce8772817706cc53d4083803a01143b1808b008600440418a7b06ce1e2418d89ea810700740228763011600440d98789151e32cc3ac4045803a022c024804508aa123424384830c96134c42f401d8e8e042c00e8059048e127404480830086011408b80bb0375042e0088007001e1f8443e8007001e004400e8043008a045c0d287330fc20b2c31f8a09074d007600e874680730ca4462401d803a004400780070ea600e4104401d82160044003800f0fc221f41688011000e003c3f0887d003a1d8c123848f0eb211540448049008e01140ec815b05aa122c27f877314160e041b7876f0bfa289c2bc896d0ed50dbe0ec89370fa50b560ec800f0c66193c13181f319921dac51185bb0b8a1a1c3bb410b80720044003800f02161d4c104c88f06b1056e2c187d282170044003800f0fc221f41f9801d0ec6091c24780071416240c1cf40398e8e05dc0088789000e003c3f081910e9e0614399801d0ec621f422a8049008a003c0a282cb02de294200ec011000e003c04587e10f12091c23684a10802039c00e84750072056c08640398022001c00787e101161e24073824708da128400e847509ba228c1e484010e560ecc3aa803905aa27ac17186290c5a0acc15a874707a60824085882f06de00140c78991013e1b4428884610e9e132c1d3c9af0eed08261d386f704110f4e0458049008e08143b7858f111a15ca16ac011000e003c3f0808b0f12039c123846d0942007423a84d307921004395831b05aa1dbc324888d0d490b560088007001e1f84045878901ce091c23684a1003a11d426e84d307921004395810b07a61dac294882f05aa0ac417042d58a520c6c1d9808b0eba09ac16a86f90c62063c04f851107ba0e042a285bb0cea252c3bb43dd9a5e1a7a1e9c24708da12840248043072616541ee877317ee11a42e7843b1011042e2ae808b05a6011c0088007001e15ec68287730726293c3a38c350e9605ec3a9401d81160044003800f0fc2100439583b301ce113431789eb05c2) (ReplayFast.packedGroup 6 0x218c16484250846123424d849910ae1e3442583ad0f66216c3a5c81d08f23464073886b0e961ffa40ec58310391ece3d982c90ac2264668c886a890f07cc243496187561dca472c51f016e146a460c64b09e62be22c7c5d10d010b262c789710591163e2c7848d0591163e3f2858f1182205a2c7c7e5157e05dc0c587ad0626239c0a4891f05a200c438a42c98b1e1f941f483e707ca01fc03e807b11ca15ec2c0857d1096218c570839305912396472885692a7146c30784650c6e1a6a472c58f103b1094211881c900b110431147b38b02109440287e68b1f1f94419886b10c619a4200810b0d36254c1f4807b00fe01f41f283e706262bdc18388170b1e13cc0c58abe8b1f2584425883310d6218c334840102161a6c2b788e50f1a163c42d85830f6611343158b8d12ff26c423384fd09351ece3d9885691cb218c4b087e512a60c1c082883310d61004334810b11ca1a6c2ef85d110b2115c27c84ef12ef1284232496192ee258440b896512e125de42b8961102e25944b6c425084625fc2394965893a1264128878c92a71a14335895292c31f94460c30711821a144a9c66d10b21a242ef886291831f94183866b0d061744431489181261bec237862090ff06cc2924269866633620acc66304d105463318158829f05440a7403f807e2eda2a9c3f30aa521ee24c84648f27165c3c9486f810e224228ec593149d140e24e8c388373140c0dc41bb8a0606ea0dec5030379128628184a08893140c224444b8a06112a27fc50309fd13f628184fc80b3147402c45218a42016228fc51f00b1146e28d80588a4b149402c41b1836201620dac1b500b1066e0cd8058833f067c02c41a183420162276c4ed00b106ce0d980588a2b145402c448d891a016224ac49500b1127e24f80588a27144c02c45198a320162223c44700b1145e28b80588887110c02c44418882016227ac4f500b113de27b805889e313c402c44ef89de0162279c4f300b110f621e8058834f069c02c41ab8356016224dc49b00b106b60d680588933126402c4859802e00540068714909b20cc435484583de1d82419c663156d207623988058c561dea3f5c45508d11ece212842308e51e4e1538a188ef7108c21385668ecb2e8442247478866131c28846b986661d1a27dc66b18c10a6e51484c1098e2c6c048428d85360a34049445f833a083c4e28930878f230400e4241815209021cbcbbf09f50cd614c830306c905361218303072d016622f8059103a0fe43f5405990fe117c02c8ccf0fd501d62cb8b8680b3016432e83350f2619e42dd895308be01d40a6887a80eb0a744ae8593146a017452e822900ea074412d414d80b21ecc19a879316be197433d8679081a254c22f885910661d945d086a90d721fac6398d0f10de21344fc82cd0b0620141e3882d029a006c1c0877a883f0b0c20f495392a6117a19ac45f066a254e0f587ea866b0d4408289530fd6117c1878ba3066a0f1a4a9c7eb08be07ac4fc895292b30c6c4e949538f66348c4e948cd8ce6017c0bd47cf865226ea22fc8cd00b21f3c2e2845f10f5232e0f1820d0792232a4a6c2bd03c60b324a4c4810d42010c085445f90fe1fac0f98593059a190c22f49458b221842495c87308c9249e1588aca924706bc53249198a8a149c294826291e70aec33a48ed8e9617fc03183ac919b22bc02c488384260a9c51088090ea9220613785f48fc32b7c622474f8a6e0dfa357c01101061d3a308c393161a23b423445718802042c34e45398106191a22fc9ad078f0af415f87e086bb0c4c6004355857633ba10dc49119550736085869a80b3248c1ae821b100a016440e87eb1102233469181cd03e621ec4ea81d906221f3c44187b306aa21fc33488f3079215c4085856f0bbe22dc1a5883d04fa260c11782d5078e11221aac2b1017a0b7416f8937040a080c06e835502ee05e40c381170d5e018c1c3884c84371fac0e681f306ba233416389d51102248c078867500b219a43268c67137e017410d821f022e02dc43f89ab0c4602ec2ef864708be00520e6c7eb059a1fac1ae888117ce248c32186390c7e0aec15e87e100ae016443f81cd0a720864113822d107a18445bb48cd952a1faa441c88119161faa171c0e706522d8c58982e3074217b410085650e930f2416a43cd891e120a1aec923103a1e4c44087eb06ba247c18987b3124e22043f5835d123e0c4c4918749079a193459843cd903a0f344024749910219a4009887f0c961a042ef8c471a6e13e448c43cd8f26280c437435d90fe248c40e879311021fac4198859152a0c4418987cf0f662a6c4398749100a348c15883cd059a190c31f82bf0fc2006c55288830a720d746864539879215c42b7853906950f363f58923103a1e4c440831315361ecc18887cf10fe07640f989d5058e21ec55288830cfe0d5447983c9021615bc3ae85df188e20f457e89b118f218841e684a086ab0ac416f83551446037412484b702420be23a4c7eb124620744408a9506261ecc43f82bb17f60b343f088cd0e9224aa466c7eb05762204491881d152a0c4c3d9887f03e62754439892b0cd2193432380bb0da20ffc2fc88cd1a662fba495c793124f2a94441492391021fac1838a949233264c34f4909891e2d2247cc3c9054e1744230861a91ef32dc0218b9a91e719a420088e58216))) (q (q (ReplayFast.packedGroup 6 0x209c60b88550482225a42ac9c9104d090641387bd12be2254120885490bf194c4048a4310bd215644a8a090fb223444ea8855054e19cc4af89d703b207cc5e4888b08b211942c1886313ba1d5c41a8c130b5e20ca4eec62317b60f224ebc9f912bd234615388d093ab0a9c339895f0576165c4418441100a18842d5855d008e083c1768c350c6e20d42f549c9860e30424afc95f1822272418388969393257c60883030fb2225415388af11a316ec2e2888b03e630d42c988d092bf209c49581c90f3a203c4af848d140621e24afc80f039212243ce42118422257a2ffc2bb04262fd42ff43c38b8e16fc1e145758792084c2ba49ab849e076c48e813a908f09b424943c383b61d72116cb410fb1072611681eb0fb22f2460882c703b226ac4458847039224d410d80f10936127443c867510aa15f429483a3143a27842b38a2304da171c2ce82158b3231920e4c9ab111608b40f587d903b23044439880f1392209c1e1885508ca160c24d81c9042a225a1e1c22d07862f224e4c87318220c1c44b83050f7a19744dfc465140e126a116cbe7059a27e415782bd101e1cac02b89bf046208b410089e513ba209a4dfc87313f2203c60889bf112e0c1c18988270f7a22fc4e249bf937e0f2444a49bf9356222c32e857b10e6304429489bf0702271450387bd061e1f642e28544938b126c23249bf905a0b324d5c1f300fe0b3415e8c270e550d560f9800b00ae1bf41aa822d052a08624d4c0f1193e335404949a3907a187a4c8c581167506ae0d5809293070c7c358496d8cae281c22388b10a41259618282ce91a3155430d827f11a115be0e6856f09f9253e15d894e9217165c4c1482f8d6a18c21f3c82f07ce242a4b0c1dd070e15223d6c5290f5a13543f3491d824604943ae490b86ca0d9c0d0808e91eb11bc085834c919f07ac10983c9119d23be3008092918f13cc240427b84ba0964054816704f520ce2a38a230a4e20ca120c29d03d60c0c4178335123a202419e824085230a4430f48b5834206d404948ab89f62b423f0c3a70fc1226e2cb861a91231714511486b88820f82433c30709f6345a431c4470a3222e242dc2b1063a30dc1ac80a10f1909ee13d8092900b165c40248598c9613cc34f4421874e108242bc441109b06d40d088908ee7115c44d453388aa0f741d5877306de14ca09cc12301ae04e2425c30511cd20ce15d83a70c8d073620081cc903b0f7422a896090330c1c168481790e611a23ffc38b0fcb1bcc25a443f8cd226ba029c43f00a51f8607889be8ecb021c023861e80db01b43b2429b80da0a6a3d9c06d183d10d603684348f5b01b45d3452f80da14ba3c6c06d11551dee0368d028ebb01b445a428b80da0a2a3a5c06d1a0d1c560368cfe8e2301b4686470580da2d5a0cac06d03290246036809080df01b4037442d80da10b2380c06d17a114b6036852c8dff01b440c46f980da306a37bc06d16b91b260368a7c8d7f01b435f40c780da031a362c06d16210cc603683308d6f01b454f46b380da2b32358c06d11e9172e03685ca8d5301b438043ed80da0fb2319c06d0d5116e603686b28b3301b4388457980da1c1229ac06d0d6d12f603686c8897701b4362408180da020225ac06d0dfd11ce03686b088c301b44f8444d80da27ba213c06d0df1109621e85248847193c109892f07591086109863287cf06d440441558b261fc201ec03d02aa32521f1c015002e00343b742d98c5a0b642b543918c5a0b644644251897612f4323412783e6242a03fc1f317cd01b6211842107c6216c036884b0b0611341c083b880db049c1f1885b00da0e4442b844d072a1f9403f843b0e2a0f0c3c6825107ce205a1e1c49d11ad0e4609382c9891e25aa093c8630fca11341f1885b00da0f0c2bd85830afa212c1ca8391084a2b9403682c910ce132c3d6812708ca259440b4425872a18dc22c845706fa223c23086f6878711341c083e310b60b244338425084e108c210807f17e60ee4435884b02160dbc2cc8587078625b442b43e38fca0f8c226c425084611a4226845508e6215a1f1c42308420e041c9839d109620cc435839107720e4c425858110c601f41d6856087230afc15e871480fb11543ae80830fc101b6036839110b60b2403e857b0b0615f4431884b08820f8c2308621107a13dc4c843e38882126403684b50c4220f414a84f10a6a223c1f144b588821264036846f0a6a0f8c44784b508c914d624c806d00c2024c0b485248a67110424c84ed075615e444783d880fb01b403e84f3109901f6431806d0722216c16484250846215c03e849b093211ec3c6874b109501f642b807d11de212a1f4c96b04c501f6431806d0722216c220883310d613dc03e883d0a650f9e1648425084611e468c80dd01ce21ac56a87fe8723218c036839107ce212a1c8c499072616444d083e910b2241c1c843e9896a118a1f3c06d07ce0ecc246847b0f66215a1f3c7e5047b07cc41d406d90c620744d3806d12362162036c06d10c60b2411e899087cb07cc51a423d8a6a173c3f285f90cde1a842dc85930c3625e44638275047901fe2be807d8a521dea036c863103a01b403dc4410a3501b6425885b103a0fa41f383e500fe01f403d89a312e201b24d3c43d0a35268e40e858311dd267622387b691df1094211842108e60ee422688ee903b) (ReplayFast.packedGroup 6 0x1fc42d080bd01e6067c24d8a66808b150401b87f10b4201144f2873e807b018c24f886a806f00dc07880f3007a05543f880bd907a011437e873e807b02dc07a803701e603c4326803d017a024c3e98c67041e270c322873f16a611a205ec03d016e00dc079846d017a23b43f840bd80ba1fb405b803701e211b402480bd0fc62784100822f05521fc205ec05d093a267c1f0873f041628ca01ec917016e15ec34587ed006e03cc06e874508da1f8c3f888ed107a27841d18201168611e42f684d309ba00f404a805d0f2e089c2ce83ee807b19343e98d3b18cd00de01e892d05d6083c05e80b7007a24b401b873f05860bbc32680f4806f062c05b803d0bfa0bac1008057022e046c24e87e30b02035432682ef0c7e044462680a9006e27843f64037873a07d401b41118c9a160405b83a302d21a942f6856c81ab02dc44e85fd0e8a1f7c3fa886f09b62ea4626886d031217c42f7814b0d6102f63d081af168e024c39f845919a900f606a820b023a1f4c0d7805d0426080418d87df016e041416980bd0e7e006c08d849d0fc60bcc0888123007a14c44644111919203b6316862505f902f606a811d0fa606bc0c5813300ba02541a480b704260b94100831b0e8a041416980bd120a2e74090812f0fc60bcc08884dd01da1b5425e835b04c20be431482fe82230fcc34587f111a61fcc4d88b250221035605b80d5068e03d206ac0d5000e072c39f82c3083e1934482816d0699072e49c864d023b02dc07aca9d0fe9035606a864d05e2191400580570012045c3fd8227110a11a206acc5d063602dc2fb87f4816f02dc24881cb01ea05dc63a80d481eb072c05b80f5023a299c031805d131a26f41078213044a024a10fc1cb016e194c07a8495043e26344de820f0426088c49480930a7e08960ba804314bd088e02e81b10239087e05b849501ea31720e5c0b701ea23dc2fe40d5816e194c07a8939000e072c3a982c3125e29ac655820f0426125c02180d4839703d402b84910235035607a845d135203545c0816d097204ba0d7cc9f0f4104460048b9d073d02de0e5864d016e21d40d7841f0222088c39b41118396193420f88c7022106be10f89f90fd102de112823f0396319c0d78271016e002412440b78396319c0428875107a0174326873701e20bec08b80b70c4624143688251025d09c60e58c6700ba258c1548874849301740428875107a231c118423f8396319c04288ed10e9089615d87e8835f072c326822500260b0410581e5035e330443a422584461cdc03f87e884472fec3f441cb8fd2072c3d888790576333c3e589ed0f9a21c44a388768397001c40d88790fd20aec3e58871126a0b3424d81d903d6329c0c587cd01e2241433a81210cc60c8c17f835b0492288a0d7c05700ba1cdc1608c6682230b043b682a918cd0116160820b03ca29c42918271053a28d411f4007808a0a4c003822302220df2022c045124a117c079808f012608bc17489b4808b0b9c02287350b2e0124281849d173a06bc1ed81cb1246202422583f11402270a0e5c2e70e6a012424e83db0366110c404855e835f2e7424e8595000e087c112857b070222141e781cb10fe06bc1a08d1a835f1cd4173800703b227440d7819d10120a0c2f6890f111621c43318b06808b1844456862b008a1cac3898018808b0b9c00381e503c6011438987f48c5718441738043173618ac00388b9118f329c3f448b98e3e32bc17348ad85ce010c5cd862b000e07c40fa80450e261c7c3f48caf0fe9218e13685f4908f0e0c688479795f6211c5a1471f8366126c08f462b800e1844315871f03e21f8a315c00703c61f8a308c0f108bd17de54b849a88bf24c40ce81168527001c10e805d10120baa003c29308be001c08b45a18fe2164c3f642218c4a15a2003c0070526017411088b88a7f018c24f811c88bf001c107845e800f0a4c003853f011e0d84456445f81e60ba44da809285270a4c22f455f86d62e5404743c787462bea179c3a3119218ac23b42e785e60f1c173453f844e117c1bec05d11710b9e1be887505ce194429f831b0682225454b849b12450b9e179864505860b0400c805708ca1e5c1b582e7022d0df610989bd01ea17dc6424369923621042eb8680866f123422a864b118d07e62ca861083cf11641be416f85120a1c2394077840215ec2f6855f07ba218a039c5010a4100ce24c84410a4900c60d68337028a00c4019836903ce01cc0b6876f0b420afc0fc8826806706b419b803100ee06b40a28469105a1164167816f18d210f42904031806200cc416896493bb2774452877c93bb2c0c4ee87a50652041439e8c2b0bb62174136819493cb126c46b49dd8f42277418388e716e6332c40c49dd8f76195c3d38a29132a103419982b11302176c27080c685270a4c0ce49d789a2143216bc62f05ae11d24eac865059d2746031849d023d026644983130fe1025e04b80990a1d27260d9836a92bf136c4e8493b92aa239c558873291a31f6c5e287a2912f0afc62548638106091a42ac1c90fe920ae2ca893a8b3f196433c859f0b3a2642025c3a3009627a20e4c95f03921f2c445482780121194120c46909320e7a0e4c95f039221cc4fc822d83b232720e4c95f0576194418d81c90f3a09044af822d112e20ac413422d93ae07cc44581eb0459209e4e987bc8483)) (q (ReplayFast.packedGroup 6 0xecc3e2874115ae1efc03e87cd08aa034c3ec8c2b10ba176c446848d16aa09b42c1870314aa0efc1dc804f0385074e131877f00be1f043e887bf00fa1f3422a83b3111a1234615885d04da176c1998ad70b061f143a087c313a61e7c5618469070210643818149028e29540b181bd077202540e1c5650751034e02f87c1087e1f0c18e89d31586339203ec05f0f82039c50189810fb210fc3e1407780be1f04131877f00ee0ac403e87d90666034c0e1407d8f7e017c3e082b100ee098c3bf807d087e1f0c18e89eb03871fac3e6407d80ee1f5c32e84690c82116405588d90ab101de622807d00ee1f643ea87d700be1f043a08c2b10b61efc1008c350f8501de03b807d0fb2098c3bf805f0f820ac419980d30f9a198c22b83b305fa04843af847d111901de03e87d908ae0e04131877f00be1f040e187d709f60ac403b41c388ae01f43ec805f0f82098c3bf865707660ac419989810bb6034c06e84d30f9a122c021808307621ae203bc05f0f820ccc06987cd0cc61f1416f8c2b0d261a5406e807704da134c25f848b02420e84180898b0776070c026844c81a7017c4f587c080fb246c03e80d3075e1002069c05f0f82098c3bf891b091a1f3433884ef0562017c3e089eb06361a7a03ec67108ae0e7402f82630766128427c864b097e342c021807d01a61c940e986af0fa9098e3ea8263076631cc1d687cd00be1f0445587d10b060a4c3ec8b0309360da2149c94b0b76175c4d883811231098e63987cd00be1f043df826307a61f62131c7bf05261f442c187d718e61f341d9805f0f821f143a0814104c614a44f083a3040a080c2b3887308d20e042a485450776262c38185c3003e1eb2131c7bf075a098c31d86410c8615bc2348c1516950a4e3eb83b318e60eb43e687bf07b61f642b0865d07c2126c46b829310750f861d185810a821f1450e852e87b7017c3e083d39606050624d8140879f2a3c3e643af80be1f04246849b0f9a2a3c3bf43858cb2196c25a405989a601621bec3d3054e26d446a88ef0c3509ce66487be843709cc1b2405f80be0d4448987d500be1efc4ba83070fae197433c85bb16b21e7c50482bb043619440038225100a021c0468c091262217c2c980ff0fa22f744fc83811a29086e02f87bf16b21e7c1a088090fb2086c18d86630d2a134c18383630fae282429084470fa90c5e1e4862082ab084c1d7815485f30e9c109860b05d90bce0cc813085e3023c11242e78ec622d429042e584022624109425184a217d2133c48d16910946137826706ad049e2b3856b04da081a07ac40d0a89017e3e187c501ea1f5c093877f00be195c5148995081a0c8c5528a1b0d262314252859d0d51086e4ba87be80bf03d43df87d900be0c644ba41278f8603d43eb82510f921efc4ba81270fb2017c18c41278f7e0aec166821b024d0a364e3849a8437195c3df82bb04361f3416681d90f8a15042c1867b070a347c1468323153a286c27086a8851b195c0e789be81eb1efc3e180f50cd21f6419189751586274c3bf8271926a17dc05b40f58f7e03d40e7c4590576219416640f58f861efc12887c904e21f640e783a70ca61f3407a82e50efd03d615d82cd03c603d20e7c7bf04a209c43ec87c90576191c173877f051a0b3405b81cf01eb32bc07a42e78f7e0aec32387c304a209c43ec87c905e21f2c3e187bf05760bcc0e782e685e71f0c3df86d10d0e2a9456142f18576191c29385390fa211a42c183810a920764173caa505cd09c63e482bb0c9a191c29382710a721f44234858317190a3615d86c304261f82138c64d057609c43bf87cb129e0b3466481b1083d09c6138810503ab0aec32686470d020754368854d08d1075615d801303aa23c2138c7c904e20aec4fc8cc90f962f5c0d8892e84e30aec32686470a4e14e43e884690b060e0458c42518f861efc128828d04e10ba631e866b0cda223c23442e795860b3a172caa515461e7a149c1e916090a363bf82bb12ea2b0c4fc887303b2049c64e89590ca10a0e29b882a84e31efc4ba87c304a21dfc18c805f0fb221cc19188c510f509862208499090e01245d542518f7e092624e8934847f116466440e995f628742b580e908c108ee06580e70e15089645a836a844703e424688e8839714f42db86468363116402f82bb0c9a19a432380bb07fe04bc25b82e916d105ae0b584be835f13c429041a7906a209a0cfc48d12e1062601a8a2e82ab0cfc404808f143d00f62cb803c829722fc3dc411f89de148208ecac30f7503d624d89e501e904661c08936822f21bc0dd41118576326a079c44100b10216042816319d503560d88a64808b1b942bc4037806e126c06a805d008a024c079819f0231011606a805700c600dc24d8045022e044408e88d70e7d0476046828d041e0b040f0823b03ae33e4483411780ae018c24d81a7023211ac20c839f02860fcc4e041118f7e035402b81170fea01143f680370222046e4a387f2822f083c3268b83083e33d2088c05700c6126c003884108d60e7c18b84170d0d035601b849b008a1fb4003811b1726047c07881a70362035439f82c10dd2319c3df87f5128e1fcc42083170d09035601b849b023603c400580d501eb221423540d5806e126c5c9811f0362024c10782270ff6119432286370f5102f62cc8b66808b01140048541006e) (ReplayFast.packedGroup 6 0xd7437080a709261a3c34683290a1a143c25383b50c622a440e28126814f160c29484d9014e143428784a9094e0ed431881c515210d7639486b70be90bce5ff843704d7129428740a782be0c9c28783b5024d025e0bf81930975008e2c180c106e20e0c1798529008209ac2df85830a520104060837107060bcc13585a70bde01b41c38a2303b6025c360870f09a22ffc01180a702fe0d7428640a797fe01041b886ab0bde14d423987210dc213ac286850906a60ed409386f119c2032c03e409780821b7c38d837309d612ec04b8289032610dc5ba80a686e705fc58e8127076a143c1aec15f06b109ae2cc85b904d61c9c38c82890bea134461086b085e7090c2a085c5128e17cc68f821480db03041c183710a52160c02083a313c2159c50e826d05e617142168a2300da076c370812685e7160c4f085290746159c1368a1d01820e1c1c1837100820bcc144806f037e288c2df85b90af2135438c86ff13ad01be1d1856704da28740208081114201bc25d86ab0de2114403e40818746159c1368041024e00fc371845101020d6e23b815d0fcd0bce2c189e10a520e8c2b3826d143a03041c3838306e2010413585bf0b4e288c12981db05e600fc228807d019211da179c8a106be064c35f426b8b3216e42bc87270e321bfc2fa84d106b62ffc38240c18a52160c2a4854503b209342e285bf0b8e0304135818b03220d742cc82e307462872171c2f306e61e0c47582e286e731cc61b880286bb064c0bf804109760cee137835685e702dc4fc878085c71e6c3c0835d0ef90b5e55c880c84df09bc59f426b8a52160c2a28549039309341af413d84d6081a060c5c50b76160c294837306e2210c2a483b9049a1f7c060850712960d6c19181c88183160c29483710a921f7c0ec85c5108616ec06087a706262432060c58317fe16fc29480410316144428680c106e60dc46668a910a9209b4126835b02be1a3c24940c18b8e16fc294858300820b5c1da854903ba093c09d813d096203041e142d78a520104548856704da2a242fa84930e4e13642cc42638c9a192c40141ab8cc60bf411a891c8337066c0d5417d88d2192c6398d0b1072311415e82bf07f904c6131813105ae05f440a42d785d21a120f2c1e5050509ce3ed8b030fd104c60988263861a0c4c3ee41819156208a063c469018e11aa098c131076605f207ec0fd091505f6643868915de259a098c1310d0a265c20b8688826326c4234863d14721a1a069c469105a11644ea40c788aa1282013c17d0676009a03bc0c71301017e15883330cc60bf455485da80631efc13987c90062034c3eb40318cba1f5402f82730f921efc03b87c30f8a2d84503867b0f3e2ba426380310cf20fd41ff859b0b9615040c087cd08aa11a420c839f028e052400482f280bf1f5413987c90f7e01dc3e1803105ae111c13987c904c61dfc09887c900be1f04131877f0fb20b8c3e6830188aa123444642e380be1f0445287d8826301dc3e187c900be1f04460866f0f6e04c216bc2d70a3609cc171877f091a1f3402f87c101ce0b5c03b87c300be1f0417389810fb1034e03b87c3060e1a1433580d285af017c3e087bf04e60b8c3bf87c90602123423d87cd01ce1f3426980770f86017c3e0889f08f20b5c1d182e1040200c402f87c10bce0ccc3ec43018f7e09cc29282e30efe1f2403b87c3034222d401880770f861bec02f87c10f920ffc2fd89710c3e1f3428085af151e162a171c2630f91040e22c8455020509ce13982e306021f5422080770f8600cc28d81a1116a0ebc48d8500875f1f54220890a860309cc22a887a84e71efc171830104e50da64738d2686031efc03b87c306120c1c50487d685c71efc03b87c300be1f0424c848f0f9a2c0c3ec82e3087e1f5a171c4990f7e01dc3e1894109961e7c574830083a7244c44d416190ae00ca098c3cf0ae1038e24c877280fb16942d1402781c6261426f816080430e2c0138021021d01de03b83af0fad01de02f87c103a622fc3cf87bf062a01f455380770f9207cc0fc407d85c61dfc3df813100fa1f32098c31513fe11543e4846901a610641fa83ff0292051c1cf8163001204c2171c7bf062a0b8a0e9c7d511560da43ec805f0f820c741a881d30f920d640bb803286d319a43ea894b0bae174427780d312a612643e442e384c61f2424e827384e60b8c167427391ae09ca180c7bf05a21efc425827285c727ec15e82bf072a1c92149ca610cee170c2bc40318faa00c40c087cd08aa034c3eb8a090f3e0c24234891f05a2212c442418180be1f04131877f076611b458183ad09421f6454783e88063034c3eb805f0f82098c3bf87bf0faa067c3e680e705c604341d787c3052602540c0879f061200c2149c0d30fae01dc3e8830104c61dfc3df85bd033e1f341d785c305260da21d7c05f0f821d0442d42e3833e1f3406987d700ee1f4418087d50b8616f43df829300be1f04131877f009e0da4171817b0fb10da63ea87c50e821f0c489887308ca0da445a85150a32097c3b1861f0fb217b432b8cfc86d3017c3e0836b0636337a180c0d30fae017c3e082630efe01dc3e885830f8a347c4ca86790c521894313865b0a8a0e041c182670b321f3438d80e713d611d40af84e88527034c2dd88af0fad070e234883510020b3a069c05f0f82098c3bf80770fa2))))) (q (q (q (ReplayFast.packedGroup 6 0xc1c67840a78cd21a144a585d10bbe31c422b85d90f2a19a427781cd12a61d7c2948499014e1e043c589910626209c2f689930d410cae1d1896885470a8c018429b86de161a0c9c17906460a6c0c9832b0efa2a5c1ac879102ee11544ff8d0102910cae19188bb02f1064e14d8193190e1e6a14dc78103261e6c4538178849b17440cac5df07c5064e32b81790e721e1c5b0867b132a064c43483530a0a1a520c9c4c706ae0d7c0c985050e0a16745f94187830e195c14d87b30dfe0d7a0bcc24d0f36195c39c8787030e05e419181950d29061e32b8bd9065626ea0bcc869049a1e6c32b867b098a265420685bb077200c439c878702f2061c29a86b10f321c842de859d0f2a1a442738d35108a167c3c543b9849a1e6c4a387950e720ed43c187cb0f010ed61918391986e0ac4144878c849b09343c783910bbe1e621c8c24d0646195434985ed0d2a134c3c78799087a187c290828519710936126879515a21e62126c3910f321a042e885df07c6115c331832307920ed448d848d075a017c349824d0f050ed63cc86810ba2177c1f183af88ae21ea1c8c799071b15f429486810b7617442ef8545156a0f8a141c45508b2079c1d6858d05050dfe2ee803086f700dc3ed43738b2624fa1adc49512e101de03b84c7145101de19982b10cba22bc5b0807686770ef41c683b8802f005c006801506f50c9e08582d4864b10ec1bf41ef83de00c2185c62108261124519808701660bce4b1821882ff08940bf869e81470d5c1448b6f0e0214d45af877b085e15e204dc0a3013501660bb805885e31d1442d87dc85c71fb42c187e285432d84192842d098e1d42131c2b10666261a128cb490c9613cc46d83c10a3502c62118213016109362f6821305a9092e27b82f0843f0a8401841c58ba218220bfc4f7011d05ee1bc85568183247c0604157861600c2075cac50f4103064738ccb05a102062278631095e1f9a028c529007e14a42c185490746160c4c589e10746160c294856704da076c01183a30a52160c02085670a8a0ee438185c70d8a0d6c38a403b804614a42c18287018207740ed824d0a8a14a42c1804113c20e8c1b88383010200ec1de871501d610e40af815d19c21c2201dc5830a520dc44f080810746159c01d805101d6055c03e839108ed055e317845108e21ab416f832708e503ae1d187e708f2114435680eb08e5014601d838306e20e8c3628051149a1f9a028c03b0d7a1ab402880e108ed03060ab80c1070e0e0c1b88287074614a42c180410ace288c1de85bf02f6014407286ed04a2124c39384e300dd03961d187e708f2113c07286b082f716fc1c183710d761af40378a4d089e1f9a0abc5290b061522060c023070610e4383870d0e120dc414383a30a52160c020856714461c542df806f0bea138c330832d0d2901a629480c1007e27842c1835f0512055c0ed824d00d202020abc9370702205c06140c98d0219ac33683e2818703042c183a30a52159c2f6803f13c2008c3ef80c30fe20d7c14282890102076c51188910b761fcc340861f087a2b3a061c359019203042c183a30a52159c2f6803f13c2008c5a087f30cd2252c2dd8a230a8a01a40ed838101862a3c1ac87810636126c500869c81870e8c2b385ed04021f6c0408551012a1f4a060c02307660d6406080c310ea055c191887882af0c6c011858302ae05ec18e826282f714a434f869d09de17b42fc8c490ad20804509824302f62c543f441578cd22d0443b40c380460ecc02183370185033624688da81870c8c42a40c180860304061831b019a055c18e880282af125432584f3090218f442c40cd81920c8c40740c986522152061c31b0f061e440538799065211543ce864b09e62522060c21f0f2225c4053c48d0f2101be2df85c70b3100fe2c189608047008c01f88ba80db14a42c1804108e61b8429a87210d6216fc51181db040e27842b485ef09d500fe06482870046062c2c180c1070e0e0c1b8852900da01bc58d8b1d02be055c28783b51522159c01f8a230b7e16643938880807f076c1258207007e04dc36f80c3018a01f42cc406d8b0614a413580a700d901be2948583008203041b8838701920a1c14484730dc212ec011818b02fe0ebc29a872107061ac42df8a2303b6092c10386ad00de0ca4275850f076a159c03e80c5019a04da0bfc5290b0601040648289050e14d439080230316030454889e10ad20ed4179850f0d1e13aa064c9df004501b61da85668047160c01182870a520cea011c0c107060dc429485830082008c2b38569076a01b436f80970a2209ac06484d10e3216e42df8a2303b6081c04b835f163a0a2425d40c98b8a26dc21681db040d01b62c180c10a52008c2b383b7076a15a4036838707060dc40208373077e1b8c37086e5077618c40e286ab01920b8c2bc826b02fe064c239426b84d61442171c52905c50eee29483bb08a6166406582e38b7e16a4511824503b22dbc5d282e2877f160c294804101820dc41c1806d0046159c1da83730ad20e1c1d78631077616642df85a9144609140ec8b6f16d60b8a1b9c70f06e6166432c865f09a21444284817f0dfe2cca1ddc4ad094e14221d7c1c50de2081a1b9c4af09521422011c5830a52010401183eb05e605fc0c9849306bb135c3308aac85e703041ac80a78b060bcc1f585290082) (q (ReplayFast.packedGroup 6 0x8c08b877d0322049c2a3802903b607241438289163612ec21386ab017f02fc08741c98f4a045c5b5877c824f1e9408b877d032204741e587b50182008c2e381270042072449b412787961ed408e85bf0b8e1e9402987bd0f4e1bbc1ae8632822f0f2c3da80c10f4a047401187ab00a612744e880631726045a029c3dd07961ed406085290afa1e9419b85450702047401187ab12120f2c3da80c10f4214a42be854703b2014c4fc87a280a70cdc3d2811d07961ed406080230f5614a42be854703ba1514093823f093a1df41f88191021a1444202809f00a508fe08e83cb0f6a0304294857d0a8a0e040938c830f76269411f87b8866f0f2c3da80c10a5215f41ee83370a8a1eac1c0846a866f0f2c3da80c10766010c19b87b1023a1e9402883810a5215f41ee85470f4207644fc87a3151e1df424d89f6824f101c1ee844d023a0f2c3da80c10a5215f43d3873d0a8e151401481db0702102c21482670d52133c1d987b10e2e324c4c886e10d5a049c2d2845115fd113608e83cb0f6a0304294857d0f4a1e9c01185470a8a0774214c40b07161ffc379871716de1342203c4070f71094619b848d04a2010a203c4a909460f7411f86790f750f7608e83cb0f6a16ec2e2894b0f750f362a3854503ba076c5cc423f929617443d7411d8f4208fc08e848a847f1e841e587b501820f340ec823f19390f363d087a50e7a27e41ee43cb8f420f2c3d287cb0f461cf43dc885b0b26047422643cb8f4207cc16882cd04aa190c21487b8817b02f423b426199f61aa42038c5082e318f4338866f183105763d882610fce1eaa060c0c10f41041e1d3815d0f4503063d280c109b21ee41e48255020e1e8c1d382bb0ca2084c33a85ff02e223d412382d512d611fc1e541078c921ed418e82b105be037408385830f562ff41f8832788aa0f32083c3c9063a0ac416e8201020e21cc63984650f6212742fb83ad064e1ef2083c31d05620b7c06e877d07e211541e687ab06b205dc0838191097113663dc873d023a11f41eec85b0f45057620083dd0f7a27743d840bd82ba02f226ac5cd07da1c8a25ec0110a7512e624682670a4a0e0463d44af81c2035c08444ad887a34fa24fc2a70b263024112449782fe2012249c3a70ae911ae24c846a870b1bdc60e838485e70bcc11740c5818a1b2a23dc881027a15a2230c46111ce11ec3964373905a11a40d8c461059e06c40f3403186e600c2148c2910061122e49d803083f707ec018447d919e00c213dc27b006111ee5588030829b05340184335866a00c223ac6030061090e121875688e31814018446192aa00c222fcd390061117628e803088a734d4018444f9a1e00c2226ccc70061112e45480308887162401843f987f200c221dcb4d006110e65078030885b2124018428f851e00c2211ca8b00610ed612189e286332574018431192a200c2187c91100610c0e121892080f3090c03c42fb848617aa14ec2430bd101c6038803085330a64018425b84b600c20ffc24303fd096612c803084bb0974018425584860c62125c5d3006108f62f1803083ef178401841ed84aa00c20f5c1ed006107860f08030836307dc018417f853a00c20a5c1eb006105161878030826b0c0c018409996c60e8439d40198fe202643dc8019028a10b412540198032202c0d881450032202c0a588950fe22cd40a687cb11260bec0184019828a1fc421688931a560c0c01881351462221c4398019059a07640bf8c530a9505fe3f8887310f500663f8894d10e60afc00c817f09322cf20bfc1450fe2253415f801906221e6431f8639085a34ac1818031026a0ac4428823d033e21d454789eb0b160c6c0bf431180ae1c7a11ec3b5112504d60a287f1085a224c0f9894d047a0b3424d8499091a190c15f879910a221d400c89ad026a0ec42dd8a8f0b65092e504889283630aec3f8414b86822e0c12585b4828b208c04c8145084606c40a5880a8363221c04c87b908721e645048893062219343f882bb01321ee44fc8cc317ae274c18d865103620bb221cc7f1057624d44fc849d03d6330c428803101e2008c33a44239046051404c87b9084622fc40544238f961fc2188c3f7112905163f88d2b10461fc43b884390f32051418881eb1126216c4fc880a828b208c04c87b9030629bc04c83190fe2051415d88950cd219344a581cf0c8e16b43e588350bd105164118099154a1ee204cc1330846208c3f88d2b01322bac0a2880b0f9610ba211c4230fe105560aa8c52876b225417dca31132905163f881450f3204cc3b88099061e2bac46683b51129051617d8823034a10ec449830d0e620d9c0a2816d011d10ee3f882fb1046333c1828031120610be51888ae85f720fc3b887f1199e00c4217843905f60a8440542fb885e1fc46678031087607cc661888705f6251c44a443b93f21fc221cc49b087110be21787f0887324ac3f8442f813234aa067c2b90246035c22880ce885b0c1c4738cc31031108e1828d2a84af095c0184417816e1fda10ac65d16be19e433d859d099a08521f8c77d01ce1ec21f5c31d12e50fa60d986d900610f864fb80ab08cd0f6e303850e87a70c1c4738b5b10310f3e0c98784877f0c4401843bb90120d921dcc2b10c610d4e276851e85f3055417c40a7814e1e620bcc44106de2132053c0a70f3a05e43c28781135e) (ReplayFast.packedGroup 6 0x26bc08f88550d0216ec22b84231236123409f87ed0fc6160c3a2805f01921f6c18d80b5054e24c411240ed85720adc01586ac8193198c25182350d2a134c3af812105fa03b417f82b90a8a08dc36440b580e619b408f8855016a032422b805f0fb5032605a87dd023e215409880730cda0fcc06481f70b76126422b88ab016a040467683230cc632641ab84d3097e048417f82fd048a29b43f6410180e622ac0808131027e05740b882f4827f126c22b83f301a204fc278875e82e304c4039810109320eb41f980c906360d640bb83c904260b5430781af11e90576080813109320eb43218208827f126c07f80090481030e3f180c30fd904c648d807282030404246807309da19b422d84bf0a3e04fc342410180e619b45c280b580e622ac05a84ed0cda116c25f8aa307e6040424683528203058c0b840b5816a01cc33686810b762a8c008811f11560ebc42a8101154a207a080c855154a115c336881b102a160c0e687f7106607644fc40b580e6029c22b89c480e70574039824d01921a0431d863d03aa0a140f4817703fa085c08080b506be04c205ac0b50d120fd40bc81b702c611a4482839b06f205fc50683b503c608340eb4217849a1a0424d884083fb07540f4824d02f201cc3fd883d02ca0bd20f4c11f049a1a0432a80c9087a01cc29084d303d20f2430c41e9960221520eac24d019210f403981d4820305940cf810083ab0f2431141cd81ce0fac56e41618e9a2044294857d127a1514046c1dd078501ce08f8855039a0f8c2ef843d0d0219540398131011a011c30f82851875023608f88550bbe10f414a861f0bda0c8c349407382ba047c0e683e30bbe1a24340863d02c2067c21e8a0d02fe187c0238087011a01ca0b0c15d023e07341f185df0d0218f421e827702f21a2418988610c3e011c043808d00e631cc246816080e7057408f8465093606dc0394161887a177c08f84250a3605a441e8765036d05760ae88ab02c216042be85d50392213a0b0c8ab054e05742bd88f902c207543118681087a18f40068241162d07562ef8a870b0630ca0aec15d039b1744335868083930a9c40241958a5616fc2a3415d82ba06540d6c3070d1106560ae811f10aa2a0c201843d13962854455842300221fb415388050c46187c3f183c90aba011c13f89c9014e00ac0bc82ed0e8a1f7c3ed817d86660ac41318237035505e631f868082bb177c006815d02fa07141e482a70ed605e445a81b500ca08420bec5df150e16ec4cc81d910322a0a0aec5df09362c5a08fc669023e252c4d7815d09de07120aec11f05ce26740be411f8cd21a042ef811f02ba2c7a08fc15d023e13bc0ca894a82fb1a84307894a823f047c21e815d07c619a456884470d021d7c22b860f0c2e1854350816d012609f45f08240823f0574334811f0d3e1a8431b860102fa024c2908163142a12fc1f1417d8a4219a408f869f0d42180432681cd016a02bc4a5860d05e505c6413812c823f126c4a58171010e19a40e6815d0bbe07dc1f1811f033619a445b868504a2115c0ea8a0c82e3057433486850d02126c29085df02ce06dc09f875f07c50576334858e805b190c0168a4682a71f6c17887f2824f0c741c8411d8a4e14a4104411782ae3002083c31b0ea902c632783ad08da02dc05840eb8c9e0ec41098083074e17944d68282818306b400840538f36337c43b40118f72014c1a880110f7603ac3dd86850f762d9466d401180221ed406087bd0f42251c0a580110f6a03043de87a10cc6014c33c89470b76087c184843b04b21e8c1198262818300443da810716820302083c0530f7610fc3d040f38b2e2962055c49901e5004600887bb11561ee2008c7a10022054c4ec40118022045c02987a70f4204d45b7865d115e19ec3dc85c90d521294253819f02b901b6130894080231e8408e87bd015626542dd8a290cae041c08b80530f4e04d43a584a50f7201b434885db002215cc18d85ed0f46161405c8979110a2c5410b8af0815704743de8083020e049c3d081531132191c3d884590156277449987a282a70af415f8c270e65049e4ed87a0823b045c3d08487033e0eb42b087b8822f045c060c0c100a5045e08b87b108aa22f408e87bd0f421e9c3e580770f45047645787b90b76045c3d8817100a6192c22a8397055612f402187a1023a11a41ce873302fa225c2a789f8823b0af461f411796de2d843d3846d022e1eac1d6811d132a19e433e87bd0c4a131c1f6872f0f7215844648863132104762368117075a1eac5b78b610f4e16ec2e487b9096a1bcc08e87a3024e195c26d842b15cd049e3dc846d075a1eac2a080530f7a15842c08c93067610c4007411d80a627743de8561151e1df42c9837c822f11b402981170f461e8408e83f105621ee41708201186904761c9849d12860f8208bc3930f42045c4fc81fd03ce11a208bc1e9185e2b62060c7a10612122a036c05314361a543dd8655135d014e02987bd0392328c06080530f7a08fc2f88117024e05dc3d283cb0f6a04743dc80330f561e9c26981530a3e123424d87b10efa277402884e1031a0e0c036423f822e049c0bb83cb0f6a014c3de80c10f7200cc3d581c90a521a5c4c884d30f62123428f41c98f4a014c19187bc824f1e9402988690f79045e3d280530f7a04741e587b5018214a42be87a70e7a))) (q (q (ReplayFast.packedGroup 6 0x96c444402f81860af415f876f184e20b41ca8419057600ec0f48275005e273c406427582ee060c0a2814884b7216c403402f818607a415f82bd105a22143b78c27072a106415d865d005e00640bf831103120f2433c82790b76096a0f4c03b01860af415f876f0c8a119461382bb055e07a4406831d06b227ac0c8848d10ed07a65a081798ed204b609388068077041406182bd057e1dbc1a8882d07360e543228465184e0aec31f86390ce61a04342803b077e0c4c0bc812d053a16ac1da8175069609d413e8188825b191431f80730ba212841f1837d151a04b43af41798c7e18e41d783ab0b560a741f1807306fa1282061c7f103d2030c0fb8178818707a431f86390fe201cc0c8835906360c7419187db05860b041d5876f021620b46138395018507a63f981e903f6302c3ed41fb8e8a216a0f4c7f307521d143ef831f157a22bc32e867b081a07a45b08c27105a1fb41c0839517421f8c17186b1009e2fe20f4c6450fe6197433d8465115e10342dd83a906462af418f831b00361d143ef863f0c72190c24c848d0fc61fa40f4818316be238c25787f1042a02440fd83ab0fda042c296899083d31fcc32e87df0c7e18e41578c27105a1fb41c081e90fe224dc13843a98c8a0abc4e98359118a05dc6138465105a126420c8011024229ca17ac053063a2092138c10b075509a61a0836a847307cc18282d0829f00ec3f9803b0fe201cc647807318e630b40c9403b8076053c11c8268838718fc31e81c284d30c4c13489010d0d09a618987ef08d220d457a839e81eb263c29a857914aa2c3c28883a90ac603d211cc03b064606c645d820c829f00ec106832306a20d64462817713a20f3a08cc313059503460a281b08157123c0fe811908cd00ee01d8c3a814310640a4403b864602ac42988890eea0d64050803b04e2203417a814f08e612ec37086e71856098c42e82690406169c689823880772224055835902ee214c3cd88c503060fd40cf846910ee1064008814901a20514029803b11e62032055c0ab07e221a216bc9371446171c01040ab8156127449a89d105ae05dc65f40ab8f360c8c64c8359118a134c449817701550fd60e78455101a0ca402943f182ee060c4e8879a878b093440643c183ae0cdc1da40bd817a1f9a1b0c1d7066e0332193cc75075d0a06140804705e6017419240c181820c141b64325868a0d0c04943038b2e110447d42978c4208c4223806484e70f241098228835f202419e8361088e011c310415b861e0d041d7401786aa18ec19d8339002e056a01ac035002a30020b9cb390d0617445914035879200541aa867f02160eac1838157068a1bec1a1809311560d0430d84130c4217440598b23060608c401a89b082d70f041e289a480bf05cc0b54015802a01cc02f81ad891e0c9a02fc0151106017c183827300e5040614b810080bf005459c807318461a24342888f0bbe18ec31e8463002e123c6248b0304122a6200ac05f1672017c54281ad0bbe174400b8015001a0c941e482a7041206bc3b583f506c906b602f81ad1509017e183805f038a0fc2035c5c7099201ac1c1840e87e3198c1e482a70c3617b442e869307e21f6a200c2a7034a0db21fac167069d02b6056844881930dbc52c405f8cda115c02f87db08461a042dd88ab0fda1d143f182e301920fc618d83ed854e1d521e5c10b0e910bfe22a848d066e075c17f8828864f0c9c40e817312360f2a1f5c5ed072d07ae0f081eb0ea50f960a28c9687c327ac40d4291907a2dc2125c24b05210cae2f6832b02150f761b8809284ab042c30c4133826628320ddc13304a906e609981b8836f04cc0dd4143826606da03cc13300f104be099812e825b04cc0964011828600420a3c147002105160a28010862b0c540084197832e00420ccc199002101c60388010835306a400841a3834600420d2c1a500210c4e1898010861b0c340084305860a0042095c12b00210d36345834c869f1a2c1a743cb8d1613fa023c68b008d0f0e3458500876b1a6c42a43af8d3e21521d5c69d10a90e5e3508854872313dc42a4345868a21521a1c34310a90d1e1a3885486930d2442a437d89f221521a0c34110a90dc6300885486bb17e442a410b821621521abc69910a90d562008854867719c442a43398cde215219bc64b10a90c3e326885485ff123c46f40e5965a0392014c52900510bd619c8cb481c3001c24f40cf81c2033a01dc28900750b9e00384aa82bb19940ae42b986e21ffa042c16501090ade2c983548553116441341d182960742079c2a901e50a562c983e484230f24108427b8ff609ea141c17f08e109de154899a84af001c604403186fe00c2128c65314d5093615d8650848b0834412419b83360042120c4ef10a903ee32980fb09ea121210dc2bb162a086c177423f887a2f3a10fc3f50aa5085e2ef8018841b01cc00c40e381c612641c984410b222eac4d080170aa619044d941fd891e11541b7881d0756120c26980dd0a1e04342188a4883d32e8433d86790b86150c5ef86a883af13cc42a41d58c7e27ca0e8c1350532095a0d8c465164e06c20e6c63f059d05260a48010835f0a5c1b2817188de09f416a415d8b7e301209fc80906c2111c311413181f2128208fc30f0532074412b410188de186a05ac871114a201a039c073075e01cc455866d016a) (ReplayFast.packedGroup 6 0x2945a78254823b060c08287db13a60d7c18d82650032017c0a187e900320c3c3ef87e3075a0cac08e83ab0c7608544c8820880db00ec5a08003055a00bc01d82a90fbe22bc2dd85bd0032125c12a87e305c6010c1b087e9074601b2157c2ad020a0abc0cf82f4855f0ab4001803b168207ec18e89d283f700bc15481fa855b0abc15f87830f360ab422f8780857f0abc39c879b10b6000a157c00302820dec3f981fb00050aa60a283688543042c18b428f90b61e0a001c20d00050a361b88018839b0c3c14740038076000c081cb411049000e00187dd029600ec08187851046017c4fc87f7039a050c40a41cd87660eb440d832b01ce0ac44f5828d0251040e24d8b270599000e3ee814b01a2051424d848d13f20b3c00181cd0f0a206c3fb82af0c72145408189ea851f083c15f428d863608041cb8ac90e91097e10983ca84ab042c23a42498cba07541ac8679064216f45af86b0847b0cec19c83e28287126422081430a35075626686ea838f0d240494143806611040b48143048202a40e3835d07c6223c11e841c80bf075c17f8455091a269c0ea83e30676017c28f88e50285075619c835d0781071e12582a307c5029e053879a834b0c4c34240c986de0324209811282f30d04003830f034222d4107893105da0754161815b03ae03fa0b6c0e713d60e8c4408b4282ab0a9c1e4823e807700ec3f640d58406071a05ac66d0d0100ee06a80b5111200ec48a881e81ab02d4444803b103e18fc4d740b5816a221a05bc2a7018102d605a8795028200ec40f80d5060a02da06ac9c7016a1e5406a803b103e282406dc305034a0d9c1b683450df5035601d881f01b60c9406a82ab0181036e01d881f054e272206ac03b103e06cc1f48325068a0aac22386a301aa125417380790836187c050c3570a41000e068837309320282000c0010006036a094c0e705c102d601d881f016e04d4217812902da00ec40f82a702aa0f240bc80b5047f042c3108413088e044a05ac2d3060202d20bcc2d30076207c1818533016a042a0aac03b103e04a40b680b7026a055415882d3109e33b4021817910e202d407389eb0746086e18d84791686081e26983ea82f3123422a888d06c1055601d881f054e19cc1818597039216ac1218c6d047e11aa094c80702f205b405b8207025209346768499039e1192094c57b0076207c10d812902a9086e01d881f067e20241b181350ce604fc22382430a42067c1e14207900e00ec40f8305026a20dc51484c5132a221c2dd877b054e2014372884f040e0c6c1b1896d1011081e01d881f054e201c15d824d06d608940da825f1262217c06e8871078e0e8c215820716861a3c11a417982da00ec40f8341061e2c5410788b504d20a9c443416d816e00ec40f8a09060904be1a0830f04350446216819903520a3c1dd40f18352024a05bc8e702220b42045c1b5166d00ee05b80f10f2a060c01d89cf100d00ee443816d01e21e54017812f016e00ec1a88bfb039e0c3c598872d08ca239c23482491412128444483d50cfe05e42ff864707fe022a124c88700e606ea10ec64707560d74045416d825e02dc0b681d706fa282444481798cfe1754340416d825e0cdc05b80f10f2a060c0cf8a09111219fc193410386360eba078c12f016e21cc2348465093a126c07888bf100d03c615d8bfb061e27e41cf811107e603c4482810305dd04be0a780b7025e1e54439828d08c904be0a7803b016e20dc3b488e31452133426289d3065a0242096c0fb10f9040e0b6812e816f02dc0bc82490f2a00ec41b87690206049e0c888c5115e2d841af8265064217042e482890d61040e0bc8103049219744fc8111039e00ec41b819f055211a44388403106a10441c7884f110e19ec45785c10d5212942538c990fce0f2412a4103900e05e401d8769024e092205bc179049202dc0968103100d04460f881e30e59040e1668c1503c61cb4078841f022208740818a4484930464444412d80761da409340b782f20b2c18988890c6e00ec41b8769138a02dc18782a1100d02de31b89c502f20b2c189888900761da40968249016e32c41d342bf868e0bb20bcc2bd057e1cb40f882d10626222401d82bb02f100ee0a583110ce61da44fc803a862322241df8460852717b403987f30cae23843f485ed05260c4428f81b30f0201ec160431188de22d428f42938fd217b424c849b0f020b0423788b50a42184c14942c18fc601cc3f9858107462d0c4b48c0301ce1fb418d80e10fb50a4e03987f3088e0a4c32b8a4106d50a4e192836a81471f6c3c080e708f1026e2c08781009e0ef421886da807b0a4c00c87f30e8a1f7c01e87e30b020e8c4dc8c030d2a17b42f785f109a6139405187ed0a5209e404d849b06b21f740d9851e814704143a287df0b260a743ee80a308ba05fc1bf8c80853b2f3447f429392de083213cc4e509c21bb429a85c30e3a0a4a01ec46d009225bc01e801884eb0d0418783aa82270d540858325002e09c2081c113034624a207cc063049227445d888fd093a0594444810308ce2cf41c0825b126e076416640f790a60c6c3cd802f0fe62b0407b8635061e2f2c0a740f797f60bb417789c3041e1f1c4fc87cb01f203dc0ec88890092024c49b8381088a224a12dc2bf14fd01ae219806a83d31d7448e866705f9030e1c8808e8077)) (q (ReplayFast.packedGroup 6 0xec004801396821fca004c67f000200ec2be800b0a52000c00c87e30e8a001c15387db150a284c02e87e90746211c0098637001223544da809306e20e5c4bf839f0036062410080e880130004003800880bb0cdc009c0010cfe284c153800702e6019c004c345064a0d0c1b1805d1062002400981ff0432089a033c67f11aa26d41ee83aa8017002c00c4023800219fc4d7400b807600040318007054e165c03a82f303b20dc4669861a8003000c01180670076002c00087dd00d202fc00c810b07920d5433f808b076a05d441e82a10826112405980870bfe0d2a034c02300760004005800301ee20940118067102a00ec00580010cfe02940998aaf10e6160c2948b550a89019e01d80230016000400180690f0a019c05f801902160d5433f808b01e60ed418d817501260d1c13e87f70aee0ac41f040678046000c01d800b000202fc01187dd003219fc0528067061e0aec0e789f900f207340368277038d019e011800100160ecc034878500061fdc03389ff1035019e01d857d15ae0ac4294818510221d340738cdf165e04a4257810d04de036410184270d4e019c04e809f0dde04ec26184c90716058209dc1850e9a00ec09d850b09620bdc0b082530b8e2e62034c02300160004001803b00d202fe07b882480d3008c005800300a3018c00c89d1093a246c5c98a3900d1008e05f800300a2002c000818b007600640aa816b00460f24085816f0b76171c2e285bf0eea210c4ef8285050e0a2430e88bb0862143c135815f0d6105be011816e82d728244294155803200ec33f838d003219fc005808b063606c208ec85301ef17145f240bf800600ec028800b0002062c08e80bf02aa171407b816a82ab05540b7cbe502d7066c45d415583162f9407bc3b301ed02fe05f8050823b006433f838d0cfe165c1aa810b01160ed4079817501260554148817102d613f2081c5d1032d02fe24e892a80db19fc0f182c7043901a613b81b680c325f417940518002000c01d801900a200dc08e87f280a3002c000801902662a12005c061001601b43ee400b80c201b4001800b0076018400080190cfe1a042dd87810e8a1f7c0c88abd06be0d64143828902de0c6c18e808b0afa00a403486f305ae076c21380bf0d59002e030800b00a203e61898c8c80a31f74005c06100160c4c006c91f05a2239c0f8876e80170064030867f0d0216ec2ef85d1032e0e0407c839f0012002c006845706f600ec16982c500a20b8c2a240f9893a246c44740618002000c01d8019020603e45a0879b005e06443f981a310a6122440681cd00c203de07b835880c30c3c03041a38fe60644011835903370c6c18e83c480c317fc1268061038d0556164829a823b1714178811d07661f6c0aa85290afa224433c867d03ba196c32c84c7034905560aa8780823b0bc43c0819102a61f8c034815481f3000c0818019000200ec01b819b10e603e44298c7f0346008c1d6825f101903e603180f913a2084408e41a38206066c01d80030002006401b887310a631fc01183ad079608044f3419b80762d0400041038002040c01d4037806e054a0cbc9b1105a25ec23440fd8006010c4bb833706fa03f43af4001800200640fb8be2823b068c0cb80928177084c20f81eb0eb1000600180bb023a00043f9814b091227e44064001817604740018191005e00ec00c8a0905521d143ef81fb0fb60554294857d16d60d645d08b61070a2af45c786cf0dc230742cc86b10e4e027423d8001021d055618783c90216084c12382d50c82055462b87e282ab0e843ef87450322160c3a388a306b22e845b08abd1305047605d8003023a0554406845f0fe5055645f83e50fe5047605d80030076066c00c81550376170c2de811d03ae0dec0a5844f13f21ff20ebc18b06be22ec13284cb163a2d8465d828a8377066c5f2811c834b0ae42a2415582aa066e3c0814b0285055645785bd0b860474265818b13be22ec4698bff16c209940af828a82871ce44fc828e823b0f943a2885b06f502ee05d800280e3097403880c3923e2ef416740bb904a1f7450483e4814b1a0c59c8a3881170d5413840799046174451c80bb11b901b633f81a480a3149c29483550c8d000e1068002809f056c061826880230bb45f882ea8007000c02780030022203403c806d0f36022c43b81d700a1022e073808b00a30e5c05280508117134c1c8808f06d61454410407980060044406831b0562055403c82df01ba0bfa03cc3250116047440682b1036a0c6c43b89eb014e29940a18135068a023c19281b506ae144c03c861f0031055600887f2823b0d1404780c10fe5013e0bc804f04d1004608e8003007600641538155002208941b58371072e145428b861f0b7600ec294854507022804231863d0755047608e8003064a050e0da8019088e148208ec03b1682047203cc08f0d460b9c20d8078823b000c192808b06ae09041a281350032111c151824b1505029614688b480db06cc028c36b009f0a9c00c40118af615f411f4003841a000c156802f055e013c3f9880d12ea073400881bb08bd00464ba81cf17f600ec0a284650336067c234849910ee0e0420c839f10a6014400883f3138223ca027c06d055a00ec00182af1682041408e801900be050c0a589f903060d7c4e98265158e1fe440187fd0b0622bc12485bb009e) (ReplayFast.packedGroup 6 0x69c09f400580060004039800505620ccc4f5819f10ed008e00180730002053c12280110046214c00282a7018204144218775007614a4021802b006620345fd8035007e068445a81b5041e24c403280ff044e0764652403f80060a9c039800106d6202419f833d088e00fc1e18520807f00041ff8243008e268a01ac1cf17f60aec039848d0ca6033442f88d709da06d466887c7084a082c0e58ad28067198c158833313d600fc4c0823505fa12cc06f86b48047000c039800108820c0c0e48499048616ac019851b111e068413383c2800b000c0088141014d000e00c8023000603dc01d40038006041400880230002001402d8035002a232c4068bfb110623cc3e3813111ad00d602d8035101a073c15d803b045a0b3201ac001020a0c1c4ba803480b70a9c0c28105000200ec1698b03158e2e7c01a88430cc60ac419989811856098c17e80dd040208dc09084b719a201e41148853079201ac0334035854e0c1c02d4005800604140088001029e008c00287f705762fec0e78035074e093410985ff17ea23d41a68749010e315c03240358e9a20440c28001007614a45158b9f00ba00d440a405d800200ec2be85290cc61d340c283b30b2e017440d84db160e143c43685ed086218642dd80cf079901760e782bb091e0b3423381d9070224f2002c001029e20440118003030a00ec581881b000a07f440a806b00b900160008185173e2c0c002405188aa123c0558b3d03b2030a01fc6630771001601d85290e9a2044000866305620ccc4c082630c6208d406f82370e161b2c0b084b507120012001c011000200fc001879b000e20344398b0318fe21da001c30716e60f4c5e188e703ce000c1bc82d11606119c2488ca6807f00040a78011004600ec4088825079e014440a806b007e01743fb8935074e17fc08a88f280bb176c158826310ba135c0ac86d6807f00ec000806b0e9a2044294803f02fa1fdc65784168047008c008805d060a2ca418286850d120ba40e1405d802200040a78825062601740348a810ef101a6000803b004e2c0c40d83130e9a204408289ff01a620541c084190b06051c0a4816302ee06f404a83330bb62174615876704da03d202ec01100ba01a41e9879a80d3004402e830508010176000814f002203e4412405b8ed60d940b3834f010e06e2008c001007600443f8807302350046000803b128e004201accaf00d601b40008663007612d42dc80ed0c62056438580c50d62048c4ab40118fe2004402e878100d21f6c01d8001029e1f743f98035030a2e7c29487df0e8a198c02d806b195e019c036c5ef02b9019e29484b50b7203b431886cb018a032c084405b8002053c3ee82a70fc6019c2cb81d9046208a4606887d00b6082c404873f06d60b0c0424069807600040a787dd0fe21fcc01a857d002201743c08185173e14a43ef874500d2288c0ca80670b8e00fc19982b1035501a60008b030076053c3ee87f10fe600d4008805d0f0206145cf85290fbe1d140ed81dd0cc6260415880df105d019e01d8001029e1f743f980350afa1f7c511819505ae171c3f2405d8002053c3ee805d000e1f6a02ec0010076053c3ee87f10fe600d42be87df0e8a004433183330562098c0ac8c2b0bb621743b382fd046a169c100856502461e4c3f186c9161d006e4e38000802300ec00880178b8a004e4ca8000802300040a787dd0fe2006c3f940098c8e0cdc250400395c60b2a000c0010006282400840018012004c000814b053204d419a836d064a09ec05480af03a216c408f40138fe6002408b800080230024000800b86120a64008400980160064009800100120d54465810b07920a9c064861b0826188417d8113002e02cc3a1808904620eb40f8889707f9015e0cc80f08027004c3f98023968200ea009c009000200d43f8400b8002002401a8018801300ec009800b001200040018019004603dc02e80571019017615380f7061e0d0415d89c305de07341b581650126019c13b85bb00b9019e5fd87c711ae0f7c250405d87de21f202bc02300de03dc15388430eea061416982b100d216ec2e385bf00ba214c02b802b10ee115403384c316aa24dc0ed824f011a247406b813680cf00ac2df85c7030a26ac015893701aa019a02ec07900ba116466840698afa0a9c07b8529144615140ec838100f2031a033c1850272019c35685ed00d2025421b832500d901e62cb823100b601d612d82cc80df008c07b879a80470c1401182a5011e0c940cc836680db27341cb406985620cc438840678afe0ac4294815d0ad2159c0f483b705b6043202ec5970c36188c1b882f307ae0f442334023860a00461b2801106d9004e000800b0076006433f88b3060e04bc2dd8b73054e1dac1b28325068602bc10c83ef044d00460d48324801700ec0098019000200ec00482a70cfe15f4005830f068209d40ad836b0bda0d740b482e500220df45098a828017002c2dd8be28017000433f803b001215f4294854514260e04153800b0d02071422b80fc801719fc2cb81030c3602d4005401b861a2a12005c35d1505002600c8001000e00ec00d80090016000c06d82a7023a03dc421880d0562253463988770046015e2df83a30a520204464896900de08146324023807603dc01d8a2303b22f9c3e380571256089c248820113c221da00dc0230013)))) (q (q (ReplayFast.packedGroup 6 0x1d2001c00300c200040f98c2f0ec1000e000801901060ec410f80110006042c08982ab01721e2411f40038002006400183b10cae271c33d84cd098a26545b785bb15ce15cc08084d3116a147c24681f3052623fa008c0010032020c1d8821f11a200440858113185e02e2008c00100320ec403b819f016e0a4c14e400584720002001c4430003000400980031022009c000802100250006000814f000a271c008401380360044000800300260b4c00f8029004a19cc20b8caf1046244c00a4029803e006c00982d30022000400183a7082e198c10980bb08da136c1d686910bda1d2441140258002001400889c70049007e00980070035004e00d801100021d6c00183f9002600cc3f9401b8036007c3ee80030026112c412401f8006006c00f8157029a00aa00fc01b000200440028003029a2ee200dc001003e0f3c00d80030fba0efc0a5803f007615f429487dd0006052c00080110fee2c0c40d83bf1046244c01b81f7144600a42a282590466010440a8383008a197c65e4045807615f42948011000a06140008b9f1606000c25a85b90dba01240ef81c1037e18c42b4868d05b9010601d8011000a0614028403f800200443fb8b03103606b400880031046244c0fb83c904ba00fc20a80ac807f000c0fb80010c3a17b442e4037800219cc01b859d10b900de0088005030a00045cf800309aa102414f401f803e000c00d803382ae00ae54280188037000c009802b1049004e002801b0021001600287df00060f92002c0050006000401f8013006e00cc1698003009a0014012803b008a15f429480370002195c01982d3032601045ec8a290076004400081910b8616f426084b516d62c6c37c86d3013a257c077404d88be0dea022c037000200144fa8024806700140018001006600fe3398315029e204a019c01300020014012803b0b8616f401986570022000c01b83e50fb61d14194876717b2166404b8358806f00142dd80030fba244c0a2814b00e100ce0198013800a004c01240338b76006400280250002000c23a83e50bda1f743ed832918050096000814f104900160028003004a009e0a687de804b0014010cbc700010016002800308460062002c03f000a00ca00fc00307f10016001801f000a234200fc3f90e8900160228027003e001401b401f974200ea002c011098e130401d852900022c0c32b85b9096a166437986f5000a012431882b3056a1ab400f8387009a009449b401f807615f4000801116060e9401082d9126e007c0864027808a004401b84c1004d012611d80c5021100160088001031e14140024025804a043a013c0010022009c32b82b110ba260402485a700fa037c579823b0d990126000801110ba30ac2ed826d0869011601f8003008a0fe43c040458002000c00883f9008a2c0c63987e8808b000c1848776807f000c1848110806f28a40004017802e203201aca2911c60982008c011093600d401b892b06b600fc000865706f61fa4194803c807f00041bd87df0f9d00de008849b006e24ac3ee4011806a000401b8003003205fc1e780110766110424c8597008a00fc02c804900a60f3c3f487db06520262024c0010006012202cc001103622943fb403f8b2e126422083b300020f3c001817f0a6600fc024c04900a72a940684049800200ec2be85290cae1f6c5848329180617b42f7861d0b7619dc2a28029094a102c15c403f800200ec299852908da126400187f70fba034432b8333056200fa022c0190022165c24c8441000200dc001817f006a0b4c029804908be1fa43ef804513e9012600c8035006e004402982d30b2e1264220800302fe204440d804508fa1f72022c0010cae00ec294857d00920f641c089370a8a16ec2de85c30c3a17b460185690d2206fc27080450279014e24c800308aa014c0a5812c80a7126422080010fba014c02c8c988023000401b83cf006a000c02e8061002200bc031c06305510046008800080b7205440d87f707462644073805a80c72a94008c0110fed018617887da80bb000401b8035000600640bf805d0926084c0308063075a1d242f681071805018e246842506a60f8a030c019006a00dc000805d000611f40bb805280bb067c01d857d000214a41e780410006117c01d857d0a52000432b87e900a61f743ef818d17b232645d0827880a721a43ee4037803200d401b8003000205fc0d9836b0636126c32b88b10a3d00fe318815105fa1a5409181250d8d00de00c8001006a195c01b8499060628fc03d4037806a006400183f90f02000401d800307f21f8c3ef874502fe195c02983e7006e0c240ea8679174216ec01f87e907462784160842b0bda09b404d86ec807f010c000848d08aa194c24080fb09a61a4434a85ed063600fa029c00307f2014c3ed405b88f21a3c5b140538002014c45287e880a70c04000403f9346145c1b5403787ce05fc1e483ed04e607b409f4035803200040a7824500e600ce001802b87f21fca00ec251184a2e0200ac00300020074003880d0ffa005421c80630b2e018200ec0010076000c41288150fee105c0fb80630b2e136c0e9801d045e17b42be820104421a42011c0370fb9005e199830100a500464528301103500163598a1a800700ec00b8019000601cc000814f048a004401183c91196001440682bb07ce2fec0e786510f8e) (q (ReplayFast.packedGroup 5 0x3c00280070076006400d801f013e014c153806f003a0a5c016809c803b024c001400f8006001c000c07b0036006400f8085000200fc1bc82bd059900164e38005000d002e5a28002800f001c007800b0366007c00c8a2500230a9c192844701421882007c0030032001c005803b0fc61e042c0801f054e0264008804f0fb6003c3f483a301ce2d8c0518b430636081a007c0030076010c1b0400b800e002c0078019000601cc3f982a70cae272418d803c801f002c00c8007003e003c001803b0fc61e043ed83a316c6028c34782c0801f00ec04b83e7000606bc020813e8017001c0cf87e8800f02b400580070016007400c80030076007c153800f06160dc40ce400f800600ec00f82a706d60c2c1ae8280801701240058019003a0d0401d801f054e0dac12b80568017002c00e87f30fb6000c3f8803b0fc616043c087450fbe22bc1588ad716c22dbc2dd85c90b32003c38d8727086205b41ed818f0d620cbc10282dc8017002c024ca090fe5002e005801d815a0072012c02503c200a200ec09b0006007c00c82a700f200ec02187f30fc632bc3f4801d0e7e0154024864310bd026e05687f30cae281c3ed87df00ed005600a80d280a3022c3438051042e31c2027c179009d024e13f804681030054235407d840230aa01dc093002a01f4234803b03cd01d602687f08007000c055808102160062001c0ab0136000c42187df132a16ec41f801b00e9026e045809a815702ac00180ad1085000e00180ad809a0062055c0ab0ff20ddc1ba8926815719cc001401f803e0062009c1e70676246c1fd84a102560df425f40038026000a000c74f000102a60718000805b00b400040a5984e0002007c00f0001027e51b8000813b230c000409b81d6000204cc4ad0001025e0708000812b07bc000403180620002049c1e50001023e4a28000811b0604000408b89f60002044c8670001021615b80008107345c00040818842000203fc295000101f60fc800080f701fc00040798a46000203ac573000101c63e5800080df256c000406d8506000202ac055000101ae22e800080d3114c0004067946a000202ec97900010166622800080a730d40004051954e0002026c8ab000101264d68000808b0c6400040418b9e000201fc557000100ee0fa8000806f1534000403387320002015c39d000100a62aa8000804f156c00040258a6e0002010c37f0001007e2c98000803707cc000401587260002001c0030fe6005400d87f10002042c210401b93ea1f7200ac00300020e9c17c80b08027000404183b1135a07cc03f894d02f5004619d83391505000e00187f30002020c1d889ad03e6) (ReplayFast.packedGroup 4 0x1c400b4029800a001c03f801f003600a41e7801d006228a44ca8b6f0b7617240138059094601c401c818313a60d7c5638329065a1fe40484039978e1aa2018c005079e00a4017801d0152001c22f80628053001400e8073104a02a400383cf003e000c002801b132a16ec014852700e2067c02d401d800a001c1e7801d007a00e41fb8030807301c401c880c807b001400e8035809a2092018c08b0626020a00ec005079e001c0188191158e00740388bc7030d00c600389c7000a204403880770fed001e003804d0fe5001e0028003079e00f405487e30b02195c0038031005a2f643ef874516de19e42e4819f0fd20e8c01a82890dda0392018c003003e02a43f18581008600840358031012a05fc0128381005600a41bc852704461fa4650822b119100f600e802d0fbe1d140c3402d800a1f7200ec003003e0084036806b012a05fc0348033013e186c2248087008d001e00387f3013601ca007c00501190036001806b00960112003c061000b001c038800f000a00740068018803b000c00280070076006400f8053054e0c2c1b8894d0431004600185810746337c073821a801b001c01d801b003e0a9c037800d044a021c032802d059900360068363002100360068006800b001400e800710160224406401d800e006403e8052800b))) (q (q (ReplayFast.packedGroup 3 0x8f41d583af074617b4269800a801b000c0068011000e1f7c3f880a916de010c3f183610b021fa41d182610cf619f4313865b0b9202f2008c0210f02003400787df0e8a049a006c0050022005c00387f101521f8c02f800d0fd1005e00b802180ea1fca00bca090023000c00880810fc6001c02183610fd21fc4006c0030b020032008c7f10042001c00f809500d601a40338025002d003e001800510461e14003800f0152010c40a8361103600443fb80710fb9003e00780051046282401a400f800a208c0078825003e00b403f801b011e30bc00ec00700ba009c00bc02b00260162003c019003a02a403980070052) (ReplayFast.packedGroup 2 0xb32003c00b000e0024008879b0626046402880a5002a247c009401180120036005800f0036050a004c00f005e006401d80c7000e00cc11e800b0036007c03f801d07c600dc22b80091235002e3c0800500060084006800f0ce6004400388e302a60a1418787f1003e02a44e987e300be026418d85810fd2)) (q (ReplayFast.packedGroup 1 0x1fc402687f3000a00060018001000d001600280070ce6008a003c009000e003405340078012001c3cd804d0f31001e50480068013003c005801b005e) (ReplayFast.packedGroup 0 0x2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2467866 : (runProg 6 (evenMask 217) (s2467866,get4 s2467866 0) p2467866).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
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
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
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
  intro h26 h28 h29 h30 h44 h56 h58 h59 h60 h64 h74 h84 h92 h93 h106 h110 h122 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u150 := (R Z3528 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2467866 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4040,(R u1 Z6 1),(R u1 Z6 1)⟩,Z917,(R u101 (R Z1904 u69 69) 101),Z2841⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4151,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u71 Z1175 71),Z2217,(R (R (R Z3205 u110 110) u122 122) u128 128)⟩,⟨Z544,(R (R u29 Z1473 29) u157 157),Z2434,Z3666⟩,⟨Z769,Z1712,(R u60 Z2655 60),(R Z3942 u26 26)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4074,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u84 Z1002 84),(R u37 (R u7 Z1962 7) 37),(R Z2910 u128 128)⟩,⟨(R u7 Z342 7),Z1223,(R Z2274 u124 124),(R Z3261 u128 128)⟩,⟨Z599,(R u29 Z1556 29),(R (R Z2485 u110 110) u128 128),Z3757⟩,⟨Z794,Z1765,(R u37 Z2710 37),(R Z3962 u26 26)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4096 u56 56),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R Z1075 u69 69) u93 93),Z2054,(R u121 Z2942 121)⟩,⟨(R u1 Z392 1),(R u121 Z1276 121),Z2332,Z3373⟩,⟨Z686,Z1586,Z2541,Z3901⟩,⟨(R u1 Z819 1),Z1845,Z2762,Z4000⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4123,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u7 Z1132 7),(R u106 Z2145 106),(R u57 Z3117 57)⟩,⟨Z497,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2394,Z3501⟩,⟨(R Z728 u143 143),Z1634,Z2604,Z3923⟩,⟨(R u84 Z891 84),Z1869,Z2794,(R Z4021 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4045,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z940 u20 20),(R u37 Z1908 37),Z2856⟩,⟨⟨(R u71 Z327 71),Z4156,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1196,Z2221,(R (R (R Z3210 u110 110) u122 122) u128 128)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1540,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3690⟩,⟨Z773,Z1731,(R u84 Z2677 84),Z3947⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4080,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R u84 Z1018 84) u92 92),(R u101 (R u71 Z1988 71) 101),(R u57 Z2925 57)⟩,⟨(R u71 Z362 71),(R u84 Z1227 84),(R u37 Z2284 37),Z3318⟩,⟨Z626,Z1560,(R u57 Z2490 57),Z3821⟩,⟨Z798,Z1791,(R Z2722 u181 181),Z3967⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4102,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1080,Z2059,(R u121 Z3036 121)⟩,⟨(R u1 Z401 1),(R (R Z1336 u92 92) u122 122),Z2344,Z3386⟩,⟨(R (R Z704 u74 74) u110 110),Z1598,(R (R Z2565 u58 58) u178 178),Z3905⟩,⟨(R u65 Z840 65),Z1852,Z2773,Z4005⟩⟩,⟨⟨⟨Z264,Z4129,Z264,Z264⟩,(R u7 Z1145 7),(R (R (R u106 (R Z2168 u74 74) 106) u110 110) u122 122),(R u121 Z3132 121)⟩,⟨Z509,Z1384,Z2406,Z3545⟩,⟨(R u71 Z740 71),(R Z1656 u128 128),(R (R Z2616 u59 59) u179 179),Z3927⟩,⟨Z899,(R u37 Z1880 37),Z2802,(R Z4026 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4065,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u84 Z950 84),(R u101 Z1932 101),Z2892⟩,⟨⟨(R u71 Z332 71),Z4161,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1212,(R u106 Z2253 106),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z577,Z1544,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3704⟩,⟨Z777,Z1750,Z2685,Z3952⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4088,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R u84 Z1022 84) u92 92),Z2011,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u71 Z366 71),(R u57 (R u29 Z1248 29) 57),(R u37 Z2291 37),Z3323⟩,⟨(R (R Z651 u69 69) u93 93),(R u29 Z1565 29),(R u57 Z2503 57),Z3825⟩,⟨Z802,Z1817,(R u101 Z2736 101),Z3972⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4110 u56 56),(R Z162 u20 20),(R Z162 u20 20)⟩,(R (R Z1098 u30 30) u150 150),(R u57 Z2080 57),(R u121 Z3040 121)⟩,⟨(R u65 Z424 65),(R (R (R Z1340 u74 74) u92 92) u122 122),(R Z2354 u42 42),Z3417⟩,⟨(R u7 Z713 7),Z1606,Z2583,Z3911⟩,⟨(R u65 Z849 65),Z1857,Z2781,Z4011⟩⟩,⟨⟨⟨Z290,Z4141,Z290,Z290⟩,(R u71 Z1158 71),Z2183,(R u121 Z3143 121)⟩,⟨Z522,(R Z1391 u92 92),Z2412,Z3633⟩,⟨(R u71 Z748 71),(R u37 (R u1 Z1666 1) 37),Z2642,(R Z3931 u56 56)⟩,⟨(R u84 Z904 84),(R u101 Z1890 101),Z2824,(R (R Z4030 u26 26) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4069,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z969,(R u101 Z1938 101),(R Z2906 u128 128)⟩,⟨(R u7 Z338 7),(R u84 Z1219 84),(R u106 Z2260 106),Z3257⟩,⟨(R (R Z595 u74 74) u92 92),(R Z1550 u93 93),Z2479,Z3746⟩,⟨Z787,(R u106 Z1755 106),(R Z2694 u124 124),(R Z3956 u56 56)⟩⟩,⟨⟨⟨Z88,Z4092,Z88,Z88⟩,(R Z1046 u5 5),(R Z2035 u56 56),(R u121 Z2938 121)⟩,⟨(R u71 Z370 71),(R u57 (R u29 Z1254 29) 57),(R u101 Z2317 101),Z3351⟩,⟨(R (R Z675 u30 30) u142 142),Z1571,(R u121 Z2525 121),Z3895⟩,⟨Z806,(R (R Z1839 u44 44) u164 164),Z2748,(R Z3976 u56 56)⟩⟩,⟨⟨⟨Z182,Z4118,Z182,Z182⟩,Z1124,(R u121 (R u106 Z2100 106) 121),(R u57 Z3110 57)⟩,⟨Z451,Z1355,Z2386,Z3449⟩,⟨(R u7 Z720 7),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z2592 u122 122),Z3916⟩,⟨Z864,Z1865,Z2790,Z4016⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4146,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u71 Z1167 71),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z535,(R (R (R u29 Z1468 29) u30 30) u157 157),Z2420,Z3651⟩,⟨Z761,(R u101 (R u65 Z1692 65) 101),Z2646,Z3937⟩,⟨Z908,(R u101 Z1896 101),Z2834,Z4036⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4042,(R u1 Z15 1),(R u1 Z15 1)⟩,Z932,Z1905,Z2843⟩,⟨⟨(R u71 Z319 71),Z4152,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1177,Z2218,(R (R Z3206 u122 122) u128 128)⟩,⟨Z545,Z1537,Z2435,Z3668⟩,⟨Z770,Z1724,(R u60 Z2661 60),Z3943⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4075 u56 56),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u84 Z1008 84),(R u37 (R u7 Z1971 7) 37),(R Z2911 u128 128)⟩,⟨(R u7 Z343 7),Z1224,Z2276,(R Z3262 u128 128)⟩,⟨(R u29 Z605 29),(R u29 Z1557 29),(R Z2486 u128 128),Z3816⟩,⟨Z795,Z1773,(R u37 Z2712 37),Z3963⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4099,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1076,Z2055,(R u121 Z2943 121)⟩,⟨(R u1 Z395 1),(R u121 Z1277 121),Z2333,Z3382⟩,⟨(R (R Z700 u74 74) u110 110),Z1588,Z2548,Z3902⟩,⟨(R u1 Z823 1),Z1846,Z2770,Z4002⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4124 u56 56),(R u84 Z187 84),(R u84 Z187 84)⟩,(R u7 Z1135 7),(R (R (R u106 Z2164 106) u110 110) u122 122),(R u57 (R u29 Z3118 29) 57)⟩,⟨Z499,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2395,Z3505⟩,⟨(R u71 Z733 71),Z1635,Z2606,Z3924⟩,⟨(R u84 Z892 84),Z1870,Z2795,(R Z4022 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4046 u56 56),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u84 Z945 84),(R u37 Z1910 37),Z2858⟩,⟨⟨(R u71 Z328 71),Z4157,(R u71 Z328 71),(R u71 Z328 71)⟩,(R (R Z1205 u20 20) u56 56),Z2222,Z3211⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1541,(R (R Z2457 u44 44) u176 176),Z3699⟩,⟨Z774,(R Z1734 u42 42),Z2679,Z3948⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4082,(R Z61 u130 130),(R Z61 u130 130)⟩,(R u84 Z1019 84),(R u101 (R u71 Z1997 71) 101),(R u57 Z2926 57)⟩,⟨(R u71 Z363 71),Z1228,(R u37 Z2285 37),Z3319⟩,⟨Z632,Z1562,(R u57 Z2493 57),Z3822⟩,⟨Z799,Z1799,(R u101 Z2729 101),Z3968⟩⟩,⟨⟨⟨Z141,Z4103,Z141,Z141⟩,Z1088,Z2061,(R u121 Z3037 121)⟩,⟨(R u1 Z402 1),(R (R (R Z1337 u74 74) u92 92) u122 122),Z2345,Z3388⟩,⟨Z705,(R Z1600 u93 93),(R (R Z2567 u58 58) u178 178),Z3906⟩,⟨(R u65 Z843 65),Z1853,(R Z2776 u56 56),Z4007⟩⟩,⟨⟨⟨Z267,Z4130,Z267,Z267⟩,(R u7 Z1146 7),(R (R (R u106 (R Z2169 u74 74) 106) u110 110) u122 122),(R u121 Z3136 121)⟩,⟨Z512,(R Z1388 u92 92),Z2408,Z3551⟩,⟨(R u71 Z742 71),(R (R Z1657 u92 92) u128 128),(R (R Z2618 u59 59) u179 179),Z3928⟩,⟨(R u84 Z901 84),(R u37 Z1885 37),Z2804,(R Z4027 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4066,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u84 Z952 84),(R u101 Z1934 101),Z2895⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4163 u56 56),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u84 Z1213 84),Z2254,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z579,Z1545,Z2466,Z3706⟩,⟨Z778,(R u106 Z1752 106),(R u84 Z2686 84),Z3953⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4089,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1023,Z2022,(R u121 Z2935 121)⟩,⟨(R u71 Z367 71),(R u57 Z1250 57),(R u37 Z2294 37),Z3324⟩,⟨Z652,(R u29 Z1566 29),(R u121 Z2516 121),Z3854⟩,⟨Z803,Z1818,(R u101 Z2738 101),Z3973⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4112,(R Z164 u20 20),(R Z164 u20 20)⟩,(R (R Z1100 u30 30) u150 150),(R Z2086 u42 42),(R u121 Z3041 121)⟩,⟨(R u65 Z430 65),Z1341,Z2382,Z3425⟩,⟨(R u7 Z714 7),Z1614,(R Z2588 u122 122),Z3912⟩,⟨(R u65 Z851 65),Z1858,Z2783,Z4012⟩⟩,⟨⟨⟨Z293,Z4142,Z293,Z293⟩,(R u71 Z1161 71),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3158⟩,⟨Z525,(R Z1392 u92 92),Z2414,Z3635⟩,⟨(R u71 Z749 71),(R u37 (R u1 Z1672 1) 37),Z2643,(R Z3932 u56 56)⟩,⟨(R u84 Z905 84),(R u101 Z1891 101),(R Z2829 u56 56),(R Z4032 u26 26)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4071,Z35,Z35⟩,(R u84 Z997 84),(R u101 Z1941 101),(R Z2907 u128 128)⟩,⟨(R u7 Z339 7),(R u84 Z1220 84),(R u106 Z2262 106),(R Z3258 u128 128)⟩,⟨(R (R Z596 u74 74) u92 92),Z1553,(R (R Z2482 u110 110) u128 128),Z3752⟩,⟨Z788,(R u106 Z1756 106),Z2700,Z3958⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4093,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1050,Z2049,(R u121 Z2939 121)⟩,⟨Z386,(R u121 Z1265 121),(R u101 Z2320 101),Z3352⟩,⟨(R (R Z676 u30 30) u142 142),Z1572,(R u121 Z2529 121),Z3896⟩,⟨Z808,(R (R Z1842 u44 44) u164 164),Z2753,Z3978⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4120,(R u84 Z183 84),(R u84 Z183 84)⟩,Z1125,(R u121 Z2102 121),(R u57 Z3111 57)⟩,⟨(R (R Z465 u26 26) u42 42),Z1358,Z2388,Z3469⟩,⟨(R u7 Z722 7),(R (R (R Z1630 u30 30) u64 64) u160 160),(R Z2593 u122 122),Z3918⟩,⟨Z871,Z1866,Z2791,(R Z4017 u26 26)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4147,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u71 Z1169 71),Z2201,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z538,(R (R (R u29 Z1469 29) u30 30) u157 157),Z2427,Z3661⟩,⟨Z764,(R u101 (R u65 Z1698 65) 101),Z2647,Z3938⟩,⟨Z909,(R u101 Z1898 101),Z2836,Z4037⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4043,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z935,(R u37 Z1906 37),Z2850⟩,⟨⟨(R u71 Z320 71),Z4153,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1182,Z2219,(R (R (R Z3207 u110 110) u122 122) u128 128)⟩,⟨Z546,Z1538,Z2439,Z3670⟩,⟨Z771,Z1725,Z2674,Z3945⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4077,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u84 Z1009 84),(R u37 (R u7 Z1973 7) 37),(R u57 Z2923 57)⟩,⟨(R u7 Z344 7),(R u84 Z1225 84),(R u37 Z2278 37),Z3263⟩,⟨(R u29 Z609 29),Z1558,(R (R Z2487 u110 110) u128 128),Z3818⟩,⟨Z796,Z1787,(R u37 Z2714 37),Z3965⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4100,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1077,Z2056,(R u121 Z2944 121)⟩,⟨(R u1 Z396 1),(R Z1282 u93 93),Z2339,Z3384⟩,⟨(R (R Z701 u74 74) u110 110),Z1589,(R (R Z2562 u58 58) u178 178),(R Z3903 u26 26)⟩,⟨(R u1 Z825 1),Z1849,Z2771,Z4003⟩⟩,⟨⟨⟨Z189,(R Z4125 u56 56),Z189,Z189⟩,(R u7 Z1137 7),(R (R (R u106 (R Z2166 u74 74) 106) u110 110) u122 122),(R u57 (R u29 Z3123 29) 57)⟩,⟨Z500,Z1378,Z2401,Z3506⟩,⟨(R u71 Z736 71),(R (R Z1654 u92 92) u128 128),Z2613,Z3925⟩,⟨(R u84 Z894 84),(R u37 Z1873 37),Z2796,(R Z4023 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4048,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u84 Z947 84),(R u37 Z1913 37),Z2886⟩,⟨⟨(R u71 Z330 71),(R Z4158 u56 56),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u84 Z1209 84),(R u106 Z2250 106),Z3226⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1542,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3701⟩,⟨Z775,(R Z1737 u42 42),(R u84 Z2680 84),Z3949⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4083,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R u84 Z1020 84) u92 92),(R u101 (R u71 Z1999 71) 101),(R u57 Z2927 57)⟩,⟨(R u71 Z364 71),Z1232,(R u37 Z2287 37),Z3321⟩,⟨(R (R Z646 u69 69) u93 93),Z1563,(R u57 Z2497 57),Z3823⟩,⟨Z800,Z1813,(R u101 Z2732 101),Z3969⟩⟩,⟨⟨⟨Z156,Z4107,Z156,Z156⟩,Z1089,Z2064,(R u121 Z3038 121)⟩,⟨(R u1 Z405 1),(R (R (R Z1338 u74 74) u92 92) u122 122),Z2349,Z3390⟩,⟨(R u7 Z707 7),(R Z1603 u93 93),Z2573,Z3909⟩,⟨(R u65 Z845 65),Z1855,(R Z2777 u56 56),Z4009⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4131,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u7 Z1148 7),Z2170,(R u121 Z3137 121)⟩,⟨Z514,(R Z1389 u92 92),Z2409,Z3613⟩,⟨(R u71 Z745 71),(R (R Z1658 u92 92) u128 128),(R (R Z2619 u59 59) u179 179),Z3929⟩,⟨(R u84 Z902 84),(R u37 (R Z1888 u5 5) 37),Z2806,(R Z4028 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4067,(R u65 Z32 65),(R u65 Z32 65)⟩,Z958,(R u101 Z1935 101),Z2897⟩,⟨⟨Z334,(R Z4164 u56 56),Z334,Z334⟩,(R u84 Z1215 84),Z2256,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z581,Z1546,Z2468,Z3743⟩,⟨Z780,(R u106 Z1753 106),(R u84 Z2689 84),Z3954⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4090,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u29 Z1028 29),Z2026,(R u121 Z2936 121)⟩,⟨(R u71 Z368 71),(R u57 Z1251 57),(R u101 Z2313 101),Z3327⟩,⟨Z653,(R u29 Z1568 29),(R u121 Z2519 121),Z3866⟩,⟨Z804,Z1819,(R u101 Z2740 101),Z3974⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4113,(R u84 Z179 84),(R u84 Z179 84)⟩,Z1120,(R u121 (R u106 Z2093 106) 121),Z3105⟩,⟨(R Z436 u74 74),Z1352,Z2383,Z3427⟩,⟨(R u7 Z716 7),(R (R (R Z1627 u28 28) u30 30) u160 160),(R Z2589 u122 122),Z3913⟩,⟨(R u65 Z853 65),Z1859,Z2784,(R Z4013 u56 56)⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z4143 u56 56),(R Z295 u69 69),(R Z295 u69 69)⟩,(R u71 Z1163 71),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3166⟩,⟨Z529,Z1393,Z2415,Z3645⟩,⟨(R u71 Z751 71),(R u37 (R u1 Z1677 1) 37),Z2644,Z3935⟩,⟨(R u84 Z906 84),(R u101 Z1892 101),(R Z2830 u56 56),(R Z4033 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4072,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u84 Z999 84),(R Z1957 u110 110),Z2908⟩,⟨(R u7 Z340 7),(R u84 Z1221 84),(R u106 Z2264 106),(R Z3259 u128 128)⟩,⟨(R Z597 u92 92),(R u29 Z1554 29),(R Z2483 u110 110),Z3754⟩,⟨Z790,(R u106 Z1758 106),(R u37 Z2703 37),Z3959⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4094,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R Z1070 u69 69) u93 93),Z2051,(R u121 Z2940 121)⟩,⟨Z387,(R u121 Z1270 121),(R u101 Z2322 101),Z3353⟩,⟨(R (R Z678 u30 30) u142 142),Z1584,(R u121 Z2532 121),Z3897⟩,⟨Z809,(R (R Z1843 u44 44) u164 164),Z2758,Z3979⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4121,(R u84 Z184 84),(R u84 Z184 84)⟩,Z1128,(R u121 Z2106 121),(R u57 (R u29 Z3112 29) 57)⟩,⟨Z493,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2389,Z3491⟩,⟨(R u7 Z723 7),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2594,Z3919⟩,⟨Z883,Z1867,Z2792,(R Z4019 u26 26)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4148,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u71 Z1172 71),Z2202,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z540,(R (R (R u29 Z1470 29) u30 30) u157 157),Z2430,Z3663⟩,⟨Z765,(R u101 (R u65 Z1703 65) 101),(R u60 Z2649 60),Z3939⟩,⟨Z910,(R u101 Z1899 101),Z2837,Z4038⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4044,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z938 u20 20),(R u37 Z1907 37),Z2855⟩,⟨⟨(R u71 Z321 71),(R Z4154 u56 56),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1184,Z2220,(R (R Z3209 u110 110) u122 122)⟩,⟨Z551,Z1539,Z2450,Z3689⟩,⟨Z772,Z1728,Z2676,Z3946⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4078,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R u84 Z1017 84) u92 92),(R u37 (R u7 Z1974 7) 37),(R u57 Z2924 57)⟩,⟨(R Z360 u136 136),(R u84 Z1226 84),(R u37 Z2281 37),Z3317⟩,⟨(R Z621 u5 5),Z1559,Z2488,Z3820⟩,⟨Z797,Z1788,(R u37 Z2716 37),Z3966⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4101,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1079,Z2057,(R (R u121 Z2945 121) u122 122)⟩,⟨(R u1 Z398 1),Z1319,Z2343,Z3385⟩,⟨(R (R Z703 u74 74) u110 110),Z1597,(R (R Z2563 u58 58) u178 178),(R Z3904 u26 26)⟩,⟨(R Z833 u145 145),Z1851,Z2772,Z4004⟩⟩,⟨⟨⟨Z261,Z4128,Z261,Z261⟩,(R u7 Z1139 7),(R (R u106 (R Z2167 u74 74) 106) u122 122),(R u57 (R u29 Z3124 29) 57)⟩,⟨Z503,Z1379,Z2404,Z3519⟩,⟨(R u71 Z739 71),(R (R Z1655 u92 92) u128 128),(R (R Z2615 u59 59) u179 179),Z3926⟩,⟨Z895,(R u37 Z1879 37),Z2799,(R Z4024 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4049,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u84 Z948 84),(R Z1931 u166 166),Z2888⟩,⟨⟨(R u71 Z331 71),Z4160,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1210,(R u106 Z2251 106),Z3231⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1543,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3703⟩,⟨Z776,(R u106 Z1749 106),(R u84 Z2683 84),Z3950⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4087,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R u84 Z1021 84) u92 92),(R u101 (R u71 Z2000 71) 101),(R u57 Z2928 57)⟩,⟨(R u71 Z365 71),Z1235,(R u37 Z2290 37),Z3322⟩,⟨(R (R Z649 u69 69) u93 93),(R u29 Z1564 29),(R u57 Z2499 57),Z3824⟩,⟨Z801,Z1814,(R u101 Z2734 101),Z3970⟩⟩,⟨⟨⟨Z159,Z4108,Z159,Z159⟩,Z1095,(R u57 Z2076 57),(R u121 Z3039 121)⟩,⟨(R Z410 u137 137),(R (R Z1339 u74 74) u122 122),(R Z2351 u42 42),Z3415⟩,⟨(R u7 Z710 7),(R Z1605 u93 93),Z2577,Z3910⟩,⟨(R u65 Z847 65),Z1856,Z2780,Z4010⟩⟩,⟨⟨⟨Z284,Z4140,Z284,Z284⟩,(R u7 Z1149 7),Z2181,(R u121 Z3142 121)⟩,⟨Z519,(R Z1390 u92 92),Z2411,Z3632⟩,⟨(R u71 Z746 71),Z1659,Z2641,Z3930⟩,⟨(R u84 Z903 84),(R u101 Z1889 101),Z2817,(R Z4029 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4068,(R u65 Z33 65),(R u65 Z33 65)⟩,Z961,(R u101 Z1937 101),Z2901⟩,⟨⟨(R u7 Z336 7),Z4167,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1217,Z2258,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R (R Z593 u74 74) u92 92),(R Z1547 u93 93),Z2470,Z3745⟩,⟨Z785,Z1754,(R u84 Z2692 84),Z3955⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4091,(R Z87 u74 74),(R Z87 u74 74)⟩,(R u29 Z1032 29),Z2029,(R u121 Z2937 121)⟩,⟨(R u71 Z369 71),(R u57 (R u29 Z1253 29) 57),(R u101 Z2316 101),Z3328⟩,⟨(R (R Z673 u30 30) u142 142),(R u29 Z1569 29),(R u121 Z2523 121),Z3868⟩,⟨Z805,Z1822,(R u101 Z2746 101),Z3975⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4116,(R u84 Z181 84),(R u84 Z181 84)⟩,Z1123,(R u121 (R u106 Z2096 106) 121),(R u57 Z3106 57)⟩,⟨Z441,Z1353,Z2385,Z3445⟩,⟨(R u7 Z719 7),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z2591 u122 122),Z3914⟩,⟨Z859,Z1862,Z2788,Z4015⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4145,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u71 Z1165 71),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z531,(R u29 Z1461 29),Z2418,Z3649⟩,⟨Z758,(R u37 (R u1 Z1678 1) 37),Z2645,Z3936⟩,⟨Z907,(R u101 Z1895 101),Z2833,Z4035⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4073,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u84 Z1000 84),Z1958,(R Z2909 u128 128)⟩,⟨(R u7 Z341 7),Z1222,Z2267,(R Z3260 u128 128)⟩,⟨(R (R Z598 u74 74) u92 92),(R u29 Z1555 29),(R (R Z2484 u110 110) u128 128),Z3756⟩,⟨Z791,Z1761,(R u37 Z2706 37),Z3961⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4095 u56 56),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R Z1073 u69 69) u93 93),Z2053,(R u121 Z2941 121)⟩,⟨(R u1 Z389 1),(R u121 Z1271 121),(R Z2325 u110 110),Z3372⟩,⟨Z681,Z1585,Z2537,Z3898⟩,⟨(R u1 Z814 1),(R (R Z1844 u44 44) u164 164),Z2760,(R Z3999 u26 26)⟩⟩,⟨⟨⟨Z185,Z4122,Z185,Z185⟩,Z1129,(R u121 Z2109 121),(R u57 Z3116 57)⟩,⟨Z496,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2392,Z3500⟩,⟨(R u7 Z725 7),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2601,Z3920⟩,⟨(R (R Z885 u20 20) u26 26),Z1868,Z2793,(R Z4020 u26 26)⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z4149 u56 56),(R u7 Z316 7),(R u7 Z316 7)⟩,(R u71 Z1174 71),Z2205,Z3193⟩,⟨Z541,(R (R (R u29 Z1471 29) u30 30) u157 157),Z2432,Z3665⟩,⟨Z768,(R u101 (R u65 Z1704 65) 101),Z2650,Z3941⟩,⟨Z915,(R u101 Z1901 101),Z2839,Z4039⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2467866 ok2467866)
