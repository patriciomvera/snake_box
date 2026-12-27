import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2471839 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 126455917625396) (lf 548869) (lf 548869)) (lf 12148056197) (lf 119311039013061) (lf 139104127590573)) (node (node (lf 647215) (lf 17046683727) (lf 647215) (lf 647215)) (lf 1433647) (lf 1794259) (lf 8523833451)) (node (lf 100615985504407) (lf 103915996995749) (lf 53332690034719) (lf 3211559)) (node (lf 35736342749213) (lf 140200686117039) (lf 128108608413863) (lf 15435874311))) (node (node (node (lf 4630585349) (lf 139650191573046) (lf 4630585349) (lf 4630585349)) (lf 15503581351) (lf 1794253) (lf 140203907735783)) (node (node (lf 5435957257) (lf 139653278580836) (lf 5435957257) (lf 5435957257)) (lf 12819226791) (lf 122609976631495) (lf 16980484285)) (node (lf 88520954929289) (lf 105015642742935) (lf 8265145767599913156766) (lf 3195211)) (node (lf 106113677910169) (lf 106115691421857) (lf 132506789404873) (lf 10201194520))) (node (node (node (lf 581639) (lf 14362001475) (lf 581639) (lf 581639)) (lf 1044931881714614408) (lf 14027432077) (lf 1085498367919390896)) (node (lf 3422724115) (lf 11879686289) (lf 1008925627905540248) (lf 1148553160883421374)) (node (lf 119857371906203) (lf 106115557138589) (lf 6913040483) (lf 3244399)) (node (lf 2885984291) (lf 1613893) (lf 15906726115) (lf 13892812828))) (node (node (node (lf 13490135177) (lf 123158724870216) (lf 13490135177) (lf 13490135177)) (lf 26941055131661) (lf 53331750395921) (lf 2056371)) (node (lf 10182728842672787832836) (lf 3691405347) (lf 1794205) (lf 3178765)) (node (lf 4228112411) (lf 8523358271) (lf 468429893160960036) (lf 12214919222)) (node (lf 55528357404707) (lf 98531217785703672605851654) (lf 68726792233005) (lf 123156845821996)))) (node (node (node (node (lf 1204357) (lf 105565330604086) (lf 1204357) (lf 1204357)) (lf 125906229502117) (lf 7969930299079227113608) (lf 8855504637150434525356)) (node (node (lf 1433745) (lf 126458199326806) (lf 1433745) (lf 1433745)) (lf 7449485359) (lf 14698569875) (lf 1007707)) (node (lf 118209782145171) (lf 103366241173668) (lf 69825364451415) (lf 3195179)) (node (lf 35736342732825) (lf 864796144030826654) (lf 8781695141208057757862) (lf 16912449543))) (node (node (node (lf 4630814725) (lf 12885549120) (lf 4630814725) (lf 4630814725)) (lf 8486322024707295297670) (lf 1794243) (lf 140203773485231)) (node (node (lf 10805715085) (lf 16913399932) (lf 10805715085) (lf 10805715085)) (lf 1450033) (lf 9076770979996205891734) (lf 69826438225983)) (node (lf 87971199107208) (lf 855784546461073558) (lf 6510329936) (lf 3342667)) (node (lf 106113677893785) (lf 869299194305052832) (lf 16175145189) (lf 126454038577176))) (node (node (node (lf 1630343) (lf 15301640259) (lf 1630343) (lf 1630343)) (lf 1400875) (lf 1941709) (lf 1007699)) (node (lf 5570224147) (lf 132503030833297) (lf 6107586587) (lf 3195139)) (node (lf 144131132739452940) (lf 139101174472861) (lf 6913024035) (lf 3252619)) (node (lf 3615787041520735256611) (lf 55530505150469) (lf 16846282987) (lf 126454307012636))) (node (node (node (lf 42334217805837) (lf 138551887888456) (lf 42334217805837) (lf 42334217805837)) (lf 59926672416805) (lf 132505178579089) (lf 1126035161941164210)) (node (lf 47830433718291) (lf 12282405043) (lf 1843357) (lf 3244303)) (node (lf 6375858207) (lf 69823350956079) (lf 1062977070778040484) (lf 1105987)) (node (lf 55528357404677) (lf 8486430125394151096454) (lf 139104396091627) (lf 138550008840236)))) (node (node (node (node (lf 1335431) (lf 12214460470) (lf 1335431) (lf 1335431)) (lf 1368103) (lf 8560262142083443753096) (lf 1957999)) (node (node (lf 1695903) (lf 125359358771296) (lf 1695903) (lf 1695903)) (lf 7449600047) (lf 14497235140) (lf 17114816747)) (node (lf 7896026205551422750854) (lf 34638307581975) (lf 105785658223678075989245982) (lf 3326257)) (node (lf 53330676293661) (lf 35738356162593) (lf 1908841) (lf 85772107743256))) (node (node (node (lf 11074117765) (lf 125357211287616) (lf 11074117765) (lf 11074117765)) (lf 11879637129) (lf 1679437) (lf 9372022478413690945710)) (node (lf 14026940553) (lf 1369129474381430800) (lf 14564384969) (lf 69826371108926)) (node (lf 118757994471560) (lf 1107989974220062870) (lf 6510215200) (lf 3277139)) (node (lf 106113677861009) (lf 565315) (lf 1925227) (lf 94568469331996))) (node (node (node (lf 9739988966106397196292) (lf 1966147) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 10994736874783114616866) (lf 778319) (lf 679987)) (node (lf 945853788618670227) (lf 132504104607889) (lf 14967070931) (lf 3285391)) (node (lf 12684861595) (lf 139100905906333) (lf 15772475619) (lf 10201653272)) (node (lf 15235063971) (lf 15369576645) (lf 9224444023324234498218) (lf 98967589650476))) (node (node (node (lf 95118293082253) (lf 15301640271) (lf 95118293082253) (lf 95118293082253)) (lf 486415151055323148) (lf 132506252353681) (lf 16577781975)) (node (lf 47832446984211) (lf 12282388627) (lf 2072781) (lf 3326229)) (node (lf 14966595743) (lf 8523341879) (lf 1892455) (lf 1105999)) (node (lf 11611185315) (lf 40136939708425) (lf 139104127639725) (lf 12080144436)))) (node (node (node (node (lf 873787397950718084) (lf 125356540198966) (lf 873787397950718084) (lf 873787397950718084)) (lf 10847144907794593103878) (lf 876623) (lf 13503584176538449985582)) (node (node (lf 2214731789) (lf 139653010145376) (lf 2214731789) (lf 2214731789)) (lf 16040468655) (lf 51682885648406) (lf 1024122)) (node (lf 17593863946260) (lf 34088551759894) (lf 140202833862815) (lf 3342661)) (node (lf 53330676293649) (lf 35738289045536) (lf 7047258185) (lf 105563317338136))) (node (node (node (lf 1105927) (lf 139650862661696) (lf 1105927) (lf 1105927)) (lf 15637717129) (lf 486432745389064204) (lf 132507192074417)) (node (lf 7674638256168252833928) (lf 12953460911) (lf 15101272265) (lf 1148555360443678942)) (node (lf 6107144219) (lf 67074370453530) (lf 15101272273) (lf 3342687)) (node (lf 8264866511433774596240) (lf 1614019) (lf 8255299691) (lf 10469531676))) (node (node (node (lf 110511187370117) (lf 17046683715) (lf 110511187370117) (lf 110511187370117)) (lf 128654538801323) (lf 1827023) (lf 2023635)) (node (lf 15944596496389) (lf 434227) (lf 16846119067) (lf 3178761)) (node (lf 2214846487) (lf 1564735) (lf 1876069) (lf 11543830572)) (node (lf 15235113123) (lf 15369543813) (lf 68726792478765) (lf 13087637548))) (node (node (node (lf 918828891648401540) (lf 1966159) (lf 918828891648401540) (lf 918828891648401540)) (lf 8707709976289488486564) (lf 6107619411) (lf 8523849851)) (node (lf 84023517546408279781031942) (lf 3557179412) (lf 1135030266031079580) (lf 3244315)) (node (lf 14966579351) (lf 69823216672799) (lf 495453140528414790) (lf 15033171975)) (node (lf 125906229436579) (lf 468418346611146760) (lf 139104396091597) (lf 13893009460))))) (node (node (node (node (node (lf 548899) (lf 16107601972) (lf 548899) (lf 548899)) (lf 15369412773) (lf 114912455598217) (lf 130307497500845)) (node (node (lf 9961593105864873607174) (lf 17047347326) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3288719403) (lf 1728659) (lf 8523833435)) (node (lf 118208171548823) (lf 103366241173668) (lf 69825498701911) (lf 3227943)) (node (lf 35736342749209) (lf 140200686117023) (lf 131407143297191) (lf 15436144742))) (node (node (node (lf 2483134469) (lf 12885450816) (lf 2483134469) (lf 2483134469)) (lf 15503646887) (lf 1925325) (lf 132507192058031)) (node (node (lf 3288604689) (lf 16108011622) (lf 3288604689) (lf 3288604689)) (lf 16040452263) (lf 9076798002144061571270) (lf 139105000063164)) (node (lf 119307817394327) (lf 135802505322663) (lf 9371954918371161129118) (lf 3244363)) (node (lf 123705863954585) (lf 869299194305052832) (lf 16175145191) (lf 117657945423896))) (node (node (node (lf 1122439) (lf 14362894422) (lf 1122439) (lf 1122439)) (lf 127554490237064) (lf 1679557) (lf 1085498367650955440)) (node (lf 5570207763) (lf 16174686381) (lf 6376087635) (lf 9408965512754617893054)) (node (lf 119857371898002) (lf 139101174472885) (lf 7181475939) (lf 3285391)) (node (lf 3422855203) (lf 55530505183301) (lf 16846266603) (lf 117658213859356))) (node (node (node (lf 7379382255801213173892) (lf 125357748158536) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 59926672416811) (lf 53331750363153) (lf 1859795)) (node (lf 10182836929063844724740) (lf 3691405331) (lf 16980336797) (lf 3195149)) (node (lf 6375596059) (lf 35738356211759) (lf 128108474179749) (lf 12885426183)) (node (lf 55528894275619) (lf 98531217821735768159698950) (lf 13429720636300764741676) (lf 125355869110316)))) (node (node (node (node (lf 1335429) (lf 12214362166) (lf 1335429) (lf 1335429)) (lf 125905692565637) (lf 8560226109437932765320) (lf 9298240007368015970476)) (node (node (lf 1302663) (lf 16107880534) (lf 1302663) (lf 1302663)) (lf 7449468971) (lf 1777875) (lf 17114833147)) (node (lf 118209782210711) (lf 12617949348) (lf 52232909938719) (lf 3309867)) (node (lf 53328528777241) (lf 1144019871287591070) (lf 9076843046387410583718) (lf 16912539772))) (node (node (node (lf 2508919334607006007301) (lf 13893107776) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 11879637157) (lf 1925315) (lf 140203773452463)) (node (node (lf 14026940557) (lf 17047617662) (lf 14026940557) (lf 14026940557)) (lf 35737416622125) (lf 9076798002144061472918) (lf 69827176546398)) (node (lf 118757994471574) (lf 1107989974220161190) (lf 53332622835744) (lf 3178833)) (node (lf 123705863938201) (lf 106115624206496) (lf 15638241481) (lf 16107372568))) (node (node (node (lf 1122313) (lf 15302418532) (lf 1122313) (lf 1122313)) (lf 3154485291) (lf 1679501) (lf 1007667)) (node (lf 5570256915) (lf 12953460881) (lf 1827035) (lf 3227907)) (node (lf 17594132414484) (lf 103915996946589) (lf 15504023779) (lf 3187075)) (node (lf 11208532131) (lf 11953832472922519257092) (lf 16040943787) (lf 16107405340))) (node (node (node (lf 9887797112474236461060) (lf 139651399532616) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 59926672416781) (lf 132506252353737) (lf 17114783975)) (node (lf 30238650343447) (lf 12148170915) (lf 16980385997) (lf 3293455)) (node (lf 10805829787) (lf 69823350956063) (lf 1044961022799544484) (lf 1597575)) (node (lf 55528894275589) (lf 8486466157489704943750) (lf 132507057873069) (lf 139649520484396)))) (node (node (node (node (lf 1335443) (lf 13893025846) (lf 1335443) (lf 1335443)) (lf 56628540137507) (lf 647245) (lf 69826438324327)) (node (node (lf 1695919) (lf 126458870415456) (lf 1695919) (lf 1695919)) (lf 11879702699) (lf 1761367) (lf 17114816731)) (node (lf 1253401) (lf 34088551858214) (lf 123710025195735) (lf 3350935)) (node (lf 35736342700049) (lf 35738289045536) (lf 7047274597) (lf 94568200896536))) (node (node (node (lf 13221601413) (lf 126456722931776) (lf 13221601413) (lf 13221601413)) (lf 15637733513) (lf 5436448837) (lf 132507192107241)) (node (lf 11879587985) (lf 11879702701) (lf 14564384921) (lf 140204578824383)) (node (lf 1269787) (lf 4228210715) (lf 15101321433) (lf 3342675)) (node (lf 123705863905425) (lf 581699) (lf 7449976939) (lf 98966515908636))) (node (node (node (lf 9740205138888510980100) (lf 1966275) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 96218878664867) (lf 909391) (lf 67076786634802)) (node (lf 15944596496403) (lf 8855301943827497320592) (lf 16846151899) (lf 3293443)) (node (lf 12684894365) (lf 864795044384964764) (lf 15504007331) (lf 10469212167)) (node (lf 11476983971) (lf 13490495621) (lf 1941613) (lf 100067101294636))) (node (node (node (lf 112711552868493) (lf 15302516836) (lf 112711552868493) (lf 112711552868493)) (lf 130304812884139) (lf 8265082710607389065360) (lf 16577781943)) (node (lf 47832447049751) (lf 819754100241744018) (lf 1679517) (lf 3211543)) (node (lf 12819095707) (lf 8523341871) (lf 57731273252903) (lf 1695879)) (node (lf 12148056227) (lf 468418346611163204) (lf 139104396091621) (lf 13087703092)))) (node (node (node (node (lf 1089541) (lf 126456051843126) (lf 1089541) (lf 1089541)) (lf 12282290339) (lf 876635) (lf 132507192090855)) (node (node (lf 5435957261) (lf 126459138850916) (lf 5435957261) (lf 5435957261)) (lf 11745452199) (lf 47834259308566) (lf 8389607532)) (node (lf 13745371906056) (lf 105015642841255) (lf 140202699612375) (lf 3293511)) (node (lf 87046200935750735069642768) (lf 35738289045536) (lf 132506789404901) (lf 10201096216))) (node (node (node (lf 73735) (lf 13422362691) (lf 73735) (lf 73735)) (lf 15637815433) (lf 14027432133) (lf 1085498367919587536)) (node (lf 1204243) (lf 16174686383) (lf 15101272217) (lf 1148555360443678910)) (node (lf 10404368998033204142098) (lf 67074370387994) (lf 15101272225) (lf 3309933)) (node (lf 8265006124671624773776) (lf 1630403) (lf 7449960491) (lf 13087506460))) (node (node (node (lf 13490004101) (lf 17047249022) (lf 13490004101) (lf 13490004101)) (lf 128654538793122) (lf 1958095) (lf 2023603)) (node (lf 29139004497941) (lf 3557187619) (lf 1843419) (lf 3211529)) (node (lf 4228128799) (lf 4362592311) (lf 59930162520101) (lf 12080021511)) (node (lf 8338730055520019054755) (lf 8412634141899923931268) (lf 68726792429645) (lf 109962706092076))) (node (node (node (lf 918828892453707908) (lf 1966287) (lf 918828892453707908) (lf 918828892453707908)) (lf 8707655931444491223180) (lf 5839151123) (lf 8389615723)) (node (lf 87421443301523) (lf 29140413874196) (lf 1826911) (lf 3178785)) (node (lf 14966841503) (lf 106115691372719) (lf 495453140528414758) (lf 15033491552)) (node (lf 12148121765) (lf 114912455614601) (lf 139104396091565) (lf 117659824472116))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 138550545711156) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15369281669) (lf 119311039013001) (lf 139104127393965)) (node (node (lf 1187975) (lf 123159664394326) (lf 1187975) (lf 1187975)) (lf 3288719399) (lf 14698602707) (lf 1040507)) (node (lf 118209782161559) (lf 12617949362) (lf 53332690001951) (lf 3309863)) (node (lf 53328528793625) (lf 140200551833775) (lf 9076870068535266394310) (lf 1966087))) (node (node (node (lf 2483200005) (lf 13087801408) (lf 2483200005) (lf 2483200005)) (lf 127005875298467) (lf 1794255) (lf 140203907735727)) (node (node (lf 5436219409) (lf 138553901154406) (lf 5436219409) (lf 5436219409)) (lf 16040583343) (lf 8191327264458147414166) (lf 2089087)) (node (lf 119307280507017) (lf 135802505322647) (lf 9371950412022486253726) (lf 3260747)) (node (lf 123708011454623) (lf 106115624304816) (lf 15638257865) (lf 123155503644696))) (node (node (node (lf 1237127) (lf 15033172035) (lf 1237127) (lf 1237127)) (lf 127555161342088) (lf 15906480325) (lf 1085497268139327664)) (node (lf 1812127763) (lf 106114751766673) (lf 8255168603) (lf 3162371)) (node (lf 1286173) (lf 106115557073053) (lf 6778806307) (lf 3309935)) (node (lf 2886000675) (lf 42336097181701) (lf 15906726059) (lf 123155772080156))) (node (node (node (lf 24740957921293) (lf 126457259802696) (lf 24740957921293) (lf 24740957921293)) (lf 59926403964965) (lf 12396644407632502292496) (lf 1859763)) (node (lf 1237015) (lf 417827) (lf 1843405) (lf 3162383)) (node (lf 4228112407) (lf 35738356211743) (lf 130307497435301) (lf 12886007872)) (node (lf 29140078338053) (lf 127008023060679) (lf 13429788191944845393964) (lf 126455380754476)))) (node (node (node (node (lf 1597573) (lf 13087719478) (lf 1597573) (lf 1597573)) (lf 125906229436549) (lf 8560262138234951729288) (lf 9298226494919463764140)) (node (node (lf 1433735) (lf 138552827412566) (lf 1433735) (lf 1433735)) (lf 4228243495) (lf 1728709) (lf 16980599019)) (node (lf 6715326495144419672198) (lf 1499191) (lf 69825364418591) (lf 3178801)) (node (lf 35736342732817) (lf 1144019320927797406) (lf 9076870068535266164902) (lf 17046683655))) (node (node (node (lf 11074084997) (lf 117660629778496) (lf 11074084997) (lf 11074084997)) (lf 11208532105) (lf 1925339) (lf 8855513644349823500462)) (node (node (lf 10805715081) (lf 139654889193596) (lf 10805715081) (lf 10805715081)) (lf 35737416605713) (lf 9076798001593970114710) (lf 69827176546366)) (node (lf 118757524684936) (lf 1107989974220161174) (lf 6510329888) (lf 3211601)) (node (lf 106113677893777) (lf 106115489988768) (lf 16175145161) (lf 138548666662936))) (node (node (node (lf 40133852209157) (lf 15435874371) (lf 40133852209157) (lf 40133852209157)) (lf 3020251171) (lf 663631) (lf 811091)) (node (lf 12013723795) (lf 16174817457) (lf 1794259) (lf 3252619)) (node (lf 17594132414476) (lf 139100905971885) (lf 15772459235) (lf 3219847)) (node (lf 11476967587) (lf 11953940561512599404548) (lf 15772442795) (lf 138548935098396))) (node (node (node (lf 86321394720901) (lf 14362001487) (lf 86321394720901) (lf 86321394720901)) (lf 59926403915789) (lf 123709085524113) (lf 17114783959)) (node (lf 47830836387863) (lf 12148170899) (lf 15101173917) (lf 3326223)) (node (lf 10805829783) (lf 4228309039) (lf 1062975421309026468) (lf 13422362631)) (node (lf 10773132750418740527108) (lf 1646665) (lf 139104127639781) (lf 100067638165556)))) (node (node (node (node (lf 1597587) (lf 117659958689846) (lf 1597587) (lf 1597587)) (lf 56628540203047) (lf 876621) (lf 69826438291503)) (node (node (lf 927837191354318982) (lf 16107962464) (lf 927837191354318982) (lf 927837191354318982)) (lf 11879702695) (lf 52232641470487) (lf 2072701)) (node (lf 18143619768341) (lf 34088551858198) (lf 140202833862875) (lf 3178821)) (node (lf 53328528744465) (lf 4362584112) (lf 57731273498697) (lf 98966247473176))) (node (node (node (lf 13221798021) (lf 16107700288) (lf 13221798021) (lf 13221798021)) (lf 11879620745) (lf 7315529805) (lf 132507192107217)) (node (lf 14027071633) (lf 106114751783085) (lf 123709622509721) (lf 140204310388927)) (node (lf 2080612379) (lf 34088216248346) (lf 15101321425) (lf 3211615)) (node (lf 123708011454617) (lf 680003) (lf 7315742763) (lf 100066027552796))) (node (node (node (lf 9731907717) (lf 16912449603) (lf 9731907717) (lf 9731907717)) (lf 95669055742114) (lf 1712335) (lf 2056439)) (node (lf 29138736029715) (lf 1466419) (lf 14967070875) (lf 3326211)) (node (lf 846764701413228684) (lf 1135012671898615964) (lf 15772442787) (lf 10470088732)) (node (lf 12013854883) (lf 125907571875973) (lf 68726792478821) (lf 105564659515436))) (node (node (node (lf 95118293049477) (lf 15435874383) (lf 95118293049477) (lf 95118293049477)) (lf 130304812884133) (lf 8855446076609906966672) (lf 16577650871)) (node (lf 84022336846697872777953286) (lf 1482805) (lf 2072733) (lf 3227927)) (node (lf 14966579355) (lf 8523341855) (lf 56631493189671) (lf 14362001415)) (node (lf 15369281699) (lf 468414498119122952) (lf 132507057823949) (lf 109963242962996)))) (node (node (node (node (lf 1409359877) (lf 16107618358) (lf 1409359877) (lf 1409359877)) (lf 15503515811) (lf 12175328519692063703106) (lf 140203907735787)) (node (node (lf 2214731785) (lf 16107995236) (lf 2214731785) (lf 2214731785)) (lf 12819226795) (lf 51682885550102) (lf 1024108)) (node (lf 17593863946248) (lf 105015642841239) (lf 140202699612319) (lf 3342663)) (node (lf 88521357631641) (lf 4362469408) (lf 128108608659657) (lf 13087473688))) (node (node (node (lf 188423) (lf 13423370312) (lf 188423) (lf 188423)) (lf 96768164659336) (lf 1712333) (lf 1085498367919587504)) (node (lf 1543675923) (lf 132504104607919) (lf 14564270233) (lf 1148555360443547838)) (node (lf 87421711769747) (lf 67073565081626) (lf 1013431976446263456) (lf 3162479)) (node (lf 1335331) (lf 1728707) (lf 4501501009324950700074) (lf 109961632350236))) (node (node (node (lf 10268844169) (lf 13422420040) (lf 10268844169) (lf 10268844169)) (lf 1417261) (lf 1712209) (lf 2056419)) (node (lf 29138736029701) (lf 3557187603) (lf 15101288605) (lf 3227913)) (node (lf 6375612447) (lf 4362592303) (lf 486445941139456068) (lf 12080701492)) (node (lf 1351717) (lf 1630279) (lf 68726792429613) (lf 13892943916))) (node (node (node (lf 647185) (lf 16912449615) (lf 647185) (lf 647185)) (lf 8707709976289488486540) (lf 12470404365078690807826) (lf 8389615707)) (node (lf 100615582834835) (lf 29140413874196) (lf 53332690034775) (lf 3178789)) (node (lf 8191210140627843104918) (lf 106115691372703) (lf 468430992672604198) (lf 15301640199)) (node (lf 11611185285) (lf 128107668906183) (lf 132507057627309) (lf 123157382692916))))) (node (node (node (node (node (lf 1106053) (lf 139650057355316) (lf 1106053) (lf 1106053)) (lf 99517413499013) (lf 8560262142083443769540) (lf 9298240007368016167084)) (node (node (lf 1302673) (lf 125358687682646) (lf 1302673) (lf 1302673)) (lf 4228259887) (lf 14430134419) (lf 1007723)) (node (lf 100615985488019) (lf 12148162724) (lf 69825498701855) (lf 3326247)) (node (lf 53330676293663) (lf 140200551833759) (lf 9076870068535266394278) (lf 1966215))) (node (node (node (lf 4630683653) (lf 109964048269376) (lf 4630683653) (lf 4630683653)) (lf 127005875364007) (lf 1925327) (lf 140203773485287)) (node (node (lf 2951695242168969035784) (lf 139653412798566) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 8781505959783715651750) (lf 9076798002144061571222) (lf 69827243663423)) (node (lf 119307817394313) (lf 135801968320663) (lf 1843297) (lf 3293515)) (node (lf 88521223381137) (lf 106115624304800) (lf 132506789388489) (lf 125354526933016))) (node (node (node (lf 1368199) (lf 15033983072) (lf 1368199) (lf 1368199)) (lf 127555161325704) (lf 13758931085) (lf 1007715)) (node (lf 3422740499) (lf 132504104607917) (lf 6376087579) (lf 3187075)) (node (lf 18143888236565) (lf 139101174472877) (lf 7181492323) (lf 3342703)) (node (lf 3422871587) (lf 55530236715013) (lf 16040943843) (lf 125354795368476))) (node (node (node (lf 24740957888517) (lf 16107765832) (lf 24740957888517) (lf 24740957888517)) (lf 26941055082509) (lf 132506252353741) (lf 1728691)) (node (lf 30238247673875) (lf 417811) (lf 2072801) (lf 3211535)) (node (lf 6375596055) (lf 69823350956087) (lf 1062977070778040516) (lf 1597447)) (node (lf 55528894341157) (lf 7896134315035445444742) (lf 132507057873125) (lf 16107536428)))) (node (node (node (node (lf 1204359) (lf 109963377180726) (lf 1204359) (lf 1204359)) (lf 8412526040113556504708) (lf 8560262142083443769480) (lf 9298240007367613317292)) (node (node (lf 1433759) (lf 139652339056726) (lf 1433759) (lf 1433759)) (lf 7449468967) (lf 1777861) (lf 16980599003)) (node (lf 7895918115861830975622) (lf 30239992635415) (lf 105785658228184424664121374) (lf 3309873)) (node (lf 53328528777233) (lf 1581121) (lf 9076870067985174806694) (lf 17046757502))) (node (node (node (lf 13221568645) (lf 123158187999296) (lf 13221568645) (lf 13221568645)) (lf 15637733541) (lf 1053962173398220994) (lf 9372026984762365821102)) (node (lf 11879456905) (lf 1369121227842879504) (lf 15101272279) (lf 69827176415294)) (node (lf 972865490711134344) (lf 1107986125593821334) (lf 53332622835744) (lf 3227987)) (node (lf 123708011454621) (lf 1597507) (lf 1080992019110461640) (lf 139648178307096))) (node (node (node (lf 40133852274697) (lf 15436636262) (lf 40133852274697) (lf 40133852274697)) (lf 7181017131) (lf 647239) (lf 811059)) (node (lf 12013756563) (lf 16174686353) (lf 1794203) (lf 3260675)) (node (lf 17594132365324) (lf 139100905971869) (lf 15369789603) (lf 10200743943)) (node (lf 12013838499) (lf 13758963909) (lf 16846250155) (lf 139648446742556))) (node (node (node (lf 95117487743109) (lf 15033172047) (lf 95117487743109) (lf 95117487743109)) (lf 486415151055323172) (lf 132505178546321) (lf 17114783927)) (node (lf 47832447000599) (lf 12282388643) (lf 16980385949) (lf 3178773)) (node (lf 12819112095) (lf 4228309023) (lf 1062977070777794724) (lf 13422878792)) (node (lf 10773348923200854310916) (lf 44535120453701) (lf 130307900350637) (lf 105565196386356)))) (node (node (node (node (lf 1597603) (lf 123157516910646) (lf 1597603) (lf 1597603)) (lf 10846928735012479320070) (lf 745551) (lf 13503516619794991923246)) (node (node (lf 1187857) (lf 138553498501216) (lf 1187857) (lf 1187857)) (lf 12819243183) (lf 51682885648454) (lf 8389607532)) (node (lf 18143619751945) (lf 30239925518358) (lf 140202833862871) (lf 3227973)) (node (lf 53330676293657) (lf 4362584096) (lf 7047274569) (lf 100065759117336))) (node (node (node (lf 882795696314450053) (lf 138551351017536) (lf 882795696314450053) (lf 882795696314450053)) (lf 15637815461) (lf 7315497029) (lf 132507192107185)) (node (lf 14027202705) (lf 132503030849709) (lf 119311441666201) (lf 140203773386943)) (node (lf 1946378259) (lf 67074370453546) (lf 15101321377) (lf 3318163)) (node (lf 123708011454609) (lf 811075) (lf 7449960547) (lf 105563585773596))) (node (node (node (lf 10268778629) (lf 16913031292) (lf 10268778629) (lf 10268778629)) (lf 1053937981860438178) (lf 1695943) (lf 2023651)) (node (lf 29139004465171) (lf 3691421747) (lf 14698569883) (lf 3350935)) (node (lf 2214846491) (lf 1135011022027194524) (lf 8634112179769926238370) (lf 11543085063)) (node (lf 12013887651) (lf 15369609413) (lf 59930565189677) (lf 11543273516))) (node (node (node (lf 918820095555379332) (lf 15436734566) (lf 918820095555379332) (lf 918820095555379332)) (lf 6936768500368374268044) (lf 1728595) (lf 2056315)) (node (lf 84023517438318590189256710) (lf 3557179428) (lf 16980222109) (lf 3277079)) (node (lf 12819095703) (lf 69823216672815) (lf 61029808136231) (lf 14362402902)) (node (lf 99517413499043) (lf 468418346611163144) (lf 132507057823917) (lf 12080242740)))) (node (node (node (node (lf 2483101701) (lf 138550679928886) (lf 2483101701) (lf 2483101701)) (lf 12282355879) (lf 1695949) (lf 132507192090799)) (node (node (lf 3288473609) (lf 138553766936676) (lf 3288473609) (lf 3288473609)) (lf 16040452267) (lf 122610110881991) (lf 16980599021)) (node (lf 17593863929864) (lf 100617327796375) (lf 140202699579551) (lf 3162443)) (node (lf 106113677910173) (lf 106115691421873) (lf 15638257893) (lf 109961363914776))) (node (node (node (lf 319495) (lf 1597519) (lf 319495) (lf 319495)) (lf 127555161342116) (lf 15906513101) (lf 8892402629997261095088)) (node (lf 1812111379) (lf 12953460909) (lf 123709622395033) (lf 1148555359906676926)) (node (lf 120407194820755) (lf 106115557138605) (lf 1859683) (lf 3211631)) (node (lf 2617548835) (lf 1859779) (lf 16040960235) (lf 10469629980))) (node (node (node (lf 13490069641) (lf 117661166649416) (lf 13490069641) (lf 13490069641)) (lf 26941055131685) (lf 53331750395977) (lf 2056403)) (node (lf 29139004465157) (lf 450611) (lf 2072795) (lf 3293449)) (node (lf 2080595991) (lf 4362592287) (lf 486445941139456036) (lf 12214255623)) (node (lf 29140078338083) (lf 56630687899719) (lf 59930162339885) (lf 117659287601196))) (node (node (node (lf 647199) (lf 16913129596) (lf 647199) (lf 647199)) (lf 8707709976289488437388) (lf 1761491) (lf 1024123)) (node (lf 118207768879251) (lf 3557064724) (lf 69825498701915) (lf 3227941)) (node (lf 1318945) (lf 140200686117047) (lf 495453140528185382) (lf 15301927012)) (node (lf 15369347237) (lf 119310502125705) (lf 139104127590605) (lf 125356405981236))))))
set_option maxRecDepth 524288 in
private def p2471839 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2a6632d84ac8df71b943a586fa952f077446c4a958bee07fc2b74a938112021c1c644ab8c4e1aea252c4a50cb212aa548c2d7151f0c54072812a94f70c4424d4a7794ee29ea546c1fd048d2a2e2d086210c852a2630e85eb0c812a1e025840e91a70d644694a8581fe129a541c1ff13092a06017856a93270cb41958101132529fe07e812894fb087c1954a7b8c86191422485bf085d133626684cb094529e61be837b012929de1dc83bb080d29d6165895094e70e141c3809494e304140974a6f90a610ba360c05d01711afe36086550d7d29b62d48a6b8bce29a62a6856894cf116c22a864294cb00bc11e462b844218ac2c34a63935e0bda530c6790d31297e2a58a4694bb0b341d54a5b935e0be252cc0e509f6129a2e5c54b0a9a18c212bc5cb04ad295e102856894ab0b3c529c05f0489294623c84fd092d293e33c86ae949b1d2c36280048e2f1d2438b4a4b8446292603082448dbb1d2436e4a478cd618842c24a458cd6154c3344a43895212ac242852294830afc1d24a3f84ba0d4a394c729083928ee16f8a3a947b0b5c18b4a3b86b628b251cc0db05f128de23183f692af0cbc19682a112ad28d6174830694670c1c33384909463195419545478a8e15244664a2f81d6039c46e4a2d81de0c52493c3df0af90b1610d8926856b0b1415a80949457062c29848d58d16220c346885b11a91b9e3738082945315042bc4a2786b20eaa512ca01100d288e1a7830494430f041fa417581b623c20a1c1750285287e16f8a1d86b60c4a50dc191073922f61a688bc943316b44554a17859a22aa50ac2030605082610483089427166c2b44a1182e60502391c7230839283e0c48396941b15042ae4a0b820a12a2504c35b072d281e27d852a940b0d641954a0383fe15a2500c1e711b527fe084832e93fb05fc1ce49fb859a19124fcc12104791c9610d832a8da31074368872484b70a6c0e9825a93ef0f542b549f585d20cba4f9c105065d27c62cf823e93df00f401f831693db19e44cc49eb8abe191c34b49978d46110c4cb46ef83620b2c1d540e1800a0384362874b0ddd27a61a1892293cf152c1e8859d0ad5279610283d90ad5278e345854b0c4e17b42c385d10ad2087411081ff04a9278630e85e90c75277e30d85510b09277628984850945276e080809493b305fc1cb49d7857602524eac5e713a715342b349d180b20f4c20649cf8cba1aea4bcc68b12f127362d6864493970b4415e80948e3f02cc14c80948d8f1b1c38f841c939315042af49c78e9a1b224e2c3eb0b4a0f9a4e1c6790d2d27062d985b70ab926fe0ba84d50a4526f61fa80a107e526ee2a0857a93731a1419b49b78c961aba4dac6250576190a4d9c2a3053209124cdc2bf133526c61b88314935f192c34c49ad859a091a4d5c2a1048926a61e88566934f19d419649a587ca12b24d1c54f0ad12686390841c933f0ba4182499d8a2e19b435e499b83e208f24ccc5030d5d265e346868f085d26561c083830129072e12281cb048d264e10f809493230aec122498f858607fc123498d83ea090a4c5c54b0acd26261a681f783ee0c224c3c6010ad126162a5856a930717cc2b4498183f625fe161824692fb19bc1c3832c92f7088c12149798c421aea4bbc3e50ce212a24bac67912e7177434b49718cfe1a624b7c6570ad125b64b2883092d70f442b5496984360bbc197496786fe19bc35d49658a82164c2b0496380320ee41dd840c92c30ba4181495f843e25564aa837b12bb196c198495b84360bbc1944959852e255e0b7809492ab0dec19449538572087c1224951857202524a7c247048a072c107494d83e60c0a4a5c5fb0d4525263318490928f19b425349458b5a200a4a1c343060925064a082bf058620d24a0c7d5059a1f9a49fc2bf03f608f249ec5410ac11c263a68708927707ec3f14939840615ba49bc48301a122ee41e876f117524d6101830a92670b3431e491b9236218a498c4bd025924be1668642925b196c182492b86e21aba494c083083a1b9c3a68720924f0cac1978177021d24961e0849092471a2c351492186ce0e5248fc47f095124761768304923716a44334919832214b248bc54b0b3e161a48ac5030a59244e0c4839c922311fc253490f890219a2486c47f094523261bf88c892170b340d083aa9213012c08e49078106014c372874b0db124162bd864f062d1bb62e9869c8daf020c36b86ec9207077417b4901842208f247fc1e705ed23f60e9822891f7084412048f9858608fa47bc2cd047d23d619b869704c60e52464c383059a025402e88c891e717dc104856891e30b6417c48ef84fe09f40e6825a91db065c1cb48eb84060c1a474c35b11c9239e1a183a491cb06441cb48e38b520b3c12380b10c8923860e8855691bf053c0a58067026e04d446ec00501061b243a686e68d9b0014365c6cd0d95236e16c82f691b30b5c17b48d785ae0be246ac4df09e210ba469c0e50629234616b82fa919f021c0448388919b001420e86cb0e921c8a465c3430d4523261228247039608a2463c2a90729231623882cf0c851b5600286d70da9230e33f869691830b0c31e48bf81060abc372874b0e1922f60fd8302917707cc10080189173168c1118244885710ac00c48b78c9e0c4a45ac0ef093522ce079850506ca22c624c8651062922be44e85931145) (q (ReplayFast.packedGroup 6 0xbac5b54b718a96162a5b7c0e509f6215a4c1c5a913052db625e849096d70f641dc4b698cfe207a5b3c36516cb061c1cb4b6382fe04c25b0c2a105461aea5afc1eb05f5275e16789d696bb0b5c1b3831496b70ba41954b598c961ab24edca7906560cb411389da96af11e423d88cc96ab0bbc17883b896a71c8c28586d296a30b8417186c8969f0f444a4856a969b145c4864b4b86ce1aba5a4c6110af12d1e28186aa968b0b1c19f83ac96871ecc1a287d09683247439b45b78b6e194a59fc37115c12cf653c83a686df0dbc1b686d2964f05640b3852c82af0d7c1cb8157067103ae16f80eb164d2cee326857c9673187434886b8966f16843398553044a161a39dc3710d59178e2f1841d883a1cea59ac78d10b224a2599c341067e1ec2598c44d08a214a2597c2ed0f7527be4f7875e934b19c44d24af3875a2bcc1d34b2d85be0c52595c1930da52ca616f8338964f0dbc18a4b2590fe005c00680150fb12b5658f8ad496472b442fc8834964317ec3028a6e963f17cc2ff8a6f90f629ba56ac89d10e617e400b800d15a92c7640185f30ffd2c262fd8b0896371f9c2f987e296331f2c2f987c6962f1a343478ad286f30de41bb86e6962b059408c4b1385b20ce2588cafb05be202a587c03d00760472586c343069e1eda585c34d069e1ec2584c60111392c1e1de83bf0cd12c1622684510a5d2c0e36487009603060c1af839681f3271c07c4aff82b605743574afd88a611443554afb876a0edc3294af18d0a141c5784af98c22161a57bc20706152bd61b086ae95e70df44e54af186ea1aba577c361141d2bb61d683a706fa0ad2568c82b15a12b160068ac495d700f401d811a95d30da41b586d295cf1a141b0899895a71fe4569462d8b7e18b2572c19703121f12571c813002e003400a87ba95c31a144cc4adf9332205256ec46308be2b6256dc5410af907460e8866895b313fc2838928839309342a481c895af1f743f385f9158f00345634ad5802a1d0a569c017002a00343aa4ad1802e00540068766959f1a1c19b4acd8b76020c3a2861683ef0bac0fb4acb85d61f62564c5bb0e1700143858250958f005400b8736958b005c00a874893c7093c39049c589f61af2125c24b11b92686422886f0ef2237247ec6270aa21742464c3af0e62237242dc2bf0745215e25284a70ce20fa2429c54d0cd1213e16d82dd0d99212e02a80b8908f13fc28187290da21ba436a85450ca5210e32f8490907f04c409484b3022120f616b83148dfb0b5c18945898b12195c2c641ef949a1b3437e87230bb607ba412c381119120362cf89e280331e1c00c47f38ef620323ecc78b0fe51e763a8879c8f771d843ec47678eca1eea3aac75d0ecd1d363bb874c8e971e0c3a547498eaa1d223a1c77f0e851cf63c7873c8e6f1d6439b47338ede1cca3b9c457138910be3b9842e8e631dc4398471380721c4a1ddc04907750ebe3b483ae8ed7011c47e43eb88ae0faa1f3c45707cd0fa622b83e887c7113c1f143e1889e0f821f1c3b307c50f861d983e0885f1dac2174017802e10ba006c00d085d005600a842e8033214c00c480d908e00623f9c85700311e763ce80188fb3203400c47bb904a00623b3c7f300311d3642180188e97213c00c47498f7600623a1c84b00311cf642d80188e6f1f6400c4733907a0062398c83f00311c4e3b38018885310a400c43bb877600621d7c3af00310ef61de801887730ee400c43bf877e0062388c7130e211c1e38987068de31c4c378441d8e6e1072041c7370105001639b80048dbf1cdc36f471b8e6e1c6a367c7430d9d11f63a4847c8e071d2438146ff8e921bfa37ac7490de91cbe3a689a08d931d3436446e38e9a1b8a372c74b0dc91c9e3a5873c88fb1cbc23e46eb8e6611f2374c73108f91076393841c81071bac04146e58dca020a369c6e90105001636980048d9f1b3c0024a7794ce29da517c03d145d278e33589e28e43114c3904547876e151a4cbc3b9132d241e01d890694ab16b452a462b8cd618aa4e8c4bd13a12b0e2c989c8938b0eec4e2498985d626224d8c2df1361263e2d4898e842f00fc10b40f5807a03d210cc03f043111f61da847c8c33114c30c461788a6185a288c4510a21143e228850e879b0ec41e643cb87620f2a029c03b00a5014601d805087c701041f143e180820f82232c44d08c903e601e80f881ef00f407b45cb88b6172a38fc45b0e3d018e021806288e71154239447588aa11d2087c045021d04460228110821b011408648fd853623f2316c45b0c5908a602382288a47116429143db87720f6a317c45b0c5d23861df88e08aaf0efc2ab452588b21492290c4590a410fae1dd83ea87cf0eec1f3463188b618c21f4c3bb07d1095e14f8256937f11644df4ac186fe0eaa55fc67107ca161255ec0f7138f00144e386f2930b167c4c24abb8a9615a2364c6c900092ae602a823c956f18442bd49598166256237cc54f03b51b2e327855e8d8b042419642c9800a07bc362874b0df90ade16482b7012904ee09d80050d961be2390c41d0c2e1c843a6873e956b015c0974ab380ba04c2558c67502160cb2557c6610d792ab6224844b04f92aae00d86cc955304142524aa78c3a1aea552c43d08921902551c5f70add2a860ea8668953f01740944a9d8b52191254dc50d0a1224a237dc6fb0105) (ReplayFast.packedGroup 6 0x97c5614bf388ae21dc2a085d308aa116c49782cd0b22322c1a18bf2991715044738661060a2fce64887f891cf150464a87f911ce322c32d82e9180a2fca64ac5411921322e64583029927323c3fc4c9183ce157a647c1e7158532361ac8394990b16a41668a6688af168c22b4b8f85be321252cca590d5d271e4e38b8e991707742af4c8985ae28b256fcadf102d321e22486a2990b0dc41894c8389be13c45714c8181be213a63fc661181531f6321843f0c790cf616c833d05ee099434b4a4f89f60d645274b2f85d62cba3a2c0830e8931e610087ba954f1a445534b7992e2207c27184f718f22de45714c79889231e263dc0bd023931e627185e915c531de2f486a2950b121c5424c758cee1a62639c5db0d3931c661c832b03b60a741c546fb8bea179c592419b8df6066a637c6910d752be61088af88bfb17f42f58b24988725242b34c3b9352300e1e884bd1291211e57d8846858b00441624aaf8cde2aba307c0470092162222bc45708b61622303c6070846183a423c451108d2f4e6028c02960b2c145e94bd58b462f52614c3b118752b762288adc97170d145c54b9788a22e5a5a9c45116a52a6e2288a9a91931c4c4644ad988a22b625ffc00f17fd280e2cd8a02949b0ec452642c580260b125abc3b516ad2cd64408b3492af30b44ab495d8b3e257260ac5ab18292abe1c38aae83930b940e44ab985822ae260dc5ab18352f063378c28941719d45054a138a96284a56bcb1f15ad27fe33a89fe968719d46214abf8b422afa599c5f317812c865998b42963f17c45904b1b8bda2c7a584cb09163523f634888fc958f1f745634bf7808e2fda1ffc04907fd1dce024877287d701241f543e980920fa2636c6550cae0a7415285d098d70e541ce835d03321b4a62dc883001a316a634c201060d319e02b8b8118cb2f5c0884c6387a21242630c5f10d452dd60778b7498bf136c272801698bb0f1c0f5856098b7220c00b80150e79316648e894d181e1cf262bc5410b2a157a5c2cb8509353156111867316e1314e1658bfc957307f455c4c5187a2274e2d589d296e3167c5b84c4f92a6087c15c8c4f005a08fa1f3c04907cd313e044806312a52ac653c8ab10129313605780630485312e33384a294830d1c5204c49859601541234c478aa608742c34adb8b2a2b6a622c24f0b79310e24381090959310623181990a6130fe231852e924f16542a08926987b080451a4c3b87860f1c4664c39865e05dc1954c3785e2043a61ac6bb0d7205ec2904c33890630c43338306986307cc10083bc985f124422183da985b0114023832e98570bb418342d3847e02bc1694c29843e0e141954c27847e00b41224c258b8e19a2611c2c100aa2a32392c2ef0e492cee59d849a9843088c1974c1f86d218543564c1d820e25f260dc05b183308141234c178ba6270a60ac20312d5304e0f982010e792536175894c98231ed41a7891d060a0bac3dd8c0f84020c2a606c45d0a51302e1c086250d752ffe1788a7917fd30261768766980f0d2c1854bff97fe0252602c45b08b21ae2601c095132a0eac0b886bc980316fc3184bff820e0cb25fec05f048d2fee0cc8391066e070414188dc87fb161c1fe858e97f30bbc112832e97ef16041f44ac585de0eea057c23f015e090a4ffc2f113fd25762a5820503ea0eec2c543ff87fe0f9a3e0c7c115890ca64ae832897eb0f7c28185790c8e1aaa2c6c6710b4a0f942c64bf38122024c1c64bf1802e0054006842f05e62c1a5f7c67b0baa1a5a5f6c1e70d952fae1ac883c97d30b5c47f4be789fe14b25f2c7230dd21a04329433185960ae453c809502020cc25f1c0fd12612f8608286750966247a5efc0db14b52f760f385dd17b70bdc325869693b719cc4ed4a4d949a1c541e548fb8b5a23ea5ecc101025d2f5e098816d02592f561118245026204b40b689d697a70a1c298852d014a05a43694bd18e061b4a5e7c289050a15ea5e6c2230ce60caa5e5c061048d25e633589789793078c0f5884f0d922f1e06b82f8978b0bdc32785609787078c36642af83ce0aba5e0c59b13152afe30d8551157d055630d85510b0d01e60aa844b00f1280e2a585f714052efe1bf866f074e0e94557871e94bf166c52f4bbd8c4219ac5ddc6b902f61aea04ec0a1013a14ba5dccb3b092d2ede16b8a38976b16b43214bb380be102a5d8c1bf05ed2eb61b1836517592ebe33d85d90d2d2eb6372870d0d321a7433d867d125217841574bab8e4606fc3664ba9832e0e725d3c3df0939143e39a850e974b0c5c2be80e507ba12a25d1c65109352e8606986cc973f19642484b9d8cfa1a625cdc395073a2d9c1b1819912512e660cc839c972f141427e8928972b1b9c36986c9109e035417c46cb8d960bda557c16d02e22aba5c5c1ad033e29e45c54b9386d20dac4944b91842215fa5c7c0bd01e92e3637a80f4955f2abc19649cf8cd618844e7858e97170ad41d24a43894a12a4521866702f62ac2370c6e50dc201aa5c4c04b07ed2e1e24b8b858c9a15e25c1c5510cd12e06248802f02592dfe1e98490967b0f7c2bc495196fe2cf453c819f12a20e925bfc1ad16fb0b2c1d64b7b8686267a5bcc68d0d452dde0f382fe942b0d0c50a42c585d60b125bac18b0231265e2f986a3132e19742b34b73840210aa5a4cb490d712dae1838a3305da))) (q (ReplayFast.packedGroup 6 0x330e6548cc3065134d64ec81289a671a1457a4b8d971a2ba2698c3b3076a210428184968def1bdc07a4d2f8f920f7c3de4c3f807a010424e4b73855a0e723b9c5f915a518be3398c3f05d230b411189f5065630e408280fd024a33ac6908773054a18bc51a81f316e534862a98c69077d347e1528772840f081c3f94cdf9a42347c4ba8ae7110d30fe61f882f1072337c694c82d0d0a34aa66fc2230ce604144ff8bf90ece001c66f85a3106930fe61f87fd0ef628142598d289a5b0b64342836117e623c40a383389a530f9c68e8894987f30fc4038d2f15ce1fea61fcc3f140a0f9c694878f1a5934a62138d289a5f088c339810513fe2fe43aa800719be168c4014d2d9a3a22aa694ca05044619cc0898c3f07ce2dc45738d289a57140c111867313321aac1ac8611065619943b94d298eea210444382d90d0a0d8446d88f10672078c677c02519dd2816111867300c216944bd824503ba0aa417b839505aa281261fc2230ce604144ff8cff065e2fe41ac8395072e0aa40bf8cd10252168c02b8018831f063c61f4bc785ba2f1a38dc71b0e09349e1b58b649027204c17b4d2595ce1f0a691c4df09e2122c68c8669085e003400b8015077d3486573888c9a3f2b9c3ef4bf98ce62fe268ec2230ce6168c2c58665065e30e40928cea937f121c08480d1137e2d0a68dc307040230ba68cc68d1705345e08284b317c20fa468ac061025933761fa89bd00a12e0608284b317c22e041dd4cc78cca33746634d1389e233d2688c7e9068a1f32687c10509662f8455a8ac492cf0dfc654896699eb003400b8cf492ab1a443498016844f33f411389549a1b088c66f8b71158a0cba685c3d909213426080897c8663088c19844ab8d2212aa168c2d10c89341e11183310489341623f84b30262340e02b8061185d340602b813084170f64105856c99ff088c1944cfd8362068404a4cfb892233e60178c2e9183168c4604cf786b20e5a4c3c1ff130d33d600a879c99e704ac098810300ba0252678c1a7012933be05f80e099db003400a80170e8533ae4eb88b899d318ec05bc0b70c79339e6168a731325263610d898c99cb0814036803699c702240dd4ce190a632ca66fc05704460ca41978cd112b204a266ec59f13c9336e02b812c8ee7163c3b9858698bf136c62f4cd98b4618842c44cd78c4e15442c749678d16259a66ac34912a1334e2f6856c99a31994111858b184e2b12667c69110a533362cf854b13ca331c3344ccb89e232d2664c89d0b32219a663c223158a2dc2662cbfb1809330e10f8094998332cc2b54cbf8a362d0a65ec4f11977137c62d4cb9890e19a2562c2f11589317e27284af18be003400a83bb121932de0068015002e1d3265ac015001a005c3f94cb387b20f5c2178cb1802a005c1dc4caf802a005c006874a8c070f5c301856e995b11bc53b4cab802e1cca591c8350bd22c8a5dfc045009212a24b3cbbf12cd32a602280470651329e2df842e994b059408e4ca3850e2e52650c211193b0d641944c938c42161a648c4f115a13236331848d0ad929d639c85108b9f173c0ed4091812229d262fc09118bd0cc6048833097e302445f84bff81222ffa558c091156125460488950971702445c54a438122290a5eac09117a92bb60488aec932f02444cb49db8122276a4ebc09113ad2bce0488af2801b024400640158122005215ac0910569005e048801694f3024453c495981222562539c09114e526560488994932702444c942b781220ada4abc09112ad272e04889ca904b02444124095812202524f8c95d13e131362cf854b12ba27946264c8b816202dc1224c8589a619a2640cb090fd217dc4544c058f9a13cc2708b2497f713d426f84f10f812fce1b08396942b0ba450a473b8d0a1cea5ccc34f133d299e06a80dd0da927262598b6a91070f7c24b487f837e237243dc1a90745204e64082fe8ff3120c1de445b81ca127222cc2031305115607e832e81231fe44b8887f08aa024422d887b0c820aa422c88831941116622a809108b621ec32082a9102611641ca492186ce2392473c2d915e2236c47883610d0a0ce40128395072e02fc5fd48838cde272243bc2ad1731116622c845b06b20d9c5f9487385523232415c1990dad1fe6048887b08aa116c41582cd0c811f760fd830a88af12cc486442786c22392212c1dd1585024643d8091084a2c7c37685fc883f02f418b4093855a24a2048c4570fba174c43d842708aa107c22d809110560b34642864310e618342c885a3045e21dc649834306061984473409190f6115c2e98425084e02444398ad50df616a46024091871e1f742e98427083e15643068091191624843fc40918126024422c845b1106235435f8c91071124860f38ac310ee168c1118a6710260aa44904c8b993a0e3c2e985a3045e21dc6458a351025327653382a9193a2724650c883193f0d841ca4c9d8456196c1834c9b86b60e5264cc2d706ce0c4a22bc7dd10f6115c213841f0c1a21fc642882b0b52174c602cc0514cd325e2d4820311ed325639782ab055a1b9a602c2a908b2116c1ca89c306b22fce35f888288af21ec212842708ae2b524e4c68b1809115e5f9845710ee174c64787f90b26322c40982e9060e07744e44c918cde3012645c82b0126024422c845b061a0b7c1ad83890d7e220c3428337072a) (q (ReplayFast.packedGroup 6 0xc9c3fcc2e90f7e357428447bf80c2015c021830703e6080c3fc8c2e8a1304b41838c69008a07cc61883b909210fd610d854f18e10c9e071832707ea1c34284877b025a040467588948a13088c339877b00ae017428480fd02021fcc04a89190e4914263398bf9065e0bc43f943f5864e1ff43df87c5112620bc3bd8779108a21bc0718059110a0fac1fa88611a2a03f4080845b11290fd65e3830d0b2e0f7c6ab8d370a12276402583f507ee10cc01485470af215f43098baa93b3355c1ef859713b203945c286a914872d8c1cb49d99722276409747bf864e1ff4677882e864f0c9c3df89bf94c220da3dfc0e31486358438689bf0f7e358a4dfc673187e03944df8d629487290c6a24c3f825a04ac69d805712ae199c5aa849095572984402432781c60c9c555870d1a512aae071883314860fac555882c971b01844984aab8a06355c41387651a2a03f4080845b1069290e0718058937f140c24c86491a5525ee11186730b3e25744bd49198aa6347a3dfc50301c61c341118d2b0c92126407289bf02550c9e07183271a8a1c361118673020a290c4ff896919b60eea22dc06115550c9e48c84f50f7e19d407183271a82140c1f58d31187e116c43a87c9032214bc693839d072e02941b48ae90dca204c38682ae88b7140c2c9845b07be351c3de80611a2a011407e81010f962aae2d689d713a235ba193c91909ea1efc33a865901c61fec44487c303220e741548aab00c204b41938d5504892aae3e181910b260e5c1ac839d0a8215646a48bc70d5215ec108832901fa2aac02b8c2e95570aa43ba8aab16091036030840c923313d43df867507d6038c48c80611ad210361e885ab0819246633a89191a821fea48cc675061a044c697878110ea222443287c90a06063c0c88919178e349c5c683969a5f19d46988d6b0a06351c3de8d2f0b2e116a6b5c6751ad935562d6888a9a87010c09647bf81c6355403084f51ad60fac3df87fb0f66140c0c8852f08ba251420747bf89ea35ac3df4c918b5a32423dfc7bf1a8535be0e589629adb21b43ba88e68f7f351c3df4d6b9aca35524dfc9bf065135a63e38d47110d359e03085ab131a103c20683d512c62d5407e812f016a255a6b2c061020a24c26a0c5031a81358e6a187fa9ac3022c0468d5f871632a26aec0fd0259356e4318d598a06355e2cb83df08b5355607183e9148635126a1c86d1a8532862a685d088b7116c6504c9188de103a521c10514852b1626f8c908f7f1ecc3dc87530f7e239a02cc675020a290c6a9812d00b20fa2203c3d10b4e101a02cc0591589354e33a81051aa304b409580ad12ad30ee2d38c3a9a9f0b6c6a6c4371499351e0c8891499c702942974a0b88ba14c2317c667158a282a071c0e30c5e12cc4538ce3100e0ba425e888f1132220442c886b0b2e0f7c18381dd03f6080c3f588a10a82294449385790ac22b0c14783c30bae1cbc69ec73f0c31338e0718839113218bc259888f114e12f443589c7114e12f443583df0b2e0394080812509361944326857d0422240c3c78d3d0479271e1ef8a510b2e21643c6830d0226338c3e78191178e0e5c1ac8329042215f4327864d0a920be424b849b01be14144e34ce387be220442c878d02260514671804b07ea0fdc46d88f1086600a46a38d4b88f602f424d4d478a8e03840df857c9a7f07c411e82b30582025269ec9d71155338e69d812902fe067467b8cc2937f05bc671838a8a1b087c11e40e381c6143417489bf01fa284418349bf81c618bc28684bd137d28460f982010fe526fe174889307d221844df888507be0c1c0f981fb0402080c3f087f3112224dc56d89750422225c1948b9909be28424dfc67512d20ba44df8c690fe51436071882f0c5e224c3fe850d01ca04140808125097a22143fe877b10c2165c1ef849b0ca219342be88950422275c378c9030479143644986f10a1a018469e450d910a1de4422886f061a21842cb83df19de1f145e38ca10a12143469b8b91072e0e540bf818d0252012c1fb83f5086600a42a3857d179e06fc4d04b9186b21aa45c883289a6f2f1c17f82f701be192c32782db183e15f4699c6c90e02085a677c779108a044c0a28bb98d0a0d8416c88db067223c419b81c119dd1bc625b83e90cea25a44df87f300ae34f2071cbb905d2038c37880fd060e32760f982010ecd1bc6071862f10662ee4259882d0a0612f441682e9104e0f7c18382031062125c56d86490422327435740e39772038c08280fd0de1337e0f982010e991bc6174830703e607ec10082030e9a337c2818d3e81c712f45dc84b305d20bd43178113060e07740f981fb0402080c66f8d371a66114427f85031082217c3ef874d110e1f0c05d8937032204cc4b28c5707860f1c2eb87290de2038c0a54cdf9732337a5dccd471772140c259882c9773351c317883317720394082882d097a2e9c4134ca1892e192432686af194215f25dccd470c5e20cc25984bd105a209c2cb83df15c20d641948211177134e602b8d38955721043ba881303ba08f4108821b0af61d342a48aaa9233352424e89191a5d352648c87c29a8b34cc22885031a89351e699850308a212cc6a2c7fb1a871dd442088e69a8324643d94d3f92321d2269ec12902fe2fca69dc05d034e04a269cc12919e3067467849bf85e226fa69bcae71111) (ReplayFast.packedGroup 6 0x335e25e8b7e9923017c6484cc78cb6331a541c59f15052a7e0d88a9e9433139c50c44ab8cd612aa664c66b19ad32062ac8c80938f0d0c4a647dd867e1f722fec5fb0bf91bee2f986fa888f111c4e34b2f85d22cba525c591115e292c6644d1b80ba08f2671c2dd05f1042e022810b0129334e5a8831499570acc04a4abb8b3e2aea4f9c67513e52cae16f8a2c8b8317042ab419b802a0034655415d82ba066a0c1c1831655332e19b8067838a0862026c3b1076e1572015c06703d201340154c998b5a275c5fe821f047d04f6083813d01a12ff62d689d717fa025264ac21b047d31e62e98ac298cf07cc3ec4c1f831a1792603c0a5013e0fda5fcc1fb180d2fde1d983b70af12eae100874895f307ec0f982010e6d268e5c78af90d5907e60fc89a28413082433288f2955b17dc32248ef9416190214fcaad08962a9414f88ee96c708040f9801896bb30e44eb823c964f25341858305040207ec176873695bf0ba445e4abd83e608043ce4ab9851a15ea52bc09d0239290e427847d0ca527be032814889ef13dc35184e30bd233d24f6c6c90db6014a4dfc09f003e2e5243fc84f05ed21de34184ff0d5d051e5b38c95173501660a380590f7f25c4456477b85f22d9c46c835b04c1024e5b38baf01262e6a130c025107a02f4130445b869e0f1647487ce80b301640a38821107213d43e7835b11ca2262193c1df10ed09861ca83970dfa028c142887e828f0c9c0a38a61112d081e3328306828f01641938817137e1ff44178367028e2fdc10387bf1485081e3bd8c3305da0bac63387f2828f248410387e10f8a0d9c25984bd110a0f9c43081471126225434285a3171e116c356414785be1a141b38779108a21bc5c789b113720ce40ab8c1f0d5a0e541cb821301ca03c42dd826104be04e40a382ad02fe04a44d0892900960f1401549bf864e016440b882f09ea1f1416b836711b220f464c8395072e0be405e81bf050a060405180df134124861a788dd923a2844185482991221c862a68cd28b0315342f68a56864f016419388090e42237441b858110512376390832700b220241b8892117ee2372490c4b311bb2b844164721864e1fbc39089be905320b41b889ec8e430c9c02c880906e20c9c390882d00b2202428186fd13321ac410886490c22125c1ee8577106616242d28827064e01644048721105a0b5c3b188231052044c17c82f706e2009428186fd107a1ac40df80f101e60a3c07086c9031e1b9a390c32700b213d440487b709260b5c3b1882302260be45e380df05ee0dc439046eb8daa1baa390c6fd107a06fc5938abc864f016449088dd0b021c84530832711191c8640f867906c22b7a2c0c4b308fe1244390844313de054c27c84cb17f230fc32d82eb15ba129c1aa83bb02062dfc0dd83e91572160461149ef88fe12441858305123a2534100865b177e0ee246ec9211556016449089c913de051446e49ef82260b5c17c8a6116e21e2464c8b6316b92726530881e8a131efc2848483179124864f78bab17ee01644e484f5124234925fbc47f09ea124426f872117ee2fe461f865b05d62b742538bbf077204841008b7f1a5e08f41f48581048d30fe3df850897f3003c61f4bf782e2148a5e4c3070406346a390c1310256010c02b87bf01fe1c824e4c3610d0a2b7c23f89c900c224c45bf80ff165e14224e4c47f09e212443428c11028a0d843b086af09f630fc5fc89c907b6015c6978bf7103927be02c89ef0fda0d9c27a8cca864f140c1934bab93de12cc02c8bab06ce2b9c6714bab95ce20524f7cbab00b213d446ec2d706ce0be464c8b5d13de31e469388e5072e0e5446c80bd0f72066414281bf004a23725b1c8d9017a2d8a409c6e70da62f244094bab80b22eaa697c13117ae02cc0dd4d2b86ce0e5a694c6130b7928a62c98a289a3f02942984d15929a2474607876699df260c41a4ce38ff6338c47287c299c70d3c48e8cdf0615332e47287b298f3114c22886b098e3077c0f280e0989707fc4b74bf780ae31a4123823d15ba16b45fb4c3f890e03fc096806110ad2fe60f98c7897572044405875f11cd21de36488770dcd262642781df05ed081e1a68989061624741034a5994b220f25b7cb6f0d5d2dc642a867915f51c8617583b888c3185c390874708c21b5a5acc4df1965107621a841c96970a141448b5906251796156839a883b10742f24add8cb6312a50cc4df199520ae0c3882a940b00f401f8318938f00cc1ed470d8146338a378cadd07e5116e30882110b110c9e3428b4a81c730bc01a849080b30c9c07187f9100e20e444c845b0f9e064402c867304460e74154839706b233fc392832b01fa1cf416a80570de10166193883901c6116c3e788990e1a01641f5806102622f5c0dd80b51432103a386c8a710d60fa45f0888f0ff2201c0c88597072e0f7c5e38a1b10b21e344e380e50936194432682f905ee15f406f81bf0d9a2c1222dc3271072038c3fc88070f1e116c33982230e1a30fc07e8101140a0f9c5b888a109ea22b45ee87eb1756015c39e82ef0aa607c46384bab8f1e33ac4554b9183ce2f1222dc1450ff2201c44c878f114e016444783eb172221ac0308d5d17ae116c4554b9190b21e34089859707be271c072849b0ca2193423d82f905ee15f45b1c02513b306fc070491985b60b74070432781c6)))) (q (q (ReplayFast.packedGroup 6 0x374e45382e91446374a6e8c4d311261ea425d87f889a7134c6e88dd394c222926e8c83309a60ba451184270f91134e41988a71b9e23546e8852705d20c1c337878319ce345c61988eb03e6021c33484d312aa155a6e8c8a70f52065c33782e91ba132be26f8cae9ba3229c3c184df09e230cc6578cf707a5373e4b888a48a0f07440fd81f304021d2c1aa891c86eb0dd42834d1b9a5e1d2a5e8c2ef0436346c673415781fa0bc469d8ce680cf21d43c0867f06b60b7c64d839706260cdc0ab828501462f440334dcd8bce17d400649bf8312036c50782f9073a0dac1b482db05fe26fc08f4dcb81aa338a4eec0610b4a090a242c4850946277428d8058828713540a14dc985b21a143294c49840a3122668c5a319a22f326e3c48701fe12a26e2c3d9041a081c2b6424b87420c9409541358d0a0ce44dc8135026e092a6e1c1b10759370621e84729843194c62e8c2098cb30bc248800918c9308623d847916ae30a461040f7862e0c4c0b280f68e170a2c01289b906721ab42dd81c1017e1c2a564c28b004a0dc44d88b8f13721ab405e81bf159132c62d48986984b0bb45e443d38d22309435d43cf87a60f3c6584dbf969e16ac20689e503ea0eea6dec025172936ee382821896df0dc45b74db98cfe194a6dbc04f032a047224fc49f07cd265e2d3899698cb00bc6324db588de190a6d9c503093936c653087ac9b0313d43c84d258f4a29843d684f5084e1e420b1c3750672058c3574d1389be344a475c2e911d5324e337832b14aa29ca1b9c29d04a90a2e1b9833705161ab263ac5a30cd6324a5a0c421085a1832596c21b1a492ab62d48aac94d300240888a9e934f0ba44d3496194d225820a8c151185636020a8c151165a24743ec4b2d82a224745a08dab0e8505461808d8103a2054449b80e512e2207c63a8b2c9b5f0aec5b0823c93d717744f54c6598ca04b26a1c0451a85360639b87431b561f6263acd7d03a319bc17481d1185a30ca0e8c4f309c219bc174814503a2333c6bd8c7519892e0e3a585930e850746174866f028a07445c18971198907461748daf060e12444cf815109e61384274866f05d2074401a8c2d1b020ee400a89370d22042433484d312a936be27a82e90cde1384279848f12e22c9434886690aaa0c1c633899f02a213a433782e9027a24dc6d7810909a61af24aac5c70d7107464aa81d09b5f0e1c1748483092236bc6d88109126e05444cf4db1933e0ba42748151126e03f42604daf890613cc27080150cde0ba434886690b8e13a424884b10a421ae26d6c16d021d36ae2ee88c29b03022c09e83b897071a445c144d38a42134c2168d809aff19fc34b833702ae0e541418263117d329610185a9048d2dce0d98cfd00b12da61ef85970af9273e0ad8ca491eb0bb45e6822319b229cc4ff8a5507cd1d1622987450c3121f643e88f5103e251c44b48f591ea2da434c419383262dca47ac87d11ea1f844a3c35b11d921f64b8881f0fd20e3c4a3887d031213a43e6487d911a03bc3c4885510fa0e7408e8119072e22a415682ab003a0d641b286d30dce35fc5a883ed062e0f9c10889cf114a0f7c109849b08f61b3262fc3b3076a126a47ac67f05be0d6c47a4bbf86c626761558394928f12bc28b847f128e19b45df8c5f0d22267435c88cf02ee0a9404a4da98a2e19b459c8c5e9b4f17d43224a69923a2be22f7c5ef14d1369633086c28d8b0bc43624cab83f628d2551c5ad03fe0f4455140af815e32ac11f4da381ca13ec24e4d579966355a66cc22319b1368611789fe9b3f036c5ba4d9d83ea08fa6cdc4490c1536660df82c89b2f073c1794d958bba2f0e0f38c56969b12bc5a64b1f83d62f0a56bcb1f15ae17a43f3405580aa07f401b49cd88de27326c9c959015a09126c8c8d7102d363e46b881c9b1b2c6c56a85e91139362e4a68c0f123a006205cc2390171362657c83029b0f110c2ff898a9b0b0d6c40b4d699ad21af26c1c1e90abd36062ab86689aff027c4834d7b885e35ea6bec35b103d35ee00a8d3689db1f342768896962b056c58a406b90da01aa4d3c109134d01ae42087751251008e138826f004601aa6bcc66f0e4935de2f0869c9aeb2bf433c887c849b0b9412689b89ae717cc3514d7183ca0bfa4c4c9890d9935be12f826318ad35b62ef855c956f2adc31e4d6b801e001c3ce4a2f86260c5410a8213145d35a627d852c8a0f1a1409a8507136e0ce26b1c68d143135862f085d90e513576372872b08c9355e2fa8566974703bc5d14d55890630ba5b7c68516de26c25d1cba3145925fe03085ad12fd111e22383db088a09ea5a7c5ab169d352601a83b88def1b3c37b4d4785de1d526a2c20d060d35062cb859310c5319e1008c668083010401f857c9a7f034432c89569a730b7c5c789b90d5a0a3c2dd8ccb0c2e1c1c3a34c218bb61572588c685162117363398c2083b317340ec85569a6f003400b8b06982330443f64aff82b22bfc325831499970b7c3428ccb171d05761cb839501460572193c1e5064d00ae06c802a87eb07d41fa4d078ce6341a19ec67f067934363398d0c99cf19bc673402b878e00aa230c45308c10fd617783f496bb30b45ae441d889a1072666c67319992e0623f8b809a1b167c6864d2f800e34e2692c0111a7d0cc6339833099a3196c6684ce580aa339209ec2f10279) (q (ReplayFast.packedGroup 6 0x193c17082e3085e0f840e2884d00a623221f0c3e10e360862217c08d0092011c10a87830b4a1d642c4439b8022001c00787f3011a35ac07783030926130400e849909f60e6c1fe873d06b210bc3c1866b0eb21b0a217c0111ad60234077830309261304003800f0fe60ff439e801d116a071424c850509f60fb43b8842f051a15d4426890700a70654029442f86b20044003800f0e7a023448286110d7d07162b8808d061a011c0088007001e16445c185730f0e0f4418b8a9505ae1d7464b81c510fa1d9a00ec08d0022001c00787f307da03bc3288a2d062e10bc282801d032a0474029c0a10a610076146877100721b9436c876f0232047400e80528edf0044003800f03161dba217c08d0ca228b40778317051a11ec3268011000e003c3f9830307360ff439e83ed09261274217857304261e3c41988c9109a046c08e80dd004a009c3bf484d811a007400f8021023223443bfc561032e1d743bf87650ea224d2419c76900722c544e7801d13d91e3e0ca8a568c1f2b0c014855c885f0d643c187590cd6022c36184cb0a410ff604680ef0a0636cc24c86510c920c5c5a385770c221e0c2d2860e8737023407780470cba195433b839b0f1e2d1c2818db30c2212641fe865100ce15dc18b439b8d1620ca181c08d009201141818777094a13ec2178049008a247a181c08d0022350c6b58007001e1fcc3b48771007203bc18181971166046408e8531003a0284412831919a60e6c14286e6904b0d6c04643038022350c6b5808d000e003c3f9876506061d746cf876f8e9213d4419476181ba2d7a3acc6210f0d0c0e008808d000e003c3f9875106062cfc3c74751868620ca181c83309be248c2788302885f19b4495878e838b16442f98938811b1d8404687510cde022c6af87610ea219bc3c781c514c21e2a0e2c1c506921d4432a86a3190e138c181c42f0bd21e1a0e2c007001e00443a48761008e1d44337878f008607143ae893f0eb20c0c3c58787192e25d43bf43038ec21d4432d8343142a0c0c3bf81dd0ec21d4433980670caa31e435145b58caa252a0e2c761008a011c19483590ea219bc3c7868505b20ce409c8137137219cc03386750eee1e1c02187690ee200e41668245047a16a42d681dd0efe1dbc17e8965124e315c06f83c3038a16d446647518ec20044003800f109a1d4439e837f19511d46342884d104a1d7416c88650ec2011402383290eba01240218011000e003c27a874914721d445f0877702520d640088007001e06d44cc87f2909b00440078007109a1d9a432c78b109a1d943b08047008a0ca41bf8a610f1d21360238761008a27d43ae804311b6077411e8873065120ce4b8878a904b1d840038b2f1859019e033889309ce373a40dc23106511c3e03081050e1e257c67e48018d0a2b22385c6850e151f9624781308f930d1c63047a999fa048c4af440d897a10323c0cb1f0e451c3e25b8a7080cf019c45144d3897a2d3a137c4df15ad019e4b888a504de206c033880105ae134c41982cd104a1e043d487c9068e1c3a3e4c783074a0eb40d88995114e1a1469c478180ce200417c80db09ea1f22137c4d310660b34412806710021e041d682d904de0bdc3e481e7068a1f923c0c4d3106620943c087c904df09bc42687a88f03019c400878317161c3e50087e48c2f11bc04485ad0c8630044e6426f89a620cc137837f114e1a14033880105b21e0c53c809706b221d43c083370516058c56686ac84df134c41987830562229c137878309a620cc16680610b5a254c67e83aa85630b34560866f0dde33f463f8ce684df219443d87c91a2e2224281818f00ce200441284d3106621d43c082d912e21a14578828b114a2d1c36b808314821d1c38787e50c2e0ac40f385b3049e09ba43dc4d310660b3441281a91582229c3428caf0b5a0fa443d835906f62664357888909f619d40828b4312d2346a657c4d310660b343c18caf048a35a453c8321153d35a62698833059a06a456088a710f62092657c4d310660b340d48ac1114e20943c1805d14f221ee43d8349068a22944ba87e49833015c60c4ca384363672412c8251945226e06e8d70904b226c033880105b2209443285a709a620cc166884d0f52018412381dd00ce0bdc400484d80ce05d440048258b52134c41982cd07da0fa40338801104a22942f9863d0c220b64426868505f2036c3d486ad168e0dc44448be1103521362d48825114a17cc2698833059a18f432288a70c3a10f4657482589a620cc03388010f0629845ef88a7104a1ea2269c067100221d4426878111ce134c4534ca399461f22269c4d3194713d46e744d389a6206c33787c9032223941ac8971114a1a2c6b4450785f20b6c17f81970232047c1cb839d02ca027c00f8ca289a7019c40082d710ea21343c0877a80cf141c4498dd31066134c40d806709ce2292283cdd31066134c40d835b11ca141a6ebc2ed126d141e6e9883309a6206c03387c9114a0d3c283492b8d0a24aa6eac46b0972101a412c2cd104a242c37783ab012a05fc50589b49ba7141c1a18dce9a730dc469c4dd185720e923a5c66d0d75141e48e894d181e1d2a269c50709a62dec4524973875a0e9c1be80908a0f19fc51a81fb04061f944b9889a89a7374417484d30a0e0c1a269c4d309ce224a6e8c8331ba2229c6e98aef0f91) (ReplayFast.packedGroup 6 0x295e6b2804317c129161a385fb1ac61a8a4dfc897112a26fc52b8a45071e0bd40a2835314be1a2c63b8a18948b13d43e282c30bf60e3c52f868b09be28642788a890c3a18f42d6804308e602240438a7314e22912539cc350a4219bc1c486be94e31d2c5f088ce94df1504523881306ba2f3c1ca4a5f871e0164522c1750f4926fe44b838f112a29142fd89be94af13d43e24a378d1628da522ca45071e26fe3bc884510de286427a868d0f8a26fc51bc3fd146d26fe44c8059137e3492523c35f03020e5a522c5f30fc228044484a37822a0fa450ac6bb0d7218f4674817b052e23241c443a9821a05dc0b683a8942723f41d2837b12f1280e43a805d11c127c647083aa85630dfc15849ed82020ca243dc22310f5279e697826182020252007c00f04c1277e07789b0852b013c51b40b3874e0a540b680b301291b0616586c08c0f097430349dd88fe0fac334497389e2137c5374007800e25ca4edc00719a91c3e003870e8f53001c3d442b1800e0ac24ebc00716e50f3e00383ce939f001c6784873800e21ca4e5c007192526960038b6e9347001c6a4499d800e364a057c007015d26560038d369327001c5fe498b800e32623c5c0070f1526160038c328ef7001c3bd497b800e359a198c007066125e60038cfc92ef001c679475d800e1d72113c007044d1b6600386d88ce7001c3394963800e30c24aec007156125660038bd292a3001c4a84621800e188249cc00716a924d60038aec8b3b001c2ce4923800e275a48bc00716d524160038b0691fb001c57942b5800e0ad21dcc00707710efe00383be8853001c21448f5800e258a215c00708550ef600383bc90af001c42b48e1800e29e2468c00712b123260038a729183001c4ca48b9800e264a15bc007056d1c7e003871e916b001c4e54095800e0252048c007012122be5ef87aa914f18bc0828ab4886308740ac41938326229a1e6c89d07820f3426f8721086229ba453c2d905ee077c17c8b011b7a0d744ce40f9807a03e2452c7b516f22072451c4b109451eee003842b198901264b887d9114a1cf4003842b14322fec024868b0f761d343368b0711d22cba3ddc007085628645fd88a30cde23a43dd48a5800e22942158aef17f5229653087d89147001c215804914762cbc583868b0e7a2b9c50c404980921d52449c5ad08de2eca444c3e90632088c0a1461786860eb22b8c5710c2d07662b881d880cf2aec033487b93ba019a43accd100cd21ce47a806690cb31d4033462d8ae218b2426ccd900cd20ce6c38066904b268c033480d93be019a3c7cc4700cd17062b885c08f17348403345cd8b9a019a3c3cbcd00cd1e0e62a80668eff2614033477b9a3a019a3bbcd2300cd1dc64bd80668edf346403343318662019a3b5c91700cd1da666380668ecb2304033475d99d6019a3acccff00cd089e1138066895712ac03347519992019a38dcccd00cd1b9654180668db3341c03346739a1a019a338c9f100cd19ae62680668c632694033458d8b1a019a315c95d00cd189e50180668c47262c033462197aa019a30dcabf00cd05560aa80668b5f284c03345a592f2019a2d1cb3300cd16865de80668b3f297c033459d93b6019a2cdcb3700cd163e47e80668b1718ac03345899516019a2c3ca4500cd161652380668b07279c0334575901a019a2b9c97700cd088611080668aaf160c033421d843a019a112c22500cd0f961f280668aa7188c03345518c4e019a2a5c61b00cd10be2a980668447088c03343fd8cd6019a1f5c67100cd0fa62d1806687c3167c033439b8b4a019a18cc67300cd0c0e2ce806685c3168403342298ae21daa0e2c571045106162c7806682b3162403341518b0e019a0a1c58b00cd046e2c28066822f15c445741158c42019a046c57111c1022e2b88556810b154403340798a96019a029c57107d5011e2b88630808b15c42d740438ae20fa201cc8b900cd00762cd806680230b3454e400f82b20e5a003c00712e2139c3c54007811a00743ae82d705ee0774023808d003a1d7416b8011000e003c3f987690ee200e43bd8766803b00740458085008600440038045001e014c3b3805900f204a418581bb03f6080c27a815080f3014c00e808b010a010c022812902a606ea029c751000e003c008801d060612cc3bb87f3011a24b4182866112e21e2c59f873d09be248c2788ca71869007604682df00f21d7400e80111ad6001c007804989ea05d43a4401d80a6004400e877708fe001c00787f30f1601240088007008a003c2968a6109f61cf433684ac81ab0d9c476407981aa004400780070ece014c03c40d580a60044003800f0fe61d4400e877708fe0124022852d09f624b42564079904a0e5a023c0470086035411e405380f21d740bf80111ad6001c00787f3032e1d940c58749003a014c3bb4079802235ac03c811511ae023206ac2cd0f0d01e60088d6b003a023403c875d01aa045c46b40d58022001c00787f31ad6023418a8317003a0a3403c875d030a065408d80dd01aa2ec446440798eee001c00780110fe6062c3a481970eca05fc029c75108fe021402480470086001c022800f127e01e41828143153100760088007001e02343f98d6b01de00743b7811c803b0044003800f0fe602346b580ef0606124c260801d0932141445a83fd0e7a0fb41cd8a2d0632))) (q (q (ReplayFast.packedGroup 6 0x1cc459c89a8920721342cc844d88a2113c226849707e611dc492484d90f2284c228844f095e12ec25c886d0f4221741f3859f10e22046481849d1aea03bc440884d1021240e2cc89f88b3f240c509859f135335d44404303860601e44d448a387ca228a4fcc451089e27e2522c46b0c89240e2cb84511206220a51dc4df0a42139a51bc4df0922148425d4a19884e139a50ac4df0a46139a2d0c42f043a1682509c451089a14a42734a1186e2332a145c6850515058e342816282b7056c57f49d7807e34ca462c4211aad20962d68824858b12dc16246c183621b0229ec08913ad149e2d48a948373149c0dc41bb8a4e06ea27cc52709f1130629384c088e7149c23944758a4e11d2291c5270a451486293852080b314f402c41b3836601620dbc1b700b1068e0d18058834b069402c45138a26016226ec4dd00b1136e26d80588a7714ec02c41b5836a0162257c4af00b112d625a8058897f12fc02c45398a720162238c47100b111b6236805888d711ac02c45378a6e016229ac53500b1146628c80588a2b145402c45178a2e0162233c46700b11396272805889d713ac02c44e989d201620d5c1ab00b113be27780588a6714cc02c44bb89760162273c4e700b106be0d78058897312e402c4731802e005400687308f4b280c44045a187d60f940a14585966201641f687a510f20fa45018881022a23146d483e70b0a056432e82210b420252501c68515f927e624b89038c9a114a3d2c9f91406150443888790f4a240a3e2c4bd0f89240e501890311021934228804310ba220c436866d1699260e36d8050920721e46ba8a030a8221c4327853f1206260a501ca0310e2164c2294a0390f2114c2cb885d0f4a27e65988058904b0b3452447a587a2375425c87a488a7113c22985788be3321c2f88cba8f030dc441245e38f02178a4fbc2c1056602524f0c979043e27e44af49bf940600e24dac2bf067e0e924b0c25d067e2582007c2d711b20be4007831493430a8c0e249218b5a2f2a47bc25b04f51156178845491bb0d64507489983e608741f488f6912f0bac44ac1f3060d224625186bf00860452442c611030921ce2d589f690df0b7c6dc486183622aca284c4b30a11211602e8246905f0ba42e646d98736018436c4817909a1d7403083e68ffb088c1668a5511c221d23f9c2910c311f86221843d08211f161e8840d0f4b014c2d2c47f092101664b880588b17153c1df448980f219a21fdca13066b068445a42c587ca371a125c5f30b5d08ae1748d44831b12cc6a94181822a1ae202cc9bf058a08ac40b8059105e092c3fe8897108a36142c58203112228440ee834d0fc21e943e28181112a1a2c51b83e90b4a04542d085f9119e0e2449182a1136a09140ac83fb08e5060616f80bb06260c544b282150426039419a817f0302063409489a100c20f1c430422b84961ff42c58203058a21141808a11112e26fc07e85cd00b21a2c3378ce713ea0174115822f025202d444a89e10c8a02342fc8669091200522c5c24b0ffa0c1c12587fd058a225c61589bf0cca196c33082e905d61fcc02b8059112a36bc2c581c5047a090c49186391775211612588dd0ff91e9644b824b12421ff22f2c3e902b10e4e2588572858b26fc41787a5112e092c3fe8393129a0d3c3e28a4504961ff41c989bf108a179433782c48bcb20bc2f28816908b225c345824b0ffa0bac23f866d0cd2155450c45e58f4a28ec4424393912a26fc41787a5112e092c3fe884510de23741a6834f0fc21f145728873102e361416f8393060e199433082ed0fe6006c57788990b161794517458b87d216942d0858b07110e4e12587fd137e20bc3d28897069e2b943e2834d0fc222540ee8203142222445778899066a1a8451b433585be0c541c98ac301ca098c6eb8133066921ce12587fd137e20bc44b88dd069e1f1444a82e9187a0c1c3f98a1510e629ca50ac24b0ffa0ba444b89bf105e23741a787c5112a080c508898514e61a2c3378669011a1704216861d142a368461a4a738f4a29165778898937f225c12587fd06862372125c89709be26fc44b824b148a29ca544c5ed07c2188a539c7a509ea1f1406d8d90948b1e9441789db14e5092e52289bf0496225a3bcc68d010a152c2e8424b8fc220bc3bc83c1049632d46598445087622440f38895059a19144b283e8849720bc1258a9890530c64111871b090619c2125c7790fc2092c4148816849720bc247848d15622a7434686a3157612342478a5700a615342068d0b127219a412586ef1b822a2444a4abb878222440f3893c956317b42df85c50d42340c0038bd712f202441bd821f054d2a2637782cd12162a24320482985ae1f8447f82f7112207742a6898311291de63f0882f1ac628643bc8829102d2a762cb859310c231444484a9990362252545c5ed18a1206e1f4881a9513187c04a481b859a17a42a5863c8ef32a243d4877907560244080881b02511de624584f50f8a28643bc884510de0d641bf88e11132025c54f82d9064a03f418e86690aaa1fcc00d8135849a04d2544c4910917199c32c848b150604c402e88e111712a0e32c866712f206c41bd88b894f312f46df482985ae236447f81dd1051291644b89bf148929ce0ba87c494bf10bc52f4a71971e26c410c80e71605297e18c82ef0cd129164178a451129) (ReplayFast.packedGroup 6 0x1ac61028872892f209431e806103962682230c061097a04c204dc5030926281469888b113321ac44db80f30c921a0c3408313092e0a3c2bb84610a51026604c809b0a5d25ae0da83aa92030d9c00748299882139a3a4c1f7123a2bdc3a4464b92020c5a2f8c2ed1971175646a85f10d45145634a88ad10b21e345ee87eb0a2a298c035c5db0baa2e745e3806a8a2b22b43c68bdb03c6192c43585151155192e2cc86970c96191c33d867d05f2157406b87288a2b22b412e85148aaf155c31f45158a2a2f7c3d745158fd60b0c2d68061048e0774531445b8272201a169c5ab12d50a6618c82230e3611441f088290ed230e42418299124627dc31582d2838304e44038417115616a42f984f5197a139c3e7858113aa29ac628854d038212340ee886b0e3619a450d867505520bdc447863d0c9e1844566418d87be012c51041398a2a04e447588a0827329f40c687af0a2a116c4568b990f9e062456f87eb15e628d40ee839d1586283c15582ad0bae177c135835f166a04e40a64af38a2a0ba43c38359031a1ebc53e851508b622b45cc8af288b72bf410188a103f6116a579ca0f0f9d29f63df8af31071257633a88e114fa257257eca350a292bce1a18c588a2b2bcc62c8515068622b228acaf318b20cfc3f588ab059a230c2e985dd1142080c64b85a90a292bce41c882106b606343d788ed15e613a43e74af386b6283c3d7499184422642576c2e9044630e43ae49eb8bbe175c4f54ae987d2088c0aa4a1d84da078454a814c942f0a3c3a249eb83c2213222dcdab0fd5063650b81fb0fd6304c62c830103ba2ba4450885908b61fe40c680fd097612f444785cd10d6164c2a083df14a2249c2bc8ac3051e177c2d9861b1a79116e57488a1142e07ec3f581dd18b226144108a1d10722bb443580e30b3212ec4f5845b11592bb650e8ae91142285c0fd87eb182631640308931097a03ec09881530a7a06ec2738dab1159287662c83430f7d285e6158307146a0b5417588210e7a015c57682470486084450e8a1710712bb64c28c2b060e0bac39e8cd700ae28d44108c5915d225c44568343069e20e43e78af3008623a45764af387d222aa576c4bb18ca04c429b8adc95d3080c0408c59060e0bac39e8dc50d421efa115c2030016015c60c822b04860aec0e2428381fa34ec09e8094805300a401382fe83830bbc178873c83070b6419b8395072e236c4788dcb050607040c180250d991dc633980fd0ee12b964918640959b165c59e4ac986b6003a560c6850671172e2c988788877159c21d863a8a2b15a431e82a30b95060628a8180957f211404a4abb82de06e22b8c2cf0ae129ce1748d0891fb1bac329444f91fa113c5394ab183d20f1c2b04a9d81e2126a54cc8d50d752a5609b8139109929ce1d283a7034a0242537c383012123e60fd822307d223e252ac35f16c9291628b84a2945f09fc13c80a9135305bc4d442b7856e1902509c1a5036e02522f1c3190bc5280e2d6863c93f30d0c20b8d7293eb0b7c1ad8c9b072e028c43649a9853a025249dc3df124e08445c4823c925316b452249258cda145c35e49179246190a2adcb1f0ab60b7432980c305f1114618c8450920f038c0988cf91465240e5358cc091e7139426d8c5a829704dc069814a91cf0ba418c866883030ff40c048df8cda333a451c3eb08fe228a466c343061522fe1e588818e2e151a2f1c0fd13e901ae03585e2801f01ac007413580d604d243cc06b14dd064e03581928a0f01ac283487180d63082436c06b1afd21760358d60909b01ac466482b80d63572409c06b145d20460358b92830701ac0c1415d80d605723fbc06b10250c9e03583268f4b01ac45f414780d6051a049c06b01251e86035882a8ed701ac473473180d631aa397c06b17c91ca60358c288e4701ac5ca46e180d61b8237bc06b17351b9e0358bac8daf01ac5ab436f80d60dba369c06b15d10de603583788da301ac49446c780d61b1a347c06b0da1186e035872e8b3f01ac394458980d61b5a2c2c06b0dcd020e03580828a8f01ac39144d980d61b4a0f7c06b03dd135e035854689a301ac483449f80d6237a229c783044627fc1f3445184461daa227c1b711c111362d4880288330a8c320415f807a057c37b44178d1a1a3c659865d082e1a7c2b344178b521a344b943fb87f623f2187c64f061e2da2209c4d119090f3e26b84d90cd107e6101893a8103080c615407f89620fac1f2861b099a0f3a03ec1dd11b501ae598806b00fe21c4509807d0b2216642c9887910ba11ac040854b0c86248c28c89a881030204035407d80d601f428b87a480fb21e4035807f10e2284c228844f10da01f425d84b9093e1e84408885c80fb21b403e844d10b901f643c806b00fe21c42358a031102146403e89230b1101fe43c806b03f201fc42e41f987a2169c4ea808189961394398407f80d601fc1f684af093e167c436407f8b0a1fdc101891680d7139403f806b10f2020442e8a1303f226a214bc20314d507e62a685e70b0a1fdc30e86910d7e17442d4863d03f223cc14b8254810301ac43c84e507a2169c4ea807f89b61cc2035c06b10e2164c03ec54108a501ae5098879109a139403582e108d6016426d873114ee152c46886bf135101ae42e88710832105c209808100fe01f4481806b07d621e42728a1309b6)) (q (ReplayFast.packedGroup 6 0x96610d81f3048506f60c781bd00ba0b3c12381cb048a07743998211040a218c2a08ac30ba62ada0dec1bd04b204040d184bb025509660de8923012a087c11f8245184e04fc399886305de07c467387db10d625d410cc4e710d106f60de8863043228043ed82270e66086c0f8823e844f015c5464219858628043ed41bd800e209c022873318320aa449182bb1436040469787bc831f001c2c885970b26219c4138863008a04fc0c7873318320aa4491810113fa04a20c7c5970b26218c04087f501fa0bc42c88867027e24dc094816b124601f4123413f808a015c02e873301020bc407e87f519ce21ac09f822d06520d6449b813305b22b0209fc057008a1ccc07e82f100ba24dc0c7832d1986195c09f8902831f01740c78173047e087c04a418f81fa0bc44918231187205cc32c80d0808b0bbc10d81f50df2328c14982c314d60962003c0450b3a001c11a8121044d01160228953107a04040488095048a0c8437740458432011438785ad00a612f40de8409056221840c742b184321c3c02984bd081206d423688e10db106f65f185ab000e08bc11b85910782268c0e681bd05620dfc6bc42b18e1e086400381dd08c206c44bc88e1054e184449e88a1110e1a145a341bd836a1f920c7c43d08e901161928337031e011439e82b10031011610c800703ba07d40f980450562236c403418f866e0c9410c804317c20c742c8800703ba122c3ba88410e9a337c3fd81bd03e207d43ef888712ea150444689db0f860b64342867305160dd417e89651586317406b83c30bae211c366818f09b119ce25d87a88917122c33947a9836a001c11b896b15662382245cd5904310cde10c804317c20c740038201040a011441e82b10ce60cdc3fd8d59100d0cde10c804301ca001c102804505622f84245888f066e2a0c3d480e2866f08641588007040a22842a083df03fa1fac42c8031003608dc2c8811307560d6447080971096117416c89bf13a6277c343824f066d277e1ef85470dba01441fb49d3878635b24dfc479093525be59d8a171709122e10c8007040a07f400d804317c208dc0ee8d590eea221c3ef854112ca2b0c1e185d705b21a146e4848b05fa030c07188470f52289c3574673836a12ec098431d800e0c9433987330402081418e4673800e07d40f9831d863a1fd2192c0fd10790c760038237063a196441e80e3064a25ba18ec219008a0ac4435804317c2217c003822f08aa20f418e87330e4a0d6433988e0930f2b8425d431d800e08bc16c8219008a0ac4435886310761db411b801b03fa1f6c4ba886909ea1ef418e832b06b2238404b8134863b001c333831d01c625be3d483aa907b257c4bc81288b3b001c116805d11c20ca2003c83d0b3a001c09448b9900616a43ff48b18c8e15ea003c007107a017411889f0897f018425f812e8b3b001c10f88b0800f20f4003859d01220e7c4f648b182020c843778094907b22c44f046d987562f64048464d89961482198c3df16d2193424d4219866226fc36c82188b3b08f44f0822780ba27c210cc2191116089c3c3859d06b20dfc455867395c2188e25d8860844f08641f387830662088c33382f105de006402b823d01c61ea41d5831d0251086611189f3020a089c687410b8f061dc422886730ed21e1c1f3805d054a042a0c1c68506c2060a08bc9711152139c05ec9711152292c08b89df0f56086405e883d103a13d43e58a1b11ca0a1c3c285ab07c2219c52b888b0c460f7c60387a4817b02f450d8af2817b277c3d58117149608641f085ab10ce188c021897111521e1415589a11172295c05e888a91731e144ef87ab149608641f085ab10ce188c15589711152214440e8d8f11b20c9c06b8a448c472d9c0c3881d072e295c0b28169174e222a10cc9711152188c52240bd91b61c0c36e87170ab221443c281dd03be0794366884f079a0be466e80bd07be1e0c10c8a3d103921164b884f51151188e472835914360aa45258971115201f431187e7107a32044c3881d12de199442288b88c47236c5e388510f0a07943984117949625c4454859113a6219c4ef87ab022e188a4efc971115221443c2850701b62912311c3d10ab22a2431184df15a9274e4e9849314960fb42cb83e70f06277a4e9c9711152292c20b888b08fe274c43385970e36277a4e9c3d112e617b44e94a4b913a280444e8af311ca286c14382a9107a2074428878502ea1dac52388db0f5622ac3d281dd14962f4404b80a519ce199c17880191702335c02b888b10ce08f449d822295e725c44548a4589ea1f2a21bc4af08fe19b4522443582ea1eaa1f9c437086a0fca510ca21103929f60d981a3012928863c289f4881b01846b2840d00a61dc2035c06b14c5281624183bc8e63236c52a81df0d9a268439849df907a20724dbc1b30129268615682ab09b120f64288785159101ae035869c850b039441e4265850a1e9208bc7c5022d05760ae89df0f21057659f82650f6e0d9c0898753171e24ac39d828f02b9099613287b313420d0c48e89c7175623324d0ca610f9909964d087cd05ae1d4c3dc837111b623c446189b904ca1c2a4d0c2d702262cfc3e589a1036a0b341d68b8f068e084417b87b103ba280411f85a90f8d268616b8753167e1edc1b3828b02ba24aa4ccc2bd07d2088411f48b1857225e2439c0e50259) (ReplayFast.packedGroup 6 0xe14039406d80da001c0c7875505e21154337893702e60e2a0c7c9690cde04be019807395ce201a036c03300da19bc4648387065e19943308cdb00ae124c25e87f5025223444ce823d0b2208143ff864d100621941ef8541169101b666d83590066261c4034033806612cc039812f02fe33dc036412f80e600cc082812f156a018402e862f13e6087c111818f012901d603980330cea041425a80750c5e27cc10f822302ae255c04a84bf031f05ec0218aa882af01740d9812e80eb00cc25a810519b501ce019810514ae1d62036c0330cea04144b4800700e61d9c17889ff0d8a354c10f8223096e010c0364073820a015c259812c80db0414243828301a22d0c0b984d50281015669d87b28067098c337803300260bbc10d81bd11160cdc5ae403380aa098c337803308aa06f44d1888b048608f433782cf16ba18e446486610d7500ce01982b3110e0b5402a80730772006c111803300da01d463487fa80eb0acc119888680db098c673808700aa01cc4d1806c80e70154159826305e203f40ab8ce712fa01740398421028224da036c98b111500ce02a82b304c619bc3ef803305e21154673805d058201cc03681dd03f60c7a039c00917c60f6a036c423088a01cc47b403380aa268c1dc87df04c606f4445805500660f04159888704c6001c41682c30072248411e818f0a8208442bd855d0c22174c03687c3052628d43fd406d858609ec11e81d90cde34bc1908c6f04b50156131866f063a222c1f485ad00da1f7c10c8055045e07f422a874c80ab098c10c80550ff60ba445e89711119015613186a5000e20b40e08293037a1d343e181d900ea01544f3421983e20862036c2630cde0c7444583e90b5a01b422a833b064a1d3219dc2630cde115410c833783ba337c18f4325863a0acc443888b07d216b400d8c3d0ff608ce0f3837480db098c3528007105a087c10d8233045e28d43fd81c105261d343e1803700da279a0abc15704c50c7613186a5000e20b4192833719ce021c02e833b07aa2cb41608c23048e1d340fd831c87ab0cec1318ce705661f7c200840900120f52204c26319ce021c445892300ba19bc3a680fd02ae04a405a8645126e17041e781408803098c673805d03960b3c44543d580ba021c00d888b1246091c0ee8cdf0ff60dd6159888704c6001c41688410eea044c1498b7712320bda19dc26319ce021c40b888a866f0bc4177874d066e1f7c11382c311150cde159888705ab0ba43fd82d511fd0c964458263064a339c4e5889300a6088a192c66705e20bbc66b874c8567098c15980610b561dc44c6805311160c944498ce70cca0bc4358874c864b098c33780610ee2014c4bd85ab07aa24e42008ce71782021c16789930aca191218fc8db0ff50ace131866f0566004c177821b03ea06f45ae888a85670f9c3c182630d4a001c41682b30e9a020418ec1c10ff50ace18e826319ce30f43fd8007105a0acc33289e4863b30f43fd83e70f06098c003882d07b2339414987c2856716a408b426384c6001c416888f02260acc3fd88410eea2ee2159c2630f86223c1748bf911d6288c3ef888712ea2232131c007105a223c15987fb05d223ac44387f9060e12ec0ee81fb19be06443ef80fd126e1734099868506c20cec1cc826315850ace00382b310590bf6530888c856734b444742b180ba0252149ca5705b21a940e082f703ba0ac40de84bb17ae0a4a158c6a503820ac467382f905ee077406b80df037a21043ba8a1b0e620aa43ef823d03b20c7c04a8aaf02510ac617c82f703ba035c06f88410eea025c0438293148e1cc450d88e5050e1e92149c4bb0526045a0dec05700ba06f43a64293924608643a68057047a04c410f89b685030f7c62f849b0ca211ec17c80df16762e1424d828f13ae19445d841ef851e275a0e0c06f022602ec17881ef19ce1e3442c81c111e2236c14080250f9e0a4c44789d904b10a4e17889f3090e087c141428190b21e3407e82f10176001c18680df14ae24dc4478259042206fc19489d702e60a041c5425996d2249c2a482c883830bc40f78ce7140222844b881c1115907be02e80fd03de14f409441ef80ba04fe07e82f10cde0a4c196406f80de04fc3ed8007104e07bc3fa80fd05e20964435866f19ce0cb402e829386b234d212cc2f101fa24dc0998007104e1a141b08b1283df07ec615413f80de0bc4003882703de0174673886b027e1fd452b87f910be2b9c25d413f83de28044318867123604fa0f7c06f01fa0bc40038827126e04a40bf816b072e0d641968cc30cde14f20ecc2b30a1906f61778ce680df219c3b68007104e063c0de891b04b21fd4149806f0e66086443581ef03b108661778bd1059e339a0f7c1e716ee259401381ee80df0a4c003882704b21fd40de891b0b521db40c7801b00de21ac0ec81ef83ce2ddc47f8b91158603046a741d990761db416c836111b61c2c478406f800e209c02b8a010fb60b0c11e821f031e295c10885410af6184433786a500de04a40bf8971072e21a41ac8a9880df217c30887db0cde006c2a0883b0eda0394080831f06420254037803707822f142ae89c103c6174c13d81d9056213ec24c847b082611e40f7852104310ac633786c30d22096a149c25900fa1fd212cc8bb146906f60de87f505d2096402b88950e65096612c8c3d0e65))))) (q (q (q (ReplayFast.packedGroup 6 0xc761108a48805f00bc3e889710fd20e2c3ea834309be2b5c351868d06390c6e23f84af13490a4e241847f022107e648e8d8883a72504501402f87161f544b887e909ea1ec40e9802f0fa60b5c46b80db0f260bdc25e81dd00c22f5c096809101ca192a0e9c1f90fb60d4c3f5802f0fa60b5c27a868b0f620a4c17b88d701b6037c06b879309be139c2788ac70b62074c02187e70c3a0c6c3ef866d0966247c469874a863707741c587d70eae09641ef81bf14a22504164884d08be24ea0e9c4df09e22b1c0e9831a85271fac2cc85970fc615d41494409885a2b5a1a9c02f0fa60bd41a988d688030fac52c43d58b7216da1e9c365062900861e580270042047a1c5c3d307161fa21e9c02f0fa6139c47484f50f610e2e01787d30eae27d21bac6bb02f614821a9c02f0fa61f4416b87d70eae0cee40088da866319ec33e854685c70b8c20f40b381660e92017c02f06621f444cf834303f10cde1f48642831f088c1cd818e866325c43f4802f000e276c3c981750f610cbe18c82230ed20caa192c5410af62f3c1468394864308444dd8222863f1864148828907290b562bc82d50af90bbe36485790afa1c0416ac28f042d0a666e589d705b62ec2149c4f109be2b1a0e8c2f7178a1b2c16d82dd0052353209fc92703de2b32017c1f905261e4c0e882d90faa1f5c3ab84e711b6077417c876b0fd61a2c09f802f0b26166443d87da827f009401987d70eae1f8c20682990fb60f7c6a58d9904b100be3ea81d10f26139c52a87d70eae1dac3f5802f0fb6018425e813f05aa199c1778cd70e6d00be0e887d50f2600cc27388db03c629543eb87570ed61fac16c82f9004a124c1f683e7005e0c7c0a280e11a960f7c3bd87e6863f0bd41a9831a805f1a2c0e887d50fae1d5c16a866709ea00bc3d8882910f10b560e887d50fae1d5c6738bc1012e0174098817f139e0e5c3d8835d0fed0a4e0fc84e703f207443ea87d70eae065c3b5839d0fd619bc580839706b20d7434587570f4a271438641f992e21fa20e8c1f90fd21f444cf8a610fd607441aa41f98fa21f540fc868b0fd60d844cf8b0b141e1e4c129c7f9130e00ca0fcc7d103f208ce24182e912c60c1a0fcc7d50fa208cc3f581f90cea0a4c3ef41f98faa1f440fc82330fd61f6c174866904a61e4c16a80331ab2139a129c7d10faa08cc12987ea863b13c456342538faa13d457787b084670ba4337825304650b56174878b0446178a129c66f05d2094c3c988eb14e60c1c57c814108a9094e0e887b10312139c26f84f10a5a2b1c27d82d484671ddc01741f98faa1f4411981f904a50c6e34582c085ab1a34174866f12aa19a2160c26f0d450ace28184e685272b9c27341f98f260ba44cf8b0b031228d44c281dd03f20a4c3ab89650782124425c88e514362954298835d014a1e92149c8dd0f0d0a0e1cd85a084c7153c16942538fa2267c3ea82330f260d540e887eb06c223b427442338fa208be25e87f8805f297c18c84f50f6213c426f8ac7010a1dbc47382f10fa21cdc248802f02ea1e4c31087e683af2a4c55d40f1967629442be80f109ad074e350868d07fa12ac2a8858f0d7205ec1b981d70b0e074c3a884a11475086606480ef08f9076620884b100a506f650983aa836715c447041a38aaa173c334414189060744174866f0d1619a4046842d0282375c19083d2806b00d4532418f86fa23840488a52830b23a43e541738bfe17b400a416b96161f320afc3e7030904f61e08964820314f40dd405585d23542022c08702d634fa01bc0370976015402e8045012a04040d1812a808b015402b8061006e12ec022813d02be1d542418d0282bf023c4fb821f05de07c412981db088e252209ec7d100aa015c09e8807008a1ffc01b812e827b087c3378bc108aa351a02ac037097601143ff812d17ae04c407e81b300aa1d541778b2d19ce1f44403812f92ea139c4024055806e01143ff805503fa1f4427380739b56201202ac03709762f5c09881b3012a087c02287ff03b208f43e8871f09ce14dc402805512ea201a036c61b0a1d011602280090ab200dc40188b900e604040d184bb156901162ac804501fa040440188b900e501162ac8037100622e4022875505e212ec49b812b0356068c26d8140806f00dc07e810100da113440180739246011460c875480db00cc0398037020203f401984930cde01b4097809511921c943aa80571366193402a412f80da00cc01b8101092604bc40b8802825f01743ff8033006e03f42498053025e1fd44938211048a0b3c401412f80ba12f44e8840f0eaa086c645406d928a00cc2c886a50ffe00dc08080e50eb6124c3fa8803102e248c49383df04222e1424e861109f6141402a809700ba25bc11e85b30849015633788c91b4a339a01bc06d12b60ca410f8055006601b44ad80370eaa0bc4196866f00e500de0c8803300da1d64194821100ae04a409684bd0fea04bc337832d0cc204f466180a9006e249c3ff403787b2081401b413d8cde165c01983df02e21b0c308857e825f00cc48a880680ab1ecc02a8d2f012a1d54241813c80db01b410d812f1192015402e822304220d643f8803302260c340b98755003604b425e87f50662063c09b815f0a922da20c7cb690c9e191c19c417380da04bc4648055028a0e1c18d8937099e0502036c03300da) (q (ReplayFast.packedGroup 6 0xe7415488ee8987164c01184bf83ce074225bc3df145110ee00e85f5087512ae53087ad1b020d8447284e71b61128664d82df055a21b224ccd2d1771098e23f8483140a0f9c3158262892b0aa45058644891717dc0174489806e1fb2243c5a9189511e61fe868b0911106e26e841a88eb2d642d1446598c6199c241848108922652229c017001a00541dd4447885e0efa0ffc1ff005d10de3218c7d083f11cc64580890162072e0e581c48837106c27584ec88372c9427787c087df217434e43d587be191c3248a7b16d10f1e3ad89f50fdd024e5ce8bbf1aee024a1ccc2df06e226e21c8c453044619aa1a9c2c7005d0c3e2f4877285bb0ee42b5416982d225e41c08dd08537095c12a829b02a1071e4a681c684db0d1c017425f961a0d1c1a987b2838f24745d5830a82d30e9c53783ac8293259c00381390f5e201c09fc4f502ea1f3a076c0db16ed032e44f808389ea1f1a028c4790ca61314441403b804615042cc82ab019607a40f082690aba15042cc8041124e0f7c1d883c3010600ec1fb882b01da11940b4816719a61cb201dc5990a820ec4493808307be15e401d805101da04fc1ea830f093504fe328847b092a1b3418a836509b103b61ef8883093a11ec36680f309b1014601d83c307620f7c36b805116a6220a028c03b0dba1b3402880e90935032e09f80cb078e0f0c1d882ab07be15042cc80410af22b0c1fb85d7029201440768a9b063e1d1439f850b014d03b61ef8883093a11e407686d08293175c1e183b10db61b740538b5308f2220a09fc5410b321582065c0230786119439587270e5a0ec415583df0a8216640208579158620ac2eb80a70c32142c341836b0d5d01d603a8541013a008c6d584e70a82215440281e711b20bdc16e82db027d01d601185410b320fb4020809d073a0e5c1568075019605241b0888e82930d6401185990292071c1ad841e838f150435d86110af60844273825d111a365443e8b5b0ff505263458dab1119032e01183ed008610dc0654147895e2432065c3610272289203ac04300ea032c1ac814702920d6c40a4149896a19b428b84a30cbe24920a3c14706c220820a3cbe906ce116a065c3590f2e1e8c06587ab06ce11fc3d7866d0a2e224203ac30d018e01d43d180cb0cea11fc4868517028e1ebc3ca86d303ce21fa0a3c2e91791032e25787a2818f202c03a879a814f175c2ef861a813b166455840238046239412f82ab004606442cc826d078e0f0c1d88541013a029c6938b6702d2058429783ef15b615e40638ac30bae186c39f87f2818f0784133821713ae052438080c101860f5430d409d8b321504298809d018d029e2a08599008209b41d883c704be0aac15684d90e0616140118191014e071c2c4873907861b442eb8ac303c2099c10b86cd028e0d9c288852f07de15e41ea80c301960522053c5410b32010412f82ad0556162439c8023032209b456d89270af60fbc053852f0d52144212fca1b0045031e1f785788047166401182ab0a82121a011c26d0a82166402080230af20fbc06380990a61031e2cc826d0a82008c2bc83ef0082031c3818531030e066426c40c78b321504020826d07620f0c06380230af20fbc1c8857b078e071c32983990c36175c2de8bc31586097c0ee8baf175211d21c8c3910c361a042988529030e1e8453a4399898614a20e3c1c716a2085a1c8c4c50a51008e2cc85410082008c20d80a7030e06643a282d589fe1a0c57a40a7872e02762cc8c4108361504020809d0e8a1aa4296409d8a0214b204cc18703321612011c59904da0ec41e1854100820e642eb85990a82010413683b107860e642dd8613018e0f1c56181e101321b8c620802314aa310402083b10d92184c2c484d90e721c0c288852d0a520e441f782d516a2334c06483d4813301043808735088e14442c28099055a0664231809d014d111e0c38b6705aa0fbc2978169072d0e6630d83990e7e0ab430c8d270da1031e2cc89270a820f7c2bc828f14a209b41e383c30762010406382ad028e06fc56185d70b3e2e5c3d0852c828f0f7c2bc828f14a2010404188b3028e16143648b5108f60f52041c3df0af20a3c02082d513ae1c1423d80830936059c44140c78b32249c2a083df0af20a3c528826d078e0f0c1d880410732175c2dd8ac304e2078422389d708f60f54063849a888f22cc1ce81990dc10e6630d859f0e7e1e8430c839918822042136c5410b3215842ae81dd03ce09a42ee85d70bbe09b42238191032e122c30d847507be294223ac4750932326c3da449989ea326c40f448b8332061c0208585090f11341ca4475806628d43ca446d9822207a226c2911571111e2a085990aba1584222c26907390a36146821688430b5466e86df0e0909b62ee885504da13d43dc426d8b3231042eb854100820644298852d04da0ecc1d88bf715b615841478269073205a4354874484db177c2eb85410b32010421083ef0ac207a4136814d029e131c05f89ea884315040208adb0af20a3c56c86190e8a1cfc280861a883f19bc336881486eb18741ba8b3888271a1419c824d1529089611281dd11b2080c3f740b7816e11ca112cac50a9a33ba0afc42f044a0c642cd815e827707d413140c58d0a0b5c4d88339049a1abc57882f7018a131c0f2813a881f088411e438b8d0a1e021a9ca01005d) (ReplayFast.packedGroup 6 0x262458245e38d3a006434c45d588ce369a2e7c2cd0b52313c0de45cd850e047c58a804f0f4917060b9892887a70c6457443318d3231cc19843258916310a079c0f307a50c7e23e8546855f13c424341cb83960912061c0c30dd10a3641c80070f5d03062c98541072a0e5c5e780a3055d01ae3f9828d0af500a62c98bef0a8201045ee88d912ca0bfc17b83b100520b6c060884f00d61d04070831f064a0a642bd4487802e121a2cec7bd0f861ed42a0859300820b5c1ea887083ef07dc48e859d0e8516f62048ac4890f0054006804980921e72163c68d0afd00be163802e8537121c0174227844e00ba12ec25d053516e64bf802e853f0a7c01742b7856e00ba2dbc749005d082e105802e8b6b175401745a391f200ba2d0ca2f005d167657b802e8b3727dc017458f92c200ba2c3c9b5005d1606372802e8aff1f24017457d8b6a00ba2bac765005d15c612e8d9a86e709741b9456384ba2d022a4ccb1005d14f6556802e83ef07dc0174527995600ba057c0af005d14462f7802e89a7149c01744b7954600ba104c209005d11e656f802e886b180c01744018c4e00ba1ffc7dd005d0f362fe802e86af29040174355917a00ba1a8c935005d0d3642d802e856b0ad4017425784ba095a1a5c98f005d0d1e4c0802e868b24fc017433f84ba253a038c071005d01ee12e807a85870974305427384e600ba15fc25d0c1909fe12e860884fb0d44017427b857e00ba12ac25d04a909e613d802e84eb09f4017420f84ba083a11dc279005d08d613f802e846309741aa41fd84ba0d5a0fdc5eb005d07c62fd802e83ab180401741cf84ea00ba0d0c1fd005d06160f8802e82e70b0c017416983f600ba0a0c345005d04861a5802e81370cfc01740198bc22624198400b908a1f2c0a080191006002c40e80070869002e00c8803108a1f2c0ba854902421eac1a6800b11560dc404d888b08fe12cc4d28c631a0621cc4d8400b82821eac0b48347005e0064401800b108a1f2c428878511ae236c50080d701be07740ef889d0daa1b2426987190db6219c1e6859719ba0f7c445847f11be25ca090c01910060b6442287cb024228e43d541218032200c1a6897111520484455868506e2026c445814388fe12cc20041218032200c46d81dd001605040b48347005e280444e8479091a1dfa00cc57d0281002e0a089711152002c2888802801721143e58435001603340908141069a061440e86610cb60064048810302f205dc4458b3f0d7a22aa090c18516c6365a00cc019001603340a08185047a07542bf40198016033407281410a7a061440e86670cca048402b8125003230bc17581cf100625c445484df163615a411d8beb0755002e0a0834d0a7a061440e86670cb605cc009800b03aa073c118805d0286068425984a9185e010c33841a191162cfc11a88aa828705041a68185103a05cc0ea81cf05d6200c118805d0cc2196c332838f01220ae44a0823b034204ac25983ff1116050c59f88ab17d2230435d889d0c5a15a2118c23d012206840944173828206142bf8141153e14f4333865b001225c4454856302e6222c25982c50952129c4b98c2f142a010c2ba4173869a14f44338185103a25c445481410cc2196c3328493167e0f9c45588c10d7a1aec3088235047608c40b98143096e227211ac6610cb6230435e8959011e19320b9c665012208d411d851d02e615a22b1c34d05da061440e8971115200240a08a9f0cce198432d8129025a25e40d084b30572222c59f88ab02d223045b083470d7a08f41228a370ac6083a29ec53d0b0203342b88b8d0f5515c629e858105da15c4401453d8cca073c169889d030a20741758803108a1f2c0ea814102ea1eac030899b0a7916060c281410aff0bcc2bec5110a9115c642281750f9515864c28906869b139c2a441858282001c3d588450f960ba40ba8802828320d4422834d0ae205040c2881c8283227442287cb0afa1eac4b888a90ac219bc08b880305d221143e58a3516c6307450783590f0e0504195457d822e200c17487f9146a12f40fd8b6310ce00bc07e80230b9915c641a834d108a1f2c2b888e9103915c608b88eb1005158621388aa869b20d408b88031b1620d408b88030f0a15841a681fb115227d451a881c8ac32114273835487df0b5c17b8b9d05f2077c53383ee8aa3200c08b8834818b0dc4062454992e222a229ecbe9005d14461a1891d16c62332162c08f034225da148c28f05221bf213bc277005d0a0e1f582c507ca01841cd828313a223d2287c3b90921143601988088a1706d4282cb45005d13de337813483af075c26ec02f0f560d1c27b894a83af04d43cb82df0f56075c47f879483af13dc26e86a5026a0d0c27382cd0c2e075c1d245018686247455e88cc89ef1a3468944ef97d21e5a163c605068e0b1c14f44ed971e1ab4108888489d712ac3cc44dd869213da267c34d005d04d626e8799026a0d0c1a38795005e133c20b84eb05e2120c4298d1289d713743cc87ab059a16a46518d130b021e7209ac4dd0f322dec3ca84dd0f32259c3d7874f0f360b643d582cd12a20e943c8835911c2025c17c80df026a1c2c17b44dd9b0212ac3d7868b09ce06441cb83590f561aec26f84f10c3a33d226bc8e1074913561b88b28865f0b7c329418f831e0cba267ca010f4d06ce0d9818e898b))) (q (ReplayFast.packedGroup 6 0x11ac2d3840713aa139422944998cfe0b6457d4459896211fc17088a307ca15cc27d80e50a5e047422e8a86888b027c3d244318a2e03d2141c4bd0505098e166826288371984518412780ae01741668127000e206459f8887096611fc617412781ea235446084f107560f6c4bc8127173e302a206c0db038d09de04d827b04ed02de05b863a82b30af41d2855305420562205c5d718890f3e470839f08e21912168c46f05a107660ec840a81a3042423f83cf01a10fd608484c0878b363437d88a88777223459f881e8723138c01241c1838200921a2c4e10049096e1a2827b04b609da1bac6590cc61a142764355867623c2198c2f901b605aa173c5530c790b9617382e500561b3203ac7f500ea1ffa16ac1dd14690b263c78431051b0fac1f342818ec6208c2a0859312da15740f489ea84c706d41d6420b859a24a2104c5430bae157a0eac37105be0e6412784128383051420d402d8cca00b454041af8fda0f1c40240dd88fe03720d5c35b0941060645a896a82cb060407a41498a7e1504444414184f609b41d6413f80ae0eea09cc141004903d60d780f5001504061e88a7909062db207ac139100e04fc456810101ea05240d580250a2a228454b81648293040425d8149107204e440380f510b21e34564416594da23ca0a4c2cd07560d6409c8807152203d209fc4e7020325c445681011142002c09c880701ea0b5c17b81dd14da32f2080c971115a03d409c880705ae23fc080883909ea0f12080c971115a09b42da40f58f7e06bc07a88210202103445041018272201c07a8821000e20e410488590f1a13d425e802511ca286c1438061148e1fdc2308bd7012e06ea07ac82101ea0e3c09f828c81eb03d441c800b0412208427a802514362394154835910e903d607a81491072228409c880710d621643c684f5004a20a42e540f5829220e407a82630412208409c880702021ebc0e083f50e7a08141ec8721197903d643582630412208409c88070cae19d44478149107204043d781c1038e20841048139100e165c3c68bc70502286c47280e502ca0d6407a895b0dea1cf44d081d50415040609c880710b21e3427a81010a0d052609c88071042001c0a487af069205d4012426390420c64130c78307ce124c019839084bf1e0c1f0822300f20c6438d89e504c5082627387be838f13d401241af827e1eba0b5c4e90049059e53e813102560174130410181b6009204cc1af004900a63d68b2b111900963e581010f8e00941c780290f9a097c3e680990d4617a466240998f9a1a346624029813204043e387b90ea600a40b387b280530bd4014416782ce236c33f86970ab60cc2014c1010f8e059c6d580290049059e3e68cc50d16009408087c70afe17a450089e90f6505762d68db4820325c43e68bfb0f9625c43e6802513f212643d940dd87a212c4248409994c21f3a035cdcb1136178a014c7b3164216da012c06b0f6e02643e78029004a1f1c0ae85410b261ee43a9802301ba1e440cb81010abe183c0f0816705560ab4693858509a21b2463d811e82cf1edc06e8ba90f2104063db80dd0f22065c01480250f8e057401185df020200842228964820300943e380290bae177c3db80990f9e1ee438a82d50d8d037601287c702ba1edc01480230f7a026425e846100c22f5c0804099805200943e3815d0f6e01ac01187bd1b5602642e987cb198a18740608791097a16b4230806119d22f5c0dd40c1832e131204cc7b7004a1f1c014806b1b56057401187bd0a82164c3dc855f0aba07a41e08cc50b62030404c87c309621692060c17f032e11843c840998a6214b421984fd117d01ae01480250f8e36ac27387cc805300a44b8816b0b6d00a601287c702ba15042c987b70f721d4c3d9809917de00a41988b9d18e61c0c2cf861b0e221cfc53089af05ee078c060844d00d61e8437b8531014a1b9a014c0990d3a1ecc04c8b9d004a1f1c3db8bef02ba15042c987b90ba6176c3e5859f0c36298434c87070e221cfc3e780290cee03040f1835900d624942e0830d0b3902663d987cb06aa1ed43e687b702ba1ee43a981830f9e137c46a84e70cde3314553837506b2295c0e38396804b059c3da80dd0f6602640ff87b70ab205743dc87530f9612dc24585a914da134c3de80430ad232cc1ec853f0a9e0efc05d88f111b6060c01287cf059206fc5b48cbf0f85059e06e83550f65037604c87b711d61ed43a987cb13ea16a40b58208813302643d9820306160c1c118866508b21f2a036c06d093502663e5816701ba026424c8cc481331edc0ae87b90ea62ebc5ce8699135e1a7432382f70bc209a430d8395073a113404c449980fa29b206ec1670f6e05743dc87530b2e1ef43e287911b96065c1cb839d0a0e03742f5416789ce168a0aec15d0f66059c24c81e70f8e07740338b190b4725c43e6449991b61eca0b3c15d0f66236c24c87b50f6e05740b387b28933088c0ee87cb07d205cc11f445b891616ba0c1c1830931071e0cb879082bb1edc0e3845b0f9608c434a815d0f6a0c645748cc4872711fc1c9415d8d2a0fa40ae835b05be0c4c10881551989116e3e5875302d6168c4fa87b4856f119c15b415d87fa0fac3e7815d0f850d563db81678f721d4c564406d82ce01b2074c1f1099e1a8c330835481a703a40698118827f116c09f87be8bd7) (q (ReplayFast.packedGroup 6 0x170c2df86ed042d0a3e1ef83c300db01b444142178ba6139c3c4885510d211a4021854105ce223449383df159a2b0c0df828f0c3207a43a087030d9a085c23d8a9c85cf10c42a78146825316fc09442d58a6e10e450942bd857a112425b85e705450af62e989c309ce0af426d816b0892174c3d6878910aa0f1444f8869164a0f346a08541158600ac2d881e10aba1a141e18a9505aa1354173417982f204a215ec179057a0bb41f482cd0252145429c8642857b0af41a3865b113231a42154347857a179c0bc834707d204a41f384af08fe33ec07189ac868f0af41f4880c857b112426d8017001a00541df81790ba6139c1d483e905790a8e26d84bb001a005c00a83bd0a1d05e62df84e7089205e415f863309b6003400a858b0406240a0bcc6370b7e18cc22484e702f20d1c15185cd073f136c21741798c6e16fc319844909ce05e415183478ac208fa0bcca7d0c660d1c02e8095073e14cc0bc812a873f18d41cf45cd94261412023c2a5008e072c02e84748ac3080c15f8168813302641a083ac8a5326140718a32896f06d425d856088eb0e0c1c08094825316b4235892e8223002402b8131025212d4088446987d20ff42e585b50a6a05ec48b42bd85a205941fe82bc888f0fa4111823e8873167c2d1442f890e2b421bec1b506fe23841be847100b2132c29288a71aa50e7e25d805886f723841bd839f08e2011c32143fb8a860dfc2db43a993862c92173c9c3103d0b461fe865d0ab6154c15ec4530235032e017811507fa23542e584cb005e04541fe88d50b6a0e0c45a8381012a032c40d800d08a6005422385cc8567137c35185e917e1032e2fc84690c8100be065802f05c21a8415e82b30c010af615e82e685671174273802f09be075c27880cb04da0b4412a84b7196e0acc29442d189be13c440d801682b310bc55040cb805e139c26f84f1038e056435185e9002a003400b8a05088e075c65b8b3f19060fec47380cb1a25075e1c985ef1145056601781c709e2137c4cb82e109ce1954346869f19da0054006801705a205646418b3f059a1d341c98283075105661fd88e103ae02cc065c175028500be26f802f0196050c21c85f90bd2114c00a800d088e0fa4166888902b2185c30183a4887300bc0658143119619844a1414389e2137c58b830f0d45032e017834309be0c3c06540698bbe01a41e1843881971a141f482cd0c7a184439d86ad0bfa1fb2017c695019609b4163802f198a137c00b8015001a0b6438983af02ea33d41fd83551905032e500801d0d2a050c065401d89ce11d42f9801d1066152c05b414389ce206c23a81750f4e001c40c8685167e0dc40a188868c0b06a41d6460382de0e32300c3e913f502ae05584728bff0b846da45fd86b20b3443a45fb822a17922fbc47f095e153c218853f10ad17d627d80e50c61148e1c988a302f2137c29145bd8b7a1a8a254c4a90bdf05e4291459b8c22168a057c1dd03ce02bc2cd8221157d06860c281a10ecd17b60128b268bd728b441645cf92462ed22e6c3e9023513e62cf8094828b051451f4231828a08c20dcc145037106ee0a281ba83fb051427c4121828a07f203dc14500f501de0a28076804b0484012427d84fa00920cec19d0049067e0cf802480e301c4012415382a600920d6c1ad0049069e0d38024835306a4012434f869e00921a4c34900490d061a0802489e713cc012438d8d4a0e32291c6a50a45011e35280468a4b1a9429240f58d8603d22e5c6b901e916de35e80f48b6b1aec07a45a38d7e03d228cc51901e9147628e80f48b4318a407a4383870603d21c0c38101e90e161c280f4870f0e1c07a451b8a3603d228fc51f01e90dfe1bf80f48b3f189407a459d8c3a03d208ac11501e915fe35a80f48afb1adc07a45738d6603d21fec3fd01e9156e34980f48aa71a4407a454f8cda03d22a1c66f01e914fe2588910898b131427340c18182139a29ec5410c1d034617880d08a5f0ddc5a5429f88460a7a296c0070b9d00ee156803a8a2f001c5344515930a2f22205c687081510ee03c843a83670dfc0d9404582da0112115c5a904550b3e2418c2484ef05a413b415d859e0572017c423005d0a5e2d482968a0f0fa44c844fd91a2168227bc1730a7913d616789cc89db001c62741018d1a04021e2c559078913a6136857c8537122c14d44b78bd21de2255c6750d890fe61748786832709b4688411789ce20da080c5ed194102966018100803f007c4b884ab10aa1e240c9401f8662065c1ce801f12e2045c2558397050e1e2446d8a5503ba1e9422d84b709a6029404f886907820fe2198c2d9066112ae27384ab032e13d41ce802501b6053c13382fe888b1b344d0401f803e2804424877d0326007e255801f055f25c444f401f803e12ac4b8878910aa065c1ce83971b96236c58f8b04803f05ac15784450efa062406d839d141e0a1c17f811f0b9a2c5400f809f09a112ae08980bc888b0abc424877d03250abe0c4839d0312036c507828716ee047c58a8aeb088902f626f82af09ea009405e80f502ea12aa05ec40909ce02f430e80c10e9e1e6c27b8ac90f2d138e20486a289c3037c06b884c81670ba45ad80b3065900fe21188c4807b00f401f8a3d0ebd1286012827d0581089e0b983e9044d126e18988b71b062d421fcc59707f1101e26d84b907a2) (ReplayFast.packedGroup 6 0x1df4131822f0066356c18c42a5870a0caa14ac2eb05da1d0c100830b069e227c0fb82e90529054e100830b02a634020fbc16903ee1a543be8a35054907de44f84cf03ed0c763518c8708120e4467642658dfa09941ca427594c2060a03bc4e7155500c613a823b006201da16ac7ed0f2a03bc24e42ab86fe150c2da429d891a0f6449c8ce085270ff408a847505a2082a091c123034e255a084c061045e11840528931097a05b444f829309222dfc1e0820d12ca0774183410790d20d643d6800d003e20146be81070cae150c60a8182820f30f4195832d0e4a087c3ec8a3511d6042408381dd113e014c04a89650782224c45440f5804603d43d6801f100a05a451a8d7c81eb15640c18359053a249c1ef8211145218446be854308360ca46d180f4853b00cc6be420d85da2b2a034c45f00d106164268a950d120ce2060c36d06de2e8424f40498a32024201dc03b0c0d003606082e9053a003402440a38b3a1742024c2d5072d00361068185053a030408982eb05da012433086650d2a13c426f80a3001a0aac18e833b84ae174218ec59d00150aae330865b0b7e33dc2da420d8226030417582ed009219941ec820d0ada0aac26f8b1a8557030408982eb05da0124106866507b215b40c282e90556136c01d8a2107890aae17582ed0092083433283d90ada0aac1a28dcd0015061608980c105d60bb40248661030a13c426f84cf09c600320c2c0c105d2061416ac9711af90a760cb82d484af0bac330865b04aa095c14e85b4855719941ec820d0ada15ac22481fd085a16a42b842a5913e27d440c42958efa098e0d5881881830e3c2a88263052a07c400f838f0226050c13e80c109e2137c57782998b3a10ba14ac01f04c60e3c2a88143028a071a13cc75b13e9098e00f825392e220120c2ca0f03090946014835b106d082e08a85b483b70dfc1d541c1800e058e0ba87ac81f30c744bc4005913e060c3c4800503a20b6441b81e704f6077417c80f90f5a036c0f382f904f6064c42a8789074a0d6438540f990d22484454400585b20bdc07c8005092621543c4889f03d607043d68dcb03c61b5438e83e305f2036c0b582950516058c391400581f207043d6889f030620dc42a8789111a001440f817505b20be417b8a01044609ec0c9870b06b21e1c19483a305e236b2002cdcb05ae236451680ef0ec2078c1bb8a3d000a36ea0e0c89f030620dc42a8789000e070207cc89f10aa1e2407c81c1903e0b5c46b88ff067503e644f854118ba060c41b88550f120c3400387ad1b9607040ba8a0105b20a2c0b1819305ee078c07c8723115236dc22741c18a82249c56686150531060e05181c1100a21543c481828383139c0c0c427038d028e05181c71432028a0bfc8e509cd056e1a78304827b12c422c813d0921028e64f836102fe21a444f8789072e028c0c08253103e14bc0ad84d90b0a1c0c3848b8f07321cec50882130b7635bc1284181872e1eb447682d482ff05fc0c08bf28043259456185df004106260f98c9482ff0bd40c484bd0ff21184236817f1a5506263d68361030b23b40b5418182fe062423087ac82ef0fe440f41118012355202cc1b500760b3400383ab00b200442d484710a7224cc23a82a505560e3202cc4bb036a0b341d5803b04160164155827880b306d416683ab0076082c02c817b02ee11fc42b405989ce227c003881f036a0b341d582630076082c02c853508e2025423a82a505420a7431e811105be1a141f485410086194c2528add08ee03fc25187d90cae31b40ed81c103e604840c24059830222d40da803b00b2190421882a5071909e60da88b50756139c1b3827906fa207a1b3c03b00b2190426585250af909e645a803b036a0eac2388095054a18f4273829d08ce0c341d685a902220f6c1b381930a1601dc4028a9704f10d9e44f8be90a522012155c17702550a3627384e509b62c942a5828d0aa611a2146c4e709ca136c592854b00760a3441b83e912650a3627384e509b62c942a583e907a6207c1b388c7025318f401dc4e70ba6112414784db068e1e2442a83c5164a0f3444f8129106e05ac01d84eb03120a341e98d2b103d0a365618397073a07840f4836906d60ab413384d9029a053c05f86cc807700ec1a384e70ba6136c1e2889f0b5a12e4235806108220f041d48593141904a601d84e70892136c1a38129164900ee273844909b60d1c59285bf078a227c1e6828f0ba621a42cc816b00760af45f688048077139c434859910aa1e2441b803b04220aac40f828d07a50aae1b3849b072a0e5c60f82ab02b61612146c5990a82249c2ae888d07820a3201dc4e710d216642d8878902aa1504561853d0aba07841e083c300760a34446403b8a8200ec36b8883159a1aa41ca428d895e16920aac3e90bca0a340aa43a980c211842838a7c868f305c147c4db051e18dc319801708d612e453b42d5831205aa147c28f002e11ac321846b0b9e14642d188d109720162147c5ad002d085e2a183850b690436509838105a9005600a84530862153c25184ad096a168c0bb842f06fe043200bc0170dda136c1e2419b8862153c2e5401789b611242e9821703f60f346768453001a005c00a819b05ce0ebc3a685990d3619dc32386490cf619f42ae828f022a11a210bc4e70ba6085c34e889e842f139c22482bf0b62)))) (q (q (ReplayFast.packedGroup 6 0x15401b813f130a042443480e10292008c1f38347103d0426030810908c2141c093414981d204fc02a80010076002c01b898510d2038401183e70bf6084450f413f80aa36ac01d406f901e01bc2498032806f280401b40e980760d4402a4037806e06ba070c4b302a630ba01dc00100aa038401d800b03e20cfc2a0813f0322164c1cb839d0082291c1438d1f0f4900ee0708001001603a43f7803b0f3205d446a827d0b7900ee00588d5029220242868543092600ea0a4c00b03e2250446a830d09be13c4562859d03a619042398087119e16d42d1854f0a4104fe46a84a0824f069c0ce8094821b088c22a81a110f503d62678d1481c3000408180e1003e25c44028169128e28d440f40e18206000402a89710f121eb400580e1103e00cc2938805021a164c07a886903a207742dc40f58a821e2407a8acd072e0e541448199030e1e92086c0330926150c08a815f0446089c22a87d881c3002c47481730f5a21543c485ed100a043446c88d7001e07740f581e301ea038443482e300c223ea086c2d70f5a21543c483e905f223640ee81eb03c603841fe81150f1e02ec17182110bf604fc1204105929a3024184410392e220da079c6a3018f137c59140bd87fa082a049c5430269023605e8794809320d42f48b23011a243a01dcac50b3a16d42e583870c9900062738000804b0fec02481da802b0cac61b83288003000400a8001007601540008025103e0d6416f80f301260c5407285f6812711d4049809b018e0e0c40f82df06b2223451682c7020611c40054103852a1b02079c05500020094063847506b2207c40280f302c612d4142815681e7207c4468c890c460b1a063c47501260e0c048881f0132064c5f48804802b077c00a81da804b0094000803b80160b3408683aa804b01546d5800108ea06dc1c1809106fe002c23882630ae615fc2ce850509b613945f84015859a002a000c4e7054a000400f801512e2201440f899f02d608c429340158002044c00a800b05da044c128401580020a9402a8dab002a0d6c5074015801a007c012827880030004001c9710f5900061528055007600542448a01054a00ec00a848900aa000442a881f006604140b5800b02e60a3c43483e70292236c0ee81e303d6111c4788b69159a035c0f7400180aa002c0b581270002124c08280c70ebe0c72000c17307ce000419f811507d20cdc2fd843f03f60b44111816515c500062c9854100820c741d9800100060ec4210883a807712ec4c28d030262040c53e85370aa616842d185cb11a20a84636892d047a00ec0e74015861a00540d78be900a90056152805501e620140b5800b051e066c1738015008604520cdc8690f12215400582d7061a22341f388d903c607ac17c80d70daa1d1c6be8a1f042217ec2a08215159a18640cd8ace81e70a9413c82a500aa05ac005812701e60b9c17084e500860abc22940f3801605cc1f382b701e60ff419f811507d20cdc21f811b05a219940fc40f385ae0c342c9803d01e60c741d983b110762bec1ea89bd04c90ade4208775056d07e60b283fd022a0fa44068c7d1af5009601281f880df0f9c0378346866f045419b428f82e60a3c494421f8a86087a1a8cdab106d0a964b88116843f087c1524347844617ea19fc1150ae90c766398a6303c607ac5ce8bef109a138467142b791ae31cc46c80d7163e2e745f785468547156c2a98486833716ec30c410389ca0a8a00ac2e1096a10c42a7819b0cbe156c25383cd002a040c15b4317870e0252176c4e5073e0b862a9859d0335085e2d08216858f139c3d642af8ab605920fbc2e10bfe31f414941df86fe001c2a181a51426087c4af832b08360bc41fd8431021d049e1a385c0820b04142fb4083859a0fa40fb4055855e049c418805503be1a540c188d5062e051404141df824e20c427381df03221a540c1877d113a2c2426f84f119da16740b9863d0c8216b42398397073a025c1ae835f0f49077e13e8695024e20c40c188d50639049e17681268393084c0e4412780aa1ffc16c83510d1a1a8c1a4812714721e9a093c0550ffe0b641a8868d0d460d2416384e70846001c40c889d01960b341b081df110e12cc23f833f05ee0774162812710c208f404a847308310cfe2d68cd700c20cfa0efc11300aa108c3ff88490efa2cfc17b859d03ba07940ef86411242117446b886308e6035c1ef80970d92260c1fb43618b2235041668007092d0d4626f84f119d90d3e45a8dc280ab0d3c4b8889f00aa250c418434f92e2227c02a88310686198418bc6a305db137c6c642b5868206a41d383ad070622d214ac517089601ea131c3470c8108b6077831683ef04543218c7d08e20a4a0d5c4fb0b3505e61668179125102ce1bf85430165056e1a8819f035a0ad426b4123835a0252049c1b716f9022e33485b50b3a022a02ac05509ce0aba02ac05503ee0e3c091869501262064118899e812707dc424877d0125048e44f84df09e233b40c18055032222742f4859d0989015602a829502b61e9c0fb88490efa05ac07ec19711da230c5ce839d050e0d7c2ec85e1055a1b4202ac29502b6098c0d58819060e31a40f9874301fa115402a822d024629fa0adc15b113d06ae0fb877d0355098e14a8305069e227c0fb88490efa05ac131854301262062131c16b052a0c141a7889f03ee) (q (ReplayFast.packedGroup 6 0x18442ce81710642005428d84f115a50146000800900aa008c01a80490f2a1fb402885df0ba60b340c584f1009a16b43fa802b00ae07840e4405180aa002401180350092050c01180550002002401a80490f2a2b0c0f081e90fda13c4166818b00a21fd4034805785be1fc43ad84df15a616c40a58a95030a053403280c080a316b4350804d8c7a137c026404981da024c2774035806a002c1a488d5009101362ce8ad280931a8c1c8830e806b079c01a803b881a0bfa01ac34901262fa4452401b8f3e2edc40740098016008c00380550036002401d8043056a0b340848dab10aa207c16f88970092223401a85d707be15040288b691452029c10a8d3c806b01546d58034809300042a784b308ae146c294844303f900d602a85930a822b0c0ee8c2b0aba1f641e080570a5208f42598211124e223200dc00900460d0c0248013809a0e9419a83a68013008c02a800900e6001c5f48dab103d002601180550b2600ec2a08001001601bc02f875b000e0b343f6814309e201d43fd83df13a6004c32c800912161bbc04a859f0b4628dc1ed801b006a084407840098046001c00440758a9e004a02fc0550002008c01d800b17d2235400382cd09e201d42e984df15c6167432084730162021c0d886ef00be004a03acc8f00a9004e01188d509e20b3400382b300ea00261c1847507020e8402e883f0012004c10781c5047901d646a890b0dde13e42da406f8fea2fa4037405f8cae20fc2e8801306e501361c1834f08e900ee01d800a8093008c46a88cb0686271c2248c0f123a10ac13f403b80aa008c0308007059a16b449081cb03ba167c63c863c80470004011804900aa017c01d807501161fbc0268351001604541f483fd11aa02f42e5817b12460cdc63e8473016202245768388809b008c02a803b00be012403a808b0fde002c0008dab106e235402685d3158a167403f809f0982145204fc00b00460154000803b00be01246d58837009a174c03a808b0fde23542788ac50b3a02dc03f854f08fe16d42e5866902f615545728473119e30f451a8da11209013601180550076017c03a8dab106e022c3f7800b11aa0134079408b81da1e6203ac00b0002008c0248055007636ac41b88d501d2002c00080230092015402f803b11aa03cc0a2898500ea01342e984f1158a167405b807f18d20c1c1ed8c9d046e08e43208473010e02d451b8a7f119e168a03fc6650675013646a8ac303ba0134183407591aa1424026c66504ae2b1435080a280930154011803b009a1e640248351001604541fe88d5017a05742e5835902f602541c282a11012163416f85ea8093008c02a803b06a2008c02a803b0ec60fb403a87ef00162354079807f0a860ba41198a350092087c04584f5062d01fe01180550076017c3b183ed009a1e6400080750fde002c46a80f30b2615040c5880905be027c416854f08fe12c45d2821101420c0403f40a18a9e16b4121823f0096248c08e851f01ca14fa04fc0550b2603ac16f8541031603bc5958b75045a034c08e844d01b2084c2688065013e02840c5876300aa053429584c706660a0413885df149901fe46a85ad0a9e11fc3348ac50d42171c2da85cb0c7a05ec49140758b2612fa026c023007601541a8802300be0004013c0610016118425e84df17ae2c8c03a402380fe0004013805f0076064402a800b009a041c01183e9022a049c2e981531435049e0118148820f25c4434404d8016041c03f800100aa017c01d8191024e008c026876d0f3e0e741cb826900421c5c58241278016235402f80bd06b205fa083c07f00020154013805f00760644083812707d204540a7813f0ba60e740a9c2a9141618fa0a7c3fd05d22bb43c3821f070e0ac209fc055000200ec02f819100fe041c472869d1af9049e01181099b5621a2083c8d5020e03a61fe83e9022a02f42e5817b12460cdc63e847300ba03a4467410780462824037407f80020154013805f0076064403f8109027e17740838126827f04fc0a4c69d024f049c472413f83221a74083c3ed020d042602a80010076017c013807f001601842d68461045e12f45eb87e1124606ec0fe8245011211bc64885630396155a03fc00b0b5a0644084807f009a0e742e982a909be18f4278829880ff23541fe8115017a172c0bd807f09be1482026c191073a164c2a08191072e2b0c0f081e904ce05340a78041009a058405f8444821316b40308461097a137c5eb8923195a06ea045c8d503e60c04045407589ea06ea01bc9ab0395009e01d8055004e00dc4b887ad003e2012013c05500be00ec005802700ea05140a14075803e2fa40498108804f002c46a800100aa017c01d8191027e009c67b80bc804f12243ad800b0002015402f803b0322008c2a0859300ea0e5c1ce80610b5a0d8c1b282a9055a26842c487170e8e009c0ee81e904d209042ae8211079615ec20a8618804f008c0c88ac312ca177c13583cb004e053a09fc8d502fe23fc1ac864f017a164c02084c281d302f41c3875c81c32534185891d04021eea02fc1c70076000402a800b01d203846d587ad003e00340cb8805027e21a44a3881f043e017c083c107072d017e2a1805e827f007c402819700460e5c093c35906b605da02fcaed07f2017c18b407f88fe12c403f849082131e5c00f87ec81c30004074800b0076) (ReplayFast.packedGroup 6 0xa60008055004220dc41388090a1a07c403085ad0a06074c01c82450c22164c10888b10d55009e14f804906ae05040d889a90061008e1b8831b0051008602a80970016008c146802309ce00040c18117004201044348027059a026408988550f1201542a080430056011440f805700b60694509895f021e14ec167405b804230f4011844f059a026400083ab11c211c415e84e5079e01ec05c8a3480af08cc61e82e909ce12bc33a8147059e144c63387d909ca086c0d18b24808b1a1416f8371145a01cc4d8824d0672132407386ea8083008c0bc8020804f008c0008183022e008416381b5097604c44c28d028047002c0328023022600840518001004e0114020802f1132207c61e87fd105e1f641fa8110808301140c5800100aa15042c9804117ce015c42a881f15e201a402d886880d330f400082cd0b5a06243ec81b30956245444640578002044c1a1899f00ad0116166818b0226000402a830d167e2c3c5f3805710aa1a1416f837113622e3c1cc833901ca084412781331bae319c03f823f10d20fa4034804480af0b341a18056804f008c01080010306028c41b8027101202741e98ac4813b1d8c411818b000201542a08af117ce027402d8826813b00040c5809d122a20b204ec23305d212c4183849103ba0f044b640278002060c41180a30046062c02a8b3f105a009c22c882700d2029a013c00103162f9c59f8026811711fc258813d16fe077408240738d0a0cba013c0550a821d8c41180010d0a0b7c1b889b10732194c12680e7049e11f437482810a8e0f24367402380420004051802700461eb404e8007103e01cc4c28b3f01162232011c343138e1404607891d140a008c1dc830b167e12442598cde813b0b3400087ad000e207c4c28b3f111a12cc2488d03088604b40fe80ff0996319c61f892100862b72013c001030600840518055104620dc2758027104e01a404e80a710121fe418c8aed024a20ba053c92b05be0e6439d84ff0516278a04ec055000201a43b188230a8202740ea88091ab21432043c3e5010d028e032802101460d0407040a38002060c050c1c7106d021e1b8892b13620dd42fa40578c2e0e940b7838d011206e2010c00100aa008402b812e8043000402a89750041016e6ac806900b6000434280550a8e1a3c1728653051611f406186d1026e27ba010c0571006021c050879501461fb402a800103061fbc40280cb03162f9c2a087f10eb61a1401080691ab2011402dc613081501162a085470d1e0b9432986e90186032408c40218002060c3f782cd0fea00842d681dd048e08fc629898b00b6086c470875507560bc402240a380aa015c00081830fde200c40280cb0b26021c050879503162f9c2a087f10eb6028c56182090042177c04e837105be104a051c001167e015402b81830fde200c40280cb010e02843ca818b17ce15043f8875b03c207a434289b105be039c47e402180aa00040c187ef100a032c2c987f11586082401085df1101028602b800103061fbc05080070fd9028602b800100aa060c3f78803100a032c2c987f10eb6021c342837105be0e641458b8f12561cec43b8339049a16ec1088577026e20943fa87290de1027e5308000813705d4275408780aa021c04bc5dd13860002043c0570002060c3f78803100a0d240a14085868a075a011cb2f060900064b880008013167c31e400180120004011816904f6026c2c383ad08ea13f405480ad04ee171412d4001812e021440281750046002404b808500aa000404f88050f5a09ec05088a9022a0fa463e80af010e0a4a050c8050f5a078c0f581dd000e207c16b88550f120284434800b11ae035c36486f30146084412c80f68147004c13d823d00ba11d41d589790b3e0a9c1398641154a11ca050c5b91151027e04b88db1009025e004802311aa09b416040938382207a042c009006a008a024c13904f6181201ac13904f600d2004c0490012002a02fc0e501de0e4c446400980be008c00483fd113204541f482cd03ee18f463e8643057e0a4c16880b1101a021412383e7040217c4215408b8966038c68182c502620244207897880e70e6c2308979057203e2037c19f0245017e02b805f100a01966d5805480bf015c00480230196200a02bca0100a9014608a83fd04160aac1c188b503ee1e7c434880f0eda20ec1f740498046002400ac0cb0015002602a8049002a00240118001001636ac02b8051103d015e1668dab0a860dfc1748725065a087c1d5816d012a017c27a85d300ad017e61e87d9059e269c2604057884a262a028c05100e636ac16688550f120c3403285d300ae21a401585d70bbe062c50e802b12ca072402f405780fe015c2418c6680cb164c1668dab10aa1e242a08ac30aba07740f081e900fe21a4034805f8316052c02f86cd0c22019404b846308ea01ba03fc5ad048e016c03ac20d060d01ce6d587ac80a30d0402882cb012211d40cf83a680df281c2d1406585be0dbc409405f8b2a0b7c2a0840b0af615e40c283f10622047202bc5ad0c7a19142cf81cb080a100c2484051868200d61d2803507590126011801500aa002c46a88cb068602cc2e989c7059a185c1d28475070202b40e28425047900d60d68474802b015400a8a0100e50056005802300aa002401a8049059a23542c980510a860dfc15583fb0756))) (q (q (ReplayFast.packedGroup 6 0x4f4073800a81770424404406780ce202c1db83b510dd019e34a8066809f013c0054067800a019c3af879700d60484097881c80cf001454b800500fa01e4070803d01f623641f781e50bc6039404b80bb0f3a0b2408a806681f704bc005407d800a03ec03e881f0f12240441b40fb827a01f440f88a9000a2a5c07d406781ca01e403380870b7e01d4161412b810e02e405440fb859a01e41f48097010e08fc1238999043a01744bc83b9012a03ec247812a81af2a5c06b413d80fa22a403e881f027a04d4011413d87d201e459f888d07d60e2a03ec00500fa04ea06bcc1701ad04ee4e185d300cd04460228110800b00ac0024001853a000200ec01d000104de2c58000807f00fc0004135880e0002016c02d000104ce1e2800082030404000410b82160002008c011000104c65368000825f116c000412d84be0002052c0a50001049e1928000824b175400040dd81ba0002091c52d000104860ff8000823f2a2c000411d8536000208cc43b0001045e21a80008227119400041118b020002087c13b000104361818000821308940004107882e0002082c9f9000103fe115800081f3114400040f785a6000207ac903000103c614b80008103020400040ed8f8a0002074c9d50001039e125800081cb0f8400040e38f060002033c067000101e603c800081c3160c00040d99946000206bc5af0001034e2a48000819723ac00040c9994a0002061c4f7000103066248000817b338400040b98a220002059c4d3000102c661d8000815f1c8400040ad9a160002055cc8d000102a66598000814f320400040a3992e000204fcc510001027631580008133306c000400380062c7204bc9e5000102461a580008117179c00040878ad60002042c1f5000101fe102800080f7169c000407587ae0002039c565000101a61ec800080cb159c00040618ad2000202fc56f0001016e2a6800080ab122c000404f8b520002025c5f3000101261018000808b0f4400040418b56000201cc8e3000100160028805007229842a88001022a114201cc005005f000418c818f04c100ae000807907c227941018081112e0b72014c00108021542009c1210025009e00083eb096606a4162812b12ee024407f82210ce100862ad855315a500160028805000201e41f089e5040601d2002c0050082000410186ed00cd0016000800b00f20f8401f8a61022a0a4c3768ce880071564000c0050006008441180270b1e1fc41db83b51b920002013c005005e000a002c2750001000e001803900020084002830d004e00ac02d86950a1a356441a8941005100ae0138003000a0c3401c800100420c64286868504460434249850307ce1aac30885e51069009e00280070005001601580050ec6011440440058056000c0108005004e002a022c00105ae00841aa4005800227240008055008a164c0024045800200e459f82fd0002015414180450b3200165308004808b0004530886880570114000802114c200aa022c02107fe027c03488048007012400180010096026c02f8021009e011202fc0030002015e53081628097012400180010136012402b804b0042137202bc049009f05d4001404b800236c4001802117be207c13d800301b600e40c580010232039c02a82d70ec22f7c3c482fb03c61b3c3648be71b3e1bac36681dd023e22a402585410b26194c397868100c1012e025878907d2017c12088690422013c1bc86fc8093012402b87ef0042027c23c883680c301cc2ae84330a61015e010804900ae09b42c7806480af012400080210b1e2aaa024c00100ae13ac03080210fde133c0b4807f00aa164c2a087ef004205a4000803910122cfc41684cf106a250403d81f1158614f42ae823b0492021441383c300921a04694404980aa164c2a080390006062c0008be7167e00842a3868f0dfe01240f681c3037e194c2bd86a70625021602a80390006062c045407f800200e44048b3f105a148c01c8021106a25040f883e9046a01fc22080aa80ff00840f880010c7e184439d407b80021a5403985b30e7501ce01c8003031600045f38021083a14c202bc05700420184034c26d00cb050c00540618042027c41b83ff1009000e0e3800300b7027c0008183106d000e0e3800310aa000c010805b0b1e12643f8405b800600be58880008007071c0178055013e015c40280010006164c00240038006015404f881f00ae2014000803905ae1d8459f888d08fe1e241f5868506e21cec5c789b11256021c43b829101ca039c27d886914e212b42cc8545037e0f742af8a4307e616cc2a3405780420ffa024c21901860462022c13509d21eaa001c02f038e00046d880030002008409c803903520ffc0248b3f00ae011416b888d069a12cc1ac8a8e80af06a468287fa8093008409c88a4808b000433c80550a820b5c329802100aa00e40008b3f035204e44e18bef0bb60d341ac831510ee032418f4003800600be010813902b5000e0e38003004204e4452803900022cfc04f888d035213cc01c8001096611fc1f58085068a00bc229800b0a96055411089768047008c40f4041878e1fb201cc09f001600040c1811700b200841ff803789ce201419887ac806312ac5278b42805f133425484a2804f0d4c13681f1004d00ae41b80f50fdd00a601080010052001c40f880f005e0d5c03085ad006d) (ReplayFast.packedGroup 6 0x2ebc02187f505ce1fec1ef86990d3a192433e85e100d9000e0148013005a000c003800b0aa2013c02584f11a26167408f80b68007001c010800b003e244c15485510006013c278804c805b00a40e38012805300a4012874f00721e52014c0250042007c3f8875b01f900964b88013000e0084083808d001a09bc2a884df024202cc08e80ab0179004600285970021004e00987ac8047001c0128550804300b401180208003001c41a810709be02ec56285430002167410b80af0202073412a4023800e20d44b88837020e00a40a280f28043001c0168835038e20dc02780070f32008407880490dda008c02f402d800e04840278117017210bc26f8102804b013c09080b30172008e1a280a88017002c016813509ce009453080cb004500b6003802509d6298401681810196035440f402d800e298401288370053001c0788ac4804b001c2758a610026009457781c6804b001c2758a6100261fbc04d81c68043001c411876300d61fba00dc0070175004e0038805003e20da008c005016606340484007800e032c00d8021002600440054013800a008400380130016013c05182cd086e167c44b81c48023001c0098049009e0b340648011037a0224031802d060d00865308021000e2074082881e8043001c00580290145006e0028007002f0204024800b009e03fc09b808707720bac1834009970e0012003c007001200c40da800b00222972004c00b0062001c004801306fe048a004c00500160b340038031009e049400480210026010c00b816b05ce00142cb803d00361e5c40588151b96036c1ef82f905fe193c16d81e505dd006e46c8bb703ba04c426d8cf48023004c0084017800e004c00d816a802311d423880170021002600580070062015402780c3023a04842388475001214642db865d00c10086002800b000e00c400987f50f2a165c02782cd024a008401287ed006a1fec1ef80ef17460b545c28359035500d6002801300860b9a018c0070062002c53080588063002c018803b000e013c01a800709ce298402040358026048c01a844e8077001c0b54035800a0dec04583ce8063001c03b402b810a03d200ec0df1ae1001e003801d0076001e0188007006200ac00580050026013c1668035086e167c4bc4035800a004c02782cd075610dc2ce8046806300ac01880350016094c0e086990d3a19dc2e983fb002213ec60640358062002c015837f0026013c16683ab09da01ba018c031006a094c01e803f00831eb45db881e807f2f7c5e38a5b0f36037c2f14035801600d4018803f103e23640ee8131180900fe01e803985b20bdc17c81e50932178c05f833c806b00c440287ed000a200c3ca875b0fe2230c16f80eb173a2ebc2e985e10022117429881950da20db410a8312806300c41298035115e22a201ac0550026013c09080c30072045c2394031806a00ae018802b003b041c009800b009e012c16684df09e20074322800108e602d46458323075500c601580070062015c015803100160b6417b81dd026225c46024031800a013c00582cd01b2004c02188050fea35643fd80310eaa030404b866512b900ae015803b800a004c005804f00960b34322843d083d00ae015801314c2207c1dd847f09662692015caab00ae2aac005804f00560b645b8803d1b6201ac062881e805700141668013027201540598121046a01a411d80710452018c1204013808a004c020800b003b012c278806509be0072012c1df0049004e009802a805f12f4022807b024d004e05280130092081c017401381ba00ec3d6888d100a004c6cf80928077001408780450082004c06e80530076002c1668893013200fc3ce82f114c2150c10f8bfe807f00140298bdf14c20dfc2a1810f008a0b34449809907561d540dc808f17fd00ee022803b0f2e1e5416b82f70d3a07742e9805e80770014022818b17be28ac3fd87ed08ba03bc48481d8805f012407b402b826a002a014c211171d009e03d8045097a02c40748843173e044a004c8b50012025200ec657002b1974332805b1af5004e4b88cc5068a04cc04f400580560014009802f014a00742a84013802a00160288029007600bc009800505ea009c45480a5007d009e00282f5004e154401fc3fd005e01e408a83e9007e046c0a882d107ce12cc23f89dd02b209741798a850922146c07a8bf100e61742009c0290076001417a80130015009e376810c80270ff40178079022a0fa408d80a507ce004c0134029800a0bd401d802907fa00bc03c80e5012e048413d812b048e08fc240855b00ba088410e866908ea02544bc8429019e033428e817c80a30144017403b805e00ec028c10b014a00ba01dc07d10aa202c01587f101ae2142017c02f007603e408a800a805f00ec0178107025900be01d8051000a00ec00f802f0632088c07c80e50276038c096809d0b92305c18c8079021a019403383e6805f00bc41b406781a202a2028c02f09d500ee01d806700a200740054051821a137c099403b8076019c3d68005003e20dc0288083115101460338005007601441fe8079115204541f4811905a202dc2e5811b0266146c1f3405187da043408887ad003e20dc45481330ab6014201dc13d09ce04f4070803b002a13aa01dc04903ba039c01d87ec81cf077459f88d9009201e408387fb13ba003400a87ee81c3)) (q (ReplayFast.packedGroup 4 0xaec30f8128800b001c2a8804f0006000426d84bb026203d405489488003003400380090aa20004002804b0322013c24a839c800b0024007800112e220143c48855178e00743984001800e000c002800f0aa225c4005883701da013c2cb8001018e006c27880b7006618445fa400f800e003c2a8811d0166034c03a84df0029003e0028003000e1544017804312e2029c434804f023a02cc090806100ea0054008888d09661212004c1c7000e000c00289710aa2005c0098023100a1e2442a804f0012207c01983df11b623c40f28d4b0e610026002897110aa1e24480800f11b2235c5b3800906c6223419383df1a95005e0018027038e21a2009c00712e20282006c005002e000a005c0070006001407688268013001400180270086153c23f84b3015a371c1a28491026e00ac1dc4003801225c43d680030f5603c468940098042000c024800d060d000e01280290026000c3cd874f0f2a2f1c34c8a5b0d3a037c00c4003800e0014014801300421a54001800b003e244c0d782a90a8615440278135141e1fd4176812506b2165c3fd82a30b6a16dc1ef861109f60022014c003006d004e003800500060094010800b0026007c3cd874f0aa204d4021879f05ce1e8c1ef89af14b60bdc6a58c708027001c00280250006002c3f88551026a) (ReplayFast.packedGroup 1 0x34001800109cd000e00380030002154426d84bb009e00140ee808500fe094c502849101522364531881f02ce))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471839 : (runProg 6 (evenMask 217) (s2471839,get4 s2471839 0) p2471839).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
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
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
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
  intro h28 h29 h30 h44 h56 h58 h59 h60 h64 h74 h84 h92 h93 h106 h110 h122 h128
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
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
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
  have u46 := (R u110 Z2329 110)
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
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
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
  have good : Claims4 f s2471839 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z4029,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u84 Z904 84),Z1855,Z2797⟩,⟨⟨(R u7 Z316 7),Z4130,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1129,(R u121 (R u106 Z2096 106) 121),(R u57 Z3116 57)⟩,⟨Z525,Z1319,Z2386,Z3500⟩,⟨Z761,Z1588,Z2630,Z3929⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4049,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u84 Z950 84),(R u101 Z1891 101),Z2837⟩,⟨⟨(R u7 Z341 7),Z4157,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1172 71),Z2207,(R u110 Z3204 110)⟩,⟨Z577,Z1384,Z2430,Z3663⟩,⟨Z790,Z1635,Z2679,Z3949⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4087,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u84 Z1019 84),(R u101 Z1935 101),(R Z2909 u128 128)⟩,⟨(R u1 Z395 1),(R u84 Z1220 84),(R Z2274 u124 124),(R Z3262 u128 128)⟩,⟨(R (R Z649 u69 69) u93 93),Z1538,(R u57 Z2490 57),Z3821⟩,⟨(R u1 Z817 1),Z1712,(R u101 Z2732 101),Z3970⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4107,(R u84 Z187 84),(R u84 Z187 84)⟩,Z1079,Z2026,(R u121 Z2941 121)⟩,⟨(R Z462 u42 42),(R u57 Z1250 57),(R u110 (R u106 Z2362 106) 110),Z3372⟩,⟨(R u7 Z719 7),(R u29 Z1557 29),(R (R Z2565 u58 58) u178 178),Z3906⟩,⟨Z871,Z1788,Z2773,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4035,(R u65 Z21 65),(R u65 Z21 65)⟩,Z908,Z1866,Z2802⟩,⟨⟨(R u71 Z321 71),Z4142,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1139 7),(R u121 Z2109 121),(R u57 (R u29 Z3124 29) 57)⟩,⟨Z535,(R (R Z1339 u74 74) u122 122),Z2394,Z3519⟩,⟨Z770,(R Z1600 u93 93),Z2643,Z3935⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4068,(R u1 Z45 1),(R u1 Z45 1)⟩,Z969,(R u101 Z1898 101),Z2847⟩,⟨⟨(R u71 Z362 71),(R Z4163 u56 56),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1182,Z2220,Z3231⟩,⟨(R (R Z593 u74 74) u92 92),(R Z1388 u92 92),(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3670⟩,⟨Z796,(R Z1656 u128 128),(R u84 Z2686 84),Z3955⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4091,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1023,(R u110 (R u101 Z1939 101) 110),(R u57 Z2924 57)⟩,⟨(R u1 Z402 1),Z1224,(R u37 Z2294 37),Z3319⟩,⟨(R (R Z673 u30 30) u142 142),Z1542,(R u57 Z2503 57),Z3854⟩,⟨(R Z833 u145 145),Z1731,(R u101 Z2740 101),Z3975⟩⟩,⟨⟨⟨Z267,Z4112,Z267,Z267⟩,Z1089,Z2053,(R (R u121 Z2945 121) u122 122)⟩,⟨Z497,(R u121 Z1265 121),(R u110 (R u106 Z2368 106) 110),Z3385⟩,⟨(R u7 Z725 7),Z1562,(R Z2589 u122 122),Z3913⟩,⟨Z883,Z1814,Z2781,Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4039,(R u65 Z26 65),(R u65 Z26 65)⟩,Z917,Z1870,Z2806⟩,⟨⟨(R u71 Z331 71),Z4147,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u7 Z1149 7),(R (R u106 (R Z2167 u74 74) 106) u122 122),(R u121 Z3142 121)⟩,⟨Z545,Z1358,Z2408,Z3551⟩,⟨Z774,Z1614,Z2647,Z3939⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4073,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u84 Z1002 84),Z1905,Z2858⟩,⟨(R u71 Z367 71),(R (R Z1207 u20 20) u56 56),(R u106 Z2251 106),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R (R Z598 u74 74) u92 92),(R Z1392 u92 92),(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3703⟩,⟨Z801,(R u37 (R u1 Z1666 1) 37),Z2700,Z3961⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4095 u56 56),(R Z162 u20 20),(R Z162 u20 20)⟩,(R Z1046 u5 5),(R u37 (R u7 Z1973 7) 37),(R u57 Z2928 57)⟩,⟨(R Z436 u74 74),Z1228,(R u101 Z2313 101),Z3324⟩,⟨(R u110 Z688 110),Z1546,(R u121 Z2525 121),Z3896⟩,⟨(R u65 Z847 65),(R u106 Z1752 106),Z2748,Z3999⟩⟩,⟨⟨⟨Z287,Z4120,Z287,Z287⟩,(R (R Z1100 u30 30) u150 150),Z2057,(R u121 Z3039 121)⟩,⟨Z509,(R u121 Z1277 121),(R u110 (R u106 Z2372 106) 110),Z3420⟩,⟨(R u71 Z740 71),(R u29 Z1566 29),Z2594,Z3919⟩,⟨(R u84 Z891 84),Z1822,Z2788,Z4020⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4044,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z940 u20 20),(R u37 Z1880 37),(R Z2830 u56 56)⟩,⟨⟨(R u7 Z336 7),Z4152,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u71 Z1165 71),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R (R (R Z3181 u30 30) u46 46) u58 58) u64 64) u190 190)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2418,Z3641⟩,⟨Z778,(R (R (R Z1630 u30 30) u64 64) u160 160),(R u60 Z2661 60),Z3945⟩⟩,⟨⟨⟨Z88,Z4078,Z88,Z88⟩,(R u84 Z1012 84),(R (R Z1931 u46 46) u166 166),Z2892⟩,⟨Z386,(R u84 Z1213 84),(R u106 Z2260 106),(R Z3258 u128 128)⟩,⟨(R u29 Z609 29),(R (R (R u29 Z1470 29) u30 30) u157 157),(R u110 Z2472 110),Z3757⟩,⟨Z806,(R u101 (R u65 Z1692 65) 101),(R u37 Z2714 37),Z3966⟩⟩,⟨⟨⟨Z182,Z4101,Z182,Z182⟩,(R (R Z1073 u69 69) u93 93),(R u101 (R u71 Z1999 71) 101),(R u121 Z2937 121)⟩,⟨Z451,(R u57 (R u29 Z1242 29) 57),(R u101 Z2322 101),Z3351⟩,⟨(R u7 Z710 7),Z1553,Z2541,Z3902⟩,⟨(R u65 Z856 65),(R u106 Z1758 106),Z2762,Z4004⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z4124 u56 56),(R Z296 u69 69),(R Z296 u69 69)⟩,Z1124,(R u57 Z2076 57),(R u57 Z3106 57)⟩,⟨Z519,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R u110 Z2379 110),Z3445⟩,⟨(R u71 Z749 71),Z1572,(R (R Z2615 u59 59) u179 179),Z3925⟩,⟨Z899,(R (R Z1844 u44 44) u164 164),Z2793,Z4024⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z4030 u56 56),(R u1 Z17 1),(R u1 Z17 1)⟩,(R u84 Z905 84),Z1857,Z2798⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4131,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u7 Z1132 7),(R u121 (R u106 Z2100 106) 121),(R u57 Z3117 57)⟩,⟨Z526,(R (R Z1336 u92 92) u122 122),Z2388,Z3501⟩,⟨Z764,Z1589,Z2639,Z3930⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4065,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u84 Z952 84),(R u101 Z1892 101),Z2839⟩,⟨⟨(R u7 Z342 7),(R Z4158 u56 56),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u71 Z1174 71),Z2217,(R (R Z3206 u122 122) u128 128)⟩,⟨Z579,Z1385,Z2432,Z3665⟩,⟨Z791,(R Z1653 u92 92),(R u84 Z2680 84),Z3952⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4088,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R u84 Z1020 84) u92 92),(R u110 (R u101 Z1936 101) 110),(R Z2910 u128 128)⟩,⟨(R u1 Z396 1),(R u84 Z1221 84),(R u37 Z2287 37),Z3263⟩,⟨(R (R Z651 u69 69) u93 93),Z1539,(R u57 Z2493 57),Z3823⟩,⟨(R u1 Z819 1),Z1724,(R u101 Z2734 101),Z3972⟩⟩,⟨⟨⟨Z189,Z4108,Z189,Z189⟩,Z1080,Z2029,(R u121 Z2942 121)⟩,⟨(R Z464 u42 42),(R u57 Z1251 57),(R u110 Z2365 110),Z3373⟩,⟨(R u7 Z720 7),Z1558,Z2583,Z3909⟩,⟨Z873,Z1791,(R Z2776 u56 56),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4036,(R u65 Z22 65),(R u65 Z22 65)⟩,Z909,Z1867,Z2803⟩,⟨⟨(R u71 Z327 71),(R Z4143 u56 56),(R u71 Z327 71),(R u71 Z327 71)⟩,(R u7 Z1145 7),(R u110 (R u106 Z2144 106) 110),(R u121 Z3132 121)⟩,⟨Z538,(R (R (R Z1340 u74 74) u92 92) u122 122),Z2395,Z3524⟩,⟨Z771,(R Z1603 u93 93),Z2644,Z3936⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4069,(R Z61 u130 130),(R Z61 u130 130)⟩,(R u84 Z997 84),(R u101 Z1899 101),Z2850⟩,⟨⟨(R u71 Z364 71),(R Z4164 u56 56),(R u71 Z364 71),(R u71 Z364 71)⟩,Z1184,Z2221,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R (R Z595 u74 74) u92 92),(R Z1389 u92 92),(R (R (R Z2457 u44 44) u46 46) u176 176),Z3689⟩,⟨Z797,(R (R Z1657 u92 92) u128 128),(R u84 Z2689 84),(R Z3956 u56 56)⟩⟩,⟨⟨⟨Z141,Z4092,Z141,Z141⟩,(R u29 Z1025 29),(R u110 (R u101 Z1940 101) 110),(R u57 Z2925 57)⟩,⟨(R u1 Z405 1),(R u84 Z1225 84),(R u110 (R u101 Z2304 101) 110),Z3321⟩,⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z1543,(R u121 Z2516 121),Z3866⟩,⟨(R u65 Z840 65),(R Z1734 u42 42),(R u101 Z2742 101),(R Z3976 u56 56)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4113,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1092,Z2054,(R u121 Z3036 121)⟩,⟨Z499,(R u121 Z1270 121),(R u110 Z2369 110),Z3388⟩,⟨(R u71 Z733 71),Z1563,(R Z2591 u122 122),Z3914⟩,⟨Z884,Z1817,Z2783,Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4040,(R u65 Z31 65),(R u65 Z31 65)⟩,Z932,(R u37 Z1873 37),Z2817⟩,⟨⟨(R u71 Z332 71),Z4148,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u71 Z1158 71),Z2170,(R u121 Z3143 121)⟩,⟨Z546,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2409,Z3613⟩,⟨Z775,(R (R (R Z1627 u28 28) u30 30) u160 160),(R u60 Z2649 60),Z3941⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4074,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u84 Z1006 84),(R u37 Z1906 37),Z2886⟩,⟨(R u71 Z368 71),(R u84 Z1209 84),(R u106 Z2253 106),Z3252⟩,⟨Z599,(R u29 Z1461 29),(R u110 Z2462 110),Z3706⟩,⟨Z802,(R u37 (R u1 Z1672 1) 37),(R u37 Z2703 37),Z3962⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4096 u56 56),(R Z164 u20 20),(R Z164 u20 20)⟩,Z1050,(R u37 (R u7 Z1974 7) 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z441,Z1232,(R u101 Z2316 101),Z3325⟩,⟨(R u110 Z694 110),(R Z1547 u93 93),(R u121 Z2529 121),Z3897⟩,⟨(R u65 Z849 65),(R u106 Z1753 106),Z2753,Z4000⟩⟩,⟨⟨⟨Z289,Z4121,Z289,Z289⟩,Z1111,Z2059,(R u121 Z3040 121)⟩,⟨Z512,(R Z1282 u93 93),(R u110 (R u106 Z2373 106) 110),Z3424⟩,⟨(R u71 Z745 71),(R u29 Z1568 29),Z2604,Z3920⟩,⟨(R u84 Z892 84),(R (R Z1839 u44 44) u164 164),Z2790,Z4021⟩⟩⟩,⟨⟨⟨⟨Z35,Z4045,Z35,Z35⟩,(R u84 Z945 84),(R u37 Z1885 37),Z2833⟩,⟨⟨(R u7 Z338 7),Z4153,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u71 Z1167 71),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R (R Z3183 u30 30) u46 46) u58 58) u190 190)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1378,Z2420,Z3649⟩,⟨Z780,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2674,Z3946⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4079,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u84 Z1015 84),(R u101 Z1932 101),(R Z2906 u128 128)⟩,⟨Z387,(R u84 Z1215 84),(R u106 Z2262 106),(R Z3259 u128 128)⟩,⟨(R Z621 u5 5),(R (R (R u29 Z1471 29) u30 30) u157 157),(R u110 Z2474 110),Z3816⟩,⟨Z808,(R u101 (R u65 Z1698 65) 101),(R u37 Z2716 37),Z3967⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4102,(R u84 Z183 84),(R u84 Z183 84)⟩,(R (R Z1075 u69 69) u93 93),(R u101 (R u71 Z2000 71) 101),(R u121 Z2938 121)⟩,⟨Z452,(R u57 Z1244 57),(R u110 (R u106 Z2356 106) 110),Z3352⟩,⟨(R u7 Z713 7),(R u29 Z1554 29),Z2548,Z3903⟩,⟨Z859,Z1761,Z2770,Z4005⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z4125 u56 56),(R Z298 u69 69),(R Z298 u69 69)⟩,Z1125,(R u57 Z2080 57),(R u57 Z3110 57)⟩,⟨Z520,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2382,Z3469⟩,⟨(R u71 Z751 71),Z1584,(R (R Z2616 u59 59) u179 179),Z3926⟩,⟨(R u84 Z901 84),Z1851,Z2794,Z4026⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4032,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u84 Z906 84),Z1862,Z2799⟩,⟨⟨(R u71 Z319 71),Z4140,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u7 Z1135 7),(R u121 Z2102 121),(R u57 (R u29 Z3118 29) 57)⟩,⟨Z529,(R (R (R Z1337 u74 74) u92 92) u122 122),Z2389,Z3505⟩,⟨Z765,Z1597,Z2641,(R Z3931 u56 56)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4066,(R u1 Z43 1),(R u1 Z43 1)⟩,Z958,(R u101 Z1895 101),Z2841⟩,⟨⟨(R u7 Z344 7),Z4160,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u71 Z1175 71),Z2218,Z3211⟩,⟨Z581,Z1386,Z2434,Z3666⟩,⟨Z794,(R (R Z1654 u92 92) u128 128),(R u84 Z2683 84),Z3953⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4089,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R u84 Z1021 84) u92 92),(R u101 Z1937 101),(R Z2911 u128 128)⟩,⟨(R u1 Z398 1),Z1222,(R u37 Z2290 37),Z3317⟩,⟨Z652,Z1540,(R u57 Z2497 57),Z3824⟩,⟨(R u1 Z823 1),Z1725,(R u101 Z2736 101),Z3973⟩⟩,⟨⟨⟨Z261,Z4109,Z261,Z261⟩,Z1083,(R Z2035 u56 56),(R u121 Z2943 121)⟩,⟨Z493,(R u57 (R u29 Z1253 29) 57),(R u110 (R u106 Z2366 106) 110),Z3382⟩,⟨(R u7 Z722 7),Z1559,Z2586,Z3910⟩,⟨Z881,Z1799,(R Z2777 u56 56),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4037,(R u65 Z23 65),(R u65 Z23 65)⟩,Z910,Z1868,Z2804⟩,⟨⟨(R u71 Z328 71),Z4145,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u7 Z1146 7),(R u110 (R u106 Z2148 106) 110),(R u121 Z3136 121)⟩,⟨Z540,Z1341,Z2401,Z3545⟩,⟨Z772,(R Z1605 u93 93),Z2645,Z3937⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4071,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u84 Z999 84),(R u101 Z1901 101),Z2855⟩,⟨⟨(R u71 Z365 71),Z4167,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1196,Z2222,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R (R Z596 u74 74) u92 92),(R Z1390 u92 92),(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3690⟩,⟨Z798,(R (R Z1658 u92 92) u128 128),(R u84 Z2692 84),Z3958⟩⟩,⟨⟨⟨Z156,Z4093,Z156,Z156⟩,(R u29 Z1028 29),(R u37 (R u7 Z1962 7) 37),(R u57 Z2926 57)⟩,⟨(R u65 Z427 65),(R u84 Z1226 84),(R u110 (R u101 Z2307 101) 110),Z3322⟩,⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z1544,(R u121 Z2519 121),Z3868⟩,⟨(R u65 Z843 65),(R Z1737 u42 42),(R u101 Z2745 101),Z3978⟩⟩,⟨⟨⟨Z284,Z4116,Z284,Z284⟩,Z1095,Z2055,(R u121 Z3037 121)⟩,⟨Z500,(R u121 Z1271 121),(R u110 Z2370 110),Z3390⟩,⟨(R u71 Z736 71),(R u29 Z1564 29),(R Z2592 u122 122),Z3915⟩,⟨(R Z885 u20 20),Z1818,Z2784,Z4017⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4042,(R u65 Z32 65),(R u65 Z32 65)⟩,Z935,(R u37 Z1876 37),Z2824⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4149 u56 56),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1161 71),Z2183,Z3158⟩,⟨Z547,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2411,Z3632⟩,⟨Z776,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2650,Z3942⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4075 u56 56),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u84 Z1008 84),(R u37 Z1908 37),Z2888⟩,⟨(R u71 Z369 71),Z1210,Z2256,Z3255⟩,⟨(R u29 Z602 29),(R (R (R u29 Z1468 29) u30 30) u157 157),(R u110 Z2463 110),Z3752⟩,⟨Z803,(R u37 (R u1 Z1677 1) 37),(R u37 Z2710 37),Z3963⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4099,(R u84 Z179 84),(R u84 Z179 84)⟩,(R (R Z1070 u69 69) u93 93),(R u101 (R u71 Z1988 71) 101),(R u121 Z2935 121)⟩,⟨Z443,Z1235,(R u101 Z2317 101),Z3327⟩,⟨(R Z699 u74 74),(R Z1550 u93 93),(R u121 Z2532 121),Z3898⟩,⟨(R u65 Z851 65),Z1754,Z2758,Z4002⟩⟩,⟨⟨⟨Z290,Z4122,Z290,Z290⟩,Z1120,Z2061,(R u121 Z3041 121)⟩,⟨Z514,Z1288,(R u110 (R u106 Z2374 106) 110),Z3425⟩,⟨(R u71 Z746 71),(R u29 Z1569 29),Z2610,Z3923⟩,⟨(R u84 Z894 84),(R (R Z1842 u44 44) u164 164),Z2791,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4046 u56 56),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u84 Z947 84),(R u37 (R Z1888 u5 5) 37),Z2834⟩,⟨⟨(R u7 Z339 7),(R Z4154 u56 56),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u71 Z1169 71),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R (R (R Z3184 u30 30) u46 46) u58 58) u64 64) u190 190)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1379,Z2424,Z3651⟩,⟨Z785,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2676,Z3947⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4080,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R u84 Z1017 84) u92 92),(R u110 (R u101 Z1933 101) 110),(R Z2907 u128 128)⟩,⟨(R u1 Z389 1),Z1217,(R u106 Z2264 106),(R Z3260 u128 128)⟩,⟨Z626,(R (R (R u29 Z1472 29) u30 30) u157 157),(R Z2486 u128 128),Z3818⟩,⟨Z811,(R u101 (R u65 Z1703 65) 101),(R Z2722 u181 181),Z3968⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4103,(R u84 Z184 84),(R u84 Z184 84)⟩,Z1076,Z2011,(R u121 Z2939 121)⟩,⟨Z454,(R u57 Z1245 57),(R u110 Z2359 110),Z3353⟩,⟨(R u7 Z714 7),(R u29 Z1555 29),(R (R Z2562 u58 58) u178 178),Z3904⟩,⟨Z864,Z1765,Z2771,Z4007⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4128,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1126,(R Z2086 u42 42),(R u57 Z3111 57)⟩,⟨Z522,(R (R (R Z1313 u30 30) u58 58) u154 154),Z2383,Z3488⟩,⟨Z754,Z1585,(R (R Z2618 u59 59) u179 179),Z3927⟩,⟨(R u84 Z902 84),Z1852,Z2795,Z4027⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4033,(R u65 Z19 65),(R u65 Z19 65)⟩,Z907,Z1865,Z2801⟩,⟨⟨(R u71 Z320 71),Z4141,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1137 7),(R u121 Z2106 121),(R u57 (R u29 Z3123 29) 57)⟩,⟨Z531,(R (R (R Z1338 u74 74) u92 92) u122 122),Z2392,Z3506⟩,⟨Z768,Z1598,Z2642,(R Z3932 u56 56)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4067,(R u1 Z44 1),(R u1 Z44 1)⟩,Z961,(R u101 Z1896 101),Z2843⟩,⟨⟨(R Z360 u136 136),Z4161,(R Z360 u136 136),(R Z360 u136 136)⟩,Z1177,Z2219,Z3226⟩,⟨Z590,Z1387,Z2435,Z3668⟩,⟨Z795,(R (R Z1655 u92 92) u128 128),Z2685,Z3954⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4090,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R u84 Z1022 84) u92 92),(R u101 Z1938 101),(R u57 Z2923 57)⟩,⟨(R u1 Z401 1),Z1223,(R u37 Z2291 37),Z3318⟩,⟨Z653,Z1541,(R u57 Z2499 57),Z3825⟩,⟨(R u1 Z825 1),Z1728,(R u101 Z2738 101),Z3974⟩⟩,⟨⟨⟨Z264,(R Z4110 u56 56),Z264,Z264⟩,Z1088,Z2051,(R u121 Z2944 121)⟩,⟨Z496,(R u57 (R u29 Z1254 29) 57),(R u110 (R u106 Z2367 106) 110),Z3384⟩,⟨(R u7 Z723 7),Z1560,(R Z2588 u122 122),Z3912⟩,⟨Z882,Z1813,Z2780,(R Z4013 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4038,(R u65 Z25 65),(R u65 Z25 65)⟩,Z915,Z1869,Z2805⟩,⟨⟨(R u71 Z330 71),Z4146,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u7 Z1148 7),(R u110 (R u106 Z2154 106) 110),(R u121 Z3137 121)⟩,⟨Z541,Z1355,Z2406,Z3550⟩,⟨Z773,Z1606,Z2646,Z3938⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4072,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u84 Z1000 84),(R u101 (R Z1904 u69 69) 101),Z2856⟩,⟨(R u71 Z366 71),(R (R Z1205 u20 20) u56 56),(R u106 Z2250 106),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R Z597 u92 92),(R Z1391 u92 92),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3701⟩,⟨Z800,Z1659,(R Z2694 u124 124),Z3959⟩⟩,⟨⟨⟨Z159,Z4094,Z159,Z159⟩,(R u29 Z1032 29),(R u37 (R u7 Z1971 7) 37),(R u57 Z2927 57)⟩,⟨(R u65 Z430 65),(R u84 Z1227 84),(R u110 (R u101 Z2311 101) 110),Z3323⟩,⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z1545,(R u121 Z2523 121),Z3895⟩,⟨(R u65 Z845 65),(R u106 Z1749 106),(R u101 Z2746 101),Z3979⟩⟩,⟨⟨⟨Z285,Z4118,Z285,Z285⟩,(R (R Z1098 u30 30) u150 150),Z2056,(R u121 Z3038 121)⟩,⟨Z503,(R u121 Z1276 121),(R u110 Z2371 110),Z3412⟩,⟨(R u71 Z739 71),(R u29 Z1565 29),(R Z2593 u122 122),Z3916⟩,⟨(R Z887 u20 20),Z1819,Z2786,Z4019⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4043,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z938 u20 20),(R u37 Z1879 37),(R Z2829 u56 56)⟩,⟨⟨Z334,Z4151,Z334,Z334⟩,(R u71 Z1163 71),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z557,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2414,Z3635⟩,⟨Z777,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u60 Z2655 60),Z3943⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4077,(R Z87 u74 74),(R Z87 u74 74)⟩,(R u84 Z1009 84),(R u37 Z1911 37),Z2889⟩,⟨(R u71 Z370 71),Z1212,Z2258,Z3257⟩,⟨(R u29 Z605 29),(R (R (R u29 Z1469 29) u30 30) u157 157),(R u110 Z2465 110),Z3756⟩,⟨Z804,(R u37 (R u1 Z1678 1) 37),(R u37 Z2712 37),Z3965⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4100,(R u84 Z181 84),(R u84 Z181 84)⟩,(R Z1072 u69 69),(R u101 (R u71 Z1997 71) 101),(R u121 Z2936 121)⟩,⟨Z446,(R u57 Z1239 57),(R u101 Z2320 101),Z3328⟩,⟨(R u7 Z707 7),(R Z1551 u93 93),Z2537,Z3901⟩,⟨(R u65 Z854 65),(R u106 Z1755 106),Z2760,Z4003⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4123,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1123,Z2064,Z3105⟩,⟨Z515,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R u110 Z2375 110),Z3427⟩,⟨(R u71 Z748 71),Z1571,Z2613,Z3924⟩,⟨Z895,(R (R Z1843 u44 44) u164 164),Z2792,Z4023⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4048,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u84 Z948 84),(R u101 Z1889 101),Z2836⟩,⟨⟨(R u7 Z340 7),Z4156,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1171 71),Z2201,(R u110 Z3192 110)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1381,Z2427,Z3661⟩,⟨Z787,Z1634,(R u84 Z2677 84),Z3948⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4083,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R u84 Z1018 84) u92 92),(R u101 Z1934 101),Z2908⟩,⟨(R u1 Z392 1),(R u84 Z1219 84),Z2267,(R Z3261 u128 128)⟩,⟨Z638,Z1537,Z2488,Z3820⟩,⟨(R u1 Z814 1),(R u101 (R u65 Z1704 65) 101),(R u101 Z2729 101),Z3969⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4106,(R u84 Z186 84),(R u84 Z186 84)⟩,Z1077,Z2022,(R u121 Z2940 121)⟩,⟨Z457,(R u57 (R u29 Z1248 29) 57),(R u110 (R u106 Z2361 106) 110),Z3357⟩,⟨(R u7 Z716 7),(R u29 Z1556 29),(R (R Z2563 u58 58) u178 178),Z3905⟩,⟨Z869,Z1773,Z2772,Z4009⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4129,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1128,(R u121 (R u106 Z2093 106) 121),(R u57 (R u29 Z3112 29) 57)⟩,⟨Z523,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2385,Z3491⟩,⟨Z758,Z1586,(R (R Z2619 u59 59) u179 179),Z3928⟩,⟨(R u84 Z903 84),Z1853,Z2796,Z4028⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471839 ok2471839)
