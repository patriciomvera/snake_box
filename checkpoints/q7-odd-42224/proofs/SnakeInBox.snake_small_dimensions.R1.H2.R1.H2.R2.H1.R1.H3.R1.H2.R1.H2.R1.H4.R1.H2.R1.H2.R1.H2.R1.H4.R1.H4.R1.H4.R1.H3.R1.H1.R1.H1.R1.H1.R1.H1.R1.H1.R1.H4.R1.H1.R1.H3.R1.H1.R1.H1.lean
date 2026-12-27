import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s2479415 : Store4 := (node (node (node (node (node (lf 155653) (lf 32438747504683) (lf 119311441666201) (lf 9445881521099733975230)) (node (lf 3288604689) (lf 483379) (lf 53332622934048) (lf 3244363)) (node (lf 119307817394327) (lf 1153027620231053472) (lf 128108541542600) (lf 116561655005256)) (node (lf 53330676293661) (lf 15906480325) (lf 60480119504944) (lf 53330676293661))) (node (node (lf 10000343173) (lf 1417261) (lf 14967070875) (lf 3260675)) (node (lf 10403094675) (lf 549473243359494186) (lf 15772459235) (lf 3211631)) (node (lf 120409073885339) (lf 125908377215173) (lf 7315742765) (lf 120409073885339)) (node (lf 123705863938201) (lf 114912656949392) (lf 1859795) (lf 123705863938201))) (node (node (lf 110511187370117) (lf 3288719399) (lf 68725718556749) (lf 3195157)) (node (lf 117108525670547) (lf 4362592287) (lf 1062977070778040484) (lf 1277980)) (node (lf 87971467575444) (lf 15436677319) (lf 130307900350637) (lf 87971467575444)) (node (lf 12013838499) (lf 46734814781461) (lf 8255135803) (lf 12013838499))) (node (node (lf 112711552835717) (lf 35737416622125) (lf 12913288357932669026334) (lf 3195179)) (node (lf 10256777031044749778962) (lf 140200686117023) (lf 9076870067985174806694) (lf 1736788)) (node (lf 10805829783) (lf 745549) (lf 140203773485287) (lf 10805829783)) (node (lf 3154436131) (lf 51682885550102) (lf 140754468946156) (lf 3154436131)))) (node (node (node (lf 1204357) (lf 10994736881380318609451) (lf 123709622395033) (lf 141304359002337)) (node (lf 10805715085) (lf 3959840787) (lf 123710025179297) (lf 3342673)) (node (lf 972861642219094152) (lf 55530505183301) (lf 7315742763) (lf 123159664394326)) (node (lf 53330676293649) (lf 1712209) (lf 1007667) (lf 53330676293649))) (node (node (lf 13221601413) (lf 486415151055323148) (lf 53332555817045) (lf 3350935)) (node (lf 12013756563) (lf 102816351084699) (lf 15772442787) (lf 3252619)) (node (lf 837756402579759250) (lf 125908377182341) (lf 8389501029) (lf 837756402579759250)) (node (lf 106113677861009) (lf 5704933395) (lf 17114783975) (lf 106113677861009))) (node (node (lf 13490069641) (lf 7449468967) (lf 105180088500219139439820828) (lf 3227927)) (node (lf 117108525670533) (lf 4228341807) (lf 1062977070777794724) (lf 102266124582956)) (node (lf 1302559) (lf 57729796874311) (lf 130307497500845) (lf 1302559)) (node (lf 8338730055520019054755) (lf 50583239688212) (lf 16980598971) (lf 8338730055520019054755))) (node (node (lf 385055) (lf 4362477613) (lf 123710025195679) (lf 3326257)) (node (lf 86871620378770) (lf 1144019871287591070) (lf 57731273498697) (lf 1884262)) (node (lf 14966579355) (lf 15705260236) (lf 139654017663150) (lf 14966579355)) (node (lf 11745419427) (lf 122609976533143) (lf 17181941996) (lf 11745419427)))) (node (node (node (lf 1089541) (lf 129204227498147) (lf 6376104027) (lf 141304291885280)) (node (lf 14027071633) (lf 4228276247) (lf 1153045214564909216) (lf 3277149)) (node (lf 32437673631771) (lf 55531042086981) (lf 16040960235) (lf 126459138850916)) (node (lf 88521357631641) (lf 6510223433) (lf 67076786634802) (lf 88521357631641))) (node (node (lf 7231862348606289805445) (lf 130303739076749) (lf 51133398294557) (lf 3326217)) (node (lf 46731190509587) (lf 1126004372998013082) (lf 59930162274341) (lf 1245208)) (node (lf 18143888236565) (lf 1026937276964839556) (lf 8389500973) (lf 18143888236565)) (node (lf 8265006124671624741008) (lf 14430150867) (lf 8523849851) (lf 8265006124671624741008))) (node (node (lf 9887797121270329483268) (lf 16040468655) (lf 53332690034775) (lf 3277083)) (node (lf 1237015) (lf 69823216705567) (lf 495453140528414758) (lf 117659287601196)) (node (lf 6375612447) (lf 468418346611163144) (lf 1957999) (lf 6375612447)) (node (lf 1315075282931302404) (lf 972894631594852500) (lf 16846250171) (lf 1315075282931302404))) (node (node (lf 1433759) (lf 11879702701) (lf 140202699612319) (lf 3195205)) (node (lf 18143619768341) (lf 4362584112) (lf 860261) (lf 116560715481146)) (node (lf 53328528793629) (lf 7315529805) (lf 7449976881) (lf 53328528793629)) (node (lf 11208532105) (lf 9076770979996205891734) (lf 69827176546398) (lf 11208532105)))) (node (node (node (lf 1409392645) (lf 129205167055019) (lf 6376087635) (lf 3187075)) (node (lf 1812127763) (lf 3355754518) (lf 7181475939) (lf 3277151)) (node (lf 102815008792731) (lf 11953940565911115702276) (lf 9224444023324234498218) (lf 102815008792731)) (node (lf 123705863954585) (lf 12396644407632368042000) (lf 2023603) (lf 123705863954585))) (node (node (lf 1188963496839159812) (lf 1062944631225090188) (lf 53332555767837) (lf 3244303)) (node (lf 46731190509573) (lf 35738356244527) (lf 486445941139210276) (lf 125354526933016)) (node (lf 88521223397525) (lf 179227241021511) (lf 59930162339885) (lf 88521223397525)) (node (lf 2886000675) (lf 14430134419) (lf 8523833451) (lf 2886000675))) (node (node (lf 112710479126669) (lf 12819226791) (lf 69825498701855) (lf 3309861)) (node (lf 47830836387863) (lf 106115691405487) (lf 9076870068535266394278) (lf 138550008840236)) (node (lf 6375596055) (lf 7969930299079227113608) (lf 7449927727) (lf 6375596055)) (node (lf 11611185285) (lf 52232641372183) (lf 8389607532) (lf 11611185285))) (node (node (lf 5435957261) (lf 11879686289) (lf 53332690051105) (lf 3293511)) (node (lf 13745371906056) (lf 141300197744801) (lf 128108608659657) (lf 109964048269376)) (node (lf 35736342732825) (lf 6241755149) (lf 7315529777) (lf 35736342732825)) (node (lf 1044931881714614408) (lf 119311441764553) (lf 141304358953151) (lf 1044931881714614408))))) (node (node (node (node (lf 286725) (lf 32438613270563) (lf 123709622493385) (lf 9445881521099197104318)) (node (lf 5436088337) (lf 417827) (lf 53332622835744) (lf 3260747)) (node (lf 720660063086346376) (lf 1153027620231053472) (lf 1925227) (lf 125357748158536)) (node (lf 35736342700049) (lf 13758931085) (lf 59380607877168) (lf 35736342700049))) (node (node (lf 13221568645) (lf 59926672416805) (lf 14698569883) (lf 3285391)) (node (lf 12013707411) (lf 549473243359494170) (lf 15369789603) (lf 3285391)) (node (lf 102815008776339) (lf 117111478853765) (lf 68726792478821) (lf 102815008776339)) (node (lf 106113677893777) (lf 1728595) (lf 1859763) (lf 106113677893777))) (node (node (lf 13490004101) (lf 4228259887) (lf 51132995575837) (lf 3227925)) (node (lf 86321931657349) (lf 8523358271) (lf 8707908163813707907236) (lf 102265050841116)) (node (lf 87971467575436) (lf 15436792007) (lf 139104127639725) (lf 87971467575436)) (node (lf 11476983971) (lf 50583239802948) (lf 17114833147) (lf 11476983971))) (node (node (lf 112711552966797) (lf 3288719405) (lf 12913288357382577635358) (lf 3309867)) (node (lf 87421443301523) (lf 140200551866543) (lf 1908841) (lf 1753174)) (node (lf 12819112095) (lf 181426532859980) (lf 140203773485231) (lf 12819112095)) (node (lf 6912532515) (lf 122610110881991) (lf 140754468946156) (lf 6912532515)))) (node (node (node (lf 1335429) (lf 10994736881380318601250) (lf 1008925627905638600) (lf 141304359002305)) (node (lf 11879456909) (lf 12550824099) (lf 141302345441441) (lf 3227987)) (node (lf 972865490711134344) (lf 55531042054213) (lf 7449960547) (lf 138552827412566)) (node (lf 87045020344130017658339344) (lf 53331750395977) (lf 811091) (lf 87045020344130017658339344))) (node (node (lf 11074183301) (lf 486413501586505740) (lf 68725987057755) (lf 3178761)) (node (lf 1220629) (lf 855786745484361882) (lf 1876069) (lf 3187075)) (node (lf 981871590655615122) (lf 1026937276964864197) (lf 7315693645) (lf 981871590655615122)) (node (lf 123708011454617) (lf 6107619411) (lf 17114783959) (lf 123708011454617))) (node (node (lf 13490135177) (lf 7449600047) (lf 105181121531399715726917660) (lf 3277079)) (node (lf 702645114753925252) (lf 4228341791) (lf 1892455) (lf 105564659515436)) (node (lf 2214846491) (lf 44535120437257) (lf 139104127393965) (lf 2214846491)) (node (lf 1351717) (lf 119311307530437) (lf 17114816747) (lf 1351717))) (node (node (lf 148437157003280) (lf 3288702993) (lf 140202833862871) (lf 3277119)) (node (lf 117658348617879) (lf 1144019321196232862) (lf 860263) (lf 2064508)) (node (lf 14966579351) (lf 1679437) (lf 139654017630382) (lf 14966579351)) (node (lf 15503515811) (lf 9076798002144061571270) (lf 2089087) (lf 15503515811)))) (node (node (node (lf 1409359877) (lf 129205167038635) (lf 6241869907) (lf 141304291655872)) (node (lf 7674638256168252833928) (lf 4228177943) (lf 1153045214564843680) (lf 3162463)) (node (lf 10404224882845128286226) (lf 55531042021381) (lf 15906726115) (lf 138553766936676)) (node (lf 106113677910173) (lf 53331750363153) (lf 2056439) (lf 106113677910173))) (node (node (lf 1122313) (lf 792728653582860428) (lf 68725718605853) (lf 3178765)) (node (lf 15944596496389) (lf 1126002723126591642) (lf 486445941139456068) (lf 102264782405656)) (node (lf 18143888187405) (lf 1630279) (lf 7315497005) (lf 18143888187405)) (node (lf 1335331) (lf 14698586323) (lf 8389615723) (lf 1335331))) (node (node (lf 86321394720901) (lf 11745452199) (lf 69825498701915) (lf 3326235)) (node (lf 1677910035) (lf 8523341871) (lf 468430992672604198) (lf 123156845821996)) (node (lf 2080595991) (lf 468418346611146760) (lf 7449960551) (lf 2080595991)) (node (lf 11611185315) (lf 117112082825364) (lf 16846119099) (lf 11611185315))) (node (node (lf 11678236816) (lf 106114751783085) (lf 140202699579551) (lf 3227973)) (node (lf 18143619768329) (lf 4362584096) (lf 7047258185) (lf 125356808634426)) (node (lf 35736342749209) (lf 6241755205) (lf 7449944145) (lf 35736342749209)) (node (lf 15637815463) (lf 9076798002144061472918) (lf 69827176546366) (lf 15637815463)))) (node (node (node (lf 2483200005) (lf 129205167022243) (lf 8255168603) (lf 3195139)) (node (lf 5570224147) (lf 4161060886) (lf 6778806307) (lf 3318163)) (node (lf 120407194837147) (lf 117111747322053) (lf 1941613) (lf 120407194837147)) (node (lf 123708011454623) (lf 114912724066449) (lf 2056419) (lf 123708011454623))) (node (node (lf 1188989885118226436) (lf 1062946280693858444) (lf 68725987057741) (lf 3260687)) (node (lf 10182728842672787832836) (lf 35738356244511) (lf 130307497681093) (lf 126454038577176)) (node (lf 88521223397517) (lf 179227241136199) (lf 68726792233005) (lf 88521223397517)) (node (lf 6644097059) (lf 14698569875) (lf 8523833435) (lf 6644097059))) (node (node (lf 112711552868493) (lf 16040452263) (lf 69825364451415) (lf 3326245)) (node (lf 5838675991) (lf 106115691405471) (lf 8781695141208057757862) (lf 1523770)) (node (lf 6375858207) (lf 8560226109437932765320) (lf 8523735087) (lf 6375858207)) (node (lf 15369347237) (lf 51682885648454) (lf 8389607516) (lf 15369347237))) (node (node (lf 2214731785) (lf 106114751766673) (lf 53332689952801) (lf 3342663)) (node (lf 17593863946248) (lf 106115624206496) (lf 15638257893) (lf 116561118134336)) (node (lf 53328528777241) (lf 3984911095072614285324) (lf 60480388137040) (lf 53328528777241)) (node (lf 127554490237064) (lf 119311441764505) (lf 141304358887615) (lf 127554490237064))))) (node (node (node (node (lf 286739) (lf 58827831877675) (lf 123709622493337) (lf 9445881518900173848766)) (node (lf 5436219409) (lf 417811) (lf 53332488618016) (lf 3342667)) (node (lf 7969714099905612644488) (lf 140750441808032) (lf 7449976939) (lf 138551887888456)) (node (lf 53328528744465) (lf 15906480269) (lf 1007715) (lf 53328528744465))) (node (node (lf 10000375941) (lf 216197523944275980) (lf 16846119067) (lf 3293443)) (node (lf 14161191059) (lf 105015911276699) (lf 15772475619) (lf 3309935)) (node (lf 120409073901723) (lf 125907571875973) (lf 59930565189677) (lf 120409073901723)) (node (lf 123705863938193) (lf 5839167571) (lf 1728691) (lf 123705863938193))) (node (node (lf 10268844169) (lf 7449485359) (lf 68725718556701) (lf 3277077)) (node (lf 117108525703317) (lf 69823350956079) (lf 1044961022799544484) (lf 125354795368476)) (node (lf 86321998758028) (lf 1646665) (lf 139104127590605) (lf 86321998758028)) (node (lf 12013854883) (lf 50583239802900) (lf 16980599019) (lf 12013854883))) (node (node (lf 918828891648401540) (lf 4362477615) (lf 123710025195735) (lf 3326251)) (node (lf 118207768879251) (lf 140200551866527) (lf 7047274597) (lf 1835104)) (node (lf 10671579287) (lf 1925325) (lf 140203773452463) (lf 10671579287)) (node (lf 6912598055) (lf 122610110881943) (lf 17181942010) (lf 6912598055)))) (node (node (node (lf 1335443) (lf 102816082665643) (lf 1008925627905540248) (lf 141304358772929)) (node (lf 14026940557) (lf 12550824083) (lf 1153045214564909264) (lf 3277139)) (node (lf 972865490711117960) (lf 46734143692805) (lf 8255299691) (lf 139652339056726)) (node (lf 87046200935750735069642768) (lf 5436448841) (lf 811059) (lf 87046200935750735069642768))) (node (node (lf 13221666949) (lf 486415151055273996) (lf 53332555816989) (lf 3211529)) (node (lf 15944596496403) (lf 1126004372998078634) (lf 59930162520133) (lf 3219847)) (node (lf 981886983952621714) (lf 954875284611965060) (lf 7315693613) (lf 981886983952621714)) (node (lf 123708011454609) (lf 5839151123) (lf 16577781975) (lf 123708011454609))) (node (node (lf 900803498022609028) (lf 11879702695) (lf 105181121517887267174711324) (lf 3326231)) (node (lf 954846693886673028) (lf 8523341883) (lf 61029808136231) (lf 109962706092076)) (node (lf 2214846487) (lf 468418346611163204) (lf 1067481769849749676) (lf 2214846487)) (node (lf 55528357404707) (lf 118761551708356) (lf 17114816731) (lf 55528357404707))) (node (node (lf 1302673) (lf 4362477585) (lf 140202833862815) (lf 3350935)) (node (lf 117658348609682) (lf 1581121) (lf 7047274569) (lf 2080894)) (node (lf 1318945) (lf 5436448837) (lf 7449976937) (lf 1318945)) (node (lf 15503581351) (lf 8191327264458147414166) (lf 69827243663455) (lf 15503581351)))) (node (node (node (lf 2483101701) (lf 102816082649251) (lf 8255152219) (lf 141304157438144)) (node (lf 1543675923) (lf 4161159206) (lf 1859683) (lf 3211615)) (node (lf 10404368998033204142098) (lf 11953868503918762827780) (lf 15906726059) (lf 10404368998033204142098)) (node (lf 123705863954589) (lf 5436416017) (lf 2023651) (lf 123705863954589))) (node (node (lf 40133852209157) (lf 1062946280693907620) (lf 53332555767885) (lf 3162383)) (node (lf 46731190542357) (lf 1564735) (lf 486445941139456036) (lf 109961363914776)) (node (lf 414348759850500116) (lf 56630687899719) (lf 68726792429645) (lf 414348759850500116)) (node (lf 2617548835) (lf 14295916691) (lf 8389615707) (lf 2617548835))) (node (node (lf 95117487743109) (lf 12819226795) (lf 69825498701911) (lf 3178785)) (node (lf 47830433718291) (lf 8523341855) (lf 495453140528185382) (lf 125355869110316)) (node (lf 6375596059) (lf 119311039013061) (lf 8523735147) (lf 6375596059)) (node (lf 15369281699) (lf 118761551593620) (lf 2072701) (lf 15369281699))) (node (node (lf 1187857) (lf 12953460911) (lf 1144037465621479582) (lf 3211591)) (node (lf 18143619751945) (lf 35738289045536) (lf 7047258185) (lf 126456320278586)) (node (lf 53328528793625) (lf 7315497029) (lf 7449944113) (lf 53328528793625)) (node (lf 96768164659336) (lf 9076798001593970114710) (lf 69827176415294) (lf 96768164659336)))) (node (node (node (lf 4630683653) (lf 1053937981860438178) (lf 6376087579) (lf 3227907)) (node (lf 3025491222364862709779) (lf 34088216215574) (lf 7181492323) (lf 3342687)) (node (lf 102814874558611) (lf 125907840344261) (lf 7315742821) (lf 102814874558611)) (node (lf 88521223381137) (lf 123709085524113) (lf 2056403) (lf 88521223381137))) (node (node (lf 9731907717) (lf 1433647) (lf 53332555702301) (lf 3293455)) (node (lf 86321931657363) (lf 69823350956091) (lf 130307766132933) (lf 138548666662936)) (node (lf 86322065875085) (lf 127008023060679) (lf 110016824868412175078228012) (lf 86322065875085)) (node (lf 11208532131) (lf 981902380739747986) (lf 8523833403) (lf 11208532131))) (node (node (lf 95118293049477) (lf 16040583343) (lf 69825364418591) (lf 3227943)) (node (lf 5838659603) (lf 140200686117051) (lf 9076843046387410583718) (lf 1572928)) (node (lf 3468267126628559306774) (lf 8560262138234951729288) (lf 69826438324271) (lf 3468267126628559306774)) (node (lf 15369281669) (lf 51682885648406) (lf 68727664902236) (lf 15369281669))) (node (node (lf 3288473609) (lf 12953460881) (lf 53332555735073) (lf 3162443)) (node (lf 17593863929864) (lf 140750441922736) (lf 15638257865) (lf 117660629778496)) (node (lf 35736342732817) (lf 15906513101) (lf 60480388137008) (lf 35736342732817)) (node (lf 127555161342088) (lf 123709622509769) (lf 9445881521099734106334) (lf 127555161342088))))) (node (node (node (node (lf 141839281831940) (lf 10994520702001000833058) (lf 119311307448473) (lf 9408965512754617893054)) (node (lf 9731940489) (lf 3959840803) (lf 141302345490649) (lf 3211601)) (node (lf 972865490711134356) (lf 1613893) (lf 8255283307) (lf 138552693194836)) (node (lf 53330676293657) (lf 1062963875027648652) (lf 1007699) (lf 53330676293657))) (node (node (lf 11074117765) (lf 3984712917445207425036) (lf 1126021967331868826) (lf 3326211)) (node (lf 10403111059) (lf 105015911211163) (lf 15504007331) (lf 3342703)) (node (lf 120409073868947) (lf 125908377247941) (lf 68726792478765) (lf 120409073868947)) (node (lf 123708011454621) (lf 6107603027) (lf 1126035161941164210) (lf 123708011454621))) (node (node (lf 110511187435657) (lf 3154468903) (lf 68725718491165) (lf 3211543)) (node (lf 117108257235077) (lf 69823350956063) (lf 1062975421309026468) (lf 1409068)) (node (lf 87971467526284) (lf 40136939708425) (lf 139104127590573) (lf 87971467526284)) (node (lf 15235080355) (lf 46734747664404) (lf 16980599003) (lf 15235080355))) (node (node (lf 253969) (lf 35737416605713) (lf 140202833862875) (lf 3178801)) (node (lf 118208171548823) (lf 864796144299262110) (lf 7047274597) (lf 1867876)) (node (lf 12819095707) (lf 1925339) (lf 131407344877742) (lf 12819095707)) (node (lf 1324114368627269666) (lf 118211661586583) (lf 16980590828) (lf 1324114368627269666)))) (node (node (node (lf 10872832132) (lf 102815948431523) (lf 1794139) (lf 141304224555201)) (node (lf 11879587985) (lf 102266595197074) (lf 1013431976446263456) (lf 3178845)) (node (lf 1269787) (lf 55530236715013) (lf 4501501009324950700074) (lf 138553498501216)) (node (lf 87046201075363972919820304) (lf 6510223437) (lf 679987) (lf 87046201075363972919820304))) (node (node (lf 13221798021) (lf 130303739125901) (lf 68725718605909) (lf 3227913)) (node (lf 46730922074131) (lf 1126004372998078618) (lf 55531981545509) (lf 94568200896536)) (node (lf 1286173) (lf 1026932878649892996) (lf 8389501005) (lf 1286173)) (node (lf 7084274890716363292816) (lf 12470404365078758055954) (lf 2056315) (lf 7084274890716363292816))) (node (node (lf 42334217805837) (lf 12819243183) (lf 1826911) (lf 3195163)) (node (lf 954848892909928580) (lf 69823216705583) (lf 495453140528414790) (lf 116559775957036)) (node (lf 4228128799) (lf 468414498119122952) (lf 1135037413930401964) (lf 4228128799)) (node (lf 55528357404677) (lf 118761551708308) (lf 17114816699) (lf 55528357404677))) (node (node (lf 1433745) (lf 11215908654132681342992) (lf 140202699612375) (lf 3178821)) (node (lf 1253401) (lf 35738356162593) (lf 7047274569) (lf 109963645616186)) (node (lf 35736342749213) (lf 6241787981) (lf 7449976913) (lf 35736342749213)) (node (lf 126455515504802) (lf 9076798002144061571222) (lf 69827243663423) (lf 126455515504802)))) (node (node (node (lf 4630585349) (lf 129204361715875) (lf 6241869851) (lf 3162371)) (node (lf 1812111379) (lf 4161159190) (lf 6913040483) (lf 3244383)) (node (lf 10404369013426501148690) (lf 11953940561512800755716) (lf 16040943787) (lf 10404369013426501148690)) (node (lf 106113677910169) (lf 6510223377) (lf 2023635) (lf 106113677910169))) (node (node (lf 40133852274697) (lf 8707655931444491223180) (lf 68725987057749) (lf 3211535)) (node (lf 46730922074117) (lf 4362592315) (lf 468429893160960036) (lf 116558433779736)) (node (lf 414348759850500108) (lf 179226167279687) (lf 68726792429613) (lf 414348759850500108)) (node (lf 2885984291) (lf 14698602707) (lf 8389615675) (lf 2885984291))) (node (node (lf 95118293082253) (lf 16040452267) (lf 53332690001951) (lf 3178789)) (node (lf 2080579607) (lf 96114251527134608856825886) (lf 9076870068535266394310) (lf 126455380754476)) (node (lf 4228112407) (lf 128107668971721) (lf 8523735143) (lf 4228112407)) (node (lf 125905692565667) (lf 1761367) (lf 68727664902236) (lf 125905692565667))) (node (node (lf 2214731789) (lf 12953460909) (lf 1843297) (lf 3227975)) (node (lf 17593863946260) (lf 4362469408) (lf 860233) (lf 138550948364346)) (node (lf 53330676293663) (lf 7315628109) (lf 7449747505) (lf 53330676293663)) (node (lf 127555161342116) (lf 123709622509781) (lf 69826371108926) (lf 127555161342116)))) (node (node (node (lf 4630814725) (lf 1053944579064422562) (lf 4501428942933745877018) (lf 3252619)) (node (lf 10134659219) (lf 1531963) (lf 15504023779) (lf 3178861)) (node (lf 120407060603027) (lf 112713432342661) (lf 8389501035) (lf 120407060603027)) (node (lf 106113677893785) (lf 123159329734856) (lf 2056371) (lf 106113677893785))) (node (node (lf 10268778629) (lf 3288719403) (lf 68725987057693) (lf 3326223)) (node (lf 117108257235091) (lf 4362592303) (lf 1062977070778040516) (lf 94568469331996)) (node (lf 720662262378037388) (lf 14362935495) (lf 139104127639781) (lf 720662262378037388)) (node (lf 11476967587) (lf 1744981) (lf 8255266875) (lf 11476967587))) (node (node (lf 112710479093893) (lf 1450033) (lf 12913153249393756520478) (lf 3309863)) (node (lf 5838725143) (lf 140200686117039) (lf 9076870068535266164902) (lf 1638472)) (node (lf 10805829787) (lf 8560262142083443753096) (lf 13503584176538450182190) (lf 10805829787)) (node (lf 1368103) (lf 47834259308566) (lf 8389492828) (lf 1368103))) (node (node (lf 5435957257) (lf 1466419) (lf 53332622934096) (lf 3195211)) (node (lf 88520954929301) (lf 140750441922720) (lf 15638241481) (lf 138551351017536)) (node (lf 53328528777233) (lf 14027432077) (lf 60480387940400) (lf 53328528777233)) (node (lf 127555161325704) (lf 123709622509721) (lf 9445881521099734106302) (lf 127555161325704))))))
set_option maxRecDepth 524288 in
private def p2479415 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17942f485c50b8e152c1b4479f889e1e7a447c44f0c0118fe31f833a911b09a42c1488b80ae08ca444c59d079d221e132851f0ea922162b084a50a31220e13b82fa90c3083c430836890b70a3442d83689103174c213487f87da0fbc2d683408d170a3434546ad87020f4a346c5d30d1a0aba355c03d01251aa624c85908d47126c2c8469b8eda01cc08c82aa8d270a2c15945958b4a0f4a26dc4db0b2a137a346c127001d1a2e145800e8cdb171c43f46698cda19a2332c66d0cc9196e336865a8ca719b4329464d8cda1932318c66d0c6101ae34d806a800f1a6c00346798d3619e2310c6a30c410ebe35483ae8cbb1aa432e46498d521922321c6a90c8519de35486768cff1ab433f461b8d5a186a338c6ad0ce1190635686408c6b1aac31a463d8d561a4a1d7c68b075d18e634683ae80d718f403546358c6a01aa312c63900d5001e31280068c43188400344c389f6130a43fc3b3084d19f6203867c8fab150c3ea487d89ce1ee23d0c2810f411ce61298738906f095c41b487b902a176a43cc46b092121de2d6833d09ad21d61d2887381b60f7240bc33d102d21c632582b1856201aa437c5510c0d21b606d82988ef713ec3bd486b893e130230dc61b000d21a628d876a90cf155c2f9476b886e175a308c4770c21023e047876a8f0710dc2ed427984f21e0a432c58d0969218e10782ac90c31744156485f84f201ca42ec3ff07dd216e2e882130559071e2d885dc838b071c0e285a68cd7117422d875487830f041e146558caa01aa0c5c06b0316195631a86ab0ca90fce2d6816487db0fb42cb83f28c7716b419e83f285af0b5c335806a85631a8c31d42ab8562167c155482d88aa20b242cc33306b5215e02b813e90ab07640ff4853856a0c02428c0d10531213e2c385d68783162c1e084b6909b03941f7484b83b61dea261c1db093e130a3a6c5510e992126025810c8ed309f43b44605808a024a301c6050b26180a423c4a1098121162ed88438b0e0f0a420c3a507bd008e01181f4907f0e442c1483d8a62177a41dc5b10bb520e606883ee906f145c10e483583ba1302419c1d3041e08ca418c20f039120be1d5845107b520b62d885f48c2f1aac30b80068ce71aa4339482b82da1212414c0db01f1209e02581fc8c5f1aa431748258b52129c2d34685887e176a1b1c68506c5208614088209047146c2f34821856e203a40fc597079920761d883f9079d206e1c98350903314a42ef481780960d7240ac5870789204e06b80d30c3d20461c88352901f036c14b480d866a134a139c27b04e601ca333c26f0cce01aa405c17b090918de31b806a900b09a44024809866a201e24b84ce825b05a409647e18a961f82402c18105ed200e15b82f08fe7139c3f9437d86fa17a2400c3a507891ffe1c884848d031a041b147fd82f20bca3fdc3a507851fe624b84b28fef0c2c27984b88feb061c07b47f3892e14b425a47618ec212da3f8c2b705e51fbe18587648fdb10e43f5c30b07911fa62cd84ff09811f9e2e186ec8fcb09a417b47e384d205b417b46838d22188e1b186230d051f86031823a8fbf0c6c1fc83cc8fbb094c0e1821e8fb70c9426247d98bba1f5e2c284b48fab084c11c47bd893e13ec3de47d3893e16b419e84f909b91f4629887288f9f13ec0fb466b8c761a8c33547cd8a5217623e5c32707991f261d983d28f8f127c19084f909891f160ee832909891f0e0b682f28f830b0c17847bf87660f323dec1d509811eee06383d08cfb0104191835c8c33186433e83628f73125c25a47b784da1ed61cb85828f670d0c27e833e8f6316c42ec47af8a2215a412e825705591eb603e807b05e91eae282850b09651ea61d283dc8f4f0d3c03f834c8f4b16f415047a38b1217d23c6c2770f191e8616682968f3f0e8c1f7479d84ea0bec3cdc25903f91e6619084be8f2f155c2bd4795867a0fd233fc67f06c51e4e17182e500e51e46304878f88d616ac300478d83a607d23c5c20f05651e26062878787620f3a3b6c2d90ed91e1622a85f48eff0abc15981630efd1e0e1388072837b07f40de81fe8f0310dc242477f84aa01ca3bec54709811dee24f84c48ef30cf42d683f08eef16c429b85d88eeb11143b9c5b70bb51dc619084c48edf125c27384b68edb0b6c039476b849e058c039476984ea01ca3b3c3b3079d1d6e2d084a30eb60f423b2c3a5078d1d8e2d583ee8c9f1ab432747618b160f1a3afc407017e04223aec4390791198635686608eb702fc0074759859a17d23abc5590aa61d5603583630c6e1ab433f43cb8b420f2c26247538872060424047518b92169a0b2c49f09f61362053c165014e03a23a7c17905ed1d3622785f08e970ec41f7474982ce109a3a3c3b107d51d1605f83b5079d1d0e0e581fe8e830e9422283c48e7f00cc07d473d80d600ec31a86ab0c5518fe33d862980d618a431f473b887e120239cc1c303dd1cde0ef81f88e6b061c1794733856e1cc60c082f28e5f0eec2d3461f800e01ac30d86ad0c6d1876003861f0c391cb6036806f05cd1cae00383630c3a1aa43404627800e18a431347298b6e1762333c6350d56199a393c1a5032a01ca392c58d05291c8e0f2855909a11c8606f845705821c7e1ee858f052d1c761c7843d09091c6e216845109011c6619083cc8e2313c427587108e2f0adc38ac26905e1) (ReplayFast.packedGroup 6 0x8ea501c5f5049617c2349c5d10d252806106823293ff174c09082ae93fb068c0298146909b0ee442645358a6a10ec2ef46558c6219ea0c6c655031920c614584a703a620c246bc1df11ad27ee090888093f31f9c2f049f7886e20ea4bbc26d12ed1d362d6874c90c30a2c430480989ca2022004c5d30011107e2dd841e9183127c46048858b9622124ddc5d11375241e1d383a90c4e19ec1b18337120d27d62e0859093e7084c15949c383021ffa480c0db12011a3619a839109da0d322bcc53113b503b6036804501da042a12ac579138506fe16c82b3037e0872004c127051a003400483670d1a095415949f189da0cd44ab49ef810602042bf495792ae0f7a4f6c8230af924f622a8453127927ae27f84be93d314b4131857c93cf03244f2c0c1001d1c4e298871293c716941f548a185fa0bfc13a899e89d313a445043938726062424249e18726120a406c4e9092e20324efc309061e1caa287c4550f0a161c1ed42058aa6081428749dd80a604fa4ecc32913b1276e21f85de93b31f1406485a107a5275e29887b08e9b0cf443b874d07d527560ee81fe93a7146c3d849d187020cc24e7c6fb04d21b3a4e6c2cd1165095612a821c939714a443e49c991ee18dc22c85f4938f0a04166829c938b125c27284d09387225c2bb850e822b0ac43288755022a16fc15146858b621a124e0c1dd137f075400749bd858617d226fc5ad09fa0cf426f49bb8ba60da24dcc25504b207224dbc8150bad26d62d985230bb126ce1e3858b096526c62168453090126161c8847e924312644904433886626124d7c42d08a611fa4d6c30b0ec1185e30b866f062926ae0be8962935304340b08108934f197431249a5848a090426849a3809607fa4cfc1a3133d26861998960933f064c039499d80fa01fc2c1499b802e0c624bcc9790bb1266603f807b0905213e42783c2931315542bf48878582221c2158988932f16cc29385d8910f176c2ef85b5110d265629487b0910f14bc443499381b60cd41ef858f053126462c783de931f036c07d498d81f2262e05780b70c35262621d8976930f10ac4c2c5b50bb5260e21d89818a5e177a4bfc2f105ee250c15f81890ea925f60b580ec92f7115c228875492f3161425945dd8bba12ca4bac51f12e925de13288870eaa25d62d985d892e7156c2aa87548043008401581fa92e30e4427687968e7705ec39d496f89da0cd41a8480789ca155c40348098aae20222eec5850bb925b621b85de81d30fc41f5816b013e03a24b5c47b0b0125a64338585099d259e2bb88970b7217ca4b2c3910905258e13682f692b316e44ac4961874a0f6a4afc2c504ca0bd246ac51d11a925761d883cc92b7155c43385f70b72227a4acc5bb0ea9255e2c584ce92ab16ec2f847bb86461eea44bc397112d254e06d880f0b1e0f724a8c52d0af9253e2e385e491232244364494d8b0e22ea4a5c1a3129309f4182454d8b8a15324a3c72310252516068844f10fd10762d283ce826b101c1e84019883a04dc09a801900a1250e160893f82ee0bca129c253127d218e145886292830a3408e82ae927f070c10e493d866e24ee33b8680927305840744937879a24d61e7802d065d24ce2c485f292630a0c142861a925f0c54338862c925b0c8426285a107a124ae2b185fe917711542f8465387b622ec2f845098966162c1e140998546026415082a30a12045432983628f030e5c0c287808a17142c2c849298b0615f43abc397071e1d5a45ac2cd1169249e222883a924b05340ac848082970aec0a582f28d470a1c351428985120ea42c8414b82960a8a491c499096523fe14080d711fd2486340891f8936187246ec67f11ee23743aa491d81ae03da48dc2cd0be524661d383c2922f15742f9491583060bda489c17501ae03ea488c5550be5243e3418448921b054c151490b8882242629785d68f2b16b43ca49078aa6133a482c4a3098d240e0b982f2920305ec07b48ff85960a5a46dc8cb11b614ac33f48fd8d42157a365c8910d9523ee0c382f691f3226436348f785aa0b4c31b48f582ae03da479c5c50b8e0da2471c17f090922a62c188a9072e18da225c8e3078a23ac22548f188521202477c2870d460c5a476c38f086a11fa475c3c506e60f1a225c6230d22112a347c8e30c6a0ac4347869908be0e943b283c506e6112a474c8e308bd239e376860b0db923962a385e691c70e9c20883c4883f0e9c2148453083d23162de8159118923860a781510be9063e32a818e91bf16f422c88c49153160c2be838f11510b3e2de82cf11bb156c2f948db919612e4188867e91b30c1c01848d78aa2136246ac52b0d01234e15e85f491a30af445948cf8aae17c2066c0a10199233624185770bed232e28e8499096923261d384290789231e2aa851d0af9231616885f491870c1c1c348c1863a13e425f48bf8b8a14fc2f348bd857a1ff245bc3a5116d22ee199855109ad22e62a2853f06d122de05a8439078922d62de8784916716f443348b189ae137412d8568915f10a421a8362915b0af417848ab87260e2c44f48a98aaa19fa453c49f0b06160428d8551097e135c18388a586660d32451c6250cee0ce2450c49709a5227e22984590ea922760c280fc91370ea41e248998a96150c1b447f78a5a1fda44bc38f0ea92256227833307d9224e2d083ea9123)) (q (ReplayFast.packedGroup 6 0x17b43f043938bee09241c9464180d211641c946218b7212644de879f0b210a1616187ad06561b9c3208589050a1e8c2f9862108a606043d54641858609c43d682950c8206044d882f50ede1212111c64504451f8631d86e88c8b0b0c5388a5c84470f5c16186c7141e1cc407787ad0c820a141114641852a190414b46218b1e0a0c1e283c306261912111c22307ae0b0c36380ef14ba113c31d8621052e162450d47ad88b224323d5c2f5090a09144b3476f8482259a310c2f11286099c130887101c1143e1618455153e1c840c48a94872722bc50288cc84e3062417a80850909040637086dd0a1e0b0c08086c1030210e43a982f511e21dbc242410188021b7c1eb82c30c4203bc19586e706162a141c986db05d2030c540810104e10e4e27a830b058616f44a588df137a17cc0da82490f560e4c45588af06a61eb431442e9811e0ba400746218c42143e20583450dc60b0c22a850f14c217dc3d184cd0529188620082238fc20f5c16180ef04461b1c36f86e706162a140e681cf0c420ea404a83c6844703bc161829b052e16242f982490f46116422982830b1a1b1c36f86e7112613d41c9830b09661eac21a822312fd224e36f86e709ea224a52fc7310d811f8652f8aa70c8f171c45c46418c820f142c381670be6192c12482b08c83025407086470c96190415880bb04920074546427183b200fc02e803104e22a02310c6270c42186c32580e100d2019c49289c90b7222ba195c547154d09c653b832b04e21f82553c6130bd12a1627a8a84940309c45004aa588aa26124a2c9450be904ae156812b05652a8e1b488bf0da92a86253875185161d4254fc455058626f42c485b90b760a5439085f70906092444b4a9d8b620b0c41d8a7113790c9619284c894fb155c53e4a9b89e60c2c1a64a9992e625642f94a978bee17d42dd8972952b17dc2fa855b11da2562466c8cd05e92a4e4ac859082cf0e941d480e08257059c0954a91851a1cba174c5c9017a0a3408e894105660834174814094ff1724472476f88b2259c120824512660a522f6c49709ce1dbc18583110bda219a507c18904ce0bd22f6c5b90bda283a41cc5991071297616185f50b5e297a449c5890b1a0a0c14288650be612dc28289de907309fc2d28839052d18ee19e863b01a2224a1c9c39314fe18dc14b89310b1e2972547c2490529224e2d6829b052e077c2c487a30be6113c2a88892944b030c51249e38b32278a502c17714092a3642185f2951700a41974a858ede2a12518ca3106710ba60b182e88c8b188432280ba94ff0e4c49286370c4a29fc324800101c12a2618887fb06ee12e2543c12102810636041818c94f3020453c4a85861612e41e084b706ee10a42c2849909361c9434085f3049219740f34a838aa2077c26d450f94c21e1419c85b90b76143c33a84350cfd2a0602e814694ff186c49883a9052e02541e24a7d89a216144674a7b80960c8427f835c94df04645374a79810a120a478c45311e129de53b819100e5287e50f83dc94ef01140ce810294eb27dc375486f832221ba539c2f308f21e8a469c5bd11a529c623c82f294df064409f4a6d88ae0f82535c07b031929a62c98a5e94cf099c17b4857823a215c03949e182fe2782532c16f02fa189233cc6790cbd298e163893e94c311544b0450f88aa1e1428787fb08fe16e42dd833906da24ea52fc6130bc91fae02f814687830c2c1e087ea94bb0c341e1490d82ee12022f1c5c90bc51e9e05e80c3001d02664868098869f0d3c3d3803894b701640a34a598b9e25020cbc1a9032e01ca3bec1db0ef91e261fd878894af041c08680e7008a01ca523c2bf148d21be0ce80728aff21bc2bf4047808e01ca3d9c4e10f6613623c5c4f70f152256068889494ab0dcc1a6470389ee13c43814a5394a213123efc3b10fbd29461938368949f0c9c2a484c8949b0c8c1ea4a4b82ae03ea524c4850822118a521c3b11485291e13282f0904b173c1458824938327043e74a45879a00b41e748b1893e22fc4584a4387f21c62520c3b713f528fe19083d4947b12041b7848292af0af4179491b8b7a246a276c4ed066a036c4ab4a3b830e1f9251cc30706b528de1368914946b09b417a49638312258a519c5c30c161792471c39711c528c6313867a945f067c44146598a521daa003c0070cb20742516c2a305e2052c2ed841712ed013602681f494570cd41ed4a298b6e1f32513c42b1075289602e814494470c4425944478a5e111c2ef4a218a6217620dfc1bf055d287e2c388ce943b17242f34a17876a003a449c89309c128160c4862893730764502494b8502285a450c3fb0e8d222e18584b890c3099c3aa485f84d21f02418c94b0eda22823c5c3910af5093e0f58830811f083c005878b011e21841558063023209e441942318b921792047c2311116023c127814302ce217a349c541143908c6107800b0f160a2c031805706d21db43c984a90d2617440b382e91372097411885189117083c005878b0516074c419888b00c60da425486931372059c0394a1d8a920da250dc8670dd128660a081450112019250bc2cd052928562a385c70bcd1e2e09085d30d161e2a44dc0af113515be2dd84530be215bc23f4a1385b20aaa508c7e70bc9283e49e84ce941b0ca42ca4a0b89ea282618589b2940f04840a14a0580ba) (ReplayFast.packedGroup 6 0x81c45646f7840e0bcc178826512651a3e0198a38840f081c331c0010dd9134627584d08a0f0e5c242441b89e2235a103c20701b626f451b8991074a254400082bf01b621d431b86290d3a106c0c387ab0fea03ec4bd80b713021cf4283850d0f15106e06d83a50d1e118405b841b1301095e28b82570acd081e15b8206878f18245084207856a254437b86eb0dc61e4437281870db6000415f82c105ee097c134826d0d8e218c10380b50d822964007805d03b226e43ea854b06d209562378a40840f01ac33182b10d32189431780fd11920954231820712ca000c01d425585621a6446480fd08c6120c4b2873d002e0f1c2c3858b04a91bde2e185cf0ded23d60a788f49323055c0ad87a892a30afc1608950922b16d42d989149303262c0ddc931037616424a9c53112d9254647888cd12ea24564bb89150ea924ce466818302e624ca4a2c441126b14ec2ef41bb83760a62499c97511e21d5248ec44106222112478c441130123362da88cc850f23c43634203850e080c3d2491983d2072236ac5d10da9143e2e889f287070e0c28748c58dd20cf4371442f885e246244cc295052e07940f1881290bb11544a947c3879a0c6e18d83688deb16f408884590f460a8a36bc44f10711b5628a82b28d9b0a0440746bb8cd62a5a35cc42b0a4f14ec29383628d5f10bc1d383c4899f1274267463b81b618ea22dc45b079d196e2de89450f4118ee4c8880e88b729144f2429b88220eac1ed408b81b6022c541829a88970c8427f83d98ee2196c4964329818e293209bc329018e0f5208bc117026d00be017800e81e3000437040059132179a000c44b07b2001436d88bd0002116c07887a088b70bcc225c3d9057a1b6a1ecc97f000a0f641618001015602bc05b86c108961b1c3e188f0889725a42e4826910460bd40b68173150e289437384f111ae156c312861d039a126c25a4001800a25a4000847712fe175422543d9800a0b0c48e408b9266203a032c04706b1001603282c312fe1c54002808b05d31bd4364408b8b7a2542002c2c300ca25fc000847708b61c5404586c70db60a042de894b0f420b3c2fa85f31436077c06888c5089e15443be86e7000a09b417a89350a36179c2cd859d0b2621743d9408b92fe0b0c38a86af011613ac27886bb0efa1ae2045c0650d660a044bf82c3000211dc22d87150d5e252c3d082cf11a2077c46286bb0efa1ae41ec826d05ea24d428d85e70b36164c51140658d6217ac000897f05860bb451a81a10c76138c27584f109ee1c5417485c90dae1b5436686c51126012c5438a070012030c00781d503d6019404581f88c7725fc51a80010d6217ac161845b0b9211dc1768a61034218ea530c26905ea208c49a855b0af928d622d86c087b313c4002c06b0c520ac432f869d0c960f640b381e7000a06d40dd80e115122a4a511c18d14d616042a884d909c213f419983510d6924d62bb865d831a160a31dc6c10d8e0ba617480c311e115de0a688e10b120a5a0aac2c305e6291c36d82c314ca197446882810b7a24d44a5415382aa054c3d182968ae306d400344df8dd2137c36f445b85860bc4179816f08b61ac222fca350d8d116e4bf826904ca09b400086c7146a11dc314869d07b21ba43be86e708b617d42fb8a970b0a15c4511445b88ee117c22d85bb0aee17ca22dc44f08ee18a434e83d90dd2117c22d86e30c7e0ffc31d8a9b0dbd117e314869d1532117c22183110ff50f662ab83d88efb13ec3be46f589c613ac27886f50efa1bca51ac4e309d613c451a4907874a241a102c5210409205e27e8816840b16fc10248178802205a3ddc4070f75297e2e482ae909713ec4254a5d87062a2a51ac6e70dd21df624f877c8d8b2a8c44986d48d7f1b1447286be944b22e42f3417d82fa0bda507c931052d24764b4800108ee05e405a89bd12be036c06b82b10d3223a42fa8a9708862052225c44b02e624724dec179016a03da4bfc9670dd50f6643385f70c8216242dd829707b2117a435c4fb10d525a60c18a3492cf0b0c3f049518be615d417847e18b621f82397c5d3001e1a2c397478782e61e1a49ac2a1121b06e40f348f1811e051c0a0805d023a003a475c69d08bd235e1348950919b10bc2ed486184c22182000c0010dc91e1e0c186368abb252c46b85f2800317ac17680008a1f00a4196444b8a1e17cc2fa868f0492157414a858f0895143e2c485870f0e0a54475850f0bed22462f285c9112100061618735000122b639a86e48003000435848ab92e615ea449c5450bcd21864cb886090e3266407d47e18be60bc42b887b08f5b150c109823487930c441e447ab886a0e3c242479f8a96179a3c3c5870b72112a3b7c5bb08a617d2000c0010dd91bee4a1899710c225fa32dc0c70eb5191642086750671000600086e48c83155c4b4462183a607ac0fc45ed84d222b2000c0010db9143e124895887830fec3c3400180022a7437540018586297c0008613018a17942f4859d0b8e17143568368872724d44ae400180020e4c37d8a9d0e0d0e4e0008a748657060416182f2850b13cc29683911119088e0908a2480031b8400086dc820313d41e0400185860404077850f0dc6088c110828514d20cac3738a730dc60b0c14a829701a21884457864d0cb619040708167000a000404a81d1078e0c2c36f8393089e))) (q (q (ReplayFast.packedGroup 6 0xfaa4dcc60f14211f0e25381eb13011b9623b85e480ff05ec03f43f188020fc2095c1a9025511de20187c28653101c194440b88ee102a0d8c4770361103623b840c8c2711dc309461588ee18521cfc477073d11d623b84748927124c372449189221b920d6c1ad0dc906560ca86e483330664372419b83361b92232c4650dc906ae0d586e48913122437243f787ee1b92245c48b0dc90ffe1ff86e487fb0ff4372440988121b921cec39d0dc911b623686e488d311a4372446788ce1b92235c46b0dc906860d086e4834b06943724487890e1b92202c4050dc9182630486e48c1b183437241a7834e1b92307c60f0dc9100e20186e4932301c4036869a91831514460457f89fa15fa3e1c59d0b8a171c3e149818b5a0cf426e494583b621aa496c0db07c10f4620383d08abb0b342ae477f907610ac21d8a6310c11d6e19084070eb503a62d6833d01d10226044877f02811f6e2a884e08eb313fc3ed474d89fa1d3204cc5b105020b3449387a10f6223344a280988897086403943d18642112c3ac81d503ba0d0c00783b1017e0f421e5c321125a0f2c1e94951893e169a1f8c33d07e124e613282bf05e924ce1fc8778804700bc01146d1880e1b422bfc4070afd24ae3b682ae9233036c3d0481b806e206a48bc28b042a2462095c27d0c090036006820f011e04aa48ac76905f524160fb81f500921402470c3b10b5a169a374c1eb09b5132e22c88e109010fae1fc83ea84af132c12b457f8afe1ba2435c86b0dd107ee0fd86e887e70fcc374455d8aba1ba2045c08b0dd11df63be86e88ef71dec37446218c421ba2481caa10dd105960b286e89097212c3744817902e1ba23d9c7b30dd123f64e086e8904b209437448b191621ba23cac7950dd1093e12786e88e9b1d34374487790ee1ba2329c6530dd1230646086e8910b221437448a7914e1ba2261c4c30dd11ef63de86e88f8f1f1c37447cf8f9e1ba23e9c7d30dd11de63bc86e883db07b437441eb83d61ba219ec33d0dd115962b286e88ac3158437444a7894e1ba22d4c5a90dd116b62d686e889f713ec37444fd89fa1ba227cc4f90dd11ce626587388acf132c2b341ef899607ba270c4e10dd1136e26d86e889b3136437444dd89ba1ba226bc4d70dd11c4626587108ad7132c2b544a5894a1ba224fc49f0dd10d0e26583428a03132c280434189960d02456c2770601223e1ca858086ff0dfc1d048878a36287243cc63d125119e619c867903cd21c60c28870908f21f400f84b29007225c0c284848feb035c0ba80f68f57055c17f827d0ed9123e145848e8f23067c025840102191e3e21b881884870e444d78aa508aa10f424189e102e225cc12185808ec714a44ed475d8c7a25d43d885df087619fc47e474183021d023acc40714f51cee4b982430af915de0a7857684f70c1417f827b0ed91c9e22785268e1f1db403986f58232297a36cc03f13a91ae61fd83ce87b30c8420383d88c6318c4353463d8b6a10ac2eb45278b7a1d621a5c97313d101fe21c80b501fa03dc3ae88c9102a1204177834b00fe035c00b836d062e19bc31e86350c32118c169891685df10e440542d185de1cc20a5c2d10de902062db82b70502200c17982950542052c1208081134e2432114c53112ea17642ef85830b6a11f411444478d262412210c5db0d7217620fdc04b09fa07ea192c4ff064904b6210812c87e30ee407283f082af0c1417e81a90ed9038614c829502ae0382219ca47088e05f4160852682fb25d421984470eaa25dc0be40ff81fe027c49c46d38b9624aa368c44b09fe1f144df465b859a196a367c037030a03ea330c0a1055d148e2d985230bad15fe24f87c70e321f140ea8a16899f154c267452788660bc4179816f12ed123e10d82ac891b0e943d483db01ba28c21b8c3dd07b6037c45142438be217dc121895885df061c21f88fb048610cc2ef85db0e7612141b885b302b602143aa426780de087a130c5370e51082e2e68426836f16dc5164183829e292a048c09103061b4406d85eb04161c2423b8a37148e25d4158869904c217642ed852f091a1d520c1c0910bd6060c23b866081231b1c0db809105da18541fb846b0b561f940b685310bb216bc24783890e2a0ad4177857e8123024413386d914761c3a133c0910bd61b3c105c18304161b4a0c1c709035e060c13385268e130b0448145278e12036c29341838306299a367c0910b561b3c51d86e48d9f1b4c39a88fb056a0adc44386c914f2173c44740918dd606dc04886c708ee17ac330c7e502e6060c37180db035e149e15886290d3209842ed85d90a4e12361d5841107b909862c385b508c20f720d7c2bf04c20bc2048c091035e0ad415b878f0b9e1b220d7c2f302da06ba048c0ef05da11ac2d585310bb216bc0d780910f1e17f412e872681230fdc23583b10ec606bc2468161012106de10387070d9e0bb44e787d10fca05cc38a82bf0f0e19840db4267830e0bdc13388870e691e2e2a088468e8310fc3ff420b830e082c17941af87ee21e2048c091035d1c4e0f1861c84530dbc487420b91f6258c44341b7932e14c42ef85d9122a0de4114822d036e082a37bc26911ae1c4c2be4089828a02240a0403d807a076401842078002081c37643c9816a1d021e3c4350791081e1e3820682c7058c17343c780020f1c37b86ea840f) (ReplayFast.packedGroup 6 0x1ac451986ed01a6279c1e9872507a9034e253800301a61b8c36d83b10b5a1d421bec1ed03e904b62de855c81831b7430781a7044e08c42ce85c50b8e0da42f4837d0d5a0e1424980c1025a050a392c3b10819123e01b8666891b1744247445188a2123238fc59b0bc907ee0fd87aa8bef13ac2ab88670b12190414b88950bed1c3e3b488268e0307b441340d782ea0b5406b46f382f61ffa374c43f10150ebe1d880e90ece0eba372c40307990ebe2d683ae8d93183c37246c58a5213c44bc46c387620fdc1e746bf8806273a286c4eb1251142e286850a8d3f0afc547437182ee0b0417a4249874a13c43db831106260dc449c82bf04ca15f42c1824908f60a54141848c86e325ec1b846658e46079415f87248cc32494321c2c1052d141e0c4850681af035c0a9845902b90c560d9881284e30c5400e801701f906de2db82b70502176429781b68177081c13889250c4a190c324816707860f1400e80950175170e2e189e88cbf2a1c061868a8ca71584303462b8af6091433345ef89460a2c2d3458f814e21fa25ec3910af620fc122875c89770e442bd824506a2267401c862b0c6a037c536418f8a3612f425d818f0af515fe2598923092e157a18bc8b1062d15ce2be85730af515d62128950875f0ec41fc83ae8ae70214333456d87ee257229ec59d0b8a171c18d83d285d30ba41ea44e389fa1f0a221c4a308850ebe19e87790e8e05ac23a409b8136036c1d7435f86be0fe41a144db894a1462211c423084d006621680190901133639486da88ab0cbc1c085e6889b00fc42a43dd8356101408643d989fe0f2a1d6c3bf01e21f9a1a4c5cf017a25043c982e305ca067442b42e9876a0c8c0074291880a1242113c60f0bc90896202874483cf102442440dd824a0aaa033c3ad01ba0f72001c0670dd6000c34286c105861b7416686db0bd6079a0fdc275032d079e30888308373127c27d87c50dd2003a012c141004a050a033c06703ce06e400182d305aa0b3416182b508aa17ac1128a09072e120c2c1817f0a36089c0fd8a1d0d65089e30985e883f7146c50e851b0d8628bc364852d0de610942f3406780060b3436d84f10dce13dc0dc806703ce072c1eb86b10bd61724271849f0efa13141868545060e146c29f822703f60f643e28a51067e0024345800f0f5e1ba20fdc49f0e020da40fd82090012090e0f5800e844f000c1698455074a258447687fb06e20ce42148a09072e19d44c4867e80f3028c330406783ce06e400182d305aa0b0c22a80671176161c2dd85b907b601e404184f7067219d433f8a3d06ee27ba03cc8a312b20d24121406788aa000c0f381b905a60b5416184f700ce228c417829080cf115400182cd0ada15d403c8067045a0ba2033c45500060b3416981b903ce17bc2aa8573090605fc03c807508fe15b42ba84f1044e08b4033420983ba1d62033c2090cca22bc03342278b92115400181b909c6079c16682b50bd6089c35f88910c2611342d185990ca60e94033444d8b920ab44ff870f041a1b12041c08309010c3624f84c0844b115411288a306e220bc4a682918aaa25cc44b8243947a11fc21e818a844b1154121818b12c9079e22a80db07c20ccc00182250532077c0dc83dd0b0e22ec2a884db09c60b4c16a887100d6197c45183ab0586079c48681b5154a25cc1bb8379115208ac33342258b1e0a441ee41b98006115450f84eb052629f203bc04b080e0432033c6e70dc21ac42bf84f70dbd000e42e84550e3e1e142fb87a301be161c2dd85b90aa20a541ed81df04920ccc26684db112e138c23f80670c6a01ac1b889590c56197c1b983530072000c0f3406788aa1e142dd85f70b721c7c06f87a3052a09242c383db099a225c23f848303be154419984db09c603744168067141226640bf807706a60dcc31186190d02160c348869f089a0c2c186853d0c3a06d40dc822480f301dc03c84828107020c23f406780ce11543c28a090b0e16ec2dc83db112e0ce423f86750cfe0ddc2c14a0988aa29e203dc0f700f603e24c6c6230d311dc6146892b024601ca313c3110e55162e409898d0c6d110e27f8770849b09340f7443189ea0c2c2598a090972248c2c5849b003602c41e186270862110c1b1414f829e0bc245ac1a500e51a8e21285e48c7310ec21586fa85fb01d444c419b85fa0bfc0cd876881a713c416788df0b7a14b414082cd0a4e22d43d08867052a114c06988a904d60ac403586390cbe1a8c0f3493f857624fa4f9c7290de127ae0cd81ad00e51a0e341844c93d318242f249e58a6e21f24f0c04903f109ee13d82fd035a1db24eac5b110cd02262e981210111273e1d987189383109451249bf91260da24b7c44f07d716b41d883ea925f0c54458c6730d01191e497803a845303640ae414f85ee053c298857d0452092c0be461f866a0e444b783df07c200d41d684570c3d063e2a884d680f701ec0c74425884a191c36e44258fce109407846478c8e23ca3ccc31d13d5191e3f385c90b5e1b6c323879909f5191e2e486db0c8e26f43f385c30b5e164c2cd84bf060e0c7436f84f707220d341998799116126f630785e88f330b3443344258b8a171c528859b084a22e425f40cb825e032a212c4fb0fce17244e686da8847108c21285a68ab31564131858087270ec41c944f989f2127c3cc43eb867a)) (q (ReplayFast.packedGroup 6 0x6440d085eb08ea067c2d285990f760d0445084a70bd6000c37e86c706e9008e437819f04b609442b186ed00461b4637080010db9008e061828d004616520fec3210d7e07f2354c1a10d8103b6022862301d9031606286c08c87267439e40f98e7a03e21f8c185133a03f209ac3210da202fc1da813485b716b41f8418b886e25b4297851f130e19fc16d8a4703121ffa0a8c1510315069e0d386c0831f0c1c452818e8c2f12d425981cf039a185a2ddc5ab0b4d0dbe4b1875480b70a3415682af041a049c09180730b7609e402d823a829f13ac0a7429b8536243c1b78a548c4f0ec4499414f84d2053a0edc27703b50fc627183f1001d16ce2d9851f0ed51146228872a8b8316fc35444b78b0a170431384b6888f208c4b841fd83ae111a06ac0d5015a03da06fc0df0c8506f60de81fc8d8f1c2c2d8870c842312a4108851887530c8c37240b1875202c41e2469388fa160a1f0c31307c10ba617483ce87030e041e641db83b61b1a226c44d0d8d088634986c6818308840604195832a1b1a1a4c3490d8d09ee13d86c6801b0034363427984f21b1a34bc9450d8d1a4642586c68987130c36346218c421b1a127c24f0d8d1a2645686c6800b0014363467d8442286233dca2f0d8d00f601e86c68ce3280436346698f161b1a287c50f0d8d19763be86c68c9f1e7c363464d8f5a1b1a111c2230d8d192653f86c68c8b293c363408f811e1b1a31cc8630d8d06fe11081be8013088400442538442094a2ddc85b0d8d16e644186c684e709cc363456790661b1a2a7c221106d152e3ea86c68a931e34363405780ae1b1a02ac0550d8d08be11786c68427084c363421184221b1a2a3c2210a9d150e2a186c68a831504363405d80ba1b1a107c20f0d8d09de13b86c6843b088410e423984721b1a11bc2370d8d018e03186c680c30184363405b80b61b1a20fc5490d8d0d862a586c6846b08d4363423b84761b1a12ec5470d8d07660ec86c683a7074c36342338b920ab210bc25d0acd07a625481e9042e07220fdc3fb03f5083610686c683f70ec43a28a45001d07960fd8156826307d40fb804b0a01044e11986c6812f16b41f8833d09fa138c33e800e81070e9c22985bb06c217c42ad841f0996079446485c7130a020c24086250ce2193c00e8131012e187447781128a1716e44884419900223241e281670c961924158869708c6020a04dc0db0b0e121420c86970d2a10ec21b809b0a150d8e1d381670c9a0d8a311c10b013e04322edc5a10f761d6a223c4470d8d161e524848284df0e643148688810b125c2ab88070e461d4419b80850cf619dc33488d50af615f41cb826e8aef221c4b843ab87560cea29dc94b0be6077c3ed44a78c2608c2210c4a70b621dfc2108a0505ed129e16287e088c3100c38c445991ca1b1a1bac2c310cd0c5e30986a2848b160c122857a85b723342ed85df108a21ec2d98375003a0c5a0edc4ff03b6268a06ec2db01b905761a8899b0699054e22c82d5124a054c2bb815c8893036c4c58644882b028c14743db942a1b1a0ebc1d70d8d0de6253800e840b076c36341bd837a07ba0d7c5310af9063644b857a82df1274102414d89ee20fa048c6dd0df6024436f81af0a6209a427b84330fca0bc40a785830582081c0c64091907a1b740a6809106de110429d837306f21b8413485830d8a08b427586e703961f1a0a6c4151441024636e8997068a024437d867f0c461a543488587029a21843e0846107b505360a8814d02de1ea4224458785e60bdc160886087b7265c33f8675035e1bec29882690866176417882f70b0e0b043c383db031a0ce4275888c81231b7437181af012220f431c85310f62176437685af0b5611ac13487a5029e1b842788a430dcd024636e82210baa259c376865d01221ac232ec0ef0dba1b7c38a82c1035e14c413484f708660bdc41f865c8f4b09a429881af05e20bdc4cb88f1119a0ad416086070eaa15444f746fb930e06bc37d843b12691e8e21d89088d5f1abc4c688e88f2f0a0416687a48c3f173c3c9860683cb280c041863683c70cd440d899301b6078c0f2861e81b30cd426789a512f603623c2c529107d1de610386b08ebb1e9c09f457f8afe15f23acc9e70d811d1e17182ac87c3125c1858311120d0ebe1d883ae875719dc46a431991620c6206cc33514560f841d580d90ea91c961fb87468a17142c33f44198e4a1212209c419082611fa3a8c45312a91c962088482831305dc0c486368d5b0cd441745c788520f0a2a6c3c307520e9c39543af87ee196a0cac42511c9034e0ca88b48183030436f80d3075e1794351854d0bd10ebe37083af0d921b721d7c3af0db9157613587b48887075422143af8dc20ebc52183f2875f1b1c3708a3307e60fe43c4895d075e0c1c38886e70a5a1fe2069c6e10dba1f7c36480d307e71b8c00188e681a71f7c364837d142102162ab83370cf619dc06987970afa02141c7862905aa256a069c5210a6624f44aa86808183030437040238016008a060c0c10dba034c3c48a330dda0df600186e281a71b7451980c10d8e034c21285e70a361bb41c884f712e215ec24f855109f6276400186e307e623840ef868b12961b6a069c39114660d1437686b10dce1c0c29689710b06097c2ae830714ba0d4c25c803303960df40a380d313cd0df61be899e8abb) (ReplayFast.packedGroup 6 0x1b9c01186c10ea6113c21c80b1075a08f417184690c7209fc2cc828d0cc2181c00785510aca004428389c50e261892020c0250dd61b8401183ad08d61162011c6e1004a1bac1d682070d62014c020802310de281c5124023875a224c10386b1004601bc02387930cc5011e11989ff04320da2020c0410dc2081c3588023004a1bac07886ed00be011c171805880bf023c1a4800e808f1b8410380f10dda019c15a80250dd61ac4011805f00da014c4378a070dce01041d6808706620da409e8065008e0412032c0f10dda019444285510e22235a09ec2a704361d72082c50300a6010437082070d62008c28d86d50a2a144c08e8269050a13c417a800f0dbe160c23e81b307120e3c049835b0396073c0e4854d03be07ac0f984af10b2134a043c6e1040e1ac443780f10dda1b9c52d80ab0f4e02f446480870a36282c36f826909e20bd41b888d70b0611f44948551100216a4462837903d61382033c0250dd61b8410386b1004603c4376805f00da014c4378a070dce01041198a59001e023c10d8369028e02ac0438067008f011c044c2850dbd021e37086e70a5a0a1427886df13660e6c461406780ce1b8410386b110de014c02080f10dda296400781470156232404786e70a36274413482850dbe205c1b8850c80cf1b8401286eb040e1ac44378053004608cc02080f10dda2964007821b028e02ac4648a0706d2023c02f86e70dc60ef43f787650dbe0c1c1cd8093070e097c28d84f111ae160c1b887571049017e03987930de9014e02086e1040e1ac401180250dd6017c029806d0232297c07887930dd9017e37082070d62008c03780f10dda1e4c02cc23314b2085400740538dc2081c3588023004a1bac1d6807300ae0164029805f05660484512405f804a1bac37082070d62008c02f87a70112270202fc0250dd61b8410386b100460eb417684a304360da40e183170d46179c207825513fe02242fd85f90a361b8c15a80ab04d21c8440082f50a1a11e44d084e080a701cc02c80570dc2081c358802301e21b9c376805306d209544ff80890dc60ad4055880104d214b4278869305e9014e370820701e21bb4020807300b20cc4373808d010e015c358886f0046009437583ad04d214b4278857d0aa2014c11982b300ca0ad408e813d0a26003c0d9805e80a71b8410386b104361e9c02940658566146408e84a9001d017e28183670dc2009437583ad040e1ac41348823050a13c417a85830dbe11f423d805f0b761b8c3fd80670626092430d86650311017e1de8401020a0f9c03240538082086c007811d0cf9010637082070d62008c01286eb01860224020805f00a60da407886ed0f26297c11981190895010637086630dc2081c35880c3004a1bac143802301120eb40a38a25033a21bc3738793046608641b4828509e21b7c020831f0062072c465835b84d214b43fb84f10b061ee425c86df0712092427e88c506b50a1e37082070d62008c06183ad01e21bb4234886f050d009601286e086df260c4ba898712860dba235c8050d8101ae31a806b0cde1a94138857e88d308343a3445b82d6042a210c5c30dd9102e2a185e687e7084c26d43e988d61bb21f1c0750eda19ec360843911c5020e214808286bf0ecc20283ce855313cc00384b91196277a152c1470d8105060a086c084470d7c1ad418b917217820b0c5970b4216f429d40ff88ca163c21340eb816a1b82060c4690e9100a60b080ff0d8603aa013c4990a4a12d2012c78f0315008e1458023051a003a011c025054a0fa401180c305520f8c111802701820efc1f980c30f2200a21f4c0230f560a9615480250046197c06187eb06d21b1c2cf85990462179c0a086130a220a9430342a9804e0094118860f0db909d613a82fa805300fc17d8103021a1da4073840a804b1b1c01180c3004a16944fd814700be0da2012c0c30046088c363802700521bb415489d307d2008c2cf85a3004a1462154c0230842009615480248843009c37f80c300460f8c4c8891487d30a2c111854f0186008c01386dd08420f8c1f44421818627f21f4c69b04a20bea014c28b0b3e16641f486070a9e158c36e89fd0d35009e11186d30b4a0a2c210845b0d8e008c06185990b4627ec0a3805f004e00a402983690ca6131c288861f10be1bb2329c5a513f6051c02f836900a6167c2cc80f10dda0fa4329861f0aa21c4437b46d38b4a0a2c210845b0b3e27a436944218046030c21085950052051a210c4210da703c437644218046108432f80c30fd60da4363859f0b320fa430385110bcd108617686c70446008c061859f0b321b9421086d30dd9108600084210e0d1b9617682230d8e008c06186e50dda000c16186fb07f620e237dc6ed08421c2a372c59f0b321b4e1f486150c011b1e01180c3051a0f92253c60f04610f8e1f1876c87cb00fc1f2445b880a116a1f2c10d02060f944be43e98f260f8e15289dc844701740618023027e0aa453781a184f20764089402390de1b1c0cf8109033e1b7401187e30b3e088c327836882130244375402390de168c01181a1033a067c0618599007e07b43d984e10f12042436886ec8213187c1f183e90211068643782190b3e168c0118519033e05b40d085430fca1b720d0c86f033a129c376879303421664369819f0c291b1e02e81d90ce1129e0cf86d106ce)))) (q (q (q (ReplayFast.packedGroup 6 0x14d433f87550d2a29e403e898f08c50ade14f828d001e0aa613f880f0dc6081c37082f3030e05e406486c2853f081c370827f05161b6c40786e30e6a09fc14b80d1011a0fdc2de86d70be90a4615b86da849b127c070830d0a8e062405d84d705c60cfa114c0c90549072602e80c3054905ce10682ac8043002c010824d0db105ae3808196824f015c02e876d0c72003c146811d1255043e001808481ab1bac0e480f105da035408786db057a234c167850b024e17a42f382470b3a23cc14f836b0d6225a433583af0dc5049e08786db01aa0bb42f680f10a860d8447983690bca0ecc123829f02d61ac441086e2821f03c406a82ed0e061b7c37385c90bca179c123851b021e05ac3718127080a031435482e50069049e358888d072a0b0c093416b87ee05aa087c5c901e2179c2f2864f021e0ecc0908937090e19b2093c50b04d2106c44682f50ab60e340b986ba821f193c17540d585da1c0c36f86e701e2217c148824702aa172450e83170c9e146c1b4840f076624dc20283f7090e1ac4371842702f20354404810f024e257c161850b12d2093c00780110552126c25983090eaa19ac1144291860a1b6c15e88d3117a0bcc398844f0d6205b414841c986320c7c078847708061b9c278885f143a0c5c327851b06d20ecc3df83a9060e1a2c25984b9092a163424b81cb11c21b8c1618295101e077c3588225001e083c0e4431f863e17b436d431f81e20c7c36d86e3057a234419488210d610ca61128329001e0bc412f804b09fa1882195c0c50ece001218fc6db11a623444b7431986321ac40c3831f12ae1b6a192c36d125d0c7e0c382ed0fca091c182431981e2000c19580c5103a1b8a18bc5c508150c162e4864f0bc6253c175c54306d103a61fc809701d10b9652e82a485c70fa404a81f2858f0fa404a8724858b03840e1428f808a04d609e813500e5087605f87c881bb002c147407186ce01c410e80dc809f14e421e804f06120dea153c19f060905f632482050c8a19a41b483b30dd605f4127849f0f8e1f1439782c30b5a1b8c19f84330006022c14f86b082fb1bac10286450cd20da42d883b30ba6155c43382c7058a17c40be844f054d0b860a782690dd6221c2be408d87620fdc04a83e9011a21fa16fc05702850b7652e8145005a115215dc44f01a21e52153c121084d0a7e20280c5079d0a6606283c08513032450b42198a3614c410284c0806b03141ea400d841e003409082b2803b0c643aa8035003a22720b5c3b107020e4a074c3b10c4e0fac074816b0ece0862143c551089e07ca141c551036909b608e850e84cb0494097425580920e7402b80928493018c11d4217874a228c1ef412f83e6085c0f040cf825e033a094c12f025104fe09f86c08287050c3604145828a1b020d2c1a50d8106460c886c08327064c360405780ae1b0202ec05d0d81030e06186c081930324360413982721b020d1c1a30d8106760ce86c0833f067c36040bd817a1b02031c0630d81048609086c08237046c360411982321b0209dc13b0d81047e08f86c0823b047436042478bd6184a120c5eb0c2108ce2f582ea843317ac23a42158bd615aa109c5eb0ad1082e30386ec83e717f437641e18c021bb20e1c5ff0dd906d630186ec836711b4376418b8c1a1bb20c4c5610dd9059e23886ec82b30b8c376414785ca1bb209ec2e10dd904d616f86ec824b11bc376412388e61bb208bc5650dd9045616e86ec820b182c37640e18b521bb2069c5cd0dd902ee2e586ec812b16ac376408f8b9e1bb2046c3f90e95021e24b884680df10940c5406d89ee2042033c4f30f0901961d385c6802f005c32340618ba62a4202ac5d107e50036145800c807b015401e405f83ba0c9202cc2471219014e046837e80a3176c09a404781a61b02020c4670dd900963bc86e0804718243764007804a1b8437580070db6008c02082b705020a5414b873308be011c12089390d3e25aa023c159075a081c05d8429086a11e422c82f50dce09b415887550c96059c2e040418046009437580070db61b8439982b705020a5c1d688ed0082099453c80bb0852116437387f102ee011c24c8754808f05dc08a87550b7e0a22020c2b705ea0a0414b873311da117c0208a05008e02ea020c45f040e0adc17a805105020a5414b83ad0d3e19940f085810afa197423e80410dce0d8c1e283c3003a025425684b1096e1642028c17705760bd2020c5030a3a0104373404788fa22bc2c085050b0501061ed89be8047001c00cc7170db5001e01186c1100a009437580470a860d841b4840f0a361b8400c80230d8210e43a9844f008203c437681810e3a1b9c27880b11272014c0038051001d001e27881b3049e125c43e8847000d014e103801100aa248425a84b3000e0c1c14181b5007a198414c80ab083101462a1836106d20eec093820a808f009450e86ea8033009437586e1075a03c437687930c72011c03980230d8210e40c084850712270c36f801904660abc1098123024a003c1b4806106c20c7c1c340198dc2008c36081810e3a10e428380410dce009437583ad040e03c437687930c72011c039814901620a7c13f828d001e004449c82b10c6a189431b864b0ca218cc30e80510032038438d811680331b0421c81810e3a141c27881b50032236a023c0250dd61b8402080f10dda) (ReplayFast.packedGroup 6 0x4ce272852d092e10e443e81cd039e14240b783e101620c444fa872a80cf067c081807700ce1baa081c19f020a0bfc0b982a68027004c36e401f815610e40ac84b5003e1c6c490401f82da05fc0998103045a08ac068823f042d004e009801f100a00d20cec53713b5060e09181e081f31e6c0de401380261b72035c81300d5037639e858a80d701ac4c5862d0c6e00ec489406b8fea03e2009c03501ba1b9c00f8007077e044429682690d62061c4468391072e0e3c17a841b049601ac0c188f5002e004c2bf86310075037636e8035003e1b9c00380c504d21c5c14286db0dbe101c1ea82e901ba0bc415a848c81bb03142038767063502a651d86b0809310dc18c403d83be0a7200fc6dd006a007c01e86e70092001c3f3864f030224e427886b1003203741b483b30bce0a8428d87b709660c1c3e487bf01561fd448086290dc61a741fc80a8809313c43f380ef000e193c024849701ba0da42f383b30a36021c2598307079a0fec20386e30dbe20fc19a84ba81bb1f9c20540498fce193c3998049104613c43db81810e6624e436d8369049e103c0fd86e30e421c743aa8923060e08743e480c7818e003a024c0490db5007e36e8035007a1f9c37380dd040e00640c386e10c9e117c2f3851b0a861edc1b4893907660a8425984b5060e007c3e480ab0eb20c5407b4191812a01740ec82390476145c13c812303e50516007828d04d9047e02e81d90a95037601e86e7033a13c435887e70bce150c28d864f0dce03140a2836907661d9c3e4830709660a8420382dd065e047c06e4145818a05141b4417981c20edc092833d07e9019618580650a1210d40e8411b8322046c0a04145824205e40a2805d0d150bae278830b07220194036834d006e0cec31f867711aa09120acc92508ae1ea202ac3110a1101262a18054807b1bac36e80350dce00f41038187003214a416886150e521b6c04782bf028e0ca40ac8279006a1b9c02489cb03de072c482404989e214a407082870dbe09c427e80490e850a1e1c88965050e15ea01ec03d0dd5067601a8177800e1b7201ec6dd006a1b9c01e86b080cf14a4180403d8c2a14a418080670ec61b7c0db803d0db5019e27885290ec60314514863d00ce1b6c0ce817705d50c064b686e085d7260c4bb404d847608d402b805d0e720132172c62b0b0500f615f80c5080e0f3c2d28a1706520c8c01e419d811e0e444b2857b089e15440bc859903e501560c4805482f306740bc42c582420512064c0c9001d0a8e31e84850a460c942ee42718c7a1f6425c84b50876126445882708543125424b80e10b4d06760ce83288337045c16240cd85be0334152411189e21b9a01ac035031604440cd41ad835a04d2044c095011109ee13b82e4835f062c181825f035d06d613b827a835f1da40d981b50aa206ba088c035026a062c0d6405985420a8c10080590222269a172c1a70601023607080bb0312070a014c3f707d2023401484908333062c08a8688806b108401a40918fce008c2f083610a860c140cc40358dd600d417586dd012210cc00c81b705c900d635886eb0dba10cc01a82ea83330da402081990cd90bae210810905d5009601286dc85d71b9c36e86e10ef21bac17583168653051c0ac8072862f14a439486db062e1b7c025831f0d16030c02e81d911b21b1218fc6a9028e056413c807300ae0e743024319923a14dc44d85090fb2148c2eb8313039a16d43954077818a01da0ccc405044a066201ac6e7080a00d418386c4846f1f7411b4317861610bc0e88441109d0c3651486b2860b023c2f242eb888a2062172c6db034b05640a3807300ae069416f82a501920ada09cc13900e50b0605582a483a30c2c27a8a0b097212cc491801b0936186432b81d0857f023c00642b7811e0034154c11d001d05e60a3815902f20a9214fc1a70316045417f413b856a16e209cc08f0c7208340ac82ab051a04ec09c8595005e044a139c1e1060206cc139419989220664094424980461792117c5130a2221da006c28b0019087e1b082488287048416f81430eda08bc15541a1867a16b427e84dd09ae07b428882128017002c10f81a08523018c152426789d6155c0d74119925604640394229889e0a0a0d8c1a300e506b60d6894882e709f409a4147811e051c0d84159811e05640b941b182320aba0bcc05700e5059e49686b082bf18dc29985210cfd013e1c5804e81130fa40f040198b3e0aa42f2808900320a443fe40a98dbe10341c883d70b0d00660bc82ed0032022415485d5040e1b842cf80ef032a193c2f380d50a86008c1b480a9001e032402e8229028a057c0d88267034102a62d2859f014602a40a284270282015c0b381b082f30224148829e80330064044c2a9040e1b842cf868b02f209a415b82c30e9e03242f28595141a008c19180890dcd05e615482b705820b0c15f82070dc21a2c17281790b3e193c2f38231032a146c2a180230dce0da438e84f1081e1edc31286290eaa19cc34e8923060e09c43e48391015624042c342e58b3e193c064805d0bce05142a1812106d10aa637582a9057b1a2c0db86da85530bb410386e10b4a167c2cc82a9056a042416182bd05c6032402e82a5148a122c24481e085c710cc37542bd8dd60aa415f82c30e12081c370818705a2261c47d80c9057a283437342bd936a)) (q (ReplayFast.packedGroup 6 0xd4c3b0801500710376009809700061b9c27883bf01e2021400fc6e3003e1b7a068c19f0026025c00180d1015603740a0811d0db503760cf801b012e1b6c37182770b72037416c876d00ba0764355844d14ae087c1ab839e81bb1724006800e81a3031c00983bf01e2025c00d86ff0482012435e40c9834604fa063c0130b62025c32c86e6815f14a4373409b80c6026a04ec889001a0a940a0805d0551025e00986e7012e265406a409780761b7400d8096813726ec09340978dd6021e307806b929e23e42f4402d8b6200b201dc03b0dcd01a6039820d0555014e0f58548809f10ac21d855d0722035c455402d8f9a1b9a00dc01b005900ee4ca8012806b18ec199808a805b00b4375801301aa1b7401a860f00761b8411886db068a013c35883af12321b8a027c03500761b843078013035610140f284910e4e1b6a01dc60f068a004c08886e70a5a0c2c4d98431096602ac0d38585054a05040298493089e05a42fa876910a500d6009811107221b9c296857b0aaa09142ae897100061b8c01a86b101ae18fc31b8625069a0d44184830f113e25643aa8931090611fc209841701ea03cc2c8809d123d00d601a86e107621b9c296801312e216b41c881110af6157435c80c5017e26bc027890312e6052c36d4035802604441c886e70a5a15ec2aa855d1116020c01a830b141607340e786810e560d4c31780af007100b600980d50dbe00b401d86e10dba1b24375403b8026035436e86df0dd600b408886e70a5a01a4358806b09fa021c0e681cf012e1b8c06d8449108220a419c899d0caa00ea04bc60f00261c7c04b89bc810f01ac00986e70dbe044429687d710ca12e425a8307092a126c04386e3101e21b406d82d30cf22102043c4fd07fa0cf4271874d06ba0ee4021800e80d7004c37381110a5a155c24b887d010e1c8c2be857b09660734135836d0732251c06e868705aa283a034c6dd0c1e1b7c009804b081206ac0f2810b0db60344166809b003e1b8c1d280c6805b1b7c00980030192035408886e7005a1b84371808501d100b6009800302221b9c29680350aba1b8c042808300d207340e7801f0d62035c1a5806a803f205c20082db005a007a034c6e70a5a044400980830aba00d43eb88cb11b6237403489c88193004c06a86dc8137004c166809a818f271c3cb820307be080433c409b9166004a04bc877045e260412d821280ef0cf416685270f42058415d40558f62004a01ac4350a72015200dc0130eee1b9a00bc67f11ed004e04b8035002610fc40c86e680271b9c01a8013002e025c03b827705da006c36d8819057e045404784370dc203f402c807901910166152814100ba0ada00dc4f10a5216dc14088ff0bae048c00d814d072209142bd809b0d9e199a00dc4f10a5223fc2db85d70246196437087a3050218f436f80c70256016414b80f701f60b2400d8642825713c424b8723010e12cc2b98553125d048e0c2847d05c9031e29484f10c7a09c40bf88cb030a09143aa40bf817e031a03bc097006a1b9c3b1807681670c0c15a8135008a07d40ac810a80ef025c00b8013006a1b9c05980770d6e09dc186811501fa0bea03bca29033e048c0cf807682471bc4086c1150b7101de2dc80c500ee04d4148839f00ae04aa07ec1150326068c09c40b38dce025c3c78034815b0384252818909b1025e09986ea80cf0ad417e8134809309dc153402785d6077c26f401f809613f404b810c802f009c01a86e70262009c00b80e1002600d437381050fce0444296801f0d6205ec38e855d050e1b7c27e80490dc2016407b80fb016602b401d86170c5a126c30d405981a2036c31386e2809305ec21c80b505de22dc28480fd07122314347401f8a5a1f9c08280e103ca1b6c140855d003e0e44143857b048a05c42a8862903861a9c15a855f052a16fc02c401f820a079436d852d0dbe007c370840700cd007e36f804b050210e40588509060e0c4c18888170dc60e9440085c1003e07342284027806a04cc37586e7002e004c088853701c2048c35884bd009214dc31e8027039e1b144da8983125d009e02485370aba18f43eb802704e205fc3d1867f02ea091431b417f8fb211f4138416b832606c2091c53701db067c3e886db011e045413a82fb04be09f42be877102321544345820b01860f9204bc9a90ed205aa033c7e7020a0384025809701da04d40cd81e1032e116c039401780ce00d437384e702661ac4375853713ca09840e581cd039e157437384e7092e12cc01a801305da1c8c4a3878f024605240ba89130ed2005c0198345068e140439b84e882470b5c5078636802f0a8c07d843b002d019e0338013006a1b9c091852d0dbe1bac0a687d1033a05ce12f86db033e05ca091c6e709ce019c0098035020a1f9c29685010dbe0e4443e81cb0b06097c0fb81ff03be0114406813502461b8a0b9c11505f50566068803c8267004c072c1051421019e37380350026019c0728131833a1baa091c09500261b9c24b81c303c2154409184d10ed2077c09840e580261b9c01a84e50a5a019c0258497020a1f9c0f286db050204cc370840702b2072c072834309660c1c1ac83890af615440768135103e070a076c1a901d903963f38013009602541d887bb02e604c40e2800f01ca1d7a0b9c0950fce041413e8769026a060a0acc7f30dcd) (ReplayFast.packedGroup 6 0x3fc05880ba81170cfc371808b0586047c11386dc81ff0ecc1fb80fe800700540c78003010a03a407980a5023e003c37185ad11c20a3409686da831f032407980e900aa03740c2c6df000613dc1c886e30b5a060a098ca4706dd00860768183012500762e98130800b0084002400d801a0072037c06f0009060e0c7800480a30144002417f83fa00120bec205000905c60ed800482d3097400241658cba00120aec00d02b90586261800482b31a5c002414b8c9200120a0c461000904fe0ca800482731a44002413784420012099c6a3000904c62f780048257110c00241278aea0012091c4f90009047e212800482231afc002410f83720012085c3d90009041e104800482031b6400240fd87a2001207dc3cb000903de3cc800481eb230400240f389f60012078c165000903b6435800481d3127c00240e38f7a001203fc00d00fd03763e3800481ab28fc00240d38fa60012068c7cf000903263bd800480bf017c00240c7826e001205fc9c1000902ee5288004817323f400240b1917e0012057c8b9000902b64538004815720d400240a58f8a0012050c7e90009027e2a08004812f14fc0024093898a0012042c1d50009020e0ee800480f3107c00240758a8a0012039c4bf000901562608004809f1324002403b8946001201cc4a1000900de18e8004803f0c84002401b89fe001200ac6eb002a1ac400f81090072006c00280e10dba127c27d87c50d2e088415e80368037042402780e1003500e600289d30d2d007e01c803b00aa00140c58405093e13ec3e28051003e075405f8a170ece0f743e5836903e202b202ac579000a014436f80e10a6213dc076403b93ae00e601c803b0356062c00284fb040a09dc0ff828f060500ee070803a80a7034c05d8368809f00143e3840703ae02fc51f403b800a076c00d4039800a127c27d87c5040a1a5c13b82210f9e07fc0f681eb008a065c03980bf001e038c083835f07f60df200ac0150dd500de06980410766108a00fc005093e00ea00ac0150dba06dc08486db000a127c27d87c502fa1a5c127800f01c201841104015802a007c01b803880771314193824c807300140c580e1093e13ec3e282190e521b6c04781150d1602240f085a70dc6113c1d18872806f001421f86f30dbe0c842bc8690803f001424f84fb04321ec200ac015003e00a4019c7d1005b0a7c36d4029831603bc01481a70316066434486e30db60ad4366401f800a038424f801f0fa213ec3e286db011e045434582af0b4e0ab40908a1704360754529401f800a006c1908690802b00544eb81a7003e00143718697123208840a186da803f007c36183af0eb2093c36d401f800a1afc11084f8802b000c00a8531038e1b8c00986df09ee013a00ac0150dc616b400dc0050dbe1a5c34884f70722063a00ac6e30027290c002400d895600160028013005a0352002c0790dba003400d801504ee00140098557001a025c00186e307f60ec400d86e7010a246c4b883cf0db6146c01380be800b006c0068013012e000c01d86eb0dc60ec4002801f0b5a1ae41c880bf1206014c36d8033135e0b342858074804f083c0e98234802b1b9c27a84e7012e004c001801e801b005437086b1012e004c04180d7001a009c2ab891b0aee1b6a013c6e709ce004c0878096801b004c04b80030dc600140bd89b101d2044436f83910e3a009c2bd89730aaa0032013c0970026000c373851b0a3a179c03a85af006e2372002c005012e006c00980390baa035401340398126001402a80388127001405780398026035437f400d933a01d2002c0150dc2024c00986e7000a025c041801b001a00e416788df0a5614742b788030ea9024e04f80398106001400d82ed001a004c37384f1012e006c46f82cf0ae615542ab80030a4e113c22980931152123c03a400d8db6172400687590071027e04180130dce025c2ea80150a360ddc28e8a1d0d061dbc00982cd0db5024e37183eb0dbd020e01d86ea80cb146c11d400580ca01e4358801b033e0314152808314ba1f241e9859d0009020e06284070a7a0caa03cc0150dc101d604b83910dce0d44036833b061224ea032c6b1012e006c0098241009100560098097018e0efc078801b002a1bfc013c2470d95005600a8013012e009c21c817b016a238c40a871d0996025c00986e709e2020c4b985f3077e03c400d88dd05a6199c463402780ca004c373809711be0054001891b12961b8c2a88557004d019600d8065002a004c373809709e20efc07886db0006035c2e486e3001a00e405583c70126072c0ec89ad001e1a2c04286df014a028404f807912561e5415a8075089e2a5a049c6e70026025c278801b007202ac1e38277002a020c10f864d143a0da428d8121076e22041f8844f0e7500e62e48277007201740ec811f043e0b141b44039801a003c345803880cb031c3754039823a24ac02b80c8802b1ac400983bf01e21b7400980970006037404b80130dce005421c80830162006c1c887ed0072040405c84970aae15c4268401580260efc07886dd0026025c00a85bd059e237c48d8527059a219c2aa84530d62004c04b800301ba225c01cc6e7012e13c400d830b00ca0eac1a640158d62006c13b819f0db616e43b6804500ae024c1c480130dce025c27882b50a160f8c06883c7119219fc31680dd0616))) (q (q (ReplayFast.packedGroup 6 0x40c27580b1023e1b8436d843902de00d401985e0806b0a040a482cb124a00f401a40338006146c057840f1252097c13180f9112e20ac181401d803a05c400185570ea213ac1a2837d0dc20f5c20084390bee238c0a982d30c4a19dc19b84cf031a14cc3aa401d8006012c00d819f000a1e740de825f0aae13ac08f89ec8027000c07e8009800a00bc00280e506fa0f5c00980030aae001435886e100fe246c36d801d001202fa00ec13f0009004e009837c800b1bac01c8005000603f401c4005800600dc0d58409003a006c02581e7000a00ca01dc003088a16c443388cf038e056c28f852f016a0f243574039806e00ec01c801d0dc200fe222818b0ee61ac436d83c9022a023c04486e2807720ec01c801d088a1b8201cc037003a100c0a080d50b420ed408380ca806f1bac01b801d087e20f40b840378dd6007401b80390dc21ac421f80eb10021b8a01cc01b003a00dc3588003003e05ec37486e30712036c39f8222806f00741eb80130d6201fc3704027939a000a00ec01d0dd5008600f840302fe0f5414483cc803b000c010801d0dc2009c1a284eb0a62133414f85b113aa155c133890b0af60b4c16a826b04dd009e00181a705da01a413b817d13aa155c27582b505a60b3416a86db0ae6146c02f80a1004e016c0074021804200dc0308171004100de001803701fa1c1a01bc171033e14c401b805113e500de00184eb0a62006c0258077037a097c3b48149007d00d600d870e80631dcc36d4021804200d437587830b6e1b6a010c031006a00843758083010a0024007868b023a00dc1b481bf0b3616bc43480f6806f000c2e882af056a275408a40218dd6000c21b800900361ac401080370076013c0b6816b0a3613ac2ae85b3090a120411e876b0c7a26dc44b8589016e056c44c402180360da401c8020807700dc027851b070a0b044db4009801200ec04280dc8077000c090800906ce006c01d8071001e1da402181f903de094c509403b8242174c1b3801b0076245c145811904fa278412982b28063026c001801b04ee05f401885670ce226ec0f781f913c2010c3b8800e807f21e40014035803a1b82018c17d003601e4039400b8256007c005401d8256007c3ac800b82160f4c0418a168007007400580030062008c01f80e1023e03a404c8047006a0b9c3968163036607cc0c483690182124c24883bb0742041c1aa800f010a0322023c023046100fe08f80750bc100d601180e1023e0784046804106d1000e00180310da100ce31180ce80630074005802f8c1e04ca005c02f01c2002c00186e10dd6111400e80990eea1b6c41e803113d6028a018c4330db900be00586eb0006249c370402b857e01640e480bd001d002e00e802f006a002c01580030dc21b7408486eb0dbe13dc0db86db049e23c44668a4712ea1a0433f86a10abe00cc01886e301be25dc4478754806318bc33b817d01de03841eb83ff07d20cec426800f00220174061803f00620c1c1a7403382fa09fc2c481470652176413c805700c900ae00180250017007401a818b001600ac024400b803a00d4017800b005700cc375400b803a0a7c0c58099008e000c344802b027a04d404f80570016033201ac03500061b4201ac02f003a015401a86eb0db61f440d3808b04ee05f42dc813701a20964119811b017a025a01ac05501e603a435886db059a00d409685ad0dc501de16c8274805f0074017807700061b8407486dd02121bac10386b101021b6c18f81070d1501de00e802f0132011c375829f00d214c42664069831609dc13d8255026900be017897f0db900be00e80550db61bac00182ed01e601a4017817080d316c400186e1068a1ac403480770dc501a61d280db10ea00d4420845d05a60ce403d8675016e06ec224405580aa275c375405582b201a409b401d800600740bb402181260154183851b086e210c3b5401d803a03940104073806e013a010c01d0172008403080728133038408b80ac80e71bac37184370ff60c1c09c4021804201864a986ea804305f407086eb00c2008436f406181a6077c0ac851b026e1dac0bc858910a100761be80ab00e616b407480f3025a16b404c80e9015e061436d83b70192018400e80dd8106003a055c09901e6038c07480ab001e0df407485ad077204b4093828d0db502e600186e081331bac00189f70dc1022e00180f302fa09dc0b0808b03ee0e0c1b282368057000c0be82770056058204bc0f30202090c05c408b82e2000c079827702c2040419640698242050c0d181930eda01a2039c0e9034100be37086eb01321b6a015c3830475005632d86da800700ac00a8003012e039c19f808b080a031c11280e901e6037405780ed01c600bc03940dd81e60d9c007810f03d6021406e40e7811600541128405023e03a42d683b111c20a640fd828b0bce02bc232842707de039c09440a5814a01ba06ec21304a207da056c1ed01e1029602084908147062c047811504e5022e045802b802a047c015824880430e4427b80208057038401581650dbe0e4427b80e101d203cc0528021010a02b450b800f04d2049c47380a313f2060c3e480ae80570374091801f015e0ecc3e4812700560704345841481630414035402181e603a4010408b802a000c04b80b10d62025c079808a812f048c08880f5012e0da2058c11f0ada) (ReplayFast.packedGroup 5 0x5f400cc01b009d005e3588003027e1bac00b801300420d0416383bf0dbe1b8c2778335099e0a6c01880090032004c0d240178d62001409f8615004e1b7c0018009030e259422784eb002606dc0f186db0dc6023c04a8017025d009e0be812b00361d6407d4017857e023c04f81910289004e0028025000613ac2ab8013077e002446882e10db5004e001813f0dd616c41ba80098dba00160048013000a26e43754011880a0292002c0090022004c0c58017035a000c00286df09de06ac0d740178316005c13b817d036a1b6c14081ab031602cc3ba84050dc1005615a828280230024008802f0dd5004600180050012004c0c583410dbe1ac4008803f0dc20b1c371833501b618ec0b3801513e1004600186b10012004c0c581a7005a1f44140827b005204d403380570022033200ac2b50451004e0048013004e005400184eb0aae001401a860f03ca00cc00189cd0ddd00d600185570e0a00ce19a89f10c820a4c26a40158012009c4eb81ab010e000c00a86ea804f004c0018557000a1b7c27686b0802b16c401340138012005400980350dd50056001800900661b8c04386eb0b6200540d58026802b000c00480870dd616c400283410d62219c467803b056a113c37083f707621c941f689e30b26029c1578014806700bc3758033006b000c29885b104ce219c46781c704c609ac0ad84110c5223aa019c02f0dd616c40d38003004f04ec433400d885a10f43aa40098012039400486eb001a001436f8391004e14c43e8857902e60532013c017087e1dcc24286db02da043200bc00304ee05f40cf85b9026a011402b81f50e72044a006c003000a1b7c1c884eb00121ac437481e30dc6025400b8003001202540be8277001a009c03c8137013e014c1324027800608ec11a805700c6095c09a80530385005e00186b1000a1b7c1c884eb0a621564266857b0aba18f408a808f0aa2154c105844f12ca11fc0ba843b0ea900360018009012a001436f839109d60d04006851b00f204dc2bd8053076e04942a8820b07ea0be409a80a705bd0036001827702fa00140264009804e000c004800509d6003401980170e0900ce2d885310ed500361208033001a0122019c0090006155c3a886eb0d6216c448587810b66035c46e40178006155c3a8839112e216042ac85330a4209ac00b895a80130024013c0050006047c22386de803b0cd40ae400d8d0a1baa004c003000a0bb437586df0b6213bc2ab839110ce289c01387a312e209042c082d505a61b6c28f853104be199c03e815700da00343584005801200bc0024013894e009c36d40098012004c0018005003a04140f2804b0036)) (q (ReplayFast.packedGroup 4 0x6000800e800713ac00140058016003c002800d0dd60024000800702120b8c0db86a900561b6a007c6e10017004c006800f018a002400a8269001a002c00482f70f8205b40118010802b0034005814b02aa0242009c00d001e03141718008801f004c001800d00160d7c20283d5017601bc011841d015e0894063800f023e002404281e9042a217c10840138012003400584050dd6005c0db84330db61aa404e400b801600240c087e50031002e00680c5002a006414c800b0006291c36f86e30d5a004a00cc01d027e1baa00ac00d000a000c00a801d00321bfc277813f05321bf419a8391105e133c3468559003614cc1b9855d090a054423f401b800a0efc00c86fd0c3219bc00d401d8262002200dc0030722007200cc005001a000c07e86f8802f0014084401581de0032009c00304d213ac4a1896302be24a2006c005004a005c0018019001a002400986eb023e008c2f084eb04d2146c05782f10afa010400a4019801202a400640178006002400683bf029d0036009800d002e1bac011806a802f005c2198008801b005c00d86eb02d21ac400686df02fa0062006c0030012060438e84eb00261ffc1c8814b0db626ac17982f7127e0ae400682b1093a1a6406c85868033007c00c401b8012005c21f82d10e821ad400f85df0a36) (ReplayFast.packedGroup 1 0x1400480070002008c08f800b04d2000c17882b50bc2008c28d80af0afa0104141400b827e0012003c00b000d)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479415 : (runProg 6 (evenMask 217) (s2479415,get4 s2479415 0) p2479415).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  intro h3 h26 h27 h28 h30 h33 h44 h56 h58 h59 h60 h64 h84 h90 h92 h94 h110 h122
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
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
  have u67 := (R (R Z3904 u26 26) u90 90)
  have u97 := (R (R Z4021 u26 26) u90 90)
  have u39 := (R (R Z4023 u26 26) u90 90)
  have u103 := (R (R Z4024 u26 26) u90 90)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u150 := (R Z3528 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2479415 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1025,Z2258,Z3260⟩,⟨(R u7 Z342 7),(R u57 (R u27 Z1248 27) 57),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3665⟩,⟨Z579,(R Z1656 u94 94),(R (R Z2694 u120 120) u124 124),Z4105⟩,⟨Z774,(R u101 Z1937 101),(R (R (R u56 Z2884 56) u64 64) u184 184),Z774⟩⟩,⟨⟨(R u65 Z63 65),Z1076,(R u101 Z2317 101),Z3323⟩,⟨(R u65 Z418 65),(R (R Z1469 u30 30) u157 157),(R u121 Z2519 121),Z3820⟩,⟨Z635,Z1752,(R u56 Z2757 56),Z635⟩,⟨Z797,(R (R Z2060 u103 103) u120 120),(R u121 Z2942 121),Z797⟩⟩,⟨⟨Z182,(R u7 Z1135 7),Z2346,Z3413⟩,⟨Z473,(R u27 Z1559 27),(R Z2589 u122 122),(R (R Z3962 u26 26) u90 90)⟩,⟨(R (R Z701 u94 94) u110 110),(R (R (R Z1814 u67 67) u97 97) u103 103),Z2786,(R (R Z701 u94 94) u110 110)⟩,⟨(R u65 Z845 65),Z2126,(R u57 Z3124 57),(R u65 Z845 65)⟩⟩,⟨⟨Z292,Z1184,(R Z2406 u39 39),Z3519⟩,⟨(R Z515 u3 3),Z1589,Z2646,(R (R Z4025 u26 26) u90 90)⟩,⟨(R u71 Z736 71),(R u37 Z1875 37),Z2843,(R u71 Z736 71)⟩,⟨(R u27 Z928 27),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R Z3205 u110 110) u122 122),(R u27 Z928 27)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R Z1047 u5 5),Z2267,Z3293⟩,⟨(R u71 Z362 71),(R u57 Z1254 57),Z2468,Z3696⟩,⟨(R Z596 u92 92),Z1724,(R u37 Z2710 37),Z4140⟩,⟨Z778,Z2011,(R u57 Z2925 57),Z778⟩⟩,⟨⟨(R u65 Z68 65),(R (R Z1100 u30 30) u150 150),Z2330,Z3328⟩,⟨(R u65 Z430 65),Z1490,(R u121 Z2532 121),Z3854⟩,⟨(R Z646 u69 69),Z1758,(R u56 Z2764 56),(R Z646 u69 69)⟩,⟨Z801,(R u57 Z2074 57),(R u121 Z3036 121),Z801⟩⟩,⟨⟨(R u84 Z186 84),(R u7 Z1148 7),Z2351,Z3425⟩,⟨Z484,(R u27 Z1564 27),(R Z2593 u122 122),Z4001⟩,⟨Z705,Z1824,Z2798,Z705⟩,⟨Z859,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z3138 121),Z859⟩⟩,⟨⟨(R u7 Z314 7),(R u56 Z1197 56),Z2412,Z3551⟩,⟨(R (R Z540 u67 67) u91 91),(R Z1604 u91 91),Z2650,(R (R Z4029 u26 26) u90 90)⟩,⟨(R u71 Z746 71),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R (R Z2856 u103 103) u120 120),(R u71 Z746 71)⟩,⟨(R u84 Z944 84),Z2214,(R (R (R Z3210 u94 94) u110 110) u122 122),(R u84 Z944 84)⟩⟩⟩,⟨⟨⟨Z35,Z1056,(R u37 Z2278 37),(R (R Z3311 u120 120) u124 124)⟩,⟨(R u71 Z369 71),(R u27 Z1353 27),(R Z2484 u110 110),Z3746⟩,⟨Z602,Z1729,(R u101 Z2729 101),Z4153⟩,⟨Z785,(R u56 Z2028 56),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z785⟩⟩,⟨⟨Z87,Z1121,Z2336,Z3359⟩,⟨Z447,(R Z1497 u94 94),Z2560,(R (R Z3942 u26 26) u90 90)⟩,⟨Z653,(R Z1763 u97 97),(R u56 Z2768 56),Z653⟩,⟨Z809,(R u121 Z2093 121),(R u57 Z3106 57),Z809⟩⟩,⟨⟨(R Z270 u5 5),(R u71 Z1165 71),Z2383,Z3446⟩,⟨Z493,Z1569,(R (R Z2616 u59 59) u179 179),Z4009⟩,⟨(R u7 Z714 7),(R (R Z1843 u44 44) u164 164),Z2806,(R u7 Z714 7)⟩,⟨(R (R Z885 u20 20) u26 26),(R Z2167 u122 122),(R u121 Z3149 121),(R (R Z885 u20 20) u26 26)⟩⟩,⟨⟨(R u71 Z330 71),(R u84 Z1209 84),Z2424,Z3633⟩,⟨Z547,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u60 (R u56 Z2658 56) 60),Z4056⟩,⟨Z762,(R u37 Z1908 37),(R u56 Z2863 56),Z762⟩,⟨(R u84 Z999 84),Z2220,(R (R (R Z3232 u59 59) u64 64) u191 191),(R u84 Z999 84)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z1064,(R u37 Z2287 37),Z3318⟩,⟨(R u1 Z398 1),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R u57 Z2493 57),Z3754⟩,⟨Z628,(R Z1737 u33 33),Z2748,Z628⟩,⟨Z791,(R Z2033 u39 39),(R u121 Z2938 121),Z791⟩⟩,⟨⟨(R (R Z162 u3 3) u20 20),(R Z1127 u94 94),Z2342,Z3385⟩,⟨Z458,Z1555,(R (R Z2567 u58 58) u178 178),Z3954⟩,⟨Z679,(R (R (R Z1788 u3 3) u33 33) u39 39),Z2772,Z679⟩,⟨(R u1 Z823 1),(R u121 Z2106 121),(R u57 Z3116 57),(R u1 Z823 1)⟩⟩,⟨⟨Z288,(R u71 Z1172 71),Z2392,Z3495⟩,⟨Z500,Z1581,Z2642,Z4015⟩,⟨(R u7 Z723 7),Z1866,(R u56 Z2813 56),(R u7 Z723 7)⟩,⟨(R u84 Z902 84),Z2188,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),(R u84 Z902 84)⟩⟩,⟨⟨(R u7 Z338 7),(R u84 Z1220 84),Z2439,Z3649⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1642,Z2676,Z4067⟩,⟨Z770,(R u37 Z1914 37),(R u56 Z2875 56),Z770⟩,⟨(R u84 Z1019 84),Z2251,Z3244,(R u84 Z1019 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z1028,Z2260,Z3261⟩,⟨(R u7 Z343 7),(R u57 (R u27 Z1250 27) 57),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3666⟩,⟨(R Z593 u92 92),(R Z1657 u92 92),Z2700,Z4108⟩,⟨Z775,(R u101 Z1938 101),(R (R (R u56 Z2885 56) u64 64) u184 184),Z775⟩⟩,⟨⟨(R u65 Z65 65),Z1089,(R u101 Z2320 101),Z3324⟩,⟨(R u65 Z421 65),(R (R Z1470 u30 30) u157 157),(R u121 Z2523 121),Z3823⟩,⟨Z637,Z1753,Z2758,Z637⟩,⟨Z798,Z2064,(R u121 Z2943 121),Z798⟩⟩,⟨⟨(R u84 Z183 84),(R u7 Z1137 7),Z2347,Z3415⟩,⟨Z477,(R u27 Z1560 27),Z2590,Z3964⟩,⟨(R (R Z702 u94 94) u110 110),(R (R (R Z1817 u67 67) u97 97) u103 103),Z2788,(R (R Z702 u94 94) u110 110)⟩,⟨(R u65 Z849 65),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z3132 121),(R u65 Z849 65)⟩⟩,⟨⟨Z293,(R u56 Z1186 56),(R Z2408 u39 39),Z3524⟩,⟨Z520,Z1594,Z2647,(R (R Z4026 u26 26) u90 90)⟩,⟨(R u71 Z739 71),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2847,(R u71 Z739 71)⟩,⟨(R u27 Z932 27),Z2201,(R (R Z3206 u94 94) u122 122),(R u27 Z932 27)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z1049 u5 5),(R Z2270 u124 124),Z3294⟩,⟨(R u71 Z363 71),(R u121 Z1279 121),Z2480,Z3701⟩,⟨(R Z597 u92 92),Z1726,(R u37 Z2712 37),Z4145⟩,⟨Z779,Z2022,(R u57 Z2926 57),Z779⟩⟩,⟨⟨(R u65 Z69 65),(R (R Z1101 u30 30) u150 150),Z2332,Z3351⟩,⟨Z440,(R Z1494 u94 94),Z2541,Z3866⟩,⟨(R Z647 u69 69),(R Z1759 u97 97),(R u56 Z2765 56),(R Z647 u69 69)⟩,⟨Z803,(R u57 Z2076 57),(R u121 Z3037 121),Z803⟩⟩,⟨⟨(R u84 Z187 84),(R u7 Z1149 7),Z2353,Z3427⟩,⟨(R Z487 u90 90),(R u27 Z1565 27),Z2594,Z4002⟩,⟨(R u7 Z707 7),Z1831,Z2799,(R u7 Z707 7)⟩,⟨Z864,Z2145,(R u121 Z3142 121),Z864⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u56 Z1198 56),Z2414,Z3610⟩,⟨(R (R Z544 u67 67) u91 91),(R Z1605 u91 91),(R u60 (R u56 Z2652 56) 60),(R (R Z4032 u26 26) u90 90)⟩,⟨(R u71 Z749 71),Z1905,(R (R Z2857 u103 103) u120 120),(R u71 Z749 71)⟩,⟨(R u84 Z947 84),Z2217,Z3211,(R u84 Z947 84)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1058,(R u37 Z2281 37),(R (R Z3315 u120 120) u124 124)⟩,⟨Z386,(R u27 Z1358 27),(R Z2485 u110 110),Z3750⟩,⟨(R Z620 u5 5),Z1732,(R u101 Z2732 101),Z4156⟩,⟨Z787,Z2029,(R u121 Z2935 121),Z787⟩⟩,⟨⟨Z141,(R Z1123 u94 94),Z2339,Z3372⟩,⟨Z451,(R Z1498 u94 94),(R (R Z2562 u58 58) u178 178),Z3944⟩,⟨Z663,Z1765,(R u56 Z2769 56),Z663⟩,⟨Z811,(R u121 Z2096 121),(R u57 Z3110 57),Z811⟩⟩,⟨⟨Z284,(R u71 Z1167 71),Z2385,Z3449⟩,⟨(R u27 Z496 27),(R u27 Z1571 27),(R (R Z2618 u59 59) u179 179),Z4010⟩,⟨(R u7 Z716 7),(R (R Z1844 u44 44) u164 164),(R u56 Z2807 56),(R u7 Z716 7)⟩,⟨(R u84 Z891 84),(R (R Z2168 u110 110) u122 122),(R u121 Z3150 121),(R u84 Z891 84)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1210,Z2427,Z3635⟩,⟨Z551,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u56 Z2659 56),Z4059⟩,⟨Z764,(R u37 Z1910 37),(R u56 Z2865 56),Z764⟩,⟨(R u84 Z1003 84),Z2221,(R (R (R Z3233 u59 59) u64 64) u191 191),(R u84 Z1003 84)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1067,(R u37 Z2290 37),Z3319⟩,⟨(R u1 Z402 1),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R u57 Z2497 57),Z3756⟩,⟨Z629,Z1749,Z2753,Z629⟩,⟨Z794,Z2050,(R u121 Z2939 121),Z794⟩⟩,⟨⟨(R (R Z164 u3 3) u20 20),(R Z1128 u94 94),Z2343,Z3386⟩,⟨(R Z461 u26 26),Z1556,Z2573,Z3955⟩,⟨Z680,(R (R (R Z1791 u3 3) u33 33) u39 39),Z2773,Z680⟩,⟨(R u1 Z827 1),(R u121 Z2109 121),(R u57 Z3117 57),(R u1 Z827 1)⟩⟩,⟨⟨Z289,(R u71 Z1174 71),Z2394,Z3496⟩,⟨(R u27 Z503 27),Z1582,Z2643,(R (R Z4018 u26 26) u90 90)⟩,⟨(R u7 Z725 7),Z1867,(R u56 Z2815 56),(R u7 Z725 7)⟩,⟨(R u84 Z903 84),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),(R u84 Z903 84)⟩⟩,⟨⟨(R u7 Z339 7),Z1222,Z2444,Z3651⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R (R Z1653 u92 92) u94 94),(R u84 Z2677 84),Z4070⟩,⟨Z771,(R Z1931 u166 166),(R (R (R u56 Z2880 56) u64 64) u184 184),Z771⟩,⟨(R (R u84 Z1020 84) u92 92),Z2253,Z3246,(R (R u84 Z1020 84) u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z1032,Z2262,Z3262⟩,⟨(R u7 Z344 7),(R u57 (R u27 Z1251 27) 57),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3670⟩,⟨Z594,(R (R Z1658 u92 92) u94 94),(R u37 Z2703 37),Z4112⟩,⟨Z776,(R u101 Z1941 101),(R u57 Z2923 57),Z776⟩⟩,⟨⟨(R u65 Z66 65),(R (R Z1097 u30 30) u150 150),(R u101 Z2322 101),Z3325⟩,⟨(R u65 Z422 65),Z1485,(R u121 Z2525 121),Z3824⟩,⟨Z641,Z1754,Z2760,Z641⟩,⟨Z799,(R u57 Z2067 57),(R u121 Z2944 121),Z799⟩⟩,⟨⟨(R u84 Z184 84),(R u7 Z1139 7),Z2348,Z3417⟩,⟨Z479,Z1562,(R Z2591 u122 122),Z3974⟩,⟨(R (R Z703 u94 94) u110 110),Z1818,Z2796,(R (R Z703 u94 94) u110 110)⟩,⟨(R u65 Z851 65),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z3136 121),(R u65 Z851 65)⟩⟩,⟨⟨(R Z296 u69 69),(R u56 Z1191 56),Z2409,Z3525⟩,⟨Z523,Z1595,(R u56 Z2648 56),(R (R Z4027 u26 26) u90 90)⟩,⟨(R u71 Z742 71),(R u101 Z1892 101),Z2850,(R u71 Z742 71)⟩,⟨(R u27 Z935 27),Z2203,(R (R (R Z3207 u94 94) u110 110) u122 122),(R u27 Z935 27)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1051,(R Z2274 u124 124),Z3300⟩,⟨(R u71 Z364 71),(R u121 Z1280 121),(R Z2482 u110 110),Z3703⟩,⟨(R Z598 u92 92),Z1727,(R u37 Z2714 37),Z4146⟩,⟨Z780,(R u56 Z2023 56),(R u57 Z2927 57),Z780⟩⟩,⟨⟨(R u65 Z70 65),(R (R Z1102 u30 30) u150 150),Z2333,Z3352⟩,⟨Z441,(R Z1495 u94 94),Z2547,Z3868⟩,⟨(R Z651 u69 69),(R Z1760 u97 97),(R u56 Z2766 56),(R Z651 u69 69)⟩,⟨Z804,(R u57 Z2080 57),(R u121 Z3039 121),Z804⟩⟩,⟨⟨(R Z189 u67 67),(R u71 Z1161 71),Z2354,Z3430⟩,⟨(R Z490 u90 90),(R u27 Z1566 27),Z2613,Z4005⟩,⟨(R u7 Z710 7),(R (R Z1839 u44 44) u164 164),(R Z2802 u120 120),(R u7 Z710 7)⟩,⟨Z871,(R (R Z2164 u110 110) u122 122),(R u121 Z3143 121),Z871⟩⟩,⟨⟨(R u71 Z320 71),(R u56 Z1202 56),Z2418,Z3613⟩,⟨(R (R Z545 u67 67) u91 91),Z1606,(R u56 Z2653 56),(R (R Z4033 u26 26) u90 90)⟩,⟨Z758,(R u37 Z1906 37),(R u56 Z2860 56),Z758⟩,⟨(R u84 Z950 84),Z2218,Z3225,(R u84 Z950 84)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1060,(R u37 Z2284 37),(R (R Z3316 u120 120) u124 124)⟩,⟨(R u1 Z389 1),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2488,Z3752⟩,⟨(R Z621 u5 5),(R Z1734 u33 33),(R u101 Z2736 101),(R Z621 u5 5)⟩,⟨Z788,(R u56 Z2030 56),(R u121 Z2936 121),Z788⟩⟩,⟨⟨Z156,(R Z1124 u94 94),Z2340,Z3382⟩,⟨Z453,Z1553,(R (R Z2563 u58 58) u178 178),Z3948⟩,⟨(R (R Z675 u30 30) u142 142),Z1773,Z2770,(R (R Z675 u30 30) u142 142)⟩,⟨(R u1 Z814 1),(R u121 Z2100 121),(R u57 Z3111 57),(R u1 Z814 1)⟩⟩,⟨⟨Z285,(R u71 Z1169 71),Z2388,Z3469⟩,⟨Z497,(R u27 Z1572 27),(R (R Z2619 u59 59) u179 179),Z4011⟩,⟨(R u7 Z720 7),Z1855,(R u56 Z2808 56),(R u7 Z720 7)⟩,⟨(R u84 Z894 84),(R (R Z2169 u110 110) u122 122),Z3158,(R u84 Z894 84)⟩⟩,⟨⟨Z334,(R u84 Z1213 84),(R Z2432 u103 103),Z3644⟩,⟨Z557,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u60 Z2661 60),Z4060⟩,⟨Z765,(R u37 Z1911 37),(R u56 Z2866 56),Z765⟩,⟨(R (R u84 Z1017 84) u92 92),Z2222,(R (R (R Z3234 u59 59) u64 64) u191 191),(R (R u84 Z1017 84) u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z1072 u69 69),(R u37 Z2291 37),Z3321⟩,⟨(R Z410 u137 137),(R (R (R u27 Z1367 27) u59 59) u155 155),(R u57 Z2499 57),Z3757⟩,⟨Z631,Z1750,(R u56 Z2754 56),Z631⟩,⟨Z795,Z2055,(R u121 Z2940 121),Z795⟩⟩,⟨⟨(R u84 Z179 84),Z1129,Z2344,Z3388⟩,⟨Z467,Z1557,Z2579,Z3958⟩,⟨Z683,Z1799,Z2778,Z683⟩,⟨(R u65 Z840 65),(R Z2112 u97 97),(R u57 Z3118 57),(R u65 Z840 65)⟩⟩,⟨⟨Z290,(R u71 Z1175 71),Z2401,Z3501⟩,⟨(R u27 Z509 27),Z1583,Z2644,(R (R Z4019 u26 26) u90 90)⟩,⟨(R Z728 u143 143),Z1868,Z2821,(R Z728 u143 143)⟩,⟨(R u84 Z906 84),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R Z3183 u30 30) u58 58) u190 190),(R u84 Z906 84)⟩⟩,⟨⟨(R u7 Z340 7),(R u84 Z1225 84),Z2450,Z3661⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R (R Z1654 u92 92) u94 94),(R u84 Z2683 84),Z4071⟩,⟨Z772,(R u101 Z1934 101),(R (R (R u56 Z2881 56) u64 64) u184 184),Z772⟩,⟨(R (R u84 Z1021 84) u92 92),Z2254,Z3258,(R (R u84 Z1021 84) u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R Z1044 u5 5),Z2264,Z3263⟩,⟨(R u71 Z361 71),(R u57 Z1253 57),Z2467,Z3690⟩,⟨(R Z595 u92 92),Z1712,(R u37 Z2708 37),Z4138⟩,⟨Z777,(R Z1957 u110 110),(R u57 Z2924 57),Z777⟩⟩,⟨⟨(R u65 Z67 65),(R Z1099 u150 150),(R Z2325 u110 110),Z3327⟩,⟨(R u65 Z424 65),Z1487,(R u121 Z2529 121),Z3825⟩,⟨Z644,Z1755,Z2762,Z644⟩,⟨Z800,(R u57 Z2070 57),(R (R u121 Z2945 121) u122 122),Z800⟩⟩,⟨⟨Z185,(R u7 Z1141 7),Z2349,Z3424⟩,⟨Z481,Z1563,(R Z2592 u122 122),(R (R Z3999 u26 26) u90 90)⟩,⟨(R (R Z704 u94 94) u110 110),Z1822,Z2797,(R (R Z704 u94 94) u110 110)⟩,⟨(R u65 Z853 65),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z3137 121),(R u65 Z853 65)⟩⟩,⟨⟨(R u7 Z304 7),Z1196,Z2411,Z3545⟩,⟨Z526,(R Z1600 u91 91),(R u60 Z2649 60),(R (R Z4028 u26 26) u90 90)⟩,⟨(R u71 Z745 71),(R u101 Z1901 101),(R (R Z2855 u103 103) u120 120),(R u71 Z745 71)⟩,⟨(R (R Z940 u3 3) u20 20),Z2211,(R (R (R Z3209 u94 94) u110 110) u122 122),(R (R Z940 u3 3) u20 20)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1054,Z2276,Z3306⟩,⟨(R u71 Z368 71),(R (R Z1282 u90 90) u91 91),(R Z2483 u110 110),Z3742⟩,⟨Z599,Z1728,(R Z2722 u181 181),Z4151⟩,⟨Z782,(R u56 Z2025 56),(R u57 Z2928 57),Z782⟩⟩,⟨⟨(R u65 Z71 65),Z1112,Z2335,Z3353⟩,⟨Z444,(R Z1496 u94 94),Z2551,Z3941⟩,⟨Z652,(R Z1761 u97 97),(R u56 Z2767 56),Z652⟩,⟨Z805,(R Z2086 u33 33),Z3105,Z805⟩⟩,⟨⟨Z267,(R u71 Z1163 71),Z2382,Z3443⟩,⟨(R Z491 u90 90),Z1568,(R (R Z2615 u59 59) u179 179),Z4008⟩,⟨(R u7 Z713 7),(R (R Z1842 u44 44) u164 164),(R Z2803 u120 120),(R u7 Z713 7)⟩,⟨Z883,(R (R Z2166 u110 110) u122 122),(R u121 Z3144 121),Z883⟩⟩,⟨⟨(R u71 Z321 71),(R Z1203 u20 20),Z2420,Z3632⟩,⟨Z546,Z1614,(R u60 Z2655 60),Z4053⟩,⟨Z761,(R u37 Z1907 37),(R u56 Z2862 56),Z761⟩,⟨(R (R Z969 u67 67) u91 91),Z2219,Z3226,(R (R Z969 u67 67) u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1062,(R u37 Z2285 37),Z3317⟩,⟨(R u1 Z392 1),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R u57 Z2490 57),Z3753⟩,⟨(R Z625 u5 5),(R Z1735 u33 33),(R u101 Z2742 101),(R Z625 u5 5)⟩,⟨Z790,(R u56 Z2031 56),(R u121 Z2937 121),Z790⟩⟩,⟨⟨Z159,Z1125,Z2341,Z3384⟩,⟨Z455,(R u27 Z1554 27),(R (R Z2565 u58 58) u178 178),Z3951⟩,⟨(R (R Z676 u30 30) u142 142),(R (R (R Z1787 u3 3) u33 33) u39 39),Z2771,(R (R Z676 u30 30) u142 142)⟩,⟨(R u1 Z817 1),(R u121 Z2102 121),(R u57 Z3112 57),(R u1 Z817 1)⟩⟩,⟨⟨Z287,(R u71 Z1171 71),Z2389,Z3488⟩,⟨(R u27 Z499 27),Z1577,Z2641,Z4012⟩,⟨(R u7 Z722 7),Z1861,(R u56 Z2811 56),(R u7 Z722 7)⟩,⟨Z897,Z2170,(R (R (R Z3179 u58 58) u64 64) u190 190),Z897⟩⟩,⟨⟨(R u7 Z336 7),(R u84 Z1219 84),Z2435,Z3645⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u60 (R u56 Z2664 56) 60),Z4063⟩,⟨Z768,(R u37 Z1913 37),(R u56 Z2869 56),Z768⟩,⟨(R (R u84 Z1018 84) u92 92),Z2250,(R (R (R Z3236 u59 59) u64 64) u191 191),(R (R u84 Z1018 84) u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1075 u69 69),(R Z2299 u173 173),Z3322⟩,⟨(R u65 Z415 65),Z1447,(R u121 Z2516 121),Z3810⟩,⟨Z632,Z1751,(R u56 Z2755 56),Z632⟩,⟨Z796,(R (R Z2058 u103 103) u120 120),(R u121 Z2941 121),Z796⟩⟩,⟨⟨(R u84 Z181 84),(R u7 Z1132 7),Z2345,Z3390⟩,⟨Z470,(R u27 Z1558 27),(R Z2588 u122 122),Z3961⟩,⟨(R Z699 u94 94),(R (R (R Z1813 u67 67) u97 97) u103 103),Z2784,(R Z699 u94 94)⟩,⟨(R u65 Z843 65),Z2117,(R u57 Z3123 57),(R u65 Z843 65)⟩⟩,⟨⟨Z291,Z1182,(R Z2404 u39 39),Z3505⟩,⟨(R u27 Z512 27),Z1588,Z2645,(R (R Z4022 u26 26) u90 90)⟩,⟨(R u71 Z733 71),Z1870,(R Z2832 u39 39),(R u71 Z733 71)⟩,⟨Z917,(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),Z917⟩⟩,⟨⟨(R u7 Z341 7),Z1235,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3663⟩,⟨Z573,(R (R Z1655 u92 92) u94 94),(R u84 Z2689 84),Z4077⟩,⟨Z773,(R u101 Z1935 101),(R (R (R u56 Z2883 56) u64 64) u184 184),Z773⟩,⟨(R (R u84 Z1022 84) u92 92),Z2256,Z3259,(R (R u84 Z1022 84) u92 92)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479415 ok2479415)
