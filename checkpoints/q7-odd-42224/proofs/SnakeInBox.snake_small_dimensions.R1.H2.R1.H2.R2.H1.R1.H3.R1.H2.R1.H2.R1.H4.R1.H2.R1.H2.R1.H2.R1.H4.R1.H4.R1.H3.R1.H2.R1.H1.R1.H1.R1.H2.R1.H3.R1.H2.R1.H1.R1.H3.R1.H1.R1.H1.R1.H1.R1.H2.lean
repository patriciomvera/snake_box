import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s2479316 : Store4 := (node (node (node (node (node (lf 548899) (lf 468418346611163204) (lf 132507057823917) (lf 13423370312)) (node (lf 152837887868951) (lf 123709085524113) (lf 17114783959) (lf 152837887868951)) (node (lf 3288670217) (lf 1135030266232520860) (lf 3309861) (lf 3288670217)) (node (lf 1466531) (lf 131407143297191) (lf 1245263) (lf 1466531))) (node (node (lf 1368199) (lf 876623) (lf 69826438291503) (lf 16913031292)) (node (lf 10671579283) (lf 761925) (lf 139104597410012) (lf 10671579283)) (node (lf 15771984035) (lf 140202833862815) (lf 3342663) (lf 15771984035)) (node (lf 8523358271) (lf 7047274537) (lf 1695900) (lf 8523358271))) (node (node (lf 95118293082253) (lf 7315497029) (lf 62129856946225) (lf 15435874383)) (node (lf 10671579287) (lf 123709622509721) (lf 140204243271902) (lf 10671579287)) (node (lf 7449600047) (lf 123709958062288) (lf 3244399) (lf 7449600047)) (node (lf 565315) (lf 128108474212521) (lf 123156577386536) (lf 565315))) (node (node (lf 1695919) (lf 1712335) (lf 1007699) (lf 139653010145376)) (node (lf 827433) (lf 68725987057755) (lf 3244303) (lf 827433)) (node (lf 106114751783085) (lf 7315693637) (lf 1105999) (lf 106114751783085)) (node (lf 125907840311429) (lf 68727060930667) (lf 16107536496) (lf 125907840311429)))) (node (node (node (lf 1597573) (lf 468418346611146760) (lf 139104127590605) (lf 1695939)) (node (lf 963857191810515078) (lf 8265082710607389065360) (lf 8389615723) (lf 963857191810515078)) (node (lf 101716168335497) (lf 53332690034775) (lf 3178801) (lf 101716168335497)) (node (lf 507926) (lf 9076843046387410583718) (lf 15302066276) (lf 507926))) (node (node (lf 145138219352073) (lf 1794253) (lf 132507192090855) (lf 13893173320)) (node (lf 14765236378) (lf 52232641372183) (lf 139104597410012) (lf 14765236378)) (node (lf 130304007577741) (lf 9371954918371161129118) (lf 3293515) (lf 130304007577741)) (node (lf 1581121) (lf 7584161865) (lf 15436316774) (lf 1581121))) (node (node (lf 112710479093893) (lf 15906513101) (lf 508967238012370992) (lf 16912449615)) (node (lf 53330676293663) (lf 1794139) (lf 3227907) (lf 53330676293663)) (node (lf 16040452263) (lf 7181475939) (lf 3252619) (lf 16040452263)) (node (lf 1614019) (lf 1925227) (lf 138549740404776) (lf 1614019))) (node (node (lf 3288473609) (lf 1712209) (lf 2007267) (lf 139653278580836)) (node (lf 3154452519) (lf 68725987057741) (lf 3211543) (lf 3154452519)) (node (lf 132504104607919) (lf 1062977070778040516) (lf 15301927012) (lf 132504104607919)) (node (lf 1630279) (lf 68727060930637) (lf 13087801408) (lf 1630279)))) (node (node (node (lf 1597603) (lf 128107132035269) (lf 8855504637150434525356) (lf 15033983072)) (node (lf 118759605084310) (lf 712787) (lf 13946306041455445885018) (lf 118759605084310)) (node (lf 1044931881915957384) (lf 69825498701855) (lf 3350935) (lf 1044931881915957384)) (node (lf 12416516248) (lf 62129454243941) (lf 17046896766) (lf 12416516248))) (node (node (lf 110511187370117) (lf 1925315) (lf 140203907735727) (lf 138551887888456)) (node (lf 2214846487) (lf 122609976533143) (lf 69827176546398) (lf 2214846487)) (node (lf 1062946280693907596) (lf 53332622934096) (lf 3211615) (lf 1062946280693907596)) (node (lf 35738289045536) (lf 132506789404901) (lf 11544100904) (lf 35738289045536))) (node (node (lf 385041) (lf 15906611405) (lf 132507192107185) (lf 125358687682646)) (node (lf 1335331) (lf 4501428942933745877018) (lf 3326211) (lf 1335331)) (node (lf 62126769446959) (lf 106993846205060452603936802) (lf 1245319) (lf 62126769446959)) (node (lf 1613893) (lf 8255299691) (lf 1597612) (lf 1613893))) (node (node (lf 5436219409) (lf 53331750363153) (lf 2023635) (lf 138554572243056)) (node (lf 6912598055) (lf 123709890977949) (lf 3195163) (lf 6912598055)) (node (lf 106114751766673) (lf 1892455) (lf 17046757502) (lf 106114751766673)) (node (lf 12027736550504854511682) (lf 132507057873125) (lf 117660629778496) (lf 12027736550504854511682)))) (node (node (node (lf 13221601413) (lf 8560262138234951729288) (lf 62129856929839) (lf 15436636262)) (node (lf 10671595675) (lf 14430134419) (lf 8389607532) (lf 10671595675)) (node (lf 129204361732267) (lf 123710025195735) (lf 3342661) (lf 129204361732267)) (node (lf 1392794) (lf 7584161895) (lf 1278019) (lf 1392794))) (node (node (lf 110512261177481) (lf 5436448837) (lf 8855513644349823500462) (lf 15033172047)) (node (lf 4228112407) (lf 9076770979996205891734) (lf 140204243271902) (lf 4228112407)) (node (lf 4228259887) (lf 123710025212121) (lf 3178861) (lf 4228259887)) (node (lf 1581240) (lf 132506789404841) (lf 109962437656616) (lf 1581240))) (node (node (lf 647215) (lf 663631) (lf 1085498367919390896) (lf 125359358771296)) (node (lf 11476983971) (lf 14967070875) (lf 3293449) (lf 11476983971)) (node (lf 62126769446929) (lf 15504007331) (lf 12886007872) (lf 62126769446929)) (node (lf 11953940561512800755778) (lf 16040943787) (lf 14362706006) (lf 11953940561512800755778))) (node (node (lf 10403111059) (lf 132505178579145) (lf 1728691) (lf 10403111059)) (node (lf 783718705347707014) (lf 139103322218653) (lf 3326241) (lf 783718705347707014)) (node (lf 132504104607913) (lf 495453140528414758) (lf 12886147136) (lf 132504104607913)) (node (lf 8486466157489704943750) (lf 130307900350637) (lf 131954281152576) (lf 8486466157489704943750))))) (node (node (node (node (lf 17314627618) (lf 3837283095438648967176) (lf 139104396091597) (lf 647235)) (node (lf 87421443301523) (lf 132505178546321) (lf 16577781975) (lf 87421443301523)) (node (lf 468400752277372936) (lf 1135028616763637916) (lf 3211559) (lf 468400752277372936)) (node (lf 1466515) (lf 9076870068535266394310) (lf 1695896) (lf 1466515))) (node (node (lf 1630343) (lf 12175328519692063703106) (lf 110620845065368920025317422) (lf 17046683715)) (node (lf 981871590655615122) (lf 6174687300) (lf 16980541676) (lf 981871590655615122)) (node (lf 1053937981860438178) (lf 140202699612375) (lf 3162443) (lf 1053937981860438178)) (node (lf 8523341871) (lf 7584161893) (lf 14362574934) (lf 8523341871))) (node (node (lf 112710479126669) (lf 7315628109) (lf 508967238281003088) (lf 15436734566)) (node (lf 14966579355) (lf 119311441666201) (lf 3162371) (lf 14966579355)) (node (lf 11879702695) (lf 123709823844560) (lf 3285391) (lf 11879702695)) (node (lf 581699) (lf 132506789159081) (lf 125355600674856) (lf 581699))) (node (node (lf 927837191354318982) (lf 1695943) (lf 811091) (lf 126459138850916)) (node (lf 160535408869410) (lf 8389369947) (lf 3260687) (lf 160535408869410)) (node (lf 132503030849709) (lf 486445941139456068) (lf 1695879) (lf 132503030849709)) (node (lf 1026932878649893058) (lf 68726792478821) (lf 16912842876) (lf 1026932878649893058)))) (node (node (node (lf 1204359) (lf 114912455614661) (lf 139104127590573) (lf 14362001475)) (node (lf 119309428007049) (lf 8855378520966094717072) (lf 8389615707) (lf 119309428007049)) (node (lf 128105521225897) (lf 69825498701915) (lf 3326257) (lf 128105521225897)) (node (lf 311318) (lf 9076870068535266164902) (lf 15436284006) (lf 311318))) (node (node (lf 145140366835721) (lf 1794255) (lf 140203907735787) (lf 125357748158536)) (node (lf 120956816408716) (lf 51682885648454) (lf 2089087) (lf 120956816408716)) (node (lf 96768634470540) (lf 1843297) (lf 3342667) (lf 96768634470540)) (node (lf 35738356162593) (lf 7584161833) (lf 16107405424) (lf 35738356162593))) (node (node (lf 112711552966797) (lf 14832738501) (lf 508966138500743216) (lf 16913129596)) (node (lf 53330676293649) (lf 6376104027) (lf 3252619) (lf 53330676293649)) (node (lf 1450033) (lf 6778806307) (lf 3187075) (lf 1450033)) (node (lf 1630403) (lf 7449976939) (lf 139649252048936) (lf 1630403))) (node (node (lf 5435957257) (lf 62128917192781) (lf 2007251) (lf 131956831289446)) (node (lf 6912548903) (lf 8389369933) (lf 3227927) (lf 6912548903)) (node (lf 106114751766697) (lf 1099005867797004484) (lf 15436144742) (lf 106114751766697)) (node (lf 56630687899719) (lf 68726792429645) (lf 109964048269376) (lf 56630687899719)))) (node (node (node (lf 873787397950718084) (lf 8560262142083443769540) (lf 1957999) (lf 15301640259)) (node (lf 972878684850667656) (lf 745555) (lf 2072701) (lf 972878684850667656)) (node (lf 1044936279962468488) (lf 69825364418591) (lf 3178821) (lf 1044936279962468488)) (node (lf 12013887643) (lf 7047274597) (lf 11275567144) (lf 12013887643))) (node (node (lf 110512261111941) (lf 1925339) (lf 140203773485287) (lf 139651399532616)) (node (lf 4228128799) (lf 9076798002144061571270) (lf 69827176546366) (lf 4228128799)) (node (lf 129753983303820) (lf 53332622934048) (lf 3318163) (lf 129753983303820)) (node (lf 4362469408) (lf 128108608659657) (lf 105564391079976) (lf 4362469408))) (node (node (lf 647185) (lf 14832738445) (lf 132507192074417) (lf 131955757547606)) (node (lf 319523) (lf 14967087323) (lf 3350935) (lf 319523)) (node (lf 35737416572945) (lf 15504023779) (lf 1278087) (lf 35737416572945)) (node (lf 5167980613) (lf 16040960235) (lf 13423181896) (lf 5167980613))) (node (node (lf 14026940557) (lf 62127843385361) (lf 2023603) (lf 139654083887216)) (node (lf 10847144907794660253730) (lf 139103053766813) (lf 3178785) (lf 10847144907794660253730)) (node (lf 132504104607917) (lf 61029808365639) (lf 1278104) (lf 132504104607917)) (node (lf 127008023060679) (lf 139104396091627) (lf 123158187999296) (lf 127008023060679)))) (node (node (node (lf 107761535877253) (lf 8560262142083443769480) (lf 69826572574823) (lf 16107044931)) (node (lf 120407194837147) (lf 14698569875) (lf 8389607516) (lf 120407194837147)) (node (lf 11611234467) (lf 140202833862875) (lf 3211591) (lf 11611234467)) (node (lf 11946770586) (lf 62129454243913) (lf 1597596) (lf 11946770586))) (node (node (lf 110512261243017) (lf 6241787981) (lf 9372026984762365821102) (lf 15034081376)) (node (lf 6375596055) (lf 9076798002144061472918) (lf 17114775790) (lf 6375596055)) (node (lf 7449485359) (lf 123709890961617) (lf 3195245) (lf 7449485359)) (node (lf 1581232) (lf 128108608430249) (lf 11274936360) (lf 1581232))) (node (node (lf 1216014783430770704) (lf 647239) (lf 1085498367650955440) (lf 126458870415456)) (node (lf 1017911383730471075) (lf 999920078253867162) (lf 3326217) (lf 1017911383730471075)) (node (lf 11215908654132681310224) (lf 15772442787) (lf 1105987) (lf 11215908654132681310224)) (node (lf 125907840344261) (lf 1071986469458690218) (lf 15033794656) (lf 125907840344261))) (node (node (lf 945853788618670227) (lf 132506252353741) (lf 1108019663920054450) (lf 945853788618670227)) (node (lf 1035923583015338118) (lf 139103053652125) (lf 3178789) (lf 1035923583015338118)) (node (lf 132503030800529) (lf 468430992672604198) (lf 1245251) (lf 132503030800529)) (node (lf 1646665) (lf 139104127639725) (lf 138551351017536) (lf 1646665))))) (node (node (node (node (lf 1106053) (lf 468414498119122952) (lf 139104396091565) (lf 1695811)) (node (lf 118207768879251) (lf 132506252353681) (lf 139654554501334) (lf 118207768879251)) (node (lf 101716705222823) (lf 1135030266232406172) (lf 3309863) (lf 101716705222823)) (node (lf 4228177943) (lf 9076870068535266394278) (lf 14362542166) (lf 4228177943))) (node (node (lf 1122313) (lf 1695949) (lf 110621361578709332567638062) (lf 17047249022)) (node (lf 121506572230797) (lf 1761367) (lf 16980541660) (lf 121506572230797)) (node (lf 97318390292621) (lf 140202699579551) (lf 3195211) (lf 97318390292621)) (node (lf 8523341855) (lf 7047258185) (lf 15033663584) (lf 8523341855))) (node (node (lf 112711552868493) (lf 14027432133) (lf 508967238281003056) (lf 16107044943)) (node (lf 14966579351) (lf 123709622395033) (lf 3187075) (lf 14966579351)) (node (lf 11745452199) (lf 1859683) (lf 3309935) (lf 11745452199)) (node (lf 680003) (lf 1080992019110232232) (lf 126455112319016) (lf 680003))) (node (node (lf 1187857) (lf 1827023) (lf 8188084306) (lf 131956697071716)) (node (lf 1368103) (lf 6510321741) (lf 3293455) (lf 1368103)) (node (lf 106114751783081) (lf 9003074085041039229124) (lf 14362402902) (lf 106114751783081)) (node (lf 918844288368394372) (lf 68727060930661) (lf 17047060606) (lf 918844288368394372)))) (node (node (node (lf 1335431) (lf 128107668906183) (lf 130307497500845) (lf 14362894422)) (node (lf 101165338640520) (lf 8855446076609906966672) (lf 8523833451) (lf 101165338640520)) (node (lf 828759099802173576) (lf 69825498701911) (lf 3244351) (lf 828759099802173576)) (node (lf 106115288604825) (lf 9076870067985174806694) (lf 16107372656) (lf 106115288604825))) (node (node (lf 84122371432581) (lf 1925327) (lf 140203907735783) (lf 126457259802696)) (node (lf 120956816408716) (lf 51682885648406) (lf 69827243663423) (lf 120956816408716)) (node (lf 129754184655018) (lf 53332689952801) (lf 3342673) (lf 129754184655018)) (node (lf 4362584112) (lf 62129453998121) (lf 16912711804) (lf 4362584112))) (node (node (lf 918828891648401540) (lf 15906480325) (lf 132507192107241) (lf 17046683727)) (node (lf 1297071879269629968) (lf 8255152219) (lf 3260675) (lf 1297071879269629968)) (node (lf 35737416622121) (lf 7181492323) (lf 3219847) (lf 35737416622121)) (node (lf 1728707) (lf 7315742819) (lf 12886310976) (lf 1728707))) (node (node (lf 3288604689) (lf 53331750395921) (lf 2007219) (lf 138553901154406)) (node (lf 3154436131) (lf 12839492374438441861196) (lf 3277079) (lf 3154436131)) (node (lf 97318390276241) (lf 1099008066820260036) (lf 16107233392) (lf 97318390276241)) (node (lf 12027664488512367419458) (lf 13429734148749317144652) (lf 12885549120) (lf 12027664488512367419458)))) (node (node (node (lf 9463472261) (lf 7969930299079227113608) (lf 62129856929895) (lf 15302418532)) (node (lf 118759605084296) (lf 6107619411) (lf 68727732019293) (lf 118759605084296)) (node (lf 1044936280432255112) (lf 105784551419033653416149022) (lf 3195205) (lf 1044936280432255112)) (node (lf 1458346) (lf 57731273498697) (lf 1409180) (lf 1458346))) (node (node (lf 92919001391241) (lf 1053962173398220994) (lf 140203773485231) (lf 14362001487)) (node (lf 6375612447) (lf 8191327264458147414166) (lf 69827176415294) (lf 6375612447)) (node (lf 129754184654988) (lf 53332622835744) (lf 3342687) (lf 129754184654988)) (node (lf 12953518256) (lf 128108608659625) (lf 11274838056) (lf 12953518256))) (node (node (lf 385055) (lf 15906480269) (lf 1085498367919587536) (lf 138552827412566)) (node (lf 811043) (lf 14832853203) (lf 3178761) (lf 811043)) (node (lf 62126769446953) (lf 15772459235) (lf 11275395112) (lf 62126769446953)) (node (lf 6778593349) (lf 15906726115) (lf 1409103) (lf 6778593349))) (node (node (lf 14027202705) (lf 62128917192721) (lf 1859795) (lf 139654889193596)) (node (lf 127004935774371) (lf 139103322218701) (lf 3211553) (lf 127004935774371)) (node (lf 132503030833297) (lf 61029808136231) (lf 11275534376) (lf 132503030833297)) (node (lf 7896134315035445444742) (lf 132507057873069) (lf 125357211287616) (lf 7896134315035445444742)))) (node (node (node (lf 1122439) (lf 647245) (lf 62129856897071) (lf 16107724912)) (node (lf 10537361555) (lf 761939) (lf 8389492828) (lf 10537361555)) (node (lf 15772000427) (lf 140202833862871) (lf 3227975) (lf 15772000427)) (node (lf 4362592303) (lf 62129454243881) (lf 13423050824) (lf 4362592303))) (node (node (lf 86321394720901) (lf 7315529805) (lf 1974385) (lf 15301640271)) (node (lf 6375858207) (lf 9076798001593970114710) (lf 17114775774) (lf 6375858207)) (node (lf 4228243495) (lf 123709958095064) (lf 3309933) (lf 4228243495)) (node (lf 12953518256) (lf 132506789388489) (lf 13892911144) (lf 12953518256))) (node (node (lf 1695889) (lf 778319) (lf 1085497268139327664) (lf 131956428636256)) (node (lf 335907) (lf 1810525) (lf 3162383) (lf 335907)) (node (lf 11216124826914795094032) (lf 1876069) (lf 1597575) (lf 11216124826914795094032)) (node (lf 112713432342661) (lf 1941613) (lf 15302230116) (lf 112713432342661))) (node (node (lf 1237015) (lf 132505178579089) (lf 16980549861) (lf 1237015)) (node (lf 1384489) (lf 1135030266232520908) (lf 3227941) (lf 1384489)) (node (lf 132504104607889) (lf 495453140528185382) (lf 1597592) (lf 132504104607889)) (node (lf 44535120453701) (lf 139104396091621) (lf 139650862661696) (lf 44535120453701))))) (node (node (node (node (lf 1335429) (lf 468418346611163144) (lf 132507057627309) (lf 1597519)) (node (lf 118208171548823) (lf 8855446076609906966728) (lf 8523849851) (lf 118208171548823)) (node (lf 128104984289447) (lf 1826911) (lf 3326247) (lf 128104984289447)) (node (lf 507942) (lf 8781695141208057757862) (lf 15033630816) (lf 507942))) (node (node (lf 40134926016521) (lf 1679555) (lf 110621361574202983892762670) (lf 13422420040)) (node (lf 10537353356) (lf 47834326425623) (lf 16980476124) (lf 10537353356)) (node (lf 130303739125901) (lf 8265145767599913156766) (lf 3244363) (lf 130303739125901)) (node (lf 11732696719620923834398) (lf 7047258153) (lf 15302099044) (lf 11732696719620923834398))) (node (node (lf 95118293049477) (lf 14832771277) (lf 508967238280806448) (lf 16107823216)) (node (lf 122056462254230) (lf 123159866687688) (lf 3195139) (lf 122056462254230)) (node (lf 16040452267) (lf 6913040483) (lf 3342703) (lf 16040452267)) (node (lf 811075) (lf 1080992018976014504) (lf 131952670539816) (lf 811075))) (node (node (lf 2214731785) (lf 1958095) (lf 2023669) (lf 138553766936676)) (node (lf 2751782947) (lf 8389402717) (lf 3326223) (lf 2751782947)) (node (lf 132503030849705) (lf 1099008067021611234) (lf 15033491552) (lf 132503030849705)) (node (lf 1026932878448541828) (lf 62129722662989) (lf 12885450816) (lf 1026932878448541828)))) (node (node (node (lf 1597587) (lf 128106595147913) (lf 139104127393965) (lf 15033172035)) (node (lf 118757524684936) (lf 1728595) (lf 8523833435) (lf 118757524684936)) (node (lf 1044936280432255142) (lf 53332690001951) (lf 3277119) (lf 1044936280432255142)) (node (lf 12886417576) (lf 1908841) (lf 16912679036) (lf 12886417576))) (node (node (lf 92919001325701) (lf 1794243) (lf 132507192058031) (lf 131954818023496)) (node (lf 14765236364) (lf 47834259308566) (lf 69826438225983) (lf 14765236364)) (node (lf 1062946280693907596) (lf 53332555735073) (lf 3195229) (lf 1062946280693907596)) (node (lf 4362584096) (lf 7047028777) (lf 17046929534) (lf 4362584096))) (node (node (lf 253969) (lf 13758931085) (lf 132507192107217) (lf 17047347326)) (node (lf 1297089471455674384) (lf 8255168603) (lf 3293443) (lf 1297089471455674384)) (node (lf 62125695688745) (lf 6913024035) (lf 3277179) (lf 62125695688745)) (node (lf 1859779) (lf 7449960547) (lf 1409091) (lf 1859779))) (node (node (lf 5436088337) (lf 62128917192777) (lf 2023651) (lf 139653412798566)) (node (lf 6912532515) (lf 139103322218715) (lf 3326231) (lf 6912532515)) (node (lf 132503030833321) (lf 1099008067021611204) (lf 16912539772) (lf 132503030833321)) (node (lf 12027736546106405347394) (lf 13429788191944845590604) (lf 13893107776) (lf 12027736546106405347394)))) (node (node (node (lf 13221568645) (lf 8560226109437932765320) (lf 69826572574827) (lf 15435874371)) (node (lf 18924945435) (lf 14698602707) (lf 68727664902236) (lf 18924945435)) (node (lf 11745468587) (lf 105785658228184424664121374) (lf 3227973) (lf 11745468587)) (node (lf 1458330) (lf 57731273498665) (lf 12886179904) (lf 1458330))) (node (node (lf 110511187435657) (lf 1679437) (lf 140203773452463) (lf 14362992726)) (node (lf 2080595991) (lf 9076798002144061571222) (lf 69826371108926) (lf 2080595991)) (node (lf 3288719399) (lf 53332488618016) (lf 3195235) (lf 3288719399)) (node (lf 12953518256) (lf 132506789404873) (lf 13087604776) (lf 12953518256))) (node (node (lf 647199) (lf 1695823) (lf 1085498367919587504) (lf 139652339056726)) (node (lf 6644097059) (lf 14832853147) (lf 3211529) (lf 6644097059)) (node (lf 62125695639569) (lf 15772475619) (lf 1409159) (lf 62125695639569)) (node (lf 6778626117) (lf 15906726059) (lf 1695916) (lf 6778626117))) (node (node (lf 936845489248239752) (lf 101553310987325458780586000) (lf 1859763) (lf 936845489248239752)) (node (lf 127005338443943) (lf 123709890863261) (lf 3244321) (lf 127005338443943)) (node (lf 106114751733905) (lf 495453140528414790) (lf 1409176) (lf 106114751733905)) (node (lf 8486430125394151096454) (lf 139104127639781) (lf 126456722931776) (lf 8486430125394151096454)))) (node (node (node (lf 1237127) (lf 745551) (lf 69826572574767) (lf 16912449603)) (node (lf 14698127515) (lf 680005) (lf 139104664527069) (lf 14698127515)) (node (lf 15772016811) (lf 123710025162911) (lf 3260743) (lf 15772016811)) (node (lf 4362592287) (lf 7047274569) (lf 1278031) (lf 4362592287))) (node (node (lf 95117487743109) (lf 6241755205) (lf 62129856946257) (lf 15302516836)) (node (lf 3468267126628559306774) (lf 123709622509769) (lf 17114710238) (lf 3468267126628559306774)) (node (lf 7449468967) (lf 123709958095056) (lf 3211631) (lf 7449468967)) (node (lf 1597507) (lf 132506789388457) (lf 117659019165736) (lf 1597507))) (node (node (lf 1695903) (lf 909391) (lf 1007715) (lf 138553498501216)) (node (lf 827427) (lf 6510321755) (lf 3211535) (lf 827427)) (node (lf 97318524526761) (lf 7315693667) (lf 13422878792) (lf 97318524526761)) (node (lf 125907571875973) (lf 62129722712165) (lf 15436447846) (lf 125907571875973))) (node (node (lf 5838725143) (lf 132506252353737) (lf 17114783975) (lf 5838725143)) (node (lf 3288670247) (lf 1008927827197264028) (lf 3260709) (lf 3288670247)) (node (lf 8855301943827497287824) (lf 495452590436827174) (lf 13423018056) (lf 8855301943827497287824)) (node (lf 44535120453641) (lf 132507057823949) (lf 13422362691) (lf 44535120453641))))))
set_option maxRecDepth 524288 in
private def p2479316 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x124c2ac82d509260c042ac874104a21da216ac3010eee1d043828135025a0bf402080a5008e045c08d82d50d7a004c34780628a47124c18085590eee148c0ba81630f01148e24982dd0ec217d420083010ab21a4c35f447188020dba01cc523007211c4368c5770ae606ec2a885830d9705c40b0878088e31b2c23885e10b2a175c2e882c505ba1a640dd814b0e9a16c41d5877f01d6177c24d84870bca11fc21984ba88e31b4416e86cb058a06ec238817102c2154c03186a30e7e16ba368c2c508e206ec0b081710ee61e02351c6f90da111c6132826106810aee39f864e856b0ad423882ba8a33120c0f982ba860708941158302836f01f404840398a4606dc2bb803909260c043bb851902c215443c0451980720b740da81910ea6007401086a30ec215a201cc493060205c40208039014e01dc16b824705f906de29181fb05ba06dc2e7874d0a311dfe0c5810300fa009404745198a3216c20dbc523036e1dfc0b5816103f60b743c2855b0a3215523c2c4930f071ddc18087818f02018a28cc7610a311e0604c8199024a029a3bfc1bb0a45143e0d3850f00b5138e2a184e28efb061415745198a3212720dbc171037500e601c8191036d1d4e24986be8d97124c3a9877706021dd42ab81bb02fa1bac0b48099014e094c02682fd000e08cc365477b80fa023a35fc74106021afc3bd825105f91dee3bb874106021afc17e8253014e1b54098477985ae065a3bbc22504560bf23aac18d02291d4e3ba875288b71d5422d41e78392079a3a9c7530eae17923a9c7750ea616523bac17303751dce00f801d0db215423a9c27f0bae155c2e882f10d3210ac3a985d70ba2116c1e183bd0ee316c43b7c0e10bb91db608e81bb0d8b06640b081710d891dae031816103751d6614882a28a471d642d9818f05ba1d842bc85970b9a17bc2f4852305ee0bc41628235012a00c42ac85e9023a1d9635e81948a47165c2e685590bda179c2f481fb05ba124c3b28523046e1da617e86bf85ae029c02386be8ecb179c0fd82dd0a3303743a28003048213440ec85110a311d6616e875907860f042fc85f50ebf0f9424e475985ba1d643ad85cd0ab217bc2f4875f0b2e0bdc17882350eca047435e804702651d9e02380a50d7a066a3b2c5ef0bd2165c17882350ec704740ca475f85ba1d6c2e684930ec217d43af85788ec312741b087448ebf0b741b781d104960a8c17e828f05ae0b4c2ac85e906de07440ef82a30d7a0a440cd85f102360b0c24080130ebb021415b475b87ba0b7424e436986a60da23acc73f0bf91d5e16e873e88b7116c22e825107a608d234bc697075e0e7c2e247558392072c10946978d2e16e23a9c6eb064212fa3a8c555075e157a3a7c26704ca12fa356c1770d591d360c681b88e9700d403b474984ce098422d474782f206ea0dec18d0379041e08381b48e8b126c23082a286df0dbc23483688e870a441574741844e08bc17e430584de112a07bc0f7086e0e12180c30504520c0239fc48709351cf61a9872a837b05e40de473b87b2048a39cc11b01b51cde04e80a88e6b119c23480f7085e0e1214ac29506120aaa399c48709691cc602080ae8e5f152c26180028a2f152428b472d826e061a395c47f085a0e0a394c25305f91c9e20184a08a5714ac111472584e2081a391c03b04311c861a6834f0d051c7e0ea870c8e3b09bc104471b83d60dea38cc17102c2018a284c15b0a12016a38bc4df00b51c561a383768e270ec41b3471184de0cda387c52704451c361a383628e170ed41b3470983aa0d8a383c17908b91c1602581348d0b11f41aa868509411c0e0ef836a8e031124100841303d20e3237fc11d02651bf61a9848303e60ecc1c446fb831a06f237cc47308fe06540cb811d018610e425f450f89c6150c28746f788561bd61f984548de710a41ab838286330c6414b82b28de3068425a416782ce018a377c487092d1bb600c82b1811e0ac410a46eb82fa05a40314523892e118424584890546088c0ec85230a96144a262c4c50a46088a374c18701e203bc26546e782b209d422546e583f20eec0fa46e3890e1262370c06900ce06c236fc3cb079e0d8a194c0c305b20ca236ec29105591b6e102806b04011b66162808e8daf045c0ca46d5822e1b12369c52504451b4619084bc8d9f0eec2fb46cd8132031a365c12303311b262fa83fd0bf11b1e18e848109791b1604c80628d87088c269c4d30a551b0618684b48d7f065c35ec1830302004a35dc40b06cd1ae61ee82dd09411ade0b7840508b91ad6126824b09411ace0cb846d0949147e2a1851e8d63004c357c1c903960862356c16500c51aae20284a28d53086c10c824503cd13c62a684f08d4f1a9c0b5816f0bf11a9e2e681790bc11a9623e840b09451a8e1e08110821b06340b5810c8d43016c11184df0a9a149234fc353076a0e1234ec3dd09451a6e07583788d330bdc17882348d2f0e84316445388a611441b346958132065a349c04102691a4629084e780b6134c273468f810601ea346c0d901f51a2e14e84648d130b9c24d468788ce12f2265c00300b6131c2a684de8993000c26584c88d0b0bbc17a82348d07000c11184c90a92149a340c00309a6134233fc06d00b60574284c4dd0a961422118c231002519f607581868cf703c420e83788cf301fc33bc19f0311) (q (ReplayFast.packedGroup 6 0x1dfa3c0c3e70e1d1dfe0048011001e14ea3bbc41b09611db620b83df08891dae0ed83b306c91da61fb84a88e5317bc39446e580121b9221dc3830712052421d47678d021d9616f82e50a551d8620984448eaf105c2944753899e14740f74751880a129a3a4c3dd094d1d0618583110d411cee2eb85e108061bb600486ec8e6b003c2a447298022003c00485528e43016c2a284228df709ac35046ed801e004429b46e58022003c2a5469184b61a440f840c186d60d9c12681e48113030403c80888da70104095468d82a20f84350410981ca062c03e808f02120242312c4870e6606bc0d6849b016a0b2c18a806d09ce14d2310c43306ae0f6a30ec16b0df518660c18763001d18560c18181045d1846093801a8c1b11cc0cb46098b860f942e346078b2603842d346018306066a1c3c38708de0e2a2e8c117023614bc03144fb8e5e132427d870f07d6038a00ac2c30029004e2b680128b6f159c2e8459b8ade16da2bec5510af9154e2ac859a8a9f15942a7454d8ad615322a5c5530a9515262b485488a8715c42a1453b8aaa14ea29bc5570a6d14ce2af85328bd3098c37242358ac608d2288c5610a21072e01181ca837f156c0df455d80421a320fcc26303f107d613181f483ef098c0fb452f8ac614ba0f8c25b03e107be12d81ee83db096c0f641f1838607c20f7c1c303dd07b60e181ec846b157411a4011802208d2004c0090469003e00782348027187400945d18c22004a2dbc621002515f62be80128b3717a4009454f8c1a004a2a6c6190025152e2cd80128a93185400945438c4a004a29dc5b7002514de2e880128a671804009452f8c12004a288c607002508be11780128397072c00941bf837e004a0e6c1cd0025089e11380128393072400941cf839e004a285c5110a15141e288850689f3144427c44ef8a2213ba26dc51109b5088e299822280b714cc02d40038a66000a26cc53309b113362a184cc89ff150c27f44fd8a9213f2275c54909d514762a4851c86a315341a845298a9a1b4a263c54d098d14562a6853a89cb153429744e18a9a145226ec54b09b912462a7849086a314dc1a842238a52088a02dc4e500b5137626e805a899f138402d4003899e000a266c4cd000505de3ba817688b71d2422d4015802a1bb2181c25f06051abe0e387208d531abc3544685839e1a1207bc47f01ed0da61da83688dff0fec37f46e583961b921a8c1c706a1109612f842483b307040ec442384be108a213c25f084d0c5612e8314862f097418b427784b209da391c3b90e6907960e481e485170984145428984c20a22146c26105190a1e13082868113007c044468d828a1a3221cc267087103e601080f881f7008407d41e38392078a21dc26708750c9e132832683f3072c0fc41f5839607d20fbc1cb03ed0ca613283288e130d1c1bc4705857a18da375c48303e60e0a36ac1f30e45138e271805a8d9711bc233836c898f131c001468f890e1a3a361c41b09651afe0dd80828d7b071c23246a3874e0eac3324699860e1302347c2e7092d149e0ea82008a4b00ec2f544c38006038c261854b09f5020e2cb80830af10a6e04e8196810717a42ac80830a46049414d4523807202ba279c2e70e7d058e0ba816300c5137e08d8194810715642f785e90072020c01c87308107020c26f8047024e1d9226fc0ab0daa04aa041c1350082020a14dc0470ec9020e09a812d0e0a011c08b811b023a1af40318013046a0264041829b00f50f5e18384b48607088c21185250a9a14fa16ac2d3097904c6128825302610646070866482c300bc0464039807205842e985cd05ba17542e781b90aee063416a416587a60f5c0b284ba82ef05dc0dd416588e606520b0c16102ca06442b985830aa215f43b6869882c306440b282dd02c2007c2ae8563003a154c34c811d0e7e15c40ca8473011e0ce425e41618eea124c26f83030eae16bc0dd816102e213ca26fc775037605840b884df0e9e13ce351876a89bf06ec16e82bb0d9506460b2803905ba17a42f785590bd6165c34c811d0ece04cc1ee83f507f2125c2fc85f508be0ea43844165807206442bb8493060217342ed82dd0ba6155c2ea85cf0eee137c291816505ab0b542d8417782d21bac04c8199032e11cc0c0873b097505960a5816502ee1a9c03183a904de02641988449032e0c1c20984730981137e2ed82dd0ba61d842ee85d50b9e17342f28487092e13cc2ec85230296149c2f083a904de1c441f483e10662112405a830b0826106c257841f0446177c0c3852506a6120c072854d071a0e1426f81e9076a016c10380270b61149e24983010aae1ddc3758099010e031c1698729014d148e0dd85cc89a7088c26984f889e70a443ac830d03f91346279805a85ab0374001849b0e8a1344245848903a61b0a0fec33103fa0aaa0c8c03905aa148c0b58527032206e2293c16b02e6052c16e85270042008c2b3855f0ada1d443b0826f0ad20cc4224830708261a3c35f856b083615c437cc48109811afe1a9848307191a3e00e801f058e023a293c49302e205843c1452383760b5601c85eb0af217cc16e85ed0bce124c18087770a4617e41d4826f06620c1c16a814b089611241f083e908261a3c2d984bf0bfa0c2c2578223030e149c07384c8819b016c06684f389ba152c279468f8ab2057c0b6878085ab) (ReplayFast.packedGroup 6 0x17e3a7805d04c6099c0dc81bb021604141c38484809b041c40e864f0b06017c02e818d009a06540c0818302c214ba026c061045a013430e805c80bf01740c682bb0c9608ac030805f045a098413286e3011201e405188610c7618740da814b08f20654026c04d024511e6323826304ca099c23b8479071a0acc32182c30732106c314826f08911b8e02e8061045a065c0cc81810c3a048a306c6810a41041e2c1805d045a041c30e87d0820f01740c6826300c2099c0ca8477030203ec08383828b7b05ac35f405d80ba16f22e8c1eb05550896115822d044a0b7439b86e48ac7181412b81af0312061c05884cb81a6132a174c3e905d1148e1f4849c82ff011c056405d90ce191c02e83ab01fa098c13281970c1a11e4438881d0c86193c075841b090e062c258837d00fa0aa4382405d80ba08ac112822d0dc9017604e826504ce05fc02e886282ff175c04e817f09be14ba0bfc1a910ce011c291405d90ce191c07e843d0ac6018402f805d02fe1b8c1ee85d10bad219e325886708fa128c20585d690eb11843bb4873907e1c3a438c26300c2099c23b818101f20e32437c0d901f1218e25f864e8c8f0aec2eb86470c96218c130826708b2128c0b7847d10ce16f22e8c12d026a011c2e842bb857621c416e886e90e318ec17382bb8e9e0aea437c26104ca0cfa436c0cb09cd21ae0ea874490d3158c02f805d0ba204b2433c0e10c7d0a9e153837a90cb119c2514863845608b439d864b07ba1d3c371864e90c30be419f485f88fa1292026c4df0bad001e26f800d000e018c04c804c90bb0b9c24e485b8f5a131a42cc72f09a91ce607a8738832306442e34857894609442524855804e1c92429c40b09511d060ab814f0e8121461f984a6909f011c09a484d896a0504258484b80b6151208fc11f032921260d48038908f045c0954845813e065a421c2f3013e1aca3aec2990eb921060d0866885d30ba424e483f81ba132241ec3ff07e21e8a41dc4db0a41134626880ce8e7306041ac8738907303ac0c54815880e0fd43d1480f823a0fd421483da8fef0e8c224435b82de203a06dc35b01b51fce0ac87f68f93097c3f946fb84b21bea187c25d061d1d0612e87408f6b19343da47bb8b3e1eea1cec14f07391f161d987c88e3f122c3e24395872a1c7a389c3530e25036e0c080da85a3123c168476b86a61daa39dc79d0e75204e1db88128f3f0ff440a476988fa1da23cec3fb0f3d1e661fb879c8f1f1e3c3cc46ed8bae1bb22f4c0230bd107e601181f883ef008c0fb4837815e02a4023809d0a8520ce32780091065066e08e819a906b09bc10048338c9e004400785428fc70fec253439b873607ac3f1444780de01b422347e38fc60aba418c46f08ce0d9a417c3bb07091f661da87d8905b0fdc25141f5804607d2415c2fb094d20a623c82b2904f09c406583368e370e541a3871a904b0c3436084610555208e03e87429043104c1c34431886212ea40fc7950e2e0c4425a481d84ce099425c41e7870a08341c64017802e079a372c5a10dc90e2e24183bb03e60e2a40dc48907c612621a5c3490695206616e84a6902f037c264481587620d4c1b2c47d06c91c9e17d8726902710a41ab86ea902310a41ab8384809b02a4053825300991f261a986fd0f921baa407c40106d204d4127c019049e07923edc47d0fb52036034806b08951cf61d8873c8fe31fc424c480b885a11fc25d480983d6132406a837a900f01ac0338334900b105c223468d82de115a298c15907d21a3218bc531062d039e07480e70995200e0d081868ffb1ff40d6480187d21a82170c2e10916126a3ffc49b0932090c170870e8ffb03fc0c347fb835a06cc3eb819d01961a823fcc153019606ca187c30f06121a823f8c45f06c5125e24b8362873b0e743f847f587c21fd23fbc1510d1a1a843fac48909311fce20f84170d411fc620e844887230e4420d8714892f117c24b47ef84de0cd2196c32d08911fb6361845f06ed1fae0f5837c8fcf12343f347e985220aaa3c0c3df0f011f9e24786a08fcb01f415a47e388c60dda3f0c48f09611bee13a86fa8fbf09bc1d684488fbb11843e547db87fa128a3ecc35307111f5e0cf80c9035d1f560c58187099a02e43e9c4ed01011f460a287d089bf060426f429b83060a6a3e8c0d90245059e0bd81668f9f06840c441218a3a1c3a06dc12101b510d621a84ba8f9b03ac08147cb861a12c23e4c14901f11f1e1b1846305451f16171849a8f870f3c23247c1816202ec19947bf884e11223dec34906c50d2e387834b09911eee2cc86a08f7305cc35f453d808e02ba1f6c3ed044614f23dbc29305451ed631186a08f67035423247b185d60fa424b47af84b2097419847ad838a070415147ab84b2097c22147a986a60ecc1b347a7808e006a3d2c3e70a511e8e32580110012003c2cd47a188fa0ff425047358f3a1cd23cfc405081e1e6a3cec3fd08121e6e32380110012003c00947358cca18fc201801100121cd23c7c4050f1d1e662f083fd0bb91e5e0a581ba8f2b06940d187168f2705540d9475788961d5c13a87168f2305540d6478f881619923c6c1cd039e11ea3c5c25904ba0cd23c4c26b05ca0cc23c3c40b08fa12a2168c29305be0c2c1684785816602d425a478384be097425846bd838a1af23abc44b088a09ac3ab477f8b7a))) (q (q (ReplayFast.packedGroup 6 0x133426384ed0102015402787c1103e12343b240a38f4e028c1638007034213fc37181fb02ba2264090867901961ba20aec03b0b46137c14d854f008e006c37f81dd10861212051c2c3054a001c3d380a307ae200c3e781a101fa05740e181c10c261eb41d281af065e08020aec0d3034213fc0ae8003074a140407144ff84be097425b43d78b3a137c14d853302f700bc342415d834205ec02a804f062203243e086f10fde06c4246815d0a161d920bdc08109d213b427584c70a3e03b407781f1099e1b8439240a390061f3c07e835d01a61f5c04080e309fe13b2045c30d030e12dc04583750d9d022e1868187096e17bc1ba85f6800f1e9c07e85cd0b9e17540d0880301ca022c15282c3000e174c0bd846908ce11f42ee8889074a037c1eb85df01460ee42f0826f0e02056432540a382260e2401280a287af1f3c03e880303420dc41a380f103ee22341eb8465091a1d9a0bdc5d30b9a0684401808b0b2a1f3c0bd85dd1112037c39382f3094905ee449859481170b1c2ec81fb061a1c144408120800f17342ca85d51086022c40180e50f9e06843d380fd054a0b0c03d85d31136177444483a501be1c9c233846b104a177c00385e104de192c3708208800f119c421872307720444408817b000e1cda412c07d06e203c40fb888d057a0b744124727874a0a9407285d50b9a03f444e85df09061c9c2f084a504de0b74413864a8e4f1c9c1dc88110dd9227607883950d72223244dc59508fa224e42f82f305f620b4376484782be211a3d3c7a711251af630f84870d791da637687690bb9226618681a10de21184246848f030e19e415584b7066a04fc1ba83038df6108c181854704da139a44bc1df06dd1dde20d8776912b12dc25a841f0f121f9a448c291010117be0c387050bde12da447c183013a066c00748858f0e0bcc17d80470dfe00223fec11700c51f9607583a106fa062c0f487e48f4f1e9c3fe85b28e1303ac384486d81c217d23fec88f10751e9e44a81a10f4e1ff42dd85b50b7e0c3444281210de21234247818710f612dc09f82e50eca0c0c43687ee904304fc0c347a78f4e1ff441047a78ffa2242018c0310f4d20a62398828912b1ff42c9486d819221b2449c5f30b821ff60d087fc912322443b884df00f614ec02380af05f60bcc37f877e912311f442f82fb05e620b43bf482b866620ac198407b8306021403d488f81c217d435285cc8c1b18340f7488d904e1f0442d8716911701bc268487780da21da090c2a50dc61c14360825b03de123424781210a360b942944685808e1a12390c6f1096e123412f87208c87011c05780a700360b5c32148898bba07542e9488788ca12b41bc4885861a0684441c1870e0a22061ba84b680f70a6403d477b8ef61d0a3d3c1df0f4d1dde1bc845f0eed21d643a82ac90ff0d5c430487d900e040a43dc29103fa1d62194c329032d21e604c80a690ef01c419a487181a60dea434c4f30ca90f5e147846107ae0af2433c2f308f1218e20081630269218608e83da907713cc2fd482b80de0332412c3290151208627985c8903b070c0e2860b061a0aaa407c4f30bc51f463e5837308c91d4e03384d08e9f0bec419473d83d61672302c01d0c091cde29b86b50dd91c6606c81948e1b0ccc02e82df0a511c1618687e88df3096c3a946e3838620943054121861a1b0441287590662123424781ef04720482362c4f30b591aee2d386a50b291ad617d8049015d1ab6279859a8d2b0ff4389468d8d2a018a342c0af00360bec0f1464f8d4a177a03dc09d00f5081610286db0051192e100820903e220ec014407588fa01d2021c2fb008602ba31bc009002218da03ac3fd00e905f60be845c8c8f0794025824b015d190e12582fc8c7f0ee4346407586a60ec43cf86eb08aa115c35a8075051118ee23e86ba8c6f003c2be4629833a05440d646218012003c008854884cb0474310422d8b2608b42d8420b8e7a0ff43cf81f50416099230cc40b06d9134e26980ce8c0b00dc03145ef81ca07a441045e9881e20aa2ebc38d0bd20e122d0c3a90401160e21983570719158e2b18665074a18ba2b1c3a9074618aa297c1f104011216004800f0022153a23cc00f001200442db42bb801e0044004854c84cf10242504265885a0edc22a4263802214ca130c3af075618ba12bc40304f2115211dc66105f216ba116c2f307f61dfa026c35306d5001e0268006845701343564167809a059a004c04d0011003e026800e844b013430c41e1809a1c620dcc04d0d890046026801082ef01340bb4163809a058a091c04d0d09018e0268062821710340f0836e820f0d5c40740a383d2081202fc78f0bc61004338405d866608ec19a404d809a17bc02e863700be028c0d0864e8147099413386f880bf191c02685ef035a05440ac856280bb0aec02685ef0c8e192c148805f0b42028c15182dd0bae1e1c31f83a30576192c16e87870c7e01740d6814b044a02bc023852f10d21ce41ee870d0c85028e02685ef0c8e06b40d7815902a2175c08380a30c7d041e0e8858300ba1814131825704c20754314803b042a0b1431d80c9020b1c5c06f84c681470aec352864a80f301ac224405f84ca099c02f886280c3032c0ac81b280bf01340d085ee809b0134323874f0c9e119c15d864b09460f7402f84830c860e6420d87970889) (ReplayFast.packedGroup 6 0xe7c1c9862a81470024008878c81230a6c2a640718c0a0852028c007087a04ec05182f900a20e8c02dc7090241014621e813b0146001c17c807103421b8419584ff00a205640a88189100601f4072809105da0a6c26f8787041a152402d80bb00fe12d425b854f08be104c20d844106c615340ea838b0a650bb6072818905da02ec03f84b5096e176422f8413083611042ef848307161a7c44483630bb90bb627f805a8243210c31240918b620a6c26f853d0a75014621e813b0342001c19580a309fe124c0d880b10122014420f80cf0966111422484f509f21234247823d09ca14ac17687ac812310f40d08007065604ec37084d3016213fc17c807103521c34378875307ba1124254841308d2119c23e8189100601f4072809102420a6c26f820d03960e342a6420d805e1b6434241218bbe175c1c6838b03d2174c4448202812317140c78385071a0f1c1068090814710f409d86e10b2616540518399074616a431d85a68147001c21e813b03421b8440181890b2a0cac051814b02b20544090860105ea0bbc15b86e4824303942c9859f00b602ec03f84b5096e168c22f8413083611042d48363071607542ce40a3800e10f409d81a10dc2164c40180e50b2a16642cf832b036202c426985a90c76169c3b687210656134c2d4863b0b4e02c42cf870d0de21d4c1ee84490826028c25482f505de21fc37240a388d2119c1c685d703d207cc2ce81d5040501c62b986e10aea001c21e813b03420cac2bb80550b120e8c0c4880301ca01c40ac8151014602ec03f84b5096e161422f8413083611042c58363071607542bf40a38746160402dc05b09ce141429a8121014501c6003843d0276068437085730aee01542c48575100603941d182f90af6160419581b10eda02c426980710b1611a423387150e43014420f80cf0966111427a848f0f491c562c086f10ea611242098385071a0eec0f482070afd1c3605886f108951c2614d84df0f0e14f42a440b181620622074c0e9030d02de05b81888243106c09086c28c770ed431d44d389fe106c3618449088a17a425b848d091e08f403780b509a519860d781ad00da198236ac3bb0da91b8e23e86e28493091c12484a68607097c18147018f161c32378c25911150d2e0e3834a8dd3137c41b4397872e1c22116c25104591b5616186d4809b0ed402646e385e6214a2c1c47f0b05017e1ae805e8d9f101440a467f87fa20f20a2c14510dd18ee1a9863a8c4b1da42ee826788fa099a300c5a70f0e16522f6c3ab02050c562228449047a09da09dc13b0342192430f83138f9e0aa62f681ae824312dc090848f03120aa418a413b8c02191436780fd0342121c259800706560c4c0d6813b0c490c4e2438733096606b40d78313027619fa300c1a1090e12cc30084988d9f1b3c33885c90dc306843c846cf8d9e16ac39f85e10c970b7432546cf83421e442da85bb090e1cfc3d882e3035a06bc3c287f28c97137c32546c588121bb2131c00f0012098a356c02d00ed198605a84d08c9702a4057809d008e004a300c441035917ce0e081c706c517be04e80a905e20bdc44745ed816205ea2f4c1c3038e0dda2b3c2910ba1001e25581a9000d14b6200845c84cf0bec133451f8806129a283c09f0c2a065a003c007099b000c2bc44cb86c209041f6413d827a0de21ebc40f0e510f3626d852c865f0bec17987288653137c2b38479111e1bfc0238230856f0fec08e812c84d70b941358336851f0bec20784a880e3137c254840f07f618dc04f80ab008e049c300857c80ab137c3c3888505f60bcc447857c800f001c001858709e6163a003c0030b0e000c2bd80710f9e068427f8003000e0b7442f858901be01520aec3cd0931000e001866102ba17f433a82e70c9a188c34487450fae1274244848b048205ec29487fb033a06ac034871683bb009c073415d800616bc14d85e509be05742a1417f8076077400d417b835a06bc0c3806d026e132a0aec0470dfe022c2f488328243106c3f64003800617cc0d086390312200c0d681af026e01b405884d08007000c3d3883b02420684371800710d1048640786c5024200bc362880f0c86048603d84df0d59022e04f82f302fd000e001808b034606943d385cd09be15642cb829b0d4a154c09082dd094a05fc398846d01321ff40ca4121805e165c023801b03a21bfc2f6882b05460c1c147817b03ba1ca404f82f305b503b61c987148117179c2f687a701fa061c0c4808b061a1c14360807f096e0dd4246813f10561d9428380a381a603ca045c189030e034c2f385ed00a901c6038800703821d62003c1a1000e061a001c1a100061e9c3e7880300fa022c37180070bb2168c26f829b0a9e00bc0474007834213fc1868899000e19e438284b7019607ac09f88950e41022e3e7807d0006022c236846708d60ca415b408b854a01c416e84a480e3068427f88030f9e1eb43e0808100aa13b407684e3019606c4034c071066d001e0d0830d11060482001c0070f4e028c2f68003058e17c401d830d0e0a1b742cb808b00fe068c41582dd09be0a6c2a9804702fe006c37f809f03ba1ca2001c5e70bda1e9c07e82a5058617ac35285f5074a075406f85970006131c02a85050312062c0d1879501e609c436d84df05360e5410483750aa60f74034804708921a9c09a40558d02)) (q (ReplayFast.packedGroup 6 0x4ca2aac3c10e0502460dc81e1024a0242042c1f30109127e03484b888f305440ce81b08653008c18083da8417197c2d2820b0bb6129c17982fb0651082e2d285db0cbe0fec207820b08f2127c2aa420b87f6103c2ab407580d201d4105455790ce12920c8c35d03210016002868c8a0f00142834555800a1c922a8c0050c4915360028862845700141154167800a059a2a5c0050c29078600281e0839300140e441cf800a073a117c005045d146600286b08463001411841cd800a07320dcc0050371089e002822682ef00140bb4163800a058a031c00500c5050e0a180f88997051c15d437186221e14199414786e2051a018c70d0061120e385803088ff0dc436b4233846600c2089c113006110ee3798030886f18ec01844338d2a00c203ac075006109961328030885f18fc018442d8b0600c2105c20b00610136026803088531b5401844258a3200c2083c1070061107e39c803083cf079c01843c58fb200c21adc35b00610eee3758030877310ec01843b78f8a00c21dac81300610ece408803087631c4c018438d8f3e00c21c4c80b00610e1e3b58030870b1ea4018438386e21a5a07bc0f700610da61b4803087031bf40184359870200c207ac0f5006107ce0f9803086af10bc0184353886e00c2189c43300610c06214803085db0d6401842bb88fe00c215ac48300610a1e1dc803084e70ed40184235877600c2108c3b30061081e1db803083f30dc42ae41f7871a00c20bdc3870061048e1c28030821b0e2401840b5870600c2034c42d0061008e1ab803080430d4c018401f86e207e200ec37103ed00361d8803080170dc41e2400580d20014005869f0422155a005c01d0ab6158400583130ae1002e0348023003e002c2b2831d056a0b042a8400b804600842c1803109560f24005801d00d20cac2ad85610ee6157c2b381eb073e02d40bd819d082a1bc4103400b803a01a42ad8561035e06cc0ce819f0ee6157c0f5839f0e860614404837d0a82133c0ac8424800b0034002800b0a9502961398448803b1564034801d0ab60034002801f0016152c2a88773011a06342aa80e1107e15a429b8775000a156c2b0856d050e15bc38f87f509ca1c3a034c00d0016001409180690b6e02942b782e70ab6158434487450e3e127424482410a6e1c3c086883f0aa901a60068005001616dc052856f05ce156c2b08553046a06740cf82bb0d121c7c24e848904821fec35081ab00d10aee0068005001616dc1738744846b0034002800b0b6e003400580050aa6156c2b08732814b0034002800b0a96155c05280af0096210c3f18234814b0bcc17d82350dfe04740528198850f11f4323840b06de0db41a983c4821b008400e810c842302bc054804b013e08d2091c00d083d02ae2688552806302ac018865b0eaa0be42d440ab8cda02ac01c8754815702ac2ef40fb8896067c37840ab8b5200c432d84df0bde153402380af05ee134433782f1001204740b2813281230264055403588fa0ff40918366806303ec2fb85a90bbe162c01a86630122221401886170cd903ee3aa81a901f600e433640fb806a193c3314035806a03842e240358eaa00d433685a905e60bec2ef82bb07f604741768132806b177c249858b0eaa0cac30e83010eaa0944265832b0ad6137c176884710f203ec03180a702da00d43a586d30e56044414382110c21024626f80908c2f18b4265866b0eaa0b7432086170e22126c06580c90916122431488010939187630e858b0656000c2fb84cb0cd6124c3aa82dd0c82185c3af876d071e0f04316826f0e22126c41380c9093a1fd424583e90a621a84224814103591db63aa832b10620dbc12582d505f91d7e265866b0eaa0b743af86628c3b18742c5476984ea055c225476785ce1d7a3aac5a905da02ba3a9c03b0ea91cee40b870e8e2b0504224450788da119c38a42ed8bbe15ac023804b0a0e0bb2265c43d0c82185c2d485df09be0a6c2a6873b0cda1a24173871f09121d14265849c8e77011c37f875101160bec15d44db89b6151a074c1a301d11cde1ee86ee8e6b120425d47338fae05ea395c09f05d91c9e23e882c87ff0fc41ff8008810717ec04185cc822700ec1dd81128e170d4c3854319852e0acc18c832300050ae61e08896810b0a6404282b88e4b027c0568197008e1852040c18b030e02e404043d787ae1732391c02702ae040a1ebc3fb07ad1c8635381148e2b189425e80c3032d1b5e0ca814709750c4e0d08312882b02cc3a9441188da1b5a10ac415042908ce23f882e845308a411984108c1b0a4430682aa855b0ab4155807f0df114b61df852c8e1b0ee4395470981760622370c1eb073e0dea157c25f109610920e2c1c3038a0aba36cc47706aa028a34fc2f705e208d2342c79d0e760fcc2f04635826e06b2312c43100c518063cc873507e619921c5c71f08be0d1c1a6849b071612622ebc39906f110e613a833687b3112419a84130d31051e1ec81470871028e11a800f014514f62d682f70cbd14d642288328a47097427f45058e3e1a0a27fc25b09f31fa431a44f587d61272272c2eb0a45134e3c184870c9113460d08007065613fc0d681af00da02c439684d0896b0b8c3db44b38ea21772220c8190545107e00580050af90e2e17583ec85db177c26f888f0a9908561a68376841b00a406f88588243) (ReplayFast.packedGroup 6 0x162212cc5f90fb617d20eec45f06e61f2a0c4c04f061a21d41cc81850eed013e18682a5103a062436084b700fe1184247848d0826061c15580e5027e07a41ba817b06060e3c198804f04b20ab427c84d5047e08240ee8028809f0c34360848f054a207425b848d031201fc0c3813f08c20aac1ba83030662039420981e902f60e3c027880705420822121c06f0661013e027830d054a207436084b70ab61184247848d05560c0c0f783310a36147419285410486112c211455d861a21f42adc30d10ed15660d082a88a87054c3e6453584f60792050c183032e0284031443f8536150a1bbc37707e6128c23687630bc9015e13f805686ef0ddc25284a708da100c29a437785e61d3a0f1c1e30a1d08060f5834703aa159c3a1871b06ee0e5436d8201017604fc36f843f055d091621e8623048a19d429882dd0b5e153637485e48a631c7c24d8745093a12241208002848b08ec3d0414d8fae1fe410e814d033a06b210cc21b048a086224fc31b093d14ae19e824702d9132e25e8195099612fa22cc16308b1047e1f9885109460bfc236811f000914a613f821a843f0f0c10f452789020c7425e438d84860f2c1c6452385de0bd401a443388fa10ca24fc2bb093d082e28b82208007000c105451180061532154c0030551143e0018558820b000c082450580061412284c0030f01105600184148717000c1c544ff80061a0a0eec00303b913ee001866089f3000c3f3434b80060d2a066c0030199139e001850889c7000c3b244dd80061fca269c0030ffd039e00180e6899f000c3fd44cd8006143a262c0030ead0fb600186a0871b000c1f642238006088a1bfc00309890c96001852884cb000c295425f8006139a12ec00309c5096e001871684b3000c26e422180061c3a10ec003099d078e00184fa8293000c29840c780061aba043c27b068501661d485b8806b13443944017863a0b041594003818e000c32480870c7a0884043863d04b6096400b838d0c4d005e00b80030c920c9413f4017802e00d40a48626802f097c00b82070439005e043825d04b609940f1801700b2097412d821b03e613e21b2c2bf056509960018649049a1154034864d090e1e0a0a4c25f04fe081c12e84ff03e60afc1094087843a1604291821103e60e0401083bb0292021c12f82c3063e018c30282810435021e16181f30006192412e8259084a021c031860504360994140425f80061332110c64504be09641f283648007031c001421f84fe1172001c003043b00d431340538436086412280088007000c32280530ea2175202cc2bf09f1015e162834280a7081c16e87af05ea09fc177839f06fd000e00185bb0442087c10e805900ae014c12f82590756110c1ee84a705ba1ebc17c87ba895306a43dc43ad835216f2058c0b301610d061d68722810b0b0c042432b877e11c2163c32b058d0bfe19582fe85fb0cac17e428986560a22146c32b05190c9e195832682db0d040b6433f867e05b219ec33d02d90d0e1a1816c85e30bc40b642ef85de05b2160c2c102d90afe15f816c858b0b140b6433b867605b2142c28502d90a06140816c84ff09fc0b6431f863e05b2190c32102d90c6e18d816c863b0c740b6427b84f605b217bc2f702d90bd617a816c85f30be40b64339867205b21cfc3010de9000e001885f018e00d43138003070e11f41cf837f07ee0e121cfc2dd05de1ebc0b6438788fa10241c3437f8022003c0048510800700d431380030b020b0c2914003806a189c1bf839f0b0200ec06380030c7a097c12c84a9071219141d184430baa0f7411a825d0b3e213c35481f309fd12a612f825902961fdc1c48644873f18f412f82590376052c0bc87f70c890dfe01a862704ba096c1bf82bf09f10dfe31e80350c4e167c12f825905f20d0c253827f07ba19141b2c3a3088501d615a81f3021900d601a83a906fe16ec06387ab07ba096c12c820103a207541b4863c806b031c32280350712193201ac645018e0dfc2dd807502da134c143825b04b200d41cf407586fe16ec19580750956000c1b287470c890d9612e825b04b20ea429383dd09a6080419882dd095211f40ea863c80eb096c12c836503a201d42d0864480eb193419580c70ab60e9403a863c8ab70d940e8825b04b2080203ac0750999149e1d487aa86cb096c12c8365073f18f41c6c3a50a4d0d961bf85bb018e09cc19286490042097c12c838d06ca19141ee83a908850dfe063825b04b20ebc10081d103aa148c31e837f02da0e7c266c3250c910e7e1d7825d04be096423e838d0c8a110c35c833086ff031c12f825906fe11f41c686450d3a110a1bfc4d30d8e1932192c25d04b209961738330818f031c1a3834f099a180c26140c7818e18f41c98264818f031c322839904c9031e2ad85bb04be096c132837f073e039431380c70fb6134a063c64d0b020efc2ae81670b3e148c04c8325010e031a2aec03b0221156e1d08264899b0e8412d825f01d60df2132c25b04be0dda003c3fb04c9000e00184cd000e1642105c73b07d905b62ad85c102da197410586390c1e153627287f50e3e21ca0dcc1b9025505b62ad85c10b4a176c070865909be0a6c2db804710f215320afc16d02be018a2adc5870bb6082c24985a509be0a6c2db802f0c850aa615481888ab3037c40d849d05d614122abc11d07f2)))) (q (q (q (ReplayFast.packedGroup 6 0x7b4290825f033e061a00ac03100a21794240802307a6039c21e857701ca03ac06d85b10076165403d8537003600f41468015098105862ee83a3085a07a40f985d3111220d2073c023006201442f2843d01ce08a40b081650dd9058601182f504aa02bc2ca40e7861a0bbc42f40238046129c17c859480bf0564065827507b1008e253859500be07ec01880510bca0b7417982fb062e1bb4211842500460c4c0738423030e067412e84ed02c1039e2e780e501ce08cc2d84161857602040fe830702c1109616e84230b2a00c418b805f0b9e03c412d829b098e03440778537081203742ee82b90b6103c6078819d030d108e3e086768813062c0c380b902090c5e0658438805700ac2f6405f8ba6017c18b85dc87ef151c0778426874f06ac154405f80620ea40ea805f06c6118c220435185ca0b7c1a5434585f2129a02fc0310b9e129c0ea82dd05460a4c40b85088063173c2f0805f0bba13442f283510ba622241d2859501c216c406f84c709ae08140f4803107ba128c253850705ba0bcc17d806505461bb4014829307920dcc001403186c60e541a2803086a3178402f84d10bca17742ca83510946129c28382f305f60a0c37686f707860c0a1a8c59510861a1202fc49300bd0a7617c84a482c30c4c260415d860e174207bc0f70bc205742f28351053a0bac17183f70b62108c1c4415d82ba121c0b0873e82bb03dc2e7815d05d614c20aec5cf09920ec40ae835181ee0d420aec29d05c611940ae822081ef173c07b85e5090e1ec438f87f50e7e13fc0b0c29d0f6503de07b85b10b9e144207bc4090b2a15dc2e7871f09ca1fd427f80d101be034c2ee8187031609cc01080b900fa03dc14d853702c206342e6862909ba0fb42678065074e018a204c0fd084612741f285cf08121d1438f84e50fea082e10581d8884716542bb85cf05ba0a7417582e705c6031c054846509120ec427f84eb013a034406980810a6e062c370802f00fa174c162808e8813173c26184e50936034c1d8822b09d602021fbc5cf07ee20fc1d843f78b9e119406e815d09fd0ec6244848b04410a7e14f8464874f0c8436640ff89d2055c07f825b010201fc0c5438787421a6a1b9c241047a08221a8c5cf0a61017e02f8316865f11f417c84a081eb08d407a431788fa128a186c3f70d890c0e1ae877085ff0f8c1f58002858f008c1ed426d878609b2155c31b05de0cfa153c1e910450a3e192831684db00ec162852884571b8438d834f09850456017811483cb0b9c29841e385ea0bbc3cd408b8b56022c2f0861b03c619c4325853083c7137c23e8885051e1b8c44780128117186c332808b0ce2077606f80e110361c7c0f1408b8bc216ac26f829b0026022c02386ff0d6a002207ac2ed01ea01d20d0c075084a039403e818a831309fc22a40938b5602442f0404f8456017402781a3034a0684186826d0bf61b740c2809303ca0a440ee830d0fd21af417282df03120fb41538671037a17241d7855c854f0d0414ac74d0b91077624687c30f9506260ee81ef0f96146c2468324812708ac02e804f034209b42fd8189012619c40de85c883bb12b423281dd054d09b6173826c84570aac02e830d052a21ec11542ab80ba163a153c3cf03de1474110429585ce163a136c04f034606940d0830d04b30ccc12180cc8457121c02781a3034a0c3414882e70e0a1f440fec7e904861be20dac2dd0e6d024e153804e80bb013c0d0826d00ba024c2d983750b8d024e02781a104b2017404985f9050e17e435385cd0d56101415b86b708da129c1248779065e0bfa049c04f03420964136805d0126068c18681b503cb090c14882a303fa0ab20dac1bd05ba16ac0c681b50456026405440938af215d43a3858c80bb024c12c804f034606940d0830d00ba156c121827505ba1d242254093809e09b40d0830d054a20741c7825905560e1c1b9809306060d441d285250e41024e186804f03420964152881d04da0aac1c38373071e06f41d383b103f6158c010847d06d60a5420482c703ca1b74017807d01250ec61c7862f0d4e1d4a1d3c04f0342096413682ab070e0e3c1d483a3076211f41d343b18c561d4c0b585dc874f0ea412c838f00420dac14a81d107ba0a9440e804f03460c3414887e90f121d6415681ef05be156c13a851b100a0c921c3c38f0b660dd42e383a9074616e42e1802108fa0e1c1b5829503be0fdc3bf854b108a164a1bac7db0eea1dc21b9c18d06060d441d280df0c190d462fc85f50d9211f41d84303874617d421b85cc855715e42ba87470b1a0e8c2c484370aed090e121833284db096402781a3034a0c3418183af04da1be43f4426d86060ebc152881d04b20c341a887cb08c2123c24682ab03de146c136832486a30c3418183af074e013c12c84ad05220aac23281ef01aa0f3c1a8851a84db09b419882dd07560e9c1c7878f06e6008423e836686e70e9c25986a2852b00841b3405d861a0a9440e83730df20ab414a87dd0f92033402e4373861a03343f74303861a013c1b983030ab90dce152881d0346069441f821c8607061436e4259809e0964153c0eb07420774153818a83bb0c3423181dd05550a9e153888684b30624148804f03420c3436e87050ace01f40c281dd110e0e4c12c83030b8e1f6c2e1430386061634317818d00760232181c1bd0fb6) (ReplayFast.packedGroup 6 0x3ac2da401581fe0052048c09100290936126801481b7036c00a439588b200521c8c5570029001e0038014837306e400a415f82be00521c5c76300290e1e20f8014820f041c00a437b895200521bac42f00290dc630c801486b70d6c00a4351882200521a6c52d00290d16423801486570cac00a419b8336005219ec43700290ade15b80148217042c00a43378d9e0052197c4df00290c563ba8014844b089400a41e183c20052098c13100290c2e349801485a31afc00a416382c6005213bc731002909d637f8014847f1adc00a40418082005201fc03f0029046608c8014824f049c00a412982520052092c125002905d60ba8014823b047400a423d87f60052114c3f90029011e02380148237046c00a416b82d60052099c133002904be09780148097012c00a4045808a00520ffc40d0029078e2078014825b04b400a4135826a00520e3c3f500290646203801482df05bc00a417182e2005205ec4fb017a0a3a0b9c3ad002905060b6833d048e0a2a08bc117002904fe09f8141030d053e05e8708825704ac00a40978616123c1688371045213c404b414d88360092081c37f0a720fba080c3e50047206c011849d047e037c28240798386071c1bd406b852622442778264805703743ea4025804a0a9407583a10bd20532012c025074203ac035802500ba03ac1d0810106fa01e422481ff00560f3418a4101872e0404012805d02aa00543cb85fb0bea036c2cb4101804a040c07583a106fa01740808079088a11241f481ff04ee0f34015407982ae01e2081c3a101d60094035c103029e19f40c580b902ae08742f4883e804b01ac012414d870e0d3c3ea414b84fe0ef422e40ff87f210343cd406b870e071c1c540558072015c2f54025803e017402a80eb074201ac32a86710fd618c4162827f072e199c1de821b004a052c081406b80d6017407e81910cca217c39381e280d701ac186805d072e03fc197805d01d60e8413a873d06f903fe02e805501d60e841be81eb0c56015c17c85a680d7017418680e10ca20cbc2d1405d874201741c3834f0bd213240a6405d80ba0e1c1a6834f08be03ac1d0867d072e17a441f84c709a6005403580ff0d4a19c207fc7db0eea17ea035c06b027203fa0b0c40b002901761d083970bd201740b0866680bb0e1c1a6834f074219f4075818b01720e5c2f4849300ba05cc2fa819d002a08f433286ab0a0e0194135c4c704b508f60aa806a82e70e5c24983a101d60e1c1a681730f2e01ae3ef8103088a1124035823d00560fbc28a84d682e719940dd81730edd01761cb83a10cfa0e1c1a6845f01d6062c05c85e900aa03f4334884100ba12c40d185f50ca20c1c3f282c30c5609ac1ba866484d71f7c1a08741019a09aa13ac47d07fa1e841de827f08aa0bd4177845d08a611bc36c405580aa163c2bd816182c20e2c1c34161870e1fd422f834f09360bac2824055872e01542c4415b868e106c1c8867b02c207b4290851d0a161424221844504ea056a013c26f10aa055c013844a866b1a9400a4055802a01542b943278df6112419b815701990c46268857885470c4400a840f07f618dc151857286230d142b9430f8ea20052186c405002903b60f580ec860b081c1dd43038d5600520a5c14b08ba0b3e20080148417152c23d41f18e3e126c24e87450912090410541a584fe05b205fc3c10ea5024601c80910d7d009e0f886910a36009c1b98324816f0c440d287c1016e02c405f42cb85e2097a156c4a308ce0eca151c2f1013e02a2146c6e3002909c60088009001e072a0e7c2ed039d08be113822f05f9097e12f82f50a79097e3d182f90dc909560f5845f08c21df4370424d88d20fec430423385ba125a114c84d0486096a0fec471002906c60b9801482cb1344100416186161f8209ec82704e20b2c19a40f78192032c12d40f185be0a8a077c2a3052613fa073c1410279036e17c878681af09fc29a401b901a00a200ac01b01ae00542d840d781c2226c2ee4015802a17343a6857681870b1404a403d85b2030c1934031887a1a9c1e1845680470f941d187f0802b005400dc0f70bc500560118015061a210c2ca401581ce008c1ee803100a217741d186e7002a0e5418281d504de05540a887bd0412110c21384db00510056073802307ba00c42ee83a30dce173c00d8015088a00f420c8104802b17742e780df098e00c40aa85b102a2006c2e98023002a093407383dd0bba0e8c37385770a36096c33c85d903da0854214401b8ba6008c00a824d046e039c1ee80310bba0e8c37385770b9e006c0aa81510b620e9c06b825b0cf2067c21185d9030e138c21480ef0d01035e192870105260b7c167885b08ca035c204401b802a08dc073802307ba00c42ee83a30dce01442e78445007a01ec12d801b081101ee0ce8820807b03240cf81b0803704fc19282df0846216c12f83f6802b00c42ee843d004608a407383dd00a217942e786ed07920f4c1ea8015003617640b080e5007a174c1dd8235060500f61d186e7060a0544204401b87461b9c33c801b060a07540a8875904be138a00dc3a300361d641a8836280370a441d186e703ae006c0ce81511042111200dc30f05590056073802307ba00c41d186e70b9e0e54078834706c6074400a85d90cf2041200ac5d3006203c4073802307ba1b9c152801506f6)) (q (ReplayFast.packedGroup 6 0x22618680890672129a044c089067612f425f8467089e1282044c05f09260cfc155825e80bf2144026c2f9000d007e28381750615004e0c081830112004c01480ab03060604044846d003e031402f4013803e02240c1818108da017c0c080890306036c29d801f08da12ac0df81c908ee004c0b985530c521c7c27287f504ca02f428284ef01be034c2a48081009a0dac2b383c10a65004e0c08183011206fc23980130a620b7413b80a90132154206dc1810306022400f846d037e036c02f853105ba060c0c0808908da11cc00f80db002612f419082770aa1036e0df851100bf0a742cd401f830202240c1805f0a76007c2a981bf08da11dc05f859b039203841b88548803f06040448183018a166c02f853b08e611b423b869d018a166c00f8177002612ec3cb83ab0ec1007e25282dd003e0c0c009401f8052013c0df8231039610f40a680e10772007c2a482110a6503160d4809080bf060c0c08089037e017c014874d0ab2154a02fc183030202240df847308da11dc02f859b017e1d342a940bf81b602fc0f2405f81fa06fc0e4830306e21d3400985490aa60e8c02f80cb03aa0e8c31480ee80bb02dc02e80c5095e19f2079c4bd0051039e2688028809302a405382d300920bf2062c259109a108422f80e7096d02c601c85fa8113011c05780a705ae064c239813303720f74128800904ea022416e84350052134437785fa8113011c05780a705ae064c0998251001209d40dc8879010a018c016818f011a025404482fd058102160af812a80ff0e240144053893e00a200bc2c300760f0c1da82b503e6005c18c805280df129417783d7094501ae0a780b10fdd00a62c8806b0cd200a407085ca80d701ac01485cb01c219a4311851100fd00a604286750c4603140458029020219a2014c0c506ba00a4079802f01fa188c00384c301a210fa014c0fd01160d7404286750052188c16282c10c66195c1d481730bfa130c33c87f50e3e139431480d3044613741f6822b0a8a06cc03787be81e703f41ae8623011e01f40c580d3098503360ef8428818b00a4066803b07860b1413f816d06860b4c22d8167018a023a066c633087a021433a80cd00fe19a2066c0070a9a0b7443540858052001c11d854c80570b0c00bc2b5002d00a6066867500520cd4334402981fa021404583a30e9a17f431180290196188c1b086e7005603be06f88170d02131c10e85210a06067c2118679030e138c0f6821501e5032e1d180df102e1a0406586e700561f5c10e40cb87be0f9c27180ee80530e8c0ea871d01be205c26384d70052032c09e85090dcd021606680850ce9036e42e83e503c9033631181e5019a1d342fe40cd85c2018431487d70fea0ba43da40bf85ce21741f483e105c20c940f8862901ee1c42042c377000d01fe339862303ca0912035c3350ce9011606d8006805704fc22281370272061a013c16b017d005e11a803b01ea021428c4007800e16b4013843d002e16bc09d859702e6001c2d680270b3214442c940178956005c2cb83ad000e16b401385990a21005e00385ad004e166438f84e50fea088441f80070b5a009c2cc871f0fea139411088170446151427e80170c52038c1cb842701a6061c0c5819f00d613741f68465036601bc2238449092a0ea40f840278b56005c013859709a20e242d740278592001e00380e10d75007e0748051075e025c05b8711019a055c01384170fbd001e00b8593000e0cf42d34007803e005c26885af0712007c2b98593008a167401d8017046a13442d780070b5600ac2d183a30576166403f805f020a1b9425e82d505b21aca082c679074609240f184a70496085c0f487e9020a01ee03d8151065a11e203fc01705760b1425e830706361fa437281e90431011600b84d10b5e001c2d5802b0b460e8c15d859903f607543ac804505ba129c1ee81e301be1ef40e986e48057005c26885af0576164c2b981a90b3200ac2ce8527008b07541d1805f04de0834104402b846a00ec16181f306320864372401f8b260e9c2cb40178056165c26885af002e1f5c03f843d003e164c01287f9082619f40ce8735055e168c1e883cf0522119200fc02b0b2e13442d7801f0b5a01fc186816f0606129c2838135056e11b43bc80450dc901fe2d5802b0b2e005c3eb862900c2087400f85ad0b32205c35d401780fe007c2d6802b0b2e13442d7821b08da119c00b847f061a02ee0b7821e802f086c23584670176169c1c9802b0b2e13442d785730b3a007410080170b45086e00f85ad0946007c2d681e3047a1b9417784a48177007c19a85ac80ff007c2d683350c0d007e0158597076612642cc849d05d60ec440b84fd107e038c06985930b4e13ac38f885d0ae6062c040807f054a02ec00f82c500760f04136821b0b5609a41cc84dd089502ee015859709a20ecc2cc859d0e7a159c3a1849d09321c7c05d82eb09120a3a1d9c599076614c424d83e507d20f8422f848b03e20ec427f84eb01a61b8404043b3892a0b8c17580c70d1500ae1d3802a85930dec2d6402b876616b40158593029a0dec2d5402b8b2606a42cc802b051720fc286402b804a03ac41c867d027e00ac03f81a683a71cbc26a82c9055613fc134828b03a60824032802887670cd41d38606875b164c1d3c74d0ae50e5e06a834b098509f613e82fc81ff) (ReplayFast.packedGroup 6 0xec07c82c5018617ec02880f7011d02362e486310b1e0424072858f0076023416240cd819a163a073c46b053215540e640cd875218c41d18667075617241cc80cd0caa00ec07382c5018617ec02880f70212023e04782a707890336066802a818700ec0c680c281cf0ea431883ab0b920e64073858f01f300142fd818d0225039e1d4863107561724072858f0076023600285fb031a062c03e808c81b3011c197859b015f060c04e819680ff05dc19b8071836a01c2039c1070b6501c602f807100e60b4c057875b0b1d01ce039845107a61134038827f04a201fc22d407382ee071c039807104a2188406c83c301c21dfa06cc011001e00240e4827104fe084c03fc2c50c6d01ce038827f04a20fc41de83ff04e2004400781c904260ce40ab407180e610f43ad817700e101ce128807f00e60f4c0bb862080e701fc31580a10ca201cc2b3830702ad01fe06c812100fd03660e380d904a205dc13140d980be0b741ee80d903aa0f7411940d98c62199c1d281d50f8d028605f80f10051025601285c880c3018403f407381ee059a030c30d035a01cc103806102860254050800f04f2100c12b81ab06ae03e4251846908ce0432050c3f310ca10ea04ac073040e02841ac825704e20fcc04a80e6814301840a18073040e06e4007807304f2081c201845d02d20254050406180e6081c0bd80610372073c0084061840e03641ac806104ae00420bdc2ed00e6081c0d7817b016a0364233806110ae00420d7c073040e0bb4180801110ae11b423387190219050e0398207035e050c0dc8009039f09e420181b108b906e61f982ac8287050c141827901ce00220a1c207073e002420181ab028611720d7c073040e08c40e78227035e0c1403a83570e8e03e20d7c05f009e1212039c073020a129409bc46d026d06b608284a680e701cc1f9830102a106ae143870680e710cc21e80730c0206960d2862080e7017c0d580e10efe0a1c0bc830d047e04d403982888357100c0d2c175094d068e2fa81d507ca066e1d287f0832b0d2c1b14189840e06220c3c0ef05b5049604c80ad024a0662083c187010617e40ca810502ea041c39441958f4221b20c3c5e7030e14440c9c5fb009a02a4099809d065e011c2a941878756179c0c380dd0d02148407085f510be0584010847d070a0b741b685eb03a209bc3ac852e830f179c28885fa828f051c0ca4181813a154a076c17501d901de04e819a8067026404e815f065e154c0198047068a018c140807681db041439440a7882603b40344007814e001a056c0ad000d02a6054800682fb0bdc003417785e2001a020c041000d011e02380068097012c003417585f6001a04dc09b000d026604c8006813b02740034029897200a20b3c4bb0051055e25f802882a70c84014414f862600a20a4c323005104ae1a98028823f10ac014406980d200a207bc2bb005103c6240802881cf047c02f40d583461cb2065c2eb09e903261d4871c815f0b140d2409f852603c2049c1b1012501ee0b7834c80e30d740954015859e0052030c3f30651016e25284a3047a01c2024c6990051010e18d8028805b03842e4401f8546001600f8005005a0ccc06483310486010c0c3819d01ee087427084eb102e020443d875904720762021c0d3098e03dc0ce8634805b004c0168005800a001a016c00705ba0a84187805b0196022a009c0130292010a009c1490b1e007c003808b027600a4009832f0536018408b859b008e012443c80af013e00f403182dd05fa00b41988247049609bc31882c30561007e0038149060e007c2c78043027600a4030c0130995010e2c78007065e004c14d81170b36011c0a980ae803f039c0a480070086007c0458061000b15ec3d6801305ba045c0024061829e001c030805b05ba0c5c263862904b501860a783a3019601ec13582a1062d007e0738007061a007c181400584ee0012021c3070086022c34383028087034c0c5814f01aa037406f800700c218a412e87d309560c1c148830908ca12441e483d10bae0aec260835302ae16240098005108a010c3104157851a0cf4133877e82a7011c43c80a700c6058c04f827d0d59052617387ad09360b8442e8745091209040a4832506c207c417387ad03ca0ea4388826f03561c5407b414985ce0b8442e8745038206bc0d680c902920792097c1f9025d045e08b8194822b05bc143811482a3047416340bf863a00a2044c089012306a404840898c2617d404480bf00520544154819f033a20fc288821d0cca054c1c481b3082a150a0a8c3a107121a8a09cc04d000e04e4253413d800e04e60f1823d1086188204bc2df012d02460488006826f21140034133815e001a04ac28302f900de01b80948257180433f86708233013c32a410585e6001a080c2cb000d03d602f863081df027c00340db869e21c2062c11907b5017e186805f05de129a02fc05f07e6128c236838a80bf017c0148315006a148c28f408989a217d2043c3930742170a038c49305de097a02fc08900be0bd4043405f81b60c34044805f0022002400786370392072c0628307063a0c8424280ef0942119c03882630ace0e22038c27f086201c2077c05f01b603ba062c05f01b6124c12f80c481df124c12f40c5861a031206dc30d06360bbc062c687094102ae0088009001e18dc3bf81cb04d9))) (q (q (ReplayFast.packedGroup 6 0x8c0e4811d001d001e00380f589e60462003c0f505ae212406c8006824f00340d880e081eb0a5c15a8021026e023410540e782d6049c09a80410099038607a8085849e04d203ac08501c21e8a016c02d01150166045826100b1000e0738002802f005c03a4045808a000a013c027000505660b0800282a30cf4001414b86d2000a0a4c14b0005005600a8002828f0cd40014103802e040a0a2c7270005050e00b838c827b0e4400141398aaa000a098c2730005049e2418002804300840014125870a000a091c2110005046e1db8002822f0e04001400d801a000a08ac85f0005042e1ad8002820f0ae4001407b80f6000a082c32b00050306060800281f3042c00140f583fa000a071c6cb00050386114800281bf0dac00140c9877a000a053c1df0005026e00b80e28127005c1f74089802e0762042c1ff000501de1b3800280b70dbc001404f86aa000a01ac2cf000500b61df8002805711f4001402383b6000a00dc3c10005005e1ae800380460214016800301c2005a001c05b0006021401183a309a2046c03b85e70b660c4402785f1003617ac0ad803b046a0b0c0f9802b056a0c6410c804704ea00d203bc11b00ee16d43a6857a80ef000c04280230746025c40b80a70a120d24246829f0f79016e016858f005a000c26885fb0e9a046c2e4402d805a008a026c46d06a2041a011c11b0006016c268804d0b66008c35382d08047016c011808480b7013400184d103250136026805b00c30dec045405b80060134268808507ca1bbc16e8088809b016c2e4804d0191016e3a680ca80a703d43174039815204cc04e80470af900c609980a9008e0602016c4f30005005e00184d1002e015c2d9401780061344353808b002e00c41ee81bb005900c604283a5013500b62fd84a7025a04740764017802e0c541888002802f000c02784d1005a005c0c68061022a19540158630805b000c26886a7037a02141c98347000613442fd85eb061a00ec1e1803108260de4072811080070214016805b000606a416880390ece024a016c05b010a014c2c7874d0059014e04280e100a6016c037857480a7016c3a6807701be04140ba80530efd037e3a680c981f2129c09b811680ef016c3a680f908ce11b403b814702cd01de18a805a802f005c2f54071830601da02dc05b00e1027e07b8297029207cc15e409b83aa027c3e382e5024501fe04d80a880e301c403f808b061a03bc25380ed023e093203fc003010a01c403f8124814f037c40b84ff0a120b94064407f8af203f42f3801b0bd60cbc0538553008e05fc13a872901da01fa053c18300ee029a064c1d70f8d006e1d181d5013e032406f88170e5e142426a801a807f0cbc2cd8183007e02ea00bc0170be1049608d805b0b65045e0f1812481f3128c11684a481df128c25281050d0902ae0a78150814f03b4061407f81de02b2038c08300b7001400140338026020a001c033000606ec0f0815301e6119c02d40338066000c037c16b0375015e18a808a80670214019802c80a703dc0a781668067000c04281bb0362008c045400380de0214019800300be022c02b83a300a601343a485f280af013409980a9065e011c04e854e80ab104c0144003810a02ac019806f0005014e14883a30c5219e440b821d02b203ec1b0850906be014c3ac40038006032c2bd81dc80a70b3423240038006195407e80550116015c31883a500a5015e162807e80a7029c0b2837500a60cda02ac61f0552205c0ce819f043a01940ac80bb036611cc378816708261fda001c0230116000c1c983a500aa01c40e3819100ae014c13140038046000a05dc0f9022e018a001c08b10361c7c09383dd07d602ec02a8131040217fc00141318c16000a093c5f30a1d048607c811702be018c02082810e95008e1f283a30be6008a037c0bf01e203ca019c0330bf6013403784a708d604841eb405580d20dd2019c085006615e42fc85e700aa075425a82ff03aa066a019c0ab034617ac24980b1006602a2092c23d0efd02ae055811b0ae9032e151858e815702ac08d85c9009a129c252823d03c611ac090877e8157021408d80cb058a01fc304812480ff09fc0b6834302a6010c0be807f0156047c1ca41258b6a143a065c11b0b6a02142dc81d5019612d409183e3044216d440b412383aa0e940ca411b81c20212061c0f9022e030c0994085824600140424109800e065c12980470a960bf201fc0410266001c077809d05fa04c401f811b045d02261688087824a0782042c0870cce0cbc0848085011104260548133013a0422042c17702fa1884112811d0a92066402380990109048e2fa80870cce06ec0b580898112170a07dc2a90366067407d4087810e17d400281388243010c0c3411381de02b40938198816f0afc05f81a0810f04f409c85890e9a162404388190946119c23481130352170c35186650792184c0908413004a053c0748097016e0c9a090c5c30cca0f6c0a2812103ee048c0f483c703ce07cc107877b0ca104860a68166810f20642c484a308ce06a40308087037a170c012841300ba059a043c38f010e04840bc8752822706b40d2410d882600940344109808e1522083c1970132018a07cc099032d030e0208062811f02d405081f4807f00fc1288134811b011c09940758b9218c433383c10042023403a86550b1e) (ReplayFast.packedGroup 6 0x3416e817d02ee1d643d68009001e0404038859a801f001c00884e50e3e1fd4110801d0a2e003c044400181fe000200ac0790001004e2a1800080230e64000400f83d60002006c00b065e0234007800d0b35003e0008003011a001c197829109ca1c7c0638465018611dc2368183039206fc15480df04aa006c299400b800e002c32a860b09ca1c7c3fa822109d6132406980808017002c0018005000e014416080bf01e21d74197801102fa05dc0078009808e04f40044011801603c43ae832f011a003e01181cb0565000e0088003001e0452008c003010500360c180c2800f02bc010832f001a004404580350026005c0038015002200ac2da853105ba0232003c0350192001a00bc53b0392038c08681668027134400180b1006100460018032801b022c01a802d02de0414006801101ae01ea008c00b000200bc00c812f0221003600180050bce07942fd400b8002004400f8013019615ec005800d07321c7c3fa84e5003a005c0f58585018e141407880bf01a601541bc401d8002036c28240178196139438f857b0fea088428b8505011203443a282dd007100360008011003e004c065857b0116005c29882e305d600342ba80dd0a0a122424c8143004900360b7800c802f002c01a827f002e032422a817702fa047c31b4017806a09fc0a4833f02a6058a008c0030af1002e18880038002000c3688011002e00740488029087a01bc0058027017e03c416082b3105214ac23a846b052e028c03b83d30141009e00b8045000218c404a85c90caa104c07580268053005c02980290056000407580250826009c050865500be194a015c08b00be172200ac00101d600942098157008602fc0a98015005618bc013865280570e54142827b00c600dc013802b090900de131802b809e0312013c0010dc2118c0ae8156802300440488001004e106c07e81470129009e0a383150ce1004600886d1028e015c14a80010732106c00b84870e9a16e40f586c3073606141be40118006015c36880110e9a16fa008c147052a10f400b81a905a205c401d81e08007051c0008057087a000c00b81a9004e1d34005802b0122000404a85c9083a0044000402b80020e6400b81a90b72009441c867d083a02e426680650ed202ec02683dd08ee01da013c057000606a4013803704de00042ba839d002303ac41c867d06820042013c1730b1d000e001802b007a06a408a82dd007e00041cc841b004d00fe0008017029a1d342dc403d8002000c08a82dd0056106c1cc81a9006e009e1378711089201b40138000806f005c2bf402b8042000e00080030836041c048874d0129000e0838001002e00a41c180610b9200040d4805d05ba000a014c001002e0634045802d02f2041401a810f049e04ba013c14d00d60354273400d811600b40064017828e005a010c02b01dd005e00081070352009c048861f0b92025433e8839027e02e400b8671029a0a2c0d34017882600d40d880c908ad004605c84cc800f029c02d4001800e0114000400d806a0382000c0070002004401f818f002e003402c808b0042187c2fd86310b92055415481b301f603740ce819f082a1bc4397844906e614e41e58092804300340458059004201cc3c885110f2618a40cf81c3038217fc20a86f1040500862d985b50b7218a4272871f0079005e020808b002e187c2fd858f0b9203340aa82c5006e03ec1ee80bb08da049200bc0410116005c0918021016e00a416285110c1606dc0e240298af6144200bc041011607ec2d985b5005100360068016808301a401a818880230004008803f800e024406c8003027a040201dc2c1063e0502011c299065e0732008c4d100e5000e06c81328003001c00180230022000200bc0f7004201a40474001826200040208177020201d40554001802e042c04580fd00760ea4272871f000200fa020c021011a030c23680c0807f18a401e4001838600040e0809b040a1364280403d8fea0ea41548325033e14fc26e83ed084e029201dc5eb0bfe00a631484e50e3e1fd405e82210a0a147427580d303de1fa4040402380060044085813b0bf6005e05882d102be0264056824f0252052a008c007000606a40b5808500460b4403a4003800e005c0988021000600ec162832f024211b40c181390a31000e19780030b1e07ec098857b0b0a1c7c008808b007213943fa82dd06fe1d642898088800703dc01080bf03e6000c1b24017802e134405883870061005e0fd81a901fa039c0b5803501160b4400b402382ee044a008c0f7004201a405a81e900921fa2003c007002200140a88072802300cc003c147012e001c04880110c6203a4338826f01ee008c198830701e50046008812300520cbc08482d7013a0bf407c859a80470b740468022805302a4099803d00960104014814f025601fc3d14023810e00fa008c1230042046c1dd8117029e03940c5807d013e01d4008802300b501fe03f8062805303dc01440e980d2003401a81b108ad025e0b9874d0b1d003e0a280ec800f001c0ac80070056128a003c007002620ea003c007023203d4003800f012218c404285c9075e187c06c81270ce2025c03580e9023a08dc3cb87df098a0f2c081411d85fa1e8c04680ad065e0274118411987ba1a3c03a41078122163a042c16b010a052a007c32f023605ac0a58107025a)) (q (ReplayFast.packedGroup 1 0x1e4c05980010c3e20fc27b80cf00ce004a000c007002214440008014801b001c00485c90b6a13943fa850501a20234057853a8013000c002800b065e) (ReplayFast.packedGroup 0 0x51c004800b000217242da800d001e0b743ac40018006001c00880050f22)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479316 : (runProg 6 (evenMask 217) (s2479316,get4 s2479316 0) p2479316).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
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
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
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
  intro h3 h14 h22 h26 h27 h28 h30 h42 h44 h58 h60 h64 h80 h90 h93 h94 h95 h106 h125 h128 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u60 (R u57 (R u27 Z3003 27) 57) 60)
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have u211 := (R u212 Z3335 212)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have u18 := (R (R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58) u154 154)
  have u10 := (R (R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58) u154 154)
  have u2 := (R u18 (R u10 (R u1 Z43 1) 10) 18)
  have u74 := (R u10 Z440 10)
  have u9 := (R u42 (R u26 (R u10 Z450 10) 26) 42)
  have u12 := (R u42 (R u26 (R u10 Z456 10) 26) 42)
  have u82 := (R u18 Z864 18)
  have good : Claims4 f s2479316 := ⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R Z1839 u44 44) u164 164),Z2792,Z4080⟩,⟨(R (R (R Z515 u3 3) u9 9) u12 12),Z2055,(R u121 Z3037 121),(R (R (R Z515 u3 3) u9 9) u12 12)⟩,⟨(R u18 Z982 18),(R Z2378 u106 106),Z3495,(R u18 Z982 18)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z2639,(R Z3949 u12 12),(R u121 (R u93 Z1279 93) 121)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u37 Z1880 37),Z2824,Z4100⟩,⟨(R u93 Z637 93),(R u42 (R u10 Z2135 10) 42),(R (R Z3205 u125 125) u128 128),(R u93 Z637 93)⟩,⟨(R u93 Z1067 93),Z2418,Z3651,(R u93 Z1067 93)⟩,⟨(R u27 Z1560 27),(R u60 Z2656 60),(R Z3970 u14 14),(R u27 Z1560 27)⟩⟩,⟨⟨Z287,(R u37 Z1911 37),Z2863,Z4122⟩,⟨(R u71 Z742 71),Z2256,(R (R Z3263 u95 95) u125 125),(R u71 Z742 71)⟩,⟨(R u7 Z1149 7),(R (R Z2486 u80 80) u128 128),Z3821,(R u7 Z1149 7)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z2689,Z3992,(R u37 (R u1 Z1666 1) 37)⟩⟩,⟨⟨(R u71 Z332 71),(R u101 (R u71 Z1988 71) 101),(R u57 Z2924 57),Z4152⟩,⟨(R u26 (R u18 Z879 18) 26),Z2332,Z3385,(R u26 (R u18 Z879 18) 26)⟩,⟨Z1210,(R u18 Z2560 18),Z3919,Z1210⟩,⟨Z1757,Z2755,(R Z4013 u22 22),Z1757⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z1844 u44 44) u164 164),Z2796,Z4084⟩,⟨(R Z545 u91 91),Z2059,(R u57 Z3110 57),(R Z545 u91 91)⟩,⟨Z1004,Z2383,Z3545,Z1004⟩,⟨(R (R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59) u155 155),Z2644,(R Z3954 u12 12),(R (R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R (R (R Z162 u2 2) u3 3) u12 12),(R u101 Z1891 101),Z2833,Z4104⟩,⟨(R (R (R Z701 u74 74) u80 80) u94 94),Z2188,(R (R Z3209 u94 94) u125 125),(R (R (R Z701 u74 74) u80 80) u94 94)⟩,⟨Z1118,Z2432,Z3668,Z1118⟩,⟨Z1606,(R u60 Z2664 60),(R Z3975 u14 14),Z1606⟩⟩,⟨⟨Z291,(R u101 Z1934 101),(R (R Z2884 u64 64) u184 184),Z4128⟩,⟨Z768,Z2276,Z3321,Z768⟩,⟨(R u71 Z1174 71),(R u57 Z2493 57),Z3854,(R u71 Z1174 71)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z2700,Z3997,(R u101 (R u65 Z1692 65) 101)⟩⟩,⟨⟨(R u7 Z340 7),Z2011,(R u121 Z2932 121),Z4157⟩,⟨(R u27 Z922 27),Z2343,Z3424,(R u27 Z922 27)⟩,⟨Z1217,(R Z2590 u82 82),Z3928,Z1217⟩,⟨Z1765,Z2767,Z4066,Z1765⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1856,Z2802,Z4090⟩,⟨(R (R Z595 u74 74) u80 80),(R u57 (R u42 Z2067 42) 57),(R Z3129 u29 29),(R (R Z595 u74 74) u80 80)⟩,⟨(R Z1019 u82 82),Z2392,Z3613,(R Z1019 u82 82)⟩,⟨(R (R (R Z1444 u90 90) u91 91) u124 124),Z2648,(R Z3959 u12 12),(R (R (R Z1444 u90 90) u91 91) u124 124)⟩⟩,⟨⟨Z182,(R u101 Z1899 101),Z2841,Z4112⟩,⟨(R u7 Z710 7),Z2214,(R (R (R Z3232 u59 59) u64 64) u191 191),(R u7 Z710 7)⟩,⟨(R Z1126 u94 94),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3752,(R Z1126 u94 94)⟩,⟨(R (R (R Z1631 u28 28) u64 64) u160 160),Z2674,(R Z3980 u22 22),(R (R (R Z1631 u28 28) u64 64) u160 160)⟩⟩,⟨⟨(R u7 Z305 7),(R u101 Z1939 101),Z2889,Z4141⟩,⟨Z811,(R Z2299 u173 173),Z3327,Z811⟩,⟨Z1191,Z2511,(R Z3896 u12 12),Z1191⟩,⟨Z1712,(R u37 Z2714 37),(R Z4004 u22 22),Z1712⟩⟩,⟨⟨(R u7 Z344 7),Z2029,(R u121 Z2937 121),Z4163⟩,⟨(R u27 Z935 27),Z2359,Z3443,(R u27 Z935 27)⟩,⟨Z1222,Z2594,Z3938,Z1222⟩,⟨(R Z1791 u3 3),Z2780,Z4071,(R Z1791 u3 3)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1868,Z2810,Z4094⟩,⟨(R u93 Z628 93),(R u121 Z2106 121),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),(R u93 Z628 93)⟩,⟨Z1053,Z2409,Z3641,Z1053⟩,⟨(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125),(R u60 Z2652 60),(R Z3966 u14 14),(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125)⟩⟩,⟨⟨Z186,(R u37 Z1906 37),Z2855,Z4118⟩,⟨(R u7 Z722 7),Z2220,(R (R Z3258 u125 125) u128 128),(R u7 Z722 7)⟩,⟨(R u7 Z1137 7),Z2462,Z3810,(R u7 Z1137 7)⟩,⟨(R (R (R (R Z1655 u80 80) u94 94) u95 95) u128 128),Z2680,Z3987,(R (R (R (R Z1655 u80 80) u94 94) u95 95) u128 128)⟩⟩,⟨⟨(R u7 Z316 7),(R u37 (R u7 Z1962 7) 37),(R Z2909 u128 128),Z4147⟩,⟨(R u65 Z849 65),(R u101 Z2317 101),Z3357,(R u65 Z849 65)⟩,⟨Z1202,(R u121 Z2529 121),Z3910,Z1202⟩,⟨(R Z1735 u2 2),(R u101 Z2742 101),(R Z4009 u22 22),(R Z1735 u2 2)⟩⟩,⟨⟨(R u65 Z424 65),Z2049,(R u121 Z2944 121),(R u65 Z424 65)⟩,⟨(R Z964 u91 91),Z2371,Z3475,(R Z964 u91 91)⟩,⟨Z1226,(R (R Z2616 u59 59) u179 179),(R Z3945 u12 12),Z1226⟩,⟨Z1817,Z2786,Z4075,Z1817⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9),(R Z1841 u164 164),Z2793,Z4081⟩,⟨Z520,Z2056,(R u121 Z3039 121),Z520⟩,⟨(R (R Z995 u28 28) u148 148),(R Z2380 u106 106),Z3500,(R (R Z995 u28 28) u148 148)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z2641,(R Z3950 u12 12),(R u121 (R u93 Z1280 93) 121)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u37 (R Z1888 u5 5) 37),Z2829,Z4101⟩,⟨(R Z647 u69 69),(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),(R (R (R Z3206 u94 94) u125 125) u128 128),(R Z647 u69 69)⟩,⟨(R Z1072 u69 69),Z2420,Z3661,(R Z1072 u69 69)⟩,⟨(R u27 Z1571 27),(R u60 Z2658 60),(R Z3972 u14 14),(R u27 Z1571 27)⟩⟩,⟨⟨Z288,(R u37 Z1913 37),(R (R Z2880 u64 64) u184 184),Z4123⟩,⟨(R u71 Z746 71),Z2258,Z3317,(R u71 Z746 71)⟩,⟨(R u71 Z1161 71),(R (R Z2487 u80 80) u128 128),Z3823,(R u71 Z1161 71)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z2692,Z3993,(R u37 (R u1 Z1672 1) 37)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u101 (R u71 Z1997 71) 101),(R u57 Z2926 57),Z4153⟩,⟨(R (R u18 (R Z887 u2 2) 18) u22 22),(R u42 Z2335 42),Z3386,(R (R u18 (R Z887 u2 2) 18) u22 22)⟩,⟨Z1212,(R (R Z2562 u58 58) u178 178),Z3920,Z1212⟩,⟨(R Z1759 u106 106),Z2758,(R Z4015 u22 22),(R Z1759 u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1845,Z2797,Z4087⟩,⟨Z592,Z2060,(R u57 Z3111 57),Z592⟩,⟨Z1014,Z2385,Z3551,Z1014⟩,⟨(R (R (R (R u27 (R Z1365 u25 25) 27) u28 28) u59 59) u155 155),Z2645,(R Z3955 u12 12),(R (R (R (R u27 (R Z1365 u25 25) 27) u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R (R (R Z163 u2 2) u3 3) u12 12),(R u101 Z1895 101),Z2834,Z4108⟩,⟨(R (R Z702 u80 80) u94 94),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3211,(R (R Z702 u80 80) u94 94)⟩,⟨(R (R Z1123 u82 82) u94 94),Z2435,Z3670,(R (R Z1123 u82 82) u94 94)⟩,⟨Z1614,(R u60 Z2665 60),(R Z3976 u14 14),Z1614⟩⟩,⟨⟨Z293,(R u101 Z1936 101),(R (R Z2885 u64 64) u184 184),Z4129⟩,⟨Z778,(R u37 Z2278 37),Z3322,Z778⟩,⟨Z1182,(R u57 Z2497 57),Z3866,Z1182⟩,⟨(R u101 (R u65 Z1698 65) 101),(R u37 Z2703 37),Z3998,(R u101 (R u65 Z1698 65) 101)⟩⟩,⟨⟨(R u7 Z341 7),Z2025,(R u121 Z2933 121),Z4158⟩,⟨(R u27 Z926 27),(R u42 Z2346 42),Z3425,(R u27 Z926 27)⟩,⟨Z1219,(R Z2591 u82 82),Z3930,Z1219⟩,⟨Z1773,Z2770,Z4067,Z1773⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1865,Z2806,Z4091⟩,⟨(R Z596 u74 74),(R u57 (R u42 Z2070 42) 57),Z3158,(R Z596 u74 74)⟩,⟨(R Z1020 u82 82),Z2401,Z3632,(R Z1020 u82 82)⟩,⟨(R u93 Z1490 93),(R u60 Z2649 60),(R Z3960 u14 14),(R u93 Z1490 93)⟩⟩,⟨⟨Z183,(R u101 Z1901 101),Z2843,Z4113⟩,⟨(R u7 Z713 7),Z2217,(R (R (R Z3233 u59 59) u64 64) u191 191),(R u7 Z713 7)⟩,⟨(R (R Z1127 u82 82) u94 94),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3756,(R (R Z1127 u82 82) u94 94)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2676,Z3984,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩⟩,⟨⟨(R u7 Z306 7),(R u101 Z1940 101),Z2892,Z4143⟩,⟨(R u18 (R u1 Z814 1) 18),(R u101 Z2304 101),Z3328,(R u18 (R u1 Z814 1) 18)⟩,⟨Z1199,(R u121 Z2516 121),(R Z3898 u14 14),Z1199⟩,⟨(R u42 Z1723 42),(R u101 Z2729 101),(R Z4005 u22 22),(R u42 Z1723 42)⟩⟩,⟨⟨(R u71 Z364 71),Z2030,(R u121 Z2938 121),Z4164⟩,⟨(R Z940 u3 3),Z2365,Z3469,(R Z940 u3 3)⟩,⟨Z1223,Z2606,(R (R Z3939 u12 12) u14 14),Z1223⟩,⟨Z1799,Z2781,Z4072,Z1799⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z1869,Z2811,Z4095⟩,⟨Z629,(R u121 Z2109 121),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),Z629⟩,⟨(R u93 Z1054 93),Z2411,Z3644,(R u93 Z1054 93)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z2653,(R Z3967 u14 14),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩⟩,⟨⟨Z187,(R u37 Z1907 37),Z2856,Z4119⟩,⟨(R u7 Z723 7),Z2221,(R (R (R Z3259 u95 95) u125 125) u128 128),(R u7 Z723 7)⟩,⟨(R u7 Z1139 7),Z2472,Z3811,(R u7 Z1139 7)⟩,⟨(R (R (R (R Z1656 u80 80) u94 94) u95 95) u128 128),Z2683,Z3988,(R (R (R (R Z1656 u80 80) u94 94) u95 95) u128 128)⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R u37 (R u7 Z1971 7) 37),(R Z2910 u128 128),Z4148⟩,⟨(R Z859 u82 82),(R Z2325 u125 125),Z3359,(R Z859 u82 82)⟩,⟨(R Z1203 u22 22),(R u121 Z2532 121),Z3913,(R Z1203 u22 22)⟩,⟨Z1750,(R Z2748 u125 125),(R Z4010 u22 22),Z1750⟩⟩,⟨⟨(R Z436 u74 74),Z2051,(R (R u121 Z2945 121) u125 125),(R Z436 u74 74)⟩,⟨(R Z969 u91 91),Z2375,Z3488,(R Z969 u91 91)⟩,⟨Z1227,(R (R Z2618 u59 59) u179 179),(R Z3946 u12 12),Z1227⟩,⟨Z1818,Z2788,Z4077,Z1818⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z1842 u44 44) u164 164),Z2794,Z4082⟩,⟨Z523,Z2057,(R (R Z3050 u91 91) u124 124),Z523⟩,⟨Z1001,(R Z2381 u106 106),Z3505,Z1001⟩,⟨(R u27 Z1358 27),Z2642,(R Z3952 u12 12),(R u27 Z1358 27)⟩⟩,⟨⟨Z141,(R u101 Z1889 101),Z2830,Z4102⟩,⟨Z687,Z2170,(R (R (R Z3207 u94 94) u125 125) u128 128),Z687⟩,⟨Z1105,Z2427,Z3663,Z1105⟩,⟨(R u27 Z1572 27),(R u60 Z2661 60),(R Z3973 u14 14),(R u27 Z1572 27)⟩⟩,⟨⟨Z289,(R u101 Z1932 101),(R (R Z2881 u64 64) u184 184),Z4124⟩,⟨(R u71 Z749 71),Z2267,Z3318,(R u71 Z749 71)⟩,⟨(R u71 Z1167 71),Z2488,Z3824,(R u71 Z1167 71)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z2698 u124 124),Z3994,(R u37 (R u1 Z1677 1) 37)⟩⟩,⟨⟨Z334,(R u101 (R u71 Z1999 71) 101),(R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u185 185),Z4154⟩,⟨Z917,(R u42 Z2340 42),Z3388,Z917⟩,⟨Z1213,Z2588,Z3924,Z1213⟩,⟨(R Z1760 u106 106),Z2764,(R Z4016 u22 22),(R Z1760 u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1852,Z2798,Z4088⟩,⟨(R (R Z593 u74 74) u80 80),Z2061,(R u57 Z3116 57),(R (R Z593 u74 74) u80 80)⟩,⟨(R Z1017 u82 82),Z2388,Z3609,(R Z1017 u82 82)⟩,⟨Z1437,Z2646,(R Z3956 u12 12),Z1437⟩⟩,⟨⟨Z178,(R u101 Z1896 101),Z2837,Z4109⟩,⟨(R (R Z703 u74 74) u94 94),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3226,(R (R Z703 u74 74) u94 94)⟩,⟨(R (R Z1124 u82 82) u94 94),Z2444,Z3696,(R (R Z1124 u82 82) u94 94)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2666,(R Z3978 u14 14),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩⟩,⟨⟨(R Z296 u69 69),(R u101 Z1937 101),Z2886,Z4130⟩,⟨(R (R Z779 u12 12) u14 14),(R u37 Z2284 37),Z3323,(R (R Z779 u12 12) u14 14)⟩,⟨Z1187,(R u57 Z2499 57),Z3868,Z1187⟩,⟨(R u101 (R u65 Z1703 65) 101),(R u37 Z2706 37),(R Z4002 u22 22),(R u101 (R u65 Z1703 65) 101)⟩⟩,⟨⟨(R u7 Z342 7),Z2026,(R u121 Z2934 121),Z4160⟩,⟨(R u27 Z928 27),(R Z2353 u14 14),Z3427,(R u27 Z928 27)⟩,⟨Z1220,(R Z2592 u82 82),Z3932,Z1220⟩,⟨(R Z1787 u3 3),(R Z2776 u22 22),Z4068,(R Z1787 u3 3)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1866,Z2807,Z4092⟩,⟨(R (R Z598 u74 74) u80 80),(R u57 Z2076 57),Z3166,(R (R Z598 u74 74) u80 80)⟩,⟨(R Z1022 u82 82),Z2404,Z3633,(R Z1022 u82 82)⟩,⟨(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125),Z2650,(R (R Z3961 u14 14) u22 22),(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125)⟩⟩,⟨⟨Z184,(R u101 (R Z1904 u69 69) 101),Z2847,Z4116⟩,⟨(R u7 Z714 7),Z2218,(R (R (R Z3234 u59 59) u64 64) u191 191),(R u7 Z714 7)⟩,⟨(R (R Z1128 u82 82) u94 94),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3757,(R (R Z1128 u82 82) u94 94)⟩,⟨(R (R (R Z1653 u80 80) u94 94) u95 95),Z2677,Z3985,(R (R (R Z1653 u80 80) u94 94) u95 95)⟩⟩,⟨⟨(R u7 Z314 7),(R u101 Z1941 101),(R Z2906 u128 128),Z4145⟩,⟨(R u18 (R u1 Z821 1) 18),(R u101 Z2307 101),Z3351,(R u18 (R u1 Z821 1) 18)⟩,⟨Z1200,(R u121 Z2519 121),Z3900,Z1200⟩,⟨(R u42 Z1726 42),(R u101 Z2732 101),(R Z4006 u22 22),(R u42 Z1726 42)⟩⟩,⟨⟨(R u71 Z370 71),Z2031,(R u121 Z2942 121),Z4167⟩,⟨Z947,Z2369,Z3470,Z947⟩,⟨Z1224,Z2613,(R Z3940 u12 12),Z1224⟩,⟨Z1813,Z2783,Z4073,Z1813⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u37 Z1873 37),Z2813,Z4096⟩,⟨(R u93 Z631 93),(R u42 (R u10 Z2124 10) 42),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),(R u93 Z631 93)⟩,⟨(R u93 Z1058 93),Z2414,Z3645,(R u93 Z1058 93)⟩,⟨(R u27 Z1558 27),Z2654,(R Z3968 u14 14),(R u27 Z1558 27)⟩⟩,⟨⟨Z284,(R u37 Z1908 37),Z2859,Z4120⟩,⟨(R u7 Z725 7),Z2222,(R (R (R Z3260 u95 95) u125 125) u128 128),(R u7 Z725 7)⟩,⟨(R u7 Z1146 7),(R (R Z2484 u80 80) u128 128),Z3816,(R u7 Z1146 7)⟩,⟨(R (R (R Z1657 u80 80) u95 95) u128 128),Z2685,Z3989,(R (R (R Z1657 u80 80) u95 95) u128 128)⟩⟩,⟨⟨(R u71 Z322 71),(R u37 (R u7 Z1973 7) 37),(R Z2911 u128 128),Z4149⟩,⟨(R u26 (R u18 Z866 18) 26),Z2329,Z3382,(R u26 (R u18 Z866 18) 26)⟩,⟨(R Z1205 u22 22),Z2541,Z3914,(R Z1205 u22 22)⟩,⟨Z1751,Z2753,(R Z4011 u22 22),Z1751⟩⟩,⟨⟨Z493,Z2053,(R u121 Z2977 121),Z493⟩,⟨Z970,(R Z2376 u106 106),Z3491,Z970⟩,⟨Z1228,(R (R Z2619 u59 59) u179 179),(R Z3947 u12 12),Z1228⟩,⟨Z1819,Z2790,Z4078,Z1819⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z1843 u44 44) u164 164),Z2795,Z4083⟩,⟨Z526,Z2058,(R u57 Z3106 57),Z526⟩,⟨Z1003,Z2382,Z3506,Z1003⟩,⟨(R (R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59) u155 155),Z2643,(R Z3953 u12 12),(R (R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z160,(R u101 Z1890 101),Z2832,Z4103⟩,⟨(R (R (R Z699 u74 74) u80 80) u94 94),Z2185,(R (R (R Z3208 u94 94) u125 125) u128 128),(R (R (R Z699 u74 74) u80 80) u94 94)⟩,⟨Z1112,Z2430,Z3665,Z1112⟩,⟨(R Z1577 u29 29),(R u60 Z2662 60),(R Z3974 u14 14),(R Z1577 u29 29)⟩⟩,⟨⟨Z290,(R u101 Z1933 101),(R (R Z2883 u64 64) u184 184),Z4125⟩,⟨(R (R Z754 u80 80) u95 95),(R (R Z2270 u106 106) u124 124),Z3319,(R (R Z754 u80 80) u95 95)⟩,⟨(R u71 Z1171 71),(R u57 Z2490 57),Z3825,(R u71 Z1171 71)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z2699 u124 124),Z3995,(R u37 (R u1 Z1678 1) 37)⟩⟩,⟨⟨(R u7 Z339 7),(R u101 (R u71 Z2000 71) 101),(R u121 Z2930 121),Z4156⟩,⟨(R u27 Z919 27),(R u42 Z2341 42),Z3390,(R u27 Z919 27)⟩,⟨Z1215,(R Z2589 u82 82),Z3926,Z1215⟩,⟨(R Z1763 u106 106),Z2765,Z4065,(R Z1763 u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1854,Z2799,Z4089⟩,⟨(R (R Z594 u74 74) u80 80),Z2064,(R u57 Z3117 57),(R (R Z594 u74 74) u80 80)⟩,⟨(R Z1018 u82 82),Z2389,Z3610,(R Z1018 u82 82)⟩,⟨(R (R (R Z1442 u90 90) u91 91) u124 124),Z2647,(R Z3958 u12 12),(R (R (R Z1442 u90 90) u91 91) u124 124)⟩⟩,⟨⟨Z181,(R u101 Z1898 101),Z2839,Z4110⟩,⟨(R (R (R Z704 u74 74) u80 80) u94 94),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3231,(R (R (R Z704 u74 74) u80 80) u94 94)⟩,⟨(R Z1125 u82 82),Z2450,Z3743,(R Z1125 u82 82)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u60 Z2667 60),(R Z3979 u14 14),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩⟩,⟨⟨(R u7 Z304 7),(R u101 Z1938 101),Z2888,Z4131⟩,⟨(R (R Z780 u12 12) u14 14),(R u37 Z2290 37),Z3325,(R (R Z780 u12 12) u14 14)⟩,⟨Z1189,(R u57 Z2503 57),Z3870,Z1189⟩,⟨(R u101 (R u65 Z1704 65) 101),(R u37 Z2712 37),(R Z4003 u22 22),(R u101 (R u65 Z1704 65) 101)⟩⟩,⟨⟨(R u7 Z343 7),Z2028,(R u121 Z2936 121),Z4161⟩,⟨(R u27 Z932 27),Z2358,Z3430,(R u27 Z932 27)⟩,⟨Z1221,(R Z2593 u82 82),Z3936,Z1221⟩,⟨(R Z1788 u3 3),(R Z2778 u22 22),Z4069,(R Z1788 u3 3)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1867,Z2808,Z4093⟩,⟨(R (R (R (R Z620 u5 5) u9 9) u14 14) u29 29),(R u121 Z2102 121),(R (R (R Z3179 u58 58) u64 64) u190 190),(R (R (R (R Z620 u5 5) u9 9) u14 14) u29 29)⟩,⟨(R u93 Z1051 93),Z2406,Z3635,(R u93 Z1051 93)⟩,⟨(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125),Z2651,(R Z3965 u14 14),(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125)⟩⟩,⟨⟨Z185,Z1905,Z2850,Z4117⟩,⟨(R u7 Z716 7),Z2219,(R (R (R Z3236 u59 59) u64 64) u191 191),(R u7 Z716 7)⟩,⟨(R u7 Z1135 7),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3767,(R u7 Z1135 7)⟩,⟨(R (R (R Z1654 u94 94) u95 95) u128 128),Z2679,Z3986,(R (R (R Z1654 u94 94) u95 95) u128 128)⟩⟩,⟨⟨(R u7 Z315 7),Z1958,(R Z2907 u128 128),Z4146⟩,⟨(R u1 Z827 1),(R u101 Z2311 101),Z3352,(R u1 Z827 1)⟩,⟨Z1201,(R u121 Z2525 121),(R Z3902 u22 22),Z1201⟩,⟨(R u42 Z1729 42),(R u101 Z2736 101),(R Z4007 u22 22),(R u42 Z1729 42)⟩⟩,⟨⟨(R Z386 u80 80),Z2033,(R u121 Z2943 121),(R Z386 u80 80)⟩,⟨Z950,Z2370,Z3471,Z950⟩,⟨Z1225,(R (R Z2615 u59 59) u179 179),(R (R Z3941 u12 12) u22 22),Z1225⟩,⟨Z1814,Z2784,Z4074,Z1814⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u37 Z1879 37),Z2815,Z4099⟩,⟨(R u93 Z635 93),(R u42 (R u10 Z2126 10) 42),Z3201,(R u93 Z635 93)⟩,⟨(R u93 Z1064 93),Z2415,Z3647,(R u93 Z1064 93)⟩,⟨(R u27 Z1559 27),(R u60 Z2655 60),(R Z3969 u14 14),(R u27 Z1559 27)⟩⟩,⟨⟨Z285,(R u37 Z1910 37),Z2862,Z4121⟩,⟨(R Z728 u143 143),Z2254,(R (R (R Z3261 u95 95) u125 125) u128 128),(R Z728 u143 143)⟩,⟨(R u7 Z1148 7),(R (R Z2485 u80 80) u128 128),Z3820,(R u7 Z1148 7)⟩,⟨Z1659,Z2686,Z3991,Z1659⟩⟩,⟨⟨(R u71 Z331 71),(R u37 (R u7 Z1974 7) 37),(R u57 Z2923 57),Z4151⟩,⟨(R u26 (R u18 Z873 18) 26),(R u42 Z2330 42),Z3384,(R u26 (R u18 Z873 18) 26)⟩,⟨Z1209,(R u18 Z2548 18),Z3916,Z1209⟩,⟨Z1754,Z2754,(R Z4012 u22 22),Z1754⟩⟩,⟨⟨(R u27 Z512 27),Z2054,(R u121 Z3036 121),(R u27 Z512 27)⟩,⟨(R u18 Z971 18),(R Z2377 u106 106),Z3493,(R u18 Z971 18)⟩,⟨Z1233,(R (R Z2620 u59 59) u179 179),(R Z3948 u12 12),Z1233⟩,⟨Z1825,Z2791,Z4079,Z1825⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479316 ok2479316)
