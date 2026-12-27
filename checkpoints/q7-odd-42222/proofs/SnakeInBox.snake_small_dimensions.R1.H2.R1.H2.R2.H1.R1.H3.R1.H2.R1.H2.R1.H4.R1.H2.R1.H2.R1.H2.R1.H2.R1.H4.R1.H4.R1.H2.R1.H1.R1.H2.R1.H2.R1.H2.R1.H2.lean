import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2369361 : Store4 := (node (node (node (node (node (lf 155653) (lf 3288670217) (lf 122059885166742) (lf 3162391)) (node (lf 1433745) (lf 1482931) (lf 140202833862815) (lf 3391869)) (node (lf 10330320810210796666888) (lf 35738356244527) (lf 15772442795) (lf 13087604776)) (node (lf 106113677910173) (lf 1794253) (lf 17114816747) (lf 15301640259))) (node (node (lf 2483134469) (lf 837765199746654370) (lf 1558297154291458074) (lf 3178801)) (node (lf 1812127763) (lf 12148056213) (lf 9445746397716005191840) (lf 1597575)) (node (lf 32437673631771) (lf 1441187619047604256) (lf 139104127639725) (lf 109962706092076)) (node (lf 8264866511433774596240) (lf 13758931085) (lf 141304358985919) (lf 17047289928))) (node (node (lf 1122313) (lf 12819243183) (lf 68725987057749) (lf 3506497)) (node (lf 46732801122309) (lf 12416524441) (lf 125909316706469) (lf 98966247473176)) (node (lf 14832345243) (lf 97926681079912863791333380) (lf 132507192090855) (lf 116560312827956)) (node (lf 55528357437477) (lf 132506252353741) (lf 141304359002305) (lf 131955623329876))) (node (node (lf 6198790635083801870468) (lf 35737416572945) (lf 139103053717709) (lf 3277151)) (node (lf 117110136283269) (lf 12550774941) (lf 827465) (lf 105563585773596)) (node (lf 12819095707) (lf 4899512329) (lf 1153054011731837104) (lf 138550948364346)) (node (lf 125906229436549) (lf 186922681532436) (lf 3260675) (lf 17047617648)))) (node (node (node (lf 1204357) (lf 97318121808009) (lf 15101272265) (lf 3375385)) (node (lf 1187857) (lf 1532083) (lf 1843297) (lf 3539325)) (node (lf 1261025489527668744) (lf 12953575599) (lf 68726792478821) (lf 116559507521576)) (node (lf 123708011454623) (lf 1925315) (lf 9372081034554964132026) (lf 16107044931))) (node (node (lf 13221568645) (lf 26941055131661) (lf 14832853147) (lf 3391797)) (node (lf 7748434236364146507923) (lf 12819161239) (lf 15504023779) (lf 15033171975)) (node (lf 120407060603027) (lf 175926222913568) (lf 139104396091597) (lf 123156845821996)) (node (lf 2885984291) (lf 778319) (lf 140204578824415) (lf 15302516836))) (node (node (lf 40134926082057) (lf 16040452267) (lf 68725718556701) (lf 3342661)) (node (lf 99516339626131) (lf 864792845361676440) (lf 125909249589412) (lf 13892780056)) (node (lf 14832345237) (lf 125908377215173) (lf 140203907735727) (lf 131953475846196)) (node (lf 99517145063587) (lf 132505178546321) (lf 141304224686305) (lf 15436873824))) (node (node (lf 24740957888517) (lf 97318524526761) (lf 9298167940976811344076) (lf 3514795)) (node (lf 1237015) (lf 12953493661) (lf 925737) (lf 116558702215196)) (node (lf 14966841503) (lf 119311039013061) (lf 1153054011597390000) (lf 13893107776)) (node (lf 8412526040113556504708) (lf 121510599237829) (lf 3449251) (lf 8412526040113556504708)))) (node (node (node (lf 1335431) (lf 828755251310133384) (lf 123709622493337) (lf 3522841)) (node (lf 11879456909) (lf 169328347742228) (lf 1585320401323032608) (lf 11274616839)) (node (lf 119309428072601) (lf 140200686117023) (lf 68726792429613) (lf 131952670539816)) (node (lf 106113677893777) (lf 6241755205) (lf 208915598770268) (lf 2080963))) (node (node (lf 13221666949) (lf 11068532859376786243596) (lf 14698569883) (lf 3522869)) (node (lf 46730922074131) (lf 101167016493206) (lf 15504007331) (lf 1884295)) (node (lf 981886983952621714) (lf 9445602264933327044768) (lf 139104127590573) (lf 138550008840236)) (node (lf 11476983971) (lf 1827023) (lf 1153061709118554334) (lf 16107823216))) (node (node (lf 110510650499205) (lf 1450033) (lf 139103053766869) (lf 3293515)) (node (lf 99516339658901) (lf 172627285327898) (lf 131407143297191) (lf 15436283928)) (node (lf 2080595991) (lf 125908377182341) (lf 8855513644349823500462) (lf 13087752250)) (node (lf 125906229436579) (lf 14698586323) (lf 1157564759124345024) (lf 15436906596))) (node (node (lf 918828892453707908) (lf 97318390276241) (lf 9298154428528259072156) (lf 3285391)) (node (lf 10671562903) (lf 12148121757) (lf 7315742763) (lf 131951865233436)) (node (lf 53330676293663) (lf 972891882211819656) (lf 1859795) (lf 15436611648)) (node (lf 11745435815) (lf 990909030104334484) (lf 3326217) (lf 11745435815)))) (node (node (node (lf 873787397950718084) (lf 32438747504683) (lf 1794139) (lf 3326251)) (node (lf 11879587985) (lf 169328347742228) (lf 141302345474265) (lf 12080701492)) (node (lf 7969822186296669536392) (lf 17114325151) (lf 139104396091627) (lf 102266124582956)) (node (lf 123705863905425) (lf 14832771277) (lf 17249050845) (lf 125357748158536))) (node (node (lf 1122439) (lf 15906218149) (lf 68725987057755) (lf 3350935)) (node (lf 29138736029701) (lf 12416622761) (lf 7315693637) (lf 2080775)) (node (lf 10478164982626875818004) (lf 1728707) (lf 8855504637150434525356) (lf 13087703092)) (node (lf 1351717) (lf 101553901283135817486237712) (lf 1153061708313116862) (lf 2080975))) (node (node (lf 92919001391241) (lf 35737416605737) (lf 123709890928797) (lf 3424597)) (node (lf 117110136316053) (lf 12953542837) (lf 130857387475110) (lf 92369446043676)) (node (lf 10805829783) (lf 15503794375) (lf 13577312605488510795824) (lf 123157785346106)) (node (lf 125906229469349) (lf 14698569875) (lf 3187075) (lf 16108011632))) (node (node (lf 647215) (lf 132504104607913) (lf 15101321435) (lf 3449251)) (node (lf 1253401) (lf 864793395117523100) (lf 15906726059) (lf 98967321215016)) (node (lf 35736342700049) (lf 745551) (lf 17114833147) (lf 13423370312)) (node (lf 8486285992611741450374) (lf 122060287918278) (lf 3211535) (lf 8486285992611741450374))))) (node (node (node (node (lf 286739) (lf 97318121824421) (lf 15101272277) (lf 3211543)) (node (lf 1302663) (lf 12550840499) (lf 17114587355) (lf 3416479)) (node (lf 1261025489527685140) (lf 35738356244511) (lf 16846250155) (lf 109962437656616)) (node (lf 123705863954589) (lf 1925325) (lf 17114816731) (lf 15302418532))) (node (node (lf 4630814725) (lf 1053937981860438178) (lf 14967087323) (lf 3309873)) (node (lf 10134659219) (lf 828761849185206420) (lf 9445746397716005126304) (lf 13422878792)) (node (lf 32437539397651) (lf 175926223028272) (lf 139104396091621) (lf 11543371820)) (node (lf 8265006124671624773784) (lf 15906611405) (lf 141304358887647) (lf 14228774996))) (node (node (lf 22541666164741) (lf 16040468655) (lf 53332555767837) (lf 3522881)) (node (lf 86321931657363) (lf 106115288703145) (lf 129757741859012) (lf 105563317338136)) (node (lf 10805813397) (lf 117111747322053) (lf 140203907735787) (lf 123157382692916)) (node (lf 55528894308389) (lf 123709085556881) (lf 141304358904033) (lf 138552693194836))) (node (node (lf 7379382255801213173892) (lf 62126769446953) (lf 121510330736797) (lf 3318163)) (node (lf 6641530511650192507012) (lf 16980074669) (lf 827433) (lf 13087506460)) (node (lf 14966579355) (lf 5436416009) (lf 1085498367919390896) (lf 17047175226)) (node (lf 6641602578041397330052) (lf 1531274456545656852) (lf 3293443) (lf 17047715964)))) (node (node (node (lf 1335429) (lf 6789194545579406164104) (lf 15101272217) (lf 3408153)) (node (lf 1140957193) (lf 1466531) (lf 1585320401457348688) (lf 3383707)) (node (lf 88520954929301) (lf 12953575583) (lf 68726792478765) (lf 123156577386536)) (node (lf 88521223381137) (lf 1925339) (lf 2072701) (lf 16107724912))) (node (node (lf 10000375941) (lf 59926403964965) (lf 14967070931) (lf 3424565)) (node (lf 1220629) (lf 855785096216887446) (lf 15772459235) (lf 15033491552)) (node (lf 837756402579759250) (lf 12953575609) (lf 139104396091565) (lf 125355869110316)) (node (lf 11208532131) (lf 909391) (lf 140204578824383) (lf 1884239))) (node (node (lf 79791760605864921497911300) (lf 12819226791) (lf 123709890978005) (lf 3162443)) (node (lf 117108525670547) (lf 1531963) (lf 1062975421309026468) (lf 116558433779736)) (node (lf 14832345229) (lf 117111478853765) (lf 140203773485287) (lf 138550545711156)) (node (lf 125905424130211) (lf 132506252353681) (lf 141304224686273) (lf 131956428636256))) (node (node (lf 42334217805837) (lf 106114751783081) (lf 8265136760400524181660) (lf 3539297)) (node (lf 1252017190627065862) (lf 16980123829) (lf 7583899689) (lf 123155772080156)) (node (lf 8191210140627843104918) (lf 972891882211819716) (lf 2056419) (lf 116561118134336)) (node (lf 8412526040113757855876) (lf 990910679573217476) (lf 3514795) (lf 8412526040113757855876)))) (node (node (node (lf 1335443) (lf 828759099802173576) (lf 119311307448473) (lf 3195163)) (node (lf 10805715081) (lf 20669964324) (lf 123710025212121) (lf 11275395112)) (node (lf 6789122479188201341064) (lf 12819325103) (lf 68726792233005) (lf 138549740404776)) (node (lf 123705863938193) (lf 5167947789) (lf 208915598770268) (lf 13422420040))) (node (node (lf 13221798021) (lf 15906218155) (lf 16846119067) (lf 3359035)) (node (lf 46732801122323) (lf 104465954029718) (lf 15772442787) (lf 16107044871)) (node (lf 1286173) (lf 565315) (lf 130307497500845) (lf 17047060524)) (node (lf 15235080355) (lf 1958095) (lf 1153061709118554302) (lf 16912449615))) (node (node (lf 92919001325701) (lf 26941189365801) (lf 121510733455517) (lf 3342667)) (node (lf 117108525703317) (lf 12819325107) (lf 130857387704518) (lf 131951596797976)) (node (lf 4228112407) (lf 7822338331541218279556) (lf 9372026984762365821102) (lf 109963645616186)) (node (lf 99517413531813) (lf 14295916691) (lf 1157564759124213952) (lf 131956697071716))) (node (node (lf 253969) (lf 132503030833321) (lf 9298167940976408625308) (lf 3408241)) (node (lf 1253527) (lf 16980025517) (lf 16040960235) (lf 138548935098396)) (node (lf 35736342732825) (lf 972891882211803272) (lf 1859763) (lf 131954281152576)) (node (lf 15503532199) (lf 990910679573102740) (lf 3178765) (lf 15503532199)))) (node (node (node (lf 1089541) (lf 32438613270563) (lf 6376104027) (lf 3391789)) (node (lf 14027071633) (lf 169328347742228) (lf 141302345474209) (lf 12482723847)) (node (lf 7969822190145161576584) (lf 9371810785588751483038) (lf 132507057873069) (lf 105564659515436)) (node (lf 123708011454617) (lf 15906513101) (lf 1153060609606910172) (lf 15436677192))) (node (node (lf 1237127) (lf 8707655931444491223180) (lf 68725718605909) (lf 3375425)) (node (lf 46730922074117) (lf 12416622745) (lf 7315693605) (lf 2080903)) (node (lf 10478164982626875817996) (lf 1859779) (lf 9298240007368015970476) (lf 109963242962996)) (node (lf 29140078338083) (lf 123709085556937) (lf 1148555359906676926) (lf 123159530176596))) (node (node (lf 110511187435657) (lf 26941055115281) (lf 139103322218701) (lf 3490133)) (node (lf 99516339626117) (lf 12550840493) (lf 1071983720075411622) (lf 94568469331996)) (node (lf 12819112095) (lf 8486430125394151096454) (lf 132507192107217) (lf 125356808634426)) (node (lf 125905424130181) (lf 1744981) (lf 3195139) (lf 16913318012))) (node (node (lf 9961593105864873607174) (lf 132503030800529) (lf 140202833862875) (lf 3187075)) (node (lf 13745439023113) (lf 1135012671697289372) (lf 16040943843) (lf 102265856147496)) (node (lf 53330676293657) (lf 876623) (lf 16980599019) (lf 14228676692)) (node (lf 1384489) (lf 122060287918230) (lf 3244303) (lf 1384489))))) (node (node (node (node (lf 9518817198302440767492) (lf 92919941079177) (lf 14564368585) (lf 3227927)) (node (lf 1433735) (lf 12148170915) (lf 17114587295) (lf 3441021)) (node (lf 1261021641035644936) (lf 1432179320012783646) (lf 9224444023324234498218) (lf 11274936360)) (node (lf 106113677910169) (lf 1794255) (lf 17114816699) (lf 1884227))) (node (node (lf 10000343173) (lf 1053944579064430763) (lf 14832853203) (lf 3326257)) (node (lf 10403094675) (lf 12819259543) (lf 9445746397715736690848) (lf 1695879)) (node (lf 50031738724379) (lf 175926223028256) (lf 132507057823949) (lf 13892943916)) (node (lf 8265006124671490523280) (lf 8707854109071898083468) (lf 141304358887615) (lf 15033172047))) (node (node (lf 22541666230281) (lf 11745452199) (lf 68725987057693) (lf 3547567)) (node (lf 99516071190675) (lf 101716973658265) (lf 129757741858980) (lf 13087473688)) (node (lf 14832378013) (lf 125907840344261) (lf 140203907735783) (lf 125356405981236)) (node (lf 55528894341157) (lf 132506252353737) (lf 141304358904001) (lf 17047388244))) (node (node (lf 7379454313395251101828) (lf 62126769446929) (lf 139103053717661) (lf 3408225)) (node (lf 7822122132367603810436) (lf 16980074653) (lf 6778593321) (lf 109961632350236)) (node (lf 12819095703) (lf 114912455614661) (lf 9445818464107209818288) (lf 13087801408)) (node (lf 8412526040113757855906) (lf 119311307530437) (lf 3350935) (lf 8412526040113757855906)))) (node (node (node (lf 1597573) (lf 828759099802173604) (lf 14564270233) (lf 3424537)) (node (lf 3288473609) (lf 1466515) (lf 1585320401457348640) (lf 10201653272)) (node (lf 119307817394327) (lf 17114341567) (lf 68727060930661) (lf 125355600674856)) (node (lf 106113677893785) (lf 1053962173398220994) (lf 25502392428) (lf 16913031292))) (node (node (lf 13221601413) (lf 11068532859376786292772) (lf 16846151899) (lf 3473717)) (node (lf 15944596496403) (lf 104465954128038) (lf 15369789603) (lf 15301927012)) (node (lf 981871590655615122) (lf 12953575601) (lf 132507057627309) (lf 15436447788)) (node (lf 12013838499) (lf 1712335) (lf 140204578693311) (lf 1884367))) (node (node (lf 84122371432581) (lf 16040452263) (lf 139103322218715) (lf 3195211)) (node (lf 117110136283283) (lf 172627486793770) (lf 129757741613220) (lf 123155503644696)) (node (lf 8117288054694580748428) (lf 125907571875973) (lf 131407411994799) (lf 17047126068)) (node (lf 99517413499043) (lf 8265082710607389065360) (lf 141303419248833) (lf 138553498501216))) (node (node (lf 9887797112474236461060) (lf 132503030849705) (lf 9298167940976811344028) (lf 3457381)) (node (lf 10268893331) (lf 12953428125) (lf 598057) (lf 125354795368476)) (node (lf 1318945) (lf 936859236700815496) (lf 2056403) (lf 123158187999296)) (node (lf 11342766243) (lf 990910679573217428) (lf 3547567) (lf 11342766243)))) (node (node (node (lf 1597587) (lf 828759099802157192) (lf 123709622395033) (lf 3391773)) (node (lf 11879456905) (lf 20669964308) (lf 123710025212113) (lf 11543085063)) (node (lf 7969714099905612644488) (lf 17114325179) (lf 110016382146554406048989228) (lf 17047027752)) (node (lf 123708011454621) (lf 7315628109) (lf 17249050875) (lf 116561655005256))) (node (node (lf 73735) (lf 11879686309) (lf 9224371956933029675162) (lf 3277119)) (node (lf 29139004497941) (lf 104465551376534) (lf 8634112179769926238370) (lf 16107233392)) (node (lf 51129237069837) (lf 1614019) (lf 139104127393965) (lf 102266661453876)) (node (lf 15235113123) (lf 1712209) (lf 1153061709118423230) (lf 16913129596))) (node (node (lf 110511187370117) (lf 35737416622125) (lf 123709890928845) (lf 3178833)) (node (lf 99516071190661) (lf 12819325099) (lf 130857387704486) (lf 138548666662936)) (node (lf 6375596055) (lf 8412634141899923931268) (lf 1974385) (lf 12482895930)) (node (lf 125905692598437) (lf 1794259) (lf 1157564758318907584) (lf 138553766936676))) (node (node (lf 647185) (lf 132503030833297) (lf 1826911) (lf 3482023)) (node (lf 1237139) (lf 16980025501) (lf 15906726115) (lf 17046929436)) (node (lf 53328528777241) (lf 647245) (lf 1728691) (lf 138551351017536)) (node (lf 15503515811) (lf 14564253847) (lf 3195149) (lf 15503515811)))) (node (node (node (lf 2483101701) (lf 58827831877675) (lf 6241869851) (lf 3457325)) (node (lf 14027202705) (lf 12148170917) (lf 9445746397716005191888) (lf 12483354682)) (node (lf 7969822190145161560200) (lf 1581121) (lf 139104127639781) (lf 11543273516)) (node (lf 123708011454609) (lf 14832738501) (lf 141304358985967) (lf 131954818023496))) (node (node (lf 1368199) (lf 3288719403) (lf 51133398294557) (lf 3408193)) (node (lf 46732801155093) (lf 12953526441) (lf 6778560549) (lf 92369177608216)) (node (lf 10478164982626875768844) (lf 1613893) (lf 9298226494919463764140) (lf 12080242740)) (node (lf 55528894275619) (lf 132505178579145) (lf 141304359002353) (lf 125358553464916))) (node (node (lf 110512261177481) (lf 35737416605713) (lf 123709890863261) (lf 3539285)) (node (lf 117108525670533) (lf 12550840477) (lf 925797) (lf 98966515908636)) (node (lf 14966595743) (lf 1646665) (lf 132507192107185) (lf 15436562490)) (node (lf 99517413499013) (lf 186923151433796) (lf 3227907) (lf 2080998))) (node (node (lf 1187975) (lf 132504104607889) (lf 17114603743) (lf 3219847)) (node (lf 18143619768329) (lf 1135009372759752860) (lf 16846282987) (lf 105564391079976)) (node (lf 53330676293649) (lf 12175328519692063703106) (lf 16980599003) (lf 15033172035)) (node (lf 3288670245) (lf 118761350283414) (lf 3260687) (lf 3288670245))))) (node (node (node (node (lf 1106053) (lf 97318121824393) (lf 14564368537) (lf 3277079)) (node (lf 927837191354318982) (lf 12148170899) (lf 9371954918371161129118) (lf 3506557)) (node (lf 1261025489527685128) (lf 12953575611) (lf 1941613) (lf 13892911144)) (node (lf 123705863954585) (lf 1794243) (lf 16846119099) (lf 1884355))) (node (node (lf 11074084997) (lf 1417261) (lf 16846135515) (lf 3375413)) (node (lf 10403111059) (lf 12013854871) (lf 9445746396616225063072) (lf 14228185172)) (node (lf 10404368998033204142098) (lf 1441187619047604256) (lf 132507057823917) (lf 116559775957036)) (node (lf 1335331) (lf 663631) (lf 141304358756543) (lf 15301640271))) (node (node (lf 40133852274697) (lf 12819226795) (lf 68725718556749) (lf 3178821)) (node (lf 117108257235091) (lf 106115288604825) (lf 1062975421309026468) (lf 109961363914776)) (node (lf 10537312397) (lf 112713432342661) (lf 132507192058031) (lf 15436513332)) (node (lf 95119098552483) (lf 123709085524113) (lf 141304358772929) (lf 125359358771296))) (node (node (lf 24740957921293) (lf 91882494582086001678942224) (lf 139103053652125) (lf 3490145)) (node (lf 7822230220957683957892) (lf 12953493677) (lf 925769) (lf 13892812828)) (node (lf 14966579351) (lf 110514274869385) (lf 1153054011731607728) (lf 109964048269376)) (node (lf 8412490009117514285188) (lf 121510330785941) (lf 3416479) (lf 8412490009117514285188)))) (node (node (node (lf 1204359) (lf 792726454291169416) (lf 123709622493385) (lf 3490073)) (node (lf 5436219409) (lf 1482805) (lf 1585320401457250336) (lf 10470088732)) (node (lf 101715631349909) (lf 140200686117039) (lf 68727060930605) (lf 15436415016)) (node (lf 123705863938201) (lf 5436448837) (lf 25502392412) (lf 2080835))) (node (node (lf 11074183301) (lf 11068532859376786292748) (lf 14967070875) (lf 3506485)) (node (lf 29138736029715) (lf 104465954128022) (lf 15772475619) (lf 1884167)) (node (lf 981886983952629915) (lf 12953575585) (lf 139104127590605) (lf 131952938975276)) (node (lf 15235063971) (lf 1695943) (lf 140203773386943) (lf 16107044943))) (node (node (lf 92918464454789) (lf 16040583343) (lf 123709890977949) (lf 3244363)) (node (lf 86321931657349) (lf 172627486793754) (lf 131407143526599) (lf 125354526933016)) (node (lf 2214846487) (lf 125908377247941) (lf 140203773452463) (lf 105565599039546)) (node (lf 125905692565667) (lf 1745107) (lf 1157564759124345056) (lf 17047486560))) (node (node (lf 774704907479523460) (lf 132504104607919) (lf 9298167940976811278492) (lf 3309933)) (node (lf 10268893331) (lf 16980123805) (lf 1925227) (lf 15436316700)) (node (lf 35736342749209) (lf 972888033719779464) (lf 2056371) (lf 125357211287616)) (node (lf 127004935774371) (lf 972894631594852500) (lf 3178761) (lf 127004935774371)))) (node (node (node (lf 1597603) (lf 1400875) (lf 1008925627771322520) (lf 3522845)) (node (lf 14026940553) (lf 169328347742228) (lf 123710025212065) (lf 11543830572)) (node (lf 7969822190145161576596) (lf 17114325167) (lf 132507057873125) (lf 98967589650476)) (node (lf 106113677861009) (lf 14027432133) (lf 17249050861) (lf 123158724870216))) (node (node (lf 188423) (lf 15906250925) (lf 1810525) (lf 3326271)) (node (lf 46731190542357) (lf 12953526453) (lf 1876069) (lf 16912539772)) (node (lf 10477894764999764770828) (lf 1630403) (lf 9298240007368016167084) (lf 105565196386356)) (node (lf 8338730055520019054755) (lf 62128917192777) (lf 9445881521099197104318) (lf 2080847))) (node (node (lf 110512261111941) (lf 35737416622121) (lf 139103322218709) (lf 3391829)) (node (lf 117108257235077) (lf 9224227823600260169882) (lf 127008761233574) (lf 17046896664)) (node (lf 6375858207) (lf 8412670172895966150788) (lf 7583965233) (lf 13893058618)) (node (lf 99517145063557) (lf 1728659) (lf 1157563658807279808) (lf 17047519332))) (node (node (lf 647199) (lf 106114751733905) (lf 1576312102422429726) (lf 3252619)) (node (lf 1302679) (lf 16979959965) (lf 16846266603) (lf 94569274638376)) (node (lf 53330676293661) (lf 745549) (lf 137454121795762) (lf 17047224384)) (node (lf 15503581351) (lf 14966907031) (lf 3162383) (lf 15503581351)))) (node (node (node (lf 4630585349) (lf 10994736874783114616866) (lf 6376087579) (lf 3522861)) (node (lf 7674638256168252833928) (lf 12416622757) (lf 8302034753247350751392) (lf 12886007872)) (node (lf 1269787) (lf 35738356162593) (lf 130307900350637) (lf 13087637548)) (node (lf 7084274890716363292816) (lf 15906480325) (lf 141304358985951) (lf 138551887888456))) (node (node (lf 1630343) (lf 4228259887) (lf 53332555767885) (lf 3440961)) (node (lf 46732801187861) (lf 12953526425) (lf 1603340847750348836) (lf 94568200896536)) (node (lf 10805813403) (lf 55531042054213) (lf 9298240007367613317292) (lf 13893009460)) (node (lf 29140078370853) (lf 114912724066449) (lf 141304359002337) (lf 15436775508))) (node (node (lf 110512261243017) (lf 62126769446957) (lf 139103322218653) (lf 3359067)) (node (lf 117110136348821) (lf 16980074677) (lf 7584129065) (lf 102265050841116)) (node (lf 10671579287) (lf 5436416069) (lf 1153054011731837136) (lf 131953878499386)) (node (lf 125906229502117) (lf 186923151433748) (lf 3252619) (lf 138554572243056))) (node (node (lf 1302673) (lf 8855301943827497320592) (lf 15101321375) (lf 3375485)) (node (lf 10330320810210796666888) (lf 1564735) (lf 16040943787) (lf 11274838056)) (node (lf 88521357631641) (lf 1679555) (lf 16980598971) (lf 15033983072)) (node (lf 2751766537) (lf 122060287819926) (lf 3326223) (lf 2751766537))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f963e884dd0fb1 0x623f3c34907d5 0xcfc1ee43898712 0x1fae0f982128fd3) (w 0x138c3cd81f30e05 0x64c0c180868fdb 0x16042c1838c8307 0x17dc33d86208fdf)) (q (w 0x1fc634186288c43 0x1fce1e5827b0acd 0x11c23fac5e90c55 0x115c2cd44718716) (w 0x177433b864e8fef 0x195a3fcc00506fa 0x1ff631e87fb8d06 0x1ffe22884610719))) (q (q (w 0x19b2321c5ed0c85 0x1772336c62d0cea 0x17e22eec0050bbe 0x1403d85db0cfa) (w 0x1a409181210bbf 0x18fa034c13d0272 0x4c0f341218cf2 0x25c2b441238012)) (q (w 0x128a400c27b042a 0x76440048038796 0x201634186809003 0x20262c788078c7a) (w 0x1a0c31e480b864a 0x202e0bd880a901b 0x1a12407c5eb0cb5 0x149c26248118fea)))) (q (q (q (w 0x1ff63fe83de9027 0x205629381df0989 0x205e0c4819d010d 0xa4a40cc1c50525) (w 0x17942ff41bf837e 0x19ec2f745e580f6 0x17be03d804b0bee 0x21a2ffc041020d)) (q (w 0x11242c7481b8332 0x31c1e983ec903b 0x2086407862e903f 0x196414984bd07b9) (w 0x163c34285e90c56 0x208e341860a897b 0x209e08288258c52 0x18c2414c3cf07f1))) (q (q (w 0x113c1c6482b8bda 0xa3400c482d88ba 0x20c625484d4905f 0x20ce22181770919) (w 0x199241ac3cf07f9 0x1234340c6810d06 0x199e3348666906f 0xca241cc48d0c82)) (q (w 0x115c1f6483b900e 0x15c41f284c8907b 0x17e433e864c87cb 0x4b2326c07b06fa) (w 0x12cc2bb416382c6 0x180633d8600907f 0x1f5c23e85790b61 0x66c08d48418f8e))))) (q (q (q (q (w 0x1a7400c4843882a 0xf4c05447518ea2 0x211e0638018908b 0x212635387a3010d) (w 0x18523bdc77b0031 0x31c08c480d901a 0x1fc431e484b8826 0x186e341861a909b)) (q (w 0x180e301867d0c25 0xfba309c35909ad 0x211e2b884ad108e 0xdc41b7839706ad) (w 0x213e135808686af 0x185a30ec6750c39 0x7c410946178bda 0x56c043467584d6))) (q (q (w 0x1a1a429c24110a3 0xc2415948558cd2 0xdba42cc1f110af 0x16ca42dc335066e) (w 0xa2c158485d861a 0xd24264485f83da 0x218e1ac83fc90c3 0x16ca432c58505ad)) (q (w 0x15e42cd48678a8a 0x21ae1ac86d090d3 0x21b61cf839d0b35 0x852437c319055d) (w 0x15a2438c1d304e6 0x1312439c2730a56 0x213414d48758a46 0x1a0c30a429b8652)))) (q (q (q (w 0x1a0e1ac870e8c2b 0x21de0ef85310989 0xca243cc4a90985 0x75410a487b909a) (w 0x21fe41083e090fb 0xac2440c1f1010d 0xc1c157488383da 0x84c0d58214860f)) (q (w 0xc3c1888086910b 0x15ec2be838c910f 0x222e1dd84a69113 0x1c6a446c315055d) (w 0x63c08a4307860e 0x22462b683fa911f 0x16d2417c28b105d 0x22562df889388fa))) (q (q (w 0x225e3b785230ee5 0x18f42f3865707c1 0x76415148998652 0x227625684c49137) (w 0x130a44fc3590801 0x11fc04348a18692 0x223e20a888e9147 0x1a14452c6790cb1)) (q (w 0x22a627087d6914f 0x21a455c0bd0529 0x1fc0d248ad82fe 0x15c426b41a38346) (w 0x4aa0d2c35910c6 0x19e4342416182c2 0x22c6408858c915f 0xdf2459c0f310c5)))))) (q (q (q (q (q (w 0x21a2ecc5d90c96 0x9bc043464b8792 0x15e4433426f84fa 0x22d62a2885c90cf) (w 0x22de2a281f309a9 0x1bb437784a90dea 0x22e627684e10db2 0x7cc37684e30db1)) (q (w 0xd6426984d90952 0x22ee37a86ef0a8a 0x1b9245ec0d707dd 0x135a45cc8b91176) (w 0x12a445dc35903e6 0x1b6437786e5117f 0x137427484e70dda 0x230445c86f09183))) (q (q (w 0x145c25584c29173 0x230e13680869183 0x21a462c16d0649 0x12541b548c781e2) (w 0xf3c414834907d6 0x11e41ea83f89193 0x233628c855e9197 0x9bc18884810b71)) (q (w 0x1322467c5450ace 0x2182468c1db06a2 0xf441f848d38952 0x235e0ed821091ab) (w 0xc142fe86710c69 0xb1c19848d980f6 0x4b246dc19704ee 0x7aa096c0a50852)))) (q (q (q (w 0x23520f2c1e50016 0x20ec2c641eb88a2 0x12a4309442982f6 0x235607982b09077) (w 0x9441748dd8502 0x3cc15881170236 0x206e0c3881a91bf 0x13241cf802906a5)) (q (w 0x23440ed8211098a 0x17a4342859091c3 0x48430645e98c56 0xc8608183210243) (w 0xac415680e905fe 0x23961a684c891c7 0x4c2334c6690c1d 0x13143eb413182be))) (q (q (w 0xd3c26548e789c6 0x23ae0f682ac91d3 0x23b61a3802b0749 0xdaa477c3450985) (w 0x1f841de840906b2 0x1f5c45484dd0f42 0x23c429784c291e3 0xf84221833d0f9e)) (q (w 0x18bc2f5865b07be 0x1ee4444856b052a 0x15e43ee80bf0f22 0x23c62bc874d0dea) (w 0x1b5c479c0bd07c1 0xac42f582c10cb6 0x6414980f50c5e 0x72c0ed81b9067a))))) (q (q (q (q (w 0x14bc26284c303e6 0x138427687d70e2a 0x222435d856f0ad6 0x1e842bc87910f72) (w 0x6e414b45eb8af2 0x15e42f5874c8cb7 0x1f722f5c5790fba 0x79245dc56b1176)) (q (w 0x1c542b588e711de 0x23c444488bb05ee 0x17ac2bc87910f72 0x17ae26e87d683cb) (w 0x794294852f0fc2 0x15e43c887b91112 0x239e024810883cb 0x3cc15748f182ea))) (q (q (w 0x4c6053813091eb 0xff247bc17b0205 0x208c32b48f981e6 0x23f60b9832491f7) (w 0xac2327c64f06f9 0xedc24848ff81ea 0x179c32b83de9203 0x195e05b88f08bcf)) (q (w 0x240e2b581d90989 0x1c52482c0ed0225 0x14bc0f2890309da 0x1ee444484e10fae) (w 0xf7a0f2c5790f22 0x7cc15649038886 0x79445d87a0920f 0x19ec2fb48bb8af2)))) (q (q (q (w 0xee4484c07b0caa 0x1f5c29788ee9217 0x1ee4444856b09c6 0x1c540f287a10f22) (w 0x129a0f2c5791176 0xe5c1f548bb8812 0x1bd2486c56d094e 0x101c1f6490f85de)) (q (w 0x14bc1a784c29223 0x7943e288890ad6 0x244e2bc87b90f22 0x15a40a3827905f1) (w 0x14a41de83a510e6 0x138438a87e10f42 0x15b41f884e309ba 0x1f143ff88890afe))) (q (q (w 0x1ee42bd879103ca 0xa3c2bc89130fae 0x15fe45487a0828f 0x1f1444481470686) (w 0x244c3dc879103ca 0x9ec03741478af2 0xfc41d288ed0ad2 0xd0c1de82f505e6)) (q (w 0x1c543f087a10a52 0x1d3427184dd09c2 0x15b448987d7028e 0x7943e287ff1112) (w 0x15e43dc857b0f22 0xa444128108828f 0x17e62fc807a8523 0x51a2f6c5ed0c21))))))) (q (q (q (q (q (q (w 0x19e430645958b2a 0x183e42a860e8c1b 0xf7a308c62100f5 0x1ffe2c88621914e) (w 0xe32314c629052d 0xd6446584d3095e 0x222602f836e90ab 0x163a476c2ff0569)) (q (w 0x15c3d048a7914e 0xabc1258850922b 0x114421a48518562 0x246620283ec922f) (w 0x209414a491b879e 0x208c31448258212 0x208e05e88248c53 0x2092329c65306f9))) (q (q (w 0x11142c7491d816a 0x24861e783f0923f 0xa54491c82107bd 0xffc1ea8486924b) (w 0xaf442c492787fa 0x24a6258857690b3 0x84a495c54509a5 0x62c02c81130552)) (q (w 0xc6418b808704f6 0x24be02e8212925b 0x76c262493184f6 0x24d627f82229267) (w 0x24de074847507f5 0x18ae31588af0b1d 0x2f449148af852a 0x2f4491c295086e)))) (q (q (q (w 0x1a7634e80869273 0x235a49dc4a91255 0x3cc15948d780ae 0xaca49fc1f3127b) (w 0x524089494183e6 0xcc4144820705fa 0x21c0788185055e 0xc3446d893d03e2)) (q (w 0xe04236493d858e 0x12140b5446d88e6 0x11ce31581be82d7 0x250e04385490ac1) (w 0x62315c62b0525 0x85444280ef03b6 0x251613b80590226 0x5ae078814102d5))) (q (q (w 0x21a4a3c30d031a 0xf40f980590f5a 0x3cc42c82b30226 0xe2c2344947928e) (w 0xf724a4c3a30a76 0x164c34286790cb2 0x44a4a6c50f1297 0xe1c234494f804e)) (q (w 0x143c3e9495186fe 0x10dc31549538a22 0x1e6402f821092ab 0x1f4c3f284e703e6) (w 0x6e4239870d058e 0x9341064957838a 0x1c4449f85510486 0x160c21185bb129a))))) (q (q (q (q (w 0xe74234838b070a 0xafc18684cd067a 0x11cc4aa81b912ae 0xf6c1138949086e) (w 0xcf41ee43858b16 0x6e40e286cf099a 0x253634286790cb2 0x255636888bf0d8d)) (q (w 0x18aa4abc0f5055d 0x1b4c2878593129a 0x252421b8939070a 0xe162c583db044e) (w 0xf743b8833d10f1 0x164c34286790cb2 0x13743b7494d8a1e 0xe143b9894d12b3))) (q (q (w 0xf6c11384371292 0x71431543858b16 0x24f24a6c76f1293 0x252438686ad0f52) (w 0x10dc2398227051e 0x1b3a49ec58b0b8a 0x24e44a6893d1292 0x16da49ec385086e)) (q (w 0x149423487ef0846 0x21c4a1830f0a92 0x1af434686c904f2 0x11b40c88181031a) (w 0xcc22dbc5c512a2 0x1af413c830d057a 0xeb42b349438b8a 0x251404349498766)))) (q (q (q (w 0xb1c1988311061e 0x25162e282791292 0x251401d80390225 0xcc24a2c2c70292) (w 0x5ac137494d857e 0x1c1c349830d129a 0x17142db8943128a 0x254421b847308da)) (q (w 0x44a0b5c58b07b6 0xabc103882f019e 0x21c18c80f10566 0x16de160827b04da) (w 0x24fe160893f0ee1 0x30c02c88850031 0xc644968087019e 0x1a7c3b4893f062e))) (q (q (w 0x22b42db48858582 0x1da4442827b04da 0x5ac36186fd0d3e 0x11cc4a88385127a) (w 0x10dc1ed858b08da 0xe0c238416b9272 0x1fbc22e82fc84db 0xe408d43858b0a)) (q (w 0xec424080870076 0x7cc46f4471894a 0xb0434f87650ee2 0x2216079811a8b6f) (w 0x126424d85b70d85 0xf1c25244998b8e 0xc5c18c80868937 0xfec2ba82b08b6f)))))) (q (q (q (q (q (w 0x11f407981f3115b 0x24b616087710816 0x13f415681f30aa1 0x16e42da83b30ade) (w 0x12542498470927b 0xcc413c826b127a 0x24b40cd830d11b6 0x9dc427492d8582)) (q (w 0x125c2408331109f 0x24fe1c285b4892f 0x1b2418682bd092e 0x24b436286c30d1a) (w 0x89c2c5828f0932 0x24fa24bc16b1272 0x1b242e3830d08fa 0x162c14786c50d86))) (q (q (w 0x12660b58939044e 0xa2416b800b0445 0xbf4136812d01ce 0x47408d81490146) (w 0x12041218471012a 0x16d42d984950926 0xafc2e3819b0662 0x15bc47a412d861a)) (q (w 0xa3c15f830d025a 0x88e11383db0b16 0x125c37e843708e5 0x5ae0b584990446) (w 0x1a4c111c4ed0d45 0xb5e276870e8487 0x11c619a833706d5 0x1b6216bc2d70f35)))) (q (q (q (w 0x1362240c701105a 0xa52249c03d007e 0xafc07981170156 0x164c34486450c62) (w 0x10540cd84370a1e 0xc2c1848086892f 0xe741cc836a8613 0x153446383fe8733)) (q (w 0x21541c68495078e 0xd64465839906e2 0x125c3bb4415882a 0x12560b589390dae) (w 0x13740f9883b0d9d 0xfe224bc4730d7a 0x11a424cc4250846 0x153620683590732))) (q (q (w 0x12540b587dd092e 0x10dc49c858b07b6 0x125e41782b0892b 0x1e6a364c4e70f41) (w 0x1254364485589ce 0x12560b587e102d6 0x11b60c6819b08d9 0x15a41d184f30719)) (q (w 0x7dc451492d8ace 0xafc46f83ff00b6 0x15341ac80f3082a 0x1aec36b846d081a) (w 0x162c3ee87b90f22 0x14c24b441587b6 0x1f740f987eb01e6 0x220224bc6bb0f22))))) (q (q (q (q (w 0x220615782ad01e2 0xafc38a8279092d 0x105436b87a109da 0x24e40b584950eee) (w 0x75425484c682d7 0x12561ac83f8882b 0x11f420488910b69 0x150c28d8564892f)) (q (w 0x15962a28566898f 0x11a2238c4711259 0x19c42fe44698746 0x22461ac83fe8bfb) (w 0x18c445c80bf0529 0x228e2c786890c8a 0x210e01d80391085 0x158246fc0bf115d))) (q (q (w 0x22ba496c5c50a8a 0xf2c2634939817a 0x24fe21b8924898f 0x250e19e85270999) (w 0x6e425e83dd0ede 0x1a1433c86590c56 0x12f63b984370b1e 0x1dc4361854d0ecd)) (q (w 0x162c45780bd09ce 0x12f625e843707b6 0x136232cc1c30fa5 0xbb425e46798a8a) (w 0x170c26385b6897b 0x1d94416869f0eee 0x147c4ac44c78ed2 0xa4c10b81b90476)))) (q (q (q (w 0x19143198631059a 0x163c33f86890d16 0x1dcc170814b0e9e 0x20b421b82ff098e) (w 0x52e25e87690eca 0x1dc43b388bf0df9 0x13743b784e709d2 0x16ec2a587708477)) (q (w 0x11743bb87ef08fa 0xb863b48765105a 0x1dda0a5c4bd0296 0x131e34f87690b6e) (w 0x131c13a823b0ee5 0x52e25e82e10296 0xc2211dc7570d39 0x9d618686bb0f72))) (q (q (w 0xa2401d803d0555 0x52a170c23b010e 0x18842c7414b85da 0x131e05f8922897b) (w 0x228a318c5c31125 0x2f4492469d886e 0x1fbe2b782ac8e9f 0x20b601d803d0569)) (q (w 0x228e21384230b69 0xaba491c56f0b69 0x52c34e494581ee 0x1a7618687328297) (w 0x14c103882f0555 0x9ac04380f10226 0x1cb2103c2bf04ee 0x162c27687210a9a)))))))) (q (q (q (q (q (q (q (w 0xe1409642ab87b6 0x1bdc14782ab0e66 0x162c1ed846d040e 0x52438f86970e4a) (w 0x162c23682bf0662 0x22ba096c69d07b6 0x4b435f80bd086e 0x81e2e28732825b)) (q (w 0x1bdc10389470b9d 0x11b415f81490556 0x4b434e858b07b6 0x5242e387328293) (w 0x24e435f412d825a 0xc1a096c437025a 0xa2438d82bf01e6 0x4b42c5828f05fa))) (q (q (w 0x5260b5814b0e36 0x1c6c09684c70db5 0x1afa096c16b0296 0x5ac0a5812d0292) (w 0x52641d8766825b 0x52e1e284090939 0x112446f416b88fa 0xaae22488ae840f)) (q (w 0x135217ec47d0945 0x26442943078ad6 0xe1634586328133 0x11b627184e90fa5) (w 0x12263c4ad0aed 0x17f403d454d8bb6 0x176e1ac88888b9f 0x12822fec35909a5)))) (q (q (q (w 0x20be2e3863388fa 0x214e18685c50661 0xd6a444c2491269 0xcec25a435b866e) (w 0x154e1d98552896b 0x121a1aac33506a9 0xecc2a844878762 0x7e601e81f88aa3)) (q (w 0x18a1d6c3ad0799 0xe403040638072 0x19601c806480c3 0x3aa1a9c33506a5) (w 0xd402540eb806e 0xf361d484768097 0xee21a0c3330681 0x13843f643b9874e))) (q (q (w 0x19d615e867488ef 0x12023f6c3d1122d 0x115448644818e0e 0x17be01a85ee91bf) (w 0x211a1abc85b06ad 0x102446448478676 0x23262e388ce90b7 0x11c2467c00d11c1)) (q (w 0xb0444044719292 0x17862f080049103 0x1ea002c5e30009 0x17dc03d45e38bf6) (w 0xdf6328837c80f7 0x1086345865f0841 0x1ea2fbc6450c3d 0x19f42fa407b8cf6))))) (q (q (q (q (w 0x153633e854c8beb 0x17822fdc6770c09 0x198c00245e18ce2 0xdf6331837c800b) (w 0x18622f8c6390be1 0x18e431246058c72 0x187e31c86368c33 0x6219dc33b0031)) (q (w 0xdfc00c4335866a 0xce619c801886ff 0x6219bc3370031 0x1de400c4387870e) (w 0x18de38f80188c4b 0x6231cc7010031 0x1e0c00c46458f22 0x197e37180188ca3))) (q (q (w 0x62331c7870031 0x1d9400c46718e72 0x19ee36280188cef 0x6233ec78d0031) (w 0x1e2c00c468b8efe 0x5600a838c8033 0xe32006c00d0719 0x1a841c64017802e)) (q (w 0xd6e1d7835a871b 0xe3219bc03f066d 0x15f43f6438d8d4a 0x189635186248d43) (w 0x18e231bc6970c6d 0x1aec32246398d26 0x194635686508c8b 0x198a32fc68f0cbd)))) (q (q (q (w 0x1a9c3bd46638d62 0x19c634c86708d2f 0x19ea33bc69f0ced 0x1adc33e467b8d1a) (w 0x1a2e355868a8cfb 0xfc200cc6b50031 0x5434b46a3866a 0x1a9e2b683ee8d4b)) (q (w 0x1b163ee81f50c89 0x1b8e1d1839f07e1 0x1c06144831510c9 0xfb238fc4ab0aed) (w 0x138c38547398ada 0x134a3bcc7c70ecb 0xe7c1a9477b8a96 0x1a923bfc4c9098a))) (q (q (w 0x5432f46a5802e 0x543a84783802e 0x9641914751802e 0x1e2e2b883f88f0f) (w 0x1e3600a80170c6d 0xff42d1857109a5 0x3433b45a387fe 0x19c23c8c017002a)) (q (w 0x1fb600b8015001a 0x1e32432c0150ca1 0x19c118478d801a 0x343a8425b84b6) (w 0x23860d785768ea3 0x154a486c6670921 0x245e26984d7049a 0x7e2472c1e111c9)))))) (q (q (q (q (q (w 0x2dc481424b8496 0x3dc24383f89207 0x251e3fd8902926b 0x25260bd81730dd5) (w 0x1fb24a6c0e90209 0x2084481473f8e7e 0x24d649a83fc8fdb 0xa524a8c84d0649)) (q (w 0xd4082487b90f6 0xe5c3c6495b806e 0x15ac2bd857d0986 0x1c9429185690b36) (w 0x343c1495d8e5e 0x1da63b487908f07 0x1b410e85d90be5 0x1a922f9c231045a))) (q (q (w 0x213414946a5801a 0x257e12785528f23 0x1b624b0c40907f1 0x5431c496385de) (w 0x2596383800d002e 0x1f8220dc41b07bd 0x1dca4b3c5c10b96 0x259e4b387770b7a)) (q (w 0x80443d496989d2 0x25b60bd882312d7 0x95e12b83010645 0x402180eb0209) (w 0x173c32386070682 0x1eba000c95b00f6 0xc924adc7a50b92 0x44b7c16f0606)))) (q (q (q (w 0xe444b6825712b6 0x19a4407863d07c2 0x1fc427184ed09d2 0x256e14a89250c5e) (w 0x16f44b8c4e90e91 0x19a408449738e9a 0x256c317804502f2 0x1164b48973052a)) (q (w 0x11602280bd12e5 0x49421e841b0841 0xf7c1c883e0824b 0xe9c1d4848e8723) (w 0xce419d85768837 0x10f61e6848e8843 0x1f4a4adc2f51171 0x240c4ad49698a62))) (q (q (w 0x25d6100832892e7 0x13a44b3817b0212 0x25cc32e86430bda 0x16fc2de87ca92cf) (w 0x1f842e487ce92e7 0x259c274897792e6 0x2dc4ad4967808a 0xdc01a810692f3)) (q (w 0x1144bc8966806b 0x16f427486d2808b 0x5dc19249678dae 0x116022896692f3) (w 0x1d8c2de84e90ebd 0x148c3764045808a 0x251c31e49678de2 0x25ee0b98329128f))))) (q (q (q (q (w 0x94412c895d0e55 0x1cbc291872a92bb 0x1e9444987b692fb 0xb3c2ec897f85fe) (w 0x8c41168135043a 0x10c0ff83410c8e 0x4941c883df0212 0xe1430d87fb0c1a)) (q (w 0x18ec31e863f0666 0x2574194889912f6 0x25f4276850702e6 0x225c0f2859b09c6) (w 0xbcc17a84e312ce 0x4d60f2859b05d6 0x1d120ffc52b12d1 0x2118c7490a46))) (q (q (w 0x5e412b878712fe 0x25744b6887b02de 0x18f4317866912fa 0x166c0ff88ab0fe2) (w 0x1514420400183ca 0xcce3e987d70fa2 0x1e743e58409105d 0x240c19985230fc2)) (q (w 0x444b82ef1172 0x18bc40788f30722 0x7942cd82311156 0x13a427684e3026a) (w 0x166c17a89668003 0x4d4118859a826b 0x405e80b709c6 0x2192000c4e903ca)))) (q (q (q (w 0x1ea42948017001a 0x5400c41358fa6 0x8c63d88017001a 0x128a199c5230a5e) (w 0xccc09a45d98782 0x186e291859a826b 0x1d7c30d84e30eb5 0x114000814709d2)) (q (w 0x1b3c30d86d28003 0x40f284e309d2 0x1e8c3524001808a 0x1a960bd8324808b) (w 0x16f43d1c4e90f81 0x23bc02248418f8a 0x148c254857b0afa 0x1e543df87c10c36))) (q (q (w 0x138c27684e90f7a 0x19f2000c0011082 0x1ed400b800d002a 0x210618682ae8f6b) (w 0xa0415b830d0559 0x225e1ac892a90cb 0x1f7c276879f0fc6 0x1f543ed84a909d2)) (q (w 0x16dc2dc489989c6 0x22624aec47d1006 0x170438a40018002 0x16f438a48998dfa) (w 0xbac45586f892cf 0x1bf24b4c7090d7a 0xf542bb496d85d6 0x1b6412f897a92ff))))))) (q (q (q (q (q (q (w 0x1c2c17982f50dee 0x1c4c38887150b7e 0xa6c12f86f69303 0x1c2c0dc853102f6) (w 0xcf42df84c90986 0x18bc40788f30e2a 0x260437c80bd1156 0x1374386870f0952)) (q (w 0x1c4c4b387130e22 0x128214dc7131132 0x1c2c23d88998812 0x14bc36c896512f6) (w 0x7942cd82f50a3a 0x1bdc4b6825f0e2a 0x1c3438784a910ee 0x21de27384dd0e06))) (q (q (w 0x15144b3c4830b61 0x14a428c89650e1e 0x1c4438a81e50b36 0x5e443d487790ee) (w 0x97c09984190be6 0x1bdc17c89650036 0x141c29781b903c6 0x166c0fa84c90472)) (q (w 0x7943bd84d7067a 0x1a0c47983910e2a 0x18bc316880f0c3a 0x1bfc382831d1156) (w 0x12a437d86f9017a 0x8e618688928037 0x203c36c89030e16 0x7944b4862f05de)))) (q (q (q (w 0x1bf435e87090e2a 0x1c0c386870f0036 0xa6c43b84e709ba 0x435e87090e26) (w 0xbfc352870a8037 0x1c3c2a285b312ba 0x1fc431e871503ca 0x106638386931156)) (q (w 0x1c540f288b50e1d 0x6c38884190dfa 0x1c4c14d88770df2 0x600087090d7a) (w 0x1c8c34a871d0c99 0xa6e25484c48037 0x10661d383a90915 0x1bac06480db0d15))) (q (q (w 0x1f1c2e187d68917 0xbc439445f38fa6 0xbc4397461d8dd6 0x5e4194462d8de2) (w 0x1e3c326469584c2 0x17143e7471d8d72 0x14541be866e8e53 0x14562e6872886fb)) (q (w 0xf82337c0f7010d 0x20142c64729867e 0x12c40fa84d490ef 0x226623e889892d3) (w 0x16c24b6c54512b9 0x1f624bdc5430b02 0xd024c0c79d1076 0x32434b49838c92))))) (q (q (q (q (w 0x554246498581b6 0x20ec3a9414f829e 0xe3c1dc41558eb6 0x5ec220849107ba) (w 0x26262e1895c930f 0x198a4c5c4a91029 0x19ba4c6c6ef0192 0xd6424f83ff078e)) (q (w 0x26040fb847d0812 0x17443e9879d0fb2 0x162c35a87b10bae 0x19be1ac893a8ba3) (w 0x170c4c7c7970f92 0x261c01a89089323 0x1a5634a896f02f6 0x24262e889910be5))) (q (q (w 0x1f443bc896d0fad 0x22ea3d4c7a90d5a 0x22ee3e787a1078a 0x21ae36b886b1255) (w 0x1b1c36886d30952 0x225c3e2496d8d9e 0x1f043df84a90f2a 0x95c34a49878f7a)) (q (w 0x229434485ed0c86 0x1a1c33384190d0a 0x1dda12bc4410b1e 0x1d9c3b887730cde) (w 0x22e417482570ede 0x163c34288a51206 0x22643f042578882 0x95c3ce85d10f96)))) (q (q (q (w 0x17462f987a88833 0x13b4274841904ae 0xebc4ae469589c6 0x12a42a2892b0926) (w 0x1ea444c82d68f53 0x138c48487a9931e 0x52484c4e909da 0x15040148335068a)) (q (w 0x134c1b888cb06d6 0x102441d835903ea 0x1ee43d084a9078a 0x174c1a2c7dd0d76) (w 0x242445d84190b16 0x13a412b84190d2a 0x106600084e309da 0x188622486211039))) (q (q (w 0x23241a24695816e 0x1b9c37286ef078a 0x1bac37886ed0d1e 0x95c20c82e90d2a) (w 0x427484ed09c6 0x13b443586c684af 0x138c36786d10952 0x25b220cc4e90da6)) (q (w 0x13a427684e304ae 0x13a427684e3130e 0xcf428384c284af 0x203c34288f30b1a) (w 0xa54347c62f0fea 0x1f4c3ec80bd0952 0x26443d4486b8e92 0x22ee1a287ce8f53)))))) (q (q (q (q (q (w 0x24e22e8c5d10f52 0x225c3a647a98882 0x1d1439d87470952 0x13b443585d10f52) (w 0x261c20c84e309d2 0x13b4271800104ae 0xa1c2bb425789d2 0x19bc3b1441987b2)) (q (w 0x1d6c3a9875d0ebe 0x138c27684e904ae 0x1746220880a84af 0x218a17ec5c705f9) (w 0x2632405c0f507ae 0x239a435c6ef01b6 0x1fa244bc0b702e6 0xa4a464c685114a))) (q (q (w 0x70c408c58d1022 0x15b41fc48e78a1a 0x24e62b883ee9213 0x13224aec47d1051) (w 0xcd24b6c3491272 0xac24c3c28b051a 0x231a4c6c2810576 0xc2415682af03ee)) (q (w 0x11ec25048c7857e 0xc41aa49918896 0x26561f583ed1327 0x12324cbc3c506e5) (w 0x19a43338103126e 0x21fe43f8296926f 0x21fa461c27b1185 0x23ca00ec01d003e)))) (q (q (q (w 0x1fc43fd82970046 0x2e400e81090c16 0x8e1de83a4803b 0xe96192884d1155) (w 0x208a43fc8070b19 0x62c073482382f6 0x186a073c11b0232 0x12a426b4999828e)) (q (w 0x213642682949337 0x4624cec03306a5 0x267e06b83ef0052 0xfaa4d0c4af0aed) (w 0x267426149a3879e 0x15d40b48944933b 0x249e1ff83fd124e 0xad24d2c33f11e5))) (q (q (w 0xaba4d3c28b03ea 0x15c447c49239246 0x15d42d382ae9353 0x169e07988f907fe) (w 0x8422f3c5e70cc9 0x163a4d5c025005e 0x6e44a14837906e 0x5640ae89229287)) (q (w 0x26b621b83ec9247 0x3a415849af8156 0x9840be83289363 0xe5421c864e84c3) (w 0x1532327c58f0b1a 0x12322a6c0b10176 0xd642d149b38882 0x26d60dc84c88b47))))) (q (q (q (q (w 0x26be14a89af0b1d 0x16324dbc17b0651 0x9cc2b0450b8a16 0x3f44a882949373) (w 0x5a42d940fb81f6 0x16c207ec5450b62 0x192a4a8c47d0b86 0x21a325c56501fa)) (q (w 0x13740aa41818302 0x7cc37d415589ce 0x1bea0aac4e902aa 0x13543a981f309da) (w 0x7cc26c49bb8bfa 0x138c3a986fb06b2 0x26ec254875b09c2 0x1d8c0aa875f0a8a))) (q (q (w 0x12bc26a49bb8eba 0xb0c10649bd8a82 0x12bc2fe42c384f2 0x6440c049bf8a82) (w 0x6462a289508303 0x27060e181c504cd 0x23b24e1c5bd10cd 0x178a476c32501d2)) (q (w 0x1244246808f02ae 0x56408c45e3847e 0xd644ae49c5823a 0x9bc187864a938f) (w 0x3f62bc80fd10ce 0x219e22280b5115d 0x272607984071069 0xc2404380f10565)))) (q (q (q (w 0xb1e163827704d6 0x38a284c5090b19 0x10d24e5c015001a 0x25fa052c3d9014a) (w 0xd6426c43d98b06 0x273e1318322939b 0x1e0a4e8c93f0c35 0x1fc414946e78dce)) (q (w 0x72c19b84d68f07 0x23fa4e9c4a903b6 0x111441b48ff851a 0x83404a821093ab) (w 0x2766145833693af 0x46a4edc4410b1d 0xac24eec117004a 0x16d24efc28b03ea))) (q (q (w 0x20f24f0c47b0b06 0x8f42ef483d8806 0x5f418f82cd0352 0x8f602e82148353) (w 0x221c198815d0b69 0xec42d8415d810e 0x201440e431f8766 0x179e2f3848c8bbf)) (q (w 0xc3e18785490b65 0x278e01c803d0425 0xfb41f580cd0669 0x279e1ac836e93cb) (w 0x27a63b8825f0e59 0x27ae3b5825f0e4d 0x27b60e481d70c89 0x179e0bb84430bcd))))))))) (q (q (q (q (q (q (q (q (w 0xab4109805d0611 0x7cc15849ef93c6 0x3742b883f093e3 0xa2c47549f391a2) (w 0x27d627d857691d7 0x84e10680270425 0x27de0f883170559 0x9fe10689d704fd)) (q (w 0x111424886810b25 0x324151468182ea 0xbfc47549f9850e 0xec01e82b093f7) (w 0xfb41ce835493fb 0x114c00649ff87de 0x27cc2558a0188c6 0x163a4f9c8d106a2))) (q (q (w 0xaa42004a03900a 0x75c19c4a058b76 0x15d41514a078392 0x1a02504c3d3140e) (w 0x59415643b7876e 0x142432746818562 0xf5c07a84009417 0x283e19e84c8941b)) (q (w 0x7be25881ef09a9 0xfb401880a30675 0xc4c1564a1187d6 0x842189c28903e2) (w 0x21a509c9d700c6 0x19d250ac309128a 0x832031c08100c6 0x7c41358063004e)))) (q (q (q (w 0x15cc50a40638cea 0x15cc0f989ee8ceb 0x19d24f7c1f30c26 0x27bc26b827704d6) (w 0xab2135c1f306b2 0x7cc4cd46758512 0x12740c9826c93df 0x15441ad83c7094a)) (q (w 0x5c00a864484db 0x115400b4a178f72 0xd241f74a198896 0x287604b80609437) (w 0x35450fc1d70545 0x1ee40068a169443 0xd6e01f835a942f 0x1e323a8c7570ea1))) (q (q (w 0x12bc3bd47258e4a 0x7fe0ff897c8eaf 0x2612199c51d0665 0x148c43c477b81be) (w 0x25f629288ee8f1b 0xc3a477c4a911dd 0xc64491430f8b8a 0x18e15e80629247)) (q (w 0x233a459c40d1165 0x27f442848cf91ae 0x1c763db871c90a3 0x284207ec5bd01f9) (w 0xaf413548d78ae2 0x178e20d85e284d7 0x9b20aec31f02b9 0xe0c29f426d807e))))) (q (q (q (q (w 0xecc26c431f8a6e 0x160c3a84537875e 0x20f229fc5850b02 0x2041364751879e) (w 0x51c228859a8103 0x20f649c84c284db 0x27fa4c2c5710985 0xaba500c3ed1402)) (q (w 0x15ac42e4a11857e 0xe1c2c44a2389a6 0xc6a2c4c4210712 0x1a0415681b7048e) (w 0x173c30380ea848f 0xa662f482988c0f 0x1f722f4c5170989 0x14142a0c5410a86))) (q (q (w 0x289e1ad8400944b 0x28a62b3839b0ac1 0x142c0dd85dd0c9d 0x193e05883de8377) (w 0x1c2c389844312c5 0x166c29882f892c7 0xd2c06e83ee8a63 0x1f4c272879c9457)) (q (w 0x137c2758798945b 0x14cc00b4a2f945a 0x14cc474451f8a3e 0x19643a441cf839e) (w 0x70c3e846598e22 0xf3c2bb41c38e8e 0x1c2427187bc91d3 0x1b4c3d487ca9463)))) (q (q (q (w 0xca2519c7c10e92 0x138c37c47918f22 0x11b43884a358e8a 0x28e62b88400946f) (w 0x1eb251dc5370f59 0xc342dc4a3d83e6 0x15ac2b88a04947f 0x1ee43d6892b0a6e)) (q (w 0x1ec41d783b10766 0xec62e28a3e875f 0xac21d9ca3d1475 0xaec151453781da) (w 0x5d448e47ad8502 0x1ee60b680008f63 0x252e19f850d1295 0x784502c3d30671))) (q (q (w 0x13a41d74a3b83a2 0x87e10f82d0875f 0xebe1d783b30e0d 0xca21d9c0f31319) (w 0x26d20bec17d04ca 0x108c46b4265867a 0x218c41489350076 0x12c42b88359080a)) (q (w 0x114423086e68e0f 0x114c3da46e788ca 0x26d63e186f308c6 0x7fc39885270fbd) (w 0xfb4018898683ff 0x28fe1e2836a947b 0x3aa48ec1731239 0x49e05081270c06)))))) (q (q (q (q (q (w 0x1e6a301c34d10f1 0x22aa520c7d109ca 0x10143f348219042 0x18a631488f09487) (w 0x284a216c42d0aed 0x23c625489d3119e 0xfac1f6886d1325 0xfac01883ec9327)) (q (w 0xfce01283f2948b 0xdca523c0bd11ed 0x1460288347077e 0xd1e02b834713cd) (w 0x60a1dfc4411295 0xebc0434183875e 0x205e1d78816810f 0x9ba40dc3af1035))) (q (q (w 0xebc428426f875e 0xb861d782e090a3 0x221a440c3af1101 0xebc2db4887875e) (w 0x2661d780988b6f 0x5a184c3af0611 0xebc00a4017875e 0x361d7800c802b)) (q (w 0x230a4a5c3af1311 0xebc46348c3875e 0x3f61d780fc918f 0x249a0c0c3af0301) (w 0xebc3254927875e 0x26261d789f28c97 0x272a4f9c3af1429 0xebc16349cb875e)))) (q (q (q (w 0x28561d78a18858f 0x213a28fc3af0a3d 0xebc135484f875e 0xebe1d78a0084d7) (w 0x1164500c3cf1485 0x75425488129433 0x1f1405587389027 0x109c41588ab052a)) (q (w 0x13dc2c68a170d12 0x75426285070a66 0x3421044278ad6 0x15cc2558015071a) (w 0xfa426684c3035e 0x1fc440289ae835f 0x13de2c1896487d3 0x16da4d7c5810f69))) (q (q (w 0x11f444985b10102 0x8fc2f74081807e 0x5f41948a4982a6 0x208c47b801d064a) (w 0x18bc33480bd02f6 0x5f645587f50c7e 0x26da47bc54509a9 0xbfc1924a4b84be)) (q (w 0x182c0558102949b 0x1e721f4c3e901d2 0x5f63ca879302fa 0x20843dd89a50f8d) (w 0xf415947938f76 0x1ea43e248218076 0x1ea43b54a4f8fc6 0x13943ea4a518eea))))) (q (q (q (q (w 0x21a272c7130f3e 0x16d42d984850a92 0xfc1fe4a538b6e 0xa9c26b4a558076) (w 0xd641e787070aee 0x148c0dc829a854f 0x138c3f887d7052e 0x1f1405e8a470c16)) (q (w 0x17542e98595054e 0x3a43bb87cf0fba 0x174e27187d6854f 0x20a449a84230fce) (w 0x108e3ee8359079e 0x51c3eb89d10fc1 0x1ea43f184e309d2 0xa9c21187c5017a))) (q (q (w 0x1f3c3ee8359124e 0x108e27687a0854f 0x261c4bf42a7854e 0x12a44be834d142e) (w 0x17564df86bb0f1a 0x17544bfc4e90fc1 0x1f8c0f284e30fae 0x1f7420287c50f52)) (q (w 0xa9e3e782a70846 0x13a43eb83450fc1 0x295e211835d09c6 0xa3c1648715054e) (w 0x1d5c4e542a781f2 0x290c1f7846108ca 0xd6420283cf0692 0x151415484d894b3)))) (q (q (q (w 0x120c52c846d1386 0xa3c1ac88631052 0xa9c20283cf01f2 0x24dc317829494b7) (w 0x290c1f784370156 0x5ec20283cf0692 0x297627187d0926f 0x296c3b887c9126e)) (q (w 0x14a41de855e94b7 0x1c444b285bd0a8a 0x296438684dd0eae 0xf3c20283f90906) (w 0xa3c52d86830e1e 0x186a52cc2a701f2 0x13a43ce4a5b8b7a 0x8d417c4a5f89da))) (q (q (w 0x1314169856108ca 0x148c4e185450c36 0xf3c2bb8a5f0b7a 0x8d62548579051e) (w 0x1e62169c4ed0ecd 0x8d4530c4ed09c6 0xb5a11ac2a714b2 0x1e6a11ac23514b2)) (q (w 0x139c3884a6389da 0x18e41a8878d14cb 0x12a42bb828b051a 0x1c32533c3cf0e1e) (w 0x1c0c5338a6989c2 0xa9c2bc8a59046a 0x6e42838810846b 0x204625488d31142))))))) (q (q (q (q (q (q (w 0x296621b80ab115d 0xd444c34a6787de 0x29ae01f83cf07e2 0x11d43218a4d0b75) (w 0x10dc2c788370d12 0xf3c0bd857714d6 0x98c12c81fe949b 0x22840dc88110f22)) (q (w 0x7fe25b84a911a6 0x1014131ca671485 0xd240ff87db079e 0x1e46144857683ff) (w 0xfc2535c4ed0f3d 0xa34312835101ba 0x2092536c6e50516 0x5c3124a6f92d6))) (q (q (w 0xfc41a8834f002a 0xf642c08a6f0156 0x1e7c4338a6d0aee 0x29b61e7817b09da) (w 0x26dc0fec1fd0525 0x163c34486431056 0x29b421b8a6b14df 0x298c0bd81ff0952)) (q (w 0x28720ffc17b03fe 0xd641b7836b1456 0x28761e78349080a 0xb4a3c8c5850f21) (w 0x1dc443386e1143a 0xa9c07c81ff0eea 0x1b86276879683ff 0x7fc3e687c91022)))) (q (q (q (w 0x138c3ea41ff846a 0x218c1f483ec94db 0x29bc21b83cf080a 0x11b21f4c17b14da) (w 0xfa452e4a6f9256 0x7fc11a877914c2 0x29c6271876e87d3 0x255a0ffc1ff07d2)) (q (w 0x21e40198639130e 0x163417f85070536 0x1c3c31f8685064a 0x1b8c28b84f687d3) (w 0x6e4055829b149a 0xfa43fa8293052a 0x1c4449d854512d2 0xa3c16484e70486))) (q (q (w 0xf3c0bd82a701f2 0x1bf440887030952 0x28ac31c42c98e1e 0xf3c20289691016) (w 0x2936270870287d3 0x1374388854507d2 0x1c3c36c82c90e1a 0x7fc389870b10ce)) (q (w 0x17920ffc2a7046a 0x3ec194823f02a6 0x8d633787c081f7 0x5ec05e896b1045) (w 0xfa627687948593 0x13a416487bf046a 0x8d41648a30846b 0x260a11ac1ff054e))))) (q (q (q (q (w 0x291c47980fb06c2 0xca4334880f011a 0x208c426862f087e 0x1c1425b88ab124a) (w 0x5ec00e80bd0d22 0x270c26e871081f7 0x13842f742c9862a 0xc0c411823f011a)) (q (w 0xb2437d83a510f6 0x7438980fb0e1a 0x1c2438780bd0f52 0xa9c0bd82350e0a) (w 0x13a43b940fb83fe 0x23cc19e878d046b 0x1dc4455862f101e 0x1dac37e8a5114e2))) (q (q (w 0x1f2a07dc1ff01f6 0x263c3e541ff89d2 0x138c3e384ed09d2 0xa9c07d82c98e16) (w 0x10fe2a2855e81f7 0x12de2df85c30fbd 0x1284051814301c5 0x115c3a883fb148a)) (q (w 0x28e23e83cf0806 0x28c3df85450f81 0x50e23e85790b62 0x17962dc82a909a9) (w 0x1f6c4b5c40f138d 0x260e25b81430f86 0x29ac07c828f0285 0x3e414784b71306)))) (q (q (q (w 0x50e27480fb054e 0x25ae3e0896b0fb1 0x190c41581fd0651 0x10dc0b6858f0d12) (w 0x11f4204849d094a 0x7f64b585c3078a 0x17924b5c4ed0f39 0xfec1ad85450952)) (q (w 0x170c1e784031052 0x25ac53083e908fa 0xa9c274814303fa 0xaa4448414381f6) (w 0x27441ae87d91302 0x102423e85791126 0x1f6c33787de83fb 0x12720fec4b703fa))) (q (q (w 0x2f423683c5127e 0x1024153847d0286 0x12dc05e81fd01f6 0xa9c07d814309d2) (w 0x179649f899883fb 0x12dc05e8a5f14d6 0x16c42a28a4092d7 0x25ac2728a2d0af2)) (q (w 0xa9c25b81fd08fa 0x7f607d814309d2 0x11f424ac4090929 0x170c2f987d9130a) (w 0xf1421f44b78912 0x25d64ba882492d7 0x252a25bc4b71131 0x297c16b82430a8a)))))) (q (q (q (q (q (w 0x141c4ba816d096e 0x1a14479858d067a 0x10dc31787f5101e 0x22bc271884d1156) (w 0x50c05e84e903fa 0x28a0a1c0fb054e 0x115424e40a38b7e 0x20a41ac82d283fb)) (q (w 0x12de23e87710806 0x16fc2d885450469 0x22be23e87710af2 0x16da11ac5c30469) (w 0x8d424e85b5078e 0xfe41ff856d0076 0x11f43b883590812 0x1dac4578775025a))) (q (q (w 0xa244464235896e 0x50c11a82d2896f 0x1c0a0a1c0fb054e 0x20a4341823589ce) (w 0x3ec153847d0806 0xf2c0fe42d38286 0x16042c185b712ca 0x170c2a289510b72)) (q (w 0x100c52a82d30e22 0x50c23e870f079e 0x1ee20fec0fb054e 0xc5449283a5086e) (w 0x15e42df889305fe 0xa9c37e80f90e26 0x7f438480bd01f6 0x1a0c4b040fb8286)))) (q (q (q (w 0x141c43c870c854f 0x23cc2c6833d0972 0x18bc3fa880f0d0a 0x7f438480fb1156) (w 0x11c207dc1430e1e 0x288a0a1c27d0792 0x7f62e283590a8a 0x1912169c5c51169)) (q (w 0x24d41458451148a 0x10141ac85771016 0x243a1d2c3cf0e0e 0xe943d080490f62) (w 0x174a1d2c7cf0fba 0x1bd407c87dd143a 0x3ec1d287e310ce 0x108a1d2c4230f9e))) (q (q (w 0x1f143ee80f9143a 0x174c3f188670dea 0x1f3c3e283a50b2a 0x1f6c50e8a6a874b) (w 0x290a3dcc0f905de 0x228419983cf08a2 0x272c41e488d8952 0x10142a1826d08c2)) (q (w 0x1f6442e85230c36 0xa3c1a484e9111a 0x217241ec5c101f2 0x14bc434488d8a96) (w 0x1ec2487c461115f 0x1e7437889358092 0x1bba4a5c0fb05a6 0x13a44a5879b126a))))) (q (q (q (q (w 0x120c006868a926b 0x16d42a5828d0516 0xf3c186885d0aee 0x170448787c90952) (w 0x252c41e89349297 0x13a43ef483d81f6 0x20f43ed893585a6 0x1ee61d280fb0f72)) (q (w 0x20f607d81fd08d9 0x5c4a5c00d0cc5 0x20f452e4961802a 0x1bc418689c292eb) (w 0x1e7432c86289303 0x260445a80b5051e 0xa42314c0fb0b82 0x1bbc02480b502ea))) (q (q (w 0x13a4314879b0386 0x3ec177828f12ea 0x270c26f87ca8523 0x1f24314c7c7061a) (w 0x1ee453680fb0522 0xb4c52f4291874a 0x294a32cc0fb1022 0x10145218a550286)) (q (w 0x17142da8483079e 0x5c19a4143861a 0x22d61c687b9802a 0xb5a4bac351069e) (w 0x13a432c87d90286 0x50e14883a501f6 0x20f407d82d3145d 0x50c52e8143074a)))) (q (q (q (w 0x1f2443386ee8287 0x1324013836c8523 0x1141a688ef0736 0x12a41ea83d70672) (w 0x196641d803d06b2 0x50c3df82d30f45 0x6fa0a1c3a501f6 0x269c39880e9104e)) (q (w 0x32c024867d039e 0xfc43cf80ab01ba 0x1ed44da830d143a 0x32e4ba813301f2) (w 0x149c4b4800d03c5 0x132426185450a4a 0x25d42b5828f14be 0x37640885810b06))) (q (q (w 0x15b42b580fb0196 0x50c2c085830af2 0x5c0f140cb874a 0x101429285271456) (w 0xb5c43088a10fb2 0x15ac14780cb09d2 0x50c2c185810ada 0x20f453040cb874a)) (q (w 0x32c52e80cb074a 0x1e7c20289e68197 0x1bcc3d880410092 0x32c2bc80dd0f9a) (w 0x50c2c0858312ea 0xa443ed40dd874a 0x6fc06e8a6c837f 0xe940a185790196)))))))) (q (q (q (q (q (q (q (w 0x22e44338778839f 0x32c0df80dd039e 0x32e1d281430af2 0x7dc234818104ad) (w 0x1e5406ec83b11de 0x1ba441684ed1462 0x1f0c0228867061a 0x160c06587bb0f7e)) (q (w 0x15bc2bc85850b02 0x3ec07c83a50286 0x3ec17787e28197 0x3ec17789348287) (w 0xbbc3ed41cf8286 0x3720e7c0fb039e 0x1f6c3da8a6b0d6e 0x15e42c285810b06))) (q (q (w 0xf6c07d80f9039e 0x3ea06ec1430196 0x37606e8a6d05de 0x162c1ed8a4f0f9d) (w 0x32c3d480dc8287 0x1f240fe81fe839f 0x32c06e8143039e 0x1ea4370414381f6)) (q (w 0x37606580dd0286 0x1bd40a1c4431249 0x37406580bd0f9e 0x2f40a188b8839f) (w 0x1f620a1c0dd0196 0x23ec32b41e389d2 0x5c34541ff9206 0x21a2148c015001a)))) (q (q (q (w 0x120c148852f127e 0x15e442e85b50a96 0x1f243e6830d0b82 0x32c05e80fb0286) (w 0x1fb414b4143839e 0x50c41e81ce852f 0x70c14b86ee874b 0x29820e1c0bd051e)) (q (w 0x3740a181c3074a 0x18a43e641c38196 0x73c0a181c30f92 0x219c45c414381f6) (w 0x70c15586ea8387 0x32c05e80dd0286 0x15dc51e89a28197 0x37622b83cf0806))) (q (q (w 0x245c362851d0c05 0x175441d83591016 0x244c3ee84a90812 0x70e3f184230287) (w 0xfaa0e7c5c70471 0x1ed44ba840308aa 0x15e42c085830f86 0x22ba14bc1cf0ada)) (q (w 0xe5c43c43a588b6 0x24fc17e44698736 0x16e42a7881708d2 0x1adc3da830d08fa) (w 0x15e42c085830fb6 0x171c14b80bd039e 0x32c2e981c38386 0x15e411c429781f6))))) (q (q (q (q (w 0x100c46f42398b8e 0x15b424a84e485fb 0x1f6c186847d1126 0x70c14b85c70472) (w 0x29120e1c0cb01f6 0xa2c322835114ce 0xf3c2018577051a 0x21a11cc7dd0952)) (q (w 0x108c41d83c703ee 0x1aec25384a108fe 0x17344bf42978fba 0x108c1ac885a892b) (w 0x102414b44e58fba 0xaac37a81950846 0x13943e280bd025a 0x32c07d831d092a))) (q (q (w 0x103c44542978386 0xeec1ad449588aa 0x1002272c3f9093a 0x95a2e6c049129a) (w 0x73c14b4603902e 0x268a0e7c0fb0196 0x128a314c40312ea 0x153c4168469102e)) (q (w 0x11f42dc87bf008a 0x62234c6290b8e 0x153c3014657802a 0x18a42e3847d0b72) (w 0x1e6c33485cc8dd7 0xa5444c862f06b6 0x11f42e386ef032a 0x173441686ea8b9b)))) (q (q (q (w 0x3e423480bd0556 0x16142b6856f0386 0xa5c0e785830b02 0xfba234c0fb0196) (w 0x116420189751396 0x15143d146eb88aa 0x1efc2e3847d0b72 0xa3c234812d0dd6)) (q (w 0x32c07d831d01f2 0x160c2c0856d0386 0xa5c1868297039e 0xa5e2e981cf81f6) (w 0x205a234c5811119 0x100c17e84e50a9e 0x272c2b6847d0b8e 0x20bc52a8739032a))) (q (q (w 0xf3c20185b90b02 0x3e4147847d1126 0x180a0cac5c713c2 0xbf63e8854f105a) (w 0x28b441688171131 0x11f42dc854f0a8a 0x171c0e788930ade 0x139606580fb052e)) (q (w 0x13943df82ab0b99 0x161417e856d09be 0x11f42dc88930ade 0x73c14b81950b8e) (w 0x3e407d80cb0386 0x1efc47384e48557 0x161417e82ab017a 0x11f444985b90ade)))))) (q (q (q (q (q (w 0x73c0e180f9032a 0x3ec06582970b8e 0x65607d8297061a 0x3400a83371051) (w 0xaae22a8403142a 0x1efc2a288e70f81 0x16e42c082ab0f7a 0x171c4f0847d1126)) (q (w 0x654186831d025a 0x32c0e181cf052e 0x258c3a740cb81f6 0x120c4b2890f0e12) (w 0x11a418685790b6a 0x1c5438787130b82 0x1c32096c0cb01f6 0x1c44096819589ba))) (q (q (w 0xc3438787131386 0x4b6065871501f6 0x28a20e1c0cb0469 0x160c242896504de) (w 0xb4c23485b9007e 0xc342e285451276 0x3e450e81c2839f 0x1c2c09688670db2)) (q (w 0x1c5438781cf0e22 0x4b20e1c0cb01f6 0x4b6065870b0f52 0x137438881fd1499) (w 0x4b438481c30e1a 0x32c38a80fb0e1e 0x70e11a8710825b 0x16e42b68545054e)))) (q (q (q (w 0x4b42e3847d1126 0x32c38a870f061a 0xa344ec40cb81f6 0x25d42c3822481f7) (w 0x274c0db84c90492 0xfd407a8427066e 0x244c3f184d509fa 0x266c46880fb0aee)) (q (w 0x1f7425480cb03e6 0x6ec149412d879e 0x201405c80af0e66 0x18f442688130fe2) (w 0xbfc12783250aa6 0x13f43f1812d056a 0x234407d85771226 0x1edc3c786b9079e))) (q (q (w 0x13544cd877702f6 0x1f7425480cb03e6 0x73e1eb85768377 0x21d4499898713a6) (w 0x139c3f085230f1a 0x1f143d487e31226 0x12a441d87a10376 0x32c3ee81f30d76)) (q (w 0x184a11ac8a90377 0x7cc11a87a10e0e 0x8d63e780cb0fba 0x15c3f8865b041d) (w 0x3d452384210c16 0x15e05e80cb01d2 0x15a14bc2e50de9 0xa9e06580f71186))))) (q (q (q (q (w 0x5a42f382970635 0xa9c44f82b508ea 0x151c2b885730962 0x1aec1ac89cd09ae) (w 0x13743f080bd03e6 0x1f143d487e303ca 0x1f3c0dd87d7046a 0x15fc3ee80cb0eee)) (q (w 0x22a20ddc7cf0376 0xaf447f823591e2 0x9ac3d080f903e6 0x1aec3ee80cb0376) (w 0x23fc07c82348377 0xaf435d826b0f42 0x8d606587dd03e6 0x19a431f88ed0205))) (q (q (w 0xa9e14a862f0fea 0x87a172c9750991 0x3fc07581270006 0x99c039808d060a) (w 0x194c30286190c3e 0xe5428884390bf6 0x247c5058509047e 0x26dc192858d0b1e)) (q (w 0xe14334863f0d0a 0xa54313862f0fea 0xe0bd80cb03f6 0xf3c34289ad0b1d) (w 0x13c4168421f880a 0x10e446c864d024e 0x247c0a9823f072a 0x26dc192858d0b1e)))) (q (q (q (w 0x19a431f86850206 0x18bc3fa8047070a 0x5ec14a88250c4e 0xf6c37389b4808f) (w 0x7cc07d899a85fb 0x139c26e8798884f 0xc5414482b489cb 0x25d417e89208a13)) (q (w 0xa9c1ec80ab016a 0x234426a84270a96 0x32c0f981bb0952 0xa9c05a82fc8a8f) (w 0x1d5c2b984b111ae 0xd6452a886309ae 0x32c0f983cf080a 0x1f4c270879c85fb))) (q (q (w 0x151c17e855389ca 0xa4217ec17b0376 0x12c446b854788c2 0xfe426b87570906) (w 0x10141ac8a5510c6 0x139c3cb457f879e 0x1f2c0f9857f0b0f 0x6ec06582fd0f9a)) (q (w 0x215449b87e485fb 0xbf617e87c90fb2 0x14ac00681e9041d 0x159c2b08a29012e) (w 0x294c2d8827b0906 0x13843cf41e98b7a 0x15ac25481e90faa 0x25a44de89cd09aa))))))) (q (q (q (q (q (q (w 0x1514249828f03e6 0x12fa107c0cb0376 0x141c0e282930cda 0xdcc2b4872d067a) (w 0x9ec02e83c910e6 0x24dc52a87d114a6 0x16f42bc80cb080a 0x243431744bf879e)) (q (w 0x2d448e829506c6 0x5ec21b84650dde 0x15fe27087d088cb 0x12fc3cd84651332) (w 0x83c3ed87c90b7a 0x15da107c1bb05fa 0xbf625488d1084e 0x6ec3ba857912b2))) (q (q (w 0x83c0658771079e 0x124c4b481e888cb 0x11943b98545137a 0xf3c0f9857905fa) (w 0xa3c10787710eea 0x32107c1bb0196 0x15cc2588421068e 0x135c3ab84830b52)) (q (w 0xd644e68a5507f2 0x7cc1e784051016 0x2ac1fa86a6868f 0x16ac1538975056a) (w 0x13542b785810b06 0xf3c254899b05fa 0x5ec2a980cb03e6 0x1f2a232c0cb068e)))) (q (q (q (w 0x6ec1a384650b0e 0xe541be44658196 0x163c20e822b09e2 0xb3c16682930b1a) (w 0x18f41c287f1100a 0x1d6c17f83250c76 0xebc1fa8509056a 0xf3c3d387810dda)) (q (w 0x1e0c25d858c8457 0xbfc192863d100a 0x1b941d783f5056a 0x219c0bd83cf09c2) (w 0x219c15380ab0456 0x13843e3422b82f6 0x15cc254822b0f2e 0xd1c26a89bd09b2))) (q (q (w 0x32c2aa820f03e6 0x8ae0dd84650a8a 0x1014131c34904c5 0xdf642a82a7879e) (w 0x10f21cac4dd0fa2 0x270421c8073011e 0x199c192823f0bc6 0x198434486870c86)) (q (w 0x17742c684290c46 0x6f425d80050bc2 0x2bc10f87f50526 0x1f4400180ab0172) (w 0x1eac3c286af054e 0x1c7a001c17b072a 0xfc44ba80058b02 0x11d42418837086e))))) (q (q (q (q (w 0x2be1e7828d141a 0x15dc1ec850312e9 0x12b40e581b70992 0x2bc33181ed0516) (w 0x2ac27087d11312 0xc1ad879b008e 0x1eac0df817b079e 0x8ac35787c90f0a)) (q (w 0x83c2c581bb0196 0x11e27387728007 0x7cc25484d50a8a 0x2bc270876e815f) (w 0xc3b883470ece 0xab2001c1bb0196 0x7cc18682bd084e 0x3ea057c4a911a2))) (q (q (w 0x15cc0f984d70426 0x15bc16985528173 0xc341a382bd055a 0x6ec00180af03e6) (w 0x147426540af8196 0x198c1a881db001a 0x3a41578573051a 0xa5431786690206)) (q (w 0x1bbc24180b502ea 0x15e4177890f0b6a 0xaf418688eb0b82 0xdf43ed41bd8196) (w 0x6ec00187c9037a 0x18c0c0420f815e 0x1f6413c885313c6 0x1f6c0df82a7041e)))) (q (q (q (w 0xaf40dd80f9037a 0x2bc3e480cb0006 0x10141a5837280c7 0xcc404d84770082) (w 0xa34427815d0cc6 0x216415982af007a 0x18bc334810301d2 0x2d40ba8295104a)) (q (w 0xbbc2da86ef090a 0xc3447585c10af2 0x22c205ac0cb057a 0xbb439688190a22) (w 0x1f4405a87db037e 0xc05787c900c6 0x54409340038376 0x15c4ac877280c7))) (q (q (w 0x2be0ab88d880af 0x139c3de883b02f9 0x1dac05ac7c109ba 0x6ec4e1800303f6) (w 0x2922093c0cb03e6 0x106c1928361011a 0x208c5238329003a 0x19a406581fb02f6)) (q (w 0x23cc3fa863f0cce 0x76455862f101e 0x137427381490edd 0x7cc093801d0ee6) (w 0x49e0dd89c30196 0x25a426a84a903d1 0x1f405a8545137a 0x7ec147876b1092)))))) (q (q (w 0x15e406581f30006 0x6ec09383170632 0x27402b84008293 0x16bc2b885730962) (w 0x17426b836d0a8a 0x7cc1ac883b139a 0x23cc19e85790196 0x524455862f101e)) (w 0x15e09381bb0b6e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,66498742336053757865033852),(1,123159596933145),(2,1148547112965390514),(6,128657491853445),(10,128657491853459),(11,128657491853475),(12,1080952980809744496),(13,425883413369146834369548369936),(14,436895897461628953),(17,72846488485888830138253452),(26,153933775577095),(34,1053962173800874068),(35,131954280833088),(37,9740205152083120300036),(40,972890232943943813),(43,5132021625729284817247325238239257),(48,756688309946753156),(49,49479902519319),(50,900812294115631236),(52,25942680003081725013854013281011702741382419578886),(61,14351918195407746891782),(64,42540468503563585627910612355062071495),(67,95668115996806),(76,105015240040582),(81,9408979012006949847192),(82,9224371956933029175443),(87,28714866191681607038009350),(90,39881525635102670380544075697473519641),(92,1040432681006268585),(101,11274723353),(110,9335178525463790919814),(115,35893456212645044486814573693890527364),(117,152834129715218),(125,13356130436),(126,77078356138428424200396934),(144,2629913),(145,1026915284316102803),(146,124834135071054884078067732),(147,626467483609491304544245030937),(150,9371977430867242295321),(152,119859250946199),(154,9335119983066211024996),(161,1144053408942792905),(163,17181942011),(164,626467483609491253416081924121),(165,9445818456959444811977),(167,1585320401322631191),(170,127006076182586),(176,860289793879400594),(177,1004422574141300882),(181,9445881516150522347721),(193,1013405584475791494),(200,1148555360108077281),(202,125355600781352),(209,1008911880453062808),(210,1040450274668626070),(212,28683051324940164433770421453618362038192623894532),(215,619041354715651601708825092300),(221,139653009547289),(225,131954818482216),(231,137454121533587),(241,16108011561),(242,16980598869),(245,1139531116543770772),(247,130857387237539),(252,1035923583082487970),(254,1148550411634417857),(255,3579051196402905620505),(259,68725181423645),(273,13422878761),(280,1080992568060772464),(282,139650929172505),(284,76776013949013831390830645),(285,837765198806908986),(286,7416419876731041906833),(289,13423149191),(291,5152291646260583638624675682353315),(293,1035932928931324066),(299,66498742336053757865033769),(301,90673421170501635002310673),(304,1441205211434917905),(305,69218973125759545618964533),(306,125909248548901),(309,1040442027794571398),(310,1153060608667246805),(311,1085473624947933318),(314,12953575568),(319,594269254085509574181585731748),(328,1053965472738410592),(331,139654956802076),(332,4612172457768235859988),(333,129757876101284),(341,8634089658472852046037),(353,8892199937773231456420),(355,7121240442505805373574),(356,140202766303328),(361,1148555360108077249),(363,15436677288),(368,7010591506009181782074),(370,8634107675070183415972),(382,9224412494277075681449),(387,138004683088038),(388,106115691053190),(391,1148555360107765935),(393,102816686661801),(399,1135039063399366828),(400,19647332181193240051105812),(409,1139541013222342768),(410,887298196832829572),(411,109412279795844),(412,950348591616016516),(413,1022406185653944452),(416,11953940561512800755716),(418,1144046811873026120),(419,1148544912868319401),(425,954875284611965060),(426,1026932878649892996),(427,68916741666347340694356100),(429,15436677319),(447,923326993851793540),(450,3383611),(451,986377388634980484),(452,1058434982672908420),(454,128657491853447),(456,186922681606164),(460,995414278663643334),(466,9445881522747860590797),(470,1008921229187940496),(472,1148550412104351937),(473,12148064409),(475,37783101313559911037378585),(476,12396716465226405969936),(479,4612194980717128228937),(486,192420910940190),(492,140202900938930),(498,1031443625975373988),(500,116561655005225),(505,8117540287062857556101),(522,8707903660212067082409),(524,1126024166354886803),(525,193520556695584),(528,9224173766658688598148),(529,17047289897),(531,1040457420017836164),(534,1017936126030790834),(543,9445881516151260635344),(564,1153061708111864001),(566,16107995177),(568,633898146049189266215732322480),(569,563000534513328169),(571,13423140965),(576,8634089657919538003996),(579,1144037465621479582),(581,8264956585624875040796),(586,9445746392767196111008),(587,9445881507352818466966),(588,121510733480134),(589,77379554490087314501664913),(602,1053968771944571042),(603,140200283406486),(606,68725651447828),(611,1126025815018324131),(626,15302459505),(635,9408970009754893353000),(644,140200283259030),(645,208915598762029),(650,141303418986592),(655,1067479020399337635),(664,5192923331761019356547161301352604),(667,828760199112368275),(671,140204578537530),(672,16175194347),(675,76473192175779618567659616),(678,118780098020886115820675078),(680,1080995317913796782),(681,16107995336),(690,9445881516150924902576),(703,15436906569),(707,123158725009504),(708,628949709146599426510627586180),(714,2072827),(721,9482774998799779176598),(723,9482774990552233869465),(731,140200551514246),(743,14794640053176776130566),(744,4612122914324849606681),(745,17047519273),(746,76776124724062663124754633),(748,77380144799411771899748512),(749,8523368650087398187161),(751,229256563695645),(754,77380587593330974196670484),(755,3579091735398232334356),(756,1085496718182334628),(757,17047519345),(758,3547417),(759,193140408490553001469529890820),(760,3350793),(761,1157550456076796000),(762,3219725),(763,3547437),(764,14462598659850004201478),(766,130857387704521),(767,1261083214357930006),(768,3186967),(771,23575750718060684598444038),(774,3449113),(775,3121433),(776,11252865191024542220294),(778,3416349),(779,3547421),(781,9445872513900143747292),(782,1008905828776116252),(784,68725181227028),(786,900808995714924616),(788,8634107674520561860821),(789,68725651185700),(790,1080963423887786012),(792,1148555360108028094),(793,9445881507354093748384),(795,774708206148550700),(796,756693807639068712),(801,3547457),(802,139648849559684),(805,5192928283521619269470572959350918),(806,2150158270771006118235229424582662),(807,1531274456545304595),(808,1026909785281298532),(811,72544183235001126378045552),(812,579425762301204378379573542996),(815,729668911339962396),(817,126454710026372),(819,3514721),(820,3514649),(823,1148550411634647241),(824,810737003167514676),(826,104466155503782),(827,864780198695960640),(828,1148550411634393254),(829,729666712316706840),(830,1134996176338190460),(832,101167016493215),(833,110514274631720),(837,1008895386771816544),(839,93397969191898103687847961),(842,68725181227033),(843,954852191243370580),(846,106115691282476),(848,1139532766214004890),(849,544758000333823975430472908932),(850,1441205211435089945),(866,139649185104004),(868,17047289969),(880,123158724870185),(881,1067470223769706644),(885,4746650891802715379474862148321432),(896,140200283291802),(910,76770700660638330011238416),(914,1053962173263740972),(916,1531279404348022804),(927,1053962173263806516),(936,139103322153108),(939,140203505017030),(946,123156577427552),(948,1053962173263904832),(956,125359359328352),(957,815240603533221972),(959,8449626715836416032900),(963,1441187619047579689),(965,124809469690054),(966,1139543212379906244),(968,140202900865211),(969,68917036814194787297435673),(982,99516809420948),(986,1135035763589218428),(988,8634058123378244501636),(1010,16108011748),(1011,8449599696438547857609),(1012,1531279404817883209),(1013,1040432680804884616),(1015,138001461477542),(1016,3416373),(1017,9445818464106471301265),(1018,3449141),(1019,9445872513899808170197),(1020,2150158270771006118228631549427716),(1021,3416405),(1022,176477790969876),(1023,563009333223923732),(1024,633898146602641110428921700497),(1025,77380144799411771899379857),(1026,3416445),(1027,3121473),(1028,21542969436),(1029,127008090169491),(1030,2629917),(1031,3514709),(1034,1085493419445756077),(1035,1013416030708703366),(1037,1013405584475758726),(1038,208915598581789),(1039,990910679572750483),(1040,12752191623),(1044,122060287942854),(1045,3547445),(1046,12752142471),(1048,130857387729062),(1049,12986944728738130567197),(1050,118761551610006),(1051,563003286044246048),(1052,1445708813008863264),(1053,127008962584742),(1055,1126029113553207459),(1056,1148524020201046166),(1057,8301940162809621061767),(1058,7859114700806403817619),(1059,567045152502920110435027959940),(1060,954858789118541908),(1061,64382716314343088936083592),(1063,869292046204256390),(1064,828760198776799376),(1065,9408924951217289167008),(1066,15436677233),(1067,869295894897672342),(1068,106114617516182),(1071,101166412488854),(1072,1031448573777617060),(1074,140200686035110),(1075,563003283292266521),(1076,1153061709319864540),(1077,1035927430970384412),(1078,1153060609606656197),(1079,1148519071995912342),(1080,8892159405376853581960),(1083,27985420396),(1084,129757876101316),(1085,292763116058705940),(1086,8449437544859045273736),(1087,21542969452),(1088,7010564481662302945414),(1089,828760199313776790),(1090,972878685320454280),(1091,1148524020670529670),(1092,131403183644834),(1095,68009493651589786521206920),(1096,1040453574210429078),(1097,1153061709118447806),(1098,1148557009979449534),(1099,84627943648315082530856985),(1100,9445881507354093625504),(1101,8449437547608159887508),(1102,129757741351075),(1104,1062975421309165769),(1105,1153061707172241598),(1106,3449173),(1107,22885146716),(1108,17047519305),(1109,169330495365145),(1110,999917876881440918),(1113,127007687516313),(1114,1053962173263945860),(1115,1148550411634622633),(1116,1277980),(1117,1144046811871969352),(1118,7969952822025031721093),(1119,127008962584745),(1120,132506923606212),(1121,1085464828318040198),(1122,175932665503806),(1123,8523265054648699060358),(1124,1715926989540073545),(1125,123709756735686),(1126,9445872508952140144848),(1127,8449626700441172885637),(1128,1031448573777354885),(1129,1040457422299799716),(1130,101167016493209),(1131,68614657803417266240544902),(1132,23576378033472625478598662),(1133,9445602264932320223377),(1134,101167217819801),(1136,1126015367510270115),(1137,455615737780604584998929113108),(1138,1031448572972146821),(1139,563012082606710825),(1140,137454121820338),(1141,104465954054307),(1143,1062976521022054601),(1144,571997516532545009258778001554),(1145,1531270607113986073),(1146,104465954128025),(1147,1148550411634622630),(1148,118761350283417),(1150,1441187619047448601),(1151,12349390995),(1152,12987016787981905764384),(1153,1531277205324406809),(1154,6789122479188067115144),(1155,1040435979876712617),(1156,138003609223366),(1157,2271830445472209030955562512285702),(1159,9445881522747860492493),(1160,990909030103982228),(1161,16980599013),(1162,1144007223279657032),(1164,990909030104375444),(1165,120960574890132),(1167,208915598680093),(1168,120960574849172),(1169,1153061704688738463),(1170,50583239565332),(1171,9371954914521528074390),(1172,1126026914529951907),(1173,1148550411634622662),(1174,9408924974859943420080),(1175,7416419876731041923217),(1176,8892235968219517862033),(1180,1022435876964696212),(1181,1148550411634647238),(1182,633902377990552192322054242473),(1184,1040435979876638870),(1185,1085493415888068645),(1186,104465954128031),(1187,1445708812404367385),(1188,1008892082800304153),(1189,8634112174270824333458),(1191,55616675848477329274863749),(1192,1148555360108134625),(1193,1080989263283986477),(1194,1031417233601527832),(1195,104465954128019),(1197,16980025372),(1198,1148541614534860998),(1199,1144046262788374719),(1200,128658297274572),(1202,1053962173263708200),(1203,1153061709118554331),(1204,15973802147),(1205,77380661380311127124877513),(1206,8449581680389965250708),(1207,1441187618846138393),(1208,131953475354665),(1209,1157565308946219104),(1210,1053968221517553861),(1211,141304223629408),(1212,1441205211435089949),(1213,1153061708514549982),(1214,1085493419445952713),(1215,17047617577),(1218,129757741736132),(1221,1085494519158710445),(1222,99516943638678),(1223,9408924971011182166088),(1224,77380661308244186231382176),(1225,5192923331760982463072209833967816),(1226,68916889258320926755881160),(1227,8892344072204908527752),(1228,1153060609002873052),(1229,127008962560166),(1230,71335072983978957992427685),(1231,65289853518022462789566597),(1232,1126029114962755762),(1233,120960776315076),(1234,12544240880419003080729),(1235,127006345027734),(1236,124809066889369),(1237,828755251310010501),(1239,9408974522701309378684),(1240,101167016493079),(1241,12987070831177568526368),(1243,1441205211434975257),(1244,9445818464107209531561),(1245,1523770),(1246,132506923622566),(1247,132506923622601),(1249,1148557009375518910),(1250,7969822189595405746312),(1252,14295810201),(1253,70730204146705234585125013),(1254,130857387499686),(1255,1441214007528112169),(1257,8523427179288354660498),(1258,563003286043754525),(1259,828755251310133393),(1261,208915598680149),(1262,7969822190145161576581),(1263,127005942374550),(1264,1153061707440677054),(1266,544758907139085341769740632196),(1268,1035933478955130929),(1269,7822284272946888998961),(1270,1144013822497169554),(1271,127008962560169),(1272,1040432680939102358),(1273,7121271972651536089222),(1274,1126031314254446770),(1275,1148519071996043433),(1276,828761848245624979),(1277,101166412488767),(1278,12349489287),(1279,68916741670855888258367620),(1280,125908847075529),(1281,27985420380),(1282,959382729979379844),(1283,7785341243557791547526),(1284,64383085249239957564981382),(1286,14899789971),(1287,125909249327173),(1288,869299193633775766),(1289,60453080143750191348121732),(1290,1053966022695624867),(1291,139653681987788),(1292,1031448024021803165),(1293,8449581680390569533588),(1295,6789217068525546537093),(1296,6789217068525546578053),(1298,9224457534123116609706),(1299,1035949974180397206),(1300,1153054011731583152),(1301,7969952822025367298181),(1304,125358554021972),(1305,72543814273084859612110960),(1306,125356406538292),(1307,131956697530480),(1308,124809469542550),(1309,8449568168490229342342),(1311,8892344072204908544196),(1313,1031445275242807497),(1314,990910679573217413),(1317,11806425167262682292249),(1318,109962437894184),(1320,76170148919953349920858137),(1321,9445881521099397791878),(1322,14497235079),(1323,17047494697),(1324,121506035114037),(1325,9408979025752724644060),(1326,15436906537),(1327,16107765801),(1328,15302459433),(1329,15436677161),(1330,131952670220328),(1332,125355600453672),(1333,138551887888425),(1335,9408879934465287700521)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2369361,get4 s2369361 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2369361 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26943b7878d008d 0x28e2023c8f3067a 0x15c26b85af0076 0x11c3b38359139a) (w 0x22ac00e862f101e 0x7cc0dd81270292 0x13743e040478196 0x20ec4e687bd0a8a)) (q (w 0x13542a280b480af 0x1e5427087bd0952 0x11c528801d00ae 0x6ec06581fb03e6) (w 0x743b840478006 0x7600180470f7e 0x139c3e3883b0f2d 0x1e4a023c7cb09ba))) (q (q (w 0x273426a87970952 0x1f240f980470a8a 0xc0dd80cb003a 0x9ac4788552803b) (w 0xec2b7828d05a6 0xc3415e82b3055a 0x6ec06580f903e6 0x1c3314047803a)) (q (w 0xbbc3774057801e 0x249422084430fb6 0x11c3df87c9017a 0x224a001c003003a) (w 0x12c446b401d862a 0x115c20183cf0aee 0x1f5c0a187a0808f 0x12244bb84dd09ce)))) (q (q (q (w 0x40c0b98296816b 0x2f4455862f0cd2 0xad407480470f8a 0x32c0f980030512) (w 0x11c15a41278d76 0x285a023c0dd0ae6 0xdac46584f30776 0x50e2048359139a)) (q (w 0xf5421a81290a61 0x132450b89d308f2 0x1f5c254852f0a3a 0x166c0a187a1134a) (w 0x10dc40788f3067a 0x22ac49280b50c5e 0x49c02387c5017a 0x32c0f98003051e))) (q (q (w 0x264a023c7770d76 0x12c419a880b016a 0x3744d18a4505fa 0x32c22b8403079e) (w 0x135206ec6bb0006 0x12a44cc851d12be 0x50c3d089a50fae 0x203c479833d0b36)) (q (w 0x249405a862f086e 0x3743e280bd1156 0x32c0f98003008e 0xa3c05140478b2a) (w 0x135a05ac00301f2 0x37620483590f16 0x49e3e084e70f29 0x76c4e98427039d))))) (q (q (q (q (w 0x154c0f984a90992 0x15e42df85b10a8a 0xc0f9847d01ba 0x203c479833d0196) (w 0x37409388ab0c5e 0x2d423e85b10a8a 0xc02385790b7e 0x235a023c0cb03e6)) (q (w 0x12bc2588a1708aa 0xd640d284d71196 0x18a205ac4030d76 0x13f41fd84790dd6) (w 0x12a411c812d09aa 0xf3c05a87a11152 0xc07c828f0806 0x1f5a05ac0cb03e6))) (q (q (w 0xcf428384b910f2 0x203c34288f30b1a 0x1f14455862f0fea 0x2d602387e3016a) (w 0x49e2c18a150c51 0xaaa096c30712a1 0x25a425788d70896 0x100c1e78a5509aa)) (q (w 0x50e00180cb03e6 0x234417e8127066d 0x11f41fd80f51052 0x133c2a983cf0806) (w 0x20a40a1854b0a8a 0x100c1a383cf07f6 0x2d4065800308fa 0x20c40968552824f)))) (q (q (q (w 0x50e001847d01ba 0x5263cf84e70fbd 0x141c28784150e41 0x1a14479858d067a) (w 0x22ac31787f5101e 0x57627380cb0f2a 0x5743e0868f1155 0x15140a485530952)) (q (w 0xc23e80dd0286 0x2d409380cb03e6 0x15140964047808e 0x15e42df85b0816b) (w 0x265c104856881bb 0x164419e8507099a 0xf1424e843707c6 0x14742cd41278812))) (q (q (w 0x24942f284370aa2 0x224c3df8317017a 0x15e42df80a301ba 0x1f7423e80f9051e) (w 0x2342096c0470006 0x112c07189cb0956 0x286452183ef08aa 0xfec1ad80f50692)) (q (w 0x50e20183cf1052 0x1f641ad85c3024d 0x1cb4331850f141a 0x13340ed81d50396) (w 0x23cc2c6833d0a0e 0x18bc3fa880f0d0a 0x50c3df80bd1156 0x3e4147812d0fb6)))))) (q (q (q (q (q (w 0xc3ee847d0196 0x11c3f28127808e 0x12742258470825b 0x4b42e183c51186) (w 0x29541fd835b01ee 0x32c20183cf1052 0x11c00187dd08fa 0x226417f88c4825b)) (q (w 0x50e2bc85bf1126 0x50c3ed84b90b19 0x1a144d288f30f36 0x1fd421b880f0c7e) (w 0x2f445589250c5e 0x49c3e8812d0f7e 0xc02387dd0ee2 0xaf43f785b4808f))) (q (q (w 0x214a05ec1f3061a 0x27cc2a8881704ee 0x8d4023412793ee 0x32c23e80bc825b) (w 0x11c001812d0b8e 0x160402b8126817b 0x16d42dc88eb0ade 0x2f423e830d057a)) (q (w 0xc023812d0b8e 0x26408940038196 0xacc15880b91356 0x11e02982c103e6) (w 0x2294149826507b9 0x163c34486851056 0x1e543cf80578882 0x62c08e40bd8f2e)))) (q (q (q (w 0x49e02d80868197 0x32a096c1710351 0x3c404340cb80b6 0x16dc15682af03ee) (w 0xf3c131414393fa 0x5761ad85a68293 0x5c64fe85b71101 0x5f604385b71289)) (q (w 0x25d20c0c1f509ad 0x2742b041a58b06 0x294c0ddc55f0353 0x6f62bc85450a46) (w 0x12920dfc81b0935 0x20452983c50332 0xd6c1fd83cf0ada 0x3cc205847d07fe))) (q (q (w 0x127c52c888e8103 0x63e0c783c700b6 0xfea0eac8c30fd5 0x15bc2b682af0b5a) (w 0x5400b865083b7 0x62c04341e9801a 0x21b404e83ac8413 0x1e342fe855f0ac2)) (q (w 0x160c4b3409d8952 0x65c0c28086841f 0x2ac4a784c8830b 0x84e1ee83df067a) (w 0x21a063c0c7066d 0x228c4ba421f890a 0xb1a115c3ef07da 0x3c4437423583e6))))) (q (q (q (q (w 0x98e1e485648473 0x2502132c3511179 0x276c3f142778582 0xa5e07d82b0852b) (w 0xa5c4cd42a7924e 0xac41458644852f 0x7cc4ee82ab91fe 0x3cc27487150582)) (q (w 0x1b22163c0030dae 0xc36b82c7081a 0x5260a48422858f 0xa4e149894307b9) (w 0x11cc41588a50e66 0xa5422086890d0a 0x5263f181490f8a 0x52448985d50845))) (q (q (w 0x7cc02382968293 0x13b41a242958582 0xa5438a81490f9e 0xc36b80f30d76) (w 0xa9a14ac2c70fc2 0x1c5416081f3008e 0x1b5c07986bb0ba6 0xa542e942978006)) (q (w 0x7cc02382aa852b 0xa9e07986bb0582 0xa54155c40d0845 0xc36b82a70e2a) (w 0x1f3c0a4897e852b 0x20ec2114149852e 0x52435d881b03ee 0x174c00186d7052a)))) (q (q (q (w 0x6140fb88568293 0xaac0a44295857e 0x1c520a4c0030dae 0xc36b8149054e) (w 0xa5e27686c68293 0x13a436985450bfa 0xa9e00184a90292 0xa9c155c4e30d9d)) (q (w 0x269c06342a78006 0x16042cf85ad0456 0x27241fd80fb0aee 0xf3c13284a901e6) (w 0x276291809c818f 0x8ae15380c70291 0x20ec3ab81f50cb1 0x5241f483591166))) (q (q (w 0x452115c2a70456 0xd344c242c78316 0xf40fa83330672 0x22cc405883b07aa) (w 0x6f62de81bc85db 0xbbe0fd8a5f0486 0xbb60a484e905da 0xce404380510019)) (q (w 0xf40fb81f5090a 0x20ec448875707aa 0x3cc1ac88b31016 0x12a427680bc80a3) (w 0x14417683db017b 0x8ae11582a70292 0x5241ac89a914dd 0x8ae11582a714c2))))))) (q (q (q (q (q (q (w 0x16ea163c0cf058d 0x297a176c54f062e 0x5a183c56d0322 0xc1a19ec5810b06) (w 0x11f407983fb1122 0x8ae11582a70292 0x17f4153c5450da5 0x12a427482ef060f)) (q (w 0xbba1a2c1490006 0x5241158345081a 0xaae00182aa85df 0xaac1a2c40d14c1) (w 0xbbe177822b0557 0xc1158405052d 0x105c2748306868f 0x8ac0a48003068e))) (q (q (w 0x103405e43078952 0x8ac1778307080e 0xa5a05ec22b0556 0x8ac05e840b0812) (w 0x101c06340bd8006 0x20ec27386c6818f 0x2732115c831054e 0x137436386d30a8a)) (q (w 0x8ac14bc6cf09c2 0x2f435e81f30292 0x103402842a78006 0x1b6405f85e680a3) (w 0x1540fb8087058e 0x11d4242882d056a 0x22442ba87090c72 0x103445989c91016)))) (q (q (q (w 0x9dc05e81490d06 0x1c42155c0f3134e 0x1c0c2738243037a 0x6f605e814900a2) (w 0x17f20cac0bd032a 0x1c0c341840d1352 0x654388854509c2 0xa9c05e81bd0e1a)) (q (w 0x233c21341958292 0xcda0dec57303e6 0x3cc20389c9133e 0x6f447b8552858f) (w 0xac42b985751166 0x65416081f305df 0x656153814901e6 0x87e46d821f0b69))) (q (q (w 0x12a406380570e11 0x2f40a480030d7a 0x1af4155870314d2 0xc9202bc0bd0006) (w 0x3040598323025a 0x249431583850c86 0x276c220867f0d12 0x306526870c8167)) (q (w 0x1c241e780c71166 0xbfc18a86fb0166 0xc35e814900ae 0x2f434886ff0e0a) (w 0x1a14452821280af 0x11041df858f0e1a 0x18e438887030e12 0xa5416988b3058e))))) (q (q (q (q (w 0x15cc2b78575051a 0xafc50889a71042 0x3cc02b86fd061a 0xc35e87130e16) (w 0x15e0ca80bd0292 0xa5c001822b0291 0x15c0f981490006 0x3cc16082ee818f)) (q (w 0x15c0f98149018e 0x15b40c88a6480af 0x102c44883fb0e06 0xc35e80f308fa) (w 0x2f602b80bd0292 0x3cc160840b1159 0x2f40f9847d054e 0x21ea02bc0570292))) (q (q (w 0x2ac06986ef02ee 0x27241ad834907de 0xc3688407079e 0x13a438740bd80ae) (w 0x149c26140c780ae 0x9641a4872d108e 0x2f41328a5506b6 0x1b4420383cf1392)) (q (w 0x31c3ec870f0006 0x16c16b40bd80ae 0x51408a803914a6 0x166c05580bf0dde) (w 0x15e429185bd0bca 0xc36880f30fba 0x2294149411580ae 0x1a24342872d1056)))) (q (q (q (w 0x1f6c22089db08e6 0x31c3ec870f022a 0x15c3b880bd0f7e 0x2f42068a62817b) (w 0x15c38780030da2 0x2f602b870f14ba 0x35c07d88830cc5 0xd6c02f884b0232)) (q (w 0xb0407984071392 0x94443e89e8818f 0x46c055816d10f6 0x21543b8805f0232) (w 0x1b4405e80f30582 0x215208ac0570006 0xc3688115081a 0x16f42f2411580ae))) (q (q (w 0x1f7449284410fb6 0x1b4405e80c70f7e 0x15c08a87d90006 0x17c0ae8a528237) (w 0x76c08c803900b2 0x294a096c2c101e6 0x514089803900b2 0x3cc2bc85bd1332)) (q (w 0x283c1ee41498582 0x6e415788a50ae6 0x276c31582ff0d0a 0x5243ed84410166) (w 0x46c05580bf0dde 0x1e1435781150fb2 0xb0425b875d0f56 0x1efc3b887dd01e6)))))) (q (q (q (q (q (w 0xc36880bd018e 0x13743e840b380ae 0x5c208ac0570166 0x17c1ab80e701f6) (w 0x1bbc3cd80c3019e 0x2ac492844309c2 0x3cc160828f025a 0x2f406387bf0fba)) (q (w 0x2cc3e880030da2 0x2f602b81150fb2 0x2f420684e10f35 0xc36880b30fa2) (w 0xc3c0f140b380ae 0x15bc159870f03f2 0xc3450882bf0516 0x1b4407980b30fba))) (q (q (w 0x12f205ec0570006 0x44c3ed80ab0882 0x87c02981850b82 0xb1c3df80bd10b2) (w 0x15d4146828b0cc6 0xafc50888210ade 0x3cc3ee80b3061a 0x2ce02b80030da2)) (q (w 0x224c12781bf0b6d 0xffc01f85bf01ba 0x3cc20583fb0ada 0x6ac26240bd88fa) (w 0x15440fc87d109e6 0xad4387824d11ce 0x63c2db88810b76 0x15d42b882070dde)))) (q (q (q (w 0xfec1e787bf0ada 0x2042e187d90fb6 0xffc01f835b017a 0x1b4420580f308fa) (w 0x2cc3e487dd0006 0x15e3a6800380ae 0x20606680e10841 0x91a059c4b10301)) (q (w 0x7cc14084b10392 0x62c42840e78572 0x9c03241118222 0x1fc0ad8113022b) (w 0xd4c019829a8237 0xf72096c78d0a46 0x10020a4c33f0ff6 0x121c200415b866e))) (q (q (w 0x6061ce812c82bb 0x19c2086c10d0221 0x46c1514111819e 0x61612c83288237) (w 0x49a0c7c17713a9 0x92c4c641278072 0x5fe0bf8208832b 0x6e602c818b0225)) (q (w 0xa8a0dfc3390d45 0x15fc3cd41db81aa 0x7240eb867683f3 0x7240eb868a840f) (w 0x9a413880868413 0x23e20e3c1c70416 0x214210fc57501f6 0x8ae08c81170126))))) (q (q (q (q (w 0xb6c398424b81e6 0xa5e25585048527 0xa9e06280ed0231 0x12b412382d5036d) (w 0xfba123c1ed11d6 0xec0e48a07066a 0x36408c82a31442 0x76450289fe8557)) (q (w 0xe406c82a30392 0xaaa01cc05f00a6 0xa041608039054e 0xb601683548073) (w 0x198a155c4510a8d 0x112159c1d103c2 0x11444ba42c78a32 0xb56047849085a7))) (q (q (w 0x34406589c5010d 0xa1c06282a28197 0x35e06b884685df 0xd244698a3b07dd) (w 0x9fe0f9827e860f 0x1e32133c61104cd 0x4220c0c61b0302 0x203409c40438086)) (q (w 0x36c00c430f8652 0x230c10540c98192 0x72400c433f8d02 0x3d41fd434783ae) (w 0x2ec021434d87ae 0xde01b86068087 0xae43894357820e 0x2dc221830e86db)))) (q (q (q (w 0x74444e430f82f6 0xdf60bc85f886e7 0x1bdc0ee81cd0c71 0x7240eb8636839b) (w 0xa4a0e6c1cd03a6 0x75c32f41dd85be 0x10ec2c742938db2 0xebe0e4867c872b)) (q (w 0x15ac2588a210841 0x30e0618110877f 0x1622088c45b0b35 0x8f404343e381b6) (w 0x201c40e423d9186 0x1056307810287eb 0x92a20bc2f10ddd 0x105440e441d8156))) (q (q (w 0x109e0b980b7082b 0x12d20b7c16f06f9 0x9a4043437d89ea 0x1f5445f879e8853) (w 0x5cc05b81028873 0xec07b8086887b 0x5560aa875c88cb 0x1af2238c0590415)) (q (w 0xe84016447389d2 0xe862df83a4805b 0x30a155c4570555 0x170c4b540c381a2) (w 0x121e1628a20874b 0x176a153c2bb054d 0xb040b84493881a 0x71e00881c682e3)))))))) (q (q (q (q (q (q (q (w 0x11a12bc1fb04ad 0x27f419f4047800e 0x46e0b2811a867f 0xefa0b2c28b048d) (w 0x72c0b24247858a 0x3400b842082cb 0xefe15c82ae8397 0x6d628081b50969)) (q (w 0x241a24dc2b913e1 0x28401b449f8572 0x75c1d7415182a2 0x3540f082a2875f) (w 0x384066867a8973 0x12fe01983348977 0x35e43080d712d9 0x62255c4ab0bd1))) (q (q (w 0x2792266c0e1019a 0x118c4b244d9948a 0x13f6220883689e3 0x140607080cd0d15) (w 0x12f2281c5250985 0xbc437b443b8876 0xc3a045058db2 0x15c425884d88a63)) (q (w 0x9c012896c8a8f 0xdbc1b5809700c2 0xd0c45a40258692 0x202013ca4507d6) (w 0x13244b6856b095a 0x23d2030c34903b2 0x1bea1b5c2810576 0x21c22b0c75d093e)))) (q (q (q (w 0x127c3df405f80be 0x3c003867a8aff 0x169e1ac87468b3f 0x131202fc2c500bd) (w 0x127c39644c5933a 0xf341bb83b88b53 0x10ec1c8864c86ef 0x42404685ce8773)) (q (w 0x18d4501860b006a 0x23622480b7060a 0x22e2182c3f50651 0x144c2c9443b85ba) (w 0xd405789b28a27 0x1a2434385ed0cce 0x109c0a9808c815f 0xc1421d82cb047e))) (q (q (w 0x84036408d8876 0xf72010c22f045a 0x144a036c4470726 0x127c1644153888e) (w 0x295c38a42c98f92 0x10ea182c7dd093e 0x58a046c08d02e6 0x21dc3394163885e)) (q (w 0xe4e12f850f0ab2 0x1ebc1c982db0035 0xeac1d388930b86 0xdd403c807700ea) (w 0x1edc2c2837b06f2 0x1d640289da8037 0x1e940bd841b0cca 0x6e04682ff0036))))) (q (q (q (q (w 0x87410d854d0771 0x8bc036802080ef 0x5e40b785f500ee 0x1a1445286890bee) (w 0x190c19481730b1a 0x97c287858d0d12 0x1b627485608043 0x18f433282d5136d)) (q (w 0x11040bd88d91406 0x26dc03a863c80f3 0x1cc05789da80eb 0x5ec03a823f00f2) (w 0x23600d89ba80f3 0x127c38882590c59 0x16a2057c2810fb2 0x5e6140849f082e))) (q (q (w 0x13a412f821d8a0a 0x2be3188695015e 0xbb4388818304ad 0x8be14087d9093e) (w 0x8bc274850f0439 0x163c2c688b9086e 0x18f4402869508fa 0xf6c07c80af0652)) (q (w 0x2be3188281105a 0x152c227845d0461 0x1bc42dd87d9045e 0x1abc010421d87b6) (w 0x127c0bc87850f56 0x8428241798502 0x5e438286ff0d22 0x11f410e802189d2)))) (q (q (q (w 0x18c4140882d01f2 0x242a057c0af02e6 0x12441c7835f011e 0x199c1d4803507ba) (w 0x1a1c41b85ed114a 0x110403a86890d0a 0xa0416489db02f6 0x13f210ec55502f3)) (q (w 0x16d423a82c902f6 0xc0c057821d0bae 0xc74140808d0602 0x23600d858b05fe) (w 0x17b4130820106ad 0x1a2438a80b10c86 0x1d44ed849f097a 0x1f3c3ee817b0882))) (q (q (w 0xc0c14080af860a 0x2343db87630602 0x289a046c01b05fe 0x8be23e856d092e) (w 0x9860c1845d1005 0x16e425185490305 0x8ba16ac3c108ba 0x16e416a85450076)) (q (w 0x8ba176c5c308fa 0x1b7c2a2842701d2 0x170c23e82ed0b72 0x13c10a43578a7e) (w 0xbb41bf8293009f 0x23ac461894b03f6 0x3dc2c085830572 0x1514117846501ea)))))) (q (q (q (q (q (w 0x170c23e85b90a92 0x109c17686ee8527 0x16e42a2822f01d2 0x198a1bac5c308fa) (w 0xdd41bcc00d067a 0x16e42a2822f01ea 0x170c2c0858308fa 0xca41008106845f)) (q (w 0xdd634486430bda 0x8ba1bdc6951171 0xa8a1c7c08d05fe 0xdfc1a386f101b6) (w 0xefc07480f5084e 0x36e41682b911d6 0x1f621c9c54f0fb1 0x60c1c98a5f0bfa))) (q (q (w 0xf6c07c845d04ae 0xdec06d8711105a 0x3419e865681b7 0x36c1c9c5810b06) (w 0x15ac00d82ff071e 0x1d6206dc08d0ade 0x6c34d875500f2 0xc0c10e407981b6)) (q (w 0x36c17f80790602 0xc04181817880f3 0xbfc06d80790ebe 0x15bc03680798036) (w 0x1b600d808d05fe 0xc0c1bd81330041 0x1e417f806d0602 0xc0418180ae8043)))) (q (q (q (w 0x15bc01087b70ec6 0x6e17f801b011a 0x27ba010c2ff0c61 0x1be43a2873b0b4e) (w 0x13a426e84e70e8e 0x8403cc74900db 0xbb439f40218036 0xdec03c85830b02)) (q (w 0xc00d82ff0042 0x1d1c2a285ba8043 0x5ec17f883708ea 0x6c01087430882) (w 0x2340368a32811b 0x6c01083db01f2 0x17bc083408d8006 0xdc05d835f06ea))) (q (q (w 0x1d404784bd07ba 0x229432786890bda 0x1a1c33384910d0a 0xc0c0bd84410b1e) (w 0x1cf43a187350602 0x6c04685850042 0x6e00d80570006 0x862bc85850ec1)) (q (w 0x1e7c3ed866f0fa9 0x13a03ac4ed09c6 0x3d433e88c3075e 0xefc475894505c2) (w 0x1d4389836d0626 0xbfc144882d0036 0x270c3a3404f85be 0x6c027874b011b))))) (q (q (q (q (w 0x270c3ae404f85fe 0x6c17f804f0ec2 0x1d2416f875e809f 0x13e00d804f0fbe) (w 0x1c4c057c49f0fb5 0x224c2df80bb89d2 0xa0c00d802105fe 0x92424f855081b7)) (q (w 0x13a42d9871309fe 0x1c042aa831d0bae 0x97c379830f023e 0xbfc3e681dd05ba) (w 0x1c2a083c2830036 0xb7c083411f89d2 0x13c06d801b0042 0x13c036804f02aa))) (q (q (w 0x13e14080ba8043 0x1c4a057c281015d 0xbfc3ef80af00ea 0x1d2c17f804f0036) (w 0x1d43ef404f8036 0xa0448182c880eb 0x182c057c7fb1172 0x75c15180ab0206)) (q (w 0x3a407a842105ea 0x22541df82b911d6 0x2ee140882d03ca 0xb2206dc0150395) (w 0x2bc33241078502 0x2bc2468106815f 0x10dc2cc85b508ea 0x3e417a81a30002)))) (q (q (q (w 0xb2c00d83db063a 0xbfc05d81e5112a 0x2bc17a8948815f 0x2be17f81e5112a) (w 0x1b417f808d0e91 0x860278021015e 0x15da027c38d01b5 0x119c434408d8856)) (q (w 0xc01040af8a52 0x21b429788788043 0x116c29a88688177 0x4f4045815081b7) (w 0x17b430b843d0272 0x1c72083c0b702e6 0x4f4092806b00ce 0x182430586150ff6))) (q (q (w 0x41c32e83de80cf 0x285c27780670212 0x10dc22d844d0e66 0xc043db859b05e6) (w 0xb7c3b181730606 0xbd437a80b703ca 0x19e010801b0fc6 0x13a43f085230ba5)) (q (w 0x1ae3ee849f0e2a 0x1f8c17f828100ce 0x422033c0210036 0x41e05b85ed020e) (w 0x1bd4083865d1205 0x1edc2cd82f5086e 0x1d8c18087cf02f6 0x1f8c0f2806705be))))))) (q (q (q (q (q (q (w 0x1f72033c0210036 0x1ac0334107893e 0xbfc00d87e30502 0x19e01080570042) (w 0x1f3a035c2f50de9 0xa0401082ff060a 0x6c17a87e2824b 0x41c00041398042)) (q (w 0x1f8c17f83db05be 0x3e40d182810036 0x4e418e81250912 0x6c3f185990042) (w 0x8402b80670042 0x3a4306843c8003 0x8622e85d88037 0x19e2d88543009e))) (q (q (w 0x143c083c87f0645 0xe8c251412584be 0x16ac3f984808273 0x200c22780670b02) (w 0x4f618b85b70306 0x5564fe82b90d25 0x189209ec281027a 0xcf400a800d09da)) (q (w 0x113c20480670b02 0xf2c1308803094a 0x5e618b85b70306 0xfc1ff84090445) (w 0x5520bcc1790076 0x42e841558502 0x13b44c787788347 0x1d6274807483bb)))) (q (q (q (w 0x19e033844f1005 0x87638c81250ebd 0x11f409e83570b69 0xb740d187590b86) (w 0x160414989648447 0x55423e889305aa 0x4f2124c5c313c2 0x4f62e1824908fa)) (q (w 0x9540b780770599 0x2294192832312de 0x1a2434283850c86 0x122a03bc0010cfe) (w 0x1f1c0ec82a306e6 0x1dc2c685070a22 0x68c35487a50efa 0x27dc0be80890c3a))) (q (q (w 0x88c09e870b0572 0x4f60aa81a30502 0x76415183730191 0x1dc2c6850712a6) (w 0xae44fb817d0112 0x1acc38887af0f12 0x8740aa8281024a 0x76413f40778002)) (q (w 0xae439589f70e5a 0xc74316850509ba 0xb7409e80770502 0xe943a9407785e2) (w 0x3263ac821d0eba 0x52c2dc85450f35 0x7742e1847d02f2 0x163c21b84ed03f6))))) (q (q (q (q (w 0x1fe2092c63d100a 0x2c409287af0f12 0xb3c10d80630642 0xd402180c9059a) (w 0x141c21b825702da 0x54c276858d0b1e 0x201430683950a16 0x18ec31e863f070a)) (q (w 0xf6c07c82590f0e 0x10e00084e90346 0x11f40bc822f0b69 0x10c30e862d0b86) (w 0xbc416e81a30502 0x10e45c807709d2 0x84033844f135d 0x60c23e85c31006))) (q (q (w 0x17fc3f540218d6e 0xb3c3ed821902a2 0x18fc1c2860d059a 0x5ec3d983250c76) (w 0x22446180210f9a 0x1adc4fb817d00fe 0x139c26e84388043 0x1c4c01087df0fb6)) (q (w 0x1d84140800106da 0x1bcc178873105ba 0x8602180750086 0x1d1a021c3150559) (w 0x170c0b540638006 0x1be40f980b480cf 0x41a03ac73b09da 0xf14283856504a2)))) (q (q (q (w 0x170c0008075074a 0x1e203ac0630006 0x1d601080750006 0x68c03bc0030e85) (w 0x1d2a03ac02100ea 0x8601080750006 0x14643e9407592b6 0x1f2a044c333026a)) (q (w 0x128a058c2910a32 0x3742a4855b0306 0x2bc28c873f08f6 0x1e422f88690d32) (w 0x2d603a86dd0042 0x28d439f81f31379 0x1d1c2a2809d041e 0x840f28749015e))) (q (q (w 0x1b403a80b50dba 0x16f403c406d80ea 0xc010807500da 0x1b61fa83248043) (w 0x16e42af80990271 0x1d61e085451452 0x4aa03cc5290221 0x19c21a835b141a)) (q (w 0x11341ea819108fa 0x5cc000806c80cf 0x1b40c887da80db 0x8403687df0042) (w 0x1d403687da813b 0x16043da86b708fa 0x1f7c04e806d0b06 0x19a03ac02100da)))))) (q (q (q (q (q (w 0x19e44a83150632 0x342ba82a502b5 0x19c0278015002e 0x1e423e889512f6) (w 0x1d40f280210266 0x1274204855280cf 0x11f41d0845b0786 0x79444a86b50b6e)) (q (w 0x283426783d8813b 0xf5421a812b051a 0x152c04e8231089a 0x16c418c83150fb2) (w 0x84099847d112a 0x19e03a806703ca 0x22c07580a1026d 0x18042f8804b00e6))) (q (q (w 0x13741a086470c92 0x10f4084801f09ce 0x1fec30683e10722 0xc9431e863f0c2a) (w 0x5cc000806709d2 0xc9200fc021016e 0x43e6804b928e 0xc92033c06d02e6)) (q (w 0x1f22039c1730002 0x1cc0104075928e 0x1d6010807500e7 0x5cc000804b0f95) (w 0x157c29187788097 0x1c2c44b87970792 0x22ac3a182810936 0x1d44e185450b6e)))) (q (q (q (w 0x1834355843d01d2 0x18f431f89470fe2 0x7c033804b00e6 0xa044d8404b8042) (w 0x1f2421e81f30572 0x251c306811f0e86 0x12c00183250c7e 0x840b98001003e)) (q (w 0x16d41be808c803f 0x10242d1404b91d6 0x1ce2df87db0f3e 0x25cc140849b023d) (w 0x1cc03387c90e86 0x10f408480e906c2 0x251c3fd860d07c2 0xc192863d0c7e))) (q (q (w 0x5cc000801f00da 0xc9200fc021016e 0xf8c15140219072 0xa040ec816513f2) (w 0xc7445482dd0572 0x1b437a858b0d76 0x24541054067803e 0x27b403385890482)) (q (w 0x7cc07b80f50636 0x1f74073849b093e 0xc7414082b905ba 0x1b437a858b0d76) (w 0x19e00f8057003e 0x7c03384230e29 0x1f840d188ba80db 0x7c033871509d2))))) (q (q (q (q (w 0xcd2036c06d06ba 0x28fc1b880b30052 0xf1420483591016 0x138c03687d68053) (w 0x19e00f80670e2a 0xa43fd87290f41 0x2dc19287dd0c7a 0x417a86f502e6)) (q (w 0x7c03387e30d76 0x18fc00d849a80db 0x1bd40b983250fba 0x1f8c000828105ea) (w 0x1f5a00dc01f00ce 0x1e40368029025a 0x79435d83db0b92 0x1c5427487dd0fc2))) (q (q (w 0x7c03387e30036 0xc944a3806a8037 0x400d87cf02f6 0x15c00f80670fc6) (w 0x5243324001803e 0x7e0a780368037 0x2572014c0030e2d 0x15e452d40378806)) (q (w 0x1f0c28887bc80cf 0x292c403859280d7 0xe8c29d406d8a1e 0x19c13681ae80e7) (w 0x19e48785790a46 0x19e203ac09b033d 0x25d4281408b83e6 0x1842b98860811b)))) (q (q (q (w 0x275c214820c80c3 0x2862018632813b 0x255a057c4830d41 0x113c02240b5851a) (w 0x762c2801c8193 0x64c13080c91005 0x5f44bd801d05f6 0xa0415c89f708fa)) (q (w 0x1aa00ec001063a 0x15fa064c5071002 0x190c35280dd85fe 0x39e14080010d12) (w 0x27ac28782ff020d 0x11f400e87c1127a 0xa044fb8727063a 0x7600087c30572))) (q (q (w 0x163428780c90f81 0x5f400e87bb01ce 0xa0415c815513ee 0x14c400087c30e4e) (w 0x374191401d8002 0x163414086890c86 0x1f04287831d13d6 0x170c00085310e4e)) (q (w 0xa8c1b9877a8193 0x1ba4283806b03b2 0xae4073891f0b1a 0x1d0400087c30502) (w 0x7406487bb0006 0x7600087270f86 0x28424e815900e9 0x100c23e83cf07f6))))))))) (q (q (q (q (q (q (q (q (w 0xdc030835a80d7 0x23fa030c1d90806 0xadc156407583e6 0x6b415640a18502) (w 0x76410a40c98356 0x80c102809e81bb 0x27f42db81ab03ce 0xbc414f82af0562)) (q (w 0x39e140814d0262 0x6fc075c0f51089 0x4fc0a281d70392 0x7ec15c81550546) (w 0x1cba07bc0df0502 0x16044d0410789d2 0x47e22984f08223 0x234c0e881e1066d))) (q (q (w 0x4b619e88e0824b 0x50414080df01d5 0x137449583928263 0x5c0f4856b066e) (w 0x44400a804f001a 0x4de2c08378826b 0x4e614082b9143d 0x4e416b84051455)) (q (w 0x20fc027413d81be 0x4c409a81370cc6 0x114c2318135027a 0x13a400c41318502) (w 0x198c4f7893b023e 0x540068017066e 0x114c1408131000a 0x1bf208fc3cf08c6)))) (q (q (q (w 0x302098c76f09c6 0x101415c80c194c2 0xf3c08f80df07da 0x4f60e88338826f) (w 0xcd44ba812901d5 0xf3c1f8800506a2 0x3ae08f828101be 0x143c331893b0031)) (q (w 0x1e1c31e88050b1a 0x20b434f863705fe 0x1c01f86b702aa 0xbc414080eb001e) (w 0x15da00cc2e9026e 0x3ae1f88005034a 0x4dc00c84ad079e 0xbd408f828101be))) (q (q (w 0x39c07b80c08033 0xb41aa8381072e 0xa8c01982dd023e 0xb606f82810032) (w 0x37c15183cf0259 0x3061a182810032 0x3040f38a091231 0xbc44fe811f005a)) (q (w 0xa0400c82a30066 0xf4c075402d81be 0xb40e884c1097e 0x27f406f82a3023e) (w 0x4f200cc2810032 0x64490402d83c2 0x163200cc0df023e 0x6c48040c18a22))))) (q (q (q (q (w 0x247a00dc1770886 0x422073c63d100a 0x8041ba801f015a 0x127c24886f7011e) (w 0x1a1c14085ed0cce 0x5ec48f872d0d12 0x1c8c07389b7088a 0x8fc17f88670e2e)) (q (w 0x4ea00fc0e7136e 0xf3420f82d10452 0xd42e788d90cc2 0x55c1c285ed0c2e) (w 0x63c33f86890752 0x5ec00f825d123e 0x39c4db823f088a 0x198432a8376803f))) (q (q (w 0x99c2e7807b09da 0xd4248808f0aae 0xea40ab85ed0cce 0x247c0c786890d0e) (w 0x26dc11f844502f6 0x7e00f822701ce 0x14f201ac1ed038d 0x8b203dc3810716)) (q (w 0x96c034821904a6 0x164434486170bee 0x1a60ba84450a22 0x23e1c0838b0a71) (w 0x226a056c0030e6d 0x1362075c2810572 0x3de1e78577050a 0x240a084c3c90acd)))) (q (q (q (w 0x127208fc449114e 0x172422b83c508f2 0xce41f54129881e 0x5c0068015066a) (w 0x14640948137871a 0x16542e487f700f2 0x4aa03cc457081e 0x1a8405280e3030e)) (q (w 0xbdc02b847b1322 0x1fdc29c82f305c6 0xe2c1c080790b2a 0x103c1e887e7148a) (w 0x151c2bb407988ae 0x1d3426c82850fba 0x1e42df86bb0006 0x115c207859507a2))) (q (q (w 0xd0c41f813680f3 0xf3c142859507d6 0x334070864500f2 0x9a052c40f08ae) (w 0x1aa013c5710966 0x37c05285bf05d6 0x1a62035c45701b2 0x148409b40a58006)) (q (w 0x36e2df845701b6 0xf1c42188870b65 0x66c22b85bf094e 0xcac2d940e3881e) (w 0x125409b84f301c6 0x103c2df87f70336 0x58c38040e388ae 0x12da094c4f90942)))))) (q (q (q (q (q (w 0x16fc094810f0216 0x4dc43689a28217 0x207c07182f90216 0x1fdc06d80a301a6) (w 0x15c22b840f0b7e 0x1d442ca807900d6 0xd2c1a187b880d7 0x16044fa85b280f3)) (q (w 0x34e1f38a088147 0x36e12f87fd064d 0xff2071c30d06d5 0x241a077c3d701de) (w 0x24ec3b9410b8172 0x138c27483590ede 0x1ddc3b884ed0ece 0x160c2c08960821f))) (q (q (w 0x1efc00086d08253 0x5c209dc0df01a2 0xb04076828d0372 0x7b42388170827b) (w 0x1c3a09fc2c10516 0x724331414183c6 0x75c3314145890e 0x4f6068813d0392)) (q (w 0x4c0768195055d 0x1f420a4c2bb0502 0x1cb20a5c4e30566 0x29740c284ad102a) (w 0x280c377863d02ee 0x76c15186630276 0x1f6c22081490296 0xa0438781410b7a)))) (q (q (q (w 0x1dc400086d10576 0x1e6c464881c8277 0x1104178805f0dde 0x17e15d80dd0fa2) (w 0x1ac411e87e90f35 0x3b425b82fa8283 0x22940a08145027a 0x1cb428885930d0a)) (q (w 0x9ec06e87d100be 0x12242c584410bae 0x16403f82bb13ee 0x4368828102e2) (w 0x1e6a02fc13b0ee2 0xa9c3e8801b081a 0x1b44140814503b2 0xbfc06d401b8002))) (q (q (w 0xbbc055866311d6 0x110c0bb801b0546 0x121c39686ef0fb2 0x1f6c17982f50b7a) (w 0x4ec0b8805900be 0xa0400086d10576 0x7b4471401b8ee2 0x2ac06c80810da2)) (q (w 0x17e15c82810d62 0x17e02f80eb0fc9 0x16f42bc87d913d2 0x64377817705e6) (w 0x3763b8801b0f7e 0x1e4405381b50e01 0x198c1e982fb096e 0x7640e981c903ae))))) (q (q (q (q (w 0x25e2053c2b90032 0x7e00f813b81ce 0x29c15180d90da2 0xa0415c80dd0fb6) (w 0x1efc00c86ef0ee2 0x7c3ed40dd8036 0x1b4427487d90b7a 0xa0415180d90283)) (q (w 0x5020a6c0190dde 0x64377814d0576 0x1c3c2de81e28283 0x524331414d81ba) (w 0x7c0f081d10da2 0x5040a687db14ba 0x6437780dd0e1e 0x6e3b8801b0f7e))) (q (q (w 0x2ac06c84bd0f7d 0x29740a482b30546 0x111415d828103f6 0x944404832681bb) (w 0x4fe475813f05fe 0xa0409f81db0cc5 0x5dc22280dd0e1e 0xbbc3b887db0576)) (q (w 0x10340fc413f8576 0x7240eb8663054e 0x5c402c813f03b2 0x1f6c14080dd0e1e) (w 0x5c407981b881bb 0x4fe06882bb0502 0x5240a582810545 0x1bbc068813f0e1e)))) (q (q (q (w 0x1bba06ec2bb01ba 0x43df801f0032 0x1dc43ed80dd0da2 0x2284040893881bb) (w 0x148c033834906e6 0x1f6416b84e30fa2 0xa04358870f09d2 0x8209fc0010f7e)) (q (w 0x28c0a0c47505fe 0x1184069896112f6 0x1ac42cd826d086e 0x4aa051c1470fba) (w 0xc6435084b50026 0xf4402584830aee 0x14a428c852312c2 0xae40bd82810146))) (q (q (w 0xb7c00087bf0032 0x1f740a386d1027e 0x1f6412f805e8097 0x4fc179872d0096) (w 0x1b44000817b0f7e 0x52a025c1470fba 0x31c02fc70f0292 0xa0415d80d90546)) (q (w 0x2ac02d81188147 0xf7c0798a53081a 0x13b431e879b0ff6 0x1f64179872d030a) (w 0xaec358870f09d2 0xcfc06d87d8818f 0x23ac0f680ab05fe 0x5dc0a286630546))))))) (q (q (q (q (q (q (w 0xbd437784430576 0xa040b88059090e 0x1002069c2f30e5a 0x2a41ad812f085e) (w 0xa9c16f83d7081a 0x16406980c501da 0x110c063817100fe 0x1bbc0bb80a30f7e)) (q (w 0x3740a3804b05ea 0x1dc414087dd0036 0xfbc22589748037 0x103c531404b87da) (w 0x12e002804a8147 0x15dc1f5834f0251 0x33433184ad142a 0xf3c002804b01c2))) (q (q (w 0x6c3e482810146 0x1ac4030870f0fba 0x163ee801b0f92 0x1f24035835b006d) (w 0xbea025c7dd0036 0x1a04509805d006a 0x198c0f6817d0086 0xa8c07080d9019a)) (q (w 0x1c3c15c89f7014e 0x64002804b14ba 0x163ee82810d62 0x16417780350cc5) (w 0x5c424381d300fe 0x1b4415d87dd0502 0x1dc400287bf0002 0xf6428f8372806b)))) (q (q (q (w 0xacc0ed8663095a 0xd4387814914ba 0x1b4415d87dd0502 0x143df87710002) (w 0xc541b5403585f6 0x1b443ee80350087 0x1dc400287bf0002 0xa8c09e805e806b)) (q (w 0x1f74140803501a2 0x1efc00086d10576 0x241201ac771000a 0x2f41ad404b818a) (w 0x3cc205847d07fe 0x1f7400d87c9006a 0x143df80010da2 0x38c3ee40058ee2))) (q (q (w 0x364125401b800a 0xd9c04f4035880e 0xcb4197835b06ca 0x17e15788350612) (w 0x3d425f812d0fb9 0xcc1ce807100be 0xa8c1f783ed05ce 0xba415b82810d62)) (q (w 0x15da019c3cf000a 0xc3409480a10366 0xf3c00282810fba 0xcc07080cd0cc6) (w 0x1f240ba89d480bf 0x20a423a87dd006e 0x1b4402f834306b6 0x1f6c17486ef0036))))) (q (q (q (q (w 0x1a202fc00505d6 0x132c3e487d10382 0x15dc09483a308aa 0x28447581b30e1e) (w 0x1eac3c286af061a 0x6c36882b70502 0x1417486ef079e 0x33433181a70156)) (q (w 0x17c4d187dd01c2 0xa843ae87db0e5a 0x1416c82eb05ce 0xc343ee40338066) (w 0x40405580ea80bf 0x138416b83630fa2 0x38409c40618f36 0x1244074806080d3))) (q (q (w 0x11d42f686670802 0x247c41b86890d0e 0x5d4202835b079e 0x1bbc222801b0da2) (w 0x100c3e4800505d2 0xbac3ed40338066 0x392019c0050066 0x14009800b05d2)) (q (w 0x1f6a030c01b0066 0x18443582eb0d2a 0x1b4401987bf000a 0x52c387401b8036) (w 0x2d4064866303ae 0x6c14082b70546 0x16002805f000a 0x6e1a4841301ad)))) (q (q (q (w 0x18a019c3cf1221 0x10344424005800a 0x8ec28486ba80bf 0x20c03e803d0076) (w 0x4ec32f4061810a 0x212401b80190d16 0xadc33b831b0002 0xad44fe859f05fe)) (q (w 0xec0078281131a 0xfc01e8011000e 0xb2c042808300fa 0xde35b80a500c2) (w 0x29414082b713f9 0x18e2a2800480c3 0x4346898d0149 0x1c601f89c880d7))) (q (q (w 0x90c01280670d69 0x138c356807109d2 0x3c322803f03f6 0xfe01b8011000e) (w 0xfc033c1550149 0xfc0358696807f 0x3c33b803d0076 0x1ad201dc011000e)) (q (w 0x191401d85bd09d2 0x440078007006e 0xb32003c06100ce 0x12a4002400f870a) (w 0xde25780048023 0x1201dc4d30009 0x1354002403d89ae 0x18626d8004807f)))))) (q (q (q (q (q (w 0x12033c1f30009 0x152c002406b8962 0x1f62a7800480e3 0x12041c3590009) (w 0x1344002408583ea 0x28e0fb8004813f 0x12052c83b0009 0x24a400240a791a6)) (q (w 0x2f62b280048153 0x12063c7570009 0x24b400240c992d2 0x35e14d800481a7) (w 0x1206dc8ef0009 0x231c00240dd9016 0x3d649d800481cb 0x1207ec0fd0009))) (q (q (w 0x270c00241018f1a 0x4a64de80048233 0x12095c9bf0009 0x17f4002412d90f2) (w 0x4ee3258004825f 0x1209ec98b0009 0x9ac002413f9336 0x5264788004828b)) (q (w 0x120a5ca6f0009 0x124c0024047808e 0x2ce0598004829b 0x120a7c1fd0009) (w 0x10fc002415185fa 0x556234800482a7 0x120abc2950009 0x754002415b84ee)))) (q (q (q (w 0x596131800482c7 0x1205cc0b90009 0x20c4002416b837a 0x146028800482db) (w 0x120a1c1430009 0x277c002416f846a 0x5e60c0800482e3 0x120bdc3070009)) (q (w 0x241c002417d93de 0x60e24f80048303 0x120c7c49b0009 0x7bc0024191848e) (w 0x6562a380048327 0x1205dc0bb0009 0x23dc002408b8116 0x44608880048337))) (q (q (w 0x120d1c8b70009 0x494002407580ea 0x42e0858004824b 0xa62002c1350009) (w 0x57205fc449017e 0x4d647c80f30816 0x72a0aec0030ce1 0xe1c1c4815d0502)) (q (w 0x696003857906fe 0x140be84050049 0xdfc1c383370502 0xc33880f90672) (w 0x9600380010d2e 0x140be84ed0c71 0x191401286250502 0xce41bf8387066e))))) (q (q (q (q (w 0x1600380030ce2 0x1d22012c40507f1 0x1d220bec0030502 0x1c04341a78006) (w 0x6ae003826e810f 0x16da0d6c007110d 0x1c04c41af800e 0x6ce003837e8133)) (q (w 0xe1a0dac0070671 0x1c19d41b9800e 0x6fe0038334837b 0x230a0e0c0070841) (w 0x1c07241c7800e 0x3f600380fc81cb 0x27ca09dc0070275 0x1c4f241cb800e))) (q (q (w 0x776003884e83ab 0x2020a2c0070289 0x1c0ab4081800e 0x58e003816282af) (w 0x32a0b7c00702dd 0x1c0bd40cb800e 0x646003819082f7 0x6520f0c00709b1)) (q (w 0x1c04e4195800e 0x5fe003817e813b 0x3da03cc00700f1 0x1c01640f7800e) (w 0x1e003801a805b 0xca00dc227063d 0xb040c0403381b2 0x16cc0dd81ae83c7)))) (q (q (q (w 0x15da0ddc063035f 0x28920f3c06b0516 0x16d20f7c57b006e 0xbac3e6416182c2) (w 0x1a2a0f9c0030e86 0x1eec280813900ea 0x7cc3b686cd0002 0x58209cc0030e86)) (q (w 0x14a405880af0906 0x15dc25982ab0b36 0xa1400987cb079e 0x15e44b980030e86) (w 0x1b3400087bb0f9a 0xbd416f81f30eda 0x1f3400187430272 0xc3a182b90f9e))) (q (q (w 0x1f3428e80d68027 0x2be001874303b2 0x2bc1558a010b0d 0x1b3400087bb0f9a) (w 0x2be00981f30eda 0x4c05784dd0f8d 0xc14087428027 0x1a2c079885e815f)) (q (w 0xb1417780af090e 0x2be00187430026 0x824058c0ed031d 0x1d0c0578013053a) (w 0x18c2d840138006 0x4e0098764815f 0x4e615d82810069 0x5c401681db0349)))))))) (q (q (q (q (q (q (w 0x442bb80f307ae 0xaec14087cd0af2 0x12e20b0c0030e86 0x1f1a0f9c2bb0502) (w 0x4366801302c2 0x442bb41618f76 0x1f1c00888e883eb 0x5843e685790026)) (q (w 0x1f3c00187430502 0x3be04180ee8027 0x1f3400982eb0ed9 0x5ea009c0030e86) (w 0xf920b0c125019a 0xdaa0bdc3d3005a 0x440cd41f785fe 0x7e61ec89748337))) (q (q (w 0x9e449882750215 0x1f3a085c067057a 0x1d0c15d82811082 0x1d0a0fec0f30006) (w 0x44a021c0030086 0x3b406282fb02fe 0x1e5c0f9805b0d16 0x28c04284ed0ef2)) (q (w 0xaec009858b0286 0x7f400187430502 0x2354033870b0086 0xc3a182810576) (w 0x2140db40438f9e 0x1f1c03380a482ff 0x139c26e870b0f2e 0x8063e581fd89d2)))) (q (q (q (w 0x804270810b0f2d 0x16e2085c4e30e16 0xadc420830d07ee 0x3d42e280630502) (w 0x80400187430f9e 0x2192085c10b0f8e 0x160c2bb4205810a 0x23040bd82870522)) (q (w 0xd244be8161024a 0x42c3b680010f76 0xc3a180430d9a 0x1b8410080f50022) (w 0x19c38541258f9e 0x582092c12502c3 0x49609287c709c6 0x58614082b90545))) (q (q (w 0x1f3c18a82b90559 0xc3a18283024a 0x1f1c05286e082f7 0x4940bd870b09c6) (w 0x5ee00888a0824b 0x4943e7801905f5 0x42c3b680010f76 0xc3a180430d9a)) (q (w 0x272009c0130b16 0xa0415c80670d02 0x10e03b801303a6 0x63a04ec28d0a6d) (w 0x21a085c28101e6 0x1da092c27104d2 0x4c0fe87cb027a 0x1de1de81528027))))) (q (q (q (q (w 0x4e02180130ef1 0x36a01ec0830079 0x150446640438a5e 0x54e207801281b7) (w 0x4a0fec5c70025 0x172400942018b7e 0x85622b80128413 0x4a10cc4110025)) (q (w 0x170c009421b88b2 0x88e1dd8012843b 0x4a114c45b0025 0x1154009422d88ba) (w 0x8c61e08012845f 0x4a11ac47d0025 0x11fc009423b88f6 0x8fe1e28012847b))) (q (q (w 0x4a120c3c70025 0x102400942438796 0x9262058012848f 0x4a129c4030025) (w 0x113400942558896 0x966227801284af 0x4a12dc4790025 0x61c00941898312)) (q (w 0x6760ce8012830f 0x4a0ccc1990025 0x1284009425d893a 0x98e251801284c3) (w 0xeb2009c4a50025 0x12242eb42678912 0x9ae244846a84d3 0x682136c48908dd)))) (q (q (q (w 0x103407741a18912 0x2361c0808c81df 0x972137c06711a9 0x9204dc2610136) (w 0x8bc12e40258106 0xf3c4ca42318462 0x44400881f884e3 0x126403c41f9879e)) (q (w 0x10140ca80830256 0x19c196820c84ef 0x9ee14081d90306 0x4a018c03101d5) (w 0x1c6a120c241033a 0x15da13fc6bf0002 0x10b2144c4310866 0x8d405742918856))) (q (q (w 0x5b6033816c8527 0x25ea07bc19501ed 0x9214ac235043a 0xa042bb4025879e) (w 0xa6e25582e48533 0xa4450688e50c89 0x4ac4be8085142e 0xa043d080a50106)) (q (w 0x4400184ed0e9a 0x44a148c5d312fe 0x1494022404d809a 0x8d42da429d8a2e) (w 0x14b428d8044853f 0xa9629482c68547 0x6260c4819d010d 0xa8c3e28063041d)))))) (q (q (q (q (q (w 0xa8e26e87bc833b 0x6760ce82ab8f82 0x832159c0850d2d 0x77c15c823700ce) (w 0xad62748708846f 0x67429387c1046e 0x8de0ef80d6833b 0x1c243de81d301ad)) (q (w 0x28c2163c4e909ba 0x26e2164c1fb027a 0x1c240ce87c500c6 0xb1c3e042c98592) (w 0xfe20cec19d0592 0x9cc10642c7846a 0x8360e982b900ce 0x6bc2c185810089))) (q (q (w 0x60a03bc06300ee 0x8a42cd41838502 0x8e61408238835f 0x2bc24182a50375) (w 0x51c3e287c30556 0x55429e42738f86 0x18c2c580d31452 0x556271870881a7)) (q (w 0x1ef40ce80d304f2 0x34e3e282730556 0x534095839f0a79 0x743ca86cb00ee) (w 0x162c2718a3109c2 0x34c3b587c50f7a 0x34e155819d04e6 0x131200ec1fb0039)))) (q (q (q (w 0x1dc096855f072e 0x1de03180d30022 0x18c03b820f0539 0x157a03bc7c501a6) (w 0x1dfa0a6c4c3072e 0x44264835d0062 0xd9c09f403183b2 0x4426480670422)) (q (w 0xc43ca82b903b2 0x1dc3e082b501a6 0xdba069c5310063 0x166a09fc371072e) (w 0x1a040b1419d842a 0xb0a0b1c28100ce 0xae403388ff13da 0x9ec2f541d98fc2))) (q (q (w 0x7663bb81d90572 0x183408180e9031d 0xbfc0c042118502 0xae4108863f11fa) (w 0x1bd405581730502 0x43e2816101be 0x7660ec810b0dae 0x27b4108c2b900e9)) (q (w 0xa1c0e741d983b2 0x33407081b2839f 0x6d61e981b48367 0x61e0cc8187010d) (w 0x66612983cf058d 0x9ce160817d04dd 0x9d413dc0f302b5 0x3ec0dc8134850f))))) (q (q (q (q (w 0x56c089830d005e 0x15d4146828b01e6 0xa1c0cb807f0582 0x78c1868056805f) (w 0x19c16088dd005e 0x16405c80e4805f 0xbe0b782c1005e 0xa04146828b02b9)) (q (w 0x82c029805901ca 0xb04033816f005e 0x14e02c8086805f 0x2b202bc281031d) (w 0x15d413740598216 0x15cc46a40b98582 0x1d342d7806700c2 0x100413d82c100ae))) (q (q (w 0x15e00180f30172 0x217c47f8047066d 0x3cc02b80670582 0x15e03f8850808f) (w 0x44c08b840d00c9 0xa0400480c500ae 0x2615d80f100fe 0x1a0408d80d50d89)) (q (w 0x8e40788281055e 0x277436240578576 0x1a044288057081a 0x8e4078807f0502) (w 0x8aa004c0090576 0x92a02bc2bb0502 0x18615d82810492 0x18da01ac2bb0069)))) (q (q (q (w 0x1960f981df03a2 0x73a03fc91303e9 0x1caa032c0650022 0x1c9c0f2806509c6) (w 0x52032c1390e62 0x1ea05cc52f0a3a 0xa2421a407b83d6 0x9d40ee892e81e3)) (q (w 0x10d2085c2bd0616 0x624198411382be 0x45a08dc515022f 0x784014411783fa) (w 0xa64014413583ce 0x11842288725006e 0x11c13f4029826a 0x56e27686f6826b))) (w 0x9ac721026a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,5704785945),(1,53),(2,729663412841750553),(3,1031441426146427033),(4,99517077905561),(6,128657491853445),(7,227053312368682),(8,1876195),(9,9445732883617782431840),(10,128657491853459),(11,128657491853475),(12,140202028212381),(13,1135039063399366701),(14,77078319114303449845997593),(15,563003284097572889),(16,3579091739246523301920),(17,72846488485888830138253452),(18,14899912905),(19,68614657812426118185689251),(20,76473782435556781670629420),(22,1031440325292630162),(23,12953395353),(24,140751716917332),(25,120960574726297),(26,117110136520857),(27,1925347),(28,972894629648474265),(29,15973761222),(30,15168250022),(31,15973761190),(33,139103590523081),(34,1053962173800874068),(35,1384601),(37,6789217058628868137096),(38,55616491349509745386070149),(39,1126028564334477490),(40,140203102118041),(41,783719254499467401),(43,972877035583226004),(44,105564458917952),(47,905324690909896840),(48,99516071182432),(49,17114734831),(50,54710239760701385718726697),(51,1384615),(52,117110136447109),(53,1859747),(54,37783101264017565820493849),(56,17114718443),(57,9298240007368016109740),(58,12349415571),(59,1153054009986555988),(60,1053962173867958469),(61,71637267513869819694121108),(62,17114718383),(63,139103590564018),(64,9224331403093154742421),(65,1646791),(66,1368227),(67,11678236816),(68,1139541012483276900),(69,140203907399849),(70,8892384611750058303693),(71,1080994217999425708),(76,12819243169),(77,9445732885817342435424),(78,101166211080339),(79,16040648871),(80,106115624247462),(81,1433767),(82,15369576614),(83,125908377215140),(84,137453047791779),(86,12886376512),(87,1153061709118578910),(88,815249400431583379),(89,1622179),(90,12752191635),(92,1139541013222342803),(93,1153060609606852813),(94,1153061708514328752),(95,4612172453919945162781),(96,208915598712877),(97,729669461565677620),(99,17114685638),(100,1949859),(101,534850852282936980198168666248),(105,17181605972),(107,15839568036),(109,1153060609002922192),(110,14497161363),(113,140200686035097),(114,106114818711696),(115,176480005660701),(117,125906229469332),(119,13490135187),(120,75566202654155718390333618),(122,140203907653830),(123,1126020867618939061),(125,13356130436),(126,1148557009375273153),(128,139104396026052),(131,131952938418217),(132,9445818464104860745873),(133,905329640792727718),(134,977378986480083097),(135,12885426217),(136,140203504844978),(137,75566055071195379098968215),(138,900812295524974729),(139,77076142299430157857177696),(140,140204713058494),(141,72844901930778955745706080),(143,563003285439750169),(144,2629913),(145,1026915284316102803),(146,97318390276254),(147,905319193217540233),(148,16175161510),(149,16175161545),(150,15839568068),(151,15973761225),(152,125357211844672),(154,900825490133786668),(155,8634067138275356352716),(156,14295670937),(157,77380661420846270536614062),(158,132506520559789),(159,972890232944377992),(160,8228108097735776280608),(161,1148519071995863184),(162,13490462889),(163,17181942011),(164,69218382699322255382610066),(165,1148543264473268265),(166,77380144857966264241111245),(167,140203907424449),(168,1126025815219912873),(169,119311307448416),(170,116559507660884),(171,106113677861014),(173,94569274875948),(176,99517145055380),(177,1085468677414133896),(178,9445881516148911374481),(181,125906430877865),(182,15973785769),(184,12349366422),(188,77380587633869977577750728),(189,129757741752521),(190,16107593840),(191,1017911383730454691),(192,104465954128041),(193,12752167081),(194,1441187617906696224),(195,95668317397088),(196,106114550341728),(200,8375637058864568017042),(201,15973294243),(202,1022438076189417653),(204,140202028351584),(205,140203907653798),(206,9445872513899808071776),(208,5940563246247708852321),(209,140203907629225),(210,1148557004073222276),(211,16107602032),(212,9445818464107209826449),(213,132504104607902),(214,140200686117008),(215,9445872513899808006240),(217,959379432719794325),(218,117112149655684),(221,1153061709118578924),(222,124805442584708),(223,108312768168068),(224,1125997774250328196),(225,131954818482216),(227,132503030800542),(229,869295895099064464),(230,815242252061605928),(231,137454121558163),(234,66498890031626628634001540),(236,17047134377),(237,6789217068525211033733),(238,106114751733918),(241,104465551401113),(242,16980598869),(243,16778936483),(244,1053967671761666148),(247,1139543212715499690),(249,125906229338245),(250,137454323122354),(251,12147957823),(252,1148543813356658866),(254,141304358510688),(255,3579051196402905620505),(256,141304359002208),(258,140200686035107),(259,7084364968756828586048),(260,141304224686176),(262,132503299268777),(263,140754603065563),(264,12148088979),(265,56496835052262675079280277981242294357),(266,139103053717600),(268,119311307055200),(269,121510330343520),(270,141304358903904),(271,118759269539972),(273,114912724066400),(276,139103053652064),(278,121509793472608),(279,121510330736736),(280,77380144785897674012991584),(282,17114587232),(283,129757741490349),(284,1148519072197238937),(285,140202699612256),(286,14966579296),(287,132505178546272),(288,77379443782593027605930080),(289,132505178087520),(291,14564270176),(292,14563876960),(293,972878686528413844),(297,14564368480),(298,121510733455456),(299,139103053766752),(300,121510732996704),(301,14967070816),(302,9445732885817342951520),(304,9445732885817342558304),(305,9445732885816805687392),(306,8449581680390569140357),(307,941364485729419361),(308,1157563658807017569),(309,8154442781860312612961),(310,9298154428527721807969),(312,8412706208291128705224),(313,131952737984624),(314,12953575568),(315,8892353077754895835317),(319,864785696656367660),(328,2080809),(329,1153061709118578784),(330,140203907702880),(331,9224444023324234522794),(332,137454121795765),(333,8892362092102117138596),(335,1153061709118160992),(337,125358553571412),(339,972877035583201416),(345,954854940022440020),(346,116559507759188),(361,9335106469518751998149),(375,828761848245592211),(411,109412279795844),(418,125358889443369),(419,8855252399832945541232),(422,14899937427),(425,954875284611965060),(437,12752167065),(441,129757741490339),(460,995414278663643334),(472,1148550412104351937),(473,12148064409),(475,37783101313559911037378585),(492,140202900938930),(500,116561655005225),(505,8117540287062857556101),(522,37782067953580825005703188),(524,1126024166354886803),(526,972878686528413717),(566,16107995177),(569,92369178206232),(571,13423140965),(579,815249400431583365),(605,7859128216003466666008),(611,1126025815018324131),(614,8855396521617889861744),(626,15302459505),(635,9408970009754893353000),(672,16175194347),(681,16107995336),(714,2072827),(723,110514274730036),(751,229256563695645),(761,1157550456076796000),(774,3449113),(784,68725181227028),(795,774708206148550700),(796,756693807639068712),(801,3547457),(808,1026909785281298532),(819,3514721),(824,810737003167514676),(826,104466155503782),(827,864780198695960640),(829,729666712316706840),(830,1134996176338190460),(832,101167016493215),(833,110514274631720),(842,68725181227033),(846,106115691282476),(881,1067470223769706644),(927,1053962173263806516),(948,1053962173263904832),(982,99516809420948),(1015,138001461477542),(1023,563009333223923732),(1026,3416445),(1038,208915598581789),(1044,122060287942854),(1049,12986944728738130567197),(1051,563003286044246048),(1056,1148524020201046166),(1065,9408924951217289167008),(1072,1031448573777617060),(1074,140200686035110),(1076,1153061709319864540),(1092,131403183644834),(1106,3449173),(1116,1277980),(1130,101167016493209),(1138,1031448572972146821),(1140,137454121820338),(1141,104465954054307),(1146,104465954128025),(1150,1441187619047448601),(1151,12349390995),(1152,12987016787981905764384),(1156,138003609223366),(1161,16980599013),(1165,120960574890132),(1169,1153061704688738463),(1186,104465954128031),(1194,1031417233601527832),(1197,16980025372),(1202,1053962173263708200),(1208,131953475354665),(1210,1053968221517553861),(1211,141304223629408),(1212,1441205211435089949),(1214,1085493419445952713),(1228,1153060609002873052),(1233,120960776315076),(1244,9445818464107209531561),(1252,14295810201),(1255,1441214007528112169),(1262,7969822190145161576581),(1277,101166412488767),(1293,8449581680390569533588),(1300,1153054011731583152),(1304,125358554021972),(1306,125356406538292),(1307,131956697530480),(1318,109962437894184),(1327,16107765801),(1328,15302459433),(1332,125355600453672),(1333,138551887888425)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2369361 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x32a0aec36b04fd 0x49c18a82fb081a 0x1ccc11c815d062e 0x9fa065c27f0576) (w 0x19437b415f8766 0xaec140848703b6 0x103415340658b16 0x57c04280650c6e)) (q (w 0x57418b81270196 0xaec09a87330472 0x1c5a032c71704fe 0x6439940cb8272) (w 0x4d603287270e2e 0xf3c11a808307f1 0x1b6c00f873302a6 0x1c9c06586bf026a))) (q (q (w 0x32e38d873100ca 0x15e41e784050051 0x19439380cb0e66 0x7d4270872a8053) (w 0x1943938281079e 0x32e01487210e2e 0x32e06585790e65 0x4d601484e10e41)) (q (w 0xae407588eb0101 0xc542c2815b0502 0x6409a872b05f6 0x19439387170e66) (w 0xa601487210196 0xa2032c2531345 0xa2c26340298006 0x32e033810a8103)))) (q (q (q (w 0x1c5a085c69d0051 0x4d608580030306 0x4e609a84e90ded 0x6aa0a9c8f50d7d) (w 0xa0409c872f128a 0xa40018717056e 0x28c08d41398216 0xc38b8029056e)) (q (w 0x68208dc1390216 0x214c2e2892302ca 0xba415b811b0e66 0x4e401480030e2e) (w 0x4d437b810701f2 0x42c15b828102a6 0x41e01480030e2e 0x1bdc08384ed0e41))) (q (q (w 0x1c5c08580a1026a 0x21a014c0290006 0x49c02f410782b2 0xf3c12983ec80bf) (w 0xd2c07083ee8217 0xa7c12081ac8237 0x99a09ac247046a 0x94c41441398352)) (q (w 0x884122803e82a7 0x94409d41599112 0x56e00086c08277 0x1d603a80670291) (w 0x1320a4c91302f1 0x2e00580f30186 0x6f2026c16b0301 0x4367406b80d6))))) (q (q (q (q (w 0x3400a83368187 0x8dc014415d802e 0x5960418a6082bf 0x4044cc82d30291) (w 0x15e410482928203 0x1be400881a28293 0x139c27687450e92 0xfcc09f416b89c2)) (q (w 0x1cfc03c86710732 0x120c06380b301ba 0x1cec01285a7080a 0x28d2012c74d02d6) (w 0x1cec3608051008e 0x943a0816b0002 0xbcc01440b38e9a 0x1b3c27186bc818f))) (q (q (w 0x22e36b80f50116 0x13b4367816d0d79 0x22c04186c709c2 0x1b3a045c6d700c6) (w 0x137423984e712aa 0xa2045c08b0da6 0xb9c014413f85e2 0x5be0ef802882d7)) (q (w 0x1320a6c5250299 0xc43a0404d8196 0x400c87c08197 0x69a0bcc2730da6) (w 0x5e43a4418f85d2 0x5e60c787730006 0x63e00082e90ee5 0x13320bcc1790fc1)))) (q (q (q (w 0x2061e780eb0102 0x20429c839f00c9 0x21a41e7857709ea 0x8543f089770af2) (w 0xbec00187490502 0x86401c406582f2 0x18ea01cc0030e92 0x85c4fd88fd001e)) (q (w 0x13340f6806b036e 0xa040b080e1019a 0xe4369806503a6 0x1d240bc86f10ebe) (w 0x1b4a007c7730006 0xe63b9800104e6 0x1f02032c5730321 0xae400780398072))) (q (q (w 0xd1a007c0030e92 0xa0406c81610162 0xd1a040c0030e92 0xc3a481610422) (w 0x384066806a8163 0x15e41e785770162 0x1f8400187490502 0x204369801f0fbe)) (q (w 0x3c01c81790de2 0xc340c0400f8ee6 0x3c0be82bd0fc2 0x1f8418a8180801f) (w 0xc3a482830572 0x242409a400f801e 0x7f411a82470106 0x63c2ef86f08073)))))) (q (q (q (q (q (w 0x1bc40ba803880d7 0x40c024879d05d2 0x3a4035860b020a 0x3c38882911082) (w 0xa040008773056e 0x2dc17486f08073 0x1f0400087730072 0x417587728073)) (q (w 0xe601c87df0f82 0x3c388805114bd 0x3c38887e108da 0xa201cc0390da6) (w 0xb6c014404983a6 0x1ae295802880a3 0xa2040c22705f5 0x89c11240b18a66))) (q (q (w 0x1be113806e81d7 0xa2082c2270a71 0x89c29d41358466 0x48e113812282f3) (w 0xa2039c22700e5 0x4f4014417d9372 0x4960928028827b 0xa200ec2270039)) (q (w 0x89c0474029841a 0x1ee113807a811f 0xbba0acc22702b1 0xe8c1f541238246) (w 0x30c3b7418f873e 0x34002867a8187 0x30c3de400d802a 0x3600b800c802b)))) (q (q (q (w 0x1e5200bc00f0e21 0x1f0a061c6c70002 0x2fa0c8c6d50002 0xa4438a40bf8a22) (w 0x65e001874d03b2 0x12ea025c2bb0095 0x36406680e1000a 0x3861e9802c819b)) (q (w 0xd320d0c285098d 0x4fc45c41a984a6 0x6b610d88b8827f 0x2fa0a8c3cf02a1) (w 0x4ec19340bf838a 0x20cc3358643062e 0x1bf417f847502ee 0x51c07e8119015e))) (q (q (w 0x13a07ec703032e 0x2bc06d85290476 0x3f40cb823f0376 0x246a06dc2810e06) (w 0x13c0648451019a 0xa0428c85290aba 0x4a40d8815881fb 0x11444b2803703de)) (q (w 0x31c2cd82df08c2 0x2f605e81968233 0x654066807b06d2 0x11441e8829903ce) (w 0x146429480fd009e 0x1c0c06d80770232 0x1ee06386fd0502 0x15a4015809100dd))))) (q (q (q (q (w 0x11841de802307e2 0x1dc4b280790a52 0x15b42bd81e50afa 0x1c0c06388b900f6) (w 0x3d400b402385ea 0x1c0c27084e70e1a 0x7942de80ae8057 0x5c07384750e26)) (q (w 0xbfc27383250042 0x23d40bb84430e06 0x1c241408249081a 0x159a010c197080e) (w 0x5c04f81cf0b42 0x4438184e70056 0xac23b870c8057 0x50c04b809500b6))) (q (q (w 0x3b4025809d055e 0x21431c402b8502 0xac0a188d50016 0x65c01088b9021a) (w 0x65a005c281051e 0x1af437e802181c6 0x9f427380168057 0x16e412681cb022e)) (q (w 0xadc140830d10ca 0xaa02dc23503fa 0xba438988b90d2a 0x1072015c6fd05d6) (w 0xf7c14082bb0016 0x1be45280010d7a 0x112403786851039 0x692037c02b0e26)))) (q (q (q (w 0x92c04280d5018a 0xa0415d800b11aa 0x1bc00086bd032e 0x2c125406f8056) (w 0x22e406882810576 0xac00086bd00de 0x1c2400c88b88017 0xae0cb800b0033)) (q (w 0x286a037c59501ed 0x6ea03bc3cf080a 0x139c00b85bd0a46 0x68406680770e06) (w 0x15e40058709079e 0x16f40114077832e 0x1c3418e84dd002e 0x1dc3868a4d06ba))) (q (q (w 0x7dc35e4023832e 0x1c4c073801f12f2 0x2592011c02b0046 0x7e41ec84cb031e) (w 0x1c0c270870d0022 0x7341e786830222 0x94c0cc82350352 0x204011800b0e12)) (q (w 0xb2c18e802b0266 0x1c2203bc281032e 0x1bc011800b04a6 0x1c240118077042a) (w 0x161447440238016 0x1bec008806f832e 0x2c38484e10e1a 0x1c0c01186fb0506))))))) (q (q (q (q (q (q (w 0x65c341819880ef 0x2c38486bd003e 0x1bec16f87130056 0x30203cc0770046) (w 0x364030407b900a 0x186005870900f2 0x36450d80e1000d 0x18f40fb8978800f)) (q (w 0x1ec003870c8123 0x1dc03c80610122 0x144015800b0e12 0x8c37d82df0e26) (w 0x14600f8252800f 0x1c02884070d79 0x8c37d82df0e26 0x1e015800b0e12))) (q (q (w 0x5c0cb80630761 0x199c20287031202 0x163c41b868708ea 0x101c35e844502ea) (w 0x1c37e82eb0e26 0x94c00587090056 0x13da011c00b0e12 0x8d414a80af0462)) (q (w 0x1c0a786fc80a3 0x9b415083ec80c3 0x5341e780510536 0x2c3848011041e) (w 0x8c175802b0266 0x18c00386fd0b8a 0x65c030870314d2 0x18e4102819680a3)))) (q (q (q (w 0x1c241e7811b01ba 0x1c37e80230016 0x38c1db86bc8017 0x1c0c0cb850f00b6) (w 0x1c4c02880170016 0x1c37e82eb02d6 0x7c00c40078056 0x1bf2005c6bd0002)) (q (w 0x65c389800b056e 0x6606f88b88017 0x65a011c10f0df9 0x30c3b3402b8b7a) (w 0x95c114876880a3 0x1bf4000870880b7 0x1de00186f880c3 0xab415780a3020d))) (q (q (w 0x1ee0a4819680f3 0x1dd2048c23f0acd 0x4dc02240af8322 0xfa060c25d0446) (w 0x8d40cb403f8146 0x376100819681b7 0x69a06fc4531171 0x15f414c40e18072)) (q (w 0x3b432840e387a2 0x3d617488b881cf 0x3de25681d110c1 0x1d1207ec1390abd) (w 0x65a083c0030042 0x7c09f410d843a 0x1d040658197043a 0x1374070410f8006))))) (q (q (q (q (w 0x1d02087c7bd021e 0x4463e18003018e 0x44208bc5bd01a5 0x11c365410f821e) (w 0x72087ca31021e 0x65c02386cb022e 0x7615180e1021e 0x1960778065025d)) (q (w 0x763de801d02a9 0xad2077c4e701c1 0x7410e80e102da 0x3860cb80d30b3a) (w 0x158c10184ed0e11 0x35c0968795072e 0x9a40cd897d0a4a 0x34c022859d01c2))) (q (q (w 0xc7448985810b06 0x11600e8011032e 0x1c2400881a3032d 0x1e54077801d07d2) (w 0xf5c15980a481a7 0x1d0447280450532 0xc00e801101a6 0x11600180b2803b)) (q (w 0x232069c4e90df1 0x4045408d8706 0x38628e829681af 0x1dca077c1b30dc5) (w 0x743b5410f8052 0x45e0078a368223 0x752070c57b01c1 0x444724119836a)))) (q (q (q (w 0x13615e804c8253 0x58a096c14b032d 0x11c03a41378572 0x4e62c0819680eb) (w 0x65a09dc583032d 0x17140cb41438b42 0x52618a8196828f 0x65a0a5c5a5032d)) (q (w 0xc340cb406380c6 0x1f603e8196829f 0x65a0aac485032d 0xc640cb41638906) (w 0x64618b819682db 0x65a0cac311032d 0x7f40cb407180e2 0x66e2dc81968333))) (q (q (w 0x65a0d0c5b3032d 0x16c40cb41a38b6a 0x69623188b8832f 0x22e2068c0d11171) (w 0x62c45c418d831a 0x33e06788b88317 0x22e20d3c2591171 0x4cc0cf41b1845a)) (q (w 0x6ce099826a833f 0x65a040c1330101 0x36c0cb413380c6 0x472038c071036f) (w 0x9c202ac055019e 0xfea067c3cf031e 0x4761e7825301b6 0x148c05d854101f9)))))) (q (q (q (q (q (w 0x2ee03d89130202 0x68207ec1670225 0x18c2ca8101829e 0x57401d41138b96) (w 0x59e2b5813b0272 0xa620c7c14f0345 0x4e40f441b98022 0x343b441bb8276)) (q (w 0x54e06d8152801b 0x9240cd814f0019 0x5760ae80db07f2 0x6f60cd823d0355) (w 0x15b409d813902b9 0x18c08683a3036e 0x716000801c82bb 0x5a009c0db0025))) (q (q (w 0x25e4191807b04be 0x13a40338712802f 0x13743ea8011007a 0x68201ec4e70f3e) (w 0xcc20e5c063028e 0x6820e6c27d028e 0x5040cb41d380c6 0xa0402241418342)) (q (w 0x75606d81a28343 0x46200dc15d0035 0xf3c202811b004e 0x9d40b381ca804f) (w 0x2cc39b411980c6 0x34400c80148237 0x76606387d482bb 0x76e18e836b0029)))) (q (q (q (w 0x190c02389cf0e19 0x74224858f0d12 0x4fc18e82ff002a 0x2f20edc1d903b6) (w 0x77e0868a61047e 0x61c12182490025 0x6444bc8087021a 0xa4004836b05fe)) (q (w 0x11242c786890c86 0x540ed87d3027e 0x4e0ec831d003a 0x54a00ec281006a) (w 0x4c0ec801f02ca 0x4fc00e86cf0e1a 0x4963408124803b 0xbfc07f812111f9))) (q (q (w 0x10415888eb01d2 0x7b40b981250416 0x2ac06c80cd0d9e 0x4c14082b902c2) (w 0x4e09f801d0092 0x62c043819100f1 0x15c02a80e6803b 0x28c09340418576)) (q (w 0x12615d809d0096 0x32400e840d0081 0xa040ae846d00c6 0x1c3418e80090576) (w 0x1564ad87d48083 0x298202bc1910559 0x1942020c70d0082 0x10203cc1d70392))))) (q (q (q (q (w 0x84403c4041808e 0x1e618e815d02c2 0x540ae891b14c1 0x1e4386831d0082) (w 0x1f4c0958a60813b 0x37c0d2806d03d2 0x15404e8437035a 0x1b3c00a80790e1a)) (q (w 0x106009831d0082 0x11d402ac02b0265 0x1f54246859508da 0x6143208667003e) (w 0xd4367406d82ee 0x10dc009828100da 0x52415740358082 0xd4023870c80db))) (q (q (w 0x13ec2cc8140806b 0x165421b83cf0aee 0x1f54228846103d2 0xd436781a1003e) (w 0x15da01ac04102ee 0x6ec01bc3cf006e 0x95411781e90342 0xce0198035806a)) (q (w 0x17cc0d182310375 0xac0d140798fa6 0x1e400f87d50b2a 0xc9412f82ff0fa6) (w 0x40c306863f0652 0xf3c0b983fb01d2 0x1f542ca80a880f3 0x33403c8253003e)))) (q (q (q (w 0x1b3c0d080130156 0x1e61e780410066 0x1f542ca80550aa5 0x1e448d810b003e) (w 0x10401986cf006a 0x224015859a80ab 0x9c27285950fa6 0x7c3ea85950aee)) (q (w 0xf3c02a80db02c6 0x1b3c0d080350082 0xd1412540278066 0x48c042865101aa) (w 0x4c02388d50e1a 0x9c00a82bb0502 0x5940964013863a 0x53c2b581830e1a))) (q (q (w 0x5d441b8475031e 0x4c3b780f5088a 0x77c03181bc802b 0x1dbc0a7801508da) (w 0x60c38640158026 0x4c3b7814f002a 0x60c236870c802b 0x4c3b78147029e)) (q (w 0x53c0c14015802a 0x5408386ce804f 0x45200ac0130ede 0xbac3ea4033812a) (w 0x4e009876f002a 0x4e00980030e89 0x8f40d1856f0301 0x47200ac33103ba)))))))) (q (q (q (q (q (q (q (w 0x52433a403581e6 0x1fbc06d818e8083 0x66415e818903e2 0x28a408c4055829e) (w 0x4a03cc1470212 0x256c056408989c6 0x27600c810a812b 0x1c402d40a3835a)) (q (w 0x6da038c59500b7 0x67a054c1390a82 0x95407e82610136 0x8c4054800d0276) (w 0x36c08e83cf04a6 0x2a627480388137 0x1da04dc10d0135 0x3560448077800e))) (q (q (w 0x4a06fc06302f9 0x35408780e789ba 0x1ffa07ec0030e6e 0x143407fc449016e) (w 0x16602c80d48207 0x1d9a02bc1f100ad 0x43427080630122 0x1da42a0855e8123)) (q (w 0x3f40d381b10036 0x30627980c08037 0x8fc123801b04b9 0x4c06d84e10ece) (w 0x251200dc0e70ee6 0x1374007410782da 0x354009801b021a 0x71c048401b812a)))) (q (q (q (w 0xae40818773020e 0x1b0c05f87370502 0x24403887748123 0x3f402c801b0222) (w 0x82a038c0d50026 0x98c10380930132 0x414033839b11fe 0xae4038859b09e6)) (q (w 0x5b404380030e6e 0x36c0db81a3049e 0x2443ba859500f6 0x3f406a80130222) (w 0x23aa038c01b00b2 0xae433b80810292 0x36c0d480ad00d2 0x6c07e80d50123))) (q (q (w 0x304067409380e2 0x23c06d8253036e 0x165403d8215033a 0x3f403883db0126) (w 0x3fc048811080e3 0x1c406e87750a22 0x3f402c86c30036 0x44200dc0d50026)) (q (w 0x11c045405981ae 0x6c088800100e3 0x22c01a800181aa 0x1ee09f80b2806b) (w 0x6b404e80450035 0x26c007401b8002 0x35400d80f909ba 0x601a80130002))))) (q (q (q (q (w 0xe4050809f02a5 0x66c26f80030e92 0x66c0318199029e 0x40cc814f01b6) (w 0x5200dc0770026 0x6c0a782bd00aa 0x45a000c0010332 0x11200ac01309ba)) (q (w 0x6e0988089000e 0x23d4083819100bd 0xd607989dd043e 0x6a02ac063025d) (w 0x7c03d405f80e2 0x3f4000805f0006 0x39c014800e80bf 0x6c001805f0e96))) (q (q (w 0x1ac01580de8053 0x6c01480e7001e 0x17e023801a8053 0x1d9c02e8681010d) (w 0x15c270813700ce 0xc39b82810572 0x6c073800f0026 0x196031806480bb)) (q (w 0x1014097827707dd 0x1384061406b879e 0x724108800480e3 0x1384363806902c2) (w 0x1aa002c0710032 0x1402c801900c6 0x3c02e805f008a 0x1600d801301ce)))) (q (q (q (w 0x18c0c980cd00d5 0x3a00cc0d70222 0x6400d804500ca 0x1374022801b001e) (w 0x5b402940198026 0xa0409b81e300ae 0x116022801b058a 0x2f433383b5091d)) (q (w 0x5a400b81c70c82 0x74c0cb82ff08ea 0x5dc01481fb00c6 0xac2ca8001000a) (w 0x1b1a00bc01b001e 0x5c270879f003e 0x6c009800f008a 0x137400c8001000a))) (q (q (w 0x392000c05d0026 0x59c08040058ade 0x51c03182791452 0x1be4000c0150002) (w 0x3e00984e30006 0x60078001000d 0x6ac0ca81550335 0x3e031814700f2)) (q (w 0x600984e30001 0x4008828300dd 0x7c27387668027 0x20200ac01f0ee6) (w 0xf4407840138026 0x5e09d825b04aa 0x18c046816711d1 0x1d200cc0010022)))))) (q (q (q (q (q (w 0x6e000804d057a 0x200fc4cb0001 0x14bc00040298986 0x1360588000808b) (w 0x2029c1d10001 0x147400040578992 0x1764be800080b3 0x202fc2130001)) (q (w 0x994000406592ea 0x1ae1b9800080d3 0x2016c02d0001 0x29c000406f814a) (w 0x1de09e800080e3 0x2008c0110001 0x7cc00040438086 0x1ee0af800080f3))) (q (q (w 0x2044c14d0001 0x1fc000408d82f6 0x23e05c800080ff 0x2048c1290001) (w 0x5bc000407580ea 0x2560a880008127 0x204cc0f70001 0x6e4000409b81c2)) (q (w 0x605d8000813b 0x274077813902f1 0x234048809f836a 0x1a052c2810032) (w 0xa0400c802714be 0x53c0508085014a 0x1f7a013c02502d6 0xf61408019007a)))) (q (q (q (w 0x1a005c2b90015 0x24a005c00b00ea 0x1c404c8091013e 0x5600a8071811a) (w 0x194006804d003d 0x7c09c8036803f 0x24c09f8015002e 0x5614080190022)) (q (w 0x2e0388a5f0015 0x2741f8813900c9 0x2c00980a2802f 0x22c1408019002a) (w 0x4ec1e882988017 0xae403a40138022 0x1cc0328028802b 0x6d404e80170272))) (q (q (w 0x1e43d6809300a6 0x64009800b01b2 0x9c01e82810022 0x297c0e1400b804a) (w 0x2e001800a8027 0x5e39d84e70e91 0x6608982eb0e91 0x272000c02b0001)) (q (w 0x1cda00fc595079e 0xf44071807f0342 0x34c00c400d801a 0x662ca809505d6) (w 0x5a012c9710df1 0x2c046801f0002 0x11402c800c8003 0x2c00880190002))))) (q (q (q (q (w 0x11402c804e8003 0x60018000801b 0x3ea006c5950019 0x101c1e788e900d2) (w 0x165400080111392 0x15401c40018016 0x1fa005c0010022 0x10940d9401787aa)) (q (w 0x7e0ad87368033 0x9e031810d036d 0x18c086808902cd 0x6ba013c0270022) (w 0x23a015c595008a 0x1ea01bc5950832 0x9201ec5070a1e 0x960018145001e))) (q (q (w 0x6c39d84ed0df1 0xfa00dc0250006 0x1af2012c01100fa 0xc00f403f80c2) (w 0x7e000801b0222 0x63415f840d0069 0x7340024035803e 0x160a782bf0396)) (q (w 0x1be439d84eb0e91 0x6340028035005e 0x19c2002c003003e 0x22940ab817100be) (w 0x163c34280f3016a 0x11240a782bf0022 0xc3a580010e82 0x46a002c01f000a)))) (q (q (q (w 0x1600280038006 0x56033806f0029 0x408880d70045 0x7e002801501ea) (w 0x25c0e781430acd 0x12402582af0066 0xec043833701da 0x13a401c8063004a)) (q (w 0xa040088009003a 0x11c00380790576 0x7c06887ad00a6 0x1a004c001000a) (w 0x54007803909d2 0x51c52f400f8002 0x105200ec28f0196 0x7404580b702ea))) (q (q (w 0x1c0748001001e 0xa0415b814f055e 0x3fc045400f802a 0xe4018850f003b) (w 0x5ac00780270332 0x47c045400f8002 0x2400780010222 0xf400e401f800a)) (q (w 0x9c01c80010222 0x24000800f003e 0x2d433e400f800a 0xadc15680850122) (w 0x1c4c5358281029e 0x400a800f015e 0x5fc0df400f800a 0x1ec1778057026a))))))) (q (q (q (q (w 0xaec14080110126 0x1b4040401d80f2 0x7e15d828101da 0x17406481670381) (w 0xea011c01100c6 0x2a2013c0c9066e 0x1e400e801f0046 0x841408047000e)) (q (w 0x1884088401d8002 0x24c3d680ab0002 0x4403180268047 0x74011801f0026) (w 0x4e0108079008e 0x19f404280410101 0x7603c82bb003e 0x4c00e80770151))) (q (q (w 0x3c0238021000e 0x1600080050012 0x12001c01b0005 0x2a003c00312b6) (w 0x4175803f09d2 0x52c04d4009802a 0x3b420c82af009e 0x165c03581590382)) (q (w 0x31c14085950022 0xb7c15d80910086 0xb40bf81c08017 0x166c02c803701d6) (w 0x2401282df0016 0xa0400080110032 0x10c0638595013a 0x1c00180050122)))) (q (q (q (w 0x15c01b802c800f 0xaa41ff40098052 0x20c0ea80db048e 0x1c2ca80dd00de) (w 0x7fc0284007800a 0x2e088808b007e 0x443d681cf0059 0x54003895b0016)) (q (w 0xc1758595013a 0x2352007c001000a 0x3c06281c1010a 0xa0400582bb00f2) (w 0x5400082eb0b2a 0x14001800712b6 0x166c00b800c8017 0xc2ca80dd0502))) (q (q (w 0x37402d800b000a 0x1654175808b038a 0xc002800b0002 0xac1a98008801b) (w 0x2c006807901ba 0x1654001809d000e 0x8011000a 0x0)) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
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
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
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
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h28 h44 h52 h59 h60 h64 h91 h94 h107 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u63 := (R u60 (R u59 (R u57 Z3000 57) 59) 60)
  have u51 := (R u60 (R u59 (R u57 Z3001 57) 59) 60)
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2369361 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u52 Z989 52),(R (R u107 Z2222 107) u123 123),Z3422⟩,⟨(R u71 Z321 71),(R u121 (R u91 Z1265 91) 121),Z2418,Z3874⟩,⟨(R Z568 u44 44),Z1555,(R u101 Z2745 101),Z3986⟩,⟨Z787,(R u101 Z1891 101),(R u121 Z3142 121),Z4091⟩⟩,⟨⟨(R u1 Z41 1),(R Z1070 u69 69),(R (R Z2299 u41 41) u61 61),Z3545⟩,⟨(R u1 Z398 1),(R u94 Z1331 94),Z2484,Z3914⟩,⟨Z602,(R (R Z1627 u28 28) u30 30),Z2788,Z4005⟩,⟨Z806,(R u101 Z1938 101),Z3241,(R Z4113 u63 63)⟩⟩,⟨⟨Z141,(R u71 Z1163 71),Z2341,Z3618⟩,⟨Z460,(R u91 Z1428 91),Z2577,Z3942⟩,⟨(R u94 Z688 94),Z1735,Z2833,Z4025⟩,⟨Z877,Z2051,Z3294,Z4136⟩⟩,⟨⟨Z188,Z1199,Z2372,Z3754⟩,⟨Z486,(R u94 Z1534 94),(R u60 (R u52 Z2661 52) 60),Z3965⟩,⟨(R u71 Z745 71),(R u52 Z1834 52),(R Z2907 u116 116),Z4063⟩,⟨Z910,(R (R (R Z2141 u41 41) u44 44) u58 58),Z3323,(R Z4164 u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1008,(R u107 Z2254 107),Z3432⟩,⟨Z334,(R u121 (R u91 Z1274 91) 121),Z2435,Z3879⟩,⟨(R (R Z572 u28 28) u44 44),(R u91 Z1584 91),Z2758,Z3990⟩,⟨Z794,(R u101 Z1899 101),Z3155,Z4095⟩⟩,⟨⟨(R u65 Z65 65),Z1079,(R u101 Z2311 101),Z3564⟩,⟨Z436,(R u91 Z1384 91),(R u121 Z2516 121),Z3925⟩,⟨Z632,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2793,Z4010⟩,⟨(R u1 Z817 1),(R u37 (R u7 Z1973 7) 37),Z3251,Z4121⟩⟩,⟨⟨Z161,(R u71 Z1171 71),Z2348,Z3641⟩,⟨Z472,(R Z1446 u124 124),(R (R Z2591 u116 116) u122 122),Z3950⟩,⟨(R u94 Z697 94),Z1752,Z2841,Z4030⟩,⟨Z892,Z2056,Z3304,(R Z4148 u51 51)⟩⟩,⟨⟨Z264,Z1209,Z2376,Z3763⟩,⟨Z493,(R u94 Z1538 94),(R u60 (R u52 Z2665 52) 60),Z3971⟩,⟨(R u71 Z751 71),Z1855,(R Z2911 u116 116),Z4069⟩,⟨Z915,Z2154,Z3333,Z915⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1020 u116 116),Z2262,Z3439⟩,⟨(R u71 Z363 71),(R (R (R Z1309 u25 25) u28 28) u30 30),(R (R Z2461 u44 44) u64 64),Z3899⟩,⟨Z591,Z1589,Z2771,Z3995⟩,⟨Z798,(R u37 Z1910 37),(R (R (R Z3183 u30 30) u58 58) u61 61),(R Z4102 u63 63)⟩⟩,⟨⟨(R u65 Z70 65),(R Z1102 u30 30),(R u101 Z2320 101),Z3570⟩,⟨Z444,(R (R u91 Z1391 91) u123 123),(R u121 Z2529 121),(R Z3930 u51 51)⟩,⟨(R Z651 u69 69),Z1657,Z2797,Z4015⟩,⟨(R u65 Z849 65),(R u101 (R u71 Z1999 71) 101),(R Z3258 u123 123),Z4125⟩⟩,⟨⟨Z180,Z1182,Z2361,Z3668⟩,⟨Z478,(R (R (R Z1472 u25 25) u30 30) u61 61),Z2639,(R Z3955 u51 51)⟩,⟨(R u7 Z716 7),Z1758,Z2855,Z4052⟩,⟨Z899,(R u121 Z2096 121),(R Z3312 u124 124),(R Z4153 u51 51)⟩⟩,⟨⟨(R Z298 u69 69),Z1220,Z2380,Z3823⟩,⟨(R u91 Z525 91),(R u94 Z1543 94),(R u37 Z2710 37),Z3976⟩,⟨Z768,(R Z1869 u116 116),(R u121 Z2942 121),(R Z4074 u51 51)⟩,⟨(R u91 Z948 91),(R Z2168 u122 122),Z3359,(R u91 Z948 91)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1025,Z2276,Z3525⟩,⟨(R u71 Z368 71),(R (R (R Z1313 u25 25) u30 30) u58 58),Z2473,Z3904⟩,⟨Z596,(R u91 Z1598 91),Z2781,Z4001⟩,⟨Z802,(R u101 Z1933 101),(R u94 Z3200 94),Z4108⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u94 Z1120 94),Z2332,Z3613⟩,⟨Z454,(R u91 Z1422 91),(R u52 Z2553 52),(R Z3937 u63 63)⟩,⟨(R Z675 u30 30),(R u101 (R u65 Z1703 65) 101),Z2802,Z4021⟩,⟨Z864,Z2034,(R Z3262 u123 123),(R Z4131 u63 63)⟩⟩,⟨⟨Z184,Z1193,Z2368,Z3710⟩,⟨Z482,(R u94 Z1527 94),(R (R Z2645 u116 116) u123 123),Z3960⟩,⟨(R u71 Z736 71),(R u107 Z1799 107),(R Z2883 u64 64),Z4058⟩,⟨Z905,(R u121 Z2109 121),Z3318,(R Z4158 u51 51)⟩⟩,⟨⟨(R u7 Z316 7),Z1226,(R u107 Z2409 107),Z3861⟩,⟨Z546,(R u94 Z1547 94),(R u101 Z2736 101),Z3981⟩,⟨Z775,(R u37 Z1879 37),(R u121 Z3132 121),Z4080⟩,⟨Z966,(R (R u107 Z2217 107) u123 123),Z3384,Z966⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z997,(R u107 Z2250 107),Z3424⟩,⟨(R u71 Z327 71),(R u121 Z1268 121),(R u107 Z2420 107),Z3875⟩,⟨(R (R Z569 u28 28) u44 44),Z1556,(R u101 Z2746 101),Z3987⟩,⟨Z788,(R u101 Z1892 101),(R u121 Z3143 121),Z4092⟩⟩,⟨⟨(R u1 Z45 1),(R Z1072 u69 69),(R u101 Z2304 101),Z3550⟩,⟨(R u65 Z415 65),(R Z1338 u122 122),Z2485,Z3916⟩,⟨Z605,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2790,Z4006⟩,⟨Z807,(R u101 Z1939 101),Z3245,Z4115⟩⟩,⟨⟨Z155,(R u71 Z1165 71),Z2342,Z3619⟩,⟨Z467,Z1431,(R (R Z2588 u116 116) u122 122),Z3945⟩,⟨(R u94 Z690 94),Z1749,Z2834,Z4027⟩,⟨Z879,Z2052,Z3298,Z4138⟩⟩,⟨⟨Z189,Z1200,Z2373,Z3756⟩,⟨Z487,(R u94 Z1535 94),(R u60 (R u52 Z2662 52) 60),Z3967⟩,⟨(R u71 Z746 71),(R u52 Z1837 52),(R Z2908 u116 116),(R Z4064 u63 63)⟩,⟨Z911,(R (R Z2142 u41 41) u58 58),Z3325,(R Z4167 u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1017,(R u107 Z2256 107),Z3433⟩,⟨(R u7 Z335 7),(R u121 (R u91 Z1276 91) 121),(R (R Z2456 u44 44) u64 64),Z3881⟩,⟨Z573,(R u91 Z1585 91),Z2762,Z3992⟩,⟨Z795,(R u101 Z1901 101),Z3158,Z4096⟩⟩,⟨⟨(R u65 Z66 65),Z1083,(R u101 Z2313 101),Z3566⟩,⟨Z440,(R u91 Z1388 91),(R u121 Z2519 121),Z3926⟩,⟨(R Z646 u69 69),(R u94 Z1633 94),Z2794,Z4011⟩,⟨(R u65 Z840 65),(R u37 (R u7 Z1974 7) 37),Z3252,(R Z4122 u51 51)⟩⟩,⟨⟨Z164,(R u71 Z1172 71),Z2356,Z3661⟩,⟨Z473,Z1447,(R Z2592 u122 122),Z3951⟩,⟨(R u94 Z698 94),Z1753,Z2843,Z4032⟩,⟨Z894,Z2057,Z3305,Z4149⟩⟩,⟨⟨Z267,Z1213,Z2377,Z3764⟩,⟨(R (R Z519 u27 27) u43 43),(R u94 Z1539 94),(R u52 Z2666 52),Z3973⟩,⟨Z754,(R Z1865 u116 116),(R u121 Z2939 121),Z4070⟩,⟨Z916,(R Z2164 u122 122),Z3337,Z916⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1021 u116 116),Z2264,Z3443⟩,⟨(R u71 Z365 71),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),Z2462,Z3900⟩,⟨Z593,(R u91 Z1590 91),Z2773,Z3997⟩,⟨Z799,(R u37 Z1912 37),(R (R (R Z3184 u30 30) u58 58) u64 64),Z4103⟩⟩,⟨⟨(R u65 Z71 65),(R u94 Z1111 94),(R u101 Z2322 101),Z3589⟩,⟨Z450,(R (R u91 Z1392 91) u123 123),(R u121 Z2532 121),Z3931⟩,⟨Z652,(R u37 (R u1 Z1666 1) 37),Z2798,(R Z4016 u63 63)⟩,⟨(R u65 Z853 65),(R u101 (R u71 Z2000 71) 101),(R Z3259 u123 123),Z4128⟩⟩,⟨⟨Z181,Z1183,Z2362,Z3670⟩,⟨Z479,(R u94 Z1474 94),(R (R Z2641 u116 116) u123 123),Z3956⟩,⟨(R u7 Z722 7),Z1760,Z2856,Z4053⟩,⟨Z901,(R u121 Z2100 121),(R Z3313 u124 124),Z4154⟩⟩,⟨⟨(R u7 Z304 7),Z1221,Z2381,Z3827⟩,⟨(R u107 (R u91 Z529 91) 107),(R u94 Z1544 94),(R u101 Z2729 101),Z3978⟩,⟨Z770,(R Z1870 u116 116),(R u121 Z2943 121),Z4075⟩,⟨(R u91 Z952 91),(R Z2169 u122 122),Z3372,(R u91 Z952 91)⟩⟩⟩,⟨⟨⟨Z35,Z1028,(R u37 Z2278 37),Z3528⟩,⟨(R u71 Z369 71),(R (R (R Z1314 u28 28) u30 30) u58 58),Z2477,Z3907⟩,⟨Z597,Z1603,Z2783,Z4002⟩,⟨Z803,(R u101 Z1934 101),(R Z3205 u122 122),(R Z4109 u51 51)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1125,Z2335,Z3614⟩,⟨Z455,(R u91 Z1423 91),(R u52 Z2554 52),(R Z3938 u63 63)⟩,⟨(R Z676 u30 30),(R u101 (R u65 Z1704 65) 101),Z2803,Z4022⟩,⟨Z869,Z2048,(R Z3263 u123 123),Z4133⟩⟩,⟨⟨Z185,Z1194,Z2369,Z3713⟩,⟨Z483,(R u94 Z1531 94),(R Z2646 u123 123),Z3961⟩,⟨(R u71 Z739 71),Z1814,Z2888,Z4059⟩,⟨Z906,Z2117,Z3319,(R Z4160 u51 51)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1227,Z2411,Z3866⟩,⟨Z548,(R u94 Z1550 94),(R u101 Z2738 101),Z3983⟩,⟨Z777,(R u37 Z1880 37),(R u121 Z3136 121),Z4086⟩,⟨Z970,(R (R u107 Z2219 107) u123 123),Z3385,Z970⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z999,(R u107 Z2251 107),Z3425⟩,⟨(R u71 Z328 71),(R u121 Z1270 121),(R u107 Z2427 107),Z3876⟩,⟨(R (R Z570 u28 28) u44 44),(R (R Z1579 u27 27) u63 63),Z2748,Z3988⟩,⟨Z790,(R u101 Z1895 101),(R u121 Z3144 121),(R Z4093 u51 51)⟩⟩,⟨⟨(R u65 Z63 65),(R Z1073 u69 69),(R u101 Z2307 101),Z3551⟩,⟨(R u65 Z418 65),(R u91 Z1379 91),Z2486,Z3920⟩,⟨Z609,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2791,Z4007⟩,⟨Z810,Z1957,Z3246,Z4118⟩⟩,⟨⟨Z158,(R u71 Z1167 71),Z2345,Z3620⟩,⟨Z469,Z1434,(R (R Z2589 u116 116) u122 122),Z3947⟩,⟨(R u94 Z694 94),Z1750,Z2837,Z4028⟩,⟨Z882,Z2054,Z3299,(R Z4139 u63 63)⟩⟩,⟨⟨Z190,Z1202,Z2374,Z3759⟩,⟨Z488,(R u94 Z1536 94),(R u52 Z2663 52),Z3968⟩,⟨(R u71 Z748 71),Z1845,Z2909,Z4066⟩,⟨Z912,Z2145,Z3328,Z912⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z1018 u116 116),(R u107 Z2258 107),Z3434⟩,⟨(R u7 Z340 7),(R u121 (R u91 Z1277 91) 121),(R (R Z2458 u44 44) u64 64),Z3896⟩,⟨Z579,(R u91 Z1586 91),Z2764,Z3993⟩,⟨Z796,(R u101 (R Z1904 u69 69) 101),(R (R (R (R Z3180 u30 30) u58 58) u61 61) u64 64),Z4100⟩⟩,⟨⟨(R u65 Z68 65),(R Z1098 u30 30),(R u101 Z2316 101),Z3568⟩,⟨Z441,(R (R u91 Z1389 91) u123 123),(R u121 Z2523 121),Z3928⟩,⟨(R Z647 u69 69),(R u94 Z1634 94),Z2795,(R Z4012 u51 51)⟩,⟨(R u65 Z845 65),(R u101 (R u71 Z1988 71) 101),Z3253,(R Z4123 u51 51)⟩⟩,⟨⟨Z178,(R u71 Z1174 71),Z2358,Z3663⟩,⟨Z476,(R (R (R Z1469 u25 25) u30 30) u61 61),(R (R Z2593 u116 116) u122 122),Z3953⟩,⟨Z700,Z1754,Z2845,(R Z4033 u63 63)⟩,⟨Z895,Z2059,Z3310,Z4151⟩⟩,⟨⟨(R Z269 u5 5),Z1215,Z2378,Z3780⟩,⟨(R u91 Z522 91),(R u94 Z1540 94),(R u60 (R u52 Z2667 52) 60),Z3974⟩,⟨Z758,(R Z1867 u116 116),(R u121 Z2940 121),Z4072⟩,⟨(R u91 Z945 91),(R Z2166 u122 122),Z3339,(R u91 Z945 91)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1022 u116 116),Z2267,Z3452⟩,⟨(R u71 Z366 71),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),Z2463,Z3901⟩,⟨Z594,(R u91 Z1592 91),Z2776,(R Z3998 u63 63)⟩,⟨Z800,(R u37 Z1913 37),(R u94 Z3188 94),Z4105⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u94 Z1113 94),Z2325,Z3610⟩,⟨Z452,(R (R u91 Z1393 91) u123 123),Z2537,Z3932⟩,⟨Z661,(R u101 (R u65 Z1692 65) 101),Z2799,Z4018⟩,⟨(R u65 Z856 65),Z2011,(R Z3260 u123 123),Z4129⟩⟩,⟨⟨Z182,Z1184,Z2366,Z3689⟩,⟨Z480,(R u94 Z1475 94),(R (R Z2642 u116 116) u123 123),Z3958⟩,⟨(R u7 Z723 7),Z1761,Z2859,Z4054⟩,⟨Z903,(R u121 (R u107 Z2102 107) 121),(R Z3315 u124 124),Z4156⟩⟩,⟨⟨(R u7 Z306 7),Z1224,Z2382,Z3830⟩,⟨(R u107 (R u91 Z535 91) 107),(R u94 Z1545 94),(R u101 Z2732 101),(R Z3979 u63 63)⟩,⟨Z771,(R u37 Z1873 37),(R u121 Z2944 121),Z4077⟩,⟨(R u91 Z958 91),(R u107 Z2205 107),Z3373,(R u91 Z958 91)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1032,(R u37 Z2285 37),Z3531⟩,⟨(R u71 Z370 71),(R u94 Z1319 94),Z2482,Z3908⟩,⟨Z598,Z1606,Z2784,Z4003⟩,⟨Z804,(R u101 Z1936 101),Z3239,Z4110⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u7 Z1132 7),Z2336,Z3615⟩,⟨Z456,(R u91 Z1425 91),(R u52 Z2557 52),Z3940⟩,⟨(R Z678 u30 30),Z1712,Z2804,Z4023⟩,⟨Z873,Z2049,Z3292,Z4134⟩⟩,⟨⟨Z186,Z1196,Z2370,Z3715⟩,⟨Z484,(R u94 Z1532 94),(R u60 (R u52 Z2658 52) 60),Z3962⟩,⟨(R u71 Z740 71),Z1818,Z2889,(R Z4060 u51 51)⟩,⟨Z907,(R (R (R Z2138 u41 41) u44 44) u58 58),Z3321,(R (R Z4161 u51 51) u63 63)⟩⟩,⟨⟨(R u71 Z319 71),Z1228,(R u107 Z2414 107),Z3868⟩,⟨Z551,(R u94 Z1551 94),(R u101 Z2740 101),Z3984⟩,⟨Z778,(R u37 (R Z1888 u5 5) 37),(R u121 Z3137 121),Z4089⟩,⟨(R u52 Z983 52),(R (R u107 Z2220 107) u123 123),Z3386,(R u52 Z983 52)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1002,(R u107 Z2253 107),Z3427⟩,⟨(R u71 (R Z333 u69 69) 71),(R u121 Z1271 121),Z2432,Z3878⟩,⟨(R (R Z571 u28 28) u44 44),(R u91 Z1580 91),Z2753,Z3989⟩,⟨Z791,(R u101 Z1898 101),(R u121 Z3150 121),(R Z4094 u51 51)⟩⟩,⟨⟨(R u65 Z64 65),Z1076,(R u101 Z2310 101),Z3563⟩,⟨(R u65 Z424 65),(R u91 Z1381 91),Z2487,Z3922⟩,⟨(R Z621 u5 5),(R (R Z1630 u30 30) u64 64),Z2792,Z4008⟩,⟨Z811,(R u37 (R u7 Z1962 7) 37),Z3247,Z4120⟩⟩,⟨⟨Z159,(R u71 Z1169 71),Z2346,Z3632⟩,⟨Z470,Z1437,(R Z2590 u116 116),Z3948⟩,⟨(R u94 Z695 94),Z1751,Z2839,(R Z4029 u51 51)⟩,⟨Z891,Z2055,Z3300,Z4147⟩⟩,⟨⟨Z261,Z1205,Z2375,Z3762⟩,⟨Z491,(R u94 Z1537 94),(R u60 (R u52 Z2664 52) 60),Z3970⟩,⟨(R u71 Z749 71),Z1848,(R Z2910 u116 116),Z4067⟩,⟨Z913,Z2150,Z3331,Z913⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1019 u116 116),Z2260,Z3437⟩,⟨(R u7 Z344 7),Z1288,(R (R Z2460 u44 44) u64 64),Z3898⟩,⟨Z584,Z1588,Z2768,(R Z3994 u51 51)⟩,⟨Z797,(R u37 Z1906 37),(R (R (R (R Z3181 u30 30) u58 58) u61 61) u64 64),(R Z4101 u63 63)⟩⟩,⟨⟨(R u65 Z69 65),(R Z1100 u30 30),(R u101 Z2317 101),Z3569⟩,⟨Z443,(R (R u91 Z1390 91) u123 123),(R u121 Z2525 121),(R Z3929 u51 51)⟩,⟨(R Z649 u69 69),(R u94 Z1635 94),Z2796,Z4013⟩,⟨(R u65 Z847 65),(R u101 (R u71 Z1997 71) 101),Z3257,Z4124⟩⟩,⟨⟨Z179,(R u71 Z1175 71),Z2359,Z3665⟩,⟨Z477,(R (R (R Z1470 u25 25) u30 30) u61 61),Z2632,Z3954⟩,⟨(R u7 Z710 7),Z1755,Z2850,Z4050⟩,⟨Z897,(R u121 (R u107 Z2093 107) 121),(R Z3311 u124 124),(R Z4152 u63 63)⟩⟩,⟨⟨(R Z294 u69 69),Z1217,Z2379,Z3816⟩,⟨(R u107 Z523 107),(R u94 Z1542 94),Z2700,(R Z3975 u51 51)⟩,⟨Z764,(R Z1868 u116 116),(R u121 Z2941 121),Z4073⟩,⟨Z947,(R Z2167 u122 122),Z3351,Z947⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1023,(R Z2275 u124 124),Z3458⟩,⟨(R u71 Z367 71),(R (R (R Z1312 u25 25) u28 28) u58 58),Z2465,Z3902⟩,⟨Z595,(R u91 Z1597 91),Z2780,Z3999⟩,⟨Z801,(R u101 Z1932 101),(R u94 Z3199 94),Z4107⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u94 Z1117 94),Z2329,Z3612⟩,⟨Z453,(R u91 Z1421 91),Z2541,Z3936⟩,⟨(R Z673 u30 30),(R u101 (R u65 Z1698 65) 101),Z2801,Z4019⟩,⟨Z859,Z2028,Z3261,(R Z4130 u63 63)⟩⟩,⟨⟨Z183,Z1187,Z2367,Z3708⟩,⟨Z481,Z1499,(R (R Z2644 u116 116) u123 123),(R Z3959 u63 63)⟩,⟨(R u7 Z725 7),Z1763,(R u52 Z2878 52),Z4055⟩,⟨Z904,(R u121 (R u107 Z2106 107) 121),(R Z3316 u124 124),(R Z4157 u63 63)⟩⟩,⟨⟨(R u7 Z315 7),Z1225,(R (R Z2408 u43 43) u63 63),Z3854⟩,⟨(R u107 (R u91 Z538 91) 107),(R u94 Z1546 94),(R u101 Z2734 101),Z3980⟩,⟨Z774,(R u37 Z1875 37),(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z4078 u63 63)⟩,⟨(R u91 Z961 91),(R u107 Z2214 107),Z3382,(R u91 Z961 91)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1046 u5 5),(R u37 Z2291 37),Z3534⟩,⟨Z386,(R u94 Z1325 94),Z2483,Z3910⟩,⟨Z599,Z1614,Z2786,Z4004⟩,⟨Z805,(R u101 Z1937 101),Z3240,Z4112⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u7 Z1137 7),Z2340,Z3616⟩,⟨Z459,(R u91 Z1426 91),(R (R Z2566 u49 49) u58 58),Z3941⟩,⟨(R u94 Z681 94),Z1726,Z2805,Z4024⟩,⟨Z875,Z2050,Z3293,(R Z4135 u51 51)⟩⟩,⟨⟨Z187,Z1197,Z2371,Z3733⟩,⟨Z485,(R u94 Z1533 94),(R u52 Z2660 52),Z3964⟩,⟨(R u71 Z742 71),(R u52 Z1830 52),(R Z2906 u116 116),Z4061⟩,⟨Z908,(R (R (R Z2140 u41 41) u44 44) u58 58),Z3322,Z4163⟩⟩,⟨⟨(R u71 Z320 71),Z1232,(R u107 Z2415 107),Z3873⟩,⟨(R Z567 u28 28),Z1553,(R u101 Z2742 101),Z3985⟩,⟨Z785,(R u101 Z1890 101),(R u121 Z3138 121),Z4090⟩,⟨(R u52 Z986 52),(R (R u107 Z2221 107) u123 123),Z3390,(R u52 Z986 52)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
