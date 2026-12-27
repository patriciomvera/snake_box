import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2354810 : Store4 := (node (node (node (node (node (lf 155653) (lf 132503030833321) (lf 1044961022799544484) (lf 3441021)) (node (lf 99516071190675) (lf 1135012671697289372) (lf 8855504637150434525356) (lf 2064508)) (node (lf 53330676293663) (lf 1712209) (lf 17248952545) (lf 53330676293663)) (node (lf 1384489) (lf 68725987057749) (lf 3506497) (lf 1384489))) (node (node (lf 40133852274697) (lf 31339638464533) (lf 7047258185) (lf 131951596797976)) (node (lf 10671562903) (lf 1613893) (lf 13577312605488510992432) (lf 138551887888456)) (node (lf 88521223381137) (lf 1745107) (lf 3178761) (lf 88521223381137)) (node (lf 837765199746654370) (lf 123709890863261) (lf 3195211) (lf 837765199746654370))) (node (node (lf 1433745) (lf 3825639465) (lf 132506789159081) (lf 105564391079976)) (node (lf 10404368998033204142098) (lf 1630279) (lf 1728691) (lf 10404368998033204142098)) (node (lf 8338730055520019054755) (lf 990909030104334484) (lf 3522841) (lf 8338730055520019054755)) (node (lf 7449468967) (lf 1843297) (lf 3440993) (lf 7449468967))) (node (node (lf 10134659219) (lf 172627285327898) (lf 59930162339885) (lf 1474612)) (node (lf 4228128799) (lf 1794253) (lf 141304224653533) (lf 4228128799)) (node (lf 125905692565667) (lf 123709622493337) (lf 3522861) (lf 125905692565667)) (node (lf 35737416605737) (lf 15772459235) (lf 3457393) (lf 35737416605737)))) (node (node (node (lf 2483101701) (lf 106114751733905) (lf 15638225063) (lf 3383707)) (node (lf 99516339658901) (lf 35738356244511) (lf 201218077835310) (lf 125356808634426)) (node (lf 35736342700049) (lf 12396716473473078755344) (lf 1157563658807279808) (lf 35736342700049)) (node (lf 89464347826477860678582308) (lf 68725718556749) (lf 3195205) (lf 89464347826477860678582308))) (node (node (lf 9740205152083120300036) (lf 1387139475112755220) (lf 7584161833) (lf 98966515908636)) (node (lf 84626873552489231146975240) (lf 11953940561512800755716) (lf 132507191877809) (lf 138552693194836)) (node (lf 123705863938193) (lf 1728659) (lf 3326221) (lf 123705863938193)) (node (lf 26941055131661) (lf 139103053717661) (lf 3211601) (lf 26941055131661))) (node (node (lf 3288473609) (lf 4362543129) (lf 9224444023324234498218) (lf 125355600674856)) (node (lf 18143888236565) (lf 57729796874309) (lf 2072827) (lf 18143888236565)) (node (lf 55528088969251) (lf 14564253847) (lf 3522845) (lf 55528088969251)) (node (lf 11745452199) (lf 123710025212121) (lf 3375461) (lf 11745452199))) (node (node (lf 1220629) (lf 12550774941) (lf 132507057873069) (lf 116560312827956)) (node (lf 6375858207) (lf 5436448837) (lf 16846282943) (lf 6375858207)) (node (lf 125905692598437) (lf 6376104027) (lf 3391797) (lf 125905692598437)) (node (lf 62126769446957) (lf 1876069) (lf 3375481) (lf 62126769446957)))) (node (node (node (lf 4630814725) (lf 8855301943827497320592) (lf 130857454813350) (lf 98966247473176)) (node (lf 117110136316053) (lf 12953575583) (lf 16175194287) (lf 123158187999296)) (node (lf 87046200935750735069642768) (lf 123709085556881) (lf 3252619) (lf 87046200935750735069642768)) (node (lf 6789194545579406164104) (lf 139103322218715) (lf 3227975) (lf 6789194545579406164104))) (node (node (lf 92919001391241) (lf 99517816152213) (lf 15638241481) (lf 109961632350236)) (node (lf 10330428900450345582600) (lf 125908377215173) (lf 9445818464107209818288) (lf 138553766936676)) (node (lf 123708011454617) (lf 186923151433796) (lf 3260687) (lf 123708011454617)) (node (lf 11068532859376786292748) (lf 1826911) (lf 3473749) (lf 11068532859376786292748))) (node (node (lf 5436219409) (lf 101716973658265) (lf 59930565189677) (lf 1409068)) (node (lf 10478164982626875768844) (lf 12101532530700077023240) (lf 2056411) (lf 10478164982626875768844)) (node (lf 55528357437477) (lf 122060287819926) (lf 3326241) (lf 55528357437477)) (node (lf 16040452263) (lf 123709890896033) (lf 3506533) (lf 16040452263))) (node (node (lf 29139004497941) (lf 12953428125) (lf 132507057823949) (lf 138550545711156)) (node (lf 12819095707) (lf 7315628109) (lf 140754267521214) (lf 12819095707)) (node (lf 125906229502117) (lf 14967087323) (lf 3522869) (lf 125906229502117)) (node (lf 91882494582086001678942224) (lf 1603340847951945764) (lf 3473785) (lf 91882494582086001678942224)))) (node (node (node (lf 13221798021) (lf 12550824099) (lf 1908841) (lf 109961363914776)) (node (lf 6641530511650192507012) (lf 1441187619047669792) (lf 1958063) (lf 116561655005256)) (node (lf 123705863954589) (lf 132505178546321) (lf 3449251) (lf 123705863954589)) (node (lf 8560118009301034123400) (lf 123709890928845) (lf 3457353) (lf 8560118009301034123400))) (node (node (lf 9887797112474236461060) (lf 35737953542185) (lf 15638012073) (lf 131951865233436)) (node (lf 7969822186296669536392) (lf 117111747289221) (lf 2056403) (lf 7969822186296669536392)) (node (lf 11208532131) (lf 1531274456545656852) (lf 3277079) (lf 11208532131)) (node (lf 3288719399) (lf 1843423) (lf 3178845) (lf 3288719399))) (node (node (lf 14027071633) (lf 101716906541208) (lf 68727060930637) (lf 123156845821996)) (node (lf 14832345237) (lf 8560262142083443769480) (lf 25502392428) (lf 14832345237)) (node (lf 55528894275589) (lf 15101272265) (lf 3424553) (lf 55528894275589)) (node (lf 35737416622125) (lf 9445746397716005126304) (lf 3309935) (lf 35737416622125))) (node (node (lf 46732801155093) (lf 16980025517) (lf 132507057627309) (lf 1736788)) (node (lf 8191210140627843104918) (lf 15906513101) (lf 137454927200446) (lf 8191210140627843104918)) (node (lf 161631296610338) (lf 68725987057755) (lf 3375425) (lf 161631296610338)) (node (lf 106114751783081) (lf 130307766132933) (lf 3219847) (lf 106114751783081))))) (node (node (node (node (lf 141839281831940) (lf 106114751766673) (lf 1062975421309026468) (lf 3473789)) (node (lf 117108257235091) (lf 1135009372759752860) (lf 9298240007368015970476) (lf 105565599039546)) (node (lf 35736342732825) (lf 62128917192777) (lf 17248952513) (lf 35736342732825)) (node (lf 57727649128485) (lf 53332555767837) (lf 3522881) (lf 57727649128485))) (node (node (lf 40134926016521) (lf 1387139475112755220) (lf 7047258153) (lf 138548666662936)) (node (lf 86871620378770) (lf 55531042054213) (lf 13577312605488242360368) (lf 123159530176596)) (node (lf 106113677893785) (lf 14698586323) (lf 3326217) (lf 106113677893785)) (node (lf 1053937981860438178) (lf 139103322218653) (lf 3244363) (lf 1053937981860438178))) (node (node (lf 1433759) (lf 3825639449) (lf 7315742763) (lf 109962437656616)) (node (lf 120407060603027) (lf 2670663) (lf 137454121795762) (lf 120407060603027)) (node (lf 1351717) (lf 990910679573102740) (lf 3195163) (lf 1351717)) (node (lf 11879702695) (lf 1585320401457348640) (lf 3490145) (lf 11879702695))) (node (node (lf 12013707411) (lf 12819325107) (lf 110016824868412175078228012) (lf 102266661453876)) (node (lf 2080595991) (lf 1925325) (lf 17249050861) (lf 2080595991)) (node (lf 125906229436579) (lf 119311307448473) (lf 3178801) (lf 125906229436579)) (node (lf 26941055115281) (lf 15369789603) (lf 3482023) (lf 26941055115281)))) (node (node (node (lf 4630585349) (lf 132504104607913) (lf 15637995687) (lf 85772107743256)) (node (lf 117108525703317) (lf 1432179320012783646) (lf 16175194347) (lf 131953878499386)) (node (lf 53328528744465) (lf 123709085556937) (lf 3187075) (lf 53328528744465)) (node (lf 89464347826474012186542088) (lf 68725718556701) (lf 3227973) (lf 89464347826474012186542088))) (node (node (lf 92919001325701) (lf 169328347742228) (lf 62129453998121) (lf 1277980)) (node (lf 10330428900450345598996) (lf 11953940565911115702276) (lf 9445818464107210014928) (lf 125359358771296)) (node (lf 123708011454621) (lf 14698569875) (lf 3162383) (lf 123708011454621)) (node (lf 59926403964965) (lf 9298167940976811344076) (lf 3244369) (lf 59926403964965))) (node (node (lf 5435957257) (lf 3825541145) (lf 1941613) (lf 131952670539816)) (node (lf 51129237069845) (lf 57729259970569) (lf 16980599019) (lf 51129237069845)) (node (lf 55528894275619) (lf 122060287918278) (lf 3178785) (lf 55528894275619)) (node (lf 12819226795) (lf 123710025212065) (lf 3391845) (lf 12819226795))) (node (node (lf 29138736029715) (lf 12953493677) (lf 139104127639781) (lf 123157382692916)) (node (lf 10805829783) (lf 6241755205) (lf 16846151871) (lf 10805829783)) (node (lf 99517145063557) (lf 6241869851) (lf 3424565) (lf 99517145063557)) (node (lf 35737416572945) (lf 57731139018789) (lf 3408249) (lf 35737416572945)))) (node (node (node (lf 13221568645) (lf 12550840499) (lf 127558517047462) (lf 1245208)) (node (lf 117108525670533) (lf 864796144299262110) (lf 16175194287) (lf 125357211287616)) (node (lf 87046201075363972919820304) (lf 132505178579089) (lf 3326211) (lf 87046201075363972919820304)) (node (lf 8560118009301034123428) (lf 123709890977949) (lf 3342663) (lf 8560118009301034123428))) (node (node (lf 110512261243017) (lf 12148056213) (lf 15638241449) (lf 116558702215196)) (node (lf 84122774184073) (lf 117111478853765) (lf 9445818464106941382832) (lf 138554572243056)) (node (lf 123708011454609) (lf 1531274456545656852) (lf 3293455) (lf 123708011454609)) (node (lf 11068532859376786243596) (lf 192420910940190) (lf 3490133) (lf 11068532859376786243596))) (node (node (lf 11879456905) (lf 106115288604825) (lf 68726792478765) (lf 102266124582956)) (node (lf 14832345243) (lf 12101532530700077006856) (lf 2056379) (lf 14832345243)) (node (lf 29139809902597) (lf 15101272277) (lf 3227943) (lf 29139809902597)) (node (lf 16040583343) (lf 141302345474209) (lf 3539301) (lf 16040583343))) (node (node (lf 46731190542357) (lf 16980123821) (lf 132507057823917) (lf 1523770)) (node (lf 12819095703) (lf 7315496973) (lf 140754267390142) (lf 12819095703)) (node (lf 125905692565637) (lf 14832853203) (lf 3359035) (lf 125905692565637)) (node (lf 91882494649641645491191824) (lf 13134568226422339960868) (lf 3506553) (lf 91882494649641645491191824)))) (node (node (node (lf 1122313) (lf 12550824083) (lf 7584161893) (lf 116558433779736)) (node (lf 1237015) (lf 11806208975238511067168) (lf 1974385) (lf 123158724870216)) (node (lf 106113677910169) (lf 132506252353681) (lf 3482023) (lf 106113677910169)) (node (lf 8560118009301034107016) (lf 139103322218709) (lf 3490121) (lf 8560118009301034107016))) (node (node (lf 9887797121270329483268) (lf 35737953542169) (lf 132506789388489) (lf 138548935098396)) (node (lf 7969822190145161576584) (lf 125908377182341) (lf 2056371) (lf 7969822190145161576584)) (node (lf 12013838499) (lf 990910679573217476) (lf 3408153) (lf 12013838499)) (node (lf 4228259887) (lf 15101321375) (lf 3277151) (lf 4228259887))) (node (node (lf 14027202705) (lf 1531963) (lf 68727060930605) (lf 125355869110316)) (node (lf 14832345229) (lf 745549) (lf 25502392412) (lf 14832345229)) (node (lf 95119098552483) (lf 15101272217) (lf 3457321) (lf 95119098552483)) (node (lf 35737416622121) (lf 9445746397715736690848) (lf 3342703) (lf 35737416622121))) (node (node (lf 46732801187861) (lf 16980025501) (lf 139104127590605) (lf 1835104)) (node (lf 1318945) (lf 14832738501) (lf 17249050865) (lf 1318945)) (node (lf 11342766243) (lf 68725718605909) (lf 3408193) (lf 11342766243)) (node (lf 132503030849705) (lf 1062977070778040516) (lf 3375485) (lf 132503030849705))))) (node (node (node (node (lf 1335443) (lf 132504104607917) (lf 1062977070777794724) (lf 3506557)) (node (lf 117108525670547) (lf 1564735) (lf 9298226494919463764140) (lf 116560715481146)) (node (lf 53328528777241) (lf 12396644407632368042000) (lf 17248821441) (lf 53328528777241)) (node (lf 57727112224777) (lf 68725987057741) (lf 3547567) (lf 57727112224777))) (node (node (lf 40134926082057) (lf 169328549208100) (lf 57731139051561) (lf 92369446043676)) (node (lf 1253401) (lf 55530236715013) (lf 13577312604388730732592) (lf 125358553464916)) (node (lf 123705863938201) (lf 14295916691) (lf 3178765) (lf 123705863938201)) (node (lf 1053944579064430763) (lf 139103053717709) (lf 3342667) (lf 1053944579064430763))) (node (node (lf 11678236816) (lf 35737953443865) (lf 16040960235) (lf 116559507521576)) (node (lf 837756402579759250) (lf 1646791) (lf 860217) (lf 837756402579759250)) (node (lf 24741763391523) (lf 14967054535) (lf 3277083) (lf 24741763391523)) (node (lf 12819243183) (lf 1585320401457250336) (lf 3514795) (lf 12819243183))) (node (node (lf 12013723795) (lf 12550840477) (lf 132507057873125) (lf 105565196386356)) (node (lf 4228112411) (lf 1925339) (lf 1153060609606910172) (lf 4228112411)) (node (lf 99517413531813) (lf 123709622395033) (lf 3309873) (lf 99517413531813)) (node (lf 62125695672361) (lf 1925347) (lf 3506545) (lf 62125695672361)))) (node (node (node (lf 2483134469) (lf 132503030800529) (lf 15235342503) (lf 92369177608216)) (node (lf 99516071190661) (lf 12953575611) (lf 16175194347) (lf 109964048269376)) (node (lf 53330676293657) (lf 132505178579145) (lf 3195139) (lf 53330676293657)) (node (lf 89464347826477860678582280) (lf 105181121531399715726917660) (lf 3342661) (lf 89464347826477860678582280))) (node (node (lf 110511187370117) (lf 1387139475112755220) (lf 7047028777) (lf 102265050841116)) (node (lf 10330428896601853558792) (lf 117111747322053) (lf 9445818464107210014896) (lf 131956428636256)) (node (lf 106113677861009) (lf 1744981) (lf 3211535) (lf 106113677861009)) (node (lf 11068262641749675245580) (lf 9298167940976811344028) (lf 3391829) (lf 11068262641749675245580))) (node (node (lf 3288604689) (lf 106115288703145) (lf 68727060930667) (lf 138549740404776)) (node (lf 10478164982626875818004) (lf 12101532530700077023300) (lf 16980599003) (lf 10478164982626875818004)) (node (lf 29140078370853) (lf 122060287918230) (lf 3211553) (lf 29140078370853)) (node (lf 16040452267) (lf 123710025113761) (lf 3424613) (lf 16040452267))) (node (node (lf 46730922074131) (lf 12953493661) (lf 130307900350637) (lf 125356405981236)) (node (lf 12819112095) (lf 7315497029) (lf 16040845503) (lf 12819112095)) (node (lf 125906229469349) (lf 6376087579) (lf 3473717) (lf 125906229469349)) (node (lf 62126769446953) (lf 59930162274341) (lf 3424633) (lf 62126769446953)))) (node (node (node (lf 11074183301) (lf 12148170915) (lf 130857454583974) (lf 102264782405656)) (node (lf 117110136348821) (lf 1581121) (lf 1958123) (lf 131954281152576)) (node (lf 88521357631641) (lf 132506252353737) (lf 3350935) (lf 88521357631641)) (node (lf 8560081976655523119240) (lf 139103053766869) (lf 3408201) (lf 8560081976655523119240))) (node (node (lf 756688309946753156) (lf 828761849185206420) (lf 16175145161) (lf 123155772080156)) (node (lf 6789122479188201341064) (lf 125907571875973) (lf 9445818463007429755056) (lf 6789122479188201341064)) (node (lf 7084274890716363292816) (lf 186923151433748) (lf 3326223) (lf 7084274890716363292816)) (node (lf 11879686309) (lf 15101321435) (lf 3539285) (lf 11879686309))) (node (node (lf 14026940553) (lf 105565532881064) (lf 68727060930661) (lf 105564659515436)) (node (lf 10805813397) (lf 8560262142083443769540) (lf 2072701) (lf 10805813397)) (node (lf 55528894308389) (lf 14564368585) (lf 3326247) (lf 55528894308389)) (node (lf 1450033) (lf 9445746397716005191888) (lf 3178861) (lf 1450033))) (node (node (lf 29138736029701) (lf 16980123805) (lf 139104396091597) (lf 1572928)) (node (lf 14966579351) (lf 14027432133) (lf 1153058959534047422) (lf 14966579351)) (node (lf 125906229436549) (lf 9224371956933029675162) (lf 3277119) (lf 125906229436549)) (node (lf 106114751783085) (lf 1603338648727093284) (lf 3539321) (lf 106114751783085)))) (node (node (node (lf 22541666164741) (lf 837768498751226002) (lf 62129454227529) (lf 123155503644696)) (node (lf 152834129715218) (lf 1441187618644951072) (lf 62129454063665) (lf 125357748158536)) (node (lf 123705863954585) (lf 1008921229187940496) (lf 3514795) (lf 123705863954585)) (node (lf 32438613270563) (lf 123709890928797) (lf 3539273) (lf 32438613270563))) (node (node (lf 148437157003280) (lf 4362543157) (lf 132506789388457) (lf 98967321215016)) (node (lf 7969822190145161560200) (lf 954875284611965060) (lf 1859795) (lf 7969822190145161560200)) (node (lf 12013854883) (lf 990910679573217428) (lf 3424537) (lf 12013854883)) (node (lf 7449485359) (lf 1827035) (lf 3318163) (lf 7449485359))) (node (node (lf 7674638256168252833928) (lf 172627486793770) (lf 68726792429645) (lf 131952938975276)) (node (lf 2214846491) (lf 876635) (lf 208915598770268) (lf 2214846491)) (node (lf 99517145063587) (lf 14564270233) (lf 3522857) (lf 99517145063587)) (node (lf 62125695688745) (lf 9445746396616225063072) (lf 3408241) (lf 62125695688745))) (node (node (lf 46732801122309) (lf 16979959965) (lf 139104127590573) (lf 1867876)) (node (lf 35736342749209) (lf 15906480325) (lf 17249050849) (lf 35736342749209)) (node (lf 11745435815) (lf 51133398294557) (lf 3440961) (lf 11745435815)) (node (lf 132504104607919) (lf 1062977070778040484) (lf 3391869) (lf 132504104607919))))) (node (node (node (node (lf 10872832132) (lf 132503030833297) (lf 15638225095) (lf 3539325)) (node (lf 117110136283283) (lf 35738356244527) (lf 1957999) (lf 123157785346106)) (node (lf 53330676293661) (lf 12396716465226405969936) (lf 141304224686305) (lf 53330676293661)) (node (lf 57727649128457) (lf 68725987057693) (lf 3178821) (lf 57727649128457))) (node (node (lf 9740061028098951421956) (lf 169328549208084) (lf 7584161865) (lf 94568469331996)) (node (lf 18143619751945) (lf 11953868503918762827780) (lf 132507192107185) (lf 131955623329876)) (node (lf 106113677893777) (lf 1794259) (lf 3195149) (lf 106113677893777)) (node (lf 1417261) (lf 121510330736797) (lf 3178833) (lf 1417261))) (node (node (lf 2214731785) (lf 4362543145) (lf 16040943787) (lf 123156577386536)) (node (lf 1286173) (lf 1646665) (lf 25233784888) (lf 1286173)) (node (lf 29139809902627) (lf 14967054487) (lf 3490077) (lf 29139809902627)) (node (lf 16040468655) (lf 1585320401323032608) (lf 3539297) (lf 16040468655))) (node (node (lf 12013756563) (lf 16980074677) (lf 139104396091627) (lf 109963242962996)) (node (lf 4228112407) (lf 15705260236) (lf 17248936159) (lf 4228112407)) (node (lf 95119098552453) (lf 1794139) (lf 3375413) (lf 95119098552453)) (node (lf 35737416605713) (lf 1859747) (lf 3252619) (lf 35737416605713)))) (node (node (node (lf 2483200005) (lf 132504104607889) (lf 130857454813382) (lf 94568200896536)) (node (lf 117108257235077) (lf 12953575599) (lf 1974511) (lf 116561118134336)) (node (lf 53330676293649) (lf 132506252353741) (lf 3227907) (lf 53330676293649)) (node (lf 89464347826477860678565896) (lf 123709890978005) (lf 3211591) (lf 89464347826477860678565896))) (node (node (lf 110512261111941) (lf 12148170917) (lf 16175145189) (lf 105563585773596)) (node (lf 10330428900450345598984) (lf 125907840344261) (lf 8892402629997261095088) (lf 131956697071716)) (node (lf 123705863905425) (lf 51132995510293) (lf 3244303) (lf 123705863905425)) (node (lf 11068532859376786292772) (lf 9298167940976408625308) (lf 3424597) (lf 11068532859376786292772))) (node (node (lf 5436088337) (lf 106115288703129) (lf 68726792478821) (lf 98967589650476)) (node (lf 10478164982626875817996) (lf 12101532526851584983048) (lf 2056427) (lf 10478164982626875817996)) (node (lf 24741763391493) (lf 118761350283414) (lf 3277089) (lf 24741763391493)) (node (lf 12819226791) (lf 123709890961617) (lf 3457381) (lf 12819226791))) (node (node (lf 46732801122323) (lf 16980123829) (lf 139104396091621) (lf 131953475846196)) (node (lf 10671579287) (lf 5167947789) (lf 140754267521246) (lf 10671579287)) (node (lf 125905424130181) (lf 1558297154291458074) (lf 3506485) (lf 125905424130181)) (node (lf 62126769446929) (lf 1603340847951945796) (lf 3449251) (lf 62126769446929)))) (node (node (node (lf 13221666949) (lf 12148170899) (lf 130857051930790) (lf 105563317338136)) (node (lf 117110136283269) (lf 1441187619047669808) (lf 16040943791) (lf 138551351017536)) (node (lf 106113677910173) (lf 123709085524113) (lf 3416479) (lf 106113677910173)) (node (lf 8560118005452542083208) (lf 121510733455517) (lf 3424585) (lf 8560118005452542083208))) (node (node (lf 900803498022609028) (lf 1515577) (lf 16175145129) (lf 125354795368476)) (node (lf 7969822190145161576596) (lf 125908377247941) (lf 2056419) (lf 7969822190145161576596)) (node (lf 2617548835) (lf 186922681532436) (lf 3211543) (lf 2617548835)) (node (lf 15906250925) (lf 15101321435) (lf 3359067) (lf 15906250925))) (node (node (lf 11879587985) (lf 105565532881048) (lf 62129722662957) (lf 116559775957036)) (node (lf 14832378013) (lf 8560262138234951729288) (lf 208915598770268) (lf 14832378013)) (node (lf 55528894341157) (lf 14564368537) (lf 3408169) (lf 55528894341157)) (node (lf 26941189365801) (lf 9445746397716005191840) (lf 3285391) (lf 26941189365801))) (node (node (lf 46730922074117) (lf 12148121757) (lf 139104396091565) (lf 1638472)) (node (lf 14966841503) (lf 14832771277) (lf 140753462083774) (lf 14966841503)) (node (lf 8412526040113556504708) (lf 1810525) (lf 3350935) (lf 8412526040113556504708)) (node (lf 132503030849709) (lf 130307497681093) (lf 3187075) (lf 132503030849709)))) (node (node (node (lf 22541666230281) (lf 1482805) (lf 62129454227497) (lf 125354526933016)) (node (lf 10268893331) (lf 9445602264933327044768) (lf 13577312605488510992464) (lf 131954818023496)) (node (lf 123708011454623) (lf 1080978823225868432) (lf 3547567) (lf 123708011454623)) (node (lf 58827831877675) (lf 139103322218701) (lf 3162443) (lf 58827831877675))) (node (node (lf 1302673) (lf 31339638497305) (lf 128108474212521) (lf 1376296)) (node (lf 50031738724379) (lf 1026932878649892996) (lf 1859763) (lf 50031738724379)) (node (lf 15235080355) (lf 972894631594852500) (lf 3490073) (lf 15235080355)) (node (lf 4228243495) (lf 1826975) (lf 3408225) (lf 4228243495))) (node (node (lf 1812127763) (lf 172627486793754) (lf 68726792429613) (lf 138550008840236)) (node (lf 2214846487) (lf 181426532859980) (lf 208915598770268) (lf 2214846487)) (node (lf 125905424130211) (lf 123709622493385) (lf 3391789) (lf 125905424130211)) (node (lf 62126769446959) (lf 1876195) (lf 3441009) (lf 62126769446959))) (node (node (lf 86321931657363) (lf 864793395117523100) (lf 130307497500845) (lf 1966192)) (node (lf 53328528793625) (lf 15906611405) (lf 17249050817) (lf 53328528793625)) (node (lf 95668787273890) (lf 68725718605853) (lf 3473729) (lf 95668787273890)) (node (lf 106114751766697) (lf 8707908163813707907236) (lf 3416479) (lf 106114751766697))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19fa35ac1e9052d 0xcea35bc67d0836 0xa8c19846b98562 0x4a408c80448d77) (w 0x1afe26882e68d7b 0x17dc2b146c1899e 0x17fc2b445638a56 0x17aa362c5eb0d87)) (q (w 0x12ca363c5fd0bfe 0x15aa364c31b041a 0x10414946cb8a32 0x17fc2d6403f807e) (w 0x160e28f85828d9b 0x15b4367c5e30b9d 0x143a369c3f10da3 0x15f2287c0030a22))) (q (q (w 0x1b562f685118bde 0xc6c1ec46d78532 0x1b6e2ff85fc8db3 0xa6426d86dd8af6) (w 0x1b8636e82988dbf 0x16ca36fc10d0dbd 0x1b2c30045b38a3a 0x1b9623983fc8dc7)) (q (w 0x1b9e239817107f9 0x1ba608f81330089 0xf0a375c14d0449 0x145429a46ed870e) (w 0x14d62c98515807a 0xa429585f70a41 0x4bc0224029807a 0x1bbe1c584da8a43)))) (q (q (q (w 0x14ea378c5b30add 0xd2a379c5690bfe 0x147c2b846f58642 0x1be6190834c8def) (w 0x78437dc1030539 0xf7c21984108dfb 0x1c062f785ec8dff 0x16fa381c6db0bb9)) (q (w 0xf0c2dfc5fd0bfe 0x170e2e285c28e0b 0x1c261e187078b02 0xcf2385c6dd0539) (w 0x17e42d0470d8736 0x1c3e01e82df0a5a 0x1aac1dc84c909dd 0x9440b681968e23))) (q (q (w 0x4c405d4713887e 0x13f4348471586ca 0x1c662f785cc8e2f 0x15ea38dc083000d) (w 0x17fc2af471d8d86 0x14dc2fc85428abf 0xa6e36a829a8a6f 0x12f41f1871b067d)) (q (w 0xf1c28c85c08a87 0x66409c81768b83 0x17fc2e541778336 0x1c6e0fc80448b97) (w 0x15b22a4c51f0a91 0x3b4022471f8a36 0x171430241c5838a 0x173c2f185b08e43))))) (q (q (q (q (w 0x8a436883f48b63 0x1c9615884008e47 0xcfa393c5e30c05 0x1b5414e4729864a) (w 0x1cb6162834e8e57 0x13c2397c51b0be1 0x13242724731891e 0xbf417d84e48e67)) (q (w 0x594100819a8e6b 0x1ce623783fc8e6f 0x1cee14e871d0459 0xfea39ec47d07f9) (w 0x1c7414e473f87be 0x1d0e37883368e83 0x1d160cc81390335 0x1d1e14782910089))) (q (q (w 0xcf23a4c4bd0679 0x22c3a5c3a90642 0x1d3e0ad81908e9b 0x13f43a8c3b909e5) (w 0x1a4c23786948ea7 0x145c2d683368eab 0x151a2d6c29d0af6 0x168416f451d8a3a)) (q (w 0x168615883fa8a8f 0x1d3a3abc3770681 0x17bc2d7474f83fe 0x131a3adc6010eb3) (w 0x1b44112475d885a 0x1e411346d187ea 0xb3c02582cc8ebf 0x1d862f786008097)))) (q (q (q (w 0x167e285859f05bd 0x71e02b81c70089 0x7f610781fd0089 0xb5a3b1c4c90e61) (w 0xcfa016c02d0566 0x7ec0224765811e 0x1d9e0af83fc83f7 0xed43b4c3270695)) (q (w 0xa340b481a08ed7 0x11241fe817b02fa 0x1254235841109e2 0x13da3b6c4c907be) (w 0x12cc0fe82910776 0x2841a6476f891e 0x1b041dc84ee8ee3 0xaec2004773891e))) (q (q (w 0x10c4200477582de 0xd023bbc3df0562 0x5bc0cb47798646 0x1df636384d88ef7) (w 0xa2c29885d70ae9 0x94182477f807a 0x142c2a585a70222 0x63c0df803d0a56)) (q (w 0xa7a027c04f0312 0x142e096820904a6 0x1de23c0c0790459 0x1c2c26c4779872a) (w 0x1b141134783821a 0xb1421884128d8b 0xc0c168478587be 0x47429047878856)))))) (q (q (q (q (q (w 0xbf400982bc8a43 0x1e260cb83fd0802 0x1d9a3c5c77502de 0x13723b3c3df0866) (w 0x14662b585190c02 0x14fa3c6c2b50801 0x1e462f9878f8b8a 0x2b23c9c4c70156)) (q (w 0x1e4601284c70f22 0x131a3cac2b70805 0x17ac26347978d8a 0x145e2b485170f33) (w 0x1e419b4569844a 0x1e7621983fc8f37 0x8923cfc1570ad1 0x1e8e0ab87a18da6))) (q (q (w 0x2aa3d2c0250161 0x40c14c47a7821a 0x168e2d182de8f53 0x15623d5c303078d) (w 0x1cac3ae45118a22 0x10bc1fe4559848e 0x1ebe0f085588f5b 0xcd2288c511031d)) (q (w 0x1cac26347b18706 0x156a3d9c1070e57 0x1cbc2ad451b8a36 0xf7417a833a8e5f) (w 0xd5c19e47b58972 0x1ee615083f48f6f 0x1b4619d82a10da1 0x1eee12481e90f65)))) (q (q (q (w 0x88c3dec6f30161 0xf2111c155047e 0x924395452d8a5a 0x147c2a047bf83d2) (w 0x15062fa80b10a3f 0x8a23e0c2410f2d 0x17bc29e45178a2e 0x1f0e22a84d88a7b)) (q (w 0x173a29fc7210a7d 0x1c861f785cf8e4e 0x1122b1c5630079 0x12920fac20303ea) (w 0xcd2101c4d90e06 0x1d6e26e87278eb6 0x8b22adc71f0ab5 0xcc16b422d8476))) (q (q (w 0x131c2e085ec8e3f 0x130419f45c18606 0x1df426347c5846a 0x106c3e4c4550f8f) (w 0x1f361ca83748f97 0x1f3e19083550679 0x1f4605886f3044d 0x1bcc05447d380f2)) (q (w 0x169416f40a9844e 0x169603887d085bf 0xd02379c38709b5 0xcd23eac3a90642) (w 0x1f6611387d78de2 0x103a3edc3e70985 0xcc0cc47dd891e 0x162e2f3858a8333))))) (q (q (q (q (w 0x136a0d1c4470345 0x15ae2b584478ec2 0x1e43eb4761844e 0x1e4121822706ee) (w 0x1f861ef87dc8fbf 0xeb2017c02f0ef5 0x3e21d6c3af05c2 0x15ac37540f9877e)) (q (w 0xc723bdc241075f 0x12b4258843b05ee 0x89221dc0450926 0x5bc00347e38ad6) (w 0x2d40cd8745013e 0x10423a2c2090062 0x3e23f2c17d0932 0x11414880a101a6))) (q (q (w 0x10cc1ef87450fca 0x18fc22d83f10cfa 0x13541d681230cfe 0x120c17283aa81a7) (w 0x10cc31f40f985fe 0x17bc2d7833085cb 0x116c3f3c4df0c02 0xb941fe47e98cfe)) (q (w 0xcb40d380f90ef6 0x34a3f5c37709aa 0x5bc003807f098a 0x17341ef87eb02be) (w 0x116c26f86010bde 0xeb43bd867f0c7e 0x1f8c11b84d5065a 0x1734069407f86ee)))) (q (q (q (w 0x8ac30080690bde 0x1adc22d851909be 0x1f8c11b877b0cfe 0x116c35740d386ee) (w 0x1fc06947eb88be 0x88419a407f865a 0x17f42ff85eb098e 0x34e30085ef0b5e)) (q (w 0x8863f584df0d6e 0x1fa2223c4470bd9 0x8840a184050542 0x1fc110877b05ca) (w 0xcb40d380f906ee 0x106c1f8407f89aa 0x1f7c03f86128443 0xf7c21983fa80ff))) (q (q (w 0x1dec32083310542 0x137c30085ef0b5e 0x55c11042e588b6 0x17bc2e682e50d26) (w 0x1a5422d84df0c02 0x69c1bb80f900fe 0xfc203fc4d5065a 0x18042f785cd098a)) (q (w 0x55c22f87e309be 0x13d207cc3770cfa 0x11c41d586c106e2 0x11421d828f0926) (w 0x45c091860d0416 0x45e28183ad024e 0xa4414787450089 0x82c21e8253053e))))))) (q (q (q (q (q (q (w 0x184c31f80d90a06 0xddc3bd83ad022e 0x3e433a84d5065a 0xa7a03fc7df00fe) (w 0x184c07cc2530e8e 0x82c280831b07a2 0x3e4018805c822f 0xa7c146828301b6)) (q (w 0x184c02ec13104a6 0x140433a820b022e 0x1f7c0d384d5043e 0x87c02e40db80fe) (w 0xeec022405d89aa 0x134c279411787b6 0x125417341278506 0xe841c984f705cb))) (q (q (w 0x135410f8747024e 0x7e408b83c9034e 0x19d4098805d0412 0x1f7c309807f034e) (w 0xc5c3a384f280bb 0x28402241178d82 0xc7c0fc80330e2a 0x94c17b83d101f2)) (q (w 0xa3406c828281f3 0x3e4018850b017a 0x87c1e783d104a6 0x184c33a81a709aa) (w 0x36c03f87df00ba 0x174282867480bb 0x82438d405d80fe 0x9041bb83ae81b7)))) (q (q (q (w 0x1baa07cc05d0c82 0x137c30385850ae2 0xc3c3b9412788b6 0x7e6282842f0ede) (w 0x8260ab814d0c91 0x19f422f85190449 0x1741bb81f90412 0x18fa03fc07f01f2)) (q (w 0x49c33f40f98482 0x45a093c0f90c7e 0x14141dc83db05ee 0x3e403f8126822f) (w 0xd2a02ec37700ba 0xeb203fc37306e2 0xffa07cc1230262 0xd32091c16907be))) (q (q (w 0xb141a54127813e 0x45e1ac81168413 0x12c21b8c2430c25 0x9c4328437388f2) (w 0xeb613883ac8757 0x14c21d7c1550cb5 0xeb433a43c98bae 0x17432884d5065a)) (q (w 0xf3e1bb84da875b 0x45a1e8c07b0ec1 0x3e619684d501f2 0x45c1e8812b0c55) (w 0xeb407c837106ee 0x17dc2a540f98cea 0x12b208bc03d0a56 0x19fa1d6c503091e))))) (q (q (q (q (w 0x109c33e840508e6 0x34c1f582a10832 0x1ec11583390286 0x15c42d782710c56) (w 0x181c30085850bde 0xddc33a867709b6 0x1e43b040d381f2 0xce61bb87d881f3)) (q (w 0x4fe09f813d0985 0x17602e80d30ca1 0x12c2069c1550d5d 0x1e5a1f5c2f705fe) (w 0x10ee03c83ff8852 0x131630681550c3d 0x11227ac72709b5 0xf420fbc20703ee))) (q (q (w 0xee41ec43d18716 0x14c625b84108a33 0x15ca0e2c0570389 0x10a4357454b8c12) (w 0xc43a745718846 0x16be1f184c28ae7 0x19d2286c50d0005 0xf2401e45cd84e2)) (q (w 0x175e162871e8793 0xf5a2f6c2c5081d 0x19fa2fec5050772 0x13d22ffc677084e) (w 0x1734315838b00f6 0x68e0e681a28b9b 0x8920e6c0330e25 0xd8c0164713847a)))) (q (q (q (w 0x1c5619187cc805b 0x1ed2091c4330245 0x94c2b9471b8732 0x1c7e12587908ae7) (w 0xa2e0c4270b81 0x14bc01e40038a26 0x14ae295803c8a27 0xdba01ec5330079)) (q (w 0x16621b7c6090b6e 0x178c2f0452f8bc6 0x16662e2859a8a67 0x15822cbc5ef0b2d) (w 0x16142ae45618b0a 0x14ae2fb852a8abb 0x1622293c5f90a4d 0x17e428645858bf2))) (q (q (w 0x151e2fc85468a1b 0x154a2c4c5e70b21 0x16f401e45538bce 0x148e2bb8522807b) (w 0x1542294c5770a51 0x15dc2aa45518aee 0xe2bb80028aab 0x1c7a2bbc4cd0e29)) (q (w 0x10cc3b64591885a 0x13e070804e8b37 0x16de31281550c6d 0xcfa2dec4c10681) (w 0x86400345c58972 0xf8426145e18436 0x12541f284488bc7 0x77c226870e8bcf)))))) (q (q (q (q (q (w 0x17be25c833c83bf 0x17de35584230c8d 0x12922fcc495081d 0x14d4161460983d2) (w 0x18960f284a48a6b 0xa5a38ac0250f0d 0x112c252471f83c2 0x103c25e834a8e4f)) (q (w 0x12f42074745858a 0x139e1a8834f09ce 0x19743b6c47505cd 0x94215818e8edf) (w 0x7c08580b08ee7 0x3c407b83748f0f 0x109415183f48f23 0x1f3616082cc8f6b))) (q (q (w 0x121c1fd840f0542 0x14cc25284a30896 0x1ec23efc3df0a5e 0x170c2f247b180e6) (w 0x1fa636687b08fc7 0x1fae08681030c69 0xb9a3f6c15107e1 0x16523f7c47b08d6)) (q (w 0x1fc616783f50b96 0xb9a3f9c741044d 0x132c26683fb05ea 0x11bc25a84e5096e) (w 0x5341d747f58cba 0x67c2cf8524875f 0x14960d981af0072 0xfea3fbc71d0449)))) (q (q (q (w 0x5e23fcc2af0862 0xda419a45538aa6 0x1ff627f86648ff7 0x1ffe27f84fb0d29) (w 0x1b0c2f584c70852 0x1fca400c7fd044e 0xa1c14b4803830e 0x274056480583b6)) (q (w 0x14e41548001003a 0x629583c90b0e 0x201e07e82890531 0xcdc17588050002) (w 0x10b43c785b30af6 0x1f642b786c30846 0x202612582270f2e 0x10a4405c1ed0e55))) (q (q (w 0x19bc407c10d101b 0x204627e84fb0cd6 0x1e3c05848138496 0x20242b7801f0212) (w 0x92c4008813044e 0x1e440887fc9003 0xdba400c24b1002 0x2fe05f837d0ff6)) (q (w 0xbae19a82eb066d 0xdbe00e8011031d 0xc0c0c681c10945 0x14cc2fa855d004a) (w 0x20320eec1dd0be2 0x1c04263437d8496 0x7b414d84c68ff7 0x9ec315429b8852))))) (q (q (q (q (w 0x204623e86ae9013 0xa72409c7b11011 0x4340588815830e 0x17cc26384290ffe) (w 0x16d42d985830a3e 0x118a2dac24b1026 0x128c02783ed0356 0xdac24482610942)) (q (w 0x17542ec838d05ba 0xa1c295803d0b72 0xdf4081829703da 0x7b419a833705d6) (w 0x15742c185e90a96 0x131c2fa85f10a66 0x189a027c24b0852 0xa6a16ec27904f6))) (q (q (w 0xdae125828901fa 0x13ec356404f809e 0x13c38b437d89fa 0x131c2f584ff0d9a) (w 0x92c2da837d0852 0x1ffc0f5829c871b 0x16042f984c70852 0x92c08587870f1e)) (q (w 0x131c08485408217 0xdf427f84290e2e 0x92c1c6801f0216 0x1cc404410b9002) (w 0x9bc13d862e86fb 0x20041be810a871b 0xa24080829a8217 0x9ec3054101848e)))) (q (q (q (w 0x17ac36683350706 0x17d437b82270c22 0xa6e1238429098e 0x185a1bec5530a25) (w 0x43c296429b8536 0x201439581470a1a 0x1844389806f00fa 0x1ecc305829b04f6)) (q (w 0x17d42c186f70202 0x91c0f68429098e 0x13ec30b861d0c42 0xa6203ec4ff09fa) (w 0x42c03e4101820e 0x1a1c407868a80fb 0x185412584fd09f6 0x7c08480b08217))) (q (q (w 0x5260a483f08537 0x1f408584ff0d05 0x42e3f5872a80fb 0xfb60f281ed0ca9) (w 0xe0c1e183b109dd 0xf04085838d020a 0x132426385f30b86 0xa6c027446384f6)) (q (w 0x17ac36685f50a3e 0x13e1258429098e 0x118c02785190d21 0x12942508301090e) (w 0x9bc13c844b07da 0x13242f8853309ca 0x13e1258429098e 0x1caa231c28509e1)))))))) (q (q (q (q (q (q (q (w 0x92c289c1ed021a 0x1d7c33245198852 0x1d7c3d886288a83 0x19822a0c54104ea) (w 0x1bdc02785538ebe 0x92c21484c70bea 0x63c0a2850c809f 0x1cac08480a70a5a)) (q (w 0xfb41b588050b6b 0x9bc13c838d05ba 0x131c2fa855d0b06 0x1dc2a9824b0852) (w 0x1bdc027807300da 0x92c21484c70bea 0x7843d882dc809f 0x17ac366827b0216))) (q (q (w 0x42e1e0824b098e 0x1b3408587b10719 0x42e12584c70bd6 0x18e438f82850e61) (w 0xb7613d84c905ba 0x119c27983b70edd 0xa140f0865d0cb2 0xb7408187a9053a)) (q (w 0x1a4a2a9c2790992 0x1a5432a846f0fda 0x160c2e5810b0aa6 0x92c26385f50bd6) (w 0x1394225827904de 0x11bc31b410b8992 0x1fa42bd45538c72 0x7843fa865a8b73)))) (q (q (q (w 0x11bc32d45d583aa 0x67c2cf45d98cba 0x6141548587035e 0x2fc17580b1003a) (w 0x15f42af86cd0a7a 0xa742d685790af6 0x112c12581030baa 0x108c2ec842d0832)) (q (w 0x154c3aa84c909ca 0x9e413d810b0846 0x2fe26484e504de 0x40c00e82ef0a49) (w 0x1cac0c781b307ea 0x193c1b381e102a2 0x119c23a847705ce 0x1d7c14d866f0cda))) (q (q (w 0x147c2ae85610896 0x17ac2e585f50dee 0xf62085c24b098e 0x1ed41db8667062a) (w 0x193c2a081510cd6 0x11dc173810b0cda 0x1b34233847508de 0x1d7c33785eb0b96)) (q (w 0x92c26385f50dee 0x13c05f84c909ca 0x61623b88108217 0x6ce337846f0cd9) (w 0x3f408488050001 0x1e3c20c85d50fe6 0x1d7c361857b0ade 0xd9e26484e5030a))))) (q (q (q (q (w 0x11de357848f0e21 0x1a7c35683590bf9 0x18ac3d8847708de 0xbac1b3875504ea) (w 0x1d7c2b785b30f36 0x132412584e50366 0x42c2168423017e 0xb741c640bf809e)) (q (w 0x78414485b48217 0x199432788050e3e 0x42c314827504fa 0x131c2fa85830aba) (w 0x1b403980790496 0x9ec2a9410b80ee 0x6cc27242dd89ca 0x1cc085842305ba))) (q (q (w 0x13c26480bf00f2 0x2fe3b686ae809f 0xf62085c47b05cd 0x11d434a41b3861e) (w 0x78c0c742dd85ce 0x2fe08580be86cf 0x18b41c6c1030e55 0x9e413d868307da)) (q (w 0x11de214824b04de 0x11dc33180790f2d 0xe3223bc24b0852 0x1a0c329862d03c2) (w 0x92c137827904f6 0x149623784e4871b 0x198c37b81550f01 0x108c263838d0bea)))) (q (q (q (w 0x11dc34585250d12 0x1f402784c90496 0x1c7c1428750809f 0x7843d9861d0b06) (w 0xe342e983f0871b 0x183c305844b02a2 0x9e413d84e50c2e 0x1314112438d84de)) (q (w 0xe361f4838d0c22 0x9bc30b84630e3d 0x1bac2508611090e 0x112c23e860f03ca) (w 0x187c29284e50c42 0x160c37b8533071a 0xe3626385f50be2 0x10a430f85250c41))) (q (q (w 0x9bc30844638846 0xe3412382410c2e 0x1f402784c908c6 0x1a8c28c86a6809f) (w 0x13fc27e84fb0d1e 0xe3608187be80fb 0x1a3c32b86fd0c65 0x118e137827904f6)) (q (w 0x1c423bc27d0c65 0x19a437582270cae 0x17d42c186f708c6 0x118e30d824b098e) (w 0x132c26687f905cd 0x1a9c292846f07be 0x10b421486a50d32 0x186c03e84630846)))))) (q (q (q (q (q (w 0x17c130404f809e 0x118e03680ad00fb 0x4de0c781370319 0x13c34044cb8a1e) (w 0x133616287dc809f 0x6bc0d682f30071 0x130a0a2c145033a 0xd641eb41ad864e)) (q (w 0x14f61de84ee8a33 0x1c3a027c04f0c7d 0x136c22c844d06f6 0x160c36d880509b2) (w 0x1cac2fa85eb0212 0x7b412584c706d6 0xf7c21883fc86d7 0x154e15483368a83))) (q (q (w 0x154a1b7c36f0551 0x135a2a9c59f0b0e 0x18ba2afc38908b2 0x16d632a857984ee) (w 0x189a2a9c01d0aa5 0x1aaa2eac26d04d6 0xb42305c6af0a02 0x14d42d380250612)) (q (w 0xcdc144852b0002 0x6125829b04ba 0x7ac14dc1090539 0xf42b281f28c1f) (w 0x1d7c1b58664807b 0x92c26385f50dee 0x15960a3850c83e7 0x894296806b00ea)))) (q (q (q (w 0x2014403860f044e 0x131a30ec5830dee 0x1876347861d0bea 0x1f1a313c6db09b1) (w 0xee428c465d8496 0x1b6c26c804e8a33 0x19ae12584c70bd6 0x116c32a838b0af1)) (q (w 0x17ac36d84db06d6 0x21b5c24b098e 0x30413040018a96 0x113c2a2800100da) (w 0x638783c90886 0xdec1c0838b0a96 0x183c40288070712 0x17d428f85830bd2))) (q (q (w 0x17cc2cc85eb0d9a 0x16d41b5824b098e 0xdae027838b0cd6 0x151640288070e1d) (w 0x131c2fa85830c1e 0x1e942a945798496 0x143a2a9c24b0162 0x154c0368077028a)) (q (w 0x168c28a811303ae 0x51616f85510a52 0x154c07080dd04bd 0x984072825c81bb) (w 0x1b403b850f033a 0xa06ec5a301ba 0x63c0d5814f08c6 0x51400f81e3026e))))) (q (q (q (q (w 0x114c2bc82df01ba 0xdec1c4836b08be 0x17a42a5838b0702 0x17d428f855d0ac2) (w 0x92c26385eb0d9a 0x13ba072c04f0cd6 0x136a0ebc48d099e 0x17ac36d804f01ca)) (q (w 0x1a072c24b098e 0xb7e10b825d842a 0x92c2c880df0f49 0x15342c381130552) (w 0xaa62a3859f0aa6 0x7408980df0159 0x153412585530552 0x622089c3370a8e))) (q (q (w 0x17520dec1c1037a 0x1b6c377865d08be 0x70612584c70bd6 0x6ac0a7807d0a1d) (w 0x7c09b818f015a 0x168c2a98113009a 0x147c2ae85e90a96 0x131c2f586cd0bea)) (q (w 0x1754229807d8496 0xa541c0837b0712 0x17ac36d86ef0cba 0xcd40e0824b098e) (w 0x92c26385eb0d9a 0x37606e81448227 0x37400f81e30995 0x114c06ec24b0b46)))) (q (q (q (w 0xe041bd83890baa 0x15742b085e90a96 0xa5436685f50a3e 0x131c2f586db0dde) (w 0x136c03b806d0496 0x39432e81c10226 0x13c26385eb0db6 0x39630986790496)) (q (w 0x183c40288070001 0x19941c0837b0712 0x1d7c37784db09b2 0x1bdc36686db0b32) (w 0x17cc2a585830a3e 0x131c2f485f50bd6 0x19a2000c24b03e6 0x612580010c3a))) (q (q (w 0x372089c2710c9d 0x114c03e806d00ee 0x15842f4854b08be 0x1b342fa851f0aba) (w 0xdec1c084d90dde 0x17ac36d84db0712 0x18a4089824b098e 0x1bdc36d86ef0ebe)) (q (w 0x92c26385f50bd6 0x13c0728001052a 0x37622684d880fb 0x195c03882710c65) (w 0x17d437b86eb044e 0x403e8669098e 0x184c072804f0496 0x29c1b783368003))))))) (q (q (q (q (q (q (w 0x1c3c0df818d004a 0xa5c2cf80fd0b0e 0x784229845f0e56 0xe2431682770ca6) (w 0x136c26c838b06f6 0x1b6c366855d009e 0x160c341860f0bd6 0x92c34284c70bea)) (q (w 0x18b203ec0010c2a 0x13c03e826d0dde 0x1a1426385eb0db6 0x13e00086150496) (w 0x198c03ec24b0ebd 0x131c2fa86f7009e 0x434286150496 0x13e1ef86e68003))) (q (q (w 0x1a6c072c2c50fc1 0x39607286768227 0x39209bc4230cf9 0x19fc09b842d0832) (w 0xfea000c0010852 0xe0407c41458896 0xcac10b84c281f3 0x6ae1c086de829f)) (q (w 0x5fa0e0c1ed0df5 0x117c3f641d183a2 0x1f62b5807c83c7 0x136c30087590d75) (w 0x1b8c11241f38702 0x11540aa82a989b2 0x1364381849e8657 0xcde38584de866b)))) (q (q (q (w 0x1bd21b5c4bd067d 0xc4c1b9436f8772 0xc042574207840e 0xdce22887ec8627) (w 0x17ba229c071044d 0xf5a231c5c505f6 0x5fa265c38f076e 0x5c15f4515827a)) (q (w 0xe74045833c8a8f 0x1c8a2a6c3610982 0x1d0c114455182aa 0x154611f85508aa7) (w 0x154a0fdc20d03f5 0x1e6a004c0090016 0x1b0c36682290022 0x1d400480b10a76))) (q (q (w 0x2e36e84d88013 0x46086823b0fa5 0xcfa106c2bb000d 0x10f439c455386c6) (w 0x15ae2648524887b 0xa722bcc4c10679 0x85410645118a22 0x83611a87c5042e)) (q (w 0x41c1e387e30949 0x15422c3c3830606 0x16c4198455180f2 0x115c250459187de) (w 0x16c638e82268b3f 0x1d922dac0190579 0x6c16845c58566 0xc8419d45d58582))))) (q (q (q (q (w 0x16d62da83fa8bd3 0x28a30ac7070789 0xd3c1a580f500c2 0x18a618183c48c3b) (w 0x1bb2316c2a30f35 0x1c1426d464f820a 0x77e0ef84d88ca7 0x89a2a8c2a30aa1)) (q (w 0x1976296850d00d6 0x19a603483770679 0x1c408187bd0459 0xde42d1422d8476) (w 0x19ae26d84d905e2 0x1432336c37909b5 0x139a036c06d00ee 0x3cc2794077858a))) (q (q (w 0xd4425c83290146 0x1002273c3b90696 0x19a426d450d8286 0x43414e4683844e) (w 0x1a2610084ac8d0f 0x123c27780f709e1 0xee428084ee8d17 0x1b8e21787e08dbf)) (q (w 0xf7c3c281d10bd9 0x82c12681928dcf 0x122c1f285ec8ddb 0x1bf624786de8df7) (w 0x1cfa027c42f009d 0x52c2874705885e 0x1c2e27d87628297 0xfd41f882ed054d)))) (q (q (q (w 0x2f407580b88e23 0x3ae162836e8173 0xdbe21181550a2d 0x145e24c828f09e1) (w 0x136a389c4230ad1 0x1c43b0437f86fe 0x136238bc3870486 0x53431f444f889e)) (q (w 0x13440d6471d8ca2 0x7b411c8296835b 0x1c8e36182248e3f 0x1ce60b7815f000d) (w 0x194a3a1c23b0531 0x14c0cb4755870e 0x10942a840538326 0x15461c084da884b))) (q (q (w 0xede1db84d109e5 0x1e92386c3530e19 0x19fa3b1c10d048a 0x124c278476d83d2) (w 0x21c003476f851e 0x66a3c0c33d010f 0x1c0c26b416f82de 0x24c25e83408f53)) (q (w 0x59c0cd47b18eea 0x64c02982108f6b 0xf1c2df84de8327 0x1ef608283870b7f) (w 0xcfc19e82fb057d 0xfbc2e784de857f 0xcf415083770b9f 0xe5c17347c7867e)))))) (q (q (q (q (q (w 0x1ec41f083a7874e 0x136a3d8c7750576 0x41c2df47d38db6 0x5ac00345bf870e) (w 0x130411a47dd82ba 0xdd23f0c3250fba 0xeac31547e38726 0x1fa618187bc8757)) (q (w 0xc7232ac27d0ca9 0x12b425982f900b2 0x1fd6227866a8fe7 0x1fe61f3817b0821) (w 0x20060db84450905 0x65a407c2430cc1 0xba01bc053006e 0x9140e0402f887e))) (q (q (w 0xa940ac83f480a7 0x65e1cc82e682b3 0xac419f41c1871e 0xd602a8034854b) (w 0x10fe046816b0469 0x1ec1c187d70455 0x156e2ad82248faf 0x179a2fcc3e50bf1)) (q (w 0x6142ec45e7899e 0x17662378704830b 0x1eb237dc4350df5 0x140c3b7470587be) (w 0x129e25388008edf 0x183a2cdc4ff0b35 0x10c4373460f848a 0xbe017878a8dcf)))) (q (q (q (w 0x77a0eec42b03b9 0xc8438641df83de 0x114e12184528857 0x1c3612980310169) (w 0x1e2e264839509c9 0xb9a3d6c4bd07f5 0x442400c47908d2 0xd6c1eb4117822e)) (q (w 0x148c2c948118772 0x11c423282e68a47 0xf9c28b817e9027 0x205e20a840f096e) (w 0x143e0a981470a1d 0x89240cc247098d 0x1a1240dc155048a 0x18cc387828904d2))) (q (q (w 0x136c22e838706f2 0x1b2c300844f09b2 0x76c0f086571036 0x1c8c2bd86870c1e) (w 0x137a342c155048a 0x27240dc45d070a 0x49a29cc3c90a72 0x20761dc81278652)) (q (w 0xff240fc46705cd 0xa8c2e7482188ca 0x92c31f482388be 0x12cc17c84ac904b) (w 0x209e15d85bc85f3 0xfc203ec38100f9 0x20ae21488298e32 0x10a4263872f0ee5))))) (q (q (q (q (w 0x2141d383408e5f 0xe941734085864a 0x40c39d4773872a 0x24c19f473b80e2) (w 0x11fc17340938566 0x11fc3ca482d88da 0x1b5438f479582c2 0x192c069866e8dab)) (q (w 0x20be19084c281a7 0x20c632284230d49 0x1362414c8290c01 0x115441588338c02) (w 0x188407c86ac906b 0xa7241bc6a70cde 0xe0422348398fee 0x20f60f086869077))) (q (q (w 0x169221ec16d0879 0x1ac28745a5820a 0x89406e866b8cd6 0xa8c22a87e6907f) (w 0x210619280068fcf 0x15f2421c16302ea 0x7b421482970ff6 0x211622d84d88ff7)) (q (w 0x131c2f586db079d 0x43c0f7829c879f 0x211e08687be821f 0x8a4286c2a10a19) (w 0xe9c31d48498f36 0xac41a1484b8d52 0x197c23986b2909b 0x16c4029465f830a)))) (q (q (q (w 0x63a029c23f00e2 0x1094353423f8ab6 0xad615a80068ab7 0x17c06085370139) (w 0x115c20f87ec813b 0x1abc2ad869e8183 0x1bdc36688488a6f 0x8a22adc59d0b2a)) (q (w 0x55420f84550da6 0x156e03c855a8b2b 0xf22cec3550d71 0x2b405880df009a) (w 0x1363a0875e807b 0xf7c39c802f006d 0xcf439a8546805f 0x5c19e40378676))) (q (q (w 0xa843ea40ad8676 0xcee378862c81bf 0x8ee03c823b0f4d 0x165219dc33b0ebd) (w 0x19fc33e867900f2 0x11541f845478c7e 0x8643ed459582aa 0xe043f3421989a6)) (q (w 0x1b4e190859c8d73 0x1b960b483df0dc9 0x1ac40f681551071 0x112c1fe46f18d66) (w 0x1aa40f6804c8e73 0x19ac113404d8d66 0x11342bd86c30db6 0x7b43c186871072))))))))) (q (q (q (q (q (q (q (q (w 0x87c086804d106e 0x3e4322404d814a 0xa62026c04d0c9a 0x1a0a226c10d0c2a) (w 0x113230ac6c30db6 0xda226c4b30602 0x11dc32b40378736 0xf0402644778d52)) (q (w 0x6ec014466b8936 0x78411f402981ce 0x7a4343414d829a 0x5fe09c817e8d07) (w 0xcd2061c0c306e9 0x1ce23a0c4870896 0x5a420047398286 0x1a405547a787be))) (q (q (w 0x18a23eac09b0a76 0x18543ea462981d2 0x5543fb82988fab 0x1a1632286a50d0a) (w 0x1a3a07fc0ff0a69 0x1aa23f3c69701f2 0x193435086b1084a 0x3e408686848fdb)) (q (w 0x1fde30a85ea8d0b 0xb9a41bc1550e25 0x167421883a50bf2 0x1ee2424c2c50642) (w 0xcfc2e586370b6e 0x1a403885eb0e96 0x16de1908793098e 0x78401d474b821a)))) (q (q (q (w 0x163417985290e76 0x1b3c38880d107e2 0x15b400f801d0a3a 0x1c411480a90ade) (w 0xddc1d487eb0c6a 0x1d2c35581550da2 0xef442481370cea 0xb1439686f50136)) (q (w 0xd5419082c7065a 0x11d418684aa8077 0x192c17384fb091e 0x16dc20c841b0bf2) (w 0x26c1de88490c92 0xc841aa834f0696 0x190432382c5021a 0x10a434f403b8076))) (q (q (w 0x144c33f40a9885a 0x6d413f40d18152 0xff413184ad0752 0x11bc385848f0a4a) (w 0x130c06884fb085e 0xf7c264821f0642 0x37a068c67b0cea 0xdbc1fa863100d2)) (q (w 0x1a7c34e805302aa 0x15c426385eb0b96 0x18e406f83f480a7 0x1c440586af01a6) (w 0x172c029876300d2 0x131c2fa85eb0a3e 0x14e086821f0ae2 0x1d7206fc8370d39))))) (q (q (q (q (w 0x1c2c14280df0dae 0x18ba029c10d00a6 0xdbc1f6807104fa 0xb7209bc1550e5e) (w 0x18ba0dac69508ce 0x6d439983a90b4a 0x1a5424784ef077a 0x1a3401281370ffe)) (q (w 0x34426480530d26 0x53432c40538076 0x94116863504fa 0x1a4434d85f702aa) (w 0xec06880530d56 0x112c154403b8c7e 0xf7c3bb85a10286 0x1a43b040538862))) (q (q (w 0x197a068c33f06ee 0x14c41c81ed03c2 0xf7c3bb85a10286 0x167209bc3e90862) (w 0x14d416740d181a2 0x1d0c05782a101ce 0x160c28f85990682 0x76c2fa85f300d2)) (q (w 0x15643ae879703d6 0xb9a0dac42d004a 0x6d433b4229856e 0x131a0dac321021a) (w 0x1a1c0c1c2250306 0x18042c186f70e02 0x1a04116c4db0c0e 0x43409b81b506ee)))) (q (q (q (w 0xb540498034826f 0x10c41aa82c505ae 0x1a5201ac3210562 0x112c2d1870501ba) (w 0xde403581430a1e 0x89c11284d9070a 0x17ac37b86db09b6 0xd4346875d0bea)) (q (w 0x4dc34b87170c5e 0xd601d867b014a 0xd54038884b0da1 0x108c1b786fb0642) (w 0xcb435886f102aa 0x1f5419e4093821a 0xddc19083550e5a 0x24e0868093045a))) (q (q (w 0x1a1a09bc4350999 0x1e5c2d887d1030e 0x39c32e4187821a 0x1d0c11280af028e) (w 0x76c2c186f70a3e 0x1d742ac85f503d6 0x61c03a80df004a 0x15a2049c10d0126)) (q (w 0x1aac2fb80af82aa 0xee01a803b0126 0xd401d88370d25 0x1c8c0a587f4806b) (w 0xd431f403b8db6 0x24e142870a806b 0x37e35382c50dc5 0x1e400888030f2d)))))) (q (q (q (q (q (w 0x169423b414b821a 0x37c34c80250f5e 0x1354086880d0296 0x6d603c836e830f) (w 0x52c3528831015d 0xb420c3c035030e 0x7542cc84730626 0x1ebc2ac85f30cae)) (q (w 0x1a6421680250eba 0x123c21780df0582 0x134335814b0dc6 0x1360c3810d006a) (w 0x1a1435881b50d51 0x18fc01a8187009a 0x17641ff8694809b 0x15bc2d9879b0542))) (q (q (w 0x1a4a06fc0790ebe 0x1f9c03c80df06de 0xd4026868f0c82 0x37e1ff86ac809b) (w 0x10b421481130d59 0xdbc3cb86ab0832 0x134351864700f2 0xc041684035806a)) (q (w 0x10bc37184ab0582 0xa1438f404d891e 0x6340df837c8227 0x89407080a7028e) (w 0x1c7c39587970c1e 0x17d42c186f70aba 0x29e0f68429098e 0x52e27e85010d65)))) (q (q (q (w 0xf5c03080d50131 0xe6c215834d015a 0x2661dc832106a6 0x13bc04c848f0d4d) (w 0x52c34083b90992 0x3ae1af80ea81ab 0xd4052821f01a9 0x3ac35340d5814e)) (q (w 0x1c040c1829c81d7 0x181c30085830dee 0xf6c1bb80fb09b6 0xc541dc835907aa) (w 0x19da075c0eb0a02 0x60e30a85eb0eba 0x3ac33c832106a6 0x29e01a80a701aa))) (q (q (w 0x356053843b0cfd 0x35418a833907a9 0xd641dc80a700f2 0x29c21d814b006a) (w 0x61427240d5806a 0x943ec814d06ee 0x2a4359869f0992 0x3ae1f4814b00f2)) (q (w 0x1320a6c3390ad5 0x1b7c268855b1026 0xf7c247842d004a 0x3ac0a686a1085e) (w 0x13ba026c14b00f2 0x14dc26480eb891e 0x3541dc804d0fda 0x29c21d832d0296))))) (q (q (q (q (w 0xd64104404d806a 0xf0430587ad0772 0x52e40a87d081ab 0x3ec33b80d50a31) (w 0x1364150844b0296 0x10b42d986010f36 0xddc2b786cb0832 0xdbc2d8875f0f2e)) (q (w 0x1e421d804d0ec2 0x26201ac035014e 0x10b43cb404d89fa 0xd601a86748133) (w 0x18fa053c7f7098d 0x10d440b4035806a 0x35628182c5091e 0x52e15b847f0809))) (q (q (w 0x10bc26185150821 0x5363b783df091e 0x3fe3c380ff0f49 0xaac1bb82ed09ad) (w 0x3fc03480750682 0xb0c150858f0b0a 0xc0c0ee871505a6 0x17d428f8025085a)) (q (w 0x17cc2cc85eb0db6 0x9d434040ff8eba 0x16741ca8848830b 0x114c31541878642) (w 0x10a426385f50dee 0x6d623d8732831b 0x942d241db874a 0xd40a6869f0c72)))) (q (q (q (w 0x19ec0c3818d0642 0x5341ff86b2830f 0x61c31d832100e2 0x18aa0c3c035030a) (w 0xd413a85b7020a 0x35439685710136 0x63601a832106aa 0x19f433b80250445)) (q (w 0x6343158071020a 0x41633d803504ea 0x4140c6c8370d61 0x3fc33b4105830e) (w 0x41402983e90642 0x61e1aa861481ff 0xd4190814d0cfd 0x18aa07fc67b01fe))) (q (q (w 0x10a43e0414d8e2e 0x5360a6867a83bb 0x3542b880d30ad1 0xeaa069c035043e) (w 0xd433e84230f3e 0x165207fc0c701fe 0x131c31b85eb0b96 0x1aaa0f5c4290e2e)) (q (w 0x5320f5c1eb0656 0x3fe33c810501fe 0x1b1437b86db107d 0x10a426385f50bd6) (w 0x136c0348756820b 0x17d437b84b9044e 0x131c0a6c5eb0db6 0x19dc0a6875c8413))))))) (q (q (q (q (q (q (w 0x133c268822900a6 0x53607f84c90d02 0x53407f84c90319 0x131c0c385ea831b) (w 0x1a72069c0d30852 0x12c20c3c42d0846 0x112c16982050602 0x9426c82a10cb6)) (q (w 0x8243758503091e 0x17d437b86af0d3a 0x17cc2cc85eb0db6 0x2bc0828187098e) (w 0x12e401a80d3030e 0x78c1388658815f 0x554112856d0d9e 0x63405786ab0bee))) (q (q (w 0x2be0a680ff006a 0x8fc0c581b90079 0x146c367802503c6 0x15bc2b6869b0f1e) (w 0x1ab4113815501aa 0x1c5c03886ab0bee 0x5340c681eb0c56 0x19e401a8295015e)) (q (w 0x2be0c28034807b 0x2ba069c4c90d01 0x37a07cc03d01f2 0xf403c80f901aa) (w 0x26434d40d5806a 0x2bc03c80d500fa 0xe0c3ec407d807a 0x1f401e80790c56)))) (q (q (q (w 0xe7c0da403d8cf6 0x19e03380c480fb 0xe4419381ad06ea 0xa341ef849505ce) (w 0xee43a884ef0522 0x266282827500fa 0x139a057c0d30d02 0xd641ed40d3858a)) (q (w 0x1ba40228677062e 0xa3c33e8679084a 0xee402687510522 0x1414052821f0992) (w 0x37e1a9871a81ab 0xd405780d50d01 0x178c0cb40af807a 0x1ba403285fd0996))) (q (q (w 0x1d44148828f0146 0xd4c1dc834d0a0a 0x3e6282875081ab 0x3fe33c832101a9) (w 0x3e401e4105814a 0x1ba400040f9806a 0x3e4146828f0003 0xf40528105065a)) (q (w 0x17407f40f9806a 0x2bc14a80a501f2 0x17a207cc035007a 0x207fc3530452) (w 0x134c05280ff0932 0x13dc07c84d1099e 0xd401e85050772 0x123c0ee86a68003))))) (q (q (q (q (w 0x1c428283b909ee 0x65c17383a10c66 0xd414a800100ba 0x134426780af007a) (w 0x1741ec400181f2 0x1ba406f83110cf2 0xa4414782e7008a 0x133c268800109d6)) (q (w 0xd414a850501f2 0x1ba2000c0af007a 0xb9c28280df0932 0xee43a884f7099e) (w 0x151a06fc505076e 0x37c1dc84f7091e 0xd428280af0002 0xd4c2a340df807a))) (q (q (w 0x1ba43a383d70db2 0x2bc06f828f0772 0xd401e85050002 0x133c24a84ee8003) (w 0xee41c780df832e 0x1414000805d0cf2 0xd414a803d015e 0xca426140018c7e)) (q (w 0xf61148400806b 0x1c3c04e844304c1 0x6ec17883790efe 0x136426d86f301ce) (w 0x180405586870532 0x842a5878f0afa 0x1f442b3856f0d96 0x1a72010c10d044e)))) (q (q (q (w 0x1a7a04ec4270836 0x27604e86af0842 0x187419e85f90ee5 0xc841aa82c50872) (w 0x3e613e862a815f 0x1efc03881058ca2 0x2bc33b84270f2e 0x29408686810cfe)) (q (w 0x11320a6c67b0002 0x1a2c14283b103f6 0x132427d870b09de 0x10dc247867b0d02) (w 0x6520a6c14d0002 0x121c0a184150baa 0x129424f83f103aa 0x5360a68674830b))) (q (q (w 0x170c0ef86290531 0xe141bc85830db6 0x1cac2fa85eb0be6 0x19dc21384c70b82) (w 0x4343e5867d00a6 0x62e0a6867b0cfe 0x17b430e83a70e91 0xc841aa86fb058a)) (q (w 0x179c10d81a0831b 0x65626785e308ca 0x8a41a284d10185 0x6541d38085067a) (w 0x1f94208817b000e 0xf7c37186e50f62 0x21624784370642 0x1084263803b0bd5)))))) (q (q (q (q (q (w 0xec042867c8077 0x84034807500d6 0x1c5c315818d0cee 0x62c21b848f0cf6) (w 0x860a68001014a 0x19d201dc2b101a1 0x3c403340218042 0x187419f406789e6)) (q (w 0xc841aa82c50562 0x15dc2f0806680d7 0x76c26182e7077a 0x13fc26482750b36) (w 0x10cc1ef87750d02 0xef417340678642 0x1c4210879680eb 0x9d4057862b0cee))) (q (q (w 0x29403386810cfa 0x1362042c0210002 0x1bdc36d82250e72 0x13ba057c5f50bd6) (w 0x119435f80c380ea 0x82c24783ad05f2 0x109c068c67f0a06 0x1ac33b80af098e)) (q (w 0x1e7a035c43307be 0x6341d586770842 0x1f2c33f8437091e 0x1c5c315806b0cfa) (w 0x8400080a5010a 0x12401440218cf6 0xa7400482990596 0x434008823b0f2e)))) (q (q (q (w 0x1e3c03c80010302 0x16cc3cd86cb0afa 0x19d433c875f0ade 0x18aa004c67b0042) (w 0xe041c1868104ea 0x8433c80790fb2 0x1d42004c67b0012 0x4600484fd0992)) (q (w 0x1b7a010c19701fd 0xb9a014c4370a62 0x130c0d68463099e 0x1dd4003806500c2) (w 0x108405340658642 0x102c20680650cfa 0x19dc37c832102f6 0xee41a986f5058a))) (q (q (w 0xbc002806480d7 0xa2002c43307be 0x1f2c33f8029891e 0xb1403580050cfa) (w 0xd4c37c86810dea 0x2400083b9009a 0x1610f80a504ae 0xbe26484fd09dd)) (q (w 0x1e9c33f86b50ca1 0x15f400885d9050a 0x16cc3cd82a10d96 0x4219875f0ade) (w 0x4600286790cea 0x44340814509b1 0x1804000843307be 0x16cc3cd82a10d96))))) (q (q (q (q (w 0x1433c875f0ade 0xb5418582e68023 0x10e4162876b0bf2 0x19f4316867706b2) (w 0x16cc3cd82a10022 0x1433c875f0ade 0x82002c0090002 0x4606a84cf09a2)) (q (w 0x17f4030811f0145 0x137415083770686 0x1b2c367860107de 0xd4c190834d0ada) (w 0xe742fe40218772 0x34a030c3530256 0xcec33e406b86b2 0x132402680990cf2))) (q (q (w 0x14140358677043e 0x1360528009000a 0x82c21b844b0759 0x1f2c113867f0042) (w 0x18ac33e80710842 0x19dc19080610022 0x294026868100d6 0x400280090a0a)) (q (w 0x19fc21384c68003 0x17ac316867d03f2 0x1d7c2b786c30b66 0x1ac33b80010cf2) (w 0x140048505014a 0x161de84f28003 0x1f0a000c2430001 0x1154151841d0e42)))) (q (q (q (w 0x19e434086770cfe 0x143419840098cfa 0x180437b8759044a 0x461c084db0c0e) (w 0x1592010c7070539 0x89c112800f00de 0xee190803a801f 0x1c3c2a7837f0221)) (q (w 0x6fc07084590792 0x62438f84d901ba 0x8c28d857d0c02 0x8fc41c856d0d96) (w 0x7b411c8001044a 0x3742af85a28047 0x18602d84ac809b 0xe7c17240718956))) (q (q (w 0x1e61dc802f0722 0x2f405080310089 0x27c15a4085816e 0x1e1403b82d702f6) (w 0x10cc1ae82c50066 0x2660b4873c80ef 0x12b439a805b0639 0x10bc2ec85ed0956)) (q (w 0x134429e405b87be 0x29e21b86888147 0x2de2778345081d 0x19f433b86b90cf1) (w 0x4b408d804481a7 0xaec0b9840281ab 0x446114833e81ff 0xf7c21987e50109)))))))) (q (q (q (q (q (q (q (w 0x5161df80448257 0xb5a002c4d10009 0x53621882c5055e 0x1d920b4c0af098d) (w 0xc8430a41738576 0x63621688188317 0xe040cbc447098d 0x6e62168241036b)) (q (w 0x184a0edc46d0805 0x10a43d941dd8002 0x16a0f5c24103da 0x19fc24784fb08de) (w 0x1d3431581eb00b7 0x6320f5c67b0992 0xec30a86770bd6 0xc8412081eb0d02))) (q (q (w 0xee33a867903ba 0x4e40d6810b0a81 0x10c43c285f9027a 0x42e1ef82c50dce) (w 0x18ac112827d0e39 0x1e5c2fa807b0dee 0x42c33b842d1032 0x19fa09ec2410302)) (q (w 0x1d7420c842901ca 0x15443008701098e 0x90433d813d0d02 0x1bac32a403b8076) (w 0x17d403d86f70c5e 0x10b4120875d0f2e 0xee01d8674835b 0x19f2049c0930cfd)))) (q (q (q (w 0xec12081eb906e 0xe441cf82e68077 0x125424c85211022 0x132427e83b909de) (w 0xb9a0fcc03b03ba 0xd2c2fc87ad055e 0xee416284310ed6 0x13dc0e283d68413)) (q (w 0x123c2178501095a 0x19dc21680230cfe 0x136c22583770412 0x894365860109b2) (w 0x8e1dc83c10482 0xb14104876b1059 0xb9c0e083748413 0x13e42a68495018a))) (q (q (w 0x19fa0e0c2190986 0x1b0437e81c10226 0x284003857b0f2a 0xc8437c81730c2a) (w 0xf7c40e83b90482 0x44e0c080230e3a 0x164c19782c3059d 0x2f400184db0036)) (q (w 0x1a403786db0b32 0x1e5c09285eb0be6 0x19e41e8862b098e 0x82433b842d0226) (w 0x8c38e8153028e 0x60410f82550d02 0x7740fc803b0482 0xddc18783d48007))))) (q (q (q (q (w 0x28c26784db05ce 0x123c28086fd0c02 0xcac112867f0d96 0xc340867d02aa) (w 0xec12081f90772 0x4f433c40038cea 0xc000861306ae 0x187c26287128047)) (q (w 0xee12081810002 0xebc352807b01f1 0x17d437b822502aa 0xd740c38797098e) (w 0xc120803b06ae 0x12c18440238046 0xcbc02682c3059a 0x163c2d482f106f6))) (q (q (w 0x3c26c84db0a1e 0x1bdc36d8599044a 0x17d42f585f300de 0x2062007c75d0f2e) (w 0x1544216803b8d8e 0xd5c1ae86790cee 0x4309867b0d02 0x1a3a011c0230006)) (q (w 0xd743468357035a 0x8c00180010c2e 0x12c0dc86968097 0xd5c1ae868f0d1a) (w 0x401186170d22 0x1b543ae40238006 0x1bf43a88621050a 0x12e12084c909fa)))) (q (q (q (w 0x10b4025800f0c45 0xd6430b861b0c32 0x8c1e0835b06a6 0xe12080010006) (w 0x1bdc11282730e39 0x42c33b875d0bea 0x7ac00182410302 0x14c0c1400f8482)) (q (w 0x8e12083570642 0xe041e8877b0755 0x8c0f5404b8482 0x19ec340804b0cf2) (w 0x3c001824103ba 0x12e1c882e68047 0x17433c84cb01bd 0xee41ad81310bfa))) (q (q (w 0xa5400086130d02 0x3c00180230a0a 0xb0c29180268007 0x17c2007c2cd05a6) (w 0xb9a011c4c70fbe 0x1dc0a685f9000a 0x10cc1ae82c50066 0x109c1818022804f)) (q (w 0x19440f480270cee 0x19fc1ef84330132 0xef43b440238e16 0x17e416c82f505ce) (w 0xb1401984390bae 0x19a42e0402786ba 0x1d3431581070f2e 0x13611e83570642)))))) (q (q (q (q (q (w 0x19e4151810f001d 0x16640ac800f809a 0x17ac2f985830b96 0x1adc18184c70bea) (w 0x1c2c011867f0cfa 0xc31f80270cee 0x8e11e80010c26 0x7a435a87df0afd)) (q (w 0x16c11e84270606 0xf7c21980990ca2 0x3a026c67b0992 0x160c00086130606) (w 0x5642f985990bea 0x8f426385eb0b96 0x207c256400f8842 0x1a2c0fd82f90146))) (q (q (w 0x1324247843709f6 0xa14026867c80a7 0x19dc33d8023001e 0x19fc0008613004e) (w 0x3e001863f00a6 0x8e285814509e5 0x66c33c81430fad 0x184c129843300ce)) (q (w 0x136001863f0002 0x8ac06580c9078d 0x152c37b85c304be 0xfc42e485d30ba2) (w 0x13433e845702ae 0x9cc13a86510c56 0x1d1c06d86730062 0x8c1428291051a)))) (q (q (q (w 0x3c33a84ff0a2e 0xc0c21384c909aa 0x19dc33d80530cfe 0x184c001863f004e) (w 0x8f4057400f8002 0x20c0ca81108047 0xc840b980070dca 0xf7c21987e506ae)) (q (w 0x13624786ff02f6 0x62a008c0110cf1 0x131c33c85eb06ae 0x19dc340842103e6) (w 0x184c001863f004e 0x8f4007867b0002 0xef437c40538cea 0xf7c1ab8065009a))) (q (q (w 0x123c37f817b0866 0x131c213867f0022 0x19f41ef84330046 0x1a0433a823d00a6) (w 0x18fc0138677001e 0x19ec00086130006 0x1d9c3a086fe8023 0x214041800702f6)) (q (w 0x1a041ab832102e6 0x1f9406a8253001e 0xc0c008843307be 0x9c33b84270cf6) (w 0x430980030c7e 0xb4400d80b48047 0x194200dc2c10692 0xcd4225845b0246))))) (q (q (q (q (w 0xa8400d840f090e 0x165c3ac812b0662 0x136c27a860100d2 0x10cc1ef80270cee) (w 0x109c01186790702 0x19ec01386770606 0xf7c3f280d504a6 0x3c34080110866)) (q (w 0x430980030c7e 0xc31f843301a2 0x20c042401b8022 0x5f401580d5000e) (w 0x94c0c2819b02f6 0x175420b402386ae 0x1a026c17b0e9e 0xd3c042809f011e))) (q (q (w 0x94c0be840b01aa 0x642029c32106ae 0x13402984170baa 0x2cc1a7404d84a6) (w 0x1024203836b0322 0x55c3288023009a 0xfbc11082a10286 0x7542cb87190a66)) (q (w 0x80c3008603090e 0xd5c19084d9066a 0x1a0406984550606 0x44129867b001e) (w 0x19dc00d867d0842 0x184c001863f004e 0x54042400f8002 0xa3c0cd8177016e)))) (q (q (q (w 0x15426783e508d2 0x28c173829f063a 0xeb417c87f30966 0x140c247820b086e) (w 0x94c00d800f0cfe 0x184c31f80270022 0x3e0018001043e 0x1f440884950095)) (q (w 0x461dc84fd005e 0x148400881690d01 0x3c1ef84330fca 0x9c33b8427047a) (w 0x430980030c7e 0x13f401b40118cea 0x1f2c340401b8992 0x3c1ad83210036))) (q (q (w 0xc31f8027047a 0x19f433a80010c26 0xe8c408401b8022 0x126403d85210c56) (w 0x2427e802f0f2e 0x109c008801b0cf2 0x19dc00783b90936 0x184c001863f004e)) (q (w 0x2633a823d0002 0x12e40e787710089 0x1bf401486c909ee 0xee424784370a02) (w 0x5ec2b9401186b6 0xe6c0478283000e 0x1e4340401b81b2 0xa3400d867900ba))))))) (q (q (q (q (q (w 0xc7c020850b010a 0x4c42fe83db05ee 0x2414a82530a0a 0x9c40e80110cfe) (w 0x184c31f83b906b6 0x410f8003001e 0x8d40b582be8003 0xaf400c87048007)) (q (w 0xcc2004c5d908de 0x22007c2a30d9a 0x41c3aa400985f6 0x6e0f087b28023) (w 0x1a011c047022d 0x24411a843f02ba 0xbe29785f08053 0x6615f8019067d))) (q (q (w 0x104c207813903a1 0x11e1238674806f 0x2841a8404b8c7e 0x14e1ca8228809b) (w 0x16e0b3815b000d 0x107422b83030c11 0x8d40b6800280bb 0xe0488029064a)) (q (w 0x8d2014c4330801 0xcfa032c2170102 0x19e15887771086 0x7c2037c3e107f9) (w 0x242ec40778ac6 0x10b40c740098a4a 0x9243114079804a 0x1f6084852c80f7)))) (q (q (q (w 0x1a040c37b09b5 0x167a041c3e7087e 0xc405e408f83d2 0x28e14a804a8063) (w 0x2aa057c6dd0ddd 0x40c03986ef0a7e 0x2ce15183ee8157 0x26203ec0fd00f9)) (q (w 0x4b4386409987be 0x32621987a6816f 0x1712065c251087d 0xf7c01440d186c6) (w 0x34e1ae85d68053 0xa06fc24b0e5d 0x10e4069400384a2 0x3e6123880c81a7))) (q (q (w 0x20a07ec4551055 0x10cc04c408384a2 0x42e13386608133 0x17e071805f0a71) (w 0x21a071c5550bb5 0xac15f4087812e 0xf84410410f8066 0x44e05687808223)) (q (w 0xfea08bc1e10a21 0x169c184412388e2 0x54408b412b8a56 0x4e61bd84f4822f) (w 0x4f625e83e70225 0x94422080330e6d 0x51e3b582e6828b 0xc1a0a6c5b507f9))))) (q (q (q (w 0x1c3a0a9c3b305b6 0xf2209cc13905d6 0x1f4c29d80b10092 0xe2c039828b0aea) (w 0x2c6057829c8093 0x1220aac2650c55 0x96c0dd80ab01ce 0x9240aa80b102aa)) (q (w 0x6bc00680388093 0xbbc198400d8362 0x40c0aa40398712 0x189c2ee40498092) (w 0x67403681388157 0xe4006406d833e 0x1f4293806d0362 0x1d6430385610212))) (q (w 0x20f2006c4d90c02 0x1243394039848a 0xa74081800c8093 0x116c26c86070b06) (w 0x6c24903d2 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,53),(1,65289853472984818926297241),(2,17181663422),(4,77380587633869977577750728),(5,21542969452),(6,2535581000597409308213655619485721),(7,1878056576125411401),(8,563003286044024861),(12,68916741670855888258506900),(13,31435650271095423320268829),(16,1589806406348177440),(17,29015916919841163728584713),(19,13490266265),(20,125907236102308),(22,8560248627436069265541),(23,3088713),(24,65288783422205408773832849),(26,137454121533587),(27,1044959371652825253),(28,11806353092075116109849),(29,209463944945705),(30,70730720768154582065520804),(31,105565935583377),(35,12885368873),(36,54708505406422104226086937),(37,12886278201),(38,999917877820907673),(39,132506520559789),(41,9335106469518751998149),(45,95119098552466),(46,111225344823623436009480237),(47,25290579566608),(48,77380144857966264442298513),(50,828761848245592211),(51,8449581680389965389972),(53,140752589496472),(55,1062978720246833316),(56,9445818464107210014865),(58,15705301196),(59,33851730937318615227285520),(60,89463204128345290686365721),(61,1134990677303107641),(63,121510733480134),(64,208915598630997),(65,8375637058864568017042),(66,65288783444728355182813332),(67,117110136389781),(71,111225344864159682825560109),(73,16979460159),(76,139103590260905),(78,131956697792617),(81,11274821689),(83,9445818464107209531561),(84,131954817966121),(85,24764194924),(86,990910679573217413),(87,176480005562397),(89,13134568226422340100169),(91,7121204404911619604625),(92,7969822189595405746312),(95,9335119983066211024996),(96,1603343596529229865),(97,1153058959534145740),(100,125907236135081),(101,815249400431583365),(104,959382182840967301),(105,110514073313433),(106,106114550341785),(109,106114751733918),(110,208915598811243),(111,4169292949822187536409),(113,3006759),(114,132506722279496),(117,140754267545822),(124,62126769381408),(126,15532721522146049073188),(127,8707894651364685750405),(128,11806353092076257083421),(130,16978903068),(133,16980074548),(135,564565947767651419570452988041),(136,1085496718383685796),(137,8117540287063797440674),(139,257522055946633322468816977928),(145,8892375604550803497156),(147,122060287451283),(149,33853465088905123471802384),(155,16175087817),(158,1022438076189417653),(159,137453047701667),(162,8892235966570518880409),(163,1053966022360006854),(164,13134568226422339739683),(165,8560320691627646886052),(166,71335183677961896250147016),(167,1126024166354886803),(169,866659581401112380290655043600),(183,70126146975193350909526149),(185,8449581680390569140357),(191,95668787273893),(195,125357748199465),(198,206713085501481),(201,4868352767089857845237123508388004),(203,68726456811576),(204,70125113957525223174881433),(209,131403183644834),(213,37782510914149167978184729),(217,77380144799411771899748512),(218,563007134536212536),(222,89464606297072073175277604),(226,12819243169),(227,131403519107230),(230,8449514108801221181593),(232,131402915176610),(235,140753663516894),(237,8671001163216125796516),(239,940872212958121492495670321182),(241,13134644787616005070889),(250,106114751766686),(251,132503030833310),(253,132503030800542),(254,132504104607902),(259,9445818464105129156753),(262,69218973125745250625945748),(276,1053968221517553861),(302,99517815996548),(333,11806208971939439124497),(338,8449581680390569533588),(351,68916741670855888258367620),(367,12148170884),(380,9445818464106941358256),(411,37782916774043986577195040),(435,732891937394493123879929782280),(440,10201014325),(441,13134563722822712401961),(454,4169432570756753235993),(469,12952371228),(484,220455168622608),(487,121504424329272),(501,9445818464106203160752),(502,864785694038827049),(542,9335137994716478873769),(547,25301065820),(551,208915598762085),(595,1135038513643356337),(661,213858098855952),(665,3481969),(672,129757741654180),(673,69219378967641615043338372),(674,53171269989666801053500821005345693712),(676,3547421),(677,3383611),(680,208915598680149),(681,7859258841836089974932),(684,328798510147510304),(686,3547433),(687,1711436585461522509),(693,1153060609002873052),(699,1139532766214004890),(700,990910679572963476),(705,3547457),(707,2292179711696774761222180664901661),(708,3252551),(709,3252549),(712,3984965149814021595204),(716,3514697),(720,8707908163813708046537),(726,25692182716769659787673620),(727,1126025815018324131),(729,3514709),(732,1445708812404367385),(734,990909029164671124),(735,4612172460518827106333),(737,3514721),(741,3416421),(742,779191460716609589),(743,4612172464368527310916),(748,139104396026052),(752,12550824068),(758,130857454813385),(759,1130524467246309524),(767,16107765865),(775,1441187617638129681),(786,111225344855152482161369129),(807,12987070831177568067609),(809,563003286044246048),(822,208915598680155),(833,96718234970215894076465177),(835,11806353092075854364697),(859,16107995241),(860,4612194980717128228937),(861,1531279404817883209),(862,123706736386205),(864,2056396),(871,3481957),(873,125908847075529),(877,3416445),(879,137455128658145),(880,1715907196317270048),(883,125907571638434),(886,72846340790325854235574436),(889,208915598680093),(893,16175161545),(894,16779190497),(895,130857253019814),(896,3449209),(897,3121521),(900,1445708813008863264),(903,3911115109377417396240),(908,3449189),(912,1715930838636208196),(914,8560320698775009566884),(915,13577871053491303743536),(916,972894630654935187),(920,140754267545790),(922,1153060609606656197),(927,129757943210180),(930,1071984269562937545),(931,12953575568),(936,140754267414718),(937,139104999973054),(940,3449173),(941,563009333223923732),(942,206713085427753),(950,131945757810733),(954,8560320698775009304709),(955,125908377215140),(956,1139531116543770772),(958,25301065836),(959,283758665448800272),(961,37782916796561984714047513),(964,4706086072897311371056559204647076),(965,1153060608667246805),(966,8560320698774203957381),(968,9224362949183414984863),(969,3837174986504583430164),(972,27918139448),(974,1062975421308805284),(976,3984965149811605413924),(977,3984965149811605413933),(980,202868284817500),(981,12987016787981905764384),(985,3837359652233328066589),(986,70124486732196270763475077),(987,990909030103982228),(989,34155991763765506775162905),(990,4612172460518826811417),(991,4169432570756753260569),(994,65289853454972069885542548),(995,534854480019477870189562626149),(996,563012082808430648),(997,68727060865080),(998,12101960385859286540356),(999,120960574890132),(1005,137453047791779),(1006,99517145063570),(1007,1052319159539228631853230006320),(1008,7859263336088862007444),(1009,75566165760667020611002522),(1012,37783101313559911037378585),(1015,139104127590618),(1016,31435797881084508140503048),(1020,130857454346403),(1021,508942496181977129),(1022,1157564204535250996),(1024,132507057733805),(1026,11806208973589243617321),(1027,11806208973589243486233),(1028,16980025372),(1031,12080062489),(1033,132507057823962),(1036,206715165876265),(1037,1711436584656314445),(1041,37782769240638638900453421),(1042,11274756121),(1043,8449599694786998206597),(1044,1715930838636208164),(1046,130307497607341),(1047,137454121820338),(1049,28186746988),(1050,563012082606612516),(1053,207266331238485),(1056,117112149655684),(1058,208915598811181),(1059,4169432588350281588761),(1062,8449599696438547783828)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2354810,get4 s2354810 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2354810 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xabc1ac82c5028d 0x109c24a80c90cee 0x77c14d406d8cfe 0x20406e855f0e1e) (w 0x17d42f585830db6 0x1b431f407d8492 0x194403e84c70852 0x19fc3e5867d001a)) (q (w 0x13e402482870512 0xa143a883b90a02 0x123c284406d8492 0x194c1d884f309f2) (w 0x1b433d810d0702 0x1b626a8285052a 0x14041dc848f09ed 0x2c633f82850103))) (q (q (w 0xf1c16485ed0ced 0x123c3ac85c30662 0x131c30086050832 0x4341c0883b0aa2) (w 0x92403684b70cf6 0xff2058c67f0162 0x131c0b8847f0832 0x19f4006807d0ca2)) (q (w 0xa1c14487cb05ce 0x133c26884b70092 0x36058824900da 0x34024c0010cc1) (w 0x340858680801b 0xe0c066406d8ce6 0x2c60a180de80fb 0x622006c00d0d01)))) (q (q (q (w 0xa2064c41f02a2 0x16b435b82a102da 0x18fc24d81e90f7e 0x152403e40cd81f2) (w 0x1e4c0f785f500be 0x1cc08687b3098e 0x17c04c86b680bf 0x18ac03980cd0ca2)) (q (w 0x43407c863f04f6 0x126c26487530cf6 0x19841438093050a 0x23a006c00d00da) (w 0x924006405f8bbe 0x11ec39f400d8002 0xe840d9406d8e6a 0x23e0d5867a80fb))) (q (q (w 0x7a422d800b052d 0x23e006808e8017 0x17fa049c3270fc5 0x1ae26386fd00d6) (w 0x1f418781c50961 0x376380875c819b 0x3c403e809305cd 0x123424982930d7a)) (q (w 0x2041dc82950dbe 0x3ec37084d88127 0xb9c066807d0896 0x24c26884cf09d2) (w 0x1f61dc800d0102 0x34328800b0cfd 0x2c280807c8017 0x18ac132808f04ee))))) (q (q (q (q (w 0x1c04035400b8d02 0x2c024406b8afa 0x1f600086708017 0xa4a005c8090015) (w 0x119c357408181da 0x1982047c7ef017e 0x2e12480010016 0x1a04049c0af0531)) (q (w 0xa62057c103001a 0x40c00680a500d6 0x1ae00580af0992 0x24e081800d0125) (w 0x2c081800d0531 0x2bc2dc867a815f 0x1ae124806b0016 0x1a04057c4fd0cf5))) (q (q (w 0x92404982990b72 0x2c081800d00d6 0x3638482988017 0x48a035c455066d) (w 0x11b403740938452 0x7a422d878280df 0x33616f84c2817f 0x39e0b18175000d)) (q (w 0x117c1f840ed8eee 0x3ee22f84d881e3 0x4262bd86db0de5 0xdb413081a9019d) (w 0xf243bf85bb0766 0x181c074854b0a92 0x79c37980110bf6 0x6ec1c3810d0ca2)))) (q (q (q (w 0x33e12481090d0e 0x1d742dd85a702a5 0x127403b83c90a56 0x3a42e183c700a2) (w 0x131c37980110c0a 0x1a1c0dd8387021a 0x33c0d382490212 0x322008c387088e)) (q (w 0x1c64060405183ca 0x306000866480ef 0xc8426182150225 0x33e18c84b28193) (w 0x137a089c58b0b55 0xc843e3412388b6 0x1cc2d983328273 0x51e1c584d70c0a))) (q (q (w 0x48a0a9c2ad05cd 0x27c1a74155870e 0xf7c3ce409f8652 0x5662e581e282af) (w 0x63c07081bf0045 0x15742c182970312 0x108c0ac87988047 0x44084810081c3)) (q (w 0x32084c2490023 0x1892006c3b1050a 0xc843db415988b6 0x59e015816e82b7) (w 0x1222010c0210f55 0x106c25140e381c6 0x5c41f081da82d3 0x5de1aa834a82df)))))) (q (q (q (q (q (w 0x1120c1c0010cdd 0x2440ad405780ae 0x6261ef84c2830b 0x208a04fc2c5013d) (w 0x94c0cc418b8716 0xe1ab8002831f 0xc2033c36300cd 0x1dc4194031825a)) (q (w 0x44c182412d88b6 0x8d2089c2e9054e 0x65610a815d049a 0x5740bd84370dd9) (w 0x5060bd814082bb 0x66615883630a85 0x5a20cec2c50825 0xd7c33d416983da))) (q (q (w 0x6a6282867a833f 0x19ea0d5c5070cf5 0xd8433d41ad8736 0x4a6094867a835f) (w 0x19ea092c1250cf5 0x140433d41b1873a 0x6e61cf867a8367 0x19ea0ddc3a10cf5)) (q (w 0xc3c33d41bf8732 0x76e1dc867a8383 0x19ea0eec3bb0cf5 0xc5433d41df8796) (w 0x7ae1e6867a83c7 0x19ea0f7c31b0cf5 0xd6433d41f186ca 0x7e61ad867a83e7)))) (q (q (q (w 0x19ea101c3530cf5 0xe3c33d41318262 0x8661e9867a8413 0x19ea10dc3910cf5) (w 0xed433d421f8726 0x47e08f867a8443 0x19ea08ec11d0cf5 0x4cc33d41198232)) (q (w 0x4be097867a8267 0x19ea111c3dd0cf5 0xf5c33d422587aa 0x8ae1ec867a844f) (w 0xc72116c3db0cf5 0xf0428442398782 0x27e1ae809e8477 0x24a018c2530061))) (q (q (w 0xa542e6409385c2 0x90e0f680de847f 0x89212ac1e30969 0x5da02cc22700b2) (w 0xf7c2d04177858a 0x6fc11242578862 0x1fc0a9425b8382 0x4f403fc2c50df6)) (q (w 0x92c3ae415386aa 0x1960b6806484bf 0x190a075c1db01d5 0x121c2074261884e) (w 0x99610a87da84c7 0x9c60df820905cd 0x322139c45b0ef9 0x6cc0eb40c9827a))))) (q (q (q (q (w 0xc840bb413d83b6 0x44401e41778762 0x44624385ec807b 0x1e220ebc44104a9) (w 0xf7c0b68433039a 0x47c0998044839b 0x9560fb84b0823f 0xd2a01dc03b09b1)) (q (w 0x5c42a0427583b6 0x8ce119819a84fb 0x8b2141c1b909c9 0x12aa143c22705ee) (w 0x15a144c3fb05ea 0x73405e80b90386 0x4c00b825102ce 0xf7c219816d0802))) (q (q (w 0xfcc08984a48027 0x19202bc5330d9e 0x1084059406584a2 0x44e1ab81728167) (w 0x1e8a01ac2170069 0x9b431541c388be 0xa7a145c66104db 0x2f2146c5030262)) (q (w 0x192a14cc03306c6 0xff214dc433085e 0x78c25542a787be 0x67c0f182228553) (w 0xf9c0bd819c833f 0x9fe0d3827e833b 0x476097811d0089 0x4be101832104e9)))) (q (q (q (w 0x2ee01981f10175 0x1fea13ac02b0f69 0x13240c442ab848e 0x32610180c88313) (w 0x672077c0ef06e9 0x98c24f419d8872 0x98e22583f907ee 0xa6604882510531)) (q (w 0xcf2156c16d0eed 0xcfa157c3210406 0x63a04bc2b3012e 0x5f40c8418f82fa) (w 0xdc440786108323 0x1860308238856b 0xaf61e383690789 0x68c0d081c90821))) (q (q (w 0x81610286508393 0xaba004c4c90011 0x116c25042c786ee 0x10a409187030593) (w 0x116c3d481588597 0xc8c17f82e682b3 0x1942152c2a5109a 0x9f4328416182c2)) (q (w 0x61e162818684fb 0x17642b580530011 0x14e031821c8013 0x6ae26481ab01d5) (w 0xaaa10ec2790ca1 0x1dc02f4279850a 0x5d4218878c80bf 0x9de13b865080ef))))))) (q (q (q (q (q (q (w 0x1942135c26b0ca1 0xe1c0cb42ab82e2 0xb3e21a85ec859b 0x194216ac1b301d5) (w 0x11c41444207840e 0x24407387c48513 0x3440cc40e7849e 0xa9420140d1897a)) (q (w 0x24415880d102de 0xb400340d182e2 0x27c1628439033a 0x10c08d8084805b) (w 0x8fc328404384a6 0x20e25f80828237 0xd9a0b7c31f0459 0x91c0704171803e))) (q (q (w 0x666134865081c3 0x19420b2c1650ca1 0x11f432842018402 0x94e23c8650847f) (w 0xa02134c4690ca1 0x11fc3284281834e 0x6960d381a4854b 0x8420d0c1a70341)) (q (w 0x7fc3284211834e 0xb5e0d3848083ff 0x194216dc1a70909 0x69c24141b7836e) (w 0x7de0fb865085bb 0x19420d1c1a70345 0x69c1f641f583ea 0x64e0d3819285c3)))) (q (q (q (w 0x1942172c82d0ca1 0x52c32842e99002 0x16e02d86508297 0x194204cc0990ca1) (w 0x1bc3284145828a 0x29e053865080df 0x1942027c04f0ca1 0x95432840ff81fe)) (q (w 0x69e0d381c884ab 0x19420e4c2750ca1 0xb941fe40d181a2 0x1ae0f6806a84eb) (w 0x19e4175c00b0c25 0x100a177c67505db 0x47211fc2ab047e 0x70412a42f183a6))) (q (q (w 0x23401580bc8383 0x67404f800685e7 0xbd618182d2833b 0xd8c048872901cd) (w 0x8542d740e78562 0x16643e6826285f7 0xa842f885330be6 0x524071817884c7)) (q (w 0x172c02881bd06e6 0x5442fa85eb0aba 0x38e263805188ae 0x52613d838d0c55) (w 0x9aa0bcc2770c55 0x6f62f586db108a 0x18aa13bc30302b1 0x22c31541b18362))))) (q (q (q (q (w 0x496092862a8117 0x20ba13dc1fd0519 0xbec003430589a6 0x3ea183c17305f7) (w 0x254315430b8db6 0x7841708694812b 0x1904005864485c3 0xc3e000863c861b)) (q (w 0x21608e81f90109 0x19c2188c4910961 0xc8404b43138f96 0x18aa04bc677000e) (w 0x204c3594315872e 0x58c392408f811e 0x184255431787c6 0x6cc008817880c3))) (q (q (w 0x10dc0e440118492 0x20c16741c98402 0x6643154083813e 0x66611e8660813f) (w 0x24a11ec2fd05b9 0xb9407f409385c6 0x19d207fc00b0cf2 0xfa404742e38492)) (q (w 0x1de1ef8076811f 0xbca172c1ab0cfd 0x92c03c42f384a2 0x1fe1aa807e80f3) (w 0x9d20e6c2510399 0xd8c068416182c2 0x9d6211863e81a3 0x2fa17ac42705e9)))) (q (q (q (w 0x79416540bf8492 0x226044862a8597 0x18aa18cc3a90c55 0x36431541218242) (w 0x35e06b862a81b3 0x18aa08ac1150c55 0x6ec315421f843e 0x4a6094862a8377)) (q (w 0x31208cc1190c55 0x31c09a40c5818e 0xa060638280826b 0x12ca063c0c704fd) (w 0x9a412a427f886e 0x4a410f822a84d3 0x16408c8044843f 0x125c277431b844e))) (q (q (w 0xc960ed84ee863b 0x22c0ad4329892a 0x56e21a82a88117 0xc8410181db0699) (w 0x33e21a80ce8553 0x10bc036848b00c1 0x6ac264800908de 0x18607a80ee8013)) (q (w 0x184a077c26f0091 0x1ec34b40f5904a 0xcae171861280f7 0x8360d780910419) (w 0x1642146c24f0519 0x1aa4210832f8546 0x19e2198c6a10d62 0x40c0d8432f865e)))))) (q (q (q (q (q (w 0xbfc36083248667 0xca217fc48f0366 0x4f41734329899e 0x188a0dfc1bf0412) (w 0x19340fc815100f2 0x7142ab8437045a 0xfac00784ab03aa 0x134426782e705ee)) (q (w 0x1a840ed832509ee 0xbfc1bb81b302b6 0x123c0d581bf0d52 0x1e60ed822c801f) (w 0xbfc11684ed0961 0x2540d887ce82b7 0xa5c0d5876c837f 0x63c06a41c58202))) (q (q (w 0xbde05184c6831f 0xcd6247850309e1 0xa9e153832905b9 0x9417a802f04bd) (w 0x13c42228074805f 0x15da03ac4bb09e6 0xb9c1de8791018a 0x31626084bb08ce)) (q (w 0x3dc14981cf082d 0xb5c22284ef068a 0x8744048075018a 0x84c25d84bf09ca) (w 0xae426080ad104e 0x2c33c80870b7a 0x85410b8007052a 0x3ec33e40758092)))) (q (q (q (w 0x92426385eb0db6 0x19f42108676818b 0x209c34080c5039f 0x19e404385bd0566) (w 0x85410b80070016 0x80a062c0750092 0x5e400586790212 0x19e400384c1015a)) (q (w 0x31410b82150016 0x1d603a86810092 0x87404e88470cfd 0xacc41380af09f6) (w 0x85c00380870b7a 0x2c33c8049042a 0x8ec101409d80ea 0x4434040c5852a))) (q (q (w 0x4407d86808023 0x17ac36d809d018a 0x13040568075098e 0x19e410a8217000e) (w 0x19f402482490016 0x21c10b8007104e 0x12410a800b0cf2 0x16f41598827039e)) (q (w 0x85410b8007010e 0x4600586790092 0x13c203ac2130501 0x12ec0d081a30396) (w 0x1a0204ec2150426 0x2b62bd86db09b6 0x2c33c810d0665 0x19dc1aa8096818b))))) (q (q (q (q (w 0x1a0433e81970842 0x85c1bb8249012f 0x2c33c8049042a 0x3ee024821d0022) (w 0xc5410481090d01 0x3ec15d80ff047e 0x85c0038011097e 0x2c33c8049042a)) (q (w 0xc54409867e81f7 0x12fc15d840300ea 0x85410b800702ea 0x4406287bf052a) (w 0xaec200841901f6 0x5d425f800b0cf2 0x12410a8217000e 0x1d41ca87ee80eb))) (q (q (w 0x12fc15d81750806 0x85c003800b0cf2 0x1d60088049042a 0x1114278800d09dd) (w 0x361bb84bb09c2 0x171c2c186830cfd 0x13ec27c83b10786 0x11240d0809d0396)) (q (w 0xe54173800d092a 0x12ec25f81ad074a 0x8541bb82490426 0x31400586790092) (w 0x1d404b80fb0022 0x854124801106ee 0x2c33c8049042e 0x7e40ee804c801b)))) (q (q (q (w 0x1d1c36083348023 0x4c4281822c809b 0x1e60fc807880eb 0x1e4c0cb8069058d) (w 0x4bc15481870136 0x1140fb831080d3 0xbcc06b8578812f 0xbe40f7804c8137)) (q (w 0x12c204ec48f0966 0x9ea062c22b05fe 0x3ee28184f703ba 0x27207fc15b0445) (w 0x82c21b809d8352 0x61e17f822482b7 0x10d406782f90099 0x8c14e40cf8a06))) (q (q (w 0x5e402440238b06 0xb9c24582548343 0x77411081bb05fe 0x6cc0f1822d0446) (w 0x8c2e980f08347 0x9d431f815103c2 0x29433e86750342 0x3c624a84488047)) (q (w 0xc94180848702d1 0x19c20b4c1db045a 0x8c08281cb82f2 0x14417b41cf8002) (w 0x1acc33e842300be 0x1460e780230d2e 0x12202fc8090181 0x14602880c19012)))))))) (q (q (q (q (q (q (q (w 0x7e40d981db044d 0x49433e8051001e 0xc3a007c1cf0046 0x8c007864d1012) (w 0x40bc8664801f 0x14619682ee8047 0x108c0c184550075 0xee33e802302f2)) (q (w 0x41401d80010395 0xb44160812e8077 0x25a097c423004a 0x67c0f181190252) (w 0x1174095812f0cce 0x136440288070896 0x166404f860f0cc6 0x17ac2f985830db6))) (q (q (w 0x430888190bea 0x14433c81b10846 0x1f40d9849b0cfa 0x8c082803b02f2) (w 0x38c1644023801e 0x108c0a880fd0bbe 0xc2201dc2e10d2a 0x5c416985890b56)) (q (w 0xe242ae85990586 0xcbc2e985d10fe2 0x54401282a307e6 0x1d12028c45f0846) (w 0x1a3421a81f303b6 0x126c33c848f00a2 0x1f604a82ae80a3 0x1440d880010cca)))) (q (q (q (w 0x19f401186170076 0x17c34b403b801e 0x90c333403b8076 0x54403e80010306) (w 0x14600586790362 0x19e402881bf0091 0x19f401186130016 0x19c2028c03b001e)) (q (w 0x6c402881ab00fa 0x184c000800b0cf2 0x19f4011803b01c2 0x6c403e4023801e) (w 0x1834000830d0c7a 0x11c007c00f0046 0x8c05186408047 0xbc4279400f801e))) (q (q (w 0x13240ed8325044e 0x122c1924023815e 0x16409a403b899e 0x13441048061044e) (w 0x80c12d803b05ce 0x1460ed82a90642 0x17e1c58423032d 0x18633e8679001e)) (q (w 0x4742bf853302d1 0x13cc14281d3052e 0x7e434084c909de 0x25e33e81ed03b6) (w 0x702071c4d301d5 0xd3417482e70142 0x76c19284b909a2 0x123c140803b03f2))))) (q (q (q (q (w 0x25c172867f01c6 0xee33a800f00c2 0x2bc33e805f0d01 0x91c33c800f0076) (w 0x19e400586130cea 0x108c09c403b8cea 0x9c40c2405f88aa 0x6bc02f867f027a)) (q (w 0xec33e80490122 0x1a040d6818480bf 0x17e01d805f0092 0x1a2028c1b300a1) (w 0x17c12386130206 0x18600786750076 0x9400e80570afd 0x54408b829d003e))) (q (q (w 0x7622b841f03c2 0x1a0200fc21d0d01 0x184c081801d05ca 0x7c33e832d048e) (w 0x17c030803b0092 0x3e31f800f0cea 0x1d6a00ec48f014d 0x2ea00fc38b00e6)) (q (w 0x74c040829301e6 0x960ed832509e6 0x66c1798011038d 0x10e40ce82c50e8a) (w 0x460ed803303e2 0x74c040803f02dd 0x8c19284f30372 0x2bc26481db03f2)))) (q (q (q (w 0x126427b40238356 0x4940f881a28077 0x46128801080af 0x16c02fc6770092) (w 0x1860ed81f9024e 0x1840d0838b065d 0x18633c841b08aa 0x15e33f80570ced)) (q (w 0x1a60f1818703ad 0x89c0cc8421079d 0x7e4092817900ae 0x112c00e405783b6) (w 0xe2c33b8421065e 0x19fc100806900ae 0x7e40ed867900c2 0x16c059805e803b))) (q (q (w 0xe2c26f86010e32 0x6cc33f84550342 0x7e40938679003a 0x3c33a868103b6) (w 0x19e400586130cfa 0x123c13f401d8cea 0xa8c39084d880af 0x4202dc45f0842)) (q (w 0x76c09386770fba 0x16c007804903f2 0x7433c86810cfa 0x92008c67505da) (w 0x42c330802304a2 0x184c05784c90002 0x4433a86790016 0x133c18e400b801e)))))) (q (q (q (q (q (w 0x9c408e821903be 0x1f84087833d017a 0x6bc00782510122 0x3e30980490016) (w 0x122008c1790cc1 0x7600581b100fa 0x1f2a011c0510cfd 0x7405280230492)) (q (w 0x19d4007867d0016 0x874024400f8d02 0x6b40648048803b 0x2c00780238992) (w 0x17ba007c3ab0017 0x2440d784cf04e2 0x1d1c0f780fe804b 0xa440fe81310352))) (q (q (w 0x2c135804880a3 0x19e40c5867680bf 0x19fa030c1af03e2 0x9b40308051106a) (w 0x544211800b0092 0x1e82028c67d00be 0x544211845f0482 0x17c005828b0cfa)) (q (w 0x774254807480d3 0x93c146827b01f6 0x4330867f00c2 0x108c0288069025a) (w 0x18fc005805f0cfa 0x1f22028c6810c26 0x144125867d0846 0x81c13482e680bf)))) (q (q (q (w 0x1860f7822109da 0x7bc030848f0189 0x1d1c0fa81330cfe 0x18600581a90522) (w 0x1a614f826b04b1 0x954134825305cd 0x47c0f5867f0922 0x77411081f500d2)) (q (w 0x19fa039c0a50352 0x126408f8069040a 0x6a4030807309ee 0x14402f80a50016) (w 0x2c135830e80a3 0x7f4062405180a2 0x76c33f81ef091e 0x6a414887470266))) (q (q (w 0x4b433f405f825a 0x76c27b848f0cfa 0x19f4005805f0352 0x146340863f00a2) (w 0x12202fc11b0cf1 0x36418d4061849a 0xc4a034c1f9010a 0x9b403482b50386)) (q (w 0xb9a034c41b00c2 0x8ac10f848b0376 0x1a433f81ef018a 0xa3c0d4867d001e) (w 0x4cc028829101b6 0x3e0ed800b0e8e 0x127c24386c109dd 0xc0426f86030a66))))) (q (q (q (q (w 0x164143822d06ee 0xad402f831280b3 0x9ac02c81f90406 0x19f433f841b08aa) (w 0x2c3a381330352 0x2c028815b03b6 0x7c0c5861880bf 0x7e40f982030cf2)) (q (w 0x4cc0d4841b00b2 0x117c0ed800b0e8e 0x3e007805f0cfa 0x3c02cc15b0cfd) (w 0xb22007c0510016 0x77427b84870156 0xa7c0ea81ff01b6 0x3c028800b0352))) (q (q (w 0x17e33e84550836 0x17c08f81db0075 0x14400581a900c2 0x1440058059001e) (w 0x3bc005400f8d02 0x1bcc0bc400b801e 0x19e421181b4801f 0x19f4005863f0d02)) (q (w 0x5e201dc6750146 0x154a028c67d01c2 0x19dc0c2832100fe 0x180433f8701031a) (w 0xe1c08384db00d6 0x244005867d00a2 0x12433a803b008e 0xee31f86810c26)))) (q (q (q (w 0x19b4227881b0a89 0x404f86630c1e 0x17ac36d858301c2 0x91421184c70bea) (w 0x2c33e80e102f2 0x2a028c03b0cea 0xec33a80510212 0x108c00d403b8d02)) (q (w 0xee01d863e80a3 0xc640454059803a 0xee060803a80bf 0x16401d80a300a1) (w 0x18fc005867d0cea 0x10e41ae82d88077 0x19dc18082c50066 0x14622a86b90b7e))) (q (q (w 0x19e404883570271 0x4330817900a2 0x19f4309841b08aa 0x14633a800b0076) (w 0x19da02cc0d30ced 0x1a63098061828a 0x3a035c2cd02f1 0xe0435d87590c02)) (q (w 0x3c030832a801f 0x1ac2108068801f 0x19fc33c8049001e 0x1a61c384de801f) (w 0xb7a035c2cd0341 0x59404882350392 0x1ac11b81990656 0x1982007c00f0cfe))))))) (q (q (q (q (q (q (w 0x108433f800100c2 0x19f4028800f0c26 0x1a0433a803b0016 0x40848010801f) (w 0x1a0433a800b001e 0x48408a8044801f 0x3e00e800e8023 0xd5c001809b057d)) (q (w 0xa8402c40038112 0x16c1c080458b9e 0x1a0433c841b08ae 0xe3f0800280a3) (w 0xcf202cc08904a2 0x18614c836301ae 0x22412887e100b2 0xec000866100a2))) (q (q (w 0x146005800f0cfa 0x188a02cc0bf0c25 0x14433a8059108e 0x19f4007800b0836) (w 0x166247808280a3 0x19e2035c05b0cee 0x224128806b0006 0x3c028867f0092)) (q (w 0x1f84030803b0cfa 0x944044806b0cf2 0x3c028867f0092 0xe340803b0cfa) (w 0xd541678153067d 0xcac26340618642 0x19dc210830b0bd6 0x254247806080d7)))) (q (q (q (w 0x1a04024806b05da 0x14433f86750006 0xe060800f0cfa 0x182028c2490c25) (w 0x110424787f9010e 0x19fa030c2eb0cf2 0x117c340405980b2 0xec02c804880d7)) (q (w 0x12401d867f00c2 0x164415080d280b3 0x18620d84570706 0x19f4030802d0cf1) (w 0x164001800f0016 0x106c3dd86130076 0x19f4001800f00b2 0xfc11c402d8016))) (q (q (w 0x3dc0fd805705f2 0x123c39884ef04ce 0x16626484fb086e 0x164198805b0ced) (w 0xec0078049005a 0x2c1c1832d0cfa 0xd5c3e3405b8006 0x1f8433b86810842)) (q (w 0x94402d86790122 0xec024802d00b2 0x164035867d0016 0x19f4024800f0076) (w 0xf1202cc02d0016 0x160402b85c30602 0xec407b81c503f6 0x123c39884ef050a))))) (q (q (q (q (w 0x2c0018107001e 0x16402884fb0992 0x1862028c03b0cfe 0x1a0202dc6a10212) (w 0x131c2f586db00d2 0x1c3a030c32b0842 0xc041e282bd01d2 0x160c2e184af0202)) (q (w 0x17cc0ea81d903ce 0x1ec26387b30bea 0x112c230845f08a2 0x108421b848f00c2) (w 0x19fc02c805100b6 0x3c083803b0cfa 0x146016800b0006 0x1eac3f083770f6d))) (q (q (w 0x179433c85c30122 0x94433b805d0b0e 0x7a420d8457020e 0x14420d87bb0c26) (w 0x2c33e8049005a 0x19d4001800f0076 0xc41a384ee8007 0x33c11c86c1016e)) (q (w 0x123c105805705f2 0xc0058503086e 0x2e406d818e801f 0x1241378002805b) (w 0xee13680488063 0x8cc00740518006 0xbe4259804d00aa 0x140c24784370416)))) (q (q (q (w 0x3e0248003049a 0x672022c6b90089 0xb405e4057811a 0x15c1ae80330872) (w 0x64406a402d849a 0x43c02180bd01b6 0x2443f083570032 0xe1c022802d0cf2)) (q (w 0x19fc35b84570d02 0x19f4018800b001e 0x1440018049049a 0x5ac01a8006801f) (w 0x1b0402a83e50336 0xbe425982db009a 0x123c21b820b095a 0xc126850302ba))) (q (q (w 0x7c30940198092 0x19e40bb864e803f 0x1fa433b402d8c26 0x170c00f802d0c26) (w 0x3c34081550c0a 0x19fc22b80510016 0x18fc33e80310032 0xc0778680801f)) (q (w 0xa441df84f68033 0x123c28180cf03fa 0xe1c41484da803f 0x544024800304da) (w 0x19f422f800f0846 0xa005c00b0032 0xe005804904d6 0x8aa005c24b0c25)))))) (q (q (q (q (q (w 0xc043de400f863e 0x1c404e84b30896 0x123c281804d041e 0xf7c14d80930516) (w 0x19da00cc0030cfe 0x116c3f4863f055a 0xb6001866104d6 0x5b420082b7054d)) (q (w 0x18fc00183df0866 0xb40d4866104d6 0x6600c849b0516 0x1040bf83bd0079) (w 0x134360841109de 0x10bc049848f0a06 0xc12016c00307be 0xc600183df0426))) (q (q (w 0x19fa019c1b1055d 0x131a01ec181005a 0x198401e8429037a 0x2e00c80a50016) (w 0x20ba00cc0390ce9 0xadc16f80398d82 0x10cc3ba816d0802 0xf631f800307be)) (q (w 0x15641bb86d30ced 0x640f0810d015a 0xf401980030cea 0xbea00cc09502f2) (w 0xb9c2688323029e 0x10cc3ba814b00de 0xce00182ab07be 0x19d408180f90cfd)))) (q (q (q (w 0xc02780330c7e 0xcc01882808067 0x2e00586610032 0xf7c21780930071) (w 0x2c34040198006 0x1940ca80068017 0x2441ef84330eea 0x2a413b40318006)) (q (w 0xe1c31f86770cfe 0xc13580e70516 0x210411784c28067 0x834012817502c6) (w 0x93c018802d0066 0x198400583df0c26 0x97411a402d8006 0x1dd4128816d00ca))) (q (q (w 0xc04883df0866 0x7b43d981788063 0x18fc33f80a30152 0xd418340338cea) (w 0xcc01281af0642 0xc41ef804f01a2 0x1984005802d0c26 0x44c00340258006)) (q (w 0x642608217042a 0x24403340198006 0x9cc0c640338006 0x19d431f86770cfe) (w 0x9401980190062 0x2c330802d0c26 0xac4001400b8d02 0x960b680028033))))) (q (q (q (q (w 0xa016c4030005 0xa94001403188f6 0xd60b180028067 0xa01cc1750005) (w 0x1004001403d82be 0x10e23580028083 0xa022c4650005 0x1f7c001404d8eea)) (q (w 0x1463f78002809f 0xa02ac0e50005 0x8a40014057887a 0x16e0b9800280b3) (w 0xa02ec14d0005 0x3b4001406180de 0xa6014800280cf 0xa034c42f0005))) (q (q (w 0x1ddc001406b8dce 0x1c6218800280df 0xa039c5410005 0xf7c001406d80da) (w 0x1ee0ab800280eb 0xa03ec6ff0005 0x59c001407f8866 0x21e0e680028107)) (q (w 0xa045c27d0005 0xa24001406580ca 0x4e00980028123 0xa049c2570005) (w 0x1dc00140958312 0x25e0b0800280ef 0xa04cc0990005 0x98c001409b8556)))) (q (q (q (w 0x27e18b8002813b 0xa047c08f0005 0x2400140a3854e 0x2613280068007) (w 0x102052c0a904c1 0x19fa053c07b013a 0x400540a5814a 0x19ba054c4d50017)) (q (w 0x18f43088667005e 0xb6393802c8157 0x18f415081e50606 0x29405586670cde) (w 0x794150802c8157 0x29a016c303005e 0x14a017c07f00ea 0x4ec11880538bc2))) (q (q (w 0xc8c3bc8095002a 0x64049806f011e 0x19fc27d8002811f 0x14a001c0a9011e) (w 0x1de404a80150276 0x24c00c80510646 0x85c033401580de 0x1dc04f8841012a)) (q (w 0xb9a00ac071002a 0x132403a878b01e2 0x2743bc80508033 0x18c03681a70032) (w 0x7a404a87fd0bc2 0xf40278841000e 0x1d403f804d005e 0x2c200cc5f10992))))))))) (q (q (q (q (q (q (w 0x6431e80ab03ca 0x109c26385f10a66 0x1d415a86670606 0x54001849b003a) (w 0xc8c0a780088033 0x1ec014804300b2 0x1d403f804d004a 0xb434640098992)) (q (w 0x17c4299826f0c82 0xa624d80a50292 0x1a32016c26f05c5 0x79404a80df001a) (w 0xd401c863f1082 0x131c13780290286 0x6400480a5005a 0x126c00e8075002a))) (q (q (w 0x8c30980010006 0x74420740018016 0x1f2001c0750826 0x74005400982fa) (w 0x56077800a801b 0xe209813f0005 0x5400685e1018d 0xc8402d84c9105e)) (q (w 0x2c02f807506ae 0xc8402d80cd0002 0x1324000807506ae 0x1d400140018016) (w 0xb1401b80728007 0x1ea005c07500e2 0x28405a400d804a 0x234041802b01b6)))) (q (q (q (w 0x5f40bd80d5000e 0x56000808700ca 0x184a004c4990011 0x9b433c8681028e) (w 0x54020844b0542 0x1fc1268025001a 0x56024800100ea 0x19fc13581110595)) (q (w 0x6603a8071003e 0x17436080450185 0x123c03485030122 0x19fa00ec00100ea) (w 0x10b4135801d04ee 0x18fc1c180190cee 0x5401d86790d02 0x12413780490002))) (q (q (w 0x6600082ee802b 0x2d42538349081d 0x10417e80890022 0xa040db401180ea) (w 0x20c00880cb0426 0x5ec00380130056 0x4128808700ca 0x6403f8025001a)) (q (w 0x4602480150012 0x6d2009c075026d 0x10b40da40198852 0x6433f80130cee) (w 0x433c86810c7e 0x54008804b0022 0x19da009c0c10023 0x41c0f480270042))))) (q (q (q (q (w 0x15c33f82ef0cea 0x19e41c180750132 0x15433f40198002 0x78407c85590832) (w 0x19d431f81070036 0x540098019043a 0x12009c0110092 0x20c10884e3007e)) (q (w 0x10c0bd800705ce 0x240c980650062 0x1fc02b8025001a 0x8dc13380750132) (w 0x5400980490656 0x4c023863f0022 0x8f40204005802a 0x17b40058035092a))) (q (q (w 0x2e038807500d6 0x1c416283270005 0x6cc04886c08007 0x1a416a8075091e) (w 0x6a4051826a8023 0x9402082fd0022 0xbbc006807f00ea 0x4e00080050092)) (q (w 0x5ec00380170109 0x4c128808700ca 0x1fc01280090082 0x124002800100ea) (w 0xb9c268814e8027 0x26c0308077000e 0x22c019807100ea 0x2c05284c6802b)))) (q (q (q (w 0x5e09186010e02 0x19e4136838b04d6 0x3d400080110cfe 0x4024800505de) (w 0xc0403c40198026 0x10a4136838b02b2 0x4c413586790c7e 0x4008867f0352)) (q (w 0x4c00581788037 0x2e02480050022 0x11c26c80dd0c01 0x5e422d863f0cee) (w 0x19fc00980190036 0x2c02480050022 0x25c26880028017 0x4c03a8071002a))) (q (q (w 0xe2c0cb40038092 0x19e40088003014a 0x6c025800b0002 0x4c00280490032) (w 0x2c1c5804b002e 0x4c00c801b0cf2 0x12400280110cfe 0xa0a000c6810002)) (q (w 0x502001c4c90062 0x2e0128075042a 0x46264814f00a1 0x13cc01f8081001d) (w 0x1dc173821b0442 0x6940058011000e 0x10c057800904ce 0x1d404c800d0062)))))) (q (w 0x12413781ab0992 0xca2003c0050002 0x9e431f4009815e 0xb94264822109e6) (w 0x2433a82e7015e 0x9bc00380af0006 0x280010092 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h44 h59 h60 h64 h91 h94 h107 h122
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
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
  have u27 := (R u60 (R u59 (R u57 Z3003 57) 59) 60)
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3905 u27 27) u91 91)
  have u67 := (R (R Z3906 u27 27) u91 91)
  have u33 := (R (R Z4036 u27 27) u91 91)
  have u97 := (R (R Z4037 u27 27) u91 91)
  have u39 := (R (R Z4039 u27 27) u91 91)
  have u103 := (R (R Z4040 u27 27) u91 91)
  have u115 := (R (R (R Z4045 u27 27) u51 51) u91 91)
  have u127 := (R (R (R Z4049 u27 27) u63 63) u91 91)
  have good : Claims4 f s2354810 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1221,(R Z2591 u122 122),Z3876⟩,⟨Z469,(R u94 Z1550 94),Z2802,(R (R Z4048 u27 27) u91 91)⟩,⟨Z768,Z2011,(R u127 Z3298 127),Z768⟩,⟨Z970,Z2341,Z3618,Z970⟩⟩,⟨⟨Z159,Z1302,(R u60 Z2661 60),Z3956⟩,⟨(R u107 Z526 107),Z1712,(R Z2881 u64 64),Z4112⟩,⟨Z795,(R u121 (R u107 Z2093 107) 121),Z3351,Z795⟩,⟨(R Z1070 u69 69),Z2370,Z3663,(R Z1070 u69 69)⟩⟩,⟨⟨(R u71 Z321 71),(R u60 Z1409 60),Z2692,Z3984⟩,⟨(R Z621 u5 5),Z1765,(R u121 Z2944 121),(R Z621 u5 5)⟩,⟨Z859,(R Z2168 u122 122),Z3439,Z859⟩,⟨(R u7 Z1148 7),Z2435,Z3760,(R u7 Z1148 7)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z1472 u25 25) u30 30) u61 61),Z2772,(R (R Z4017 u27 27) u91 91)⟩,⟨(R u7 Z713 7),(R u101 Z1891 101),Z3198,(R u7 Z713 7)⟩,⟨Z897,Z2262,Z3534,Z897⟩,⟨Z1193,(R u121 Z2519 121),Z3829,Z1193⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1225,(R u115 Z2624 115),Z3881⟩,⟨Z478,Z1556,(R (R (R Z2832 u39 39) u51 51) u63 63),Z4059⟩,⟨Z775,(R Z2035 u39 39),(R Z3316 u124 124),Z775⟩,⟨Z992,Z2346,Z3633,Z992⟩⟩,⟨⟨(R Z164 u3 3),(R (R Z1312 u25 25) u58 58),(R u60 Z2665 60),Z3962⟩,⟨Z567,(R Z1735 u33 33),Z2895,Z4138⟩,⟨Z799,(R u121 (R u107 Z2106 107) 121),Z3380,Z799⟩,⟨Z1079,Z2374,Z3690,Z1079⟩⟩,⟨⟨(R u7 Z340 7),(R u60 Z1413 60),Z2748,Z3993⟩,⟨Z653,Z1830,(R u127 (R u121 Z3132 121) 127),Z653⟩,⟨Z868,(R u107 Z2205 107),Z3458,Z868⟩,⟨(R u71 Z1167 71),Z2462,Z3775,(R u71 Z1167 71)⟩⟩,⟨⟨Z440,(R u94 Z1534 94),Z2783,Z4025⟩,⟨(R u7 Z725 7),(R u37 Z1906 37),(R u127 Z3252 127),(R u7 Z725 7)⟩,⟨Z903,(R u37 Z2278 37),Z3564,Z903⟩,⟨Z1197,Z2541,Z3858,Z1197⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1232,(R (R u115 Z2642 115) u123 123),Z3942⟩,⟨Z482,(R u127 Z1589 127),(R u115 Z2839 115),Z4072⟩,⟨Z780,Z2052,Z3322,Z780⟩,⟨Z1017,Z2358,Z3645,Z1017⟩⟩,⟨⟨Z184,Z1322,(R u115 Z2676 115),Z3968⟩,⟨(R Z572 u44 44),Z1752,Z2909,Z4156⟩,⟨Z803,(R (R (R Z2138 u41 41) u44 44) u58 58),Z3386,Z803⟩,⟨(R Z1100 u30 30),Z2382,Z3712,(R Z1100 u30 30)⟩⟩,⟨⟨(R u7 Z344 7),Z1434,Z2760,(R (R Z4000 u27 27) u91 91)⟩,⟨(R Z678 u30 30),(R Z1843 u44 44),(R u127 (R u121 Z3143 121) 127),(R Z678 u30 30)⟩,⟨Z877,(R (R u107 Z2221 107) u123 123),Z3475,Z877⟩,⟨(R u71 Z1174 71),Z2476,Z3782,(R u71 Z1174 71)⟩⟩,⟨⟨Z452,(R u94 Z1540 94),Z2791,Z4032⟩,⟨(R u71 Z745 71),(R u37 Z1913 37),(R u127 (R Z3259 u123 123) 127),(R u71 Z745 71)⟩,⟨Z908,(R u101 Z2304 101),Z3570,Z908⟩,⟨Z1205,(R (R Z2563 u49 49) u58 58),Z3862,Z1205⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u121 Z1279 121),Z2647,Z3948⟩,⟨Z487,(R (R Z1629 u30 30) u64 64),(R u127 (R u115 Z2850 115) 127),Z4105⟩,⟨Z788,Z2056,Z3333,Z788⟩,⟨Z1021,Z2366,Z3656,Z1021⟩⟩,⟨⟨(R Z269 u5 5),Z1405,(R u115 Z2683 115),Z3976⟩,⟨Z596,Z1756,(R u121 Z2940 121),Z596⟩,⟨(R u65 Z840 65),(R (R Z2143 u44 44) u58 58),Z3427,(R u65 Z840 65)⟩,⟨(R u7 Z1135 7),(R u127 (R u107 Z2414 107) 127),Z3742,(R u7 Z1135 7)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z1444 u91 91) u124 124),Z2767,Z4010⟩,⟨(R u94 Z697 94),Z1869,(R (R (R (R Z3180 u30 30) u58 58) u61 61) u64 64),(R u94 Z697 94)⟩,⟨Z884,(R u107 Z2254 107),Z3510,Z884⟩,⟨Z1184,Z2485,Z3824,Z1184⟩⟩,⟨⟨Z456,(R u94 Z1544 94),Z2795,(R (R Z4041 u27 27) u91 91)⟩,⟨Z754,(R u101 Z1934 101),(R u127 (R Z3263 u123 123) 127),Z754⟩,⟨(R (R (R Z943 u3 3) u27 27) u51 51),Z2332,Z3614,(R (R (R Z943 u3 3) u27 27) u51 51)⟩,⟨Z1213,Z2579,Z3868,Z1213⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1222,(R Z2592 u122 122),Z3877⟩,⟨Z470,(R u94 Z1551 94),Z2803,Z4050⟩,⟨Z770,Z2028,(R u127 Z3299 127),Z770⟩,⟨Z983,Z2342,Z3619,Z983⟩⟩,⟨⟨Z160,(R (R Z1309 u25 25) u30 30),(R u60 Z2662 60),Z3958⟩,⟨(R (R Z540 u67 67) u91 91),Z1726,(R Z2884 u64 64),Z4133⟩,⟨Z796,(R u121 Z2096 121),Z3359,Z796⟩,⟨(R Z1072 u69 69),Z2371,Z3665,(R Z1072 u69 69)⟩⟩,⟨⟨(R u71 Z330 71),(R u60 Z1410 60),(R u37 Z2710 37),Z3987⟩,⟨Z632,(R (R (R (R (R Z1791 u3 3) u33 33) u39 39) u43 43) u51 51),(R (R (R u121 Z2945 121) u122 122) u123 123),Z632⟩,⟨Z864,(R Z2169 u122 122),Z3443,Z864⟩,⟨(R u71 Z1161 71),(R (R Z2458 u44 44) u64 64),Z3762,(R u71 Z1161 71)⟩⟩,⟨⟨(R u65 Z421 65),(R u94 Z1474 94),Z2778,Z4018⟩,⟨(R u7 Z716 7),(R u101 Z1892 101),(R u94 Z3199 94),(R u7 Z716 7)⟩,⟨Z899,Z2264,Z3545,Z899⟩,⟨Z1194,(R u121 Z2523 121),Z3830,Z1194⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1226,(R u115 Z2630 115),Z3939⟩,⟨Z479,(R (R Z1579 u27 27) u63 63),(R u115 Z2833 115),Z4061⟩,⟨Z776,Z2048,Z3318,Z776⟩,⟨Z994,Z2348,Z3635,Z994⟩⟩,⟨⟨Z181,(R (R (R Z1313 u25 25) u30 30) u58 58),Z2666,(R (R Z3963 u27 27) u91 91)⟩,⟨(R Z569 u44 44),(R Z1737 u33 33),Z2906,Z4147⟩,⟨Z800,(R u121 Z2109 121),Z3382,Z800⟩,⟨Z1083,Z2376,Z3691,Z1083⟩⟩,⟨⟨(R u7 Z341 7),(R u60 Z1414 60),Z2753,Z3995⟩,⟨Z659,Z1834,(R u121 Z3136 121),Z659⟩,⟨Z873,(R (R u107 Z2217 107) u123 123),Z3469,Z873⟩,⟨(R u71 Z1169 71),Z2465,Z3776,(R u71 Z1169 71)⟩⟩,⟨⟨Z443,(R u94 Z1537 94),Z2784,Z4027⟩,⟨(R u71 Z736 71),(R u37 Z1910 37),(R u127 Z3253 127),(R u71 Z736 71)⟩,⟨Z904,(R u37 Z2285 37),Z3566,Z904⟩,⟨Z1199,Z2557,Z3859,Z1199⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u121 Z1268 121),(R (R u115 Z2644 115) u123 123),(R (R Z3943 u27 27) u91 91)⟩,⟨Z484,(R Z1600 u91 91),(R u127 Z2841 127),Z4073⟩,⟨Z782,Z2053,Z3327,Z782⟩,⟨Z1018,Z2359,Z3651,Z1018⟩⟩,⟨⟨Z187,(R u94 Z1331 94),(R u115 Z2677 115),Z3971⟩,⟨Z574,Z1753,Z2910,Z4163⟩,⟨Z804,(R (R Z2139 u41 41) u44 44),Z3388,Z804⟩,⟨(R Z1102 u30 30),(R (R (R Z2408 u39 39) u43 43) u63 63),Z3713,(R Z1102 u30 30)⟩⟩,⟨⟨(R u71 Z366 71),Z1437,Z2762,Z4001⟩,⟨(R u94 Z688 94),(R Z1844 u44 44),(R u127 (R u121 Z3144 121) 127),(R u94 Z688 94)⟩,⟨Z878,(R u107 Z2250 107),Z3501,Z878⟩,⟨(R u71 Z1175 71),Z2477,Z3783,(R u71 Z1175 71)⟩⟩,⟨⟨Z453,(R u94 Z1541 94),Z2792,(R (R Z4034 u27 27) u91 91)⟩,⟨(R u71 Z748 71),(R u37 Z1915 37),(R u127 (R Z3260 u123 123) 127),(R u71 Z748 71)⟩,⟨Z909,(R u101 Z2307 101),Z3589,Z909⟩,⟨Z1206,(R Z2564 u49 49),Z3863,Z1206⟩⟩⟩,⟨⟨⟨Z141,(R u121 Z1280 121),(R u60 Z2658 60),Z3951⟩,⟨Z493,(R Z1631 u64 64),Z2859,Z4107⟩,⟨Z790,Z2057,Z3335,Z790⟩,⟨Z1022,Z2367,Z3658,Z1022⟩⟩,⟨⟨(R Z270 u5 5),Z1406,Z2685,Z3978⟩,⟨Z597,Z1758,(R u121 Z2941 121),Z597⟩,⟨(R u65 Z845 65),(R Z2164 u122 122),Z3433,(R u65 Z845 65)⟩,⟨(R u7 Z1137 7),(R u127 Z2418 127),Z3754,(R u7 Z1137 7)⟩⟩,⟨⟨(R u71 Z370 71),Z1447,Z2768,Z4011⟩,⟨(R u94 Z698 94),(R u37 Z1875 37),(R (R (R (R Z3181 u30 30) u58 58) u61 61) u64 64),(R u94 Z698 94)⟩,⟨Z891,(R u107 Z2256 107),Z3512,Z891⟩,⟨Z1187,Z2486,Z3825,Z1187⟩⟩,⟨⟨Z459,(R u94 Z1545 94),Z2796,(R (R Z4043 u27 27) u91 91)⟩,⟨Z758,(R u101 Z1936 101),(R u127 Z3292 127),Z758⟩,⟨(R u115 Z947 115),Z2335,Z3615,(R u115 Z947 115)⟩,⟨Z1215,(R Z2588 u122 122),Z3873,Z1215⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1223,(R Z2593 u122 122),Z3878⟩,⟨Z473,Z1553,Z2804,Z4056⟩,⟨Z771,(R Z2033 u39 39),(R u127 Z3300 127),Z771⟩,⟨Z986,Z2343,Z3620,Z986⟩⟩,⟨⟨Z161,(R (R (R Z1310 u25 25) u30 30) u58 58),Z2663,Z3960⟩,⟨Z546,Z1728,(R Z2885 u64 64),Z4134⟩,⟨Z797,(R u121 Z2100 121),Z3372,Z797⟩,⟨(R Z1073 u69 69),Z2372,Z3670,(R Z1073 u69 69)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1411,(R u101 Z2729 101),Z3990⟩,⟨(R Z646 u69 69),(R u115 (R u107 Z1799 107) 115),(R u60 (R u59 Z3061 59) 60),(R Z646 u69 69)⟩,⟨Z865,(R u107 Z2201 107),Z3446,Z865⟩,⟨(R u71 Z1163 71),(R (R Z2460 u44 44) u64 64),Z3763,(R u71 Z1163 71)⟩⟩,⟨⟨(R u65 Z427 65),(R u94 Z1532 94),Z2780,Z4019⟩,⟨(R u7 Z719 7),(R u101 Z1901 101),(R Z3205 u122 122),(R u7 Z719 7)⟩,⟨Z901,Z2267,Z3550,Z901⟩,⟨Z1195,(R u121 (R u115 Z2525 115) 121),Z3831,Z1195⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1227,(R u115 Z2636 115),Z3940⟩,⟨Z480,(R u127 Z1583 127),(R u127 Z2834 127),Z4067⟩,⟨Z777,Z2049,Z3319,Z777⟩,⟨Z995,Z2353,Z3641,Z995⟩⟩,⟨⟨Z182,(R (R Z1314 u30 30) u58 58),(R u60 Z2667 60),Z3964⟩,⟨(R Z570 u44 44),Z1749,Z2907,Z4149⟩,⟨Z801,Z2117,Z3384,Z801⟩,⟨(R Z1097 u30 30),Z2378,Z3708,(R Z1097 u30 30)⟩⟩,⟨⟨(R u7 Z342 7),Z1431,Z2755,Z3997⟩,⟨(R Z675 u30 30),(R Z1839 u44 44),(R u121 Z3137 121),(R Z675 u30 30)⟩,⟨Z875,(R (R u107 Z2219 107) u123 123),Z3470,Z875⟩,⟨(R u71 Z1171 71),Z2470,Z3778,(R u71 Z1171 71)⟩⟩,⟨⟨Z444,(R u94 Z1538 94),Z2786,Z4028⟩,⟨(R u71 Z739 71),(R u37 Z1911 37),(R u127 Z3257 127),(R u71 Z739 71)⟩,⟨Z905,(R u37 Z2291 37),Z3568,Z905⟩,⟨Z1200,Z2560,Z3860,Z1200⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u121 Z1270 121),(R (R u115 Z2645 115) u123 123),Z3944⟩,⟨Z485,Z1606,(R u127 (R u115 Z2843 115) 127),Z4075⟩,⟨Z785,Z2054,Z3328,Z785⟩,⟨Z1019,Z2361,Z3653,Z1019⟩⟩,⟨⟨(R Z188 u67 67),(R Z1338 u122 122),(R u115 Z2679 115),Z3973⟩,⟨Z593,Z1754,Z2911,Z593⟩,⟨Z805,(R (R (R Z2140 u41 41) u44 44) u58 58),Z3390,Z805⟩,⟨(R u94 Z1113 94),(R u107 Z2409 107),Z3715,(R u94 Z1113 94)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z1442 u91 91) u124 124),Z2764,Z4002⟩,⟨(R u94 Z690 94),Z1865,Z3158,(R u94 Z690 94)⟩,⟨Z879,(R u107 Z2251 107),Z3506,Z879⟩,⟨Z1182,Z2482,Z3810,Z1182⟩⟩,⟨⟨Z454,(R u94 Z1542 94),Z2793,(R (R Z4035 u27 27) u91 91)⟩,⟨(R u71 Z749 71),(R u101 Z1932 101),(R u127 Z3261 127),(R u71 Z749 71)⟩,⟨Z910,Z2325,Z3610,Z910⟩,⟨Z1210,(R (R Z2565 u49 49) u58 58),Z3864,Z1210⟩⟩⟩,⟨⟨⟨Z155,(R Z1282 u91 91),Z2659,Z3953⟩,⟨(R (R (R Z519 u3 3) u27 27) u43 43),(R (R Z1632 u30 30) u64 64),Z2878,Z4108⟩,⟨Z791,(R Z2059 u103 103),Z3337,Z791⟩,⟨Z1028,Z2368,Z3660,Z1028⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u60 Z1407 60),Z2686,Z3981⟩,⟨Z598,(R Z1760 u97 97),(R u121 Z2942 121),Z598⟩,⟨(R u65 Z851 65),(R Z2166 u122 122),Z3434,(R u65 Z851 65)⟩,⟨(R u7 Z1139 7),(R u127 (R u107 Z2420 107) 127),Z3756,(R u7 Z1139 7)⟩⟩,⟨⟨Z386,(R (R (R Z1469 u25 25) u30 30) u61 61),Z2770,Z4013⟩,⟨(R u7 Z707 7),(R u37 Z1885 37),(R (R (R Z3183 u30 30) u58 58) u61 61),(R u7 Z707 7)⟩,⟨Z892,(R u107 Z2258 107),Z3515,Z892⟩,⟨Z1189,Z2487,Z3827,Z1189⟩⟩,⟨⟨Z460,(R u94 Z1546 94),Z2797,(R (R Z4044 u27 27) u91 91)⟩,⟨Z764,(R u101 Z1937 101),(R u127 Z3293 127),Z764⟩,⟨(R u115 Z950 115),Z2336,Z3616,(R u115 Z950 115)⟩,⟨Z1217,(R Z2589 u122 122),Z3874,Z1217⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1224,(R u115 Z2623 115),Z3879⟩,⟨Z476,Z1555,Z2806,Z4058⟩,⟨Z774,(R Z2034 u39 39),Z3304,Z774⟩,⟨Z989,Z2345,Z3632,Z989⟩⟩,⟨⟨(R Z162 u3 3),(R (R (R Z1311 u25 25) u30 30) u58 58),(R u60 Z2664 60),Z3961⟩,⟨Z557,(R Z1734 u33 33),Z2889,Z4136⟩,⟨Z798,(R u121 (R u107 Z2102 107) 121),Z3373,Z798⟩,⟨Z1076,Z2373,Z3689,Z1076⟩⟩,⟨⟨(R u7 Z339 7),(R u60 Z1412 60),(R u101 Z2742 101),Z3992⟩,⟨Z652,Z1818,(R (R u60 (R (R Z3078 u44 44) u58 58) 60) u64 64),Z652⟩,⟨Z866,(R u107 Z2203 107),Z3456,Z866⟩,⟨(R u71 Z1165 71),(R (R Z2461 u44 44) u64 64),Z3764,(R u71 Z1165 71)⟩⟩,⟨⟨(R u65 Z430 65),(R u94 Z1533 94),Z2781,Z4022⟩,⟨(R u7 Z722 7),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u127 Z3245 127),(R u7 Z722 7)⟩,⟨Z902,Z2276,Z3563,Z902⟩,⟨Z1196,(R u121 (R u115 Z2529 115) 121),Z3854,Z1196⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1228,(R (R u115 Z2641 115) u123 123),Z3941⟩,⟨Z481,(R u127 Z1588 127),(R u127 (R u115 Z2837 115) 127),Z4070⟩,⟨Z778,Z2051,Z3321,Z778⟩,⟨Z996,Z2356,Z3644,Z996⟩⟩,⟨⟨Z183,(R u94 Z1319 94),(R u115 Z2674 115),Z3965⟩,⟨(R Z571 u44 44),Z1750,Z2908,Z4154⟩,⟨Z802,Z2135,Z3385,Z802⟩,⟨(R Z1098 u30 30),Z2381,Z3710,(R Z1098 u30 30)⟩⟩,⟨⟨(R u7 Z343 7),Z1432,Z2758,Z3999⟩,⟨(R Z676 u30 30),(R Z1842 u44 44),(R u127 (R u121 Z3142 121) 127),(R Z676 u30 30)⟩,⟨Z876,(R (R u107 Z2220 107) u123 123),Z3472,Z876⟩,⟨(R u71 Z1172 71),Z2472,Z3780,(R u71 Z1172 71)⟩⟩,⟨⟨Z450,(R u94 Z1539 94),Z2790,Z4030⟩,⟨(R u71 Z742 71),(R u37 Z1912 37),(R u127 (R Z3258 u123 123) 127),(R u71 Z742 71)⟩,⟨Z906,(R (R Z2299 u41 41) u61 61),Z3569,Z906⟩,⟨Z1202,(R (R Z2562 u49 49) u58 58),Z3861,Z1202⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u121 Z1271 121),(R (R u115 Z2646 115) u123 123),Z3945⟩,⟨Z486,(R (R Z1628 u30 30) u64 64),(R u115 Z2845 115),Z4077⟩,⟨Z787,Z2055,Z3331,Z787⟩,⟨Z1020,Z2362,Z3654,Z1020⟩⟩,⟨⟨(R Z189 u67 67),Z1394,(R u115 Z2680 115),Z3974⟩,⟨Z595,Z1755,(R u121 Z2939 121),Z595⟩,⟨(R u1 Z814 1),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3424,(R u1 Z814 1)⟩,⟨(R u94 Z1117 94),(R u127 Z2411 127),Z3733,(R u94 Z1117 94)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z1443 u91 91) u124 124),Z2766,Z4008⟩,⟨(R u94 Z694 94),Z1868,(R (R (R Z3179 u58 58) u61 61) u64 64),(R u94 Z694 94)⟩,⟨Z882,(R u107 Z2253 107),Z3509,Z882⟩,⟨Z1183,Z2484,Z3823,Z1183⟩⟩,⟨⟨Z455,(R u94 Z1543 94),Z2794,(R (R Z4038 u27 27) u91 91)⟩,⟨(R u71 Z751 71),(R u101 Z1933 101),(R u127 (R Z3262 u123 123) 127),(R u71 Z751 71)⟩,⟨Z915,Z2329,Z3613,Z915⟩,⟨Z1212,Z2573,Z3866,Z1212⟩⟩⟩,⟨⟨⟨Z158,Z1288,Z2660,Z3954⟩,⟨(R u107 Z523 107),Z1657,(R Z2880 u64 64),Z4110⟩,⟨Z794,(R Z2060 u103 103),Z3339,Z794⟩,⟨Z1032,Z2369,Z3661,Z1032⟩⟩,⟨⟨(R u71 Z320 71),Z1408,Z2689,(R (R Z3982 u27 27) u91 91)⟩,⟨Z609,(R Z1761 u97 97),(R u121 Z2943 121),Z609⟩,⟨(R u65 Z853 65),(R Z2167 u122 122),Z3437,(R u65 Z853 65)⟩,⟨(R u7 Z1146 7),(R u127 (R u107 Z2427 107) 127),Z3759,(R u7 Z1146 7)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z1470 u25 25) u30 30) u61 61),Z2771,Z4015⟩,⟨(R u7 Z710 7),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R (R (R Z3184 u30 30) u58 58) u64 64),(R u7 Z710 7)⟩,⟨Z894,Z2260,Z3528,Z894⟩,⟨Z1191,(R u121 (R u115 Z2516 115) 121),Z3828,Z1191⟩⟩,⟨⟨Z467,(R u94 Z1547 94),Z2798,(R (R Z4046 u27 27) u91 91)⟩,⟨Z765,(R u101 Z1939 101),(R u127 Z3294 127),Z765⟩,⟨(R (R Z964 u67 67) u91 91),Z2339,Z3617,(R (R Z964 u67 67) u91 91)⟩,⟨Z1219,Z2590,Z3875,Z1219⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
