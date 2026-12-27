import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1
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
private def s1966552 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 103366643761306) (lf 3408153) (lf 141839281831940)) (node (lf 47830433718291) (lf 8707854109071898083468) (lf 3506533) (lf 47830433718291)) (node (lf 123705863938201) (lf 123710025195679) (lf 123705863938201) (lf 123705863938201)) (node (lf 1433647) (lf 132507192058031) (lf 1433647) (lf 1433647))) (node (node (lf 40134926016521) (lf 105015911309487) (lf 3391797) (lf 40134926016521)) (node (lf 963857191877664914) (lf 6107619411) (lf 3252619) (lf 963857191877664914)) (node (lf 303109) (lf 7315431461) (lf 303109) (lf 303109)) (node (lf 16040452263) (lf 811091) (lf 16040452263) (lf 16040452263))) (node (node (lf 1433745) (lf 56630687899719) (lf 3408201) (lf 1433745)) (node (lf 10404368998033204142098) (lf 6510288983) (lf 3539327) (lf 10404368998033204142098)) (node (lf 127005875314855) (lf 7047274569) (lf 127005875314855) (lf 127005875314855)) (node (lf 450611) (lf 69826438225983) (lf 450611) (lf 450611))) (node (node (lf 1543675923) (lf 936859236700815496) (lf 3490133) (lf 1543675923)) (node (lf 12819112095) (lf 761947) (lf 109963377180726) (lf 12819112095)) (node (lf 92919873962120) (lf 893035) (lf 92919873962120) (lf 92919873962120)) (node (lf 93696104703966975552176150) (lf 3293443) (lf 93696104703966975552176150) (lf 93696104703966975552176150)))) (node (node (node (lf 10872832132) (lf 499757) (lf 3178785) (lf 10872832132)) (node (lf 47832446984211) (lf 62128917192777) (lf 3424615) (lf 47832446984211)) (node (lf 2617548835) (lf 12986944728738600517712) (lf 2617548835) (lf 2617548835)) (node (lf 4228243499) (lf 1974385) (lf 4228243499) (lf 4228243499))) (node (node (lf 92919001325701) (lf 140200551866527) (lf 3522869) (lf 92919001325701)) (node (lf 31338296188951) (lf 1531274456747098132) (lf 3375485) (lf 31338296188951)) (node (lf 1368103) (lf 1603340847549022244) (lf 1368103) (lf 1368103)) (node (lf 11216124826914795126824) (lf 8523800679) (lf 11216124826914795126824) (lf 11216124826914795126824))) (node (node (lf 3288473609) (lf 14362935495) (lf 3162443) (lf 3288473609)) (node (lf 981871590655615122) (lf 53332287348761) (lf 139648178307096) (lf 981871590655615122)) (node (lf 1035927981531652258) (lf 7584161865) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 3959873587) (lf 17114718431) (lf 3959873587) (lf 3959873587))) (node (node (lf 84672462880915) (lf 181426532859980) (lf 3424599) (lf 84672462880915)) (node (lf 14966579355) (lf 6510321693) (lf 1753174) (lf 14966579355)) (node (lf 102816082665643) (lf 892973) (lf 102816082665643) (lf 102816082665643)) (node (lf 12752183446) (lf 3514795) (lf 12752183446) (lf 12752183446)))) (node (node (node (lf 10000343173) (lf 1564735) (lf 3408169) (lf 10000343173)) (node (lf 100615582834835) (lf 12396644407632368042000) (lf 3408241) (lf 100615582834835)) (node (lf 93469629776035) (lf 15101305041) (lf 93469629776035) (lf 93469629776035)) (node (lf 7449600047) (lf 13577312604388730732592) (lf 7449600047) (lf 7449600047))) (node (node (lf 110511187435657) (lf 1144019320927797406) (lf 3359035) (lf 110511187435657)) (node (lf 84628054144109948558278664) (lf 1761367) (lf 3473789) (lf 84628054144109948558278664)) (node (lf 56628540137507) (lf 108203214782563847118798918) (lf 56628540137507) (lf 56628540137507)) (node (lf 97318524526761) (lf 7986798647) (lf 97318524526761) (lf 97318524526761))) (node (node (lf 10805715081) (lf 44535120453701) (lf 3342667) (lf 10805715081)) (node (lf 8117414157133615890572) (lf 5973286937) (lf 109962437656616) (lf 8117414157133615890572)) (node (lf 89464347826477860678582308) (lf 7449976939) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 3825508373) (lf 2089185) (lf 3825508373) (lf 3825508373))) (node (node (lf 204821) (lf 15705260236) (lf 3408225) (lf 204821)) (node (lf 53328528793625) (lf 123709890863261) (lf 2080894) (lf 53328528793625)) (node (lf 103915728511147) (lf 62129856929895) (lf 103915728511147) (lf 103915728511147)) (node (lf 31339772715033) (lf 3162383) (lf 31339772715033) (lf 31339772715033)))) (node (node (node (lf 13221798021) (lf 69823216672815) (lf 3211569) (lf 13221798021)) (node (lf 118209782161559) (lf 1080987069898653840) (lf 3359091) (lf 118209782161559)) (node (lf 3020234789) (lf 811043) (lf 3020234789) (lf 3020234789)) (node (lf 11745452199) (lf 1085498367919390896) (lf 11745452199) (lf 11745452199))) (node (node (lf 95118293049477) (lf 630853) (lf 3547567) (lf 95118293049477)) (node (lf 87971199107220) (lf 122609976533143) (lf 3383707) (lf 87971199107220)) (node (lf 100616656707747) (lf 15973802182) (lf 100616656707747) (lf 100616656707747)) (node (lf 132503030833321) (lf 25502122044) (lf 132503030833321) (lf 132503030833321))) (node (node (lf 14027071633) (lf 99135754527527676485877768) (lf 3375445) (lf 14027071633)) (node (lf 4228112407) (lf 14967070875) (lf 131952670539816) (lf 4228112407)) (node (lf 89464347826477860678565896) (lf 16040943787) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1387141673934684180) (lf 3195139) (lf 1387141673934684180) (lf 1387141673934684180))) (node (node (lf 86321931657349) (lf 15906513101) (lf 3375461) (lf 86321931657349)) (node (lf 88521357631641) (lf 69825498701911) (lf 126458199326806) (lf 88521357631641)) (node (lf 8707709976289488486564) (lf 69826572574767) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 11584834534455804051482) (lf 3293455) (lf 11584834534455804051482) (lf 11584834534455804051482))))) (node (node (node (node (lf 1204357) (lf 104466155389082) (lf 3490073) (lf 1204357)) (node (lf 30238650343447) (lf 1712209) (lf 3539301) (lf 30238650343447)) (node (lf 123705863938193) (lf 123710025162911) (lf 123705863938193) (lf 123705863938193)) (node (lf 3288719399) (lf 140203773485287) (lf 3288719399) (lf 3288719399))) (node (node (lf 9740205152083120300036) (lf 105015911309471) (lf 3424565) (lf 9740205152083120300036)) (node (lf 963870386419851410) (lf 5570600981) (lf 3449251) (lf 963870386419851410)) (node (lf 95119098552483) (lf 1603340847951921220) (lf 95119098552483) (lf 95119098552483)) (node (lf 16040583343) (lf 811059) (lf 16040583343) (lf 16040583343))) (node (node (lf 1433759) (lf 179226167279687) (lf 3424585) (lf 1433759)) (node (lf 102815008792731) (lf 5973401673) (lf 1245208) (lf 102815008792731)) (node (lf 127005875298467) (lf 7047274537) (lf 127005875298467) (lf 127005875298467)) (node (lf 483379) (lf 1720444884563640414) (lf 483379) (lf 483379))) (node (node (lf 1812111379) (lf 110514207752328) (lf 3539285) (lf 1812111379)) (node (lf 14966595743) (lf 6510321741) (lf 131953610063926) (lf 14966595743)) (node (lf 96768366002312) (lf 925805) (lf 96768366002312) (lf 96768366002312)) (node (lf 93696104730988573316399126) (lf 3326211) (lf 93696104730988573316399126) (lf 93696104730988573316399126)))) (node (node (node (lf 1089541) (lf 499741) (lf 3211559) (lf 1089541)) (node (lf 47832447049751) (lf 53331750363153) (lf 3359083) (lf 47832447049751)) (node (lf 2885984291) (lf 12986944728738600517664) (lf 2885984291) (lf 2885984291)) (node (lf 7449468971) (lf 62129856946257) (lf 7449468971) (lf 7449468971))) (node (node (lf 110511187370117) (lf 140200551833775) (lf 3359031) (lf 110511187370117)) (node (lf 31338296188949) (lf 1531272257321074708) (lf 3391869) (lf 31338296188949)) (node (lf 30239321546787) (lf 1603340847951675428) (lf 30239321546787) (lf 30239321546787)) (node (lf 11216124826914795126800) (lf 8523800663) (lf 11216124826914795126800) (lf 11216124826914795126800))) (node (node (lf 5435957257) (lf 15436677319) (lf 3195211) (lf 5435957257)) (node (lf 88521223397517) (lf 48934106505241) (lf 1277980) (lf 88521223397517)) (node (lf 1384489) (lf 7584161833) (lf 1384489) (lf 1384489)) (node (lf 4094107699) (lf 17114718399) (lf 4094107699) (lf 4094107699))) (node (node (lf 1220629) (lf 1794253) (lf 3490135) (lf 1220629)) (node (lf 12819095703) (lf 761933) (lf 1835104) (lf 12819095703)) (node (lf 102815948431523) (lf 132507057873069) (lf 102815948431523) (lf 102815948431523)) (node (lf 12282282134) (lf 3547567) (lf 12282282134) (lf 12282282134)))) (node (node (node (lf 11074084997) (lf 69823216705591) (lf 3522857) (lf 11074084997)) (node (lf 118207768879251) (lf 12396716465226405969936) (lf 3441009) (lf 118207768879251)) (node (lf 1351717) (lf 1013431976714698912) (lf 1351717) (lf 1351717)) (node (lf 11879702695) (lf 16175194321) (lf 11879702695) (lf 11879702695))) (node (node (lf 110512261177481) (lf 1613893) (lf 3162431) (lf 110512261177481)) (node (lf 84628054252200188107210772) (lf 103367511432038939215151174) (lf 3506557) (lf 84628054252200188107210772)) (node (lf 56628540203047) (lf 108203214782563847118798886) (lf 56628540203047) (lf 56628540203047)) (node (lf 132503030849709) (lf 7986667575) (lf 132503030849709) (lf 132503030849709))) (node (node (lf 11879456905) (lf 44535120437257) (lf 3178833) (lf 11879456905)) (node (lf 2214846487) (lf 53332287234073) (lf 117659019165736) (lf 2214846487)) (node (lf 89464347790445215167578120) (lf 7449960491) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 1387141674337452068) (lf 1974497) (lf 1387141674337452068) (lf 1387141674337452068))) (node (node (lf 237589) (lf 5436448837) (lf 3440993) (lf 237589)) (node (lf 53328528777241) (lf 1826911) (lf 123158724870216) (lf 53328528777241)) (node (lf 130304007577765) (lf 69826572574827) (lf 130304007577765) (lf 130304007577765)) (node (lf 3825541145) (lf 3211535) (lf 3825541145) (lf 3825541145)))) (node (node (node (lf 1122313) (lf 69823216672799) (lf 3309873) (lf 1122313)) (node (lf 100615985488019) (lf 712787) (lf 3391859) (lf 100615985488019)) (node (lf 335909) (lf 6644342821) (lf 335909) (lf 335909)) (node (lf 12819226795) (lf 974947) (lf 12819226795) (lf 12819226795))) (node (node (lf 112711552966797) (lf 565253) (lf 3211591) (lf 112711552966797)) (node (lf 84122707067016) (lf 14899929286) (lf 3408255) (lf 84122707067016)) (node (lf 127004935774371) (lf 15973802150) (lf 127004935774371) (lf 127004935774371)) (node (lf 132503030833297) (lf 208914457788476) (lf 132503030833297) (lf 132503030833297))) (node (node (lf 14027202705) (lf 99135754527527676485861384) (lf 3391829) (lf 14027202705)) (node (lf 6375596055) (lf 122060556427418) (lf 139649252048936) (lf 6375596055)) (node (lf 92919941079177) (lf 130857723322538) (lf 92919941079177) (lf 92919941079177)) (node (lf 1499191) (lf 3227907) (lf 1499191) (lf 1499191))) (node (node (lf 85771907383428) (lf 15906480325) (lf 3391845) (lf 85771907383428)) (node (lf 123705863954589) (lf 53332690001951) (lf 139652339056726) (lf 123705863954589)) (node (lf 8707709976289488486540) (lf 69826438324327) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 104466222637226) (lf 3326223) (lf 104466222637226) (lf 104466222637226))))) (node (node (node (node (lf 1335429) (lf 1548349) (lf 3522841) (lf 1335429)) (node (lf 47830836387863) (lf 53331750395977) (lf 3359079) (lf 47830836387863)) (node (lf 123705863905425) (lf 1144037465621479582) (lf 123705863905425) (lf 123705863905425)) (node (lf 4228259887) (lf 1144046262788374702) (lf 4228259887) (lf 4228259887))) (node (node (lf 92918464454789) (lf 140200551866551) (lf 3473717) (lf 92918464454789)) (node (lf 1253401) (lf 5973254165) (lf 3187075) (lf 1253401)) (node (lf 95119098552453) (lf 1603340847951921188) (lf 95119098552453) (lf 95119098552453)) (node (lf 1450033) (lf 679987) (lf 1450033) (lf 1450033))) (node (node (lf 11678236816) (lf 179227241021511) (lf 3457353) (lf 11678236816)) (node (lf 102814874558611) (lf 5973401625) (lf 109961363914776) (lf 102814874558611)) (node (lf 819750800968704162) (lf 62129454243913) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 417827) (lf 1720444884563640382) (lf 417827) (lf 417827))) (node (node (lf 10134659219) (lf 114362699792520) (lf 3359063) (lf 10134659219)) (node (lf 10671579287) (lf 794717) (lf 1523770) (lf 10671579287)) (node (lf 96768365985928) (lf 7584194637) (lf 96768365985928) (lf 96768365985928)) (node (lf 104465886920854) (lf 3350935) (lf 104465886920854) (lf 104465886920854)))) (node (node (node (lf 2483101701) (lf 103916399599773) (lf 3309863) (lf 2483101701)) (node (lf 10256632915856673923090) (lf 62127843385361) (lf 3285391) (lf 10256632915856673923090)) (node (lf 11208532131) (lf 12986944727638820388896) (lf 11208532131) (lf 11208532131)) (node (lf 4228243495) (lf 13577312605488510992464) (lf 4228243495) (lf 4228243495))) (node (node (lf 110512261111941) (lf 140200551833759) (lf 3408183) (lf 110512261111941)) (node (lf 31337759285257) (lf 1531274456344330260) (lf 3416479) (lf 31337759285257)) (node (lf 30239724216359) (lf 1892455) (lf 30239724216359) (lf 30239724216359)) (node (lf 11216124826914795094032) (lf 8523800631) (lf 11216124826914795094032) (lf 11216124826914795094032))) (node (node (lf 3288604689) (lf 15436792007) (lf 3244363) (lf 3288604689)) (node (lf 8117414157133615939732) (lf 6510288969) (lf 100066832859176) (lf 8117414157133615939732)) (node (lf 22542605918217) (lf 7047028777) (lf 22542605918217) (lf 22542605918217)) (node (lf 4094058533) (lf 17114587327) (lf 4094058533) (lf 4094058533))) (node (node (lf 172051) (lf 1925325) (lf 3318163) (lf 172051)) (node (lf 14966841503) (lf 761885) (lf 1884262) (lf 14966841503)) (node (lf 129205167038635) (lf 132507057627309) (lf 129205167038635) (lf 129205167038635)) (node (lf 3825655849) (lf 3178761) (lf 3825655849) (lf 3825655849)))) (node (node (node (lf 11074183301) (lf 69823216705583) (lf 3309867) (lf 11074183301)) (node (lf 100615985504407) (lf 123709085524113) (lf 3457393) (lf 100615985504407)) (node (lf 2751766563) (lf 843875) (lf 2751766563) (lf 2751766563)) (node (lf 12819243183) (lf 16175194289) (lf 12819243183) (lf 12819243183))) (node (node (lf 110512261243017) (lf 5167980613) (lf 3277119) (lf 110512261243017)) (node (lf 84628054252196339615170568) (lf 103367511432038939215151126) (lf 3539325) (lf 84628054252196339615170568)) (node (lf 10846928735012546469922) (lf 108203214755541699262988326) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 132503030849705) (lf 25502253148) (lf 132503030849705) (lf 132503030849705))) (node (node (lf 14026940553) (lf 99135754527527676485877828) (lf 3244369) (lf 14026940553)) (node (lf 4228128799) (lf 1794139) (lf 123156577386536) (lf 4228128799)) (node (lf 89464347826474012186542088) (lf 13355938164705535475754) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1387141674337452052) (lf 17047617760) (lf 1387141674337452052) (lf 1387141674337452052))) (node (node (lf 172037) (lf 6241787981) (lf 3490145) (lf 172037)) (node (lf 53328528744465) (lf 53332690034775) (lf 126457259802696) (lf 53328528744465)) (node (lf 130303739076749) (lf 69826572574823) (lf 130303739076749) (lf 130303739076749)) (node (lf 1531963) (lf 3244303) (lf 1531963) (lf 1531963)))) (node (node (node (lf 22541666164741) (lf 11732412989545260630046) (lf 3326257) (lf 22541666164741)) (node (lf 118209782145171) (lf 745555) (lf 3424627) (lf 118209782145171)) (node (lf 2751766533) (lf 7315726405) (lf 2751766533) (lf 2751766533)) (node (lf 16040452267) (lf 974931) (lf 16040452267) (lf 16040452267))) (node (node (lf 148437157003280) (lf 13691822212) (lf 3227975) (lf 148437157003280)) (node (lf 87971199107208) (lf 14899929238) (lf 3441023) (lf 87971199107208)) (node (lf 100617059377319) (lf 15503769766) (lf 100617059377319) (lf 100617059377319)) (node (lf 132503030800529) (lf 208914457788476) (lf 132503030800529) (lf 132503030800529))) (node (node (lf 7674638256168252833928) (lf 114912455614601) (lf 3424597) (lf 7674638256168252833928)) (node (lf 10805829787) (lf 1810525) (lf 1409068) (lf 10805829787)) (node (lf 792726454291169416) (lf 1941613) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 93696104730989123407855654) (lf 3252619) (lf 93696104730989123407855654) (lf 93696104730989123407855654))) (node (node (lf 1237015) (lf 15906611405) (lf 3424613) (lf 1237015)) (node (lf 123705863954585) (lf 69825498701855) (lf 131956831289446) (lf 123705863954585)) (node (lf 8707709974640019669132) (lf 61030076833839) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 104466222637210) (lf 3211543) (lf 104466222637210) (lf 104466222637210))))) (node (node (node (node (lf 1335443) (lf 499771) (lf 3277083) (lf 1335443)) (node (lf 47832447000599) (lf 62128917192781) (lf 3408231) (lf 47832447000599)) (node (lf 1008894837821505680) (lf 1843297) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 7449485359) (lf 1144046262788341934) (lf 7449485359) (lf 7449485359))) (node (node (lf 110510650499205) (lf 140200551866543) (lf 3506485) (lf 110510650499205)) (node (lf 31337759301653) (lf 1531274456747098180) (lf 3219847) (lf 31337759301653)) (node (lf 94569074278532) (lf 1603338648525766692) (lf 94569074278532) (lf 94569074278532)) (node (lf 62125695639569) (lf 1666396739890462770) (lf 62125695639569) (lf 62125695639569))) (node (node (lf 2214731785) (lf 127008023060679) (lf 3490121) (lf 2214731785)) (node (lf 120409073885339) (lf 53332287348809) (lf 126454038577176) (lf 120409073885339)) (node (lf 1035923583082487970) (lf 62129454243881) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 417811) (lf 1720444884563509310) (lf 417811) (lf 417811))) (node (node (lf 10403111059) (lf 114362699776136) (lf 3408215) (lf 10403111059)) (node (lf 12819095707) (lf 6510321693) (lf 1638472) (lf 12819095707)) (node (lf 10994736874783114616866) (lf 893005) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 12752183462) (lf 3449251) (lf 12752183462) (lf 12752183462)))) (node (node (node (lf 2483200005) (lf 12684984476) (lf 3375401) (lf 2483200005)) (node (lf 87421443301523) (lf 62128917192721) (lf 3375473) (lf 87421443301523)) (node (lf 11476983971) (lf 15101321425) (lf 11476983971) (lf 11476983971)) (node (lf 7449468967) (lf 13577312605488510992432) (lf 7449468967) (lf 7449468967))) (node (node (lf 92919001391241) (lf 1144019321196232862) (lf 3522871) (lf 92919001391241)) (node (lf 31338296188937) (lf 1531274456746983444) (lf 3441021) (lf 31338296188937)) (node (lf 56628540153895) (lf 61029808365639) (lf 56628540153895) (lf 56628540153895)) (node (lf 11216124826914660876304) (lf 7986798679) (lf 11216124826914660876304) (lf 11216124826914660876304))) (node (node (lf 5436088337) (lf 1646665) (lf 3260747) (lf 5436088337)) (node (lf 8117414157133615939724) (lf 6510288921) (lf 1376296) (lf 8117414157133615939724)) (node (lf 89462576903014139050622984) (lf 1925227) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 4094107685) (lf 2089201) (lf 4094107685) (lf 4094107685))) (node (node (lf 1946361877) (lf 1925339) (lf 3375457) (lf 1946361877)) (node (lf 1318945) (lf 123709890977949) (lf 1966192) (lf 1318945)) (node (lf 1417261) (lf 1957999) (lf 1417261) (lf 1417261)) (node (lf 3825655833) (lf 3326217) (lf 3825655833) (lf 3825655833)))) (node (node (node (lf 13221666949) (lf 69823216705567) (lf 3178801) (lf 13221666949)) (node (lf 118208171548823) (lf 132505178546321) (lf 3482023) (lf 118208171548823)) (node (lf 303139) (lf 876643) (lf 303139) (lf 303139)) (node (lf 16040468655) (lf 16174948529) (lf 16040468655) (lf 16040468655))) (node (node (lf 95118293082253) (lf 598085) (lf 3350935) (lf 95118293082253)) (node (lf 84628054252200188107194376) (lf 103367511405016791359471638) (lf 3359103) (lf 84628054252200188107194376)) (node (lf 10847144907794660253730) (lf 108203214782563297027211302) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 97318390276241) (lf 25502253116) (lf 97318390276241) (lf 97318390276241))) (node (node (lf 11879587985) (lf 99135754527523827993837576) (lf 3342673) (lf 11879587985)) (node (lf 6375612447) (lf 14967087323) (lf 126455112319016) (lf 6375612447)) (node (lf 89464347826477860678582280) (lf 16040960235) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1387139474911428628) (lf 3187075) (lf 1387139474911428628) (lf 1387139474911428628))) (node (node (lf 86321931657363) (lf 14027432133) (lf 3514795) (lf 86321931657363)) (node (lf 10625473221738958618640) (lf 69825498701915) (lf 131954818023496) (lf 10625473221738958618640)) (node (lf 6936768500368374268044) (lf 62129856897071) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 11584834534455804051498) (lf 3260687) (lf 11584834534455804051498) (lf 11584834534455804051498)))) (node (node (node (lf 22541666230281) (lf 11732696719070832476190) (lf 3375413) (lf 22541666230281)) (node (lf 118209782210711) (lf 679955) (lf 3539315) (lf 118209782210711)) (node (lf 368677) (lf 7046996005) (lf 368677) (lf 368677)) (node (lf 12819226791) (lf 974899) (lf 12819226791) (lf 12819226791))) (node (node (lf 1302673) (lf 1630279) (lf 3375433) (lf 1302673)) (node (lf 87971199090824) (lf 14430027926) (lf 3506559) (lf 87971199090824)) (node (lf 127005338443943) (lf 7584161895) (lf 127005338443943) (lf 127005338443943)) (node (lf 1080961229026295952) (lf 2089087) (lf 1080961229026295952) (lf 1080961229026295952))) (node (node (lf 1204243) (lf 114362699792580) (lf 3473749) (lf 1204243)) (node (lf 10805829783) (lf 6510321755) (lf 1490998) (lf 10805829783)) (node (lf 96768366002340) (lf 7584194667) (lf 96768366002340) (lf 96768366002340)) (node (lf 93696104730989123407855638) (lf 3285391) (lf 93696104730989123407855638) (lf 93696104730989123407855638))) (node (node (lf 30238247673875) (lf 14832738445) (lf 3457381) (lf 30238247673875)) (node (lf 88521223381137) (lf 140202833862875) (lf 139653412798566) (lf 88521223381137)) (node (lf 8707709976289488437388) (lf 69826438291503) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 855787295844155546) (lf 3375385) (lf 855787295844155546) (lf 855787295844155546))))))
set_option maxRecDepth 524288 in
private def p1966552 : Prog := (q (q (ReplayFast.packedGroup 6 0x1476176851c87ef0fdc10e43d987b200022f5c02502b910c625c84308a7f015c29f45e9813a07a21fdc4b907f506ce0dd81b30089179e0b581fa8a3300c428c45e585e60aea2f1c09f03d1169e2d381d484ff09f413f817a8b47168c1dc45e1806a02fa2efc16d03f510262ea82a684a30c2412882b281ef00f407b83f1094a102228ec20b00e6147210fc21f07ef0fdc01e45dd8382160228cc2970a31176e11e82668bb3091c15d45d780ee023c05c45d587420a8c19345d385360aa22e5c23f0b95174600a807a8b9b08441b783c48a4b0dbc29245cb8466097a04ac09503d108b6115822d0089171604c80bc8b870e6c192453b85360ada28ec56703a9141603e82f3057912ae091816b02ed11f6091813b02d604421c0c13f07020cea230c1bd089300cc0b142a18386081c0ec415385420bd415940cb895e0ed2051c4eb058213bc051828909ce0a1c141836305820a6c17281530b8a12b4233844908ee11842d782a7019601b403a8233099e097c08d823f076a12bc251847d064a0e6c18b83190566000417a850488930b942b5415385ca0a6c1b182c10696133c2df80cb85ca16bc15380710466171c26140a389d60b9414d84ef06c6054c1ea80a30b8a12b4238849106120c341c6839105f6061c026803d07e2129420485cb00e201cc07b40a386c60ac419f8349069613b427384cf0196028c26181ef09be03be0a0833b0796079a051c2e5006a05940b18113028204fc26f81c10892132c05184e50b7615d4255806b095a02fc23880ef061911261058073077a08a628b81d8814708a402280ff017a02fc03280a2845308a406180f903fa02fc10680790a75032e172829b0892130c01a816502c6155c0a084df03821474102820b0412081c26584dd024a002403b80bf01fe032a224c2e5053617320a9c4eb09de170c1198363046e0a6c16082e509ce054c19f834b09da133c2e784c30b8e00d402d85bf0b5e01ac03980bf099603e4022844903260cea2e7c2e50b9b01c42e5415385ca0d8c0d285c5095a10442488391071e0a0c1b781530b9716fc2d7415389ce0d8c03884c30b8e133c08d85c9095e128c23e8325062a13b419d82670252006c0a945c986c60ed22e3c03504cd171617284ab0769170e1b1829b05820b942e0c2a70b7f118423b856b89660ed228fc4850951114611b856a85d30ba41dc426988a209a2210c2cf00e20b9405b851f0841096614582588a7b07ac0f4819f0a7916f62d78569077116ee10383b88b730e8c1dd85b788fe0c922dac29b058608dc15585b38a820c8a2d8c03504c50dc61b885068b5f0b941544083810601fc1ee45ad823616ae0e081d68a2b081c28a4593825207aa22dc2370b251086210845b0b53075c2d3c3a5055116961dd85a38ad20aa20abc12902ad168629483908b3f04e4297459d810e0ecc0ef459b88fe0c8a2a2c3b508ff151423f440586c60eda1f5c3eb08090fce1f9803c8b330c5419845978282079a2cac09d03d5113622682688b270c54191459181320afa2c7c23706920caa173c07305ce162a2c6c32707420aaa2c5c2cd046e0aba2c4c09903d1161e10881e68b0b01c4155444f8272079a1efc26907be113a211c03b02fd100e23b840287cf108c1f384af0775160e04c81ea8b030ec409781dc891b0d0c097815088cb12e423244358412074a1fbc3f7091a10d2071c0e300ae01122bfc097057906d60da80448afb050419e444980ae065c02243d787ae1124134457b8132152a2bcc315064915de25383d88aeb070c103857383b20b6628b83b6833b0d5c1c281a3033a07ea074c0e905b20c122b8c29b056915be01b85628197137406584e48ad70b942b5456d820213aa2b5c56703b20e941dc82ad0ad312bc22ec4a308b9159e21183e7095e0ee22b2c3ad0426077a2b1c55b008a030c11181fc8ab705a42ad444b889609a22adc22103f5032e07c80e1008a06c40b480ca844f089c114804481970314065855a8ac305ac100455b8ab600222afc22303d1154617c83c681c307f410080e10aa115760d880448ab7048c0bb4559844201120f2c13d044207922abc163021a05922aac2e50619154e28d82aa8aa3066c022454f837205922a6c22d03d1152e12382be8a930da41db45478a220cd22a2c4970961150e09c81ea8a8311fc24b845e8a7f065429ec0e1008911ee256847a8a7705940b1810d024d14e6132826304ee08f229bc29b055514d610582ed077514ae295845a8a6713740dc84ee8857128c23e440f8a1e103a1ffc42b09720ffa298c03d04d20fcc253844a8a5f079c0f580eb014111d623b84748a5b0c2c255852b895a11c2294c5130921149e25b848e8913128c244442f87d610ba25bc4b9096d149617983c28a4712f4234c4a308d1148607382da88530fac214451f895a100224cc3a70772126425c84a88a3b0ee425783e7084611740e9831f054d146e1f4842687f712641d343ed807a008c1f884a507d90f9601e83e507f5046608c81d28a3300dc02e410f821e052228bc503095d0fa61f484608a2b070c0ea4513895a12aa288c479090b12e4242450f897210aa1eec001007a0f6425383f287b700041ee83da8a1b1094285c49708fd1426256845a8a0f0004282c26907b61284226450387ce108a280c4ad084103ee08180fb00890dde09983770665) (q (ReplayFast.packedGroup 6 0x12625a84af07d6117405882af009208ec1f64499852e10da1ddc363061d0d661da84af08560ca41518498861f0c5419f832483c70ea41dd409b83c606940b2815f061e0d6401685bd027204f40048045013607a407680e704460af403484e509d201ac10384ef0b320f4c275454d89de0f3c2784451813601121fcc5cf06ba0e64296836f0bee11621acc1a502ca057c1878451077e0e24016854d0b7a04e409e8141008a00241ac8211044613941d581c309da0a6c18a83f90bad15361ea85bd027a0114274809f06060af228fc3a906ea0d8c199851f0769114627881a502ca00b40af830f0b7a04f402281390a9a026c00441e3834a057c0b2830f08a107260e4821303c50cce18a833f0665114622885bd89be13160f784c288a300b409c8451027a0112228c0090986026c16281e909d203b415e4359813607a2198c03502c90c3e01981648143039405040118172004405e426f899e07cc261425f899e06860f684de804f091c2bb82bb067a17bc0d08303061e09b4022826504be009c11e422f852a099a107c2d1069a16f2051c0a309d1004e0a0833b03d6079c0d180eb008a01bc0898013012200bc0b1853f0ba202fa037c15f00a60582009c1410afa079c19d81a303d603ac02280ef045e139403781b708fa057c0b180130066002404e824880df01f4107826f070a0f4c1ca846102c6006c265820b00e613ac19882cf00dd0cc622884c484df09bc1ac820100ce0322117c1f501e705040f3833b03d603ac117406f841603cc03780b10802144c17442c782820cea145c24107560b1c17c833107420a2a314c19b033e0442311c62303c1189e15583a10645180e18b860281bf02fc06f80ba87b7045c1ed462582360caa211c1b9084517ee19f85fa87bb0b9416785a6825704b409583dc8c47053405a462180fa08fc15f461f859e0b9418545278a4e0f12309c4bb08f60c8a2fdc5d706ea149a2fbc4b70c2d0bee19185f504a90bd617d82f50a6117b603e81ea8af30d8c08d85788b4316841de45a780e20ee425a84af085211742d345bd846e1502121c129048516d61a5811b02a1166614d82e50b7914b614d80710b5d0f2e29683b8845f0f2c0d1822e8aa7184c12d428986c608dc1a4860f015a0a22046c0610119148e23a8251054d0f3619f83a906ea16621ddc33f0bd90e9e0f48321879a0af20a9c24502a50ab61d383fb0852116425481d9055a0c841dd428f85360aca0b3c28f02cd12261d0832885c7046c2fb42df85be0b8c29143318662122425e861687ff07841ff80b488cf1424233454180e2154a03dc0bd017603fc03d4335840e1392121c39d05360a7c19a83d90876090a29bc237069a162c2a0832a837b04840eb41b5837a06d2222c237062a0b441d782410b6a14dc22c845f090a1114198838b04a9154e0f9811b0bf60e8c1d0855303ad17ee08d85fa810b021404083dc8c3b0edc294838e8c37142c25883b68c2f0eac17c83c28c0b0edc28b81d28bf30eac23284b7056617e41e14235859a0abc2ff82350a61047616682e5077212bc215845d095208dc1a6858b0c2e1854153836706c20e941ce829f0baa09a4302811d07c5186628b85ba828b0cf419c81a10289185e11b834d06460e841534615853a0b84306c60d0771173e14d82c50b9d14de16285368c1f0b3c172860f0769184e222845e8ba70b142e94555859e0a3c07a85548be7091c19c833d0be60684137838485130b9414483b504b6110c2574611859e16ba307c4af08ba0aba306c4af08ba0a9a069c0d301b60c2a305c3170645180e226831907b5106e0a1833a835700f420d81aa822b0c6408a436586be180c1b284388b2701f42c94609843608641f94115822a0c9213ac27504e60aba205c3d90815181e06a80d7078d085e17e82168c0b045418c85d507f5180e1af832b047210e21fcc3f9097918061ba83a907850d7e1af8317064917fe14e82df0551085e10b83c68bfb010c01f81be8a4f149c1c745fb864e120c240842907d2075c1d285848be717cc15f45f9847e0dbc19c45f7862a0d0c19243d785260f5c22945f588f611022f9c09f060a0aea2f8c19f028d17be19c833d03420e12291c06d00ea141a145c3c30a460aca142c28b050a129a2a8c3ab0aa1175e1d48375078916361f0843d0489158e0978315066912e61b7833a895b0d3411b858c894f0bdc17e8530894b007c07a80b6882b0a7c15441d580e207520b3c2870a610006000841502cd098612382608947116423782af061a08cc141826687070e0c1ad44a1879a0c4a0e3c1c5038e0f6a24fc0c3044607fa24ec22503f5126e1b184d8892f07040ef44958382077223bc3db06ce1132236c17b06d609c2225c16d04e110de106856287c710dc1f1441d886e10721f7c43707dd00f6236803c800311b4000443d894210f221cc4a708950f6625383d887e312941f84433894a10ca209c43908250fe625183f88887128c22143f5895a0fd2235c47708d5111e23b84468917125c24a4445892e11121aac4b906a90e9e24f83a687f312741d343f589360e9a1aac48b06a900f61fc803c87e30fc401e43e187ea00f2000c3e100010f8e1f1800084a30b1c128456f841a15ba1bbc3b106ed159607c85d6833307242b2410f8332043a2f6c375062a0cca2bbc24706710ff6000857707f9) (ReplayFast.packedGroup 6 0x102e261820f09cd0ff603683d887f3123420785dc811b0ff404643f184420ed403582dd01a105d610681750bcd0f9e25583d7836e157209cc4f10bae04e425d43cb89da0ab626f82ad051506b626c84db035a135a1ddc16b041a07ec10080e702ea0ccc0d9837a844f07042ce417582d60ccc106803b006e09c4113820101ce10dc1188629034605d41ad40af89d613bc27380af09e10dee0bd836d08d90dc60ca8230855b07041568580868f0d2c1a684f6868b0d8c195425980420962199c20d018e1582150c2e505410b4e1e3819107850b2628485a8854308241b4811f07ce0a820b4c16902ed0ade06381fc828b091c0a242ad885e120a139c1290971094617283b9095212dc30b82c108ca0a6c1d582f9056612bc22e82a7096611d41288551032215c406c830b0612013c1f0843d048a09cc1f8845306ea0a4a0f8c1f10c45073e1d781ce852f0b042cc428b868e15e2144c345088909ee1b68422845f0b3c296422183da16b20d4c1b7035107d61a0845a83930eb40e441cf8586090414d8315068208dc19384790902119422383e9056e095c155807d003601ac05d416d82da08020dac3630ad506a609285ea827b144c1da40a183ea0282057c0af09d904e623d83ba826b04f411081e6814304e409a81a9060e0e241df81f3036a135c05085f309a506d61ba83a9036a121425b83330252161c2eb41b583e60e2423c84a9093606d41dd41a983e6134209ac139014a01240a581db059e01c41728363026a0ed427a84a9095e050425b845d058e079c154836f04220e741e2413586ea0b9419f83630a3e06a41c581830212048413d8135053e102a09cc0a5027201240fa8296836b073c1db413983de07cc26640af868a0dd414540a78b7a130c1e9822f0092009427584e909e2139c16980a68157001c2cf4025845e13c426183d3009202ac108844f03d20ab427582e509ce0b4c10881e70bc604f40da8045004a07940b28113027102ae02484e707a613ac26182e5015612ec28480710b1502ae17280af06de0b1c261804909da0ea41bf837b078e0f4c1688285015502be26180af0789096e16384ec815f0b441ce83a900e213b42d18141058e073c1ca813902be049409182ad03d502b60f580eb03cd02ae27384eb09da08dc172834101560c3423884730a12110c2c580ad04b502ae11b80af01560a22156c09d00110a5e0f784e08513154c2c5428788d61202136c209023e0762117c22f0985090e28983b8845f0f441df804909d6139c2a681f5859e0a220f2c1b7004a027e09281648093027c02481af89e20f4427540498b7a130c04f80490a9a13c407784ed059e0b941b1833f0352073c13d81170242168414e829f050e0dc41c5409f813e16f2050c2c9014d027e261822f013e0c1c1df81af066a0f5427280a10712047c29941af859e0c1c1df80a707aa13a40d781b4813f0c1c1df82cf03ea139405383d509d2027c016816502c6006409e8267052e01140d7c2230bc504e603884dd041206bc2d1409f83ca027404f80090aae04e4019855903cd07960f282bd03d2088c022830500660a5c13585da83eb07d4167824f05ca081c1dc84a9095e121422e80f309da0ea418a81c300e2028415682af0226045c18f81210486057a050c1c304d9019e03380a084db01c417281ca845f16f41df83cb09d60f4c2768027028203cc19d81e703d608841c280eb0a5e09b40228003047a00cc11743cb809213ac0ad83a906ea0d8c19f81ad071e084424781e7090a04a4199438b86c60b941c7852907690cde12385770a4a0aea13dc2e5039e07441de85690b5d06b61b185fa81630b0417282f9095e11cc25e83b506120e2c30b40a787560be405340a986c61872053c29b014e02ac05480b10b5d029e16482e5061611bc23884650a1215c405385d2813709ec11e40498b7a130c04d8113034a0124038833709e20f4427582e5035a139411281e7028206a4276433787120efc1ea83630aea139419b84ed0282009c19d816303d6079c29781a30066114219bc3a906ea0eec12e84790416082424284cb09ba0ccc21b8129089109761b1861b077508762d281af874a072a0d6c619054106a61b18545077501262a6815b034a06a402484ec835313bc0a0816302b613ac167857d048e09741fc84e882b70f4c277404989d60b94167807103b6044c127814b009203c4026815b05ee06b422e84af076a0da41b08367035106b61d482e5059e01c430882af074a08e40d681cb040e08240d78419082e10e4219837b078a061410e41cb8ace07620d6c4c1097610a428981d9076a08241b081a9835206ba0adc3a905ca06940ad85ff055e08e40d684bb097e144c23a83b506120d841eb41ad87520f0c0c3837b035a06a620e826882b7116422e84b7095e11cc1e183b506120dbc1ae8283073213ba058c4670ae1012627582cf009213a417c852d0a56187a024c4eb05ca0b3c0388049098212dc1f584a30036056c2f680b080930c541d484eb05ca0b3c038814b00920f0c1e282f304220aec0f3823f0252056c19b84850945012618a83a909d60b94167836f030e0dec024861f079611bc23881cb04120fec28981a9053a0ed420c83670871012627582e5059e0efc03881a5049e0bcc17e82bd00fa01241da83b906ba0da410583d5066a0e6426e84990995))) (q (q (ReplayFast.packedGroup 6 0x164405e824b0a7a0af401f805700b20c140b285c704d6006411e400589d6133c03d800509ce0f542bd84e904a20cd4012812700a9001608d82e5014a0d34166811d02ba082c23884bb01ee0bcc17c800509d101ee17280a500f613a417c825105820cd401280550416026c0d1807d0ae21194234846f097a03da057c24b015e16442744051813202ec05c80510a7906b608981d8834707ac2f881e881ef0b4c18583090c0e013e02780f683430be41474173846e11ec284811b064e0574256831706320b7a0aec23708f61424204858a828f0a6c25d84bf0a1211ac2914069818a01a2093c0a3086d03ee2db83b681df081c1db4013812602ea001c003024e000c00983bf01f60f3c0d7854d03660572065c2e50195028e0dd80ff0a31000e0098003014606fc04c83a6814703bc0d1400581320af2001c01307a2004c00180a30346130c2c8824b0132160c0f4822b045a00140a340a38026000c05184c309d602641df854b0a9a057627382cd0341028e00983cf014503a601880448027004c0744101848e00d42bb839304c903a627883ad09bd004e0748012802300a400880bb0a7e00540ae40e98006130c27883a9075613b427480ad8282160a013c1410afa0f541c08249015a1184022401381d206fc1e984f1099e056c1d483ab09da13a40138099068e0d8c009842b095e0edc19a802500aa05cc08080b9002203b603b800881d3000c07481ff035a01ee04c82bf0496160c0f482bd033e03b40a38045000b001c002803100f503a627880e9037e08c404c82bf048e0984275811d09cd09861ce84d509a20b9416682370c1908c61d584e881d3000c10284f1066a009402a83ab098613a404c855f0ade10dc15e80ff01d20c1416b80ce835b06b41d483ab09f107fe26483a9098d06fe00184c28233046425a41b78a1a0ca202dc2930611004e1cd805a8007000c1e7800307a20e7427584ef00e2004a0d9c2470aee0aec1e4802707a906b627f83af09f5019e0f4806703f90466214811883270b440c941a389d20ebc27641a1873a0676172817a824f137c1d884ec81f7137c1d984e88007000c27840ab81d60af202dc11b0341015610484dc804b082c2654003875a137c1d4800309d9004e17283630b7e1842001c01302b602941d5819d00060efc02a857d058e05040f381eb015a068c03e804500de0f540898141048e0b1c052839f004a0e540b1801b00e2075c2138403016a0b3c16884f280ab06742674013814a0eac0ce8003077e0e741c480ab004e049c2be82c70282004c0f381eb01e6068c15c810d01f6015418982dd09ce0b440bd405580aa016c0b1412787120e741cd84d105a20d2424d8193046e16ca055c389077e0f52001c4d30afa050405582490a5e0cec0f380ad0006068c022806f0066049c0db8162833b067403881f307360e7c08d834b03ae109428581a186c60c920cec4ef00e207cc1ce839f0236075c21383d307d2184427541978a36075a0cac34b0649064e11b858482fb14440fa417b846e0d8c2e041778bea095a0bac11b03da055209cc3150482151c0fa4111877e08c2086c0ad026a0112029c053013708340b581750136043424f81390326044206cc0d9016504e60d9836d02f50446106817502d6043424f83e7093a0444106811302ee046c0ca411189da04e4277410d813608340b58175022204340cb853f033a048c1f3817d018609f20cec111099d065e25584ce821b0444106816b02ea07fc061810c832b06940d981ac822305ac1068111032a065c0ff80c3036613ba0cac111013608340b58175032a05ea0cbc111013608340b58175032e06540be4197834a0844088811303420eec0cb419586da13ba0c9c2110bcd044610685e7042206841e5409b841a0ccc0b5817504e2179c10082110186026c0be817b06b6044c0d281b3032a04440c98387093a06841e5819789fa0fe42714193813605ac1068201018605cc140411182d6083410080c302ea04361f384ce813708340ba816b0402030c1f384cf0236026c10685e7042205ac02984ed027212740d082ac81370ccc138836b09dd014e0cb811b0776065c106816b02ea13bc02981a5021a05da029c20d000a05ac0ba8197077613bc1b1817308fa097c086817702fa044404d8129032616d40df841100a6016c23d858f04ce139a086c10d04c1065e23e84ce82e705ac0ce8143022205cc23e8197099d0676106833302d6050c0ba837b033a05ea13cc07105ca0b3c1da84b5095e10a422e85a884c30834199819702e6098419d833d06ae091c13882790bce05ac106833304e209fc0ba837b03460e1405180fb094109860ba8113041a0ccc0b5819702e60dec130835d0816083426f84e70b1e120c2158429095e08841da806b05ba0b942b680d084c305ac106819d893a067419d4197841a05d41dd826102d61274089817b09de06941b8819708350dc624e834b06c6177c1ad821106de13c41c784910a4e11ec2e14261824605ac0ba820d02f60eec2fe828104c213ba140c16b02ea08340bd833304e2179c1c1837084c30eec106816b022605d40bd834b06c6048c0fd853f032a06fc26f805300b60fc41a2858f0466139c140826105e2028a1f8c363090610ac21484af07e109f613e80ce879b121425b83cd0c0208fc2f2440f8a0a0f1a0cbc1970709) (ReplayFast.packedGroup 6 0x4e202dc20d00f5012e00184968087000c24a403f8bae0c5430940278382075200ec3490039008e1b18237076e12bc22e842b0c4d007611b83630c360d1200cc375067e02a2009c005098613ac03882cf007e0b942d38205004a015419a82090026044c0e680190422039c277811b022e0484267853304f600741ae8179056e112a00ec2e50c1e0ed409e831b047212a4257840108e20fec22e802300860a7414f80f507b20f8c1f98269032206241aa4019859e0b942d381cd0226009419a805500a608241028071003213bc08d84cf0a6609ec08b8121003a0d741b0817902fe112c01c82d50012017c23b401d85ca173c30783b5027a13a418d8239046e12a4257840108e212ec27383fb08ba008c1e283c7053a0a7c07a80f105e60aec1f183d9048e09a41f9837d09d90066038836305ca0ed409e84af08e212ec22e802680270014275803f09860b3c17285a7004a0cd402a80530412081c0388279002610b423884bb003a133c02584ef0a66016c108804306c20d9c0308019030208640c884df0c2e13a40f485e3013a01140f2800880c301c416782e5002611c407a80610841006629883f7003217fa02dc35d078a0f1c1b7835107320a0c18680f506ce129c1bf818f09da125416384de8097001426184eb007e01061b18278803b0014261807109d60b3c01f82e5002612ec2388411080209e4252804106c6010c107836106ce012c0c2818d05a6053c0a882f7003a0c7422682af038e065a025c3e5094e115c02d404385fa035430f404180e20b3c17280130802129425d8279078a0f1c2a8836f06a213a4107836709ce129c1bf857709d9008e16782af061a02dc025827504a60a4c01183ef08ad00fe26180a104de029c2774027859e17fc1e383c505fa0de41b9802702ce139c18680f50469009e2e984e9078e175c17985d909d9006623184290b55004e28082c8800b0014278400b8a7610ec122400589d60064102825109d2002c172800509be02940e08027006a0f5408084ed062a00fc2a78113024604940e5800900d6004a013c20504a213a417283b9096611d4257845d095212dc28784e7059a08dc17380af099603dc10682f3057a0aec272807d0496084c0e4827307890066002800b00320b0416684e909ce00d41ea8101004e153c0dc81250246058c0048149012602ec0208043017a01dc0834027858213a416684e7020213b418a84dd00aa152423f80ec8033002c00284df03820b94052802709d20944012820b00aa0cd402980c1006a0f542a780a3024a0064004824d0aca0e0402240c189d20a6c17c84e70492051c30b80f706de043a013c00b000a137c0e082e5004e01cc105856705d2072c13684af0226137422e82e709ce00d408c40278016001426f81c105ca132c01384e7006a0f5408084ed062a00fc0dc854f0aae04940648008807f137402a811f06d20d640e540278996002c00284df03820b9411b80af023a00fc2728335042616ec1218615095212bc25d843108ba10ac1e2821703ee07e406d82a70b160d4c06083a1004e0744203832906ce0f7a01fc03f00a6002208ec029024a04662a783d4815f137402a811f06d2152405784ae821f11bc23283fb03420cbc084c33909d903b601a811f06d20ca411982a50b8e0a841cb84e50aae058c0878149033e07ea064c077002502be215845d09120a9a056c109026d026e03a823b011a146c157408d80ea06f2034c1b102d1002e00584ea809f0d8c1a583b508fe1892013c50f096e103c24b402183f60324100400b85ca001426f80270432086c05281c104be147400584e905f20b0414d804f08de119425b83fb03420f0c19785f909d9002e00284df0382097c28e84cb004e084c27284cf05ca026c029816f00d2086410d80a5007e0024005811b011a13b40a284e7059a0d3411b80ad015e104422082f300420aec11f825504b20a14095836100da14da010c15102aa00840d540af859a02b4238804e811b07040978343011a10b424381e10c42158a046c343062a046c0e0808c8137137402a8119077101a60028027014a137c267825f038214741728219043601a417b83c102360d2c1b1838b076a069c257860908560d92034c2e502360d2c1b183b5096a12bc2598429085611d4110832b054a013a013c2e500d213a417c82c10536154401384bb097e139c284846b08ea02ba034c00505ca133c26f80a50382097c03482f305ee026c08d80ed0a0211ec2898221076a01b403a83670c060fd42ea82bb069a091c27340ed885a125c03e82bc8137026c27640698382147417283c7098212fc2178475092e177424a807d09da04b42a584e7059a01a2073c38907a9036e03684148193039c06440af86120a9c0d082830b9502b616681728137046c0e085dd06860c54216808d8a0211ec11085d507e901ee062816d04e101a6069804e803314e400c826280c3012c186403f80ee00fa027c30b009e0c2202bc07901d900fe0498068804f0be417281470aa10016278800503b6009c276803f003600d412584e70b220184274403f804e00fc1268057004e00fc27484ed015e139c0e78113023e153c26e406184820d04052829b058608dc0e78257022e048421f844108ca142429d82b30556036c030808c804f02b401340578b620f5429c826500320e5c198403f8132)) (q (ReplayFast.packedGroup 6 0xc409a814109d217a42f180450276002200ac4df0296001400a82b101aa03cc018810a801b004c1b1800105ca004400181c1001a00d400a823f0032047c02a83bd095212d42578465085210ac136830f00d6037c05d84e900fa0b0429d4019801a00d4000802d0286018c035803301d6025c00c84e9066a0a5a019c143026202f407180f9057a082c14b84e8805b00340088015006a0704009836300020cc42ab809f02c6044c0048065005a02ec0358077041608a429a402d811e024c27480d5058203c406680ff008900660a180c901ca037405e400d8382004c1b1800105ca0044261804900e20b3c00680a9027a026c274842d090e10042388555003200b4025807d01e900b603882e506c60b3c09e84710aaa1244200842d04f202a4051821f00860c7c3074019867e0c540418377009900460008007828a04ba000c00300260d8c00084df035e004425480ef0a6a0edc272820500aa001c0fe81350446050c02281030066048c01b805c8023121425b809904220f142eb80108003004c1b181c1000201240d7801900e6082c29a84b5085209b40ec811301f9006601a814f0bc201ac03c80770aae06940128405003212d40768429035a00f2012c055004900060ed8013007202bc01684e5066a06bc1098405095212d42148000807307040098363023e015416c8434805b034400381fd0402066c01681390076043c07080ce805b04ac16d811d02220462003c0d1018603140638143000e0024016803900d20114081812300b9019e26180130562003411784df08ba02c4018806680ef01e403b8008802b00d40a280b504ca06bc00a812c81c3040c07040cf819e132a081c1030995043e08784ca825704ac26540f981f2132a01bc037099500e601c84ca80f301e426540ff81fe132a03bc077099500ee01d84ca818f031c26540c38186132a062c0c5099504be1df812e80a70efc1c24031844a13c2012c053004900560188014808f011c01240218586008208cc11909e1000625b84310386081c00180010a29034606884ca80f7145420f821300f5047608e852082af04842bf4155862a0d0411b82fa82a30b942e440cb86c6140c0654125802603042734069824a01a2082c2e507790246048800881fb00d420284a90a1e0cc40b08143025203f4082807d01d603940e480c909c9053e2b684ca829b12bc215828a814f01b4053409d84160bb403980ac808702741c78183030a010a0a4c0a707c1034e17a828f056a034c2c6414786c6101423f8194804f01c4176820b055e146c01340a186d208dc038811f0142064c1d283a1036e09b2050c11f06d2118c22f84290a16028413641458712004a014c2cb053600a2029c05309b9027e04f84dc800f001c26e40c9819213720a1c3d709b9041e08384dc80d301a426e406f80de137202ac16f00a905062f384dc827f06a426e413b83ca137209cc44b09b904de2ad84dc806f00dc26e41318362137201cc03909b900ee01d84dc824b049426e40d1841a137204ec18f0322010a002c4df000a133a032c0bd00ca02fa02dc391030e0e32029c56d066a011c029812b021e016c0044081846e0d8c0bd83b507420204257405985ca0ed200ac2650a72098c02c80148133042c04e81e6801b0b3c006822e805300340c94017884e10941f4850b0c4d005600b80be80230dbc12d400589d202642a18005001200542c480d10021005601485c500a200542c4853f066100162748003013217a4098803506420012098c4e90b2a034606d80d10b21027e014809e820b00d405e40b7820a03f4022404183e6046c02040058b8a0264002853c816b099413b8262809b028c10f402f805e011200fc41307d6007c05a80b700fa01340ab81ea81070ec4041407b875a01ea006c1ef0019009e0f78026825f0c1c1ea412d860e0a62082c10509d503f607e84ea82570bbc2754127862213aa091c29509d5048618184ea823b0c04275411985fe13aa087c2f109d5040e08184ea81ef037c06c408786c60d2c043402f805e0592073c0e701ee17340f34101896e0f34080402184820ebc29d828703e9001e003816b00a60082066c2ed00e6082c10e40c185ca0d2411b8363019a0e84060410b8b2e13b2083c47d09d9040619b84ec81e703cc27640fb8afa13b207bc41b09d903d62a584ec81e304fc27640ed827613b2073c14309d9037e12384ec81b7050427640d9867a13b206ac32d04990346196824a819b0b340ce40a585c2029205cc2c3004502b62dc8572800300040e9408782360352040c42b00ad018e01a80de80af0d8c1a48322808f0cd402a805300ae083402980d1019a00e40628008807b00d40b0400f8692004a005c0810015003604380710382000c22c84630a1e119421483eb044e078429d81d7016a02cc051818d03e2003402383ed007a090420680ac800302e400781f703f20f141a9810b00c60002056c14d0159035630283a301f503260fe81710405004e277854d079e056c00940c18b360ed205cc21503ee062c1e240af83821472048c09101710016082800480df01bc2ae815e815316ec28b8514814f04841ed40238692008a052c29d0551028e06a80d8810707740ef81330262020a050c3a3065100fe19f803e8027000c009409d8252078a03dc4b70a1e103c0cc406180ea0ff202fc3af0682) (ReplayFast.packedGroup 5 0x16001c004800509860004267811b00260d2c00180c105ca0d8c08281b5010e02b4257846b04be01ac03a806d08560d141af811504720a9403080510a0e10ec0a984e88017001c0048001099e004c1b1814d0209001e00084cf0026001c1458009002610ac2578150800f002400084cf00260b94027800d000a130c19a8007001201541028001099e004c005801b001e137c09b8031012a03a2007c23902360b940da847508d6032c1b1824f0696000c0f6822102a20a8c15284a9096a12bc258850f082610ac245804302ea05641af8129034e03dc06984e8801b0494004400b80260004267811b00120b940da846b06c60d2c0018059009e12bc2588233047210ac245826704c606541af8283047e037c1d0839100b613a40d382f505820aca003c007001300142618001099e046c009834b06c602740a78009004a011c16e8127009e08cc11b84e70056099a004c00509860004267801306960d8c08d809d029e06bc001825d05b210140438147003a12a412f83a309ce12dc00481d900d6039c0484009805601e405f400580260d8c00084cf041e139c0f980710236000c0098041000a13a400581d70012107a005c001099e046c00980030746065423c8009820206ba002c001099e004c02081f3041e01c408d834b00060b142a0823b0472001411081d709be0e8c0e281c7032a115423c8483085611941f5801f09260a4402d808507c202cc06b8570800b0b14107807102360d2c001841f084e109423283e90a160294171819506ca002c30140018002139c00980c10002139c11b8009000a0c5400981af00ae0f3423c4005801200140e0800109ce003c11b8003002603041b181af001a130c262807105a20284013807b002e008c04084e50b56023410282eb05c2044c08b80110286030c09080ab03f900460b2815f003604a41ff807d00fe0afc283823f02ee182a006c0c102ae003400e8055004a050c04f400d8226047c037814301e200ba004c0050002139c009814509d2092401482c3098603041b18009035e0364084808101e20b7417582e100a602dc1a78047089a02e4053801c80130b0c0e782410042017c0aa8089011604cc1468148800b0004273814b0026137c00484c3000a0ac4124836301f600842c9805e80130004273801300e200242748249051203ea004c00109ce004c006801104220b44038823701420d8c01f802301b60cd40868595020e0022008c00d0002139c0098363021605f404c400d8002139c00980c1035d002609f800880030004008800d09be0054261804907ba081419a805500ce))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1966552 : (runProg 5 (evenMask 217) (s1966552,get4 s1966552 0) p1966552).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h32 h50 h60 h61 h62 h96 h122 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u126 := (R u62 Z3158 62)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3909 u32 32) u96 96)
  have u67 := (R (R Z3910 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u39 := (R (R Z4068 u32 32) u96 96)
  have u103 := (R (R Z4069 u32 32) u96 96)
  have u124 := (R (R (R Z4076 u32 32) u60 60) u96 96)
  have u106 := (R u124 (R u122 (R u121 Z2975 121) 122) 124)
  have u90 := (R u124 (R u122 (R u121 Z2976 121) 122) 124)
  have u116 := (R u128 (R u124 (R u122 Z3089 122) 124) 128)
  have u108 := (R u128 (R u124 (R u122 Z3090 122) 124) 128)
  have u92 := (R u128 (R u124 (R u122 Z3091 122) 124) 128)
  have u26 := (R (R (R Z4019 u32 32) u90 90) u96 96)
  have u42 := (R (R (R Z4070 u32 32) u96 96) u106 106)
  have good : Claims4 f s1966552 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R Z1498 u89 89) u125 125),Z3433,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨Z497,Z1957,Z3782,Z497⟩,⟨Z797,Z2412,Z797,Z797⟩,⟨Z1129,Z2839,Z1129,Z1129⟩⟩,⟨⟨Z160,Z1590,Z3564,Z160⟩,⟨(R Z541 u67 67),(R u57 Z2076 57),Z3854,(R Z541 u67 67)⟩,⟨(R u50 (R u26 Z884 26) 50),(R u50 Z2560 50),(R u50 (R u26 Z884 26) 50),(R u50 (R u26 Z884 26) 50)⟩,⟨(R u71 Z1174 71),(R u57 Z2926 57),(R u71 Z1174 71),(R u71 Z1174 71)⟩⟩,⟨⟨(R u71 Z321 71),Z1773,Z3653,(R u71 Z321 71)⟩,⟨(R Z621 u5 5),(R u42 Z2224 42),Z3886,(R Z621 u5 5)⟩,⟨Z952,(R u50 Z2650 50),Z952,Z952⟩,⟨(R u57 (R u26 Z1239 26) 57),Z3231,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z1866 u108 108),Z3713,(R u1 Z389 1)⟩,⟨(R u71 Z739 71),(R u62 (R u42 Z2335 42) 62),Z4038,(R u71 Z739 71)⟩,⟨(R (R Z1020 u92 92) u116 116),(R u62 (R u50 Z2758 50) 62),(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨Z1365,Z3325,Z1365,Z1365⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u62 (R u26 Z1518 26) 62),Z3469,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z509,Z2028,Z3787,Z509⟩,⟨(R u1 Z814 1),(R Z2456 u64 64),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1143 7),Z2859,(R u7 Z1143 7),(R u7 Z1143 7)⟩⟩,⟨⟨Z181,Z1595,Z3570,Z181⟩,⟨Z552,(R (R u42 Z2140 42) u58 58),Z3873,Z552⟩,⟨Z917,(R (R u50 Z2566 50) u58 58),Z917,Z917⟩,⟨(R Z1204 u32 32),(R u57 Z3010 57),(R Z1204 u32 32),(R Z1204 u32 32)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z1813 u67 67) u97 97) u103 103),Z3661,(R u7 Z340 7)⟩,⟨(R Z647 u69 69),Z2230,Z3959,(R Z647 u69 69)⟩,⟨(R Z969 u67 67),(R u50 Z2659 50),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u57 Z1248 57),(R u128 Z3245 128),(R u57 Z1248 57),(R u57 Z1248 57)⟩⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3719,(R (R Z436 u89 89) u105 105)⟩,⟨(R u71 Z746 71),(R u62 Z2345 62),(R (R Z4071 u32 32) u96 96),(R u71 Z746 71)⟩,⟨Z1051,(R u62 (R u50 Z2771 50) 62),Z1051,Z1051⟩,⟨(R (R (R Z1390 u89 89) u92 92) u123 123),Z3337,(R (R (R Z1390 u89 89) u92 92) u123 123),(R (R (R Z1390 u89 89) u92 92) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1553,Z3509,(R u65 Z63 65)⟩,⟨Z522,(R Z2033 u39 39),Z3827,Z522⟩,⟨(R (R Z859 u89 89) u113 113),(R u128 Z2475 128),(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,⟨(R u7 Z1149 7),(R Z2885 u64 64),(R u7 Z1149 7),(R u7 Z1149 7)⟩⟩,⟨⟨Z185,(R Z1604 u96 96),Z3589,Z185⟩,⟨Z568,Z2170,Z3877,Z568⟩,⟨Z932,Z2615,Z932,Z932⟩,⟨Z1209,(R u57 Z3014 57),Z1209,Z1209⟩⟩,⟨⟨(R u71 Z365 71),Z1819,Z3670,(R u71 Z365 71)⟩,⟨Z704,(R u42 Z2238 42),Z3987,Z704⟩,⟨Z992,(R u37 Z2703 37),Z992,Z992⟩,⟨(R u26 Z1302 26),(R u128 (R u124 Z3296 124) 128),(R u26 Z1302 26),(R u26 Z1302 26)⟩⟩,⟨⟨(R u42 (R u26 Z456 26) 42),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3759,(R u42 (R u26 Z456 26) 42)⟩,⟨Z765,Z2370,(R (R Z4078 u32 32) u96 96),Z765⟩,⟨Z1104,Z2807,Z1104,Z1104⟩,⟨Z1402,Z3382,Z1402,Z1402⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1571,Z3546,(R u65 Z71 65)⟩,⟨Z529,(R Z2061 u103 103),Z3833,Z529⟩,⟨(R u26 Z875 26),(R u57 (R u50 Z2497 50) 57),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u71 Z1167 71),(R Z2908 u116 116),(R u71 Z1167 71),(R u71 Z1167 71)⟩⟩,⟨⟨Z290,(R u50 (R u42 Z1729 42) 50),Z3620,Z290⟩,⟨(R (R Z595 u92 92) u108 108),Z2214,Z3881,(R (R Z595 u92 92) u108 108)⟩,⟨Z945,(R (R (R Z2641 u113 113) u116 116) u123 123),Z945,Z945⟩,⟨Z1221,(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64),Z1221,Z1221⟩⟩,⟨⟨(R u71 Z369 71),Z1843,Z3707,(R u71 Z369 71)⟩,⟨(R u7 Z722 7),(R u101 Z2317 101),Z3995,(R u7 Z722 7)⟩,⟨Z996,(R u101 Z2742 101),Z996,Z996⟩,⟨(R (R u26 Z1313 26) u58 58),Z3319,(R (R u26 Z1313 26) u58 58),(R (R u26 Z1313 26) u58 58)⟩⟩,⟨⟨Z477,(R u101 Z1934 101),Z3775,Z477⟩,⟨Z785,Z2388,Z4142,Z785⟩,⟨Z1124,Z2815,Z1124,Z1124⟩,⟨(R Z1470 u61 61),Z3388,(R Z1470 u61 61),(R Z1470 u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z1499 u89 89) u125 125),Z3437,(R u65 Z21 65)⟩,⟨Z499,Z2011,Z3783,Z499⟩,⟨Z799,Z2415,Z799,Z799⟩,⟨(R u7 Z1135 7),Z2843,(R u7 Z1135 7),(R u7 Z1135 7)⟩⟩,⟨⟨(R Z164 u3 3),Z1591,Z3566,(R Z164 u3 3)⟩,⟨(R Z545 u67 67),(R u42 Z2126 42),Z3861,(R Z545 u67 67)⟩,⟨Z891,(R (R u50 Z2562 50) u58 58),Z891,Z891⟩,⟨(R u71 Z1175 71),(R u57 Z2927 57),(R u71 Z1175 71),(R u71 Z1175 71)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z1787 u3 3) u33 33) u39 39),Z3654,(R u71 Z330 71)⟩,⟨Z628,(R u42 Z2225 42),(R (R Z3945 u32 32) u96 96),Z628⟩,⟨Z958,(R u50 Z2651 50),Z958,Z958⟩,⟨(R u57 (R u26 Z1242 26) 57),(R (R Z3232 u61 61) u64 64),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z1868 u108 108) u116 116),Z3715,(R u1 Z392 1)⟩,⟨(R u71 Z740 71),(R u42 Z2340 42),Z4046,(R u71 Z740 71)⟩,⟨(R (R Z1021 u92 92) u116 116),(R u62 (R u50 Z2764 50) 62),(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨Z1367,Z3327,Z1367,Z1367⟩⟩⟩,⟨⟨⟨Z35,(R u62 (R u26 Z1519 26) 62),Z3500,Z35⟩,⟨Z512,Z2029,Z3801,Z512⟩,⟨(R u1 Z817 1),(R Z2458 u64 64),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1145 7),Z2862,(R u7 Z1145 7),(R u7 Z1145 7)⟩⟩,⟨⟨Z182,Z1597,Z3572,Z182⟩,⟨Z558,(R (R u42 Z2141 42) u58 58),Z3874,Z558⟩,⟨Z919,(R (R u50 Z2567 50) u58 58),Z919,Z919⟩,⟨(R Z1206 u32 32),(R u57 Z3011 57),(R Z1206 u32 32),(R Z1206 u32 32)⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z1814 u67 67) u97 97) u103 103),Z3663,(R u7 Z341 7)⟩,⟨Z680,Z2232,(R (R Z3965 u32 32) u96 96),Z680⟩,⟨Z970,(R u50 Z2660 50),Z970,Z970⟩,⟨(R u26 Z1289 26),(R u128 Z3246 128),(R u26 Z1289 26),(R u26 Z1289 26)⟩⟩,⟨⟨Z440,(R u101 Z1891 101),Z3722,Z440⟩,⟨(R u71 Z748 71),(R u62 (R u42 Z2346 42) 62),(R (R Z4072 u32 32) u96 96),(R u71 Z748 71)⟩,⟨Z1054,Z2783,Z1054,Z1054⟩,⟨(R (R (R Z1391 u89 89) u92 92) u123 123),Z3339,(R (R (R Z1391 u89 89) u92 92) u123 123),(R (R (R Z1391 u89 89) u92 92) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1566,Z3515,(R u65 Z64 65)⟩,⟨Z523,(R Z2034 u39 39),Z3828,Z523⟩,⟨Z864,(R Z2483 u108 108),Z864,Z864⟩,⟨(R u71 Z1161 71),(R u128 Z2893 128),(R u71 Z1161 71),(R u71 Z1161 71)⟩⟩,⟨⟨Z186,Z1712,Z3606,Z186⟩,⟨Z569,Z2191,Z3878,Z569⟩,⟨Z935,Z2616,Z935,Z935⟩,⟨Z1212,(R u57 Z3015 57),Z1212,Z1212⟩⟩,⟨⟨(R u71 Z366 71),Z1831,Z3689,(R u71 Z366 71)⟩,⟨(R u7 Z710 7),Z2241,Z3991,(R u7 Z710 7)⟩,⟨Z993,(R u37 Z2716 37),Z993,Z993⟩,⟨(R (R u26 Z1310 26) u58 58),(R u128 (R u124 Z3307 124) 128),(R (R u26 Z1310 26) u58 58),(R (R u26 Z1310 26) u58 58)⟩⟩,⟨⟨(R u42 (R u26 Z459 26) 42),(R u37 Z1906 37),Z3760,(R u42 (R u26 Z459 26) 42)⟩,⟨Z771,Z2382,Z4107,Z771⟩,⟨Z1115,Z2808,Z1115,Z1115⟩,⟨(R u26 Z1408 26),Z3384,(R u26 Z1408 26),(R u26 Z1408 26)⟩⟩⟩,⟨⟨⟨Z141,Z1572,Z3550,Z141⟩,⟨Z531,(R u57 (R u42 Z2067 42) 57),Z3835,Z531⟩,⟨(R u50 (R u26 Z879 26) 50),(R u50 Z2551 50),(R u50 (R u26 Z879 26) 50),(R u50 (R u26 Z879 26) 50)⟩,⟨(R u71 Z1169 71),(R u57 Z2920 57),(R u71 Z1169 71),(R u71 Z1169 71)⟩⟩,⟨⟨Z293,(R u50 (R u42 Z1732 42) 50),Z3644,Z293⟩,⟨(R (R Z596 u92 92) u108 108),(R (R (R Z2217 u105 105) u108 108) u123 123),Z3882,(R (R Z596 u92 92) u108 108)⟩,⟨Z947,(R (R (R Z2642 u113 113) u116 116) u123 123),Z947,Z947⟩,⟨Z1224,(R u62 (R (R Z3183 u58 58) u61 61) 62),Z1224,Z1224⟩⟩,⟨⟨(R u71 Z370 71),Z1844,Z3708,(R u71 Z370 71)⟩,⟨(R u7 Z723 7),(R (R Z2325 u105 105) u125 125),Z3998,(R u7 Z723 7)⟩,⟨Z999,(R (R Z2748 u113 113) u125 125),Z999,Z999⟩,⟨Z1341,Z3321,Z1341,Z1341⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R u101 Z1937 101),Z3776,(R (R Z491 u90 90) u106 106)⟩,⟨Z788,Z2389,Z4146,Z788⟩,⟨Z1126,Z2817,Z1126,Z1126⟩,⟨(R (R Z1495 u89 89) u125 125),Z3390,(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1500,Z3439,(R u65 Z22 65)⟩,⟨Z500,Z2022,Z3784,Z500⟩,⟨Z802,(R Z2432 u103 103),Z802,Z802⟩,⟨(R u7 Z1137 7),(R Z2856 u103 103),(R u7 Z1137 7),(R u7 Z1137 7)⟩⟩,⟨⟨Z179,Z1592,Z3568,Z179⟩,⟨Z546,(R u42 Z2132 42),Z3866,Z546⟩,⟨Z902,(R (R u50 Z2563 50) u58 58),Z902,Z902⟩,⟨Z1182,(R u57 Z2928 57),Z1182,Z1182⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R (R Z1788 u3 3) u33 33) u39 39),Z3656,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨Z631,(R u42 Z2227 42),Z3948,Z631⟩,⟨(R Z964 u67 67),Z2653,(R Z964 u67 67),(R Z964 u67 67)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R (R Z3233 u61 61) u64 64),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z1869 u108 108) u116 116),Z3716,(R u65 Z415 65)⟩,⟨(R u71 Z742 71),(R u62 (R u42 Z2341 42) 62),(R (R Z4050 u32 32) u96 96),(R u71 Z742 71)⟩,⟨(R (R Z1022 u92 92) u116 116),(R u50 Z2765 50),(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨(R (R Z1388 u89 89) u92 92),Z3328,(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1534,Z3505,(R u1 Z38 1)⟩,⟨(R Z514 u3 3),Z2030,Z3823,(R Z514 u3 3)⟩,⟨(R u65 Z840 65),(R Z2461 u64 64),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1146 7),(R Z2880 u64 64),(R u7 Z1146 7),(R u7 Z1146 7)⟩⟩,⟨⟨Z183,Z1598,Z3574,Z183⟩,⟨Z560,(R (R u42 Z2142 42) u58 58),Z3875,Z560⟩,⟨Z922,Z2594,Z922,Z922⟩,⟨(R Z1207 u32 32),(R u57 Z3012 57),(R Z1207 u32 32),(R Z1207 u32 32)⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z1817 u67 67) u97 97) u103 103),Z3665,(R u7 Z342 7)⟩,⟨Z701,(R u42 Z2234 42),Z3982,Z701⟩,⟨Z973,(R u50 Z2663 50),Z973,Z973⟩,⟨(R u26 Z1293 26),(R u128 Z3247 128),(R u26 Z1293 26),(R u26 Z1293 26)⟩⟩,⟨⟨(R u42 (R u26 Z450 26) 42),(R u101 Z1892 101),Z3756,(R u42 (R u26 Z450 26) 42)⟩,⟨(R u71 Z751 71),(R u62 (R u42 Z2348 42) 62),(R (R Z4074 u32 32) u96 96),(R u71 Z751 71)⟩,⟨Z1058,Z2795,Z1058,Z1058⟩,⟨(R u26 Z1396 26),Z3351,(R u26 Z1396 26),(R u26 Z1396 26)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1568,Z3524,(R u65 Z69 65)⟩,⟨Z525,Z2055,Z3829,Z525⟩,⟨(R u50 Z868 50),(R u57 (R u50 Z2490 50) 57),(R u50 Z868 50),(R u50 Z868 50)⟩,⟨(R u71 Z1163 71),(R u128 Z2894 128),(R u71 Z1163 71),(R u71 Z1163 71)⟩⟩,⟨⟨Z187,(R u42 Z1723 42),Z3610,Z187⟩,⟨Z570,Z2193,Z3879,Z570⟩,⟨(R Z938 u3 3),Z2618,(R Z938 u3 3),(R Z938 u3 3)⟩,⟨Z1215,(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64),Z1215,Z1215⟩⟩,⟨⟨(R u71 Z367 71),Z1839,Z3691,(R u71 Z367 71)⟩,⟨(R u7 Z713 7),Z2276,Z3992,(R u7 Z713 7)⟩,⟨Z994,(R Z2722 u61 61),Z994,Z994⟩,⟨(R (R u26 Z1311 26) u58 58),(R u128 (R (R Z3314 u96 96) u126 126) 128),(R (R u26 Z1311 26) u58 58),(R (R u26 Z1311 26) u58 58)⟩⟩,⟨⟨(R u42 (R u26 Z460 26) 42),(R u37 Z1907 37),Z3762,(R u42 (R u26 Z460 26) 42)⟩,⟨Z776,Z2383,Z4109,Z776⟩,⟨Z1121,Z2811,Z1121,Z1121⟩,⟨Z1447,Z3385,Z1447,Z1447⟩⟩⟩,⟨⟨⟨Z155,(R Z1574 u32 32),Z3551,Z155⟩,⟨Z535,(R u57 (R u42 Z2070 42) 57),Z3837,Z535⟩,⟨(R u50 Z880 50),(R u50 Z2553 50),(R u50 Z880 50),(R u50 Z880 50)⟩,⟨(R u71 Z1171 71),(R u57 Z2921 57),(R u71 Z1171 71),(R u71 Z1171 71)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R (R Z1763 u97 97) u106 106) u114 114),Z3645,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨(R (R Z597 u92 92) u108 108),(R (R (R Z2219 u105 105) u108 108) u123 123),Z3883,(R (R Z597 u92 92) u108 108)⟩,⟨Z948,(R (R (R Z2644 u113 113) u116 116) u123 123),Z948,Z948⟩,⟨Z1227,(R (R u62 (R Z3184 u58 58) 62) u64 64),Z1227,Z1227⟩⟩,⟨⟨Z386,Z1851,Z3710,Z386⟩,⟨(R u71 Z733 71),Z2329,(R (R Z4002 u32 32) u96 96),(R u71 Z733 71)⟩,⟨(R Z1017 u92 92),Z2753,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1363,Z3322,Z1363,Z1363⟩⟩,⟨⟨Z493,(R u101 Z1939 101),Z3778,Z493⟩,⟨Z791,Z2392,Z4158,Z791⟩,⟨Z1127,Z2819,Z1127,Z1127⟩,⟨(R (R Z1496 u89 89) u125 125),Z3424,(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u62 (R u26 Z1507 26) 62),Z3446,(R u65 Z31 65)⟩,⟨Z503,Z2025,Z3786,Z503⟩,⟨(R Z808 u96 96),Z2435,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u7 Z1139 7),(R Z2857 u103 103),(R u7 Z1139 7),(R u7 Z1139 7)⟩⟩,⟨⟨Z180,Z1594,Z3569,Z180⟩,⟨Z549,(R (R u42 Z2138 42) u58 58),Z3868,Z549⟩,⟨(R (R Z915 u90 90) u114 114),(R (R u50 Z2565 50) u58 58),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1201,(R (R (R u57 Z2929 57) u58 58) u61 61),Z1201,Z1201⟩⟩,⟨⟨(R u7 Z339 7),Z1799,Z3658,(R u7 Z339 7)⟩,⟨Z635,Z2228,Z3955,Z635⟩,⟨(R Z966 u67 67),Z2654,(R Z966 u67 67),(R Z966 u67 67)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R (R Z3234 u61 61) u64 64),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z1870 u108 108) u116 116),Z3718,(R u65 Z424 65)⟩,⟨(R u71 Z745 71),(R u42 Z2342 42),(R (R Z4067 u32 32) u96 96),(R u71 Z745 71)⟩,⟨(R Z1046 u5 5),(R u62 (R u50 Z2770 50) 62),(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨(R (R (R Z1389 u89 89) u92 92) u123 123),Z3333,(R (R (R Z1389 u89 89) u92 92) u123 123),(R (R (R Z1389 u89 89) u92 92) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z1552 u90 90) u96 96) u126 126),Z3508,(R u1 Z43 1)⟩,⟨Z520,Z2031,Z3826,Z520⟩,⟨(R u65 Z849 65),(R u128 Z2469 128),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1148 7),(R Z2881 u64 64),(R u7 Z1148 7),(R u7 Z1148 7)⟩⟩,⟨⟨Z184,(R Z1603 u96 96),Z3579,Z184⟩,⟨Z563,(R (R u42 Z2143 42) u58 58),Z3876,Z563⟩,⟨Z926,Z2606,Z926,Z926⟩,⟨(R Z1208 u32 32),(R u57 Z3013 57),(R Z1208 u32 32),(R Z1208 u32 32)⟩⟩,⟨⟨(R u7 Z343 7),Z1818,Z3666,(R u7 Z343 7)⟩,⟨Z702,(R u42 Z2236 42),(R (R Z3984 u32 32) u96 96),Z702⟩,⟨Z991,Z2700,Z991,Z991⟩,⟨(R u26 Z1299 26),(R u128 (R u124 Z3295 124) 128),(R u26 Z1299 26),(R u26 Z1299 26)⟩⟩,⟨⟨(R u26 Z452 26),(R u101 Z1901 101),Z3758,(R u26 Z452 26)⟩,⟨Z758,Z2359,(R (R Z4075 u32 32) u96 96),Z758⟩,⟨Z1076,Z2806,Z1076,Z1076⟩,⟨(R u26 Z1397 26),Z3359,(R u26 Z1397 26),(R u26 Z1397 26)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1569,Z3545,(R u65 Z70 65)⟩,⟨Z526,Z2056,Z3830,Z526⟩,⟨(R u50 (R u26 Z873 26) 50),(R u57 (R u50 Z2493 50) 57),(R u50 (R u26 Z873 26) 50),(R u50 (R u26 Z873 26) 50)⟩,⟨(R u71 Z1165 71),(R u128 Z2905 128),(R u71 Z1165 71),(R u71 Z1165 71)⟩⟩,⟨⟨Z287,(R u50 (R u42 Z1726 42) 50),Z3613,Z287⟩,⟨Z572,Z2194,Z3880,Z572⟩,⟨(R Z940 u3 3),Z2620,(R Z940 u3 3),(R Z940 u3 3)⟩,⟨Z1220,(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),Z1220,Z1220⟩⟩,⟨⟨(R u71 Z368 71),Z1842,Z3696,(R u71 Z368 71)⟩,⟨(R u7 Z714 7),(R u101 Z2304 101),Z3994,(R u7 Z714 7)⟩,⟨Z995,(R u101 Z2729 101),Z995,Z995⟩,⟨(R (R u26 Z1312 26) u58 58),Z3318,(R (R u26 Z1312 26) u58 58),(R (R u26 Z1312 26) u58 58)⟩⟩,⟨⟨Z467,(R u101 Z1932 101),Z3763,Z467⟩,⟨(R Z779 u32 32),Z2385,Z4110,(R Z779 u32 32)⟩,⟨Z1123,Z2813,Z1123,Z1123⟩,⟨(R Z1469 u61 61),Z3386,(R Z1469 u61 61),(R Z1469 u61 61)⟩⟩⟩,⟨⟨⟨Z158,(R Z1577 u32 32),Z3563,Z158⟩,⟨Z538,(R u57 (R u42 Z2074 42) 57),Z3841,Z538⟩,⟨(R u50 (R u26 Z882 26) 50),(R u50 Z2557 50),(R u50 (R u26 Z882 26) 50),(R u50 (R u26 Z882 26) 50)⟩,⟨(R u71 Z1172 71),(R u57 Z2922 57),(R u71 Z1172 71),(R u71 Z1172 71)⟩⟩,⟨⟨(R u71 Z320 71),Z1765,Z3652,(R u71 Z320 71)⟩,⟨(R (R Z598 u92 92) u108 108),(R (R (R Z2220 u105 105) u108 108) u123 123),Z3885,(R (R Z598 u92 92) u108 108)⟩,⟨Z950,(R u50 Z2648 50),Z950,Z950⟩,⟨(R Z1233 u96 96),Z3211,(R Z1233 u96 96),(R Z1233 u96 96)⟩⟩,⟨⟨Z387,(R (R Z1865 u108 108) u116 116),Z3712,Z387⟩,⟨(R u71 Z736 71),(R u42 Z2330 42),(R (R Z4035 u32 32) u96 96),(R u71 Z736 71)⟩,⟨(R (R Z1018 u92 92) u116 116),(R u50 Z2754 50),(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨Z1364,Z3324,Z1364,Z1364⟩⟩,⟨⟨Z496,(R u101 Z1940 101),Z3780,Z496⟩,⟨Z795,Z2411,Z4161,Z795⟩,⟨Z1128,Z2824,Z1128,Z1128⟩,⟨(R Z1497 u125 125),Z3432,(R Z1497 u125 125),(R Z1497 u125 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1966552 ok1966552)
