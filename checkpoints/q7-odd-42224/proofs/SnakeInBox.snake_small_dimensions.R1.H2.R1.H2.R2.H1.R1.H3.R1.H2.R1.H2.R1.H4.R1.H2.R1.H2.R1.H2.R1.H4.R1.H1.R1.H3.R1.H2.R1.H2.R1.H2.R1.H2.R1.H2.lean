import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s2305422 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 10201194520) (lf 286725) (lf 286725)) (lf 32438747504683) (lf 778319) (lf 13577312604388730732592)) (node (node (lf 2214731789) (lf 117659958689846) (lf 2214731789) (lf 2214731789)) (lf 106114751783081) (lf 123709622509769) (lf 3293455)) (node (node (lf 972861642219094152) (lf 16644694136) (lf 972861642219094152) (lf 972861642219094152)) (lf 1581245) (lf 12986944728738600452128) (lf 3547567)) (node (lf 123705863938201) (lf 125908377215173) (lf 132506789388457) (lf 3441009))) (node (node (node (lf 319495) (lf 109961632350236) (lf 319495) (lf 319495)) (lf 1417261) (lf 101553901283135817486237712) (lf 1810621)) (node (node (lf 15944596496403) (lf 126456320278586) (lf 15944596496403) (lf 15944596496403)) (lf 1499191) (lf 1794139) (lf 3195163)) (node (node (lf 51129237069845) (lf 125359358771296) (lf 51129237069845) (lf 51129237069845)) (lf 69823350956063) (lf 1062977070777794724) (lf 3244363)) (node (lf 1351717) (lf 57729796874309) (lf 15906726059) (lf 3383707))) (node (node (node (lf 79791760533807327459983364) (lf 109962437656616) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 3154468903) (lf 1540279456911376406) (lf 2040049)) (node (node (lf 47830836387863) (lf 13422362691) (lf 47830836387863) (lf 47830836387863)) (lf 66524816023607) (lf 15101305051) (lf 3424553)) (node (lf 1302559) (lf 140200551833775) (lf 62129454243941) (lf 3359067)) (node (lf 30239724216359) (lf 8560262142083443753096) (lf 16175177957) (lf 12482723847))) (node (node (node (lf 112711552966797) (lf 13892943916) (lf 112711552966797) (lf 112711552966797)) (lf 62125695688749) (lf 66526426882121) (lf 3449251)) (node (node (lf 31337759301641) (lf 126457259802696) (lf 31337759301641) (lf 31337759301641)) (lf 1548349) (lf 53332690001951) (lf 3473719)) (node (lf 18144022470681) (lf 869299194305052832) (lf 66528037642313) (lf 3424615)) (node (lf 57727112241189) (lf 5436448837) (lf 69826438324271) (lf 15301927012)))) (node (node (node (node (lf 9518817198302440767492) (lf 123155503644696) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 58827831894059) (lf 1827023) (lf 16175177905)) (node (node (lf 5435957257) (lf 131953610063926) (lf 5435957257) (lf 5435957257)) (lf 132503030833297) (lf 136903762043033) (lf 3490065)) (node (node (lf 32437673631771) (lf 123159530176596) (lf 32437673631771) (lf 32437673631771)) (lf 1548461) (lf 1892581) (lf 3162439)) (node (lf 8265006124671490523280) (lf 1630279) (lf 136905372803273) (lf 3539313))) (node (node (node (lf 1368199) (lf 117658213859356) (lf 1368199) (lf 1368199)) (lf 90671650296583557193433100) (lf 6241820693) (lf 210015244632158)) (node (node (lf 46730922074117) (lf 12885450816) (lf 46730922074117) (lf 46730922074117)) (lf 1396149973103861782) (lf 14967087323) (lf 3375389)) (node (node (lf 85835946946058649289785356) (lf 139653010145376) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 69823216705583) (lf 61029808136231) (lf 3211601)) (node (lf 55528088969221) (lf 99135754527523827993837576) (lf 62129722712165) (lf 3506559))) (node (node (node (lf 110512261243017) (lf 117659019165736) (lf 110512261243017) (lf 110512261243017)) (lf 11879702699) (lf 999917878962077846) (lf 1974465)) (node (node (lf 84023517438318590189256710) (lf 15033172035) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 35737953443865) (lf 15101305045) (lf 3162411)) (node (lf 6375596059) (lf 9371810785588751483038) (lf 66528037642343) (lf 3277151)) (node (lf 56628540137507) (lf 876621) (lf 15906676941) (lf 1105987))) (node (node (node (lf 9961593105864873607174) (lf 125355869110316) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 26941055115281) (lf 66526963769429) (lf 3547567)) (node (node (lf 84628054252200188107210772) (lf 14227767375) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 35738221912093) (lf 140202833862871) (lf 3391803)) (node (lf 53330676293663) (lf 46734412161093) (lf 108807751488355205487820872) (lf 3178857)) (node (lf 89462576903014139050622984) (lf 6241755205) (lf 9372026984762365821102) (lf 16643981319)))) (node (node (node (node (lf 2483101701) (lf 136349643374616) (lf 2483101701) (lf 2483101701)) (lf 10994736881380318601250) (lf 62127843418185) (lf 827477)) (node (node (lf 82209907429036952849055752) (lf 12482797626) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 8855301943827497287824) (lf 136903762026697) (lf 3326231)) (node (node (lf 10404369013426501148690) (lf 136353669906516) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 35738356244535) (lf 1892515) (lf 3375433)) (node (lf 2886000675) (lf 98531217821735768159698950) (lf 9150666052579048063176) (lf 3449251))) (node (node (node (lf 22541129293829) (lf 131951865233436) (lf 22541129293829) (lf 22541129293829)) (lf 90673421238059478307602444) (lf 120960776315028) (lf 17114718399)) (node (node (lf 117108525703317) (lf 116561118134336) (lf 117108525703317) (lf 117108525703317)) (lf 104465886920854) (lf 1810525) (lf 3391779)) (node (node (lf 85837127663781805736230924) (lf 139653278580836) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 106115691405495) (lf 13208364209916567142438) (lf 3391829)) (node (lf 11611185315) (lf 128106595147973) (lf 62129722662957) (lf 10469212167))) (node (node (node (lf 1155085) (lf 131952670539816) (lf 1155085) (lf 1155085)) (lf 12819226795) (lf 122060220711062) (lf 3162371)) (node (node (lf 118209782161559) (lf 16643981379) (lf 118209782161559) (lf 118209782161559)) (lf 1531963) (lf 14832804045) (lf 3391789)) (node (lf 14966595743) (lf 35738356260913) (lf 66527500754985) (lf 3408225)) (node (lf 88859811120685952352403462) (lf 12175328519692063703106) (lf 1957999) (lf 1695879))) (node (node (node (lf 1302663) (lf 139649520484396) (lf 1302663) (lf 1302663)) (lf 62125695672337) (lf 66526963769417) (lf 3227913)) (node (node (lf 88520954929301) (lf 15033172047) (lf 88520954929301) (lf 88520954929301)) (lf 12953559227) (lf 9371954918370892693662) (lf 3277117)) (node (lf 35736342732817) (lf 46734143692805) (lf 128108608659657) (lf 3457387)) (node (lf 89464347826477860678565896) (lf 15906513101) (lf 62129856716849) (lf 85772107743256)))) (node (node (node (node (lf 78582687194285503361908741) (lf 100066027552796) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 129205167055019) (lf 53331750363153) (lf 16712016089)) (node (node (lf 14026940553) (lf 116560715481146) (lf 14026940553) (lf 14026940553)) (lf 1540244) (lf 123709622395033) (lf 3473689)) (node (node (lf 119857371906203) (lf 126458199326806) (lf 119857371906203) (lf 119857371906203)) (lf 35738356211759) (lf 59930162274341) (lf 3490121)) (node (lf 1351843) (lf 1035945575865442438) (lf 1925227) (lf 3187075))) (node (node (node (lf 22541666230281) (lf 100066832859176) (lf 22541666230281) (lf 22541666230281)) (lf 8707709976289488437388) (lf 1761367) (lf 2089201)) (node (node (lf 1237015) (lf 126456722931776) (lf 1237015) (lf 1237015)) (lf 104465886920854) (lf 53332555767837) (lf 3260711)) (node (node (lf 8117414157133615939732) (lf 136355548954736) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 140200686117047) (lf 16040911047) (lf 3424599)) (node (lf 15369347237) (lf 7969930299079227113608) (lf 13429734148748914294828) (lf 11543085063))) (node (node (node (lf 24740957888517) (lf 102266124582956) (lf 24740957888517) (lf 24740957888517)) (lf 16040583343) (lf 48934106603545) (lf 3252619)) (node (node (lf 7896026205551489900678) (lf 116561655005256) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 1414164371814563866) (lf 1826911) (lf 3309873)) (node (lf 12819095703) (lf 11806208975238779502624) (lf 62129454227497) (lf 3514795)) (node (lf 127005875314855) (lf 1925327) (lf 69826572574823) (lf 14362402902))) (node (node (node (lf 1695919) (lf 109963377180726) (lf 1695919) (lf 1695919)) (lf 62126769446929) (lf 123709622509781) (lf 3162383)) (node (node (lf 88520954912905) (lf 15436734566) (lf 88520954912905) (lf 88520954912905)) (lf 103916399599773) (lf 53332690018337) (lf 3440961)) (node (lf 53328528744465) (lf 97926681115943860034904130) (lf 136904835915945) (lf 3285391)) (node (lf 1044928033423917192) (lf 15906480269) (lf 13577312605488510992464) (lf 102264782405656))))) (node (node (node (node (node (lf 286739) (lf 13892780056) (lf 286739) (lf 286739)) (lf 58827026571307) (lf 909391) (lf 16175194349)) (node (node (lf 5435957261) (lf 123157516910646) (lf 5435957261) (lf 5435957261)) (lf 132503030849705) (lf 136904298930391) (lf 3326223)) (node (node (lf 972865490711134344) (lf 17046683727) (lf 972865490711134344) (lf 972865490711134344)) (lf 12953559213) (lf 12986944728738332016672) (lf 3178821)) (node (lf 123708011454617) (lf 125908377247941) (lf 136904835899593) (lf 3457393))) (node (node (node (lf 581639) (lf 10469629980) (lf 581639) (lf 581639)) (lf 26941055131685) (lf 8855446076609906966672) (lf 15839494332)) (node (node (lf 46730922074131) (lf 131953878499386) (lf 46730922074131) (lf 46730922074131)) (lf 31339772698647) (lf 6376104027) (lf 3244315)) (node (node (lf 33537319477269) (lf 126458870415456) (lf 33537319477269) (lf 33537319477269)) (lf 34638576148527) (lf 1892455) (lf 3260747)) (node (lf 24741763391523) (lf 44535120437257) (lf 16040943787) (lf 3408255))) (node (node (node (lf 79791760605864921497911300) (lf 11274936360) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 7449468971) (lf 12617996333166656798742) (lf 2040033)) (node (node (lf 47832447000599) (lf 1695811) (lf 47832447000599) (lf 47832447000599)) (lf 31339772715033) (lf 14832853205) (lf 3457321)) (node (lf 2214846491) (lf 140200551833759) (lf 66527500755045) (lf 3195229)) (node (lf 56628003282983) (lf 647245) (lf 132507057823917) (lf 12483354682))) (node (node (node (lf 647185) (lf 116559775957036) (lf 647185) (lf 647185)) (lf 35737416622121) (lf 48934106505241) (lf 3457285)) (node (node (lf 18143619751945) (lf 131954818023496) (lf 18143619751945) (lf 18143619751945)) (lf 35738222026797) (lf 69825498701855) (lf 3506487)) (node (lf 35736342749213) (lf 565315) (lf 66528037642281) (lf 3457383)) (node (lf 26940786663433) (lf 6241787981) (lf 69826438291503) (lf 15436144742)))) (node (node (node (node (lf 1335431) (lf 125354526933016) (lf 1335431) (lf 1335431)) (lf 58827831861283) (lf 1958095) (lf 8892402629997261095088)) (node (node (lf 3288604689) (lf 136351656640566) (lf 3288604689) (lf 3288604689)) (lf 106114751733905) (lf 123709622493385) (lf 3195157)) (node (node (lf 32437539397651) (lf 125358553464916) (lf 32437539397651) (lf 32437539397651)) (lf 1548445) (lf 1925349) (lf 3211591)) (node (lf 1335331) (lf 56630687899719) (lf 136905372803241) (lf 3252619))) (node (node (node (lf 1630343) (lf 123155772080156) (lf 1630343) (lf 1630343)) (lf 90673421238059478307651620) (lf 12544200349672429617172) (lf 210015244632126)) (node (node (lf 46731190509573) (lf 109964048269376) (lf 46731190509573) (lf 46731190509573)) (lf 1396146674501730326) (lf 14832853147) (lf 3391773)) (node (node (lf 85837127537679366701088780) (lf 126459138850916) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 69823216705567) (lf 1612349146718330950) (lf 3244369)) (node (lf 10773348923200854310916) (lf 99135754527527676485877768) (lf 62129722712109) (lf 3539327))) (node (node (node (lf 756688309946753158) (lf 123156577386536) (lf 756688309946753158) (lf 756688309946753158)) (lf 12819243183) (lf 122060287959190) (lf 1843393)) (node (node (lf 84023517546408279781031942) (lf 15301640259) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 66524816023593) (lf 123709890928797) (lf 3195179)) (node (lf 6375596055) (lf 9371810785588483047582) (lf 62129454243913) (lf 3293535)) (node (lf 56628540203047) (lf 745551) (lf 15906676909) (lf 13422878792))) (node (node (node (lf 1187975) (lf 126455380754476) (lf 1187975) (lf 1187975)) (lf 62125695672361) (lf 53332287332377) (lf 3383707)) (node (node (lf 84628054252196339615170568) (lf 14228774996) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 1423171021246398492) (lf 140202699612375) (lf 3522875)) (node (lf 18143888220177) (lf 55530505183301) (lf 108807456308923179341512744) (lf 3211625)) (node (lf 89464347826477860678582308) (lf 5167947789) (lf 1974385) (lf 16644104312)))) (node (node (node (node (lf 4630585349) (lf 139648178307096) (lf 4630585349) (lf 4630585349)) (lf 102815948431523) (lf 62128917192781) (lf 2039929)) (node (node (lf 10805715085) (lf 109963645616186) (lf 10805715085) (lf 10805715085)) (lf 12684927125) (lf 119311307448473) (lf 3375385)) (node (node (lf 102815008792731) (lf 139652204838996) (lf 102815008792731) (lf 102815008792731)) (lf 35738356244527) (lf 1925283) (lf 3408201)) (node (lf 1306066984232058915) (lf 127008023060679) (lf 8855486620552901755048) (lf 3473785))) (node (node (node (lf 40133315338245) (lf 136349911810076) (lf 40133315338245) (lf 40133315338245)) (lf 130303739125925) (lf 118761551593620) (lf 17114587327)) (node (node (lf 14295441557) (lf 117660629778496) (lf 14295441557) (lf 14295441557)) (lf 12752183462) (lf 53332555817045) (lf 3424547)) (node (node (lf 88521223397525) (lf 131956831289446) (lf 88521223397525) (lf 88521223397525)) (lf 106115691405487) (lf 1612349146650951718) (lf 3424597)) (node (lf 15369281699) (lf 110514274869385) (lf 62129722466349) (lf 10470088732))) (node (node (node (lf 15944059559941) (lf 136350717116456) (lf 15944059559941) (lf 15944059559941)) (lf 16040452267) (lf 1777753) (lf 3187075)) (node (node (lf 118209782210711) (lf 17046683715) (lf 118209782210711) (lf 118209782210711)) (lf 34638576050203) (lf 14832803997) (lf 3522861)) (node (lf 10671579287) (lf 96716463925156082222497824) (lf 57731273269289) (lf 3440993)) (node (lf 100616656707747) (lf 1695949) (lf 62129856929895) (lf 14227767303))) (node (node (node (lf 1433735) (lf 102266795671606) (lf 1433735) (lf 1433735)) (lf 35737416572945) (lf 53332287234073) (lf 3326217)) (node (node (lf 84122774184073) (lf 15034081376) (lf 84122774184073) (lf 84122774184073)) (lf 12685107373) (lf 1843297) (lf 3350935)) (node (lf 53328528777233) (lf 55530236715013) (lf 132506789404873) (lf 3195245)) (node (lf 792726454291169416) (lf 14832738501) (lf 62129722695761) (lf 92369177608216)))) (node (node (node (node (lf 1105927) (lf 102265050841116) (lf 1105927) (lf 1105927)) (lf 129205167022243) (lf 62127843385361) (lf 16712007896)) (node (node (lf 1812111379) (lf 117660227125306) (lf 1812111379) (lf 1812111379)) (lf 1343636) (lf 136903761928345) (lf 3490073)) (node (node (lf 1286173) (lf 131955757547606) (lf 1286173) (lf 1286173)) (lf 35738356211743) (lf 13134568226422339960868) (lf 3539273)) (node (lf 11476983971) (lf 1646665) (lf 7315742763) (lf 3219847))) (node (node (node (lf 40133852274697) (lf 102265856147496) (lf 40133852274697) (lf 40133852274697)) (lf 1433647) (lf 52232775720983) (lf 2089185)) (node (node (lf 30238247673875) (lf 131954281152576) (lf 30238247673875) (lf 30238247673875)) (lf 104465886920854) (lf 53332555702301) (lf 3309863)) (node (node (lf 8117414157133615939724) (lf 139654083887216) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 105015911309487) (lf 15503777959) (lf 3473751)) (node (lf 1026915284316102818) (lf 8560226109437932765320) (lf 16175177963) (lf 11543830572))) (node (node (node (lf 42334217805837) (lf 105564659515436) (lf 42334217805837) (lf 42334217805837)) (lf 8781505959783715651750) (lf 53332287348809) (lf 3285391)) (node (node (lf 1253401) (lf 117661166649416) (lf 1253401) (lf 1253401)) (lf 104466222637226) (lf 53332690034775) (lf 3359031)) (node (lf 14966579351) (lf 11806208975238511067168) (lf 66527500738633) (lf 3539297)) (node (lf 127005875298467) (lf 1925339) (lf 62129856897071) (lf 15033171975))) (node (node (node (lf 927837191354318982) (lf 12214460470) (lf 927837191354318982) (lf 927837191354318982)) (lf 91882494582086001678942224) (lf 119311441764553) (lf 3211535)) (node (node (lf 720660063086346376) (lf 16107044943) (lf 720660063086346376) (lf 720660063086346376)) (lf 12685107373) (lf 53332689952801) (lf 3473729)) (node (lf 53330676293657) (lf 97926090784102505085681668) (lf 128108608430249) (lf 3309935)) (node (lf 1044931881915957384) (lf 1695823) (lf 13577312605488510992432) (lf 105563317338136))))) (node (node (node (node (node (lf 548883) (lf 116558433779736) (lf 548883) (lf 548883)) (lf 32438613270563) (lf 1712335) (lf 16175194289)) (node (node (lf 2214731785) (lf 125356540198966) (lf 2214731785) (lf 2214731785)) (lf 97318390276241) (lf 136903762043081) (lf 3408145)) (node (node (lf 972865490711117960) (lf 17047347326) (lf 972865490711117960) (lf 972865490711117960)) (lf 12953559197) (lf 12986944727638820388896) (lf 3195205)) (node (lf 8265006124671624773784) (lf 125358017413317) (lf 136904835899561) (lf 3482023))) (node (node (node (lf 1122439) (lf 13892812828) (lf 1122439) (lf 1122439)) (lf 26941055131661) (lf 1744981) (lf 2089087)) (node (node (lf 15944596496389) (lf 136351925076026) (lf 15944596496389) (lf 15944596496389)) (lf 34638307581975) (lf 6376087579) (lf 3277083)) (node (node (lf 51129237020685) (lf 131956428636256) (lf 51129237020685) (lf 51129237020685)) (lf 34638576148511) (lf 61029942616103) (lf 3342667)) (node (lf 24741763391493) (lf 48933703852041) (lf 1925291) (lf 3441023))) (node (node (node (lf 92919001391241) (lf 13892911144) (lf 92919001391241) (lf 92919001391241)) (lf 7449468967) (lf 119311441649815) (lf 2040001)) (node (node (lf 47832446984211) (lf 14227767363) (lf 47832446984211) (lf 47832446984211)) (lf 66524279136297) (lf 14832853149) (lf 3506473)) (node (lf 2080595991) (lf 9371810785588751548590) (lf 57731273498697) (lf 3211615)) (node (lf 56628540153895) (lf 630851) (lf 16175177933) (lf 12885426183))) (node (node (node (lf 647199) (lf 117659287601196) (lf 647199) (lf 647199)) (lf 62126769446959) (lf 66526426882073) (lf 3482023)) (node (node (lf 48930482233353) (lf 136352864600136) (lf 48930482233353) (lf 48930482233353)) (lf 35738222026781) (lf 105784551419033653416149022) (lf 3522871)) (node (lf 35736342749209) (lf 581699) (lf 62129453998121) (lf 3506535)) (node (lf 57727649128487) (lf 7315529805) (lf 110620845065368920025317422) (lf 16107044871)))) (node (node (node (node (lf 1327238) (lf 126454038577176) (lf 1327238) (lf 1327238)) (lf 10994520702001000833058) (lf 1712209) (lf 991333)) (node (node (lf 5436088337) (lf 139650191573046) (lf 5436088337) (lf 5436088337)) (lf 132503030800529) (lf 136904298930389) (lf 3211543)) (node (node (lf 50031738724379) (lf 126458065109076) (lf 50031738724379) (lf 50031738724379)) (lf 12684992669) (lf 1876131) (lf 3227975)) (node (lf 2617548835) (lf 98530627489893313900199942) (lf 132506789159081) (lf 3375481))) (node (node (node (lf 1122313) (lf 125354795368476) (lf 1122313) (lf 1122313)) (lf 90673421184014633310388236) (lf 120960776315076) (lf 210015244501054)) (node (node (lf 10182981046451145187346) (lf 12885549120) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 11437260579666835849238) (lf 14967070875) (lf 3440925)) (node (node (lf 85837127663781805736280084) (lf 131956697071716) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 69823216672815) (lf 1612349146718330918) (lf 3342673)) (node (lf 11342749859) (lf 99135754527527676485861384) (lf 59930565189677) (lf 10200743943))) (node (node (node (lf 900803498022609030) (lf 125355600674856) (lf 900803498022609030) (lf 900803498022609030)) (lf 16040468655) (lf 118761685827734) (lf 16711950529)) (node (node (lf 100615985504407) (lf 15435874371) (lf 100615985504407) (lf 100615985504407)) (lf 66524816023577) (lf 15101305037) (lf 3309867)) (node (lf 10805829783) (lf 1581121) (lf 62129454243881) (lf 3318163)) (node (lf 88858040197222780681601030) (lf 876623) (lf 15906480301) (lf 1695751))) (node (node (node (lf 1302673) (lf 131952938975276) (lf 1302673) (lf 1302673)) (lf 35737416605713) (lf 48933972287513) (lf 3178761)) (node (node (lf 84628054252200188107210760) (lf 14362001487) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1423172670715166748) (lf 8265145767599913156766) (lf 3195197)) (node (lf 35736342732825) (lf 42336097181701) (lf 132506789404901) (lf 3359083)) (node (lf 89464347826474012186542088) (lf 14027432133) (lf 62129856946257) (lf 17046683655)))) (node (node (node (node (lf 4630618117) (lf 92369446043676) (lf 4630618117) (lf 4630618117)) (lf 129204227498147) (lf 53331750395921) (lf 8121032761)) (node (node (lf 10805715081) (lf 12482895930) (lf 10805715081) (lf 10805715081)) (lf 12617810068) (lf 136903762026649) (lf 3408153)) (node (node (lf 120409073885339) (lf 123159664394326) (lf 120409073885339) (lf 120409073885339)) (lf 35738356244511) (lf 128658297356450) (lf 3424585)) (node (lf 11208532131) (lf 963883583378350214) (lf 9150634525732254580904) (lf 3506553))) (node (node (node (lf 22541666164741) (lf 139648446742556) (lf 22541666164741) (lf 22541666164741)) (lf 8707709976289488486564) (lf 120960574849172) (lf 140203706269886)) (node (node (lf 14295474325) (lf 123158187999296) (lf 14295474325) (lf 14295474325)) (lf 12752183446) (lf 53332555816989) (lf 3195173)) (node (node (lf 121506572230805) (lf 136354877866086) (lf 121506572230805) (lf 121506572230805)) (lf 106115691372719) (lf 15638257863) (lf 3539285)) (node (lf 11611218085) (lf 128106595147913) (lf 59930162339885) (lf 11274616839))) (node (node (node (lf 42332338626565) (lf 139649252048936) (lf 42332338626565) (lf 42332338626565)) (lf 12819226791) (lf 53332287348821) (lf 3195139)) (node (node (lf 819742003801809030) (lf 13422420040) (lf 819742003801809030) (lf 819742003801809030)) (lf 1414164371881812010) (lf 14832738461) (lf 3359023)) (node (lf 12819095707) (lf 11806208975238779568176) (lf 66528037642341) (lf 3473761)) (node (lf 127004935774371) (lf 1794253) (lf 69826572574827) (lf 14228185172))) (node (node (node (lf 1433759) (lf 105565330604086) (lf 1433759) (lf 1433759)) (lf 62126769446953) (lf 66526963769369) (lf 3178765)) (node (node (lf 119307280507029) (lf 15301640271) (lf 119307280507029) (lf 119307280507029)) (lf 12685107357) (lf 53332690051161) (lf 3375425)) (node (lf 53330676293661) (lf 55531042086981) (lf 132506789404841) (lf 3211631)) (node (lf 1044931881915957412) (lf 15906480325) (lf 62129722499121) (lf 94568200896536)))) (node (node (node (node (lf 73735) (lf 105563585773596) (lf 73735) (lf 73735)) (lf 1053937981860438178) (lf 62128917192721) (lf 1941725)) (node (node (lf 1812127763) (lf 123157785346106) (lf 1812127763) (lf 1812127763)) (lf 12617810068) (lf 9150593986187843240136) (lf 3522841)) (node (node (lf 18143888236565) (lf 136353804124246) (lf 18143888236565) (lf 18143888236565)) (lf 69823350956087) (lf 130307766132901) (lf 3162443)) (node (lf 1368227) (lf 57729796874311) (lf 7449960491) (lf 3416479))) (node (node (node (lf 40134926016521) (lf 105564391079976) (lf 40134926016521) (lf 40134926016521)) (lf 3288719399) (lf 1540282755513507910) (lf 2089153)) (node (node (lf 47830433718291) (lf 136352327729216) (lf 47830433718291) (lf 47830433718291)) (lf 35737953558569) (lf 12839352759550854397980) (lf 3326247)) (node (node (lf 8117414155484147122316) (lf 139654620758136) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 105015911309471) (lf 1071984270166769830) (lf 3490135)) (node (lf 1368103) (lf 8560262138234951729288) (lf 15906726117) (lf 12214255623))) (node (node (node (lf 9887797112474236461060) (lf 109962706092076) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 1450033) (lf 66526963769431) (lf 3350935)) (node (node (lf 18143619768341) (lf 123158724870216) (lf 18143619768341) (lf 18143619768341)) (lf 104466222637210) (lf 69825498701915) (lf 3408183)) (node (lf 14966841503) (lf 11806208974138999439392) (lf 66527500738601) (lf 3391845)) (node (lf 8486285992611741450374) (lf 128657491869900) (lf 69826572574767) (lf 15033491552))) (node (node (node (lf 1187857) (lf 13893025846) (lf 1187857) (lf 1187857)) (lf 97318524526761) (lf 136903762043093) (lf 3244303)) (node (node (lf 7969714099905612644488) (lf 16107823216) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12685107357) (lf 12986944728738600517712) (lf 3506497)) (node (lf 53330676293649) (lf 97926681079912863791333380) (lf 136905372803301) (lf 3342703)) (node (lf 1044931881915941000) (lf 663631) (lf 13577312605488510795824) (lf 10201096216))))) (node (node (node (node (node (lf 548899) (lf 117657945423896) (lf 548899) (lf 548899)) (lf 58827831877675) (lf 1695943) (lf 16175177961)) (node (node (lf 3288473609) (lf 126456051843126) (lf 3288473609) (lf 3288473609)) (lf 132503030833321) (lf 119311441666201) (lf 3457297)) (node (node (lf 1269787) (lf 117661971955796) (lf 1269787) (lf 1269787)) (lf 12684992669) (lf 8302034753247350751392) (lf 3227973)) (node (lf 8265006124671624773776) (lf 125358554316997) (lf 128108474212521) (lf 3506545))) (node (node (node (lf 1237127) (lf 116558702215196) (lf 1237127) (lf 1237127)) (lf 59926403915789) (lf 51132995510293) (lf 69826438225983)) (node (node (lf 46731190542357) (lf 139650460008506) (lf 46731190542357) (lf 46731190542357)) (lf 1396149973103861798) (lf 1558297154291458074) (lf 3326235)) (node (node (lf 51131384569877) (lf 136354475212896) (lf 51131384569877) (lf 51131384569877)) (lf 69823216705591) (lf 57731273252903) (lf 3178833)) (node (lf 55528357437477) (lf 99135754527527676485877828) (lf 1941613) (lf 3473791))) (node (node (node (lf 110512261177481) (lf 116559507521576) (lf 110512261177481) (lf 110512261177481)) (lf 91277957943850287122169894) (lf 122060287959238) (lf 1974497)) (node (node (lf 47832447049751) (lf 14362001475) (lf 47832447049751) (lf 47832447049751)) (lf 66524279136281) (lf 123709890928845) (lf 3522857)) (node (lf 4228112411) (lf 9371810785588751548574) (lf 57731273498665) (lf 3244383)) (node (lf 30239724199971) (lf 745549) (lf 16175177901) (lf 12886007872))) (node (node (node (lf 647215) (lf 123156845821996) (lf 647215) (lf 647215)) (lf 35737416605737) (lf 53332287332425) (lf 3522821)) (node (node (lf 84628054144109948558278664) (lf 139651399532616) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 33539064438813) (lf 105785658223678075989245982) (lf 3359035)) (node (lf 53328528793625) (lf 1613893) (lf 66527500509225) (lf 3539303)) (node (lf 57727112241161) (lf 5436448781) (lf 8855513644349823500462) (lf 16107233392)))) (node (node (node (node (lf 872488965) (lf 131951596797976) (lf 872488965) (lf 872488965)) (lf 10994736874783114616866) (lf 53331750395977) (lf 991317)) (node (node (lf 5436219409) (lf 105565599039546) (lf 5436219409) (lf 5436219409)) (lf 8855301943827497320592) (lf 123709622493337) (lf 3277079)) (node (node (lf 10404368998033204142098) (lf 131955623329876) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1564735) (lf 1925351) (lf 3342663)) (node (lf 2885984291) (lf 98531217785703672605851654) (lf 136904835670185) (lf 3424633))) (node (node (node (lf 13745036271621) (lf 126454307012636) (lf 13745036271621) (lf 13745036271621)) (lf 90673421238059478307651596) (lf 990910679573102740) (lf 1720444884026638398)) (node (node (lf 10537345173) (lf 13893107776) (lf 10537345173) (lf 10537345173)) (lf 1396149973036613654) (lf 122060556427418) (lf 3522845)) (node (node (lf 85837127663781805736280076) (lf 136354743648356) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 69823216672799) (lf 1612345848116068390) (lf 3375445)) (node (lf 125905424130211) (lf 114912455614661) (lf 62129722662989) (lf 10201653272))) (node (node (node (lf 900812294115631238) (lf 126455112319016) (lf 900812294115631238) (lf 900812294115631238)) (lf 11745452199) (lf 999917878962077846) (lf 1144050660901912768)) (node (node (lf 118208171548823) (lf 16107044931) (lf 118208171548823) (lf 118208171548823)) (lf 66524279021593) (lf 15101304989) (lf 3326251)) (node (lf 12819112095) (lf 35738356260921) (lf 66527500755017) (lf 3375457)) (node (lf 88859811084653856798556166) (lf 876611) (lf 8855504637150434525356) (lf 1105999))) (node (node (node (lf 1433745) (lf 136350985551916) (lf 1433745) (lf 1433745)) (lf 62126769446957) (lf 66526426865689) (lf 3211529)) (node (node (lf 84628054252200188107194376) (lf 14362992726) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 12953559227) (lf 9371954918371161129118) (lf 3244349)) (node (lf 53328528777241) (lf 55531042054213) (lf 136904835916005) (lf 3391851)) (node (lf 89464347826477860678582280) (lf 14832771277) (lf 62129856913489) (lf 17046757502)))) (node (node (node (node (lf 2483200005) (lf 94568469331996) (lf 2483200005) (lf 2483200005)) (lf 129205167038635) (lf 62128917192777) (lf 1693419987324829752)) (node (node (lf 11879456905) (lf 13893058618) (lf 11879456905) (lf 11879456905)) (lf 1540260) (lf 136904298930377) (lf 3424537)) (node (node (lf 102265185861787) (lf 125358687682646) (lf 102265185861787) (lf 102265185861787)) (lf 69823350956091) (lf 1876069) (lf 3457353)) (node (lf 11476967587) (lf 1035941177416278150) (lf 9150666052578913616040) (lf 3539321))) (node (node (node (lf 40133852209157) (lf 94569274638376) (lf 40133852209157) (lf 40133852209157)) (lf 8707709974640019669132) (lf 990910679573102740) (lf 2089209)) (node (node (lf 116558702772373) (lf 125357211287616) (lf 116558702772373) (lf 116558702772373)) (lf 12282282134) (lf 53332555767885) (lf 3227943)) (node (node (lf 121506572181645) (lf 139653412798566) (lf 121506572181645) (lf 121506572181645)) (lf 106115691372703) (lf 15638257831) (lf 3359063)) (node (lf 15369314469) (lf 8560262142083443769540) (lf 13429734148749317144620) (lf 11275395112))) (node (node (node (lf 24740957921293) (lf 100067101294636) (lf 24740957921293) (lf 24740957921293)) (lf 16040452263) (lf 66526426882133) (lf 3227907)) (node (node (lf 963857191877664902) (lf 13893173320) (lf 963857191877664902) (lf 963857191877664902)) (lf 1414164371881811994) (lf 8265136760400524181660) (lf 3178801)) (node (lf 14966579355) (lf 11806208975238779568160) (lf 62129454227529) (lf 3490145)) (node (lf 100617059377319) (lf 1794255) (lf 62129856929839) (lf 14362001415))) (node (node (node (lf 1695903) (lf 12214362166) (lf 1695903) (lf 1695903)) (lf 62125695639569) (lf 66526426767385) (lf 3195149)) (node (node (lf 119307817394327) (lf 15302516836) (lf 119307817394327) (lf 119307817394327)) (lf 1548475) (lf 53332690018385) (lf 3408193)) (node (lf 35736342700049) (lf 46734412128261) (lf 136904835915977) (lf 3260783)) (node (lf 8560081976655523119240) (lf 15906611405) (lf 62129454063665) (lf 100065759117336)))) (node (node (node (node (lf 188423) (lf 10469531676) (lf 188423) (lf 188423)) (lf 1053944579064422562) (lf 101553310987325458780586000) (lf 1941693)) (node (node (lf 1220629) (lf 125356808634426) (lf 1220629) (lf 1220629)) (lf 12617810068) (lf 8265118743802991411352) (lf 3162395)) (node (node (lf 51129505521691) (lf 139652339056726) (lf 51129505521691) (lf 51129505521691)) (lf 69823350956079) (lf 130307497435301) (lf 3195211)) (node (lf 1400995) (lf 44535120453641) (lf 1630363545496281130) (lf 3359103))) (node (node (node (lf 40134926082057) (lf 11274838056) (lf 40134926082057) (lf 40134926082057)) (lf 7449485359) (lf 1540282755513507862) (lf 17114734785)) (node (node (lf 30238650343447) (lf 139650862661696) (lf 30238650343447) (lf 30238650343447)) (lf 35737953558553) (lf 123709890978005) (lf 3375401)) (node (lf 8117414157133615890572) (lf 140200551866551) (lf 1908841) (lf 3539287)) (node (lf 30239321546787) (lf 8560262142083443769480) (lf 15906726061) (lf 12214919222))) (node (node (node (lf 9887797121270329483268) (lf 11543371820) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 35737416622125) (lf 53332287348761) (lf 3375365)) (node (node (lf 18143619768329) (lf 125357748158536) (lf 18143619768329) (lf 18143619768329)) (lf 103366643761306) (lf 69825498701911) (lf 3424567)) (node (lf 1318945) (lf 12953575601) (lf 57731139051561) (lf 3359079)) (node (lf 1384489) (lf 1679437) (lf 69826438324327) (lf 15301640199))) (node (node (node (lf 1140957193) (lf 116560447045686) (lf 1140957193) (lf 1140957193)) (lf 132503030849709) (lf 119311441764505) (lf 3260687)) (node (node (lf 972865490711134356) (lf 16643981391) (lf 972865490711134356) (lf 972865490711134356)) (lf 12953559197) (lf 12986944728738600517664) (lf 3522881)) (node (lf 88521223381137) (lf 117111747322053) (lf 132506789388489) (lf 3375473)) (node (lf 1400875) (lf 647239) (lf 13577312605488242360368) (lf 109961363914776))))))
set_option maxRecDepth 524288 in
private def p2305422 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xcf416e4a9b89d612ba54cc5d90bf12a5e2d38622952b0e4c2284a938a160f72548c71f07a12a3e05a8a30951b0b8414c4a8b836e0a6a544c30b05312a1e19388be950b084c16f4a83816228c2540c44d0fb129fe34883d10cbb19743924a7d89be18b2128c2dd05be053c1284a7b815e0a624d9c7eb136510de21b8381006129e611482310b36084253bc381086d29d63d789b694e7163c538c4970c3529be307890894d71f545354a6d8fd629ae18589b693b307ec0ca81fc8ebf27643af4a69842608d2518c4d308610fb628983dc84a3094403d41af835e07e21c3c60f10a500ce308884c80631834426402f805a00c405c83870066210401787f31462297c429858307d9299e284884e946300c41c38033108200bc3f98a5f146129961848a6383620a72530c60f108d297e3db860d12e2213252dc1b114111aae3ce86aa870f00cc01783870ffe296c2c3858f1436202a52ec1b7070217042904a5b805e0e1c3d7802d12ae07e4522c19d001925760da8a08870f0e1c05c8033005a25743e589ef0c1e1f524aec387006629144ae80b314b3255c14d4a578726113252ac96b06b929161c3860d070e02e401689ef12e2280e307890a870f00cc01683870a6e02e45224387817200cc0168387140614da529c611125d0e1e014802b0f961fac4f489ef09360e1a501ca53145e280a529ca2f12e224ba528c60d1015293e2c78a4d8922186a525c6450ff5292605b829a948f074c0064a458b0e163c501892e9487053c03d4a418f8e25c251fc00d147b074c15b4a3b880a101c1df46af8cd21aba140c28100f528e6307886e8ebb1e743ae4a37835a0a5a501c611140528d6307892e9467126c50ec58f0c350fb642689ef14390e1e1df83bd07da0e1a330c6610ea528c64298a2f8936186a516c197037528ae284880c945325ac1ad4a278d1a1a863cd86a0944b1bdc368c79d0da1288e3f3800c94431f1c4ab4a1f8fd6003250ec611108d286e306881092fb25f43ae4a198f76003250bc68d0d971e6c3654a158926284e1c080b3086528464058a0f8f5e25c2506c60f1021282e42e8a0986120a5a503c97d0d5528162e58622940727bc4884a018c82203a4ffc1b711bd27f642989fb8c8a20f24fcc49b092624424fbc7d511d601ea4fac7c7001927ce3e1800c93e30c040db8296853f02cc0db829e93df02cc249810093db126c243891c93d724b4323892093d3161c0db81f88d731de435c49e78f3e0d624f2c31112f1278e4dc874e93c30fcc1c249df801a27760cc829693b7065400649d98f421dfa36dc6db0f421a4a4ebc06907a219ec3cd871e93ab0acc15b815901ad274e1b3843293a30d5c4bb82a88997132c21849cf891a2736264843093971bf43abc7590ead272624a861a938f17ec31489c593721dfa4cec61f052d262e0dc82968f3f262c3cf46ff8dfe267431647618f221d824e1c0b312e70c0414c46e58cd21b9229bc9730a6d270625c89bf82ea13fa4dec621053125be4b7829a9377041c16b49b98f421e7a4d7c2c906b514de46f860d11ca184446c89af0a6e1ffa4d7c4950166266e218843309a20e1229bc8df0c1a239432288ab0c86237431b88e70c2223643e5817b0a6e26bc43c831d057e266c33586f506ae26ce17089b693370afc18e86db13360aa423e80c311b526be29b88df0c1a239432288ab0c8623740bd863711ce1904471861111b21f2c4d989b705c20c2442e826f06b21bd4335879f0c5618b42ec84df11c2236c23e89ae936f255c14b49b58ec21e443d249b3861e0c5c159889303b2074c17b82db0b4a145229bc8df0c1a239432288ab0c8623740bd863711ce190447187cb108209d4164853706ba0d6c170830f062e224c4d8c2db033e003229bc8df0c1a239432288ab0c86237431b88e70c22236437a866b0e6e1e7c29b845308fa236c26f862d087e0c3c18e80b9056a21e229bc6f50cd61e7c46f860d11ca19144558841059218dc47386410c36164c4cd8879135e18b41878537056526be30688e50c36190c46e863711ce136426f88db0a6a111a4cdc79f0db60c744cd49ad8f221e3a4d5c75f0a5926a633586610db61e7c3c782a70c56149430b49a782a603524d2c115095d268e3358737087d268626f84fe933f05b41ae499d8cd21eaa4cdc2a90c5a02e406184d90896236a4ccc4d30c45265e15f831d018618b415489958f4a1b7e3c886de93270764159853d0a1e09642f44991887e263e3d2898d8f221ce24c5c7a10de9262603480430cf21e643364987816a0a724c2c2f50539260e387868380d2197434149818ebe254a4bfc09f053125f63ce86f692f71e843af4979857a099c0e28353054e25de37a89758f421b6a4b9c7cb12e31434006496f836600324b6c35712d71e3c4b4c7910df1259e098812d00b2042c0848965801201a432a879b0cf5196600486578cb2195a4b1c6690dfd2586228895f81720aa24aec60f11b11cc63ce873092b700241e886570f161c824acc6db05511b5e034827b0cf21e6436b4957835a00324aac1970019254e0e2852c92a3131426a83dc89c3031c270843e929f104c4a6c4bb0a09136e25a84db09fd252e4a5845d08e2236a4a5c91508c223724a4c45d08ea201a4a3c90708ba24224a2c3810859250e440845d110525061378354927f1efc3e382c10fd5) (q (ReplayFast.packedGroup 6 0x210c41f89648f93232447887db12c91ece479847510051e6e3cd88f28f431e4423287828f3b1e6423a87908f37117447743f787ee0fd421a47998fba00323c8c7af00191e2e3df800c8f0b1f5400647838fb200323bcc7b300191dde3f0800c8ee71fbc00647718f6e00323b7c7cb00191db63e883dc8ec71f3c006401b803600323acc02b00191d363e4800c8733101c1cc4395880e0e521cbc407072d1bce3e8800c87230ffc1c8438f87fe0e3a1c6c3ff07190e461b28390871f0d941c7438d86ca0e3235ec6f30d791a9e37986a68d231bcc34846738de619ca034c74d00d11d2e3a6874a8e871de43bb46b78f161ada386c78b0e191d063cd8a9080131e6c004473d8f361dca384c79b0e851c163cd87048ddb1e6c376468b8f361a2a33bc79b0ced19e63cc86788d931e64364469f8f321a7a380c7990e11006638080188d8f1c0436346d38e021b4a0c9c79103251c563c887148d0f1e7434346858f3a1a12374c79d0dd119f63ac867c8e331d6439e47178eb21c62344c7850d111a063c286808cc71e1433146d58f0a1e0a359c7850ec51ac63c287168b3f1e842cf44a78f42129a123c7a1048d167e3b6859e8d131dc42cf46878ede167a253c741094d091e36a824683271acc0c946858d62064a048c68501211a0634380908cfb1a2404840698d0201a233cc67900d1199e33e80688033199c00c46638cc6006232fc65f0031259e1738966962f007c58b4ae78aca2b9a1e8c40307a12bde2338af693cb0b8c4f24989803a26225b1c45916c52da62428a5693d301244f441d1804207420e6c0210399073e01081ce88430ff4210437986c60de21bec36306f9179620185e489cf100427344e5880213921bdc36306f5010e00e804280830074020439180460e421c7c023071d0e36011838c883f0ff420f40cb803e032a064c01f01910fbe20283ee969f0cfc31a404f804a013a025c02500950136012804c8847101421140d7804e035a06ac02701a9036601380d883bb00a40ee45e78816179a4a3cb4f128d13be20484ee8bd3102c2f444ed881213b2278c40909e12cae1298b2a81f3009407c4b67826a2ad20abc40902ad269e01389a696cb1024203845111dd2d8e061843e8cff19fc03449818f42260232ac1070275002632a80088eeb027c09c471f86de0ea2375c55d0ac624b2373c7010dd50a263d086e684ff0a2413f807a8caf1f1c0cc800c868f043c00486570d450d161a3807506890f461e885e50e3e1e6c3ba46cf93721e3232ec20f07a219743674b618c522d7e26c844696bb043c001820e96b703442244b59804e00a41584b33912e2cca2e1c5c30a412d5e1c4844c96ab14243f14b538bb214b235ac79b0d69113e1c9844e8cff1de433f43ef87de108a5a8c1bd0ba214f25a7c46908ae24525a6c89d114e137c44d49ab8f4226aa5a5c21705b52d2620584070a792d1e3f1800c87e7142445b433787e60fbc1db4335866e0cd403d4b45805200ac29e428b8516159c2a7884e851721042a888e085030a2c140434386820d0c03d4b31966222da5a1c2b51683009c0064b3f882e180259ec50912452cee15981d700f6033415a4b398a12248259bc1d9056d2cd6284891896671f0c03d4b318a1222e2597c0b9165b13642254b2b8b460872328c7990ca20022383c78b0e0d1e3e3c787910f012ca605c8389088119c63c586708e73152c1c583a7087a1cdc3884661818605bc21f84ff0cc21ce207cc09501f2012a593c6db01d91c9639283d0964b0bcc14e4b2381da2b1c1ae4a3188f628c2590c60f12252c7e23d8430895f130c2574b1d88320eaa521c2b7056a09545214b1b8ea6141258cc2bf06220d4c587c97716150efe1df853d005a2c3a58bc0bf0176259258ac0b9162713642284b11890a112a587c1bd03dd2c360e989d49617030c1544ad9871614ba34ec47315b11a5e3c886968cd319a434e4b0984de0b3452a467b8cf601a2583c38b0a552c16059829892b302d414c466b8cd6030c4ac4b038df21b7c55f46c388d22bf2332c6650d852c064b1835895ff07641594afd82ea295652a861695f725a40f846c18f221b0257cc1b905392bde0538ad895eb272c2824af38c8624a2578c1f106b625a64b486c095df105c0bd83ad06b62bb64b4871495d7105c2824ae985ca2ba2390c72107a12ba60b6835695cf09d4164803f03e203bc36187850d312b96185883495c703442264ae18ab200b40f84adf88d605ec0744add89722b6e233836f08552b660b78ad495af11b456ac03f01dd0fe61fc813e95a7074c159472385c60d5232dc3d10cb61c8a568c0b914ad2b3e0e08323054d2b3630b80e915971e5434dc7590d352b2615b82b301720c3c0748353158f25a434b4ac588e2185a561c565082e0eaa560c4770c2d2afe0e282a6957b007c01082aa9577151c0e281ea957307142a981ec956f130c21a47378f421cda55ac4ab02310bbe177829695670e0c2164aad8c1a2ab2558c50910592abe18e8354955b20b43d9897085070a0c03d4aab8a220032554c5bb154f17141ee471d8726111a329c6530e3a0f42552c5d909be18ba256c279083a18020c4c5d90a9a254a0c2c18500da0622042c087010a0d6a0abc157095a13ba551c90f0c8e2422126c257049a07ea399c7910e652a8619382a8953f084c16d4a9d8226) (ReplayFast.packedGroup 6 0x214c4fd87f3014e114c0e3831102da2ba437a86f70df21bf44ba87310d2e1d5c58580ef109212142418841109612e428283a30855068e01b8979034621bc3fa8857171e0b0c40b80a710b2114c0c9831116ea2ba424b84850df2219c432869701862b7a0d1c03712f2068c44587f710e620645cf82e7014e114c164826702da0d7437c86fd0d2e1d5c077803f10f212144d08880834700dc4bc81a30ff21fc44088a4b05ce20043d687fd08a6099c0e3831106aa1bd437e897505121d5c3e886430c6e19044048813101e12e40ba8aa105aa253c28284ff040e10740a584dd13ad068e2298979058607b40d188bd11a21fa447f88a51066029c173863d0c9624f44938327097205bc5cc80ef01d200d401c83a1054e1b7437482d5040a2dda1d0c1c11721068e5c38b89170e114c3228b9d0c6e207425c81a3117e0d1e24288b309be19820d1c16f0972029c16187c5115222b4455803f0d3a1a4c34a86990d2e25d435587310cca1d4c098842b0a0a015c1d081a3159e259a0f6c2c308a6064c13381ed11a223fc45288330622029c0b683550dea1be434b80ef172a03a20f6c2670326114c1a38497090a07b440d882b105205ec58c41ed84ce0b0c053816d06ba1bd437b86f90dfa0a2439886970eae03bc07480350072030c44d89150d0a07b21a3c26703260b0c2298b7510361ec4411881f10420c4401f83550dea1be437e8975051226e434b86c10eae2c2c3e88829090620ac0bd8b7301da028c05480bf068e2a4405f8b170cb210643a385050a0612cc273434785aa0b5c3168205094a0d1a01bc979006e2e5c5cd89fd1706222c5cfc64510e92e0e1618b8308d62e7445e864b124d2e76322864311692e6e4378b8f8c8a216a5c1cb8f17052e5e3fd864510212e3e5c788a505ce20ca5c7cb8717130b9c5c44b8397062e3c45e88d10fd223fc4528833014e18f43258649127a249c49c8327097205bc1358b9901d203bc05c80c3172a2e5c48e86a90d7e1d3c3bf853f026213fc26c8449072624d40e285d903d6089c2fd4b998d261a544ba86ab054e1f4409881bf00ae259a5c7cb870c8a190c31b88a9115a207445f88b5014e12e40b78b8d172e160c5c54b8d971a2e3c06188b2972f0c9c01683c112ea2e5455043c18e5e1d3c215850506ce10341e04b95807200d44ba8b93854e1f445c8c1bf162d2e3e1938b8d01de02e43498975157e2da445c4b8b8c2222da5c1cb8b117a239441980a70c9619244938b8312712e3607586db15412e2e5c28b898c8a20725c3c645111d2e1605386450c86190445588b511762e0e25c816f0d3a2c6e20b8ab18d2e2c6a191c26b0c0107b605384b908560d8c28283fd15620c8c5bb41a3837e068c0f64b7d87fe260c1c8403792f2064c01b8857111620e43fb881916fa11ac321888296fb0b24133816d06ba1bf43ab86f90d2e029c0748b7d1343190c31b8883111a12e44d04b7d81722204321888309722cb427f4b7b8c22221201bc193038e00dc5bd88330fe211ac321882a96f7071c5be87f310a611ac5bd4b8184de18025becb7d10de1fd4235864310cd2df61338b7d0ff2204418883550dea25d455f880d0c86202423384550ffe201c31b8b6f10252df62358b71114a190c44e4b7184ce05b41ae86f5137225d4235845908da0c444f28b7116fa2474493893507262dfc224863b01722a8449e4b7f89b213a4316893c96fb116423582a90172190c48a8a5712452dc6472864311b9071e15e82bf0fe5064e5b8881705c6206a01bc0370326205c40d88330fe22054133831106aa1bd44ba8b0b157e20a4417863716de20d20c9c39b032620dc41d8843107e1fcc429831115d2029c0b686f50dee1be44ba82890d561a5c07480ef017e2dfc5be8b771312071c1534b7d80b22df25bfc05716fb04c425c8b7b8c86212a0c9c1930fea1fe43fe87ad10022044133831106aa1bd437e8975051226e43ab87d10c861904404880f0c6e12e40ba894f1026141427f82d509c61374315841d0b3a275a0c9c0a702da064c42c831115d21bd437c89750d2e2c2c55f80e910ca2b44435419382da029c133835d0df21a5c07480b90186064c452891d13ca295c49a419383260c445bcc31d0c6e229a0c9c0a702da099c1ae86f90d2e03a40778039006a1bd44ba819316f206fc1534b79912a22443e88b16832705b4053826706ba1be434b80ef007200d407486fd0eae1bdc39886f512ea1f445bc81bf034608140c94b79817e02ec55886430f912ac605384b90a0a10ac1fe8363162d00de01b8817103620cc3f888151042099c1718311007e0d5437a86f912ea1b0455f882f0c8220c42b281f1034e2ac201bc03716e30b941748858806f2dc441b883b108620fc42087f306222ba4053816d0dea1be4144869701d203bc01b803b16ee062c3b84b77962e080416a4b7196ea2dc44084b75814e05b45b9cb73062221644498267007e0d7456380ee96e70d5c37a86f70df225d434b80e901de00d401f80391182235442e88930fa22c5c342c1bf034608143424b718fea1fe43ff826706220d5437e87570c86202425c864102ea141420b880e92f322644bc887e96df2a845b6c0b916d12dae0d381f092f3218c4bc8846952306fc0d181e892f3209c1738805016e1e144b988b1062205b44bc851112191f460e082a68f9f))) (q (ReplayFast.packedGroup 6 0xc2c09d893d0c76249c4bf874588d605ec1888adf172a03ba3a1c0010e8d1c7e31b89128e3b19044184713807e09d42b28aee890718ac16c82430b3a01a43bd85e488231bfc1ad43bf83620a5a01bc6b10d3100060e380370906000444c87f90c8618dc320889d114e228c0bd831d04ea1d121b8c4850e390006000868483c7203428887908003071c320864306220004071817b01ca09d41ad86f512ea038c0bd831101ca09d41ad80dd16161be437e86970e2a1d5c0728427031e121452d8782831f296c3b740e594b6288a071ca5b0f31037652d87848003190431b8643061a088406e83110dba1b8437189750dbe1ba439886650d621a6c38c86f50f4a078c000892913fa24ea000c311023618ac3168403000205ec23584e309ba0d6c139826304ea1f94034867f0d9a1a9404d82d90b3a083c0c58a228137043c04d80bb01d1000620183110fb6232449282750bba17642ea835b02ca05dc33c80690cfe1a0c38186cd0e921c3c00084e50e4a11640618441071e00fc2b2836908220eb2000c3c70946129416c820f000206fc0c781e903d600fc07280e30ab20df421541e3921227f448740dd8c8218dc321831116162afc06e8913123e24a449b893b02f609d4311835b0b4e172c37c86fb0dfa24c434b86c10e2a1b543ab85590bf6109c30085d111ce10341c98577077d03761888abf161619043218aa1054e2af405c80bf03821d0c38f80dd02f611ac1ad827304ea07940f18b7d11f6233c48d893307422da405488e301de0dc434c86b10751037618882a703822a8405f80b9157a2afc58588c911e22454491892516d209d446e835b007e11b42b2817701ba197433f8b7d06e21d241d487110e2626e4398862d0856128c272471f8c821bd437c86fb13721c5436a862b0c5a13643ba84dd0c4611ac20185a70b961c7c13a85d50896231c48b85590c0212b43e8c41313ad1c7e48d8933125a2da422488e3071200fc2af871e8eeb190c22589148e8724244878907121a05ec13a8b6906b6236437a86f9007e11cc4dc87150c5a2b0c26c83890891120e24180368d431c543ab8426806f00dc0e386a110b222643fc8b7904ce190c31b8641113a229c451817b0e891a8608d81c706221a843fa87750e451a863a181c706160c4432186370c82285c37a86f90df61bf44ba828913721a5c38a875716161f44350813b10ba26ec433886d12f305ec21347d19226247c494893b090a05ec21388e682770c443e88abf16162a8455e862b0c5a02ec05f813a8e87071c4bc8743004e00ac3dd87c304ce0b8c18883550dea25d45858a8093f7068414b497982361fd43fc826705c60c441aa87758dea25d44dc8643101218dc4098aa10c5a27ec0a584df09ba02740878a2701911d0e0e386430c6e19043a188591132227445388a304ce05ec18e874586b61bd437c86fd12ea25ec34b87150eae0624450842711262c2c1548b6d1135109e235803f0aca105c56b83ad084e14123a1c30b05420c4450b86f50df21bec4ba828913721a5c5858abf0eea1a84489891f125224dc0bd846b072625e404f8139134e055c22446a186222afc5858aa1157a0a9c315862d017202ec05f81c1027621945b4886a8277100c08d826705c627ec16a8107094a081c09d810f00a21a9435087430cfe1d142f2803902ee1a0420e84e48eeb0c4450b86fb0daa1bd44ba830b13761dd4438892911ce24ec3118267082e15942d38600942f1c8c433886d13fb05ec13a835a8eeb0c441858aa1161602e44fe88db10ca245423682e313f605ec083877516e527f622683970a221d624fdc26705c60d5416b86e90ded26ee18888631212236413382e302f611cc1aa8b730dea027c14489bb027126864ba8abe8e47099c3914037854200da1a3c6450c6e22fc5ce84b908a60b0c1a38b848d3b05bc25c846b16362bda32ec32705862e4c5504483838e120c3a3865d0d0b296c3c8465d88a619743428a5b13e51a1622986430d0a296c3bc4685862205b457486f50dee1be437e89750e621a5c3ab86848cbb088444c88c511d2209c18882e502da2ba437a86fd0c8618dc3208975051226e43ab89091226243c4a782d5054e0b5c31582430b3a06fc086865c8907071c241869d0e8f296c50f469d838e088434e87f90fe20c4417286430c6e19044048813101e09d455786f512ea0a244dc8aa1054e0b5c16a862b0c5a07040df810b0212167410784df142e032234ec1c70e8e206c053816d0c8618dc320889d114e228c23584b9063a09d41ad86f50dee1be437e897b0e621a5c3ab818908561a74077850509fe22841b38893005a10345a6839307711d1e0e383110e8e190c31b8641105620d4418817b08d609d41ad86f50df225d44dc871516162afc550862d105220bc05c84d916d211244108389007e2b0a3a3c1c70e8d25e656880e88e8f029c0b6831115d21be434b8ad70dea25d45858abf0dfa1d5c37b87310c8618dc273868508d624544918b6f12511a1605380ef01d200d401c86850972141421583fd06c62e4a342c8c911e22e4a273c16d014e236c46e846b09722b7c59784fe890722644028911104e0c4457486f50df225d44dc871516162afc483890d0c82243c32186371212244c550862d017213645b4844911b20e240d1c03f08e62b0a01bc979006e068c41d8839102a) (q (ReplayFast.packedGroup 6 0x11ac27388b90bb2282445984df0c521ea438c843f01720ad415b82550ddd28263228a091715282e06984ef088d282604d8645117217642a68b9d08d62b0c455841713fa0a5c504830b10b62074135816f09721a1634285fe93fb06cc4fa44e78c8a14245c540e38cb627f42738a0b16ba038a362c25503b9038e13a82c90c6e190c071830f062e0ad41598929126e02e40de817b0a9a1b12071c2750c6e190c0718ae50dea15344dc8923123229f449b4a0b84ea139c16486370c86282c0d08a090536027c2848a8702f62a4437a86f913721a5c56f80b9056a0c3c5408a7d1262069c4384a81922e069c4324a0b84ea139c16486370c861424505830f062e0ad41598929126202e40de817b0ab21b160f586c50cca1a6c37d8adf06ba027c5464a0b84ea18dc3218a81141615dc30d84530592038c37a86f90e6e26e43608b1b16521fbc5678930965329f431589210ba215640f581bd056e2ca429e4b1b8fb2245c567c55903d606f44ea4a0b8c6e190c46d88dd11ce0c5c26f86ff01c5139e2738acf14161214561861b16362d760d086ec963714fc31b8ae5062e2bbe308893095cb0b2413a86370c86038c37a86f913721a5c36081eb037a0adc05c8aef07e624a456f809f014e2b9414c4aef92462b7c04f80a705320c2c4174acf859218dc3218a8103420a5c1858acf062e24a434e8834959f09d431b864301c61bd44bc89b912520fcc4914ac38b06121430d4a0b84ea18dc47088e70bb20c5c315879f01c5139e13a86430a12139c0d08a8702f62a444bc842714152a46164835d05c20a5a543c1a11242069c525ca0910cd25e637e87570df21c5434b82c912f1282e0d088df034e282a273c50908720b2413a86370c8619145408a4b0a7e18642bb88dd11ce05ec18b835b0df21bf434b86c10eae07ac27381bd10420adc18580b90532027c56f4a4b884e292a540c2c904ea18dc321803f0aca07c436286650d361c5c3ab86fb01c60c5c4bc892881c70b243208643142e0d6c0bd80e294970b2413a88dd11ce237c0bd83170ab2186c1ad86f90d8207ac0de82b70566034c222834904b214f24fec2c904ea18dc3218883111a05ec18b835b0dea26e41f9877b8ef6221a4ddca7d11011dee2848b7a8eeb263c21e4749896612dc3924745862e1d0e1aa871b8f3e0fca388c419081e0d1a342c7870eae141232dc7f70ff2191432186370ff6202440983170cb6201c22a84df0c5a1ea438c843f01720ad415b82550d0a148c377c1dd032a1bb614b829b0d9b0c2c05b46858fee20340ed87908cb7191432086370c86196c3fd880f04ea204c40485d90a9a0fcc3d386d50bfe17ec20b85a70ffe121430d8583101616c43fa83090c45196e40685090cab184440544fb8baa1d02213c4850aee186a1f9c5d90c550f0634287f486e3199c386838e83db1c543c04037896e0d1a000c001006e2e1c4524037800200dc45e81ed064e18f449e420f80d219fc36686a5041e043c16c41ed9222204445e863d127a19240f68938868f137427189d685db00e40bc80ee83db0b0c308892f03da1eac3728abf0349089e01f856503e107b631585d9034b142449a41678a2224d209fca65143d00de00080371495037e1348057046100de09f80368137191431b88be806f026c1618645173a18dc32088b10f8a22a4456885b117611ac45f826b0276037c0b38b0b157e2a8415388b3117202e405d81bf16d222ac01f8565082e00dc0d286650daa1a040f882270c01069620b846b0eaa1a643d3850515ae18ac25984b7015217544ad41678dc21b8c36f86b10d361d5c3d284270c5a18ac45584d909be176445983711171037e161813b04d622b445487c502ce05e434181ed16162afc550865d11662df445c80b901be06945b488ab0aca2b0c0f886c70e3507b613588ad11521b8436f86d50f4a18b431584dd09f617642ea88b90e4a16cc300855907e5026e04d813f8c8a18dc543409b84420c2432288b1058619145ce86370c8222a4456846b117e22ec0f682ed068e0b0c09d88ad11521f1440e809b16162afc55088b3117202e45b488ab007e105c01b827707822b5c04f8139027e041c02882d70dd202421e0c6930d320a2434082d700a2195201bc03f05862a8405f846b0cba2df40548036813711ac36e86e30dbe196c374869b0f4a1a9416b862d0292129404d42ed858604ec45687c502de059c0bc867f00d21a0c35286cd0e1e0bb45858abf154222cc1c888b9017202ec06f8b6911562b0c388828913720b5c31684a5021d0bb636e86df0dd21e9416b82d50c5a18ac252859d16b907b616186450c6e22fc32088bb02762e7423588ad11521f140f686ed05da0d1e5c280a7068e12e45c6802d006a00e432e89750dbe0f043d285770c56176445c46ed858604ec23588ad11521f1437786f10e1a196c5858abf15420a9c4598391117202e405d81bf0cb22da401a80a9115600de07780371585196e37186df0eae1e94316862b09c613742ea867f0cb6107425b850483db05bc0b3817905da1bb433d413b8382177415389950c55000600088a5062223fc408891111a2071c3a1886f05c61c8c37a86f912ea26e434b8b0b157e247449a813b03da20cc0b680a716e22dcc0748745072602e44938b7f089104ee18887230df21a5c37a89b9051225d437d88ff11a2) (ReplayFast.packedGroup 6 0x2f44b24c0f834e2aec4d086be981b154c0e282bd0a5e1d9c3728abe98170e042194b95861e2e52604c1c503dd301e34b8752980b0c1c14b81b10f09300e26f8628980303b407780b9013e2ffe15b829b037a06840f445c38372170a4cfc275133d2ff616182c910e90586084816102592fee1938bf994fa26545854bf7957e2fd64ca83f2894f04342534bf38aa22fc6284850d168d2fbe286889e82870c541ab814305ad0c9605f8324979b1ec440f89d6806f1d045e6803713ad2fb6131831f06a92fae28888a097d3227c5f3c50d13e52f6e5ed892097cb290445b45e18bc218aa5f1c7ed11a6275a5f0c27302ee0d725efc50d0ee52f762868a2297b714343cc4bd988ee23625e9c1b90366286255ecabd0f792b5e56b80ef085600d41be4bcf91ea232c3ef89d6800313ec5308000978709bc41b4b91821e0b5a5b8c2a707420aa20d4c035035207c20c6c1f1031a07ba192c325055113ee0008bcf100a13ec2ae85511547242c4b6c509121913ee167889909f60b845c8891316e2243c551864908ea22c430b831702f625b25b8c5eb05c22e4448982cf06020c244588bd110c61d145ec890d0b622dc25c8c63d0c7618e44588909121e11d45e945cb82f60d5a27dc8990c462e4448982cf11d223143e985a70c1a242c5ba85cb0b821724431890f178609ac2508bd91162192c48484750c2e1e343c989b90daa071c19584fa97b309ac309834d062e2f0432786f50df21bec4dc89ad0daa18b430b860109b2114c2068506978723ac1ee4b91859e23a447587d30c7a18ec31c88b11212243c13a847517a605ec5e1861705c60b9451487950f26218c18783130eae1b5431185a70b9a16fc25686010bf619ec20985d10e1218d426c84ff172212f2553cbd7154d09a613481f082d700e40b580ee97af17042e488fd07b92a9e49688f7154d2ec62e38bb097ab21b42e0886897a7158c167827502f629525e8c26b04ea216a5e7c60f00012f36197832d0cf52f2e01c817701dd2f2608d80b6978f06840f544fb8c0213ec20e867a978b0b940ba8356802307ac00881ee97870b2c18a816914512f0618b8722977f12cc27f4bbd803e00740764bb9977221c25ddc301061620725dcca650ee52ede5db893b0c8e24a25dbc63b0c7224925dac3e307c210aa5d9c3090616205a5d8c5cb125928a62b182751452185a5d7c3fd0802140a5d6cabf09052e9e478864711f5052e0b2814b01d12b7e0bc8ade894f12cc26e84a69747100c200862895bf00e413b841d0cf90cae271832a89f718042fd841309f5071e19480378bba18aa000c0011076211c429803710721fcc41f87b51086191432186370c8220f4425885510a2071c0bd8ba71745026655086db15bd012e1de83b70132012a5d3c17b08d60c4417280a709722ba437a86f70dfa25d414489b90d561d5c15382d50c5a18ac098894f0a0a09142ce8083068d2e8e5d586b89523030c26f8a908d730c441ab86f512ea0a244dc8aa1054e0b5416b8b990c5a18ac05d80bf048a0644252810f039e1ae43524037806e166e3208850806f211c3f9883f0f6a210c41d86450c8618dc41e884b10aa2eac0bd846b062e2e8c5d38841082e18444268509109e152c5cc85d90f561ea43d389630dce1d5c36a835905aa140c28285f904f209942cd803697570b8c5d4c83714b61dc25d3c849174b2b0c0194ba39636137c3d487190eae10fc27f80b909720adc40a830b052e06543b84ba1862e18b25ccc31707e525e613a82c902f625e41ae468582de12e420b8684972f0c3c3154b95837a0aca000c00117052e4e2ec8628972312841ee4b8f8baa16a42fd432b865618b24e3c54d0bb2271a5c6c199143d2e2650f854702cd2e162e38622970724445bfc0e314a52de62ec83f3138b27142fd4b778a22287a5bac5bd0c4503ae0ff822e81c7143450f40018002038c075887e96e70c5c5744b718a12242a075c8051132191432186370c8222c44848913121e0b240bd831704ea0d6c37a86f913721a5c3608b1b07e6241c486842711b200fc2b2847301d5111622282b696df22bc1ee4a0b941611325b6c30d14092d7637a89b90c5d2bde18f83210ccd2b6e05384b915b62bda594c20713ad2b6e34a873115b52c6e18b8a7c95cb184441640eb83e207bc0d081bd05360adc04f80b901d52b3e15982b702b2035a0c7c18f10b9285e1b783ac8d3705ec0b6882a8cb721f41ee44e7859209d40bd897906b5038e000865b0c8a190c31b864101c6228c45d893b124a0c5c34d891b14fa1eac4b184e68d3722ec49d83170d36238c56189698c2224b2273c2c909cd1a6e492817b05921a6c170830b06ae20c437c869715ed1a6e492817b05920a6404f8ad70d361bf4273c0e5142d038e31b86430c8a000432d80e310e6223c44e8275059205ec23584e711362d34308889f0a1222842a6896905c20c2c1ae881b0dfa12e43ab84fe92d305ec16482970532068404f8a9101720ad415b830f037a0d6c4b481ea952311ac56f843f150f1cdc34946a18e6210aa273c645111e190c44e817b059209d431b88a709ce22842a685d90d42224c5618611113d282615b82550ddf06540ee46a1882e17fc3c487810f0e19a435044e7911e22740bd82c904ea109c449897906b60c3c15981db13e5038e32280010cb6038c43a8b9d0136)))) (q (q (ReplayFast.packedGroup 6 0x191432088ba991b19144584c8b9916163c12e8c8d12ad324e0d6864513e92d1615f8b44992322fc15f888c991f06b415f878a991b009401481fa9917293c3764c8989be321e25c8c5897df265453e4661897219823b2c4df0bb232145f78764855f0c9c1574c858a8214b2326cb910c9a22c43fd845911652e465c88c851212117c4834c8588d6116448a4b91900a202422a8806968b215c137888893ab011c0fe48a58d4a2e42318c2f70602229418b88bc82a705ec1648c7c81af054c06b46058e42082433341db83b60ada12cc84710961154424409783ea025c0fc424d83b2093415985790c36275412c81d90af218c4642860503f527560ec8579188a2d141ca849b13a909362bc861b088a076464281fb049a18140ec86318a1e0acc31885e8888b07642228c44990b00945554c83804e2aaa640c82507b922861c5845b09be228263fc47909923042554c901155115ee2bd83930a7931f601f847301dd31ee203840908a10b9e17382d6860f0c1c4c34c79896a137427f4c77882e13f215cc0cd057131d6068847f08991946328870306f531ce1c9848715c531c6066810298df1adc3334c6d847e08f429645c589aa17143114c6b88f6111a24cc49909160002634c47d0c35319e23e843098cb05ec1ae4c638bbe275a630c79f0b9525960e081bf12c9312e06184630716110439dcc4b0e75317e1f98c5d936a062262dc17b14fa03b433487aa98b318b44f184fe98af11f406a49c5938a18aa1d6c0a3015200220f6c60103da0eb2265c0b5099531562ec89b91805314e4dc83f298a3161430d4c4f8af2186a2b7c56f0c353136139817d06b9038615e80e098971acc2974c4981ae0ad2558cab101dd311e2ee85d513ad2b1e1ab8ac701d92a6620b854b153131162bc853c9887121450e4c4186d20e9a61fc1a1044d30b62a08c2c96a715045a94c3d8bb22c1a61dc3d50952304261cc0b5086130de059829a986b076c15d4c338c0e188a57dcafb088530c62a38952985f105c28140d5889a111c0ad80d4985b17642954c158be218aa607c6e317df1c6421f4beb9396140a4c8c2b3056e0c3c05c89910c5d017633c867500b92fa605984308bfb0d6c60d85fc97cf0c7c132835a9797137c1a38b7d06d60e9a5c3c17d06b52d8626184308fa310743e849a388be172c4d186f4969b1e7c4cb48a3914617fa573c9cb06b52a1e20b85650bfd27ee2d885fa935f119c282499782f626ba451c75f0a55228629588918eca1c6421e47c384ce303a30cc367085917e62df83dc81c309d418e8b03155d02f64f985f9017a14fc070883b0c32190432286371146223c45382750f86226444888930b0615dc44f88a10bb202d40598a5b1036064c3fc8859059216c44cf8c1b0bf522463e188990c6e229c322888f0c86227432088a301c220ec30c809f01661fe4313c4730592189a05ec619017a1fe405988990f8718445f747c183660a5a05ec0bd0bf31f0c45240bd8c82228c2fc87c1017a191444788910c35189e0bd8275007e105c2b280ef0d321a5c36a86f90ea617fc1ad86270a052246321889d02f6036c070883b0c32027c23e8485016e224c18589fb15cd1f06070883b05922e1a05ec89b0c82228c2fc818b01c220ec30c809f0f82224444a8637114e190c322889d169a223c0bd8275132e2a1c31487ab12c619a41ad80ef17960c7c01a80bc950f17645f54997887e2a1c07445f98f8617e445247c38c1a2fba2fcc4530c35038607088a50c1a2fa2070c6190f862f9c29f85790b0a162c2c788a1113e228c44983970c22226405a80b310361fe44cb89f314b60a5c42c82e1060216c4447816d04de17e4229847d091a226c44e838b082e18043bf87890f021cdc4b1871508820d7407083aa8bf318dc32188a7113a176423984170bf230543bf889b13722d825f3cbe7113e184444c86190166265c4f9819d0c3607d40fc8491012e0132549c16f01d1186630c88990c222a4c44f4c29937229f2606c38b1819309e55f897706b530960ef82990c420c2c0c284fa95f71c643b24a93984e0a6a4f0c6f906a5273e4e28c02932f06b44f946198c3226f421a46199526229430c84910eab26f4218461997ce18644f0471388e61c4a39cc6b10ea9186654988a50e72224c4e787c308fa0e5454988a508fa226c24a87f908a6227444b86450c6e1864320888f114e2d34451817b132e105c43985030536264c3ad81a110761b1c113c2c904ea089a39cca93114a2f9c4e788a115f61ce444d4afb88fa27864f084308e73224c1b3889d1526229421c845b0e72190445147399136227420b87390c6e2d3255bcafb06b92a4e306889f15260c2c6144a938c1a227c40d8973111e30a4170830910b2309455b8435112e13445494c25984a2a2c41d4c258702224c16582670ace30943fc816d08ee2952612c38111260b2c2b38c2b113a13246128430985711c457e4c29853a309e0d989f2984b114c249848f112622742b38afc984710d428f86229843124c2194c1f863605a41ab4c1d86b2180460dc6d50df5306623e8446982f093c0cd821c85070a341414c158716137c29585030eae1d92504c1b505e60a5a0a3c12d0262051c02f86770cf5260e296852b0386260c1c645e794120ad212bc2570bcd304e0a680d498230e1421640a5806a029407740bd8182) (q (ReplayFast.packedGroup 6 0x111c4774d0188a6111c3cd421f80f20f640cf821e99ff13144d24cfd8c222432649c92b1926248267dc50d126133e631b89048677056419d807a965f211c485855d12212b3605c8acc950b25ec4dc8c2d17260e245af42f9965e18b2030c19905f22a14109806107da08da01ec391007933de4258275124933d62f58b1d0aae2132030ca8500c117e645a88bb115622fc13888b887db17342fc406180c20fb2679c1b1060d33c64258841109233c442749bb9376220a58ecb1d0ab2159446f4b1d925a157c471403d807a2c72678c85104e22152677c327054d33b6005876e8cb7130c268865a950b0be408a8a8499d712444a24ce989ba18a42f684fc99cf1b3c53e4ce583661e2a0bcc179007203b2671c19f0f1533860cb878a99bf045416e45a18b420b6a66ec0b50869336e33f868f01953366498831d1109335e37f85ca958b0b2c5624c21948e2aaa539c0af14e52dc62c48a4c93c31b044f04b6b8abe2daa36dc0ed0db60ab24d1c38118411d9622a87648d730afc35c471385921c4a222c579088900de5d1803685870b0c5b8468589be268a236c46d0d090dce1b183728e2310043884c478806311a3e8c3fd0fa125960108964984f0af46134099857e02621a3c401068d19461b1865094530b2c5144bcd90462f3227dc1df09f52a4615f8a908f9f1ed43e74a43948e290a586c00b161930f62a08c3c97c30b245f0426181b609825bec02316f92f5e05a878497ab02bc3c845bd8b7a2f5a5d8cbb117a9335644b83dc99a724041ee439980560e621cbc02b072d33462a6827503d515f62be893a93a7027c4e94a938186117c5494ccf86120bdc43889e5114d332e0d88772989707142a98c4a995724141ee4c9391be09c448b4c8f8df20d6a4cfc2c9133d0cce19982df032e087262ac45308e6116c4088ae3123930ee5698a1e956b0bc416e8ab50c452dde5bb893497970b6c1098a1e973f074c50f4b45804e00ac2264a218962188a50bc1d9159d0e5601583948677075c19d82b294170bf431147d5983230ec50542718a961764450426185a618dc32087d5199632445108b9d12ba216c5a2826104e227d451b82f7177602f46478875064e05bc23988ad0f8a22a42d88a17129e30bc1a385d5040e18ac34487a6942f1d3c3a989b90e2a285a5a2c2d31442190466586370faa324443a8b4513e9285e2ab841708e621d445687c511520c9c1f981c7065629f4315862d192631542ea857918d22f2c5cf803b142d2d1651b82f7017a0c9c5a28c8f8a1a32aa5a2c5570b622de42888c928fab332c6488a21057e323c3218c1d19621f54655855712ba2d1442b85b105d229c418b878b017a333617b8a368fab332c14b82e106120bdc2848b45017a324c5cc879f0fa9332e44482bf1175332640c82bf103932b6523800c812f025c6564445888a186a663c41902fa1412662c4190a05330e2a28ad886e70dac1b9895a997b22bc40182bf10f932b602681f882b30adc0ac82b282bb05742284cab916e0afc4424c9391720afc4434c8b8c2223aa62ac8b3057e220260ec883057e22d25cfc87f057e22c2538c17b082e3072523c02700520ada510c8ab057e21e24e7c1f5012e0a3a1a0c1d706820aca3afc75f0bf51f5618b817b06b119360148a468bc715042ec89ce839b06440e64423863e178c31543f187e2108a169cc4305a6201c64586371026190c4048a7506021fec1858cbf02ea1fc224bc1ad0f210b4e169809b0b1e193430d849708a6293c1698a711886191445988b1116a32f426f8bbb097205bc12684ff117231543a7464d85a6193404d466194420a5a326c2d318862e7c527864d191a2e7464986451166137c3308bbb052d0b4e15f82d3149e21fc5278c430fa90b4e5388c8b05a632ac6218a1d092e24540bd8cc30c6e32b448f4cc3852e33060d68782995b0b8417b80bd049a0c5c65d891885a718dc1694a7385ea0a62169c2bf14e2322c1698a73195a0b8450e849705ee0c2c44180bd049a1a6c18b892319771c6c1ac4cad943a125c5f1ccb3052d29ce539892885a70d345388c8b073632ec64882d30c0b0a5c2d5c1ad0ee50b4e3f688d3120605ec22c81df05c20bdc1858309017a20d41268871014e12e449b8605061e0c5418982b501720b4c35686ab0d2e1ccc3a880e7085614140098cac85a7240c0968131021a0b4c02b805b00b22f8c4c485d30b561a2434c80e68c0b12e4053817b08b20d6437a86f70dfa0a2435587310eae0584098842b129e136c02b80590c220df416a87070c0932ee538817b191632ec65e8cbf85c20bdc05e8b1b062e279a65ec459052e06b40db87770eca09345a34cbb89be05ec22c82bf1962029c25c84ff0eb63164357830f069e0c5c09680bd020e32de17b82dc996320641858ca7852e06b43c54a71992a329c500858f0c36163c5388cb502f632c426f8453092232843208cb7052e32e60d68a22996f0bdc18580bd10620c5c6434cb58c822492659c1ad0f311f563ea8b0d0f0932c66218caf8c82246a656c089131132ae15f8c43110132a6320892c994f1904652c6371275328e3208a22994319044874c9f916609bc4324c9d932209bc04d49918c6e21c23b2c4df0eca17640de8990993722c4137886299330bfc14c4c9783b22d1a3b2c5d9190a1d943b080b90f4a0ad41878aa4992b) (ReplayFast.packedGroup 6 0xd6c5f3843f0a0613fc04785f7018212cc33387d10d6e1a240e6852c80ef23f467c8645115e03e413888d706de200c1db887d087201dc1878c48877323f467c8645115e03e413888d706de200c0bb845502f60b4c26f8aa50f561ea44b1875706ae13fc1708a20876f137c18e8b63131e2a921b7c1770b1e126c51d40f9880e102447780f90667122422340f991de190c4798803080e102460c88eb19f223f432288af02ee310c46b80f90bb2152c4ae886104de11b4412830b146e1bca198cd2506b503e647e84171006101c20488ef183223ac2358645115e05ec67c8177081623e428480f9188a23dc43e8cbd037a0dbc2ab831d08a202e415686db0dc21b8c4ba803b0d621d5c37a83a7185e2f9c2718b7c860f09e413285a90b5e0d1a177c26f05c60a9216ec01313110a96160831106a9087e04485fe83ab05f413c835c83a3030c16382a8831b0754622417780f221120b2c38b087903e603c884503b215e45a4407991fa0efc480856307ae0f641e980f9115e01e443e82c5043e074430b878d12ea063466a816502ee3474401417787ae01dc1ec8a7305de0464688833305b905961ec83d707a6063466a821f00ee0c3c16e8165100629cc08c416580f2087c1ec83d707a6063466a830f05ba03e445783bf1202074443e82c511fa158c30b878d12ea036c4d38165060e0aaa0b2c07907b20f5c1e9818d19aa087c18782dd01b6269c43e80f9115e18f448283bf1202074416288fd0ac605dc47986170f1a1cdc1528c7b02ca23ba183c0c316c906361df890101f222bc0e8807910fa0b1447e856302ee23cc30b878d137225d4183896111de29f40c64307864e06320e8c1d109e63402093c1c516a5048e093812309fd087e07c8301115d063631e890480f303e4457830107ae0f641e980791006342c03c880311fa17ac1eb83d907a6046c0bb82970532344405986f309ae06cc2e7862282ef03e432588ae80f30efc48080f9115e18f448288fd00f2225c2b183d707b20f4c1678d030c2e1e343cb8795137219a43ab8299013e05dc640816b031a074632588f2831b23f446187cd065605bc63c80e9129e02e46238b97056905de07c88af077e240464c843a80f303e4457807907b20cc417882db02ee34120c4c5a7045905de07c88af06620bc468c416589be10fa07cc0f907b20f5c1e9830f1916241418b8cd502ca087c16d416587b20f5c1e9831705ee335207cc18910fa0efc48082cb11fa09d42b1816505c20d5437c89ad0c2e340c07c880282cb062443e851d077e240416588fd04ea0f5c1ec840508120f4c2058307169e24141db88031a0628a40af816502ee05b464084cf0a0e063468688ea831b0efc48088fd0ac6340c30b87930daa1e5c36387cd07f6122c31188d70b4e00fc2fd81ef031a17642ee8c6f03a10ede1df89010a3a23f407c8a29076e123c21d43b782be0efc48084050812141c264843a81f314741df890103be101c202840908a61264477846108ae235c47584c90a0e183447b8381085e03e41dc4307831221f428e83bf12020b2c47e8275080e0f5c1ec840508120f4c44b830708a6340c401849911de118422b88d711d6132428381810c761834640890511ee0b943a2838111f215c41db4499880e10245ad4307912e062443e851d077e240416588fd04ea158c0ef83d707b2101420483d30c2e28a43cb815f12c61b1c1aa872305ca218464084cf0a0e126446b8a7b100613ec11381a1060d14761df8901059623f413a856307ae0f641e988f30f36185c3cb89630a3a2abc1ad835502ea0b84685ca7b19012abe1df834d11fa17ac1878c8b0c9d14761df890111fa0b2c2b1879b0c2e1e5c4b188f304ea10242058803132e0c3c31a83bf11fa0d342f5864e83130efc47e834d0bd6342c48281890c9d10ee30788ea83130c741df8901059623f413a8405081210ec3c6879712f6258c3638189155e0d6c47c82e102be343447584c90a0e122c14b83bf12020b2c47e82750ac6077c2f581a103d606f45a486230a3a165a686c3bf0c1e240221dc31d077e240416588fd04ea158c20284090c2e183c22988eb0992141c0af835b0dea25d44dc82a912c218b421d88ee9a170efc48082cb11fa158c68589750f1a185c31d8d009a17342c1df890105962afc47c85091a19343e32188f2991710242058634877f23f41eb83d907a619144578275077e0b8464588f90616190c31b82f7190223cc482889702ea0c5c65d4c8b8a1223dc1df88fd0c8a22bc13a840707ae0f6420483d30616190c31b8c8111e624140ba8cbf19150efe0ef83bf052e343c696c19903751bbe2bb86ee9a572c3c4cb4d29961e0d6a693c30b14f5349660d85fe9a4734844cb4c8b991623ba47ecd090c8223f2690cc290de9347e0598a8a9a1324043068d0911ed340620384091a013476585896111dd346e1888bc49a332a7c3794abb85ee0a623d9c26715751e6e3cd87b29a2f06e459243bf877e1bca685c4090816342a4c2c0b5130934560be86829a2707141564961880e10244b04c99816a3262688c1b10de5340e203840908a6340a3cdc4070812114c5ad879a9a1f1f043794c8b9832322a0eac1d50de528ee0248a3a9a1b183447b4d0b861e18d2684c50d0de5341e0b68b18843f01e41ec821f1a0b067c10e421f843e084c3794d0388ca))) (q (q (ReplayFast.packedGroup 6 0x77407b849d01660a6c0db829908a618344ff891705ee1dd458d80bc81ef0774610847f090e0adc15a8397037a095407b8b13061e114c307890d11d21f4c46288d9104e153c0ba862d18b2342c3d587a90f4e12ec25a82e11a12258c3ab86b306b20d245cb852d18da050463140f7815e03da299c23d0a651dd61c5877482bb18ac21185df068d03de0688a47056a0adc07b825501f601140ae807a83bb30840ee8929126e2d9445f8d27106a05d46938835117e342405e82e5092a244c244891f0936239c1c588550aa61fbc308893112de03d400682b5056e296c18781bd10e214bc1338b010ecd2d9661081dd126e215445f8929127a15446438913092602cc14c88e705c20b2c6938309106a2d944384c8783ba3206307893c83bb30840ee88b51172320445e8489093622cc4558271192932060ee860f116202cc2f3c29b0c1a27f445b41dd8bce077424a8bdb921218445ed4ac58a1a24822f3c1dd109630844918453124e0b2c2a886170f2e258c2f349ed8c1e249a2f3cd2717b220ac07a879914b6219c174826717820d5444e830f05ee2b1415841dd9842114c0ee884f0bce214c244849b1092210426f838b087a26343d28b1b1a1202f22f3cc2103ba213c229860f108e11fc24980b31092210414c84df07161dd458d82f71075077661081dd0c26122424a85e719aa342c6938309104e218c0ba8267197d179e24d84531a4e342405e83170bce137c58d87a90e322e14640896b82ea321a2f3cd09017a0c5c693849b0912114c2f387d7118e246446d882902ea12e462c896b0612219413383590dea1bf44dc8757084618ac28285df0e2125ae2448299052e03d44b5878283bb30844f68d2703ba10e468c891119f602cc0ba8af305313466693889b08a60b2c6878d1105320c2417b8d0d09260a2c30b8afd169f1e3413389b9169d3446059878514b63432687cd2715593436165890d10c6154463d4d0b85320a5c05980f50f0a25ae0ca82b691370b8414c80b30f0a209c52d82e910c507760ee891d08fe24420eec2cb0bce349c2298d0903ba2464414889b0aa225aa0eec2cb1a4e114c23f848703ba209c145830915fa099c43141dd81a20adc15a825503ba2b160ca829693db3084693860f106605d425c89ed15e60a5c50f81b314a527b6693883302ea24d43f488d111fe114c48e89ed0bce03444728d09056e0ad405e8255061e0d240ee8ac50316296c04f886f04ce0d6437a86f70dfa26e435587570846331c4b34d0985ee0a6414b80f51a09179e1708299052e03d42f34d05856e06546564d03924a33dc3a246c5856e1b1415a4d01881e13f267dc833092a209a67cc8d904e2328266ac91d092a241a1b2c365170a231a662c50b16dd32f631185c10c9d322e67d8772849f066c127416589be20bc0b28820990320bc1c5882098f7099c57e4c75861a2d22607c6170c1e1544486419b8576066c16d424f85760b6c12781dc97d7142c3b64bd985320c2417b8bd910cd2f9e165826706b92f665e0889c972f05cc6624b8589be10f21b8c3ff06e125ae18b861712d62f1240dc8291636206a5b2c26718552d8e4808b4895ef199c57b826306b52406261890096b725ac30b4b4f90ca2c6c42c4b498c46171c3274b4182d213fa59dca2705352bce170863106120bdc43780bd04ce279c58d4ac580da053c02780fa955f06cc50f417f8a3a242207bc0f702fd29ce5e28a578f3e2c6a521c6f5178928ee554862282ff05fc2034a27835a287a510ca37143d264e3e08654931f22cc164884892c32d144b849518eb231d2482cb35122d2406268850f07b923f62b38ac491f313ac31a453b81a2113429d82b691ef11fc54148f3973e0ada477c51319a523ae28586f291af131c6694343948e0d0c20441af83a606ba461c06f030d22be457845508ce236a457c90708b62362276c4ed0c69225e13a8a8690fb186c2c7c5790b1e0e5a430c8b9108b14444fa482597163232401c5cd09aa188a3e6c46f17b11e6e2e6821c8de7131426a8cd28707142c1c146e389a20f7235bc555125a156c47145558ac2155446f46b18ace157446f45f78a221dda1c1c38307b9120624084c9128915c613a85708b73018465645b7909e14443b845a989a2130c2b9c50b19a515c62b18a548a9724c430889128a3b184449044cf9252133c41a44998c6e2bca236c26f18c9115e2688b6e887705ec5f58356885f01843c5440b80c21dc203bc07712a10cee03b833a850301dc14043ed80ee0fb2030c07700c10a0e03b828287bb01dc1ee433580ee0cd21a1c0770685102603b8b3a84ff01dc13f440780ee290a128c07704a1101603b899280f701dc03d43fb8986134466943e38a221e2a1ecc39301a90f5e2bc857710810cde28785730726111c19b84a919a50f4e23d89448793241c3088916819702740878a2701950efe2888798877321fc269881881f324d448e891101f223921dbc91109a620ca1b7c4ff07c6140a0e6c485089d06364378b85127105de2db83c90b7103e6288847b1682295a03bcd091a1e05dc203840b00ee063447c407989be303a03bc0f919f205dc47e827111ae163c03b8a4d11d501de32288af11fa33e407c827111ae0dbc401817b02ee0b4c2ec84df00f2230c3e683fb08aa0edc03b8aa507721eac3d487a70b4e258c38c87570d66) (ReplayFast.packedGroup 6 0xad415b8255009e01b4597834886770ed41cb410381ea033448980ff0206053e2b78aee820703d406689291226349c0a7891f08aa033448980f501fe186c19d80cd122603d449488bf01fe349c0a7891f106a12e40ba8937028202e4081414f81a2040e15a8103165e053a19dc8e702ff160c57741418716110439b86110e9e24c4575857d0c3503fe64080cd81ea03fc07980cd143a3144627861b072e162c5718b6502fe050467e861119f10506308890681e7070c0a040cd819a22f458980fe819b03fc07a80cd004a070c55580f283870124059829b036e266a079c0f501fe0334024839715c61d9407989270c1a2482079c049008a009445780f313ce183449a81c3143e074c19d40f38f0628f407988f28ecb00944b840cd81fe03d40a08c21019916de30781af8c1a242a0a0c0b302020a6c0138956819b033407f8a47035e16dc3088141122116de0a0892e819b0334146ca6f124d033607a80ff072e2b8c52380cd051a2d9457d85b70c1a24d22dbc5b711b21d9447145b784e2101e3068938851b14342db40cd929603340fe89d9036e289c3068776819b0a0c14680cd080e31c24a5c581129625bc49a494b8b02279c57d84df12961834472494b960e02e4066894b05062c02583ca3d0c221e12580c1bd03e618445804afb8c1a24724f3ca03125d25466288b8a8b6f1e0c3b78c63168d161e0688a3d12a114ee02483810b0e0ef21e4c025020106be0248587035e00320e1c8e518da02f20b1c5b710d503fe1e488b5109603fc07a861b196a349c3aa882b12122cbc44e81630ade14720b1c2e5062e09d429f87db11e2248c2ec8b9916f21eac3d389630d661b541ac85ff02e2058c1f2853b0736160c20f89210e4e32140e186788a77248c2ec88dd072e2b8c583891483bb130c26881dc879303fc07a861b1a4e19043aa8b2f0792325445889e70aee160c29d88b9116e1d9445949e795f621862b78b8a8eab02cc3aa43c981fe03d43208d270c362cbc05e8317079215dc2c1853b13ce137c53e87ab0f52258c3ab886102ea0b941ac8c2b108e31ce13a8ca0985711544e04861904e20bc430883093cf279c424453b8c36034457182b5076a053c08143c981fe03d459780bd062e19046938c730ade14ec45783c909be29f43d487571856349c572882698e70c5c1cb8ae319e222bc4f384df14fa1ea438c875702ca30ae0ba89c10a06328420b88d897b30b841718bd3052d279e18b8919123620a45cc827502ea0b944f34b2f995a0bdc4ee4afb872e17e457188b29297330c22d838b15f5251e417883104e22082430c76510591b1613a87448b6f219442e827110d903fe07f85b71842248a22bc4c308ad16de2db80ff10c116de2db80ff16ed16de36280ff0b6d1b165ec80ff01ea02bc05982cb0d8a183c3c2890d14b614ec4a546c585960bdc362860f11fa2ab43c2890d1136236452d87c118e6218c597894718f51b163ca8757184220bc48686c508d227045f3c4df12312f6607a8bd9012a212422e80951092137c55d8d271076205418b817518b212c425c8431108d2f6607f80f5157602541658d0f0c1a02f418b8bc50dea26e458d890492972264483886316361e7c5e045e7862e02f207fc0f501fe22d449385e7016629ba2f3c84b0596154404a85e70c2e18344a3894b134624822f3c2cb0f2e258c5ec40ff81fe22f42f380b3177f183c45845e781fe179c45e4b4f8c1a22da21bc9a3116d05461b784db13ad03fe07f843710a602cc29180f502a2247414c8d2715e605d4419443781fe02cc21b48599782219221bcb4f01fe109429180f502a2349c14c889b0612216441d8849102a0c5c58d84df08ba05d462c8775096210dc42048598aa20b2c5568175177e11742548a5504ce21625dfc2cb0aa221941338c2b11b618344d18916969f03fc361c0b3157503fe5a780ff0d86244405e8bbf123a137c22a8b1b0f521d5c4e080af10652efe5a786c301a22efc50f46c38d8603d4068844d01a21d645dfc19d056d2d3e5a78911143e0bdc3e08a52969f148c36280ff128e183c4238d271a1e226c68846c581a21b1415b8195165b0bdc14b46c38c1e211c48388990aa20b2c25440ff81ea2aec07f88531a4e025414c8833123a05d457940ff8a4603d469380950532251c170830901fe211c686882681ff03fc41d881510920c5c0ba8c8881ff148c2a882cb181e2ab45a786c2812b034408080ff012a101a367cb2d123912a622e8b1b0d9e185a0a8c0d1089a0e5c2258431086612a41d984ef02a203f251fc17513ff0ba45f3449d896232f20eec50b07b903de26e8bbe81eb077407b849d01ea1254489829b036e2bba24ec0f703ba28fc49e89ff127a1274643c0b3053606dc461c60d126103d607a88c2947f0344461ca3d0ee503de07b81dd1842230c52380f5147d230e24a829b036e2c0424d84890c8218445b2414f829e230c1a44c6d96360e2c3d487191709318e1388a2296cb324c49640f783ba03dc5b280f518c52d9607b8b6503b9318e659829a96cb28f43cc40f783ba03dc45e8b138c1e18344588d1f116d03de0ee80f7004e03d452c4b01835a1e12479ccc1053503de0ee88f303ba03dc4ffc49302830124307860d1216161c0d7878481ef03dc0ee8c21093a02cc14d81ad036e25bc0a084df0f0525be306892a8283)) (q (ReplayFast.packedGroup 6 0x966423831d12d609642338ba510811046623862a81cb0374693881481bb09ec070857d135e0af418e80e50b5e2c1c37d86d50c82186c48784110a7e09d448685770ade236448584170c0216c406e88628b5f039432084110db2137c30d8175063a0af425c827506b61bf43ab86ff0b5e236c2bb89188b5f05d415e831d04ea0d6c37e87570df61b5437a89b9051225d426f861b0a7e138c26e840101b625dc2b7857711be23046768b8f16ba25a405e84f705ca2a8416b8601021616bc53f80c892ef23344708ac312562e3c4b484f70c0216c44358a5b168d25a657184e309ba253c282841d006d1bfe2338aea8823137c26c82bd063a071462f891b082211240158b5d017a25dc5e24411857a02e40138d1316ba25d452180bc81cb0af418e80e50dfe2c1a072c64101ca104436cc9330ade25a2208c2bd063a05d413a841081cb0af418e89a10db21bd439d80e510d926be2be827b00da21fc58984dd09c6137c44084b90f7e05d4320888904ea2d7405e82e50b161ef643b87bd06b21bd437e89b90eae0fcc31581c7110e175421387d1135e21e25aec2f713bd04660aa81189307176413a84df09c60d6c19886f5082e10744bd8982962701b40708b13061e2cbe2c582f705b6338414b4b139626221c2b78b7a9627279c3df817504ea176431787ab12c60d641748b0110ad2bee13a85d916ba0d6a2bec27b01c215f46938827063a19044188c5f105e15bc5724ad1936a254a067c397019e112254fccef132a18b2534c641126528be436806114451b8e2bb8a2e8db30c742ec8c5d0c5d15f6036887f103201b45bd806d015e0c2c6728294876b07142a8852c870f1414041812a84f715f41da838680d3023c0348c150db209ea1dac3b50dc60cea529c1b114d1257e26f8c2a8dc7038c1dac17f00da276430786e3076a06ba371c8e90fa60c743718906876b10e428483b48dc729f422e84df063a1eac3d487a512c61b9438c89ad181e23f430b8523087a0a9c1c781c103ca1c3c0b4835a8c0f2aa43274603969221ba27cc2f91541113e4ba844e876b23a43e9831d121a07142a888af076a23f415386e112ea1b7c35986f50f4a14bc316838d09c613e4386835b04e62bda254c0110081113e4af844e865f2b44154432d811214120a7c857153e1e2a070c06d08a6349c07084950926053c441884b116a20ac49388dd063a0af42b386170f1a268445a8927057a114c30b879712c60c7439d886712460c245b141a589861b8a0a7c0e108fe124c1ca84951a4e114c036814f10ea20f440e88bd116622ac4ec856709be185c3c687950eae2e5c614830f064e0cbc196888f13b222f422985670c2e1e543ab878d137225ec459887505ee0b6c0d288b7095222e452986231692193c30385bb0c06305c29e4a538f8a22b4341877d09be12c426184d118ee2dbc2cc85e5180512a60e28cc2834b32f426184d11989053e0708495092611fc2128d2708a601b457d8175029e20e44298849063a0b0426f860d14fa31640d2884c829f01b422980e1092a11fc2498d27084a2bec254831d13b205d40a788e511b6137c3068a7d18b2237c0d2c7ab0962258c65e82e106ad053e229831d029e303452981a508a605d418e84df15ce2bcc690873b12020632573c27515ce30ba529c28b126a339c30b414f863a05d448e88fd029e1e5c48c89630e760d5c43282e116c512a64ec81751116220443c84df0ace23f4254879510e61d5c27f84b105ee294a57dc81919f620544148821063a069667388fc81c3349c03681a51106212c45a890910562bec308892101c22cf2580ca5b001903860e28b0101c21472580c2bd063a0bdc184889d10ce1c8c4bbc97719dd038665a80e105d2262c4334afb834a0a324fec27302e20d6a39dc26705d20d520d2c45300da069443a883d116215f4244849b116622ac30888b70a1222e40e2838b0aa61cec5c2477b85ee0a5c16d819713e91d1e30788bc834b349c229806d034a20e44238815063a12e40ba838709121d1c42441a59a4e01b40d2849b0912114c4fe82bd10fe2064440887909be30ac3a78737170a0e2c3bd49fd893612242298afb16020c7443f888113fa2dea580cb011626241c6908b06962705d425c861118b2137c48b850912322fdc6574b0782ea31cc1ad4b0182ea21fc644888095f7126c2448613103233ec4148821063a3034417850915c905a60b48d148e8f137c62c41a59a4e2bec419817502fe0cec0d2874710dd069618e8267184e069257dc17f063a01b44ec84530c1e1834485850907692b8e00f8021055905fe036817e94df0c2c4ac4a53997a05024fec8790a12221c13889e78c8222224ecc9d910ea0b1445e49d9857a0b2c445440b881620da1dac911076a2432145c28b126a154c47248eb91d632f24b7c5090675255e14e894b8362287a479ca650f0522be18e814e8ecb0c2457c458b863a0c5c439457d977e22f2220c9fd05390e1e1c38846876b053c607433b94a624420bfc88b0c1e21fa0a7c9a10f190506306888482070b8414e80ff83661dc207ac1c506b61be43608bc7053901b602780f50ea9013e06680f5122603fc0278c5115dd013e066891301fe03d40a780cd01ea244c07f861b02fe0334494891301ea03fc081861b06762b8c48f84551a4e20d425c88bf02ea24dc47381410172) (ReplayFast.packedGroup 6 0x19fc02c802f04da19f437e8358815715ec0fc89350b1a0fcc49c4091897205d451082e1063a289c0558975012102ae5138a2105c21fa446888ff0d521bd41ac826d04be287c14d818b013e259a048c4b9063a05d462c84df09c613743f488d111fe036c14489b905ce0b54315810b03fe080410282070ba2033c0de82af01921a343478741001219fc02d8377015600bc13684150d420242067c4df123a138c26e84d90fd2234406783590dfa1d5c28287110fa2239449c80490b1a07e2067c25d04de07cc0fa825b12720114024807b0aea033a253c31d006e036c31782e106160bdc184860f11fe23443f48833017a21bc0ba8a73178a1bd437d8975051226e42538aa105ce0b54195810b0402081410380c90d1a1a3c3a080090cfe016c20a802f04da1a02317c60f144115862718b408aa70d6c282823f00d1121e0be835b011e141222dc127006e114c22d88b10fa62314488831d05821474170830b05ee0c24413889910c605d45398bc5120e1bd437c86fd090e25d414489b9135a1d5c46c8cef05aa18b4315861718f2091410385250ac20f44388894c8a3b28dc3c244e184de2bac4e58358893b0c2c0578cc10529116e3078b8288830c2c05782f9944e0a520bfc403080218ba093c03700da21d443f817f01ea32c405e858b0c82222417c826f024d0be617284b902ea0d6437a89b9094e0cac3de89ba824f257442b40f585ee329a070c17505d20d5a01bc0f5006e02cc45a884b00da220c07082f90d862274072886704ce0af409389211782069c37a86f912ea1b0455080b90c820404570892485f300dc17c8923124e0e0e3068b3885f300dc45a892701ea02cc425806d11060af418e860d157e24844ba83830dea20ac39d876510cd0a3618e8c5e824f0c742b7892318be32d207ac0371212147407a803700da32d445a884b11060c7462f8b3c81eb00dc14640e594ca1e6201bc03701ea039441e80e105f222cc05981270ade27242bb899a824f01b443a86c3111e0c9c05984331172110445b8c95154a26d40934441870219042fc44378aa62b621dcc4df08b631da17cc03705f203d603680e5107a276445e8875006e038407a88b308ba02cc1dc878d18520c3c193888f05ee0b6c21884c309a216945b743b98c2e18342b38437115503d601b80e5107a01b443a80e1016610c426184d116de03d41878327111e0bdc14e82db0772085c51640f5816610cc03689d9117a21d430688b7070222ac23885670c2e03d43c643b981661102072c0e5006e038403683b910720c7417c86c3109202f458d87ab12c62a0c40a817505ca0d645d4826f0b350ee6072803700da0ee424e82bd11021b0c05e858b1a4e2c6c40c87ab02ea0b944b183d706b112761dc80e5006e038403686c3017a162c24e8a8309c2196c53980b314ca1de232dc0b311e51386270865b163629cc3d5881712c62f0232dc865105224644e482670e7619042b7853f0aee1bec48d891711b61b542d88b3e89c3071455f8a9f12ea137c37a8858893b22045398d271031046616d811905bd0f5e13a89e68773039401b82f9816626f4633427b99e6287a072c0e5006e038417c831d04f6214c42482c109be1174541881502ea29cc41d82f70c1a316424e884c84f70be4072803701c20ee448e8a8300da0c74690883313b21cec13d43b980da276417c831d01ca00dc30683b9122e1f7c26f845d14fa1eac3d487a512c61b9438c89ad054e2afc270843d11fa185c0e0837103ca2e1a1dcc06d13b20c741c18aad07720f5c05e8bc50dea26e453e8b3487af0e0c556817505ee32f42588b3509be117462c43b9863a2afc5f783d687070c2c2698cbc85f3039401b842500da222c41c88811286137c059860d110a0e0c58d887305ee0be465e86fd09620ee43ab89be87072214059888b0f4a26b447e89a310f10be617b888b1a2e32f442b8a3f0771040e0cc877081eb25d44dc82f90551039601b80e100da2a0c072883910a6205418e82c1016605d4219860d109a0e04420847114ce21042a786170f2e258c081835681cb00dc0708a83087201b44ec80e50c1a03d41eb8383125602cc4808430870702cc218843309860e0a1ebc31d038a15444578abf11fa2ab437089750dbe05d435986f50f4a14bc4fe8ba30c5a008c1c684e30e1a2bda07ac885016610c4285865a81cb2a0c059843107f603d449780e50a1e24d2072c83302ea02cc445831d13b2151c072827b90de02cc09f40f5816616a421840e584ce279407a82f7017900de01b806d10ea0394193888f061e1dea12cc5d91355039613d803711621f1c41e806d10ea03840728c9504b2137c459861b16ba14fc44783d7117215bc41243d789b207142ec8bf507e60abc3d380b90d6611241c4853084b312e4036887507ae22cc4308259117115f6359895287af186c31687a90f4e1d5c35983d7115615dc56188b9024e22da1ebc46718ed09662ec8aa50a9a2b42072c037103a2eec53d40dd80f20aa201bc27b01c201b406e883901ca211c25c8175063a1ed441f864110a2096426c84dd09c6137c424861b0a7e15f405e82e5006e21041eb8ac3109e21341f987a70d6630b41c48446806f0c7423384170dfe1d3c3ad8753051226e44b1871505aa0fcc31581c706b2167413c803716fa31022d7c71b178915f65ae800b0ee1))))) (q (q (q (ReplayFast.packedGroup 6 0x126e27b880909361fcc320822305a60a6440787f10ffe0b8418481750972119c27087f489372aec6124497836600bc16587f3092e1b3453a4497892e0a6a0d9c02f0366203c320849a8aa70bdc53a449d8b82188a111c30b04460a620d9c02f101213dc0d984b90fe20c2c24e89dd17a91276017880909ee06cc25c87f10616127432a44f7861e0c7418b87f7017a0acc17b8297032a1e420d9c49b005e20240d98b9108ce1ffc56186548367126c01788090f5a1ff427b809f03661fcc11187f102ea25ac26e84e309be201c62187ff15d61d3c3ad87511372258c398835b085609e41bbc3690821088e1858a3717a906ce27b849b005e195401781b3052e0b8417b8223017906ce01788090f5a20040dc81b30fea2f543f8817505d225ac27084df06ee1ffc4038427101913de0178655005e13dc54587f289ef00bc0ef849d06160bdc0c284a78c42000224ec29d03661e4224dc02f1419006601a8018892b175439044898b92188a22dc46b085614140778089176a0e8c210804308ab19cc39642258c56089431641f78dea1be44ba8697054e03bc0de802d03ed110601a80ee87ab0ddc57d4383818603721bbc54d13050db62df821704690d4e25c871c85cf12dc2098504844b138c62342238d8a28aa0e1c75b0a09064e17e8b4881f7154c31540e589ba18b2036cccb052d00be036802f111a22fc49480e501f604164898101892a1d5207dc0fb10aa181432082e106160c2417b893b106a21c4453826f02ea12e418883590dfa1d5c37f8a3311cd03ee15e80fb05c20c2c18482f7106a21c445381750972099c18889e506a624dc37e86410eae24ec37f86e311cd03ee57787c10ee50396017893d01ca183c643891281cb00bc45f8929127a01b4446885501ca03ec537883502ea040466789370a12230a080c175058204043cb896313fe0d741ab887104ea0c3c188893b114e171c16d8cb70c46085c25584d11955040605988fd11ce124c60588c281f702cc45f8a6f106a0ba45dc40e5805e2c8449e40b1853a065c3b9402f805e00dc1ea80b106ee249a058c06d005e220c01b80b1088222d41ea80b301ca064c18e82c101f6070c082810102be047605c89d081f7110405880b301ca064c433882b113a114c23f8493122a237407d8383124503ee160831d0fb62324478854f0c2e1e343cb8975051226e44b18cef15420b541738143084618ac1aa8357039202e4062859d044a088c086811d04da057c07d87c913ae00b41b6801883bb07741e94441815e0c2c659829487ab00bc5ed411f84de1d12058c2f717c500be01b802f0162198417080b300da21d45dd8abb0612223c42d832701e61f1445488ad08a611fc24988b31156137c53e87ab0f521b9c3ab82e705aa2e5c084810d0402081c0a889d7023e3402058c02f006e02c41bbc49501e50cce5e28a730dea2464629891a81eb251c41440b1805e00dc079802f084a00dc036845308fe124c07a831d0666137c058817507aa0ddc16088ff11a21fa44728a2106120bdc43780bd163631643d587a9097612d44b186e70eae0d6417382d5172e097c0848b2886ef05d41bb43d58162046c0178425113502c6017842501622ab467d40b1805e02c45444377863a34841ab433388a6335446d82c1093a20a40ba889b06ae1be44d686170ab6153c48240f59116220443c80f509be21cc58d8775110e14240a042af910e2224440827110f1059643e8c4318321134628815b09de049e1ea84c3182102ae1db860281232ab4419402f806e049c017809111620c7405584530c82243c627890d0a3a0c2c18482e1055d02ae093809111620c7401b802f01560b840b28641121e313c486830b06120abe4138c9b02ea32ea0b2c2e1063a23a446287d30912241c26f830b05ee0c2441380bd10c605d458d8cbf0f561ea4136825f0dce1d5c16a82d7040e04240a840ab8122147401b40918156024401b8951005d02ae048802f0912126c4598641108a17e2048c02f006e049c18e809105c20594229845508ce190462780ab02ea0c24157891b1232327c65d42af9886186c62888e311c2217429f82af11bd07f62d889c48157119c22a830b0155059604882e1024e0c7401b802f02ca05d40fe8641189e0ccc4b5830909be219448d8919068b09bc65d4333863a310c1cb8b5f12d50abe137825b8b622de20fec31d02ea12e41708489093625ac18484df10ca236c2708cae82cb00dc017809102ca31441858ae482cb122424d830b05ee2ecc410882910361ea43d387190daa05942848641105a20c4067c5570b62105c5c04091805e00dc048845508ce28dc3c18c430edd02ae4108c4310510246093831d005e00dc51b875914f61de44b584d909be0ccc3c1402f824e00dc01788b112220c74160809108e2236428e830b05ee209c44c8bc50dea25d467781bd13d206ba048c037024e00bc458891105820c7428e830b05ee209c44c8bc50dea1be44ba89b9135a33bc31586170a4a1834551402f8e8e116c093803700da0c74253893f05821104510883305c20bdc1848175068a02f4437809108aa119c4728049144e02ac1ac86f512ea00ba055c25d04de07f42c68938805f012448e81750fd2234447f831d01b60a244dc82e705aa0cac316862b0216080410284f70ba2289c05581bd055e0324346868f0012) (q (ReplayFast.packedGroup 6 0x12e4273820b152202fc1468411041f23344638b691181082e42b842f1031063e05e84b904ea05760348032810f0a5c0478bd3010e09d41ad86f90d2e1b0407480b9056e06f40ca81eb0ab21dda043c8150b7220da042c02f0366005421480128067102c40a401382f611ac009897f0036021410c848680371be437e86970eae0cb4077401984f2107457a835a8027004c3dc8a5b0035004e00c80bd02f600cc1ad85cb08d6316427184dd080225fc043874f0eb61d444ba89b90cd21cc431580ef01d210ac11f801306c6199c338815d031e1b5c32e83d6831f0d8c0098275188e0da4021415d81720a5c5ec82b7032a18443bb4087811e021a04cca370eb2063c3c184850891023e51b895d1431021e235817b0a0a00644bf80bd00660d6c62c84e308020574043808f10721b5c11f823d0c562654677408f82f600cc2358c5909c610040bd835b04c619fc3528b7309ba11ac19080990176043c047803501de1a4c4ba828913722eb2043c17b06b611ac62c840104ea20e427d80990f561e8c05d86690e62021c07780130855057652389de811f166c07d817b06b60c8412e8b7309c61374200826315ee19fc352810f011d03ee32088ce811f1c3426f84e3080203ec4b286dd0dc21b7c37486b30f4a120c16c815d03fe103c1c6852f0a8e32a45d8864106ea08d443640878a0a0d6c62c84e309ba1004132827505ce17c42fa86830f9e20fc27d87250f46082c343403388d6316427186fd0eae25fc0c94007800e083a00cc17b08d60a2c4bf81470066006404780871561086660380ee80671ee450486410f6a09d43f24019851625fc1688033003201a651b8a09143100660bd846b064200643a7875b0ea225d44dc86690e6205fc077842b06c6086200cc17b08d62ebc28281930b960064320885104ca1bfc03487ab0f4619a439880ef05ba10aa00cc32102f611ac13182750cfe1bc41758377078a2ed41f083e70e5e1cd400c897505850dde341872d08d6116c21080ef15b61a6465486650a122ae453442198026316431584dd047e086433383690ce20b0c02143758c8206e443640338516291c4db829912fe05ec23580330e9e1d6c3a889b912c619a4398817f0b9603bc21583630026316431584dd06ea08fc4c483770dad00ce14c829712fe05ec2358baf0326172c1ba8837037200ca1bac2d104c619fc3788bc905d5064e235850501ee1bd437b86f913721cc434b819286a3007c00e80210db50c861eb8838851705ec235835b0dea1bdc37c86fd13721cc434b87570ac21414145808912fe03ba18fc1f103d207140df83ad0ed618442b4428b88d6141407b897f032508660bf841101f5064e2358bbd02fe03bc2158bb506c60dd207dc9e70586166a00ac1b3002a0b342f0401581f60c5c1878015096212e430780bd106632dc31181150c0d0626007805c82570b6c31181ff0311005600a81b302f6119c07d831f06420c5c18e830f0c1e222c05e8cb7020e28844298267025601f410c8833014e064a10cc2db0fd62a7408a864f00f6171410c8cd282570b6c65b810702f604ac0c98833022a193c2e28cd30387086c50f419385d20d74503812c825723fc33d88d1075a062c50f401581f60c5c00a84b10972183c05e886f032620ca00ac1b302f6119c07d831f06420c5c187846b0c1e23fc05e886f169632dc5a4810709561bcc26b883307be029c32785eb12ba214c00a812b02d61a5434b86ab0ea60e1a095c6830cf21cb433a84210256070a00ac0a711fe05ec235815305160d4400a412b8cd21abc052805f02550a2e1cd80a703be00fc0a98adb0d3224bc3328509051607c222dc6830e5a1b5c01f842081f706cc30785e109ee183c41984b90366029c3f488d111fe05ec23580fb05d2038437a86f70df21bf44dc86ab0e621a5c3ab8131085603bc07b85610a0a0fac02b83758746089424d40fb8c9e13dc3078833097206cc05387e911fe05ec23585eb01f61eac3d187a912c619a4398875706b603bc21585610a0a121c0098bb50746108422d872704c619e207dc5eb09ee183c41984b90366029c3f488d111fe05ec23580fb0dee1be437e87310d2e1d5c21580ef01ee15842828089176a17e207dc5eb0c1e21bc27b8833097206cc05387e911fe05ec235835b01f61d6c3a886690e6203bc215808506ce316431584e3047e1b5c01f849711ca0dd4497857f0b85125e3f4856c81f720cc5b9817b06b612e405387e911fe11ac07b89c112be1584282848709b2247407d840f07ce2ed4472872f0e6a25ec33486af01d204ac05c809d02222a5435186a5126a1c3433f838d047e14ca07dc46b02f612e4282840d090e15844e080f706b621bc2e385eb0fd2234447f849b01f6097456d8497125d17e61d1849a8bc30b242bdca2110a515d667f8a3a8adb23440ae896f126913ee2b080fa89ef183c19d860f11d5126e21087290e4e1d042f08678892f119c31585d10c1615b430788d102ba24d2233c60f0fd1051e2718c58802b029c16486950d2e1aac39886f9026210ac1ae835717da2f8400a83eb04ce051a0d9c02f101206cc24b88110936027c27b87f30c82088c169880f0fe21ffc0ba84b908ce1bfc3a8873108562b741b3880b036e16144ce852089ef00bc27b830b05ee061431084fa89ef00bc0d984971022126c05b899317a9) (ReplayFast.packedGroup 6 0x9962388c5484970c0451b423f873633d210bc217023108b62b181ee844b17ec2ff83e5083d08660b680a701d108565ac8408841f16140db8096841725d44dc82ad0c5606f42e88c4483f717dc49541e987e626d461e41d7901e1fdc146880c839f0b540e6c191039d071e3e08a22836709d43a14193862e0b9465d418f8b1a0a0c0c781d703e9063e2c6828313aa01ea0aeca27143e074c0fa415593b2214a0a7c26f13f5051e0658b2c82770ba40b8826d06b104de307812b81fe2dfa08fc6471271043e065829a81ff190c00240f78ee2065c16d40e7944e214a065c1b701fd01de09b84c500ee0fb410a8236817f278c6174005800a06841a68625005e109437640a983422cb2002c625069a1094002409985e6262a00fc01f19b500d60548440803730ec42940078d561a52002c02f03660014003801b023605b40c28087006a3074164884b0c822574126892510ce248c13782e9197500d601a80bf013209bc65a409985d205b41ab86f513720a244ba80991106077c320892517c60bdc44e8cef064a0b546838b99038e0b5c3168205021a073c272874b0d7502fe4ae886681332574126864110ce248c49282e904de1d0a043c30f063a0c5c4418085817a004e17b8012806b046c01a805d816e0a62009c01305b5006e002801a805b1354244401b90560c2c14b81990f31001e4f68005836600bc235817b000a0c2c18482f7030a001c05e83170036029c25c8c590802137401682bf059200ec042805d006a190465c8a48810b20dc32082d3049a21b442e886b15d6278c1f9402d8972029c18b817b08d600b4574401b85ee02f418b830b05c205ec5d9801b0592332440a8641049a20c41a2882e80370c2c3d8881f10462ecc17b80bd062e0b840bd846b06ae1bd437e8975051226e43ab832b0c5603dc0428819154233bc05d82d505ae09140c88207021e1a8c35286a70cb219fc3a480a90035021617b80bd05c22ecc18580350c820934418811f105d00d617b84a6800f001418581b3005e001c16682c910a602dc59d401582b20a0c0f9400786160bdc00383091472179c25c80a702f611ac01a40078c1e20ca002c1b3002a001c002405d85ca11ac0bd84b9028e09bc27083590dea1bdc37c86fd13721aac39886970eae071c098842b05ce016402b8363044a262400f80e6800f0afc16480070077098441c4007852e291c4db8102800b00540d98007000a0c3c18e8317017a0b6c0098ce2800b05ec2358005014e12e401ac0e1005b006c042400582f611ac01680bd05c60d5c37a86f90dfa0a244dc86970eae0cac53e80f7000a0a8414c809f01d2032c16b400582f611ac17183570dfa1d5c07b86f90d2e2ef437a89b90c5629f4195817f051225d400289e7154233bc16a82d7048a081c02e80bb021e03bc35286a70cfe006c04c803b006a1d2202ec17b05c60d5c37a8289000a279c16a897519de06444dc862b048a0b5c23586fd0eae03dc37c8697177a29f4195817f0152028c08784290d461a9428280870cb219fc20c8035907e231c62188c0800b05ec23582e306ae1bf43ab80f70df21a5c5de86f5137218ac195817f0512071c1738035000a026435c8cb110710016623867f000a229201ac46b02f60b8c1ab86fd0eae0b9c13786f90d2e2ef437b86d1015210a400c850500ba17b4118402d88d62aec04f814f005a05742cd809908d605ec1338034805b2aec04f814f15220a840bd846b04de0d6c37b86f90df61b4434b86d501de03a401680b9017e006420e8099007601fc258812b0c46169c25685fd045a14fc2ec81ff05be05541a58255049607ec424884116d2213a05fc17b08d6027c37c869701d202fc37e875705ce03dc37a89b906a210441e7874d146e184441f813b0f822f3a0a7cabb031e279c0ae809f02f611ac2cd826706b61be434b80e90172053a0c7cabb013e05ec235826f06b61be434b80e90172063c00c841d013212c431185a70bfa17640c98a37168e2cdc3c54193829e20e20c7c17b08d6027c37c869701d202e437e875705ce03dc5de86f51372063c51b8cb107e6325c15b418f817205fc0bd814f10ee20e41ea841109ce221c060887916d222020a7cd05052d021637e875702f611ac0a38192806b0d6c37a86f912ea26e434b817f01de00d404240fb82fe0b0a043c17b08d6099c1ad86fd0eae1be4360869706a2184c043803902f207a466380b901860714107831e810f05ec054826706b61bd44ba89b902fe021607d82c2800f001c187831d062e02f416d814f00270a5c5238954800f00540d9846b005e004c0038085010e0a6404f80990b36057651b8ca2813305ec1768273011f1a5c647408782f611ac13c835b0dea1be44dc869714fa2e6431684d9085203bc07482ed007602e404c8841109e07344244085817a19040c784b10c46169c25c817b08d609e420e835b0bfa1bd437c86fd0bb21a5c3ab850309b2137c214808701de03a4176803b01720264427883910922104242844e800f00bc0d98015002612c425c84b7096602140ae80070c4618445d8400782f611ac003817b0b960d6c13a808f1755001e37a86f9051226e434b817f065618ac0e38bbd08221754002800682bb02f4320815d031f28bc1a9415d817a12e40bd846b010e063c1ad86f50df226e434b8bbd01d2057405c84b3096e))) (q (q (ReplayFast.packedGroup 6 0x17fa13dc34d1412333455d80ff12162424487886317ae155c64d85b1104e0ba453841a3802e00bc06d83c1093e190462783a9026e241c48682711211005e00b81a304f603fc1ba884684f7005c0d183750c8200bc0d18643059205f405f80ff121e242413a8565082e05ec19885d912d908fe486890f051a21fa0d1c1a3005e05f400b86430f6e189407f884716ba02f4320847d151e20541728841109611cc0bd8851047e105c13d8ae908761be437e84d90e2a1d5c2238aeb071212c430c83a684f700ec634827b0a6a164a0d1c6410345088e17183aa834700bc00b817d0c860af405e8b1d05921894111847d151e068c46e88e3104216bc5e288e10dea0da4076887886d311f413d85350c35068e23e8a8f0d360b2401f81a3124a20c423982e5178a2b1c37c80b916ae0da20d1c03f08fa2a3c34d82c901b609d41ad86f90d2e1b041b58473034630041c48c5686d70b2413a803f0d360d6c57881a11242040452542bd844611f45a28b5c84472c7405f83a9007e0b2409b827512161f4c4628909132e05ec23984170e261bec5788ae706620dac28c86d509c613742568c46817f04dc46c401782fa00bc05f8223017a190400b86430579005e3208016824b245441588671106099c16140178c860b241b88383002e049446d4383923624941688a6f1061005e3218371049a159400b4371849a0e0c1e042238446190c32082bd8c4a142467842af855e220a111c0db05ee1904321822311b6238c46e83a304ea0bac43c42238c82190c16480db074614241b882af075a246c6258932817f05f40178223017e02f20bfcc61163502fe05f884111b6049432088e2824b09d432188dd169a2c6a05fc6410c860934092884910a2212c26f8b1b02f602fa092c643049a0f1458e801794de005a047c0b506160a7200bc03f05921a6c1f08af106b6023c37a86f90dfa26e434b86c10eae05fc0778c0103de005c15e83d713760e84061841b0cfa245441481250a090f8613a8cf712360b4441843d790a2246c4448831007e118c061816d164e2a821eac849102a20e45b980c30dea25d455043c58782190c12683c4879f03fc48443c58c820e0e1d480ff108e241c48482c907050f0607f88d88757099c4f08b6a875303fc487438389be05ec57342238c820bdc32180db07460eac111884111b6238c46e827505d5088e17b83a90c86036c1d183ab00760934111884b19ee245401f80c3011e256434d422387062144111891a870708fc1e0838310910f060bd803f04ea2b9c3138af109be027c0d08b2515010eb6126862519e20dc4146817b17ce2b9a1d5c03b049a20e443c8881110605ec26f8ae713cd0ea606d83a9007603fc423890711b2118c32189090c8205ec26f8ae7121d0ea617b83a3852e291c1c3c9db159d058e0b1886682fb02140be437785e62f2a1a9c1a706a50336437816d01990dd623e8960849b093446e824d08be236a1b8c8dd122a220c625892280770d3415f803a86db03fc423436988e600fc34b871502a6274c1d440ed937225d427c408f811e03b21a9c267156d0d46586800c834709d40d18aed132d088e01f82228697140c39c83aa85f70c74061868485b30bd44ac42bd918e21dc11188c884f711f43ea424d88e6118c48a4223863a030c17d41f181721b3a0f1c4bf11ad075e55589348257163c06a40cd84f620ca01bc559034e16c439d897d0a3500be0958625069a00dc0668911016600bc24789cc820316c40d386f70df21bec3ae86c10daa146c0f883a30c01033601b8625069a013e321802e806f00dc0958625100a204402787f3019a313c40686410446154c40787f10ff2190c404816505b2201c169834a819b013c3f98453091a11f42488809100e1ffc26f82230fe205d42a987f9163602fc500404f8fee0c7415e804f101a19044078275019a15bc30d8643101614fc2bb88090ffe105c54787f102ea0d6c37d86d50c0216c41e040cd8c82203c3fb82bd063a114c246847d0922202440387ff09be2b9c0ba8a6f0fe1013e291864103ad00de0958625069a00dc0f1804f1222214c079848f0199013e0f1834d02021894321804e83c700dc0958625100a20443f98a4f0ffe1904321880f049a20240b2880d04e2201a01bc12b0c4a0d340ef81e306a224440598037139a00ba01bc625091e00da1a8c1e303be18941a68643006d078e09588051022078c50086431012291c13a8351151e1fc40ba819316ba1fe21a8c47d0922201c1a5c2710ffd0d162a7854311bd04be4ba8289137233bc16a862b048a167409785e50d7a1df20a2cb031781007e0a2809d003d0cde170894117650cce2d2819f0a290cb651b8b4286570c2c31141cf862e062405e4085861e0c5c042417d861e0c745974171897205d41ac89cb0dfd04be0e78cee8253027c4ab40eb85ee05c402b80eb013e0a740d080df0452169c0ff862305be12c4083812e81d704c409484b1020e188c16f85a701d500660be8018864311ec19b407f803a01fa18fc4610ee90c36165857082a32ebc0a842fb88be316a176c2fd0ae90bae15f8d2a802b291c00a4087810e24a216cc3170665062617b8a2082cb11f40b2407f80fe062203bc30d00ed0b4618b8a7285870b9468342b7861a200a156c2fb06d900ee5fe803a8517008c1b8427985e6294a136c4c516d9) (ReplayFast.packedGroup 6 0x1405d8641090a00bc1b682c901fe025c484887f19420c7413a89970dea25d41974085800a02ec242836d009a00bc06d80850532186c56184270a7e02dc07f8ca11216243460282750bb207f443140bb805e0db432183cf017603fc483887f063a0bac13a8641075102ee1b680850c820ea407f82751a46241a055c5130019023e061845f063a0372025c5830702012a03acacf00ea0954624404d800a01342428a1d011d025e07f823e811f023c17b80bd062e0d34321802f01b60c2c0c2869b06120014026848505c2186c2c485770c42000421683b11832136404b82c919ad025e41b881510a202fc427408f8c8600bc17b80bd000a013424282e110960b2430d85890aee340c491404d800a00bc06d804d05a6190c1708a1d09220f3c09b82f7120e030405e404d809a02ac00280970c860b8401782f706120c2c05e858b011e03041ea88651102051448c85771499023e092884a809b02ac00280970922190c170802f05ee0c2430d8085017a16242bb8383009a023c06089228157025c3218005005e0d34164898f10960c240bd8b71106e32fc1378850812f0db432183cf005e0b2417082f7017a030407f8906806f186401b404d8d8a2f0c3a2401785ea0bcc40b4005802e00140268a20800b005c02680cd0c4a0d3400280970b5232f204bc005084a005c472802f10a600fc026806f019a249c0bd8625069a24bc2af809710de02ac1db8b4881570d34312802f002e03340268005124e05ec037885311ca00fc212855f012e21bc05580bd16e61be434b812918f902ae5a484c307f6134c10b4097869a0d4c0be82e305d20c3c05e8833076e32dc0ab82ed0c9d001600b80cd000a2442037c5e1005d013600b80e3002e0c2c419830910de0bdc05e863105c200bc47280cd124e11cc0bd88ff0fd22344497804d01c2035c37a86f90df61bf442986970e2a1b543ab8c79019e025c037888a812f2cec04f80e9143e02e451e406f937218ac316897508e604bc6778aa10a8a108c29485df039202ec0d1404d85ee02ac00b802f01b618941a682bf0592222c4298c3b16760a4c50f8a3d03a61444069809706921644037804d0029033600b87eb001a143400b80cd026e24440558479099210b463f83f50c45035e01f8222819b005c3f58971002e1fac066800d023e005c185883305ee02f4318802f15d21bd44dc83f302cd033600b87eb005e036c15f82c91116214c59d8293001a074c28880970c8e1642060c31702fd02ae055801701c502fe1378192815702ac00b892f11ca00bc48e87e911a202fc493817b14420b8431882f706120c2c05e886f10662c6c16887ab0f520afc4b187190eae222c09d835904be030449a8c83166d030626f84630a8a0e2c45084430bbe03040a840bf8c8e02fc05e80ab002e24e45108017062e2394497891d03d224d4055802f01b60c24185886f106609bc1618a17111502fe0558017031102ae0178017019a249c0bd8625017e10944728853007e0b24497891d069a2bcc06b80bd062e0b4411180aa81af005c42980cd124e00bc0bd891d15e6239423180bf09be03d449c892f0abe00fc16480d702fa21bc0c685c707f6143c26f892f11ca214c2af803f08c61fac49a859518960e2c450888b06961744206860b16960cf413f417d84ce069c57840d7802e00bc48e87eb01b60c3c18e8cb71116035c0be8c35001905f600b8853005e05ec579824e81eb00bc0bd801710a60b244728627185e2b9c04f875b0c620a743638c3e819b191c07a80bd062e005c05f892f11ca214c2af802f007e0b241ca891d1272165c13a81e9126a05f439180cd06b505f637a86f913721b043158b5103dd03d600b80bf099224bc47288530abe247417b86470c4624e42d3827501ea2dda0b2c43502c70fdc1c240f5987a17643af40bf802e0cea047c9151232172c3cf8b98802f02fc00b86250c86059400b80bf0c8605f401780db069a058c10781b70c8206f40148b2d011e02f41a882610a120abc67789750dea2ba407a882a82c719040b141a38e220dcc1d34163805e005c05f864301b6058c0d180bd070600ec5868a22834733345114163802e02fc321817d005e068c05e816311b6237458d817b0f56258c4ae885d05c609bc1ac41638c8609341a6820b04c2058c291825b057a0b4413d8916857b05ec1a6826103be32c435c8bfb05c22564414427b882e05ec16882e515d223b446387d7110210ec37a86fd066213744dc8757072218ac4a7870d0929096e1a68261122a220c33586f515d20cdc5f141639926058c52d878303d22d1a105c3950c4a25740b185790809058e64981630aae0b8c2d8826f04b629c449141a38c86093406d834d05ee28246668959165a0e8c1308cb319821de450c876f09be105c174843a817f005c01780bf0c8606dc3208b2d017a03fc484890f12da29ac413817b069a064c4ae8c9a817f005c0be802f0c4a0d3432181a30c8202fc13d80bd01fe242c3e988e9118a2424487817b08e6105c15e890d060e098443f820b071229ac41383318aae105c2398ae905ca1bd437c843b12ea0a244dc871509ba33bc55082d50c560e9c05d81910baa0dca105c5110416209c1858bd70531082e57482e50dea10ec58a820a860f15e4222853908090af62ab84170bb20fcc3d487a70eae1b546178a99060e)) (q (ReplayFast.packedGroup 6 0x222a060c6370c7224e200bc01700d311bc235863b0c6e249a00bc0bd0182005c31d863701d60c3c17b8637065a03d4307808f18ca1be434b830f05ee0b6c0ff8069013e0a7409f81a1155e21bc04385b1125d01a618782f716b203a405c806881eb249c186884a81db183c31b891c802f18ec31b801701d705ec4f6401781820c3c17b863705b6005c596819701ee0c3450f4017818218dc31d860f03be0c3c65b8107124e222c47f83190636005c05384b9019a1ab435586970e661bdc3a880ef0856075406ec6ff05b9005e47f81df05ee0b6c0ff8cb71066005c66f82f9022611b4137809f143e2d9c37b86f904360f7454b86d10d2e0f7c117807f01dd033625c812c818304dc31c8ca50c1e24e205dcad30ee5025e5a1878a810b0f7c1ee40698336003201dc1950ee500ce16682bf0076222a00bc033002e01a203ec1ad053901be28983dc80af1834002404b835a1dda01bc005026e06ba002c0cd0096015c49785a9019a00140258057125e0f4c48e802f0176249a017c04b006e222c18e802f057e2fe202bc04b019a109404283b700ae21bc03782e5012d01be025802f006e222c18e80cd010a132449382bf17f224740028625069a01bc1fd805710de193c19089350b961bd44ba82890b7e01f414381b5046a0ab40ff82d5017901f64458abf10a5015e0668005009600bc01b888b057e0c7404284c9124e2fe448e847b084a134c34d83b7096201bc17480e10dea1bdc37c89750d561b0403e89350182214c02b8131013e0be202bc04b000a03342128037111600bc15f831d0992249c5fc891d08f60edc07086f512ea01f449a88ff11a2015c02c82a70552072c0e48b168183069c3d94085819a01bc0258005005e00dc44582bf063a02144938bf9123a11ec3118625069a193c3048c3315522d244378431013e05ec547883305d2038437a897500fa24d43e1885301ce1bdc35586f5137218b40fb84d909ea12bc083812c810b0334002804b0916021454780ab90660ba4172886f012f025c05e4085819a001402586471272122c01b888b063a00bc15f84cb106605b41ab86f512ea26e4335807d07e624d203ec32f123901be025803711160bdc05e82e1063a00bc15f80cd000a01bc49382fb0b96247437a847b01d901be00280cd0916012c01b888b05ee02f41858833063a00bc15f8b730dea25d44dc8aa1161607c431640378096033401b806f0b52012c1a68005019a00dc05d8625197901be002804b019a00dc05d838105c20c2c41980f50b8215fc29082930a160fec21a4037819a10940258625069a00dc41983b700fa01bc63a886e80df012c01b883300fa0c2c49380cd084a0edc002802f0c4a0d340378085017a0b8c060891d08f62a3a042c0b5153a035c3278aa916c2269423d84f080fb001402580cd0916021401bc04b125e00dc02580cd0fd618941a6807d10de0c245a480ab07f501f607c804b124e00bc0b6811b019a0ba403e80dd01d628844298267034e0d7437b875d01f6288442986230fd6169c006842d0a220d9c49a85470a3503ae0258927019a0014017863105ee0d5c05e86f5018226e448e862d09b2112c0698117095e03ac07dc3fb0a26287a075c7eb085a00341bf88ee81bb012c002802f0592178442987eb16760a4c50f818f03a6056203ec2e90bd600bc0b680cd009623fc46880050736114c23d891d09be01f416880bd05ee28844298267034e0d7437a86f70dfa26e435586d10eae03ac2818c7906de13fc21084b10e52035c3a085a704561674314407d80960334002847b123a0ba4017816d05921784429807d01b903e60258625069a193a07ac04b124e24e4047802f02da0334212800507360bdc06e80bd032603e206ec04b0c620bdc1ac8a57017900de025811f005e05b402587eb011e00dc2f082f7017a064c0eb408f84ea09bc429895d10dd00de025892f011e0334264802f02da1fac1ad86fb0daa00dc437830912ba188c42985a70ab217ec2ec81d6806f012c497808f000a033424584c9006e037405e4037925e0bdc510803710a50376017816d011e0d6c37a89b900961fac5cc81d681af0bdc311408f809600bc1878317011e18c40e780bd10de214c174826f0b62069c4cf82db0dee07fc368822a819b012c071804b067502ee245850b03c6251204bc2f312960a5a047c04b061e0c5c1bb80bc810b132c419407d84ba16340ae404d85ea2abc14b404b800a012c527804d01fe147203cc103052d012e0268085009600142488b4513bd01d60cc8b4680a329f448b404b800a02142488643009a00bc06d8075007601e40258641011e025c05d8bf91236142413a82eb04ea265c37d86d50df21b0437a89b912ea1bf448b88c704ea05ec1a68559035203ec03e803915be12b40be8af100a2169c43281a1046e08e41248290817700bc440888904ea348a04bc02f01b600140268085092201d4321803b00f20efc025408f863a0f8a043cc65144a08aa03cc84b1092023c41c404b8c8200140428491151e00bc06d8005010a0e64025804d092201d401d86430d36021c04b80bb019a246c499845f018601e468940cd84ea0a344cb8b0f123102ee4408889110e137c57d40878c4a00ec48a808719ee34a4441404b8922012a04bc04d061e162c19982da80eb0a5c30d8acf00ea1bba042c0850c86) (ReplayFast.packedGroup 6 0xc444e8401989d612ba00bc46d1836033a007c58103f1000609b800f05c2007c00082c90c0a2152000c60f026e007c0078017114e0b940008834802f005c21280db0099005e3078137003e00063f7800101b624f4019864310aa24a4320893b09ce239c00c8043002d006609b801f125205ec42a893b04ea00041ad86f512ea139c47380db111a023c00c401f801e0b8400f82c9059a00d2026c0b71575007e307801e807704f40498138803f18dc007801f10660b9417480bd10de109404c833a803f00ec429800f05c20004212863b0c72249c49c817b04ea0d6c37a8975009a2474585888b003e02f4171886f00ee01fa00fc33f003d013600782e10076109406d804d017a0b8c034886e809b1094026833a807718dc4d9800f800204dc06d805d001e0b241668855127a1904169893b12ba21c41378033106a239c32181711251003e307805d026e028c49480971276003c42a897911ce09d4235817b00020d5c37e875705ce1be436086970dee1cc435586f5127a234c3f789030fda036c01d8c010072010c48f8017106a029c25c80cd1856086426d8ac90292027430881bd15ae1c0c34f86790ca6044410485d7048d005e185801680872b0c577403b826e01740518929012e24ec007885512f2239c0bd800106ae1bd44ba893d01b6223401d8019961624dc48f848507b1003e09b805d014624a404b893b03be003c0198834801f11ac0bd800106ae1bf43ab82e70df21a5c37b87310d561bd409b805d11a6240c05384b9019a04c44e080ef0296006437f842b094a003c02189890cde19dc382874100be0df42d682030bae167a055c58f0899028e279805d026e126449e4097826e0174320893c811f09d4613405d8c1e0172043c5bd154e16ec496407792960c2c14e8077143d017631b8425067618dc071403b80022afa016c33f0565005e1c38296800f09d42b18b5b06a9000600082e1026e005c18780a30fde0c3c44683111362229a000c001087204dc00b842501b6023c00382c910aa0b4c30889310c86127c6284007805a023c0008459026e005c18784990c823294003803b114e0c241888871111a11b415a86f901721a5c10c403b805a046c21280db00b9001e016800108b204dc00b830f196e004c083888d0186001a016c137002e20d401682c910aa00ce1858604805b005c09b8835011e000421c80330c3e12643208ca5106a0c3c06d802d114e0c444468297012e2b3a016c5a7196e0b6c2d0811503fe006c6558855005a173413a893110e2069c0434033826e005c00084390fde0c3c06d830b0c4602ac4538311111a29145674001826e005c019861f061e000401d82e505d2229c43882db04662cb201dc137002e0c3c41a80a3026e005c187888d0622229c66f85a1195600b4577401b8b562cb2000c1370066187430f830f084a0d3406d808f0932190c3208ca50076046c0c2801b00260cb4000401b8972029c235817b026e005c481830f069a3244446831106320c6c05e8cb7020e006a01dc137011e005c019861f061e20d401d80a385420a5c1598097832a025a01dc1370932005c3208ca50c3e169c187834d1922223418880bd19be0b6c2d08cab03fe17344388c9d0152021a019c017026e0c3c05882e100660a5c01d82b2806704dc00b808f0c82329418780b1006613cc1708623069e247c06d888d0622229c65b89a702ae028c41a82e910e2282442a869d1622239a019c2e10c4624a401984c1099a0b941748cab114e2d2c43840b1802e04dc187834d011e190c05882b30176188401d82968177004c21280db0c460c2c0c280bb000102c609b808f093211ac0bd80170c823294481830f069a3244446831106320c6c05e8cb701ae041c25880ab106a029c00dc01b0d5a1aac34b87330dee1d44077842b03aa267c06e40ab85ee028e16d8cb7026a02c2047c017026e3202019c835099e0caa00dc16d014e04b200bc017059200cc166830f0c6e006a01ac6370af5005e00b8637006a183c05540358c1e00d200fccb719be044c00f4035802e0b8431b8425011e02f4171886f056e00d41ee826d067500d63f584250b7e188c01a833a811f0c3c31b80a280d304fc50f81b100ee188c00083ed02662a6a00fc06909d9005e00b860f003d01a618582db19be168c129819f043a0adc1ee401f88b201a431b808f0c76249c0bd8c650df21a5c00f821901d220cc04f8a8880ff281419d401f861e007c05c82bb0c6e067450f401f80d21164187801f0c6e18ec445892706220c6418d80bd196e0bdc16d810703fe001c4198cdf038620cc0bd88ff0de6334c06b83df056e169c437846d04de1bdc59186d100fe08ba051c2f705b6067c50f400782f6029c10c8007019901a609b8639194a24e200fc0c301d5005e03480ed002e0c3c18883150626183c00f4035861606e457c80770019007e31d80c101d618dc047892711fe31940bd86f70df21aac34b80f510a600d441980a709720864096816b003d00d631b863b124e023c63286f90d2e03d4429897911ca05ec01a86fd0eae0b9c37b86d10fd2234447f811b061603e405c80e9164605e404f80a300fe199c14e813f0cb206844378205045103e631b85eb057603e41ed84eb11f22a5412b40f9884a0cec185802d0ae503de2ac81a703d503d615a80b914da086441940eb8c6e)))) (q (q (ReplayFast.packedGroup 6 0x5f4068c0ff01a222b4125876281a305e407f802f02060b04166887b1002034451e87628207040c07f81510f2a1d5c5d7817510460c2c51b876282a30544081811f005e0f341e583c300ce019403186170c1e18342a788e9179e0f4c46a4151879a0f2c1e1806700ca018c30788e909a2130c30683dd0a162f3a081c0ff005e0f341e583c300ce0194031840107fa114c234847511d2200447b80b30b0e06c45e6810310f62aec0ba84b1112a14044e58d1a81ff068c07f845308e211a423a88d511d220040598433070206e207fc84303460544165811f02d603fa0a8c8ad038623ec421816b0802100c0a886290c7e240a0e1c8ad108605ac0e18151823e05443d341a391fe05e40d141c3823e10045c9863d120505e647f800502f105ae08f85510a9a23fc32088fa805f05ac47f81c311da18dc481802f0347191445641798c6e240a0b5c11f079a0f2c1e1806700ca018c30788e902d614fc2a8854f0a92150c42188d511f629745e7416b838605e445688ed08ba047c0b580ff0e9e0b345d7880102ea068a0bcc8ed0386117408f840107fe05e408f85490c9223ea0e1c8ed038605f445641c3836a070c0c4811f174e15240e48453031a03fc16688008393047c0d880ff08ca2fa440040ff82d603fa0d8c2cb059a06c20e1c60f11d106e630688f4836b05c447f41518d6605420d8c84301e620020d1cd27104506760598189086104062ab810080bf134c02f419b89e6193a0ccc4f309dd052628381488307060c0a4419588f205220c9c4e90291063e2638148830306040a4418d891e05220c4c4c90291061e3238148830b18ec0a4417f891a05220bec64b029105e6448815082e3190c0a4416b92f605461ff84030a5501ce0398ace8273144c006412f850a09f4007403b807604bc09c406b80d6186a0a4c1510292249a0b3c47f0129057609582da82af0ba458441518f32183456240d5819603520a5c35f057204ea0a4c499000a2e720a2c9810d7d050e0598102815711f40558c6880c3084c0308118827f22ec09f8645080d04fe5ee892c8017002c580413d8016063a08fc00b023d04ee0058280826b002c141413380160cd2097c00b04a101ee0058970801f002c03d400d801a002e005812f001e04cc4fa80050c6e1dca099c645025f003c3f5412b8a460cca03acb3700e904966278074823f2aac03a411b83b601d207ecaff00e9032e1c9807480ff144403a407383b201d2038c5230b2501ae2bb8074809b14f403a402b8a1e01d2014c5230731009e2918590804b148c1cb400f80e601c4035860f13ee04ac08d800f004a185c2298027016601fa012c06b00e601c430789f70c1a1f8401580250a7e00a41c083bb077a122c02683ef07e2188a026c53f0b821424290804d00e900a630687e10f96153c5aa402780161e44035807300e2183c4fb860d0fc21e743d0847709021f2a007c06b00e618343f08029004a0c04184800f051e009c3db80cb03e5009e035807300e2183c4fb80fd0992002c17b89f3060227d408f800f0fce0c44170812b0056009c0038453024a114c035807300e2183c4fb860d0fc202cc0818a770fb211843e540fd860201ac0398309001e0a3c3f3811f001627d417b89f306220c2c3bc80710c1e27dc01280270f32061c0ba812f0f6e28a4229879d016603f2097c60d0fc200a401281b703e5003e005830113ea0bdc4f9830b0ef20c243dd860d0fc200a401286470f3205d409787b70196003a097c11f13ca2d5208dc12b023e002c3cb8963023604bc4fa813305ee0c2418589f30f761de418882ef178a1f9c32387dc8267002c30687e100d601cc038812b023604bc4fa87730f2e258c08f81330c7228145ba86230fce1eec10e85c90c760bbc137876d0f322ccc05b82df022a1de2099c06b00e601c430789f70c1a1f8426884c317d504be005863d0ee504ae035807300e2183c4fb860d0fc2184c08f82a1058e24fc16287af06020a7c3db411b8f1a18343f0812b0f8e2d544bd897500d601cc038860f13ee18343f0811f13e21edc55f81c50aa20c3c193852d1666176408d87e70b822ad2095c78d137225d430687e1023e00a4012831d0a1201d455f83f30f6e032c00787e682530b3c30b4125889a1e8208fca470f7d046e039800b05fa266416d8cdf0b421e6c3b6411388f6112a088c4930a75040e23f843080eb040c088830100e9042608482d68207040c49a407580ea0a5a088c8b90c26001431b893681170c4416089630dca1b9c1528357054e0b540a1823d0116079463781cc82071f8c006860d0a1a24aa07fc78d0c2d03ee0d6898681f3156c2ab80f7992a22f2078c0f1182503d6306886880df10b41bf806e81df183449e40ed8b6a08c41f5851a81d718dc07686430a1203aa076c50b08ae33aa075c8b5117e22ac64a88b904e2258445940dd84c22ff441e40d78c6e013a066ca41171503065078a508177134c50540b782ea0ba41ae40b1800a244c0008812814f0ca416a82430c55028e23e842c813b10fc21e80c70515026613580f6812f25ec4dc8b53172a0fca049c0051735023e249843080ff009c1e4407786222afa034ca47001a02d40cc829a80bf0c2c02ec987016a308a026c5510195010e021883d059e1fea021c2cd05961fca01aca4714b1007e061801e806711f40958c68803f) (q (ReplayFast.packedGroup 6 0x23143e9830500de01ac42380811222159c31e864902fa244c4878471082e09ac30b878d0f2a1e4c4dc87170eae1b5454386010baa17742ec85a70b66188c2588ce9077231dc06583470e1a00f2040c067191901be458806b108e01bc646891080df0c141678a7b100901ae45883050a39019e185806680bb134c02e4069801e222a033c4d3016a10d41cd898713320fd428f8384808f12a41164045832a10b2013c07b01ea009a016c49100d5009e43780931321005602c801480330654223401580b6042a007c0e700ce00545bb8853117a001449e8019001e039c0fa8a1f0a1a18e401340198c9a214a007c853117a001449e8341002a0564007804701ce07ca00ac0151022214c02288e5010222f40028001127a24445cf802d02b201a4567800d022e11ec00c851307f601ba040c08110a501164298045010304ec5cf8158808b214c5cf8159008a04d449c404590a60564097807b117a001449e885316ee17ac1a0839b004e039c4e7401590a62e7c4298081117a001449e809d12720d0c02280e7002902765c68853143e0274286892e813b18444888b9f143e02744fc80f2813b020445e8005127a0d0c02281f900fe17ac04e40c58c1a24b2003c2cb000d02b601b8137022902762868026811b074c0d681f88107183446f40818c8a289c326814b03e6011409982148053062431140218f1a25ec1da400980120c9c05e860d0c1e0c7401080290c2618942f5819b05e202040e1890a810300243098625063a1174010860d005217ac0cd84df13862fc440582c7018610fc39b898d0e9e1e343d28617180617bc2818c9902de20b2014cb310c9204fa010c021058e030c26f845d087e1cfc39b898d0dca1e343d282ab0c2e1494601402180120c9c18e845d00420b140e285510c2e1e344bd8259086e183c30680bd00521fec45888ab142a22da014c0810052013630689c3121500a617889c3038500860048327063a183405e8021028e2132010c02f00a5002626f845d0872002416082c5058e047c014860f0c1a185453e87a90f4e0c7c38c86b3087e02e4151852d0bb2008402681c91161013602687fb01031924407404d809a237c02489ee809b02cc0db8111036a22aa017c2f70602223a010c83d0c922142004c4df08ba30a43a7878d0c2e183453e87ab0f521b9438c82a7087a0024293802f010205cc5cb8503071e10743808020805f30a43c6860f08ba183453e87ab0dca0a9c30b800909be1ea438c843d0a4e00bc02684b5155a0c2c5f8884d1216015607d800c809b00bc1e38c290f1a117453e87ab0dca0a9c0de861709be1ea438c843d0712149c29f804d0e9e189427e839d013a0e3c11d870d0e5610842f5802b0bd100be22e8c290f1a29f43d586e5054e06f430b853f09be1ea438c843d0a4e0e2402685d1001210e41b287a70c1a1d3c01784fd073a02741c782410e161c043b4856b0be6104c344816a805f30a43c6845d0c1a29f43d586e5054e185c00484df0f521c6421e85270552031c21c8365010600bc5f88054805f1b9457182e10dce0c2418082f7017a00bc16a885b040e08040bc408388ba185c21e852709760206556830b17e2183402ac84d00a728dc00640218ed215aa004c1bf038207140de8021058a2fe426f845d087214fc2b1856703ca07842ae81e714fa1eac3d487a713721b9c36987190eae0d9421f860f018a027421e8389071e013438585d10e0a1a2c004805506f2023402984b5015a198c04080830a05014e38486cb0e7a014c0b5408d98b2023427e4053897a014c32f812302420b5c53c820d02ee1a2202ac41506de015427e817307d202b432f406d84e63022019c4990066006c42a40338c8224ec04d803301de01b443840ef8c22033c0d389130f122c143638227102500ce04d8517061218844388611122600cc08288128067006c42a8267007e11cc0bd80ef106a02d4633891f151a006c42a82c906ba2c8c37c80b901861b0401940ef82f611cc00d885504ce0b2401f82e9016e2c8c37c80b90d2e1b040a9809f18ce247c061803397fe223200dcc8b0036257443881cd102600cc00089130c0a0b8400680ef0c82293c569893b11ce0c3c2ab826f0b6229c424c403383b222fa00dc1cd1026075448981d9192222fc446860500360c2c31088a7106a0c4457486f50df225d44d68b0b123e076c498803301dd076e44681cd10262c2c48f81d512262fc41e988e7055202e4055893d0a9e2b020ecc3010c09075e0ca843083ab07344098001117e183c0e7c645127907360e68bdf0a9507362d58c368397307c62680bf04c60c641aa41a385fe070a086c0cf18360d62085c10b021a068a095c12b05bd0726180851c83871f043c241158a1a1e1201dc115007506e6037800c820b24c43088104836b0c0414a41b186f61c1c065408b8166298a017c02f0115068e017895a82d300bc0b44179805e275a0b5c02f0e8105460178682820700bc33d40ff805e19e2068c02f0741032e0178720817f00bc333406786020a5a032c2cf15a9018e0658c6a805f03440da80d1174e03440178185120500be08f854901fe22b4006802f00c609d451b884280c7100c1ff83fd114500be07f88ad079a018c033806507860f2c08f80d1005e04dc4748195151e2f340c48431016620040b6830905ee217c05f889481ff) (ReplayFast.packedGroup 6 0x178a033cc950bb203340568491001622cc50e883d00ce031a055c06b08c6002c04d8c9502e2105c26f80e30f0e1d5c0738c2f02de04ca017c02f01cd00ce06680ad192a28744558271116600cc055815b024e04b209aca1d10790246269809082670c2c04840af815e0242098c625033504b63128198803718d400d412389d6006a090c33900350466319801a822f0cfc00d410f8c72006a084c63d0035007e15f801e81db05b40ab40a985ca02a2071c5590241031e2ac812280cb11dc032404f8c6e013a05dc6b1022d02d623b80ec80870b2c02140218c820082056c03d116102a618a8108813b061400d401591a21fa425883fb025a04c42cc8014810f174c2ed87d0807b01ec0d78911015a1c7a01dc1930035000e01e803b030e24b40c2801b0006047a01ec2e90122183c01e403b8076038c31c86ea8077099c043889f058a0a8404e879712c60d5405b8cd90076024204ec89f05ee0b140ef860f0c2e242c229845d08ea245c4058a8f028602cc261829d0112065c08c4087858a0a9418886f512ea027201dc03b0c7224b201dc6250bd600ec1ed808680770bf42db84d3016a266401d83f90151021e04382d90b6d021e00d8613113e021c2698100810f0c2c30986230c7a021c45b8311000e04042298a8e807b242c01e82e305b2227a01dc4d3017633740af834d018e02d401d8087130a00341fa81ad032e0e1442682db14620c3c48b8a2908ca11740c0880a818f24bc31b80c6820316dc19d40f184ce040405b40e3821e038c0788b89125d03c6320864501c603c445d8559116d038e5f8810f01e2153407b8645021e038a08bcb1d0c8223942af892e821f154408f40f1803600142a8855d03f6006c5f9800481db11d43e6845301da062403d8c1081db11d422987cd0106063c55940d9829a03c40eb80d881bb150c2a8884c8193099c06488ba81b702d4048407980f202c652f8853060220f4002806f8c6e006a021c34d008601bc0598a6080df043c018404f8c8a013a02fc02b08ad00ce0378c1880372f7c461893d0036204c08b80d6803724f40b880db127a073c45f80b10036024402f89310066239c2488a8e8037073c45f801b10aa24f4320893b0016234c3f680dd014309ac16480b70df61b5437c86c10dee1d7436886ab05d200040d385590b62033c0d480ed0a360264091822b01be0dec12281910b3a1c0c32881b10d9203fc05084b502c2084208bc34d0135045624980f2822311ec0dc4103808e0032048c0910c26191431b8835000a207202dc0df046208ac18a83130206016c103816a81bb01ec063409d813a0a9a049c90b012622da013c0dd00d500460088026807b088401e408b8116009a030c061004d002e0058026820b298c01340cb92ba009a064c22117a103161108b2a817f299401340a98442173a044c221037501de2e3802680db0884696404d861e057201dc4c5007500e601c8268808f09e40134023804224e4511850d0189008632288bb0c26001465240038bb2000a008c0b314ca0032001c02100ee07142a882c50152000c0f7827504d6009c307801111620c2404589f4800702a4010800300ee036c0e28551058a01b4026878d0f2625ec36a8531004617fc1cf804708aa0892026c0a9000601dc06d81c50aa20b1430b895312f61dfc01185fb0bfe0f941d2804c80db1834010827517ca0084135802700230c0c03b800303060974008830f06c1013620f8455008d008e13b821e8043000c010802311762edc18e80108047032c0624021830e000e001802108d201dc03d860d009a22da008c06d058a2afa001c2c500da2afc036802108e211a4229807701b607142a882c505420c7418d8319000614c43b3897b0d8e1dfc3068abd00220224011401184ea17fc00881ef083a010433880be811318e449885370c7228544894023925a238c509890e800701b401181c50aa20b144a982ab0ece1b1c001406d8aa215f437040238aa226043a74003804211c422e838d0e1e1a4418d807701b6032400180b900460c640a882c50aa201b404481c504e600440f581690e161ad43868389063a11a422983b50ece25ec4b1877f0396041430682e1035602dc5568111022a112426c85010962127447b890e822b246c31c891e8223242c48b88f71059041654385ff071a10743878673008d0086010811080ef01ec03b40a98aa2051203bc0770152041430689ea822315441628616820b154416284750042185a054c1c50aa20b1405484750266185a054c0a9051a18340c28930815318340be88b680ef154416281110ff6045408b880f020a1ffc03b860d0c1e185c405880503ba252203bc1c50f1a1e5c4ba86c700ee334405487f8826726ac3c641119422191450d40c18182204431b8645022104be1848026824709ac4fd41218b620c8a08bc0ef0c72204a08ac18502fa0446409810b81de1fea082c8fd0f1e225a07dc139034903d652d802681df030400240e78cae0a5a065c301038d031e4988005116d02760e2811e81270004405405d8ab20172040c27117e101be2c78c6880d7035c3fd4067950a1dfa02ec75f1861015628284a30a0500f618580671932019c02e8b4f00ce134c01e805500d630e202ac067117a0c1402e80551a5a261a035c4910c8a22aa033c8b10c8a24440d781a3116100f601380671162))) (q (q (ReplayFast.packedGroup 6 0xa2436886c10daa037c1158231013217ec121859d00b20644020866f0cda1b2c07f80a904210046001860d0266004c04880db0c4601bc408808f0021006e037810f1271006630880028027000c30880ac8013009c45e40078c1a000e00188b702fa0024003801301b60402009c023000f001c07a8776800f001c0018649116d001e004892f000622dc003846908ea004c4854007800e00244978003116e0c0400c890b1386202c14b804b109a1bac0944019801228d2003c009125e001c50140139386202a003c7970d8e19a43c689b9001224bc4968003116e0c0446582970342012c42686eb04d6270c405847502de0b3c00381eb007206f40448973013e03a405c80d1110a0ac408d830f07e60482004c0030c8a22da001c003000a01bc49740038c260404005800905d2004c405816d006200640128917005a03b42a48003113e007c03988848007002c00482e90052004c405816d005a09bc1ae86f90d2e1bd44ba8019004a245c00180ed0a9200d4018809d0036221408b80fc80370bdc0e88a93061e027c00d82db00fa031201ac4d9005a0064009880b0012002c01a80ec805b000c0164035804a245c00c80310012004c405816d0052002c174826f0a920d7437a8737087e02e4061803e804b0064009880b000603ec004800b004a048c088802d0aaa03b2012c00300320024009880b02da03ec00582e9004a2c7c01a8b09005900d608786b6804b000c00c80090026202c0b680290016027c006803508f601fc0128345159a114201ac16d05d2112c05c80e90d2e1be41ae826f005b043c49640198062004c405800301f6114c05a846508ea245c01680190076011400683b107660ebc04680d9029100c60048013101605b4014800300160ba44268267023e037452a84750139004e01480fb0016002417480b300262134133843108a6124c0c680bb15f900a61a6804300be004e059802880130d3400480130053012c14d402382660a62009c00b069a0024036829a801302bc06d8092800f029456586168007000c0028043006e0d34166810b016600d400282c10281000e00180070011004606d8164801300dc06d8133012210d40b18622800f00440018037000a004c01186b1005204bc01886170f2e258c334800700120a62003c893178a0b940c3800711c500c60028037069a114c05a810b016610c40c48471010500a600286b1007a00da011c037000a0d3401480230df226b4018818703121adc30b8057016a237c08584610286245a018c02900461be44d686f513720a2401b8005069a00c422980b508e2042c07988408063001407282e9006e185c30680bd0aaa0d14315862d05ae232c16a80a709b2041c2ce83d1095e00ac042402980620012009c0110006001400980290063032c0184029806e001401186f9135a00a405980ef016a185c1a2811e80470ba40708355030e09bc0114029800a0bdc30680291099004e0088003006e00143588013007b1cec37c8697135a183430b88df08e21184004818903ae245a009c00500061ac417b8011006e003405f808b00c203bc26180b502da188c30b8a2900ee1e5c471866900110046002831d02820c3c009831700ce0012004c0050166019407740038006013408f800900a60b8417b85e7000a00dc08a80ef0b961bd430689b914fa0fcc3168917125a1364089800d01a606b409e400980060014306811f009a001401b8885063a002448b806b002205d4024805313de0b8408e4011910a0c740028613069a03bc23a817b00c600f42e5835b113e0974174800d0022011a035c09101b62c7a031c31d000a1bd44d486f880a3036c14c404d80ae061c011805305c20bdc097889f04de1d1408f402980fa0032001c0050c1a000a008c0770261000e008800301de01443cb89630052047c026803d862e00f4006404d909a03bc031889f009a265c12e82671762040a026c04d113d018e0028613069a17ac098402980a21e4c36a884d002200dc014800480a321340088037000a01443c080630053061c01486eb125a169c13a85fb0bb2047a031c00301de001423a861701ba07ea028c00301de00143b0805108ea185c06e811e80a32134008800301de001401b818700521bac49685a70c2e09d42328917023e17644e3852b09b20e246354011800603bc00282e105ee04bc09980b102da27fc37a86f9137226b4306889f062e00440c3892d0366047a008cba109b20c5c01b800508ea29f430b891701ba018a001c005006e0d3424980b3002201ac03882f7026602c40ba89ff0dea26e43068003113e025418b805080e32c1401b406b806e124c0ce40678c1a227a008c011006d019604f80db02da0192001c885000622da00cc03b0031017e40582cd116d00fe03a8884807b000401e8ae90b96036c17082e3020900ce45b802f804e183445e402d832a00ec2254027813603340568c95004e03ac248847d02fe22ac04088b2804f026c06680ad192a19040b8802d0736009c13888b308fa00cc038861a804f05c403580d7013600fc459805f107a01cc43a802717f600ba02fc03f116600b405588b6807f01ac0b8802d08e6325420b88b701f2002c2d880cd015a190423e8125107a032401f81ed06ce017c051402d819a02b4455802d019a02b42488171116e002c04d8c950c82019c09a85b10192) (ReplayFast.packedGroup 4 0x60848003005e001c009800b05d2027400881df0006006400d800100de01a440888e5057e005a000c00b013a004400980190036000c0ef806f102200040568015017a0bdc17c8003013a00440ef800b0026006400d806f102200040568015017a0bdc03482bf05d211b437c8697001e027c0068a93123a01fc09589a7033e044c08c82da802b204403482bf05d211b437b875d001e09bc2d881751632247423d8015163e10cc31083fb06ce0a7401581a10a82146a00ac26f102205d41748b19123a11ec15f846d0df61b5437b86ab0dea25d43f488d10b62027c00680d50316150400a814f0c020c9408884a1010d0066009800b05d202740ba801103be000c00e826f003e006405680b3009e2aec03488e5017a0c44086401f8022006408a80ac803b008400c80ad01662cec0084013802204cc029401180f2000c306801b00220024164809d02f6000c2ac82750016069c2d8801305d202dc1a986f7003a1d7405083630a35004e0048001015a04cc02840118006183400d80330016004404e8003003e0304009804f0166055455d829902ce02f4310808f0fd223442d88175034e23941ca80cf082e09943c4878700461d5c02a402385d2099c4b186d300b60d6200fc5b10ab20ba40ba81a704ce0d740788ab70dea1bdc37c86fb003a)) (q (ReplayFast.packedGroup 1 0x1e08f8001000e003413580030b62176402e80c71116025c3bf400d8002001400483010af5001e003800d0002001464a8938801b0004002864901ed) (ReplayFast.packedGroup 0 0xf6002c001860d000e000400286450011))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2305422 : (runProg 6 (evenMask 217) (s2305422,get4 s2305422 0) p2305422).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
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
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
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
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h58 h66 h73 h90 h92 h113 h126 h128
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u62 := (R u126 Z3158 126)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s2305422 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3949,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1025,(R u37 (R u7 Z1973 7) 37),(R Z2885 u64 64)⟩,⟨⟨(R u7 Z336 7),Z4042,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1213,Z2254,Z3388⟩,⟨⟨(R Z596 u92 92),Z4127,(R Z596 u92 92),(R Z596 u92 92)⟩,(R u126 (R u90 Z1539 90) 126),(R Z2459 u64 64),Z3620⟩,⟨Z797,Z1752,Z2686,Z3828⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3968,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1076,Z2034,(R u128 (R u126 Z3200 126) 128)⟩,⟨⟨Z441,Z4060,Z441,Z441⟩,Z1341,Z2276,Z3443⟩,⟨⟨Z659,Z4147,Z659,Z659⟩,Z1563,(R Z2593 u122 122),Z3665⟩,⟨Z864,Z1830,(R u101 Z2736 101),Z3881⟩⟩,⟨⟨⟨Z163,Z3987,Z163,Z163⟩,(R u7 Z1141 7),(R (R Z2194 u41 41) u59 59),(R u128 (R u126 Z3301 126) 128)⟩,⟨⟨Z500,Z4079,Z500,Z500⟩,Z1401,(R u126 Z2358 126),Z3510⟩,⟨Z705,Z1597,Z2648,Z3733⟩,⟨Z922,Z1870,(R u126 Z2790 126),Z3907⟩⟩,⟨⟨⟨Z293,Z4007,Z293,Z293⟩,Z1186,Z2231,Z3333⟩,⟨⟨Z554,Z4109,Z554,Z554⟩,Z1500,Z2389,Z3577⟩,⟨Z759,(R Z1653 u92 92),Z2664,Z3787⟩,⟨Z974,(R u37 Z1906 37),Z2821,Z3928⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3953,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1038,(R u101 (R u71 Z1999 71) 101),(R u128 Z2900 128)⟩,⟨⟨(R u7 Z341 7),Z4046,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1224,Z2259,Z3397⟩,⟨⟨Z602,Z4133,Z602,Z602⟩,(R u126 (R u90 Z1544 90) 126),(R u121 (R u113 Z2516 113) 121),Z3642⟩,⟨Z810,Z1765,Z2690,Z3832⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3972,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1097,(R u58 Z2136 58),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z455,Z4065,Z455,Z455⟩,(R (R Z1364 u25 25) u59 59),(R u101 Z2304 101),Z3451⟩,⟨⟨Z673,Z4152,Z673,Z673⟩,Z1568,Z2613,Z3690⟩,⟨Z880,Z1842,Z2754,Z3885⟩⟩,⟨⟨⟨Z187,Z3991,Z187,Z187⟩,(R u71 Z1158 71),(R Z2218 u105 105),(R u128 (R u126 Z3305 126) 128)⟩,⟨⟨Z515,Z4089,Z515,Z515⟩,Z1411,(R u126 Z2367 126),Z3517⟩,⟨(R u7 Z720 7),Z1603,Z2652,Z3754⟩,⟨Z932,(R u37 Z1876 37),(R u126 Z2796 126),Z3913⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4011,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1194,Z2235,Z3339⟩,⟨⟨Z569,Z4114,Z569,Z569⟩,Z1514,Z2414,Z3591⟩,⟨Z768,Z1723,Z2668,Z3793⟩,⟨Z991,(R u37 Z1910 37),Z2856,Z3933⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3957,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1049 u5 5),Z2023,(R u58 (R u57 Z2954 57) 58)⟩,⟨⟨Z360,Z4051,Z360,Z360⟩,Z1233,Z2263,Z3430⟩,⟨⟨(R Z625 u5 5),Z4137,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1554,(R u121 (R u113 Z2529 113) 121),Z3652⟩,⟨(R u1 Z823 1),Z1791,Z2694,Z3861⟩⟩,⟨⟨⟨Z153,Z3976,Z153,Z153⟩,Z1102,(R (R Z2166 u105 105) u122 122),(R u128 Z3246 128)⟩,⟨⟨Z479,Z4070,Z479,Z479⟩,(R (R Z1388 u89 89) u92 92),Z2329,Z3479⟩,⟨⟨Z678,Z4157,Z678,Z678⟩,Z1580,(R Z2619 u59 59),Z3708⟩,⟨(R u90 Z895 90),Z1847,Z2766,Z3897⟩⟩,⟨⟨⟨Z247,Z3995,Z247,Z247⟩,(R u71 Z1169 71),(R (R Z2222 u105 105) u123 123),Z3317⟩,⟨⟨Z529,Z4097,Z529,Z529⟩,Z1447,(R u126 Z2372 126),Z3528⟩,⟨(R u71 Z740 71),Z1608,Z2656,Z3759⟩,⟨Z943,(R u37 (R Z1888 u5 5) 37),Z2806,Z3920⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4016,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1198,Z2240,Z3353⟩,⟨⟨Z573,Z4118,Z573,Z573⟩,(R u126 Z1530 126),Z2433,Z3602⟩,⟨Z772,Z1727,Z2676,Z3806⟩,⟨Z996,(R u101 Z1934 101),Z2869,Z3939⟩⟩⟩,⟨⟨⟨⟨Z61,Z3963,Z61,Z61⟩,Z1064,Z2029,(R u128 Z3095 128)⟩,⟨⟨(R u71 Z367 71),Z4056,(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R (R u90 (R Z1337 u89 89) 90) u92 92) u122 122),Z2267,Z3436⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z4142,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,Z1558,Z2560,Z3658⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z1817 u97 97),Z2700,Z3866⟩⟩,⟨⟨⟨Z158,Z3982,Z158,Z158⟩,Z1128,Z2170,(R u128 (R u126 Z3292 126) 128)⟩,⟨⟨Z493,Z4074,Z493,Z493⟩,(R (R Z1392 u92 92) u123 123),Z2342,Z3503⟩,⟨⟨Z701,Z4162,Z701,Z701⟩,Z1586,(R u113 Z2632 113),Z3719⟩,⟨(R u90 Z908 90),Z1866,(R Z2779 u62 62),Z3901⟩⟩,⟨⟨⟨Z264,Z4001,Z264,Z264⟩,(R u71 Z1175 71),Z2227,Z3322⟩,⟨⟨Z544,Z4105,Z544,Z544⟩,(R (R Z1473 u25 25) u61 61),Z2382,Z3550⟩,⟨(R u71 Z748 71),(R Z1630 u64 64),Z2660,Z3763⟩,⟨Z952,(R u101 Z1896 101),Z2811,Z3924⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4038,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1202,Z2250,Z3382⟩,⟨⟨Z583,Z4123,Z583,Z583⟩,Z1534,Z2442,Z3616⟩,⟨Z776,Z1733,Z2682,Z3823⟩,⟨(R Z1020 u92 92),(R u101 Z1941 101),(R Z2880 u64 64),Z3944⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3950,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1027,(R u37 (R u7 Z1974 7) 37),(R u128 Z2887 128)⟩,⟨⟨(R u7 Z338 7),Z4043,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1215,Z2255,Z3390⟩,⟨⟨(R Z597 u92 92),Z4130,(R Z597 u92 92),(R Z597 u92 92)⟩,(R u126 Z1541 126),(R Z2460 u64 64),Z3632⟩,⟨Z803,Z1755,Z2687,Z3829⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3969,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1077,Z2061,(R u126 (R (R Z3209 u122 122) u125 125) 126)⟩,⟨⟨Z444,Z4061,Z444,Z444⟩,Z1349,(R u37 Z2278 37),Z3445⟩,⟨⟨Z664,Z4148,Z664,Z664⟩,Z1564,Z2594,Z3666⟩,⟨Z865,Z1831,(R u101 Z2742 101),Z3882⟩⟩,⟨⟨⟨Z164,Z3988,Z164,Z164⟩,(R u7 Z1145 7),(R Z2195 u59 59),(R u128 (R u126 Z3302 126) 128)⟩,⟨⟨Z503,Z4082,Z503,Z503⟩,Z1402,(R u126 Z2361 126),Z3512⟩,⟨(R u7 Z707 7),Z1598,Z2649,Z3743⟩,⟨Z924,(R u37 Z1873 37),Z2792,Z3908⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4008,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1187,Z2232,Z3334⟩,⟨⟨Z557,Z4110,Z557,Z557⟩,Z1502,Z2392,Z3578⟩,⟨Z761,(R u37 (R u1 Z1666 1) 37),Z2665,Z3789⟩,⟨Z976,(R u37 Z1907 37),Z2824,Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3954,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1041,(R u101 (R u71 Z2000 71) 101),Z2908⟩,⟨⟨(R u7 Z342 7),Z4047,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1225,Z2260,Z3413⟩,⟨⟨Z605,Z4134,Z605,Z605⟩,(R u126 (R u90 Z1545 90) 126),(R u121 (R u113 Z2519 113) 121),Z3644⟩,⟨Z811,Z1773,Z2691,Z3854⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3973,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1098,(R Z2139 u41 41),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z458,Z4067,Z458,Z458⟩,(R (R Z1365 u25 25) u59 59),(R u101 Z2311 101),Z3452⟩,⟨⟨Z674,Z4153,Z674,Z674⟩,Z1569,(R (R Z2615 u49 49) u59 59),Z3691⟩,⟨(R Z889 u26 26),Z1843,Z2757,Z3886⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3992,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u71 Z1163 71),(R (R Z2219 u105 105) u123 123),(R u128 (R u126 Z3306 126) 128)⟩,⟨⟨Z519,Z4091,Z519,Z519⟩,Z1412,Z2368,Z3519⟩,⟨(R u7 Z723 7),Z1604,Z2653,Z3755⟩,⟨Z935,(R u37 Z1879 37),(R u126 Z2797 126),Z3916⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4012,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1195,Z2236,Z3341⟩,⟨⟨Z570,Z4115,Z570,Z570⟩,(R (R Z1525 u26 26) u62 62),Z2420,Z3596⟩,⟨Z769,Z1724,Z2670,Z3794⟩,⟨Z992,(R u37 Z1912 37),Z2859,Z3934⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3959,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1054,Z2025,Z3052⟩,⟨⟨(R u71 Z362 71),Z4053,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u90 Z1331 90),Z2264,Z3432⟩,⟨⟨Z628,Z4139,Z628,Z628⟩,Z1555,(R u121 (R u113 Z2532 113) 121),Z3653⟩,⟨(R (R Z833 u25 25) u49 49),Z1799,Z2696,Z3862⟩⟩,⟨⟨⟨Z154,Z3977,Z154,Z154⟩,Z1109,(R (R Z2167 u105 105) u122 122),(R u128 Z3247 128)⟩,⟨⟨(R u90 Z482 90),Z4071,(R u90 Z482 90),(R u90 Z482 90)⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2330,Z3481⟩,⟨⟨Z679,Z4158,Z679,Z679⟩,Z1581,(R (R Z2620 u49 49) u59 59),Z3710⟩,⟨(R u90 Z899 90),Z1848,Z2769,Z3898⟩⟩,⟨⟨⟨Z258,Z3996,Z258,Z258⟩,(R u71 Z1171 71),Z2223,Z3318⟩,⟨⟨Z538,Z4101,Z538,Z538⟩,Z1461,(R u126 Z2374 126),Z3534⟩,⟨(R u71 Z742 71),Z1627,Z2657,Z3760⟩,⟨Z945,(R u101 Z1889 101),Z2807,Z3921⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4034,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1199,Z2241,Z3359⟩,⟨⟨Z574,Z4119,Z574,Z574⟩,(R u90 Z1531 90),Z2435,Z3613⟩,⟨Z773,Z1728,Z2679,Z3811⟩,⟨(R Z1017 u92 92),(R u101 Z1936 101),Z2871,Z3940⟩⟩⟩,⟨⟨⟨⟨Z88,Z3964,Z88,Z88⟩,Z1067,Z2030,(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨(R u1 Z392 1),Z4057,(R u1 Z392 1),(R u1 Z392 1)⟩,(R (R (R u90 (R Z1338 u89 89) 90) u92 92) u122 122),Z2269,Z3437⟩,⟨⟨Z652,Z4143,Z652,Z652⟩,Z1559,(R Z2564 u49 49),Z3660⟩,⟨(R u65 Z849 65),Z1818,(R u37 Z2710 37),Z3868⟩⟩,⟨⟨⟨Z159,Z3983,Z159,Z159⟩,Z1129,Z2177,(R u128 (R u126 Z3293 126) 128)⟩,⟨⟨Z496,Z4075,Z496,Z496⟩,(R (R Z1393 u89 89) u123 123),Z2344,Z3505⟩,⟨⟨Z702,Z4164,Z702,Z702⟩,Z1590,(R u113 Z2636 113),Z3721⟩,⟨(R Z913 u66 66),Z1867,(R u126 Z2781 126),Z3902⟩⟩,⟨⟨⟨Z267,Z4002,Z267,Z267⟩,Z1177,Z2228,Z3324⟩,⟨⟨Z546,Z4106,Z546,Z546⟩,(R (R Z1495 u89 89) u125 125),Z2383,Z3572⟩,⟨(R u71 Z749 71),(R Z1631 u64 64),Z2661,Z3764⟩,⟨Z958,(R u101 Z1901 101),Z2813,Z3925⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4039,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1205,Z2251,Z3384⟩,⟨⟨(R Z593 u92 92),Z4124,(R Z593 u92 92),(R Z593 u92 92)⟩,(R u126 Z1535 126),Z2444,Z3617⟩,⟨Z777,Z1734,Z2683,Z3824⟩,⟨(R Z1021 u92 92),Z1958,(R Z2881 u64 64),Z3945⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3951,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1028,(R u101 (R u71 Z1988 71) 101),(R u128 Z2894 128)⟩,⟨⟨(R u7 Z339 7),Z4044,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1220,Z2257,Z3393⟩,⟨⟨(R Z598 u92 92),Z4131,(R Z598 u92 92),(R Z598 u92 92)⟩,(R u126 Z1542 126),(R Z2461 u64 64),Z3633⟩,⟨Z807,(R (R Z1761 u66 66) u97 97),Z2688,Z3830⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3970,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1079,Z2117,Z3211⟩,⟨⟨Z451,Z4062,Z451,Z451⟩,Z1358,(R u37 Z2291 37),Z3446⟩,⟨⟨Z670,Z4149,Z670,Z670⟩,Z1565,Z2601,Z3670⟩,⟨Z876,Z1836,(R u113 (R u101 Z2745 101) 113),Z3883⟩⟩,⟨⟨⟨Z184,Z3989,Z184,Z184⟩,(R u7 Z1148 7),Z2205,(R u128 (R u126 Z3303 126) 128)⟩,⟨⟨Z509,Z4085,Z509,Z509⟩,Z1403,(R u126 Z2365 126),Z3514⟩,⟨(R u7 Z716 7),Z1601,Z2650,Z3752⟩,⟨Z926,(R u37 Z1874 37),(R u126 Z2793 126),Z3909⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4009,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1191,Z2233,Z3335⟩,⟨⟨Z564,Z4111,Z564,Z564⟩,Z1503,Z2404,Z3579⟩,⟨Z764,(R u37 (R u1 Z1672 1) 37),Z2666,Z3791⟩,⟨Z977,(R u37 Z1908 37),Z2829,Z3931⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z3955,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,(R Z1044 u5 5),Z2011,(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨(R u7 Z343 7),Z4049,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1227,Z2261,Z3424⟩,⟨⟨Z609,Z4135,Z609,Z609⟩,(R u126 Z1546 126),(R u121 (R u113 Z2523 113) 121),Z3645⟩,⟨(R u1 Z814 1),Z1787,Z2692,Z3858⟩⟩,⟨⟨⟨Z141,Z3974,Z141,Z141⟩,Z1099,(R (R Z2164 u105 105) u122 122),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R Z463 u26 26),Z4068,(R Z463 u26 26),(R Z463 u26 26)⟩,(R Z1366 u59 59),(R u101 Z2317 101),Z3454⟩,⟨⟨Z675,Z4154,Z675,Z675⟩,Z1571,(R (R Z2616 u49 49) u59 59),Z3696⟩,⟨(R u90 Z892 90),Z1844,Z2760,Z3895⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3993,(R Z189 u66 66),(R Z189 u66 66)⟩,(R u71 Z1165 71),(R (R Z2220 u105 105) u123 123),(R u128 Z3309 128)⟩,⟨⟨Z525,Z4093,Z525,Z525⟩,Z1413,(R u126 Z2369 126),Z3524⟩,⟨(R u71 Z736 71),Z1606,Z2654,Z3756⟩,⟨Z938,(R u37 Z1880 37),(R u126 Z2799 126),Z3918⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4013,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1196,Z2238,Z3351⟩,⟨⟨Z571,Z4116,Z571,Z571⟩,(R (R Z1526 u26 26) u62 62),Z2430,Z3599⟩,⟨Z770,Z1725,Z2674,Z3801⟩,⟨Z994,(R u101 Z1932 101),Z2862,Z3937⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3960,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1056,Z2026,(R u58 Z3067 58)⟩,⟨⟨(R u71 Z365 71),Z4054,(R u71 Z365 71),(R u71 Z365 71)⟩,(R (R u90 (R Z1335 u89 89) 90) u92 92),Z2265,Z3433⟩,⟨⟨Z635,Z4140,Z635,Z635⟩,Z1556,(R u113 (R Z2537 u97 97) 113),Z3654⟩,⟨(R u65 Z840 65),(R Z1813 u97 97),Z2697,Z3863⟩⟩,⟨⟨⟨Z155,Z3979,Z155,Z155⟩,Z1124,(R (R Z2168 u105 105) u122 122),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u90 Z485 90),Z4072,(R u90 Z485 90),(R u90 Z485 90)⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2333,Z3489⟩,⟨⟨Z685,Z4159,Z685,Z685⟩,Z1584,(R u113 Z2623 113),Z3715⟩,⟨(R u90 Z901 90),Z1854,Z2772,Z3899⟩⟩,⟨⟨⟨Z260,Z3998,Z260,Z260⟩,(R u71 Z1172 71),Z2224,Z3319⟩,⟨⟨(R Z540 u73 73),Z4103,(R Z540 u73 73),(R Z540 u73 73)⟩,(R (R Z1469 u25 25) u61 61),(R u126 Z2375 126),Z3536⟩,⟨(R u71 Z745 71),(R Z1628 u64 64),Z2658,Z3761⟩,⟨Z947,(R u101 Z1891 101),Z2808,Z3922⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4035,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1200,Z2242,Z3372⟩,⟨⟨Z576,Z4120,Z576,Z576⟩,(R u90 Z1532 90),Z2436,Z3614⟩,⟨Z774,Z1729,Z2680,Z3820⟩,⟨(R Z1018 u92 92),(R u101 Z1937 101),Z2875,Z3941⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3965,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1072 u69 69),Z2031,(R u128 (R u126 Z3198 126) 128)⟩,⟨⟨(R u1 Z398 1),Z4058,(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R u90 (R Z1339 u89 89) 90) u122 122),Z2270,Z3439⟩,⟨⟨Z653,Z4144,Z653,Z653⟩,Z1560,Z2580,Z3661⟩,⟨(R u113 (R u65 Z853 65) 113),Z1824,(R u37 Z2716 37),Z3875⟩⟩,⟨⟨⟨Z160,Z3984,Z160,Z160⟩,(R u7 Z1135 7),(R (R Z2191 u41 41) u59 59),(R u128 (R u126 Z3294 126) 128)⟩,⟨⟨Z497,Z4076,Z497,Z497⟩,Z1399,(R Z2354 u62 62),Z3506⟩,⟨⟨Z703,Z4166,Z703,Z703⟩,Z1591,(R Z2645 u123 123),Z3722⟩,⟨Z917,Z1868,(R u126 Z2784 126),Z3905⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4005,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1182,Z2229,Z3328⟩,⟨⟨Z547,Z4107,Z547,Z547⟩,(R (R Z1496 u89 89) u125 125),Z2385,Z3574⟩,⟨(R u71 Z751 71),(R Z1632 u64 64),Z2662,Z3776⟩,⟨Z966,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2815,Z3926⟩⟩,⟨⟨⟨Z334,Z4040,Z334,Z334⟩,Z1209,Z2252,Z3385⟩,⟨⟨Z594,Z4125,Z594,Z594⟩,(R u126 Z1536 126),(R Z2456 u64 64),Z3618⟩,⟨Z778,Z1735,Z2684,Z3825⟩,⟨(R Z1022 u92 92),(R u37 (R u7 Z1962 7) 37),(R Z2883 u64 64),Z3946⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3952,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1032,(R u101 (R u71 Z1997 71) 101),(R u128 Z2896 128)⟩,⟨⟨(R u7 Z340 7),Z4045,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1221,Z2258,Z3395⟩,⟨⟨Z599,Z4132,Z599,Z599⟩,(R u90 Z1543 90),Z2483,Z3635⟩,⟨Z808,(R (R Z1763 u66 66) u97 97),Z2689,Z3831⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3971,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1095,Z2135,Z3231⟩,⟨⟨Z453,Z4064,Z453,Z453⟩,(R (R Z1363 u25 25) u59 59),(R (R Z2299 u41 41) u61 61),Z3449⟩,⟨⟨Z671,Z4150,Z671,Z671⟩,Z1566,Z2604,Z3689⟩,⟨Z877,Z1839,Z2753,Z3884⟩⟩,⟨⟨⟨Z186,Z3990,Z186,Z186⟩,Z1151,(R (R Z2217 u105 105) u123 123),(R u128 (R u126 Z3304 126) 128)⟩,⟨⟨Z512,Z4087,Z512,Z512⟩,Z1404,Z2366,Z3515⟩,⟨(R u7 Z719 7),Z1602,Z2651,Z3753⟩,⟨Z928,(R u37 Z1875 37),(R u126 Z2794 126),Z3910⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4010,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1193,Z2234,Z3338⟩,⟨⟨Z568,Z4113,Z568,Z568⟩,Z1508,Z2408,Z3589⟩,⟨Z765,Z1712,Z2667,Z3792⟩,⟨Z980,(R u37 Z1909 37),Z2855,Z3932⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3956,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1046 u5 5),Z2022,(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨(R u7 Z344 7),Z4050,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1232,Z2262,Z3427⟩,⟨⟨(R Z621 u5 5),Z4136,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1553,(R u121 (R u113 Z2525 113) 121),Z3651⟩,⟨(R u1 Z817 1),Z1788,Z2693,Z3860⟩⟩,⟨⟨⟨Z152,Z3975,Z152,Z152⟩,Z1100,(R Z2165 u105 105),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u90 Z478 90),Z4069,(R u90 Z478 90),(R u90 Z478 90)⟩,(R (R Z1367 u25 25) u59 59),(R (R Z2325 u105 105) u125 125),Z3458⟩,⟨⟨Z676,Z4155,Z676,Z676⟩,Z1572,(R (R Z2618 u49 49) u59 59),Z3707⟩,⟨Z894,Z1845,Z2765,Z3896⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3994,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u71 Z1167 71),(R Z2221 u123 123),(R u128 Z3315 128)⟩,⟨⟨Z526,Z4095,Z526,Z526⟩,Z1414,(R u126 Z2371 126),Z3525⟩,⟨(R u71 Z739 71),Z1607,Z2655,Z3758⟩,⟨Z940,(R u37 Z1883 37),Z2802,Z3919⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4014,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1197,Z2239,Z3352⟩,⟨⟨Z572,Z4117,Z572,Z572⟩,(R u90 Z1527 90),Z2432,Z3601⟩,⟨Z771,Z1726,Z2675,Z3803⟩,⟨Z995,(R u101 Z1933 101),Z2865,Z3938⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3961,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1058,Z2028,(R (R Z3077 u59 59) u64 64)⟩,⟨⟨(R u71 Z366 71),Z4055,(R u71 Z366 71),(R u71 Z366 71)⟩,(R (R (R u90 (R Z1336 u89 89) 90) u92 92) u122 122),Z2266,Z3434⟩,⟨⟨(R (R Z646 u69 69) u73 73),Z4141,(R (R Z646 u69 69) u73 73),(R (R Z646 u69 69) u73 73)⟩,Z1557,Z2541,Z3656⟩,⟨(R u65 Z843 65),(R Z1814 u97 97),Z2699,Z3864⟩⟩,⟨⟨⟨Z156,Z3980,Z156,Z156⟩,Z1127,(R Z2169 u122 122),(R u128 (R u126 Z3291 126) 128)⟩,⟨⟨(R (R Z488 u66 66) u73 73),Z4073,(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2340,Z3501⟩,⟨⟨Z696,Z4161,Z696,Z696⟩,Z1585,(R u113 Z2624 113),Z3716⟩,⟨(R u90 Z905 90),Z1865,(R Z2775 u62 62),Z3900⟩⟩,⟨⟨⟨Z261,Z4000,Z261,Z261⟩,(R u71 Z1174 71),Z2226,Z3321⟩,⟨⟨(R Z541 u73 73),Z4104,(R Z541 u73 73),(R Z541 u73 73)⟩,(R (R Z1470 u25 25) u61 61),Z2377,Z3545⟩,⟨(R u71 Z746 71),(R Z1629 u64 64),Z2659,Z3762⟩,⟨Z948,(R u101 Z1895 101),Z2810,Z3923⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4036,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1201,Z2243,Z3373⟩,⟨⟨Z579,Z4121,Z579,Z579⟩,(R u126 (R u90 Z1533 90) 126),Z2440,Z3615⟩,⟨Z775,Z1730,Z2681,Z3822⟩,⟨Z1019,(R u101 Z1939 101),Z2878,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3966,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1075 u69 69),Z2033,(R u128 (R u126 Z3199 126) 128)⟩,⟨⟨Z440,Z4059,Z440,Z440⟩,(R (R (R u90 Z1340 90) u92 92) u122 122),Z2271,Z3441⟩,⟨⟨Z656,Z4146,Z656,Z656⟩,Z1562,Z2586,Z3663⟩,⟨(R u113 (R u65 Z856 65) 113),Z1825,(R (R Z2722 u49 49) u61 61),Z3880⟩⟩,⟨⟨⟨Z161,Z3985,Z161,Z161⟩,(R u7 Z1139 7),(R (R Z2193 u41 41) u59 59),(R u128 Z3299 128)⟩,⟨⟨Z499,Z4078,Z499,Z499⟩,Z1400,Z2356,Z3508⟩,⟨Z704,Z1592,Z2647,Z3724⟩,⟨Z919,Z1869,(R u126 Z2788 126),Z3906⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4006,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1184,Z2230,Z3329⟩,⟨⟨Z551,Z4108,Z551,Z551⟩,(R (R Z1498 u89 89) u125 125),Z2388,Z3575⟩,⟨Z758,(R u128 Z1641 128),Z2663,Z3784⟩,⟨Z970,Z1905,Z2817,Z3927⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4041,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1212,Z2253,Z3386⟩,⟨⟨(R Z595 u92 92),Z4126,(R Z595 u92 92),(R Z595 u92 92)⟩,(R u90 Z1538 90),(R Z2458 u64 64),Z3619⟩,⟨Z795,Z1749,Z2685,Z3826⟩,⟨Z1023,(R u37 (R u7 Z1971 7) 37),(R Z2884 u64 64),Z3948⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2305422 ok2305422)
