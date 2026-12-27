import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2478241 : Store4 := (node (node (node (node (node (lf 286725) (lf 16040452267) (lf 53332555702301) (lf 3506487)) (node (lf 1695919) (lf 105015844192430) (lf 15906676933) (lf 3187075)) (node (lf 102815008792731) (lf 1925327) (lf 68726792233005) (lf 117658213859356)) (node (lf 1417379) (lf 9076798002144061571222) (lf 25636487262) (lf 14362894422))) (node (node (lf 9592613174099549683717) (lf 97318323159184) (lf 121510330736797) (lf 3375433)) (node (lf 1543675923) (lf 1613893) (lf 7047274597) (lf 11275395112)) (node (lf 2214846487) (lf 15906611405) (lf 7449976913) (lf 123156577386536)) (node (lf 30239724199971) (lf 53332287332377) (lf 3391749) (lf 125357748158536))) (node (node (lf 40134925950981) (lf 2039961) (lf 1843297) (lf 3277151)) (node (lf 30238650343447) (lf 98530627489893313900199942) (lf 8121032745) (lf 15301927012)) (node (lf 8191210140627843104918) (lf 53331750363153) (lf 1024101) (lf 126455380754476)) (node (lf 1333122667527872520) (lf 136903762043033) (lf 3490065) (lf 16912449615))) (node (node (lf 918828891648401540) (lf 8389107757) (lf 9445746397716005126304) (lf 3506535)) (node (lf 48929945346057) (lf 8560262142083443769540) (lf 7449960491) (lf 116558433779736)) (node (lf 123705863954589) (lf 990910679573217476) (lf 16712016089) (lf 13087752250)) (node (lf 1417261) (lf 14967087323) (lf 3178785) (lf 138553498501216)))) (node (node (node (lf 9518817198302440767492) (lf 1450033) (lf 139103322218715) (lf 3522875)) (node (lf 5435957261) (lf 1441185969645944864) (lf 57731273252903) (lf 3359103)) (node (lf 120409073868947) (lf 1053962173398220994) (lf 139104127590573) (lf 136349911810076)) (node (lf 1384581) (lf 1777753) (lf 141304224751841) (lf 15302418532))) (node (node (lf 1105927) (lf 170427993604118) (lf 1826911) (lf 3490121)) (node (lf 14161240211) (lf 46734412128261) (lf 7047274569) (lf 12483354682)) (node (lf 4228112407) (lf 647239) (lf 1657385142991847472) (lf 138549740404776)) (node (lf 88859811120685952352403462) (lf 53332287234073) (lf 3514795) (lf 14227767375))) (node (node (lf 40134926082057) (lf 1414164371881812010) (lf 12986944728738600517712) (lf 3408225)) (node (lf 47832447049751) (lf 7896134315035445444742) (lf 128108608659657) (lf 16912449543)) (node (lf 6509830175) (lf 941365585509941392) (lf 16712130775) (lf 12214362166)) (node (lf 32438613270563) (lf 136903762026697) (lf 3326231) (lf 125358553464916))) (node (node (lf 647185) (lf 516155) (lf 15772459235) (lf 3441009)) (node (lf 10330573011789929414664) (lf 8560262142083443769480) (lf 15906726059) (lf 126454038577176)) (node (lf 123705863938193) (lf 120960776315076) (lf 16980598971) (lf 116560715481146)) (node (lf 90673421238059478307651596) (lf 14967070931) (lf 3424553) (lf 136354877866086)))) (node (node (node (lf 1204359) (lf 26941055115281) (lf 139103053766813) (lf 3440961)) (node (lf 5436219409) (lf 175926021586976) (lf 127008828350631) (lf 3473791)) (node (lf 85837127663781805736280076) (lf 7315529805) (lf 1957999) (lf 102265856147496)) (node (lf 1876101) (lf 53332287348809) (lf 3162371) (lf 16644595832))) (node (node (lf 581639) (lf 1107989974220062870) (lf 53332690001951) (lf 3342667)) (node (lf 46731190509587) (lf 125908377215173) (lf 57731273269289) (lf 1105999)) (node (lf 10805829783) (lf 1695943) (lf 2023635) (lf 13087637548)) (node (lf 6715398561535624495238) (lf 119311441764553) (lf 3178765) (lf 15033172047))) (node (node (lf 24740957921293) (lf 137451705688218) (lf 141302345490653) (lf 3514795)) (node (lf 118209782161559) (lf 57729796874311) (lf 128108608430249) (lf 94568200896536)) (node (lf 2214830097) (lf 14698602707) (lf 16577650871) (lf 116560447045686)) (node (lf 10994736881380318601250) (lf 136903761928345) (lf 3490073) (lf 123159664394326))) (node (node (lf 1187975) (lf 516127) (lf 1876069) (lf 3539313)) (node (lf 14563942553) (lf 745551) (lf 1941613) (lf 94568469331996)) (node (lf 1335331) (lf 1540282755513507910) (lf 1711436585126035516) (lf 126456320278586)) (node (lf 15906218125) (lf 1810525) (lf 3309867) (lf 15906218125)))) (node (node (node (lf 1597603) (lf 3288670225) (lf 139103322218701) (lf 3547567)) (node (lf 14026940557) (lf 1614019) (lf 9076843046387410583718) (lf 10201653272)) (node (lf 990879889489084556) (lf 15906513101) (lf 7449927727) (lf 11274936360)) (node (lf 56627600613411) (lf 48934106505241) (lf 3285391) (lf 13893173320))) (node (node (lf 1630343) (lf 12282306713) (lf 105784551419033653416149022) (lf 3424599)) (node (lf 46731190509573) (lf 7822338331541218279556) (lf 66527500738633) (lf 14362402902)) (node (lf 14966579355) (lf 53331750395977) (lf 137455464104146) (lf 116559775957036)) (node (lf 57727112241161) (lf 136904298930391) (lf 3260687) (lf 15435874383))) (node (node (lf 95118293082253) (lf 4094124061) (lf 141302345441441) (lf 3539301)) (node (lf 7895918115861830975622) (lf 99135754527527676485877768) (lf 1117020816129425576) (lf 13087473688)) (node (lf 53328528744465) (lf 1744981) (lf 17249018103) (lf 126456051843126)) (node (lf 102816082649251) (lf 9150593986187708924056) (lf 3277083) (lf 138552827412566))) (node (node (lf 1302663) (lf 4228341791) (lf 15369789637) (lf 3449251)) (node (lf 32437539397651) (lf 1679555) (lf 8389501029) (lf 13087506460)) (node (lf 1859747) (lf 119311441748167) (lf 140754468946156) (lf 13423370312)) (node (lf 7449468971) (lf 51133398294557) (lf 3359031) (lf 7449468971))))) (node (node (node (node (lf 548869) (lf 16040452263) (lf 68725987057693) (lf 3522871)) (node (lf 927837191354318982) (lf 105015844192414) (lf 1062977070778040516) (lf 3219847)) (node (lf 102814874558611) (lf 1794243) (lf 139104127639781) (lf 123155772080156)) (node (lf 1876131) (lf 9076770979996205891734) (lf 25636487230) (lf 15033172035))) (node (node (lf 1155205) (lf 1499191) (lf 139103053717661) (lf 3408201)) (node (lf 1812111379) (lf 46734412161093) (lf 66527500755045) (lf 11543830572)) (node (lf 4228128799) (lf 14832738445) (lf 1657385143260479568) (lf 125355600674856)) (node (lf 56628540137507) (lf 48933972287513) (lf 3416479) (lf 126457259802696))) (node (node (lf 22541666230281) (lf 16711491737) (lf 53332690051153) (lf 3318163)) (node (lf 47830836387863) (lf 98531217785703672605851654) (lf 7047028777) (lf 15436144742)) (node (lf 1318945) (lf 5436416017) (lf 1024085) (lf 136350985551916)) (node (lf 11342766217) (lf 123709622493385) (lf 3178773) (lf 16913129596))) (node (node (lf 918828892453707908) (lf 8389107741) (lf 9445746397715736690848) (lf 3539303)) (node (lf 18143619751945) (lf 7969930299079227113608) (lf 16040960235) (lf 117657945423896)) (node (lf 123705863954585) (lf 120960776315090) (lf 1153058410315186392) (lf 109963645616186)) (node (lf 11068316686594672508940) (lf 14832853203) (lf 3227943) (lf 126459138850916)))) (node (node (node (lf 1106053) (lf 3288719401) (lf 123709890977949) (lf 3350935)) (node (lf 5435957257) (lf 175926021685296) (lf 1612349146718330950) (lf 3383707)) (node (lf 981871590655615122) (lf 1679437) (lf 139104127393965) (lf 138548935098396)) (node (lf 1876137) (lf 53332287348821) (lf 17249042680) (lf 15435874371))) (node (node (lf 73735) (lf 1396149973036613654) (lf 53332690034775) (lf 3195211)) (node (lf 115459056910483) (lf 97926681079912863791333380) (lf 7047274537) (lf 1105987)) (node (lf 6375596055) (lf 778319) (lf 1657384043480219696) (lf 100067101294636)) (node (lf 127005875314855) (lf 66526963769369) (lf 3547567) (lf 14228774996))) (node (node (lf 79791760605864921497911300) (lf 1414164371881811994) (lf 12986944728738600517664) (lf 3440993)) (node (lf 84023517438318590189256710) (lf 8486430125394151096454) (lf 128108608659625) (lf 16912539772)) (node (lf 18143888220177) (lf 14430150867) (lf 16712130743) (lf 13087719478)) (node (lf 58827831877675) (lf 119311307448473) (lf 3375385) (lf 126458065109076))) (node (node (lf 647199) (lf 4228309023) (lf 15772475619) (lf 3457393)) (node (lf 10330573015638421454856) (lf 647245) (lf 16040943787) (lf 136349643374616)) (node (lf 123705863905425) (lf 1761367) (lf 16846250171) (lf 117660227125306)) (node (lf 11068532865974057410572) (lf 14967070875) (lf 3457321) (lf 138553901154406)))) (node (node (node (lf 1335431) (lf 3288703017) (lf 123709890928845) (lf 3473729)) (node (lf 82209907429036952849055752) (lf 175925887369248) (lf 9076870068535266394310) (lf 3506559)) (node (lf 85837127663781805736230924) (lf 5167947789) (lf 7449960551) (lf 11274838056)) (node (lf 1026915284316078212) (lf 66526963769431) (lf 3195139) (lf 16912449603))) (node (node (lf 1122439) (lf 1499305) (lf 6510338079) (lf 3178833)) (node (lf 15944596496389) (lf 117111478853765) (lf 8121032805) (lf 1695879)) (node (lf 12819112095) (lf 1827023) (lf 2056419) (lf 109962706092076)) (node (lf 1384489) (lf 136903762043093) (lf 3162383) (lf 15034081376))) (node (node (lf 24740957888517) (lf 137451504222362) (lf 141302345474265) (lf 3539297)) (node (lf 100615985488019) (lf 44535120437257) (lf 136904835899593) (lf 100065759117336)) (node (lf 53328528777233) (lf 14430134419) (lf 1117028512710705334) (lf 117659958689846)) (node (lf 102816082665643) (lf 9150593986187843240136) (lf 3522841) (lf 125358687682646))) (node (node (lf 1302673) (lf 34638576148527) (lf 1603340847951945796) (lf 3252619)) (node (lf 972865490711134344) (lf 876623) (lf 7315742821) (lf 100066027552796)) (node (lf 2886000675) (lf 1540282755513507862) (lf 141304224768237) (lf 136351925076026)) (node (lf 1062946280693907596) (lf 53332555817045) (lf 3326251) (lf 1062946280693907596)))) (node (node (node (lf 873787397950718084) (lf 401449) (lf 123709890863261) (lf 3178821)) (node (lf 14027071633) (lf 1630403) (lf 9076870068535266164902) (lf 10469212167)) (node (lf 120956816408716) (lf 14832738501) (lf 909359) (lf 13892911144)) (node (lf 30239724216359) (lf 66526426882073) (lf 3293443) (lf 116561655005256))) (node (node (lf 1122313) (lf 16711606441) (lf 123710025195735) (lf 3490135)) (node (lf 10182981046450943836164) (lf 8412634141899923931268) (lf 66527500738601) (lf 15033171975)) (node (lf 12819095703) (lf 5436448841) (lf 1024121) (lf 117659287601196)) (node (lf 1333091880732508168) (lf 123709622509721) (lf 3293455) (lf 15436734566))) (node (node (lf 95118293049477) (lf 8389107771) (lf 9445746397716005191888) (lf 3359079)) (node (lf 1253401) (lf 99135754527527676485861384) (lf 1117020815994978472) (lf 109961363914776)) (node (lf 6509830169) (lf 51132995510293) (lf 16712130777) (lf 136351656640566)) (node (lf 129205167055019) (lf 1794139) (lf 3326235) (lf 125359358771296))) (node (node (lf 1433735) (lf 4228309039) (lf 130307766132933) (lf 3473785)) (node (lf 50031738724379) (lf 1794253) (lf 7315693613) (lf 109961632350236)) (node (lf 11476983971) (lf 122610110881991) (lf 140754468946140) (lf 14227767363)) (node (lf 7449468967) (lf 53332555767885) (lf 3408183) (lf 7449468967))))) (node (node (node (node (lf 548883) (lf 16040583343) (lf 51132995575837) (lf 3359035)) (node (lf 1187857) (lf 105015844126878) (lf 1892455) (lf 3391869)) (node (lf 120407060603027) (lf 1925315) (lf 139104127639725) (lf 125354795368476)) (node (lf 1417385) (lf 9076798002144061472918) (lf 25636356158) (lf 15033983072))) (node (node (lf 13221601413) (lf 170428463505446) (lf 139103053652125) (lf 3424585)) (node (lf 1812127763) (lf 55531042054213) (lf 57731273498665) (lf 12214255623)) (node (lf 2080595991) (lf 15906480269) (lf 1657385143260479536) (lf 126455112319016)) (node (lf 56628540203047) (lf 66526426865689) (lf 3449251) (lf 136352864600136))) (node (node (lf 40133852274697) (lf 136351657033880) (lf 53332690018337) (lf 3342687)) (node (lf 47832447000599) (lf 98531217821735768159698950) (lf 66527500509225) (lf 16643981319)) (node (lf 2214846493) (lf 6510223377) (lf 827477) (lf 138550008840236)) (node (lf 1400875) (lf 136904298930389) (lf 3211543) (lf 117661971955796))) (node (node (lf 253969) (lf 1564735) (lf 9445746396616225063072) (lf 3285391)) (node (lf 48930482233353) (lf 8560226109437932765320) (lf 15906726115) (lf 123155503644696)) (node (lf 88521223381137) (lf 118761551708356) (lf 16980599019) (lf 12482895930)) (node (lf 11068532865974057410602) (lf 16846135515) (lf 3260711) (lf 136354743648356)))) (node (node (node (lf 1204357) (lf 401455) (lf 139103053766869) (lf 3375425)) (node (lf 3288604689) (lf 175926021685280) (lf 1612349146718330918) (lf 3408255)) (node (lf 1286173) (lf 5436448837) (lf 1067481769849749676) (lf 94569274638376)) (node (lf 1417349) (lf 66526426882133) (lf 17249042656) (lf 15436636262))) (node (node (lf 188423) (lf 16577454263) (lf 6510338139) (lf 3244363)) (node (lf 15944596496403) (lf 117111747322053) (lf 66527500755017) (lf 1597575)) (node (lf 86441664369572614550798358) (lf 909391) (lf 2056439) (lf 102266124582956)) (node (lf 127005875298467) (lf 66526426767385) (lf 3383707) (lf 14362001487))) (node (node (lf 1155085) (lf 1414164371814563866) (lf 12986944728738332016672) (lf 3473761)) (node (lf 84023517546408279781031942) (lf 8486466157489704943750) (lf 136904835915977) (lf 85772107743256)) (node (lf 2214830105) (lf 14698586323) (lf 16577781975) (lf 109963377180726)) (node (lf 58827831861283) (lf 136903762026649) (lf 3424537) (lf 136353669906516))) (node (node (lf 647215) (lf 516151) (lf 15504007331) (lf 3482023)) (node (lf 10330573015638421438472) (lf 745549) (lf 15772442795) (lf 138548666662936)) (node (lf 1008894837821505680) (lf 52232775720983) (lf 16846119099) (lf 123157785346106)) (node (lf 15906218155) (lf 14698569883) (lf 3522857) (lf 138555109113976)))) (node (node (node (lf 1335443) (lf 3288702993) (lf 139103322218709) (lf 3506497)) (node (lf 9731940489) (lf 565315) (lf 9076870068535266394278) (lf 3539327)) (node (lf 87971467575436) (lf 14027432133) (lf 909419) (lf 13087604776)) (node (lf 1368103) (lf 53332287348761) (lf 3227907) (lf 16913031292))) (node (node (lf 1237127) (lf 1499289) (lf 6376087639) (lf 3391829)) (node (lf 46731190542357) (lf 125908377247941) (lf 7047258185) (lf 14227767303)) (node (lf 10671579287) (lf 1958095) (lf 2056403) (lf 11543371820)) (node (lf 26940786663433) (lf 119311441764505) (lf 3211535) (lf 15301640271))) (node (node (lf 42334217805837) (lf 1126004372998013082) (lf 141302345474257) (lf 3391845)) (node (lf 118209782145171) (lf 99135754527527676485877828) (lf 136904835899561) (lf 102264782405656)) (node (lf 6509830173) (lf 14698569875) (lf 2039929) (lf 123157516910646)) (node (lf 102815948431523) (lf 9150593986187843240088) (lf 3195163) (lf 126458199326806))) (node (node (lf 1433745) (lf 4228341815) (lf 130307497681093) (lf 3375481)) (node (lf 1269787) (lf 12175328519692063703106) (lf 7315742765) (lf 102265050841116)) (node (lf 1368227) (lf 1540279456911376406) (lf 141304224768221) (lf 138550948364346)) (node (lf 1433647) (lf 68725987057755) (lf 3391789) (lf 1433647)))) (node (node (node (lf 1089541) (lf 401425) (lf 139103322218653) (lf 3227975)) (node (lf 7674638256168252833928) (lf 1728707) (lf 9076870067985174806694) (lf 10470088732)) (node (lf 120957017759884) (lf 15906480325) (lf 7449927727) (lf 116559507521576)) (node (lf 56628003282983) (lf 53332287332425) (lf 3326211) (lf 117661166649416))) (node (node (lf 22541666164741) (lf 1384601) (lf 1008928926708908190) (lf 3539287)) (node (lf 1237015) (lf 1630279) (lf 57731139051561) (lf 15033491552)) (node (lf 14966579351) (lf 6510223437) (lf 991333) (lf 123156845821996)) (node (lf 1333122667527872550) (lf 136903762043081) (lf 3326223) (lf 16643981391))) (node (node (lf 112710479093893) (lf 33539064438813) (lf 8302034753247350751392) (lf 3424615)) (node (lf 18143619768341) (lf 114912455614661) (lf 1925227) (lf 10201194520)) (node (lf 6509830161) (lf 6241820693) (lf 17249018089) (lf 138550679928886)) (node (lf 1053937981860438178) (lf 6376104027) (lf 3391773) (lf 126458870415456))) (node (node (lf 1433759) (lf 105015911309487) (lf 15906709733) (lf 3506553)) (node (lf 10404368998033204142098) (lf 1925325) (lf 8389500973) (lf 13892812828)) (node (lf 15235113123) (lf 9076798002144061571270) (lf 139105000063196) (lf 14228676692)) (node (lf 11745452199) (lf 68725987057749) (lf 3424567) (lf 11745452199))))) (node (node (node (node (lf 548899) (lf 8781505959783715651750) (lf 123709890978005) (lf 3391803)) (node (lf 1140957193) (lf 105015575691422) (lf 61029942616103) (lf 3416479)) (node (lf 120409073885339) (lf 1925339) (lf 139104127590605) (lf 126454307012636)) (node (lf 15369347241) (lf 9076798001593970114710) (lf 210014103650366) (lf 15301640259))) (node (node (lf 1613957) (lf 170428463505430) (lf 8265136760400524181660) (lf 3457353)) (node (lf 10403111059) (lf 46734143692805) (lf 8121032807) (lf 12214919222)) (node (lf 6375596059) (lf 663631) (lf 1657385143260282928) (lf 136350717116456)) (node (lf 88859811084653856798556166) (lf 66526963769417) (lf 3482023) (lf 138551887888456))) (node (node (lf 40134926016521) (lf 1531963) (lf 53332689952801) (lf 3375457)) (node (lf 47832446984211) (lf 127008023060679) (lf 136904835916005) (lf 16644104312)) (node (lf 2214846489) (lf 101553310987325458780586000) (lf 16712130791) (lf 102266795671606)) (node (lf 32438747504683) (lf 123709622493337) (lf 3277079) (lf 123159530176596))) (node (node (lf 385041) (lf 4228341815) (lf 15504023779) (lf 3375473)) (node (lf 10330573015638421454868) (lf 8560262138234951729288) (lf 16846266603) (lf 125354526933016)) (node (lf 123705863938201) (lf 120960574963908) (lf 16980599003) (lf 13893058618)) (node (lf 11068532859376786292748) (lf 14832853147) (lf 3375401) (lf 138553766936676)))) (node (node (node (lf 1597573) (lf 3288703017) (lf 121510733455517) (lf 3408193)) (node (lf 5436088337) (lf 1441185969645944864) (lf 1612345848116068390) (lf 3441023)) (node (lf 85837127663781805736280084) (lf 6241787981) (lf 1135037413930401964) (lf 100066832859176)) (node (lf 1876141) (lf 48934106603545) (lf 17249009888) (lf 16643981379))) (node (node (lf 319495) (lf 12282290327) (lf 6510338135) (lf 3260747)) (node (lf 46730922074131) (lf 125907840344261) (lf 66527500754985) (lf 13422878792)) (node (lf 10805829787) (lf 1712335) (lf 2023651) (lf 11543273516)) (node (lf 127005875364007) (lf 123709622509781) (lf 3178761) (lf 14362992726))) (node (node (lf 24740152582149) (lf 137451705688234) (lf 12986944727638820388896) (lf 3490145)) (node (lf 118207768879251) (lf 1646665) (lf 136904835915945) (lf 92369177608216)) (node (lf 53328528777241) (lf 14295916691) (lf 16577781943) (lf 13893025846)) (node (lf 10994736874783114616866) (lf 136904298930377) (lf 3473689) (lf 138552693194836))) (node (node (lf 9961593105864873607174) (lf 516143) (lf 8634112179769926238370) (lf 3506545)) (node (lf 14563877015) (lf 876621) (lf 9224444023324234498218) (lf 92369446043676)) (node (lf 1008894837821472912) (lf 52232641372183) (lf 2072701) (lf 125356808634426)) (node (lf 11879686285) (lf 9224371956933029675162) (lf 3195179) (lf 11879686285)))) (node (node (node (lf 1597587) (lf 401453) (lf 123709890928797) (lf 3522881)) (node (lf 10805715085) (lf 581699) (lf 8781695141208057757862) (lf 10200743943)) (node (lf 120957017759898) (lf 14832771277) (lf 909415) (lf 109962437656616)) (node (lf 30239321546787) (lf 66526426882121) (lf 3252619) (lf 13422420040))) (node (node (lf 1368199) (lf 2039991) (lf 6376054815) (lf 3359063)) (node (lf 46730922074117) (lf 125908377182341) (lf 7047258153) (lf 14228185172)) (node (lf 12819095707) (lf 1712209) (lf 1859795) (lf 13892943916)) (node (lf 57727649128487) (lf 123709622509769) (lf 3244303) (lf 15302516836))) (node (node (lf 9887797112474236461060) (lf 4094124077) (lf 141302345474209) (lf 3424613)) (node (lf 6715326495144419672198) (lf 99135754527523827993837576) (lf 128108474212521) (lf 10201096216)) (node (lf 2214797329) (lf 8043744303020015894674) (lf 206716307046488) (lf 125356540198966)) (node (lf 129205167038635) (lf 9150593986187843141784) (lf 3244315) (lf 136353804124246))) (node (node (lf 1695889) (lf 4228341807) (lf 15906676963) (lf 3424633)) (node (lf 32437673631771) (lf 1695949) (lf 68726792478765) (lf 10469531676)) (node (lf 1400995) (lf 12617996333166656798742) (lf 141304224653533) (lf 13422362691)) (node (lf 3154468903) (lf 53332555816989) (lf 3522861) (lf 3154468903)))) (node (node (node (lf 4630585349) (lf 97318457409704) (lf 139103053717709) (lf 3342663)) (node (lf 1204243) (lf 1859779) (lf 1908841) (lf 11274616839)) (node (lf 1302559) (lf 13758931085) (lf 131407344681134) (lf 117659019165736)) (node (lf 56628540153895) (lf 66526963769429) (lf 3350935) (lf 123158724870216))) (node (node (lf 40133852209157) (lf 2039977) (lf 1004422578034032798) (lf 3211615)) (node (lf 30238247673875) (lf 56630687899719) (lf 8121032777) (lf 15301640199)) (node (lf 14966841503) (lf 6510223433) (lf 991317) (lf 125355869110316)) (node (lf 10920940892388331929608) (lf 119311441666201) (lf 3457297) (lf 16644694136))) (node (node (lf 112711552966797) (lf 4094009373) (lf 9445746397716005191840) (lf 3457383)) (node (lf 48930482233367) (lf 128106595147973) (lf 7315742763) (lf 13892780056)) (node (lf 87046200935750735069642768) (lf 12544200349672429617172) (lf 17249018073) (lf 12482797626)) (node (lf 1053944579064422562) (lf 6376087579) (lf 3359007) (lf 136354475212896))) (node (node (lf 1695903) (lf 105015911309471) (lf 15638241477) (lf 3539321)) (node (lf 87421711769747) (lf 1794255) (lf 7315497005) (lf 116558702215196)) (node (lf 1384611) (lf 8191327264458147414166) (lf 140754468831452) (lf 14362001475)) (node (lf 12819226795) (lf 53332555767837) (lf 3473719) (lf 12819226795))))))
set_option maxRecDepth 524288 in
private def p2478241 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x229e29d86ec914b169c33d48a38a7e1e6a450c2c70a9a0e0a44fc53f0f9122762a287e48cab1a1c32a464b889e16962d2864a90232044148489b8b8a175634185d49133183c2fac6870be9207e40f8654912f14242bc48958b8a17be34185ee912314fc375488f903e17723bec77d003521fe35b87ab010520ee1a780aa8caf19e432b47618ec21aa400d4839848208f4393482f87a20efc3eb45e58cca1792402c86d05151ffe2a384c70ac5156e133881a88ff11fc23ec79b0a8a1e842a187a708ee1e643bc847d0ab6090411f82370ac21b6c38b874d0ffe14cc2b285670612141c2bf831b09051ffe23b87990ef215ec2bc8503100a1ffc3cf86fb029e20ea2d1c85f0c8d156e2ad847d88fe1e6c2a287a10a861e9c23b87990ef2063c0c587330e2e090411b86db0e9a168c29685650ad2158c3b184c708fa09b412b87a30afe206c402815b0f3d168e2a287a10a861e9c23b87990ef215ec2bc850308fa20142b1882f0f3d11fe44882370e9a08fc38b82410db611fc23b86af0f321de4447883f0a6a1e842a087a70af620e42bc880908461ccc27486fb10fe05342d1826504ce093c3b14891912208dc3a6823f0e2e090436d847f0d5e1e643bc83890ac20f141d9879f0f3a0b2444a87a70a8220fc3d04895818a11dc3cc8779112e225411485a98c0216a431d842f06e5225e299857b0af213944044895832a067c24c87a2912720542f3489188fe14c42ad888f8d5e1de41b18365107e0c6c01382ba911b1a2c333488b84ea16122fcc5f90d16172a28cc5190a27144c444c06f05ea16d4341862a910f09a414445a3841e11dc40d82890f46183430785470b5a168c2b185f90caa127c26382270f42031427d879d08e60d2c1508364910b205c11348838c1a0a3242dc41706c511fe11f834f002a003423b87990ef211fc3d081930a821e9c41c85650ace20241848367063a15fa41cc5790af61414404447f846e1d3411f871704821b6c1a78477031e1ccc107887f10b61e7c1e2883908fd216e0ad882f10b511fe23f856291030f1443c487f88ee098412b825f0f4e1d8c37d887d8ad221ee211857a90b70a4c30685ad10b521e620a83629073151c3d1854b0e9a20660cf881888ef11dc3d3853b0f4a156441c481984da206414548778c2a193e328864e88ff11fc1b2483988ee1e9c29d87a504821b6c23b87a70a861e6c3bc86af0a821e8441f834f031e1ccc0c587170a761e9443b82370e9a0984107883904da16b4306828a90ef11dc3d3853b0abe1e9243ac34b070521ce10d828a90e314942c0886f90be199a41dc26d107521b6344858290d710bc41a482785221a264138688907b10bc30bc617107a161232ec6790cb9180e2d5860290d30554146486787fe21960aa844a90c702ac430c0f50495217e345868890bb086c148482f8a8e15242a587a30f3a1d3428b8395085e0314136882f0b05216e13685f91072089c1d980c50f39216632e86790d1d215e2b4853890731a242fc826d044e161405e80c508520e043ce447788ee1e8429e85450f4a1e6c2c4855f0ab2090411f82370f3e1b6c38b874d043609b40ad883905212146428829290ab0a2c428c8110aad210e33c8676890f16b42d285f90d1219dc1128583090e155a23bc7790f3211dc3d2853f0f36210c428858f082a15f2429c4670996125223bc4770e9a16242ae8559048208fc3cf86db0e2e09b40ad883b843620ea428c4770e9a142439988510f3614fc3d285890aba1564120823f0f3e1b6c38b826d02b6085c41dc291104e20ea428c7990ef2141c28183090aee0d342408366909f04d405380d6909b184414948478b5a18dc1b944778f321de411b823504661e9436d87170a7e1e6c42184770a9e15443d1879d095e0e6c2ab86770b4a19a4423884b89e2086c424c5170a49211e11a86db046e1e9429f879b0ef21e6442184770aa21e741cd82330e2e153c3d184af0aae19dc2d2864b0afa0fc420a879f02b62116217844a908714d42b285670aea0c2415a836688ef08dc3d2853f0f361e643bc8477108611a4404857c908714fc3cd86af0ef214e41a7883e90830534149483f8306064400d482b8b4a19dc2ab44778a7e1e6c2818477105520f62d58694907717e434482250b0606540cf85110f46119c24a48398c1a16b42fc8689044e161405e80c508521e741a58380906f108c2be4833885e20ca41ac26d106703142c2822710631a3c2fec6790bf920be1b9882d8d1e19e431c482b8f321de429d87a70a0e0c241a685389053056c14848278d161832412c39b0f39208e1a5837c8b5f0d3c1b1416b82d6020a025c06f009616cc34085ae9043187c2dec06f0b3e16f20f9c4030895077e0f9817703bd207e343860e8d0b1a1c342481d8d16196a40dc20f033e0a2440cc225102f183440ac68b0bf1204e00680150325204633b880f8cf21842406c00900de164c34185b48b2f00242cac5970b29202e2d586169013103420f8308900f02f411346358d0e18d2402c40908320c22316c00905ea1654339862c900717e4113416182d205840414305860a006a400c19f09191ffe2088425061110c6064843106e5100619e8401089d1ff61fb842b08951fee1c983ab0dc51fe63e283930f8d1fde15883608feb1d4c1c987548fe71dcc3a187f184ae099c3f7c2170515) (ReplayFast.packedGroup 6 0xdfc1c0854d05951ab623485388d170c8418e83668a5f15b43438250892f125c297849a8d0f04241814683802e19e2340c29906cd192e1d3864a80371af400d46738d9619ca336c6990cd919ae363866a8cbf1a9c32f46798d6e1df2328c6b90ca1190e36186428c771a7431d462b8d8218aa314c6a10c51189e35186268c171abc30543ef8ace0fba184c6b306110a6e01c829a859b0cc416642c986620b22165c33105950b1619482c485870ca416142c186520b02162c29705890b0e14b82c285830a5c16043098d5a0c2200cc0190611003e0078308802f005c184401b8f0a006a339c795003519b636c801a8cd71e4400d465f8e96006a328c7810035190e3c6801a8c771be400d462b8f12006a314c7150035189e398801a8c171de400d43038606006a14dc29b00350a7614e801a85f30be400d42998532006a14fc29f00351676305859c8bb7182c2ed45c98c161722037c64300dd002632180088bc719cc2f1461d8ce6187230cc6830c55164e34185928b431a042d045ed8c3217b22fbc6190bed189633c862480431a1c01046078d0e181a2d9c6510b65177e328863a8b83194431440938cda024a2dfc66d0cd516ee336865e8b6f19b4313412d8d16177c09640938b7e024a2d9c5c1012501be2dd806e8b4316cc037459b8b6e01ba010c5a1004100262cd80088b3b1674004460988ce1822490c02d1241192e25f864a9237097c48d4205866a08122adc2570ab5012e015804a92970e3c4ac48d38a9a234a49cc54912710fbe1a683ee91df0ef447741a9805e06a20d3c02f034d0aae14a82aa88730cac21c42c580620b12161c03105850b0601882c0868f0c9c1a340cd805a0332065c02d01950ae614c82b886930cbc1a440d9806a036206bc03501ad06c601b81b08ff3252c3fc443d866610f21abc29d06ad0aee14c82ba8a3f0cd428f446f853e11ba21fc333087d0b3614d82cc85930a6c16442cb85360b2a467c333119d213e01a884e92af0ccc197895692bb0e1c3d7495b8a9a0b1c2494959818a0dca2dcc5b900dd235e065800911ae17122c9c5930011255e22e87b28c13153c29c46058c3218222f9c68b0c09175e0ca822883ab075412745958ad6093a141c0fd001216542eb4281850601f4140459f90be19d217ac1cf05ea167c2f9495581a20dfa49ec7671279254e2b581d7049d254621b8435111117862f0806e929f119c2a6849c8bc316cc34085e0870b0ccc197846286ff0dfc2988384929b065411246658a9a0b1c1c245b98cca16e24a5c39f071a1f421f2c3e507ce09424a4c76d085e1daa4a3c2c706f92516067838087c70f8c1f0837c9287250c26284ad0e49250e38b84af0f45250619f852a927f119c249493d8d52020a49dc103022d10ae215837082cb01640b2811c8b231a042c880088cef19dc33c86688c73112c2d2c5a50c7124e61dc8380926f0d9c1b4834b07ad18c631882f4926b03ac499c16b052524c60ee8254925f13c42be492d876222fa495c42306c524a61a583b106c50fbe20683ee924f105c1e18368924b14dc24e464b867e155c32586769247099c1448817902e23e2490c0c1017e203248fc195037d23e606282268ba70ea447c45cd8cf217322d5c5ab0ba5247610b88508b6b16d4037491b8756085c48a4919857e122a401c53506cd16b62d680c51005245e30885fd11d9229626685628bd722942f545a78b4e17aa319c06f0c661a042d9491582aa2142489c07503bd0c5e18c83170afd203e40781c08bd319e42f4491190ee113a487c1c10522203e40785e8921b0cfc0ad82db0522242e407862492130cfc227490784b2053414649058bd619b42e749038742056c07348f9829e23e2480c52d11ff0f3c47ec4d30ac523ee1d188f9809203b2317c2570515166617a85990c5d09ce0cd8273044923de29a82ad07620d822e8c6510ba105ae40785cc82c7058c0b548f589860cfc16c48f3875a155a478c4670a9a0b1c264849891df151c26688d291db067c11248eb805a00bc11448e7894a067c0de48e5881a2392471c415078a0da231bc68b0c6d20fe1f3810a90131be434e853b0a7a14fc38587050dfe2024383818b107e1bbc1a784af11ce1054381855707120e9c471836491cf14fc37f869d0a7a1c1437c883f069e239c1b348e9874e155a473c53f0dfe14f438288090e0e0ac437d84ad0aae0e5c473834b0e01239e29f86ff07120d8a472c34d06cd202629e870508ce14fc37f853b0e161bf437c869d107e0d3c472836506ce0e2440485030906127c2ab48e58a7e1bfc34e853d0e0a1be441f834f03161bbc29d870b05621bec262855707120e9c1b184150e05238e15886fa91c310ec1a8837c91bf09b414548dd88d2120a46dc2ad06c1236628b842f0b0d235e341859291ab08741a2852a840b138c28f82050402093a469c2c7114214dc24c48d18a2e12ac40048cf82720fac21e48cd84ea089a465c2b10905232628b85228c5718ac17a48c78a7a1b9a462c7e104c21cf2461c58f0af5230630685ad0c0a092a45fc423117b0d2c1b1459f8b3e18c2457c42f0b0904ce1288253026622ba45dc53d0e4522e61588368916f14dc1b148b58a861bb2459c265051d22c629d87ce911b14fc37f465b911a196a457c1ff010522b62338482915714ec39448a98a7e1c722eec6870bb9)) (q (ReplayFast.packedGroup 6 0x25b6133825d041e0a2c30a864f071225b41e783bd0dca1b8c1ff8155108925b6133825d041e0a2c306881511da1ba42a386150c9e0e2436d896d0dca0ee41648225032a264a010c0b900a60a9c02080209327217c2c18511093a119c4c8c5450dcd263e4c587fa8b8b066c2e2498d8c8210e24c5c389042a083c4c4878f0f7a1dcc3848267016a0534145860d0c221734076897f01cd26261078215071226241e783bd13161bd4381870102b6248a4c5c20f016a0534149860d0c22173407680e7018a1dac3bf87ad04ce25fa4c4c20f042a0e244bb86f50d361bdc37d826700920a2c3068611102a17cc42f85cd11f21c041dc870302b625d407580af016e0304141c249049616140e483df0505261e00c80170cd525fe021803d102a25ca2e2c1971241164e30085df06e90b161948821058906863fd821503421cac3ad875d0e1e1b4c3a386f30b260e8c1c783a10e9a1d4c3aa85490b1225fa2c9c20f029a0a4c30a864f0c22173430785dd0c1a217c05a80e701da00f4024874d0b26261c13485c4930f16243aa898387fe21122e2c585085210bc22f87548b2702f435287490ea615244bf85890eaa0ffc225810f085210cc0528381019a0d4c14e85c502e2164a4bfc8fd12fb15143ab41a1842a06844be86f10dea1c2436686ef0e16083c13383a3071e0e8414586fb0e021c0c30685490b1220542b188ed099a1c1a4bec7650e1a1c4436787290e4e099c48383a3071e0e8430987170e3e1c842df85490b12158c47e8465093e1c8c19b84fb12f3085c29547658eca1d0c3a2872d0da2099c48383a3071e0e8430687330e761cf440a85490b1223b4469c563099a1d023b2c20f0eca1bb436a86eb04ce0a2c3068613102a16fc47686e912d61b941ce838b0db6259c3714765841e05341d1838f07420a4c30885e90ab61dcc3ba87630ed61db42a485890ac623f4266876f11ce1dc22adc20f029a0a4c30985bf0c2217a4306885f102a0e841c783a304ce156c3b288d30fae1fa4163896912c325841bf496988521612469c38f11a61f644b387ea91a70e3c1d088cd130a02f4070895f0ac616243e887dd129a234a3b2c7a50f4e1e7c3d189850b1211942b187ff066e127c4b487a0842b25fc37882570de906864bc81a10de21bd438486cd0dde083c133828b0c1a205447c88ed0e02259c38341a1859e1d9438687110e321c4c36787290e4e099c48380b5029a183430786110c2620542f985dd0b9a16fc47c80e701da1c7c0608549042a260c4be804b034208924c1c05302260ffc390858911fa25c62a28722842b0854028808b02260ffc39085890ac623f424f89690e451d963b286d10dda1b5436b86970dba1bac1078267051618343098615102a17cc42f85bf0c9e23b43ca86e912d61b941ff81550802113c2258249086610b42c1834509c222223b2c0b5029a1d943a1872d04ce241c3068611102a173447c88ed01ce1cec3a080bd114223bc1a9817505391d960a680b5041e0a4c30686110be6173407680e7007a010c05e80c50ebe1e3c3de87730fae099c2ad897d0fd205c445083530cd51d7e136814d016a083c14986110b9a03b4021803d01ce18342f988150ebe1e4c3e0877512e225f23afc0b5029a083c14986110b9a039c0768043007a183440a878912e21d943af879512411e260a680b5041e0a4c30885cd01da010c01e80e70c2a193c30786350c1a20542ad879512e203144c280c1017e260c3c485890ac613343dc878b124126162a385490fa9260e05a83ff089e0d7c1938295124125e64bc86f10dea1b3437786fb041e095c1338049051618442f48981898607024bcc97912ff096412f872c92f325e438687110e321c4c38b86cf04ce241c05a814d0c1a18442f985cd01ce03b401f804512fa0724124497d924225ee0e3824892f325dc376896f0dd525de05a814d12eb25d4133872d0ec6083c024829302d603b24bac28d0c1a184440a85cd01ce03b401e804900861ddc3cb89738f2a24844b8c197044925be36886d50db6083c133828b0c1a184c30a88150b7e193c47686e912d61b944b6c3ff02aa24224b5c5470b1211942b187ff066e127c373896989f614aa3fdc7690dc21c743e787cd0ea21bfc39c87fb104b0e2412e87a90ef6099c483814d041e18343088615124620542e685e90f8a1e541de83b90f361f1c02485d301d602cc2d98825124116ce02883410b651fee39c86ff0e3a1b843fd896384ba099c483814d041e1834308881b124620542f487cb0f8a258c3cd8967919a08944b2c0bd032a23ba4b1c54700920ea43e385890ac6257e24f81c08ff71ce437f871d0dc21fec12e8267120e0534107860d0c22185440d8923102a17342f487cb0f8a1e541a9895f0f3622844b0c0bd1199257e0248791104b065c0dd47fb8dfe0974370867902e2099c483814d041e183430886151036248c40a85cd0f961f142a3846d0f2a1e443cd84cd058e253424c47918f521dec02480ed01d61e4405989208f2b066c112479180a20d0c2d9478d8a6a0d8a3c4c7830f621aec40647858b7a19123c0c7b307561b7a3bec3e50842040c00b856b04a11b6636c87b28ef31e641d387b28e9719b41cd86508e631d541d586d28e2b006c1d5866c8df31fec3e8839b0dc91b661c987ae8d6f1adc41286da8d6f0e5c1d686e28d67) (q (ReplayFast.packedGroup 6 0x1b344b6862f0eca25bc306881511da1ba434ec54711490c66133821506321bc439c814d120e263c05a87650c1a25d440a88f911da2614469463f9312209437f431984ce18bc306885f0be6205410a8249119a23ac2c18585039202fc060832d0852175418c898910490c66133862f0c1a205447688f9130a18442f4820f08be158c0d084cd12be1e2c4bf41a1829a099c317860d042a20543ca86110b9a18540d08319074225da2eac6f705050c6610786ff0f36258c3c841a1842a1f1c381855b12ed01de0d0831905ee01dc030811c86330c6439687690daa09b410785d50b121db40ad89b08bab15ec2bf85650ace1fec4d34319821a099c18c86d10c5e183440a885f0baa162443645d584ce15fc27889aa86331a7413383190b12269430686110c26185440a885f0b9a1894327863f0baa1ccc4cb873d0d47056c1ad45d584ce1e5447c88cd11d6160c2c280bf0182175218cc2670af615fc2b285670d4620542fe860d0d1e18bc2c284290d860c6423089a48d87005c00c86268d47099c47c88cd11d6089405f80c103361a8c39c873b07721cf40ad83bd134a1ccc30886150b9a1894327835a8d4718bc306861310be160c2ea85848d3b25ac34e8035006e1a8c354820f04ae099c145860d0c2220542f488f911da1ae436188ef0d5e2606024898092d7043436886d5041e095c133828b0c1a184c40a885f0b7e23b4374896b10db1b944668585118204ac217842d014a03f444d80ca8d3b1a742c4886d0e5a1da43b6820f02b609b44d8c2910c1a184430a8815103a1734312864f11a21dc41ad89650ec526be1638493135b14dc1be496591f2089411389650ed50d6e1d0804909860cfc47d82db06b6113a436c267134a1834309881510be21b431fc26711da23e446688eb044a160c2c280bd017e03040ca819b0baa1cec47787408bab0cb4086820f118203d41ef811901fa01342ec85d50b7218fc021815701260d1421c486d84ce2694306881510da265a4d2c62f0e7a26760ad885c90db099c46688f9017a2674436873a933b267429a89a4933b15f427889a5133a140c4d585450e7d26ae107825711820a2c07a860f023217d402681ea934b1acc4678116933b0d441a9829d0ff60062460c20f04ae2304145499784ce1ce4436c20f04ae0a2c30685f310c2045a3c4c81511d91a76111857b0afe14cc29a852d0aca158c136849f10da1e243968763041e012434e876b11f217fc2d381c08d3b1a744b9c84f022d21b647e850d0ff70c9408e478984da088c3c488150bfa183434785850852117c3fd886d085e1cf4317c20f0c5d21b639d87d1041e20a23fdc57f07020df442782cb02321ffc192850c8f1309b447c88ed119a089405e81950d3a1cec16487d5041e095c24e828b0a2221b234ec57f07060e0416587ff0a1a0c641928465119e04620d0c2230ff6068410a86a30d521a7434c82671316156c3c489768c1715ec2bf85650ace142c4c342f584ea25cc46642e385c6091417a86ed0abe268217ac38905ea182c3858775016a09640a68267051a183430888150b9a23e447d87d9077a1e9a305c60b0abe26a2305c55f0c15260e133814d120e2256306860f0c22185440a86350b9a193c4ce460b934a099c0a689070c1a183c3088615102a18d42e6864f016a23ec1c4857b0afe15942b3850b133a006400b83cf0c150bd60f087690ef61ea43e786ff04ce09640a689071306183430a8589102a17cc42f864f0f8e100412482250496160c0fc84e1032e03ec17a42e3932e09140f082e30dda1b54366826704b226842c486e50436237c30688150be6217c4668225049609242c185850336065c07c80f709c2073c2178895019526862bd857f0aca159c28585d38032005c33642e393421bd43ba80b5029a26a42c4876d07420ffc136821b0522183430786110c2a207431a85cd0c9e23441af85d301da113c225877105421d8c01d833712920b1c17149a98af615fc2b285670a16269e00c80170ec1268613389a10e1626942c4870302b60e8410d82910c1a184440a885f0c4a23e447688cd044a16143808707017a065421488ef06fe1bec15e804911e926962bd857f0aca159c28589a38032005c31d49a184ce02d40a689070c1a184440a85cd11f223b447d899b133e259e3ec87eb12ce1e9a4cfc0b5029a099c48386110b9a23ec306881511f223b430a864f0c1e18d42c48477133a0e843e889670fb9267605a80ed01ce00f4021899d07fe113c1af8327052a25ca4cec7830f6225ca4cdc9850ac626643f584cd0f4d26662bd857f0a6a15942b3850b119a006400b80bd0ca20a6c1c149978ed21b843e787cd0dfe099c483860d0c22205442f862511f223b43e287cb130616243e388cd044a161405e8195085223bc1bf879b057a265602483a911e9260e2bd857f0aca159c285868380321a0a0d0c7fb0342260c388870f0dde1c9c4c9c6cf016a0e24133814d120e183430786110c2a205431a85cd0c9e23e4076871f077a0ee438b872107fe113c169835e930706843fd89830e861b44395898f8de202d43968389042a099c4bb8907079e0ef4308873d0e7617340628902930706843fd898f0eb61b4c3a386f304ba02d41c4820f029a0a4c30886150b9a193c07680490e9a0f3c1de875513061d4a4c7c1a10ff6263c36a86cd0dd6) (ReplayFast.packedGroup 6 0x2dc141806505e9000613386ed0f9e0004049870b029a02d4483860d0c2220542e688f911da23ec3ec87eb130a1e9c051c4cd077a158a049c3850f9e000413386ed0f821e4c36480a307120a9447c87d9077a0ee43d387e102b6012413388cd01f20894148819b032e184430985cd01da02dc08e8921009a0d0404942a58dda1f3c30085df054a1f841dc83cf0fb2252c2148461023a016402f8348854b20543068267133a1bb2051c00103c2099c37687c30f821e4c36480a311f223b44cd89850fd601241d185630ffe127c3f382a5043624343f0845f0852099c47688f9119a08940cd82a70c2e0a42051c5fd0d1e099c05185850fc210a422f400184ce1bb4000870b029a02d4483860d0c2220542e688f911da23ec4b34001870a157c0f086ed0002099c47687eb11f21f643e087930d92233411280bd032a066c47787a700920a8c10d84c3054e243a155c5e903810a9e1d180490182099c31042a38882163207cc3a30092099c112819b119a030447688f9043206dc17a82c5016e173a000c5fd0d1e205430686010bbe17fc2db85a70bf618d430382670dda1f043c986c90b06161421480a30fc2117419b821b0a36145c28a8291028e055c2d0806f0b7216f430d85f10c82187c00084390c620e3c06283750586012426182a305b5028e2fe868f04ce16142148583102a183430085d10bf6181c08686ed0f821b24111815b074210bc219842d05221f6410c820b0a9201bc2dc85f10bb2028c12684e1039e05c4176867280ef01dc07c82a70ece1da436a82ab05c70c644d442ab8b121db40ad826d043626c2153c2ab0dc20e1436f82e30abe086c2c486e50dbe1b7434b86d704ce088c15385fb102a17f4303860d0d1e0a442c1858502ba0524288851b0a2e1454214842f085a16f437486310dc6261418584df022e03d4427824d06fe0e043b281c5092214d428284ee89bf160c28b86e912e6188a153c21b0b121b9436e86970dae099c0f088ed119a089437480bd032a066c0cb86230d2a1a4c348880b0c0a17042ef85bf052205740a4806f0b7216f42cd85f10b8e187c26f80c7071610bc2cb83710586130c19f8041054e0b6a26fc0bd0dc6032c47780a50db60934261833f039e137c29546238a8e162437285830b0a1444214842f0c7e1b8a171c31913410aae17182ab070b016c08e42ab8abe162413381e1055623e41c287af06660cc44b042ab84ce17ec2ff8601102a17f430386350b4e16dc2ef860d0d1e188c13385830b0a267415542ed86a6045c4278380814703f405180bf01cd0aae19682670d761e0c10d851b0a2e1454148814702ae168403785b90b7a186c2f886410c3e000421c8631071e03141ba82c30092130c151833b05b5000617683dd07be09340e78001032e06ec0de804901ca038c25b82ab06bd188e4ce87c6870b099c47688f90b12233411288eb017a03040ca819b070a1d7c4ce86228b9f03b415385cf0b6e0b5a311c267044a066c0ca88cd018202f447588ed11f21e0c3d887d10fba23bc10d879f052201241d184c30c43055c06e82f50b720b14153864105ae1884311885f0c6a16141af83dd08711d7e4c2860d0c22184c30a885f0b9a18942df864f0b06161428884290ebe056c21687910afa14cc29a83810faa0d6c24a84cd0f391e46196898509e214142858509043614543b2877f0fa612dc29588d5067a22223b2c37f070200e41a8835300320a723afc9850b121f443ee863f870214dc2ae8494870b1f1c3e287cb02b6086c47782910f36183430880490752217c312858511ea10a415e837e85c715ec2bf85330a6a14b42b2856709e2142c284863f06320e14171463f84ce0ccc197833108c2086c3d9815b0522183440a88cd11f202f44ae438584ce005c00c862b043612dc1c2829b119a23e44768225017a1944321819507720e1c24e843d00fa147a171c2670ac6127c17183330662255c1be815b04361ebc2eac81705210b8e13380170032086c17183858bfe20542fe85bf0c1a1a3c29582910b0a0cdc0ad842908c2006a171c8f9133103e603b822301f21bd43b387690daa053417183190b121db41d0826d0436225414840f980ee088c13380f90dae1a5c36f86cd05c6096400e83190b121b9410d88df0c1a20542f9885f119a08941258585025602940cb842f11ad03e603b80f90b12099c0f08223070a0b8c00e85d5133e1c0c0ad821b052218343088615102a1734312864f11f223b4466822506b61c0438380bd032a23bc37d45d584ce1ad43bd87a90dfe0964483860d102a17cc42f88cd05ea08941248583017e019c0cb84e1001217c40e743858f56267c37e40f980ee088c07c8389070a0ccc19787ab0dfa11844c140f980ee088c07c838585c60c662bd857f0aca159c285800e81f31eac37e83850f660e844c1407780ee03e4011811c81f3085407c86f50e5a1da436a814d131602d43b281a18ebe25d207cc21500ee00740058267063216240d086d10dc21b5c34b86dd0d9a1b944b6862f0eca05543068615118220542f9864f01f203ec11282490802065c0e5862c8343162410a81a10de21ce44c1898f0ec9068631f82670b122694306881511da23e442f85f3042a092446688eb044a072405e80bf018206542ea899f03421f1447787ca8633099c10a8077003a002c18c86d10dc2)))) (q (q (ReplayFast.packedGroup 6 0x31420a86d5078e0d8a4e2c5bf0c25270e2a483b3104527060fe89c09297040c128460191f218044a549c182f607724dfc26d044d26f60cf826d052212342dd861290431234245819d10420b02059c03d016603b24ddc8e70f12179a4dcc4b1033e198e24786630c0623b2413c53706c9160631b885f06e2209c2c042038a8e12642498203036126de2a483b90ac5164e05a814d11f508a62c982288c03177c30049b58322189a1c2c327065225cc1c282d89083086c42045198a5614941a2833d0a3126ce13a8832936320c447c49ab84ea1916476883109bd0486090812b0895032e06584390b9219122fdc67f101617ea4d4c54f08da06b424a49a7875a1e6a4d2c7b50f0e1afc4444001930622a400049a391fa159c28389629343085c386499f81fa092a4cec1970379171611285c5044d260e0008983133714fc3e748c1918203aa4ccc03d0381230646081be8c6702bc31643478c660d1a4c4c7c30032003c00b8672930700044c186e1131226624b4c85f12d2117a4ccc57f0af615942b386830a0e265e29e87c8931313044c449938a22256a4c7c5670d05262e0ad828c93131da44c5857d0aca159c34185330ed2263c39c821311d6095c4c486110bb613ec42187cb0f9223cc4c9498f8afa15942b385330d061da4134821b131e1bfc12c814d0bb6204429e87cb075a1f244c9c2af0f35263e341805f0239262e278853d0f92142439c89898426155413488eb0b1e1834308861310be210c2df85850aae14ac2148389066e1172341c7ab0d05174e2b385650dbe003c2e94851841e05344284211842207020a5c043029603b24c3c4c10436056c42845d38dbe15942b385d2823314ac08c83450b6921a612c8868930714fc000497f8e7a063c3ed497787e6112a4bac02d005603aa4b9c327065a14a24b7c30f061a0d7a408c4c1043620442ab496d853a0a7c29c496b864e0cac226461b8a9a132430d49678a1215f24aec04302ae03b22adc4410b1d1186095895c862f0cb4195858084ef10cc4ae41198a56149419e855a811309dc28d858280030004388871d0e521c9c11b870f04ce259c36787130d3e1c6408c83171326241c306885f0b0a10a422f80890e410c5e2bf857b0aca159c4b1850b0e1a095c0d3411982b6053439086ef0afe15ec2b2856712c60c5c192846508c204641dc8139827210fa4b1c71b12c5259e36787130d3e1c642c4872102b602240d3825712071c340c789708d4715942be44018a2212520fdc8cd0bf2240a044c15b0742099c12c80b507fe241c306860f0c2a20542f9885f0bba193c11282490b0a160c0898401089e07ec270808905451796062842f0d45069e133828d0c1a20542f9885f119a0894124824b06b616142c180bf018207ec0b983df01fa069c2f285d892c7003c00c80170c510d6e13484de800300041ad87ed11eb08dc3ae45e38c8214a20d4c5e303510d6e000835b11e9258628b858092bf14a4223858689e71454279852492bb09e42c248f58f9a23d42bd85650f7e159c16d857f0a0e2272157c2af0992120a438c4ab0a2e21c247ac75b0f9a23d444e49578a2e137c492c86f0a4923d637587730f9a063c47a874291fb1594281857c91eb086c12b892511d618442f489810f4a23d426488fc924b153c47e490d8436095c2ed48f5843623ac30885e913021e943df88f50afa14cc2b2856709060abc16d48f5843623ac30885cd0c1e17d412b87bf09e215cc283850303d6079416d81c7039623d429c846711fb176c3f448f587b601343de86c50f1e0d441f687d702320e3c384814d016a068402a80e70c62030c2de48eb84d218ba1adc00106b6235e11b87508d07003c34148d584d2241a469c60d10be1f02460c195017a08c244ac49d0f7521b600789a2904f0af42888492904b183442f85868ecb09bc138859a86b70d6c00082370ec91fee13485848f8309a4457479182b6053438147658afe15ec2b285670ebe141c4be475f8e9e006400780170cbd188e10d815b0c460a42051c54901450d6e000835b0d8708dc3a346a38742240c1b9866f8c6e172a1adc00106b51906327866e86b716242e7821b06b6151c2a587590eaa056c134863f904e137a1adc5cf046e0d6a311c6150c9e184431285cd0d450d6e10d85890eaa056c13482910c1a184430a885f0b9a189432784df06b61d643a68623115e1d4a311c4cd0c3625f2310c4930932080c28f461b858e119c478860b8926080c0ba81b08c0f20b41b845fb84d20a2a2edc26905161a2426f45d186820ce415145cf846e1b4a2adc5150c31137e28b85828923166c30e82c2870b1894334430b877a23f2176c00f134d0b8e266849485b7003c4c342a78f7e0c6430542a580de16e42f885d9039e03f412642a3885a10cc4444159808605640764283924a0e1a0d0c21100a207aa049c00f0d8501de0cd851b044a20c42c140018002088c12240658ece0b8a000c0770f9e1bb43ba80010e8a095c032870b1316053405a855b0341019637682670c5e183440a88f90fb217cc12b86110b9a217c3e087930d921f3c086809307120ef41dc87a70fc201240ad80eb01da02fc0324093821a1bb4133862f0c1a205447687eb0f9e024c3ff80f98a8a1f9a049c2670c5e183440a88f910be0a8c46688c10b0a02fc06083df01fa10e42ed864480cb) (q (ReplayFast.packedGroup 6 0xb12510c55114410c2e2a4830a81271cdc04942ed8ece0bb216dc7bf05b525b62b5896c859b00e416642cb80720b2a51bc4ab043606f251ac1d704a528ce1588364946314142bc4a2f82d6039a114c19f045128b62038413003128ae3088290941b0c541a449a38f9a0d2c3eb43e98a0a15fa09fc13f07d210f2300c17703b914be21786008213042400a800d060e14bc506825291bb0ac426b88dc8c4315fc4d1857a85fb140c2bc42b988ce124c31082fd09c60ae2164c039059128a632789ea944f10bc4f54a258952145c1c84a2385760d9a510c35301aa0e1a50fc34102ba113a50ec1030235286e4678386943305fc0c4829c86370d941b1831b0575285e1a783669407196c2924135814e04d228ec26f0a3a160a27cc4f91405285613285a2942715a41284a1187e215ea507c2170e7128360ff81dc933f13a40ee4831906222ba246c4a1091921b6436899f0f8e0e543e2499f87420e3c3e8486d8dc21b941c586e28cc317644cf448382b6262209ac13501b1095637e886c835b151c23384c70932188424981ad0ad6138c275853909060954054802705390e4615f8391085e198243cc34b075e21e2505c7bf0a06141c16d498980920ea4076496d8ad215b44c4425d84ba092a1fbc019002e003c184896c85cb0fdc216844a81a303442a883b510e90196032872c8387070c1724a098762208a503c34b07660d8a502c15b0525280e250895691a31a244c5480d8336065c4064229818a0e6411446918b0a1a442dd88d0940311441b149f9833e27e426f49ff82b622bc07585ab0d29168e2c285a3089527f61a583b30a92270c43a813d06c627ee1f0843c93f320c411548278542209a492c9250b0527de28d8515111127d6146816b01d5232619f84a91191126e267849a93e70d2c3fb45a58b4a0dc24f8c4a11233145c245482d8a2e24621bbc585105a0dda4f7c261051527b62a781ad046127ae19f844c93d3161c43789c693cf217c26f45b18d1e22ba2d0c46705fa140c15cc2b90905015e2d085b100ad279614889c50a4d278e1368224841b09bc10682908bc70d140ae821d0bc611324f0c34b06c1277e0ae829093bb197434784de93b711ac29c49d9881a0d8a4ebc2b306c9211e1ca898b108e18324eac68910510ae601382b8910b03141368885052121de43b829093970a4434488d8938f0cfc26185288ee70cfc3b949bd89f614924dcc567114b10342bd48198a8e0f244524773873a113a330c48b0cc2177c1b846c384362062354c21b029a1aa2320c4d3090511e61ff833f073a055432040658d86019428284788d8715e42bf856508f31d9c20689ca829f053c3b4853f0ee61b0c0a787690a7e1dcc120847892cb217c4574949857e26e223cc6d5029e1da429f8773046e1d1c13689490ee2053c3b4853f0ee6086c23c876d02b6188c14887630c1a20544b2494988f21db4499c15b120b12ac10d851713792206136864488f3053c3b485430eea15143b7853f0ee6162423c4761902a09b447c46a99266164a23cc76708f2159c2b289c705da10642bf44798af615e420489c6829f11e43b986a90ede15043ba814f0a6a1d843b68835882a16242bd47618d521dbc0a784790ee6090436a834b0ed608dc3a380c5047e1c440ad8395106a1d8c25e804904361d8241ac4790ee6090436a823f0e2208dc3a3815b04da25223b0c1c1120a03aa320c44f0c8214aa0a7c4790ee6053c361c23f0e21053e23c87730d8611e43b9883506ca0f3436a83c90ec60124354876f0a821dd41b388810eda108c37a814f07661dac1c48760906b11e43b986a90ede15043ba8881106a0f241b184230dea08dc3a3823f0e221db40aa826d1292090436a494984360a44306881510be252426f87709293259436148358d5220d41b1831b0c9b009c15d45b78b6e193241ac4790ee61d8c354876f0a821dd444084790ee60ecc3b583cd0daa0e243b6894902b620d419f8747089a08cc329871113a317b44e7c21b1301271e3b385030a0e0bb2114c2bf045125662c687fe8ec3031407585cb0c6e2562354c4790ee61aa40c58191031e060c388872d0ec20d3c4e38775046e09043a386d504c2083c4e8876d02b60a4c30686110c2a18dc2e6864f13aa0f242b083b3139e0b243b88467040527563b686a906ca0d8c15883f10ec60ea402480eb089625644e9c0bd08521aca4e8c3c506ca216c15886f50ec621360a689810bd221324e7c3cd07921b543b1815b009212c44e6c80f0525271e23c87730322060c3b0834f0ece271c206841f05da159428185790ab21ab24e3c767139d11e63b3853b0a7a1dd43b78479084623f40c881830ec20d3c4e64479938e14f43b7853b08f21dd24c3c3a7122911e637a8767031606440c781830e221cb410a8761130e083c1a789d106ca0d8c15a8479081a0bb42b2853893a30e241e583c70ec61db42628914930f1b543b3818f042a06440c18761069e261c3b68415139f23f44e6c9c906ce159c15a82ec930f0eac4c349cb883e0bb24acc76b129225624e3c52d0a761dd429e876f0a62272421186f5031e08544e349c986ce12042be49c78a7a1dbc0c587110982063c396820f0a6214ec3ba89c90daa08d44e387469393053448d891d0eda0e2443c49c78a6209b4145860d102a217c47682270b0a1dc42a6876b1292) (ReplayFast.packedGroup 6 0x16fc180850d0e6e085c17f82f712da020403f8301050e093c4e0838d0f76129c424438d871a0a0a443c23305051bf6133828a8c0319fc405889505fe1f0c17b8423082a1bf43d98155110e25b430048878dfa0a0c3b38259110e085c400c1850e6d180640087370c02085c12f88b29003061414147ab8b1e15e20e1c4a709661eec0e187b68f03056c48e44d787860cbe110853d0f6d0b862c7887a84430a0c198832f09ae0b820e1c28309960884198832f0562070a38dc28712950bfe17f86d9847e0a0e141871a899f0654520446385061c6c0d584cf04410e36265822085ff14ec3df428388c61efc29d87c305061d3c1c684630f7e130410d86d904ca0c0417f82f704d20bb43c080db14f2155c33d85bf0f5615a4127825101020c0420a8a770afa04d427885250a2e1eec4f681ed03b91e0611a86de871b1f0c141874f0db2118c3df821b05fe0c04197833305ee0e3436f8a791022050c0a68255083a11743c087ab90021eaa3c0c4630f7e13043a78a790aae19fc2f683c30f3201240e0438d88c61efc36c838d10221e041e388948f03050c23187bf065e0ccc22e841511290e3636c84630f7e0e243c087af072e0e343cc87ab082a14f445c87b68f030cc419989548db308d423187bf04361e0426087b30dbe155c33f880b1052099417f830105ee163c13482ed0ad2093c2b4857903da1802141c4630f7e086c3e184c104da0a0c3d9858f0db220542fe860d0cea1a3c1488557088a161236cc26d08c61efc36c88958a7e1eaa36cc7b308c61efc17f830105ee225412a8155102214f41c487790db21edc158834b06c9225643d889504490a0e136822308c6086c0d9832f06660a0c33f880b0522050c40087ab082a11741e382449003118c29f87be850709b423187bf0436130419783330aae14fc1c487ab082a11740a182910c1a205442f8227050616141b687ae8cb715a42be448d830606441a7829c88db086c2ed446388c61f0c23687bb127e2002236c48d08c61f0c39b82370cb61d3a231c23708da24fc3dd84630b121ecc246874f1356053c53d89330dbd11b623185890f66123439b821b03660cc419987b7096e13ec11b874f04da26ec3dd846d099a1e6419f85450a561eac33386711386217c40587af0f8220a40a78a7b0dbd123611b846315061f0c2c487b304361d3c1368a870f7612ac0cf8517031e1edc246865d0d1e257a543c463036615742364a83831e20062a087b68cb7145c255821309fa149432d880088c708dc23187b315061ebc10d874f04da2a1412086de950b205c4144a8386620ccc4e187ab15060ef41e087990dbe188c13682370e9d2a0e2a4833106660df411b82411505118e1988333046e090423187af0a920ee4541837c88c7090436f82370e9e06cc23183cf0ac21e6423682290f75118e136821b065e0ccc23181430ba905ee0bd81b095070cc403f8333150527164e28528927f131c49f4a8386fe0d4c06b4a7b8ad229ea540c26710d1180604083010c0129ee040807f060208d414386018c02093a473c20f11cd1e0653d878094ef0cc419983af14ed26b64d6849c94ff05742de48958a5a14cc1988335032a067c44a4a7d86620ccc2a683b510450a0e1988333066a23b411282270f76065405e828294f30cc4199838907360e9453c4a7b86620ccc1c489550db111b61988081066a151c249822108da06c253cc7af0f5629de2a88822927f0cc419a8547127d0b8615882e09247053449142838a9a0a0a53ac589083a15ea250c4a114e713ec10b884894e30f3c1dc82c8825304a40734a6f8a8629b62a087c885c7151c1714a6b871e03141ba4a698ad6147a533c2df0939257e308866912be0a420d4c1a90ec929963f68a638a821f92530c7e914bf14f43f14a5d8a821f8a2b1c58d0ac51cc651d826d0e61296e10d872094b315043914a578a821f6a52aca49096a1c8a4e5c21b1395294e42f88d894a3142c282801886ef1c8438b871f0e1e1c94367842f057e03141bb4a4f8e421c5c38f8a250e49293639185410e51292e52584b709561f8a525c72309421c92524c4b709861e82523c2ad08420d82522c3c107a20b22190c579064215ea521c1170236025c0304a4184ea089251fc40d083e1d7a51ec4c10bd723cc2f58980928b167c45748f78ada041c128459589d21652320c353128916060b3893a87fb09b413487470ad21d741fe854114750ff647b842f0c82056c13682690e8e15a43ae852d0a660ff4225864710be258451e84c90b010ff629a83f107fa1d443fb83c9148123de13682690e8e15a43ae8441147e23dc3ab858d0616290629d875a91ef09b413487470ad21cc62a0875c8c83036c13682690e8e15a43ae856b0ada1d7c29984410e620e541d483a10eb628fc3a68751055a23dc19085410c821d5a2e3c5b90b8e033251fc26d0ea528f61368758947709b43ab45e18c2e262a0afc5e102bd198e136875c894b067c25286628bf303ac2fc822a94730d2c411813d0636003406b4401832a100215cc54705710426008810893ef00dc01c849684430cc419a8496843f087c03a82208a3325cc28c4847885e211a2e8c32b0ba1260e19689f6901b00bc406495186562542151c32b054516ce0d9898282a7054c2d9482d894220b2084c56d0211126e2a3849a855f119c15742c58062))) (q (ReplayFast.packedGroup 6 0x20bc45487e90e4a1d6453c826d1289294e081894b0a6a02aa454c235105e2af44548acb0712294c55748a9846a0e244178abd01e222a411a8ac90712294c56948a9956a063c0c88183155a22a4529ca5314f12ab6335874304c2095c3f6814f020615a408a811704a22a961298323117707fc0308073050d20be55288bb155a0efc541882e957309b456048bb81de0e2416783d305962ae411a8abf11752b463ad853b0eb92afe11a8abf15792b1e0c881830c512afe2588abf15a22b1c2ab8ad38d861d6a568c52d04ca09b4566895f049e05dc567c1910cbd2b3613682690e8d2b261368ac2958f19fc405828b1582083c55b4ab9846a2b1c2988ab911772b2c56488bb0e4d2b2e1368a3b0a7a1d6a564c4b11592155c5574ac995821d6c55dc53d0ead2ae655a818f157606440c184b115922b042ab8ab895931cac32f82570156040c3a34ac7859e0b2c55f8abd046a2b0c557826d158b2b0453c4ac38eb614fc3a84ac18f1219d255fca1b0322060c33c853f0cd52af638e853f0e4d286e1a98a1b01552aee0c7870d0322060c12b862912be1c4255cc18f0e8606440c182570cd6053c4afc35312bd2ade0c7872a956b099413682690e8e063c39582610322060c3ae865f0ad2252a559c31b004e0d9244fcaaf0a7a227a558c53f132d2abe44e87cc87170e4c1c587cc954b2a943f44aad91461e92523ca470fbd227e44f87e49557163c2bd85790b2a1f0a433c38b10cd2aa62a2870495431e3446143ed8d0a2a821abc3ed06ad2a9e21787d4954b14fc3e54aa38a22161a3d7c4c90f5d1a263b487c50e721f0434488ea92ef13042ab47fd86b20d2c4d5897706c504fe467813f04a1090e12187fd11112a8627e85708b3f0e4c3e0859f0aad2a7e0aa8a5184be294254ec091089925de04086fe923310b44bb44a98952246254dc53d0fb52a465488674953314f43e94a978a7614f43f34a95857e0b5a340c29d0d012a4e29d87ea945328a43494a9190be0d6a547c53f0fbd2a3629d87d8951714fc4f94a898e120f3437f4a8784be083c48a4a838a7e1f1253ec42314f715a44614a798aae14fc25787ca94a7294c33a4a778822045a536c3890aae266c29d84c507961e9a528c20f0525291e29f87c6933714ec4cd4a398a761f82516c7d90ca209840c6873a934f10bc1b84491865212423b2c53b0e15082e2cd876504160a42401c423023a15942b389a710061de418f82ba9443163c2bf49a78ace1594007842500bb017408e4909929e163c4d347ab8a061eaa23cc14908950a3e3ef83ff02aa163c10d84c3121211e432984f110160a3c13182590fda053c508c5690af127ce2a187ec93db150c3f040f981f229b43e740f98a8603e24f1c26911a7234c43449db8aca271e28287aa938b0d4c06a80ab119e28824dfc17f031219aa4ddc35301aa118c05549ab8aca276a4d3c569040a15e24afc1030155255620f893f801e006449f48e9898a23a249fc0170cd924ce1a9829c9167003c00b80190c55169e10d84c30b4e16fc0de84011129104e20982da91371ab43bc48958436271a443c3a5134d133e20384ce90930044005864290031044212875e861f049418747c38822109416d47bf883e1df2259c4bf09661e823d7c4670562232c47285030a0e1eba098c117023604c404b816e8f770d2c1d88a468f6f0d4c29c44cf88260ebc267800f002e0a6c41147b3875e1de44f047af801e005c00c86508f330d2c29c477d802e003c00c801a8977131425d87a08ef30adc15a83090ecf005c00c82988e9f005c00c800f0c851cde1db841513e51b7e15983688db300d401c83828c0315143ed45638f8e107437f4523842e281226bc34b14720e0a19ac34b0669012e0258a50899f012c51643f780960fda007c04b001d005e02580168633012c18c449b80961df200cc04b0031058e02581628267012c09940838096020a0b0c04b02c1118e467838087af119c15a85390ad615b416d438d8b1e28421bfc40d083e0b6a100c2010a3d0cd61d887f6866715942b382da866300dc24c432f8aca28c2187c0a501fa226c06643018766158a15cc4c705710bfe3ae875108461bca17bc7e90fae1e9447887e485071f3438484230fd9090e225830f089908861de86648103108c206841f04a9012e36c87bf112a1b643df80810096135c3cc404b85fe1f0c04086d90f7e12fc025839710f21eba025c6d90f7e012c2ab40818db21efc02582210dbe090c36c87bf01020cba110c0810db21efc19786d90f7e08843d78a7d0f76129c02587790aad088604086d90f7e1ecc02583930a7a1edc110828281031b643df804b0712020436f83cb05071e6425f855681031b643df804b01021ebc1d882438f32070e25f88f28103036c1c486d90f7e012c1b583d70386155a03fc9c50521012e1418331066a19d440a804b0f7e01fc3dd8463093606544f1874e80ff01fc3b3804b0f7e19ec2df867d0c9e19d440a828306620ccc28b823b04861d3c36f89bf04da23e405e87af06fe0ef41c483b90f321ecc0ad82ff05ee25b43e184a9067e148c22784f107e215f203fc04b0f7e19d442f881505060cc419a835b0f76118c24d84cf0e9d012e33f880b05061804443874f00961d9c3f888008097221c17f87c305060bdc4b6857d030a01fa00fc01f009501fe27882f70cf6) (q (ReplayFast.packedGroup 6 0x14f42e8826d0416185c1e087e30a9a0d8c206841f135622ca1e0c34b0f7e23a41b18365081a1de415885650f461534356420b84da067c2578ab911da23a440485ff102a17f40aa85bb0c1a1a3c24783c1062e161401882c10866187410545d1917e0d2c35287490de61d5c0aa836306ca0fc451f82b109ba15943a686ad074e23a42a686750cfa1d6442f864f0a3a112c2e8844e8d2322fc1a5836306fe1fe434887e88ff31c240aa89050eb50a1e03a82868f7f0d2c33f880b077e0d8c1b2818f081a1d043bc86918a9a26aa30bc8bf0e0e15343fe412183360482303c58f142111c6266854705c6126428882bd0c0e161a222c5a9044d0e7e4c18582826f04dc08543798a2e086c2178433052201fc306833f068a207441042c38436145c412829085370b24101428f820628d400b41b584822af414d8aaf036a0de4136829b0f9a11c4552860d0c2a205432782c3044a23b40ca82f7073a0a3a161c42f10cd0a6e0da8379046a0a6c1cf82c3132d0e7e0aa87f915190b0e136815506d6111430d879b074e204214dc1b506f209b41cf8a38836b06d44468708836b2af40da837904da0a6c35a87a90f8a1f344578393085e09b434a86930d1e202c30185df108629e44748557090a0dc411282c3033606dc30f8a6d05210a6e11a81b506f214fc3eb8aaf04da22bc34a880b0306063c0c88743041e0a2c1488143155906d655e81b50f9a27cc1bc81b5155e09b436382c5053610a430b814f0d2215340c787430c5e183440a88cd017a0e040c1819112651a4630b814f04da1fa447688150c1a18bc322c18f0e85185e067859e853709b414d86910fd1167e0c181910cd50a6e14d818f029e1d0c30b862e836b0de429f88b106d608d4222826d036a265a1e6c815079911163d486b504da1f2c0cf84af157227bc47482250bfe20542fe85bb0c1a1a3c2478585058210cc222861d0522086410541b58c360a6c3cd818f0ed223a439c81b50cfd0f3640386648537119c2a680cf10ae060c0c8829b053a00dc48442e183060644321413f8cca04fc45042d58116113a162c23507120b8416283cd07960b543aa87210e061f7c3cf826d098a155c33f880b0b3e1f8413188728b3f1f7c1c485570cfe202c13683bf0e7a276c1e888c30ad21db412c8a8287a310343df42d5858a0f341e583b506b20b841c4823505aa05541e8870f0e4e1c7c53b826d085e14f42d18a450e450f4611a8389058a0f341da83cb05c20d6416a83d102aa19142cf4a4587e2200a322c645071205541368949885e21de10d887713d519161368155071220443eb459f951a1e921e8c1550eb61d4c3a6842f098a23a42cf867d0e8e193c22581f307e229ec3ae42d58de62a2437787010df609b44a288e8858b0b8411a82c50eaa1c843e3870307a229142a287db05aa1804361825f031e1cf21e8c2c5148d0f0610c815105210efe107825f05150b161708389046a0b14387871d0dde09b41ff8155157a0f0454e871e858b0b8411a83bf148a0f441e083891292191413687510ea60b144be464594fe19143e2883d154919160aa83ff0a8a168c21787d3057219143ea4aa582aa217253fc1550ea21d4c1ff842f0896194c405885c929329141e883c10aaa1bcc54487010df609b44a4870704062aa2536c14914fd0efe170838906f209b453687cd0e120ffc0aa83bf0fae2a7621785a2877f0b8453687090f9a0de41368389077e0a3c3d2494d929a1252546c26d102129b6170837904da0e2429f86ff1473055440840b1817202c44068224884f109c2c7832086f308d456142e186f20f3453687df05c228e2536c379079a08d41708a6d14ef22ac3934a6d879a29dc1368a8d14da1fb445786951016298e4518743031e298a536c26d128a29b2546c3b5079a2a343eb4a8384361bf253bc3cb076a0f343ad87530e9a1d7453684c50cea167c42f8747115e09940778a53143628862a087569437060c56742e185c20de2401c8c3088f23f429a85670ef20d9a170c3cb079a03c440182e0804b009415d42d58fba080e2a384c704050b163a682b9144a1d620dac80b0c5d033e067895e8243287c09082c505ae0b540da8291088e16124f7c7cd158a1f2a45dc9430fd212c43d2437984820de452348a3841e27ba417c10714ed182e305849882bf023c0af437984820de2101c467040605d424c43d387a61d4a344c50914210f4e3ac8a250e9902360468a9c86f32af411a8ac906f20dac1e9882f01de03c41c482350d12228c55748a9823a15f4192806091471d6c21784c9031e1d0c0c88183041e2ab4145860d102a18dc42f89a70b0e0af411288618a221dae0ca84968d130dac29f853d0f92063c3448191030619e40818a530156045408b853515490de611a8ac9046a03bc07883790f9a1f5c44e818f0e8606440c1820f0cd62ab4145835312be1834055814f0be621821bcc82f06f22ac21bdc53b0e890de63b5818f0322060c54180ef077e0de447488a286f3153433a867f10be202c145820f0c4e286c29d837b06f21d123b5c0ef01e208d40c78191030622a439d865104ae09843b587d914a615a408188c3022a094c21288ba915303bc29f87390cf2095c4af876886f3153423385830a2222a41bc829b0a7226ac2b38017084a141c51048a98a9a286c1c3894f006e0a72417c389046a) (ReplayFast.packedGroup 6 0x1e00f81b10116001c05f803e82b3056c0ac821901fb173451540bf82b60e8410e82910c1a184442f85cd115e0d6c2c2842906ba03b40738159008a02f411f87170e4a088438f403f829e0fc42b4857d09e2056c1d0821d068a0a444f2860d0c22185428b85cd0c9e1134214842f06ba08dc0768159008a08fc392870f0e3e1c5c00ec3bd0799001e0d8801f01160fcc1fd83ff0c6606e40ad83a1046e08fc00e860d0c2217cc42f85cd065a09dc2c1808912ea0e7c28a8005000d00760ad83a10522083410d869f0e1e1c343898719136607ec06080bf03020de438f80bd111216e42cd86950a9217642d5860501fa03b412681cd0b2e007401f86290e2e0d4c05583bd08c506e60ad83a1046e0b5414886110b9a03b40ad83a105aa0a4430885cd12ea184c2df860d10be20541f8814f0ad215f427883f307f60ffc11f832f0b0a0de411284430e2606e429546338362007c1ae808a884f23e411385c5017a1dfc3bb813f0f150cbe39586f3030207c40c68a1d0cbd0b5611f83ff07e2053c2b4857d04361bbc386818103e2063450e8628854b184430a85cd0c9e0b540764295843a0d144888290800f001c152408b811608fc10d890283930e8422789190c1a183c308885f0c6a17340e441cb805a00ac01785f88117056c1d082910c1a184430a885f0b9a193c1c1844f068a0e844ba808a83930e844ba835f12de0a541bc408b87422464045833d073d022e397818f0a8a1e1a00fc01f04d2099404583ff0a7e02460a781c90e11022e04581b1003e09a413682650a7e1d6c0a782330e4e083c04841c98ad22aaa048c569142603d40ad81c90122043e12f8293111e043a0e4c569016a024655587088117007c13482650a7e053c3a189530ad2284c46183e70f86109a00fc1c90a7e1c241ff81b1016a1b143c7815b0742007c12f81b70c1a183c30a885f0bba18d4327811306be2464189805106f1007e0e4853f0e120ffc0d880b50f7a056c1d0808b0d2a1a34349880b0b5618d43278291041a03b41af838301221dcc10d801e811714fc2c7874303921c241ff81b1016a1b143c7815b0742072c30886150b9a193c07689190706113c19e85830116260a0e5c70911aa053c2b48897155d07260d8858f0a7e1ef43c786c5010e1d0c027c21702b60e84148860d0c1e184430a885f0bea17343278919067a07241f884330afe053c278837904ae013a0e4c3a102b61854327833d1232183442f8383089e0d141cf4087854e0cbc3e1404f83d6079402780870396072431980ec8b9f257c4df45a7909e04c21cec551137506c61e087f9036209b42e741b18ff20f0437281b110da0e7436d823f13221b3c11b86d30c3611c644086e883630f044c887f9078206c411f86ce83631fe41e086e5043606cc0c7819103061b4433682370da622043748547098e080c23382bd03620a2c30686130c6e169c4d386db0c361b8a0d8c4670a8e095c12f814f0d9a15a442b810312960d4c12981ff0dc60a6c0d8842f08e11fe61e088908feb141c2be44338ad215ea1bcc58308661612161c37905851116062844486f312ac1bc433d87f60cf422744338866260a3dfc50b0af910b62168584891b0ac424683648e8f067c51b4047808e203235ec34d13b11a4640a82268d1f28a43e046078a0a181a30ec5950ebd12d629d870888f312d427d833f12f110c626f87e8878308f40904383886611e2048c15d05220244227432d865a0cac2c342c582fe062432f41b782aa097c1464121824206dc3f0853b04821f7a0dbc241036e048416283830e7a2a844ed83d0870704841c187dd0fbe06dc39082350eaa09b4162853d0fb60f0438183bf0c1a184440a885f1086089c2c28429017a1af439084c10aae0db43e8834b0c361aca1c1c1210e4208d417fc8810ea906de1208121148d06d62a48a0706ca0ac416589c3070604f44fd4137849e04dc129419b812623f439f4121848208d409081b514ee066c3ad87ed0fae09b44578695101606da105c15504c60a320dbc26d14c5066e568826d0a761b240cd87d8836b04840da82c505fe09b40db87270e3e10bc1c9861d0dde055446987110ad20e342d141b785fe04840da82c5036e1f5c30e870902aa09b441e885c836f0bfc1368121036a14f410587d30d7e066e2178393115e1a54349868f1016180c2ef8843044a23b4218837111d2155c0cd8491036e277a105c26d07821a441058747029e21a4306861110be210c45788e90faa1ebc3ce474787821a440aa8569031e230c1f88747085e0e4c2d147478faa1cec3d7820f04be1e742628986841709b4476883104151a4640489450e01187649584230a6a230a1e0c42310050bfe2b78121036a0d6411a875b0e1e1d4c3fa842f0a7a1d5c30e87c10e8e15a41e088c30c2a0fc417f864f10c918763ad868f108625da1e0c5690ade063c461872b153e0bfa090c3c114ee0f040da834b06d60b1411a8ad104da048436387ed0a821f941b282b10bfe183430bc8a30c8917fe40a885f044e17f64e98584824309b454b853b06c60d941f882a105621e9c1d384c511d22b0433a867f0cfa205442f880b0b82193c11381210449174640388a08b77228c4758774878306d41a582c5117e0f0439386ef02aa0d8c1b283f10a7a1c8c158864b0e2d0f060da82c5117e0d2c1b582350d22))))) (q (q (q (ReplayFast.packedGroup 6 0x15ec2bc832108120b54282801703da04da191c1e105ab14342748297902604da10ec21d0002045414b82558b120d64161820d04aa1e8c36182370e990b0e2c4818f0232053c10a8257083a29d447e857f0ace0a962838092823315a40e6811884ab0d642c4820d04aa053c0b582a5083a29d447e857f0ace141c00b800f0032086c2ed864284ab15a40e685790af60c8428184090d520952152c46d0e0d0a5e23f821d052e000408a85890a8a0a94161814f04b2095c382873f083a29d414d83e90ace22ca161c569039a15ec2bc83210e0a102412f88b30a0a1cfa152c21b04da00042c486a911be1c14306841d086629d440a885f029e14d44668585017a031421489390fa5088610a829b054a15ec1108578854b15942b3825485371064285857e82d7164c0b588d4852f1514147429584ca2b342b48a13049e15ec2bc832107ce13a43af428f846e1d5a106c20d0ffd0886282840904a9087600081150b1208dc10e822104820a2208cc5790af60c84281840904aa097c04940218c1a217c2c185150c1e130c08c802109fe18b2144c4710da5088614d83b90ffd08761208990839b107421941a78dde1c340d380c082d31a9c0e6856d020e102c08b816902650736379872b0302063432f81a7834e287402f818883631c1c0d88740822b08742a181cd0a8e088411b85450fce131c08a860d0c2218dc2f484670eba1ca430589cf057a1e9c30d8a6b0fb104563f3872904360a440a1814d022a16ec0c78744822b1c2c3f3818f0322060c3398103022a045c191806112da01d4039871a84ef205c145427386861712110c26d11e908762a182410dd90166382873f0302063402c862a8433027c2cb420d94e20ae20fdc91f092907362a181cb8e521fac44088f480b3004402c41c9808601241a341b9862e21bc4b941b1830221240c6864300b3040c0d38a1d022e017c02c81330ada06220d3c40b08360626147856b002d055e39487eb11021d72022c157008a24d20acc41b0239034e06980ff01550466492860d0c2617cc42f85bf04ba161429580fb024e0d0c19d898281d315344d740e5842e26f2071c18d030219aa070c2970915037e15f84a881bb062c56340c1818206140bf81890c4d0306386818d030218a205fc1570b6902de317860d0147205442f8a410802160a045c10302622874055805f0a6a0d54147400186b2000c00089ec80cf163c043404f8a7e1d6a00fc64f12d5000e1ac80010006150c11f82370cc6007a016c02d0b8d007e0018001046e007c394875d0a5e1f64027862311021e9c05187ea809f00042c6401f80020f0445a401d86a603541c040038002000a003c049098a0702001c54313361fb2000c3c10362000c0038001007a08fc390814d046e1d5400e873d04be083c144814d016a18442e688fb0c1a20543c187b1003e257405985c4803f007c4364001800e000c01e823f000100f613682370ea90006001800703620f0402782370eaa1c84107800110da0e8c3cf801f0522037c07286910bce22040e087dd096e186c3ed401f8f3e183430885e90d2202f407081bb032a067c47787dc80031d54390820f0e061aec3c187b10ade019c0a18157028e007c01e876d0002095c31783f108221094306860f0efa20542f9885f0c6a137413982f5049616141af85bd07be0aa4318403d8f621e0c390820f0eaa1c0c0338157028e007c44087dd0c02151c2b487550e421e0c3d8820308ce0af442b80af016e1f44062808b06ea00f431e86030b8902de263861b06a216843be40af884a1fd2045c0c506ea19bc07440678f061ec4148860d0c2220542e685e900ce010c01e85c480cf03ac0dd80bd018a06540cf87d10fba23bc4c0879e80af28bc148404f803a1cf200fc0b7015e038c06e880d0456224c0dd401d831e1802003c003151d00163c284388007007c0d8815b000e000c132826d04d2053c50980f5000a02d41ff8217021d00162b482370de6252c50d897c8007056c1d08003016a0ffc0db82a50039000e001814f046e056c1d08257051a185432789190c2217344ba860d10be160c13b832d0be6022419e804f000a05640d3823f0e1d00164c185b9000a1982027c3a102b6095c14686150c9e0cf410b86110b9a25d430785f5016e0d7414a844f00ae14840f5401d8c2a193c0ad81c8800708dc00e804f0742056c0e585e5047e15a410b82910c1a1844309861510be17342df864f065a03b40738919017a03040018067052a056402283f10e261bbc38f87170afa257c1de813f09e22b1c52581188007056c1d086110b9a039c06086150c9e0cf448c860d10be0cb43128815039615a40e483f10af6157c1cf829700061c4c4ca8905084d013e11f815b07421a943a4870f041e0564148860d0c2a217c3278919067a0de201fc32d0b89007611f8217007e0d741d0815b05221854327833d123218442e689750c1a217c14a838308961dcc214842f003a1c4c1bc401d90be22041cf877f0eee00743c5403f8742056c10b82910c2a193c19e89190c2217344ba860d10be0cb411f82370ad21d24379870f0586013c31187590ab215743a6803f0afa13c41ae870f0e920a4430a864f0c2616fc14a83830896260c21785250ea612dc30d8756807f0fc4400844b08d610bc30582c70ea5001e00f800704da08dc395818f12f9) (q (ReplayFast.packedGroup 6 0x3fe440875081f70f1c09040e78a960762018c4ad09461e82017c031005e123a06ac14d1082268414940578a7e015a061c4ed02fa11ba05cc93b137d015e02580570e4e062c44e40b5879a174421485371326161a058c1850fe502160c2874280ef01dc025875b0002002402b872706a20d643eb80c5010a1c2420e80b1029e233440a860d0fe6061c55740b18e1215a42be8185137e05fc081894b04a607fc4cf4085801203141c7826d01ce16b42e540778096015c037c2330e4d015e02b80090366036c025824480af14fc03780010096002410d83510ade036c1ac86c700ee153c042805701621c2420e85b30286058414881af0c1a184442f85e90b0a160c2148511016a26043d240b5858e0edc4d640b1809601bc03b808500ae053c2a780010012241c0b5860d0f4a217c16383b70b0a160c21485110cca0df429b822f0939015e0a7854f0f1e1b1c36280010012086c1a8856f01b60d643eb80570e1210742d9814302c20a440d7860d10be160c288889d08ce12741c1849480af00241c7821b029a241c12c80b500ae183430786110186217c2ee86350b9a16142c1814b086a0fcc4c1835f0626044a042c07700960d4405c83510ad201dc02586c700de00043eb80b104fe09f4041808501aa1c2420e81610afa22744178a0a81ab00241c783510f1e1b1410d814d016a0a4402b860d0c1e1844061885f0c6a17342c987a5113a063c26482ef05420fcc1af40b180960d442b480770a9e0d6450980b10a72119c557407780de0004025800904360d442b780db06b21fa403b814f06b6176c34a825910161c24148841d028616ca03bc3510ad2012c3f484ab00de000410d80770e1210742be84f112ad01de004821b029a18fa037c269029e01bc025835100ee14fc05cc56902a101de29f806f0a9e0d442b4835904ca284c058853908ce01da058c0a906ad01de025889c80df09a40a7826506a2284c07a8001009601bc29f83510ad2002410d87e90a2e12ac03b8709029a02c405a857d07e21064204810f05b6254c3a140b1843613c428485250e8619c412f880b108101de2b4841d11ee02bc47e82da80df012c29f889c80b703544af404f82be14aa004c53f009e074c02d8281001205641a8804b0002053c37586c70e12059c20e805d0c1a20542f9885f1482160c0ca8511023a045c07a824b049a095c0e2874302ca06041ba80ff03de081c041405d8fe6047408b818100be0dd408281f10d460b6a02dc00903a600041a8804b0a7e1bac3848021883a059c2b485810042093c2be882f00b601740bb899e809f074c025804e804315a42be811d022e008c0f88101050e22a2004c53f0012012c13d400980de053c12c804b03a61d6c3de878f0d8a056410d80770516183430788150be6217c2fa8a41119a09241258583032e118405284e101f6008405c880d0b3a002431885f1039e13fc0d040218096074c3ad806f029e056412c821b0516183442f85830be6092c07d80f5049213840e28815119a0294520807711021bac14080010a8a1f94322860d10be160c28885850852118405e8197032a183c31a81b30f7a1e3c36386c503c2008410f82f7040e0db40b1814101060214406895107e60aa41af406f8a7e012c037825f07cd01be02583e702b20c9c30688150096074c3ad835104f61e5444087e90436183c2fa85dd0ad20004058806f028a049409687d702a322742a684670f6e167a096c437019204b2092c815024a089a058c56902a201440d081e309e207142be825307e203d4088406f8f1e1d6c306885f065a2054058860d10be1b143c783f303c21fa4375823d0eb6183c31a881500de127c26184b70f4a1f9430d87d705de0a841af858506da089a177c8ad03d3282c084859e80df18442f4899d0fd21e3c36286eb0c1a217c196860f0bea091c1ac806f0be207a42c2839f085210d455787d707761534320859e83d30bbc27f805503a207a21f9c3f9080a0e7a193c53f064e097c02583e786b21d0c0c78aae864f0564025828b043614fc13dc727047a1baa0b4c1690de500ae193802a848725ac12141c9872a27fa015c02b039101de13d807682bf0c9c0af43d184b2248a1dcc03109210e8e1e589d6803b154400e43a1836622ea18fc41507a107f61678a54804b0c7c012417b83fa05ea1c1c4c90591074e11a81d283b3153c3f441d3809622420acc53f00961bac025826d046a1d6a02ec1d903b619ac02e82da81cf053405a80e680b7060436388f7049e252c0e981d70cd6058416d805b02b10de60d8877086eb047402d866a86bb096c23643558e3e22043a943519516012e11f804a828f139423740bf828e02fa08cc5410dcd04562a087048097012c000811502320d642c482410d9e0d440a7826906aa0f3c34e830b046e1c9438f870f13620d6a1aac58906a2053c161820d068e1c921a8c5690c4215e419084090a06258a1a3c5db067b085c197c18f0e19087626f8859105904664b8804b800204542c4821d079e1a7402588ff1202152c0c7832f023229d410a432f8b1215ec2bc83210812140c3af8019002e003c3618642809704540008589043a0f3c34e8a4b039a053c134832f04b2095c110841d14ea15fc2b2856709e2086c4ab874105360c6402580170c850cbe0008589079e1a742a2846d0fc507362c48569039a) (ReplayFast.packedGroup 6 0x1f8402e826510ed07263ec8a250f4d050611f801f00ae1f3c1e286cb01f2008439482370eba09b40e4834b0a9222043f584670ffe050442d814f0e16039613d80e483931d7439487a705921f6411482030fd5049609280de803f08fc00f404784da111200fc04704fa03e40108273003e053c11b81c9039e27f205bc2690eaa1c8405b873c8393096c0e48959051d073e4ac82ca803f007c1a5854913fa0b2c23385390ad615b43bc8364803f08dc4ac817d01b6007c1bb8281050e22bc34a860311f20f4a00fc17d003e09b4138826f0e1e1d343a486a50ea61d543ac804902b6073a154c34b036905f60be879f02fa0e543ce4273808e09f407c827300410a3e12d82690502262c2f0860d085e20543a988ed0fa90a26390871f02b610bc347427387660b2411b82030712036c1398377046e09cc1d98281051210bc45785e10d2a098430188f9156d0a261d98237050f0d543ea42818f3e1f443aa82290fb909ce1c483b3003e0b24136827104de1c3c3a687490d4a1d4c3aa804902b6073c101875883a715b43bc41cf885e0afc25881d3039e0e4419c83410a2507ee1e2834b138628044db4141869614e42b5812508a2133a02ec467098e152c02e40df8696238435687b2808f08fc13e80f90042011c0a7823704b609a406f870f068e1c942a384c708ce028c306827281cb183448340df84b609a406f821b051618442f489cf01ca1d3206fc25b04d20f14165835d0eb2086c46f860d102a233447c80bd0282261443a404784fa03e40108237008e0984131816901be06c4440832e81bf0f142a384c708ce063c378885b06960b24305404781be151c2638467031e07ec386870f042e09b402341fb878a151c26387ff0436119c140828b0c2211dc40285e90092130c28881fa8503086c136874d0092130c14086f3029a2732140c85b069e286a06fc0df0e4a1c3c28b826d0b061a544058273867a237a06fc0df04e6063c3a0427391022ada06fc21b09fa037c3d187b90f161d64261826d11be18343088613102a17a42df899904e614aa06fc4fd04360b2c44084ab0a2e21c43a685250852199c4e1881d01be0d5213ec0f9047e08dc0d4824d80ae1d441268261031e1ce2126c21b0d8603943e541ff80ae1d420d4c0570e3905ae1a7831a803f0c5c3d8869302b6007a07cc1ff049a008406d80f902d607fc11b81a9057a1d7413687a704fa07c43f0427d8f4e008413683b30696216c385821b029a0a4430885e9139d09ee42f88150bfa23320b5c1ff02d6093611f872882d707fc3d380210fb203e402482370eba09340b587e0849b1e9c3ec80c504da01241cc83c5043603ac0a1814d0e16105c08e80fd804a0da2075c0fd01d5090625e828b008a183430888150bd226642e2422f841e27320ffc541048203e411787a10042036c11b8757147606a415e81ff03e21f6a0ffc02106960ecc360885b0e0a098c0ff8840845f03e41178241847e1c8a117c7d30f420084024822f04b60984131814f00b20902117c7a1004201243e9822f04831f6c0b5828e845f1e8401080490fa60e641e2822f0e0a105c1b48025046e1d5c51d80c513ea050c08e422f829a08dc3ab8a3b018a27d2103c5a911f107fe2ff860c83e3086c4ca890b105104b64628181031a04b400d41ef8e761c040c0812d1459076639d87010302216c1a78a2c83a710ac1fa8638839f11342db82d883931c8438f870f035b09b4062884683530ecc2a484d6832f10bc2f0417d87520e643e8416b84da03140e4416580ae1f2a0b1c407082505862b4896682bf0adc1b4415987ae0b2a0a8c0270531052e02b87cc828b09bc0d4414184361f540728752824b14d42b5856d01f71de41b040e584da119c2638547008f237c306881510be04942c140418082011a02ec3310359008602b80e50f9a1bac11a823d107203ec3ad83c100421f9402e87ed0d7a1054505878d0af90176363848d0f4a130c1e0826d0ade162c02e87090c2e059c20b89690c1901762b7858b043609b413188df0c1a183c309885f0d0a16fc2c2842900ba13f4322405d8ae214ac1f8833708b500863ad83c104da12dc2a087ed082a16bc1b482a101c61d0c27d811908e61c2432c81670042202c02e4119896e13ec1df881f08e5039612086e101ca09040a086e502321bb411f86cf046e051414485470406119c3ff8039091a0b241a58a070aea14e2072c2410dce050437281190dda08fc36782370512051435e80e50d9a108c1b1878d06d222dc1a7857d063a009c49f866d0576044e271817505c5039612081190dda050437281450d7a08dc11f86cf0512151c10d86d304da055414880e50da206040898363083e26ac49f4113869e044a072c60f0caa12dc27d80e5104e11ca0a2c241046e08fc36782890a8e086c369826d0712157c2b083b307921b8c36d82c9085e21dc4f481550a221b3424984230a6615ea072c6130b7e18442f484b70436043c07281bd0db614440ca82e28283090408c86ed078a162420a857b0afe14d42e9831d06c104b60458421081e062208cc237048208fc3678119028204b42338288828309840c786d0825b1b4c136821b11be0a2430688050a8e131c40a81258a22253208cc2410231044e0c6866c821f13ec30786110c2619542f485bf08e60704169852a820b1b0c10d84f90ead))) (q (ReplayFast.packedGroup 6 0x1e9439384bd0042012416487d709b6086c10e87e900fe18bc14880f90e8501fe306861110be17a42c18861037d016e0028569003e011420a87e50f4a1c9c25e802100920b243eb857d040a136c278821b00b61fa424b8195037e01fc2f387610eb501fe3f480e7092614dc02ec3670d16193202dc82d0a2e280a022c14b003f08fc02d809b000a017402b871d07660d2c350801f004222fc02282370dde053c072870e80bb016c2a4809b000a01741d98021003e22fc03f8045029e08dc4fe82cb098e119c0c780b7042a262c3068611014617a44e7874c80ff0ecc2c48415014215ea02ec021000a026c07d801f00ba015c3e3821b09860cfc0f8815b00fe0af428b82b90f9503ee2c4820d04aa08dc066c0ff0f95026e04d805b00ae03ec38e409b8042016c00f809b019a03ee1d9834b15650336524805d0092015c10d87c702b6243a04dc05b000a00840e6814f046e21e402b85890882292402e87510136096412b86ff0ac61ce453a83e90536263a04dc21b0092203c46f405d80ae1e6a02dc01f000a008402d805d029e026c066871f0e2e0e643908a4f02b6151c0e340cd80961c7411b80fd021d028629a85650ace03ea04dc09b0142050404d82c9046e080c06681ba814305f4050847c8137095416481c9046e03f4101809b0e9a22043d1409b824a086c0a6809a83930b2415c82c308da1f2a02ec05d0e2e1c7c1cc81c90e42056c222870f0a96071e38f8721085e1c5c1648a4f13d6131c2338493038e191a0e4c04b0e3a15a441a41c790be2a8a0ddc3d30ea901762b4805d03761e743cf823704362a143a641bb80ba0b2411b8203050203341e9405d8b1220d412a857b064215e420485030d05016e00f80050042016c02e814e81bf23443e0405d80ba037c38b81418f3a086c0a0879f13aa1f020a0c23701fa1d341e886fa81bf037c0be828901be012452482370436243c0e0815b0bce1f442d6875481bf017407e823700b6037c08741258e021bcc1148706821f1c7c377870f11aa03143068815119903f61e28a750a6a216a06fca49009208dc07e83990e02053406f40fd949201242c4821b070a026c0a687010e0a1bdc11086f3018a090204dc415078a1624148860d10be1614214845f08b6238c18a809b0691017623e805d02fa0282075c04b0f8d0286025871d01421f1202ec5890882016c2b780db00961c743e487c51492086c02e86ff0ac629d42d9857f0aca159c0a186830522142c087873880bb086c1e888d680b715a402d8835046e017407587170f3a1e7c076c21b150903ae2b4805b106a08dc02e817d01d621f419085790af6103416a850501da0c7a075c56900b620d411b805d02fa03b43908a5b0fa2012406280eb02861e44211811d0abe03f2076c1fd01da111438f40ed82b6012406fc21b121d03360be8a4f050222040ad8aa710ed01760be870f0e9a1d4c02e875480b708dc025871d0f8a1d443cd8399018a012402d80a18f8e01760ad894880b71c742b48a750dfe053410d80ea808b0d2c1d985490ad2215c23382cb0552105406f401f80420014134814f047e036c00f826d04ca08dc50980450d4e213c2c4855f119e015c359834b0ea1011613682370529007e164856904da099411b8295049e16242ac855d02f600f41e98499092e13b4100401d8042262c14687df029a1c241d7885a800b007c00281410316008406d8244800b05040c58141003e19140e4805d06960dac00f87ed00b6053c12d82690f4a0084393804904461ef4362820f11d618342f9885f003a1c242c2824b04920f7c1878127038e00141c483a910b61f7a002c9f5008a056c002401d803e1fb402d814f0e4e23ac306885f0392017412d82690446050405083890b0a10a400e859e80bb007c02d814f0f4a0084393804902820b243228269041e06ec475405b803e1c9c02e81c90282007c3228021003e1e940a087ed04fa09cc2a881250fbe0ea411180a10e12016c2cf40a18042053400f87ed1146185432786110b9a183c342860d10be0d2c1b587a500921b1c3de878f13ea03b405e80a10b0a10a409586b3019a0ebc2e487df08060b9411d857084fb09843224273803e0504322801f0f4a008416480490fda083c45181bb8c1a184442f85e90b0614440dd423b8a0213dc31841bb838206ec24f876b0741017600f872703920504137827104ca007c3d280210092088c3f687bd01b6063c3a1820f00ba09843ef815b0752281449a86110c2a17342f4864f0906028411d836b0aa20d2c01688c1143e0e841f883d7126d08ee3d28a270fad017600f814104ca063c3a187ed00ba09cc11d8708824b0d2c092816302b315ac3564125875e0d2c4f08159024909ce20b88f70b3e285c4a5856b0ef108ee107801f0f4a213401041c9803e052a0a0c01f14c903e60a1814d0e12105c071811d069e017a02ec26104c61d0c384895300b9017e012836680bb23dc16d841b00be2874071401f804203e400f8141039201720e7c04b0f9d072626a81c90a92073a0e4c7a70fc20ea43ec823b008e1d7202ec01f028203e4394805d0a92072426381cf80960c043e741c980961f3c1d982a880bb008400f81410fc203e43ec805d029e26cc47a405d8fc21f6421782c90f4e01241d4815b03921fac2a384c708ce12640ca805d0eba09b406285f880bb) (q (ReplayFast.packedGroup 6 0x196c10282e2810f281444c81e4810b1c8438f886b0e1d01fe0108003008a0f2411b801f003a01fc21186bd06d21e34156857d00ee056c04580ac80ff01fc0108003008a0b340438237003e1e44042809b015b02b410d88811052205c3ea40ad8ea6272c3ac409b800601141e4801d004209941368acd07fa012c35386f3049e0d3c12f872b03aa075c14e8a3f0dbd02163e8803d14b617543aa407f8042000c02282cd010e0f2411b801f003a021421186bd06d21e34156857d00ee056c03f808b84ca09b430e8acc810f0f2405840858f22292c03f826d04e209bc51d803d0ea61a943a487590de60e54217821b0a2e21042f186130c2a16fc32784f3048501fe146860d10be01fc3e888170ea901fe03f87d5035a1d6203fc8d906a901de17f87dc8097007c00e800300420994136803d159a0ff414a824f0ab2030c42b4045846e007c001804b077a00840d48057008a1f1c3a884cd04da086c414860d102a217c05a404b804206a400f80eb046e012c3e2875104da03b202cc83d1051007e00e8003079e162434e807f079e10543c68834803b007c3948003003a016411b875d04da012c3e789fd057a0b1c04387eb094a1f9a02cc01f0006007402b87cf010a072a00fc0770006007400f808700b2096c1308263029e000c1a583bd022a1eec4eb8a07081e150439f8181031218aa043c58d06150166001801d00ee08dc00f89fd058e021c02c8a58810f000c00e83bd00ee08dc010801f069615243dd8a07081e295c0ad8087051a17843068429102a0e0405e8541044e1d5a043c003004209941368acd07fa1d7c29c84ed049d01660108791010e1bcc383826d00b1021e2a087db14761f8c3ab89170415007e001801d077a01dc11b85490042036c00f825b04c6053c03f84cd058e021c04585370a6a0d4c24c813f01ae05ec09d824e81170b1c450837d109e04f44fd8130810f012c37f407f846e012c066871c80ef000c00e83bd00fe096c1308263029e01dc1a5885b0dde08dc0b48881010a06c203fc003003a007c03f8085899a0b1c0fd407f8006007400f807f046e021203fc3bd0a920d2c36c848c80b31e24441401f80ae000c00e871d003e1f2c11b861b14dd007e36188d6803b000c03f8059003a163440c401d800601fc1e48059046e00841668087003e02c400e40878fc21ca43ec87eb0eba0e540cf826d018a16a4115401f8042036c12d826104c6053c0f7801f04da03140438395040d021e0968702803f036c3aa872b0de6056c1ca842f0302063432f808b07e2285424d401d8042007400f87e0803b00842a0801d0fb50166001807f079208dc0438547099a0164233860b0072123202cc00300fe0f2405680590e52096c13082630136053a02cc0ad0006021c2668547004208dc03f83c900b21f643ae821b04da205c1488143029a1c2c20b885b022e22dc493834d0c160b7409c845c80b3096c1308263029e150402c40ad846e293401080ad0fb21d7410d826d04ed02b610d8021144209b42a088df102e1f4a043c003046e01fc1e482cd015a021c058c4d305620b9c019848c815b055c010825b04c2098c0a7816906f2076413680c513f2026e37781a7082e02461a68362810f055c042ca590e62041452e407f839e01de11b804b0e3a0934537404580ae0332016c05b029d007e3ec81ad0eb9007651d81970fa5001602b87388007007c016800303161f92001c01f005a0214002814f003e00b402282330eb609b4001834b00ee1f7c3d2825700fe0072002c045005a01dc0028003003e15bc01080db0122021c042409184660d6438482830b4e173a043c01f005a08cc3ad826d0f4a01dc05887de805b007c03b87df0042000c1b587a50f7a1e3c00280db0e4e01140438091029e09a40238259005a1912023c3590ade011a048c34b0ad2230c1bf81590aa20912043c003008a0d2c1ac801f0f4a0084393804900ee1f7c0ad80050ade036c3f284bd01221d0c04d814f04d202b43848283010e230c49b85650ae600940718245023a243c069816f0412244a056c021000a007c0018077008a1f7c0ad87270f4a012425e80910e86026c0a7826906960ea412c88d513ea183405e85f310c6038a04dc5691186181c1bf4091845e026c12b825f04ca0242016c1b70c1a17cc05b86110b9a205430a83a902b6012410789890166054c49a80ad05ea00b205bc0f704b900b64bd802c816306dc03fc6130b7e11e203bc01f0006001402b88790f99016e13480de808f0a0c401400380b6007c322801f0006053c13487d70f4a008412b82170516183430885e900ee16b40234077939e1c9a023c2330eb5000e02d801f0f4a00843eb8399000a15bc2b480770fbe000c0ad842f0f9a230c1f8837f0506112c329880b008e06dc32240478042056c217844b0ca6202c13289530e86097c149820f008e1c9a03bc01f000a15a402d80770f9a10540b081e90af9016e02d801f0f4a00843eb839900fe1f7c023c0210466011c3ad407f80fe053c134805b003e1f5c01082330eb623e440a860d016101fe002805b003e008403b87cd082a06143a1821700fe050c0a680b90e1101fe00f87d7004208cc442875a80b7007c3d280210fae0e6402d87df085e01fa04dc20f121d01fe010815b003e1c9c3d289eb13a2194a02dc05b029e09a400f80450fca) (ReplayFast.packedGroup 6 0xe7207dc441003a1fa400087cb084603e64018a5e81ef00743f482e114bd03b61d5839b075a1f743ea87370f45021e08180868143028437440eb85660ab43b340e78a7a1cfa072c2170aae19dc29540e386120064007801705320a741b040df8d7a0d8c29883f681af09d413d40c98ad6074a050c01f017203241c486990a7614f437686e7082a119c05080d3091a1ada069c54d0f31032600f88a70172032400f855501a6119c26488cb0a0e140c2c785d3016a15ea069c8c7003d032606686ed019202e400f85551006231a064c6e50192033629d801e81930fc405c86db0dda108c36681550c96007a05cc0570dc102de13c824b024e161205ac40d12a900762aa801c8167055412f8292816311642c740ad85f60c1c28640ab8ad604da04dc41506c1025e1b9837101920ee2045c191011501fe05788fd00fe2722048c0491529022e0c1829c80df1be43eb806f0dd5022619d8343073d021e02d813280ff0d341fb407787620b2a037c3950fbd019e119871080b7046c04b811680b3086c260885480ab08cc350404b824604a2023c4eb138100fe008800b0cd900f602b802d8f9200ae29e801e80432a5c00fc01d005a1f94322801f0006007401687e500561d6c136802106b2012c2b7803d081a0dfc20a84230506282c23488dd0f22097c4658727051a132430887e90bd21d1a01ec01f0006007401687e500960cd43eb803f007a1f7a01fc01d00561d6c1368833004100f61e180770fee15f41a68a0a805b0074025801f007a107c1bf8415066600b44e38742805b007c001801d004200ac3ad826d009600f420a87df10661f5c1d883591346108c3c8856f05060fc412f81b70c1a183c30888150bba17a401687e911ce1c9c01f811101ea26fc40380aa807f0074001801f06b200ac3ad802104da012c20a87df10661f5c1d8856f050606dc3068815005a1fa43de878f00a2014c1128227034a068c490403d8096007c00e8003004200ac3ad826d007a1f7c41987d7076227841568333118500f600f8003003a0f0c015802101b600fc023870904be00f43a1404790b609141a789be807f012c00f8003003a01dc2be83c300561d6c136802106b200fc3a185050a160b6c1a6885b0e120534146860d102a217c2d6802d086100fe00f8003003a0f0c015875b04da00841ac821711be183430988150b7e12843f485ad005b1f5c4d185d0805700740158645003a0084001804b003e00ac01f87df02b60d64023823304be1c9c10782930c2a193c01683f1083e0dfc02283330fae268c2a886ac805b007401080030096007c015803f0fbe0cd446187d70ad200b201fc41507860162015c04b003a00ac384803f00aa019c3a14055803a00ac384803f0fbe012c00f8003004229f40a7825700b624b43eb403f80060074025801f00ee0f0c2b7835900560a0c38487e510b608cc2be8927116e14c41a7872709e20a8415682b301c619ac25b84730a1a1d0c0ba865709c619a453987e914ce26a2015c01d0fca00ac01f4045872a211201fc04b003e00742c7803f0e860a9c20f837f066628c201fc01d0fbe00fc11187bd0d8a1e3c010825f09f608cc29187270c1a183c3088613096e217c2fa85e90b7e068404381eb037a13cc2928a7303f205cc02a82a3028a1612015c01d005600fe10d806e80570074001804b003e01dc1e1841500561d0c2be85050a16024416d402b8042053400e87e5007e0a4430785f50006012c00f807707861054022802b029d01163f284fb04be078408682330e4e04640f282a1038a0d841a682968057097c010814d007e0a44306885f00060074025801f00ee0f0c20a844106b21b1c044835b0b0616143f480e70a2210a445b8539008a0d3c21b802b13521b7c34040778786105429a88db0665011602287d6805713ec0a6828d0c2616fc24f84d10a561c9c08c89cd061a00aa01fc01f00960074010826504d200fc119814f0e861c9c2b4825f042e13ec420824f0c1e07142fa81e48097008400e8003003e012c045818b0e4e1fb413e807f0fbe063c3a1820f00ee2812045c01f009600743f6827d004201fc3ef800307621f5c21785e1003e000c02582b1003a0994134814f031e1d0c04587090b3e0d3c24d83668117007403f87df003e000c1d887d7085e0e2402587ed04fa00840ad840303e60fb43244085830a091203fc01d0096000c00f83c30d8e123203bc60f0d0a13f42b883f100b31fdc1a7859e8097007453240459346251a01fc003078600741328269029e254c0b1803d86c60d3c071401f8296007611f8003003e01141e4803d069608dc4fe82bd058e0074387826d036a1c9439189dd13e10076001803d003e01144fe82c707920d2c0da8021003e00740228003079200f445f8791046e27f416380770696012c525821b10521834308881510be279c2f4878b007e1d6201ec003008a007c00e8021046e021403f803d0116016441987af04362a1410d88290c2217a4306885f102a1f4c3bf821b02b612dc01fc999007e010c487405980421d4c10d8058811700840018045079208dc00f808500fe00f400e87d114b61d5440b829102861e4421188b706c6047435e83690f1a0d3c01182ad0afa006c089877c807b011400f801d00060084132826d007a2b341fe824f02f6022c51f846b09d60b8a045c3c9116e)))) (q (q (ReplayFast.packedGroup 6 0x159c2b2850700ae1a0a007c5650ace1de429a81ad0aca159c3bc800f002e0064022400f8ace159429a800f035b107c1b340a3802e00640078044810301c401b88ca80db031c040406b82d20d8a034c21b1479000e01582f300d201b417582f100d626940518797000612fc0dc821b042e1c640c387348147007c02b87a90146049c29e87b481470cac194838907960ec40a386dd0f5a169405141ab829615ea03fc42300fd04c60a381308277051c09d41a787961b7a0d2c14b0ac5068e22083d8834311041ea416f888205ba0cfc4410879000622e8000832f117c000418988ca00020bec43b000105ee204800082e7115c000416d880e00020b4c3af0001059e22c800082cb11540004163883200020acc4170001055e0b3800082a71074000415188a600020a7c3c70001052e20a8000828f0f0c00041458a06232a0a0c50701fd04ee29a85650261028e1d5815b12d5026e13a80a280b7016c04d81168003000400e853b0fbd04861e5812680df00dc29c4001803e000429e897e800304ec39085550fc214f43ed812100021b943e381410eda095c13488eb0c1a18442f9885f1086160c2888145063e04fc3cf833500de01620a2c2690aca140c23484ef038a09220a0c0010f8e14f43ed85550fc215a446187ab063d04fe26288f28277062c54d413984be2472099c3b101f504c618f8362825b01e429c412b82561612043c31d06d1002e00580868117002c04540eb801603aa06bc00b01ad04a60058150824f002c246412580162862091c00b0d0d03b6005829c81a7002c359409b801604ca041c00b010502061d8837c808b002c009866d05f20c0c18283c101a603b2009c00b05f20c0c18280db019a19cc00e82db0136004c2aa8123024a02041f880448103002c02b86810cf1011600580570cf219f4327867f1016036c14e829f05f20c0c182831f0102056c02288d504be1944176862710ae154404241258016048c02b86790cfa193c33f880b053a0a7c17c8303060a0494340831f0102056c4c5804511aa09b432882ed0cbe154442b41258016015c33c83f10d01048e29d867281a711041e3831f01c5004e2ab853d002618aa04dc00b0cda0a6414e8389074a1c5404d867881871214061407781a601da051c0a300ed03a60748076823312140a3411590a601da089c60900ed043e3d78076820b256c03b40ff855e01da07ec8f100ed03ee450807681f306bc03b40c7858e01da048c1ab00ed02262a6807680f7132c03b40798a9e01da038c4c900ed015624e80768083125c03b403f892a01da01cc48508dd00de2338076806b12141664033890a1362014c4850595006e24285528017002c00f401182b60112005c07b00f201c401980350a7614fc365887f003600442ab8389001600a40798423082a05b2008c53d0d820044009c4c101b9002e009803f00e201ec03c853f10fe14ec365853d0d82002c00887150e960eb439b86ae80530e24038807b00f214fc43f853d0d82037c45c86b9072e1aba00dc67510be205429e86c1003609b42c18585044e0894288802909be01da014c12b0cfa170433a885f003600e401b86ab0d6200a44a789f70996132435c849f0d421abc21a80c706da0dbc020808905b1006e353801b00aa153c03b823504661a8454886a700aa153c03b854b0d8e12bc2a88013001600443a5855680ab006c12386a700f601e401b8035050a08c200dc6a700f601e4038893d0036007c07c8055006a007c2aa807b00f201c401c805710fe21d41a583af070e10f41f08a7a80ab00d401b80130022002c118801f04ca08d401f874b012218ec0a6881100a90246038807b00f20334365805710fe15a400f84230a7a01fc360401b8d4e08b4353807900e201ec49e801b0aa21ae42a586c701f60e6c2a780770a5a14c403d807900e2015c43f82330d4212bc2ab867d0b8203f420b885b07860d9c35782a1012103f625785570cf616fc33f880b00f2004c00580110c76094441f884104c61b2c425857c81f708d434c401b80360f0434c401b8d4e152c363807900e201ec49e80f90026002c008801b02b6154435c854b0d8e0e4c2a7807704661a8425785570cfa193c02283f114f503e629d86ca81db015c33c40df86960ed41b1407782ca03b407d87eb01f2196c00e87e900ee141c52f407781f61fac07680f90cb603f400e80770e9e0d3432d85691392037c28640fd81f61fac00e87e90a06297a07cc01d0fd203e40c58a5e81f303ec3f58415003a01dc1e0824481bf021406f88e5031a0f2c15d40ed803e1dc407c87dd02ca14ec3f5853d0fc603fc37480ed01fa155c260818b0e4903fe20a83c70b5e057c0c1864281fb19fc4058675102a01dc3ac853b0fd6099c47c89070faa1c1c1d788be81f301dc3ac877104ce03e412c88690a7e18343e588150be6089c05e853d04961f8c07a883b05c103e622080f900021f2a07cc7070a761fac21184410aaa03e207bc3ab12ed01de00e87e9152603f402b87cb01ee03fc1198725069e00743f480770fba10540c783630e820f0c10787a3128617aa07fc01d14c103f611a86e881f7007429d87e880ef00743f48a93088200741e086e902b600043e582330e4a03dc07d870700ee1f544f187710ad203f41c6804481fb00743f486531016294429e8741031e1f8a03bc9c500ee) (q (ReplayFast.packedGroup 6 0x51c0a58a2281df052c2be40e78982007a06cc34d0fed034e1a580aa819305a441140c78e1e08f436940c3829205740d740ab82d2035a049c00f02a6259a03fc569001e1dba035c0c91135017e04480aa800b007c002837a80370d2c0354011828e0512002c0570e7200143968569037e00442be81a3021206e2008c05f0da2006c008801f0aaa0fc4206814b083e15dc0ad80930c961ccc46e824480bf00143968569003e017c3788183037205841a7815513920fc432581210e65006e002872d0ad215e400f801b0346039a00dc0050e5a15a44524005803e091c00d82150a7600143a2401b80221cac00f801b0a7a1cfc133860d102a089c05e85f30a7e092c39c80f5107606e200dc01f06f60044395801b15021bc4002c0050022007c2aa805f037e062c122405f8846030a00dc01b0296001200dc05f0a6a015c2b28739003604c4399405f803e015c39c805f0afa1ccc0a3853d0e7e05140d1405f803623f40df40418a6a04ec007805e8037007c073801b003e0dec00f80c70da20044395855501de03ec2ad86750ec201fc39d401b803e1de41bd81190a5a031c36882cf0022007c2aa80fb0cea19ec40a85bf01b21cb42be84f108f60814020834d059e006c464816902fa0fbc42780d28083004439580890e760b2406285d70081036606386d101f619d442f80110e5609d406c873b09be022208cc34d019a1d14007853908ea15f207dc1c3003d0366008872b003e23e440a86750385031e00f837b018700ac39f80c306ce0d3c0dc40c380561cfc00f80df0e76004439582b5033602340bd40ab86960ec4063407f82d22782024c0d9026a01f44984011803e0dec00f8011001e039a008c0570e72007c00880e700730d3c045401180ae1ce407d8733003e00e403c8551095a1cec1cb82bf046a1b44479867d0b82193c119870d00920b5c150836707e200440a54039807208d4368403980ae1ce429c801f01f61ccc1d681c7095a155c33f880b007201fc35686f111aa1cb40dc89c90212107c049403982f2030c00f80fb0e660eb425685570cfe202c02b8739023200e4183857d08461bc446a872d015608cc40941c7803e01bc07340fb803e03ec0c180e681f7015c39c823501f608cc38686d1038e005400f84c10436155c33f880b1052072413485690e5900560a5814706c600541b441c98436007c2aa8a050ab620a42bd887b0af20c84132840d042a165404941c7803e0e241d5839b029622f439d41b9830626d207dc0cd0e89031e06380fb0372208a0dfc0e7003d06e609e819e8347140c15241a182d202fa0cac5070a06005a0b0c14f012e052c094836881f3015c3e240ed8a7a1e82000c43f000100f61a780ec802b0d3c15980ec8013002436688090ec219d2004c009047a1bba004c8090cfe202c3b2808d01f21bc447586f50ad20584004801502ee060c09b803d02f7053c35e41618322009c01e814f02960da2004c0db008a025c00440f98302063c0c6803d008a025e0a7814b0b5d023e066870a8013002437f408d84da10bc1c9883312ca191c33386750a76155c24f88af0d2a1a4c30185df044a0dc40ca84c1057a122404b808f011a0fc429e80f9008214440bd800f0afa13c41a28526812f20cc4b28675072614ec29e8557098203e40b0883312ca19d41c9853b115e1a543018225032a155c260842f0d26177c1b882bd091203e424f80410c8e155422482d1012e07d428f856509c600620b0c3f102c205ee391823d0dcd05862aa8105801e03f62ad857a81f31ca411e86ec811f168c0478448811b10bc04640cf83722632059c68902c2156c0a54047801a0d8c1b38147057500b6016804709e200f40828738808f00b400f8047094e00f439c80b30ea208d4370853b0f9e003c2bd83210af2140c0e486831236033c37f40b3803e22c400f802d141e011c253803d0e721ad43bd800f0af60c842bc850303921a0c1ed80cf0dfe097c059891b02aa184c37085bf047a146438e826b1035011e00f88b1008e03f40b180f8820b13f40e587ce81f300f407e817b01f21a0a07ec03d01df003c2bd4047803e22c407e801f01de1c74260802d0e72084c023803d001e15ec1908683019e1bfc2aa825f039a261c3e281bf0f3503f601e80cd0f9e03e600782fc81df062c01e40cf882215ea023c03d008e062c38e4047803e00f401684c10e72084c1c480370aaa155c33f880b019e1d4411a86e1034606840e3882900e203f4082876904ca03e40238a69049d033e10984c10712155c33f880b01661bfc42181b30aaa088c3f887690322091407781830cf2033c52987c504ca16c20e6c38b1229072e0078578839305ec0b18682838f095c3c0402d803e22c40168579001e265a016c0cd0f9e142401641bf8112031c1f1409180f202420dac39b0f89041e27f81b480b715b4083805a835305ec0b180a2828b0d340b687f681ff0ac40a288e5002d01b6044834b00d902fe45b80768033156c2bc400f801e15a405f8019031e015c3b4890d0e7102fe0c581a8803315942b380a3031e006407f800f0ad214d400f80570ed21e6c39c826900d2095c4758059017218341c483970f8a08d406b87508007000c05f41bb800620320dcc0030b3106d600186188363000c2de41af800616d208ac0030b3502460488114835b084c51e4019801e) (ReplayFast.packedGroup 6 0x17c0a5803b005a037c0d388b7055a03ac0198035802a04ec07784e302ea015416f803e8067085c136801f0aaa00cc01a809305220a2c0a1825f034a018404a809905d1024e136809d003d017e136801900160f2c35e801f011a024c06f805f010606dc04ec60d102a14f4476872281272a6400f401980160f2c35e801f0aaa05e408c81af002a011420f80170aca057400c4091804a0692006c00d02d50006000875680db0ec4036408780de0da2036c13300da04f435e819e810b0434085400982360022041c423001101ee081800880c70074042405b84be0352029c4471391011e1a78046809f02ec087404d807a0d8a025c3ad033900ee0a78368805b14c41b140279282013a011c41f0325002e02b8003803e14ec001871d0056062c3e44003803e155444f87cf000606440c18044800702cc3e780030ed200b400f85550ab6002c004800d036615a40c28109032a15f40d4816302a205cc0b2846900c6097c04f821b00061da43e780e7003e008c05380a910ae009c11a8551016a03e41cd8850804f086c073801f036615543a8824511be03cc308803b0555008e12f85690ef6284c1298265038a076c1df860f0c2217d42f481e3038206f4028805300760274041811f04fe06ec3a8400b801a15a405980af0206054c0c64003803e000c12b82590012155401687cf0096227a001c01f0aaa00b42ad801f04d2000c050800b00b2086c145860d102a17cc42f87fb016e092c1ef823503fe2334052836d0195002e38e823d0141000e3e7801f0aaa091c001871d113e09a40058695101623541458009042e024a005c2690b060d6c288818700f600dc048821703fe0a2c30688150136233404480c480071da41348555005a039c00188730c1a184442f88430ff6160c47985570852144444f84770712056428b807101d1000e3e787690aaa00b412c82570012156c049899680031554107800b0002008c001876f11021bf4133860d00b2205442f889f044e052c01387d303420d2c09d80aa804f0db44454003801600040118223036615a451d81a300b2052c0778389000602b404383228003002c12f800900ae0002011c0e7041e008c11180270cfe202c51d828a804f1dbc005807f036623a429f85570f421f241c4839307561f4c373834b117e037c1d1840d026a063c0bb81368047220437e82670c1a184440a8843044e23a429f80bd01ce1e843e48557072604cc3e9400b8a761f9a001c0e706b2088c1078a3b00061834308881510be210c2ab8585044e006c1b687d28007237c000c7c90846095c3b7807f106e10cc02d84f1003e1554005811d022e24ec0268023064a040431588b300c205c40bf84dd0b2a02643918265000622fc2ad80008007130410b86bf071220442ab867f0bee17b40f381bd03ee07442f780030186053c373400b8846007c2aa88370866002c01380b10191009e0a1801f0252009c18e817f02ee0aec39180fb125a09943e9881107360e4c0ab86e6836b16b433a41af81ca0d8a0b6c34d029e05b41b141a5823a0022096c34d0ace04b20cec19d0a761e9a0cec3ab110e036c35b8389029622f20acc3a5036903163e280c50ea104e60a6813881770d2c1d88a32811f055c004406f82b20022025c55b0125002600e8709037202cc02586f30012062c44086ee809708cc377820f0012007438484af101219fc2f685ab101601bc02b86f70d36060c0c881bd0c7606740cc809f046a1b341d58043105226642cb8591022a170c05d804a80df023c0048057003a1c2400781a5094e085c28b88090cf616fc49785248013007438481c3037e1bd40d7870b0ad2071c004818b0371002602b86ff039204d401e803700de04b400486f28393007438481910371071e00e8709030606e20dfc01d0e12202433f880b04ae1fc40df86f304661bba0e1c0b30e0a007429e8708837f086c00e87090bf62022099c34b026506e629e8704835f007425a4009803a1c2404480090e01068e02b87c883370d9c072c179023200f2002c0e5000901260f08048815b07840564093812600120c9c7bf0009063e0f08812831b07845214085810a001206ac1e101a9061e0c38004830b078410f410983c204220c0c1e1138105f618c800482f7254c002417983020012031c1e100c505a60f0850e82bb1414002414583da001209ac1e1032501860f08060826307840ee412b83be001208cc18d000904160c2800480b7104402d40fb8ad2093a021c043042103960c0816081b310cc190857907ca165445940b991d219dc44a40b58142007c29e80b50dcd028600f88a7003e028400788c6814302e401586e70142007c34b86d701b213c428185090a0e0014051821707b60d3400886db097e03ec01b812d0da609b42ab80e5124a19d419d8343102a217c4c1812b044d03ee050801f0a2e1494415866881b303bc05c40c988460da2059c18f0009028600f88a7014202e405986d504d2137c34a880b00561b9c05a800f0296036436782330da61fc406440d9801e09a426f8695101623ac064c967000902ce00f88c70ad2007c05084a70aaa02e405a80b30296001410b80c9125e1b4c13689568193052c2b484a7071203bc47e84f10a0e255c051826501b2094435b802907d6154406440b5803e229c00f8555020a003c00f8555017202d4281801881eb))) (q (ReplayFast.packedGroup 6 0x246c14983ad07362014306860f0c2609bc138881d10be17742df80e1005e122c4b085290a4a0b0418884f50c3e033c0d883dd07be0012005c0b5003e001c004800b001e03340088729001a0142007c00f010615f401c801506cd0046000801f016a0eac36487930e5212bc10785570cea19fc42f880b0bda008428e88291332008c13881bd0086004c08a8199043100360a3806f007d0006005801d001a0004008814b029e00d4010804c80230034007855b137215e400d80250145003600c800c80030074000801100331e3c29d879280230034000c011001e00e40004011804e1b5c3c7874900321e4c007802b029600440d0877700961dfc25f826d036a155a015c0270f1e1d2400c8793001e00dc04680770efd009e00f800d0056052c0108023007a009a008c14b009200440a38045004a038a015c00d001202d40158007005a1c3c0d6874c805b003c046802d006606b438f4033801e00dc04487b7035a00ca016c03700ee1e72015c03700820114015808d008e00b200cc0190a761e3a00cc56f001b007400680cd0fda013c11987290032014610d8a3d0f4d013e02480210046001c01e80010d16139c0b4400182260002024c081000100e601c8000801f003c000401180220002023c0ff000101160a08000806f00dc000404180e2000201fc8b9000100ee0458000806b057c000403381ba0002018c127000100b650d80008057013c000402780a60002012c5030001008e0c880008043060c000401b8a0e000200ac4810001003600680cd0eba00043f686ed047a1ca400b87a70b1609b4010814f02da005400383bf04be183402c83970fb20d2c04480d300360d92010c21b098a1b2447483a7017219d433d88110a36145442f85bf02aa052401380c3085a041c003401b80d61dd200bc121000100560b6814f00de023c04380df0312065c5068073087d003606d82450013062c000400781660002002c05102210006010800b003e005400b8001010600141c4804b0f1a0da405a857d004a003404781a4800b002c041801f0aaa0014219865b00ba0d3c0728125042e12cc2ad85570cfe202c2f6829102860694012803b016a14f43d080070e450016005801f001200140764009810612cc2ab867f1016006c01181ab0012039410b828b04ae00b2004c36706c6009400440238a6a017200dc08301de15fc3c680410013059c0d240058016020c01a8009000a02d4006857d0a6a1e341b380f1012100360058083003e155402e853501f90026005801f0c1a184442f8843115e155c474853d093e00c439187d3011208cc1a58757013614cc02e857c800b056c06d800b0106007c2aa898b0522095c104819b01ca00940d28009025e05bc03a80050d160aec2ad817c800b15f42b2812a8003005c00a80210016007c00680050002006c0728a39003e052c1b1814f006602d200dc0050002007c0058389035e052c1d380ec8003007c25d83bf0c22210c29e85570002012c00cc23501690016005801f000a00fc30888430032052c25985570056012c3d080b5072e037c3e94019800a00fc30888430c1a002c00f80190712012c1d38393016a1d8c38b879d04720d2c06b874c8033006c00f4005803e155400584b3000a156c03288690c22210c29e8557074e1e82002c01f0966002c00280b50096155c33f880b11aa019c031400d802e0054010800b003e15542b48019001a008c022855b0296011c06040458ad2008c50889b902ba028a006c03f0c22210c006403f84be1fba006c01f0016003400dc4b30aad00361c4800d15660d2c092871f072e1c5a00cc017002a0084005801f097600641df8611108614f42ab87a1074e0e5c0a5801b0fa500ce0a688108033008400581190ad2008c00a80e5003e005c18d8389147203d200bc0150042007c1368019157600cc132803f046a02d42b4824f1426002c0bb8017031e04a4472808500fa04c42ca857908ee007c022867f0a7a04fc39140459016016a00bc569049e05dc509811902f6008c0228123002d00fe1348035805a007a019c26904ca002c00f8033046a02d401a876300d21c4201ac235010615a4509824f0cb601ec0a281770b2a01740c085310696012411840338106099400f8555159a15a41278433048a05dc2ad8160803309b41328021003208cc5668033142500660d9826d002a007c119874d0eae031c25c804b0272041200ac0190466008400c801f0a7a0052019c07b058900560198015003e002c3ab808d0fa600fc11e875704da007c05a83ab006a262c12f8104807f020c494403584da007c30684870c2100ce00a800b003e08cc0158757011a01b43e94015801605fc00a40198042007c29e8723003202d4019801f0756056c00f85551022156c132826900fe03643b74033806619ec2df87230032002c00f8147029604ec07784c109e2086c2928517116e00fc03c812d0296051c45b8369006a03aa01fc01f0aaa0912019c723003202d4005801f007e19a402a8147029604ec07784c109e2155c10d85250736145c01940558e46006405a80f7003d00fe3918019016a007c32e80f70e46006405a801f0016051c0a5813b01de1304278855704360e6c3e980bf1102145c4388757091610a42a882bd141100ce05f87d28033006400f8235157500b629e876e8033006400583cb0d7a) (q (ReplayFast.packedGroup 2 0x1400080070016129c12f8217001e2a1c4c38389072600c4014879d01a222043a6400f800200140098007042e002c12f84a7130e08f438b400b819a003c00580108027005c002401180121ca2005c0cd001a002c3ae400d846a0012005c88100010016000801f016a002c003814d04be145c2538217123a) (ReplayFast.packedGroup 1 0xae000c00f8005000e053c0008097029600ec1b140018002002400e800d11022b42004c0050012001c0a7803906c6052c4554007803e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478241 : (runProg 6 (evenMask 217) (s2478241,get4 s2478241 0) p2478241).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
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
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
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
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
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
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h32 h56 h58 h63 h74 h89 h90 h94
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u127 := (R u63 Z3211 63)
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u5 := Z3893
  have u69 := Z3894
  have u92 := (R (R (R u90 (R (R Z1337 u74 74) u89 89) 90) u94 94) u122 122)
  have u82 := (R (R (R u90 (R (R Z1339 u74 74) u89 89) 90) u94 94) u122 122)
  have u18 := (R u82 Z864 82)
  have good : Claims4 f s2478241 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R u71 Z1171 71),Z2344,Z3578⟩,⟨(R u71 Z332 71),(R (R Z1601 u96 96) u127 127),(R u82 Z2586 82),Z3866⟩,⟨Z628,(R u101 Z1896 101),Z2773,Z3972⟩,⟨(R u90 (R u82 Z895 82) 90),Z2219,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z4088⟩⟩,⟨⟨(R Z61 u18 18),(R (R Z1234 u96 96) u120 120),Z2373,Z3652⟩,⟨(R u1 Z389 1),Z1712,(R u56 Z2648 56),Z3900⟩,⟨(R u7 Z710 7),(R u101 Z1939 101),(R u56 Z2862 56),Z3992⟩,⟨Z928,Z2236,Z3330,Z4108⟩⟩,⟨⟨Z157,(R u92 (R u90 Z1436 90) 92),Z2435,Z3754⟩,⟨Z499,Z1787,(R u56 Z2665 56),Z3928⟩,⟨Z754,Z2029,(R u58 (R u57 Z2951 57) 58),Z4012⟩,⟨(R (R Z996 u18 18) u28 28),Z2259,Z3397,Z4128⟩⟩,⟨⟨(R Z296 u69 69),(R u32 Z1515 32),Z2485,Z3791⟩,⟨Z555,Z1865,(R u37 Z2716 37),Z3951⟩,⟨Z788,(R Z2164 u122 122),(R u92 Z3098 92),Z4052⟩,⟨Z1076,(R u101 Z2304 101),Z3469,Z4151⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1182,Z2358,Z3596⟩,⟨(R u7 Z338 7),(R u32 (R Z1627 u28 28) 32),Z2604,Z3880⟩,⟨Z644,(R u101 (R Z1904 u69 69) 101),Z2797,Z3977⟩,⟨(R u90 (R u82 Z904 82) 90),Z2223,Z3302,Z4092⟩⟩,⟨⟨Z88,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2382,Z3658⟩,⟨(R u65 Z431 65),Z1730,(R u56 Z2653 56),Z3908⟩,⟨(R u7 Z722 7),(R u37 (R u7 Z1971 7) 37),(R (R u56 Z2884 56) u64 64),Z3997⟩,⟨Z943,Z2241,Z3337,Z4114⟩⟩,⟨⟨Z161,(R (R Z1469 u25 25) u61 61),(R Z2456 u64 64),Z3759⟩,⟨Z512,Z1813,Z2676,Z3935⟩,⟨(R u32 Z768 32),(R Z2060 u120 120),(R u121 Z3028 121),Z4036⟩,⟨Z1028,Z2263,Z3430,Z4134⟩⟩,⟨⟨(R u7 Z306 7),(R u63 (R u32 Z1557 32) 63),(R u121 Z2519 121),Z3828⟩,⟨(R Z570 u28 28),Z1869,(R u101 Z2736 101),Z3955⟩,⟨Z799,(R (R Z2169 u74 74) u122 122),(R u121 Z3138 121),Z4056⟩,⟨Z1100,(R u101 Z2313 101),Z3510,Z4159⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1194,Z2365,Z3616⟩,⟨(R u7 Z344 7),(R (R u32 (R Z1631 u28 28) 32) u64 64),Z2636,Z3884⟩,⟨Z676,(R u37 Z1908 37),Z2806,Z3983⟩,⟨(R u90 (R u82 Z910 82) 90),Z2228,Z3317,Z4098⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R Z1393 u89 89),Z2389,Z3670⟩,⟨Z447,Z1752,Z2657,Z3919⟩,⟨(R u71 Z736 71),(R u101 (R u71 Z1997 71) 101),(R u121 Z2937 121),Z4004⟩,⟨Z964,Z2251,Z3372,Z4118⟩⟩,⟨⟨Z261,(R (R Z1496 u89 89) u94 94),Z2464,Z3763⟩,⟨Z529,Z1824,Z2683,Z3941⟩,⟨(R u32 Z772 32),(R u121 Z2102 121),(R u121 Z3041 121),Z4041⟩,⟨(R Z1049 u5 5),Z2269,Z3437,Z4140⟩⟩,⟨⟨(R u71 Z319 71),(R u63 (R u32 Z1563 32) 63),Z2541,Z3832⟩,⟨(R u92 Z591 92),(R u37 Z1879 37),Z2753,Z3961⟩,⟨Z811,(R (R Z2191 u41 41) u59 59),(R (R Z3182 u61 61) u64 64),Z4060⟩,⟨(R u82 Z1121 82),Z2329,Z3524,(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u32 Z1199 32),Z2369,Z3620⟩,⟨(R u71 Z364 71),(R u101 (R u65 Z1692 65) 101),Z2644,Z3896⟩,⟨(R Z702 u94 94),(R u101 Z1934 101),(R u56 Z2813 56),Z3988⟩,⟨Z921,Z2232,Z3324,Z4104⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u92 Z1428 92),Z2404,Z3719⟩,⟨Z458,Z1760,Z2661,Z3924⟩,⟨(R u71 Z746 71),Z2022,(R (R u121 (R Z2945 u89 89) 121) u122 122),Z4008⟩,⟨Z980,Z2255,Z3386,Z4122⟩⟩,⟨⟨Z287,(R u32 Z1503 32),Z2480,Z3783⟩,⟨Z541,Z1843,(R Z2695 u120 120),Z3947⟩,⟨Z776,Z2117,(R u92 Z3085 92),Z4045⟩,⟨Z1060,Z2275,Z3446,Z4145⟩⟩,⟨⟨(R u71 Z327 71),(R u63 Z1569 63),(R u82 Z2577 82),Z3861⟩,⟨Z605,(R u101 Z1890 101),(R u56 Z2764 56),Z3967⟩,⟨(R u82 (R u65 Z847 65) 82),Z2198,(R (R Z3206 u94 94) u122 122),Z4080⟩,⟨(R u7 Z1145 7),Z2336,Z3572,(R u7 Z1145 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u71 Z1174 71),Z2345,Z3579⟩,⟨(R u71 (R Z333 u69 69) 71),(R (R Z1602 u96 96) u127 127),(R Z2588 u122 122),Z3868⟩,⟨Z631,(R u101 Z1898 101),Z2784,Z3973⟩,⟨(R u90 (R u82 Z899 82) 90),Z2220,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z4089⟩⟩,⟨⟨(R u82 (R u65 Z67 65) 82),Z1341,Z2374,Z3653⟩,⟨(R u1 Z392 1),Z1723,Z2649,Z3902⟩,⟨(R u7 Z713 7),(R u101 Z1940 101),(R (R u56 Z2880 56) u64 64),Z3993⟩,⟨Z932,Z2238,Z3331,Z4109⟩⟩,⟨⟨Z158,(R u92 Z1440 92),Z2437,Z3756⟩,⟨Z500,Z1788,(R u56 Z2666 56),Z3930⟩,⟨Z758,(R u56 Z2030 56),(R u58 (R u57 Z2952 57) 58),Z4014⟩,⟨(R u82 Z999 82),Z2260,Z3412,Z4129⟩⟩,⟨⟨(R Z298 u69 69),(R u32 Z1516 32),Z2486,Z3792⟩,⟨Z557,Z1866,(R u101 Z2729 101),Z3952⟩,⟨Z791,(R (R Z2166 u74 74) u122 122),(R Z3099 u122 122),Z4053⟩,⟨(R Z1097 u18 18),(R u101 Z2307 101),Z3501,Z4153⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u32 Z1187 32),Z2359,Z3613⟩,⟨(R u7 Z341 7),(R (R u32 (R Z1628 u28 28) 32) u64 64),(R (R Z2615 u49 49) u59 59),Z3881⟩,⟨(R Z647 u69 69),Z1905,Z2799,Z3978⟩,⟨(R u90 (R u82 Z905 82) 90),Z2224,(R (R (R Z3312 u96 96) u120 120) u127 127),Z4093⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z1366 u28 28) u59 59),Z2383,Z3663⟩,⟨(R (R Z436 u74 74) u89 89),Z1735,(R u56 Z2654 56),Z3913⟩,⟨(R u7 Z723 7),(R u37 (R u7 Z1973 7) 37),(R (R u56 Z2885 56) u64 64),Z4000⟩,⟨Z952,Z2242,Z3339,Z4115⟩⟩,⟨⟨Z164,(R (R Z1470 u25 25) u61 61),(R Z2458 u64 64),Z3760⟩,⟨Z515,Z1814,Z2677,Z3936⟩,⟨Z769,(R u121 Z2093 121),(R u121 Z3029 121),Z4037⟩,⟨Z1032,Z2264,Z3432,Z4135⟩⟩,⟨⟨(R u7 Z315 7),(R u32 Z1559 32),(R u121 Z2525 121),Z3829⟩,⟨(R Z571 u28 28),(R u37 Z1873 37),(R u101 Z2742 101),Z3957⟩,⟨Z802,Z2170,(R u121 Z3149 121),Z4057⟩,⟨(R Z1102 u18 18),(R u101 Z2317 101),Z3512,Z4160⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u56 Z1195 56),Z2366,Z3617⟩,⟨Z360,(R (R u32 (R Z1632 u28 28) 32) u64 64),Z2641,Z3885⟩,⟨Z678,(R u37 Z1912 37),(R u56 Z2807 56),Z3985⟩,⟨(R u82 Z913 82),Z2229,Z3319,Z4099⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u92 (R u90 Z1422 90) 92),(R u63 Z2392 63),Z3689⟩,⟨Z451,Z1753,(R u56 Z2658 56),Z3920⟩,⟨(R u71 Z739 71),(R u101 (R u71 Z1999 71) 101),(R u121 Z2939 121),Z4005⟩,⟨Z970,Z2252,Z3382,Z4119⟩⟩,⟨⟨Z264,(R (R Z1498 u89 89) u94 94),Z2473,Z3764⟩,⟨Z531,Z1831,Z2687,Z3943⟩,⟨Z773,(R u121 Z2106 121),(R Z3050 u127 127),Z4042⟩,⟨Z1051,Z2270,Z3439,Z4141⟩⟩,⟨⟨(R u71 Z320 71),Z1564,(R (R Z2564 u18 18) u49 49),Z3854⟩,⟨(R Z594 u74 74),(R u37 Z1880 37),(R u56 Z2754 56),Z3963⟩,⟨(R u1 Z823 1),(R (R Z2193 u41 41) u59 59),Z3186,Z4062⟩,⟨(R Z1126 u94 94),Z2330,Z3525,(R Z1126 u94 94)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u56 (R u32 Z1200 32) 56),Z2370,Z3632⟩,⟨(R u71 Z369 71),(R u101 (R u65 Z1698 65) 101),Z2645,Z3897⟩,⟨(R (R Z703 u74 74) u94 94),(R u101 Z1936 101),(R u63 (R u56 Z2815 56) 63),Z3989⟩,⟨Z922,Z2233,Z3325,Z4105⟩⟩,⟨⟨Z141,(R u92 Z1429 92),Z2409,Z3722⟩,⟨(R Z465 u26 26),Z1761,Z2662,Z3925⟩,⟨(R u71 Z748 71),(R u56 Z2023 56),(R u58 (R u57 Z2947 57) 58),Z4009⟩,⟨(R (R Z991 u18 18) u28 28),Z2256,Z3388,Z4123⟩⟩,⟨⟨Z290,(R u32 Z1504 32),Z2482,Z3784⟩,⟨Z546,Z1844,(R Z2699 u120 120),Z3948⟩,⟨(R u32 Z777 32),Z2135,(R u92 Z3088 92),Z4047⟩,⟨Z1064,Z2276,Z3449,Z4147⟩⟩,⟨⟨(R u71 Z328 71),(R u63 Z1571 63),Z2579,Z3862⟩,⟨Z609,(R u101 Z1891 101),(R u56 Z2766 56),Z3968⟩,⟨(R u65 Z849 65),Z2201,(R (R Z3207 u94 94) u122 122),Z4085⟩,⟨(R u7 Z1148 7),Z2340,Z3574,(R u7 Z1148 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u71 Z1175 71),Z2347,Z3589⟩,⟨Z334,(R (R Z1603 u96 96) u127 127),Z2594,Z3874⟩,⟨Z632,(R u101 Z1899 101),Z2788,Z3974⟩,⟨(R u90 (R u82 Z901 82) 90),Z2221,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z4090⟩⟩,⟨⟨(R u65 Z68 65),(R (R (R Z1363 u25 25) u28 28) u59 59),Z2375,Z3654⟩,⟨(R u1 Z398 1),Z1726,Z2651,Z3905⟩,⟨(R u7 Z716 7),(R u101 Z1941 101),(R (R u56 Z2881 56) u64 64),Z3994⟩,⟨Z935,Z2239,Z3333,Z4111⟩⟩,⟨⟨Z159,(R (R u92 Z1445 92) u96 96),Z2442,Z3757⟩,⟨Z503,Z1791,Z2667,Z3933⟩,⟨(R u32 Z761 32),(R u56 Z2031 56),(R u58 (R u57 Z2954 57) 58),Z4015⟩,⟨Z1023,Z2261,Z3424,Z4132⟩⟩,⟨⟨(R u7 Z304 7),Z1553,Z2487,Z3823⟩,⟨Z564,Z1867,(R u101 Z2732 101),Z3953⟩,⟨Z795,(R (R Z2167 u74 74) u122 122),(R u121 Z3136 121),Z4054⟩,⟨(R Z1098 u18 18),(R u101 Z2310 101),Z3503,Z4155⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u56 (R u32 Z1191 32) 56),Z2361,Z3614⟩,⟨(R u7 Z342 7),(R (R u32 (R Z1629 u28 28) 32) u64 64),(R (R Z2616 u49 49) u59 59),Z3882⟩,⟨Z652,(R u37 Z1906 37),(R Z2802 u120 120),Z3980⟩,⟨(R u90 (R u82 Z907 82) 90),Z2226,(R (R (R Z3314 u96 96) u120 120) u127 127),Z4094⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u92 Z1374 92),(R u63 Z2385 63),Z3665⟩,⟨Z441,Z1749,Z2655,Z3914⟩,⟨Z728,(R u37 (R u7 Z1974 7) 37),(R u121 Z2935 121),Z4001⟩,⟨Z958,Z2243,Z3341,Z4116⟩⟩,⟨⟨Z247,(R (R Z1473 u25 25) u61 61),(R Z2460 u64 64),Z3761⟩,⟨Z519,Z1817,Z2681,Z3939⟩,⟨(R u32 Z770 32),(R u121 Z2096 121),(R u121 Z3039 121),Z4038⟩,⟨Z1041,Z2265,Z3434,Z4137⟩⟩,⟨⟨(R u7 Z316 7),(R u63 (R u32 Z1560 32) 63),(R u121 Z2529 121),Z3830⟩,⟨(R Z572 u28 28),(R u37 Z1875 37),(R u101 Z2745 101),Z3958⟩,⟨(R Z808 u96 96),Z2177,(R u121 Z3150 121),Z4058⟩,⟨(R u82 Z1109 82),(R u101 Z2320 101),Z3515,Z4165⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u32 Z1196 32),Z2367,Z3618⟩,⟨(R u71 Z361 71),(R u37 (R u1 Z1666 1) 37),Z2642,Z3886⟩,⟨(R (R Z699 u74 74) u94 94),(R u101 Z1932 101),(R u63 (R u56 Z2808 56) 63),Z3986⟩,⟨Z917,Z2230,Z3321,Z4100⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u92 (R u90 Z1423 90) 92),(R u63 Z2394 63),Z3708⟩,⟨Z453,Z1755,(R u56 Z2659 56),Z3921⟩,⟨(R u71 Z742 71),(R u101 (R u71 Z2000 71) 101),(R u121 Z2940 121),Z4006⟩,⟨Z976,Z2253,Z3384,Z4120⟩⟩,⟨⟨Z267,(R Z1499 u89 89),Z2475,Z3776⟩,⟨Z535,Z1839,Z2688,Z3944⟩,⟨(R u32 Z774 32),(R u121 Z2109 121),Z3052,Z4043⟩,⟨Z1054,Z2272,Z3443,Z4142⟩⟩,⟨⟨(R u71 Z321 71),(R u63 Z1566 63),Z2573,Z3858⟩,⟨Z599,(R u37 (R Z1888 u5 5) 37),(R u56 Z2757 56),Z3964⟩,⟨(R u82 (R u65 Z840 65) 82),(R (R Z2194 u41 41) u59 59),Z3187,Z4063⟩,⟨Z1129,Z2332,Z3528,Z1129⟩⟩⟩,⟨⟨⟨Z35,(R u56 (R u32 Z1202 32) 56),Z2371,Z3645⟩,⟨Z386,(R u101 (R u65 Z1703 65) 101),Z2646,Z3898⟩,⟨(R (R Z704 u74 74) u94 94),(R u101 Z1937 101),(R u63 Z2824 63),Z3990⟩,⟨Z924,Z2234,Z3327,Z4106⟩⟩,⟨⟨Z155,(R u92 (R u90 Z1434 90) 92),(R Z2432 u127 127),Z3724⟩,⟨Z493,Z1765,Z2663,Z3926⟩,⟨(R u71 Z749 71),(R u56 Z2025 56),(R u58 (R u57 Z2948 57) 58),Z4010⟩,⟨(R (R Z992 u18 18) u28 28),Z2257,Z3390,Z4126⟩⟩,⟨⟨Z291,Z1508,Z2483,Z3787⟩,⟨Z547,Z1845,Z2700,Z3949⟩,⟨(R u32 Z778 32),(R u58 Z2136 58),(R u92 Z3096 92),Z4048⟩,⟨(R Z1072 u69 69),(R u37 Z2278 37),Z3452,Z4148⟩⟩,⟨⟨(R u71 Z330 71),Z1590,(R u82 Z2580 82),Z3863⟩,⟨(R Z621 u5 5),(R u101 Z1892 101),(R u56 Z2768 56),Z3970⟩,⟨(R u65 Z856 65),Z2217,(R (R Z3209 u94 94) u122 122),Z4086⟩,⟨(R u71 Z1167 71),Z2341,Z3575,(R u71 Z1167 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z1177,Z2356,Z3591⟩,⟨(R u7 Z335 7),(R (R Z1604 u96 96) u127 127),Z2601,Z3875⟩,⟨Z635,(R u101 Z1901 101),Z2796,Z3975⟩,⟨(R u82 Z903 82),Z2222,(R (R u63 (R Z3236 u59 59) 63) u64 64),Z4091⟩⟩,⟨⟨(R u82 (R u65 Z71 65) 82),(R (R (R Z1364 u25 25) u28 28) u59 59),Z2377,Z3656⟩,⟨(R u65 Z424 65),Z1727,(R u56 Z2652 56),Z3906⟩,⟨(R u7 Z720 7),(R u37 (R u7 Z1962 7) 37),(R (R u56 Z2883 56) u64 64),Z3996⟩,⟨Z940,Z2240,Z3335,Z4112⟩⟩,⟨⟨Z160,Z1447,Z2444,Z3758⟩,⟨Z509,Z1799,Z2675,Z3934⟩,⟨(R u32 Z764 32),Z2033,(R u121 Z3027 121),Z4034⟩,⟨Z1025,Z2262,Z3427,Z4133⟩⟩,⟨⟨(R u7 Z305 7),(R u32 Z1554 32),(R u121 Z2516 121),Z3826⟩,⟨(R Z569 u28 28),Z1868,(R u101 Z2734 101),Z3954⟩,⟨Z797,(R (R Z2168 u74 74) u122 122),(R u121 Z3137 121),Z4055⟩,⟨(R Z1099 u18 18),(R u101 Z2311 101),Z3508,Z4156⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u32 Z1193 32),Z2362,Z3615⟩,⟨(R u7 Z343 7),(R (R u32 Z1630 32) u64 64),(R (R Z2618 u49 49) u59 59),Z3883⟩,⟨Z675,(R u37 Z1907 37),(R Z2803 u120 120),Z3982⟩,⟨(R u90 (R u82 Z908 82) 90),Z2227,(R (R (R Z3315 u96 96) u120 120) u127 127),Z4097⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u92 Z1375 92),(R u63 Z2388 63),Z3666⟩,⟨Z444,Z1750,Z2656,Z3916⟩,⟨(R u71 Z733 71),(R u101 (R u71 Z1988 71) 101),(R u121 Z2936 121),Z4003⟩,⟨Z961,Z2250,Z3351,Z4117⟩⟩,⟨⟨Z259,(R (R Z1495 u89 89) u94 94),(R Z2461 u64 64),Z3762⟩,⟨Z523,Z1818,Z2682,Z3940⟩,⟨Z771,(R u121 Z2100 121),(R u121 Z3040 121),Z4040⟩,⟨(R Z1046 u5 5),Z2266,Z3436,Z4138⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u63 (R u32 Z1562 32) 63),Z2537,Z3831⟩,⟨(R u92 Z582 92),(R u37 Z1876 37),Z2748,Z3960⟩,⟨(R Z809 u96 96),Z2188,Z3158,Z4059⟩,⟨(R u82 Z1114 82),Z2325,Z3519,(R u82 Z1114 82)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u56 (R u32 Z1197 32) 56),Z2368,Z3619⟩,⟨(R u71 Z362 71),(R u37 (R u1 Z1672 1) 37),Z2643,Z3895⟩,⟨(R (R Z701 u74 74) u94 94),(R u101 Z1933 101),(R u63 (R u56 Z2811 56) 63),Z3987⟩,⟨Z919,Z2231,Z3322,Z4103⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u92 (R u90 Z1424 90) 92),(R u63 Z2401 63),Z3716⟩,⟨Z455,Z1758,(R u56 Z2660 56),Z3922⟩,⟨(R u71 Z745 71),Z2011,(R u121 Z2942 121),Z4007⟩,⟨Z977,Z2254,Z3385,Z4121⟩⟩,⟨⟨(R Z269 u5 5),(R u32 Z1502 32),Z2477,Z3778⟩,⟨Z540,Z1842,Z2689,Z3946⟩,⟨(R u32 Z775 32),Z2112,(R (R (R Z3077 u28 28) u59 59) u64 64),Z4044⟩,⟨Z1058,Z2274,Z3445,Z4144⟩⟩,⟨⟨(R u71 Z322 71),(R u63 Z1568 63),(R u82 Z2574 82),Z3860⟩,⟨Z602,(R u101 Z1889 101),Z2762,Z3966⟩,⟨(R u82 (R u65 Z843 65) 82),(R Z2195 u59 59),Z3198,Z4079⟩,⟨(R u7 Z1141 7),Z2333,Z3534,(R u7 Z1141 7)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z1230 u96 96) u120 120),Z2372,Z3651⟩,⟨Z387,(R u101 (R u65 Z1704 65) 101),Z2647,Z3899⟩,⟨Z705,(R u101 Z1938 101),(R (R Z2856 u120 120) u127 127),Z3991⟩,⟨Z926,Z2235,Z3328,Z4107⟩⟩,⟨⟨Z156,(R u92 (R u90 Z1435 90) 92),(R Z2434 u127 127),Z3752⟩,⟨Z496,Z1773,(R u56 Z2664 56),Z3927⟩,⟨(R u71 Z751 71),(R u56 Z2028 56),(R u58 (R u57 Z2949 57) 58),Z4011⟩,⟨(R Z995 u28 28),Z2258,Z3395,Z4127⟩⟩,⟨⟨Z293,(R u32 Z1514 32),Z2484,Z3789⟩,⟨Z553,Z1847,(R u37 Z2710 37),Z3950⟩,⟨Z780,(R Z2139 u41 41),(R u92 Z3097 92),Z4051⟩,⟨(R Z1075 u69 69),(R u37 Z2291 37),Z3460,Z4150⟩⟩,⟨⟨(R u71 Z331 71),Z1591,(R u82 Z2583 82),Z3864⟩,⟨Z626,(R u101 Z1895 101),(R u56 Z2769 56),Z3971⟩,⟨(R u90 (R u82 Z892 82) 90),Z2218,(R (R Z3210 u94 94) u122 122),Z4087⟩,⟨(R u71 Z1169 71),Z2342,Z3577,(R u71 Z1169 71)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478241 ok2478241)
