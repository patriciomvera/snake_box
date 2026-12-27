import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2313460 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3178833) (lf 286725) (lf 286725)) (node (lf 11476983971) (lf 16107864148) (lf 11476983971) (lf 11476983971)) (lf 7896134315035445444742) (lf 9003074083391570215076)) (node (node (lf 647185) (lf 11543085063) (lf 647185) (lf 647185)) (lf 59926403964965) (lf 123709085524113) (lf 13503584176538449985582)) (node (node (lf 99516339626117) (lf 125354795368476) (lf 99516339626117) (lf 99516339626117)) (lf 1387137825643986964) (lf 48933972287513) (lf 16980599019)) (node (node (lf 981886983952621714) (lf 139650460008506) (lf 981886983952621714) (lf 981886983952621714)) (lf 16980074669) (lf 9298167940976408625308) (lf 3162383))) (node (node (node (lf 4630585349) (lf 3277149) (lf 4630585349) (lf 4630585349)) (node (lf 125906229436579) (lf 138553766936676) (lf 125906229436579) (lf 125906229436579)) (lf 876621) (lf 16175112393)) (node (node (lf 3288473609) (lf 14227767303) (lf 3288473609) (lf 3288473609)) (lf 7449485359) (lf 8043744303020015894674) (lf 16175177905)) (node (node (lf 87421443301523) (lf 125355869110316) (lf 87421443301523) (lf 87421443301523)) (lf 11437260579666835947542) (lf 1008925627905638600) (lf 16980484317)) (node (node (lf 8117288054694580748428) (lf 1597519) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 35738356211743) (lf 140202699612375) (lf 3277083))) (node (node (node (lf 319495) (lf 3178861) (lf 319495) (lf 319495)) (lf 12282355879) (lf 6241755205) (lf 16040943843)) (node (node (lf 10403094675) (lf 85772107743256) (lf 10403094675) (lf 10403094675)) (lf 1369121227842879504) (lf 9003002018649834406084) (lf 2023651)) (node (node (lf 84628054144109948558278664) (lf 125356405981236) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 35737953558581) (lf 14698569883) (lf 1040509)) (node (node (lf 14966579351) (lf 17046683715) (lf 14966579351) (lf 14966579351)) (lf 1597507) (lf 123709622460577) (lf 3424565))) (node (node (node (lf 110511187435657) (lf 3408249) (lf 110511187435657) (lf 110511187435657)) (lf 1400875) (lf 647239) (lf 139104127639781)) (node (node (lf 46732801155093) (lf 16107372568) (lf 46732801155093) (lf 46732801155093)) (lf 3959840803) (lf 9076798002144061571222) (lf 1135041811574325428)) (node (node (lf 7969822190145161576596) (lf 126456051843126) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 34638576115739) (lf 139103053766869) (lf 3326211)) (node (node (lf 88521223381137) (lf 15033172047) (lf 88521223381137) (lf 88521223381137)) (lf 55531042021381) (lf 15772475619) (lf 3408193)))) (node (node (node (node (lf 1335429) (lf 3375445) (lf 1335429) (lf 1335429)) (node (lf 8338730055520019054755) (lf 125358687682646) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 48933166964805) (lf 1612345298024710182)) (node (node (lf 1187975) (lf 12214255623) (lf 1187975) (lf 1187975)) (lf 11068262641749675245580) (lf 1728595) (lf 140203907735727)) (node (node (lf 7822122132367603810436) (lf 139648446742556) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12148170901) (lf 6510288921) (lf 17114816731)) (node (node (lf 51129237020685) (lf 647232) (lf 51129237020685) (lf 51129237020685)) (lf 16980025501) (lf 53332690034719) (lf 3293455))) (node (node (node (lf 78582687194285503361908741) (lf 3514795) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 12148056197) (lf 139653412798566) (lf 12148056197) (lf 12148056197)) (lf 1695949) (lf 131956832239816)) (node (node (lf 10805715085) (lf 15033171975) (lf 10805715085) (lf 10805715085)) (lf 11879702699) (lf 48933972254741) (lf 1007699)) (node (node (lf 118208171548823) (lf 139649520484396) (lf 118208171548823) (lf 118208171548823)) (lf 105015777091735) (lf 1794139) (lf 8523735103)) (node (node (lf 6375596059) (lf 14362001475) (lf 6375596059) (lf 6375596059)) (lf 105015911309487) (lf 9371954918371161129118) (lf 3391779))) (node (node (node (lf 1368199) (lf 3211631) (lf 1368199) (lf 1368199)) (lf 11879637157) (lf 100344827939109294114897932) (lf 9224444023324234498218)) (node (node (lf 1220629) (lf 102264782405656) (lf 1220629) (lf 1220629)) (lf 11879686289) (lf 9003002017000365523092) (lf 2056403)) (node (node (lf 84628054252200188107194376) (lf 139650057355316) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 4362543159) (lf 53332555817045) (lf 1024097)) (node (node (lf 18144022470681) (lf 116561655005256) (lf 18144022470681) (lf 18144022470681)) (lf 811075) (lf 1013431976446263456) (lf 3359031))) (node (node (node (lf 1155085) (lf 3506553) (lf 1155085) (lf 1155085)) (lf 58827831894059) (lf 1695943) (lf 139104396091597)) (node (node (lf 83418980732527781374738436) (lf 98966515908636) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12148170915) (lf 1777753) (lf 16577781975)) (node (node (lf 1269787) (lf 12482773050) (lf 1269787) (lf 1269787)) (lf 11585104751532957909018) (lf 139103322218709) (lf 3482023)) (node (node (lf 725166411895472272) (lf 15435874383) (lf 725166411895472272) (lf 725166411895472272)) (lf 117111478853765) (lf 1876069) (lf 3178821)))) (node (node (node (node (lf 1335443) (lf 3490133) (lf 1335443) (lf 1335443)) (node (lf 55528894341157) (lf 139652339056726) (lf 55528894341157) (lf 55528894341157)) (lf 12101460473106039078920) (lf 131407143526599)) (node (node (lf 1433735) (lf 524295) (lf 1433735) (lf 1433735)) (lf 11068532859376786243596) (lf 6107619411) (lf 140203773452463)) (node (node (lf 30238650343447) (lf 11543248940) (lf 30238650343447) (lf 30238650343447)) (lf 12148056213) (lf 119311441764505) (lf 2072701)) (node (node (lf 10478164980977407000588) (lf 15033172032) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 138550948823196) (lf 52232909938719) (lf 3211543))) (node (node (node (lf 11074117765) (lf 3457381) (lf 11074117765) (lf 11074117765)) (lf 56628003266595) (lf 1794255) (lf 7315742763)) (node (node (lf 14027071633) (lf 15435874311) (lf 14027071633) (lf 14027071633)) (lf 12819226795) (lf 12544182333624451366932) (lf 679987)) (node (node (lf 118209782210711) (lf 12080144436) (lf 118209782210711) (lf 118209782210711)) (lf 105015642742935) (lf 104576584825608357357961242) (lf 140204310257855)) (node (node (lf 10805829787) (lf 15301640259) (lf 10805829787) (lf 10805829787)) (lf 140200551833775) (lf 123710025212121) (lf 3227943))) (node (node (node (lf 40133852209157) (lf 3342703) (lf 40133852209157) (lf 40133852209157)) (lf 1450151) (lf 14027432077) (lf 68726792429645)) (node (node (lf 29139004465171) (lf 109961363914776) (lf 29139004465171) (lf 29139004465171)) (lf 1466419) (lf 12617996333166656897094) (lf 1728691)) (node (node (lf 119307280507029) (lf 13087719478) (lf 119307280507029) (lf 119307280507029)) (lf 3825639449) (lf 53332555767837) (lf 3187075)) (node (node (lf 53328528777241) (lf 126457259802696) (lf 53328528777241) (lf 53328528777241)) (lf 1859779) (lf 7181475939) (lf 3309881))) (node (node (node (lf 9887797121270329483268) (lf 3391869) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 102816082649251) (lf 53331750395977) (lf 139104127590573)) (node (node (lf 99516339626131) (lf 10469531676) (lf 99516339626131) (lf 99516339626131)) (lf 12282388627) (lf 53332287348809) (lf 2056315)) (node (node (lf 10404368998033204142098) (lf 13893058618) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12819325099) (lf 139103322218653) (lf 3547567)) (node (node (lf 1335331) (lf 16912449615) (lf 1335331) (lf 1335331)) (lf 8412670172896167502018) (lf 1603340847750594628) (lf 3490121)))) (node (node (node (node (lf 1089541) (lf 3473751) (lf 1089541) (lf 1089541)) (node (lf 10773348923200854310916) (lf 138553498501216) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 13490512009) (lf 1892581)) (node (node (lf 927837191354318982) (lf 13422362631) (lf 927837191354318982) (lf 927837191354318982)) (lf 8707655931444491223180) (lf 14295916691) (lf 132507192107217)) (node (node (lf 47832447049751) (lf 13892943916) (lf 47832447049751) (lf 47832447049751)) (lf 31339772698647) (lf 123709622493385) (lf 1711436586065690716)) (node (node (lf 14832345243) (lf 16912449600) (lf 14832345243) (lf 14832345243)) (lf 35738356244535) (lf 123710025195679) (lf 3408153))) (node (node (node (lf 13221798021) (lf 3408231) (lf 13221798021) (lf 13221798021)) (lf 10847144907794593103878) (lf 1925339) (lf 16040960235)) (node (node (lf 1543675923) (lf 16912449543) (lf 1543675923) (lf 1543675923)) (lf 16040583343) (lf 134704738771141) (lf 2007267)) (node (node (lf 1253401) (lf 13893009460) (lf 1253401) (lf 1253401)) (lf 9076626847213796245654) (lf 14832853147) (lf 1148555360443547838)) (node (node (lf 10671579287) (lf 1966147) (lf 10671579287) (lf 10671579287)) (lf 4362592289) (lf 123710025179297) (lf 3522861))) (node (node (node (lf 84122371432581) (lf 3424627) (lf 84122371432581) (lf 84122371432581)) (lf 1450149) (lf 15906611405) (lf 13429788191944845393964)) (node (node (lf 29139004497941) (lf 117657945423896) (lf 29139004497941) (lf 29139004497941)) (lf 3557187603) (lf 122610110881943) (lf 16980549813)) (node (node (lf 88520954912905) (lf 116560447045686) (lf 88520954912905) (lf 88520954912905)) (lf 101717107974297) (lf 105181121531399715726917660) (lf 3252619)) (node (node (lf 53330676293657) (lf 14227767375) (lf 53330676293657) (lf 53330676293657)) (lf 55531042054213) (lf 7181459491) (lf 3522875))) (node (node (node (lf 112711552868493) (lf 10200743943) (lf 112711552868493) (lf 112711552868493)) (lf 1053944579064430763) (lf 132506252353741) (lf 9298226494919463764140)) (node (node (lf 117108525703317) (lf 13892812828) (lf 117108525703317) (lf 117108525703317)) (lf 31339638579221) (lf 5973401625) (lf 8523833403)) (node (node (lf 120409073901723) (lf 125356808634426) (lf 120409073901723) (lf 120409073901723)) (lf 12550840493) (lf 139103053652125) (lf 3227913)) (node (node (lf 11208532131) (lf 117661971955796) (lf 11208532131) (lf 11208532131)) (lf 8412670172895966150788) (lf 130307497681093) (lf 3260747))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3211601) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 15235080355) (lf 138552693194836) (lf 15235080355) (lf 15235080355)) (lf 8486430125394151096454) (lf 1892455)) (node (node (lf 647199) (lf 11543830572) (lf 647199) (lf 647199)) (lf 26941055082509) (lf 132506252353681) (lf 140203907735787)) (node (node (lf 117110136348821) (lf 126454307012636) (lf 117110136348821) (lf 117110136348821)) (lf 1387139475112755220) (lf 5973385241) (lf 16980599003)) (node (node (lf 1286173) (lf 548928) (lf 1286173) (lf 1286173)) (lf 16980074653) (lf 1826911) (lf 3211535))) (node (node (node (lf 2483200005) (lf 3211615) (lf 2483200005) (lf 2483200005)) (node (lf 12148121765) (lf 139653278580836) (lf 12148121765) (lf 12148121765)) (lf 745551) (lf 1974501)) (node (node (lf 5435957257) (lf 14228185172) (lf 5435957257) (lf 5435957257)) (lf 4228243495) (lf 1744981) (lf 132507057660081)) (node (node (lf 100615582834835) (lf 126455380754476) (lf 100615582834835) (lf 100615582834835)) (lf 11437233557518980268054) (lf 977398781112287384) (lf 1139548161054703836)) (node (node (lf 2214846487) (lf 1695939) (lf 2214846487) (lf 2214846487)) (lf 34638576148511) (lf 140202699612319) (lf 3391773))) (node (node (node (lf 581639) (lf 3244397) (lf 581639) (lf 581639)) (lf 15503581351) (lf 7315497029) (lf 16040943787)) (node (node (lf 14161191059) (lf 94568200896536) (lf 14161191059) (lf 14161191059)) (lf 11879702701) (lf 8117540287063797563540) (lf 2023635)) (node (node (lf 84628054252200188107210772) (lf 126455917625396) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 31339772813337) (lf 16846119067) (lf 8523849793)) (node (node (lf 14966841503) (lf 17047249022) (lf 14966841503) (lf 14966841503)) (lf 565315) (lf 1013431976714764496) (lf 3473717))) (node (node (node (lf 13490069641) (lf 3424633) (lf 13490069641) (lf 13490069641)) (lf 32438747504683) (lf 778319) (lf 139104127639725)) (node (node (lf 46731190509573) (lf 138548666662936) (lf 46731190509573) (lf 46731190509573)) (lf 3959840787) (lf 9076770979996205891734) (lf 17114783975)) (node (node (lf 7969822186296669536392) (lf 16107618358) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 67624193450011) (lf 121510733455517) (lf 3350935)) (node (node (lf 123705863938201) (lf 15034081376) (lf 123705863938201) (lf 123705863938201)) (lf 97926090784102505085681668) (lf 15504007331) (lf 3440961)))) (node (node (node (node (lf 1597573) (lf 3391829) (lf 1597573) (lf 1597573)) (node (lf 1351717) (lf 126458199326806) (lf 1351717) (lf 1351717)) (lf 12101460473106039095364) (lf 16040911047)) (node (node (lf 1302673) (lf 12214919222) (lf 1302673) (lf 1302673)) (lf 11068532859376786292772) (lf 5839167571) (lf 140203773485287)) (node (node (lf 1237015) (lf 98967589650476) (lf 1237015) (lf 1237015)) (lf 12416622757) (lf 5973286937) (lf 17114816699)) (node (node (lf 10477894764999764770828) (lf 1695808) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 16979959965) (lf 53332690001951) (lf 3326223))) (node (node (node (lf 10000343173) (lf 3375461) (lf 10000343173) (lf 10000343173)) (node (lf 15369412773) (lf 16913399932) (lf 15369412773) (lf 15369412773)) (lf 1679555) (lf 1925227)) (node (node (lf 10805715081) (lf 15033491552) (lf 10805715081) (lf 10805715081)) (lf 12819243183) (lf 51132995510293) (lf 1007667)) (node (node (lf 118209782161559) (lf 100067638165556) (lf 118209782161559) (lf 118209782161559)) (lf 105015642841255) (lf 6376104027) (lf 140204578824383)) (node (node (lf 4228112407) (lf 14362894422) (lf 4228112407) (lf 4228112407)) (lf 140200551866551) (lf 9371950412022486253726) (lf 3178789))) (node (node (node (lf 1630343) (lf 3244399) (lf 1630343) (lf 1630343)) (lf 11208532105) (lf 14027432133) (lf 1941613)) (node (node (lf 15944596496403) (lf 10201071640) (lf 15944596496403) (lf 15944596496403)) (lf 16174686381) (lf 9003002018649834291348) (lf 2056371)) (node (node (lf 88520954929301) (lf 102266795671606) (lf 88520954929301) (lf 88520954929301)) (lf 3825655833) (lf 68725718605909) (lf 1024065)) (node (node (lf 35736342749213) (lf 117661166649416) (lf 35736342749213) (lf 35736342749213)) (lf 1614019) (lf 1013430876934635680) (lf 3408183))) (node (node (node (lf 24740957921293) (lf 3539321) (lf 24740957921293) (lf 24740957921293)) (lf 10994736874783114616866) (lf 1827023) (lf 139104396091565)) (node (node (lf 86321931657363) (lf 100066027552796) (lf 86321931657363) (lf 86321931657363)) (lf 12148170899) (lf 48934106603593) (lf 16577781943)) (node (node (lf 32437673631771) (lf 13087752250) (lf 32437673631771) (lf 32437673631771)) (lf 11585104751532957843482) (lf 123709890928797) (lf 3490053)) (node (node (lf 1008894837821505688) (lf 15436734566) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 125908377247941) (lf 59930162520101) (lf 3375433)))) (node (node (node (node (lf 1597587) (lf 3539285) (lf 1597587) (lf 1597587)) (node (lf 55528357404677) (lf 125359358771296) (lf 55528357404677) (lf 55528357404677)) (lf 114912455614661) (lf 127008828350631)) (node (node (lf 1433759) (lf 1105984) (lf 1433759) (lf 1433759)) (lf 11879686315) (lf 5839151123) (lf 8855513644349823500462)) (node (node (lf 47830836387863) (lf 11543273516) (lf 47830836387863) (lf 47830836387863)) (lf 9002839869819446395028) (lf 123709622509769) (lf 8389615725)) (node (node (lf 10478164982626875768844) (lf 15301640256) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 138550948757660) (lf 105785658228184424664121374) (lf 3227927))) (node (node (node (lf 13221601413) (lf 3506533) (lf 13221601413) (lf 13221601413)) (lf 56628540137507) (lf 1925327) (lf 7449960547)) (node (node (lf 14027202705) (lf 15436144742) (lf 14027202705) (lf 14027202705)) (lf 16040452267) (lf 12544200349672429617172) (lf 1666398938913718322)) (node (node (lf 6715326495144419672198) (lf 13087703092) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 7010591510958326464662) (lf 14967087323) (lf 140203773386943)) (node (node (lf 10805829783) (lf 15302418532) (lf 10805829783) (lf 10805829783)) (lf 140200551833759) (lf 123710025212113) (lf 3309863))) (node (node (node (lf 40133852274697) (lf 3482023) (lf 40133852274697) (lf 40133852274697)) (lf 12416508041) (lf 14832738501) (lf 68726792429613)) (node (node (lf 46731190509587) (lf 10201194520) (lf 46731190509587) (lf 46731190509587)) (lf 3691421747) (lf 12617996333166656897046) (lf 9224480056518695862450)) (node (node (lf 88520954929289) (lf 109963377180726) (lf 88520954929289) (lf 88520954929289)) (lf 4362543129) (lf 68725718556749) (lf 3195139)) (node (node (lf 35736342732817) (lf 16107765832) (lf 35736342732817) (lf 35736342732817)) (lf 1613893) (lf 6778806307) (lf 3359035))) (node (node (node (lf 95117487743109) (lf 3416479) (lf 95117487743109) (lf 95117487743109)) (lf 129204361715875) (lf 53331750363153) (lf 139104127393965)) (node (node (lf 117110136283283) (lf 13087506460) (lf 117110136283283) (lf 117110136283283)) (lf 12550824099) (lf 6510288983) (lf 8389615723)) (node (node (lf 87421711769747) (lf 116560715481146) (lf 87421711769747) (lf 87421711769747)) (lf 12819325083) (lf 139103053717709) (lf 3383707)) (node (node (lf 2617548835) (lf 16913129596) (lf 2617548835) (lf 2617548835)) (lf 7822338331541218279556) (lf 1603340847750594596) (lf 3162443)))) (node (node (node (node (lf 872488965) (lf 3490135) (lf 872488965) (lf 872488965)) (node (lf 11611185315) (lf 139653010145376) (lf 11611185315) (lf 11611185315)) (lf 14564270277) (lf 16175128777)) (node (node (lf 1187857) (lf 13422878792) (lf 1187857) (lf 1187857)) (lf 1433647) (lf 14698602707) (lf 16175194321)) (node (node (lf 84022336846697872777953286) (lf 116559775957036) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 30239992635415) (lf 123709622493337) (lf 16980599021)) (node (node (lf 10805813397) (lf 17046683712) (lf 10805813397) (lf 10805813397)) (lf 35738356244527) (lf 140202833862871) (lf 3424537))) (node (node (node (lf 7231862348606289805445) (lf 3457383) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11745419427) (lf 1053962173398220994) (lf 15906726115)) (node (node (lf 1812127763) (lf 16912539772) (lf 1812127763) (lf 1812127763)) (lf 1450033) (lf 134705007206597) (lf 2007251)) (node (node (lf 18143619768341) (lf 116560312827956) (lf 18143619768341) (lf 18143619768341)) (lf 9076653869361651826838) (lf 14967070931) (lf 1148555359906676926)) (node (node (lf 12819095707) (lf 1966275) (lf 12819095707) (lf 12819095707)) (lf 4362543153) (lf 123710025113761) (lf 3244337))) (node (node (node (lf 9731907717) (lf 3506547) (lf 9731907717) (lf 9731907717)) (lf 1351817) (lf 14832738445) (lf 132507057873125)) (node (node (lf 46731190542357) (lf 123155503644696) (lf 46731190542357) (lf 46731190542357)) (lf 3959873587) (lf 122609976631495) (lf 16443547861)) (node (node (lf 119307280490633) (lf 117659958689846) (lf 119307280490633) (lf 119307280490633)) (lf 12416639129) (lf 123709890978005) (lf 3260675)) (node (node (lf 88521357631641) (lf 14228774996) (lf 88521357631641) (lf 88521357631641)) (lf 46734143692805) (lf 15504023779) (lf 3277119))) (node (node (node (lf 774704907479523460) (lf 10201653272) (lf 774704907479523460) (lf 774704907479523460)) (lf 1053944579064422562) (lf 123709085556881) (lf 9298240007367613317292)) (node (node (lf 99516071190661) (lf 116558702215196) (lf 99516071190661) (lf 99516071190661)) (lf 1387139475112869924) (lf 53332287332425) (lf 8255266875)) (node (node (lf 837756402579759250) (lf 126456320278586) (lf 837756402579759250) (lf 837756402579759250)) (lf 12550840477) (lf 8265136760400524181660) (lf 3293449)) (node (node (lf 11476967587) (lf 123159530176596) (lf 11476967587) (lf 11476967587)) (lf 1630279) (lf 125909316706469) (lf 3293515))))) (node (node (node (node (node (lf 1106053) (lf 3244369) (lf 1106053) (lf 1106053)) (node (lf 12013887651) (lf 139652204838996) (lf 12013887651) (lf 12013887651)) (lf 8486466157489704943750) (lf 1612349146651181126)) (node (node (lf 647215) (lf 12080021511) (lf 647215) (lf 647215)) (lf 59926672416805) (lf 8265082710607389065360) (lf 132507192090799)) (node (node (lf 117110136283269) (lf 16107405340) (lf 117110136283269) (lf 117110136283269)) (lf 12416622771) (lf 6510288969) (lf 16980598971)) (node (node (lf 18143888236565) (lf 1597504) (lf 18143888236565) (lf 18143888236565)) (lf 12148121757) (lf 53332690034775) (lf 3244303))) (node (node (node (lf 4630683653) (lf 3277151) (lf 4630683653) (lf 4630683653)) (node (lf 11611185285) (lf 16108011622) (lf 11611185285) (lf 11611185285)) (lf 876623) (lf 1876169)) (node (node (lf 5436219409) (lf 14362001415) (lf 5436219409) (lf 5436219409)) (lf 7449468967) (lf 51132995625029) (lf 1085498367919390896)) (node (node (lf 118207768879251) (lf 16107536428) (lf 118207768879251) (lf 118207768879251)) (lf 11437260579666835849238) (lf 1008925627905540248) (lf 2089087)) (node (node (lf 4228128799) (lf 14227767363) (lf 4228128799) (lf 4228128799)) (lf 69823216705591) (lf 140202699579551) (lf 3522845))) (node (node (node (lf 1122439) (lf 3309933) (lf 1122439) (lf 1122439)) (lf 15503646887) (lf 5167947789) (lf 15772442795)) (node (node (lf 10403111059) (lf 98966247473176) (lf 10403111059) (lf 10403111059)) (lf 132503030849709) (lf 9003002018649834406036) (lf 2023603)) (node (node (lf 84628054252196339615170568) (lf 16107601972) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 3825655861) (lf 9224371956933029675162) (lf 1040481)) (node (node (lf 8191210140627843104918) (lf 13422420040) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 581699) (lf 1013431976714764448) (lf 3506485))) (node (node (node (lf 13490135177) (lf 3449251) (lf 13490135177) (lf 13490135177)) (lf 32438613270563) (lf 909391) (lf 139104396091621)) (node (node (lf 46732801187861) (lf 139648178307096) (lf 46732801187861) (lf 46732801187861)) (lf 12282405043) (lf 9076798002144061472918) (lf 17114783959)) (node (node (lf 7969822190145161576584) (lf 138550679928886) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 11584834533905444192282) (lf 139103053766813) (lf 3416479)) (node (node (lf 123705863938193) (lf 15301640271) (lf 123705863938193) (lf 123705863938193)) (lf 117111747322053) (lf 15772442787) (lf 3522881)))) (node (node (node (node (lf 1204359) (lf 3424597) (lf 1204359) (lf 1204359)) (node (lf 55528357404707) (lf 16107880534) (lf 55528357404707) (lf 55528357404707)) (lf 12101460469257547055112) (lf 16040911015)) (node (node (lf 1433745) (lf 12482723847) (lf 1433745) (lf 1433745)) (lf 11068532859376786292748) (lf 6107603027) (lf 131407411994799)) (node (node (lf 30238247673875) (lf 100067101294636) (lf 30238247673875) (lf 30238247673875)) (lf 12416622741) (lf 123709622509781) (lf 16846250171)) (node (node (lf 10478164982626875818004) (lf 14227767360) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 102266662387868) (lf 69825498701855) (lf 3522835))) (node (node (node (lf 13221568645) (lf 3391845) (lf 13221568645) (lf 13221568645)) (node (lf 8412526040113556504708) (lf 17047617662) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1794253) (lf 7449976939)) (node (node (lf 14026940553) (lf 15301640199) (lf 14026940553) (lf 14026940553)) (lf 16040468655) (lf 12544200349672429731908) (lf 811091)) (node (node (lf 100615985488019) (lf 102266661453876) (lf 100615985488019) (lf 100615985488019)) (lf 105015642841239) (lf 6241869851) (lf 140204310388959)) (node (node (lf 6375596055) (lf 15033172035) (lf 6375596055) (lf 6375596055)) (lf 140200551866543) (lf 1843297) (lf 3309861))) (node (node (node (lf 1122313) (lf 3285391) (lf 1122313) (lf 1122313)) (lf 1368229) (lf 14832771277) (lf 68726792478821)) (node (node (lf 29138736029715) (lf 10201096216) (lf 29138736029715) (lf 29138736029715)) (lf 132503030833297) (lf 1761367) (lf 1859795)) (node (node (lf 84122774184073) (lf 12214337590) (lf 84122774184073) (lf 84122774184073)) (lf 35737953542169) (lf 51133398294557) (lf 794689)) (node (node (lf 35736342749209) (lf 123158724870216) (lf 35736342749209) (lf 35736342749209)) (lf 1630403) (lf 1859683) (lf 3506487))) (node (node (node (lf 24740957888517) (lf 3187075) (lf 24740957888517) (lf 24740957888517)) (lf 96218878664867) (lf 1958095) (lf 132507057627309)) (node (node (lf 99516071190675) (lf 102265050841116) (lf 99516071190675) (lf 99516071190675)) (lf 12550856883) (lf 5973401685) (lf 16577650871)) (node (node (lf 32437539397651) (lf 109963645616186) (lf 32437539397651) (lf 32437539397651)) (lf 11585104749883086422042) (lf 139103322218701) (lf 3514795)) (node (node (lf 1008894837821505680) (lf 1966159) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 117111747289221) (lf 55531981545509) (lf 3408201)))) (node (node (node (node (lf 1597603) (lf 3359063) (lf 1597603) (lf 1597603)) (node (lf 55528894275589) (lf 126458870415456) (lf 55528894275589) (lf 55528894275589)) (lf 14027399367) (lf 9076870067985174806694)) (node (node (lf 1695903) (lf 1105987) (lf 1695903) (lf 1695903)) (lf 11611234469) (lf 14430150867) (lf 9372022478413690945710)) (node (node (lf 47832447000599) (lf 13087637548) (lf 47832447000599) (lf 47832447000599)) (lf 1499191) (lf 123709622509721) (lf 8389615709)) (node (node (lf 10805813403) (lf 15435874368) (lf 10805813403) (lf 10805813403)) (lf 138550546104476) (lf 123710025195735) (lf 3277079))) (node (node (node (lf 11074183301) (lf 3539301) (lf 11074183301) (lf 11074183301)) (lf 56628540203047) (lf 1794243) (lf 8255299691)) (node (node (lf 7674638256168252833928) (lf 1966087) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12819226791) (lf 117112149942421) (lf 2023669)) (node (node (lf 7895918115861830975622) (lf 109963242962996) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 9076653869361651925158) (lf 14832853203) (lf 1148555360443678942)) (node (node (lf 12819112095) (lf 15435874371) (lf 12819112095) (lf 12819112095)) (lf 860289795624386718) (lf 123710025212065) (lf 3326247))) (node (node (node (lf 9739988966106397196292) (lf 3359091) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 1515687) (lf 15906480325) (lf 59930162339885)) (node (node (lf 46732801122323) (lf 13892780056) (lf 46732801122323) (lf 46732801122323)) (lf 3959857203) (lf 12617969311018801217558) (lf 16980549861)) (node (node (lf 101715631349911) (lf 12214460470) (lf 101715631349911) (lf 101715631349911)) (lf 11511056563710617616408) (lf 51132995575837) (lf 3219847)) (node (node (lf 35736342700049) (lf 138551887888456) (lf 35736342700049) (lf 35736342700049)) (lf 46734412161093) (lf 7181492323) (lf 3391803))) (node (node (node (lf 95118293082253) (lf 3441021) (lf 95118293082253) (lf 95118293082253)) (lf 837765199746654370) (lf 12396644407632502292496) (lf 9298240007368016167084)) (node (node (lf 86321931657349) (lf 109961632350236) (lf 86321931657349) (lf 86321931657349)) (lf 1482805) (lf 5973401673) (lf 8389615707)) (node (node (lf 120407194837147) (lf 117660227125306) (lf 120407194837147) (lf 120407194837147)) (lf 16845889723) (lf 121510330736797) (lf 3178761)) (node (node (lf 2886000675) (lf 17046683727) (lf 2886000675) (lf 2886000675)) (lf 8412634141899923931268) (lf 1603336999258325028) (lf 3195211)))) (node (node (node (node (lf 1409359877) (lf 3539287) (lf 1409359877) (lf 1409359877)) (node (lf 12148056227) (lf 126459138850916) (lf 12148056227) (lf 12148056227)) (lf 7969930299079227113608) (lf 1974503)) (node (node (lf 1140957193) (lf 1105999) (lf 1140957193) (lf 1140957193)) (lf 3288719403) (lf 14430134419) (lf 16175194289)) (node (node (lf 84023517438318590189256710) (lf 117659287601196) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 34638307581975) (lf 119311307448473) (lf 16980599005)) (node (node (lf 14832378013) (lf 13422362691) (lf 14832378013) (lf 14832378013)) (lf 35738356244511) (lf 123710025162911) (lf 3490073))) (node (node (node (lf 73735) (lf 3506535) (lf 73735) (lf 73735)) (lf 12282290339) (lf 1679437) (lf 16846266603)) (node (node (lf 82814444134824463330082835) (lf 17046683655) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 35737416622125) (lf 134705007206549) (lf 2007219)) (node (node (lf 31337759301641) (lf 117659824472116) (lf 31337759301641) (lf 31337759301641)) (lf 9076653868811560468630) (lf 16846151899) (lf 1148553160883421374)) (node (node (lf 14966579355) (lf 16912449603) (lf 14966579355) (lf 14966579355)) (lf 4362543137) (lf 123709890961617) (lf 3375413))) (node (node (node (lf 10268778629) (lf 3252619) (lf 10268778629) (lf 10268778629)) (lf 1515697) (lf 8707854109071898083468) (lf 139104396091627)) (node (node (lf 29138736029701) (lf 125354526933016) (lf 29138736029701) (lf 29138736029701)) (lf 3691405347) (lf 9076798002144061571270) (lf 16443547829)) (node (node (lf 6789122479188201341064) (lf 123157516910646) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12416622745) (lf 139103322218715) (lf 3285391)) (node (node (lf 123705863954589) (lf 14362001487) (lf 123705863954589) (lf 123705863954589)) (lf 55530236715013) (lf 15772459235) (lf 3350935))) (node (node (node (lf 918828892453707908) (lf 10469212167) (lf 918828892453707908) (lf 918828892453707908)) (lf 1417261) (lf 132505178579089) (lf 1957999)) (node (node (lf 117108257235077) (lf 117658213859356) (lf 117108257235077) (lf 117108257235077)) (lf 1387139475112869908) (lf 6510288981) (lf 8255135803)) (node (node (lf 981871590655615122) (lf 16107651130) (lf 981871590655615122) (lf 981871590655615122)) (lf 16980074677) (lf 9298167940976811344028) (lf 3326217)) (node (node (lf 12013838499) (lf 125358553464916) (lf 12013838499) (lf 12013838499)) (lf 56630687899719) (lf 15906676933) (lf 3342667))))) (node (node (node (node (node (lf 1204357) (lf 3342673) (lf 1204357) (lf 1204357)) (node (lf 15235113123) (lf 123159664394326) (lf 15235113123) (lf 15235113123)) (lf 1646665) (lf 1612349146651181094)) (node (node (lf 9961593105864873607174) (lf 12080701492) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 59926403915789) (lf 8855378520966094717072) (lf 140203907735783)) (node (node (lf 6641530511650192507012) (lf 138548935098396) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12148170917) (lf 53332287234073) (lf 17114816747)) (node (node (lf 15944730714125) (lf 13422362688) (lf 15944730714125) (lf 15944730714125)) (lf 16980025517) (lf 69825498701915) (lf 3260687))) (node (node (node (lf 4630814725) (lf 3318163) (lf 4630814725) (lf 4630814725)) (node (lf 15369347237) (lf 138553901154406) (lf 15369347237) (lf 15369347237)) (lf 12175328519692063703106) (lf 1974473)) (node (node (lf 9731940489) (lf 14362402902) (lf 9731940489) (lf 9731940489)) (lf 7449600047) (lf 46734814781461) (lf 1007715)) (node (node (lf 100615985504407) (lf 138550008840236) (lf 100615985504407) (lf 100615985504407)) (lf 105015777091751) (lf 1008925627771322520) (lf 8523735135)) (node (node (lf 2080595991) (lf 14228676692) (lf 2080595991) (lf 2080595991)) (lf 96114251522628260181950494) (lf 8265145767599913156766) (lf 3359011))) (node (node (node (lf 1237127) (lf 3162479) (lf 1237127) (lf 1237127)) (lf 8486322024707295297670) (lf 7315628109) (lf 16846250155)) (node (node (lf 7748434236364146507923) (lf 100065759117336) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16174686383) (lf 9002984002601856041108) (lf 2056419)) (node (node (lf 84628054252200188107210760) (lf 138550545711156) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 35737953558553) (lf 1810525) (lf 1040449)) (node (node (lf 1318945) (lf 13893173320) (lf 1318945) (lf 1318945)) (lf 680003) (lf 1013431976714698912) (lf 3522869))) (node (node (node (lf 7379382255801213173892) (lf 3473785) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 58827831877675) (lf 1712335) (lf 132507057823949)) (node (node (lf 46732801122309) (lf 94568469331996) (lf 46732801122309) (lf 46732801122309)) (lf 12550840499) (lf 9076798001593970114710) (lf 17114783927)) (node (node (lf 7969822190145161560200) (lf 139650191573046) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 11585104751532957909034) (lf 123709890928845) (lf 3449251)) (node (node (lf 123705863905425) (lf 15302516836) (lf 123705863905425) (lf 123705863905425)) (lf 125908377215173) (lf 8634112179769926238370) (lf 3547567)))) (node (node (node (node (lf 1335431) (lf 3473749) (lf 1335431) (lf 1335431)) (node (lf 55528894275619) (lf 138552827412566) (lf 55528894275619) (lf 55528894275619)) (lf 12101460473106039095304) (lf 15503777959)) (node (node (lf 1302663) (lf 12483354682) (lf 1302663) (lf 1302663)) (lf 11068532857727317475340) (lf 5704933395) (lf 140203773485231)) (node (node (lf 47830433718291) (lf 102266124582956) (lf 47830433718291) (lf 47830433718291)) (lf 16443187381) (lf 119311441764553) (lf 16846119099)) (node (node (lf 10478164982626875817996) (lf 14362001472) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 138550948823212) (lf 69825364451415) (lf 3195157))) (node (node (node (lf 10000375941) (lf 3424613) (lf 10000375941) (lf 10000375941)) (node (lf 1368103) (lf 139654889193596) (lf 1368103) (lf 1368103)) (lf 1925325) (lf 8255283307)) (node (node (lf 11879587985) (lf 15301927012) (lf 11879587985) (lf 11879587985)) (lf 11745452199) (lf 12544200349672429731860) (lf 811059)) (node (node (lf 118209782145171) (lf 12080119860) (lf 118209782145171) (lf 118209782145171)) (lf 100617327796375) (lf 8255168603) (lf 140204310388927)) (node (node (lf 6375858207) (lf 15033983072) (lf 6375858207) (lf 6375858207)) (lf 140200551866527) (lf 6510338129) (lf 3211559))) (node (node (node (lf 40133315338245) (lf 3309935) (lf 40133315338245) (lf 40133315338245)) (lf 12416589991) (lf 15906513101) (lf 59930565189677)) (node (node (lf 46730922074131) (lf 13087473688) (lf 46730922074131) (lf 46730922074131)) (lf 16174686353) (lf 52232641470487) (lf 1859763)) (node (node (lf 101715094462613) (lf 12214362166) (lf 101715094462613) (lf 101715094462613)) (lf 4362543157) (lf 53332555767885) (lf 3162371)) (node (node (lf 35736342732825) (lf 125357748158536) (lf 35736342732825) (lf 35736342732825)) (lf 1728707) (lf 6913040483) (lf 3522871))) (node (node (node (lf 42334217805837) (lf 3219847) (lf 42334217805837) (lf 42334217805837)) (lf 129204361732267) (lf 1712209) (lf 139104127590605)) (node (node (lf 117108257235091) (lf 10469507100) (lf 117108257235091) (lf 117108257235091)) (lf 12282388643) (lf 48934106603545) (lf 25233653816)) (node (node (lf 50031738724379) (lf 12482895930) (lf 50031738724379) (lf 50031738724379)) (lf 12819325107) (lf 123709890863261) (lf 3522821)) (node (node (lf 1008894837687255184) (lf 1966287) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 125908377182341) (lf 59930162274341) (lf 3457353)))) (node (node (node (node (lf 873787397950718084) (lf 3408215) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 10773132750418740527108) (lf 16107962464) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 14564270279) (lf 16175128805)) (node (node (lf 1695919) (lf 1597575) (lf 1695919) (lf 1695919)) (lf 15906218149) (lf 14698586323) (lf 16175194349)) (node (node (lf 47832446984211) (lf 109962706092076) (lf 47832446984211) (lf 47832446984211)) (lf 34638441930791) (lf 119311441666201) (lf 8389501021)) (node (node (lf 10537361557) (lf 1966144) (lf 10537361557) (lf 10537361557)) (lf 1564735) (lf 140202833862875) (lf 3375385))) (node (node (node (lf 13221666949) (lf 3359079) (lf 13221666949) (lf 13221666949)) (lf 10846928735012479320070) (lf 1925315) (lf 7449960491)) (node (node (lf 1204243) (lf 1966215) (lf 1204243) (lf 1204243)) (lf 16040452263) (lf 134705007239381) (lf 2056437)) (node (node (lf 7896026205551422750854) (lf 12080242740) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 9076653869361651925142) (lf 16846135515) (lf 1148555360443678910)) (node (node (lf 14966595743) (lf 15436636262) (lf 14966595743) (lf 14966595743)) (lf 1144019321196232862) (lf 123710025179345) (lf 3309867))) (node (node (node (lf 9740205138888510980100) (lf 3391859) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 1368201) (lf 13758931085) (lf 13429720636300764741676)) (node (node (lf 15944596496389) (lf 116558433779736) (lf 15944596496389) (lf 15944596496389)) (lf 3557187619) (lf 12617996333166656798742) (lf 16980549845)) (node (node (lf 119307280507017) (lf 13893025846) (lf 119307280507017) (lf 119307280507017)) (lf 12416639157) (lf 68725718556701) (lf 3227907)) (node (node (lf 53328528744465) (lf 139651399532616) (lf 53328528744465) (lf 53328528744465)) (lf 55530505183301) (lf 6913024035) (lf 3440955))) (node (node (node (lf 112710479126669) (lf 3383707) (lf 112710479126669) (lf 112710479126669)) (lf 1053937981860438178) (lf 123709085556937) (lf 8855504637150434525356)) (node (node (lf 99516339658901) (lf 10469629980) (lf 99516339658901) (lf 99516339658901)) (lf 31339638579237) (lf 48934106505241) (lf 8389615675)) (node (node (lf 120409073885339) (lf 123157785346106) (lf 120409073885339) (lf 120409073885339)) (lf 9224227823600260169882) (lf 139103053717661) (lf 3211529)) (node (node (lf 87650737709102135901454371) (lf 17047347326) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 8412670170696942895236) (lf 1603340847750348836) (lf 3244363)))) (node (node (node (node (lf 2483101701) (lf 3359067) (lf 2483101701) (lf 2483101701)) (node (lf 15369281699) (lf 16107995236) (lf 15369281699) (lf 15369281699)) (lf 647245) (lf 1892553)) (node (node (lf 2214731785) (lf 1695879) (lf 2214731785) (lf 2214731785)) (lf 3288719399) (lf 14698569875) (lf 16175177937)) (node (node (lf 84023517546408279781031942) (lf 123156845821996) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 11437260579666835947558) (lf 123709622395033) (lf 16980549853)) (node (node (lf 121506572181645) (lf 13423370312) (lf 121506572181645) (lf 121506572181645)) (lf 35738356211759) (lf 140202833862815) (lf 3522841))) (node (node (node (lf 188423) (lf 3539303) (lf 188423) (lf 188423)) (lf 15503515811) (lf 7315529805) (lf 15906726059)) (node (node (lf 10134659219) (lf 17046757502) (lf 10134659219) (lf 10134659219)) (lf 35737416605713) (lf 134704470204565) (lf 2056439)) (node (node (lf 18143619751945) (lf 123157382692916) (lf 18143619751945) (lf 18143619751945)) (lf 1515577) (lf 14967070875) (lf 9408965512754617893054)) (node (node (lf 12819095703) (lf 16913031292) (lf 12819095703) (lf 12819095703)) (lf 11806208975238511067168) (lf 123709890961569) (lf 3391797))) (node (node (node (lf 10268844169) (lf 3375481) (lf 10268844169) (lf 10268844169)) (lf 828759099600830600) (lf 663631) (lf 132507057873069)) (node (node (lf 46730922074117) (lf 126454038577176) (lf 46730922074117) (lf 46730922074117)) (lf 3691405331) (lf 8191327264458147414166) (lf 16443416757)) (node (node (lf 7969714099905612644488) (lf 125356540198966) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1531963) (lf 123709890977949) (lf 3293443)) (node (node (lf 123705863954585) (lf 14362992726) (lf 123705863954585) (lf 123705863954585)) (lf 55531042086981) (lf 15369789603) (lf 3375425))) (node (node (node (lf 253969) (lf 10470088732) (lf 253969) (lf 253969)) (lf 59926672416811) (lf 132506252353737) (lf 69826438291503)) (node (node (lf 117110136316053) (lf 123155772080156) (lf 117110136316053) (lf 117110136316053)) (lf 11363446580124630417428) (lf 5973385289) (lf 17114833147)) (node (node (lf 981886983952629915) (lf 138550948364346) (lf 981886983952629915) (lf 981886983952629915)) (lf 12550774941) (lf 9298154428528259072156) (lf 3244301)) (node (node (lf 15235063971) (lf 126458065109076) (lf 15235063971) (lf 15235063971)) (lf 127008023060679) (lf 15369543845) (lf 3440973))))))
set_option maxRecDepth 524288 in
private def p2313460 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d463a887f3084d129635984a50be12d7616a82fa96b7173c2f94b5986420c7c08b8235046629da5abc86f0ea52d56202861f080107be0dd817a83d707ac04581ee8c5b18b431985f096a7122c26940a3881a028c2054b5181c214045a7c2fd0d6212c25a6c6f906cd2d2e43a880d90ca2032585c34916152d2637683368feb1fd42134b47875a0ebc04c4b458b361b9439c4b43874a266a552c2ef15492d0636484e0967f189c5164b3d81f22cee2bb86d7092a131259cc7050e1628ba59bc3ab066d2cd612083a906652cce28e80f902bd2cc636684c4965f11dc2e54b2d8e021c0c21d4b2b8ae2078c23f851f0b952ca63138904964f1d3450b4b2584820262591ca9309612c8624a86e509c51e8e43987a2963f192c58ec5470e452c6e2e185cb036e07a258cc6e707660cda58bc45508a61c8a58ac66b16271bfc3914b11870225da586ca2b145a1bfc3388b0c961f1a1c39b4b0d8daa1c8a585c399077d2c2611e8016960f2a1c3044b0595f2261a581c99516032b244c94aff847a0bbc19c4afd89d21bba418c83110a6203a57dc6c506752be6313899695ef0aac57ac1b501311e963b887a495e7189c4924a49949220b2578c87310592b5627e8ae315a92bbe24b84c495db13b4575c48b09612ba637284e095cf1b5c37f8a5495cb03cc5624ae395a21bba570c9110596265a56fc7c315bb1da441885f495b71d9456cc8610ddd2b5e28e80ef02c52b562a884fd09652b4e2588ad194ba2182567c773106e1812566c35d125d269e4d380169597122c3594ac98b9e17d2563c8a313b60262562c499018d28f64cf889b147920be432882e92d725ac44780169587189c5004ac181fe14740b14abf8db21b7c5014abd9556273a55dc1bd02f92ae60a18ab78f9221dc3cb4ab5810e109c3c1886f0fe92ace19a8339037e04d2558c56909892abe24a84e28f9f1dc43e74aad90ca218a555c62313a52aa6542885e954f06e40628132954b0bc400b4aa3892a1382550c1bb0a892a7e2b7855f08752a7627c89ca95371dc43e34a99892a137254bc7bf152b21cc3cc4a9394ce1f12548c0ef09321312547c9c909da272a546c1e701312a0642a86b28f17021c02b878110da1dd23b1c0870ec61e2a53ec21105f529a63e386ef0ee221aa2f7c5ef149d299e3b68810948b0b5417e487190e621c24e3c22b0625210624185c68eab0b9419c8a7d04bd17be52286830d12226c4e38a810d6a1b5c36a86d90e7227244e7893514ce17bc4a983ab0766261c4b6809905aa29a443087650f7e0bec17e821101ca245c1c588f48bdf2a0435a87390db224d453386d5139e291434389d1072e1b5c4e486bb1136271c4cf84030d120b4c2f789cb09ba139c274862f82161bbc1908a8310bd17be1698a670b9e0e5c388899d113213b424586ef10be21843b987650f9221543df880b105a0c8418f86b3022e046411a82330eaa18bc17d8211042a17bc00184ad0e9e111c3a888410cb11d5644d89c7138a267444c85f30be208541ef80030ea61d5c3aa87590f061fdc043809b01320ebc4b686fb0dfa109a540ca4515022a2e34b87229513127c3694a8790562a1643b8836950721dc3e44a818d06267c4e38a5b139a1d344c34a7f83fe179a53ec123147929ee4318a7990ca1f8a53bc003010e1d4c43787828eff0b54169896d0756254a038c193031a01c40b6877f14eb000c3ac875694e7173c538c5f30f8629be429883094db0394535c6ef10c21d943df82fc94d3271c4cf86ef09d21d344e68a5b0906170a533c34f130d299616982fc8fcb1dc43f24a638ac215cc21d4a6182160c8252fc3ab07192976439880a94b715742b6843a948b261c522874d1399291e045808d0769291639a86e712a6261c1a48a4b13aa291c48b86e313a21b944e5873b072e1b0c35a89c7133e27144ce8899148a192c332865d0cd2273c21d85cf0a5215742a2816906e625b416d8a5b1392297437784e909f2130426288d101fa0fd252ec85f10c21dcc3b287c9105a0c842f985f1022a08441e988d1126a03fc2644a5b85b6173c27686ef10be21843b987650f921f4c416831f06420da42f985f10466045c37d821307be296600184270eae21743fb4a458e6a1ad452589d50dce254c4c38349148e1b944e5873b072e1b144e3899f0e46151c2b885690aba15b44e4843b09da122c52286ef05620dc442f886112da0e3413a87730eca0b6c0fd87c910160c8425781150192234452bc35d062529562b487228f831d9c3e0476180061d8c3b04a47948e19ac527ca4b13a92936241809894971d2c4c34a4990e62182523c7350d6a1cec52382c505621a945228987138e267c3a5874d13aa273439184790aba10ea523c7350d6a1b9c4a98a470e761b9444d89c71492292c04c81b5130e29345278a5390c2294643987be949f1d2c3a689d5139a1c8c1c583870ad223d449a89c901ca0bf2526c9cb0dde1d2c2748a3909da27542e285691391292e04582cd0d4a120c4e68a4b0e922752525c3810769292616d82d312da0de449a4a478692261a522c6830c921b0439a4a438e0e1c2421d4a4183ca077404c4a3f8e661a9251ec21d0452005a21bc437002d28ee2b28579087528e651c84f30a0a272a51cca0709ea273251bc4f30a12236251ac9f909e627ea519c3e7098128c644583491125) (ReplayFast.packedGroup 6 0x1aa42574a638222043453b4863845e0ce2416c3d915951f2635884ae8f3b1c645a584ae8f3708f4559476d822a0c823b3c3fd0c111d96302867d0d491c76432879a827f1bfc4fb8701138612945028a63165a1c144c086c90d8e1adc5de88e5027e288c33783eb16d6180426484e91789183616a8b74827f1bfc5de88e513ee1c044e184a5140a298c38289810d921adc09f89490c1a1314274835115b5183637f88bf094a2814064860d16c627dc4e186c9177a1adc596870114c62f2450d8bbb033604fc26083ed020e02fc35f87030896170c0db85ab09c62ea4201460d8dfe04fc4a4870513020b545de88e509d22e9209fc6ff1792286c5de89f70e02270c2528a0514c62cb445f87050d961b2436386b7145a19a423c8389070e04fc26084c517762c6c1f680f306220234057801704f21a94104860d0d2904fe37f84a5140a2f2450d86b7138627dc5168bbd11ca266c1a9838712520e24484813f0e02298c38289810d9213a42868a110dde218443188690eca1d9c3b6882d0fc61e743e484c907a61b2c35b8bc70e3a0c4a5e3c20b15922f1a3e4c353117e270c36586bf019203cc082830d0286005c085811512ce1f2419c479f90d605243b8c7710f3d2f361a6899a8f071e0c0434bcb952e05225e4c6ff0ed12f1e30e8a28978b082c188894905aa0d445ba4bbd8dfe2ef44cd4bbf8b9e18125decbbf0dfe27dc38089c3094a28145318b2d117e1c0c36486bf0d6e1d345168a1b08f2146c5de85c3098a052c0ef85ab0c3a100c2714bc38e9a286a5dfc6ff094a281428e8b6296eb2dd4377413f8dfe270c4fb8b2d094a28143808a63038e04fc4728bbd16f3286c3b4c74d133504fe37f899b039e242409f8389129104fe37f84a5140a270c4fb8b2d0e02298c0e386b70e0a2efc50d8bbb0a32275c4cd81cf12120d4c2868a1109d2260436482d50dde21844338b790eca1da451487bf0fde0ff417e80c9027e13241e9840c974b0d445354adb95b60b543df82fd05f603641088ba497830b545354bbf83b2266a5ddc6c90d6e2eea5dec6c90d6e146c5ddc5cb089613025dcc1bd03012ede3ce876d10d21bba3e4c22f047a259c16d8399063e1dce3e48773176b217c3774bb3855209e25d8c62713ad2ebe1228334894b1bfc2528b84975b093419c4b9f891628ee3778ad1095d129637f84a50eb32e24511475795b62e7a3aac12f067112961ec840714761bfc45f89c30d7e13fc252899b0eae1d9443087590616096c12c824d17260d4c1a488e50eaa259a3acc3d909fe101c25287570eca218451d86cb0d6e0c4c19f8b928eaf1bfc51d83891212270c4fb8b2d087a1c144c089c1117a27d436586b70eae082c189833f175a1bba3abc82d10162e7c2fa80e301a61ab42e885d3000612b43ab854d0eb21fde3fb8426975b218c3b387e3105a0e1c49483891212266c516871d86ae0d7430e896711ca28a40e785cf15922c2c14285f0894b12943b288610e392eae5148ba98c3a28b238ec6ff1476266c1c3871d0e360c341c485e90946270c4fb8b2d117e1c1436586bf0dde0d4c1a4874d11ca259c5168a1b01f603b423c83f7002e117411e807b066a022c04683b6894b032451d86ff138627dc596843d138222f44fa86f1101620b442b8b9f096212cc35686b1091a123c25283871252084c106864f14b12e7e405882d173d2a5654a880a9597173c2f848558b9e122c2588acb101221dc42a4ba78256138a5d2c929071624225c0c0c517012e8e0728ba18aa22e425cfc5f50d5a12c25c8c4fb17212e561ec8aea97230f642594b8782560cda51dcb910dfe270c38089f7172a28ec5968b8709d213f42818a1b11ca11dc0f185ca970f2e4437f8b9512922e1c53487050dfe26045c38b5d173e0e2c4944b9f842218945114b918dfe2e544a48b870e0a260416a89d7172621843b287bf071624a45c88a2c973b04ac1ad833696f31c1437f898110c21d943df8b5d071624a41088b78973703842584b9995be2d725bccb7914452e5e28186ee972b1bfc4a48b870e0a260448480e505aa0bf43df876510c22e145c9c4ff0ddd2e1e37f8b8697230bec1088b8f8c46288a5c6c66914592e2e37f8b898c4628b25c3c34f13352e1659f89d69707147c5974b638dfe270c4fb8b2d0e021b2435b8b628ff308f419a475d884e1d743fc427b855e080413d4b81837206025bfc14310d22df6414879c94b71b5436385dd14b61c8a53cc339066a042c1cb8143077e29e43cd4a8d83be2a325bdc12b06712de630b8a2c96ef1b4c1bb8497037205f25baca5305f52db62b08b6c96e7038418147db90ee20521d3c087074e1e1c42687da96e306dc057809896d71b245b54b6f87d613025b6c49709912dae26087010e060fac21d4b69858e02625b3c0fd098d2d96363873696c7298c5b24b0f8dfe2c3a526ca4d12121d1c4774b5f8c4e23d2526c6ef09d223e44798a4d11fa13cc27a84ed11fe23d447d8b6716be2da42b48b6296d3170c23f890496cf1adc3648a430ace2d961f284c096bf1bbc52688fd09e623fc27688fb120a165c47c88f316be2d8e4838b618e9623ba5afc6d70ad21c8c32e8b5e949b293447f874d11dd2d7e334843a949b1b942cd890509d223e4479887f11de1d2c48386ff0e6a1ce4344868314b617142e181b514991fce05782ad0131)) (q (ReplayFast.packedGroup 6 0x1e24043476f8f02021a3b5c785010d00a63b780288ebf1dac01440038ebe000a3adc75b00052c961ad8b2494c700fc5314adb87922b6a5cfc4ed173d1e2e01e878a981313bc61644cb8a06132a5ddc5671775296e1e88a5a978f125c5e34b55879a2d5259ac2ed166908de0208236823700fc08d4239808208e2340c4650d01164e231859287c70f0c1f14057807a015a02ac03d00a911d622f8474823f00fc08f411d807e04725f1c3ab18111fce23687f296e311ac5b84b6d8dae2db21f9c3cb07e5019e0228066890f119c243448588ce121209ac047026904de02381368267011c099469388da1a4a123c049048d28d660e8a348b5311ac2d444a1879e12821f8c3cb07e10fd61e583f487ef0f2c1fb4a7f87a229fa2f3c3d10bcd16ae23585aa8b4f11ac2d34405879a1012200c3cd08011a56236869488070f3420142b385662f8a5eac04517a92a9e0238aa69877120404c4c398b9e181a61bc59b0b8930b6245811509a51e1e3c3808696af000c5ab879098131b9c385873e8ea71d4c0014ba580b6097a433c86714de17da3ecc7e70fb12bde3138c22954b188c4bc4a8186d21ef43e9c8770fa5093e127833c815f02bc57b4a6d8d5e17ca521c12f066d1d3e00182190e9e21b43d548378b36205623f85130b85204643b8a80858b0b3416280988f7f18744ca40758f7e01d4488480b80be1cf40b3845b005e01f23e4c4ed0a0623623e3c6ed02620cda3cec57d0ddd15fe29b85330e7115f643588610fce21cc3e3880b07231f2417e433b808e012445f86e7067901d6616807482a71a24352407594da290c41b879d1126261438884a30afe15f41c888cb06b601d454681e704822c9419d8aa502a6089412f43918a8e23bc0728711094615f4281835110221d044b4899b0e162d145cf898e80eb29b452188370f3a224c38884a30afe0bd41ad8075164a0bb41c8407594da1c442518a430afa1e74607881500ea25a241bc6e7181d20561ad82ed1126261460786e70e160cdc19a8123047a005c039873d0b661ce23cecc2d148623bc0728711094615fc2be8a6d186e25a440888cb0f3a224c54683b1181d204616a850317491e763888a431126128c2bf8a6d0f3a302c607479d986e25a4046808b076e01d64cb87110946290c2be8a6d18121b9c02f835b0dee23bc07285470906187440a8075132a16c428f85150a6e261c4c7873509160ff433e84af0f3a20244088877105220dc3e286230c0a2f842f58992986f29b41d58c0e986b04ac26f4beb92e22faa521ca43185b1efc5704bf980ca059a54fc6cd0d921922521c997185a2fe44c58985153e15bc536898b130a1d044cd86e7148630ce3418736985b2fe453689971316261454f8893181e30b46054c31889a11643524c2f80ba0572536c7bf14da2442535c4ff14d530b62418c1294db1d045fc8af90f7e25344c3899b068a0b4c27f8c2d14da23ba616c2d3068a265c4c589850ade2a7c521837f12d21bdc57086830cbe304c2d9873b0e6a1bbc1cb86c110be192443b82610fa60d9a615c623120930a625384ac984f2484612c6231249308e27f84fd13993086345873689cb11ac23385c889bf137c36184e48aff10a4218857e8f0f21343c34c1f89fa140c46d4c1d89fa13b45034c1b8cda1a9203ac0b508b601d42bf4c19868a0d4446343f987960fe260bc1830afd305603180b498271a0c32f86a497e303845f882fc96831b942cd851316821ce21ffc3ff09b929861cb8a60894f1ab425385f49823049427047bf8f7e303e3a0899a981b122c2574bf381920582592c337066a049c5924b098246057229ac5350a6613723dfcbf917e61efc4658c091126262c1ad827d132e2c242da81e718192c264c2898b11262c241ad86e70a8e20542de85b1181a0b3c39e845b14861ce439a86830876157c03e802f00620574198825e981b1b9c605873b0e721a243658099024e0cda584c35b0dce017c02e8aa518160cdc19a81231611302e1d883b301312056449898b130a1b9c0b381650192042c0958127131e122c257880910ee205426985830b92120c23c809914860ec439c4c099126262c1ad86e709d213fc2768987131e01942cd812b02ca13840f386d115e9301e09581648f7f1efc4cb4c058fb6217a601c9bb0875300631186788e7b017c05a473b8e7a1afc39d4bfd8c4e148a3dfc94d068a0b4c5fe88ef01ca0bf43df887310c21bbc27f8bff8c4e261a5fec34517e6232c5fc81e317fa1efc43988610dde13a427f84ed130e263c23f859b0b912ff61698a7d17f7188c4c94bf98e9226425fbc48b09a92fd6016825e8b0313b4377457d8b0210b42be4bf386a203842818bed94d22fb25f8c35117df1efc4398861172d2fb62a382fd0d6228ea5f5c88f01312fa64c98be78c46265a5f2c6ed0da52f8e321827697c30b541804bdf90da1d3c0014bdd868a25325edc10b09a91de642e877895a32b442564bd98dc6178c3694bd78d7e1ad4334872297ab02ac015815900cd2f4e17e8a93095d2f4632186a48ffb1ff42134bcf85a60c8a5e4c57709892f1e2b08544978b11cc2074af586720cdc15a8af4977b1ad41894ba98dbe0c4c36884c696d703640a444cb86a203840a444c389861aec2654b638416097a5a5c6bf06692cb624584eb07b212c441885f095b717542eb8a589597) (ReplayFast.packedGroup 6 0x33f64be85cf19f9343617d86af0be9342e1078a749a1308445ba4d0787b22bb2682c59b0e69340e34386e31a031cd40e1873699ff1d2c4b4417582ea151267ec61d12f533ee5ad8cf994921bba67bc62712f933d642f8b9299af21c452e84ad0d521c625a8c3d916a2218466b4bd597aa0c4a679c08d00cd33c61fe84d69047208c2c94cef87a61302676c59b09ba137c364849d026606fc39c4ceb8d621352674c11507fa2fda673c0cf01be1d4a672c0f9098530fe2f88c3f0815338e36184c699c320e466fca5d095933763d3880e9917160c6454cdb94da0bea08dc0b902352ea607f8ba899b30f4c2f84b658dc61a1c5b2861499af0d445c94cd5957221da431c2d110c5334e24584d099a3102c3028a850fd5333e24a84c0999b01342074ccb8d5a1812664c5610989331e1f48b66998b122c25784d11987297440b4cc185721a4a65fc0e10f9532f62f88cbb906212b265cc1b70b5532de54a8142996b134c5aa814299670ba41ab879a996307440a14c8b99161cd2657c6d1098932b609f8c62855f2a4c17e4277856a0adc39b40dd855e09da010c0dd004205243cc8a5114ba0bfc0138b9a9957085417f4021803e00846554277840209da5b4c2cf16d12d465288a5d16a132ae59182fe995306cc0994ca78ad603e42624ca58982328e2628ca1806e0fd261dc5c50b96167c61d4c9f8ab6165c2e2487f90fe114c4d14c9d81b20bf264dc2e506b20ce264cc4910926296264bc4d509ae124c53a8c958fee16443b54a778226043c53b4c9385ba0b7c3a94c1b822a13e43b98324859b0b3423e8c1a9923166c54c4c338e1a0eac3738c32991f1ae436684c6991b1a3c39b4c8b8cfa1812644c5f10d5a12b2575c4ef15d530362778c0c8c6718cc40841c982d607240c64c87891e12c2642c10101e22192641c2e10ba61e12640c2e3091e1e1263fc5d10be10e8e16d8111074531f634187070e6931b63fb85d314e921162cd8c6c8caf09bc32444278cae109c4224c7b891a12b263cc8bd13822ad263bc8b513722ad263ac50b139131ce175885298e30f1c1e184ac98df27944d888ad156931b628985c498d7126c3694c698c420fca633c6dd14410e8e1d1832098cb27cc00a800b00262162439c9db10e5318e36a86650e45279e60189e698c326ec334899698bf11e42e34c5d8cd619cc5194c038cca19bc519c9ef1805279e50f89e70cd200540058a3298b711fc2e34c59920a19944804c5782160cda3aec4410eb931561c488ee98a70f3c1e886d2888312bc22084b08ebb1d74410855898a312340b7854d0a6214ae246852b095d313e0708a44989b12c41f087529897042c0a14873801621ca624c16d06d9311e117810b067926ee4c589ba988b073c48249ab801626aa621c03f007a0512620c40d0bea30fe57887ec95bb2b744074c3d906a17d24dfc939137d30b60858144983b18e43494bc7817e04d20ecc1d9039e23fa5ccc957002a002c009885296ab1f6c3cb4b3194ba12ca54ec3d30be926be2e786088b1b002c4d745878b0e163455a41f784ca175c0fb4a379232249433489b3801626ca519c013103d270e24784ae937f0054009800b108d26ee00a8013001621324dbc6fb06cd1ede07082fc84d7000c3db826a9367004c00a87fe935f0054009896a93570054009882690e7005443949a784c629da4d1c6b70d9213124d0c9ad13c222a453b499f8906172a129c22f0646042c0af825302c1261634585e10c91254635c8b309267215c27c883a922b216c284885691e728dc50384f911b51f2e169887705fa29443e5470f8e1e1512467c8e50a16275a451c8a3153a2342451c4f50a16236244fc89f11b6142c4e6489f8a12141446846e989be13843748402913b1b6c2ee86d2912f1b6c519489588b21154264405b80b602d243fc6b70d92131a43bc2d3064121ce009886490df0f2c264421997be29d43d587f70ca20862436c34f1731005e45b801690b722ac42d48599176216242bc87b10ad214e4458852909b224c4264847910e211a432c8a3134d20ee453883a905322cc414482790fe209a40fc8af103d206e45f881a8fff220c3ff47fb91361fea42ec703178d11a62348b548877227c21d47dd913a1f721e6c04b07990f0644a83c0880b11a4202440188d21002201c46908051fd644f87f48877225c21d4015802a10ea005c00b0875004e009843a802f26ec00b485b935e005a42cc9bf002d215e467801690a7254400b484d930a005a423c933002d20ee4d58016905326dc00b482791e6005a40fc9b3002d206e4e180168fff245400b47fb933e005a3fac9a3002d1f764d08016886b10d400b43cd879a005a1e0c3c1002d0f3e1e78016885710ac00b43cb8796005a1e8c3d1002d1ed63ee87b48efb1f743be4427904e109a043c827010d000e41380028ef7209c3bd475b909a1d6a3d8c85d0f611e4e42e87928fe321bc3fa475390de1d4a3c7c86f0f1d1dbe436876e8fcf21b442340bd8fce02f2014c7e700511ee63f387b88f1321943c4478590e61e123c0c8730f011f5643987d48ebf20a43af47ef9052206a3d4c8290fe11e9e429883a8f1b214c3f7453190ee14c20fbc87703ed1ace42d86b28f132164359478590ae1aca298c81f0a6111263ff8448884f1fec21341f78f4e07da3c0c7a903ed02f63c680bc810f))) (q (q (ReplayFast.packedGroup 6 0x15cc4dd46478c8e082204ac0951acd04ce04a8132964b02545b4400b812a002a009c0950025005604a8014815f02540574af5812a302a546c095168d296e04a8b24858b02541624a41812a2bd24fbc09514b527ce04a8a8c8133025404c49ef812a29024f1c4c1006e13124efc4c1098a2c5c650453d8a7a1b4a4edc55f02ef126c0bb4793838e050a08fc793023d262e50189070aea158c63249578aee15842b988f892730f645cd491981ca291246ac6ed05da2e723fac34b0ed91eb60858c2e8e37045465f446d80061eb410b446b87fa1342233c499079d10ce1728359062510a60918338812f1bb45c340958e3627bc04b80950866119c236898b123227cc4f186a508520cfc1a4834f06a6255c49c88d5059609641288c010db20b9418980ed01f60df43fa83b704f21fe4218c6c1041110a62148c011b3d10a63a3871b0862025c04a843308d610a423689f7027e34a4682873b14aa1ad44ef83b513b61c8c1be83830a8e24e468988f893c7262c3a689e284ab0cf412a833698031b9c69445ff899213142ff803908360fd2433c4ff07b2219c3774b078dca33b2538c5cf07fa2c1c416471b93de1c6c2188c03123235fa4f5c50b14d2327248cc74b13151c6e48c89ef0e3610cc2148c008e3727bc30e89eb086210cc4f38a710e3534a637f8d288e371c6c6d089571b4a368c4fb4da58dce34a26d1c747131536864c58097012a11ac2368315076a3682538c5cf0c960df44c589390422368c4ab8a711b35368e235846d17c6367a6d0c73b1b3f1d1c4fb4d9d8a8e170a6cdc2d306820bea6ccc1ab0285365e03a898c9b2b2a5c0a14b5789d2059a08dc0e701aa2d5c08d4d9394922b226c8c2d30ed9270e06789c29b1f12242574d8d8806139a6c5caad0ddd362632d86830d49361e1ec84ff1a213546341873a98e70ba4639484f810e213a634c6531aa1114e300845318d1304624e8c109b0b1e1c3ca811e9b07354c19a820905620eda6c0c6670cb6319255bcab7064135fe336865f18c91c3e386863f06ed05de0bb870e9afb04fc6aac6d70ac21c8a60dc34b183532fe1a18cbe9967003c6594c9d86a23272558c34d189d19ee24a8ab08ceb19d4217867a99ab0f0c6aa4c958686335253bc03f14ed30ee2318c9489cb139461d4c518dfa31422c3c4630b0d35ae1a08d6a9a5b1b7c69643e387860f8a659c011196532661e38c9898f327d463c4c7793da31da57acd3d15e91e6e007879a9a2b0d1468a4ce989d633a264ec2d5193907de17081f6974b0b245d24ab18dae2ac269dc6e71a7534163728d04974f1bb45d34d5989da2d4a51bcc03146d329e28d8ca68eab1bb43aa4c858dda356262ec1031909300e3318c5c9367198460149858e0e26124b8c919136516364b8858c88d3012c234440580961012201c04b080535ee35f86c105620ae43244d6393ee002c6b14d798b9e122c1fe84eb07b2182466e84b09aef13ac1fe848b0b9e0f642fa882b10661f6c3d48a6709aa1034258810b009a03240b14d75902220aa6b9c0fb1ae308a41894d6f969e04da6b6c64f0d0135ae1cc87ca9ad30af455a4d678ab6159c00a4d6587ba08542fa4d6393ee0054009881a994f1b0c35a8ca69ac3112c2434ccb8fb62a1466584d4974b08945d24cd98c96336220bc4e7082e1382559cd3d15651006025840087530bb412083a90669357e36884dc9abb0d441a5892a9ab7036c5d0479b80221e6a6acc49d025e139a6abc5cf0ecd11ce23984109aab0f5c1ee8a589aa70ce40df83349aa30f646a44d4f8e160eac39b478185b6173c1198265041a18243c088389a9b13543f786b29a971fbc4194d498e3221d4406882f1911351e2af85449a8b1cdc39a81c30b4d350e24c8d410da20c4a6a0c21d04520f3a69fc4c7098a114c1fa4d3d808e012419c4d3b84820ec419a4d398192082c1894d378c821b4a3cdc2ef0f351fe617787f89a6b091419c4d27818a349a699c21d0452206a698c2ef05e22132697c3e10f1534b626284c101e60f2a695c99b068e259a5e6cbcd129134a6236846b0e69349e0dc81349a4b03e428e84c284d31fdc134876a956314345584d238b2e1c2439c4d2182c200ac0b24a6d94da0c0268fc5571819347617783cc95f7039406c88d68eab0bc43aa49ab87560e4a47cc8f913550cce57d83329a37125428686d70ad2329268cc2b1056a0822635c7090dca31aa099c43b002600541e783cd1076166c37284e709ba14540994d17893e03042a24d1585a62dd2689c0e5173d344625886ad0be133de3578cf70ddd31b61a282d31a1117462e88c6c99ff048c56b4bdf82561bb42888aae911f223c4b447e990d62a6c18143e397be1fa41f14cf7949217ca447ccf7111d33f61ad812702c92d3e0b381b302c5232626284c101920f4c56f8302911f2d3c67e834f0e9a25dc44786ef10d6218454d8af1060617d406480e501b20f4c4b988c90a36130c2b48ae799fe25fa447c96d09fe25cc27a8975092a142c46484e9069e1d344bb8b4f19fa223c57382fb05a6252c09586e90b363442573c7c314de17cc325874b0e8e25fc5738980969f25b4108890f169e25cc3a689770e961d1c4bf897d13021bfc3358a549a231d1c4c04b4f869e2e4c07283d909fe21ac4308a9b14ba2d3a52ac6d714a90a861508d0f853e181a587c6e3161d) (ReplayFast.packedGroup 6 0x146ee4e25801e3892233c35d08cd37561ad8dd4825b0bc40964cc78a3a331a71cc3591c7135ce1ae8d72983f16b460f4db78ad236da6ddc6d51b75379e3728de693171b9c4c54b378dce2cda610c6e3184137063718dc09aff19ac6bf4d818cca360222bc4571c9131ce1728c729d6f017c12f4e2f86fa38ba75ac0d51d670b6417e4eb1808e04c404c4eaf99260c8265bc1cf01b6050a3aec6a90eb92dee3768b7a972b0e0449245018a02073c06d8cb717293ab631d85e69d57192c4164bdb89162e54404886387fa1f6c5ed886283ab07340ea4ea985a61eda752c66f12e132fe009800b197d39f62ae88f881e3241c0788e7c987b0f0c1e485f082e72c5c1fc402980da084c0288029187904b60968173018d1f561ec85cf0faa2bc475283669d4f15b43914e8786923a1a752c82d050217d2751c34912c93a861a488c690c72a142e789af10c6204274fc9d10c4e289274ec51f13e605840b381271b9d3a6e35c86c70bc635cc6294e9986fa25d274bc21d10b13a562aa83df0959399673289d49d271b043244e91880630d44e54e8f878a0f243024e8d891613ac2354e8b8c4e2342744c62311b93a1e1a7892a9d0b08a44134e83891613b42574baf8dd62eba740c223043a08a43ff41d583aa1e0a73ece7d120d39fe1ab89649b0b0d4c471403f807e361273ec10110b11d763ae8aca9cf708a410e80169aa7354c592825e98af0d5c62b4e7987b230fa2b2c627126905de2b281769cef264473ac749133139ce1518606900f0f645ff477d8efa201a738c35111951566247881082e3123424781708a5b110429685589cdf1e8c035818a9b1f1b4c2a38d8e9cdb0f7c25949398d620b5c16c89390ea61ddc02b4e6b8cd6285a60fc509183e235a157c0d5055e321a734cadf1b35399e17580ed062536ee2ee8dba99931b5c24b8cc89a871b7c6a14e658c4e28aa71ec0ff08ce38f424c8dfa9cc70d742338e3c9c6b003471a4dfb862608ac6fd4ca39946333a730c90d1cbf084472eccf716e92b0e56189c89cb7122426e4b9189fa2e42655c1f304712c8e07383e11646039c6554e5994ce1aca643c0d5190d186631186191449395e491861d124938d61ae80ed093a04940b180650dd1387e0778e3485e70bcc70f4e55901212b2729c12909bd394632e88729c9f0e241c5890a9abf1b146af4db78ac236da726c0e514c9392e01f80410649392601983f49c8f24841ec89169b272e4c1ec8d929c8b0f645644e439a7e00e426344198832100a720c211060538fe172835b08ce38e471e446780ca017402280ff0dbe0c4c10e822b08ce34fa71ec0ff0dbe058c1898d73008e08746a083cb098d38ee11e87f90bbe360c1b882089c7303b409181629c6f0d6c59282cf024e290467e4ad795ae03f41e64e3581fa21325e4c6d701f22f22719cd5909ae0ff44e44e3187b208443ab4e2f8702242a5a3c561168d38b613082089c571bb4095816302c202ac5204e2988860f8a70fc7050dae1b4a68ec6d11a3a2e9a5bcce1f16f1389e24980b909a9389610d825f05860b2404c4e23849a326a710c21d0452216a70fc7450e8e264270ec7530f5e08da70dc21d0452213270cc21d0452219270bc21d045220ea70ac22f1aad384e07d83129bbb017407a8ddc9c23188c4a24e0f920a19ac473486f879e21ba706c05f03c205726eec15d03b7076c6ee4db58c4e28325cecb9d1b6a0cca65dc5cf07b232ec2fa439194a229741c84e0b87fa23d2704c03f0086135a6e7c0451b9d381e33489be9c0b03b407d884c9c07223c4bc4e01807e010c5fb88a4874f0a8c1d34dfd81f237f2614c3cd09cd2e461ec8af114ba30a45c84dff81d603d441d4dfd81d603d44324dfb8dbe0c4c1148d3e9bf30d5c12282e50bc608746c14b3b82062cea6fbc0f3020a314a6fac40d014601526f9c98f0e9a281a6f0c00b002a37826f8c74b0e9a28626f7c7070e1200526f6c74b145537a61ad8de89bd7049c58c4c218e0e30826f4c2450665379e38485a10e6937961b882749bc7070c1da4b3d8a222cf26f0c01310ad377e0b081670252017c04c4ddd83c202626edc00b0026005440f4133801604ca672c55f18c91a463488dc48ce315dc67246018ce218026ecc70907dd375e04c8af50f8d375669e8af514b5374e1cb867d1ba3160c39d405980b2059a6e7c0610131373602e8d2102c602bc01a825e87e700b41f94dcb8b2a358a6e4c6250805371e37f873498eb140c63a4dc588d2185204ac55b0129370e06484c29b831a2c2f086149b7f285430e8a169b7b188c5124dbb8cc2180244ec707113936e64ca861d132d36de2b98dac93170eac176833c92af128c4ab898a9b6b090404c4d1d85e2347204ac5670a1a02540058013079a2a626d9c5670a322cba5ddc50d177536c628985c89b471b542b68da29b5f002c0098015107536b6009800b002a216a1f7c3ef07d636ae21d8da9802600541e54da78026005400588289b4b1b6c2b98da38cde2c4a6d0c5df0da5367e3438d04966f0bb459b43ff8a260ffa6b3c6d70b36125428685690cf62ba44f185c5017e066c0834d29817e041a676c3e9098532fe00a87fa98c3265c32e8c6099432bd439c87370b4a302e3448098980327bc2724b9d808e01241994a9395262e1a5cdc9fb0ae223ea5c3c50112712da63838c64968f)) (q (ReplayFast.packedGroup 6 0x36b4334847d176e132c0a1804d0216095435e82ed0af21c8c1c681eb08b60b1405a4021872e1d1c62b84a5168a257444683a1073e0e5c3a38c57094a2d1445586e5069a2c9c39c8737161e169433e8689142a026404d802098af22341a6874b0a06315c6cc8d9594d22ac262bc503111a0d3462b82d11aa329a43db4c578e96140c44680e1069a0e5c62b86e71aa2241c78781cf09160c7639c8583063a32d26a8c74b18ae0e5c09c8f2b1e1d315e3a58965111a315c08a8f0e98af140c070834d1d520ee46ca488d86a62232604c9770732257255dc39912c9223677c8f23111a3c2c77c8f23111a302449586e70e8e1294277848b072e04e469187390e6e160c55d88e9039e036c65a810b128a315c35e825498af1a0c78e89be9577129437384a3128a15c439b8d23110e1a0c55d89be8af319a42bc8b1298133be4791888d07320454496896f89de0e0c78988e8911b22341c483970e8e1b9c25284ef09161ce42c1896f16a60ee43ed8cb510be036c526496f8dce0b941cb8c56911b22341be8f1707323c32446cf2d0d861d1c1c485ad094a13bc1cb8f3707320e7c1d081151aa214a42ae85970a8a05a41be8387181223b44b7888d121e164c0e780db196e20943cc8e6f0f0d35461cc8d511e730df44be4d5187320e241cb8f3106fa30242c685831aa13cde36c88eb12c6036c7988f350aba165c39186970e753cd64b18b990cba2c4c799c547173d3cc62b68bd69e5b1d1c1c486d9094a0e5c39c87371a46160c1be8f29181313bc1cc8115181223b440e8771196d3ca64b186831e3a2e6278fc43b1e3d3c8e77c874b1e46251a793c2e5062a39fc659822b01e20c4a791c74b1e461b9c2778f27120e3ca47894f279e5a1d2c79184ef072e37c477dc7070e12319451586e711763bec2c18f2702162ed45a94f2785ca0c547934f2d8e963c8c277848b072e3cb448381cf01b63cbe17286e70e72160c62b8cb49e5b1d2c791839702723cae03b8df09e530b9418a874b072e042c793ce7f066d01de51586e7117613342518c0b0116079424187371a461a0c632856f00ed3c9627787390b0630245dac7db17693c8e3a58965022a13bc7918f13120d3c8e3a589651e330e6478ac37b12fd3be62818ef907320e5c78a8f19127a256c50687470dce1b6425287370d0637cc790cd231b5e3c76334856d16253c6678a8ef91e320e5c3a384a5168a3c2a78cc3970e8e12945a28f190712076278cc39707323c7478c4f1f80263a6a78ec2e50e8e0cec36c84a5168a1b9455b83570ff2042c0978c5304520c4c064814316fa21a4593874d1e37189c5c989cc9e331d1c2528b451e2f1d344ae4f158e96283c787874b0e121c1c6328397145637c42cd8efd0e76241c3438b4102163c4e5db8cb69e23241c2b78a189e1f1d343a58a0f072e2d1450c4f098aa2063277cc3970e963be47848f0d8e9a25da784c74b1e123c2e3a6893e9e131d347844b3196622182784c37d14313be66cc8b45141e3a6449e4d998dfe1c2c4bf4c4388c63be25aac4ef099a38045aa8c42998706bc78441a5834a36622eccd0719863a3218ec10b04a9043655a85d914ed008675487c516fa1ef454282d301c2050c18e810d0c0e1ab42eb802113413c260d281ab19693c1e0708ea909de3c1608a8d949e07122c780c11519692aee23c87370d121ce42cf8b45181627bc03bc0771576267a77fcbfd0b853bf62cd873b1df61a1c0238b409df711e42b7873b0b8e1a244f74d8d93de15bc4204b418b361afc3648b411b193be62308cd313b9302e39c87370b3e302a60ac07703412aee2918b251829190e29f8aba81bb190c06e4ef7921223fc48289031b3e23f277ac62318dd3bce1e485f4954b25f4476892d07162dcc487821115493bc61708265169934be0508ee51a5d3bbe27684ff13953bb6381855d18c53bae31389c89dd3187c4e94c7b8be2111c256454b8a9631ea773c10b0c893b9641682851c893b8e31389d49dc318745134edf801a001442b4edd8c4e254a76dc2e506b2025a76ccacf10bd3b5e18f8321046a08cc5314bcb9796050c1df811301420af43c54dab93c613041f28daa9527122c5498ab0992b073c06c8c9496d707645b588fe87df1b24380870307dd3b5616d876c97972f2c1814ed389ce2a9c2a2476f8ede200423a4ed1820a03cc42d4ceb822a2a0c3ed8cea9d9f03643e54ceb99d61db2766c9e31a593b2e08280f310513b2608280f3002d38565428e149d8f115c1fa8455053133b607e8cec9d8b00e41e543ef87de1302761c2ef108d3b0622b81a080b303f402c4ebf80ca017469f4ebd820a03cc42b4ebb8c4e272a74bc2291d2d010e02180410c1134d617286448f6b1ed44284baf8ca217c205dc6eb048a0cf201fc1a7017600fa5a4c357175d19161ab86eb1a69081e32282070bcd2ade1ab8b48868f0d1c55b8cb69d73144c2014445896611140c94e9b801600546294dcf9b9e1072725c6d50db22502724c37d1255035e1c1838111cd00a606b80289c77087c71d4e3d86ba38f22e8c6df0ba137563738dd4927300f449c4b599c962d62014c3dd005138ee1778e3a9b070bbc6c14e3d8d823a6a6a9cd3d1aa537ee36f8dfa93bf1b5c4ef45d186ba38f21e4c3c90ba137e63758df89b9b00146e64ca18dce32826fbc6df1bed0abe16c82ae9bbb) (ReplayFast.packedGroup 6 0x11b45f78bf08ebb1bec37e875c97e30bd45588aa4979b1c6c5034bc38a9e39b25afc8eb1d52294c52649db93b6258a277c6e5168a166c27781b51b8e211615c83b489df1b945a2859b108a291c6e385c70d322d7a236c46d09de3c2a58fc49b0b423b4a277c46d11d201a427786e7128a15c458988870af219744df8597163e371a277c46d00d223a401084ef12552d7e227848689df0e0c49682db0ae22c4c44389450af219744df8597163e379c49e84ef18bd2c7e344869913de171a236c46d163e1d3447f4b1f871201a24fbcdad0cba285a4f3c9b313ce197450f48f7836a0ed2236c069071211b448280690712293443088f701922d7c3738747071229344308af10a0612944fb848b05ca29344308a5d06ae188c189890104160f644338b1f095927de2d684a511fa3bdc2cd8c7d17e22404416864b13ee1c8a47bc2e50dce2bc452e85030e8e0e2425288f700ee2d7a4fbc56d1cf923de62c89010e4627dc6c7446d80d20e24482874700d20e244758a4d10c22bc452e886b0fca217c542850311ee21f447885ad094a008409c8bc311fa3bdc372859b1a0a31f433e8bf11202173c5e686050c0e033c06f83fb046a08cc5838ce70a26075447a83bf1c8a3b942364bf19b463bb447c4bcd80ee173c47a86050a260fec5834bc38712293442f8a8300421fd41be82db11d901de1ec8d87163e12ca034c0690e96241c6f88947178628ac28181391aa20b546cc897f075601dc5e68a0e9787251c5f88964947f11fc2cd8db0904b160c7464593904a164a4edc71b14190d862cd84cd0e16276c5a28d05075e0d823eac05300a23b5a395c09b00ad0e767558a0881e30eac19a40698e9628ac395874b05ca0c5473f86e70272241c281837b12fe0e1449387d5099a32cc07883131d2e02dc1058f271442122c69d88bb1be227bc66183b315ea2c9424186ef10d621843dc839d17860af4131828900d2096c05a439d95e2120c64185d30de217cc1ce864b147d2f0e28186ef10c22974241809b091613344de89f11172128c09c8b690f06044c6064b6999ce31323eaca2b117634ec5078dd70dce37c445d89ef0b3621041cd839d0abe2da2395c74b120e0dec1c2892712ca25fc6f68df105b6140c48380210e56317c507472b92ca25fc16d88bb171a2f342cd86f10e121c1c3958c65178615bc6c0881514421f544ea439d873a157c4204cc39df601da63cc2e506ae34f262fc7730fe930366068c5b8b0631465da84d2981b2ff42e44bed98b6148c2e247d58dde21843ea8ee0971b2f342cd86e511761cd415c8683076a27bc0dd839b171a31925e6c6e5168a348c77e8b6897870e6c23c80af0d492e3624d8d46873b1cd43418f1f073715bc62f436393de21042af8d8d06c31a0c099410d8e96259204ec74b141d00863a3874b004228bc5e1839d09de1d1c3a58021145e0e5c1a9809d129204340c181cf1e0e259c51683610c9619ac3328929071a288c176821116e61f143e18b7d14de32dc5ad8b8c86c300843a3839d013a252408683530e9628bc25287230a8e344a086c0210e8e0d4c1ce84ef013a25243a58a2f12120e0c6ca8980813b0e7401087470e9628bc252839717da036c1be8387130224a41cc8967145a02742a38cad0e46288c32582e5169228a42e78b2d176102761cd8353073a122c27780db1986073c3a38021138227d445e8c0d1012204c3b887a5196e05245e6819306c605bc1b0801b013a01bc086881097db00843a389090e8e1d2c0108389145d2f360e780db03190e761ce80210e8e1d2c5178bc38db21b5451180210e8e25242818bcd0e9628bc5e18b73156208444c0838112512f0e5e68a68971b28a408580ba873b1d340108747073a25240708bcd14221d2c5178a1b178628b432e86691ac615745c64bc38e8e0084281839d129203845e6874b145e12945f68722873b1d1c010839d178500fe06d8771007e05221cec35300421d1c3a58a2f0712242406d8a11073a1c845c6c5030e8e1d2c0108a2f171a28b432e8dcb0c961994511881513ae2b8c3cb479988fe170a3cbc6ef1492361a1cec50300421d1c3a58a2f0712242406d84a506fa26040e7839d073634ac39183870a8e15b42ae89291ac618ac3cb8df302911e5e3cb87990f4629740c98c5100de01ac63c4df38a060c54010874713ea00fc43586ee807f036c0e787710f4a32dc0c68193013a00fa695c0210e8e259c1cc89810e9628bc1be89491a562fc61698bf098af15b43398b12911b15c41c643a78cd223e2010c3b9004213bc245874718ae129444680e1069a0e5c783874d074e1b9c39c8583196a042c54584cb16ff36544be4a8b8e8e12941a680e1091613bc37387390b0632d4085873704aa13bc24580e105a21af45e985471515132e37382ed04a90e9e2778c57111a03841a6895d12c60e9c35a8f311e6a15747768b1312be192c3358e60874f315c1cb8963161e25844458955111a03841a684ef0916330c5aa8747094a1cdc6918c0b0cfa3ca404d86d512be173c377885f10d62a1454d860715620e9a010c503077200843a38c57094a2234070834d072e132c4ad86e71be61cdc50686831e421af412a810b16fe1bba265c34d08fb29a475440218e9a00841cb874718ae12945a288ab0dca2234070834d05ea04e459387390e6e32842d085a50d06)))) (q (q (q (ReplayFast.packedGroup 6 0xfe3a384a5168a0ec4373859b0e6a1334281831500d21a4c31c87230a8e1bbc4f680db039e0084435857d0fca00fc4a283bf057a0e1c492426980d2060c086811f0e8e129413487d50a061b9c06d81cf0042128c09c831d090629ec27786e71b5e3c7c24582d105ca0bb44df8bd3071a151c58a431d84d21f543738347011e07a418e8c7d17da157421d431d8faa165c21d865d14f616cc39142698faa1b9c2cd8b4518fa09a478f8013002a002c368832d185109a65a283ab0766105a08fc0690e96043451582690de21c243838d9918ca047c770874b141e11e44de89f11172036c2518139063a288431089d50a462e4c42f8b9f0a8e1f6c41285c2863b122c28180db039e00842e786ef10be21ac4308a850fca1dc452e8c8319020efc65b814916d2028415081130f05047e30e874b0e121c1c6328d991176140c3738315144e0c7408f864b1b021164510883713aa1bbc524882c823f1d2c51384cd137a27c445c811f0a8e12c218ec59b15ea2d0439d86891d6109a6034874b1456140c08680db04d2283c18e861b0c2e27545108ae31a0d0c7603481cf021a1b9c281874b145609a450788bb068e122c06d8a27063a25fc2228b9f01b6140c3a58a0f0042073c045852d0e3a199c245854d0aaa11b43d187c08fbf362c3f147a3813626f44f888b90b2e316c6328d7f022618ac6b489268ccf192c3338a210b9e2cb4771471d89061d2c50780db094604e43528733173e151c77f452d91762c92222c0690e9628ac1348a0f0916140c06d81cf1e5e36544a343478dce2bd4605431d941e1b9c1d582ed063909a6034874b137a27c445d88b90dce0c540c184cd0b362d146828d9f194231f41d983ab0cfa289c4bf826918ca0d1c2a3811e853b12bc3588acb039e008414e411f8a06036c0e780210a5a047c3538445159514b628180db039e008435786b1095e11164048813150a1f9401f843d85420efa08fc50301b6073c010811f0a5a0efc3f087a314ba1112134c74b144e140c06d82690c9611643338837144227542e783d90be220c43cb4269887a1d2c513809b099a26f44f888b90a06036c0e780210962151c134811f0d4e2b2c4048813150a1f9401f8d0f077d09a63a589bd13e222e428180db039e0084134411f8136140c06d81cf004214b408f83be8a5b140c0e780210dde0a7642f829d10d512c6241859b0a06036c41b884113aa100c0548b9308ba21ac43083d30ee2297465b84b10216122427344ef8aba165c589846d8d2e1cd220bc55d068d105629684e6853b1f4c01f829d06cd0d1e24d8d9f0b3620dc2a2840305c332140bd42698d620b8425788130fca1dc43d2803f077e05240c982bd003601c20e4c4e7082e100a08fc7df0fc21f8c3e987a30e3a0d9c0e48cb714ba12bc4e1848d023e09a2099c2bd077d043603480210a06043420a813312c6276c5068945022a0d1c16d8f3882671d1c0348415094a1f54277813312b625544b08b0f0dc61a1c6818735076a165c158846d173125564aa8747094a1f54281806901b6073c0108bf1173215747768b1312be19ac4868aeb8dde21ac43087e50ee2297457883bf196e052457582bd022634ba099c069039e10543a384a50faa140c06d8133161e1b8c3438d031b8e0ed42cb82b1160e11b632e89848267140c034846d05b604cc4ba446d8e8e12943ea850300d2036c0e78021068e044408a89dd1352282c23689cb08fe29ec6d7855d1dda2c4c504864b0cd62474377885f10d6218454187e50ee22974578831f077e0524688829f1a5d29ee341865d0d4a0aec3e0c6ef14f60efa277c74700d2073c20a84a50a06036c01084ef12aa256c2458cc30aba3bb4589895f07020df4325890d125608445b988670f8a1f045be8a670fc612c41f08bca99871f5479a4bf18cba25be799872289df1d1c25287d50a0601a406d81cf09de1b8c3438dc70b2e25bc583cb07091636ba4b7cb0f0cba0dc44c244ef89de0b4c1be893d022a25ba583c5830b2e3c046d744ef8a0601a406d81cf00420d1c08a89dd1352282c2368eba882b1d2c2818a0f12ca04ce08a8f12821b140c03480db0e8e1b942cd810d094a2d146e382b9189a258c099897d11ee0b6c20a868b09de15b42ae8a3289df13bc58944158e8e1294626896313da26e42cd80db039e008409c8a2508da274c2898b07082a1722099c963168a166c3728dc7099a0ebc6618bf10266339c1be82d31289339e6d18c5706fa287c4928d091289330e31c86410e460dbc1be85470da6251424482d317a531365a2859b0dca371c15c8c7d1b3e1f5462688f7076a28fc0df840309ce1b4424d8f1e989b1f54372859b18fa2d1426683af02662fc62ae849b06e615123eac6691d4d04366f680690faa0434372859b0a06036c0e780210e9625fc16d834702162fc436484e709c2144c606c61d08052fc64bf82db137a27c45a28d051b3e1a2451388f708da208651f89d48fab0434034874b0e16367c5138d050cfa1d7477186af0a062e4c42f886b0f432a143b88607063632da3aec9bd13e2036c0e780211dc611b62818b9310be21ac541877108d914b675c84e088db1f540a4406986a62fc423680e100d2140c526886b0afa2a6c2a38b7315622c4c47680d7042231620b8c2d50eba0d9c1b482630f0e1e8441081710a5a2f4a5f8c0690706) (ReplayFast.packedGroup 6 0x4e44de88bb12fe241c1a3809b06c6316c09dc13b087a0d821b1c8bb13de31f45f68d8d19c90d8657885cf0916044c53b87630f06320c42886fb0dfa1fc434083df0c0e07cc564429d807e04d428181d50dde218452e8d07053a1b642b2429d8a061bbc4308a5d1a0e1d2c77141d5807e1d2c18e4135823e00fc3a58268821b047c01f8021021a07544ed85030dde04d4010803f023e04340ea83610e361d2c14e80e110d6218454d8a5d0f6e341c313877e826b047c01f810d0e9600840ea83610e36259414e80e10d6e1ad439c8b0f0b0604d44b04361807e047c08681d50a0611f44ad410d8e9a0084086832d8db237c20eac11f007e1d2c0ea828394561b644a241d584d2122c28186b70d6a075436c892b022a0a0c4a1868718b6371a141c5030dde217c3ed8ce90ac90756245850312ca0454792828301be0754513868718b61cd20eac115117626f44f888b90a060084377885f10d62a0c3ed87710eda0c947578ce905b608d43bb897f03aa2a3439581468507045428184a302720a0c2c18b9f0dde151c4358bed0ee21e4a18ece4b18ce251a141c1150916140c6284269927a1b6450741eb8d6e1ad439c87370b0619f435a86bd0fb62a142698c470c0d062e31389d0826b176476e406999ba01a208fc18b0e9a285c0c5803f023e1d2c281894514561b5450f80e10d761adc35a859b168a371c33e82b904d2144c09a8ae903d63ac437784811b3a15f2134c5030dde21ac4308a9b14ba1edc3588b870efd07ae070802103d6042c02381bf0f9602644b0809b0659062e134874d031600fc3a58a190daa284c45589ad0a061adc5db828319421bbc04d886b10c22a6c52e87b716e608541088939123e0e2c5b542838a0611f44ae42698316047c785418b8a061d2c08f84cd007e1adc35a80210e8e128c2d6859b1b3e341439c81eb0cfa1a240df810b008e026404d828301c21f2c0c585e90dc20c741d5832d12f62ac43e28b7d196e050c77b81c704d10cb607085030dde217c4358861150a2a6c3b88a5d1d1e1edc5b98145042a24e218ec6890132140c1b18f1316bd062e2cd86b71b3e07ac08586b50e7231f4281829d07560c7436a818b12f232dc54b8ab0863b0384281897f15621f145288b7d10c2050c5c981c710410a764b286d512bd0a0e28189470dde21ac3b88cb711d227bc134c571108107ae35d86b50829047e01f86d90e9628ac01f86d90e961b74510811f0d761adc35a8df10a0622ec2cd8d9f1a0a0d1c63e8a270cfa1a2424185cf0dde217c4358a850ee218141fd84e7021632dc48381e51b1a33942e341a78c3627320c5cd050d12166c48088af13de32841cd88410abe376a08fc11f007e1b646f641358d761ad41ff413395521bba08fc03f0db237c401f86dd0db21adc6cf8d05023e19f43a589651442289c28185cf0dde217c43587a10eb9047e2cd8d05168a1a243a58907171a22ec1b08d8d151904464b28ceb141d04364ae8bcd127d01a606d8d1e807f0d4c28187df00d200fc2818b270e8e37c425280db039e060c01084a3077e0aec3a689ad13c222ac08886e7021a2c3c3438af50e6a186c04d8583026a273430b8b13142619ac33489f707b2247c6f38757057a281c109820d091629dc65a4111804201a40e7874d077e0aec01f8503164e1d1c6f884a501b6060c251811112ba2c3c37186870e6a160c09a8b130cd227dc6f38f03140d04363ef80691be2036c0e78021077e1d344f08a15021a192c3358665123e284c15e86ef10d621843b887a514ba2bc465b814916b634441418d2f034e062a086c9e105760c543a380691be212940c1813903d6036c0e787230a8e04341d589770dde218452e8e83053904362a388ab094604345cf8a0682231d1c034803f1be2129428180db039e00841df82bb0e9a2c9c50a895d02221c8c0998547023e128c0c1813512ba1d1c252850301b6008437287350d1209a40e4810b037e32541da837d127d09a62a38489147504d63998533186215ea088c9e101b6073c325866b0cca247c50982bd0dde21ac430877114ba2bc465b81491a220444697413391561d1c2528183027207ac06d81cf09461c8c2a3810d023f281c08a8e83152a32da086c6e50e6e1ce42bf86890b4a15ec04c844d08b602d4026879f0ddd02ee59286a4807f043403480db023e09a401f8a0d1e6609a408686e7023e04cc18e832d075625f401f8a0d09161d1c25280690a06036c0e781831626105c39a863901760e1c6ca8944817728cc1d986e700d2060c09c867714be176c17286d3093e04d405d44178b06165c65a8c03021602ea196cd23184228ca18ec10d023e09a4099803f141a01a40c18da318ae287c05d810b0a023ba205dc0bb1a6a297a05dc2450176262c172838c826700fc5068747094a01a406d831d12de1d1c25286e702661ce439a83b1183904ce24588b70e8e129428186e701b6073c01085830b2e32d45198c03022618ac31c89250e6e2e7c3778af50a9a1554435809b18ee1f94099431d944a27b4281806901b6073c0108da318ae287c5758924807f1d1c25286e700d2036c0c1859b168a1cd41d983ab007e1a2c18e8a330aba126c2a2817b05e232143088c6a863b1d1c2528b45116e2bd42cd85031b4615b462b847b143e170c2e38a5f0a2602bc05589d307b21d5c122835716c5)) (q (ReplayFast.packedGroup 6 0x3e45bc838d0e16153e4c586e707562dda04ac4cb125e00d442680ef11960d4406484cb125e082c1818a5110c200d442680ef119602541168625130e030e28586ee812b0254265892f0192082c1818a5110c21f0c53780ef1196030c2a48227070225a416a845b130e153c4c8857b8a121bba2a7c5690a3213041e9861f16050256265892f0192082c1818a5110c203bc46589990e92264404a89968a93132c49780350192082c36b89990a92213407788cb06a21d241818997132229444308095812a303a2a4c6db13261b5c265892f0192086c1ca80f911960d444cc820b0436244432983030f8629bc5ad8db8812b02544c784f90ddd14b63a089988a03143466744ef885a10e433c44cb81e6386a23ecac916b60f4c325865313321b5c23e44b189ea1bba255c6c30d6a127e2b484c088fb15a452a86c9098111b62cb855d1081116e1a8850b16e9111611e8e2482e31b9c39b86cb067a0cd4085833f176a135a06ac3d909f61bbc3ab886101aa039c5788171172110f6163827704bd106e6b781628487090c348424992ba0d244c841db82061b7c17286e708360d5c69e81db1a8613220edc6e705ca0d5c69e81030dbe0c4c20d81db044217ec76284990879076e08182e50dbe0d5c18986e71a7a106c0ed83e51a8617fa0edc10305ca1b7c1ab831300720dec20d845707ea10b422581db04910c9e1d88327041218fc13c443d899222746ec86d2883715ac2bb8df11ced0ffe17283571ae10ee624b85630495076e08186e705ca1b7c1ab8d3b18f20c4c0ca819d03b627bc6a18229043a1314264886f158a04bc20d852484971c242a242498dce0b940d08b8106160cdc19c8d3d15ea092412580b4873f07e4559432583ce2de2099c4f50266355a0f5c6e51b9207aa16ec465109e1a0202bc0571be10446313889e80af0ffc3a58ded124e259404a8a0f09f2015c4a38d150422188c51040578e9637b404a8a0f09f21bbc3a58ded012a283c4b2885f1506015c0e783b9120e1db416d8f1480af21ac3b887e510be2a0c50784f912ca045445c89bd028e050c00e839f02221db419283bf1d5e0b7414f82bf0eee1ebc11c83fd00ad0e7e00e8397073e0e8478c89070196189c5078115117226f44f889d50802014c3b5878314ea324c191822f04662d9451343c5878a0f1c26a441785b60e643fa44158c4e228a14ec50d0b36125457483610b8606cc14e40958b361b940f58c7d012a20dc60643ff80421d2c501439b8d961cfa1c8c2f114850d8e2d0885c86c3143461b433b81b22992196c24d0ea90a7605881e8850708446cd42558dfe318a11fc1f30e9d07ae2868c9083ab3c1453241cd842a342a0bac5a302e9069e481861d120905c62a7854909563bca09ac74b1175047e11f8208821b1d2c4a34077980628dc32e892480430d4c3a38021145a1d1c0108077021a1b644a486d514462d445d8410d80421d1c06fc74b145d01de0108747145a037c4a480e10e9628bc25285030c4601dc51140df8e8e00843a58a2f0a0628b431183891446242406d8627094a00fc4eb4077976200fe377886114ba2bc403b402186a6008406f810d0a0600fc1d58b7e807f00fc08680df01c204d40108ded0a061adc35a873916fe160c24584cb021632d41c18c44804304d406f874d05ea043401f84a303aa17a4370802103d6285458783ab1e1a2a4c0d3402181be140c6ca803f021a037c09a81d503d600841d983b1075605c417a84a30bd21b8408f8139111e25ec476857103ca0d8a0b8c6b7068e2fac0068005001e22cc549861b0ff500860f5803f01be0bd425181d50bd21b843a580e1026a2d543a6810d0a061adc35a86bd00421d1c19d873918162c3c5458583013626d44f481cf039a240c1c5892304222dcc3de87c50fa61f6c533817116a625ec08584ca83d700fc06f82f5094607542f486e1026a122c08685030b9e1bbc42f886b03d62a6c1d58ab1111e2a920eac74b0e9a00fc0ea8a130daa28620eac0df021a140c01f81d50daa09541d58d9512f1095601f86b7021a1b544578347011604d406f811f0d6a1af409c8d230e6e2a2c34181c7039e09546ed89011a4e2f1c2b68c1483ab1d2c06f810d03aa0eac4bf8bef1561075601f86b7021a1d2c45d83470116037c09a848b01c2140c08f86b50d7a04e469187390e6e160c341825518ca042c6938bc709a632d440b81c7039e0e444838547182904d608f8a0d0a061bbc08f803f0e96283c36a8a0901be1d3450388a70d6e04341a3809b13520384281886b10c22a6c3b88a5d0f6e2dcc558821512ea24e41d58c2d0995037e01f80df0e960a0a06fc74d007e037c196893e81bf075409a848b021a140c08f803f0d6e1ad425181390e96037c09d86870e6e0ec41b080db053a221c4a388e9068e15c44f78363933e186c291429d8d6a1adc343829d0e690d861b086ef10c22974683861b12690d8635a86b70d0e1cd4245829d8d7a3b9c62d413b944e1b644a140df83aa04d4245810d0a06047c01f86b700421d1c25181390b9e1bbc42f886b10c21f6c54281eb0fca310c70083b107560a7406d80df06c21b644438931125a23a41a3857113de026c5f6858302762d4a1b0c0df01b6043401f848b0a06173c377885f03d60eac1d8811f0fb63804621886b0fca2a14430874b0d6e1ad401087470946) (ReplayFast.packedGroup 6 0xf92310ca27017625844ca83490c4119ee17a8995017625843a5813b144e0d241cc82db0cf6282c38788df0eda2a0c42f862181861d1c310470f8ad2146c333ca91098a1b44731462181822742308c2eb15c9182e38187011b4d07ae37287368177265417a80bb0e9604ea05dc99503d627fc01088df0cce185c50a88b30c161bfc51287d5068e120c04581e708da369c32e86830175183e0768b088c1726540f589ff0042237c1ac866705ca182c07b860f0625182e4ca8a2703d627fc01088df06b2199c37382e51206155c308870b07562cdc76d810b0246282c276848b0c423a0c064860b0625188640487db09a6160c39c4611872626540f589ff0042237c1ac866705ca37546b982230116017c7338445105107ae4ca81eb072b1d2c51341eb83d6199c0ed86df0c2e285417285690dfe1c8c1be8611072a19745124395872a369a308c66914490e5637f86e70b2e348c24b862083d71b7c33386e70c2e28540f585690dfe368c12a87230cc20e546d341eb8cce076c36f86e70c2e28541ab81fd045607ac308879b1d951b36264889507e91a463a389948ccf2654331c7471451190e32583d30bed188636983b310ba179c008817a8c2f1d344ca461185ca375402f808b06b21b9c36e8d731cce20a43fc84451355183e07b8501043a08a4414460b9ae60874414454986b60bbc11e8eb71ba914061ad812305e238346ea43ef89da13fc3a38a0b13a228fc51443e58dae0f9450e83ef18c628921f2c67b01fe237c36b8501116617a41f2886b0a9215d606189d087cb19ec07f88df01921b5c280849511661dc451283e513be100c4e88d1b0d7e2eec28584e3038e312a2a4ca2507cb20542ca829d0e02197452a432386960ff42a442ff8aea0f9469240cd819a3aca0d2c0650a220d6c376812b17be2bfc56b8162828b14fc5dc401f822a0384169880910262a0c3ed8a9b0ee236441918bf705fe05140a181a50546007c04f878b010e0ff43d98caa8bff0b5437c881089cb127409284e2896b1be41b48b4d02d605b44d3402d9a7e131c003802c8957124c2488c9919aa2eba1cfcd57150e2d6a0d5c323063e06ac08e422180120884229436f85d603cc6fd43278e0e34dc39b40bf829602fc654430b8cfa2b3a14ec3e907ca36a213bc7071919047e6ae81151d9d030609f862701822cfc2b486d70a32131436184c307ca1b442d28a550c721cdc39a859f0c7e332414e83e90932254433d811f06fa09dc1da8091056a21bc10e820884ef146426183e9098a12643688951076209dc1858327002d09de28c84c307d2131424c86c30da20c4c69e8e9d073e21ba08fc5190ad21b5c26286c309860f9436885a514aa18e439b863f19920a7408f833f04ee3a1c5ee892e84ef297c69e83b11801047e28c85690986332414e864b07d20f4c36b84c509321b0c368895113ce251403b811f042220d454d82fb05e60b4c4be8d4f12c5047e2fb85f1041608442e787ff023e248a060c627027e17fc13b8a2d0ad21b5c28c8a55053a030407c8a91071a0dbc2ed8b17165e11dc2558ccf03ce056420e804b080a182c546873686df12d40ef81e702fa0dba25ac5cb0b8a1204321836f86de22dc546436f8c721cdc362870e818329540608076853b15a436b8c570cc6176a060ca5518c2238413e8d670ad21b5c52a864b0a320d4c060838d033636cc2ed8661141a13e44a28a1f0422251472e8a1e818329542b486d70a320e0c14e86c50d8612ac4f183e5020e176c00680c10e1e1cc43088a8c853b1b5c1c18d670ad2295428c829d075e0eb41b784b50982126408380050056139404c860f0c2312042e1460f8a3216ec30744b587ca12d42ed863b0da5183e234841c853b29542b486d70a321ce439b859f0c72176c58b8b2f08ee07a404680ab183a182c20e42778bfe189c09f80ff020604140798b3f14aa0e1c1be83110612184400b85190ad20a7436b8a550c96185c104860f0bb6198431c827707a612d45ec86d30dce08bc310898f119626544c9894d09f2173c1a586ef149217c2310c8e112c625f45068399183509de28c84ab04ee1cdc39a81c3047a0ed2307cb17165e11dc58d80ab083a183c20246178d9a17946d546118ad21b5c28c863f04f2176c0468477163517fe2b48519092e225c36b89e3087210b4313813f14aa19dc1c38381071628b42cb8c9f10ba345c08381df02f517ee08a8d6a8bb710ec00a800b00260f2c1e784c08b4b1b5c66484c50d863c7a2d1c737056219222bfc6f71021075e2c18cf0828f014c0eb81468afb1bdc634454f95ba341a2a4c1150fb633ac6658dd309ad0c0656f8300805b00b420d44cb892e3782078c6e701e111f616d87d90f9e0c7c1b3822f1c590e560ff8cc11a450bce16a8a7c83ff165c6e341fd85ca0d5c4e341f986e20ac413a40958a92132c49780c90416025410f821b132624440fc81ff11960d441818a5110c22bf40fe41ff81f2146c1ca838d0e0a15a44cb86270e46277c24b8c6083fb1f0c537899708fa1efa0fcc4cb125e02540fe81ff03f6086c0fc80110a92032410589910afe03e45bc8395071a1c142a7894d05a60c0452888610afa0bca2bfc8cb099624bc1a888cb099624bc064820b06062944430857a85e716b41ca838d16f21bbc279898f092a1b94179457d925e0d441a288cb129a))) (q (q (ReplayFast.packedGroup 6 0x2ea236c6030d25091e30182468877185405d44058d0e02ea201c61301750fbe3018a7e8123180c2f3408f8bc202ea025c603080901263018694808f180c31440458c06100a007c61d0175001600283ee801b0b4c1a28a7d042229ca002c893008a012c380800f000a00343a3881b116e011c32e88870db21c8a022c04b0e020014006800f008a209c02483150122023c2a38617115615a4432884d14621d1c40d88b70d06197468288a709da122c0448887070e0df41da82751d261cda044c2d301111036281879c8097003c002800d0096198c2ae856d0875062e1a28d12811303945e9404b831622dc37f804500920c54048808f001e0014006884d0e9a22ac02388870db21f541be843b02f60ed42cb8d230d861512023c005001a003c0228827109a1d344558049062a28c412a88af0dfe024404780470ffe19ac52a838110ca0ed47268b4514a2229c4308580808f0124048808f0112012c023828314a22184313889b0dde13a427a84ff114e2c845634045801e00140068663008a15c41f741358a060d2c1918cf4808b003c002800d008a0e0c09a884c808b0fbc024800f000a00344b582db081a011406483150122023c1c4884d14620ed444387470732291440d813f0f7a29445a28a8310c2229c3fa86ef10f613b46fe440d809202440478089001e001400681e31dbe213401087470e96103456388b71176220c1c180c1195a0e244b5889b115e221c16d867a808b0114449840d8e960e2c45d404580920c54048808f008a003c0028047001a220c206884d076a1d1c3a5881b116e22ec37f8b45195a0e24457888704223454274815f12651036449874b070622ea09dc61d02750e56012840c83ff1b9458f413b87fa02ea024c88b00921b9c0c54049801e0014006804910b61d34426404987de0e541af888b0122023c024804702761b2c37f83b7067904ee007800d000a11b4432888b0092011c426802110f6326c007800d000a11b4432888b02762134010887b103602240ff86bd1ba907fe007800d000a11b4432888b07de22dc09d884d004221ec40d839506be02246ea87d50e56003436786d10e6210ec2ae859703fe092c39181ef0d32078c2e347318d06197463e86490e461d8c14985b318251cae69187370d0610ea236c00f000a0034236866390b6185e3a6889288db0fbc36b839506be003c002800d0ad221343a3881b027e030445b8b13195a1f5432e83f508762db42cb8d23092e092c0cb81ee87df04d444943959116023c044809117d6011c024898b031722fc09dc00f001a00143a3884c817726541ca813b01760e0449140bb8176289409d8617142a1c1452a85690dae062c28d87d518c619746d38497068f189c4ef40bb944a27fc3a38a2902761c143ae83ef0706240c05d866312c102ee05d89430c2e28541c1890301ca1c140c588b3068e30cc0f3846d1b4e15b46d18b83143a38c44e846638176250c5348e4c82771d740c58617142a02ec4bd873104fa04ec35a86630e5627fc512838d0c96062c30b8a150176250c3328b2b143a274410888668e57329c1c6413b8f0628943a38617142a04ec4e880c113fe04fc51480bb128625ec3ae87310f1628741798a5110c21caa09dc0bb128625ec3ae87310f16287410882d50c2e28545ba84ff02751e2e36a866392f61d74398827d0176185c50a87630cc51e0e512818b0c2e2854459865d0cd2369c331855d0b2e07fc344869913e6171a3b1c88d16251d7605d834f12851cc6512874714521bfc30b8a15124602ec4a1838b0cd6240c52a89ff01ca291452888610c2e285437f866b14aa27fc395c6ef07df062c30b8a1511660fbc27689f3141615d63448d0483171cac4ff8995031615d4513460b9506217c061460185721a522bac617142a15a430088df0176250c512857510d62a6c305897b07061c14481838118c603644918e41143915d63a385748c1702ec4a1860111be32745ae89030716188c30545758c2e285430088df018215d2395cdbd143a237c30080bb12862d4474f460191be02ec1a88942844f089c300471d839a1fda38dc517180d1c3e1a88cf708b51a4616a867b8422116a333c4950a221312305c923042228721f2c3ab11a902ee05d818b06fa289a0c5c74b132902ee4ca80bb0e9a285205dca2507ca192c4ca874b144e02ec010813b93fe29543a3813e817726543a58a2707ca192c17a813b11be182c05d8a1d0d2232b47768a2917160e1c2b6867b1b4d02ee46f860b13fe265405d8747145212946268a0b09da062a305ca550a3603fc43f860a831702ec4b0899506921d1c51484a5162631340c5848b14150f9617a8995017625844bd874b0276289c1a4839905b627a44da88b10c2e28541f289ff0042237c3338a1d0e8e28a425283891206289462687d5141613b4245818b162619746d385290b2e1bbc42f8861150629745788321063e045c38789d1007e219c1ec80e303e612b463f855514b11c3e28f87988317151c377886114ba12b41ec818a8ccf25ec30b8a1507ca0bd44ca874b0276289c3488a291716368c333855d1b4e0e1c3908a250cf7177434182210c9207e413a873b055216cc6c44667932a1d2c513869114520954512462181fe199a1f2c995017625843a58a270ad20d241cc82db0cf603fc46f862110be2a0c3fa8a0b0a1a) (ReplayFast.packedGroup 6 0x42c13f81c70396074c0ae89a100ca0f744e6427f85b61bbc42f8a83063e08cc11a886115e22b242e785f310d61f943e980b7077e221c15f827f13f60d941f0816b13410d8e1f2893f03b20444710812316f21b9c71141d987ca24fc50c811106ba264436c8e6703b20c4c6b9885b0e8e286c1b186e71baa2bfc2a4805f02a21f6450b436382220f9449f8a190db20d740ec831301fe27ec4c88747094a03241248a170c46284c3138a1907ca24fc36c89cd184600fa0ecc3e5127e04441ae8a190db2399c36286cb05ca0ba442d805d16f2285c21e800f048e097c3cf869d1a0104461f2893f09520d5c4ae8111132228641be888b12ed04461f2893f09520d5c4ae8a1906fa25dc16d8387123e264460488db1106076401089fb06c6285c1a988a913c2188c0888a130fbe0efc15f82bd0dde217c54183a3063e021c3d9888d00320004109885b110e08e2446c9ad13c23b5c007488387ca24fc1c48a1886c70f9449f8a19071228641f2893f11b60d8c1be897686c7264401089fb06be1d1c1b18a1a895326442548a1907ca24fc441838906fa264446d802113f60d8c44686e7196522364c88977111625721b1ca190dfe0f9449f82e90022285c36c84950dca1b4c2f28db70e4619a44fb83630b4221ba445c8db06a6281c47987738ee6105a441ca171322236c01089fb06a628641f2893f0db226b44f0837d070e0e244bb891f03b23b44441895d18120b6c445831305d6216c00c8111001e1bbc42f886b15061f9476b82bf077d222e1f2893f1322236c01089fb14320e240ec8387123e0df44bb8a1706a6082c1158e2114260444007888785b61bbc42f886b10c22a0c3e987e515e20c841df8b5b021609fc308816906c9220e1f2893f1322236c01089fb1da2286450b86d905ca0c4c00783e5127e0b9450c899111b600844fd8a170db20c441158e210fc212a437f86e70da60fbc21c8683065a35121f2c3e5132121ee72e85f709d233ba437c1ef0e71214e36b8db71b5521063fb8bf4896b3bc425a41a5834a01145ef48318dce353a1f2c34f07ca286450b8dbf1082247c41888ff095215dc36b8b1304aa0e0c2bc89f7142625dc24b85cf04220b54464884f89d22dd2418c84105ea060c1c681831082247c1a786d710622de43118a130b9e08444278db71626192c33489f71cba125c27488c8909f2de43118a131082247c10885cf0e0a1b5c17a865d0d06189c022884f14be0dc44ae8649153e39a468a86c10bca0f4c2748a3909ca2d9c42d484f83d61cdc51c86e71a2a2572418c841123e0d3c46d80d90c46284c7208a5110c2030c418484187020e2c47f82cb0cd60d3c36b897709521c9437f8b131afa36dc2b98c130d06189c4e68045090a0234045884f108227ac46d484f9a8a169c37383b50e7521060f58bdf148d12a63a38a1a87cb28644c884a910820f9451a8b270c960d3c3358665123e397c50943e58c9627ec3a38a1b0042236c1a783e505fa1f0c5378e6b123e285c332866913ee284c6f3821116b61012420ca1713220d3c42086d51426213c51a86ef10d61fa454d8211148a2c4448f484f93f626443a38a1b0042236c1a783e505fa29444308f1a908327ec4c887471436285c5898af70a8e26441a7879c87cb0b4c16a895d07ca25da254c9fb1432039447f838b123e12a45098623142d12a64fd80e511fe0e0c4bb8991069e084417987c314a229bc4308a170dde308c2548ac90bc120de5f78c9c9063189c4e648298daa19845894827824e0262412cc8701ce0f22410c0ff0ccd20561fe8bf71a9620b233ac05317890a7613e8674800b001414e47f7800a3b123f9c0051d991a5600286948fc300146a147d9800a38da3e7c00510dd1f060028dde8f7f001465047b7800a37da3d1c0051a811e860028d2c8f3f00145924799800a314a1e5c00507950f4600283d0886b001421a4437800a10da1e7c005079d10ae002842a8dd3001437440af800a02ba3c9c00515e91e2e0028a8c8f07001452d42c5800a0b123b1c0050fe51d760028b708e6300144f94099800a02622fec5fd16d91cae06c8cb08b1b001421a842b086e127c42b858d0e61180e002885318e61b9c629458d8dae180a24fc74b10b21d1c083c72b0042219436b81391036041c1af858d093d1cc63a6885a8e57001401088650dae21bc2c6c005086e00843958864820f00142158435086e163439881070e960df442c4731800a10dc21584350b1a0e0c3a588588c0716b428d8db70bb5127e002896b0dfe0f3c2158435086e127c426802110ca34b443784e90192317441381cf0c060c2474d460386a61b9c37288531076180620b81151571127e42383510272127c388884d004221943008603178225aa301c005109a00844328139086e180c0c1810710de1cae3a68db68c070e0c4134601800a10dc06480d912ae21ba0b8cdd102e1127e002885707960f3c2748503122a219436b849e8487180c30042078c06081a05dc24301751bae3018c1c8393180c0e446e38c063ab234ace3d0175191632280ba8d272d2405d468d8c063a4220cc60308311a2e6fc80ba8d0f37a405d467b984202ea331cdc1017518a66e280ba8c3f261405d461d97b202ea30dc68b0175185e34680ba8bc7178c05d4245848a02ea30ac6e30175184e30f80ba8bcf1bac05d45e18c36)) (q (ReplayFast.packedGroup 6 0x24563348e509167179c45949038906044247fc4830d49114663e8872813f0b2c31189fd0c4e272400780450d4a11bc10589a50e760e5c22889f909ea0ff44818959069223fc258885f10d621a454183230fca1ea446b840b081e0d74013893b05a621dc08c871d0142027c1df49038e761b9c3c9873518fa0b34384887288a31cec35286e51bce1cd463e88730d920b3422884e7053206fc158809891ff13d41fe84b1026621a411787a9199a097a479c74b1319237e372859b0e71236e2ae856d072916a629f85a891a7125c2ad8896831b05b4065818c8cb310fc32c48cf827e1b5c09c84e90a12233c27c847f0ad2284439185c3092a19742ca885291931fa437748bf85ca179c36941258c2a049245dc5670ab62e6245bc5970bb522ce0918c9a884f023402486a48103020421344b5810212d2412c081104912ae04084aa803f020400f48b1810229623b7c0810edd22be0408ed6879302041e448ab8102335244dc081193122360408c968ffb020455a475181021d423f8c0810fe11fbe04087fc8f0f02043c340878102021a3b5c0810ed5086604082188fbb020456d47d58102298a38ec08116b115d6045847b0b8e172c28a85aa8a8711e42e545418e8e265a29ecb8b0e8e2f9a1cac7471375007604084ed0dde21a43d4885f150a1f6c54183fd17ee04642688b59003a0e52268c6af06361d9a232c53b0a79118e2a085430da5118646180211221117e2cd851509b91096377847d10d502fe0aa80bf0625108e2cd85c2883f08ac733413d892a328a060c4790ace170a040c08113e21d2c4c440858b8a02c42e140819312117c09e89ed010211843a389f501071b942cd8c7c8103262422f813d0102166c3a389f48103117c4f68463027a226c06089370db217142e180b108fe011426f81b30102125459d84c501fe07a2040c45f13da118c2e1847f138a226c4c484250846107c04280830102276427f846518de1d1c65644639312117c09e85150a1a15d2230c45f0ada1f7222fc74d131104f64c4874d13ba04f44c4846308c21c744ec848b09da117c268471d8e3a1f52398c5690e62170a3eac5690b86226c06089370db21d1c4fa813f13da2c4c398c47f0cca1a644ef86c30e691c7644d84e90a32146c4e288d306a61cc4310c85f096104f609e89f50e8e262209ec9dd027a2714310871c8e63118c23087d48c43226c06089370db213a427684f913b2234c2b486208e3b1bfc44d80c1126e1b6423184610e3a20e441e8af10fde334c26889d909121ab428c8569112e1c8c2608cd913c91c7644d84250846107c042808301021c742e7862518dd04f62cf813d08bf20643d3888d13d904f622f889b13ba13d423087310fd6102c1e9840f10be118c26b88ab11a604f4258488d91361094211841f010a020c040888d1de922ae44d89dd018224dc36c846308c211ac669848913b203fc454473188c61f6c542873108d522a65b684c70b4e146a453c59b18691f762ae87dc9127166c39a401f8686007a08fc2f5023d0c8e27b832283ab0d0c0ea40d5912603521a0c0411c3902261a0808890a71464429467586823932283c5070ce9051e2838146913f146444f45c98a3a33b22d6c569173514862d685208a4f16b429341ed8b5a07b2292c5ad0a4912162d684848b5316b42d445a78b5a169a088c5c90221171e2e381108b8b171408845c38b8604422e5c5cb0221079e0f3811083bb077408841df83be04422cac5950221157e2af81108abb1574088455b8ab604422dfc5bf022116e62dc81108a1b143408845158a2a0442289c5130221147e28f81108b6f16dc08845bd8b7a04422e0c5c1022111ee23d81108907120c08845bb8b760442240c481022111fe23f81108b6b16d408845b38b6604422cec59d0221167e2cf81108b33166408845978b2e04422cdc59b022111e623c81108acf159c088456f8ade04422b6c56d022111de23b81108ad715ac08841e383c604420f2c1e5022115c62b881108b6316c4088451b8a3604422b4c5690221146628c81108fbb0054009800b0fb9227e36487010e06214a44ec0c9198915d62ba88d29137003c4f6489393da0304007446588ca118422f85cf07b23342446c5cf0e391f563ed8a8509a21cc6356871c8aeb00844ec43619116301425840c18182173c44989e4818327b4449871d150a217c4c4834f0e961d343a386ef13e204444fa813f06c215d44ec86d701821f544e28d1b111915d601084ed11a627742ba873086c327d41b089c5018228fc4ec84ed13b9224e31189ec86c32e4c25889d913ba15a41b0488d89622772445c4f508d51c7623084650c09109e38e8426910f0d441a788ca91071ad4671485b8c2a1ce2164c2c9058602623efc2f102462eb23ecc123166d15fe13d829888530bc421444a989b21512233c2e506ae0c4a21ec6df0fc21312183c2db0afd04460888711060d0f961e985f107c3173c00743a38a2217421b1c2e50c890c1e6f8899084ff194c00642498c2a101439b41d98aae31a20e5cad30ddd04962028734822304441b1895d13220f9449f8a1906fa302412481d90456284c1838e210622082c1c3891f12ee0d7444188ff142e36fc0e584e904fe058c0928627147109fe274846700ca308c4fd41cb85b602dc1ae86ef10be21845418af1063e0c8456482350466) (ReplayFast.packedGroup 6 0x205c3f68d570c0a3a345fb80a308160a940d6876f08420b7249fc02d140a063c3768a1109161ad459f89d701be28bc3628d7306fa1a2c1c4890909fe2e2451183d914ba2bc425681ed105922ce1fe85cf07b2217c43088690fb62a1457887a91d1a2fdc6ab8605014606b4152862d05b9228624788b08e871c6c09583251481063e0c78b84877b195432788a083db192c0168a050a8e155c51786d9094a1c8a0c7c02d140a2e2451189c1117a0f6427f818f10c2297457880df145e1b642528387071224a4484819d0c9619543278b1d11e5067627f83d90be2361c2fb8c7f0d5a174c01180d3095a1d842a685550fdd063e4cd8b89144600b450284ff0dde0d743a58349077a28bc51689670db20e241c382e5121224a46b9837d1302067434581ed0c9e063a0f6c4a5144607b42a387230cd219746b18743047a0244544881a8e872dec19c8a1102162052345c68b048a22cc40d41ed87b2101c022882d1066299c0f6418f894a13fc1ec8407138222f432587230a8e003c0c7804503db12b4244848b174e28420c7c813101e1e945378e450caa084c143820d1266063a0ceca2d0e9628bc27f83d9033a07b43a184ad0c9e202440787db150a1e3451684ff07b222f43a685151422003c2e783fd1d1a355c051860517ee06b415282dc91e7297457884ad0966123424780e3094e228610688b090df29745788c888e8713fc1ec81ed095a203c537841e83db122c508874d0a2906762528a2d09fe0f6445e85470a9a15442aa851514221c8c325819d1072205c3f6800f0b9e0ff453888151d1a30fc0518605035a0a943b7419d87b229745788aed0be2038c06983c881bf1d2c4cd402d971200b436f80ff06ba1f844cd80df1c8604863a6851a81bf266c0168d330dbe03fc1ae8065158214740908a9102ce067419281ed0ad2037a016c6df01fe0d743f08e6706260ba440d8cc700ba119c5c4899b175601143a6851b098a00b40b385b51abd107e416800e825b048c0758e0d025a0262181c027004a0c0a204c6dd06ba107a194cb8f17620d3c3a6874b145e0ca42048a0507b21bbc435886115362bc42f98929071624241c080e5148a223a2f9c2111a19102609f86d70ad21c8c325866b1cbe24a2194c74b145e04fc3a684e90c46189c4eb84ff09ea28145088569092a277a083c6d70ad21c8a04fc8f300ae24ec1a7897305aa28043a6874b0e8e280c502809f1236041c33e868304ee32b44fe85cf05e608443de8b7510da2a1430284091dd5041e1948747140a1d2c50186ff0e9a280408387350b2e167c48a844d8f3e1a92194c09f12361d1c502874b14061bfc3a68a0100ae24ec35a86e712b20e342b88cad0e4627f4325800c820f027c48d8747140a1d2c501874d1402015c49d847f1392041c37386e512b227e41c684f50ae23454656821113f9041e23f89c90906281437f805712761cd439b85b30b361e4c65689f912b227f427a8c6c813f1d1c502874b14061bfc3a68a01059619ac04f86e7020e1a9439b84830f25041e50286e70cd6189c02289c90dfe015c49d834f0cfa1a243418277195a2c4c4fe86bb0b9e113432b89f90f7e237c2cd81c90116171c642812b06520cc405588d7088a2e94083409f94021d2c501866b0e9a189c4e48747140a1bfc02b893b069e027c33e86890d0609dc6568b1313fa1ad435d85cf089a17cc2cd89f90caf12c41fe8ed88be71ce447b85c6889b11e424188730132165c2a281bb0e71027e500874b140619ac3a682cb0e8e281437f897300ae24ec16a86a508f2027c58986b90d6a1cd439b85970b3e21cc32b83b4813f0b2c33586a50c4e272402b893b069e11342d989f9013e13d45ba453583ca026202bc0571401149e2ee86830c9208840fc8736889b1b942ae859b0899015e311805688a3165c09240579402015c007444d8ada114213bc55d0ada21ca0e9c2e51bd506a615582a91d2609da02bca011dd626340e9895913fa17cc48d83490352235c02b8527140506a60d4874b157d06a60d489f90e8e281437281d3080e0114226874d0a2a166c2728d5f09be171470c80be889b1d1c5028a010e9a1b9428a859b09ca14d463e8d5f09be386443980bf089a0442293c349018621ac3f2885f1506173c4d2838906fa23ec4b981cf00520b6c1cc8b0b057e22ba02bc7110e86015c50241d3931a1d2c4c681a913f21bb420380451402280c55f8937140a04fc1c4837d03a61c8c293886f18fa21cc3a6856c90df1d342cd45278dda1574299849b0a6a139c095852683a71bb448a87210b42126c2a28c8510dd06a64c681d3126e281417289fd140217cc48d835703520d4c46b8dd5059e017c3a6874b03ce120c5018abf016a04fc1c48d7300fa19a42b687228353281437383fd09ea101c2e788a1026612c4117885f01e20ce419a87d30fb62a144b9810b072e1e4c3028e3309aa026c15286b10d520da41b381a904ce0b7249bc7471319074e4fe89590b9e17cc48d89370962217c435886115061f94578898d0e96280c1be897303a624e610983dd0be91c7608b84d483a7269416d83990e960c84501811907121c7447d81d3057e2c2a49bc95906922632499c16d02de22c2479c00f140122fe2cd84dc884713a421145f3870e23cc50145cd8be62d6c2e688be8847307c2114923858a1a9248fc53d18c5))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb4c08f8b74877305f43a683b9120a039406c8a010a3623821dcc01d143e37b41c58383124a25f410882d508d905f600e8a1f1bda0d3c17a83b902fa29a45228e41172a25f2227c6b508571cd439c82ff8f261e2c15c88f682fb1d346f683e70e8e28b409f84e908f605f42e285c305fe28cc2158a011afa332442e86771a2e066c0d8838102f510ae3a38a2d1bda04fc3a6802109da238450681df11be379c15c809885ff113c23b810712aa274a0bec3e708f613a42cf859b0b2e02645068a3309da13e427a8a0111c2274c36b8a910b92041c17f88530856300c0be86d1071a1e2c138837688f713a4042859b0b2e283451984f908f623840f385ca87cf15b42ae8a3287731d1c5168ded027e1d341a78439077209f460183810b0225f44b18a4514a2218437784e9020e280401084ed09fe238450689d30b360f9c3c988de87cf079c24081108773007450f8747145a37b409f874d069e0bd449282111c821ef43e18a51150a29bc43083b9120a0e341f3839714be1e2c4b182d30f9611b40858b75023e2834372859b0e6a137c33e861b07f62efa08fc963023e13b427a88e11402274c0f385690902172a1f3ca1f11be19ec5068b5b0dde192c276810714010ee600e8a1f069e24947208a5110c21f0c53787bd150608443a38a2d1bda04fc3a68571070625f416a846d07ce237c50683b90ddd11b61a7884e87cf0b543a68ded0ae210bc3a38a2d027e0d3c1f38a0d08da172c2fd84810962274a2fdc39705aa0d3c3c9848712c617ec3e588e1021601945998a010d1713b45ba446d872e07940f1879311c21fd44b143e78dca166c2e280850e6a06d43478098877313b427c8a0111c21b5c33881d58c861c8a00ec01d0e9a37b43a3813f0daa26cc391856914020d3c2a38571120a03943128a0113a6065e27f879c803b37b436a8747145a04fc3a5874d05ea165c2ae8b0d162600741c68197011a11b452386e70e6a1bac30c41978aba165c21681971402008447081e30b8e171428f8486832f15742cb83b9032e06545b685c707ce358200ecded0e8e04fc3a6855d145a165c2168383120a0074500849710ba0dcc39c88df08da1b9c506808d12c617f447080d9039e13e40ea45fd8a361a2c24385c2803b37b43a3813f0e9a28b42cb85fd0f161ce4373801c8bfb1d1c516808d08da0eac00ec01d12c511b63a38a2d0e9a165c21c8ded10b611b439d401d9bda1d1c09f874d0aba28b42cb802111c20d2400e897d0706241433a8a5110c21bbc27484ed010a28343c588de803b37b43a3874d0aba28b42cb858104fa0bd41a4835f071a078c2e284e90dde21ac54d8a6501921b541cc835f069226e418a87470e9a28b42fe8a01004219d4470890503c615c458989430cde165c2e385c50a3e14544e98487141a026c045801d108917f63a38a2d0e9a1b546d2856910522c4c2fe8a328b03160449283490e8e1d346f6813f12ba23844b08a010cea255a422c747145a37b409f861510b6211439a49618a361b5c1c0856912fa1c8c522894301922bba4aec33b12af0e2c482485b8e8e04fc42d8a2c92ab13fc50045818b02283452888610f7a2a1454183490e8e1d346f6813f145a1b942cd88df0e6a0e5c33e82b910ee042c4aa85690ada15745008a330042186c4708b930a2a274c26f83fb0c0a18942e78a1e92ab28b42cd86ef09d202142e28951836a02622c0ca5110c21ef454183490e9a1d1c6f6813f145a25442c08a0092a324941c586d70ad20e04391897d00ee105c2cb885d11c2146c40d85c503be05ea4a1c9e7050601da49fc5c70b8a11fc29148cf8b56171a45ec51b0b89225e28c847f0b95206e28d856915211da628f8bf88eb313144a886b508751a2e28e88968c7f0d74465460186fa25a22d2c00f128910c651583891289108607981050855103610886530e1d0d1e01689488653019c4cd418f88fe078c28f85ca81bf03642ab840c80cf0ca4516402d8eb2037c517813f0bd2266c01688e50042281436f818f071224240e7835706fa0e1c17283530e9a15a45168723119e19a432e8d63092e07b469984670192041424f823d00ce0aec5d9843114f1019e4cd802d11ca008450285e90e9a037c5178569145a1b7c09f87230cd219746b1849703da34cc1be83870c4e277c286806683db1b7c003801101e61fcc264851907e9019e36f818f05ca0d5c0168467020a03cc40d879b047a1b0412f820900ce023424182790c7e2f420c7c18f12ce00b44cd81ed068e10844c0837d01be28ba210c8e5140a1b7c3a58a2f027e1c8c18683050e9a04fc1a58a2d0cd219742d285190a1a275c2108a10868f266c0c78a050e96182c51741ed9336063c502802d11ca07b44c0874b145e0e2448481cf0c020d1c305c74d0ad118064b3802d11ca0d2c0c78a05092a1f8450880c909f218021a3c99b0c161d2c517813f031e28145168c63068d182e305898103db1d2c0f6460b805a23944b3818f140a1d342868a110a32275c1a584218c16105a0f6c37d145d063e01688e50042266a016c9c1117a2e24511802d140a2cfc4eb83d909fe037c5178389070e266c4848929031e259c1a486ef10c22974578819d0caa07b432788f2831f1da40c786b5167e275c06f8a2f06fa00b450284ff1712288c1ec86c51ae622f434586ed0b9e28441fe893f1072) (ReplayFast.packedGroup 6 0xb544c689871326173c1ec83010416084401d89110afe0fc208fc35b0dda04ac57f82e50c8a326c55b8e05048238ac28a8517008a031c42683ff1ce9031e1ad8e2b0a2a04ac24e812d018e32140dd853f0b522cdc0bf409d8e8e252202dc747121100ce2fd86e7131e0d6c10f8a090d1a0f4c019801105de08f419780f112ea016c2e78a0d1aa6082c70b886d1279016e0078a0c80671a342fd86e706b600cc214832f0fee283412f86e7059e354c34e87930d961cda019c2690d1a0f4c10f8a09131e09142e7803305ca0bb449e8975042221b2019c68d07f20f2c01980370bf60cbc122826904fa087c6ea8db504a2283408f893d02420fc4225809d07fe016c0f08392813b263c1af8e990139047e2fd898f023e0f8c47e81e3090602d21ffc6d91ae50fe6346821f0bf60d6c00382f102461f641ff8dd51632017c1fc842d02fe1cfc6da83f68e7f03bc56243f9800e0fd467f83f88aff10bc22a80790afd09a648e8a0d001e189c134468d941a003c313868d123a09a62fd873f131e1d343a58a0f04d2047c1c588fc8e7f086c02c468d941a189c4e5821f1412003c2e785fb131e0d6c3a6874b141e1cfc00882ef047a0164078820b1c2e25d449e82d510da0d3c08f868d16ea0f642d680c909d2130c4fc473f941e272c2fd898f06b61cfc134834f023e364c47e85ad13f237fc28d84c284d317ec1ad893d04d20b946ea8d7300be079c307883a8e7f283c37f83150416084449e826905ca399c70986028e671b7c23343ff8e6617ea1f1c74d131d087e31285fb0dce0d6c1f1801105de08f410f832f1aa628321f1c6190bf61c944c783e3107610241ff893c8e6737fc28043e387c624f42ed898e8bf7263c3a38a108bb7188c00e4271847a0bbc1ad83a904e21b0435a86c30412087c75f411f808a047c3a68515114d047e01685fb0e4a0ffc1a7802d0d1a032407289f90bb621ac54d82fb04161d34197835b0a362d3c08f45fb8dce0d3c1ad82d10d5e0b544ba83ab01e21fe411787330c0e2a1442f8b9313f217ec2ed47338cfa20c208fc51b023e0072197c05d00be0cbc41d411f86b61e7c02c883b00ba097c0b38241023d176e1a7874b0dde283c27485050dfe1b5c083856919920074334865d0bb51a361a782fd14a21d343a58861141e00743778b930dfe13a44fc86d7020e15a4334865d116e1cc22f9c2a506810ffe17883ff1baa019a232c7671aae175c3a743ff824600b41ad805f00ce1f643e5834f01de027c00e8b9310d62a6c31180c901d629142528978805b0d6c4c3802d05e2048c1ff891708ca24d43a3874d0e96019c4ea89d30dce375433586ff0596120c19b86a50e6617ba232c12305e20d6c0768223070e399c4ea86b50d7610a419b80c7048206ec04c805f11d90ffe01682f1130e20a4016812305e2261c1ad8aab139e1d1c4eb86e71baa0cdc3a681e713a6057407689350efe213a1f1c0fb0dba0ffa197c2ef1ba900b601689d282431b7c1ff402d930e202c01687fb0fea01661778549059e3752016c80b130e00b449a8abd0c461fd44c3834f06b6017402c89170596097c12083e30dde21ac54d868d139608bc2e7885f150a181c33e886115e21f6c2f989c901fa0cbc0908162865f03f44e5867d122e1b9c00c85cf133a22640858127065e0cc404c807300760f4c1f68d0d0be218b4107864b0532081c39f858309a6124c23284910432002c2d389d50e0e041a232c99d113214a423286d70432275239fc6e70e7e2f8c383827a8be709044c3834f0be6042c1988dd116a517ce1ad85f28d1b0d6c0d2812b139217ce6ee8b3711ea24644b643e380ba0d6c27483e313961a340d2859b09fa27221f1c4e909da13cc4e480fd169e047c0b340598dce00644c3834f11320d6c42782d105ae0b5416c877f1baa25b404b83370e16272c085895713920f8c27484f303ce01621f1c211069e3974377865510d621841f18a9b15e217ca4abc4ed0dde217c3ed8d590b0617ba427c2110e4a0d3c5ba8a7d0f8629bc5ad874b0e9a192c4ea813f0bde041c2cd8a8e9017261c0168935069e188c022820b04b2093412d880b0ff600d44aa89d7109e0b4435e86d116ea13a45d38e43151d25563a389869017082c4c382ef0436202c3fa884f86b6261c1a786e71baa0cd43bf874d16ea079c5ab480b85de261c1ad87470e9a1d2c03389d50dce375457f81e7090605442e58571101500b651e884f05ca261c1ad895501f61d1c3fd802d047a1b9c6a9495585ca261c1ad83130db21d2c4ea48ed86b605743a481e6909f0b944c3882980be37543fac74713ad1f2e0ae874d03cd1e762418046806300c402d46eb9016172a345c3d70caa30fa321c6fd092235322fdc0ef01fa20ea2c0c0650a3e059226fc5330b4d129644788ec88f7143424a86e5117d11de0f381df013111b624c83ce87731d1c25242ff8dca145446f8735010a0bfc2e2417d84fa0e3208fc1e70131007600e8a1f0e8e28b46f6813f0e9a0d3c0be80c90772047c1c58571070624944be821105aa0bcc3e18a6f08da280401088e103c617142cd868b141911b650f81070c86130a08fc3b902fa032400e8a1f0e8e28b46f6813f0e9a0d3c17a890501ca036450088e10dae15a46648667020e130c2628a0d00ee300c58b86c304220e34519863910621cdc4b183970f16)) (q (ReplayFast.packedGroup 6 0xbc639c82c98b2e01da138c74b1221025e4888097044909a636481d2812f244404b86ff02c9025e48582691236025c0e9c49509321b0c36f82e506ae1e8c18980ff0f361eda04bc911121609a448d8af3012e05963a38928812f395c37386df05ca09c4461835901fe025c0e983131d020594214427184e204e43a6820385ca1b7c37386d30ad2041c10187b70dc617e426442038dbe0b9400880090bbe080c559830d0d9909c63738e57008a1d3428688be84db11fc2e1426995e6242c230835909460b944888033099a1d1c49482271a76375436c83ff00be09a473387ff00b22492134c3591d020c4471c81230a4211dc0ae4227922208963a58926843f22cc72b421b8cc23a9200fc01f170d081639181e10aba15b44b842018ac21c0c24b89de83d715a44ef41e18e421c0421c86150cf6186c30f8735038607e410280110c3a080433184db09be15a4250406d83c6146c2b585c480d701b403581db85b612d2040c64d0ca202020dcc9e31a5213120cfc5e50c8e1b4a0b2c49903b60b9436f86e70dfe0df436983ef087205fc3088331064d04b60dc8544816f171c08885690a4500e601c8bf4816b2db427740978db20b941ac89c680e3165c2ae85c6808f0d6c3a68e11016e05940238071012d011e05b808b02ca0b243a681e700be3844023874712921b9c49d894106b6147c49a807102ba25140078483025a02d2038c05f06b6022c22282c903ce048c0388847048a01cc0f080b482cb1d3405b81e700be022c70880470e8e252437380331276122c4a0835b128a003c3cf84830b9e02d4313893509d60ff4077812d02ba042c26a88151032192c3d38764825b00cc1ad80c902a200bc6bc8aff108e08bc21440ef83ce017c05a81670dd6067c2e540b78e8e2524373874d1baa1e4c36587370e72167c04c86891289011e708874d06b6011c07e80ef01f2211c0968165024e052c22280b70b4a078428d86eb059e25120f0c4810f3902de02380fd01de211c17780b682cb04b402380fd01de211c07c874d0a360d6c04b816503be02642228b35071904b602380fd01de211c177805f016f375404e40478e9a146c1ad804700be02dc04c812703be058205bc04700ba01943a6851b1c220d6c120812d016e0784423849908521ad475f41e181260b2412082ef043609b41048ec7191d04b602e80650a360d6c0f1856b02c2130c091845707960fd40d08271085a2e0205bc04700ba04b44a4874d016e1d044a3412d84820d6c3738d3b08523b0a05bc05d0a361b5c2b4881b0f9e09c41c640478e9a146c1ad8163169e059c09181e303ce0264023884705de11146ea89490e82251c36b8569098a1b0c1d4838c808f0d6c3a6851b169e059c0f380990482058c0918e11128200cc2668009008e082c3fb82251106323c261890b0752151c2b485670ab624b44a3800b0dee194c38c8875105e2d6c30b8628808f0d6c3a6851b169e059c0f380990482384401984cd04be11a43cf80af0ec6047c02385690b6a251c05b87411291011e2e480470eb1047e36886c30f0503ae220852b018f1fc441140b78dce1e4c1cd8dd480e3049c091835b00be2e942228846807705bc0b587fc806f0d94355836a806700dc01d80330dda04ac1ad851500e234745bd8241048a025c52080990b02070c0228c34812f017c0f3816480e300cc28a803b0dda04ac1ad8d211b9a079c1958a40807700cc376812b06b6025c36880370a2a34742708d210b3a079c5ce40378e9a00d6019835b0dda04ac57f811f125e00ec038884d01ea00dc07e88ef131a2be44c380b70a2a36e401a8749012e235419989990d9e1af4365822f018e264c113838c818f2e8c2e78809150a181c33e874503d6266a01acbe9006602dc28a803b01920d6c376812b15fe01c442680fd131a047c4978af90e9226641cb84e9130e03d44778035005e01744c1889102720f645d18ad51012203c3e98a6f105a2b24325821105ee1d144888ae113360a641c0825f0f2609844b4822f0136031c1b240b780660d6c376812b15fe01c44268af9130e047c497803b01fa263407a88ef00ba03244c18891027205940e380b71b9a06d41178241048a0264022809b064a079c5d38b3709f615442448969095e204c3a487a51e122fa4063c16d018d02de095835b012e1a1c3688045174d01c6019803b0192047c497898311221bb4095835b05e21d5407580ef045e0914477898d016e019438d85170e86071c52084e5166e026c0f383fb12d2154427e86251326173c304883f10722a6c3d28a5d17c22f0c1088215041e01c205bc033023e24bc01d80ef131a03ac477835b0eaa0914120822f0dda0e4424e80b7130622440958139130e01145d384e709d214540e1809901361d245f480c787b22e8c2e78809101e2a143c68a6f0c0e2b242f88d650c5a084410781cd0ea6210c3bb865900aa104201dc35b0dda04ac57f803b109a0bc43aa83911c5609041228517008a031a01dc12b06b601740b18515007602340498b9d07621d144cd403b9b720d6c0958ddd11de04b417686d100ba058c288898d023e24bc072851702ba1bb402284e7036e1d7404c80a903c200ec19941e1864a0d6c1958ba514bd04b6095835b00ba058c288898d023e24bc072851702ba1bb45bd809714820914057832501522cdc01dcbe712d2) (ReplayFast.packedGroup 6 0xf6463888f285431b9c372895a84d71be41b48ef112650896246854d095906461ec84ff0966204c40787a514de39144168213041a19541438933032106ae0ee853482eb1e440d5414590d6218454d8af114d901b6033806d028a261c0ba889f020e14641128cc918c108960ba85770336225c4cb4175871224bc36b85770e8a265c4cd8cad1626264c325821102ea03e446588870a1239720bac745133615dc36b8b1318c20e244978997195a264c1088b6d19920f4c274851d110e09c42f04145958601b64c6806d071224ba036c22500ce0cfc36b8577080e265c48f838313260d144438211129a03e4019806d001e1d144cd813f0af22c4c280864b18c20e7c24b8b6d02ea08bc1fa879f00122102036c0f90dae15dc03681e30a36206c0a28ec10ce108962bb806704d6089446580f90a3633244d1829f98c2041a112c067071224bc1c189690aee0892135c389125e0e0c4b4857704d6232c112c691044a264a135c2d50aee2cf44c784f1044a34244c94225923e265a10dc64b10f508165298e4c837b1b7c1f48105098d068e29f81bd0b4d060635684aa80cf019c4884077887201da08ec4950a1a1312078c51911a5035e31a863280ff0e84190406780fe243c3a6874b0e8e249c59c89251252019c48d856901e2035c08340678e96249c3a6807f121e1d1c494892500ce24341a48913110211841c188e71c5e393407287c50f86299c537811d195a24840c0864b00ee06742cb8917030b147c13641818e96249c49287470e9a01fc4878b390706239c7178067121a0d247268a5110c20604377411d8a8e15742b68e8312e2020c48e407f80ce243403f874b124e1f8c55683490e9a1d1c09f89251252309c37784e9030201dc2ae85970e62047448d4181820e246c27f82d880ff08943a6807e82cb001c0c0407f830a0aec03f85470aba15b42b4857112e21d1c4948165124a01dc341847f0d49059648d835f08c218ac47382bb00ce24341cc82db0692245c0b2838d1726217c541831f045e0d741158dbb07e6097a0b2c91709fe019c48682db122622044908e470dde217c4308a830fa62974578831f095a12cc14f86a9091e038c253836703e609aa03fc165030a1bfc4928255124201fc03b8597023a246c06bc0d70e62146448b411d824a1c94033890d0692220423082ff123a13b437788b305b101fe492825512421bfc3928067121a0e6416d835f0692244c4408723020e1b6448d890b071a0084230818f122e391c27f82af0dde2dd442f8215041e07340078a83150a1d6c3dd85cf11660a841908795058201fc08e418580ce24341cc82db06be0d2448988810e96249c3a68747027e2494494821b1236008423083bf038e061412a8921040a01dc39186d912160e340c789171c8e13fc15786ef16ea217c10a820f001e2a0c3ad88b306421e540d1811c840b24a412a892108c204fc033890d069222042cb80710b8a049417f847f09d224741818916830b246c033890d07320d242a3855d0ada1c842b8871f12e2081447380830d062474276848b054631f4360864904c22e7c377818510be1f4c01b42a38b060d8416c421b80ce24341cc834904361d341df8569038e073c07888bd1185086e033890d07320d2447385770e9a393c1df81c7124a225c10d891684e333e4564421b8aee0a8a06bc067121a086c461834b018621ac54d827101ae243a138c067121a086c461834b184a030c435885f1506101c151890b064e2474033890d04e20bda193c067121a105c48842f7892a1b5c28684c50fe6277c17486c70de204fc1d2831108f90a8e36b8067121a086c461834b018621ac54d885f15060a8c4948b13122229943a684170192250c48e850d19910a8e3a3891081af0d2c717833b01ad089e35e8cae84372494113891f1242086c48580ff044e101c2f482a304e31d34488421b844e101c10d8067121a0d1448f89210dde21ac4308a9b15e22994064827112521d14151c51b1346080417b42718dae2c4c325807707ca2db210dc40709d213d42858505123a230c24a82a304e2249c36b8bc90cce03fc10d89df0e0a0e3210dc6d7199e125448f853d07d6041c10d8595010a17f2151c5050ad2089a11cca83068a0b4c08a876d06462f3c1518238860722cc25842df85be1562177c443087e1042164c2ef1b4103c637f82c9020d039e36a85711625019e48880670449025e1178c390489019e07880971222118448d806701cd0bc62868cce80cf1c143a3874d00ce041c37383ab05e10926385824885ef01dc08342d78c0a0b5c30442d98c4e245a16bc2a5046d03c60788c26843f0bec6868cdb05ae0b641818e2881e30c9c019835b01ce0bb44888097069e087c099822f01e1087e1ad82ed043d08fe09985f30cad087e12280f181e20592073c911012e0d3c440890f05ee246c3a38461006613b4073823f122e087c377423f88c200cc276809705aa122c488834f1646244c44086ef16ea217c4358861041e2a6c52e8af10c263ad42e7876110221bf437d87ef07be31ea073c9210c4a248417b891b08c200cc2768097121e0b54488834f1226220448b861909622dd442f886b150a2a6c5228eb501ce08fa193caf3122d08fe11f846485ef025c17a8911044e1d1c3a68067027e041c2b486e7124a0e3403b85970e6a217434c81950b8d))) (q (q (ReplayFast.packedGroup 6 0x122c46281e1080a189c468805518320d820f0c4790899065e31388d1032e015446341978a8e15c4460856911ae065c04188d90c4e234446584eb09161c9443c83490112095446286d9070e07844598e8884ab235c4728b9311a211fc37787c90846020c0cb41ef91c2199446e866b00ce19743348de10e42192c465874711ca1bfc1a48879119a1d342cb81ef024a00340e688c510c20e2452e8af11182067474541ef8cba19a46f088d7092e199446e866b00ce1c8432586ff0b2e0494398885d0b9e003428c832f118a234432b838906fa07b433e81ef0e7507363778b9309d209b446841978aba0b32073ce8b00ab101c00780450dce0b5c47186ff11961d3402a88c501ce23740cb83d911ae041c23d865d0cd2132c10141978dce0b5c47188cb0e9a015446280e711ba1bfc203800f008a065c335865d0cd2019c6f080010b2e15741c488d90e720df4642849b03de092a0cbc6d9070e2c4c033855d0ada00046f0808311b1039e36c86ff04aa19941c385690aba15b42938de080ab0b5c47188cb0e9a0d3c02a88dd04aa199407385470ad2230446b8afb032d015616b88e311960d3c3a686ff080e003c022805507b2235c083847b0c9619ac4518e5d0422019a02ac2d711c6232c1a7874d0dfe003c3928879119a0c8c033866b020e235c27f8d9317260854107886110d222cc52e8af10f522364643841f0f7e07343a9809b100a1ddc02a841105de11d2191c34f080e011410880011b26236423d88d685af1d2c46542cd8ada378214ac2cd00cd0a2e191862084631ad435b8735024a19f40138627126a011411888c505161b6c49d8021125d0a2e462828b128e1ad44a086e10b9e195c49e874906610a2e1a9892e846308c40b8892e84631adc0928627126a1ad439a867d004e011431186bb0d6a250437085cf0cae24f428884dc804f1adc09286d7125e1594013893a835f034c1de402789fe009a030c47f0515009e49d874d0dfe1c9401088c5071a218452e885f0fb6221401385470aba15b40d789bf01061a0c49e804b091612b41e98061126a22cc74689410b0617746dd87350e7619246bd829503f63792030c6830dfe08c423f841d0d4a01840d4809908ee0b5a1c6c6ef02e30d4c1cd88c4804f003c48f89410b9e1bfc498885f10c21f6c5428af1071a24ec36b81070c9619ac0d78b5b0be2019c2cb802707a6083439882f10462146c49e8935118a1d9c1918170871b003c48f89410dfe1c944428021118a0e3423f8935116624f417fc59b05fd0e3601088c5123e25040078725074211dc0f1868907521ad4589866b035e0e342cb83ad0e750ea637f87350e6e165c05781af0d490e864a488850b8e172c2cd8231127a22cc49a439b8692011e023892a87231b5c2b98b1286d7157c16c432b802a002c00983cc8607008446e42f78bc60f4216ec8d9004227e216cc2d90ada3c4216ccc650ae223e216bc59f02210af63a5892e8463147c28c8230851711dc088428985b60e945a642858dae15a466786e50b362a6420985c284e30ff43ed8a8519163a32067c0cf0aa60f22118c93b004223120fac7930e7106be32e8e06810f0aac39b4041993a380a00dc7db09222044297846a80030ff427a85cf00820004109893907223104138882b106a006c1a48a850f720b5c6ab86050f620a943a3884b05120a44318868080830ff427a85cf00820e442fa8271105620d4419834906a62a143dc87a905b237d46ab860503ea1dd4118874705161f9c6b6404187fa13d42e7820d010e010440c87db0f1a217c258834906a60b62043c3fd09ea1d342e78839107a2a1457887a910be17c420580a3096219541a9804388ea1df46fa4041841a0ff427a85cf1aae1814152804101461fb43d48af110d218b4258874706921a043da82d68083355c1fe85cf0c0a0a9410684f50e9a010c1a480410ddd010e1fe8605054a010c27a82d706061ecc1e383c5010e06b4235404187fa13d42e7885f10c221a43ed8a8515e21ea402186050be2102c316865511360bdc3b7403d8e9a173c15e804104260834142832b10c22bc42f885cf0656217c54280431aae21a43d487db15060ff427a83c307ae0c0c1a4803d081e1dbc1b58475035e06b47578802807b173c27a832b10be1f6c54283c31aae0c0c1a483fd0c0a2a0c01e82dd06d60e6c06b84d109a90e6e3588493099e29d419083a10ed50dae1fe84f51116135c2498a7502321daa195c3bb09610b7601e83d707860ff427a889b05ba30ec1dd836085bb00f43bc8a7500aa043c1a98bb509a9010615e83fd09ea173c1c883c307ae0f741b5874707761bbc099865710be218443480410fb62bc43d48b5b081e193c1cd868105ba015442481130b220caa089c3fd08d6135c24881130ff90e6e32783d707861ddc3bc832b18761244235439189ea0eec138436b857a13d43a685cf07ae11d440087e70e8e0eec377865710c21a04578864f16b50d9608387010e060e5409f417187fa181433e822f09ea24ac181817101361e4a1afc5cf10be2a14021874711650cc62868a98865f235c28688d88657193c32a87f0864f39244a5430387fa1814152804305ae0d043d98493010e0bde26a81ad11150a9e1538e7285b30b5c6fa877b0f650b062e78043135e181415285870d020b7442485890fe10a8e32a864f14ba) (ReplayFast.packedGroup 6 0x23e4416855d0b2e061447a411b96c2241c08d88e90db223bc2518747121201641a48a4d07721c8c2ae856d11f224140fc808306b2240208dcb2902361aec35a8c2b120223bc02c8349149a1d1c4848021118221f447a804509fe22cc22f88fc823723bc02c8349149a21ac54d82d31856240453e8b61120e1d1c48483b902361c8c2ae856d11f2005c041835991fa189c276835f11e9046e5b08e0f120d03ae1ac860e80b323ac4778021118203ac47483590e8e24243738059043a1f7c742405991de008446088eb01d623a4172874712122d8448383ff06b21b641dc8e670c06016448240eb965223ac4778021118200cc47a80eb09fa23bc1a78a4d10d62a6c42f87db0e8e242447586e716c2241c1dc802111e221f42458e0b06c209c45fb858b0d5e175c08d82fc81d723bc3a38b2911de008446088eb0066122c2768b61120e24241a78a4d10c2297442f87db0dce0ee4478887d11ea382c1b0827117ee06b42eb85d5023603aa1a3c1ad018d037e1a880de86530ca41a341198982278c1fa842d08f2030465c85ca80ff046403f43918e4a35f41c8835486ff1bfc111810681cf234401089c8814702bc352404387b2173c27583fd062209c407384470fd6028c021840a803f13dc245801e86ab00541bf400381ca036c07180d306aa000c3e843e38daa19bc2b68b1287270d2c62f438f8aba26ea1c5c8cb110e030a1c3c48f01a612ba1c2c16312d10e064a689590042231a181c30313f90dfe009800b06f3127c42b43118916173c1ec82711ca90c0e181899284fb0f642a740b584fa02d2036c27d00d903be13e80ee80cf248c033430f84fa13ba184c44500cd037613e80dc85e3389403342cb9afe019a159c27d05650b161628066859309f45d9407380e6019a137c26f00cd0a4e149806685870b0c033407d84fa01f215dc27d0cf10ae61c5806680f709f403d427584fa09d213cc27d04f10a6614c806680f301e403342ad8ce6019a116c27d04590aae13e8392852f197c033423b8cda019a111c66b00cd05ce14b806682db0e04033416386f2019a0acc2cb00cd0546111806681e30dfc03340cb870a019a05dc27d071d02ce3728892802f0b244cb8017003a0df44a240658b9e195a025c351106d005e4cb874d132e00744a2897d002e0cfc1ae8357061a0c3c4708963004228041648569023a283427c8772802f265c00e894501e22804010874711c228b416483b90572133400b82e50196375423b805f0c1e032c23b82e51baa0ffc37383150db239ec30184670a9208f457f81510166172c03883e70942067a00bc0f11402265c01088e112fa1d1c51682c907720ae4276801d128a258c1a482db0732012c4e9806501760564377801d128a39ec1cc82db0692280424584ed0db2008447087471372217c4308a8314ba0c8408581190c320d840b183ff0626005c06485df01d61bec212416385d20c24617801682b302ec73d89d30db2287c01f86ef0192217c1898a8305d20c843d680168177274c1c380670db205b448288b50812399c50f820b0dde219c430864b163a0a8a032c99712c60d2401088e107720ae4245801d128a1b644be847703ce077c03284091cce287c1058d9310ce211432585b50e4501960e3899707320b6c1a484cd003a251473d806509620d8442f886b0b062a0c3f2842b063e2c2c362822f05760c4c0ac825e80cb185405d86cf0d29012e4be80f11402265c3a38a2d0592008447083b90572258c16d839909da133400e89450db2019428f82f108ee0f8c0b180fb01da0c4400b823b0c26097c312804b055a0aac0b9841d0b761cea1f1c97d12c60e6416d834909da18ba178c99712c60d2431785808573283401985150dca166c46f82ff0e6a291c2b682b90856026408881bf0b02121a164cded132d03c64cb801d128a0b2447080f1070e37b2164c997003a251436f851b01fe1f8426285691bd903c64cb816d12fa0e4c2b482c912c61d1c51686ff01e20bc4506850d092a0a140f542f182da24140e78353003a251436f84f9082e04543e68a8316fa217c0a180c30192274c3f08519098903c600e89450dbe15a4589896306a604e44d9859701e2217424b89d3154e0bc4506828b10b606ec42242f18a1a2ba2164c16d072604e44cb801d128a150417285690dbe28b437f86e71626074c369863b059219dc44a84551d920bc43cd42c983a61b7c0fe82c91d910f26169834514d50f1e2b5843c8777265c00e894482db265c00e874b0861032e1728d3a817b0b8c0b680cb092602f440e84d484e7179411d827304110ea61e584c6874300cc4a6429f93321bfc14f439b81fe04721c6c39916850cbe03a88ef031e261a154c4770a85088623f851f0ad203fc44b85c31992077c2d541f98bba04fc34186490daa0df41c3822104ea07e4154873b0b663622191c05712750bbe2b38c6485af0304166c55b13750956238868a83df0e1c03341cd8b2a1712073c5cf01cd065e470802711ca1d1c46540e7905a09c441540278dfe065c013865d0d062c4c35c86b50c9231f439b82b10b3e015604c879f11fd009e0cb80270d6a1b9c58981ef118d009e37f819700aa1cd434486970d36041c58985c711ae1b6401381ab110e073407388c110d6231c54d8e4c80ab065c2c1859b0b2e167c46c8de10cd20e4458988d70db2)) (q (ReplayFast.packedGroup 6 0x1704038867d01660142038c0270dfe00342de8c63024a11fc0228479001201c44c9894d1376261c2e7834b0cae07fc4c740718dfe0494006847f008a16f423c800906aa07fc00686ff0b7a1704028c93f0d3e041a006c0090dfe003446f87390e761b0c373867d0d1201fc028809900e216fc23b81b117ae15141aa40718dfe049400485c700e215b42118b9906aa0d2428f85ef0cae188c2e78dda80a313a437f800d11be1ce439d807f0dce002438880510b8e01c42a385710ada0b642b48423001621cc5cc835509160224167873d137e01f40f740518dfe003439c873b0d6a16fc02840b786fa07b40bd407f8d6a002409a80518d2e2c4a006c6ff024a0024388807f011a003409a85c7038e079c0d58051131a0dfc14f81a90315014602c80270dfe049405b89930b9e260c04d839709d2128c06d81f907560e041a586ef10be21ac5418a850ee2050c0a4811500aa263c33e85130c0e261c18d8051115d07e62518059004e1bfc0928009026a022c5238969009624bc36c8b1318c22ff4289849b008a0b84125400d80fe1bfc09284e900121c440068021032e147c28a81e70bde171c03885470ada0b64211848b03f2291c37381fb8622188c6ed41f987562e64044837d137d003603f8009001a146c0f382770b8d003627480090dfe00341c8809f00ae24ec13b83ab18c625641818c6d02d9003603f808d0dfe0494004864b0cca19a4111835500e206ac0c583ab0352015c49d8959001a0c0a0d4c37310b9062e37f8a47013e0a1428c8497040605f203fc0090dfe1e2c03f809f0ad2041c28d837f0b8e19a40da81e9032a01b442e835480ff1e4c37f812509d2002438884a3035200840cb851f0a2a17bc03f85470aba15b416c8423002a002c0098b9903160f4442383490db21bbc1af8ddb13ce08ac229407f8dfe04940d48021032e147c2f787930f160e5c27480090e4a318c2e381c7085602bc47b872f17ae1a9414d80550446122c0af895f115a25e41a482db0dde0d8442f886b15061f9403f83bf057e376c3c385290b2506a63c9878b072e1bfc09284e90012260c4488969129a0b6c05b89930b9e04d42e3842b015e1ad436186e50e5e2f5c352898f1376192c11183930a52092c0cb81950a3e01644c3881514e20c640d741358aba15b44dd40b780121bfc63183e3071d002637f86830cba041c05b87350e761b0435a864916260dc409a85bd013e002431385ee81cf039c4c341358cba1a0c37f80b70e6a1ad4589857100b2151c39d86c10c920dc46bd86e7020e23dc088847f013e01542f78135129a06a4495834f1a2506a634186ff016e1cd437380550cba1ad45898125020e1c940f781f912be057e1ec8000826b1bfc05b81250d061974083873b0e6a1b043248371013e01546bd86e711ee044423f81350bde0ff4275846f076a06fc35a8b130ae201642a3818b03520d243778b9f10d203243d48ccd02bd06a649780b70dfe1a0c39d865d0e6a1b0432483711af61b9c47b811108fe04d42f78107013e0ed40df86b5162615c402c8547024a18ac39281ef03f20d745f982a0826b1a0c37f865d020e02dc39d87350d8219241b8809f00aa1b9c09280270702008409a8986813f027c4c640b78cba1a0c2cf844d0b3e197437f85b309062c4c04c86b90d6a168a004c6ff0cba1a940d4862b00aa101c05984a3024a1cd439d86c10d8a1ad437380af0c922c4c05b8371052609d42a38571001207ec02c817d08a60bd41ae831301920a845cf8349064e257c4a7888903210a864c188910c0206444c940558dfe02cc31389cb09fe0154150898e83c30b744c740558b2e167c37f80b300aa36bc33481e080ab1bfc2cf865d05462c4c35c86b50c921cdc1588054854719742cf85b308990a8637f80b3024a1cd435a82a106922e4c435886115362bc41ce857108460164151867512790e7637f8c63073a2c4a211c55d0ada36ba151c6ff0e6a1ad40f78af1024a02cc45287250946197458981f90a8e2824151882c883b19a42b686a50a862f5c043875c882f0f3c1e684e909da22fc41d44138e820ca2207c92f1b2e26621b5c18306d510263a3832887f30cbc4cb42bd857a251a081c10300b106be27686ef10c22bc452e83d9033a00fc49c81af0be90fce151819c84e3173c27683290dce2f6c68386f104e2202213ec4510651063e1948747132e09f40c743f194a6390213ec74701ca189c108898709fe31b41d083e104f9063e1948747132e0fbc02c83f109fa13fc4c38571031d0fc6194874500b21d1c4cb83ef042215c40c7898707b20fc437783450742122c1f085f5105617fc1c1896887e308444308af11c8a003a1f7c7470a590fae0f1805881f303e402c41cd8aba073210dc6d704361c8a1f3c627002d0e9e0078016851715ac02c41a788ee059c0b0805f104d016e4718a0f1daa25fa02cc8ef00b623bc3a68c2b1202069c2e788ef00b223ec3a58907120a1b5c2d686ff16260a141d388fd0b2e1cc428d8519118223d41a9828b0cae23ac33e86e70e690ee66598184850b11ec286828500890e9e02c88fb0dae2c4c32e83a686b31d340834347868e13520c2c0ff01e6041424f8ebc81f703ec02e8166823711e40334059834e23bc3a689050236192c4778059069229344308af10e8e24245b089070042230432e866918b2) (ReplayFast.packedGroup 6 0x2bc41f940358c4600d2024c8911306173c58085f10087084c1de403b80120ca401d8936806b189c01a403b8652013c3a38051125d00d60048329006a00ec15c874700d900ee0228009065200ec1ca88db17ae19a401a89370dae041c364804300aa1c1423c817d02b21a94024808d012601aa02ac50d023a2abc2a1819b029606e2021c009065200ec1ca8669006a24dc08387050d921b1c36b847911b6010c0f7838900aa1a94024808d012601ac410850d00f101ae36b80090232146c0f488ce80ab097412c825105920c4c1048420806b0024194803b072a19a423c88db008601142518747009e261c02a892f0db207bc1c48035099a01ac6b983f708ba01ec192857480d7148c03c40358cd2002419488db0db21c8c36486010df231541c481ef1122260c0218bd708f2263c01a819700f201ac2e3859d09b21e7c352804904860adc19e894d05b60d2c038406b80120ca446d86d90e461b241c485b9039206cc035407988f219a4004832911b6150c2e181b700d71e7c21381e8806b263c01a851509ca150c2718e1b017d00ee0048329085e18ac32e870106ca013c49b8747130622444c383d909fe015449786d903de1c8c2a3860118aa0a8406480db01c6034c0cb863f00fe263c1d0807d071a0b6c03c82c70d0a20ac41a8833105e1a943e987b908de2d34135806b00760a04224407f8df20f642e7848b197632f4256820d0caa0ef440489330b1e14c202ac0090652014415c80590097039427f83d902da01544b486f900960b540cb8855074101f623b85150f8101460c78211032e221c028404f8e8e264a01dc2db074a0a24035807d07b21be4148803b03b609ac0528555089100ee1ec80e30ebe06440278555007501f61ec86f905021954135803b01c6013c3af407987b2173c16d86f909fe391449c882d041a0a0432a82890fae20343c48225114101c62e78b931b26217c430821310220b7c52e8af1091a0ef40ce405581ca0f22028cb9701c21fa201dc36706d2098c01d40438d7a1b2c3914027840a2e4a006c21109f20d4472e40098dfe00340288107001215b41f1847917ae150c5898055083a01fc36c859b0cfa101423b80270c4e0c0c07385cf0e4a010c448898d125e263c1c588a31165010e16e83530cad002603886ff00a2041c006800913760054005801306aa21cc1e5849f079a01e42c1859b0b3e36bc03e8c631626376c35a8087197e010c007408788fe01fc6e7407d801e0024038800d13760d54009801500160f2c1e680790b3e16cc37f805100fa01fc6e78cbf0a8e041c439859b1b5e13b40fd407f8d12021c352407d80f216cc028859f0e5a113203cc00900e21bfc02881071376049402a80790dce1b945cc842300fa189c65f407d8a8e21cc276871105b2122c04489bf03de188c03f40798dfe002403889bb06aa003439a868908ee1a6c088405580a2003437f805480e3014400686ff0b2e157402ac5c5010a113c5894051801a002437f866902be014409a89bb0b2e1cc413685c30b8a02144c6898708de015403e40518cd2199400680090dfe057c03c834f0692189c0b886d9013e165c2ae82010bde170c2e2808500fa0df4191846f00e2014204fc0150016004c3014079801e057c03c82230cd21994325800d0012027c10886ef10c22bc4313818b002a002c0098cbf0b1a20b4432418b8dfe165c1008323105a17ba0afc669001a002437f815f03161cc4136855d04ee0054005801309da105c372883a8317166c2cb80150016004c6d783cf09da214c439415f8cd200240af859b0b2e36bc27a8cbe82bf003400486ff0e6231d40cb85ef09ea13fc13b82ff13f1027e007864b19f601e63348665001a002437f8ddb0b2e1574398826d0b861714042807d13fa273c237805580e21e2c028c15f0855003600486ff001a166c2cb85b118c60144334822318c236bc1aa851f0a3632fc48a807f001d014637f800d0b36041c5fe800f0a3e00342d88b130db21bfc0838c630b36160c388805102da015403c899313fa273c18e834f09160d8203cc00d0b361bfc2d88c63020e2c4c36c851f00a205b402a858309d201e44c6893b13920d3c10883610d622dd203cc00d0b361bfc2d88c63020e2c4c36c851f00a205b402a838300b204e42c184e90086261c49a834f042203944644055931e28244e5893d13f20d3c1088d9280a300342d88b130db21bfc0838c630b6e16e42cb859f0b3613a4004809f00a2263c5048daf00aa25d449e834f0d120b545ba8099042201e4162873c80a31bfc083809f0a3e00342d88b1318c6160c388848b00a2264c4e7831d069e0d82028c6ff020e027c006851f027216c458986d90b0613a4021896d130e24d41a782d516ea1bbc108886b05722a6c48c805880871ad42ec8e8d102e2bc402180231c89003627480090dfe0494006846f08f2120c23f85bd18c601c4028851b0a2a17bc03e878b013e057c39a867d0d321a2458980990d761b640dd82310a8a26ec6d78ddb069e01920afc3970dfe318c09280090d6a1b0c3978b1300aa192c11183fd0166257c45689b112f2264c16d83fd00fe14a41258169069212c442f886915061f4c3d48321063e00dc20581170466099c1ed83d5116102ce2e78e7880ff057c6ed407d8dfe1ce439d86b50d322c4a038c6e703e9014637f800d0b7a)))) (q (q (q (ReplayFast.packedGroup 6 0x13e44ea8083081101de1a68a69069a1bbc03b834d014229f43578e41019200743a68003013e016401080710ad608443a5886115e202dc507850d153a130a05bc86115e201dc1a680a114fa1abc00e874d00061d2c179897f0506259445c821100421d1c19483ab049220c433e8657043d029637681310b3a138203bc0a10e9a1d2c2048077013e016405280f112fd02963a5840900ee027c02c802100e20d3416a8ded014a275422d80c3042a083c4358a9b019a003c45c89bd0ea61ebc4ea80c310be173c022847b141e08e411f40a58ad6146423f826d112e167c2cb81ab058a0b2c0a9409f813e028203bc02100e204e437f807681431d2c3a68a210006287a04fc74d003a000c3a383290e96073c06c802100e20d3404f86ef10be21ac5428a9b0ee22994020814312ca042c3738d4f131619f404b409f89d2142c27c801f01071d2c5078a2b0b36020c13680c10ab6319203bc0770ac2027c050407780ee0d54156857301431b5c391407780ee0d6204fc2230039027606d81d1032502461cc831e81130d3c0b84087814211ca03fc0f100b101ee1bd805880e3005c3a6874b0006280a036c003002d01ae2cd832880af1b2c5a5404b8ed61ff453a826705c6312201fc9e71b0228aa01dc36b00b100d62b18058803f007c52740278b36104a00fc5090006274a008c6db0ace2dba006c59915410026306888e800700241948747006a1c0c008842d06ca088c24b800d0aba247c0018993125e2534108834505a60bec3e18a6f0435004600680350aba247c00483290006013c3a3892f131a25341a28011031e0ae43138059004e261a008c00d00120ca401a855d123e000c3a3894d131a24bc448804f032e00444c7801f17fd00460018009065200d42ae800d0e8e24bc4a682d3068a26343818595093600fc2a2817702d225a437c8c4f071a2a02006c00906521d1c0048329006a157448f800d009e00442748057000624bc4c6898f00760ae4313805902da261c07284a507b21be416a8855001d00ee01d800d8022015c01a855d123e000c21683650a36192c1118197001a0024204401180ae00d42ae891f00120ca4001842d009600441b2864b00d6088a006c00d1325004602581390006002419480350aba247c0278627002101ae035804e8077000c01a855d123e00ea035c747001b263c006892e8097000c00480350aba247c0cb804b0a7601ac15c8bc900d901ae01a804b0b06015c00180090aba0164313806a80db01c4194406b8652247c100804f0e8e24bc4c6898f130e03942ec800e8097065c0018009065200d42ae891f0b8a170c0f1847f00b208040278747125e26344c3818f0096003a02bc0350b2a126c3768057032e04ac28a84e080af00d42ae80030012247c01f80570a1a01aa02bc0350aba1654381849b0a8a06542e2403f827200d42ae85950e06126c2a2803f0b8a06c402b403f80120ca401a855d123e00fc36b804f0272000c289801080d7144c194804f027200460088887126e1d1c5a88986807f04e401a855d0b2a1c0c24d85450006002448f87230c96088c0be817900ae144c01f40578b8a02140f4403f865213a4027801104221c3c4aa4011813a24ba001c009065200d42ae891f0e0610e436c838906fa000c03585950936151401f82e50dda118c02b8011036204c40dd81cd067a144c022840280230b941be817b002204bc048864480af1bb42738c85026205ea01fc55d0b2a1c0c24d854502720e2402c86d9085a01b40e684e90a1a144c027805707021d1c06d834b007d01b609c80590db206c405b81e9009e015c1c080850e8e140c06d834b0a2600fe01f898680d7002401a87030aba247c19486d90e46192c001806b009e015c3a3898f0712016406d83e1165a2ffa035c003006a157438186d90e46192c1c4805906fa07bc0368009123e10b424b81ed0c4e0ca402783290e8e0ca409c88a3092e1b6438189830c02263c4c3806b129a0b9403f85cd10562bc43e987db150a2184377833f00f60f841cf83fd177e00a433f87270e52222c7788493068101fe172843904160d5c2338105086a1e6c11e86c10412097c679827880f709142f38ab280071b6401a855d123e00240cb8003092e146c1cd82210231000e0cb80350e06157436c87230c960e2402c837d03de0024194891f0a52013c3a380571306224403f898f00f608343138987001e13b42e7881514e22cb40d78319000501fe2ca849b0a2a38d42a285c5036205ea03dc0350aba1c0c36c86010e46192c1c4805903de14a44c78bff1122260c24583d909fe17dc41a88330f72299c5768e95095a038c0698189051e01e61328267116101b601a855d0e0601e40048329006a157448f8087009e01ec09c806d081224bc4c6888716a2261c23f807e810f00d42ae806d085a0d94351807f8b8e16643cf407b80da00d42ae891f0e06065c03d84970a36225c0f5407b832e002419480350aba247c0278747125e26340c7815880db00d4381855d00da01e636c86a10e4501c60278747125e063c4c6406d806a1574381806d0f3e06c40db85c30a8a1a8c35d872280db00d42ae87030b7201b43cf80af036206cc2a286d10d86093c19b406d89d2002419480350aba247c3a38993125e2534636815880d70e3416d839280ab146c1544035806a003a028c4ff14ba) (ReplayFast.packedGroup 6 0x72201bc5c5010a077404c400d8e221aec35b86b50e821d244cb806500c6028c0e681c9034e067c0ce8af9008a00dc2378479090626ec04c81bf001a139c20786dd016500de032806315f2261c27f8741132e1ad435b80a3039a06740d3867d0e921c4401b88cb08ee04442e385150a8e103c4c786dd09160ff44c98bbf07b2338201bc741132e1ad435b80a3039a067457c8045033e069c0e487490d7601a44c784e7037e026401b81e5013702a42e381f5137500de04d8741132e1ad435b80a3039a067457c898700ca018c27f81c9072e19f43a486bd1306155c06d80df125e1b744c983d90b9e12cc404880f14ba1f4c542878d14de21843038b010be22e4c117820b0c96194c328864d067e01c46a98ae103360134053896908220a6423a8261100600dc0b787f080d304e457c89870e82265c35a86b7014607340ce81a70cfa072403280630e921c4426683fd0a46170c088840f036a1b7404c899303ca01a45df40a983ca07b42e340a395f21d244cb874100ee028c4dd847900ca018c035898f091613b40dd8583130e36e423583fd102e206457887a70f3e02a433e8bbf17f502a635286230c9607ea051c06500c61d243a0899701522be44c3800f033e01ac4c7848b09da06ec2c1846b102e2bc43cf81fd0d4a16dc05141fd8c96196c0fdc82d132502a64cb87490e820194031858300d6263c2a38711081e1b744c980a917fd060e14b80668153122c27683d9095a20243ed888b001d01964cb87490e821adc35a86df0db624bc4c9806500aa06ec054879f097a12dc2b385b31376067c0e386a50c960a5c313800f042209fc0fe8987129a054c09888ca80ab019436d89930dbe24bc35b86b5039a19f40d3819f033a26ec2e785670182015428c850d11960d444c38657131d019636d89930dbe24bc35b86b50ab601dc10181cd0a32146c286867d033a261c465835100ca263a0a2c1a7038d02a63a4874100d6263c0dd81fb0db6264c36f892f132e1e7c0a286270152261c28d81830b6e232c1a8806703ff19f4032819c828b1d243a081bb132e01ac03b81fb0db6264c36f892f03fe26ec11d81450306370a0ffc64b0db6264c36f892f132e1d243a086b70d6a18e414b81c70422060c0fe80990c4e120c4c385cb02a611dc46541fd8db6264c36f892f132e1d0400781af04fe25320a2c64b0db6264c36f892f132e1d243a086b70d6a08ec10881fd038e189c0078145130e09fc1c5894d035e01520fec1a7033a01544658351082a33ea054c1bb00ee028c4dd84790a86117435280a9034e02620fdc6db13261b7c49789970e921d0425c84bb03fe080c03b81bb014626ec1f681fd0422194c0fd42038d6e1ad40e68085039217140d3895081471adc35a86b9033e19240e382b10132120c05185ca83ff1d043a48997097612e41018455097e1b6c4c986df125e189c4c381ff07e9080e35b86b5039a1a642e141ff932e1d243a086b70d6a01dc035800b131e18e414b84f5038e103463688cb129a06bc09841fd9326265c3138ae1130e0fd423c80c1001e1a9403585cf0cfa069c4c780551ce2195a0fdcbff1326101c0a983f5119611e406080550376069c226418389d2146428d8987081a232a0bec18302f907a60c182aa8343060c0f44109830604220bfc18302fd05ee0c1817a80b3068402c40cb819601620fcc2b900b107760ee805883cb079402c41f58ade01620f6c55f00b103d607a80588203040402c41eb8aee01620f1c38300b1076e1c4805881ef03dc02c4199833201620e9c7250b55073639a832883931ce419441c78e6e0ca20dec73b065106ee2cf83288373186c19441b78d1e0ca20d9c3ad065106c61d78328835f0ec419441ab87660ca20d4c5a10651069e3448328833f1a0c194419d880a0ca20cdc3ab0651065630a832883271c2419441918e0e0ca20c7c6e50651062e373832883131c2c19441798a1e2a8a089ce09022505de1e2888c82e31d3400141698dae22a20afc4ff0f2d043e27c8392817b043c05e403d857e00f20a9c50b0e1d052e3f08dfa826b0d0c19d409d8aa20272048c2db012104c61ad81a680c3147c030412b89d62052092c49906dd04861a88b5081cf022407340fb86ba03ea08cc46d0f4100fe2f4803e820f1b7c41040f1820a0482070c2e50d2501c61a980f0803f142c00f406380e22632008c33f0d7e025407f80f3020a232c42680f119660384031801081e30d2c4a640e18d7e1b1c11e87f906ea360a031c6ff1ce9004635f86b70d960cfc24a84cd0a1a02940318dfb06de0384082884d002237bc07840638d961adc44f81bd00c6268c43f8313078e156c0a889bb0e1a0aaa031c6cb0d7e1adc363809501e6213411e87f9033e082468c837504f2026403182f081c3143424a80a50d961afc35b86c71bf60dbc04a8105109a08f43fc819f1a320dd407083b70132159c2cd808481e30cfc07888cb110e0d2c497894d0c4a0dbc0fe81051c762132078c6250ba2039e49783450741038636486b7137614dc65240cd8d921adc4d18d3f10fe156c00540bf9c7e0d5c0e98cb30f6e37ea05bc6c30d6a16cc2db8ca4816726644c78993130e122c27683d907fa02cc20587ed0e2e337a04fc6b50d8a295a041c1ab00b100762ed801c80ef165c194401d804201c43a5801d0e9a000c03b84e90a16)) (q (ReplayFast.packedGroup 6 0x2e449a874b00e902e6001801308b2048c21c8c17052e18ac00380fd022e040434b801513961bbc430887110be151c4e480bf173e192c07d80b9026f33ec00740b98fb60f7c01280151396122c44c899d0bda083409b858309a602e445886f50e3104de0938953060e01ec4b641238006001c00980fd022e11640808697002a272c377885f1392151c245864b01f60aec65f853303da09f409381b50b9e254c49a830702c625b208bc4590202272427689cb0d2e0052080c193032232fa07ec0030a8e192c003801301f603f427f806281fb001c377886101fa0f6403140fd90e22bc432585470be21a9c38c40fb93aa288450184ff07b221bc56c40bf89162b44377401580d6063c0e640138ab6001c22c864b0a8e02fc14b82cb1bb60cac0058015002632fc02783c1107613d4377885f10c21f6c57888710e321a9c35486f30dea17c407d800e81bf13d4377885f0fb61aa437986f501f502fe00180bf14421d2c4c940bf817e037c0078045009e263a06fc00308b20aec31580df017e003c00184590576001c2a380fd0962261a07ec5cf0c56192c42f88610fb62bc443885f1187a1c6435486f5130e03ee27a83fd07ae0d1c1b040df800e192c00188b9137a275400780450b9e013c50784f5026612c41fe865719f607cc42f82a50d02084c3ed884b0f6229d411b84930e3902fe0018459057618ac003864b0e9622e44de89d5001e01142e7804f141e13d409984b100020ff432b8cfb03e6217c1ee83d7054a1a043ed889b109613543d88a75022e08da027c06b031e0cc2018c18b01bd00b61728be4804f156c28d80ff0dbe002c00a8013079e0ea2003c697004e000c22c8007009d009e0018459000e009c01683ef037a14cc018402d8d42000c22c8007001e009c32586270c4602fc11782b5048e03bc016801507de018c2998537039a063c3a58993130e29c44c740bf81f602fc0038027067e1164001869f0c460aec0a8825f07de00c42998537022207340ad86c5177903ee05f8007004e0cfc22c80030b6a0fac23b86a10c4e188c15d8151005a0fbc60b81bd0a6e0ad40e6825f0d8a1ad45ea40bf804e01c2003c02700e2196c22c80070c4e0fd421c833f000602fc07d83eb0b7e040460b40fb88b20cfc21c865b004e189c14b869f017e001c1fa800301f6044407e810181fe1b7c3f08e43175103f622c854700c6305c1f7807b00d63bbc07a40fb88b2151c274851b00c6305c03d80f581de1d2c57389930afa261a077cea3133102fe0138003057a01760448bdc800f189c0038439001e009c19f845900060114038805d01de02fc2d8851b0a2a0fbc60b81bd01ea05740df8136817f02fc03840ef80e20174003833f0b6a0fac2df8c1701fa106c2668d5f1cc6039a038c0711d42232a05fc05d067e03ec0b380fd038900b62ad802d1175013e0e28089059900c65cc802d869226ea013c027000600b40278459017e03b429b8697006102fe001804f0c7a18e4018c741024d009e0018459005a14cc076865b052e18e431e85b1009e221c018833f0a8e189c07785b10a66009c22c80ed0c7a03b43a0874b031624bc006879b05ca119c05f8437182e0402077c62700061d040c5806b038e10540cd8ae70e961bdc4978993130e04946348062809f36144cc4031805a1164001804f0ab603b41f7803081db0d544dd4031831600b419f865b0c7a18e414b81c7039a06bc0d585b30b6a16c403580990f3e189c3cd8031045a0b9405f404f841600b419f84590c96000c03181c505ca054411582bb0606003c31e863916b620ac3ed83ef031607342c1806b049a189c3e48339021638cc0f0402d867e1164001804f01de07140168151043a08a411582bb061e10dc60b80ed02460fac0b040ef809e03bc0018e3f011226640a681310e8206ba016c04f01de11642a38063001e00cc276833f0006189c01683fd07de06bc0ab81310b062272027c0ef00660cfc22c8547000613a42d8851b0a3e018c0e2848b001e00b402783ef02af00cc325818b035e06ac04c879f00be188c12f8697045e073453881930322376a027c063041605441158cbb0576013c31e8639024f062c0e640ef867e151c00181270f3e003c313802d01de07042df85bd0a36071417281d30f0602645ce818b0482048c0ab87471c36097a0e9c03300c6122c27a800f0c96017c31180eb03a6097c34b822f037a29c402741d3841600c410e8cbb103d0716044840e838303bc09381c108ee240c04c41c1867e03bc001824100ae0fbc0c581c881df0cfc093879f0066133422c85330b6616c40e9818b038203bc04c8783034e1b2c0e341c1852e0b2c0ccc74b1375049e019833f0a8e024c0ef81270d0e160401683fd09ea07041458063033207142c185b1198a032409841c1824e077c22c800303f616c428d81c1038907ee19f81270666077c12b8cfc838314e460b412d838204b20eac6d70ac207545b641f5932e06e60018998829b06e470f823d01fa34c41ad809503162bfc0a68d53132d06e63a28997000614b209dc13b19d505e624a850d031e01ac0bc86e8836b155c68941a389d213b42e2806b131d05be07c8666806b00d457740df8336071a054c0f90516130a053c1a30391023e04781b9039a10ec0358400814706dc0e640698d6a1af43c181af0131019635b86b50356) (ReplayFast.packedGroup 6 0x1d432984ff132e1bbc4308af1083d00360fa8023001a1b7c0a8801f067e009403880f10e6609a402a80f30022013c28680a5005a213417b84190611009636f851b01fe399c71f809f0fc20c4c75f84c50d96106c013806b014601f200fc01f001a05440118075004a232c4cb808500aa253401c8bfe80ab03c4399818b196603cc4264039931e07fc27c86ef10be1f6c5418115070a0b6c054876c804b1b7c28d835d01fe38fc73383130fc2089c75f8027083605c44cb401f819600360118075125e007c00688cb110e265c042898f09f21bbc4358a9b008204d44a6803103fe2ffa006c92f0046146c006833f00ba062c0a68131011a024c1618241035e01a419a811f007234c2006c99717fe01d44488983125e265c00680230a36101c02a898f03fe01dc4a6835b029a04c412081af00ae009203bc4f50dde21844388af110d62a6c1698d15041e085453280c900ee193438985eb03021e1203bc07707ca130a03bc5470e32003c35380df0be10156035817105ae04f200fc92f00460a2c00f833f00ba221c0c5814d0a3604c4113802f8482048a00fc023051624bc03a8891005e232c4cb815d130e007c061885f10d6218454187db15362bc402a898f03fe02cc4a6818b00fe0f8403b89691aca071c16a86f716ba291400686c90f0a083c06484c903020f4c3268c7e81670b4c3b6811501530e5c0de808183ae003a02ac06b00aa04f2017c023005702a400b402380ea018c0408023067e02fc4cb8ae1016601c45ff800f0b9e0b940c580631196140c06d81510aae101c1ec8271008a12cc4c7800d101e01ac0b8816308ce29bc64281090be200ac017864b1aa609ec14c40b3932e2b8403a80630102008c05f8151067e155c3888627130e0f6427f800d02c625a437b8d490c96003c2e7804502360ff4266848b016612b4237880906161a9208dc98f0742063c035851505b6005406484b314ce396c359401580fa0c4c0d386cb002902fe19f892f00ba045c07289970c4e261c138800e8047018c0408075132e2ffc2ab83d909fe008c46580db1662030a011c55709fe0f6405f8983112204e41d086ef10be21845418a5d15e2008c25684b3044a0e1c32686510d62038c25382190fe207cc0ba40818196020419f806300ea24bc02e8117110e062c24584ed132e0cbc1ec83e102361c4c38b84ad10120486431800e82370f642458b2d197a17c417c87151ae9020603a80cb132e018c388892f081e0204465812117fd02064cb898311220fac19781a307b21bbc157886b10c22a6c52e8af10a963434040802387b229742a58af10046154c66b410187d603dc1ae876880ef06bc0d580990906059403b812680cf18dc34040038006067c0d381ff08ee27540808896801300c400480618006004c50784f513aa11fc0308006804f159c013401382e21454035818f002a1b240c984e10596004c094811a800f019c00382cb00ee170a06ec18b031200c40cd80dd06ed03b632983d918d21a9c65e40c185ca09c469c8d76810b01ac0bc84950a1a03040b880ed0326156c09685c5010a06820b8c191033e00520b2c183052a03b2093c127037a064c0c881ab00ce08ec0764061812601820b0c19711c502de2a185cb0b8a120c0dd80b7028a02620aec28b112e11fc28c81dd03ca170c04c8077034e060c033823b1375054e4658153130d00ee2a3803b017e064400a8a0e811f06540c8808e8153146c05480f905160fac44b85430b8a115c1fa81bb00ee01fc0b28058804713fc1ec8d870bee17c463f80230ba620943a887ab042d00c60c48030828b06240d9814480c306ec03040398072131a0adc23303ed05063818d54809b01340a0413d8a1a01ac060813c82af062c0cd8336824706bc19a40dd81ba0cd208bc0e7110d03ee07d8a2a821b14540dd8e5281f703fc50180f7019226f445c86270c46275451084ff01420f642a687570dde072c430848f14ba010c0af40c780d6013c0de83fb0cfa2efc0ce40b9916224cc37e8368807f00fc14e400b8d961b3c09c802100c602e417582e906f2031c07d810d0e9a156c2b3800b0e961d1c51580d7000e043e0cf8648821b031c010860b00c503ee05c81ef018e02e417282e70042018c3a5874d01f604062ad82ee81fb2aec4bf40fb8d961b1436787471bda00fc0cf8649038e07341378de281af0ba417386cb0d8a09d415982b1038d031e05c82e70e96031c4bf874d000625f2063c02100c604e405c82e905d60de436886bd13c60b94168874d01ae14340018963018e283206bc02100c61d2c3a6850d12ca283c063c399021d02e61dd8171003a043202dc05b12fe0e644cc40a189fe014456c403f807e001c3a381b8807f1d040034025831606bc0e340078c4e001a009c32b00d6063c26e851501d9001e009865b08b2001c00180b918c9001e01f8697000e192c2a380030a5214cc29b81ed04fa049c00a802514962e4c27f885f10c2335c3ed8a8514ba21c41e183db07aa1d2c70083870e321f7437988b1131e25341198766804b22e44de89d512ca283c5c984ff173e122c05f83fd10be0094069836107aa1f6c54287dd17ee195c0d684d101ae031a01fc0130006028401f855b1405028605080b98026196c22c81988143156c0314013802601d605089928027000c2a3864b000e004c07d80fd1392))) (q (q (ReplayFast.packedGroup 6 0x24bc00188cb110e14242bd885f10d62a1454d8771001625340c581f900821cac176819b0062042c33e80970679002e00080750016001a001c01703de24bc111813f001625341d0818b099a07e400680630dae000a006c35b001e03941388bfe8017005c11181ef125e2b8409f831503f2002c03186d702da05043918573168e067c31386a5090a022c52381c7037a063c2d3400b868a03944038ad4800f001c004c74d0001001e73a800080071c8c5a3819f038e07340d584de800301b4008800d0006007400580090046251c4b286df1cfe062c0788269005e000400381e90312066c0ab86d301c21fe410383d1018a0dda003c00b005e09a436f813902a2004c233806b02f214340528eb1030a0c2405680ab0221000613480f10dbe01d414581030196001c03d8083023a132428c8a0f07a6115c1fa89d5000201642168b8106c5004e36f818b0772119a004c00d000604e403a80110046002400981cf002e02143138a0f022a13e41a980170272275406181ff10be21ac54187db0fca016c0c48015077e0e5c0e381bd03ae065200ac03d001d004e01180171dc60034008800302720d4c011801d128e0a2c36f8103023a030c42f8a8300f6016a004c00d0006008c00883e7027200744a380cb06a62754061885f1506005c042816300b5000e00680030e96238a003c6df0516040c26240038022003403a80150112001c0238009002e004c3a589650066000c018888f05e6294443084b11dc500260068015000e011c00880890a3601d401189bd12ca00cc00f80170c4e000c4ea806100620f8444786ef0012217c435820f042a2a1454d800f148a1d9c32b80d10be5007e1ad851b01f20a2c0988227005d0056008851b0dbe0d7407f87e11d7e13140b3802708ee16d40c881b7037a073405782b51af6097c01f8172800f00341a48315002201d400382bd05060b4c00b87bd15062a143a58025002a283c27a8ee2802b05e453080c68027004428d83eb0516225c05b80ba800f004428d800d00ea008c4a38015002e189c003804f002601140ce400793aa22e44de801705a60d2418a8a0f09ea07fc3778d1510be21ac107821515061f4c54d82fd019203443b08851000e25fc07e8091001e173c11a86570d02019c4db40078312007c0d981b10132120c003401f838e06f435a86c3037613142d98006802b00ac008c06d001a00440318021003d0046008806300ea00dc0118e65099a00cc077818f0a2a01ac60883d909fe00941ae8e9701f601f400b8015028a069c10181e9007500de03a800d0046399450783d900020e9a012c96518da0af2011c74b0019004600680630042007c03a800d00221d2c28a806b002e189c0098023034e067404c80450219008e0f389028023018c0108011003f1d2c0b0401180c6007c1ad80330e96005c0ac862713aa0044044815105ca003c017827108ee032421980230132017c241873d01d60c240398858802313b400840238376019200fc74b01de283c27680170c4e2754008c6ef09da0d7c007400d80da008c00f8011001a021400b400d803e009400888cb001a263c27c8039125e0b941ab803703d100e6006899900ea194c0088211110e3972011c01f0022003403a806303ea232c281899700462ffa01bc0dd1a4e055a00fc06d003e0a2c012818b0022232c00680751332194c01b833f06a224bc36f810304d20b942648733023a131401783d30416263c28c8083130e115c02c85f71a4e20ac1b18e15067100de00f828b004a00e4035850d006e06bc0de81a7002d00e603a800d1332194c00f80250022232c4c784f9132e015c4978055041604da00fc06d004a00444658997003e0cfc1a8892f05ca00e40358171005e020c03480990906026a034c1ab0f8d00be0c5802e8073007c19f8063132e01d400689990ca600944c786270071007e4cb89990022232c006807517fe018c448801e804b01dc012801100e225344658075132e0214313806880ef01b4012828b002201c44a688cb001a01d44cb8057125e1b7c081811d00d2146444b8aef098a130c11381dd03ca12643d183e9000a0264139811880d3263c08a84f9130e030c0ff885f0fb602040de83970275015e4cc86530422189c0a9402580ea003400888cb00e2018c582889103ea007e061886115e229741ec85030ca6152c433815f10de17c410980ce8023004428d801f03160d6c0a68131011a024c12081af00d2015c3c1811f1d7e089c0b385b50391007e57c894d0022146c0068075130e007c27a8c6d125e2b340928024803f01d44a680110a3600344c7818f00d6304400f8077004b004470d802480ef263c0bc810b125e045c1698a7d0f7a2a0c5428877072e031c00b401f802205e4085804f008a01ac0c780750a36003419f8acd029e05541698a7d0f7a2a0c43b8253072e072404780cc802307d403a800d0ca6004419f8063003e00cc57c803989da122c0c58075130e0f644cb83e1197a17c441587150241007e57c8063001a01d44c384ff003e008e2ab81d90d5203b200fc063130e265c008894d00ea0034329801f131e003c095831914e1007e008894d068a24bc07b83eb00c6261c4cb84ff001a1c4419f818f00d614543e085c5028a151c07a401180c607d40068983112201d4008855701422c12008c011130e04041fc892e8023) (ReplayFast.packedGroup 5 0x18ac009882b10661f6c54287a91aae2efc28382a50582044a009c5050b9e263c1fe825511222d6c2f8820b041a22ac02a889b0b0a01c41b0400d801624bc00b813f06fa1b64465818f001a20d4578877110c2030c19f807105ca01a43cf801308ce386c0978c85158a06a40bf401385ca032404a87b7047a2bfc12f810b0099003624a818f002e04fc1be86d90b9e2d6c2f8820b07a600344a682e506ae01a401684670f6e17940798aff168e05ec3918ccf09523182006c5cf0be20f5c1e98b5b041a1254300802913060d2c16d86ef10be21ac54187d3150a1dc43d28013001a03240a4814300a61f5415388ae802712540c786010db204fc4c18891061a0c1426486d30a8e2d1c320818d0c56071c1cb80b88023173c6ad83d91026203c3d28a6f1c8a17c4143809c8017232c44380d907e20e2a003c017000200243a48999001e005c000800907ce261c2828075000a000c09f800700c61b5c005835d01fe0df43f08011131e004c32587230ae62d1c0cf801507fe0c4c1fa8e1b04b2096c3528485011602c40b480eb148e06f200ac6cf01ae1922009c35d01fe1f8430086d70a0a260c448800d10562bc454288611aae12c41178013129a062c23384291c35004e5428d570fb61f4c2e783fd04aa0b6c00d8319062e135426b86a9092616bc1b38c3f07ba01e2006c6d7027e173c5ad85f104160f4c189800d0991004609f83a3020e003636780d7168e1c84087400b925e05f41088d15129a062c1ad81a505da066c05380dc800f00241f38987130622440028003000201d4251855101420cfc00386d9001625341d084cd0a420302005c601130601d4448855100a21fb441c83d90b9e141416d800b0caa193c15080e301a6003402180491162056c415400d891a089437e8e5880170f642a885cf105a32f44158835106620bc354848d091e1f4c3dc8a671742038c006807906da0d9c005818702d60a9c106828d010e012a006c06f08e21122005c28f030e0db2003c33f125e039c072827100b900160038009000a31544974005800200140048007000601d44cb88cb06a20844284813f0016018c36b81eb0e46192c09b400b91960d4410888910015001600381db0012265c0008009000e003436b81eb02de263c279892f0006128c07c8075042204e409f81e30e4625a463086690cba0b5405a83d3000a0fd44c3801903aa20ac41983e1001e1f6c3d4830107fa389c6fa80e90f1e1dda006c009132e018c03a8003001224bc1088001001a25341d0835b099a189c4c385211aee003a006c21111220d14005c0d517fd001607c851d006a0012001c0010e9a001c000807503de)) (q (ReplayFast.packedGroup 3 0x1b6400880630c02003432586550c9e1c8c5a3819f002a004c4c7852507fa02f400c814b024a02540828055109a25340f8811505b6190c458401987fa173c2828891067e0d5c37786570266253442f886b054a04543c087db0ee2051c0bb4013802e002403a8001000600141f389870e922664006864b000e232c0088063001624bc36c813f0e4615cc5a3819f002a0df40c78495038e073436981c30bca11343db8485148e0d5c0788467065a1e62006c00900ea000c00283e7130e001c005892f000214143a48999027e232c00880630c021b642e78029008a07444c1800d131e14941fe8201017a09546308723168e) (q (ReplayFast.packedGroup 1 0x188c00180010e8200043a381f480071d14000c017001e002403a8003000a0f9c4c38007001624bc4658017000214144c188910b9e00a43a48999027e) (ReplayFast.packedGroup 0 0x2e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2313460 : (runProg 6 (evenMask 217) (s2313460,get4 s2313460 0) p2313460).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h56 h58 h59 h60 h64 h84 h94 h96 h116
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2313460 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3689,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z849 65),(R Z4136 u56 56),(R u65 Z849 65),(R u65 Z849 65)⟩,Z1813,Z2592⟩,⟨⟨(R u7 Z306 7),Z3901,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1083,Z2055,(R Z2830 u56 56)⟩,⟨⟨Z483,Z3974,Z483,Z483⟩,(R (R Z1313 u30 30) u58 58),Z2238,(R u121 Z3136 121)⟩,⟨⟨(R Z651 u69 69),Z4064,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u94 Z1535 94),Z2381,Z3382⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3746,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z899,Z4156,Z899,Z899⟩,(R u37 Z1876 37),(R u116 Z2685 116)⟩,⟨⟨(R u7 Z340 7),Z3921,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u7 Z1139 7),Z2112,(R u116 Z2898 116)⟩,⟨⟨Z520,Z4011,Z520,Z520⟩,(R Z1364 u59 59),(R Z2270 u124 124),(R u94 Z3204 94)⟩,⟨⟨Z700,Z4083,Z700,Z700⟩,Z1559,Z2420,Z3446⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3810,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u84 Z948 84),(R u37 Z1910 37),(R u101 Z2738 101)⟩,⟨⟨(R u65 Z418 65),Z3939,(R u65 Z418 65),(R u65 Z418 65)⟩,(R (R Z1205 u20 20) u56 56),Z2164,(R u121 Z2936 121)⟩,⟨⟨Z568,Z4028,Z568,Z568⟩,Z1395,(R u101 Z2320 101),(R u64 (R u60 Z3265 60) 64)⟩,⟨⟨(R u71 Z749 71),Z4101,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1659,Z2479,Z3566⟩⟩,⟨⟨⟨Z185,Z3859,Z185,Z185⟩,Z1023,(R u37 (R u7 Z1971 7) 37),Z2784⟩,⟨⟨Z456,(R Z3956 u56 56),Z456,Z456⟩,(R u57 Z1253 57),Z2219,(R Z2998 u124 124)⟩,⟨⟨Z595,Z4045,Z595,Z595⟩,Z1459,Z2361,Z3327⟩,⟨⟨Z795,Z4118,Z795,Z795⟩,Z1732,(R u121 Z2525 121),Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3707,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z859,Z4141,Z859,Z859⟩,Z1820,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u71 Z319 71),Z3905,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1097 u30 30),Z2064,Z2841⟩,⟨⟨Z488,Z3979,Z488,Z488⟩,(R u94 Z1320 94),(R u60 Z2242 60),(R u121 Z3143 121)⟩,⟨⟨Z670,(R Z4068 u96 96),Z670,Z670⟩,(R u94 Z1545 94),Z2386,Z3388⟩⟩,⟨⟨⟨Z61,Z3763,Z61,Z61⟩,⟨(R u84 Z904 84),Z4161,(R u84 Z904 84),(R u84 Z904 84)⟩,(R u101 Z1889 101),(R (R u116 Z2694 116) u124 124)⟩,⟨⟨(R u71 Z362 71),Z3925,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u71 Z1158 71),Z2132,(R u57 Z2924 57)⟩,⟨⟨Z526,Z4016,Z526,Z526⟩,Z1373,Z2276,(R u64 Z3220 64)⟩,⟨⟨(R u7 Z720 7),Z4087,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1590,Z2432,Z3479⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3820,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u84 Z997 84),Z1931,Z2748⟩,⟨⟨Z440,Z3944,Z440,Z440⟩,(R u84 Z1220 84),Z2168,(R u121 Z2940 121)⟩,⟨⟨Z572,Z4033,Z572,Z572⟩,(R u60 Z1401 60),Z2330,(R u64 (R u60 Z3276 60) 64)⟩,⟨⟨Z759,Z4105,Z759,Z759⟩,(R u37 (R u1 Z1678 1) 37),(R Z2486 u128 128),Z3572⟩⟩,⟨⟨⟨Z247,Z3863,Z247,Z247⟩,Z1038,(R u101 (R u71 Z1997 71) 101),Z2793⟩,⟨⟨Z462,Z3962,Z462,Z462⟩,(R u121 Z1270 121),Z2223,(R u121 Z3039 121)⟩,⟨⟨Z599,(R Z4050 u96 96),Z599,Z599⟩,(R Z1470 u30 30),Z2367,Z3335⟩,⟨⟨(R Z805 u96 96),Z4122,(R Z805 u96 96),(R Z805 u96 96)⟩,Z1753,Z2541,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3713,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z882,Z4146,Z882,Z882⟩,(R Z1844 u52 52),Z2632⟩,⟨⟨(R u71 Z328 71),(R Z3909 u96 96),(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1102 u30 30),(R u57 Z2076 57),Z2850⟩,⟨⟨Z499,(R Z4002 u96 96),Z499,Z499⟩,(R u94 Z1331 94),Z2253,Z3158⟩,⟨⟨(R Z677 u30 30),(R Z4072 u96 96),(R Z677 u30 30),(R Z677 u30 30)⟩,(R (R u94 Z1549 94) u96 96),Z2395,Z3424⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3780,(R u65 Z67 65),(R u65 Z67 65)⟩,Z930,(R u101 Z1895 101),(R u37 Z2710 37)⟩,⟨⟨(R u71 Z369 71),Z3929,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u71 Z1169 71),(R Z2141 u58 58),(R u57 Z2928 57)⟩,⟨⟨Z538,Z4020,Z538,Z538⟩,Z1384,Z2299,Z3256⟩,⟨⟨(R u71 Z733 71),Z4091,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1597,Z2462,Z3501⟩⟩,⟨⟨⟨Z156,Z3825,Z156,Z156⟩,(R u116 (R u84 Z1003 84) 116),(R u101 Z1935 101),Z2770⟩,⟨⟨Z446,Z3948,Z446,Z446⟩,Z1235,(R Z2191 u59 59),(R u121 Z2944 121)⟩,⟨⟨Z576,Z4037,Z576,Z576⟩,(R u60 Z1410 60),Z2342,Z3318⟩,⟨⟨Z771,Z4109,Z771,Z771⟩,(R u101 (R u65 Z1704 65) 101),(R u57 Z2493 57),Z3586⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3874,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1060,Z2022,Z2797⟩,⟨⟨Z472,Z3966,Z472,Z472⟩,(R u121 Z1277 121),Z2228,Z3105⟩,⟨⟨(R Z621 u5 5),Z4055,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u94 Z1475 94),Z2371,Z3339⟩,⟨⟨Z811,Z4128,Z811,Z811⟩,Z1759,(R (R Z2562 u52 52) u58 58),Z3658⟩⟩⟩,⟨⟨⟨⟨Z35,Z3721,Z35,Z35⟩,⟨(R Z887 u20 20),Z4151,(R Z887 u20 20),(R Z887 u20 20)⟩,(R u116 Z1854 116),(R u116 (R u84 Z2677 84) 116)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3915,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1125,(R u121 Z2100 121),Z2888⟩,⟨⟨Z512,Z4007,Z512,Z512⟩,Z1349,Z2260,(R (R Z3183 u30 30) u58 58)⟩,⟨⟨(R u94 Z688 94),(R Z4077 u96 96),(R u94 Z688 94),(R u94 Z688 94)⟩,Z1554,Z2412,Z3433⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3786,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z940 u20 20),(R u101 Z1901 101),(R u101 Z2729 101)⟩,⟨⟨(R u1 Z389 1),Z3935,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u71 Z1175 71),Z2157,(R u121 Z2932 121)⟩,⟨⟨Z546,Z4024,Z546,Z546⟩,Z1391,(R u101 Z2311 101),(R Z3260 u128 128)⟩,⟨⟨(R u71 Z742 71),(R Z4095 u56 56),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u64 Z1616 64),Z2468,Z3534⟩⟩,⟨⟨⟨Z178,Z3837,Z178,Z178⟩,(R u116 (R u84 Z1009 84) 116),(R u101 Z1939 101),(R Z2777 u56 56)⟩,⟨⟨Z452,Z3952,Z452,Z452⟩,(R u57 Z1245 57),Z2203,(R u121 Z2979 121)⟩,⟨⟨Z583,Z4041,Z583,Z583⟩,Z1423,Z2353,Z3322⟩,⟨⟨Z777,Z4114,Z777,Z777⟩,Z1726,(R u57 Z2506 57),Z3596⟩⟩,⟨⟨⟨Z289,Z3895,Z289,Z289⟩,(R Z1073 u69 69),Z2051,Z2804⟩,⟨⟨Z479,Z3970,Z479,Z479⟩,Z1291,(R u60 Z2233 60),(R u57 Z3118 57)⟩,⟨⟨Z641,Z4059,Z641,Z641⟩,(R u94 Z1531 94),Z2375,Z3353⟩,⟨⟨(R u65 Z840 65),Z4132,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1763,Z2573,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3690,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z853 65),Z4138,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1814,Z2594⟩,⟨⟨(R u7 Z315 7),Z3902,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1088,Z2057,Z2834⟩,⟨⟨Z485,Z3975,Z485,Z485⟩,(R (R Z1314 u30 30) u58 58),(R u60 Z2239 60),(R u121 Z3137 121)⟩,⟨⟨Z652,(R Z4065 u96 96),Z652,Z652⟩,(R u94 Z1536 94),Z2382,Z3384⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3752,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z901 84),Z4157,(R u84 Z901 84),(R u84 Z901 84)⟩,(R u37 Z1879 37),(R u116 (R u84 Z2686 84) 116)⟩,⟨⟨(R u7 Z341 7),Z3922,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u7 Z1146 7),Z2117,Z2901⟩,⟨⟨Z522,Z4012,Z522,Z522⟩,(R Z1365 u59 59),(R Z2273 u124 124),(R Z3205 u128 128)⟩,⟨⟨(R u7 Z710 7),Z4084,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1565,Z2424,Z3452⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3813,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u84 Z950 84),(R u37 Z1911 37),(R u101 Z2742 101)⟩,⟨⟨(R u65 Z422 65),Z3941,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u84 Z1209 84),Z2165,(R u121 Z2937 121)⟩,⟨⟨Z569,Z4029,Z569,Z569⟩,Z1397,(R u101 Z2322 101),(R u64 Z3268 64)⟩,⟨⟨(R u71 Z751 71),Z4102,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u37 (R u1 Z1666 1) 37),(R Z2482 u128 128),Z3568⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3860,(R u84 Z186 84),(R u84 Z186 84)⟩,Z1025,(R u37 (R u7 Z1973 7) 37),Z2788⟩,⟨⟨Z458,Z3958,Z458,Z458⟩,(R u57 Z1254 57),Z2220,(R u121 Z3036 121)⟩,⟨⟨Z596,(R Z4046 u56 56),Z596,Z596⟩,Z1463,Z2362,Z3328⟩,⟨⟨Z797,Z4119,Z797,Z797⟩,Z1734,(R u121 Z2529 121),Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3708,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z864,Z4142,Z864,Z864⟩,(R Z1839 u52 52),(R u116 Z2626 116)⟩,⟨⟨(R u71 Z320 71),Z3906,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1098 u30 30),(R u57 Z2067 57),Z2843⟩,⟨⟨Z493,Z3999,Z493,Z493⟩,(R u94 Z1325 94),(R u60 Z2243 60),(R u121 Z3144 121)⟩,⟨⟨(R Z673 u30 30),(R Z4069 u96 96),(R Z673 u30 30),(R Z673 u30 30)⟩,(R u94 Z1546 94),Z2389,Z3390⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3775,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z905 84),(R Z4163 u56 56),(R u84 Z905 84),(R u84 Z905 84)⟩,(R u101 Z1890 101),Z2700⟩,⟨⟨(R u71 Z365 71),Z3926,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u71 Z1163 71),Z2135,(R u57 Z2925 57)⟩,⟨⟨Z529,Z4017,Z529,Z529⟩,Z1378,(R u37 Z2278 37),Z3252⟩,⟨⟨(R u7 Z722 7),Z4088,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1592,Z2434,Z3488⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3821,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u84 Z999 84),(R u101 Z1932 101),Z2753⟩,⟨⟨Z441,(R Z3945 u96 96),Z441,Z441⟩,(R u84 Z1221 84),Z2169,(R u121 Z2941 121)⟩,⟨⟨Z573,Z4034,Z573,Z573⟩,(R u60 Z1404 60),Z2335,(R u64 (R u60 Z3277 60) 64)⟩,⟨⟨Z761,Z4106,Z761,Z761⟩,(R u101 (R u65 Z1692 65) 101),(R Z2487 u128 128),Z3574⟩⟩,⟨⟨⟨Z261,Z3864,Z261,Z261⟩,(R Z1046 u5 5),(R u101 (R u71 Z1999 71) 101),Z2794⟩,⟨⟨Z467,Z3963,Z467,Z467⟩,(R u121 Z1271 121),Z2225,(R u121 Z3040 121)⟩,⟨⟨Z602,Z4052,Z602,Z602⟩,(R Z1471 u30 30),Z2368,Z3336⟩,⟨⟨(R Z807 u96 96),Z4123,(R Z807 u96 96),(R Z807 u96 96)⟩,Z1755,Z2548,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3715,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z883,Z4147,Z883,Z883⟩,Z1845,Z2636⟩,⟨⟨(R u71 Z330 71),(R Z3910 u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u94 Z1104 94),(R u57 Z2080 57),Z2855⟩,⟨⟨Z500,Z4003,Z500,Z500⟩,Z1338,Z2254,(R u64 Z3160 64)⟩,⟨⟨(R Z678 u30 30),(R Z4073 u96 96),(R Z678 u30 30),(R Z678 u30 30)⟩,(R (R u94 Z1550 94) u96 96),Z2406,Z3425⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3782,(R u65 Z68 65),(R u65 Z68 65)⟩,Z932,(R u101 Z1896 101),(R u37 Z2712 37)⟩,⟨⟨(R u71 Z370 71),Z3930,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u71 Z1171 71),(R Z2143 u58 58),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z540,Z4021,Z540,Z540⟩,Z1388,(R u101 Z2304 101),Z3257⟩,⟨⟨(R u71 Z736 71),Z4092,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1598,Z2463,Z3505⟩⟩,⟨⟨⟨Z159,Z3830,Z159,Z159⟩,(R u84 Z1004 84),(R u101 Z1936 101),Z2771⟩,⟨⟨Z447,Z3949,Z447,Z447⟩,(R u57 Z1239 57),(R Z2193 u59 59),(R u121 Z2945 121)⟩,⟨⟨Z577,Z4038,Z577,Z577⟩,(R u60 Z1413 60),Z2346,Z3319⟩,⟨⟨Z772,(R Z4110 u56 56),Z772,Z772⟩,Z1712,(R u57 Z2497 57),Z3589⟩⟩,⟨⟨⟨Z285,Z3875,Z285,Z285⟩,Z1062,Z2029,Z2799⟩,⟨⟨Z476,Z3967,Z476,Z476⟩,(R u121 Z1279 121),(R u60 Z2229 60),(R u57 Z3110 57)⟩,⟨⟨Z626,Z4056,Z626,Z626⟩,(R u94 Z1476 94),Z2372,Z3341⟩,⟨⟨(R u1 Z814 1),Z4129,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1760,(R (R Z2563 u52 52) u58 58),Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3722,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z891 84),Z4152,(R u84 Z891 84),(R u84 Z891 84)⟩,(R u116 Z1858 116),(R u116 Z2679 116)⟩,⟨⟨Z334,Z3916,Z334,Z334⟩,Z1129,(R u121 Z2102 121),(R u116 Z2891 116)⟩,⟨⟨Z514,Z4008,Z514,Z514⟩,Z1355,Z2262,(R u94 Z3193 94)⟩,⟨⟨(R u94 Z690 94),(R Z4078 u96 96),(R u94 Z690 94),(R u94 Z690 94)⟩,Z1555,Z2414,Z3434⟩⟩,⟨⟨⟨Z87,Z3789,Z87,Z87⟩,(R u84 Z944 84),(R u101 (R Z1904 u69 69) 101),(R u101 Z2732 101)⟩,⟨⟨(R u1 Z398 1),Z3936,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1182,Z2160,(R u121 Z2933 121)⟩,⟨⟨Z547,Z4025,Z547,Z547⟩,Z1392,(R u101 Z2313 101),(R Z3261 u128 128)⟩,⟨⟨(R u71 Z745 71),(R Z4096 u56 56),(R u71 Z745 71),(R u71 Z745 71)⟩,(R u64 Z1624 64),Z2470,Z3547⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3840,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u116 (R u84 Z1012 84) 116),(R u101 Z1940 101),Z2780⟩,⟨⟨Z453,Z3953,Z453,Z453⟩,(R u57 Z1248 57),Z2207,(R u121 Z2980 121)⟩,⟨⟨Z587,Z4042,Z587,Z587⟩,(R u84 Z1428 84),Z2356,Z3323⟩,⟨⟨Z785,Z4115,Z785,Z785⟩,Z1727,(R u121 Z2516 121),Z3610⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3896,(R Z294 u69 69),(R Z294 u69 69)⟩,(R Z1075 u69 69),Z2052,Z2805⟩,⟨⟨Z480,Z3971,Z480,Z480⟩,(R (R Z1310 u30 30) u58 58),Z2234,(R u57 Z3123 57)⟩,⟨⟨(R Z646 u69 69),Z4060,(R Z646 u69 69),(R Z646 u69 69)⟩,(R u94 Z1532 94),Z2377,Z3357⟩,⟨⟨(R u65 Z843 65),Z4133,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1765,Z2577,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3691,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z854 65),Z4139,(R u65 Z854 65),(R u65 Z854 65)⟩,Z1817,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u7 Z316 7),Z3903,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1089,Z2059,Z2836⟩,⟨⟨Z486,(R Z3976 u56 56),Z486,Z486⟩,(R u94 Z1315 94),(R u60 Z2240 60),(R u121 Z3138 121)⟩,⟨⟨Z653,(R Z4066 u96 96),Z653,Z653⟩,(R u94 Z1543 94),Z2383,Z3385⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3754,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z902 84),(R Z4158 u56 56),(R u84 Z902 84),(R u84 Z902 84)⟩,(R u37 Z1880 37),(R u116 (R u84 Z2689 84) 116)⟩,⟨⟨(R u7 Z344 7),Z3923,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u7 Z1148 7),Z2122,(R Z2909 u128 128)⟩,⟨⟨Z523,(R Z4013 u56 56),Z523,Z523⟩,(R Z1366 u59 59),(R Z2274 u124 124),Z3211⟩,⟨⟨(R u7 Z713 7),Z4085,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1566,Z2427,Z3458⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3816,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u84 Z952 84),(R u37 Z1912 37),(R u101 Z2745 101)⟩,⟨⟨(R u65 Z424 65),Z3942,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1212,Z2166,(R u121 Z2938 121)⟩,⟨⟨Z570,(R Z4030 u56 56),Z570,Z570⟩,(R u60 Z1398 60),Z2325,(R u64 (R u60 Z3270 60) 64)⟩,⟨⟨Z754,Z4103,Z754,Z754⟩,(R u37 (R u1 Z1672 1) 37),(R Z2484 u128 128),Z3569⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3861,(R u84 Z187 84),(R u84 Z187 84)⟩,Z1028,(R u37 (R u7 Z1974 7) 37),Z2790⟩,⟨⟨Z459,Z3959,Z459,Z459⟩,(R u121 Z1265 121),Z2221,(R u121 Z3037 121)⟩,⟨⟨Z597,Z4048,Z597,Z597⟩,(R Z1468 u30 30),Z2365,Z3331⟩,⟨⟨Z799,Z4120,Z799,Z799⟩,Z1749,(R u121 Z2532 121),Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3710,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z871,(R Z4143 u56 56),Z871,Z871⟩,(R Z1842 u52 52),(R u116 Z2627 116)⟩,⟨⟨(R u71 Z321 71),Z3907,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1100 u30 30),(R u57 Z2070 57),Z2845⟩,⟨⟨Z496,Z4000,Z496,Z496⟩,(R u94 Z1326 94),Z2250,(R u121 Z3149 121)⟩,⟨⟨(R Z675 u30 30),(R Z4070 u96 96),(R Z675 u30 30),(R Z675 u30 30)⟩,(R (R u94 Z1547 94) u96 96),Z2392,Z3410⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3776,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z915,(R Z4164 u56 56),Z915,Z915⟩,(R u101 Z1891 101),(R u37 Z2703 37)⟩,⟨⟨(R u71 Z367 71),Z3927,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u71 Z1165 71),(R Z2138 u58 58),(R u57 Z2926 57)⟩,⟨⟨Z531,Z4018,Z531,Z531⟩,Z1379,(R u37 Z2285 37),Z3254⟩,⟨⟨(R u7 Z723 7),Z4089,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1594,Z2435,Z3495⟩⟩,⟨⟨⟨Z141,Z3823,Z141,Z141⟩,(R u116 (R u84 Z1000 84) 116),(R u101 Z1933 101),Z2758⟩,⟨⟨Z443,Z3946,Z443,Z443⟩,Z1224,Z2170,(R u121 Z2942 121)⟩,⟨⟨Z574,(R Z4035 u96 96),Z574,Z574⟩,Z1406,Z2336,(R u64 (R u60 Z3283 60) 64)⟩,⟨⟨Z764,Z4107,Z764,Z764⟩,(R u101 (R u65 Z1698 65) 101),Z2488,Z3578⟩⟩,⟨⟨⟨Z264,Z3866,Z264,Z264⟩,Z1050,(R u101 (R u71 Z2000 71) 101),Z2795⟩,⟨⟨Z469,Z3964,Z469,Z469⟩,(R u121 Z1274 121),(R u60 Z2226 60),(R u121 Z3041 121)⟩,⟨⟨Z605,Z4053,Z605,Z605⟩,(R Z1472 u30 30),Z2369,Z3337⟩,⟨⟨(R Z808 u96 96),(R Z4124 u56 56),(R Z808 u96 96),(R Z808 u96 96)⟩,Z1756,Z2551,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3716,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z884,Z4148,Z884,Z884⟩,(R u116 Z1850 116),Z2646⟩,⟨⟨(R u71 Z331 71),Z3913,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u94 Z1107 94),(R u121 Z2093 121),Z2858⟩,⟨⟨Z503,Z4004,Z503,Z503⟩,Z1341,Z2256,(R u64 Z3161 64)⟩,⟨⟨(R u94 Z681 94),(R Z4074 u96 96),(R u94 Z681 94),(R u94 Z681 94)⟩,(R (R u94 Z1552 94) u96 96),Z2409,Z3427⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3783,(R u65 Z69 65),(R u65 Z69 65)⟩,Z935,(R u101 Z1898 101),(R u37 Z2714 37)⟩,⟨⟨Z386,(R Z3931 u56 56),Z386,Z386⟩,(R u71 Z1172 71),Z2152,(R u121 Z2930 121)⟩,⟨⟨Z541,Z4022,Z541,Z541⟩,Z1389,(R u101 Z2307 101),(R Z3258 u128 128)⟩,⟨⟨(R u71 Z739 71),Z4093,(R u71 Z739 71),(R u71 Z739 71)⟩,(R Z1600 u96 96),Z2465,Z3506⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3833,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u116 (R u84 Z1005 84) 116),(R u101 Z1937 101),Z2772⟩,⟨⟨Z450,Z3950,Z450,Z450⟩,(R u57 Z1242 57),(R Z2194 u59 59),(R u121 Z2977 121)⟩,⟨⟨Z578,Z4039,Z578,Z578⟩,(R Z1415 u20 20),Z2347,Z3320⟩,⟨⟨Z775,Z4112,Z775,Z775⟩,Z1723,(R u57 Z2499 57),Z3591⟩⟩,⟨⟨⟨Z287,Z3876,Z287,Z287⟩,(R Z1070 u69 69),(R Z2035 u56 56),Z2801⟩,⟨⟨Z477,Z3968,Z477,Z477⟩,Z1288,(R u60 Z2231 60),(R u57 Z3111 57)⟩,⟨⟨Z629,Z4057,Z629,Z629⟩,(R u94 Z1477 94),Z2373,Z3351⟩,⟨⟨(R u1 Z823 1),Z4130,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1761,(R (R Z2565 u52 52) u58 58),Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3724,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z892 84),Z4153,(R u84 Z892 84),(R u84 Z892 84)⟩,Z1866,(R u116 (R u84 Z2680 84) 116)⟩,⟨⟨(R u7 Z335 7),Z3919,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u7 Z1132 7),(R u121 Z2106 121),(R u116 Z2892 116)⟩,⟨⟨Z515,Z4009,Z515,Z515⟩,Z1358,Z2264,(R u94 Z3194 94)⟩,⟨⟨(R u94 Z694 94),Z4079,(R u94 Z694 94),(R u94 Z694 94)⟩,Z1556,Z2415,Z3437⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3791,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u84 Z945 84),Z1905,(R u101 Z2734 101)⟩,⟨⟨Z410,Z3937,Z410,Z410⟩,Z1184,Z2162,(R u121 Z2934 121)⟩,⟨⟨Z554,Z4026,Z554,Z554⟩,Z1393,(R u101 Z2316 101),(R Z3262 u128 128)⟩,⟨⟨(R u71 Z746 71),Z4099,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u64 Z1625 64),Z2472,Z3563⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3854,(R u84 Z181 84),(R u84 Z181 84)⟩,(R u116 (R u84 Z1014 84) 116),Z1957,Z2781⟩,⟨⟨Z454,Z3954,Z454,Z454⟩,(R u57 Z1250 57),Z2217,(R u121 Z2981 121)⟩,⟨⟨Z593,Z4043,Z593,Z593⟩,(R u84 Z1434 84),Z2358,Z3324⟩,⟨⟨Z788,Z4116,Z788,Z788⟩,Z1728,(R u121 Z2519 121),Z3613⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3897,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1076,Z2053,Z2806⟩,⟨⟨Z481,Z3972,Z481,Z481⟩,(R (R Z1311 u30 30) u58 58),(R u60 Z2235 60),(R u57 Z3124 57)⟩,⟨⟨(R Z647 u69 69),(R Z4061 u56 56),(R Z647 u69 69),(R Z647 u69 69)⟩,(R u94 Z1533 94),Z2378,Z3359⟩,⟨⟨(R u65 Z845 65),Z4134,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1773,(R u116 Z2579 116),Z3670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3696,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z856 65),Z4140,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1818,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3904,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1095,Z2060,Z2837⟩,⟨⟨Z487,Z3978,Z487,Z487⟩,(R u94 Z1319 94),Z2241,(R u121 Z3142 121)⟩,⟨⟨Z657,(R Z4067 u96 96),Z657,Z657⟩,(R u94 Z1544 94),Z2385,Z3386⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3756,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z903 84),Z4160,(R u84 Z903 84),(R u84 Z903 84)⟩,(R u37 (R Z1888 u5 5) 37),(R u116 (R u84 Z2692 84) 116)⟩,⟨⟨(R u71 Z361 71),Z3924,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u7 Z1149 7),Z2126,(R u57 Z2923 57)⟩,⟨⟨Z525,Z4015,Z525,Z525⟩,Z1372,(R Z2275 u124 124),(R u64 Z3219 64)⟩,⟨⟨(R u7 Z716 7),Z4086,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1579,Z2430,Z3477⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3818,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z969,(R u37 Z1913 37),(R u101 Z2746 101)⟩,⟨⟨Z436,Z3943,Z436,Z436⟩,(R u84 Z1215 84),Z2167,(R u121 Z2939 121)⟩,⟨⟨Z571,Z4032,Z571,Z571⟩,Z1400,Z2329,(R u64 (R u60 Z3271 60) 64)⟩,⟨⟨Z758,Z4104,Z758,Z758⟩,(R u37 (R u1 Z1677 1) 37),(R Z2485 u128 128),Z3570⟩⟩,⟨⟨⟨Z189,Z3862,Z189,Z189⟩,Z1032,(R u101 (R u71 Z1988 71) 101),Z2791⟩,⟨⟨Z460,Z3961,Z460,Z460⟩,(R u121 Z1268 121),Z2222,(R u121 Z3038 121)⟩,⟨⟨Z598,Z4049,Z598,Z598⟩,(R Z1469 u30 30),Z2366,Z3333⟩,⟨⟨Z802,Z4121,Z802,Z802⟩,Z1752,Z2537,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3712,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z873,Z4145,Z873,Z873⟩,(R Z1843 u52 52),(R u116 Z2630 116)⟩,⟨⟨(R u71 Z327 71),Z3908,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1101 u30 30),(R u57 Z2074 57),Z2847⟩,⟨⟨Z497,Z4001,Z497,Z497⟩,(R u94 Z1327 94),Z2251,(R u121 Z3150 121)⟩,⟨⟨(R Z676 u30 30),(R Z4071 u96 96),(R Z676 u30 30),(R Z676 u30 30)⟩,(R (R u94 Z1548 94) u96 96),Z2394,Z3413⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3778,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z917,Z4167,Z917,Z917⟩,(R u101 Z1892 101),(R u37 Z2708 37)⟩,⟨⟨(R u71 Z368 71),Z3928,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z1167 71),(R Z2140 u58 58),(R u57 Z2927 57)⟩,⟨⟨Z535,(R Z4019 u96 96),Z535,Z535⟩,Z1381,(R u37 Z2290 37),Z3255⟩,⟨⟨(R u7 Z725 7),Z4090,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1595,(R u64 Z2443 64),Z3500⟩⟩,⟨⟨⟨Z154,Z3824,Z154,Z154⟩,(R u84 Z1001 84),(R u101 Z1934 101),Z2760⟩,⟨⟨Z444,Z3947,Z444,Z444⟩,(R u84 Z1227 84),Z2183,(R u121 Z2943 121)⟩,⟨⟨Z575,Z4036,Z575,Z575⟩,(R u60 Z1407 60),Z2340,Z3317⟩,⟨⟨Z770,Z4108,Z770,Z770⟩,(R u101 (R u65 Z1703 65) 101),(R u57 Z2490 57),Z3579⟩⟩,⟨⟨⟨Z267,Z3868,Z267,Z267⟩,Z1053,Z2011,Z2796⟩,⟨⟨Z470,(R Z3965 u96 96),Z470,Z470⟩,(R u121 Z1276 121),Z2227,(R u60 (R (R (R Z3076 u52 52) u58 58) u59 59) 60)⟩,⟨⟨Z609,Z4054,Z609,Z609⟩,(R u94 Z1474 94),Z2370,Z3338⟩,⟨⟨(R Z810 u96 96),(R Z4125 u56 56),(R Z810 u96 96),(R Z810 u96 96)⟩,Z1758,Z2560,Z3656⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3718,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z885 u20 20),(R Z4149 u56 56),(R Z885 u20 20),(R Z885 u20 20)⟩,(R u116 Z1852 116),(R u116 Z2674 116)⟩,⟨⟨(R u71 Z332 71),Z3914,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u94 Z1120 94),(R u121 Z2096 121),(R u116 Z2886 116)⟩,⟨⟨Z509,Z4005,Z509,Z509⟩,Z1346,Z2258,(R u64 Z3172 64)⟩,⟨⟨(R u94 Z684 94),(R (R Z4075 u56 56) u96 96),(R u94 Z684 94),(R u94 Z684 94)⟩,Z1553,Z2411,Z3432⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3784,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z938 u20 20),(R u101 Z1899 101),(R u37 Z2716 37)⟩,⟨⟨Z387,(R Z3932 u56 56),Z387,Z387⟩,(R u71 Z1174 71),Z2155,(R u121 Z2931 121)⟩,⟨⟨Z545,Z4023,Z545,Z545⟩,Z1390,(R u101 Z2310 101),(R Z3259 u128 128)⟩,⟨⟨(R u71 Z740 71),Z4094,(R u71 Z740 71),(R u71 Z740 71)⟩,(R Z1603 u96 96),Z2466,Z3524⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3835,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u116 (R u84 Z1006 84) 116),(R u101 Z1938 101),(R Z2776 u56 56)⟩,⟨⟨Z451,Z3951,Z451,Z451⟩,(R u57 Z1244 57),(R Z2195 u59 59),(R u121 Z2978 121)⟩,⟨⟨Z581,Z4040,Z581,Z581⟩,(R u84 Z1422 84),Z2348,Z3321⟩,⟨⟨Z776,Z4113,Z776,Z776⟩,Z1724,(R u57 Z2503 57),Z3593⟩⟩,⟨⟨⟨Z288,Z3881,Z288,Z288⟩,(R Z1072 u69 69),Z2048,Z2802⟩,⟨⟨Z478,Z3969,Z478,Z478⟩,Z1290,Z2232,(R u57 Z3112 57)⟩,⟨⟨Z635,Z4058,Z635,Z635⟩,Z1499,Z2374,Z3352⟩,⟨⟨Z833,Z4131,Z833,Z833⟩,Z1762,(R (R Z2567 u52 52) u58 58),Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3733,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z894 84),(R Z4154 u56 56),(R u84 Z894 84),(R u84 Z894 84)⟩,(R u37 Z1873 37),(R u116 (R u84 Z2683 84) 116)⟩,⟨⟨(R u7 Z339 7),Z3920,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u7 Z1135 7),(R u121 Z2109 121),(R u116 Z2897 116)⟩,⟨⟨Z519,Z4010,Z519,Z519⟩,(R Z1363 u59 59),Z2267,(R u94 Z3203 94)⟩,⟨⟨Z696,Z4080,Z696,Z696⟩,Z1558,Z2418,Z3439⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3792,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u84 Z947 84),(R u37 Z1908 37),(R u101 Z2736 101)⟩,⟨⟨(R u65 Z415 65),Z3938,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1196,Z2163,(R u121 Z2935 121)⟩,⟨⟨Z557,Z4027,Z557,Z557⟩,Z1394,(R u101 Z2317 101),Z3263⟩,⟨⟨(R u71 Z748 71),Z4100,(R u71 Z748 71),(R u71 Z748 71)⟩,(R Z1627 u30 30),Z2474,Z3564⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3858,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u84 Z1017 84),(R u37 (R u7 Z1962 7) 37),Z2783⟩,⟨⟨Z455,Z3955,Z455,Z455⟩,(R u57 Z1251 57),Z2218,(R u121 Z2982 121)⟩,⟨⟨Z594,Z4044,Z594,Z594⟩,Z1447,Z2359,Z3325⟩,⟨⟨Z791,Z4117,Z791,Z791⟩,Z1729,(R u121 Z2523 121),Z3614⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3898,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1080,Z2054,Z2824⟩,⟨⟨Z482,Z3973,Z482,Z482⟩,(R Z1312 u58 58),(R u60 Z2237 60),(R u121 Z3132 121)⟩,⟨⟨(R Z649 u69 69),Z4063,(R Z649 u69 69),(R Z649 u69 69)⟩,(R u94 Z1534 94),Z2380,Z3375⟩,⟨⟨(R u65 Z847 65),Z4135,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1799,(R u116 Z2583 116),Z3674⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2313460 ok2313460)
