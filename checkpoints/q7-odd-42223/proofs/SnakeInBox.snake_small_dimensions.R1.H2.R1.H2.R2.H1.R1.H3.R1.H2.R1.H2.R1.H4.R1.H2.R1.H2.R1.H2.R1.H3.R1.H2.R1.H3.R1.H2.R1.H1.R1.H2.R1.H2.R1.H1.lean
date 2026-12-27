import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2481207 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 94568200896536) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 88253503491431971867082756) (lf 55531042054213) (lf 15638257865)) (node (node (lf 112710479093893) (lf 138550008840236) (lf 112710479093893) (lf 112710479093893)) (lf 8560118009301034123400) (lf 1062963875027648652) (lf 130857723297968)) (node (node (lf 99516339626117) (lf 15302418532) (lf 99516339626117) (lf 99516339626117)) (lf 3691421747) (lf 48934106603593) (lf 17114816699)) (node (lf 88521223348365) (lf 4501284810151336230954) (lf 123709622460577) (lf 3309863))) (node (node (node (lf 4630683653) (lf 11275567144) (lf 4630683653) (lf 4630683653)) (lf 125906229502117) (lf 125907840311429) (lf 15772442795)) (node (node (lf 1140957193) (lf 139650057355316) (lf 1140957193) (lf 1140957193)) (lf 1053944579064430763) (lf 14027432081) (lf 2007251)) (node (node (lf 84023517546408279781031942) (lf 14362001487) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 12550824099) (lf 5973286937) (lf 140204578824415)) (node (lf 12819112095) (lf 33539064504365) (lf 15772475619) (lf 3342667))) (node (node (node (lf 1122439) (lf 16912711804) (lf 1122439) (lf 1122439)) (lf 88859811084653856798556166) (lf 57729259986953) (lf 15906676941)) (node (node (lf 7674638256168252833928) (lf 109963645616186) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3288719399) (lf 14430134419) (lf 16443547861)) (node (node (lf 18143619768329) (lf 125358687682646) (lf 18143619768329) (lf 18143619768329)) (lf 9002839869819446395028) (lf 6376104027) (lf 794689)) (node (lf 123705863954585) (lf 69823216672815) (lf 8707908163813707907236) (lf 10201653272))) (node (node (node (lf 92919001325701) (lf 138549740404776) (lf 92919001325701) (lf 92919001325701)) (lf 468400752277372964) (lf 1679555) (lf 16040943791)) (node (node (lf 46730922074117) (lf 14362001472) (lf 46730922074117) (lf 46730922074117)) (lf 26941189365801) (lf 1098995421161226388) (lf 16577781975)) (node (lf 7969822190145161576584) (lf 105015642742935) (lf 123710025195735) (lf 3211535)) (node (lf 24741763391523) (lf 35738356260913) (lf 9076870068535266164902) (lf 13422878792)))) (node (node (node (node (lf 1597573) (lf 10201071640) (lf 1597573) (lf 1597573)) (lf 99517145063587) (lf 46734412128261) (lf 15638241449)) (node (node (lf 647185) (lf 12080119860) (lf 647185) (lf 647185)) (lf 10994736874783114616866) (lf 909391) (lf 974947)) (node (node (lf 6641530511650192507012) (lf 17047249022) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3959873587) (lf 5973401673) (lf 68727732019293)) (node (lf 87971467575436) (lf 105015911276699) (lf 123709957996704) (lf 3244349))) (node (node (node (lf 13221568645) (lf 12483526714) (lf 13221568645) (lf 13221568645)) (lf 8412490009117514285188) (lf 8412670170696942895236) (lf 59930565189677)) (node (node (lf 5436088337) (lf 109963377180726) (lf 5436088337) (lf 5436088337)) (lf 3984712917445207425036) (lf 15101206673) (lf 2023635)) (node (node (lf 100615985504407) (lf 15436734566) (lf 100615985504407) (lf 100615985504407)) (lf 32988906012708) (lf 123709622509769) (lf 1148555360443678942)) (node (lf 14966579355) (lf 68723839311925) (lf 1876069) (lf 3211615))) (node (node (node (lf 1122313) (lf 100066832859176) (lf 1122313) (lf 1122313)) (lf 127004935774371) (lf 3837319128084159954952) (lf 15906480301)) (node (node (lf 10134659219) (lf 117660227125306) (lf 10134659219) (lf 10134659219)) (lf 7449468967) (lf 46734814781461) (lf 2023543)) (node (node (lf 396334361072533512) (lf 125359358771296) (lf 396334361072533512) (lf 396334361072533512)) (lf 30239992635415) (lf 14698569883) (lf 3219847)) (node (lf 123705863905425) (lf 105015911309487) (lf 1892455) (lf 11543085063))) (node (node (node (lf 110512261177481) (lf 102266124582956) (lf 110512261177481) (lf 110512261177481)) (lf 97318121824421) (lf 1925327) (lf 140203773485287)) (node (node (lf 86321931657363) (lf 16912449600) (lf 86321931657363) (lf 86321931657363)) (lf 26941055115281) (lf 4353854988144777773078) (lf 974937)) (node (lf 102815008792731) (lf 9076626847213796245654) (lf 123710025162911) (lf 3326223)) (node (lf 55528357404707) (lf 292768064666468384) (lf 57731273498697) (lf 14228185172)))) (node (node (node (node (lf 1597587) (lf 10201194520) (lf 1597587) (lf 1597587)) (lf 125906229436579) (lf 97926681115943859833552900) (lf 7449976939)) (node (node (lf 1433745) (lf 12080242740) (lf 1433745) (lf 1433745)) (lf 129204361732267) (lf 1958095) (lf 1007699)) (node (node (lf 47830433718291) (lf 117661166649416) (lf 47830433718291) (lf 47830433718291)) (lf 3959840787) (lf 6510288981) (lf 139105000128748)) (node (lf 2214846487) (lf 855786745484361882) (lf 6913040483) (lf 3342661))) (node (node (node (lf 11074183301) (lf 13423050824) (lf 11074183301) (lf 11074183301)) (lf 1368103) (lf 98530627489893313900199942) (lf 13429720636300764741676)) (node (node (lf 11879456909) (lf 117659958689846) (lf 11879456909) (lf 11879456909)) (lf 792728653582860428) (lf 6107603027) (lf 2056371)) (node (node (lf 118209782145171) (lf 17047347326) (lf 118209782145171) (lf 118209782145171)) (lf 32988905898004) (lf 123709622493337) (lf 1148553160883421374)) (node (lf 1318945) (lf 1564735) (lf 486445941139456036) (lf 3244397))) (node (node (node (lf 40133852274697) (lf 109962437656616) (lf 40133852274697) (lf 40133852274697)) (lf 100617059360931) (lf 8560262142083443769540) (lf 139104127393965)) (node (node (lf 10403111059) (lf 138550948364346) (lf 10403111059) (lf 10403111059)) (lf 12819243183) (lf 396363501956268052) (lf 974903)) (node (node (lf 119307280507029) (lf 126459138850916) (lf 119307280507029) (lf 119307280507029)) (lf 531458844581576726) (lf 68725718605909) (lf 3285391)) (node (lf 11476967587) (lf 140200551866527) (lf 4353900032388126785574) (lf 12214255623))) (node (node (node (lf 7379454313395251101828) (lf 109962706092076) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 128104447402121) (lf 1053962173398220994) (lf 16040960209)) (node (node (lf 117108525670547) (lf 647235) (lf 117108525670547) (lf 117108525670547)) (lf 11879702701) (lf 122609976533143) (lf 8255266875)) (node (lf 120407194820755) (lf 101717107974297) (lf 140202699579551) (lf 3277079)) (node (lf 55528357437477) (lf 680003) (lf 57731273269289) (lf 15033491552)))) (node (node (node (node (lf 1409359877) (lf 125354526933016) (lf 1409359877) (lf 1409359877)) (lf 99517145063557) (lf 117111478853765) (lf 16846266603)) (node (node (lf 1695903) (lf 123157382692916) (lf 1695903) (lf 1695903)) (lf 102816082649251) (lf 123709085556937) (lf 549504032302579762)) (node (node (lf 47832446984211) (lf 138551887888456) (lf 47832446984211) (lf 47832446984211)) (lf 12148170899) (lf 5973385241) (lf 16980541676)) (node (lf 6375596055) (lf 1126002723126591642) (lf 6913024035) (lf 3162443))) (node (node (node (lf 73735) (lf 14362574934) (lf 73735) (lf 73735)) (lf 56628540153895) (lf 8486430125394151096454) (lf 15906726061)) (node (node (lf 14026940553) (lf 138550679928886) (lf 14026940553) (lf 14026940553)) (lf 1062944631225090188) (lf 14430150867) (lf 9224480056518695862450)) (node (node (lf 7896026205551422750854) (lf 126458065109076) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 134702591025301) (lf 977398781112287384) (lf 1040449)) (node (lf 53330676293657) (lf 69823350956087) (lf 130307497681093) (lf 3342703))) (node (node (node (lf 79791760533807327459983364) (lf 117659019165736) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 8486285992611741450374) (lf 8560262142083443753096) (lf 13503516619794991923246)) (node (node (lf 29138736029715) (lf 13422362688) (lf 29138736029715) (lf 29138736029715)) (lf 12819226791) (lf 1098997070630109380) (lf 7986667575)) (node (node (lf 6789122479188201341064) (lf 139653412798566) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 105015777091735) (lf 12839492374438441861196) (lf 3178761)) (node (lf 15235080355) (lf 1144019321196298414) (lf 9076870068535266394310) (lf 1105984))) (node (node (node (lf 95118293082253) (lf 117659287601196) (lf 95118293082253) (lf 95118293082253)) (lf 6789194545579406164104) (lf 14027432133) (lf 15906709713)) (node (node (lf 117108525703317) (lf 14362001475) (lf 117108525703317) (lf 117108525703317)) (lf 11879686289) (lf 9076770979996205891734) (lf 16980599003)) (node (lf 981886983952621714) (lf 101717040857240) (lf 1843297) (lf 3244321)) (node (lf 29140078338053) (lf 1728707) (lf 7047028777) (lf 16912539772))))) (node (node (node (node (node (lf 1106053) (lf 98966247473176) (lf 1106053) (lf 1106053)) (lf 88255274378863047984037892) (lf 46734143692805) (lf 15638257833)) (node (node (lf 112711552966797) (lf 139649520484396) (lf 112711552966797) (lf 112711552966797)) (lf 8560118009301034107016) (lf 663631) (lf 130857723101360)) (node (node (lf 117108525670533) (lf 15436636262) (lf 117108525670533) (lf 117108525670533)) (lf 3959857203) (lf 5973401685) (lf 16846250171)) (node (lf 720662262378037388) (lf 4501284810151336230938) (lf 123709958062288) (lf 3162411))) (node (node (node (lf 4630814725) (lf 11544002604) (lf 4630814725) (lf 4630814725)) (lf 125905692565637) (lf 125908377182341) (lf 9224444023324234498218)) (node (node (lf 3288473609) (lf 102266795671606) (lf 3288473609) (lf 3288473609)) (lf 1053944579064422562) (lf 15101206729) (lf 2007219)) (node (node (lf 87421443301523) (lf 15033172047) (lf 87421443301523) (lf 87421443301523)) (lf 12550824083) (lf 123709622509781) (lf 140204578824383)) (node (lf 14966595743) (lf 68723570860085) (lf 15504007331) (lf 3178833))) (node (node (node (lf 1237127) (lf 17046929534) (lf 1237127) (lf 1237127)) (lf 88859811120685952352403462) (lf 3837319128084159971396) (lf 15906676909)) (node (node (lf 1204243) (lf 12482895930) (lf 1204243) (lf 1204243)) (lf 4228259887) (lf 14698569875) (lf 16443547829)) (node (node (lf 396334361072549908) (lf 126458199326806) (lf 396334361072549908) (lf 396334361072549908)) (lf 1098977826827436180) (lf 14967070931) (lf 3162371)) (node (lf 88521223381137) (lf 69823216672799) (lf 9003056068993060733092) (lf 1277959))) (node (node (node (lf 110512261111941) (lf 139649252048936) (lf 110512261111941) (lf 110512261111941)) (lf 468396903785332744) (lf 1794253) (lf 17114718439)) (node (node (lf 46732801155093) (lf 15033172032) (lf 46732801155093) (lf 46732801155093)) (lf 35737416622125) (lf 1098997070629994644) (lf 16577781943)) (node (lf 7969822190145161560200) (lf 7010591510958326464662) (lf 140202833862875) (lf 3244303)) (node (lf 29139809902627) (lf 35738356260897) (lf 9076870067985174806694) (lf 647175)))) (node (node (node (node (lf 1204359) (lf 10201096216) (lf 1204359) (lf 1204359)) (lf 125905424130211) (lf 55531042021381) (lf 128108474212521)) (node (node (lf 9961593105864873607174) (lf 12080144436) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 10994736881380318601250) (lf 1712335) (lf 974931)) (node (node (lf 7822230218758660702340) (lf 13422420040) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 3691405347) (lf 48934106505241) (lf 68726792364093)) (node (lf 86321998758028) (lf 105015911211163) (lf 1013431976446263456) (lf 3211583))) (node (node (node (lf 10000375941) (lf 1278016) (lf 10000375941) (lf 10000375941)) (lf 8412526037914533249156) (lf 8412670172895966150788) (lf 68726792429645)) (node (node (lf 5436219409) (lf 12214460470) (lf 5436219409) (lf 5436219409)) (lf 97318390292621) (lf 8265082710607389065360) (lf 2023603)) (node (node (lf 118208171548823) (lf 16912449615) (lf 118208171548823) (lf 118208171548823)) (lf 32988906012692) (lf 123709622509721) (lf 1148555360443678910)) (node (lf 12819095703) (lf 68723839311917) (lf 59930162520133) (lf 3244383))) (node (node (node (lf 22541666164741) (lf 102265856147496) (lf 22541666164741) (lf 22541666164741)) (lf 100617059377319) (lf 114912455614661) (lf 139104127590605)) (node (node (lf 10403094675) (lf 123157785346106) (lf 10403094675) (lf 10403094675)) (lf 7449600047) (lf 51132995510293) (lf 1040503)) (node (node (lf 88520954929301) (lf 126458870415456) (lf 88520954929301) (lf 88520954929301)) (lf 34638307581975) (lf 16846119067) (lf 3227907)) (node (lf 1335331) (lf 105015911309471) (lf 61029808365639) (lf 11543830572))) (node (node (node (lf 110512261243017) (lf 11543248940) (lf 110512261243017) (lf 110512261243017)) (lf 128104447402149) (lf 1794243) (lf 140203773485231)) (node (node (lf 99516071190675) (lf 17046683712) (lf 99516071190675) (lf 99516071190675)) (lf 35737416605713) (lf 4353827965996922093590) (lf 2056315)) (node (lf 102814874558611) (lf 9076653869361651826838) (lf 140202833862815) (lf 3178773)) (node (lf 55528894275619) (lf 1597507) (lf 57731273498665) (lf 14362001415)))) (node (node (node (node (lf 1597603) (lf 116558433779736) (lf 1597603) (lf 1597603)) (lf 99517413531813) (lf 117111747322053) (lf 7449960547)) (node (node (lf 1302663) (lf 13893009460) (lf 1302663) (lf 1302663)) (lf 102815948431523) (lf 1712209) (lf 811091)) (node (node (lf 30238650343447) (lf 123158724870216) (lf 30238650343447) (lf 30238650343447)) (lf 12282405043) (lf 53332287332377) (lf 16980590836)) (node (lf 4228128799) (lf 1126004372998078634) (lf 7181475939) (lf 3211591))) (node (node (node (lf 13221666949) (lf 1278031) (lf 13221666949) (lf 13221666949)) (lf 30239321546787) (lf 98531217785703672605851654) (lf 13429788191944845393964)) (node (node (lf 14026940557) (lf 123157516910646) (lf 14026940557) (lf 14026940557)) (lf 1062946280693907620) (lf 5704933395) (lf 1859795)) (node (node (lf 118209782210711) (lf 117661971955796) (lf 118209782210711) (lf 118209782210711)) (lf 99517816152213) (lf 119311307448473) (lf 9408965512754617893054)) (node (lf 35736342749209) (lf 35738356244535) (lf 468429893160960036) (lf 3244399))) (node (node (node (lf 40134926016521) (lf 11274936360) (lf 40134926016521) (lf 40134926016521)) (lf 127005875298467) (lf 8560226109437932765320) (lf 9298226494919463764140)) (node (node (lf 14161240211) (lf 139650460008506) (lf 14161240211) (lf 14161240211)) (lf 11745452199) (lf 414379549934518292) (lf 8523800631)) (node (node (lf 88520954912905) (lf 138553766936676) (lf 88520954912905) (lf 88520954912905)) (lf 531454995955236886) (lf 53332555767885) (lf 3293443)) (node (lf 12013838499) (lf 140200551833775) (lf 4353927054535982366758) (lf 12214919222))) (node (node (node (lf 7379454317793297612932) (lf 11543371820) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 101716705222821) (lf 6241755205) (lf 16040960177)) (node (node (lf 117110136283283) (lf 1597519) (lf 117110136283283) (lf 117110136283283)) (lf 11879702697) (lf 9076798002144061571270) (lf 8255135803)) (node (lf 120409073868947) (lf 101717107875993) (lf 8265145767599913156766) (lf 3244315)) (node (lf 29139809902597) (lf 811075) (lf 7047258185) (lf 15301927012)))) (node (node (node (node (lf 2483101701) (lf 126454038577176) (lf 2483101701) (lf 2483101701)) (lf 125906229469349) (lf 125907571875973) (lf 15906726059)) (node (node (lf 1695919) (lf 125356405981236) (lf 1695919) (lf 1695919)) (lf 129204361715875) (lf 14027432137) (lf 2023669)) (node (node (lf 47832447049751) (lf 139651399532616) (lf 47832447049751) (lf 47832447049751)) (lf 12550856883) (lf 6510288969) (lf 2089087)) (node (lf 6375858207) (lf 35738222026805) (lf 15504023779) (lf 3195211))) (node (node (node (lf 188423) (lf 15033663584) (lf 188423) (lf 188423)) (lf 56628540137507) (lf 8486466157489704943750) (lf 130307900350637)) (node (node (lf 11879587985) (lf 139650191573046) (lf 11879587985) (lf 11879587985)) (lf 1062946280693858444) (lf 14698586323) (lf 16980549861)) (node (node (lf 1253401) (lf 138552693194836) (lf 1253401) (lf 1253401)) (lf 828761849185206420) (lf 1008925627905540248) (lf 1024097)) (node (lf 10625756967207516225552) (lf 34638576148527) (lf 125909316706469) (lf 3252619))) (node (node (node (lf 79791760605864921497911300) (lf 123156577386536) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 8486322024707295297670) (lf 647245) (lf 13503584176538449985582)) (node (node (lf 46730922074131) (lf 647232) (lf 46730922074131) (lf 46730922074131)) (lf 16040452263) (lf 972894631594852500) (lf 17114783975)) (node (node (lf 7969714099905612644488) (lf 139654889193596) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 135802102669479) (lf 1826911) (lf 3211529)) (node (lf 15235113123) (lf 1144019321196298398) (lf 9076870068535266394278) (lf 1105987))) (node (node (node (lf 112710479126669) (lf 123156845821996) (lf 112710479126669) (lf 112710479126669)) (lf 8560118009301034123428) (lf 15906513101) (lf 15906709681)) (node (node (lf 99516071190661) (lf 14362894422) (lf 99516071190661) (lf 99516071190661)) (lf 11879653521) (lf 9076798002144061472918) (lf 16980598971)) (node (lf 88521223397525) (lf 101717040758936) (lf 53332690051105) (lf 3178789)) (node (lf 55528894341157) (lf 1859779) (lf 15638257893) (lf 17046757502))))) (node (node (node (node (node (lf 1204357) (lf 100065759117336) (lf 1204357) (lf 1204357)) (lf 88255274414894044026257412) (lf 55530236715013) (lf 128108608430249)) (node (node (lf 918828891648401540) (lf 100067638165556) (lf 918828891648401540) (lf 918828891648401540)) (lf 1400875) (lf 647239) (lf 130857454665904)) (node (node (lf 117110136348821) (lf 16912449603) (lf 117110136348821) (lf 117110136348821)) (lf 3557187619) (lf 48934106603545) (lf 16846119099)) (node (lf 720662262378037388) (lf 4501275802401721630746) (lf 1013431976446263456) (lf 3244331))) (node (node (node (lf 10000343173) (lf 12080873524) (lf 10000343173) (lf 10000343173)) (lf 125906229436549) (lf 7822338331541218279556) (lf 1941613)) (node (node (lf 5435957257) (lf 12214337590) (lf 5435957257) (lf 5435957257)) (lf 1417261) (lf 123709085524113) (lf 2056439)) (node (node (lf 100615582834835) (lf 15301640271) (lf 100615582834835) (lf 100615582834835)) (lf 1482805) (lf 119311441764553) (lf 140204578693311)) (node (lf 10671579287) (lf 68723570860077) (lf 15772442787) (lf 3244381))) (node (node (node (lf 1368199) (lf 94569274638376) (lf 1368199) (lf 1368199)) (lf 96218610196643) (lf 3837319124235667931144) (lf 16980484301)) (node (node (lf 1543675923) (lf 13893058618) (lf 1543675923) (lf 1543675923)) (lf 7449485359) (lf 8043744303020015894674) (lf 16443416757)) (node (node (lf 396330512580509704) (lf 138552827412566) (lf 396330512580509704) (lf 396330512580509704)) (lf 1098979476296204436) (lf 16846151899) (lf 3187075)) (node (lf 123705863938201) (lf 96114251527134608856825886) (lf 9003074083391570215076) (lf 1278087))) (node (node (node (lf 92919001391241) (lf 98967589650476) (lf 92919001391241) (lf 92919001391241)) (lf 468400752277372936) (lf 1925325) (lf 16040911023)) (node (node (lf 46732801122309) (lf 15301640256) (lf 46732801122309) (lf 46732801122309)) (lf 35737416622121) (lf 1761367) (lf 16577650871)) (node (lf 1270064574955216914) (lf 9076653869361651925158) (lf 123710025195679) (lf 3260687)) (node (lf 55528088969251) (lf 35738356162593) (lf 1908841) (lf 1105999)))) (node (node (node (node (lf 1335431) (lf 13087473688) (lf 1335431) (lf 1335431)) (lf 99517413499043) (lf 97926090784102505085681668) (lf 15638012073)) (node (node (lf 1187975) (lf 13087703092) (lf 1187975) (lf 1187975)) (lf 96218878664867) (lf 1695943) (lf 974899)) (node (node (lf 1237015) (lf 13893173320) (lf 1237015) (lf 1237015)) (lf 3691405331) (lf 5973401625) (lf 563017030879117372)) (node (lf 87971467526284) (lf 138001528610971) (lf 123709555343520) (lf 3277119))) (node (node (node (lf 11074117765) (lf 1278019) (lf 11074117765) (lf 11074117765)) (lf 8412526040113556504708) (lf 1630279) (lf 68726792429613)) (node (node (lf 9731940489) (lf 13893025846) (lf 9731940489) (lf 9731940489)) (lf 130303739125925) (lf 1728595) (lf 2056419)) (node (node (lf 118209782161559) (lf 16913129596) (lf 118209782161559) (lf 118209782161559)) (lf 29140413874196) (lf 119311441666201) (lf 1148555360443547838)) (node (lf 14966841503) (lf 68723570810925) (lf 59930162520101) (lf 3318163))) (node (node (node (lf 40134925950981) (lf 11274813480) (lf 40134925950981) (lf 40134925950981)) (lf 127005338443943) (lf 119310502125765) (lf 139104127590573)) (node (node (lf 12013707411) (lf 125356808634426) (lf 12013707411) (lf 12013707411)) (lf 11879702699) (lf 414379549934633028) (lf 974951)) (node (node (lf 84122774184073) (lf 138553498501216) (lf 84122774184073) (lf 84122774184073)) (lf 279253416822489110) (lf 1126021967331868826) (lf 3252619)) (node (lf 2617548835) (lf 140200551866551) (lf 4353927054535982596166) (lf 12080021511))) (node (node (node (lf 6198790635083801870468) (lf 11543273516) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 101716705222823) (lf 1925315) (lf 140203773452463)) (node (node (lf 117108257235091) (lf 13422362691) (lf 117108257235091) (lf 117108257235091)) (lf 11215908654132681342992) (lf 4353854988144777674774) (lf 8389615675)) (node (lf 120407060603027) (lf 9076653868811560468630) (lf 140202699612375) (lf 3211543)) (node (lf 29140078370853) (lf 565315) (lf 7047274569) (lf 14362402902)))) (node (node (node (node (lf 873787397950718084) (lf 117657945423896) (lf 873787397950718084) (lf 873787397950718084)) (lf 95119098552453) (lf 125907840344261) (lf 16040960235)) (node (node (lf 1433735) (lf 116560312827956) (lf 1433735) (lf 1433735)) (lf 129204227498147) (lf 53331750363153) (lf 811059)) (node (node (lf 47830836387863) (lf 125357748158536) (lf 47830836387863) (lf 47830836387863)) (lf 12550840499) (lf 5973385289) (lf 16980590828)) (node (lf 2080595991) (lf 1126004372998078618) (lf 6778806307) (lf 3227975))) (node (node (node (lf 13221798021) (lf 1695900) (lf 13221798021) (lf 13221798021)) (lf 30239724216359) (lf 127008023060679) (lf 15906726117)) (node (node (lf 10805715081) (lf 125356540198966) (lf 10805715081) (lf 10805715081)) (lf 8707655931444491223180) (lf 6107619411) (lf 1859763)) (node (node (lf 6715326495144419672198) (lf 123159530176596) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 101716973625493) (lf 123709622395033) (lf 1040509)) (node (lf 35736342700049) (lf 35738356211759) (lf 486444291670442020) (lf 3285391))) (node (node (node (lf 40134926082057) (lf 13892911144) (lf 40134926082057) (lf 40134926082057)) (lf 127005875364007) (lf 8560262138234951729288) (lf 1957999)) (node (node (lf 7748434236364146507923) (lf 548928) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12819226795) (lf 119311307530437) (lf 7986798679)) (node (node (lf 101715094446217) (lf 139653278580836) (lf 101715094446217) (lf 101715094446217)) (lf 531458844581478422) (lf 68725987057749) (lf 3326211)) (node (lf 15235063971) (lf 140200551833759) (lf 4353927053985891008550) (lf 12483354682))) (node (node (node (lf 86321394720901) (lf 13892943916) (lf 86321394720901) (lf 86321394720901)) (lf 128105521160357) (lf 7315497029) (lf 16040927441)) (node (node (lf 86321931657349) (lf 14227767363) (lf 86321931657349) (lf 86321931657349)) (lf 97318390276241) (lf 8191327264458147414166) (lf 17114833147)) (node (lf 981871590655615122) (lf 101716973658265) (lf 9371954918371161129118) (lf 3277083)) (node (lf 55528894308389) (lf 1614019) (lf 7047258153) (lf 15436144742)))) (node (node (node (node (lf 4630585349) (lf 138548666662936) (lf 4630585349) (lf 4630585349)) (lf 125905424130181) (lf 125908377247941) (lf 16040943843)) (node (node (lf 927837191354318982) (lf 126455917625396) (lf 927837191354318982) (lf 927837191354318982)) (lf 129205167022243) (lf 15101206733) (lf 2056437)) (node (node (lf 84022336846697872777953286) (lf 14227767375) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12282388643) (lf 53332287234073) (lf 69826438225983)) (node (lf 10805829787) (lf 35738222026797) (lf 15772459235) (lf 3244363))) (node (node (node (lf 319495) (lf 15302099044) (lf 319495) (lf 319495)) (lf 56628540203047) (lf 1646665) (lf 139104127639725)) (node (node (lf 14027071633) (lf 12482773050) (lf 14027071633) (lf 14027071633)) (lf 1433647) (lf 14295916691) (lf 16980549845)) (node (node (lf 18143619768341) (lf 139652204838996) (lf 18143619768341) (lf 18143619768341)) (lf 1098979476296319140) (lf 1008925627771322520) (lf 1024065)) (node (lf 88521357631641) (lf 34638576148511) (lf 9003074085041039229124) (lf 3187075))) (node (node (node (lf 84122371432581) (lf 125355600674856) (lf 84122371432581) (lf 84122371432581)) (lf 1384489) (lf 12175328519692063703106) (lf 16040943847)) (node (node (lf 46732801122323) (lf 1695808) (lf 46732801122323) (lf 46732801122323)) (lf 16040583343) (lf 1098997070630109332) (lf 17114783959)) (node (lf 7969822190145161576596) (lf 105015642841255) (lf 53332690034775) (lf 3227913)) (node (lf 8338730055520019054755) (lf 1144019321196232862) (lf 8781695141208057757862) (lf 1597575))) (node (node (node (lf 112711552868493) (lf 125355869110316) (lf 112711552868493) (lf 112711552868493)) (lf 8560081976655523119240) (lf 15906480325) (lf 15906513073)) (node (node (lf 117108257235077) (lf 15033172035) (lf 117108257235077) (lf 117108257235077)) (lf 797232803100295312) (lf 9076798001593970114710) (lf 17114816747)) (node (lf 88521223397517) (lf 101716906541208) (lf 123710025179345) (lf 3309861)) (node (lf 55528357404677) (lf 1613893) (lf 128108608659657) (lf 10470227992))))) (node (node (node (node (node (lf 1335429) (lf 102264782405656) (lf 1335429) (lf 1335429)) (lf 95119098552483) (lf 55531042086981) (lf 15638241481)) (node (node (lf 918828892453707908) (lf 102266661453876) (lf 918828892453707908) (lf 918828892453707908)) (lf 58827831877675) (lf 778319) (lf 129757943038128)) (node (node (lf 117110136283269) (lf 16913031292) (lf 117110136283269) (lf 117110136283269)) (lf 3557187603) (lf 6510288983) (lf 2072701)) (node (lf 87971467575444) (lf 4501284809600976371738) (lf 123709958062240) (lf 3309873))) (node (node (node (lf 11074084997) (lf 12215091254) (lf 11074084997) (lf 11074084997)) (lf 8412526040113757855906) (lf 8412634141899923931268) (lf 68726792478821)) (node (node (lf 3288604689) (lf 13087719478) (lf 3288604689) (lf 3288604689)) (lf 59926403964965) (lf 14027399313) (lf 2023651)) (node (node (lf 118207768879251) (lf 15302516836) (lf 118207768879251) (lf 118207768879251)) (lf 33538661720085) (lf 119311441764505) (lf 140203773386943)) (node (lf 12819095707) (lf 35738221977645) (lf 8634112179769926238370) (lf 3277149))) (node (node (node (lf 1630343) (lf 98967321215016) (lf 1630343) (lf 1630343)) (lf 100616656707747) (lf 3837319128084159971336) (lf 16980484269)) (node (node (lf 1812111379) (lf 116560715481146) (lf 1812111379) (lf 1812111379)) (lf 4228243495) (lf 1744981) (lf 1135041811574325428)) (node (node (lf 396334361072549896) (lf 139652339056726) (lf 396334361072549896) (lf 396334361072549896)) (lf 1499191) (lf 14967070875) (lf 3195139)) (node (lf 123705863938193) (lf 96114251522628260181950494) (lf 9003074085041038983332) (lf 11275395112))) (node (node (node (lf 110511187435657) (lf 100067101294636) (lf 110511187435657) (lf 110511187435657)) (lf 468400752277356552) (lf 1794255) (lf 17114718383)) (node (node (lf 10182981044251920580612) (lf 15435874368) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 35737416605737) (lf 4353854988144777773126) (lf 974953)) (node (lf 87421711769747) (lf 9076653869361651925142) (lf 140202833862871) (lf 3293455)) (node (lf 29140078338083) (lf 4362477601) (lf 7047274597) (lf 1695879)))) (node (node (node (node (lf 1335443) (lf 109961363914776) (lf 1335443) (lf 1335443)) (lf 125905692565667) (lf 97926681079912863791333380) (lf 1049465172316979368)) (node (node (lf 1302673) (lf 109963242962996) (lf 1302673) (lf 1302673)) (lf 102816082665643) (lf 1827023) (lf 1007715)) (node (node (lf 30238247673875) (lf 116561655005256) (lf 30238247673875) (lf 30238247673875)) (lf 3959840803) (lf 53332287332425) (lf 139105000128748)) (node (lf 1302559) (lf 102816351084699) (lf 1859683) (lf 3178821))) (node (node (node (lf 13221601413) (lf 1597596) (lf 13221601413) (lf 13221601413)) (lf 8412526040113757855876) (lf 56630687899719) (lf 59930162339885)) (node (node (lf 10805715085) (lf 116560447045686) (lf 10805715085) (lf 10805715085)) (lf 130303739076749) (lf 5839167571) (lf 2056403)) (node (node (lf 100615985488019) (lf 17046683727) (lf 100615985488019) (lf 100615985488019)) (lf 270245118056103956) (lf 123709622493385) (lf 1148555359906676926)) (node (lf 8191210140627843104918) (lf 11658900736126696767532) (lf 486445941139456068) (lf 3178861))) (node (node (node (lf 22541666230281) (lf 13087604776) (lf 22541666230281) (lf 22541666230281)) (lf 127005875314855) (lf 128107668906183) (lf 130307497500845)) (node (node (lf 14161191059) (lf 126456320278586) (lf 14161191059) (lf 14161191059)) (lf 11879702695) (lf 414379549934632980) (lf 974935)) (node (node (lf 101715094462613) (lf 139653010145376) (lf 101715094462613) (lf 101715094462613)) (lf 531458844581576742) (lf 53332555817045) (lf 3260675)) (node (lf 11208532131) (lf 140200551866543) (lf 4353927054535982596134) (lf 12080701492))) (node (node (node (lf 7379382255801213173892) (lf 13087637548) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 128105521160359) (lf 1925339) (lf 16040960233)) (node (node (lf 99516339626131) (lf 13423370312) (lf 99516339626131) (lf 99516339626131)) (lf 97318524526761) (lf 119311441748167) (lf 8523833435)) (node (lf 120409073885339) (lf 101717107974313) (lf 122610245099679) (lf 3227927)) (node (lf 24741763391493) (lf 581699) (lf 7047274537) (lf 15033171975)))) (node (node (node (node (lf 1089541) (lf 123155503644696) (lf 1089541) (lf 1089541)) (lf 125905692598437) (lf 125908377215173) (lf 15906726115)) (node (node (lf 1433759) (lf 117659824472116) (lf 1433759) (lf 1433759)) (lf 129205167038635) (lf 12396644407632502292496) (lf 679987)) (node (node (lf 47832447000599) (lf 126457259802696) (lf 47832447000599) (lf 47832447000599)) (lf 12148170915) (lf 48933972287513) (lf 139105000128748)) (node (lf 4228112407) (lf 1126004372998013082) (lf 7181492323) (lf 3342663))) (node (node (node (lf 7231862348606289805445) (lf 14228357204) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 56628003282983) (lf 7896134315035445444742) (lf 16980484331)) (node (node (lf 11879456905) (lf 126456051843126) (lf 11879456905) (lf 11879456905)) (lf 1062946280693907596) (lf 5839151123) (lf 1728691)) (node (node (lf 7895918115861830975622) (lf 125358553464916) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 134702591025317) (lf 1008925627905638600) (lf 1040481)) (node (lf 53328528744465) (lf 35738356211743) (lf 486445941139210276) (lf 3309935))) (node (node (node (lf 79790579942186610048679940) (lf 116559507521576) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 6715398561535624495238) (lf 8560262142083443769480) (lf 61030076833839)) (node (node (lf 1220629) (lf 1597504) (lf 1220629) (lf 1220629)) (lf 16040452267) (lf 134704738771141) (lf 7986798647)) (node (node (lf 119309428007061) (lf 138553901154406) (lf 119309428007061) (lf 119309428007061)) (lf 105015777091751) (lf 68725718556749) (lf 3350935)) (node (lf 11476983971) (lf 860289795624386718) (lf 131407277777095) (lf 524295))) (node (node (node (lf 95117487743109) (lf 116559775957036) (lf 95117487743109) (lf 95117487743109)) (lf 128105521225897) (lf 7315628109) (lf 16040927409)) (node (node (lf 99516339658901) (lf 14228676692) (lf 99516339658901) (lf 99516339658901)) (lf 11879686313) (lf 9076798002144061571222) (lf 16980599019)) (node (lf 981886983952629915) (lf 101717040857256) (lf 9371950412022486253726) (lf 3178785)) (node (lf 55528088969221) (lf 1630403) (lf 57731139051561) (lf 16912449543)))) (node (node (node (node (lf 2483200005) (lf 139648178307096) (lf 2483200005) (lf 2483200005)) (lf 99517413499013) (lf 117111747289221) (lf 16040943787)) (node (node (lf 1187857) (lf 138550545711156) (lf 1187857) (lf 1187857)) (lf 1053937981860438178) (lf 123709085556881) (lf 2007267)) (node (node (lf 84023517438318590189256710) (lf 14228774996) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12282388627) (lf 6510288921) (lf 4686022498755334094910)) (node (lf 10805829783) (lf 68723839311931) (lf 15369789603) (lf 3260747))) (node (node (node (lf 581639) (lf 15436316774) (lf 581639) (lf 581639)) (lf 88858040197222780681601030) (lf 40136939708425) (lf 16980484325)) (node (node (lf 14027202705) (lf 13087752250) (lf 14027202705) (lf 14027202705)) (lf 3288719403) (lf 14698602707) (lf 16980549813)) (node (node (lf 13745439023113) (lf 123159664394326) (lf 13745439023113) (lf 13745439023113)) (lf 1098979476296319124) (lf 1794139) (lf 8389402689)) (node (lf 123705863954589) (lf 69823216705591) (lf 9003074085041039229092) (lf 3219847))) (node (node (node (lf 92918464454789) (lf 126455112319016) (lf 92918464454789) (lf 92918464454789)) (lf 22542605918217) (lf 1695949) (lf 17114718443)) (node (node (lf 29138736029701) (lf 14227767360) (lf 29138736029701) (lf 29138736029701)) (lf 1450033) (lf 9002984002601856041108) (lf 17114783927)) (node (lf 7969822186296669536392) (lf 100617327796375) (lf 105785658228184424664121374) (lf 3162383)) (node (lf 1351717) (lf 1144019320927797406) (lf 9076843046387410583718) (lf 13422362631))) (node (node (node (lf 95118293049477) (lf 126455380754476) (lf 95118293049477) (lf 95118293049477)) (lf 8560118005452542083208) (lf 13758931085) (lf 130857723298000)) (node (node (lf 117110136316053) (lf 15033983072) (lf 117110136316053) (lf 117110136316053)) (lf 1466419) (lf 1777753) (lf 17114816731)) (node (lf 86322065875085) (lf 1531963) (lf 123710025179297) (lf 3211559)) (node (lf 55528894275589) (lf 55530505183301) (lf 128108608659625) (lf 92369177608216))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xd3a4aec41709b1 0x257e11c85cf0d2a 0xa7c236c46d0029 0x93c140496183a2) (w 0x86400a49638c06 0x6fc04e49658412 0x1cf446c4967838e 0x43ab875492d3)) (q (w 0x12a417d86848eab 0x1d2c3dd879c92d7 0x1c4a4b6c00108ba 0x25a448c896f8d36) (w 0x18fc38749718e52 0x25d6086835092e7 0x13f24bbc3010655 0xc0c1944979897e))) (q (q (w 0x21c40fd891492f7 0x1d2a4bec6470c7e 0x2606000897f8e9a 0xc0446083cd1151) (w 0x1efc3b049838606 0x2616000808b0e8e 0x16444c3c1f10b61 0x262e26186b89313)) (q (w 0x230437886f308b9 0x22c04f809d07a2 0x1d243a687610f3a 0x101c00087470e96) (w 0x1f7c2d885af03fe 0x1f84486890b11da 0x1d2431287148e93 0x46408d823d0476)))) (q (q (q (w 0x12bc1a8834f0d32 0x179c36685910762 0x25d427e47498602 0x199c18087491222) (w 0x1f8448688ef0872 0xec435e890f0d42 0x25c433189170d9a 0x1afc44786bb122a)) (q (w 0x1d26389869b0e5a 0xbec3a5c0790575 0x7ec42888711062 0xca40ef897d03ea) (w 0x230404e83030736 0x22a41e683d511b2 0x1cb448a888f0e92 0x1c4c34d86bb0d7e))) (q (q (w 0x25c433387e1121a 0x1d3625485888e93 0xa8a486c0f7067d 0x25c615d82b703a2) (w 0xca24bac3030655 0x25a448c497d83ea 0xa023a4c749131b 0x257a4c7c2fb00ca)) (q (w 0x8842df495f8dae 0xff426849918c86 0x265611c834e9327 0xca24cbc1d704b5) (w 0x266e1d6899983f6 0xca24cec0790181 0x1d5c3b4499f83da 0x182448a47578116))))) (q (q (q (q (w 0x173c34a83528ed3 0x4141a149a18dae 0x1d7c3de87589347 0x245a4d2c08b00b6) (w 0x72404e49a78bde 0x26ae18a833c9353 0x24424d6c4b909e5 0x8e42e749af8a1a)) (q (w 0x26ce0d3854c9363 0x26d60d280d10269 0x13e24dbc6fb0d71 0x1bd438849b98972) (w 0x1acc26a85c29377 0xda40d5813689ab 0x1efc3cd49bd86ca 0x26fe045845d0ec2))) (q (q (w 0x24ea4e0c1a902e9 0x21324e1c6bf0d8a 0x1da442849c586ea 0x22fc3ea80148ed3) (w 0x23bc3f089648fab 0x259625e80d4917f 0x2724e3c4a30b19 0x524e4c7e9123e)) (q (w 0xdd444448f791ee 0x14cc076815e9397 0x1aec3268710939b 0x274617b886a939f) (w 0x274e18c80eb067d 0x13da4eac6bf067d 0x12bc26849d78dba 0x13724edc50313b3)))) (q (q (q (w 0x191c38849dd8976 0x278618b833c93bf 0x8b24f1c2090679 0x27961418281039e) (w 0xb444f3c1a10139 0xdae355836a93d3 0x11524f5c3010659 0x27b600a83f507ee)) (q (w 0x27be2c885e70b65 0x27c6123831d06d1 0xd9c4f9c6a50729 0x10d437084f893eb) (w 0x27e6331872a93ef 0x9fa4fdc6bf0679 0x11f438749fd849e 0x1b7c1ea836693ff))) (q (q (w 0xbdc32386869403 0x2816312870e9407 0xcf2503c63f0b7d 0x282e35f8a09841a) (w 0xd0a506c64d0b7d 0x82c13f4a0f841a 0x284e16a809c9423 0x28561d383a91101)) (q (w 0x27250bc3a91039 0x73c1414a198496 0xe6c4344a1b8502 0x27bc41e4a1d874e) (w 0x128c29a858c943f 0x1af43894a21838a 0x289637c84709447 0x289e12583c906c5)))))) (q (q (q (q (q (w 0x16ca514c3cd06cd 0xbbc04e4a2b8b1e 0xe640d08a12945b 0x1ce44214a13872a) (w 0x5a41e589f4945f 0x1c044ad49f58636 0x12e426e4a318df6 0xe52519c0f90d7a)) (q (w 0x28d61d883b91462 0x13da51bc2930731 0xefc4754a398d5e 0x159c36e872c9477) (w 0x28fe00c8330947b 0x29061e783d10139 0x2342521c21b0681 0xf241c94a45873a))) (q (q (w 0x1e6e3cd845c948f 0xd9a524c59f0b7d 0x190c2e34a4b8dca 0x29363608417042e) (w 0x291a527c4170b79 0xf2c1ca4a47851e 0x291c04e8a5182d2 0x1c5434e871894a7)) (q (w 0x1b4c1df83508e2b 0x199c179868494ab 0xcac34b84d094af 0x296e071851714b3) (w 0x29622280a50885 0x16ba52ec4af09d1 0x2892308c6110c26 0x1c4c309c6370c8a)))) (q (q (q (w 0xe8c1974a258e2a 0x181421b4a5f8606 0x1efc3a34a618876 0x29962c885b094c7) (w 0x299e181839b0651 0x29a6096843509f1 0x1d163a2879908b9 0x27e2535c4a70139)) (q (w 0x93c2ed4a6d8dea 0x16742de4a6f8cc6 0xbcc04e4a718c6a 0x29d62b1872894e7) (w 0x29de2b084bf09e5 0x29e632e85a10bb1 0x25ca53dc6370cfd 0x4ac27b49738d76))) (q (q (w 0x87421185c294fb 0x17f42e14a7f8d82 0x1382540c59b082e 0x107426c4a838976) (w 0x1d0c3de876a950b 0x272073c00101ce 0x2a1e0d1876b8176 0x1e32544c21d04fd)) (q (w 0xf1c3c6c7650f6a 0xeb419443c78116 0x89c003822e9517 0x8be0718330844f) (w 0x2a3611c85f104c5 0x2a3e2f5823904c1 0x2a4601d803d06a5 0xcee19d86a30689))))) (q (q (q (q (w 0x177a1a2c6d71329 0x166c37084350bfa 0x2a4e0968368932b 0x10924d4c1c11351) (w 0x16fc2e1847d0052 0x2a5653f821d04fe 0xae254bc303133d 0xe8454b4a99852e)) (q (w 0x2a6e0868142952f 0x2a7635d86ad0e1d 0x2a7e02a85210289 0x2a8616981d70545) (w 0xeee11a83bb069d 0x1e7a551c0830575 0x99a3a8c45d0ea2 0x91c1b2479f83de))) (q (q (w 0x24244988612954b 0x184e34e87190dea 0x299a38cc0e30659 0x38c2684aa783be) (w 0x2aae041818c9553 0x61a556c5ff0b7d 0xdcc1b34aaf82f2 0x1b344ac4ab1825a)) (q (w 0x2ad602a81489567 0x4b41b34ab78a2e 0x2aee20084d29573 0x2aea55ec40113b1) (w 0x1a4c2684abb8a1e 0x8c41304abf8b66 0x15ee2bd81429583 0x16ba561c12d09f1)))) (q (q (q (w 0x12bc2664ac58b22 0x2b260ef8abe958f 0x22ea3cec79d08b9 0x4c41b44acb8da2) (w 0xc241d98344959b 0x2b462fd85be959f 0xd0a569c2e704cd 0x181c2de4ad58442)) (q (w 0x12bc2674ad7882a 0xc241d9834e95b3 0x2b763288aa295b7 0x5e256fc0830571) (w 0x7d45334ae18352 0x138406b832a95c7 0x138406b897495cb 0x2ba62c885cc95cf))) (q (q (w 0x22a575c3031331 0x10bc2e847618ec2 0x45c36c835095db 0x2bc612389bc95df) (w 0x992579c1f512a9 0x1a5c2674af58462 0x2b1257cc32d15ef 0xe8c4ba4ac58802)) (q (w 0x2bf60fa89ea95f7 0x2bfe089810f1309 0x133a580c3011515 0x15542674b038d22) (w 0x165c2cc896c8aab 0x136c35084e2960b 0x138e071814889b7 0xda41b382d913cd))))))) (q (q (q (q (q (q (w 0x2c1e29784da93cf 0xd4a584c6a909b1 0xe6c1954b0b8602 0xc541a14b0d8606) (w 0x2c4630a8684961f 0x23aa3d0c7a108b9 0x12e429d4b138752 0x1ba58ac4e109b6)) (q (w 0x1be05a802502a6 0x13e427d84bf0ae9 0x1a6c322870e82a7 0x1a843894b178d4a) (w 0x198c2ec4b198d5e 0x1eec3ae4b1b8db6 0x2c7608684ea8ebb 0x2c7e3de87430001))) (q (q (w 0x2c8603c81c30319 0x2c8e17d80690501 0x1a7c12686650bb5 0x5ac0c34b258d36) (w 0x2ca614981dc964f 0x2cae10382930561 0x1cb2596c61f053d 0x229438086df079a)) (q (w 0xcaa597c8bd11d6 0x166c58d4af795ee 0x2cce33187289663 0x13aa544c0631511) (w 0x1a7c2e04b35895e 0x1a9439745c18b8e 0xf5404e45c78e62 0xc04194472f87a6)))) (q (q (q (w 0x214259bc1ed0e63 0x17b442f49a7934e 0x22da4d3c9a70bf2 0x7b442e4b398da2) (w 0x434274485d83f6 0x2ace3658ab29677 0x286259ec12502b1 0x28661b383650252)) (q (w 0x13da59fc73511d5 0x13242d94b41824e 0x7d419644c98d26 0x2d1639d88e29687) (w 0x2d1e25785030999 0x159c2948a390e59 0xc044be4a398dba 0x197c31c86829693))) (q (q (w 0x180433186849697 0x10ae1fa842a969b 0xd3a5a7c6490d05 0x129c4ce4b518602) (w 0x1b3c36888b0933b 0x2d56180834496a7 0x2b2a5abc1f510f9 0x1ac41c84acb8d96)) (q (w 0x1ed43b24391872e 0xf143c6808a872f 0x1e36086815c8ecb 0x13d627a86a909f5) (w 0x13ee32182170b81 0x22c3af87bd0eed 0x2d6632185c08eef 0x25da5adc4c90999))))) (q (q (q (q (w 0x1aac1c94b5d81c6 0x2be60718af896bf 0x2d863ff81f51031 0xe4a5b1c65f0e55) (w 0xc6c5b2c703052e 0x2da6035816296cf 0x1a0a5b5c12d09e9 0x1b7c1b64b6d8cce)) (q (w 0x2dbe02180450ff6 0xd9a57cc51915f1 0xf625b8c6e50266 0x1dca1ecc3db012e) (w 0xf6e0b2800112fe 0x26723b9c29503b9 0x130c06a497f80ce 0x1c0c1c941238246))) (q (q (w 0x267614983928987 0x2dce17c82f10139 0x14a42c14b7582d2 0x2de62b38b778946) (w 0x16c45bdc6950659 0x1ef43d7863096fb 0x1dea22ec45d0f32 0x410187430f7a)) (q (w 0x1d0e09883668c63 0xada3ccc6950b61 0x1ab42ed4b7f8c92 0x2e0e2cf81dc9703) (w 0x27a25c2c0e30655 0x10042db40bb8176 0x2e1e2ad873293d3 0x98a5c4c2950565)))) (q (q (q (w 0x17c13c4b8b8472 0x1d1e3a38000971b 0x2e3e353869b0b89 0x26025c8c11706a5) (w 0x2e4e183830503e6 0x2e5636f87010e65 0x1db60008a630ed9 0x13a21cbc3970115)) (q (w 0x1762531c4af022e 0x161a5cbc6e1086a 0x16442e74b998ace 0x26d602189b49737) (w 0x2cb2037c04100dd 0x1040394b2d85ae 0x10e61fb843880e7 0x10ea21bc3f7086d))) (q (q (w 0x123c2b9443b87ee 0x15de24785768ae7 0x10a22d3c3fb0b4d 0xfd4213442987ea) (w 0x13161fc84c4884f 0x96a2bac48f0ae9 0x11412b425b808a 0x966022825884af)) (q (w 0x4d24cbc2d3132d 0x10c09c41358086 0x4de02181368273 0x1b2245c48b0955) (w 0x104038406d8082 0x10961fa842480e3 0x2a0a255c3171415 0x123c5434a0b8d7a)))))) (q (q (q (q (q (w 0x2a063608a809507 0x2c92543c3cd1729 0x1b0c4c84b258c06 0x47e01d811e9323) (w 0x125a090c03b0241 0xfc21844978906 0x10ce01f84328863 0x16202bc03900ad)) (q (w 0xe402d40598072 0x10361f6840c80b7 0x157a208c3ed0821 0x122432c455f890e) (w 0x103e1f6840e8cb3 0x90232dc4890cb5 0xec08e4241807a 0x8fe01e823e823b))) (q (q (w 0x2952121c03d0485 0xc5c5074a558612 0x289e18d8a26941f 0x2982523c31b148d) (w 0x179c5324a6187ee 0x2a6631e8a9894cb 0x138a591c60d1645 0x141453144e38a32)) (q (w 0x269601c89a494c7 0x28924c4c5eb1311 0x140c56c4a2587ea 0x2c161f98b0495b3) (w 0x2a52529c31b14a5 0xec57f4a958012 0x28661b98a1895ff 0x23a7c74f0001)))) (q (q (q (w 0x1d8c04540018ea6 0x1d7e3af808a8ea7 0x1e0a045c7670115 0x1ef43af47638f7a) (w 0x1d1e3df87468ebf 0x1e523b3c7bf0f35 0x1eec3b747838f76 0x1d3e3da874e8edf)) (q (w 0x22a000c7ad0001 0xfec00a408b8f5a 0xfd61fa801487f7 0x52230c4610029) (w 0xfac00a43f987f2 0xfde1fb801487d7 0x52235c46b0029 0x23bc00a479591e6))) (q (q (w 0x1eb643780148f37 0x523dac84f0029 0x240400a47bb9212 0x1efe41780148f7b) (w 0x52417c9030029 0x223400a484f91f6 0x223646b801490df 0x52453c8a70029)) (q (w 0x241c00a480d901a 0x5647f801491af 0x11c2008c01108e1 0x4c23840098012) (w 0x11c63ee84708027 0x10ca218c3ef0861 0x1214218443387de 0x10ce24284328863))))) (q (q (q (q (w 0x10da21cc48d0871 0x123421d4437891a 0x1f7602289968877 0xfda1f5c7db07d5) (w 0x1f943ca43f7808e 0x11c63f384708f2b 0x1e6a246c48d14c1 0x1f2c3d6479b8fc2)) (q (w 0x1ed63e387b48f5b 0x1ef23ddc7fb0f75 0x1f143df47bd8fe6 0x1f163fa882e8f7f) (w 0x23da3e3c7ed109d 0x1f3c43747db8fd2 0x1f9e3ec888c8fcb 0x20323f4c7d3114d))) (q (q (w 0x1fe446b47c18f82 0x563f880148feb 0x1f9a406c6d914c5 0x24115482f8022) (w 0xac431c86430026 0x18ac101484f856e 0x2c7c4c0877b0f3a 0x21be1fa84e08407)) (q (w 0x223635186b70642 0x11aa453c0110fb5 0x1a9c2f048d782e6 0xc041a845dd8bba) (w 0x20840fa883c91df 0x1a8c35b84e091e7 0x23ee190839891ef 0x1a6247fc6c10b89)))) (q (q (q (w 0x1aac4f949018b2a 0x241e02f80c09207 0xc6c1e687010725 0x5a41e583909213) (w 0x1c1446b8394932f 0x298623e84e093e7 0x2e5618283071301 0x11aa4aec6c112b9)) (q (w 0x1ae25cec3230642 0x10e25cfc6c10b3a 0x2e8627a84f70dc2 0x2e8e28485211029) (w 0x26be5d189af101d 0x2e8e40f85211235 0x425d2c7050a99 0x4a5d3c32316ca))) (q (q (w 0x9625d4c2930986 0x1a9437183930526 0x2eae18d836306ce 0x16325d6c4a90d0d) (w 0x1fbc4c24baf8952 0x25240f588fd1246 0x9f40aa827a9763 0x1a7435784dc82ab)) (q (w 0x2ed603c82b09767 0x2ede0d280d10271 0x2ee64a485f510b5 0x99a5ddc6d3069d) (w 0x11f42124bbd83e2 0x20a25dfc5c30b7e 0x7841314bc1873a 0x100c2694bc38466)))))))) (q (q (q (q (q (q (q (w 0x2f1e1198afe978b 0xec45e4c55b0e59 0x8d45e34bcb901a 0x229e00988a6978f) (w 0x2f3600980110f7d 0x2f3e00980110fa9 0x2f4600880130f59 0x6340c480ef02f1)) (q (w 0x1be4328800897a7 0x2f5638987150dee 0xcfa52ac10d14a9 0x28225ebc31901de) (w 0x4c4174a09862e 0x194431e88dd17aa 0x20be38986f90e2a 0x4c00880090fcd))) (q (q (w 0x4400487e497ab 0x191437c8bd98026 0x224c38a87130c6e 0x2f7625984ce97b7) (w 0x2f425efc0110f79 0x2f4643a86450012 0x5240a1804f15fd 0x13c0db814897c3)) (q (w 0x2f8e3128714836f 0x2f3a5f2c6470e29 0x16442e84bcf8012 0x2f9e36b82390bd6) (w 0x2fa63a987830865 0x2fae2a785530f41 0x9625f6c4010b65 0x443f44bef85b2)))) (q (q (q (w 0x22b645680130012 0xda40d580c9026d 0x4340a24bf186ca 0xd041b480d717e7) (w 0x99c13281df0462 0x224c5ec4bf58626 0x2fde312898697b3 0x2fe62c885eb0b61)) (q (w 0x2fee01d80390289 0x2f325abc1ed16ad 0x23745ea4bcd8012 0x8c4086836c97ab) (w 0x2ffe2ad84e897fb 0x176a453c009114d 0x16c4130858f0462 0x12c42a784ce9803))) (q (q (w 0x4c00887b49807 0x38c5864c058012 0x302610f833a980f 0x6ea42ac8551809) (w 0x11cc20747778eee 0x1d1c25984cf09a2 0x30163af87610f1e 0x302e2588541099d)) (q (w 0x30360d981990285 0x303e1f883ed09a1 0x1e9e3a887a70ab1 0x3046267847309a1) (w 0x304e1fc83fb0d71 0xd0c19d831306f5 0x305e2cc85d0982b 0x1f0260cc05504c5))))) (q (q (q (q (w 0x99260dc0ef0202 0x1e9a60ec2610036 0x302c2678c1f9822 0x83455180129843) (w 0x13c0da81489847 0x309e0f285b0984b 0x1d82614c1f516f9 0x2e12615c3c30782)) (q (w 0x20bc4354c2d8606 0x30be35f8712905f 0x21f2618c63f1079 0x128c2c44c338c7e) (w 0x30de3678a5c986b 0x30e61b682310b9d 0x1914009800917bd 0x12742c44bdf924e))) (q (q (w 0x30f63228bd49877 0x1be45efc63f17bd 0x1be45ea4c3f8dee 0x191438a4c418dee) (w 0x229e48f88a69887 0x4c00480110fe9 0xef41a8491f925a 0x99c0e68264877b)) (q (w 0x311e3618952988b 0x1bc43798c110f41 0x1cbc2e34c498d22 0x1712625c5670e9a) (w 0x6d43a94c4d8b3e 0xd3c5e38350989f 0x7841198260978f 0x1e7e025879e98a3)))) (q (q (q (w 0x25b2628cc511302 0x12fc35c4c539822 0x2fec60789be98ab 0x2fee2ca8c26937f) (w 0xe1a548ca910fa1 0x1fa20cac197032a 0x1542234c278632 0x3bc080801498af)) (q (w 0x14844874c599076 0x317602a844498b7 0x52262fc4b10999 0x1e1c1764c61814e) (w 0x1e1e184834485db 0x318e1cf83a31111 0x2afa632c2910c45 0xcf2633c40b03ee))) (q (q (w 0x176a634c6c30442 0x31ae37185a304a6 0x2cca636c34b04c9 0x16544c04c6f8ace) (w 0x4043ca4c718f3a 0x1bf43944c7381de 0x1a4c2e84c758cbe 0x2a7c0c88ab698ef)) (q (w 0xc2408983bc8323 0xeee18483ba877b 0x98263cc5930b5d 0x1a6263dc2c9058a) (w 0xc461888c7d8966 0x2402207c791081d 0x3bc3ed430f861e 0xcd415d49018202)))))) (q (q (q (q (q (w 0x32061bd833a98ff 0x1342641c593130d 0x3bc3e24c858966 0x10d449f4c87907e) (w 0x14a42c64c899226 0x253c48d89470946 0x3236042818c9917 0x322e36586cf1915)) (q (w 0xa41fa84150021 0x115c53b84510cba 0x265421a82530bb2 0x251c2cd84a30a52) (w 0x2b2c3fd89311236 0x1b2436586cf1566 0x323e35085bc932b 0x1552648ca9710ed))) (q (q (w 0x3bc1a145138a26 0x276628289d88aab 0x27de09884c113ed 0x324e41381010fd1) (w 0x321e41f8101190d 0x133264ac59f1321 0x261a64bc5af0d26 0x19542e64c998c5a)) (q (w 0x19ae335872a9937 0x327634f86b309bd 0x26b264fc6df16c5 0x32742e14ca18ace) (w 0x2d3a651c6c1082e 0x1d1a5a7c2f90942 0x2612185c30b061a 0xfd2652c1150222)))) (q (q (q (w 0x772653c31d063e 0x12dc4b64ca9853a 0xdc41b44cab896a 0x18a46414cad8626) (w 0x320e01984268c53 0x32c626c8caf89ba 0x7d45bd81f50b65 0x26ae10989aa96f7)) (q (w 0xa7a539c2fb14e5 0x5ac1ca4cb383ae 0xc844ce4cb58646 0x32de65a87f5133b) (w 0x32ca65cc1ff0659 0x126c2404cb385a6 0x1d1c3c984309977 0x12bc25985d1197b))) (q (q (w 0xb6c3954cbf8d16 0xe7c4434cc185b2 0x1dc408f4cc38752 0xd4c1a7874f032e) (w 0x281e3048a06998b 0x1372663c61312e5 0x166c2ef4cc98d6e 0x326e64d87289997)) (q (w 0x333610c82090fa9 0x1c4451286ad0b79 0xdbc5784ccf8c7e 0x38c5bd4cd1862e) (w 0x334e3aa879096f7 0x109266ac42f0b99 0x1a2c5e34cd7806a 0x7d45fc4cd98d2e))))) (q (q (q (q (w 0x137c014815e97f3 0x1a4c2e64cdb81fa 0x337e08684f499bb 0x139a670c4b909b1) (w 0x335c2de4ce3895e 0x339610989fa99af 0x54c35b81ad16e1 0xdb20a9c4f509f2)) (q (w 0x2dc618e86e304a6 0x339e35986a71585 0x9fa674c0c50239 0xcaa675c0250062) (w 0x16da5c9c3311726 0x10045bd4ced83ea 0xb6e16d85c699df 0xcaa678c7990651))) (q (q (w 0x1d4c3a38b9501b2 0x156c64d4cf38ec2 0x33d618583529937 0x1d1a636cc6d028d) (w 0x33de0a280db01c2 0x2cd267cc10509b9 0x33ee36b8117085e 0x79631381e512d9)) (q (w 0xd4a67ec69709d5 0x142c21784eb0d2e 0x261267fc6d7022e 0x157a4c2c2350466) (w 0x10bc2764d018f52 0x34160e683289a07 0x522683c2f70d01 0x100452d4d098362)))) (q (q (q (w 0x1334348870c94b7 0x343621784e69a17 0x22f2687c4a30b05 0x6b43954d118e7a) (w 0x344e33186db0e52 0x1ca2527c6c1149d 0x17ec5984d158ace 0x345e0d881429663)) (q (w 0x29ae5a68d1314d5 0x281a68cc6bb199d 0xbdc5514a078d76 0x34762168ce29a37) (w 0x347e32e85a10bb5 0x348632e85a1172d 0x17ec2cd86bb0b79 0x34960f589809a47))) (q (q (w 0x349e19486950b65 0x29b2694c69512f9 0xb042e74a6d8db6 0x1af438742c5858a) (w 0x58c0cf815e9a57 0x34be1b989629a5b 0x34c61b9812902c1 0x27f2699c4351941)) (q (w 0x1e3c20649fd86e6 0x149c4dc440d963e 0x27323c7c12d0dca 0x164c6384d35824a) (w 0x134434985ae98e3 0x34e63cc8a8a9a6f 0x268a69dc62d03f6 0x18e45c449a38d8a))))))) (q (q (q (q (q (q (w 0x271e29789c69a7b 0x13f4279852b0269 0xfdc3e385670dba 0x11c4008801307f2) (w 0x1b0c10889e09a7f 0x1bfc36e8c5493c3 0x350e32689ba9a83 0x351616a82d903b9)) (q (w 0x351e37d8705123d 0x147602a851d0291 0x1b8430284350bc1 0x1dae0ce876a8bc3) (w 0x2f321b1c36b06c5 0xc541ca436b906a 0x82c1fb85de906b 0x2b325e6c59b043a))) (q (q (w 0x2dc13f4acd863e 0x17dc6774d4984f6 0x352e18e83f699df 0x5826a6c799065d) (w 0xda26a7c15d004a 0x178a6a8c31d04a6 0x1cb26a9c5a10cba 0x13726aac5630dfe)) (q (w 0x69409b4d578a46 0x14760dc851c834b 0x289438886ad0b89 0xa0a512c6bb0c7e) (w 0x1ac1414d5980d2 0x124424787289ab7 0x357e333872a9abb 0xfd214fc2d5053d)))) (q (q (q (w 0x358626e84d901e6 0x358e18e831f0fcd 0x20f26b2c6fb1069 0x1cca6b3c7bd01de) (w 0xc5c4f14d69965a 0x82410c87ba93c7 0x35b623e86869ad7 0x18c6b7c21d0505)) (q (w 0x69606881a49ae3 0xda26b9c1e71301 0x106c2294d75849e 0x31dc275406380c6) (w 0x2a9618e8aa498ef 0x17c6bbc2150505 0xc745784d7985ea 0x187630e86b895e3))) (q (q (w 0x35ee13d80270501 0x35f612583d306c9 0x35fe021804506d1 0x3606104821907f1) (w 0x1ae26c1c0750305 0xf343954d85898a 0x4046b34d878e02 0x6ac1b24d67907a)) (q (w 0x10144b64d8986d2 0x125422443ff87fe 0x17a42c88aec892b 0x362e0b5818a95db) (w 0x3636260813109f9 0xfea578c00f15e1 0x136426e80330192 0x92c1e483648193))))) (q (q (q (q (w 0x11c21b4d8f8636 0x26f66bf89bc886f 0x2a22665c5ff1995 0x113c27b4a898c16) (w 0x1b940d2444f89fa 0x2e3610a8b8c9b23 0x364e12786e31995 0xe6266eccdd09d5)) (q (w 0x1423789f3053e 0x5ce0b98323001e 0x1dc01a82ad0901 0x27ce31e8714853f) (w 0x24c400980110f75 0x10140ff85b29b2b 0x365e11c8cfe880b 0xe626ccc0b900d9))) (q (q (w 0x2d40384d9b852e 0x367e69681389b3b 0x3ec6d0c2190681 0x1a6c3538bbe9b47) (w 0x16442f48bec9b4b 0x369e0e2884297db 0x36526d4c1d704b1 0x1eea6cac9310012)) (q (w 0x6340c3807f02d6 0x2e261078b889b57 0x10ea21cc0470871 0x11c246443b808e) (w 0x351e3818d46891b 0x30ca462c8c5179d 0x3dc60d4bcf8c8e 0x240608289009837)))) (q (q (q (w 0x3482619c63f1a45 0x1b946c64d218c02 0x2b363728acc9a47 0x30da5e8c64717a1) (w 0x190456b4c378a06 0x155618c855495af 0x2b42654c3211951 0x1b945614ad18b36)) (q (w 0x345636e8d149587 0x355a6bec6df1af9 0x182c6b84d578d7a 0x18e30580629ae3) (w 0x2e32562c5e91589 0x1c140b94b8d85ea 0x2e2631d8b8882e7 0x346a446c3231119))) (q (q (w 0x140467d4d1b8c92 0x2bc60068af099f7 0x29a25e6c5ff1799 0x2a2454a4a698a5a) (w 0x279e6bf89e69513 0x32aa54ac3211751 0x3c6684ba987e2 0x10361f6840c9957)) (q (w 0x322668c6c51ac1 0x1b5466e40c98d66 0x329601d8ca499bb 0x261266cc3f119b1) (w 0xfb41ff4985807a 0x32fe3498cbe87ff 0x3012610c4871841 0x11c2ee4c05981e)))))) (q (q (q (q (q (w 0x16946544d61808a 0x355e25c8d569953 0x29a20b9c00b02e5 0x346554a698dca) (w 0x32634f80c89957 0x308265fc3f1197d 0x1acc6474c21981e 0x2e960b78ba4991f)) (q (w 0xa5c31c865d0c45 0x36b60b7818a9b1b 0x36be3248639123d 0xd4a6d8c6670d01) (w 0x36ce18086d70472 0x2ca25dec5f71779 0x2ca619085a3040e 0x36d6106821f0fe9))) (q (q (w 0x36de2b3852b0b0d 0x36e63208635123d 0xd940ee82d507b9 0x17ac64c43dd9b12) (w 0x25541dc88b49b77 0x2d062608b409b7b 0x22b26dfc6370e21 0x1be46174dc18c6e)) (q (w 0x371639d88b29b87 0xe52261c61b0985 0x37263828dc782de 0x16fa6e5c28f0561) (w 0x1c0c47d4dcd8c6a 0x2d8e37e8b6291f7 0x309a3dbc08b0f6d 0x1fc15d4c27862e)))) (q (q (q (w 0x374631b87149b9f 0x22e26e9c2110685 0x7ec1984dc59b8a 0x375e0b781889bab) (w 0x376620085151a6d 0x8844d14ddb8be6 0x31fe0bf8c7e9bbb 0x1a026efc43909f9)) (q (w 0x23da6f0c68508f6 0x20c15b4de38846 0x379e30987129bcb 0x90e3a3877f0485) (w 0x319a5eec0db17b9 0x182c2124de981c2 0x1c145ce8a369bd7 0xc5419f4a3782de))) (q (q (w 0x2eee1df8bba9bdb 0x61c0c580af0109 0x1a4c38e84e69bdf 0x14241a285d10ba6) (w 0x17c411c842f0db2 0x193e32780129be3 0x213a6f9c20d1345 0x4a427c2b70c92)) (q (w 0x1c5c6fac6510c7a 0x340038a370df6 0x35140d3809c9bef 0x20c00985a511f6) (w 0xc841038b2b176a 0xa4c0068007146e 0xb7415786229bf3 0x69c52983df1a8a))))) (q (q (q (q (w 0x29042d288fb0e06 0xc8404180790026 0xa4c0068007146e 0xf7e1808aee855f) (w 0x213a327c63b0c9d 0x28dc5b98d459bf2 0x69c157800d000e 0xc8414983930732)) (q (w 0x83c32782b89bf3 0x37f637d8a229bf7 0xc846f980bb1a89 0x1c51b8293055e) (w 0xe346fc4d45801a 0xabc6a2838d8312 0x37da6a2c3211be6 0xbd45164df78d7a))) (q (q (w 0x213a516c00d1656 0x5a451683211be6 0x2a5404182930722 0x340038a371a8a) (w 0x35141c8816916e6 0x2ca2516c293001a 0xabc54a4b298492 0x340038a370106)) (q (w 0x2a561d488a4855f 0x22e2595cb750721 0x2dd644f895315fa 0x39406e876d19d1) (w 0x83437d8df88edb 0x351614982af0572 0x2dd405d80d70305 0x2dcc0b489970722)))) (q (q (q (w 0x8341038d4510c2 0xabc6fd82b9056e 0x340038a370526 0x265c6fa8dae932f) (w 0x265e0068007146e 0x2dd634a8689069d 0xd9205bc0b700d9 0x1b8c1298b71029e)) (q (w 0xe4405d8188829f 0x28dc4278b7302d2 0xabc149800d000e 0xd325b8cb29064a) (w 0xcea1a6c3550d1a 0x18e4009435581ee 0x35160068007146e 0x5a46a28b73056d))) (q (q (w 0xa4c157801311f6 0x23ee0068007146e 0x2ec157820d0719 0x192415c438d801a) (w 0x23ec14982af071a 0xa4c1578b7e871b 0xe3459542af91f6 0xabe149800d055e)) (q (w 0x3404e8169030d 0x36246c7809c871b 0x28de1848bba91f7 0x2cae186810f06a5) (w 0x224a5bfc73d11b9 0x189453281fb185e 0x7ec53248938df6 0x7ec2f385b09777))))))))) (q (q (q (q (q (q (q (q (w 0x37e636f8d5c9a8b 0x35726fdc36f0679 0x224c4944d5d8dea 0x171c6fc86db07ae) (w 0x124449886131aba 0x1ce404d8099091e 0x11a422f85a90ca6 0x1cf46dc409990ea)) (q (w 0x11a404c892717be 0xe84194409988ce 0x117e0fd809b8606 0xd4a04cc09911b9) (w 0x2dfc6d74469818a 0x26604c84670c8e 0x28da233c1f504c5 0x1545de448f8472))) (q (q (w 0x21d610a8dce8923 0x1d4a449c2390699 0x1c5202cc0590eba 0x2665bf892d0132) (w 0x9923aec6e51571 0xdc419f48dd846e 0x7b419849278626 0x24b609283689253)) (q (w 0x13b2498c6af09f9 0x75c12b4a37821a 0x2dfe07d833a9573 0x84411284bd07f1) (w 0x373e37d87169abb 0x1afc6fcc0f7124d 0xd946c883629bff 0x2b563618ad49b23)))) (q (q (q (w 0x802700c3fd0b6d 0x2dfa000c0010efa 0x1d543cb477d8432 0x1b9418d8ab09c07) (w 0x7600e89a49563 0x136a4d2c4011551 0x190c4404e05882e 0xcc6534e07979e)) (q (w 0x128c2284e0989ba 0x10b42224e0b8c02 0x383e0e3818c9c1b 0x38464a88cef122d) (w 0x24444998cef1281 0x3856346832c9c27 0x257270bc4bf1749 0x35c1964e198a4a))) (q (q (w 0x16843818d8c9c37 0x1a3470d84dc9b1b 0x15162a286b89c37 0x136426e89ff1905) (w 0x136401984dc9907 0x387e1fe84da9c3b 0x2c4c4ad45b58b6a 0x21041d4882a9627)) (q (w 0x40c20f84da9c43 0x23a41d6886a9c47 0x1b644a24e25942a 0x1b5c4734e279172) (w 0x2a5445c4e29914a 0x255c1d488e6952b 0x259e04c89669c57 0x294a04ec0990139))))) (q (q (q (q (w 0x2645094a538132 0x26a604c89a89427 0x2dca4f3c09913cd 0x26450c4b738132) (w 0x290604c8a409433 0x2ea397c0990e5d 0x26400940bb8132 0x2e9e04c8ba68027)) (q (w 0x22008c0990021 0x26462540098132 0x308e04c8c229897 0x3462539c09914e5) (w 0x2640a94d198132 0x29ae04c8a6a82a7 0x34fa667c099199d 0x2645124d3f8132))) (q (q (w 0x1dae04c876a944b 0x265a516c0991459 0x26442749978132 0x193e04c864e909f) (w 0x37da6fac0991be9 0x2645b84df78132 0xabe04c82ae96e3 0x23ea1c6c0990719)) (q (w 0x12e470c40998132 0x21745ab884491f7 0x38b637a87129c33 0x2692717c6fd123d) (w 0x198c2ed4e318a2e 0x2b4e0f68ad29c67 0x51a71ac1a50729 0x38c44a44e37832e)))) (q (q (q (w 0x24f271cc68b126a 0x38ee431895519de 0x38f6021804506c5 0x38fe4a98cef1275) (w 0x246271dce3b1235 0x27271fc8611c7e 0x1cac2b88e418cce 0x13e22b8c72f0e5a)) (q (w 0x3152721c043008e 0x2b5c20d8d95194e 0x1fec35d8c330b36 0x1a345a14c559a42) (w 0x23ac3a0894e9687 0x104c6ca4e458d96 0x14a421a8d211c16 0x2acc21a852914ee))) (q (q (w 0x1b2436586cf128e 0x25542fa8b7a94ef 0x184c7058c5507fa 0x2acc21a8acb0d92) (w 0x1b2c36789470a52 0x3156589832a96f7 0x29dc49e80e316f6 0x2bca53bc6cb0d1a)) (q (w 0x329c35c8e150b36 0x338470e80d70c26 0x1fec36486bd1aae 0x148c25c8ab31596) (w 0x2bce36586cf128e 0x2bcc5bdc73d12b5 0x2bce3658e4511d6 0x333e35d85fb199d)))))) (q (q (q (q (q (w 0x38ec0718c551566 0x391453b8af3127a 0x29de365868d10c6 0xf340fa8a671181) (w 0x30f2579c8a9122a 0x38b453b4c3d8c6e 0xc6c35c4c558d7a 0x2a544688a311aaf)) (q (w 0x1e6a705c3a90736 0x1c046ab4e158026 0x38ee39d88e89aaf 0x1cf44714e478e82) (w 0x3154724ce47129a 0x392e20c84da98ab 0x2cc2726c6011635 0x29b2727c933086a))) (q (q (w 0x273c4354e51879a 0x38c346832d03da 0x394c5a188e49ca7 0x23a2729c0e30dea) (w 0x38c72985138a26 0x1a2c3a088df109a 0x21ea729cc5514ee 0x2e1437a83a7139e)) (q (w 0x2d0c4a44e558d1a 0x24d4071885b1caa 0x395e1d4832a9cab 0x238c0718e55129a) (w 0x1a3462a8e53126a 0x180433f4c5594ee 0x94c4de4e538cc6 0x10b42498446937b)))) (q (q (q (w 0x198c2fd8b310cfe 0x2d3401380b69cab 0x23ec21d40b79502 0x181c22c8451016e) (w 0x14bc05bc4170946 0x393c49c4e599266 0x2de72c8529016e 0x393e21b8b311285)) (q (w 0x38b272cc6631271 0xd842ed4e5b8d76 0x17ec33189d70b8e 0x255c25c85230b36) (w 0x159c72d893b1172 0x2a0a05bc0b71c9e 0xf4c5a685831ac2 0x29b42518663138e))) (q (q (w 0x2d4c4a1852f0c02 0x271e36786cd1266 0x396472ec6bd1c59 0x271c72cc5670e52) (w 0x271e36686c90dea 0x255c4a2852f1a65 0x1b3436489c71276 0x2b4c43c49c78d9e)) (q (w 0x17e402a8d2b0c8e 0x396436789111c26 0x2b4e36686c90dea 0x7d468a869d1c35) (w 0x254c25c85230cc6 0x2b4c49d8957128a 0x4ec36480b7138e 0x1b3c3668c5514ee))))) (q (q (q (q (w 0x25f44a040b78da2 0x2b4e4be8936938f 0x1f1a05bc73d016d 0x158c32280110012) (w 0x31ac53d87291ca6 0x1bd430086630946 0x1b244a28b531286 0x343a53dc6cf0d9a)) (q (w 0x31542948a770ace 0x34ce53b8c5514f6 0x3952709ce4f1c25 0x15468a86ff1b72) (w 0x255c48c86630bf2 0x1b3c2638e131cb6 0x198c7084e558d9a 0x395471f86f50e52))) (q (q (w 0x1b246998e130ace 0x131c36786cd14ee 0x394a699cc55016e 0xea45c24e118946) (w 0x2de34680b71a66 0x2a7c06b8e1f0889 0x160a699c0550bf2 0x34cc46c4e13893e)) (q (w 0x275c2168435021a 0x1b2425c8523135a 0x23842b386cd11ce 0x1bd45994d338d9e) (w 0x1cb4252872e9667 0x13d435780430b06 0x1b2421a852909e6 0x1b4445286cd11ce)))) (q (q (q (w 0x387e36788e10ace 0x312a514c31b1451 0x2cc433180471a12 0x236402a8cef11ca) (w 0x34cc46f80e31c3e 0x2dc47388e1114a 0x1b3c3668c5514ee 0x215205bc6e90da2)) (q (w 0x1bf437f872f1c26 0x390c3318d150b8e 0x217c36484b90a46 0x159c36888490d9a) (w 0x29dc36780b710b2 0x2ccc43046e998aa 0x159c366885f0d92 0x315453b86cf10b2))) (q (q (w 0x198c68a4a77816e 0x38c72b8a769667 0x2dc42686e910ae 0x167c35c40b78d1a) (w 0x29de39d895a8dd3 0x312e008801307e9 0x3156211841d08e2 0xca21d1c3a30651)) (q (w 0x4c00a4cef91e6 0x3382684c0110012 0x12e429186b91c12 0x4400987c69a67) (w 0x148c70d4e098012 0x162a709c6bd0972 0x387e2528e1b8a52 0x1ae26a5c31f1a95))))))) (q (q (q (q (q (q (w 0x6941b64e3f8982 0x395e2b68ba49cab 0x27272ccc550b85 0x39541ca4e5f8496) (w 0xe6c46483cd0636 0x352c6654e558dea 0xc6c1b64e61849e 0x395c4564e63879a)) (q (w 0x1af438b86510c7a 0x228c41388670dea 0x169a72bc4b91172 0xf346ab89cf16ce) (w 0x233c37a86bd1bee 0x37de4ab883f10fe 0x250c4a2824f1ca9 0x1b3c36686c916a6))) (q (q (w 0x398c2788a869cab 0x1a7c356871311a2 0x180c33185db0bba 0x12e472b8df7049e) (w 0x1b241d3839b1caa 0x29aa278c6d10d9a 0x344c1e9843714e6 0x93c37a8a6d0bba)) (q (w 0x35843678b53128a 0x9f26fbc6030cc6 0x2e43238009045a 0x15b434286811bc2) (w 0x39962b8872905f6 0x166c73287411299 0x31ac68f85db0d5a 0x358419286c9049e)))) (q (q (q (w 0x39146fb86030cc6 0x1d044594e67816e 0x21fa733c6d11cce 0x26ec4a886471332) (w 0x399c4ab86bd198e 0x1b2c09d868d09e2 0x13c63668e45016e 0x166c53f8e610d71)) (q (w 0x31ac7324e678bfe 0x198c68f8d611ccb 0x1bd435e8e670c06 0x229447484b9049e) (w 0x1b2427888e711c2 0x1b3472280b7064a 0x1382278c6d10d9e 0x2e7a226c4dd089a))) (q (q (w 0x1cf42784e698dfa 0x352a278c4f1168a 0x1ad412785df1af6 0x34ee2f98d3a968b) (w 0x250e36686cf1285 0x5ac1cc82ad0e29 0x39544704e6b8646 0x29b47224e558d9e)) (q (w 0x237c1cd88c69cdb 0x396c68f8e649cdf 0xc9436486030cc6 0x93c09d87071caa) (w 0x1f5268fce45016e 0xc00687e70736 0x39141e68d1f0016 0x39ac3f44d1f9cda))))) (q (q (q (q (w 0x18140348d790506 0x1f4c52082f51652 0x100456482829ccb 0x62445a806f0be6) (w 0x1fa40b589cf1b16 0x22a403c82f51af2 0x17fc71888b480df 0x290473288a900de)) (q (w 0x209c43388a31652 0x22bc1d3839b01c6 0x347c1bc88a50fa6 0x4ec192868b1cda) (w 0x1b442788e45016e 0xea449d406f8a3e 0x2a6c7314ac991be 0x6e439f839b11a2))) (q (q (w 0x1b2428980e30a3e 0x1b4454a8e450d16 0x144e2788ac901c6 0x22f268fc39b11a1) (w 0x144a718c8e918c6 0x2dc0378a95049e 0x382c718406f8da2 0x1a7435786f50e02)) (q (w 0x22289c3250d5a 0x5bc10a82f515ba 0x2dbc1ca87c514a6 0xf3418d8b67196a) (w 0x20fc43f88cf132e 0x38ac39f83a70736 0x144c03788e7116e 0x391405b86cb0d92)))) (q (q (q (w 0x237a037c6d10d9a 0x1a345c284f10e82 0x1cf449d406f80de 0x244c2cd8e38932f) (w 0x180c33185e10bb6 0x252c49f88b3049e 0x391405b86c900de 0x1b4436786cd09e2)) (q (w 0x2c00187c480df 0x2a6424f8d9489e3 0x5ac3dd8215120e 0xbd403c818902de) (w 0x28c45948a53038e 0xe6c421888311a6 0x1c1c3fd88eb074e 0x2ca61cd88288bc3))) (q (q (w 0x31bc72a4e0b9056 0x1b2438385e10a26 0x1bc05b86cb0276 0xea472a45e1868e) (w 0x23a2715c6cf11c2 0xea445e4d1f9a3e 0x318e1928d1f18c6 0x318c68fc3cd1479)) (q (w 0x178458985131c56 0x1b2c09d86c9068e 0x22b22f0c06f016e 0x1c543508651174a) (w 0x219c45186691bce 0xe9c1cd8729104e 0x1b4471588a50ace 0x2dc09d86c90dea)))))) (q (q (q (q (q (w 0x1b2c2f08acb00de 0x38ac3688a949c57 0x347c46745e18bc2 0x144c36688e70736) (w 0x250c03786c9068e 0x347e36585e11566 0x178468f86cd1671 0xfd44fb8c828bc3)) (q (w 0x338470e8e670b46 0x1af429184b91a66 0x1fec03780b70d92 0x27de36586cf128e) (w 0x24f259cccc712a9 0x178434689f7170a 0x27de36586130d96 0x347e33485a10bc5))) (q (q (w 0x31bc3838df7016d 0x1bc36489f70dea 0x31be5bd88ea93ef 0x2724fbc9f70d96) (w 0x128c689896b14ae 0x2e065c08d149bef 0x35842ed86ad1bed 0x136a6b0c6050d92)) (q (w 0x198c6b04df781ae 0x180c33185dc9ac3 0x3584718c4371c57 0x176c63580c89ac3) (w 0x180c29184b91c86 0x1bc05b824f0d92 0x148c25c89d70cc6 0x93c0378d610ace)))) (q (q (q (w 0x176a064c9f7016e 0x24ca246c5e3091a 0x31ae367868d170a 0x316a5c0c6031701) (w 0x2e046354c5b8a32 0x198c36480b700de 0x27dc06480b7049e 0x198c5c040b78bc2)) (q (w 0x27de39e88b88193 0x2b2c36888a51cba 0x1bd43944b81816e 0x1b445c288ae98d7) (w 0x178434680b71702 0x2e065c28938816f 0x148c4d68d0f0871 0x2acc4a185670d92))) (q (q (w 0x1b345c080b700de 0x1be34685e1016e 0x294a05bc5611b29 0x285c40445e19642) (w 0x10042fb85b2942f 0x254c48c81f50bef 0x1f9a5c0c6891276 0x1be462a4d0f81d2)) (q (w 0x1aec6998ce10dee 0x17de34485f69a67 0x57c05d803104f1 0x2a226b0c0611a9e) (w 0x2ec0ac4e398bfe 0xd8c1b48b4519d6 0x2d160308373049e 0x19e03381c302c5))))) (q (q (q (q (w 0x171a675c6890b65 0xec432a8e458ab6 0x39965cf8c549cab 0x2862508c2471421) (w 0x1782733cd7f0e5e 0x1bfc62a4e6b8e02 0x10dc2258e529cdb 0x394e598863f1866)) (q (w 0x39c633f80bf0d01 0x25fe17c81c312fd 0x15c425181c90b15 0x13d421c84f70d5e) (w 0x39ce096852b0ace 0x1ad473ac66d0919 0x93c1b98e67013a 0x39e653989629cef))) (q (q (w 0x1abc1b3872509ed 0x2469f47258d62 0x39ee09583d69a7f 0x2400880130f79) (w 0x4ac032809c9cfb 0x1f0273fc15d02c6 0x85c5064e818022 0x93404e4a0d8d76)) (q (w 0x27fc05f848a9d07 0x30cc5cb867f0d02 0x1ca2742c59b0bf6 0x341a743c6ff0ada) (w 0x7d42fb4d078c06 0x3a2e15182b69d13 0x3a36211822311fd 0x2d32747c7011969)))) (q (q (q (w 0x93c1b14b4d894e 0x1b2c53b4e9186e6 0x3a4e744895494ef 0x54c74acd4b06d1) (w 0x332e74a8cca82a7 0x2b341b4831d0f75 0x1eec6538e3e9d2b 0x1aec3098ad1006a)) (q (w 0x166c3fd863f1866 0x38fe1d3899e994f 0x329c568820f1106 0x1b2453b863f0d76) (w 0x1b3c4a38acb0d1a 0x332a74bc6cb11d6 0x332e1b9824f168a 0x329c4ff80070849))) (q (q (w 0x34cc61986bb0c26 0x10f45bd859b0ff6 0x218c74b894f132a 0x1fec36485fb1996) (w 0x1b3c4a38acb025a 0x1b2c475806f103e 0x207c5198842932b 0x1b2c367894700de)) (q (w 0x220c4bf8a529a67 0x17dc1d388d31236 0x184c421832914ce 0x2b2c3468d33127a) (w 0x7d43fd806f103e 0xca24bfc6cb12aa 0x7d44bf8d339626 0x1b2c47589550d1a)))))))) (q (q (q (q (q (q (q (w 0x180c5a2815292ff 0x25fc4318373049e 0x2b2c09687fb0d92 0x1bc40f86cf128e) (w 0x15e464541538d96 0x251c709893d0bee 0x25540fa81530d9e 0x7d469986cb132a)) (q (w 0x1b2c4ca89550d1a 0x180c5a28e9492ff 0x4b43fd8373049e 0x1ae427785de8ff7) (w 0x1aec653831d04a6 0x3a4c277c59b0bf6 0x246c4a78a770c26 0x149c296852b127a))) (q (q (w 0x1b243fd886312fe 0x251c037881f1596 0x210a4bfc6cb0d9e 0x184c277499581d2) (w 0x1b2c74b894e89df 0x207c4bf8da702a6 0x13ba0a9c6cb00de 0x14ac4a78a770d92)) (q (w 0x207c367894702a6 0x3a4c56586cb00de 0x149c296893d1236 0x207c367894702a6) (w 0x218a0a9c6cb00de 0x207c4a381530ff6 0x1b2c03786c91596 0x1d0440b41538d9e)))) (q (q (q (w 0xd8439244ef80de 0x17ec68a85db0b8e 0x166c27785670cc6 0xdf440481530d92) (w 0x1b3c40a825d064a 0x13be03786d1100a 0x1c9650b8e51100d 0x54c346832914ce)) (q (w 0x1bc36888051012 0x97403784ef16c2 0x1fee3a0893e89df 0x1aec331863f1d09) (w 0x273c43c497f8dea 0x144c1d483a7128a 0x394c0a94a1791c2 0x29dc39f894494ef))) (q (q (w 0x2b2e36788e1127e 0x3d402e81c302b5 0x381c568405d94a6 0x2d86194899f03be) (w 0x25324bfc97f02a5 0x25fc645c7410e7a 0x1cfc45c497f9596 0x238c6678e3a994f)) (q (w 0x2dbc735497f92fe 0x232443c83cd0636 0x20e41948a67074e 0x25040fa8b4301ae) (w 0x1b3c365868d16a6 0x34ce4bf84ef02a6 0x21dc5a180d71cd5 0x369e51989371cde))))) (q (q (q (q (w 0x369c73780451cc5 0x369e09686c91466 0x369c709ce511651 0x369e2778153074e) (w 0xe6c6d38e57115d 0x25fc0a986d1074e 0x2b4a6d3c7071a66 0x1a34677868d1466)) (q (w 0x25fc2778da704ba 0x3e47354cef9a66 0x38846318e250ff2 0x2b261d48ac9152a) (w 0x10d4673cce71c99 0x25f44a44da782a6 0x33bc564868d0e82 0x25fc27781530da2))) (q (q (w 0x244c6448ce692fb 0x25240fa8ceb0802 0x1b3c3a08ac99772 0x272644c25d02a6) (w 0xe4c1ca828f02d2 0x19c52087170d46 0x228c31288a910ce 0x299c2d885f7074e)) (q (w 0x2d0c06b88270652 0x1f4c1bb85f503ea 0x1a3437a8c89116a 0x54c36883250d12) (w 0x34cc4bf84ef04ba 0x1cfc5c0406792fa 0x1b3c56484c71b4e 0x25fc277825d02a6)))) (q (q (q (w 0x1cfe033897d1a66 0x19c39f8ca71165 0x28cc41540678da2 0x229239fc6cf11c2) (w 0x1b3c47086d11b4e 0x23624bec06709de 0x1cfc46f897d0bee 0x19c47281f509de)) (q (w 0x1743f3473f92fe 0xc6c5b88b6f1d1e 0x38846318e25079a 0x1cfc19488a50a26) (w 0x2294472812d03ea 0x1b244bf806711c2 0x1b4436786cb0d1a 0x382202ec4ef02a6))) (q (q (w 0x7d42d840678ca2 0x189453b89410bea 0x1bd436786891a56 0x29ec488468982a6) (w 0x17d40fa8ceb0802 0x1a244998a771282 0x17438381530d9e 0x1cfe4d48db68d13)) (q (w 0x25f62b384f5008e 0x19b44be80430e7d 0x1bd434485670e52 0x17427781530d92) (w 0x1b345108e4e8cdb 0x271c367883902a6 0x1b3c34689450752 0x275c3578b328d13)))))) (q (q (q (q (q (w 0x25f62b3812d0e7f 0x4a344c1530d12 0x27da4bfc6fd0dfe 0x13bc336805d0d12) (w 0x25f4452466d8da2 0x13bc02e866d11c2 0x1760a986d10d9e 0x2d0c5b780d70bc1)) (q (w 0x23244a083cd0636 0xe6c50b883910f2 0x1b4436586c9074e 0x1b3c40a88e116a6) (w 0x271a277c6f500de 0x1a3427785e19596 0x1782277c6cf02a6 0x1a3427789450752))) (q (q (w 0x2502277c6cf11c2 0x24cc4888e891c9e 0x205427785310a6a 0x54c36786cd00de) (w 0x1c9440244ef80ba 0xe6c368815300de 0x1aec5e787108bc3 0x1b440a985130b52)) (q (w 0x19b61d386c90d96 0x2bcc73785f71199 0x54c3688a6d079a 0x14b433685270736) (w 0x17de277805d0bc2 0x28a45b781571cd5 0x2d5c46683cd0636 0x4b470985f703ea)))) (q (q (q (w 0xe6c0a986cb0d92 0x13bc02e85e10cda 0x22bc74488a882af 0x149c3688157116a) (w 0x1742f0852d0cda 0x3d4590415789de 0x1fe41e68cb714a6 0x318c7128e21152a)) (q (w 0x144c1d485e102ae 0x54c36886cb0d92 0x55c3468b6082af 0x55e35d85a90e0e) (w 0x14b449a8e891225 0x1bc40b89490a4e 0x13bc02e81570e82 0x3a2447241579916))) (q (q (w 0x236429388df199e 0x17403788090a5a 0x238c71d815709de 0x1bd4599415782ae) (w 0x144c39e881c8a27 0x13bc0ab852b1012 0x1760a9806f00ba 0x55e00480131d01)) (q (w 0x27f2277c07b0319 0x144e0358605154e 0x1ad41278e391cc1 0x336c1fb45e18d46) (w 0x17de09685270f1e 0x33ac5c681fb10f5 0x252400184010e5e 0x54c49a8913002a))))) (q (q (q (q (w 0x1d04404466d849e 0x1fec4704689902e 0x21343a0885a8e4b 0xc3018b448ff7) (w 0x17dc33687410fce 0x1adc18e85e114d2 0x3a441b48acd0d46 0x4b43fd8373049e)) (q (w 0x17436786c90e4a 0x178603786890dce 0x37847438dc10d01 0x198c3018d1314e6) (w 0x2d4c42487d30dea 0x54c36886c90bc2 0x19473c45f780ba 0x3a4471e81291cee))) (q (q (w 0x21641b981530d92 0x1bc367881500ba 0x23242898e308cdb 0x54c470866d079a) (w 0x2164127806f102a 0x15a289c6cf00ba 0x3712336c445014a 0x178636885e10bee)) (q (w 0x1cfa2fbc16b01a9 0x216409685670a56 0x54c367806f0ffe 0x322344c5e100ba) (w 0x17843448513049e 0x272289c6c902a6 0x171c35782d914fa 0x180c59980c912d6)))) (q (q (q (w 0x1a2629585670cc6 0x2d4c40288490fa6 0x54c02e85e10a26 0x176368806f0d92) (w 0x1b340a9c74111cd 0x11c739451380ba 0x22dc096856709ea 0x206c4a1852b0da2)) (q (w 0x252c55986c900de 0x11e02e86cd0a26 0x17607981071825 0x114a037c00f1379) (w 0xdb2289c027006a 0xf2637182550792 0xf261e48a510139 0x178607480f50fb5))) (q (q (w 0x1b9e07480f50f8d 0x1cfe07480f50fe9 0x227a3fdc1f50661 0x2aea4beccc318c6) (w 0x6324dec40116b6 0xe7443240818102 0x21824e3ca1d110e 0x219250bc8470752)) (q (w 0x285650a889f0756 0x2f4250ec6e31aa1 0x3e42f04a338c6e 0x29a669485b08bc3) (w 0x98253bc2c7078d 0x2cd43f54a7b85ce 0x2fa253ec03b007e 0x1ce44a74ab3890a))))))) (q (q (q (q (q (q (w 0x5bc61e4abb8e82 0x238c39b88ea9593 0x1af46f34abb9576 0x2bce07a87e49597) (w 0x304a5a1c10d186d 0x249a5a2c0eb01f6 0x3ec3f34b578d7e 0x8943f34b5b81d6)) (q (w 0xb4c12c4b618422 0xaea5b8c36d0726 0x75c1c94b8196e6 0x19145ec4be986da) (w 0xec01f84ec9913 0x330e2178830994f 0x4725f4cbe916e1 0x1cd4474411d8ee2))) (q (q (w 0x336e0868a5c999f 0x2e02673c2d31b51 0x2fbc6564b818c86 0x33ae37d897297df) (w 0x33be71e8e5f06c5 0x34a603281c302b1 0x1112437c3f910dd 0x6f404e4d33885e)) (q (w 0x18407a8d2902b2 0x82410c87c69aa3 0x82410c87e69b4f 0x36de07480149b53) (w 0x37063a3877f047d 0x9e26dbc0f51b6d 0x92c13c4dc594e6 0x354417782151c27)))) (q (q (q (w 0x2092718c00300c2 0xbd404e4e398736 0x393e103827905de 0x39463068a731435) (w 0x395e25b80c509d5 0x2b0a72fcd471425 0x2fa2561c6b71a96 0x1cd444f4be98636)) (q (w 0x398623a840c9a97 0x279a737c0f91055 0x4b40af815d016a 0xe9c4944e738dca) (w 0x105c30384509cef 0x36ee2c88dba9d03 0x13a2742c5490989 0x12b42734e87832e))) (q (q (w 0x3a4607c84dc9d13 0x1b8c2ff8bcd13f9 0x1af474849fd849e 0x273407e83f6979b) (w 0x3ac092815e939b 0xc1418380e69d23 0x17de26085f69d27 0xd0a53dc23914f5)) (q (w 0x1ed25b0c6c316c2 0x21c274ac2250422 0x16ca74bc87d0802 0x4644c24e998816) (w 0x26da74dc34f06a2 0x77c2d949b7862a 0x3a7e0b781869d3b 0x10ca2fbc3230bed))))) (q (q (q (q (w 0xc544ea4e039c06 0x343e07a8d0e9d43 0x1382751c02f084d 0x2d144ea4ea598aa) (w 0xd0a4eac3150df6 0x7dc74c4b45843e 0x3a9e11c8b9a9d33 0x174c4d0842d19bd)) (q (w 0x273a66fc2390bde 0x366c00849cf8df6 0x229a754c32302d6 0xc8c4c54eab8c6e) (w 0x13d609584f49317 0x5d2604c0fb1811 0xe7c4344ead834e 0x3ab41cc4eaf9102))) (q (q (w 0xa5c0044ead8726 0x12f41fc83931c46 0x28b435b86af0976 0x388e31b8d08945b) (w 0x38326e5c2ef1b95 0x383613f85df0092 0x2432642c0dd1909 0x1f9a486c6bf06ea)) (q (w 0x1df64f189d30efa 0x27ba65cc0e51971 0x17cc4de4eb183fa 0x179c5744eb38a22) (w 0xdd4109835495d3 0xcea75ac83906ab 0x7ec6784eb78426 0x3aee0fd87309d73)))) (q (q (q (w 0x1842657ccaf19c1 0xdd43be4ebd8be6 0xc6407583408efb 0x3b061d38eba9d7f) (w 0x137a029c0531309 0x137e20b8a811aba 0x274c6b58b7f0f75 0x3a925bfc37513c6)) (q (w 0x357635787050e06 0xfb447a8aa91015 0x1d6c02d43ed87e2 0xc1418389a50e8e) (w 0x78c60243f18d2e 0x38c0fa804f00aa 0x194438b401b8036 0x23d62ce85be9017))) (q (q (w 0x11b24d2c1a31749 0x34247548a9900fe 0x301637d82af0fe2 0x35ae25884b302c9) (w 0x1c5a752c6fb0e25 0x19445ea464b8c96 0x3b1616385ce9d87 0x306e35f89e31835)) (q (w 0x33925dec2e71779 0xcfa672c31306de 0x32ca763c31306de 0x4043da4ec98c42) (w 0x208442282af01de 0xe1e14283869d97 0x2c0a6e2cd891b89 0x17e41334b03983e)))))) (q (q (q (q (q (w 0x4043fa4c1f80aa 0x190c3434ecd81de 0xc410687f49d9f 0x3b4619e833f17ae) (w 0x27ea769c02f0849 0xdbc43049fb862a 0xf8c0a14ed59172 0x29261088a489daf)) (q (w 0xd9a76cc1b50ec1 0xc4c09289d30d36 0x87c10687b49db7 0x8643d647b5908a) (w 0x1ed63da82130412 0x1efa74ac21b1d29 0x281a76ec8210432 0x3432503c63f153a))) (q (q (w 0x173254ec4af0a02 0x24421f7c3ef07e6 0x308276fc43916d6 0x8243fa4c2181ae) (w 0x3b8e3128a649dc3 0x1ab42d18da31825 0x7541fd4ee58d3e 0x2bce0748af29dcf)) (q (w 0xe0456282a70b65 0x272774c4010b22 0x35663068a731ab2 0x4be097816701a9) (w 0x29cc6ac824b04f5 0x324c58741678c1a 0x422aac8270aaa 0x1c14754cea90e06)))) (q (q (q (w 0x61c04180791426 0x3bb60b58eeb9b16 0x321c587821f0f8a 0x3bb2278c2af09e2) (w 0x8c5ca4c878016 0x351c6e3891e9ddb 0x3bbe02a82649b8f 0x2c3a778c9670311)) (q (w 0x321c3da4ef39d96 0x321e18a8ecb1de6 0x313a765cecd1081 0xe2c0c14c4f8366) (w 0x20fc278887e8307 0x20c75444f1862a 0xcd43f48d8b9b16 0x219c1578555043e))) (q (q (w 0x71c5094ecd904e 0xcd4382816f030e 0xc5415785551d9a 0x1c522aac8670fa6) (w 0x2470a4ecd8ca2 0x140455e4e158022 0x3b660d98ed8957b 0x373a30bc6170b4d)) (q (w 0x1b945494ef38c8e 0x2dc40d288349527 0x2ff40a34b718626 0x3bde3618c149deb) (w 0x2d9c7658aab1b8d 0x3be64208315055e 0x20a2348c6911605 0xe7c4be8eaf06aa))))) (q (q (q (q (w 0x3bee18583509607 0x3bf602181330139 0x25c0948bab12c1 0x3ec0e8846b02ea) (w 0xe4c76d8e3d13f6 0x1afc6b28371124e 0x249e6ff831b0df6 0x3745d5c3070655)) (q (w 0x192e35d864a9dff 0x2832780c06504f1 0x306c7504a0d8b36 0x309e1898c269837) (w 0x3a8a55cc2d31571 0xc5c6f94ea388fe 0x36e631f8db89be7 0x381a6d7c6471b5d))) (q (q (w 0x1b6c68f4e078b52 0x28a636f8a289a3f 0x2922731c6df1cc5 0x3dc5794a498d86) (w 0x2d460238b5095e7 0x53a477c04711dd 0x1b7c6ab414f863a 0x135636084d49aaf)) (q (w 0x368a4dbc6bf136d 0xdc47484da386ea 0x2bb636a8aec9d23 0x2aca528c31b14a1) (w 0x1b5454e4ab3807e 0x3b6e1b88eda953b 0x2c2a097c31f025d 0x1b740644f03808e)))) (q (q (q (w 0x1be18e806e8193 0x393a733c3731ccd 0x17ac7534e4f801a 0x35460018d508bd7) (w 0x2626d5c2af1b55 0x1b1402e40999afe 0x332e2ff8cca80bb 0x15c2344c6dd0d11)) (q (w 0xc6b045718dbe 0x275635f89d49ac3 0x137a1f9c3f318e1 0x1af464144df8d82) (w 0xf2618d83c898e3 0x3b92641cd7f1b89 0xc741ee4d7f8d4e 0x371636c8e9a87bb))) (q (q (w 0xfc200dc0390035 0x17a477440398072 0x11ee23d871487e3 0x31a22f4c6bb1a85) (w 0x1b8c0374c69862a 0x350e36f8e6680df 0x2622f5c6d70bd5 0x1b8c66540998636)) (q (w 0x2c0e1d58b029997 0x26f24f4c5f313d1 0xdd46bf49bd8a1e 0x15562aa88269aff) (w 0x283266fc6d719bd 0x102426945ff8bfe 0x283670588248813 0x226a733c9e30f7d)))))))))) (q (q (q (q (q (q (w 0x243274dc6bb0d7e 0x333419d4ea7862a 0xc643da833a999b 0x243648680f706ea) (w 0x304a2fbc1310bed 0x3a12772c0090026 0x14a421c40d381a6 0xdbc65983629d0b)) (q (w 0xdbc5254ee999ca 0xc4065846c9497 0xcf419f89e31c7a 0x359435f836f1dd2) (w 0x3ba637d83150726 0x169e31081db0b4d 0x38f409880311825 0x1b9419e833f13c6))) (q (q (w 0x35d2310c36f1496 0x726bac36f0dc6 0x93c1b6401d836a 0x18ac2d74f058dc6) (w 0xfc01e85d09e0f 0x3b8610c8ee0807f 0x3c2607d82250681 0x3c2e08380f30f81)) (q (w 0x1f92029c04d00a5 0x1d3c08e4f0d863a 0x3c3e01a83f4823b 0x3c4621180fd09b5) (w 0x3732725c0fd1c95 0x3c41fa4dcd8b3a 0x3342789c4d91c3a 0x33f45774f159c3a)))) (q (q (q (w 0x3c5e324868699fb 0x137278cc1030319 0xeac4334f139e26 0x33f608b8cfc9e37) (w 0x16f278ec70518a9 0x1e8c24b4f1f8c82 0x60c5da44978ebe 0x20c778418380f2)) (q (w 0x1e8e1898ddc8ebf 0x15326eec3151345 0x2bba778c4fd136a 0x1545de4f218612) (w 0x2fa45288136977b 0x328a791c6af097a 0x2e40368027004a 0x9620b845508a2))) (q (q (w 0x21fc1578ea90f89 0x3ba40948174804f 0x3b6c4f180fb11ae 0x1afc7508d65124e) (w 0x2e61b88e3d1bfe 0x32220bace9d0681 0x1c546e488d79ba2 0x37244114927904a)) (q (w 0x374438a864717a2 0x37fe2008d269947 0x38f600580030f81 0x346a74ec60d0d09) (w 0x154462f4ea18426 0x16bc23b84cc98bf 0x20a476e89fa9db7 0x3a9c07b8ccc93f7))))) (q (q (q (q (w 0xdd44e989e313f6 0x2f9443249fb8d7e 0x2e540f38a8a999b 0x7e41984a8b9302) (w 0x25ca753c0e5172b 0xabc3e24edd8df2 0x3c9e15788669e4b 0x3b4a66bccd70b7d)) (q (w 0xeac5224ed388fe 0x271a757ceaf148b 0x77c4f74f2997ca 0x20c03c8e5e9e57) (w 0x134a72fc18b030e 0x17cc2008dd90e16 0x2c0778eea9e5b 0x1c0c6cd4eeb862a))) (q (q (w 0x16cc0f285ae9b37 0x37620f2cc5f07e6 0x21c426985f30e16 0x772269c87d1d2e) (w 0x1a40604dd9848a 0x3cbe35f8ea49d2f 0x77c0fd8a071199 0x221c5f2822f10d2)) (q (w 0x3cce1f985b29e63 0x3be645c8ef91101 0x9f2776ceed045d 0x28f279ac041008a) (w 0x220c43d88790e02 0x3ce62ad880c9e6f 0x32ca204c0e10811 0x76c35c4f3b8c3e)))) (q (q (q (w 0x1cac1c984c5165a 0x3cf63808dc9196a 0x62406581010f75 0x365415780831b56) (w 0x1c0c38288831086 0x8941a14dab8e02 0x2aaa79fc6c30202 0x2aae4598d3f1926)) (q (w 0x28f43e381010319 0x2aac5b78a5300f2 0x5a44ce8393052e 0xc546e48cb5072a) (w 0x31640c64c939b56 0x2dbc52980791926 0x3cdc4ce82971556 0xe546e48cb502d2))) (q (q (w 0x2aae18a8dab0726 0x1b7c7318f3b0e55 0x316618a839310ce 0x324e08083391825) (w 0x259c0018a3d0f8d 0x13940d28c589b57 0x316618a83951e6e 0xc545b789671555)) (q (w 0x2d160808b449557 0x4c4b384ef0139 0xcfa14ec299053a 0x151c4e044ef86f6) (w 0x3a5e5398e969383 0x1cb4395856b1c81 0x121467189209c83 0x1abc51c8dde9e6f)))))) (q (q (q (q (q (w 0x1d3251cc5670d4a 0x199c4b34ddf92ce 0x183a7a0c5c70b12 0x9546f086830c82) (w 0x14e42c68967059e 0x2dcc6f24f43893a 0x12747a04de58c92 0x198c0218a389e83)) (q (w 0x28e62b385c71e82 0x15ac3908b730d05 0x3a86750837a9e8b 0x3d1e5d78e970a71) (w 0x28f4720896700f6 0x1cac333872d0ad6 0x11042184f49893a 0x22220c5d50b9e))) (q (q (w 0x66c74345d59b92 0x3c141be8a289d0f 0x139453e4f058636 0x121c79b4f4b8a0a) (w 0xa7e14f874a9e6f 0x3c5e25082f91e2d 0x3d3637a870111a1 0x225c7a7c6bf1c59)) (q (w 0x3d4e3a088989ea3 0x385a7aacc4317b1 0x28f44a64f578ada 0x1d0439e89450762) (w 0x322c51c88409eb3 0x1bfc37e891f0762 0x1cf44a28f590e7a 0x3d760f882609eb7)))) (q (q (q (w 0x379a772c0111dc9 0x3d8639c8f5f8d7e 0x3d4a258c4b1099d 0xec439c8613147a) (w 0x26ea7b1cf5b1ec2 0x35547048f658c8a 0x3d6c7b18f509ecf 0x3d6e5a28cb69ea3)) (q (w 0xec426388411e7a 0x234418a8f4d09ca 0x3d027b1c73d0766 0x13a465480130ab6) (w 0x37243fc83431d96 0x3b2c2774ca9862a 0x32a4277c1d11dc2 0x4ec74783930fba))) (q (q (w 0x1b3c28284af0762 0x234418a8f4d022e 0x22e47b186db0766 0x322c39e88410e7a) (w 0x3d8e79c872c9953 0x22e41d98f4d1795 0x2f2e39e8ca90d36 0x9640ec800f1b09)) (q (w 0x3a5c61b810d06da 0x247c03d8baf0a72 0x35542ad865f0cc6 0x71c254872d0e56) (w 0x131c7208091011e 0x76636f87f909ca 0xc4c1d8813b1916 0x1cf4420873d1796))))) (q (q (q (w 0x3da62fa82609953 0x254c1738f6b83e2 0x3d0c6f28ad71102 0x3b541b782311542) (w 0xd1c3fc836706da 0x1c842b58cdb0626 0x13942638f410ab6 0x1ab436f86cf0ff2)) (q (w 0x1bf437f891f0e02 0xec409d8c8b0e43 0x32a439e8bcb0a0a 0x255a56bc73d1082) (w 0x1cac32a86631736 0xdb476a82310bea 0x1b3c1d8810d06ce 0x2f2c18986df068e))) (w 0x2b5c36189530d3a 0xb9b8e7a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1338767792904755849467804898082820),(4,128657491853445),(8,128657491853459),(9,128657491853475),(10,1008895386771816544),(13,14623232151585051086842252609250861065),(14,12961433463249764844314475610322968585),(18,574473397201542202150809305240),(19,569518312055557765267955957804),(28,137488699468181013729531797458985488031748),(31,531481937547378695),(35,974901),(41,1582208708279871308746537518120969),(43,9740061028098951421956),(44,1582206226354241226135316910358532),(45,9740205152083120300036),(46,619044376439724661944037318790),(49,8449545644995675234437),(51,76473302901278407562469462),(54,756688309946753156),(55,8523359633541422145688),(56,900812294115631236),(57,900812294652502148),(64,923325895078477957),(69,14942214005766452543494),(76,74355837817346209709605008),(77,32439150157860),(78,95668115996806),(82,3837319124235667931153),(91,76775423635187974798934142),(92,9334908288042853114009),(93,105015240040582),(100,9408879932815281823910),(105,117661972979867),(115,207993875130454222513822023684),(142,1338772741642229448518014897012740),(143,10256777031044749778962),(144,10256777044239291965458),(145,66195256380948201331654803),(151,7748456757111532191891),(154,819742003801809042),(155,963857191877664914),(156,963870386419851410),(167,8523251546599267180693),(169,15435874401),(170,70124191552762045392953493),(171,1053962173263577112),(179,60755311661705892692476038),(185,120409074008211),(186,4949363559935925648426429181608004),(193,3874403277071281158368234816307345),(200,3136275277845490769940),(202,4501271293853754974231),(210,117658147291287),(219,3579064689608527872017),(236,23295492579179193056209597270894573167254193234005),(242,11419141317886702109080378855371554576453769150468),(257,11419197076555677939049360733958707010131013451780),(275,1026919682631073957),(279,382838957232390169),(287,10846928735012546469922),(288,10847144907794660253730),(289,2068969203979851894350259825983492),(299,819750800968704162),(300,1035923583082487970),(301,1035927981531652258),(334,4564081959202345858818721358971014),(335,4787163711482079226626354621587589),(343,102815948365981),(354,4353900032388126613551),(365,1148539963522277543),(374,14905257468874591666192),(389,14499438109751106387972),(391,4501537034272000925731),(392,4501537032622934810643),(413,101167217803412),(418,463904850171019305),(422,34088551759894),(426,815246651652546713),(433,855785096552431766),(437,128657491853468),(451,6309335946452026146842),(454,56523702268096275570393232),(456,104466155389082),(459,14794640053176776130566),(465,562982392571510820),(477,531457195314110505),(478,531457195313979417),(483,2555776747748960717202868393869318),(484,619039842008679410905312788614),(492,139650796044470),(493,222849155601905810708910620676),(494,5152341174138024520562768411394211),(495,391847256133115929),(501,89070240825411),(502,954846689792385077),(503,531485236149411907),(504,20272816273998723486654241563543486509),(505,250093812170447533423001124868),(506,887298196832829572),(507,109412279795844),(508,950348591616016516),(509,1022406185653944452),(511,2150185509078721673959301611405318),(514,3837377684774920298501),(516,3394597273064177868805),(518,207996898847158477818741964804),(519,15052993565896005427204),(520,11953940565911115702276),(530,954875284611965060),(531,1026932878649892996),(532,1026937276696404100),(533,1026937276964839556),(536,179226167279687),(537,179227241021511),(539,14362935495),(540,15436677319),(541,15436792007),(544,807172572984494191654444777481),(550,9002970490153102532756),(551,74357535088955371766227094),(558,269902968788186869195566759980),(559,55529297059885),(560,923326993851793540),(563,3837377660033761067016),(564,4353679326865300561939),(565,986377388634980484),(566,1058434982672908420),(568,128657491853447),(573,16980254925),(581,1008921229187940496),(582,74357719596934553090203814),(583,572013781484757033),(584,3726571092053426774041),(586,31435650374687562141933576),(587,237708971168674583382570696710),(597,1139511872942612643),(600,414381199403425812),(609,1067482317055287474),(610,981902380739747986),(612,3837377677628765667349),(617,4624884617636717334580915389956116),(618,8560320693827207323812),(621,118761551593620),(623,571997517122971441599870042246),(625,382835107532316680),(631,41875631225833025765080444058373079164),(632,9003047038701041139756),(634,8191327264457341788313),(637,1044961020786090153),(649,8560226109437932511365),(654,3578997148809330630676),(674,74357940935343790536409266),(682,604182748148534446607990964268),(687,12913288357932669026334),(696,9408965495708496035974),(697,1008928926708973726),(698,1144037465621479582),(699,1144036915530088606),(701,29319956425911907836411924),(723,126459139874987),(730,65289853238757500960653348),(736,1062977070777794724),(739,140203706269886),(746,70729687574824625701625989),(750,1071984270166769830),(752,729669461565677652),(756,140204712960173),(757,495452590638030889),(763,7932942225441276723347),(767,1139537714687090857),(776,499958389490360388),(777,16980598910),(779,1067479570826682530),(782,75566940623008305008754866),(784,619043772050642366070988882089),(788,481942341511651369),(792,2028404381750012634529708617285636),(805,139105000005837),(807,1067479020399337635),(812,1648378493627318318),(813,1648386740300103726),(821,9408965512754416304303),(822,5354813653491273922465216791248900),(836,77077544409622788701364358),(840,20605528933519751054452821094467911700),(883,7895936133009253769302),(884,75566940623002805772632227),(906,2072812),(908,382835108740366361),(912,1563334043400489550772095651142393011299790878098342977601),(914,15034138710),(919,1148522920622030982),(920,32989040255012),(927,9297888682611179692156),(929,74356870862036485904154771),(930,14352044320389790793794),(931,14499438098204019703812),(932,1148555358832754760),(933,8707655931444088512657),(934,123709957603473),(935,14794586003383372529668),(936,14794766178158820032578),(937,14610172612439680614406),(938,15089733908562725355524),(939,15089787958356128956422),(942,7932955736791659724953),(943,68009641302114565449007238),(944,14462598659850004201478),(945,3186987),(946,2555776748051376657561661292544006),(947,14499618272979467206722),(948,1049448671051579432),(949,797232802361991302),(950,14124386227962115924295612256487645190),(951,3252503),(953,71032730632416633300484259),(955,237708063957665923211175526406),(958,1098977826223366208),(961,3252551),(963,463904850439495721),(966,7969822190145161560087),(967,968391031162069145),(970,89070240825423),(972,486445941139071012),(973,900808995714924616),(974,14610298737421724516418),(975,3837138964855463813125),(976,15053020595190753755202),(977,8449568153097066619037),(979,307041169819187842248950251586),(982,774708206148550700),(986,815242252061605928),(987,13540261456164526620678),(989,1144003375592931454),(990,1026909785281298532),(991,89070912028804),(992,729666712316706840),(994,1035916984536039526),(995,963859390498111574),(1002,837758600931737658),(1005,954852191243370580),(1006,126456052408487),(1010,810737003167514676),(1011,89070240825408),(1012,819744202422255670),(1018,1134996176338190460),(1021,454896551270359060),(1029,1139548161054449837),(1030,423386199433338905),(1047,139104596000812),(1050,1126004372998103194),(1063,65893098789592479042961548),(1066,1053962173263708200),(1070,1026913077574344741),(1079,73752334039132293219532932),(1082,8707655931444424056965),(1094,7859155246946811166852),(1097,463904850170945558),(1107,1053962173800874068),(1110,1053962173263822902),(1119,7379512873936181411912),(1122,1053962173263855674),(1131,1139541012483833908),(1134,3837386664484639416328),(1143,34088551882774),(1145,1026913084486623269),(1146,9003074086690508021924),(1147,117111143162004),(1149,125908511531209),(1151,8707894651364685938852),(1152,815240603533221972),(1153,135802438246554),(1155,62870636635070970534658181),(1156,140200283398314),(1158,76471236573174637114261544),(1167,1135035763589218428),(1171,9334908288042651762740),(1172,270245117720600596),(1174,74355727132375418844422291),(1176,9261373532570748764310),(1185,15436791927),(1198,1031443076219551945),(1199,4058752127206357917737),(1200,52594619603403980974112900),(1201,8523224525002375504008),(1202,7859114700806403817619),(1203,1013405584475791494),(1204,13422796872),(1205,1071984269763879057),(1206,2150158270771006118228631549427716),(1207,16980590839),(1208,71335257271255916770336908),(1209,16980590821),(1210,32989308690452),(1211,32989040254996),(1212,9076798003793328914582),(1213,32989308690468),(1214,1135009372758876221),(1215,140204578537635),(1216,14647012050793696116740),(1217,9408740302525538148403),(1218,1582191373794258791636246970105860),(1219,3984965149814423920681),(1220,486445391383207977),(1221,75566940623001157109244051),(1222,16913072200),(1223,8560118005452541993105),(1224,1044961022799421613),(1225,887257510808535060),(1226,1143998427992055934),(1227,138552692867137),(1228,454896551270432813),(1229,563005482315694125),(1230,1126004372998037667),(1231,270245118056177705),(1232,4058752127205888016406),(1233,959366238378950813),(1234,8080619763021674438813),(1235,126457260343401),(1236,1013405584475758726),(1237,9002853382267797348521),(1238,9076798002144061595846),(1239,117661167190105),(1240,35667370430758769427669033),(1241,9224371956382669725855),(1242,100065961246871),(1243,9335160511064274591925),(1244,9076770979996407218326),(1245,140204713083116),(1246,31435797989182994966454308),(1247,144294679174493007316924108101138809782288),(1248,122606016749714),(1249,134702322122836),(1250,833265447134036008),(1251,837768498280669245),(1252,954858789118541908),(1253,833258850064269364),(1254,4320650957624447180485462869581960),(1255,139103590375597),(1256,97318120980524),(1257,1098979476296114323),(1258,626472015716219764208684966022),(1259,9408839395470833500310),(1260,391859901389021204),(1261,47834460618772),(1262,1098998720098902164),(1263,139105000128685),(1264,125906430894243),(1265,1098979476296245411),(1266,4706083584322330994628697533776004),(1267,74355727132375418508853392),(1268,486444290798067748),(1269,30240126828564),(1270,574469467638996418572978274436),(1271,56631627382820),(1272,9076626847213192241302),(1273,16980467885),(1274,6899911046514794012822),(1275,138550679445558),(1276,1148555360443621566),(1277,9334867745748587855912),(1278,69823915515782244624121992),(1279,1139548161054449861),(1280,9408668240540568117398),(1281,1139538263033618601),(1282,139105000128621),(1283,139103590228132),(1284,1098979476296278179),(1285,1139531116543770772),(1286,102266662256701),(1287,1098977826491883668),(1288,70126146975197199200444552),(1289,75564763609927145485369478),(1290,1135006073687121981),(1291,9297969753445880012840),(1292,609123930057148854766536884358),(1293,8560118009301034098824),(1294,1040432681274597526),(1295,1026906483860209700),(1296,123708548292761),(1297,16980590805),(1298,16980418724),(1299,6899911046515867852950),(1300,1148520721666203798),(1301,1022374296796299300),(1302,534854480056560543610554261638),(1303,17046929473),(1304,138001259675772),(1305,139104127500332),(1306,56523849801496671216459831),(1307,5571448186699267104838),(1308,77078282279385739499651229),(1309,1143949493952536631),(1310,1148555359034204350),(1311,270245117116358661),(1312,1148522920890466438),(1313,73752924434039987816964244),(1314,1135009365041324077),(1315,1126002723462176941),(1316,1062977070777671843),(1317,64986773391292577327947926),(1318,8560320691627378450601),(1319,8707908163813708046537),(1320,1126002723462045853),(1321,75564763632451740893315206),(1322,83021651206199),(1323,1148545462288375977),(1324,3247009800328629886996),(1325,3726625148993857298457),(1326,4353854988144777797654),(1327,562982392571396116),(1328,9003078578194030895252),(1329,4353854987594887520281),(1330,59380540940324),(1331,35738087759908),(1332,32644834507258870574161956),(1333,77078245412911491317088390),(1334,140204712976574),(1335,77078097843478997297979561),(1336,1099007517265797316),(1337,97318121750662),(1338,9408965512754617917659),(1339,2555776747748960717199020103172102),(1340,1108014716520554694),(1341,31435871632023758079074340),(1342,963835197349601287),(1343,8560320698775009304709),(1344,1040457422299799716),(1345,1004400035360940166),(1346,9003042551046480740557),(1347,1148548761762881719),(1348,604184865318429923084078465157),(1349,982962172559663828681745285124),(1350,3800358072196287201288),(1351,3800484172986323378212),(1352,100063477383175),(1353,7932928714643804045465),(1354,1135007165749575733),(1355,32439150157865),(1356,9335110950025413558412),(1357,680091924392255508),(1358,463922444504834121),(1359,328785314464317460),(1360,128655344099495),(1361,8707786537483153735837),(1362,9076653869361651851427),(1363,90714071851061),(1364,3247009808025748152345),(1365,23295191437441773230418498786958255328323487318060),(1366,73753182900152593737392292),(1367,65893320078455522309865618),(1368,7932955738440927092889),(1369,3763460089245669244944),(1370,3246955742287815188500),(1371,3136275277845557878804),(1372,100067035119783),(1373,2080992),(1374,454911396825079828),(1375,31435797948646748888268820),(1376,752158315597078564),(1377,7969961814379738636420),(1378,486445391383535689),(1379,414379550068875332),(1380,9335119957223594483776),(1381,16980287614),(1382,968375087236694163),(1383,463906499706937385),(1384,1099008066954502308),(1385,68916593515856473413271593),(1386,1031423832416952468),(1387,5172638444462128899472061939310617),(1388,50583374045204),(1389,531460494117494822),(1390,9334975835989278490781),(1391,8707786535833684967581),(1392,1004422576154566802),(1393,454899300452180009),(1394,73752334255331457840357426),(1395,73752334255331457840406581),(1396,531485236082286662),(1397,454896551673110573),(1398,463926292795432998),(1399,391847256133091353),(1400,74356833941526190025367704),(1401,729669461565677620),(1402,752158315597078536),(1403,3394597273063037247508),(1404,414377898519330841),(1405,68723436593172),(1406,454893802491289620),(1407,1582191373794443236556237485244420),(1408,562980193548214308),(1409,76169189585709516013969469),(1410,255045572327589054522597621764),(1411,1013427027637207188),(1412,1112523262876360900),(1413,531454996156563478),(1414,35738087759892),(1415,1098981125563646100),(1416,1067482319874031792),(1417,1144052852273422389),(1418,73752740097214086483476628),(1419,16980566221),(1420,2072787),(1421,1148545463832297670),(1422,5571448183400665071686),(1423,14351864145614343290884),(1424,779209057466744977),(1425,905324691513983121),(1426,134705677983913),(1427,842261101785809043),(1428,837755296960454709),(1429,531454995149824019),(1430,131403183644834),(1431,999868390804242486),(1432,140203236565190),(1433,1148555359436939479),(1434,4353827965997123420182),(1435,270246217769132073),(1436,139654956302436),(1437,5571448186699267104850),(1438,55617339931263982684496008),(1439,17046675520),(1440,9076798002144061104275),(1441,83019436843093),(1442,9002826357370961240197),(1443,50583374045252),(1444,454896551404675113),(1445,1148547111555825837),(1446,1148544912062808209),(1447,130855642439825),(1448,34088551882790),(1449,14362787959),(1450,463904850171043881),(1451,1139511323186634900),(1452,1044961020786090148),(1453,815240603264786496),(1454,382838957366747161),(1455,1126035709280870570),(1456,8449424035157996879936),(1457,140204243247294),(1458,1058450378587521197),(1459,1058450378587562157),(1460,65289410679062857581273236),(1461,8191327264457341984921),(1462,1148547661311639727),(1463,855784546460819582),(1464,340323245347292954234041078001098510581912),(1465,97318390186118),(1466,54429986775078),(1467,123709958054089),(1468,140202833797321),(1469,139654889193537),(1470,3984965149811403948052),(1471,9372044967270675587198),(1472,8449387998665067561094),(1473,8449410519962276364451),(1474,382838957232504857),(1475,9408965512754617630815),(1476,1058471818326024355),(1477,3837386668332527419400),(1478,6789181034780523896965),(1479,1112518865702125732),(1480,4353823444802960932889),(1481,119988322837214792702394374),(1482,270245117720428549),(1483,8781695141208057897161),(1484,1148541614534877344),(1485,5172638425418079243637600536436759),(1486,986391134744920196),(1487,75566940582470409327886514),(1488,67103352950441143751065734),(1489,1144024266716463193),(1490,999919527893885085),(1491,8043699254927503499411),(1492,262469585527588075253608267780),(1493,32988905766931),(1494,1062977070509195409),(1495,123709554950289),(1496,37887541377321827859103476480848560132),(1497,138003206545556),(1498,6494033130150792765585),(1499,117659959255191),(1500,1026943871617933408),(1501,486445391383273517),(1502,3726571101399275610137),(1503,604184865318429938479321612420),(1504,837755296960454701),(1505,3837170490052855488520),(1506,3394597273063909392389),(1507,19607695129203419520865495694713159684),(1508,1148555360443285599),(1509,5172638425723778695445309731364889),(1510,9335025395928627650713),(1511,139104126533676),(1512,1139541013557887020),(1513,65893320173032214063456396),(1514,128657491853376),(1515,1098979476296147091),(1516,1053962173263806516),(1517,139104596951092),(1518,414379549934166035),(1519,1139541013557887076),(1520,119792354467904463218360025467838519214084),(1521,2072685),(1522,2072749),(1523,463926291654434857),(1524,619044377066954497796020174998),(1525,123314344747336099095494722),(1526,463926292661215268),(1527,4990042272649342409390900605296790),(1528,609131183648982553635815882901),(1529,680091923922452488),(1530,334878394236491395816100643687565768204296),(1531,8744225120831488237609),(1532,486445391383273513),(1533,486445941138989091),(1534,9076653868811559428119),(1535,8227779330014840504342),(1536,40878588658345829868817308748528033828),(1537,436899197540278292),(1538,5132004292755456750469421982785632),(1539,382841706414252057),(1540,828761848849571973),(1541,427891998285537300),(1542,3505277726508231893012),(1543,48384216424468),(1544,396363501956341780),(1545,619044377583409274917980520580),(1546,9002826351872799080596),(1547,4353900032386247475235),(1548,3837251552646923583513),(1549,76471458001670711253639192),(1550,468400752277372933),(1551,328789163828871193),(1552,368943612318593516847716016210),(1553,584378428746742609997659922589),(1554,3246919713490326421521),(1555,99517815881782),(1556,3984965149811403989012),(1557,118479416146543790589607942),(1558,382838957635182617),(1559,16980590773),(1560,139104126992484),(1561,139103724937412),(1562,123709957939360),(1563,51682885672982),(1564,40877614981350714021149356041733726306),(1565,123709957972128),(1566,139104127500352),(1567,139105067180132),(1568,139105066909760),(1569,2072781),(1570,468400752277348360),(1571,1135041808419487844),(1572,1010196249772833259991398309908),(1573,8634058123378244501636),(1574,9003074083389556687011),(1575,119686534126683053747281926),(1576,65965048824849939653355528919397318662),(1577,1182062011797446725844367808645153241495027716),(1578,1053968221517553861),(1579,31435318297265438485454873),(1580,347129556488346380332420158463572630224940),(1581,116561655046169),(1582,31435318265738591692202009),(1583,562999987106652228),(1584,3246847647099859902472),(1585,138550947848245),(1586,75566645439072129009442989),(1587,31435797948646747076198405),(1588,1031427131354554541),(1589,1148557009711120606),(1590,2109588495269298967992738181750792),(1591,17047715966),(1592,76473782489601626668155080),(1593,815240603533221967),(1594,140204243247326),(1595,292185285143085369019565654038),(1596,486447590608248900),(1597,499956736397221924),(1598,4501537032622934736915),(1599,584363618040370749687284850837),(1600,6715430086732814680212),(1601,609122116668419432823647404168),(1602,396363501016621075),(1603,604171263131833127852596101160),(1604,9335119983066211582004),(1605,16913268801),(1606,61661563200969705971122308),(1607,1062977070777917636),(1608,7822194152572205834281),(1609,41543364799133644335867085042306138246),(1610,1044961019779457187),(1611,32644834507276465109377092),(1612,4612154448320548675625),(1613,5172633493304110454576081011466310),(1614,1022435876964696212),(1615,1148555359705088183),(1616,77078097811945552831226054),(1617,1139515171880189996),(1618,1764762774112797123438590556241924),(1619,531476438982516743),(1621,74356833937021490886369432),(1622,9076622342513851834518),(1623,604183655912945438888224719048),(1624,73752887684684622807531720),(1625,128654404575399),(1626,1126004372997906579),(1627,623997344674162589130818617468),(1628,454910295165779973),(1629,1062962225491771532),(1630,212947450041573385342862540804),(1631,2109625640120602663034315274764292),(1632,1148555360443162791),(1633,900805694293991495),(1634,160627567726412864958653021312499385942020),(1635,16980418686),(1636,1098997070629855380),(1637,69823915515782244624154758),(1638,139100300935212),(1639,16912474176),(1640,65289853518020814125973636),(1641,11990680904179520684036),(1642,35667370430758769427931209),(1643,604186074354943536047022768328),(1644,205521622862499596563317391364),(1646,33249297426088779860983830),(1647,67103352950386161659338793),(1648,1098997070764351684),(1649,4353854988144777797702),(1650,1139511323186798761),(1651,126455314186407),(1652,10256632915856673923093),(1653,16980418747),(1654,3984965149812410720297),(1655,57430765657765662059315344),(1656,3984965149811873849380),(1657,106179065827373837923690248959914928029700),(1658,973056536625205464232729034756),(1659,7971204877374129493704384326991878),(1660,9002984002601855918237),(1661,3800421139085892444185),(1662,35666558697440188184322073),(1663,3800421132487614578713),(1664,14462814860124271362078),(1665,35667112131297494144983062),(1666,270245118056128547),(1667,1071986469189820585),(1668,1053965472738410592),(1669,37782916774056632907235388),(1670,35667112131297494145056841),(1671,729669461565677632),(1672,12483272762),(1673,140204511649951),(1674,1148555359906701527),(1675,725127920196173844),(1676,16980443365),(1677,923333042709495965),(1678,7342335617775384059989),(1679,1148547113099509926),(1680,129208120172745),(1681,999917328065290387),(1682,982954919004746136508650536964),(1683,3837377668281373466660),(1684,55616823408919120069165201),(1685,139105000063189),(1686,7969822189595405746312),(1687,8523220017553987543176),(1688,65288746528717261757423752),(1689,31435871735624143573909512),(1690,64382716314359581811826824),(1691,32644834507274265884655636),(1692,37782916828106973113589796),(1693,563005483657895981),(1694,1058442681066487971),(1695,631420150498008126055739801686),(1696,9408938480160462266546),(1697,9408663734191557648528),(1698,3984960646214796615725),(1699,138002401026172),(1700,8560118005452542083217),(1701,138550545735732),(1702,32644834507258870574120980),(1703,7969822190145161576581),(1704,55617007930405251917725829),(1705,1108014716453175462),(1706,1148553160010981566),(1707,9408938480159858057399),(1708,60755311621173496046141574),(1709,70125113957525223174865049),(1710,9261364529219650412692),(1711,1148555360443285679),(1712,534847829968333896031388483717),(1713,100617327509568),(1714,1139515171880214682),(1715,1026920231715643492),(1716,631424986976067842369496899746),(1717,1270061829732941851),(1718,1044949476518174896),(1719,70126146975193350909526149),(1720,8449514110450958409861),(1721,982944340424173133789904551940),(1722,8523220020303370723478),(1723,70124486732196270763475077),(1724,8560118007651766509701),(1725,8560118009301034123397),(1726,9408668240540568248489),(1727,571996911368631905544590999686),(1728,7785341243557791547526),(1729,5903665253400882323589),(1730,5071211541165059919798140304507026),(1731,1148553160883134647),(1732,9076626847213796245663),(1733,8043622684385975894163),(1734,129208119943341),(1735,9076640358562769789097),(1736,57430765657770610398552216),(1737,1040457421293019305),(1738,1144042962843959422),(1739,3800421132487614603289),(1740,941344691298836612),(1741,1058448728716058778),(1742,900812295256481924),(1743,4381530368342877960579801465110664),(1744,73751264213560905203613829),(1745,9002826357370692771973),(1746,74659729681894429093560452),(1747,7896021708000048857174),(1748,815244452360765504),(1749,42374213525175554441464264761443237974),(1750,986391133268639884),(1751,130306759041148),(1752,1148547662922252463),(1753,463901001746030614),(1754,9297974259800998035580),(1755,8264871014483444801632),(1756,130307497607292),(1757,563006585048506409),(1758,9371972910221762240575),(1759,139105000128747),(1760,1338772745269375909803418336673796),(1761,16980336821),(1762,14456936645536870513363243336462368772),(1763,623992509487406483174860234876),(1764,986392784549593245),(1765,6899870508621260685452),(1766,1099007517265797284),(1767,139104597409979),(1768,2072811),(1769,9003042531802678059156),(1770,454896551270391828),(1771,986391133470040204),(1772,68310876637340193592213667),(1773,486444290798067732),(1774,959369537115160733),(1775,8302034727954623373446),(1776,130857454641328),(1777,1031441424669900933),(1779,16980541566),(1780,31435797948646747076239365),(1781,70428378556213192811683972),(1782,1098981125765111956),(1783,7527046287531403542660),(1784,38387195193896963911598121),(1785,959366238043398301),(1786,1139541012483776675),(1787,118761551593493),(1788,1098978926540333209),(1789,9002835366219819065508),(1790,16980287675),(1791,31435797935129352399659044),(1792,887268507200036900),(1793,252561531298705554139634515972),(1794,1031443076219478164),(1795,130307496837164),(1796,1053962173935091798),(1797,102265050865717),(1798,2743307479841811935775876164741025327001182276),(1799,1013396237754441868),(1800,1148547662855545033),(1801,55617340003333672759754888),(1802,1053962173263970376),(1803,999919528229429405),(1804,1026915284315185189),(1805,8302034750498034753696),(1806,1098997070630109317),(1807,8302034750497564655761),(1808,138548934582325),(1809,9335119977568653639776),(1810,138550008324149),(1811,1135024766056366199),(1812,126456051982400),(1813,1148544911861424294),(1814,17114833140),(1815,9408974522701309378684),(1816,455617249196601954610082660485),(1817,9408947490659057287334),(1818,75565759788164616591442071),(1819,3246910701343672049672),(1820,810733699196231739),(1821,16912228416),(1822,89070643503128),(1823,292763116193030185),(1824,77078245480478680806457478),(1825,1108004270019068039),(1826,140203706007647),(1827,2064481),(1828,2064608),(1829,972894630990520453),(1830,1148544913740734662),(1831,55616971036922052972101768),(1832,60755311598652198971572358),(1833,1148557008704413910),(1834,140195182403647),(1835,4353827965996116385811),(1836,604185469892033728732838142116),(1837,17114833125),(1838,17114833109),(1839,463043378274985673127877460092),(1840,269896318663066720822047588356),(1841,1148520721598955670),(1842,619044377030187124733630783666),(1843,73751264213555956528857220),(1844,77078097856988695796269234),(1845,631405944069898464147633504390),(1846,9408970009756571443397),(1847,117108257235008),(1848,130857723297937),(1849,65289927187904619238072468),(1850,631423777496863933121885970598),(1851,292763115857453076),(1852,69822255308815611099938950),(1853,64986810298292073116410007),(1854,1053967671761666148),(1855,4381532844222661455497714086346886),(1856,8449581680390435315910),(1857,8523156962210663760006),(1858,1035951623917723847),(1859,4353827965996922036255),(1860,7785057475544413298758),(1861,584378427566128470182600130700),(1862,8707894651364685750405),(1863,1148522371134759059),(1864,7969817698090406273160),(1865,207993875831552096154192756740),(1866,1031423831544315944),(1867,515043811100873989199422914694),(1868,3837377684775725506565),(1869,139104663404596),(1870,1071971074013790377),(1871,986391133470040212),(1872,61964274370311667332653208),(1873,125357748953229),(1874,16980541627),(1875,382838957232463877),(1876,8043699253277296402579),(1877,9335119974269716103252),(1878,75565907348601459046580370),(1879,1135009372222005309),(1880,463926291520135173),(1881,3726679202636424093732),(1882,7896021710199340605526),(1883,828761848849703060),(1884,3984965149811873849389),(1885,454896551404675117),(1886,499958389288804420),(1887,9002839869818506780819),(1888,454899300183744557),(1889,9335119983066211524672),(1890,35667370430758769427734575),(1891,1098978926540431508),(1892,124806113878183),(1893,1135006622772535420),(1894,16980222125),(1895,1044961021591421101),(1896,623995531064045219454630731900),(1897,116561655931021),(1898,9297992278594801811496),(1899,26598766392011737392136212),(1900,118477608307068424572575750),(1901,257522057164262568514707628100),(1902,16980418779),(1903,569519521424157798756376035400),(1904,9297974257601974780028),(1905,130299040931876),(1906,619044377583661507287331520646),(1907,1022407834921386116),(1908,76471568695647052710092950),(1909,6899897530218219520147),(1910,8052327083312797301768992659283974),(1911,3837251556495415623705),(1912,5071211534515709643987649065042072),(1913,139104597008557),(1914,4989943235028163053393220659781640),(1915,8449424029661512532116),(1916,623979210676160876504135680044),(1917,973056536625236998775969464324),(1918,968374536876777616),(1919,46733271146515),(1920,55617081717386495296479377),(1921,30240126844950),(1922,631419242512231706790735315094),(1923,4612154448320548937796),(1924,73752924434039987816833157),(1925,7859128216003466666008),(1926,6752319077326712242228),(1927,887299847174111366),(1928,1031443076219084933),(1929,73752444949314402407129222),(1930,73752444949314403682238598),(1931,127557107556497),(1932,959354692097376389),(1933,6715389530690023825462),(1934,9261319493223376789691),(1935,9003056068993060806852),(1936,391847256401567769),(1937,334876068696045345795347230581107285270680),(1938,69520134489333801914761318),(1939,6899902028320287932460),(1940,1139512972386246717),(1941,90716622331972),(1942,37782658501623552391225364),(1943,16980074677),(1944,626453881570603520961316077593),(1945,17282012691426659095524608977703845892),(1946,1044931881915940999),(1947,963835197349601359),(1948,1004350551364132889),(1949,131403183644839),(1950,42374132442586116284623371880206008477),(1951,1031423832416821381),(1952,77077323035177609155813510),(1954,631425288838601393495839449222),(1955,306289691378117733730153720072612625875078),(1956,347129557624255410950292149388181404582022),(1957,531472590489985031),(1958,140204577882170),(1959,17114833077),(1960,1148465188342063156),(1961,123157382438964),(1962,1139539363216392244),(1963,1148538315932655773),(1964,9408974522142694055999),(1965,41875753073797932961670711216295878780),(1966,3837377657285250457638),(1967,16980025470),(1968,16980025409),(1969,631424986975923670550732791833),(1970,140204713083085),(1971,5172640920948995331899334766084182),(1972,454889953395261476),(1973,454889953663721510)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2481207,get4 s2481207 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2481207 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b3c396855b14b9 0xec456b869d1736 0x227c5e586df0a0a 0x3b9256bcf510e7a) (w 0x3d944564b9b88e2 0x18dc4dd4bcb8cbe 0x1d0441d4ca9915a 0x3a94351892699b7)) (q (w 0xec45e48c36924f 0x2b5c08b87390c26 0x1a6c7524bc99ea2 0x3d841d988871792) (w 0x18546444bc995ae 0x2f62644c6130e1e 0x35543e7865f1e92 0x379636f84c70e56))) (q (q (w 0x37941be8b4306cd 0x1cac6aa8c890d46 0x1b7c309872d0ab6 0x1ce41d8813b104a) (w 0x2b5c7b08bc9110a 0x2b5c7b08f531ea2 0x2d0e18a8f5a95af 0x355a5e4c3b31171)) (q (w 0x694069836d1d92 0x1b7c1c983951686 0x7c477c4b438626 0xb4c2fa826112ce) (w 0xd9c1b68ed50462 0x1fe41c98395034a 0x19545c342d39172 0x232c1d988b2970f)))) (q (q (q (w 0x127c17a89069913 0x371c04e8861093f 0x5a46d5807f0036 0x27ac2718297051e) (w 0xe54747899d196e 0xcac1f18e250726 0x24ac3fc80e30762 0xc041db83b50a32)) (q (w 0x22e41d988d115ae 0x3b5c5ae4dab8e7a 0x21826f2c51901c6 0x371c0ef801b1a36) (w 0xe4c14b89eb09c6 0x25340dc832b1c4a 0x24ac07183b11b56 0xc041db83b50a32))) (q (q (w 0x379408b83b311a2 0x6e39e88b915ae 0xcaa271ca3d1915 0x22e4180801b1c42) (w 0x6e56b80e30e7a 0x4347a4837d06cd 0x156c32f84e9123e 0x322c396872b1aaa)) (q (w 0x131c09d8f59095e 0x2b5c02383250762 0x6c36f85190ff2 0x6e39e88410e7a) (w 0x379408b84e31289 0x1cf456b83b11172 0xc6c4be832a9b57 0xc9400d82ff1b56))))) (q (q (q (q (w 0x3d3200dcad701c6 0x2b5c39e801b180e 0x2dcc250829e8037 0xa3c04e8dc91b5e) (w 0xa7e1ca81690726 0x2ec26d5cb5d15ad 0x1184325809f002e 0x5a40b58d09013a)) (q (w 0xa5c147829302de 0x192e3f88393072a 0x1a8c4058f571809 0x21ec4f5864b03be) (w 0x43c6d583a71076 0x32241da83b71bca 0x28f456b80e31166 0xec439c801b0c26))) (q (q (w 0x9bc13686868c97 0x2ec61b3836d06fa 0x4345d886a30e25 0x342432284a10286) (w 0x1cac2b8856d0cbe 0x38c192813b0e5a 0x28f43f886dd15ae 0xec439c801b0c26)) (q (w 0xcb2250c7410c96 0x27404f8aff03d6 0x28d41c98169051e 0x192e18083b50762) (w 0x398c5f4826d10e9 0x1fc618d8f0506ce 0x12743518a9b1761 0x197c7048f670c8a)))) (q (q (q (w 0x1b7c392872b1aaa 0xec409d8b5d1162 0x184c56b80e3064a 0x1c9625087390036) (w 0x382404e89a51bad 0x2bfc6e5880b013e 0x216435186b71532 0x2bf432581df03d6)) (q (w 0x23e449083b513d6 0x250403f80170006 0x32d415787c7139e 0x372403343b58762) (w 0x1b7c18d8b670fe2 0x50c08683b51162 0x23241578cb50f8e 0xe9c1cd883910f2))) (q (q (w 0xec409d84a10e4a 0x2b5c07183250e7a 0x19e39c801b0c26 0x5142208a6d1295) (w 0x1d543b887970242 0x8c16582c70e9e 0xc1c55483c7045e 0x1a5c1808303060a)) (q (w 0x1fbc491832b0d2a 0x2b5c071804711fa 0xf8c0dc81b50366 0x6c39c851900ce) (w 0x3b3465941218762 0x187c0d28e0906da 0x35543958393072a 0xbfc18186df1192)))))) (q (q (q (q (q (w 0x28f45ae832b1162 0x146403383e30242 0x2b5c07183b10276 0x19e39c801b0c26) (w 0xd9c1b6826f06f9 0x173c6038a768243 0x1aec45a85e70b22 0x390432a8bcb013e)) (q (w 0x1ce4309872b1aaa 0x11c2578e871e96 0x1f4c4558ad70a0a 0x6c1d88a6d116e) (w 0x179c75c88668367 0x26ec45a86250c8e 0x1a6c58b8ca91dba 0x22cc53688b70366))) (q (q (w 0x6ce00d8ad70762 0x9be3238f3b1211 0x34221dacbad1c81 0x9bc5d883b508f6) (w 0xc6c090872b0cbe 0xdf4731826d0dbe 0x151c1ca426f9452 0x1cb418d8b6f04de)) (q (w 0x2bac462426f8dbe 0x2eb43228bd117be 0x484720837d04da 0xc945b7836706da) (w 0xbfc5c2426d8dbe 0xf1e60388ca876b 0x1cac32f83b504da 0x156c274810d04de)))) (q (q (q (w 0x11c28286df0e5a 0x1ce41928613095e 0x158c1e3426d8276 0xc9409d826f04da) (w 0x1cb42ad84e9021a 0x141439c86130dbe 0x6cc136c4af008e 0x2b5c1d88b5d0e82)) (q (w 0x219a1dac0670036 0x2b5c1d3801b17ca 0x3ca418d8ca2878f 0xe9c0a18117078e) (w 0x6c19283b1076a 0x2b5c07180670a0a 0xcac18081b2876b 0x6e456b80e300ce))) (q (q (w 0x9ba0d9c3b507c6 0xdf479881b90276 0x150461b810d06ce 0x304477687a50ab2) (w 0xc0c57b83ed14b2 0x6cc36f832b05fe 0x3d2c1da81b907c6 0x4ec03384af0a0a)) (q (w 0xc9439e83b1098e 0x184c56b80e3008e 0xdaa00dc7390036 0x376c48d40678c8a) (w 0x189431f895516ee 0x256c3228637016e 0x2de39c873d0036 0x6ce39e8f5f12b5))))) (q (q (q (q (w 0xed600d81b98e72 0x256c1e3c6130e21 0xf8e39c801b0e7a 0x2de4a780e3016d) (w 0x251c1f187390036 0x6c39c83b51142 0x301c46943b58e82 0x6c38a895a87c7)) (q (w 0x2da1f6c7390e7a 0xfb439c801b0e82 0x1cf44ad86bf1142 0x251c1da801b0e72) (w 0x256a05bc01b0e72 0x1ce439e801b1bce 0x2dc08b8de4876b 0x1cf44ad86bf1142))) (q (q (w 0x32ca220c01b0e72 0x6946ca836d0ca2 0x37241ca83930986 0xec409d884307c6) (w 0x139434d86a30c26 0x228422088bb016e 0x6c4ad83b50d7e 0x6e1f687390e7a)) (q (w 0x2de271873d1289 0x377a1dac73d1081 0x251452083e38ace 0x1cf464587f91082) (w 0x2f5c3f443ed879e 0x2da220c2af168a 0x344446843ed87da 0x34447a643ed87da)))) (q (q (q (w 0x15321f6c3ed0e02 0x2ec34144a1897e 0x38ba261cc3b093a 0x1b7451e8d551472) (w 0x30ec250891e8ab3 0x197c1eb8967034e 0x1b743fc872905ba 0x255a250c5590ace)) (q (w 0x2ef443083f10192 0x246416c888112a6 0x2ddc4b386490c82 0x1c8c48f8c3b0986) (w 0x128437586ff0dfa 0xc2464585670ab2 0x1fe442088b9128a 0xfb41bf801b0e7a))) (q (q (w 0xc542aa844087db 0x161a1f8c867104e 0x25aa220cc350a72 0x12a47a344c38c1a) (w 0x5ec0bf8299013a 0xcf41a1837b1d96 0xe4c65a816909de 0xc5442087f9072a)) (q (w 0x259c5ff874c89df 0x28c427783cf1482 0x21043fc84af098e 0x2342277c4e51c4e) (w 0x322c277861f9e42 0x141439e88b9022e 0x6c39c813b07da 0x12743248f4487db))))))) (q (q (q (q (q (q (w 0x118c03d8bd289df 0xc4c1098dfa80f7 0x2f5c770833c8c97 0x1cba375ced510c2) (w 0x159c2ac83d31bbe 0x762391cc8b0ff2 0x30d2390c3130e42 0x30448f80730ac6)) (q (w 0x22045a280791696 0x12a412e82df05ce 0x198c53a8db880e7 0x24644ab89531c22) (w 0x1c962fc85ef0bea 0x347c652823712ad 0x99c4ec83570046 0x10b45fa8265188a))) (q (q (w 0x139c48f8141027a 0x1b7c2ad856317fe 0x27c25789051256 0x1b3c28c87f90e5e) (w 0x6c392874d07d2 0x1cbc39189450dbe 0x1c963fc83d312ce 0x1cc39286ff1c5d)) (q (w 0xf34397896700f6 0x4ec39083d507a6 0x1c8c4a285190ff2 0x322c18983470dd6) (w 0x1ce1f6873d1082 0xfb632086070cfd 0x259a375c3cd06c9 0x3bc5938e8f079e)))) (q (q (q (w 0x1fb41578b450f8e 0x377c5204721862a 0x1ca439686670e47 0x6642af47258e02) (w 0x1fc60b58eea8f4b 0x22c202dc09f00b5 0x2d74413480b96ba 0x22ee2ad8a9c9163)) (q (w 0x269625185671c35 0x276644f8b5d1171 0xf340ec85591289 0xbfc1818f4d11a2) (w 0x1566034845283b3 0x276409d81d91709 0x1cf44208c8b113e 0x1ce39c8de700e6))) (q (q (w 0x33f20ecc1a107ad 0x15b477849d98db2 0xc0c4514a35897e 0xf7c49f4a398602) (w 0x3cc46638e1894b3 0xc9439c822f180e 0x1bc4379869094ef 0x2a6674284f68d23)) (q (w 0x113e27e844f0871 0x390254cca9909f9 0xfa254dc6df0e5e 0x296444c4aa985be) (w 0x1fe439148b39166 0x199c39e88410942 0x1a742b38d15147a 0x1afc64580730d7e))))) (q (q (q (q (w 0x1d342b8472380e6 0x159c41e87f312ce 0x16223a6cd150cce 0x2a6c2548841038e) (w 0x1a7464587f90ace 0x1cc35f873d0e46 0x1a8434d8a988e47 0x209254ccb3314b3)) (q (w 0x1aec45a4ad79bbe 0x301c46848b59172 0x2bac35d874c95d7 0x1a6c39688b5079a) (w 0x22c23a6c5670d3a 0x22c6333809d1bbe 0x8bc0a281ff0071 0x179c1f787fb170a))) (q (q (w 0x2bde07180470a32 0xf3457b8c07119d 0x2b5c477874d1162 0x434021809d013e) (w 0x296432a86670356 0x159c5998d150e5a 0x1cc34e869b0036 0x3d4a3a6c73d0e46)) (q (w 0x357a391c74d0e46 0x21ea458c09d1482 0x252411781fb17ca 0x1cc39e894d0d76) (w 0x1c8e39187410e9a 0x311413282371949 0x13a45fe85ce846f 0x156c32a869b0d46)))) (q (q (q (w 0x1a7434d872d0e56 0x225c35f89448e9b 0x3a6c623889e95af 0x156c68b844095ef) (w 0x1464263813b14c6 0x16c0a34b17822e 0x1d6c4688ed91482 0x3bec67d8309047a)) (q (w 0x6c577834d1126 0x241449587f70a32 0x1ca202dc1170ff2 0x16c4ab866317fe) (w 0x45c7b18b1701c2 0x12bc5a985191172 0x249c790888680b7 0x2c8c52049278036))) (q (q (w 0x8c4423888f110e 0xd344498cfb0612 0x2c5e08b87cf15de 0x22743318bff18d5) (w 0x221408b8927162e 0x4ec02d86bf06f2 0x146434e869b0036 0x16e56b84af16a6)) (q (w 0x249e39180730e7a 0x22cc58bc6bf1915 0x249a459c7410036 0x1cc39188b31016) (w 0x8c459188489017 0x164445485cf0ff6 0x195445b8abd0bce 0x1a6c3958a6d1c82)))))) (q (q (q (q (q (w 0xc941bc80e30d3a 0x1f4c45c88b50276 0x6c493880b07be 0x2d4c03988b30e7a) (w 0xf446ac48a98e46 0x77c42488b7879e 0x1fec55e8a391306 0xde40718b85045e)) (q (w 0x1cf445a813b064a 0x249c40583df0fa6 0x6c03987231166 0x1cf456b47d39152) (w 0x2bda405c72300e6 0x8da454c0730e7a 0xb1443083e90282 0x2ffc3938ca50986))) (q (q (w 0x1a444b3830f0882 0x246454d809f1082 0x131c09d87f911a2 0x1cf43a0869d0036) (w 0xf341e987231e6e 0x1f4c25785910e9a 0x276c2058abd181e 0x1b3c03985190bce)) (q (w 0x3294624830e9167 0xfa408a82c50eae 0x1644257801b0286 0x8dc42348b5981e) (w 0x1c9c52e84c30282 0x6c41f384410ab6 0x221c54d809f116a 0x22cc35f87cf111e)))) (q (q (q (w 0x303c4ed8abd0816 0x3cdc34e84c70276 0x1d341e6872314fa 0x146445485e70b22) (w 0x1cc40586cf095e 0x7344f743e78fa6 0x1d9c32d84070b9e 0xc3c3dc86f10de6)) (q (w 0x45465287570ec2 0x16442f386cf095e 0x1fe44b38440861f 0xc3c16283e88f73) (w 0x1ee45ff830f827a 0x23444208a9b013e 0x131c09d89050ff2 0x1cf434e801b0e72))) (q (q (w 0xf4c3918a7d1e6e 0x179c2c8874d079a 0x1cc36784af0a32 0x29723dcc0e10fa6) (w 0x27c220855b061e 0x221c4128a9b12ce 0x1ee435f87cf1116 0xf4c1e683e701c2)) (q (w 0x16443a68f3714fa 0x1ce4263813b0bce 0x1c8c039869d0036 0x1b3c25787d30a32) (w 0x2272187c8a91016 0x24621f3c9570d7e 0x338c55e842d1c9a 0x156c367869f0d7e))))) (q (q (q (q (w 0x1a6c34e86630e52 0x10b4726888e8e9b 0x1a7c3a68ce3157a 0x198c394855b0d9e) (w 0x22023a6c69b0d3a 0x29ac6d78919177a 0x35d455488610d06 0x12a45ff810d027a)) (q (w 0x1a8c35f87f91536 0xf4c39485630d9e 0x1a6c34e86630e56 0x14e468e8e4c8f73) (w 0x209454d8967175e 0xf4c3a687b90f9e 0x198c394872b0ab6 0x4ec39e830f07ce))) (q (q (w 0x1a6c34f801b098e 0x146439180730d3a 0x202c36784af0fa6 0x2c5c44c430f9152) (w 0xc3e3a08073061e 0x16242c384a50a71 0xf345f9826e87cf 0x1fec0ff88c90072)) (q (w 0x4ec5c2822f180e 0x38c19285190e72 0x1f4c54d809f11f2 0x1d0449f87ed0d3a) (w 0x251435d8941061e 0xe639180730e7a 0x36e42ad8b3b1761 0x1a8c09d8d550e5a)))) (q (q (q (w 0x12bc02385190d36 0xc9426386c70072 0x1fe454d84a9061e 0x1cc34e87d30e7a) (w 0x9bc1e68aea84df 0x9be39e830f0fa6 0xe4187874104d9 0x301c46647238fa6)) (q (w 0x9bc35d8723079a 0x9be18787d300e6 0x9bc4a486bb1299 0x9be39e874100e6) (w 0x1f4a391c1fb045d 0x1b1c01c874104da 0xc94263826f0b52 0x29da01cc073061e))) (q (q (w 0x131c2d486c717ca 0x9bc01c83cd064a 0xe603987d3061e 0x234a039c7390366) (w 0x256c19583031d4a 0x1cc45080e30e7a 0x2dea039c7390072 0x220a0d9c0390e72)) (q (w 0x1aec4aa8be50e46 0x1cc0d986bf1142 0xda01cc7390072 0x211202fc05f042a) (w 0x1d7a039c821190e 0x5ac65a8ea9079e 0xf3c1f141b38e02 0x346c3d6426d9482)))))))) (q (q (q (q (q (q (q (w 0x1fe423883ab0f6a 0x31d40058003001a 0x9742b38e170e4a 0xc3e1d587ac84df) (w 0x2c001800d0ff2 0x259c5d78a4087c7 0x1c8e79e83cf07c6 0x9f439486750b05)) (q (w 0x298c02080450ab6 0xbdc2aa8b531926 0x26ac3908b0f0fe2 0xa94157864b0426) (w 0x9bc18a84c70e46 0x34c35c45558072 0x1c9439384c281a7 0xc5479e83e31482))) (q (q (w 0x3cd464944c384de 0x26ac58787f105ee 0x183426182af0426 0x4ec13785550a72) (w 0x9be18a8039098e 0x130e4a283ab10f1 0xfc61f883ab1171 0xf3c1c982d70e65)) (q (w 0xc3e1878eca85af 0x1b74481817b0881 0x29044b383e68883 0x156c36e8441079e) (w 0x131c09d83e794c6 0x1b7426183e30d92 0xeac3da44418072 0x29022aac25d1dc2)))) (q (q (q (w 0x32d40c58187015e 0x11041a1855502d6 0x1b7c1f8831507c6 0x8f400e44418072) (w 0x50c0a28c0d13b6 0x45c531834d19f6 0x1c842788c7301ae 0xa941578213161e)) (q (w 0x110412e85190036 0x1b7436f86db07e2 0x7601c826f0d92 0xe41f1826d1479) (w 0x37240ed8d8484df 0x34c1cc44418726 0xdec19e81d103aa 0x304c1378441079a))) (q (q (w 0x131c09d810101de 0x34e01c83e3062a 0xeac39985671685 0x31646e4829d165a) (w 0xd1c1e6890914a2 0x15e418a833f06f6 0x131c09d80d307c6 0xcfa069c0390e72)) (q (w 0x130c1bd83f107ce 0x34c36486dd0dbe 0xe4263813b07c6 0x1c2c3cc40d3862a) (w 0x309466c8bc7099e 0x35c0ef85f518ce 0xcfc19e86d10fe6 0x398c1bd83f118d2))))) (q (q (q (q (w 0x6c09d8043008a 0xa9403983150a32 0x45c44940438072 0x1b6c70488ad09e2) (w 0x118423686dd0dbe 0x1fd4021846b1826 0x1fc403983eb0f2a 0x34c15282af168a)) (q (w 0x7618a801b003a 0x61a021cf1b1171 0x322a039c18b015e 0x1cf444f401d803a) (w 0x356200ec01d01a7 0xe4c1ca829902d2 0xf8c1d584d3116e 0x75628c80d70072))) (q (q (w 0x13f439985d714b1 0x16c350869b0ace 0x5a44da809d1a92 0xe4c1ca81d70532) (w 0xe40ea83e30276 0x2a62137c01d0d46 0x4d402d83e78ace 0x4ec0ea826f07a2)) (q (w 0x138a0eac01d0d46 0x7439e805b04da 0x4040ea830e80b7 0x155400e86c30672) (w 0xeac3fa41d58072 0x2034261426f8f5a 0xc3e01c855b0ace 0xfae52080750319)))) (q (q (q (w 0x1a6c3518d690725 0x259c13783eb07e3 0xf8c351869b05ae 0xe4c6e4829c84df) (w 0xa7412481dc87d7 0x1a8c34f8e1714b2 0x7741c580728883 0x130c08b834d0462)) (q (w 0x23c09a83eb0882 0x15540ea826f071a 0x259c34f801b0276 0x1a6c021830f05ae) (w 0xe41f1801d0d46 0xe645968728826b 0xc3c09a800f02d6 0x7434d86a30086))) (q (q (w 0x159c1f840438072 0x294465a8aa5026e 0x10c1b78a29079a 0x10e00e869b0276) (w 0x34fc55e8d590f35 0xa5c14782af08c2 0x75668d8470826b 0x37240b48297026a)) (q (w 0x35c10988350726 0x1fc41578d670202 0x4d417a8bb484df 0x4d6157846b013a) (w 0x10402282f704f1 0x9bc1e783d1026a 0x35c19c81011ace 0x1fc415786c30d46)))))) (q (q (q (q (q (w 0x75402d40418426 0x1a8c1c98dc9052e 0x4d600e80430426 0x2744b382f50305) (w 0x60c39e87f88307 0x10409a83cf07a2 0x1060218213003a 0x294409b84e51555)) (q (w 0xdbc5148d7d079a 0xa943f88041068e 0x1a8c39c813b0086 0x1cb2020c579003a) (w 0xf8c02d40438d36 0xb9c169405b8072 0xeac2b3886112a6 0xd1c1e68c590086))) (q (q (w 0xe439c813b00b6 0x74361869b0d46 0x3b2a021c0410af2 0x1cf46da405b8e7a) (w 0xabc09d805b1902 0x27e45b8405b8fe2 0xf34157813b0ace 0x10c02d83cd0e5a)) (q (w 0x322c00e869b0082 0x1062b18ba4803b 0x251200ec01d01a5 0x2da021c3df147a) (w 0x6c021405b87be 0x7401c8a950752 0x60c0d9810a8087 0x77c2b38e17171a)))) (q (q (q (w 0x2d444f589450462 0xf3c192813b07be 0x10c3fc8a4107a2 0x131c09d8a9506f2) (w 0x389407183250036 0x10e01c801d0752 0x259c0048079093d 0x2d9c5298dc9196e)) (q (w 0x10c18d83cd148e 0x741d487f91c4a 0x16a021cc8b0072 0x251202dc01d0036) (w 0x2a5402d826d07be 0xe41d487f90036 0x2a7c48c405b803a 0x4340d285671c3e))) (q (q (w 0x294c514839512ce 0x16c18d83cd148e 0xea43fc8e2501c6 0x10c1be8039142e) (w 0x322c00e83250276 0x2bbc2508944803b 0x234445c83090036 0x10e645801d0e7a)) (q (w 0x154c2a784cb1e65 0x247c2b1858880b7 0xbe4254807b1696 0x322c54d808f038e) (w 0x3abc021873d0ff2 0x7601c801d12fa 0x43408b83e71071 0x7600e83b48087))))) (q (q (q (q (w 0x3a8203dc2771491 0x2de4208ed10276 0x2a841b680d10315 0xadc6da833505aa) (w 0x4d60418aa312e2 0xf5464584ef1e81 0x1a94324813516e6 0x1bf448f87f90e02)) (q (w 0x1a743588ed10dfe 0x1cf448f8841016e 0x1bfc37e897d1d5e 0x74358869d0e02) (w 0x1ce47af801d8072 0x28cc1d38bd8816f 0x1c540208dd10c8a 0x21ec1d388988083))) (q (q (w 0x2f9471686a10082 0x7401c80b70e82 0x4d6797801c8083 0x209209bc04119b5) (w 0x6ce4118183874e 0x209c666804311dd 0x1ce4309801b13be 0x10409a81b30306)) (q (w 0x6e09b801d0072 0x10e4108ce51045 0xe5431081a51dd1 0x3c5a09bc6bf0636) (w 0x2745d380d10242 0x1cb42a381a91382 0xc6c1e683950dbe 0x4ec02081b3148e)))) (q (q (q (w 0xc6c01c83cd16de 0x1ce400e86130036 0x3394425401b826a 0x3ca401c404190d2) (w 0x6e05b801b003a 0x6e200ec36f1d6d 0x7fc69240b78036 0x220c5f28b1281a3)) (q (w 0x6c01c88a1074e 0x328200dc0b70e72 0x73431840398a46 0x486105827a816f) (w 0x3c7a09ac24f1c55 0x183452641b998aa 0x9b62918b9883ab 0xc6c1e68e351451))) (q (q (w 0xc7c3a1426f8e02 0xade31d88f484f7 0x1ad418f8a7f08d5 0xb5e320868685a7) (w 0x10e42548e830191 0x9b45bc8583033e 0x275c36e8e430072 0x32629185670972)) (q (w 0x196a0cfc3b315dd 0x33e2136c4890f6e 0xc3e25c85230d8a 0x38da19aced50681) (w 0x7d413341938326 0x10bc2f685d084cf 0x72455d43798d9e 0xed60cc88ee871b))))))) (q (q (q (q (q (q (w 0x14ea1f1c6090505 0xf9e189834106e2 0x1bfc21385bb0d71 0x1bfc2a643eb88c6) (w 0x4143628ec687e3 0x24c09783f48883 0xd44b38b1488db 0xdc408286c50006)) (q (w 0x1b1458a449f87a6 0x1f62250c371020a 0x132e3fc84c38e7a 0xf4c25089671cba) (w 0x2ec74582288943 0x62c0bc800b001e 0x109c231846508fa 0x41424f84a11d46))) (q (q (w 0xf541e983cd0882 0x37cc5a283f68453 0x8941fb44418d8a 0xcd224fca810422) (w 0xc4c1a381df03e2 0xc4c1b78da0866b 0x21ac1d288bc8943 0x3b9a1d2ceaf11d2)) (q (w 0x355c65a8b6f006a 0x1c6c1e687011bba 0x41436284e10626 0x134e01a8342899f) (w 0x3264118858f0bc5 0x239c331843704c6 0x18b446c80551312 0x2c1a271c1f10bea)))) (q (q (q (w 0x17d40f884e31c02 0x239442688090c5a 0x38444ab44e391d2 0xff42db89ef0c4a) (w 0xb9c60f8919160e 0x218440e85f5066a 0x1b14271873d12a6 0xdc41b786df020a)) (q (w 0x220219ace49061e 0x13be43584e38e7a 0x8a40c34335866a 0x304c0498b6f02f2) (w 0x1c6c35784bd0976 0x1b7c18981050d8a 0x27416d836c89e3 0x71c114857f0016))) (q (q (w 0x62c0c681a502f2 0x33e41f58ea308da 0x41436284f109c2 0xc3c1b886df0626) (w 0x1ef44f787c482f3 0x2e6c22080451a3e 0x2ecc25e84bb1826 0x104c29783fd19f2)) (q (w 0x77c10f8179160e 0x1b1419a8df31346 0x392436f8313020a 0xf240168e0e808b) (w 0x3c8c14e81a510de 0x29446e484cf16de 0x37741c98395196a 0xc3c02283cd0e02))))) (q (q (q (q (w 0x414362871b1c92 0xdc41b786df0626 0x5e610883f8808b 0x32d42678f3f16de) (w 0x1c6c1e687011bba 0xc4c79f41a58626 0x1b1435784bd1826 0xf9a114c6df0626)) (q (w 0x25941f881310ac6 0xfd462a83eb02da 0x137473484170846 0x414362822909c2) (w 0x11426586df0626 0x255c39e88e68263 0xa7602a8d328453 0x1cf440488e111b2))) (q (q (w 0x1cf442642db935e 0xa7448c42db85b6 0xb6c430881d128a 0x10dc68f89af0452) (w 0x31342f283fd082e 0x2e7c30d84b91492 0xd5c0ee82a10dfa 0x1b7c18986c507a6)) (q (w 0x1e8c0d2837106de 0x11409882110b3e 0x39a473686b8834b 0x190447f429d89c2) (w 0x12ec3578c551736 0x41418986df053a 0x1abc64f42db8d8a 0x8440d2829d05b6)))) (q (q (q (w 0x1b1402281310b3e 0x11636f8313020a 0x11602286c51c59 0xcfa098c22502f1) (w 0x4143628313008a 0x5e61268e74808b 0x239443581f11099 0xb6e6cf815e834b)) (q (w 0x26f2187c6031635 0x2afc06e80e500b6 0xcd6200850f0be6 0xcfe36f860314dd) (w 0x1cac3588a3706d9 0x182476743c98dbe 0xfae1238e4e87cf 0x30dc27381191c05))) (q (q (w 0x30f208cc503095e 0x110638a87130df2 0x11b6231846f0ca5 0x20aa267c52319c1) (w 0x83c3f344f1820a 0xc47108e2501e2 0x1c5a287c4f11112 0x382c37d8399055a)) (q (w 0x32c06680f11c42 0x222401882070fce 0x1be46fa40cd89e2 0x22f2156c7150e26) (w 0x143c181863f1b9e 0x35c0ef8331065a 0x22f2287c4f11112 0x3c4415454f94be)))))) (q (q (q (q (q (w 0x1b6c71945538fce 0xcc22ddc6030aab 0x2b241cc45d79c4a 0xe8445e86fb0e2e) (w 0x74c08485d70662 0x21ac116800f03a2 0x143c01880d703be 0x42673784f11112)) (q (w 0x77c08480cd0661 0x336278888901ae 0x42671082af18c5 0x23a406b82af0a9d) (w 0x89c11584411056 0x143c01881df019a 0x175a066c4f11112 0x35c2a981df040e))) (q (q (w 0x1af427888890062 0x42419841d1819a 0x1af40e882270456 0x35c0ef80cd0d82) (w 0x33627888890062 0x1cba084c6f51575 0x74636f83651646 0x74e189836f1485)) (q (w 0x2c02113c6ff14e9 0x1b7c375422b83da 0x13c62f98cf08883 0xca406b86950b69) (w 0x129c342450f8662 0x154e3818f1c8a9f 0x276466e8e5509d9 0x17c477745b5822e)))) (q (q (q (w 0x186e0708bc48baf 0x10cc0278cf70f25 0x8e411a819b1566 0x20341a98aef0466) (w 0x10ce08b84af09d6 0x188645e8c6312f5 0x340a325c63d1d85 0x198c6c3465b8ab6)) (q (w 0x1b2637686988ceb 0x13845308009084d 0x1bae35786f90dee 0x2134473898911c9) (w 0x192e325886a8e07 0x19aa390c3a71ba9 0x104c625466b8dfa 0x1a6c58447238832))) (q (q (w 0x1bf430e872a8e4b 0x397c03f8b9c8c3b 0x3c1a3a1c16f0316 0x12dc25a8ba907fe) (w 0x130409384f887ff 0xbc23f842a824f 0x1d7e2a38ae08e9b 0x1e3c4f889cd02bd)) (q (w 0x149c1b986e5025a 0x166c55647a380d6 0x1ac302827e8f6b 0x1fc0b587e68f6f) (w 0x1ee6157818d030e 0x8bc57c870b16f9 0x18b467847bd81c6 0xabc68787b88f8b))))) (q (q (q (q (w 0x2eaa3dccc631c4a 0x1b046ae40d981b2 0x1fb63038a4e8fa7 0x1b342f6842f0b69) (w 0x139c0888e028b6b 0x1904004411189d2 0xc0c1d147f18c6a 0x1fee03f8f188747)) (q (w 0x350a013c16f004d 0xdcc092831f1a52 0x91c7808d429017 0xd9a41ac373063a) (w 0xc4c007812517de 0x1894700484b86e2 0x239c39c89589153 0x22ce39e8956915b))) (q (q (w 0x22b438d8f5f0451 0x22d60758b3c915b 0xe4c09b8ce71b21 0xc4c05c86fb1aca) (w 0x128c2978e808173 0xf1e39c83c6826f 0x27a245bc3b106a1 0x3ec1a148f58c5a)) (q (w 0x2426180899a9207 0x2542493c45f12a1 0x1c5249fc87f03f6 0x37c5ca49578c7e) (w 0x12e429384dc92b3 0x486123812092cf 0x3a924b8c0611add 0x2f9443f497b8d46)))) (q (q (q (w 0x3a407a8f2492fb 0x346068879c9337 0x206c4d5c01b11cd 0x281c49f49b59272) (w 0x227453381df17ca 0x3a94467493f915a 0x26d435e893f137b 0x24fe47388b311ce)) (q (w 0x22b444e8a971379 0x8a442f86bd12fa 0x26ac49c4229927e 0x2df2114c81b0452) (w 0x217e2fa881b97c6 0x14640718f2d14b5 0xbc61788db0927f 0x233c4be863f124d))) (q (q (w 0x184a4d5c8ad113a 0x1aec1e349b58e72 0x2274467897d124e 0x27a2467c9ab115a) (w 0x28844a8891703f6 0x252c456889d0c7e 0x1c54312822902a6 0x233a44ec939107e)) (q (w 0x9a44ec89d1bfa 0x6340c3808300fe 0x54c4a581c51336 0x227441f887f0452) (w 0x9e47388b3119e 0xa8a0a9c5f514d1 0x310c23842298026 0x203408b857a8547))))))))) (q (q (q (q (q (q (q (q (w 0x20fe48087be8af7 0x2e2a43fc6dd1469 0x28c131489d80aa 0x154425848ad84c2) (w 0x1fe474f82a28963 0x2aba151c7d90e7a 0x22ce005809308c6 0x89e36d8663044d)) (q (w 0xa8c04688b31919 0x2f943fc42a38006 0xa8c459c7d90e7a 0x1fe44f98c8c8547) (w 0xc15184650986 0x2b2c3fc42a3811a 0x6c39c873d1392 0x2c0e28e3d0fce))) (q (q (w 0x24c046800d0006 0x28843f04093812a 0x1f3c3f981fb13d2 0x18943ed810b0d76) (w 0x1c546fe8ea5185e 0x2c26187f90df6 0x24c151800d0006 0x27a43f040958f96)) (q (w 0x1f3c3ed8c3503f6 0x6246178a230ebe 0x11c404287f30df2 0x2c6e886450c7e) (w 0x24c046800d0006 0x1c5431280950f96 0x19fa046c8b30996 0x7ec4f540938c6a)))) (q (q (q (w 0x1d043ec409581c6 0xc005808d002a 0x2c00687bf001a 0x17ec01340038006) (w 0x364b180268017 0x10ea00ac5c90871 0x166c013408d8b92 0x10e62d080268547)) (q (w 0x9a21dc663004d 0x177c01344718bb2 0x132e2ed80268987 0x9a2cdc5dd004d) (w 0x172412d45a18bc6 0x9662e4825884b7 0x9a2ecc5c90fb9 0x17f401345db8c02))) (q (q (w 0x177e37180268bbb 0x9a2f1c5c90c1d 0x180c01345fb8c0a 0x180637080268bfb) (w 0x9a301c6db004d 0x168c013424f849e 0x181632e80268b47 0x9a307c669004d)) (q (w 0x10d4013465d8cca 0x94e1298026886b 0x9a124c249004d 0x954013424d849a) (w 0x198e540802684ab 0x269a332cb1b004d 0x2c9401346698b92 0x1b8660080268db7))))) (q (q (q (q (w 0x9a371cb31004d 0x30cc01347cb9a26 0x1f6653680268f9f 0x9a3eecad1004d) (w 0x2e5c01347e19a42 0x1fe66a980268fe7 0x339a459cd8d004d 0x53c01348cf8b92)) (q (w 0x12362468026829f 0x38a2473cccb004d 0x2ccc01349018b92 0x1a263448026922f) (w 0x9a493ce53004d 0x39e401349399c22 0x254668380269297 0x250a4b1cb4d004d))) (q (q (w 0x1bc01349438b92 0x25f650e802680df 0x9a4cdc5c917d1 0x383401349a793fa) (w 0x26f62e48ede9357 0x9a26fc4df004d 0x364c01345ff8bfe 0x27366ba80269393)) (q (w 0x185a4f5cd7f004d 0x29e401346178b92 0x27e6697802693e7 0x113a09ac135004d) (w 0x1554013444f8b92 0x16ee2dd80268aab 0x9a19fc33f004d 0x1edc013449f893e)))) (q (q (q (w 0x1c0e2e487028f6f 0x9a3dac7b5004d 0xc3c013417982f2 0x19d633a8026861f) (w 0x212a2d3c5c90b4d 0x172405c484b8b92 0x9e11380268173 0x130a113ce450791)) (q (w 0xf262fe85df049e 0x156630684a70ab1 0x172600180d710dd 0x1f9c00d8dfd0fb5) (w 0x27f458687d493fb 0x1f9c00d87db0b92 0x1af443745c98fca 0x27f6001801b0fb6))) (q (q (w 0x1f6c35e883f0b91 0x1fd42e4c9fd0036 0x1784437483f8e7a 0x178600184c70f7e) (w 0x1fa461386df1825 0x1af42f049fd8006 0x29ea2f0c83f0f82 0x14942794a078bde)) (q (w 0x228c79388268a4b 0x288c61f87149147 0x28762188c16942f 0x2582267c6bd099d) (w 0xc04e49618006 0x284e0018a12813b 0x2a0a4d4c0031351 0xc5b94a218006)))))) (q (q (q (q (q (w 0x28660018a18946b 0x1cba51bc0031481 0xc05d472f8006 0x28e60018ba08177) (w 0xfe2230c00308c1 0xc4f643f98006 0x11ae001846a93db 0xfd21fdc00307f5)) (q (w 0xc44643f58006 0x28f60018b9c911b 0x3342520c00314e5 0xc6c04a438006) (w 0x1dae001876a949b 0x239a02ec00300b9 0xc34448e78006 0x15c600185708d13))) (q (q (w 0x39fa4a5c0031295 0xc7354a4f8006 0x275600189d494a3 0x2e02437c00310dd) (w 0xc26f4a538006 0x28b60018a2c89bf 0x59a4f5c00313d5 0xc78a41678006)) (q (w 0x296e0018d5894b3 0x3a5a52fc0031ca1 0xc7894a638006 0x29ae0018e5e94d3) (w 0x22c2169c00305a5 0xc14f48b18006 0x29b60018f0e853f 0x1c8a0e8c00303a1)))) (q (q (q (w 0xc3a147238006 0xe00181308e87 0x3c14982af1d59 0xc8414c8dd88263) (w 0xb0c05180588533 0x2d540cb8a8f08ce 0x8e4180804706a6 0x321407283f280b3)) (q (w 0x21ec3268714832f 0x4a404e464d8742 0x1eda539cd5114df 0x25223dbc373049e) (w 0x29d60ef81f5144a 0x232c181864d0651 0x29d435d863f1b9e 0x37429f896c8c9b))) (q (q (w 0x342401084070b26 0x2fec2db85b116fa 0x1c5431286370c8a 0x29d43f788fd1246) (w 0x19345dc8949126a 0xf5a2d8c94d04ba 0x6b451b82d10e5e 0x1cac39486811ce2)) (q (w 0x19443a18d088c9b 0x193231ec94d0c7a 0x19462f285e70c06 0x193621d85fd0c99) (w 0x21ec1578db70c79 0xe6c1d3883b1196 0x24d4471801b102e 0x258a31ec94d0e2a))))) (q (q (q (q (w 0x1f643e58a371482 0x33c44f485e71226 0x252422f81fb1196 0x253c323863f10f6) (w 0x18f431289350e72 0x4242d8885b0e2a 0x361a084c94d11c6 0x10dc26145b18dbe)) (q (w 0x1e8c00a878e8987 0x1bdc6218d088c7b 0x1e8e4a681091446 0x1e8c3f7c6f91445) (w 0x166a084c94d0212 0x10ec39447a38bfa 0xdc41898f08902f 0x216e35985c49077))) (q (q (w 0x240a43dc435024d 0x1be471148cb843e 0x1afc62187130e2a 0x4264a681091132) (w 0x127e24f80f309bd 0x135625e800309a9 0x2266301843b0e55 0x322a47ec59f07f5)) (q (w 0x10da084c1090e0e 0xdcc09a894b00d6 0x42608488e29207 0x10ea364c3090d91) (w 0x238e27985c7002a 0x9262d182490b75 0x1d4a2ddca6d09c1 0x244e6288265009e)))) (q (q (q (w 0x248e189836f0681 0x24b249ac2a30fd9 0x2a8415a492d863e 0x25363068d5a9293) (w 0x28a20cac19519d1 0x284c0c3494f824a 0xbbc04e407380e6 0x10fc5f3496385ea)) (q (w 0x117221fc9ef151a 0x107c27040d181a2 0x117608186af1a8e 0x28b61578a2d14d1) (w 0x29d624284890b99 0x28d44d4856b0b15 0x14d4303868705e2 0x3432178c6430946))) (q (q (w 0x148462b458b8a12 0x11c2f78a7494ef 0x4dc47d808c94f3 0x295c4d489a494f7) (w 0x1ce446d49a58946 0x2344d2892f1353 0x14d403584a308ae 0x396c49549a58c12)) (q (w 0x295e49781090e76 0x247428c8b791e6d 0x295c4d2881114f6 0x24aa52bc047125e) (w 0x295c68c8a7b8e6a 0x11c53a85ed1216 0x295e53c88530c12 0x295c49285e714e9))))))) (q (q (q (q (q (q (w 0x182468c4a57808e 0x29d652b8591124a 0x230c54b8be510e5 0x18fc53a88531b9e) (w 0x16444928a7b0d76 0x33ac4614a7594ae 0x29e61d683a11256 0x24ac53ec3a911b5)) (q (w 0x29e653c887317ca 0x1d1c12f875b00ad 0x2e1477f8447003e 0x145419485d30656) (w 0x248436e8039123a 0x5448585ed0b16 0x12242428483008e 0x23c404487e3090e))) (q (q (w 0x29e42cc86930d2a 0x16444928a75125e 0x6c48e403994ae 0x1fb440888db00af) (w 0x214a044c64305e2 0x2e1440889a5133e 0x2244398a790d2a 0x249453a892f0072)) (q (w 0x22652b858f0b22 0x247409b8b790119 0x164449280390112 0xe653a892f14ae) (w 0x2492044c73b1255 0x1cec49586f512e6 0x295c2c880390212 0x104201cca75125e)))) (q (q (q (w 0x17e453b413799a6 0x29ec5e6883285e3 0xec42b388e28913 0x43409688ab11de) (w 0x12e430085671472 0x24ba3adc0391242 0x247425c875b0912 0x142428a81091242)) (q (w 0x204421e84ff0a36 0x1226241848505e2 0x133c4908e8909b1 0x1af424384850a62) (w 0x133c39b8108899f 0x24aa28dc04714f6 0x146c497873b1cba 0x21ce53e83289067))) (q (q (w 0x21cc0fa81e3026d 0x139c4958697096e 0x424298875b099e 0x131c28d892f1066) (w 0x116c3f18487090a 0x4de02383fd11e2 0x22aa22dc6af122d 0x28e4086812d1616)) (q (w 0xe4023825f08b6 0x245a12fc5670a56 0x97c1d188c30e02 0xe44958a7b125e) (w 0x22212fc0390f9e 0x249412f81090f9e 0x4dc48e84011e6e 0x111c221804d07fa))))) (q (q (q (q (w 0x17e417888110912 0xe42428483008e 0x1d0446d404d887a 0x32402b88108113) (w 0x1f2c04e40578d12 0x19942cd86ad049a 0x25ac46d8057086e 0x17f44d4892f0876)) (q (w 0x134429843d0072 0x1f62026c0890212 0x243ca4057879a 0x310c064c0130022) (w 0x18dc32280c8826f 0x1ce44978939004e 0x9e46d80890212 0x422044c52f0211))) (q (q (w 0x71c08440c98a62 0x7160e28108838f 0x422126c4990211 0x159c084425f893a) (w 0x120e2b1810888b7 0x422242c5650211 0x15a408444878ad6 0x126625181088913)) (q (w 0x42224ec4a50211 0x160408444a38952 0x12a62be8108894b 0x422267c5350211) (w 0x14ac08444e78a52 0x148e29181088a37 0x422294c57f0211 0x704084452b8ac2)))) (q (q (q (w 0x6fe0df81088383 0x4220e4c1c90211 0x160c084452f8b1a 0x14d62c381088a63) (w 0x4222b0c5890211 0x15e42b941098b0a 0x15962bc85748ac7 0x14ea245c5790915)) (q (w 0x15e429e453b8af2 0x14de2bc85368a7b 0x13ea2b3c5331c95 0x1c1c58144fb8c12) (w 0xfb624d83ec8ad3 0x243224dc52d10f5 0x23c531456b84ba 0x15d612e89fa8ae7))) (q (q (w 0x6e22bcc6d51a19 0xf46e041b988c6 0x15fe2f8889c8afb 0xcd22c0c6d50b15) (w 0x142c2da4335809a 0x161637686908b07 0x1a1208cc6d90231 0x116c39445878cba)) (q (w 0x4de37c81368b13 0x116c5b5458d8e26 0x1afc6e8858c8b37 0x9c485804d1122) (w 0x13624c8686804f 0x19c463886a90e51 0x163629884990c7e 0x9c01c8c2f1121)))))) (q (q (q (q (q (w 0x9c37b8136804f 0x14d405e8530804f 0x89407f8d988073 0x137c22a84510436) (w 0x22424f84170cc6 0x97c29841378bba 0x127e25c8cae88ab 0x114226fc4990a61)) (q (w 0x14ac21a87e10e46 0x236a2dac4990112 0x9e013892b0e7a 0x171a2f8c21b1d7d) (w 0x139c2794663890e 0x199c04e4689886a 0x1d6e22585308d23 0x1e5622d851b09e5))) (q (q (w 0x1f3e400801b10d5 0x6c39e8be51039 0x1c5a3f0c0f70f9e 0x274456e86471882) (w 0x4043f3820d0d7e 0x3dc3f087cf01de 0x179c64a88e48e2f 0x182464a47e38bca)) (q (w 0xc4401180009003 0x16443668a651a6e 0x1f5c19282490fc6 0x146412e81cb11aa) (w 0x239415788bd0dda 0x9264748b3f1002 0x2784327807b1845 0x292413b8b8880f7)))) (q (q (q (w 0x1ee4f0864f00f6 0x1f9c06b87170491 0x20243e780ef0202 0x37aa124c0f70fc2) (w 0x1ec5248c4d08c6 0x15ec2c2407b841a 0x2b6426885ab0d32 0xc2436784af0a32)) (q (w 0x1ec4728277804e 0x131c19c836f114a 0xabc45e88d501ae 0x1f3c07781010fce) (w 0x189407b87e11012 0x9dc452407b8492 0x278434d88e51956 0x35c470807b13c6))) (q (q (w 0xabc45e88d51012 0x1f3c07781010fce 0x1ee12487e101ee 0xa342a6856f0139) (w 0xaec159817f00f2 0x1a844e88d3d1846 0x1f9c10689e30d3a 0x9de31280ef0202)) (q (w 0x23ac1ec8a55035d 0x76c04e8d410ade 0xacc0c08079051a 0x34f46118c7f0576) (w 0x22f418b820d13a2 0xdbc4528339055e 0x9dc07781010fce 0x1f3c124862500f6))))) (q (q (q (q (w 0x4a03dc7e101ee 0x168c2d385a515be 0x1d7c2b041db8b3e 0x92612f81bf0312) (w 0x92413bc2ad1c75 0x8a46118083146a 0xf66157828d052a 0x15be3f389931899)) (q (w 0xce42bdc6f913bd 0x15242a586b88b0b 0x15162a185448a93 0x12642a5c4830ac1) (w 0x32922d5c73511d6 0x52404e804f057a 0x6c40df81c70286 0x102c20088d90b56))) (q (q (w 0x16144748e3b09a2 0x72c46a80d711ca 0x213407781010fce 0x3dc4048505095e) (w 0x190c2b74143804e 0x35c25785050286 0x1f9c10680f71012 0x50e19c80ef0202)) (q (w 0x23ac25186ff0ae1 0x23a41bd87350ac2 0x1f9c07b852b055a 0x238419c80ef0202) (w 0x3bc08087e704ee 0x38ea0a1c1430672 0x28d415842778af6 0x71c04e828d0817)))) (q (q (q (w 0x60413b8505837e 0x4043f3820d0286 0x14120a1c33901de 0x3bc08087e7041a) (w 0xf6415c42778302 0x60413b8e3b1bea 0x3bc08087e7041a 0x8a20c0c1430672)) (q (w 0xabc15c82950492 0xd5c3b94229812e 0x5fc04181af17aa 0x76c09984890452) (w 0x83469e8c228267 0x23ac1ad861c82ff 0x2f540ee873506ae 0x4cc04182ab098a))) (q (q (w 0x76c0bf8a350452 0x4043f38317041a 0x2f52099c33901de 0x38ec09986490c72) (w 0xce415688e906f6 0x3dc07781010fce 0x4ce26381430302 0xd2c1ed838703b9)) (q (w 0x514132810f0462 0x2f843bb80a7009e 0x37a41de83bb0962 0x1bb40e583090da2) (w 0x43e01385f50a32 0x4340538af506d1 0x13e02781450292 0x63c04e80790815)))))))) (q (q (q (q (q (q (w 0x164418887470ec2 0x1f5c0eb825304a2 0x22f437681cb11aa 0x14642fa8de9055e) (w 0x4220a1c0271012 0x15446c84e7093a 0x43422d81c7028a 0xf741468149813a)) (q (w 0x7745f88d8906d2 0x43c452804f0286 0x1f5c46a82af117a 0x35c40485190bea) (w 0xda40a483dc8287 0x202406b8bf11b12 0x195c65f8c528293 0xc4416285cf0bae))) (q (q (w 0x52411882530b22 0x1bb40e58143057a 0xabc45e810f114a 0x17d46f487d711aa) (w 0x35c40485190962 0x1a2446c4143804e 0x23ac037840108b6 0x1a2c36586cd09a2)) (q (w 0x43c45285190286 0x202446a82af117a 0x1a8471d80d70fae 0x23a4472869f0d36) (w 0x4cc25589e1067a 0x83418b807b109a 0x3dc3e787e10fce 0x198a037c0ef0202)))) (q (q (q (w 0xd242e8407b8ce6 0x1ce45ea410f8d2a 0x50e18188288267 0x9620a4c25f0a5d) (w 0x9c57f417f839e 0x63e0138b048303 0x1d4a0d7c0270405 0x9c3ce41cf804e)) (q (w 0x22e013808a83af 0x1d5a0edc027072d 0x9c3d04203804e 0x92601387668453) (w 0x1d12129c0270ea1 0x9c4df4259804e 0xa560138c2a84ef 0x2ea2155c0270ec9))) (q (q (w 0x9c67942ad804e 0xaf601389848573 0x3712162c02717d5 0x9c1f94311804e) (w 0xcf60138c4e8673 0x3cca029c02700a5 0x9c24b4349804e 0xd6e013896c86af)) (q (w 0x16a0f2c02703c9 0x9c11b405b804e 0xda601387a6846f 0x1621c3c02707fd) (w 0x9c0cb4059804e 0xe5e0138912832f 0x24f2013c02701a1 0x180c40b40d18e72))))) (q (q (q (q (w 0x24e30280928777 0x16d21eccbe51105 0x180421a85250bb6 0x12ec4ae43db8972) (w 0x1b046e68e5887bb 0xffe2a3856487e7 0x1ce382816f00e5 0x121c3938a410d09)) (q (w 0x125e034827c8817 0x12c636e845b0e59 0x237a026c60d0099 0xba40c044c58e7a) (w 0x175c5e181ef05c2 0x141611c80550afe 0x1a02292c4a30211 0x27445386610c6e))) (q (q (w 0x115a2b2c25f0946 0x1914755456f8932 0x161651a86828af7 0x14c22d5c69d0685) (w 0x10ec4a845b589ce 0x181622d84f28c03 0x18761ea84870e59 0x14ba327c57b0e29)) (q (w 0x198624c8657899e 0x24ec6e1864f1275 0x102c52085648c9f 0x1f641dd87cb0906) (w 0x1fe2205c5fd0dea 0x163c2d045659582 0x131432746638462 0x193e24183ba898b)))) (q (q (q (w 0x1a262de84790cfd 0x562365c1c70139 0x2f9464847178252 0x231c42b84c5112a) (w 0xf5a3a2c73d1276 0x120c24388a718ca 0x1a7c34d87290e56 0x1bd4341825f1376)) (q (w 0x1d0417b8739127a 0x1cf449d86470e8a 0x15340d3872c87af 0x128c453809d0906) (w 0x7642b0475184be 0x335449947538e5a 0x16443a8875308b6 0x26ec49b869b0d42))) (q (q (w 0x1954333865f198e 0x131444a804707ae 0x17b439c893d0dea 0x1d0417b804d121e) (w 0x1cf449d86470e8a 0x1d4e2f68cd487af 0x204c1f58b8d0b91 0x4b41ac8361016a)) (q (w 0x113c04785611a46 0x24cc2b884b108b6 0x16443a88a030ea6 0x331c4dd89370d42) (w 0x11c32a86670cbe 0x243c37a84c5112a 0x191c17b804d002a 0x1cba05ac93d0dbe)))))) (q (q (q (q (q (w 0x2d4341872b0946 0xbdc32383d70dbe 0x1cf449d86f50e82 0x2d63a28739127a) (w 0x24da1acc6f512dd 0x2d443b8cc708be 0x231c39e87391276 0x2b4a05ac4c5112a)) (q (w 0x1ca442b845b124e 0x180c21d86f50816 0xc0c06884c5112a 0x265c26288950736) (w 0x4944d340d18e82 0x2d406843d791ce 0x71442140b5918e 0x349a068c4990a5e))) (q (q (w 0xf64205c1fb074e 0x2b2c49e85f30802 0x342227c73d12b6 0x207c227891b099e) (w 0x1d04565893d0036 0x256c59c873d12b6 0x3a43dd40d18e7a 0xdd42f8444f81ea)) (q (w 0x8419845718d86 0x4bc04e40218046 0x4be09280e91a52 0x20ec13f82f304b5) (w 0xdd4003806112e2 0x23aa12dc21b0d86 0x1afc5bf45c98e7a 0x11622e4c5c912b6)))) (q (q (q (w 0x9b22f8c60d0932 0x2940cc82c90c22 0x2a7459a8aed0b9a 0x9b621785910802) (w 0x172440f801b11d5 0x1cf4565895a8b93 0x17262e488eb127a 0x109a3a2c21b1b99)) (q (w 0x3cc52c84e10112 0x1d463628005001e 0xf623abc3b116a9 0x25840aa43d988be) (w 0x33c453285e50db6 0x32cc5208b3903f6 0x2e941cc80f5035a 0x5cc6e4816f00e6))) (q (q (w 0x1a8431286451b2a 0x207c38987150d46 0x184c6fe893d0036 0x5ce5f28883074e) (w 0x228466383d912a9 0xf664698613185e 0x22841ec817311d5 0x30a20b9c613185e)) (q (w 0x17d46ca807301ae 0x1c5435186250c8a 0x228466389551d4a 0x234a1ecc613185e) (w 0x25540fd83d90136 0x22845f28883198e 0x218a04dc613185e 0x195a04dc09b02e6))))) (q (q (q (q (w 0x26a0b9c499038a 0x7c4560409b9ba2 0x2b422943d985ce 0x1e0c50e40ad8166) (w 0x45c08981cf0302 0x109612f842488a7 0x195e0fd862d09e1 0x15d43fe8c1b100d)) (q (w 0x1d8635f877c8db7 0x11362168e890899 0x19fa3b2c7b91055 0x1ce441547678932) (w 0x1af45d987128ee7 0x1e0e2678b688eef 0x14ba3cec6070049 0x14e23d0c0890932))) (q (q (w 0x1e9e2b085350932 0x73a3ddc1a10139 0x1c3a171c2eb05c6 0xb740ec42eb9152) (w 0x1cb40ecc72f146e 0x72404e47d98e52 0xe40ec85348fc3 0x1b7428d84b10e52)) (q (w 0xfe625e83f883b3 0x1f8e0e481c10139 0x148c25c86dd0c09 0x20063668c768c0b) (w 0x204603584cf02c1 0x1f1a40bc6091135 0x1e6a419c0ed01fa 0xb448340318062)))) (q (q (q (w 0xf2c6e682a090a7 0x4a46c483630d36 0x4841668a4105ee 0xc74123820b1706) (w 0x1ce446c412186e6 0xc7c6a1891b0543 0x19403081210f36 0x2904553828290c7)) (q (w 0x246c4a78a011182 0xc7c092888f0e72 0x179443188d90ae2 0x17b42f3891506e6) (w 0x21ee6a8883090e7 0x25c452082f30252 0x245409088730f36 0xdcc2f285ed0bce))) (q (q (w 0x224639c891a90e7 0x227622f88c11452 0x2362453c0611aed 0x350c44848a98e82) (w 0x230e3cd831d1157 0x290404e824b1af6 0x230a463c8d906e6 0x4a40e0815900c2)) (w 0x23641b988a9118e 0x72425188529153 0x286c3cd874105f6 0x214e03282fb0506))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1338767792904755849467804898082820),(1,1031440325292630162),(4,128657491853445),(5,15638241382),(6,6789226074625289551974),(8,128657491853459),(9,128657491853475),(10,13423403111),(13,5704785945),(14,824258249222332564),(16,37937178124293),(18,574473397201542202150809305240),(19,18112881600839644942529369742768226310),(24,7379440812492779044936),(28,122060287385696),(31,531481937547378695),(32,76471421103678956757155880),(33,9334876759545113575464),(34,1148535015250239645),(35,974901),(38,1062960024790573152),(39,40877493286893090413891211649672708113),(41,180759195041015678651917811721),(43,1148557005751246950),(44,141574580498257781551788840026116446011396),(45,17282012708762353449240757578055598084),(46,75566940483364826897465493),(47,59243748495756043683463301),(49,8449545644995675234437),(51,1139541013557887132),(54,756688309946753156),(55,815237854216757292),(56,900812294115631236),(57,986391134677999764),(61,9408906935169042341984),(64,923325895078477957),(68,119311307448416),(69,1823983139865886726),(70,14362927207),(73,1058473471150522470),(74,3726625139097782820889),(76,74355837817346209709605008),(77,139654956556414),(78,11678236816),(82,3837319124235667931153),(86,8560194582591139094669),(90,116560715481153),(91,2028404381750012643538557139468292),(92,76471568695647602600222823),(93,12819243169),(100,119311307055200),(102,117109062541376),(104,139646432976949),(105,138550545227828),(108,32988905807891),(115,207993875130454222513822023684),(132,999917878492004448),(135,35667149065308140458106903),(136,1315882817539224526187935760129796420176756740),(140,16949563708187679802494784191038799876),(142,1338772741642229448518014897012740),(143,10256777031044749778962),(144,8560320675132556468377),(145,66195256380948201331654803),(147,9076770979995400216723),(151,519990433839854038631796908179),(152,9224353924389826568355),(153,128657491853439),(154,1148526768912932966),(155,8449568162992670687328),(156,963870386419851410),(161,102265050800179),(164,118761014427744),(167,7010586996361904955494),(169,3984951616472533508132),(170,70124191552762045392953493),(171,1053962173263577112),(179,7416419880579332604062),(185,110511455936608),(186,4949363559935925648426429181608004),(188,77078097816448050262253670),(191,783718705347731559),(192,163424709612943488351884935172),(193,810733699196231725),(199,31133492715769044853112836),(200,3136275277845490769940),(201,396351403905458184),(202,5638811945018398323523224925822997),(203,16783511628191130986471309726858780678),(207,3210026235240525479961),(210,1026915284315275301),(215,1393944955634237999951901235275096629882961924),(217,810742501396193341),(219,3579064689608527872017),(220,73753109117679898526916813),(223,88521357631584),(224,88521357598816),(226,88521223381088),(227,88521223315552),(228,88520954880096),(231,1783450743219552262),(232,77076437420313189824143526),(233,9003042532902391062676),(234,1031441426146500777),(235,1783483732595408962),(236,9408965499558934290528),(237,1805968741356404742),(242,1393938149156091566049246176426864532124647428),(257,1841997538375368710),(275,5172603765820604486805679791333446),(276,1837526928123854914),(277,562980193548214313),(279,382838957232390169),(283,141574580214289189704131051279444653178884),(287,10846928735012546469922),(288,10847144907794660253730),(289,2068969203979851894350259825983492),(292,1769972933713297474),(294,114912724066400),(295,100616656707686),(297,1806001730732261442),(298,100617059360870),(299,819750800968704162),(300,1751958535203815490),(301,70126146961678702662951015),(303,14027432032),(307,3837377660034230853640),(310,20937734515468317633197828346332389382),(311,9408803350728815337624),(315,17614096578917603358319619334601867280),(317,9076766462650938220691),(330,14462819345579271913478),(332,8338770590665645785251),(334,5172623589183428988410565947179156),(335,5071110013759900927613826598215804),(336,13422813256),(337,15369789542),(341,311980235037580650697946431494),(342,32039744327097051387052036),(343,102815948365981),(347,9003069581441411424420),(348,10967348041037323117371441203246055428),(350,163424709428498568361369796612),(354,15053020599040051159106),(361,574473397312222656696186904738),(363,1044961021591658672),(365,534854781291855219797137703048),(369,14610114067294798987270),(373,76473782561648768029859876),(374,14905257468874591666192),(376,360328107062009881),(389,14499438109751106387972),(391,1148542163082354790),(392,1764733062343260568157081175195652),(410,30528955996465790372315142),(412,30529029805961730265759748),(413,101167217803412),(414,14610114065644726198278),(415,1148542162075721830),(418,463904850171019305),(420,2109620689871344523598971118075908),(422,34088551759894),(426,815246651652546713),(427,29017208385589903601303558),(428,17114833143),(429,262470491963644302907209203716),(433,855785096552431766),(436,37480611550193828399513666),(437,128657491853468),(444,463924643527991334),(451,170158797841034074156605337931620347330564),(454,139648782508177),(456,104466155389082),(459,1159728594007875671700569129997916985918373894),(465,68723436593188),(466,138550948757565),(474,427876053152079903),(477,140204511576166),(478,531457195313979417),(483,139104597409857),(484,1017922379719188582),(491,8449433037409784758374),(492,6161680950509936418857),(493,968391031362732128),(494,1031444725688344777),(495,391847256133115929),(497,8449437544858776797320),(499,1031438675689709737),(501,55617339989819574940057736),(502,130857253314761),(503,531485236149411907),(504,1148539965468721306),(505,8560320698775345209508),(506,108312768168068),(507,109412279795844),(508,117112149655684),(509,124805442584708),(511,1144036911503073377),(514,3837377684774920298501),(516,3394597273064177868805),(517,3837377668281709010989),(518,207996898847158477818741964804),(519,15052993565896005427204),(520,11953940565911115702276),(530,7822360849539354624096),(531,1026932878649892996),(532,1026937276696404100),(533,1026937276964839556),(536,179226167279687),(537,160627900459416695916788569122126245863430),(538,118210990497894),(539,14362935495),(540,15772442726),(541,17114718310),(543,3800484182882397790244),(544,9408681751889541742758),(550,4949435366503608061814311117062231),(551,9371675658906017898622),(553,10779734354274032176319467837779868041422905065476),(554,122060287877216),(557,140202699579488),(558,75869098151295486478295164),(559,55529297059885),(560,112710814679172),(563,3837377660033761067016),(564,4353679326865300561939),(565,120407396073604),(566,1135037413527871660),(568,9076870068534930620518),(573,16980254925),(577,140202699612256),(578,122610244640864),(579,140202699120736),(580,122609976205408),(581,941364485729419361),(582,74357719574409954863661158),(583,572013781484757033),(584,3726571092053426774041),(586,31435650374687562141933576),(587,70125113921492577663877265),(588,14027399264),(589,9076766468696171503718),(590,114912455172192),(591,73752887684685722520486088),(592,9002835366219214913669),(593,14026940512),(594,119311038685280),(596,122610110832736),(597,1139511872942612643),(600,1148555358362910816),(609,74357498213481072429416550),(610,14228562004),(612,3837377677628765667349),(613,9076870068534930358374),(615,119310501748832),(617,9002898416614602080389),(618,8560320693827207323829),(621,118761551593620),(623,122060287844448),(625,138550008356908),(627,119311441666144),(631,16912842796),(632,3984951623619828949028),(634,8191327264457341788313),(637,125907236135081),(642,2109625636493197938334576721207319),(647,65289853058609664823304228),(649,8560226109437932511365),(653,119311441272928),(654,3578997148809330630676),(657,119311441764448),(658,999917875270656096),(660,122610110439520),(661,122610245099616),(663,118761215754336),(664,122060287901792),(666,122060287508576),(667,977398781112287329),(669,977398780306587745),(670,977397680794959969),(674,9076897086833958805682),(676,9076897086833690034331),(677,1148538315462672480),(679,1071984268153323665),(681,1130529414847176891),(682,1148545463496261734),(684,905332389907341457),(687,12913288357932669026334),(688,122059750637664),(689,1004422578033639521),(690,609137531025688538342926655524),(691,117111478493317),(692,6862949987878007480381),(693,9334867745748857069612),(695,8560262138234951237728),(696,1031423831812808851),(697,7674750851107746095244),(698,1139510222869700666),(699,1144036915530088606),(700,3800452665933491224649),(701,1139541012484096084),(702,163424407381515613989675089924),(703,3800358072196287201305),(704,463922444504809545),(705,9408303396187145691161),(706,1071986467646316702),(707,1044949474571837542),(708,9408965512754617835616),(709,4353895523839958990921),(710,631425893818074077520604078176),(717,77076990962255236231798880),(720,9076870065234516426854),(721,15235047526),(723,125359560679527),(725,1130503024219029652),(728,140203705983159),(730,999917328736526432),(733,73752334255314422256009362),(736,1062977070777794724),(739,140203706269886),(740,139650124816510),(746,70729687574824625701625989),(747,3800358068347996520473),(748,100067035111527),(749,15638012006),(750,128108474212454),(751,16577388646),(752,9335011857087903858753),(753,1049464070926041191),(756,140204712960173),(757,495452590638030889),(760,7969898771131109802080),(763,7932942225441276723347),(765,128106594902118),(766,15637749862),(767,1139536611417333862),(768,1148547658962772070),(769,17114783846),(770,1148536116775272544),(775,140203773485158),(776,499958389490360388),(777,16980598910),(779,1067478471247413351),(781,3394597273063909433349),(782,9408965512750926389344),(783,76169189383011244670640153),(784,1135009364974149668),(788,481942341511651369),(792,2028404381750012634529708617285636),(798,7933059319032393703527),(805,1139541012482883628),(806,9408965512754483241062),(807,1148555358630625376),(808,9408965508356436205669),(811,4612140922125953703981),(812,1648378493627318318),(813,67401968339036117913903126),(814,16040452198),(816,110511657263200),(817,9076870049834910638119),(818,1148545463496523878),(820,109962437927015),(821,1148553160681832623),(822,5354813653491273922465216791248900),(826,1148553157460549734),(836,73753256709648536181686477),(840,140203772854416),(868,4612217497064990793783),(869,783714856452989024),(877,9334881263145613475864),(880,40878588658308655252281199112474664996),(881,140203102093414),(883,7895936133009253769302),(884,75566940623002805772632227),(885,626473528976661823520239059092),(897,8412471961729494417453),(906,2072812),(907,55617339931267281554931848),(908,382835108740366361),(912,454899300049461268),(913,1053962173867958469),(914,135804183290052),(919,140200551833744),(920,32989040255012),(927,9297888682611179692156),(929,8080516172533394997372),(930,9003069581441411489961),(931,14499438098204019703812),(932,1148555358832754760),(933,8707655931444088512657),(934,125358554259597),(935,14794586003383372529668),(936,68916630976877347308986464),(937,4353927053985891147849),(938,15089733908562725355524),(939,860244157368016937),(941,8191327256760827813984),(942,7932955736791659724953),(943,122608030015634),(944,1139510222869700672),(945,3186987),(946,9297879673206928285749),(947,1071986469257158752),(948,1049448671051579432),(949,97318457319579),(950,14124386227962115924295612256487645190),(951,3252503),(953,1278079),(955,139102718173332),(958,1098977826223366208),(961,60755311598650549368684640),(963,463904850439495721),(966,7969822190145161560087),(967,968391031162069145),(970,77078097766906256881295456),(972,486445941139071012),(973,900808995714924616),(974,69218973125754597615665304),(975,3837138964855463813125),(976,117111478550624),(977,1071965574308085862),(978,12913288357932669026327),(979,8191318255606269411424),(982,774708206148550700),(986,9003074083387744747622),(987,7416415369282788204646),(988,76168230300974483495166005),(989,105015038714000),(990,37782769240634788461969433),(991,89070912028804),(992,729666712316706840),(994,37782769240621044566695972),(995,963859390498111574),(997,140204511060070),(999,94568201232428),(1001,1130529414847094932),(1002,837758600931737658),(1004,9408965512753543651472),(1005,954852191243370580),(1006,1099008066819752038),(1008,783714856452956256),(1009,95668317397088),(1010,810737003167514676),(1011,89070240825408),(1012,819744202422255670),(1014,1062975421309165769),(1015,16980336853),(1016,130307497607301),(1017,8781695138458540515430),(1018,1134996176338190460),(1020,1108014714238320742),(1021,959361839124422789),(1024,31435871735624143372337174),(1029,77075773269958246540673171),(1030,423386199433338905),(1032,60755311598650549368701024),(1035,1049437680566042676),(1037,9334520931187173916692),(1047,139104596000812),(1049,7896165819339028734038),(1050,77075773301490041740353689),(1053,9003042532902390931589),(1055,729663412841750553),(1061,74355690229874573739974759),(1063,65893098789592479042961548),(1065,4706014259679725081366594880864321),(1066,1053962173263708200),(1069,9003074083390563582116),(1070,1026913077574344741),(1071,9334507393999207432212),(1073,574473396611111266208076341320),(1079,9002970463761266262148),(1081,7379521881134630510695),(1082,8707655931444424056965),(1085,495231632722082513012342693960),(1087,77078245358875993846497432),(1094,959369536980811908),(1096,139651399090241),(1097,463904850170945558),(1100,140204511314022),(1102,4056937537978681830225159888740397),(1105,819744746271850540),(1107,70124486732196270763614341),(1108,4706014259377493626464037166514248),(1109,495231330638201561944322277441),(1110,468396903785332753),(1112,9408965512751194816656),(1113,129205167038566),(1114,55617340025843423485517960),(1115,860252403705200662),(1117,1004359347591618633),(1119,7379512873936181411912),(1122,1053962173263855674),(1125,9002826357370961207429),(1127,94019519832167),(1131,1139541012483833908),(1134,3837386664484639416328),(1143,34088551882774),(1145,1026913084486623269),(1146,4612140928723895820324),(1147,117111143162004),(1149,125908511531209),(1150,125909316288644),(1151,8707894651364685938852),(1152,100063544926272),(1153,77076917031147808721412198),(1156,563005482449936429),(1167,1135035763589218428),(1169,9002835366219215044756),(1171,1148557008570073190),(1172,270245117720600596),(1174,9076626847212990832787),(1176,9261373532570748764310),(1178,1062975420436652134),(1183,4612140928723895885849),(1185,14362271847),(1188,584378427566128469632441680012),(1189,6789226070776260657254),(1190,7416419876731041906841),(1191,9408681751889541537939),(1192,1071986465297473638),(1195,2072805),(1196,270245117720469509),(1199,4058752127206357917737),(1201,97318390276254),(1202,7859114700806403817619),(1203,1098996520873828500),(1204,13422796872),(1208,70126146975193350909665413),(1209,16980590821),(1210,32989308690452),(1211,32989040254996),(1212,9076798003793328914582),(1213,16980074675),(1214,828762947690086502),(1215,140204578537635),(1216,14647012050793696116740),(1217,9408740302525538148403),(1219,3984965149814423920681),(1220,486445391383207977),(1221,75566940623001157109244051),(1222,16913072200),(1223,8560118005452541993105),(1224,1044961022799421613),(1226,1143998427992055934),(1228,454896551270432813),(1229,619044375591201458900343898215),(1230,1126004372998037667),(1231,270245118056177705),(1232,4058752127205888016406),(1233,959366238378950813),(1237,2743307479010192540067842427035027538925133892),(1238,9076798002144061595846),(1239,117661167190105),(1240,35667370430758769427669033),(1241,9224371956382669725855),(1242,16980598849),(1243,9335160511064274591925),(1244,9076770979996407218326),(1245,140204713083116),(1246,549710666816489904365827178568),(1248,122606016749714),(1249,134702322122836),(1250,833265447134036008),(1251,837768498280669245),(1252,1031433178601300070),(1253,833258850064269364),(1254,6752323580378127450214),(1255,139103590375597),(1256,97318120980524),(1257,1098979476296114323),(1258,76473634730983857935630489),(1259,9408839395470833500310),(1260,3247018808627530489881),(1261,47834460618772),(1262,1098998720098902164),(1264,125906430894243),(1265,1098979476296245411),(1266,4706083584322330994628697533776004),(1267,74355727132375418508853392),(1268,486444290798067748),(1269,68613218786218541195608166),(1270,70125667436400930001584260),(1271,56631627382820),(1272,9076626847213192241302),(1273,1108014716520284262),(1274,6899911046514794012822),(1275,138550679445558),(1276,6752301057431114416230),(1278,631424986902096203095028564022),(1279,1139548161054449861),(1280,9408668240540568117398),(1282,139105000128621),(1283,3800322043399536713764),(1284,1098979476296278179),(1285,1139531116543770772),(1286,102266662256701),(1287,1098977826491883668),(1288,70126146975197199200444552),(1289,9224214307852434751632),(1290,1135006073687121981),(1291,16980287588),(1292,74355948493304303560368272),(1293,8560118009301034098824),(1295,1026906483860209700),(1296,122607426191521),(1297,16980590805),(1298,16980418724),(1299,6899911046515867852950),(1300,1148520721666203798),(1301,1022374296796299300),(1302,73752444949303408968704157),(1303,17046929473),(1304,138001259675772),(1305,139104127500332),(1306,11879686302),(1307,140200551866512),(1309,1143949493952536631),(1310,120409074065540),(1311,270245117116358661),(1312,11879653534),(1313,7969952822024025161860),(1314,1135009365041324077),(1315,1126002723462176941),(1316,1062977070777671843),(1317,64986773391292577327947926),(1318,950359038520238226),(1319,534855083523274103454310801556),(1320,77075920906970027361771668),(1321,1031419433430794380),(1325,7416419875631530279070),(1326,4353854988144777797654),(1327,7416419872882348507272),(1328,9003078578194030895252),(1330,59380540940324),(1331,35738087759908),(1332,9002984002601855762589),(1333,56523849887083212051742844),(1334,108312969625746),(1335,824254399589310608),(1336,1099007517265797316),(1337,455617249233495442757501714565),(1346,9003042551046480740557),(1347,1148548761762881719),(1348,604184865318429923084078465157),(1349,982962172559663828681745285124),(1352,100063477383175),(1353,7932928714643804045465),(1355,32439150157865),(1358,463922444504834121),(1360,128655344099495),(1368,7932955738440927092889),(1370,3246955742287815188500),(1371,3136275277845557878804),(1372,100067035119783),(1375,31435797948646748888268820),(1377,7969961814379738636420),(1378,486445391383535689),(1379,414379550068875332),(1381,16980287614),(1382,968375087236694163),(1383,463906499706937385),(1386,1031423832416952468),(1387,1103499564772147252),(1388,50583374045204),(1389,531460494117494822),(1393,454899300452180009),(1394,73752334255331457840357426),(1395,73752334255331457840406581),(1396,531485236082286662),(1398,463926292795432998),(1399,391847256133091353),(1400,74356833941526190025367704),(1401,729669461565677620),(1405,68723436593172),(1406,454893802491289620),(1414,35738087759892),(1416,1067482319874031792),(1420,2072787),(1422,5571448183400665071686),(1423,14351864145614343290884),(1424,779209057466744977),(1428,837755296960454709),(1429,531454995149824019),(1431,999868390804242486),(1434,4353827965997123420182),(1435,270246217769132073),(1436,139654956302436),(1440,9076798002144061104275),(1443,50583374045252),(1444,454896551404675113),(1445,1148547111555825837),(1447,130855642439825),(1448,34088551882790),(1450,463904850171043881),(1451,1139511323186634900),(1452,1044961020786090148),(1453,815240603264786496),(1454,382838957366747161),(1455,1126035709280870570),(1456,8449424035157996879936),(1457,140204243247294),(1458,1058450378587521197),(1461,8191327264457341984921),(1462,1148547661311639727),(1466,54429986775078),(1473,8449410519962276364451),(1474,382838957232504857),(1475,9408965512751395758175),(1478,6789181034780523896965),(1479,1112518865702125732),(1480,4353823444802960932889),(1481,119988322837214792702394374),(1485,75566940623005555088785586),(1489,1144024266716463193),(1497,138003206545556),(1499,117659959255191),(1501,486445391383273517),(1503,604184865318429938479321612420),(1504,837755296960454701),(1505,3837170490052855488520),(1508,9297978736455878959163),(1510,9335025395928627650713),(1511,139104126533676),(1514,128657491853376),(1517,139104596951092),(1518,414379549934166035),(1519,1139541013557887076),(1521,2072685),(1522,2072749),(1526,463926292661215268),(1531,8744225120831488237609),(1532,486445391383273513),(1533,486445941138989091),(1537,436899197540278292),(1540,828761848849571973),(1541,427891998285537300),(1544,396363501956341780),(1546,9002826351872799080596),(1548,3837251552646923583513),(1550,468400752277372933),(1551,328789163828871193),(1552,368943612318593516847716016210),(1558,382838957635182617),(1559,16980590773),(1560,139104126992484),(1563,51682885672982),(1564,40877614981350714021149356041733726306),(1566,139104127500352),(1569,2072781),(1570,468400752277348360),(1574,9003074083389556687011),(1578,1053968221517553861),(1581,116561655046169),(1582,31435318265738591692202009),(1583,562999987106652228),(1584,3246847647099859902472),(1585,138550947848245),(1587,31435797948646747076198405),(1590,2109588495269298967992738181750792),(1591,17047715966),(1592,76473782489601626668155080),(1594,140204243247326),(1595,292185285143085369019565654038),(1596,486447590608248900),(1597,499956736397221924),(1598,4501537032622934736915),(1601,609122116668419432823647404168),(1602,396363501016621075),(1607,1062977070777917636),(1611,32644834507276465109377092),(1613,5172633493304110454576081011466310),(1614,1022435876964696212),(1619,531476438982516743),(1621,74356833937021490886369432),(1622,9076622342513851834518),(1624,73752887684684622807531720),(1628,454910295165779973),(1629,1062962225491771532),(1630,212947450041573385342862540804),(1632,1148555360443162791),(1633,900805694293991495),(1634,160627567726412864958653021312499385942020),(1636,1098997070629855380),(1639,16912474176),(1643,604186074354943536047022768328),(1646,33249297426088779860983830),(1647,67103352950386161659338793),(1648,1098997070764351684),(1649,4353854988144777797702),(1653,16980418747),(1654,3984965149812410720297),(1655,57430765657765662059315344),(1656,3984965149811873849380),(1658,973056536625205464232729034756),(1661,3800421139085892444185),(1663,3800421132487614578713),(1664,14462814860124271362078),(1666,270245118056128547),(1669,37782916774056632907235388),(1681,999917328065290387),(1683,3837377668281373466660),(1684,55616823408919120069165201),(1685,139105000063189),(1686,7969822189595405746312),(1688,65288746528717261757423752),(1690,64382716314359581811826824),(1692,37782916828106973113589796),(1693,563005483657895981),(1694,1058442681066487971),(1697,9408663734191557648528),(1698,3984960646214796615725),(1699,138002401026172),(1700,8560118005452542083217),(1701,138550545735732),(1702,32644834507258870574120980),(1703,7969822190145161576581),(1704,55617007930405251917725829),(1711,1148555360443285679),(1712,534847829968333896031388483717),(1713,100617327509568),(1717,1270061829732941851),(1718,1044949476518174896),(1720,8449514110450958409861),(1721,982944340424173133789904551940),(1724,8560118007651766509701),(1726,9408668240540568248489),(1729,5903665253400882323589),(1732,9076626847213796245663),(1733,8043622684385975894163),(1735,9076640358562769789097),(1739,3800421132487614603289),(1741,1058448728716058778),(1742,900812295256481924),(1745,9002826357370692771973),(1746,74659729681894429093560452),(1747,7896021708000048857174),(1748,815244452360765504),(1750,986391133268639884),(1751,130306759041148),(1753,463901001746030614),(1756,130307497607292),(1757,563006585048506409),(1758,9371972910221762240575),(1759,139105000128747),(1761,16980336821),(1765,6899870508621260685452),(1766,1099007517265797284),(1767,139104597409979),(1768,2072811),(1769,9003042531802678059156),(1773,486444290798067732),(1776,130857454641328),(1777,1031441424669900933),(1780,31435797948646747076239365),(1782,1098981125765111956),(1783,7527046287531403542660),(1784,38387195193896963911598121),(1787,118761551593493),(1788,1098978926540333209),(1790,16980287675),(1791,31435797935129352399659044),(1794,1031443076219478164),(1795,130307496837164),(1796,1053962173935091798),(1797,102265050865717),(1801,55617340003333672759754888),(1802,1053962173263970376),(1804,1026915284315185189),(1806,1098997070630109317),(1808,138548934582325),(1810,138550008324149),(1814,17114833140),(1816,455617249196601954610082660485),(1820,810733699196231739),(1821,16912228416),(1823,292763116193030185),(1826,140203706007647),(1827,2064481),(1835,4353827965996116385811),(1837,17114833125),(1838,17114833109),(1840,269896318663066720822047588356),(1842,619044377030187124733630783666),(1843,73751264213555956528857220),(1844,77078097856988695796269234),(1849,65289927187904619238072468),(1851,292763115857453076),(1853,64986810298292073116410007),(1854,1053967671761666148),(1856,8449581680390435315910),(1862,8707894651364685750405),(1863,1148522371134759059),(1864,7969817698090406273160),(1865,207993875831552096154192756740),(1866,1031423831544315944),(1868,3837377684775725506565),(1870,1071971074013790377),(1871,986391133470040212),(1873,125357748953229),(1874,16980541627),(1875,382838957232463877),(1876,8043699253277296402579),(1880,463926291520135173),(1881,3726679202636424093732),(1882,7896021710199340605526),(1885,454896551404675117),(1886,499958389288804420),(1887,9002839869818506780819),(1888,454899300183744557),(1890,35667370430758769427734575),(1891,1098978926540431508),(1893,1135006622772535420),(1897,116561655931021),(1901,257522057164262568514707628100),(1904,9297974257601974780028),(1905,130299040931876),(1913,139104597008557),(1914,4989943235028163053393220659781640),(1915,8449424029661512532116),(1918,968374536876777616),(1919,46733271146515),(1921,30240126844950),(1923,4612154448320548937796),(1925,7859128216003466666008),(1926,6752319077326712242228),(1928,1031443076219084933),(1931,127557107556497),(1936,391847256401567769),(1941,90716622331972),(1943,16980074677),(1948,1004350551364132889),(1958,140204577882170),(1959,17114833077),(1962,1139539363216392244),(1963,1148538315932655773),(1966,3837377657285250457638),(1967,16980025470),(1972,454889953395261476),(1973,454889953663721510)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2481207 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21c417b820702a9 0x1e6c48a8247113a 0x22a40308863029a 0x5361b988d910a6) (w 0xc61418a1b0061 0x246c50082ff0655 0x4a443883a70e72 0x5340188a4105ee)) (q (w 0xdcc42988a901ae 0x82413f403191b2 0x350c2e4414d848e 0x86414182fb0e72) (w 0x23641b9814d0f36 0x194455414d8626 0x223c189814d0433 0x2362018c8d90062))) (q (q (w 0x20c20a6c3130432 0x173a10cc3731a52 0xd844888c37170e 0x350c10c810d025a) (w 0x243c39c82310b92 0x1a6c34e86c51906 0x21cc36683730682 0x320a429c31311b2)) (q (w 0x1e6c2e482470dbe 0xdcc42980fb0e72 0x9743b4859111b2 0x22fc018814d0626) (w 0xd944c18328829b 0x2244429c3730dbe 0xc741038871074e 0xca2431c1df11b2)))) (q (q (q (w 0xa8448d885305fe 0x1e6c10a8871074e 0xc40ef826b10c6 0x214e46c814d111e) (w 0x218e0fd83a70651 0x22a661b855b0e91 0x33c4317840d0815 0x43445481fb074e)) (q (w 0x1d741b387011222 0xc0c18389831182 0xdcc43182ff060a 0x5c46c87df10e6) (w 0x1f840b1440b8dbe 0x141c48780fd1a5a 0x243a206c4ff0a06 0x26f431e845b0a22))) (q (q (w 0xdcc27f840d1222 0x4b443d440d80c2 0xdcc43d450786e6 0xd847228a5c8c7b) (w 0x18f6125863d021a 0x1ccc54386fd1541 0x6bc48c47e18dbe 0x1f7c29f85450d7a)) (q (w 0x1bf4695454591da 0x12d40d780091232 0x156c27484b70a8a 0x189415a85a70fc2) (w 0x349c2d7861103d6 0x1dc01b83fd083e 0x4a41af8361013a 0x164447687df021a))))) (q (q (q (q (w 0x195443886df002e 0x32203bc0fd1222 0x3f403b815f0e82 0x195412e863d121e) (w 0x244411885910b9e 0x1b34439840d0a0e 0x21c417b82790496 0x23641b980610816)) (q (w 0x2464323887480ef 0xbdc03b83a91062 0x224446c840b10e2 0x97401887690c12) (w 0x214c46c814d111e 0x20d417d8d428063 0x1e6c4488077863a 0xc646c88530062))) (q (q (w 0x350a0a6c6c50941 0xbbc70941af863a 0xd86405883085df 0xd9c4c1832b01ae) (w 0xdcc39c891b0dbe 0x15c44478125063e 0x15c444783a711b2 0x3ac1b0440b91b2)) (q (w 0x4941b9889d111e 0x102c39c891b122a 0x2721b0c03111b2 0x35412581a70432) (w 0x1a6c350892d06ce 0xdcc07582131d7e 0x1d2210cc125063e 0x128c1b386830e4e)))) (q (q (q (w 0x350c32386f505ee 0x1cf406889190dbe 0x86444787390e82 0xc7c092836110e2) (w 0xc61b988d90062 0x1f4008848307e1 0x32c06780c11696 0x1d040e481590946)) (q (w 0xbd4032812506e6 0xe344ca81588197 0x4941b980cb019f 0x50c19540cb80ca) (w 0x35c0748325138e 0x5643a081c88287 0x32c067894f0286 0x32e092837300ca))) (q (q (w 0xc7c0658d4301a1 0x2bb42cc86308197 0x92c09740cf86f2 0xc7c1b98a930982) (w 0x8661e5809c8287 0x1f1a1b0c2c90af9 0x6be0308065035e 0x2721f8c51b0b35)) (q (w 0x1ce44a3440b80ca 0xbec4b8440d91c2 0x35c405f80628943 0xdcc17d83e280c7) (w 0x354205fc21d00c2 0x25c454482cf06be 0xf8e35186b506e6 0xf8a25ac37314e5)))))) (q (q (q (q (q (w 0x10346a188390c12 0x1b9c40540bf817e 0x13a6065889687c7 0x238405f87c70ae2) (w 0x320a05fc40d0e36 0xc74123820b035e 0x1b7c1b980bf001e 0x299c44b40bf881a)) (q (w 0x9fc16784b48a0f 0xca40ef88390506 0x225c3e3808d0ab2 0xc4c18f831d067e) (w 0x10341b986b505fe 0x234127433f80d6 0xcfc6a181d10ab2 0x26620e8c40d06e6))) (q (q (w 0x2504189889705fe 0xbdc453433f817e 0x1f1c1b9833f10f2 0x240a19fc31f063a) (w 0x15162068d43011e 0x35c07d8721112d 0xca45f68e928b37 0x23e43f5813b0e42)) (q (w 0x2fc4a0891111c2 0x77c6d388970b4f 0xdcc00b8a410506 0x286a2e7c065011e) (w 0x350c032837305f6 0x15240bb4611881a 0x1a1c4b286c50c2e 0x5640e480bd0a6e)))) (q (q (q (w 0x253c74880eb1016 0xdcc3e389e5024a 0x23c52080650dbe 0x173a05ec40d1a86) (w 0x21e430880bd000a 0x15142068d43017e 0x1f1c10984e8817b 0xfac17a8d790506)) (q (w 0x350c0478065017a 0x23841b981d1067e 0x103205ec40d0e36 0xfac3e340eb87c6) (w 0x6bc6a18d89171a 0x10341b986df125a 0x248c2cd89fc83a3 0x2b5c44b86f51d7e))) (q (q (w 0x2fb431681fb128a 0x23841b98347158a 0x1b144914283881a 0xdc03a84b4867f) (w 0x225c06587c71072 0xa0c4998833067e 0x92c123827104d6 0x2444206871b11c2)) (q (w 0x1d60fd85a6806f 0x183400b814d112e 0x2f405f89410bfa 0x369c28388c884e3) (w 0xc7403b844103be 0x103436f892d11c2 0x20cc13843e386e6 0xdc49683e30f8e))))) (q (q (q (q (w 0x250405e85fd0c1a 0xdcc20686df017e 0x2fb40ef828284e3 0xdc1f182711266) (w 0x24442fe80bf1282 0x1da01bc0bd0c1a 0x17c25a4207840e 0x20e417786e700fe)) (q (w 0xdcc06581af0f8e 0x17e206871b11c2 0x81c02f8eb5112d 0x24b43e3405f881a) (w 0x81c02f826b042a 0xdcc05e803710f2 0x12d201bc40d0dbe 0xbdc1b982ef0e96))) (q (q (w 0x16442d786251072 0xbdc006894d10e6 0xff405f894106e6 0x21e420681af006e) (w 0x3601b8a6d07ea 0x119423e807d1291 0x109c69a842a80bf 0x9ac34340bd800a)) (q (w 0x2f423e847900be 0x24b46a1806505ea 0x21e4006831f129e 0x2fc20686df06e6) (w 0x9a4343400d806e 0x2f423c847d04d6 0x103418f8d4300ca 0x17e01b8373017e)))) (q (q (q (w 0x10a2065c0ed12c9 0x5dc02f80cb02ce 0x280403280bd08c6 0x4944a780eb1a86) (w 0x10341b98005063e 0x368a02fc037017e 0xdcc0b340bd8d7e 0x23c01b805f14da)) (q (w 0x2502065c40d1a86 0x225a03ac0bf00ea 0xdcc06580750676 0x5c536824f001a) (w 0xdc02f83f50066 0xd7c6a88838801b 0x92c02f83f5001a 0x1caa006c03706e6))) (q (q (w 0x320c33b872f0d62 0x9fc13c86df05f6 0x3449681af14da 0xdc20686df06e6) (w 0x77c6d38506801b 0x6bc22088c91906 0x34007831d048e 0x103436f88e106e6)) (q (w 0x23241ce8878801b 0xc74123844103a2 0x3420688e106e6 0x20e41aa8878806f) (w 0x17e1cd839d112e 0x21e441c86e714a1 0x3402f88c9006e 0x251203ac40d11c2))))))) (q (q (q (q (q (q (w 0xe9c1d5889713aa 0xdc02f88c900ea 0x238420686df001a 0xf344ad400d86e6) (w 0x15d4525873911a2 0x27201bc12d0626 0x363c4fa8af31a52 0xeac01b89c70366)) (q (w 0x4b44f882a5074e 0x34a201bc3730dca 0x113a02fc82515e6 0x1b9409689f10e72) (w 0xe340ac8a2f06e6 0x363c04e80651452 0xdcc0968ab10796 0x38c43ea40758dca))) (q (q (w 0x221c4e38b290286 0x1b9409689f100ea 0x15a4468407586e6 0x1ce42e48a290082) (w 0xdcc12e803700ea 0x3b2c00e4037825a 0x15ac02140419102 0x1f92020c25d0082)) (q (w 0x38e44e381431c62 0xe6c1cf839d0082 0x4b44f8803706fe 0x1f9a01bc3730dca) (w 0x382c43581431c62 0x4b44f8837f0742 0x10601b83730dca 0xe340b087370a35)))) (q (q (q (w 0xf2c475809d00ca 0x22f45588a291b1e 0x4b41b988890082 0x20aa020c0370dca) (w 0xcec1d28da90bee 0x1df435f8b5b003a 0x4b44f880370082 0x5da01bc3730dca)) (q (w 0x69c2a383ff1452 0x130409780d51a46 0xdcc739851b025a 0x1f9c05e8e3a8083) (w 0x146c29680150082 0x292c5ad824b1ce6 0x27c418989cd195a 0x10e1b986e5025a))) (q (q (w 0x4b41b98d511055 0xcbc642805a80eb 0x179447284011d66 0x9e414081df043a) (w 0x279c67782ff05a2 0x1d404880970496 0x14b429388d911be 0x5640af84ff0a36)) (q (w 0x4b41b9801700c2 0x22243eb80370dca 0x5402040378086 0x39cc125824f0a5a) (w 0x1f9c18f8acd04f6 0x1b9409689f1006e 0x3a4415403786e6 0x20aa020c00d006e))))) (q (q (q (q (w 0xdc02087e701ea 0xdcc372812d13e2 0x33ba01bc741001a 0x13dc6a784890392) (w 0x1adc01b851b1586 0x1b9409683730eba 0xd744f34041801a 0xdcc6a78d610392)) (q (w 0x146c02086e5025a 0x7240b04043801a 0x545b5407580ca 0x279c04e8811035a) (w 0x2a4c125824f00ea 0xdcc28d80431586 0x10400686e5025a 0x1ce4450400d806e))) (q (q (w 0x4844b887e4806f 0x10e1b98a410083 0x350a020c3730081 0xdcc18e820b1a92) (w 0x16a449687e5102e 0x2fe1b988a10dbe 0xc7c092805f1a85 0x228405f82470fca)) (q (w 0x133c2b7405f86e6 0x1ce402f40bf80d6 0x17041ea807a80bf 0x7040ac8033006e) (w 0x205c02080430252 0x142d4874106e6 0xce02f821d00c2 0x304460582491a01)))) (q (q (q (w 0x92c52082788083 0x34b40b181c9013a 0x10e1b987410192 0x1c0218a6d09b5) (w 0x1d04064815f024a 0x1ddc44f400786e6 0xc746a188a10e6a 0x4940e480070fca)) (q (w 0x3241b9815f02c6 0x27fc21340078e82 0x32435e8bb309b6 0x3c32021c06100d6) (w 0xdcc36f8d7d125a 0x10c6a5405f8496 0x17c45080330e82 0x572021c00700c2))) (q (q (w 0x10c04e81290382 0x3241b9800700ca 0x350c01b40078e82 0x3b43f2831d00ca) (w 0x227a021c00701fa 0x1a9445087351446 0x1d40b089e71a86 0xc743a080c906e6)) (q (w 0x1c07e80ed0fca 0xb340ee405f8086 0x1c941fe8f2b04f2 0x27412380c90d4e) (w 0x1f9402f8129063a 0xdcc00380fd01da 0x1d04019889b0086 0x1364357871280eb)))))) (q (q (q (q (q (w 0x9e40ef8a1f07fa 0x32403a8a1905a2 0x1cd444f86bd048e 0xc746a188a1013a) (w 0x1f9402f812901f2 0xdcc00380fd01da 0x10e3a080330086 0x168c0a782dd0919)) (q (w 0x139404e80430bbe 0x3b43f28247001a 0x17c094800701fa 0x128c064852e8087) (w 0x1c02f814b0086 0x121c34840078e82 0x1cbc358872b0e5a 0x228436f87411a86))) (q (q (w 0x72429740438e72 0x1f94118892c80bf 0x5440158aed13e2 0x562015c00d06e6) (w 0x10bc02f802b163a 0x1d342ac888f0a02 0x128c04686d50182 0x13941b989031482)) (q (w 0x3444a84af1136 0x1c39c88a10dbe 0x724032808f0066 0x29ba003c7410086) (w 0x1cbc35a836302f2 0x3427283731a86 0x39ca015c24f0bbe 0xce1b883130a36)))) (q (q (q (w 0x10ec2ed84370b41 0x129c28940438aaa 0x1d630680be80bf 0x279203dca0b08d9) (w 0x290452d809d00be 0x18ac013405f8c1a 0x148c4dc40278c4e 0x306239870c817f)) (q (w 0x32e37c84bb18e1 0x356078810308c1 0x138a075c73d10d5 0x37e441140ed8d7e) (w 0x219443587cf01da 0x4dc0468e8081db 0x208a07ec4990112 0x1c8c2704045808a))) (q (q (w 0x4be35786f70df2 0x11409bc7391105 0x21ac43280ed10ee 0x3fc578805c808b) (w 0xc4c1b78a4d0682 0x12e425e86a90d8a 0x13bc39c8aca80bb 0x2dc06740ed90d6)) (q (w 0xac17d89f8816f 0x39405b402b8bce 0x27241948b0d1dfe 0x21b43e48871086e) (w 0xc0c192886b138e 0x34272804510d2 0x3b443b88450f9e 0x18c25a40cf90fa))))) (q (q (q (q (w 0x202c13f87ad0496 0xcac41181df01ae 0xf5c508808d14ce 0x21f4067806b0c16) (w 0x220c1b988690606 0x11419289c70e72 0x1f3c00684e510d6 0x18e0768877108a)) (q (w 0x1bc411484071db5 0x16443aa86990de6 0x77c0f587b71dfe 0x1f24035802b0652) (w 0x12bc65c804710da 0x3428180450606 0x9b409a402b8f9e 0xac43884370be6))) (q (q (w 0x34272850300c6 0x21dc39c87cf1106 0x1f2443489c701da 0x21ac0228047064a) (w 0x110409b402b908a 0x1d4a067c24f00c7 0x33a076caed06c2 0x18a067c3730636)) (q (w 0x21ac0678aed0462 0x341b9802b0636 0x23c02f4063908a 0x1141928d431afa) (w 0x16a41b9802b0636 0x234031887100d6 0x17e422800d09ca 0xc1418380211cc1)))) (q (q (q (w 0x861948d2719e2 0x17e435805f026d 0x93c2fd898f0131 0x18c438805f0bbe) (w 0x17e42283730056 0x3524508821d0f59 0xdcc496809900ca 0x21141b9898e80c7)) (q (w 0x289c10c83628133 0x1eb41058298819f 0x33c0948125013a 0x1a9c34d8a890132) (w 0x21141b9802b00c6 0x21f4304805f10fa 0x21f2031c84500be 0x266422805f0c12))) (q (q (w 0x1eb2067c73910d5 0x220c4a78d430942 0x18c1238099019e 0x21141b9805f10fa) (w 0x341202fc02b0636 0x18e06c857d060a 0x17342e882c9047d 0x4a638088988133)) (q (w 0x1f3c43b8dfd0055 0xae075888100be 0x26ea02fc52319c1 0x2b8c43440eb8d76) (w 0x34436f8bed0cea 0x97470c886b0e72 0x4d6015887d008a 0x4d443881731045)))))))) (q (q (q (q (q (q (q (w 0x1cf4440874112ae 0x193a09ac7cf10d6 0x18945e78a3317f2 0x1bd409a88771a56) (w 0x1ce43a080d11102 0x21ac022802b0e7a 0x11618e86e88057 0x158209ac62519e1)) (q (w 0x17e460c41438946 0x53e1868c7c8297 0x54636885ef1361 0x98a0b0c30d08d1) (w 0x79200cc019003e 0xb7c37041679e0e 0x3c0c163824082ef 0xc0408b8aef0b06))) (q (q (w 0x2fe36e80be82f3 0x109a0d7c55b0b01 0x1a8c66441b389a6 0x74600183428383) (w 0x6ca067c0cf1595 0x28f20d9c4e114c2 0x1ca2103ce9f01ea 0x28cc241854b0ce2)) (q (w 0x1c4c0e287150d36 0x1d442242199046 0x140c1368871159e 0x1f3c0ec8879011a) (w 0xac43386d10f92 0xae1dd85e70e36 0xac067c0cf10ed 0x21f438a8a330906)))) (q (q (q (w 0x1d0409b86f51cb6 0x8643e7402b89c6 0x21a439c8a311106 0x1cf444087410056) (w 0xae39e8881019e 0xf72067c3b706a1 0x148c26e41378112 0x216c57242198972)) (q (w 0x1a4c1c342298d82 0xae015886a847f 0x6a62a381a90ac5 0x4e625e84b90271) (w 0x376a08cc55d0231 0xe844ba424181c6 0x9260fd85b6848f 0x35c0fd85f31035))) (q (q (w 0x9ae06b824684d3 0x288c37d89571199 0x9a6015826904d6 0x255c38a86eb1445) (w 0x1b94022426b8d7a 0x10f4134826a84e3 0x2f6c082826a84d3 0x237c21e82690d7a)) (q (w 0x9e65f18bba84d3 0x4ba13dcee30e29 0x91c5ed412f8d7a 0x4bc46280d7020a) (w 0x37f451186f70df2 0x237c35e802b1886 0x414123888e825f 0x37f413588c101ae))))) (q (q (q (q (w 0x237c134802b025e 0x5746ce815e825f 0x33606684e082bf 0x1b2a123c4990849) (w 0x180c3264269837e 0x9fe1658ec484d7 0xa0627581990b15 0x15f43c084b70116)) (q (w 0x1734164803f0132 0x215a04cc6cd085e 0xa0e42c87ff0f1e 0x9b214cc5231359) (w 0xb1e2c8803f0e72 0x264113809f0e5d 0x19541188509110a 0x26621786cd0b9a))) (q (q (w 0x18bc156828106ad 0x17342d784431d7a 0x164436685f3007e 0x7a43a0842f0a12) (w 0x1b342c885cd0592 0x294576842f0be6 0x27bc21785090be6 0x2a40a3403f9d62)) (q (w 0x254a052c051088e 0x210a054c937142e 0x2624015409b8136 0x89e78b802a828f) (w 0x213a140c3cf0725 0x1cbc39642ad946a 0x225400d8802859b 0x26842cc818085df)))) (q (q (q (w 0xbd611c86d71362 0xc3606d85570671 0x1b542178c9b1539 0xa5415e8cf4865f) (w 0xaa14ac6d30786 0x1d6c4d642bd96b2 0x1af467086dd08b6 0xa2615f828886a3)) (q (w 0xbba15fc7e30211 0x2222177c4cf0112 0x85c01543558e7a 0x205400d8932842f) (w 0xd764c8802a86af 0x4c004801107ed 0x83e107802a86bf 0x223a1b0c1c50f71))) (q (q (w 0x116c177889704da 0x22843e685610a5e 0x3d7401543638bce 0x128c341858505be) (w 0x10c1188cc1013a 0x1944423870f0d3e 0x249c46b889b04d6 0x1f2c21d845b0906)) (q (w 0xe1e37a86030776 0x120c05d88d70d05 0xe3637a87290e56 0x199c1c6869b17b5) (w 0x1b3438d83630fc6 0x200c4ab889b070e 0x116c0ec43638036 0x1264447826d112e)))))) (q (q (q (q (q (w 0x1f3400d880306c6 0x179c36686f50e36 0x7661c389571136 0x200c1bc85830131) (w 0xbbc0648897111e 0x7c40f4858d00be 0xac241802307fa 0x191c46b8a650b5e)) (q (w 0x225435e8d2b0c4a 0x164437a888b03b2 0xe1c4ab889b0bce 0x2f9401540238e82) (w 0x76624c82be8133 0x2ba20f4cf571ea9 0x4b473d42bf8d9a 0x6c401852d13ae))) (q (q (w 0x38b435086bd112a 0x31d4394866703d2 0x8a0f4c6f50dba 0x225c44488950a06) (w 0x223c28a802285df 0xbbc444889503d2 0x1af434d872d104a 0x102413b40238d3a)) (q (w 0x7a607082c51806 0x1a1c13bc6430055 0xaa162c2df05ce 0x88401542ef8956) (w 0xd8e2ed87f28443 0x20221c3c45b0775 0x2d3c015438d8e7a 0xe767a7881e8737)))) (q (q (q (w 0xafa1cfc6410d11 0x139c04642bf885e 0x351401143a188b2 0xeec2c887130d7e) (w 0x18dc01581570906 0x1c5431286450c8e 0x8e37a89731032 0x8c40f87391011)) (q (w 0x55e39c839c8047 0x2e21cec0e518cd 0xc5c6e940b9879a 0xeae0b08cc4874b) (w 0x20241c681571039 0xac2f4881e82af 0xc041a28a97077e 0xefc6758806877f))) (q (q (w 0x55c40185eb1032 0xefe779802a82af 0x55e0ab838d1039 0x6021c6c5eb11c9) (w 0x4f400c8c6d0586 0x307465e413d827e 0x116c49843cb8bae 0x10b44a084b10dba)) (q (w 0x174c1d8810d022e 0x16444aa8b7506a6 0x8e42f786d10d2a 0x55c39a873b02a2) (w 0x80c0f480a887af 0x44c01d85eb05ea 0x6da054c2391342 0x1e5c3a382030032))))) (q (q (q (q (w 0x11ec24541b78f26 0x178c5e7809f0d0e 0x10c421e85050152 0xf2c16f82c3036e) (w 0x44c2cc859712a6 0x17ac2e9803b022e 0x257c4d083ef02a2 0x17bc12e86d11656)) (q (w 0x24da054c51f0472 0xe3400d8dbd017e 0x43408b842d1282 0x257c4d085eb0ba6) (w 0x8e42f786d1068e 0x2a60ab83d70152 0x255c48c88fb1289 0xbd64ab80a883d3))) (q (q (w 0xbd449d801b11d1 0xee447442f582ae 0x18144ad85ef12be 0x7a44a2843d002a) (w 0x2a44ab80a905ea 0x22e04582ec83d3 0xc9c20884750181 0x1e443bd820501c6)) (q (w 0x112400c8755163e 0x15405380ab156a 0x22c1f28ab4814f 0x15fc28280a7027a) (w 0x44c01d82390bde 0x6463040a78586 0x1e5c3a382030096 0x44c05384310f26)))) (q (q (q (w 0x8e401d83cb0586 0x181c22b40a78bde 0x2ae27f8c5b0932 0x26bc05f87351745) (w 0x27c03680ab0f3a 0x1e5c3a38203002e 0x13fc29084310f26 0x10b41e582c3014e)) (q (w 0x434089868f0b32 0x5442e9895f0076 0x1b4459589a107de 0x16a411c85ef04ba) (w 0x1b60ab81e90152 0x8e42f781171341 0x2a42d480a68157 0x5442cc895f0d1e))) (q (q (w 0x1b428f85d31656 0x55c36883ef0156 0x29e11c85ef1342 0xec09e851d0115) (w 0x2512045c2c30226 0x14f435086bb09f2 0xff45c788ff0b8a 0x29c703808b092a)) (q (w 0x1542bf850503be 0xb0c0db8431087a 0x163c2cc842d0796 0x257c01d810d0226) (w 0x26841f781510ba6 0x8e42f786d11656 0x2ac036851f0152 0x36f4472406d82ae))))))) (q (q (q (q (q (q (w 0x257c2f583471e9e 0x2f3c38a408b8bde 0x22c44d88e51c7e 0x22e0a886950bd6) (w 0x17ac045873b12a5 0x29e4ab88e88117 0x22e3a0808b0e76 0x2552054c5ef12bd)) (q (w 0x131444a40ab8bd6 0x191c0a38940817f 0x2502060c6250c7e 0x30606085eb01d6) (w 0x10bc48a81731079 0x8e42f786d10ba6 0x174a075c08b00da 0x255c075413d885e))) (q (q (w 0x120c26f40eb8bd6 0x30607580c0828f 0x30606085eb1671 0x255c075c73911c9) (w 0x373a060c0c10bd6 0x9920abc3950d46 0x115c02488e9058a 0x12642f589530c0e)) (q (w 0x251409e8919099e 0x8e42f786d10182 0x126046808b00da 0x306415817311b1) (w 0x4f4045806d0e7a 0x6de36885ef0472 0x7a624c86070d0d 0xca44bb81f30755)))) (q (q (q (w 0xea447042038602 0x1b440a885990406 0x23e4036813b0472 0x6de02481b70fd6) (w 0x80e024873d11c1 0x6de0db83550091 0x133462f8557031d 0x6434a8a9102c2)) (q (w 0x140c257815109a2 0x8e42f786d1068e 0x3f422883fd098a 0x23404584990c0e) (w 0x660db82030092 0x17bc11c813d12d1 0x133c00c40fd8da2 0x124045806d01fa))) (q (q (w 0x1cf447240198406 0x6602480190bd6 0x116c41581c50a69 0x255c474873511d6) (w 0x22c00c851b11ca 0x3d34258404980da 0x3441a28acf0762 0x17ac02487390e7a)) (q (w 0x12604580190602 0x221c45087010961 0x2a456783b10772 0x2224024808b0032) (w 0xecc51d40498092 0x256a054c309068a 0x12439e86c31d4a 0x2ac05488d311d6))))) (q (q (q (q (w 0x22f479788e88157 0x2a405587390e6a 0x146c66f40498092 0x64024845b00da) (w 0x28b401540198116 0x2294006884c8093 0x22e158802a80db 0xaa054c19b0769)) (q (w 0xa6c0ee40ab851e 0x35f2068c5a5048a 0x155c0eb40fd8626 0x1c340738a8b0aa2) (w 0xe0c14382a7018e 0x7e419586ed0702 0x27aa063c32903ce 0x16443a940e78d6a))) (q (q (w 0x26040c981ce827b 0x7bc44982e905c2 0x15fc28285d71786 0xf120a8c23900aa) (w 0x10c4406871d0336 0x6c34a83090ba2 0x63e165878b0f26 0x44c0c082e9072d)) (q (w 0x1d1c165818f06a6 0x78411c8b2b03de 0x174408b84308227 0x1e4c0898b75069a) (w 0x2cac0f781e10e8e 0xc2c0c741138472 0x12c229889306a6 0x44c13188ad18f6)))) (q (q (q (w 0x2cac00c851902a2 0x12e36882390bde 0xaa089c6dd0b11 0xbdc01541518426) (w 0x63e111802a8303 0xaa0c9c21f0055 0x85401541b7841a 0x75e323802a839f)) (q (w 0xaa0eec6490055 0xaec01541e18c72 0x80e159802a83df 0xaa102c2a50459) (w 0x20c015407d80fa 0x83615a802a8107 0x212109c2a505f9 0xa4c0154085854a))) (q (q (w 0x1fe03f802a842b 0xaa10fc2a50ca5 0xa5c01542238c76 0x21e1528086845b) (w 0xaa122c2f90055 0xa440154263851a 0x1e603c802a84cb 0xaa143ca470055)) (q (w 0x28d4015428d9642 0xa4669e802a851f 0xaa149c99d0055 0x2b5401542979b5e) (w 0xa9e157802a8537 0xaa157c2a51c49 0x294c01542b19d52 0xad61528a148567)))))) (q (q (q (q (q (w 0xaa15dc2a5138d 0x273c01542c38bfe 0xb2e6cd802a858b 0xaa170ca6b0055) (w 0x13ec01541d583aa 0xade15b802a85db 0xaa17acdcb0055 0xa7c015401d803a)) (q (w 0x69615281a4853f 0xaa17bca0f0055 0xa946f742f987ce 0xc2e3a1802a85fb) (w 0xaa193c7fb0055 0x22cc015434592a2 0xe06504802a86a7 0xaa1c1cb650055))) (q (q (w 0x4c4015438d92c6 0xe5e604802a8263 0xaa1d5c8cb0055 0x362c01543b58c02) (w 0xf2e746802a878b 0x4ba1ebc5850055 0xa9403d412f854a 0xa96453802a80f7)) (q (w 0x20aa015c2ad0055 0x1cc1e2406f80de 0xb54168808a855b 0xf760c983f885a3) (w 0xf8e4a28d971231 0xc640c9833310dd 0xf9641f87c08667 0xf8e45c83e31039)))) (q (q (q (w 0xf9e008800907c9 0xf7617b83dd0685 0x20121f5c8f709c2 0xfbe45288af0036) (w 0x17d4200851503c9 0xffe3048dcc83cb 0x8321f3c01307cd 0x3c0a0bfc8cf02fe)) (q (w 0x9a40a14409822e 0x1ca43968667146e 0x2ee05d86828287 0x1036407801b121d) (w 0x24ea208c1d71a55 0x33a212c81d0036 0xf8c43040cf8236 0x10a60c0804c87c7))) (q (q (w 0xa6a16bc25f05ad 0x14e2215c31901e6 0x10b629785610a56 0x26204dc09b18dd) (w 0x120c1b5443188be 0x111e26784de8883 0x102224c73d1055 0x6642cc85970eda)) (q (w 0x21cc2c0832f166a 0x20b43e188311986 0x210c36f89b50d9a 0x12bc28184491082) (w 0x6c3fe8827001a 0x139404680751056 0x209c00d87fd001a 0x1872020c82b0e72))))) (q (q (q (q (w 0xf4c6af444f8dbe 0x14ba228c6df0fc6 0x1cb4241836b049a 0x93636f83d30cd6) (w 0x93404e849d0a5d 0x6c3fe84cf08a2 0x26d439c8843089e 0x93641584491082)) (q (w 0x1a542cc876d0655 0x16041978b350332 0xfc441c84af1986 0x93441880150a2a) (w 0x1f0c02088210bde 0x6c3fe86cd105a 0x1b7c2248841136a 0x20ac39c8843104e))) (q (q (w 0x78c18283288083 0xb9617288dc83c7 0x10641587410081 0x22d2182c7411055) (w 0x82403b444f86e2 0x1f8c032844f13fa 0x26d405e80fd1a86 0x1ff41b883130d7e)) (q (w 0x2104413882b0036 0x30845ab40778892 0x12bc2c0832f0b2e 0x5428a83f11072) (w 0x20842f7824d1062 0x104412830500ee 0x6c3fe88270dbe 0x210c2248841136a)))) (q (q (q (w 0x2102020c82b0e72 0xb1447940779e5e 0x1dc4128731166e 0x1044108acf1052) (w 0x2f622488411056 0x112442089b512e5 0x75c42040fd9056 0x21044da870f0892)) (q (w 0x3f441e89990892 0x82641580410602 0x145413687951071 0x1b343e18831002a) (w 0x1ce4421801b0ffa 0x3f441e85e71056 0x82610486a10d36 0x266410481d70851))) (q (q (w 0x10418080fd107a 0x10605e84491082 0x209435f83c71055 0x10622488410082) (w 0x2b1424184471061 0x18dc3228c3106d6 0x1124420801b0ffa 0x189441587391086)) (q (w 0xdd436d40418082 0x20ac3a08040817b 0x1a6c0f883be8083 0x77c512872b107a) (w 0xee41f0884304c2 0x112442089b50762 0x20a411c85ef0082 0x6432a882b159e))))))))) (q (q (q (q (q (q (q (q (w 0x2d5403b88248413 0x112456788290412 0x1efa03bc82b1042 0xdc41d589d305de) (w 0x2f0450686bf0626 0x2e451742099056 0x1ff41df818306e2 0x60e0c180988173)) (q (w 0x209c10480b90d7e 0x210400d87fd00ee 0x1de020882b0892 0x1dc05e81830081) (w 0x20ac00d87fd06fe 0x399a05cc4491082 0x1afc1ba8ebf072e 0x2e45e08a0d02a2))) (q (q (w 0x1124420804100ee 0x106415801b0ffa 0x20ac39c8e2d1085 0x1aec218883c80ef) (w 0x20a403b86bf104a 0x210c0eb826a80ef 0x1bec0208ec10e72 0xdfc3fe80bd104a)) (q (w 0x20ac00d882100ee 0x77c61887b48173 0x1aec16183a70652 0x209418080b9107a) (w 0x20ac00d87fd017a 0x1dc1bf80411042 0x2f64ab883c8173 0x210a08cc11906b5)))) (q (q (q (w 0xc420c1c6030ee6 0x2092104c3011972 0x30dc08d82091e5e 0xec451b855b013e) (w 0x1dcc42188990776 0x2e403b86fb105a 0xe1a04fc041017a 0x10403b86fb060a)) (q (w 0xd6a08dc09f1072 0x1a3c37789870c5e 0x18a405486590e3e 0x1ecc3b883af023e) (w 0x8d44c0874f0f12 0x2a65a888ef0466 0x9843b880a303b5 0x7d41a5811f08ce))) (q (q (w 0x13cc4e081568147 0x10d424d852d0c4a 0x14c05088310552 0x18a4174828b04ce) (w 0x26043c28789075e 0x28c78182950466 0x2a41d883c10786 0x7d407180dd0ffa)) (q (w 0xc045a48afd1972 0xdfc383882d0f86 0x2e42fa86d10df6 0x27c41c80771632) (w 0x2f408d88430e72 0x2fda029c0410306 0x26dc38883bf0b1e 0x2c6402988250d7e))))) (q (q (q (q (w 0x2e405e85f50306 0x14e03b86fb0082 0x10439c80571085 0x20ac03b8053104e) (w 0x14e12f83d68083 0x58a02bc1f111e9 0x210203bc0fb00c2 0x3c2a020c0410892)) (q (w 0x3fc0798107107e 0x18dc22083ba813f 0x184c69588430c8a 0x1cf442087410e72) (w 0x2864158041106e 0xd0a051c2770fb9 0x18dc03340a98626 0x10441b86bd1376))) (q (q (w 0x148c1a8801480cf 0x1b7c39440b98c0a 0x160c3a988270caa 0x32404487fd1062) (w 0x19c41c84830b1a 0x1af437a89bb0172 0x10441b873d1082 0x2842c886cd1056)) (q (w 0x20ac3a080fd107a 0x153a020c82b145e 0x187c4a240678c1a 0x23c09c40a1903a) (w 0x414020408f80e2 0x2f636183a48173 0x3ee12882631705 0x58c0ae806514dd)))) (q (q (q (w 0x71402040658fc6 0x102082c78301fb 0x3e4020411b825e 0x46e1d3811a81f3) (w 0x136c134803505a1 0xfe4081807f064e 0x126153804914d2 0x333a08fc23b0571)) (q (w 0x2f8c124412f8e72 0xf2209cc4010be6 0x23620abc58f0b22 0x1ce409781730272) (w 0x4e604d87370082 0xd020aec64f0135 0x1020c1c6c31d2a 0x10bc63b40f781ee))) (q (q (w 0x8264d1804083b7 0x26a119c1cf05e9 0x1ac435588b10e6e 0x8ee39c809a846b) (w 0x70c0e281bd0469 0x8d6055802a838b 0x254a124c355113d 0x73c045424d8e7a)) (q (w 0x94601581cf871a 0x1fc07a81c50319 0x28dc1c48d8284c7 0x16f42108cd684d7) (w 0x267a145c6a30d6a 0x3a9442682ff055e 0xc5444482630d46 0xaa621e80c0852b)))))) (q (q (q (q (q (w 0x23943f886090515 0x29a2145c4c71d76 0x1cd404d42c38192 0xb0c46f828b0906) (w 0x229435b86a30552 0x23a439d88e9055e 0xc6c444829512f6 0x98e1318321062a)) (q (w 0x81c0408dbf0011 0x71407a86b10d46 0xa2e11d8262840f 0x2d8c24180810011) (w 0x9ac13186ab0e82 0x20607a81c50516 0x1ac4355826b0e59 0x71407a823b04c7))) (q (q (w 0x333c04d426b8102 0x2040e280f504c6 0x1fd2040c20704d6 0x1a8c3f3873d1c5a) (w 0x71619083230102 0x1a8c39a8ea50fe9 0xc8404081c50136 0x5cc02040818646)) (q (w 0x7161ab88e082e7 0xfa05ac0b511bd 0x103446c42078802 0x9ae1ac87d884c7) (w 0x102145c6f50ac2 0xb0e2b0829584d2 0xa2e14582c58122 0x1294168ca230f4d)))) (q (q (q (w 0xf9c43f828b0dea 0x126400a825f1ba2 0xba637a83bb0516 0x16443a9887f11c1) (w 0x23945ea88d91202 0x5412f8dd105d2 0xa2c4b983bb0932 0x44c16842e98dea)) (q (w 0xa2c25282e90caa 0x1b7c16641138dea 0x1a6c33889ba859b 0xb4637a872d0b8e) (w 0x39f2103c2071cf9 0x69c2a68e09027a 0x199c4dd809d0d42 0xd6439486550ce2))) (q (q (w 0x146c3a4894305a2 0x12644b982cd0226 0xeec145825f0946 0x2152089cdd10dea) (w 0xc3c021813d87b2 0x15ec2f982070c06 0xfdc26780c91c2a 0x4470483e707f6)) (q (w 0x30f45ef80130012 0x25cc38a864503ae 0x1bd4089845b0906 0x179409e41139ba2) (w 0xfdc3328043061e 0x4c004801107f6 0xe1c2418c3d17be 0x374437a86030776))))) (q (q (q (q (w 0x9aa021c1d70c8a 0x4f624185350072 0x44c6e886f51cfa 0x29940d3c6450c7e) (w 0x1d2103c0430c4a 0x441f3885507ee 0x37440a380130012 0x2fc5628748828f)) (q (w 0x2fe37a84830196 0x38542f08ac50fb5 0x2fc00980090022 0x81c4c481fb028e) (w 0x18fc31281131ba2 0x10c0d381d70c8a 0x10c09e8bd48087 0x44c6e886f50c8a))) (q (q (w 0x6c42b40438e2a 0x1c6408d40bf909a 0x32e0fd8cf10f32 0x293a089c1f117d9) (w 0x4ca09ec7e30a36 0x10c04d8dd11886 0x51e0df80408267 0x1ce4444813911bd)) (q (w 0xfba0dfc0eb034f 0x2134118824f0812 0x32c2f385f50996 0x1ce409d888911c2) (w 0x132a135c0eb040f 0xbcc16780bf1312 0x9ac295854d0ed6 0x19ec33981d70c4a)))) (q (q (q (w 0x255c51180eb0e2a 0x1a6c34f80430136 0x1be438986bf0d42 0x69c011426b8266) (w 0x75c07586bf04d6 0x1be438a8a230e26 0x10c04d813312ae 0x9ae09c8098834f)) (q (w 0x3ac39c888911be 0x8c021809b12ae 0x3243d08c708517 0x1be4011828b0976) (w 0xa2e0d3813312ae 0x81a166c7ef0265 0x1a6c216852f09ce 0x19cc33e867b0d3e))) (q (q (w 0x1be438a87130c4a 0x3ac145813b034e 0x26c0998957059a 0x1be461780990086) (w 0x370c09941a78266 0xde01b8888840f 0xdc0fd84f10541 0x139c5f1809b01d6)) (q (w 0x19e434f84ca806f 0x197412a87150e26 0x13cc1348499002a 0x12fc37285350a62) (w 0x956099852b0df2 0x222446c86250481 0x3ac05a82bb0e2a 0x95429184e7006e))))))) (q (q (q (q (q (q (w 0x255c020809902de 0x153410380430136 0x4cc29586f9097e 0x4b428d84f6806f) (w 0x12fc37280370046 0x14d201bc1330a56 0x26a12ac02301fa 0x10404c8bcd037e)) (q (w 0x255c01182550a86 0x6fe10380430266 0x1ce4444824111b1 0x17cc065424181d6) (w 0x3ac1208895121e 0x17942f385868483 0x954065888884ab 0x126429782690e72))) (q (q (w 0x6fc10381a70482 0x10c04d895701d6 0x26438a86250082 0x6fe09986f91446) (w 0x1e9a120c1c70081 0x126412a828b852a 0x32c0d381bf0a72 0x8c01b87150c4a)) (q (w 0x81c44488df0272 0x26c4ab82cd01d6 0x42c17e42a18086 0xb41028087001e) (w 0x14a404e8573092e 0x93c15084850a8e 0x9542f385f5109a 0x126431280cb0bca)))) (q (q (q (w 0x4e401185390e2a 0x3ac0df81a708c6 0x10c04d813312ae 0xb3446f82071112) (w 0x26c39c8099006e 0x2540eb402d8086 0x222407580230e2a 0x81c39c88a511be)) (q (w 0xb4021809b12ae 0x1ce444488df04d6 0x10c04d820701d6 0x4cc37c8a2312ae) (w 0xde24289b2805b 0x16d2021c7990e31 0x178c32e40878a56 0x193a065c6870d06))) (q (q (w 0x99431140eb8dfe 0x4ce21288e88217 0x6c1f380d50169 0x35606b8218816b) (w 0x1b0454241398656 0x147c1668c5a834f 0x75e0818040837f 0x24620dfc1bf1319)) (q (w 0x81e2fc8205805a 0x333a12acdf90081 0x2ae43114265805a 0x88e11183ca84d7) (w 0x16aa0c6c18d0081 0x32426e42a18d62 0x7041ee42bb8976 0xf72166c6c509ba))))) (q (q (q (q (w 0xb2167c6c50d6e 0x93612682d18e82 0x1cb2174c45b0135 0x9a429480ab16be) (w 0x1c0474783e5064e 0x69a024c2a70092 0x29c41af81b90d66 0x105c24c86071d02)) (q (w 0x4de36081370112 0x69e39e82d11275 0x26a0dcc0ab0501 0xe1c21b42818876) (w 0x40402042ef8dc6 0xb8e6b982e28203 0x1f42106c5d90419 0xf601d803d1e06))) (q (q (w 0x3a9c77f8d730651 0xbf612f8d6c85eb 0xa7e14f83830ba9 0xc1608180f10fe9) (w 0x1172156c3230559 0x8cc015430f8d3a 0x6746d6809d0156 0x1fd403f818b064e)) (q (w 0xa9c2128305055a 0x6746d6802a8467 0xc9c192807f0316 0x109418282ad0fea) (w 0xe9c63182a70752 0xe2c14f402b8082 0xab43fa830f071e 0xaa14fc2a7060a)))) (q (q (q (w 0x62c0ce829f039e 0xab43fa807f064e 0xa9c1d48425060a 0xae1d3804118c6) (w 0x5a43fa807f04a1 0x11bc11682cb0562 0xe9c153832508ca 0x10401580810752)) (q (w 0x8d404e418b98c6 0xb8448f81690106 0xa9c39f8073051a 0xea41d383250102) (w 0x62c0158c630082 0xa9c39f828c80e7 0x1fc05581ce8317 0x5ac0b487f5013a))) (q (q (w 0x1cc0c582e1054e 0xa9c015873f0102 0x1041d483a718c6 0x40c235402b85a2) (w 0x1ce153830b01e2 0x20600d8e5d034d 0x9a4147829716d9 0x137c3d084870906)) (q (w 0x3b2081c0890932 0x54302894502f2 0x1dfc02389190b22 0x3b63fb89050e8e) (w 0x3b407582970769 0x7fc0f5886101b2 0xc0c081832903ea 0x10400d81a70056)))))) (q (q (q (q (q (w 0x3ae39e823b0102 0xf3c0dc86a30091 0xf143fa832704d2 0x23441538073060a) (w 0x69c09d80eb1e9a 0x8ec04080410036 0x12612687410e7a 0x179c32a87530041)) (q (w 0x26c1e681290b62 0x7ec00d80470e72 0x234476088b90fee 0x1d04016873d08be) (w 0x12412689990d2a 0xf6c48c40738056 0xff42d989ef0be6 0x1cc4a2852309b6))) (q (q (w 0x6c0d381fb0e7a 0x1c8406b8741005a 0x12412689990d2a 0x4dc0df40498056) (w 0x6c0d385210a3e 0x120c04d40738092 0x3ae07880408103 0x21ba076c02b12b1)) (q (w 0xa9c1828327055a 0x40e4ab804881e3 0xc0c53381df0451 0x9bc22288d107fa) (w 0x18144a283e3085e 0x81c0398e070056 0x40c39e891900aa 0x4ec192825d06fa)))) (q (q (q (w 0x69c0248137002a 0x71c11941298036 0x6c0d3813b01e2 0x4a406f80b681e3) (w 0x77c04d89450146 0x299c58687390272 0x246407888d10606 0x1b042d48325026e)) (q (w 0x24143fb801b034e 0x1cf408180d90082 0x28e3a0802b0092 0x18c57783b7023d) (w 0x337427582c90d2e 0x1fdc039802b03b6 0x11c07685ed120a 0x1243a081371232))) (q (q (w 0x40c39e801b034e 0x9fc15c40638146 0xb8c0f3869507d2 0x4fc08a83310656) (w 0x24143fb80630282 0x3b401580d90bda 0x246402880a3008e 0x69c0248741026e)) (q (w 0x146081873d0036 0x29a44bb82711171 0x1b0425c852301aa 0x111402a805080c7) (w 0x17b40318945085e 0x246402080730056 0x69c0248741026e 0x146081873d0036))))) (q (q (q (q (w 0x4dc02882ef0475 0x6c0d380490e82 0x25fc05a829c80a3 0x1ce404d8e690dfe) (w 0x1ac435786a51a8e 0xff420e80510d5a 0x1cf402486c10276 0x146020801b034e)) (q (w 0x1abc3608ae71e99 0x14439e802b0476 0x18e00d81a70092 0x77c43086090b85) (w 0xc141988e770b3e 0x124360802b01ae 0x40c39e801b034e 0x1ce02880a30082))) (q (q (w 0x50c0ef8a6711a1 0x162c6dc855b11fe 0x138435984ad0976 0x160c45c86df00e6) (w 0x18c39c809b05de 0x2464028805f128a 0x40c0208741026e 0x11c02486c10e7a)) (q (w 0xd02024c01b034e 0x14634d86ab138a 0x1aa434d84a91961 0x18e01688e880bf) (w 0x6fa039c1a711bd 0x1b0c0e940a38a42 0x2de361883a816b 0x53202ec6af00b9)))) (q (q (q (w 0x167411140df820e 0x3c61fc8a4281db 0x186a081c18105f1 0x18243a241078a2e) (w 0x24e0058092822b 0x19a208fc6090241 0xc84098412190e6 0x1de1ba80768253)) (q (w 0x19a07dc20f01f5 0x1c144c5406785f6 0x4e618e82d28263 0x1d42087c68d021d) (w 0x182412d413f897a 0x50e35b81d08283 0xfaa0a6c4cf03b1 0xdcc03241798d8a))) (q (q (w 0x33e36c80ce80cb 0x76a0c5c6d50ea5 0xec3b6419d8daa 0x69e1b08e208077) (w 0x6ca0dcc6d504d9 0x1b5416341b38d8a 0x71e36c8432837f 0x162088cca70221)) (q (w 0x1c0404d405983ea 0x74636f809a839f 0x26a0e9c6dd0135 0x1bfc04d41d98dfa) (w 0x7fe301809a83b7 0x26a103c3cd0135 0x197c04d42238e4e 0x8b6333809a8453)))))))) (q (q (q (q (q (q (w 0x26a119c56d0135 0xf4c04d423587aa 0x9461e8809a8477 0x26a12dc3cf0135) (w 0x121c04d42698c1e 0x9be2e3809a84db 0x26a138c72b0135 0x1ca404d427f8e5a)) (q (w 0x26e399809a851b 0x10214ec71b0aed 0x5b4020416b82d6 0x5f60be804082db) (w 0x1020b4c1690081 0x20c020416f82de 0x3be07780408107 0x102074c0e90081))) (q (q (w 0x5ec02041c38386 0x3d607a804082f7 0x10203fc07f0081 0x6f4020407980f2) (w 0x61e0c38040837b 0x1020c2c1850081 0xc0c06340418312 0x626140867e818f)) (q (w 0x23642f782650932 0x90450942658bf2 0x22432b88d8853f 0x13c447242a7875a) (w 0x14c41798a20855b 0x236424c804d0f42 0x62c47042ad855a 0xba42c886550317)))) (q (q (q (w 0x97c22a85fd0d06 0x274446c842705fa 0xa02158c8e50852 0xf5c17e82b98bc6) (w 0x97c22a826d051e 0x2c4439142c7884e 0x14c40d180811482 0x68e24c87a10c1a)) (q (w 0x2040048d3b03c1 0x14c2164c73b0e6a 0x1a7434d828d0ce2 0x236416484268597) (w 0x239436288890346 0x135c165847d0d82 0x33b20d1c7350e76 0x18940d1884d0bea))) (q (q (w 0x1b0447286c51112 0x2ec29741a387fa 0x9c416a809d0946 0x1a6c34f82290c46) (w 0x18b428740bb8d3a 0x2f5420f82c7075a 0x20413680bb0e46 0x68c26b873b0e6a)) (q (w 0x1b14444884d03ea 0x1eea163c6c111ca 0xe413f8535045a 0xb2634e869b051a) (w 0xeb40fd862d0559 0x2ec5ea841f0562 0xb24040826d058e 0x1cec39a84d70346))))) (q (q (q (q (w 0x1b0447286c51112 0xab6116809c8347 0x5242408683015e 0x20405d8bd504be) (w 0x299414040af84da 0x37842f28d4c8177 0x7741d681fb0176 0x239436288890e6a)) (q (w 0x229205dc6250d82 0x222439a823b1212 0xac636088e50d8a 0x27403384f111b1) (w 0x9c41d681fb0562 0x1a7434d861503c2 0x239436288890e6a 0x37da158c6250d82))) (q (q (w 0x2f540ee80bb054e 0x239436288890562 0x290404081a30d82 0x2ee39d873504da) (w 0xac632a82bf0501 0x236415384a907ae 0x290405d804d015e 0x1b0447286c51112)) (q (w 0xba4470826d0346 0x1a1a05dc73b0e6a 0x22425486830572 0x9b414780af054f) (w 0x81c31040af8d82 0x19541408019114a 0x1a7434d828d04fe 0x2394362888903ea)))) (q (q (q (w 0xeb43e242b98d82 0x7d42fa81a3015e 0x1b0447286c51112 0x1cd4383884d0572) (w 0x8b413840af8e76 0x7d42fa8d388347 0x1b0447286c51112 0xb1e0578625109a)) (q (w 0xb1c0ee81e117a9 0x213415c8081015e 0x2be39d87350e0e 0xa0446c82bf11c1) (w 0xa3404485230caa 0x1a7434d80810592 0x236215cc6c111ca 0x115404485230316))) (q (q (w 0x8a41408bd50b22 0x1a7434d828d0caa 0x62e15c86c111ca 0x1cec39a80af0176) (w 0x2ee0f083d6815f 0x3da215cca411d39 0x23940d282df0462 0x176c04986850996)) (q (w 0xafe426869b0d3e 0x2a5c47286c31111 0x229410388bd1b76 0x1f5c40482bf0096) (w 0x9c4057807311aa 0x1a7434d87350452 0xafe426873b0932 0xafc26780fd0a5d)))))) (q (q (q (q (w 0x9b424c82b90176 0xafe39a82290e76 0xb1e17488bb11c1 0x2ec165c1a511e9) (w 0x2c04e88e50946 0x1fe423882d90bfa 0xafc46c8437058e 0x1a6c34f822904e2)) (q (w 0x1cd4174826d0d3a 0xafe05780730e76 0x27447282cb0735 0x9c416c85fd0016) (w 0x1a7c14085a108e2 0x1cc136869d0d36 0x20415f8bd5015e 0x1cd4174843711b2))) (q (q (w 0x156c46c85810e76 0x1cc17488e1095e 0xb2e39d8735015e 0x290430682fd0ab1) (w 0x19040568cba85a7 0x89c6dd88e5082a 0xba404682d3109a 0x20415f8bd50596)) (q (w 0x2b639d873504da 0x5fc1b2833703dd 0x23943638dbb00fa 0x2b4303866f0cee) (w 0x2bc383869b0d46 0x213400c88a50446 0x234116809d05a6 0xafc5ea82cb05d2)))) (q (q (w 0x1cec39a826d0102 0x36ec1cd407d8caa 0x21341f688e5013a 0x2b65ea825f0572) (w 0x8ec45e87871149 0xec442680ad04b6 0x1a6c03e82710572 0x2f5412f826d0d3a)) (q (w 0x1cec39a8081057e 0x3dac426407d8596 0x77416f823111ca 0x1a1426583ed0572) (w 0x1f42ed82810cfe 0xafc5ea825f0596 0x1a6c34f808104da 0x3ec73b0e6a)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1338767792904755849467804898082820),(1,1031440325292630162),(3,6752319071829623316532),(4,128657491853445),(5,15638241382),(6,100616656592982),(8,128657491853459),(9,128657491853475),(10,13423403111),(12,60480052191273),(13,5704785945),(14,824258248953724972),(16,257522056647681663110960414726),(17,139098422247448),(18,574473397201542202150809305240),(19,20771398466877199747995272954974978054),(21,4362575925),(22,2072672),(24,7379521881134630494280),(25,7932924209942987178080),(27,9224358440634709958752),(28,122060287385696),(29,1724168240718031729039991730528277),(30,12214247431),(31,31133566489232894897692717),(32,10738679948),(33,32644834507272614469468185),(34,75566940623002805772673187),(35,974901),(36,4362510361),(37,255041340201673087950111580166),(38,1062960024790573152),(39,40877493286893090413891211649672708113),(40,74657847821232495856713768),(41,8781713141308351840300),(43,4612140928723895820329),(44,17282053283478733099583598635195088900),(45,17282012708762353449240757578055598084),(46,959382731389051049),(47,611611296406903128170872504416),(49,8322285632),(50,65288746551240207293907040),(51,130855373971601),(54,689098026283089960),(55,815233451875106860),(56,900812294115631236),(57,1736788),(58,905332388095271008),(59,7969808684294551576709),(60,9731940396),(61,71637267513869819693924397),(62,134705140703296),(63,9463439404),(64,122610244370528),(65,13758472236),(66,918813498284212269),(67,986406529854414944),(68,119311307448416),(69,792727003912568876),(70,14362927207),(71,527426234952074045781106040964),(73,129207985897574),(74,3726625139097782820889),(76,2072620),(77,9224480053219892379774),(78,11678236816),(79,959366237305086017),(80,76170222679938287591211063),(81,13422501913),(82,31435318265738588806365201),(83,15368945728),(84,1098978926540390548),(85,102816082649132),(87,134704469614656),(90,1031424932129874068),(91,1031424932129742981),(92,14295670933),(93,1071985917890379820),(94,125906229420180),(95,116559507161113),(96,84119082565696),(99,2535464627282208552246808542380038),(100,119311307055200),(101,71335036009419418331635880),(102,9002970490152766709824),(103,391848905400533023),(104,8670771451595771379875),(105,138550545227828),(106,1098996520873361429),(108,32988905807891),(111,959367338091946117),(115,8375637053915691892838),(116,10268876947),(117,14295408787),(118,1058471820808724524),(119,12147925139),(120,972894629648416900),(122,10268876933),(123,12147957909),(124,14295441557),(125,8449433042359063699500),(126,10805780576),(128,12147925125),(129,125908041408556),(130,7416419872881677336672),(131,414377899861417989),(132,999917878492004448),(133,75566645439072129009442860),(135,3837386676579804274711),(136,160630226750393618919425751968969289572356),(137,3800484189480675549225),(138,1099007517064077481),(140,9683585817366372338850920081747791491992215666692),(141,1139456889307177005),(142,1338772741642229448518014897012740),(143,1031424931324518553),(144,900820541056557159),(145,66195256380948201331654803),(147,9076770979995400216723),(148,1126019766160744492),(151,2064511),(152,9076897086833690108051),(153,138552693424252),(154,8744225120828938166308),(155,125908377215072),(156,70126147132839679772483753),(158,64986551989824697419333728),(159,8412674676494519394400),(160,8449424030210529992807),(161,9003042548295553679506),(163,10805829728),(164,118761014427744),(165,328785315336847385),(166,999909629873037408),(167,4501537032622934777875),(168,99517145063468),(169,3984951616472533508132),(170,70124191552762045392953493),(171,891813342875525219),(174,1126020311822418016),(175,534850550051423518200377278596),(176,531454995149791251),(179,1393938149156294397575643011937518569675341828),(180,12550660251),(181,12550627475),(182,14698111123),(183,14698373275),(185,13490135136),(186,4949363559935925648426429181608004),(187,40878588658329509370252511807982084132),(188,959374484917354540),(189,10805797013),(190,10805797005),(192,11879653420),(193,69217792390006044389163048),(194,87971266199692),(195,10738679956),(196,1062977069367935078),(197,9039904512341401403456),(198,10738630796),(199,125905155432492),(200,3136275277845490769940),(201,99516876365868),(202,5638811945018398323523224925822997),(203,16783511628191130986471309726858780678),(206,31435871735624143573663766),(207,3210026235240525479961),(209,1126035159524958334),(210,1026913078312542245),(211,9297848116673455300661),(212,122609909063777),(215,1004359347591594057),(217,586852495252247125450470867092),(219,99516876611628),(220,2555841132721848326258724927250438),(222,10805829785),(223,257522661737852841371265212481),(224,118761551454356),(225,10805780625),(226,117661972496470),(227,14623272733741162075754414331650056198),(228,88520954880096),(231,16845856894),(232,16577388670),(233,16577650814),(234,1031441426146467884),(235,14295408773),(236,16846250110),(237,16846119038),(238,15906480172),(240,15906725932),(241,32988905938979),(242,20771236167982058295444023554628173828),(244,1062975419631140960),(247,1062946280089681964),(255,16576921702),(257,1062946280492531756),(258,109959485063240),(259,105015911309438),(260,117110136520868),(262,584362711161498060632718368812),(263,125905155678252),(265,797232802831663149),(266,102815814148140),(267,125905424130092),(268,1098996520873787488),(271,9298226494919463764013),(272,125906229436460),(273,131406606360702),(276,16040943742),(277,562980193548214313),(278,16040452222),(279,382838957232390169),(281,122610245099646),(282,105015642677374),(283,141574580214289189704131051279444653178884),(285,105015642808446),(287,20771337627079354349598598020185767940),(288,10805715040),(289,2068969203979851894350259825983492),(290,11879456812),(291,954878033189175392),(292,16912908340),(294,15301640257),(295,100616656707686),(296,105015911112830),(297,1806001730732261442),(298,134152700993689),(299,819750800968704162),(300,1751958535203815490),(301,105015911243902),(303,14027432032),(305,116561655562312),(306,8707908095635261751337),(307,3837377660034230853640),(308,131407411134566),(309,619041959436878880845826687143),(310,122606217838688),(311,130856783429758),(312,1126035162746306686),(315,15906676780),(316,1139467337351995437),(317,139095133954084),(319,1126035161672564862),(320,16040050790),(321,59848580335907143879557144),(323,1126002723462176812),(324,10994736876432382058530),(325,8191318255607208935520),(326,1126035162746568830),(327,11879563308),(328,1058442680462499884),(329,1126004372997955628),(330,11678261344),(331,130306758639660),(332,9076798001594171441248),(333,1031423832416747564),(334,1004422578033639551),(335,9224214307852434751584),(336,138000857333908),(337,15369789542),(338,70124486732194070666453036),(339,4787213234525329643263960667897952),(340,110511187034176),(341,311980235037580650697946431494),(342,131402243899518),(343,138542559174701),(344,1076429586952806473),(345,1031414485225668652),(346,1135006066506440749),(347,9003069581441411350572),(348,1071971074013733022),(349,9002997513396912554080),(350,1044961020786016300),(353,122059750752352),(354,122059750514784),(355,67402263486945695179022400),(356,1103503968993001568),(358,972894629648302124),(359,959382731254562860),(360,2072641),(361,61964864738173021999734880),(363,1044961021390094432),(365,534854781291855219797137703048),(370,3837386673830488252424),(372,122609975935072),(373,76473782561648768029859876),(374,125907236102188),(376,360328107062009881),(378,982950083301499211987584131078),(379,1098977825820672044),(382,1044947826713690208),(390,20771236202649517957442891528949252100),(409,73752334124717729845100588),(410,30528955996465790372315142),(412,30529029805961730265759748),(413,101167217803412),(414,14610114065644726198278),(415,7859137233649222844564),(418,1071986465028489260),(420,2109620689871344523598971118075908),(422,34088551759894),(425,129205166456876),(430,1044961022799421484),(431,128657491853511),(433,1071980970558169190),(436,37480611550193828399513666),(444,463924643527991334),(448,1098979476296196140),(456,104466155389082),(459,828761847507230764),(461,130855642210348),(462,31435797948646747881676805),(463,9003083092240293970125),(464,574467049787523849988632010848),(465,68723436593188),(478,531457195313979417),(484,1017922379719188582),(485,8707894651364685422636),(491,1071986467646193708),(495,391847256133115929),(498,729666712316706881),(499,1053962173263577153),(502,130857253314761),(503,116560447602742),(505,8560320698775345209508),(506,108312768168068),(508,117112149655684),(509,124805442584708),(511,1099007517063979172),(514,3837377684774920298501),(517,783719254499467401),(519,15052993565896005427204),(520,139104999874604),(531,1026932878649892996),(532,1062960024320213036),(533,1031441424804110380),(534,66196510980246884559552608),(538,118210990497894),(539,14362935495),(540,15772442726),(543,3800484182882397790244),(550,4949435366503608061814311117062231),(551,6752323570481449033864),(554,122060287877216),(559,55529297059885),(565,120407396073604),(568,9076870068534930620518),(583,572013781484757033),(584,3726571092053426774041),(588,14027399264),(591,73752887684685722520486088),(593,14026940512),(594,119311038685280),(609,74357498213481072429416550),(612,3837377677628765667349),(615,119310501748832),(618,8560320693827207323829),(621,118761551593620),(623,122060287844448),(627,119311441666144),(632,3984951623619828949028),(634,8191327264457341788313),(653,119311441272928),(657,119311441764448),(658,999917875270656096),(660,122610110439520),(663,118761215754336),(664,122060287901792),(666,122060287508576),(669,977398780306587745),(681,1130529414847176891),(687,12913288357932669026334),(688,122059750637664),(690,609137531025688538342926655524),(691,117111478493317),(696,1031423831812808851),(700,3800452665933491224649),(704,463922444504809545),(720,9076870065234516426854),(733,73752334255314422256009362),(736,1062977070777794724),(747,3800358068347996520473),(748,100067035111527),(749,15638012006),(750,128108474212454),(751,16577388646),(753,1049464070926041191),(760,7969898771131109802080),(766,15637749862),(777,16980598910),(788,481942341511651369),(805,1139541012482883628),(813,67401968339036117913903126),(816,110511657263200),(817,9076870049834910638119),(820,109962437927015),(822,5354813653491273922465216791248900),(868,4612217497064990793783),(897,8412471961729494417453),(906,2072812),(907,55617339931267281554931848),(913,1053962173867958469),(920,32989040255012),(931,14499438098204019703812),(938,15089733908562725355524),(939,860244157368016937),(943,122608030015634),(944,1139510222869700672),(945,3186987),(946,9297879673206928285749),(947,1071986469257158752),(951,3252503),(966,7969822190145161560087),(967,968391031162069145),(975,3837138964855463813125),(976,117111478550624),(977,1071965574308085862),(978,12913288357932669026327),(979,8191318255606269411424),(990,37782769240634788461969433),(1001,1130529414847094932),(1006,1099008066819752038),(1009,95668317397088),(1011,89070240825408),(1012,819744202422255670),(1014,1062975421309165769),(1016,130307497607301),(1018,1134996176338190460),(1020,1108014714238320742),(1024,31435871735624143372337174),(1030,423386199433338905),(1047,139104596000812),(1055,729663412841750553),(1061,74355690229874573739974759),(1070,1026913077574344741),(1071,9334507393999207432212),(1094,959369536980811908),(1105,819744746271850540),(1115,860252403705200662),(1146,4612140928723895820324),(1147,117111143162004),(1150,125909316288644),(1151,8707894651364685938852),(1156,563005482449936429),(1167,1135035763589218428),(1172,270245117720600596),(1174,9076626847212990832787),(1178,1062975420436652134),(1183,4612140928723895885849),(1189,6789226070776260657254),(1195,2072805),(1203,1098996520873828500),(1208,70126146975193350909665413),(1211,32989040254996),(1212,9076798003793328914582),(1214,828762947690086502),(1216,14647012050793696116740),(1219,3984965149814423920681),(1220,486445391383207977),(1229,619044375591201458900343898215),(1231,270245118056177705),(1237,2743307479010192540067842427035027538925133892),(1239,117661167190105),(1249,134702322122836),(1250,833265447134036008),(1253,833258850064269364),(1256,97318120980524),(1260,3247018808627530489881),(1261,47834460618772),(1262,1098998720098902164),(1264,125906430894243),(1265,1098979476296245411),(1268,486444290798067748),(1270,70125667436400930001584260),(1271,56631627382820),(1273,1108014716520284262),(1275,138550679445558),(1282,139105000128621),(1283,3800322043399536713764),(1285,1139531116543770772),(1289,9224214307852434751632),(1292,74355948493304303560368272),(1297,16980590805),(1301,1022374296796299300),(1311,270245117116358661),(1312,11879653534),(1314,1135009365041324077),(1316,1062977070777671843),(1318,950359038520238226),(1327,7416419872882348507272),(1330,59380540940324),(1334,108312969625746),(1355,32439150157865),(1358,463922444504834121),(1371,3136275277845557878804),(1375,31435797948646748888268820),(1378,486445391383535689),(1379,414379550068875332),(1381,16980287614),(1383,463906499706937385),(1388,50583374045204),(1389,531460494117494822),(1399,391847256133091353),(1405,68723436593172),(1406,454893802491289620),(1414,35738087759892),(1423,14351864145614343290884),(1431,999868390804242486),(1434,4353827965997123420182),(1435,270246217769132073),(1440,9076798002144061104275),(1443,50583374045252),(1444,454896551404675113),(1450,463904850171043881),(1454,382838957366747161),(1456,8449424035157996879936),(1461,8191327264457341984921),(1474,382838957232504857),(1480,4353823444802960932889),(1481,119988322837214792702394374),(1485,75566940623005555088785586),(1497,138003206545556),(1499,117659959255191),(1503,604184865318429938479321612420),(1508,9297978736455878959163),(1514,128657491853376),(1518,414379549934166035),(1521,2072685),(1526,463926292661215268),(1533,486445941138989091),(1544,396363501956341780),(1546,9002826351872799080596),(1551,328789163828871193),(1558,382838957635182617),(1559,16980590773),(1563,51682885672982),(1564,40877614981350714021149356041733726306),(1566,139104127500352),(1570,468400752277348360),(1574,9003074083389556687011),(1578,1053968221517553861),(1581,116561655046169),(1582,31435318265738591692202009),(1583,562999987106652228),(1585,138550947848245),(1596,486447590608248900),(1602,396363501016621075),(1607,1062977070777917636),(1611,32644834507276465109377092),(1614,1022435876964696212),(1621,74356833937021490886369432),(1628,454910295165779973),(1639,16912474176),(1643,604186074354943536047022768328),(1646,33249297426088779860983830),(1649,4353854988144777797702),(1656,3984965149811873849380),(1661,3800421139085892444185),(1663,3800421132487614578713),(1669,37782916774056632907235388),(1683,3837377668281373466660),(1688,65288746528717261757423752),(1713,100617327509568),(1717,1270061829732941851),(1746,74659729681894429093560452),(1753,463901001746030614),(1756,130307497607292),(1766,1099007517265797284),(1767,139104597409979),(1773,486444290798067732),(1776,130857454641328),(1777,1031441424669900933),(1780,31435797948646747076239365),(1782,1098981125765111956),(1784,38387195193896963911598121),(1791,31435797935129352399659044),(1794,1031443076219478164),(1796,1053962173935091798),(1802,1053962173263970376),(1806,1098997070630109317),(1821,16912228416),(1827,2064481),(1835,4353827965996116385811),(1842,619044377030187124733630783666),(1851,292763115857453076),(1864,7969817698090406273160),(1868,3837377684775725506565),(1873,125357748953229),(1885,454896551404675117),(1891,1098978926540431508),(1897,116561655931021),(1904,9297974257601974780028),(1914,4989943235028163053393220659781640),(1915,8449424029661512532116),(1918,968374536876777616),(1919,46733271146515),(1928,1031443076219084933),(1936,391847256401567769),(1948,1004350551364132889),(1967,16980025470)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2481207 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb4c03482fd0741 0x183424c809d1482 0x139c57788e080d3 0x229445e81090612) (w 0xec411a82510342 0x5fe162809c815b 0x12640a68809015a 0xa34116827f0e76)) (q (w 0x1cd434d869d00fa 0x89e120809c815b 0x139429c81090342 0x8b413f80af0e76) (w 0x1a6c34e807d051a 0x2be09d80ad0e6a 0x238427e81ab02fd 0x9fc39d86a1015e))) (q (q (w 0xa040568015045a 0x1a6c34e807d051a 0x1f8c2b040ad8e6a 0x8b439d80ad1012) (w 0x1a6c34e807d051a 0xdc04e40ad8e6a 0x2b412f84a317aa 0xa3413f822d0452)) (q (w 0x1a6c39a873b00fa 0x27201bc6a10d3a 0xe629a8039028e 0x1f607a80e90fcd) (w 0x2b608080ef0fcd 0xa342d082e9086d 0x162057c43904d2 0x1f5c45283011972)))) (q (q (q (w 0x195413740599112 0x5fe22f88bc81d3 0x26e0e782070135 0xe620d0c1a904fd) (w 0x4a610a812902de 0x9c20b7c0f909b5 0x75c3f341a9840e 0x3e44b340eb81d6)) (q (w 0x14d417488e08357 0x33c210ac4ff0a06 0x23942fa81f517c6 0x7d467842bf92ae) (w 0x1cd40ae42cb8bea 0x2f5471d82bf11d2 0xb2c47286410c6a 0x38ea169c625057e))) (q (q (w 0x1cd40ed42d5857e 0x239216cc2bf11d2 0x774320885d02a6 0x189412e82d917aa) (w 0x13720a9c2d30c32 0xa72169c0c901f2 0x61428d828102d2 0x118c0a4839f0ac2)) (q (w 0x335c01a824708fe 0x2c07e87dd0b7a 0x35c45e80370546 0x10f426383310746) (w 0x23a471d81530182 0xdc3ee4035857e 0x54c474803503be 0x10dc4f94035857e))))) (q (q (q (q (w 0x277435484b918aa 0xb4c07c816f0fda 0xd403986c10192 0x38ec0a9800b0546) (w 0x3a8c0c64035857e 0x3e40b787a1053b 0x38ec16cc0fd0192 0x792170c035057e)) (q (w 0x10043158c85073a 0x1cc06082cb0a2a 0xd447285f505c2 0x23a446a87d71c76) (w 0x1af46e74035857e 0x22f411780731c76 0xafe0fa83290606 0x1cc47084350049))) (q (q (w 0x28c28c850d0bba 0x103a012c80909fe 0x1a5c3aa84d11822 0x38c1178b8503e6) (w 0x2c26140d981b2 0x229406a82310bbe 0x7b459b83310296 0xa8c16a80351012)) (q (w 0x99206ac6c111b2 0x13c0dd41f38bca 0x1de455b81910bbe 0x2e4c06c82ff114a) (w 0x7cc0f18b8516ba 0x23543eb807301c6 0xb54192837d1012 0xd401285a902a6)))) (q (q (q (w 0x4c4732404f84ba 0x177c3f383f90aa6 0x229417f897d11fe 0x25dc195810d03be) (w 0x1b0415181450662 0x5ac14f818681b3 0x1f4c44681290fce 0xa8c1e580d901ae)) (q (w 0xe8c0ef87dc81b3 0x35406c88bd0d82 0x13c49a88d900aa 0xdf416a8153004a) (w 0xd4404825d064a 0xb041214025814e 0xc1c133814b080a 0x1545a481e30d2a))) (q (q (w 0x202446a87d70652 0x23940fa85f5006a 0x131c010404f804a 0x8bc03940218fae) (w 0x17d40fa804f0042 0xd4404802511ca 0xa042ed87668043 0x51c14740258e6a)) (q (w 0x89a01ac6870ac2 0xb2027c25104b6 0xbac50540a78e6e 0x5c409140d58d7a) (w 0xd7c23840d98022 0x1ab40ed81d90247 0x744146413183fe 0x5c61f38bd482a7)))))) (q (q (q (q (q (w 0x4c40ae81ff0245 0x218400c88b88247 0x316c28a880e8323 0x441fd85a08377) (w 0x46004835f0026 0xa620d4c1d10351 0xa320f9c2e903a6 0x3852113c2e903a6)) (q (w 0x2392117c1db03b2 0x146c0b84243849a 0xd7c17481d309e6 0x74411d8270849b) (w 0x99e010884c84cb 0x27a14cc16b030d 0x2e4166409f93c6 0xb0614e816e853f))) (q (q (w 0xe4a165c6c51bd9 0x3d40c642d58156 0xa0413842e180fe 0x75e0eb818c85c7) (w 0xbae2388227086d 0x9a40ec826b0b41 0xecc474426983fe 0x225a050c0a111a2)) (q (w 0x34a135c8e10092 0x2512177c2d10092 0x1d0429188b9033e 0xb400d80730e7a) (w 0x387418982ff0e82 0xc641f286b70d46 0x1cc09d82ef062e 0xb44468419f8036)))) (q (q (q (w 0xbbc18a873d033e 0xb465e488d0833f 0x13d2177c2810519 0x42217cc51b04da) (w 0x29c47442fb81fa 0x1e404e40a78e6a 0x5a60b4839485fb 0xb560e7825b05a9)) (q (w 0x5a60e7825102d1 0x32e04e828f0195 0x622182c23b06c9 0x81c1b341898bfa) (w 0xec413f430783a2 0x1f8c292809c8617 0x33742ad80e8861f 0x2e42074c3b109da))) (q (q (w 0x115424f43118da2 0xb2a18ec52305d2 0x22414e42cb8172 0x5e605c829f02f2) (w 0xa0214ec31505a9 0x4a2193c6550032 0x3e416041298642 0x29b404542c18192)) (q (w 0xc8c0be817b11ee 0xa4c05582d50722 0x112c084408b839e 0x4261748b6a8157) (w 0xd9408682310339 0x74418d8207060e 0xee0cc803a82f7 0x15820a6c26d0299))))) (q (q (q (q (w 0x96c0d1417d84da 0x94404e419d839e 0x1d9401041a385ba 0x860fa870717da) (w 0xa3c11481e10d01 0x9b404080090bc6 0x14d40a48267084e 0x3e4064876509b6)) (q (w 0x1c1c46c802100e6 0x198412180fd109a 0x22dc138402181fa 0x1a5419c82a1018a) (w 0x16bc0ef81f703fe 0x17d44f48ddb158a 0x59a062c6d10802 0x94634984b31d32))) (q (q (w 0x13342ab870b0189 0x17d41938c5f04a2 0x27a2133c5150802 0x23840ef8ac70e16) (w 0x22941b880330676 0x100446a87d704ce 0x155c06240338a2a 0x10041938d0b18be)) (q (w 0x77c4f440c58a2a 0x31445283710676 0x2eda019c0330fae 0x31629a815b05d2) (w 0x2f54133c1db02b9 0x10fc2d9858f04d2 0x9a61a3884d0bea 0x16b40fb814f02cd)))) (q (q (q (w 0x31428d843704d2 0x1e4041807f00e2 0x1334384818d030e 0x3f41a386d104a2) (w 0x21342fa88d50fae 0x189446c85150802 0x63403c8070829f 0xcec0db87e7089e)) (q (w 0x53c4528371072e 0x213407e88d90066 0x5e4039866101ee 0x3f412180211112) (w 0x23d433088d88043 0x992019c24301fa 0x2f5404e80c50452 0x9b404084a30052))) (q (q (w 0x52429a852f084e 0x2ecc07e8ea3030a 0x1e84064816f01f2 0x840d2803300e6) (w 0xbf40c6402181fa 0x272014c16905aa 0x4a2019c29d02d2 0x73c0d4414f839e)) (q (w 0x5741cd801082cf 0x59c1a9803304ae 0xc5414e81cf0252 0x1a120d4c28103fe) (w 0xcc2f184a3048a 0x8020dbc3150352 0x16540cb82590ef6 0x16dc2d78c79003e))))))) (q (q (q (q (q (q (w 0x145420085f31bb6 0x8639e8020803f 0x14d44f484cf11b1 0x1cc444808103ea) (w 0x288c35f86250c96 0x23a4309882f0e2a 0x17d46ff419781fa 0x5cc48c41f783ea)) (q (w 0xb416c893b03ee 0x90c01081970056 0xa7c208889e83ef 0x80607c80c91766) (w 0x3160b183710189 0x1dbc3b182890329 0x1ebc56d8261186e 0x18cc11885410f62))) (q (q (w 0x164c2ca85a106d2 0x16cc2c786950d1e 0x1b3c56389e908ee 0x31428d8945086e) (w 0x61c03c807f00e2 0xa040d488d1031a 0x4ec5f68abf03fe 0x3dc48285f501fa)) (q (w 0xb448c85150802 0x8c4057801080e3 0xd3c04181ff02ba 0xb440c68acf0612) (w 0x1b4419381b711a2 0xa8419d83711172 0x90c07e807103be 0x227c33080f7005a)))) (q (q (q (w 0x7dc1008073005a 0x8407e8243032e 0x1c601688608023 0x247a008c0210022) (w 0xba404084370aca 0x7fc01685350292 0x8c451585a0815f 0x2bc28d843704c2)) (q (w 0x44c20081ff0502 0xb40f885f51232 0x6743af40af8cc2 0x109c0c2809d000a) (w 0x3a8c251826d00be 0x1e8429785350292 0x1cc07c80c902de 0xb447482e7015e))) (q (q (w 0x4401080fd0486 0x32a008c02100e2 0xf7c13540218366 0x59c11383b1114a) (w 0x7fc14081cf04e2 0x23642788a6518c6 0x2f52057c3251012 0x8b405d83d703ba)) (q (w 0x904298809d0102 0x1e8424c8089028e 0x17c0ce809c818b 0x14bc29a84a304da) (w 0x7fc177405f8292 0x158424982f1085e 0x17c29182a704d6 0x22c04e405f839e))))) (q (q (q (q (w 0x17c0a38241009e 0xe8c60f88bd05be 0x31446c80af0c4a 0xc940fa87bd00e6) (w 0x4440482430bea 0x8ec137404f91d2 0x27a431581e480bf 0x100455f80db01c2)) (q (w 0x202428c88d50fae 0x2fec088408b8bea 0x32e36785f514ca 0x195411185911871) (w 0x32c31283d7004a 0x2294086831303a2 0x12bc6f4880d186e 0x156c13688e10d9e))) (q (q (w 0x2354297856109ce 0x12642fa88090a32 0x176a012c08b11b2 0xf5c342862514ca) (w 0x904147809d045a 0x236424c8025028e 0x94426840258116 0x1f5c01b8c1501ae)) (q (w 0x17d4404851911aa 0x22e200802503be 0x1d7c00980830081 0x2b4077814f0522) (w 0x9b40408c15051e 0x71a009c561006e 0x99447083ef0612 0x7740b881db044e)))) (q (q (q (w 0xa741eb80bb117a 0x51c120809d045a 0x22c46c84990026 0x131c28c802503be) (w 0x4e40488d50fae 0x51c12083330041 0xb3c17b8c15094a 0x1b1416680c502f2)) (q (w 0x222400980730172 0x4412188e9009e 0x1cc0fa80428027 0x1c5451188890c4a) (w 0x20240098613185e 0x4e12185f50022 0x4ca010c10107c9 0x131c00d80230e7a))) (q (q (w 0x8e011881c804b 0xf5a020c6130821 0x90419981b3055a 0x305404484a5028e) (w 0xb340bc82cf05ee 0x8a021c0b90d8a 0x10c39e889f0092 0x4c01280730082)) (q (w 0x5dc34240138022 0x236424c80418bb6 0x26240ff828100ae 0x18b42fa81f100e6) (w 0x52c33189868087 0x2e43628219086e 0x262444481ff0502 0x17d40f888d9015e)))))) (q (q (q (q (q (w 0x2024021862d0e0e 0x1c0c0ff8040809f 0x51c120809d045a 0x10c02784990f42) (w 0x17d400981f10c5a 0x10603180110486 0x156c4f7844d0ff1 0x14c41fe87230d52)) (q (w 0x12644ee84db09ba 0x98448c82310112 0x2514367850d0922 0x227c4e180b90432) (w 0x12400d8073005a 0x104173873d0046 0x90c00981f10bea 0x2b2c43040138022))) (q (q (w 0x21343ff80bf0e7a 0x217a008c0110026 0x25c0a6401383ea 0xf5c0ee81708083) (w 0x9bc0ed81d9046a 0xe6c0b8404382a6 0x8a4113404f8176 0x8b402f405783b2)) (q (w 0x20e11a809c80bf 0x22e14b80810a61 0xa5c126812b00a5 0x89c35781db09ee) (w 0x15c28d82e903a6 0x15e32a816680a7 0x2244ee872309b5 0x142c77a85d6812f)))) (q (q (q (w 0x20402140bb80aa 0x8d404e84a3009e 0x1bc15040438476 0x7c2ab8d0a809f) (w 0x349c013840118be 0x17cc2008c8518be 0x3f40608765042a 0x9e38388d50fae)) (q (w 0x8b45ea80810585 0x10a434281e103ba 0x2fe46c860d0932 0x22240138809127e) (w 0x9e4e8807304ba 0x32e07b89c50675 0x325c62f8557003d 0x146400fc4010be6))) (q (q (w 0x7341a783ee81c3 0x1a5c345801d0762 0x13c13f83490002 0x2f7408384cd00de) (w 0x23840e982e918be 0x384315870b168e 0x146419288d50fae 0x9740a880cb1012)) (q (w 0x603984010be6 0x1342019c3150065 0xe146b5816501b6 0x14643688309077a) (w 0x2294037801c809f 0xcc45e86ed009e 0x7bc3ba828500f2 0x189c31582530406))))) (q (q (q (q (w 0x400f8c5f0c4a 0x146446a87d70802 0x9740a880cb1012 0x274401380bf00e6) (w 0x1b2000c0110486 0x89a00ec6cf0da2 0x4f41a0822d0d62 0x9e16c8000803f)) (q (w 0x1e412081d70fcd 0x5a41ca809d02d6 0x4a414382070636 0x62c18e4033839e) (w 0x196c3d1404f85d2 0x45c1d8823104de 0x11c1808aef0622 0xff43138c7880db))) (q (q (w 0x7ac06b84e1047e 0x2bec01b86af0d32 0x9c418186ed0746 0x55c02188bd080a) (w 0x1b445281d10066 0x13c47084370562 0x31446c80a30be6 0x1f5c00880271012)) (q (w 0x444480470486 0xce1258304804f 0x1aac294830b15dd 0x202447088a505fe) (w 0xcfc1a181790542 0xa7c05c80c90a46 0x9c0a880010d8a 0x3cc3f340018022)))) (q (q (q (w 0x37c19f81d11956 0x60008062804f 0xce44d5823102c1 0x155c02885fd0b1e) (w 0x376c62f8ac50b5e 0x22244e58c9701ee 0x27a40ef81fb03fa 0x1f5c2f984010a2a)) (q (w 0x90c316825d003a 0x18c00880010182 0x1e8a00ec8a500e6 0x6e41588043849e) (w 0x1f5c46c84370be6 0x11e28184e50486 0x4400e800d0552 0x37845ea401d80e6))) (q (q (w 0x7fc2fe828113e6 0x89c0d1827e809f 0x14617481d3039e 0x1b600e80fd0581) (w 0x32407e80ab02dd 0x7447082e903e6 0x2cc297406f80da 0x104c5db8185010a)) (q (w 0x3e40b7856702b6 0x139403580c901fa 0x44000806d00de 0x70450c406d803a) (w 0x3e403280910476 0x74064806d03a2 0x7f4186401d8022 0x27a46ed8c970b5e)))))))) (q (q (q (q (q (q (q (w 0x17cc28c862d18be 0x1f5c03180658802 0x1be27384de80db 0xab415c408585d2) (w 0x3ce43d381470482 0x236404288e10932 0x2024452807300da 0x90c0088001003a)) (q (w 0x12640a382b880db 0x23a2042c2810f42 0x10bc02740919212 0x9b404084ed1482) (w 0x8c43d1404f8ab6 0xec44ec834d085e 0x10dc158804f04de 0x45c28686d111b2))) (q (q (w 0x344078404f91c2 0x293420c8723013a 0x7040a38241097a 0x1e844ee84dd09b6) (w 0x2e410c804f0112 0x90c04888890d8a 0x229440480010022 0x13e016806d003a)) (q (w 0x1b60a3826d0f4d 0x8b41408069043d 0x290415c804d0452 0x2384023849900da) (w 0x13c00e80010022 0x1f5c032404780e6 0x1bc46c406580e6 0x90c02382e900ca)))) (q (q (q (w 0x23a400e88090002 0xce0e88032808f 0x212023c02d008d 0x18b40fd80af14ca) (w 0x11f40c4406591d2 0x2242138a6504be 0x9c26e84e103be 0x1b1405c80df00ba)) (q (w 0x7400880651112 0x23a43168047009e 0xe2000c2430002 0x4174852300be) (w 0x60168047009e 0x760b482d50139 0x6fc1a28267052d 0x24642f985030562))) (q (q (w 0x22c026402782e6 0xe60c084cf0932 0x1cc39e80271289 0x8e39e8022804f) (w 0x9c012c02500e5 0x11e0e48524804f 0xa0404e801505f1 0xe40298047045a)) (q (w 0x9c39e851b05d2 0x9412180110002 0x1cf400040278002 0x92415a8eba8073) (w 0x1ad40ba40479172 0x17f4238858f0d3e 0x10dc01f81ff0562 0x251421e85f30802))))) (q (q (q (q (w 0x1340828918809b 0x136023837501ee 0x2fb415884370085 0x2344a54043887a) (w 0x246403580750082 0x251400381fb0086 0x39c1e4400786e6 0x10dc01f824f125a)) (q (w 0xfe1b9843d0802 0x3a446988a5f0fe9 0x2464267806b00ee 0xc4c01987e3007e) (w 0x1340e88373000e 0x40088039128a 0xb2400f40078486 0x11c1ba8ee101ee))) (q (q (w 0x74c28d82e91682 0x1c01c84e5001a 0x1cc00080110486 0xb40008025004e) (w 0x207200fc2d9000f 0xae200fc01f0072 0x1e8404b81470452 0x27c76340258932)) (q (w 0x4fa013c36f0d8a 0x3b8413982751bc2 0xac405082cb0686 0x1b1405c8219128a) (w 0x67c01c8049113e 0x4003801f0276 0x246201fc0110486 0x4405c803f004a)))) (q (q (q (w 0x12401c889f0d8a 0x960038001003e 0xe444f80271171 0x4400f8049004a) (w 0x601680070002 0x1d0400040079c8e 0x7e0e1801c8023 0x9600087411099)) (q (w 0xd8a00fc01f0051 0x9e08c88e1064e 0x1a014ca2300e5 0x163c01340398132) (w 0x23543eb898717f6 0x2f8c2fa862911b2 0x132402d84cd080e 0x229402c8afd01ba))) (q (q (w 0x14441ce87d7066a 0x59a013c5f51112 0x4b40d0403f8502 0xc6c1ca803f1336) (w 0x22f401381d1040e 0x22244048613152e 0x1af45028cf0804f 0x222401380730236)) (q (w 0x6947af85f50c26 0x1c00082430072 0x3bc01040278022 0xfe0ff82e28043) (w 0x2222009c0e30025 0x4e00980419ebe 0x17d408d8135057d 0x4e009804103e2)))))) (q (q (q (q (q (w 0xe4009801b0051 0x184c0008243004e 0x1fa2009c025000e 0x1e403f801d0636) (w 0x1c8a00dc14f03de 0x9607c853313ba 0x6b404e825b02fd 0xa0401f8067051a)) (q (w 0xcd446c827903fe 0x40fd87d70c26 0x4444480070026 0x9e03982430072) (w 0x9446c85f301a9 0x1c3c61e863700f6 0x3e412181fb0c26 0x9c35e88890072))) (q (q (w 0x443b08011000e 0x2022012c0070026 0x9940414027812a 0x9ec140803f00ce) (w 0xcd446c8027114a 0xa40fd87d70c26 0xe400982430c26 0x40128011000e)) (q (w 0x600380110082 0x2003c31707e9 0x228c3f440118e6e 0x439c80628027) (w 0x20fa000c0010e6a 0x227a012ca1302d6 0x4041a14027805a 0x4400040298326)))) (q (q (q (w 0x1b0405c8c148003 0x1fd2008c0010442 0x2e417b829b1bc6 0xe6000842b0d82) (w 0x201fc6c10001 0x1b0c0004041882a 0x11e10d80008087 0x2026c6090001)) (q (w 0xd74000404f84ee 0x1662ce800080a7 0x202dc59f0001 0x1714000405d8b82) (w 0x19e2df800080cb 0x2034c4230001 0x1904000406d8b72 0x1de20d800080df))) (q (q (w 0x203cc6070001 0x894000407b8422 0x20e10e800080ff 0x2042c20b0001) (w 0x18d4000408b8b86 0x25615e80008123 0x204bc9570001 0x323c000409f93c2)) (q (w 0x2ae6d280008143 0x2057cdb90001 0x2efc00040b398aa 0x3061598000817f) (w 0x2062cb610001 0x3bdc00040cb9492 0x356788800081a3 0x206dcdcd0001))))) (q (q (q (q (w 0xbb400040dd83aa 0x38609c800081bf 0x2073c2b70001 0xfb400040f1989a) (w 0x40e081800081e7 0x205ac0b50001 0x1f4c00040038006 0x41e3f88000820b)) (q (w 0x2005c00b0001 0xa8c00041119c0a 0x2de05b80008227 0x208cc9710001) (w 0x15c4000411b89aa 0x45608a80008253 0x2049c0930001 0x504000412b87e6))) (q (q (w 0x4d61cf8000825b 0x209cc1430001 0x114000411f823e 0x4f61078000808b) (w 0x209fc3cb0001 0x884000414183d2 0x51e14d80008287 0x20a4c2170001)) (q (w 0x3ec000414b831e 0x53616b800081f7 0x20a7c1830001 0xffc00040bd817a) (w 0x4de09b800082a3 0x2076c0ed0001 0x8cc2a6400191fa 0x2774235853b02da)))) (q (q (q (w 0x55e1fc803f03b6 0x23a20adc5f918b9 0x23c0af415d8092 0x35401f84dd05b6) (w 0x25476981ee811f 0xc040f6832c812b 0x5861fe805c82bf 0xbaa0b1c0971c8d)) (q (w 0x5960ff81130502 0x44c14081350261 0x276a098c1650d3a 0x48a072c40301ca) (w 0x4c424c80f30126 0x2e08982810016 0x2b2049c0ef0531 0x10c1bd8c15013e))) (q (q (w 0xc640778146813f 0x3054010809e81df 0xdec02181430702 0x8601080ac813f) (w 0xb40b1812f0015 0x52c02e400b82c6 0x1e9459a40ad80ee 0x3b40ee8b9a81e7)) (q (w 0x1abc25d83f9027e 0xfc27088f70d66 0x3b601f84e10d52 0x44e01f84bd0271) (w 0x32c02e80ad07e9 0x48e0a1804f00f2 0x1ad402d802907f5 0x1202014c0ef0086))))))) (q (q (q (q (q (q (w 0x2e408840418082 0x4f407840898112 0x16c09e806681e3 0x44601f81aa80b7) (w 0x7cc05181bb1025 0x4be0058015135e 0xec434981af04dd 0x2004087834f06f2)) (q (w 0x17b4366842f0a12 0x164085410f8016 0x42a098c22f1c2a 0x43c704805903b2) (w 0x128c12f809d0262 0xba4136804f07ae 0x6432a826f0102 0xc3a02cc00b0472))) (q (q (w 0x43a085c51b05f2 0x21844a286550472 0x43e00589190322 0xd0a079c0f319c5) (w 0x24c05e81130b76 0x4c618a80430172 0x29411e819b0555 0x45c67f89d909da)) (q (w 0x3c8408b80e8814b 0x2c2f686cd085e 0x223c02488d881d3 0x45e0ae889e8093) (w 0x3b607880eb01d9 0x1ec03f82410049 0x67c10481050262 0x1ce405340258172)))) (q (q (q (w 0x14e014805280ff 0x1532053c0210685 0x40ab816d0102 0x2cc07586ad0d66) (w 0x39c02d806700d2 0x1340a480df01ba 0x16e01f804f00fe 0x50401a826d051d)) (q (w 0xd602780790932 0x60402d84290129 0x16e027804d0292 0x10bc0ad83fd01d9) (w 0x28c02481f304d6 0x1fc09b8011002a 0x2c426804f1012 0x158425180508023))) (q (q (w 0xb1c55b81b10f4e 0xd457d8263117a 0x23a403f888901c6 0x126005880900e6) (w 0x3ec12382c70585 0x84080806504c6 0x34401480790626 0x1240a18053013e)) (q (w 0x16c426801100e6 0x25c474873b006e 0x46005804f00fe 0x38ea010c17b1179) (w 0x3a40524049812e 0x10bc2f686cd0fae 0x33402e40518016 0x5f2029c03f0142))))) (q (q (q (q (w 0x16e1798a41052a 0xff422184930d0e 0x238421785ed00a6 0x4dc46c801503e6) (w 0x1b427040538016 0x38402286b901d6 0x2440b881db0976 0xfc026805300de)) (q (w 0x74440481370146 0x2a5c010404580fe 0x17b403f888906fa 0xa32010c00b109a) (w 0xc2ad80650cde 0x1abc25e811b0b02 0x138426d86b3095a 0x56c1fe80210172))) (q (q (w 0x10bc01f8045109a 0x238402888a503a2 0x28c46c801503e6 0x20240088049026e) (w 0xa2a001c00b00fe 0x5c41168081010e 0x1a1c0a686850122 0x8603f849900b6)) (q (w 0xb1c4bb8c2d165d 0xabc071802104c6 0xb403988091112 0x29a022c00b00fe) (w 0x10c03380cb0d6a 0xa542164051808e 0x14e03f822d0ce2 0x89c4528cfb0389)))) (q (q (q (w 0x5c40ed805302a6 0x98c163805100de 0x11402181150042 0x1cc0088809009a) (w 0x2c03f80490006 0x11604082c48043 0x2c4022804117a9 0x19fc114822d0426)) (q (w 0x10624c80790282 0x54c2b0822d0529 0x2440b881db0102 0x1fc24c804100de) (w 0x8a40ec81528083 0x3bf44bc8170808b 0x15843d384a304be 0xb1c02f8295008a))) (q (q (w 0x7440208263002a 0x84426804b114a 0x202400887d711aa 0x1fc024800300e6) (w 0x45c40e40038016 0x8639e80028023 0x42020c7410005 0xe2008c021012e)) (q (w 0x4400180990e7a 0x22e41688f208073 0xec405d404991a2 0x12e005819f07d2) (w 0x8dc4c08e570289 0xb9462281b5067a 0xb9c02a804b0f3e 0x1240e880b510c2)))))) (q (q (q (q (q (w 0x24144a285ed085e 0x291401089190fee 0x9404b8219025e 0x1fc05c80390112) (w 0x10436680110086 0xa012c00b0006 0xe01280410046 0x1fc0998f5f0021)) (q (w 0x4ec001c0030042 0x19b40fc8a3e8023 0x22a010c011088a 0xdd4000814f000e) (w 0x4a40968047009a 0x542003c00b0006 0x35405983f5010a 0x2134169816f097a))) (q (q (w 0x58c01f82bb0192 0x2cc64e40238006 0xaec06481510256 0x1340018163007e) (w 0xc07c8022804b 0xb4c25e808e8047 0x58c064803f0222 0x9741a380398006)) (q (w 0x8c12e834706ee 0xbea020c163026e 0x110c2c084930ab6 0x136c26e83fd095a) (w 0x14240b1803f0192 0x11e001800b085e 0x104452878f11c2 0x17bc09b801511b2)))) (q (q (q (w 0x2c00181630046 0x1372011c00301f2 0x94042808307f2 0xc0b1803f0192) (w 0xe61bb8038804b 0x1060b18137068e 0x10442480470505 0x54012866910a2)) (q (w 0x440b184c7026e 0x1cf401340258016 0x156c39c8044804f 0x1cf410289450b02) (w 0x137405984ad0072 0x8c064821909b6 0x9412e803f0576 0xc0058163026e))) (q (q (w 0xc07c8163005a 0xfc08982d28047 0xc01180ff02c6 0x9f2012c0730047) (w 0x524030802f041a 0x40a016c0030016 0x391c016802f848e 0x13c026818101be)) (q (w 0xc046f8402d8046 0x213445288d911c2 0x2c28d84cf1112 0x1cf43fa40398006) (w 0x13c03c80ac807f 0x22943ab80588083 0x11e0058889109a 0x9a024c73d00e1))))) (q (q (q (q (w 0x2c02c83b116aa 0x36cc07e878c8097 0x222442688a50072 0x1ce4005800306ee) (w 0x1e433f40399c8e 0x11c19380518932 0x11e027884d114a 0x12a029ce470092)) (q (w 0x12e027832700a2 0xe4023805313ee 0xb604b802d1c8e 0xdcc08f82a507e9) (w 0xc026818101be 0xc07e82e08073 0x10bc01d8b3480a3 0x42c57d88e1153a))) (q (q (w 0x236400f82c7117a 0x1cd410a8661002a 0x358c0e580fb0fc6 0x222403180510fce) (w 0x391c1a386cd11aa 0x2c0088025005a 0xee01f801f8006 0xc6c00d82450039)) (q (w 0x42200dc347009e 0xdb200ec0030a36 0x66408e4051840e 0x160459a8eff00a7) (w 0x1454257842f03c6 0x1fdc4828205128a 0x9c01580490e7a 0x10400a8739003a)))) (q (q (q (w 0xd1c366803b002e 0x7c01680391c8e 0xee00580250022 0x3bfc020c0e500a5) (w 0x12bc2178581166a 0x241410289450a2a 0x5400e873d0fee 0x1ce4069802b006a)) (q (w 0x391c00f803b0396 0x4401683470d9a 0x7e04b800b004a 0x18426780770be1) (w 0x10bc079402d8006 0x146c00488e10a7e 0x158429a87ab04be 0x145407e82c705ea))) (q (q (w 0x1cd406d802d11b2 0x23543668083006e 0x9445283010fae 0x232004c0030016) (w 0x133c03a853105d2 0xee001800b0932 0x1cd401d8037017d 0x2400087e7010a)) (q (w 0x8c39d801f009a 0x4115884c8003 0x92415788e9114a 0xb44f64001803e) (w 0x2600184cf00d6 0x3f428d82e90a69 0x41c02e402d8006 0x8407983fd0a7e))))))))) (q (q (q (q (q (q (w 0x1d640168945085e 0xbd477f87ab163e 0x5c041873103ce 0x1fd42f685150602) (w 0x1cf410289051172 0xabc3668009007a 0x94026825d0e72 0x2bc0b040098016)) (q (w 0x157c3ac853f0042 0x33c2bc87ab163e 0xbd477f84af085e 0x1cc401681f9128a) (w 0x81418085ed0a2a 0xf439e89051172 0x240e580850076 0x1ce4157825d009a))) (q (q (w 0x2182004c0250016 0x5e39e88b9166e 0xabc00087410012 0x1c5a000c01f0492) (w 0x4641798a410fc6 0xdcc08f87e700c2 0xa016c003009a 0x195404d40498552)) (q (w 0xc0c2ad85cd117a 0x12bc2c0842f0d2a 0x236400e88e1133e 0x1cd40e88049002a) (w 0xb442685ef0093 0x222447482af1c8e 0x2c000801f0d9a 0x18401f402d804a)))) (q (q (q (w 0x2cd43f1810d02b2 0x1604217855b00be 0xec25785030062 0x1b340068373023e) (w 0x9400187410e72 0x15c468403f8016 0x10bc34a83030b9a 0x81400e8945133e)) (q (w 0x21842f78173002a 0x1ce401f82490e7a 0x40168741056a 0xc005801f0d9a) (w 0x47c03e4001812e 0x5542ec8202803f 0x2c02781490302 0x69c4bb402d8006))) (q (q (w 0xc452888901ae 0x201fce470002 0x7e001803f003e 0xcc40ef87350035) (w 0x6e06b8afb117a 0x6a029c1a70005 0x7c42680531252 0x22244748e47007e)) (q (w 0xb200dc00101ae 0x1ce4025401f809a 0x6c3a08885108e 0x4a00fc001003e) (w 0x25dc195830301ea 0x7c001802b01ae 0x2182009c01b0002 0x2439e88b902be))))) (q (q (q (q (w 0x406b80130492 0x9a004c01b0e82 0x1eaa009c01b0e82 0x16042a080f31726) (w 0x14542578ad9085e 0x24144308205128a 0x5400e873d0fee 0x4c39c802b006a)) (q (w 0x406b86cd0072 0x94004801b0e82 0x2c3446840138016 0x484018817b0e7a) (w 0x341b9803b0a06 0x36001800b004a 0x3439e8e7710c1 0x2400982490e72))) (q (q (w 0x406b801b0e82 0xbc06f4001812e 0x36404e40098046 0x8b4009c4a304be) (w 0x1ab435a828d0ac2 0x2ac05f8151058e 0x1cc407e807d03be 0x1cd401d88d9006e)) (q (w 0x40078005114a 0x94001804d1112 0x31a00dc0230016 0xc1c1b388bd0762) (w 0x1f5c46a873503a2 0xc7c1b980090022 0x38ec029801b024a 0x23a44448001000a)))) (q (q (q (w 0x333c023401b8006 0x2294115801b1c8e 0x6c42688e91112 0x17c0098560803f) (w 0xb1c07e807d008a 0x3c39a803511b2 0x2c0128003063e 0x14c2f7801f0092)) (q (w 0x23a400d8e47109a 0x2c00086cd1112 0x74c093400f804a 0x3a009c0030a36) (w 0x43c45c401b8e7a 0x5400480130036 0x40028739006a 0x6e005800f0e82))) (q (q (w 0xff429f80af00b9 0x1d643d4802101e6 0x79c0fc8b1f0e8e 0x1454217832903be) (w 0x8144a283010bda 0xf400989051172 0x13401d80150e7a 0x1ce406186cd04ba)) (q (w 0x92400b800b004a 0x1d04000801b056a 0x10459a4013801e 0x12bc217858103c6) (w 0x218410289450a2a 0xac39e87f7120a 0x2400a8027003a 0x143668739006a)))))) (q (q (q (q (w 0x3c3a080010186 0x940088013068e 0x102c0ac40058016 0xcc1b380fd046a) (w 0x744006837301ae 0x14446840098006 0x267c13083030462 0x21842f782e703da)) (q (w 0x1ce40e880090e7a 0xc7c00282b50492 0x3c3a08013024a 0x25c00580030002) (w 0x1611c800a8003 0x2a004c6cd0015 0x12bc012400d8b96 0x466718024801f))) (q (q (w 0x2a009ca070015 0x2a00ac0031096 0x2dc0014017891e 0x76567800a8037) (w 0x2a00fc0231da5 0x3f4001400b8032 0x860de80028033 0x92011c0f70005)) (q (w 0xb840014025842a 0xe12a8002804f 0xfd40608021004d 0x13c0918065003e) (w 0x10c01480ef017a 0x7e00081430046 0x10c12e8023000d 0x24c06240078002)))) (q (q (q (w 0x640008023062a 0x4400686c88043 0x156c17488e1001e 0x241a783b104de) (w 0x5c01286550612 0x22f400c800b000a 0x1cd40e840058042 0x2a403d87e7002a)) (q (w 0x23a400288a50036 0x1c021884d1c76 0x1cf4002c0010046 0x218400988b88013) (w 0xc541a181df0012 0x8c003801f0086 0x22e2005c0050002 0x2443088d1003a))) (w 0xc00280070016 0x4b80010086 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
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
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h28 h56 h58 h60 h64 h94 h96 h110 h120 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2481207 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3941,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z885,Z1726,(R u120 Z2679 120)⟩,⟨⟨Z291,Z4015,Z291,Z291⟩,Z1021,(R Z1957 u110 110),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z483,Z4092,Z483,Z483⟩,(R u57 Z1239 57),Z2225,(R u121 Z3144 121)⟩,⟨Z689,(R Z1469 u157 157),Z2479,Z3505⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3960 u14 14),(R u1 Z44 1),(R u1 Z44 1)⟩,Z908,Z1757,(R u101 Z2745 101)⟩,⟨⟨(R u7 Z335 7),Z4033,(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z1073 u69 69),(R u120 Z2053 120),(R u121 Z2933 121)⟩,⟨⟨Z519,Z4116,Z519,Z519⟩,(R u121 Z1279 121),(R u60 Z2243 60),Z3251⟩,⟨(R u71 Z739 71),Z1505,(R u121 Z2525 121),Z3670⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3978 u14 14),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z940,Z1828,(R u120 Z2791 120)⟩,⟨⟨Z386,Z4053,Z386,Z386⟩,(R u7 Z1135 7),(R u121 Z2106 121),(R u121 Z2980 121)⟩,⟨⟨Z551,Z4141,Z551,Z551⟩,Z1338,(R u37 Z2278 37),(R u64 (R u60 Z3283 60) 64)⟩,⟨Z791,Z1571,Z2590,Z3896⟩⟩,⟨⟨⟨Z181,Z3997,Z181,Z181⟩,(R (R Z992 u28 28) u148 148),(R u101 Z1890 101),(R u120 Z2836 120)⟩,⟨⟨Z455,(R Z4071 u96 96),Z455,Z455⟩,Z1183,(R Z2168 u110 110),(R u121 Z3039 121)⟩,⟨Z597,Z1384,Z2409,Z3384⟩,⟨Z865,Z1608,Z2645,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3945 u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,Z892,Z1730,(R u120 Z2686 120)⟩,⟨⟨(R u7 Z306 7),(R Z4019 u96 96),(R u7 Z306 7),(R u7 Z306 7)⟩,(R Z1046 u5 5),(R u37 (R u7 Z1974 7) 37),(R u57 Z2920 57)⟩,⟨⟨Z487,Z4102,Z487,Z487⟩,(R u57 Z1248 57),(R u60 Z2231 60),Z3166⟩,⟨(R (R Z702 u94 94) u110 110),Z1485,(R (R Z2485 u110 110) u128 128),Z3601⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3964 u14 14),(R u65 Z65 65),(R u65 Z65 65)⟩,Z913,Z1762,Z2760⟩,⟨⟨(R u7 Z343 7),Z4038,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1099 u150 150),(R u120 Z2057 120),(R u121 Z2937 121)⟩,⟨⟨Z525,Z4123,Z525,Z525⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2254,(R Z3258 u128 128)⟩,⟨(R u71 Z746 71),Z1513,Z2541,Z3752⟩⟩,⟨⟨⟨Z141,Z3982,Z141,Z141⟩,Z947,(R Z1844 u164 164),(R u120 Z2795 120)⟩,⟨⟨(R u65 Z415 65),Z4057,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u7 Z1148 7),Z2126,Z2999⟩,⟨⟨(R (R Z572 u28 28) u140 140),Z4147,(R (R Z572 u28 28) u140 140),(R (R Z572 u28 28) u140 140)⟩,Z1355,(R u101 Z2320 101),Z3320⟩,⟨Z802,Z1590,Z2594,Z3901⟩⟩,⟨⟨⟨Z186,Z4001,Z186,Z186⟩,Z997,(R u101 Z1896 101),Z2843⟩,⟨⟨Z467,(R Z4077 u96 96),Z467,Z467⟩,Z1194,(R Z2193 u171 171),(R u64 (R u60 Z3058 60) 64)⟩,⟨Z628,Z1391,Z2415,Z3390⟩,⟨Z871,(R (R Z1627 u28 28) u160 160),Z2650,Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3949,(R u65 Z32 65),(R u65 Z32 65)⟩,Z899,Z1737,(R u37 Z2703 37)⟩,⟨⟨(R u71 Z321 71),Z4023,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1053,(R u101 (R u71 Z2000 71) 101),(R u57 Z2924 57)⟩,⟨⟨Z497,Z4106,Z497,Z497⟩,(R u57 Z1254 57),(R u60 Z2235 60),(R (R Z3206 u94 94) u128 128)⟩,⟨(R u7 Z710 7),(R Z1494 u94 94),(R u57 Z2490 57),Z3641⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3968 u14 14),(R u65 Z69 65),(R u65 Z69 65)⟩,Z917,Z1787,(R Z2776 u56 56)⟩,⟨⟨(R u71 Z363 71),Z4042,(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z1123 u94 94),(R u57 Z2070 57),(R u121 Z2941 121)⟩,⟨⟨Z535,Z4131,Z535,Z535⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2262,(R Z3262 u128 128)⟩,⟨Z758,Z1553,(R (R Z2563 u58 58) u178 178),Z3813⟩⟩,⟨⟨⟨Z159,Z3987,Z159,Z159⟩,Z954,Z1865,Z2799⟩,⟨⟨(R u65 Z424 65),Z4063,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u71 Z1163 71),(R (R Z2141 u58 58) u170 170),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z576,Z4153,Z576,Z576⟩,(R (R Z1364 u28 28) u155 155),Z2335,Z3324⟩,⟨(R u65 Z843 65),Z1595,(R Z2618 u179 179),Z3905⟩⟩,⟨⟨⟨Z190,Z4005,Z190,Z190⟩,Z1006,(R u101 (R Z1904 u69 69) 101),(R u120 Z2888 120)⟩,⟨⟨Z473,Z4081,Z473,Z473⟩,(R u120 Z1212 120),Z2214,(R u57 Z3123 57)⟩,⟨Z638,Z1423,Z2427,Z3427⟩,⟨Z877,(R u37 (R u1 Z1677 1) 37),Z2657,Z3926⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3954,(R u1 Z37 1),(R u1 Z37 1)⟩,Z904,Z1753,(R u101 Z2734 101)⟩,⟨⟨(R u71 Z331 71),Z4027,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1060,Z2048,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨Z509,Z4112,Z509,Z509⟩,(R u121 Z1271 121),(R u60 Z2239 60),(R (R (R Z3210 u94 94) u110 110) u128 128)⟩,⟨(R u7 Z723 7),(R Z1498 u94 94),(R u57 Z2503 57),Z3661⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3972 u14 14),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z926,Z1814,(R u120 Z2783 120)⟩,⟨⟨(R u71 Z367 71),Z4048,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1127 u94 94),(R u121 Z2093 121),(R u121 Z2945 121)⟩,⟨⟨Z545,Z4135,Z545,Z545⟩,Z1330,(R Z2273 u124 124),(R u64 (R u60 Z3271 60) 64)⟩,⟨Z777,Z1560,Z2573,Z3825⟩⟩,⟨⟨⟨Z163,Z3991,Z163,Z163⟩,Z966,Z1870,(R Z2829 u56 56)⟩,⟨⟨Z443,(R Z4067 u96 96),Z443,Z443⟩,(R u71 Z1172 71),(R Z2164 u110 110),(R u57 Z3015 57)⟩,⟨⟨Z593,Z4161,Z593,Z593⟩,Z1373,(R Z2353 u14 14),Z3351⟩,⟨(R u65 Z853 65),(R Z1601 u96 96),Z2641,(R Z3910 u96 96)⟩⟩,⟨⟨⟨Z287,Z4009,Z287,Z287⟩,Z1017,(R u101 Z1932 101),(R u120 Z2897 120)⟩,⟨⟨Z479,Z4087,Z479,Z479⟩,(R u120 Z1224 120),Z2220,(R u121 Z3137 121)⟩,⟨(R Z651 u69 69),(R (R Z1443 u96 96) u124 124),Z2435,Z3471⟩,⟨Z881,(R u101 (R u65 Z1703 65) 101),(R u60 Z2667 60),Z3936⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3942,(R u65 Z19 65),(R u65 Z19 65)⟩,Z887,Z1727,(R u120 Z2680 120)⟩,⟨⟨Z293,Z4016,Z293,Z293⟩,Z1022,(R u37 (R u7 Z1962 7) 37),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z484,Z4094,Z484,Z484⟩,(R u57 Z1242 57),(R u60 Z2226 60),(R u121 Z3149 121)⟩,⟨(R Z699 u94 94),(R Z1470 u157 157),(R (R Z2482 u110 110) u128 128),Z3517⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3961 u14 14),(R u1 Z45 1),(R u1 Z45 1)⟩,Z909,Z1758,Z2748⟩,⟨⟨(R u7 Z340 7),Z4034,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1075 u69 69),(R u120 Z2054 120),(R u121 Z2934 121)⟩,⟨⟨Z520,Z4118,Z520,Z520⟩,(R u121 Z1280 121),Z2250,Z3252⟩,⟨(R u71 Z740 71),Z1507,(R u121 Z2529 121),Z3689⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3979 u14 14),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z943,(R Z1839 u164 164),(R u120 Z2792 120)⟩,⟨⟨Z387,Z4054,Z387,Z387⟩,(R u7 Z1137 7),(R u121 Z2109 121),(R u121 Z2981 121)⟩,⟨⟨(R (R Z569 u28 28) u140 140),Z4142,(R (R Z569 u28 28) u140 140),(R (R Z569 u28 28) u140 140)⟩,(R Z1339 u94 94),(R u101 Z2313 101),Z3317⟩,⟨Z795,Z1572,Z2591,(R Z3897 u14 14)⟩⟩,⟨⟨⟨Z183,Z3998,Z183,Z183⟩,(R (R Z994 u28 28) u148 148),(R u101 Z1891 101),(R u120 Z2837 120)⟩,⟨⟨Z456,(R Z4072 u96 96),Z456,Z456⟩,Z1184,(R Z2169 u110 110),(R u121 Z3040 121)⟩,⟨Z598,Z1388,Z2411,Z3385⟩,⟨Z866,Z1609,Z2646,Z3917⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3946,(R u65 Z25 65),(R u65 Z25 65)⟩,Z894,Z1732,Z2689⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4020,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1049 u5 5),(R u101 (R u71 Z1988 71) 101),(R u57 Z2921 57)⟩,⟨⟨Z490,Z4103,Z490,Z490⟩,(R u57 Z1250 57),Z2232,Z3178⟩,⟨(R (R Z703 u94 94) u110 110),Z1487,(R Z2486 u128 128),Z3608⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z3965 u14 14) u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,Z914,Z1763,Z2770⟩,⟨⟨(R u7 Z344 7),Z4039,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1105,Z2059,(R u121 Z2938 121)⟩,⟨⟨Z526,Z4128,Z526,Z526⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2256,(R Z3259 u128 128)⟩,⟨(R u71 Z748 71),Z1515,Z2547,Z3753⟩⟩,⟨⟨⟨Z155,Z3983,Z155,Z155⟩,Z948,Z1845,Z2796⟩,⟨⟨(R u65 Z418 65),Z4058,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u7 Z1149 7),Z2135,(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z573,Z4148,Z573,Z573⟩,Z1358,(R u101 Z2322 101),Z3321⟩,⟨Z811,Z1591,Z2606,Z3902⟩⟩,⟨⟨⟨Z187,(R Z4002 u96 96),Z187,Z187⟩,Z1000,(R u101 Z1898 101),Z2847⟩,⟨⟨Z469,(R Z4078 u96 96),Z469,Z469⟩,Z1196,(R Z2194 u171 171),Z3105⟩,⟨Z631,Z1392,Z2418,Z3412⟩,⟨Z873,Z1659,Z2651,Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3951,(R u65 Z33 65),(R u65 Z33 65)⟩,Z901,Z1749,(R u37 Z2712 37)⟩,⟨⟨(R u71 Z327 71),Z4024,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1054,Z2011,(R u57 Z2926 57)⟩,⟨⟨Z499,Z4107,Z499,Z499⟩,(R u121 Z1265 121),Z2236,(R (R (R Z3207 u94 94) u110 110) u128 128)⟩,⟨(R u7 Z713 7),(R Z1495 u94 94),(R u57 Z2493 57),Z3644⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3969 u14 14),(R u65 Z70 65),(R u65 Z70 65)⟩,Z919,Z1788,(R Z2777 u56 56)⟩,⟨⟨(R u71 Z364 71),Z4043,(R u71 Z364 71),(R u71 Z364 71)⟩,(R Z1124 u94 94),(R u57 Z2074 57),(R u121 Z2942 121)⟩,⟨⟨Z538,Z4132,Z538,Z538⟩,Z1322,Z2264,Z3263⟩,⟨Z764,Z1554,(R (R Z2565 u58 58) u178 178),Z3821⟩⟩,⟨⟨⟨Z160,Z3988,Z160,Z160⟩,Z958,Z1867,Z2804⟩,⟨⟨(R u65 Z431 65),Z4064,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u71 Z1167 71),(R (R Z2143 u58 58) u170 170),(R u57 Z3012 57)⟩,⟨⟨Z583,Z4156,Z583,Z583⟩,(R (R Z1365 u28 28) u155 155),Z2340,Z3325⟩,⟨(R u65 Z845 65),Z1597,(R Z2619 u179 179),Z3906⟩⟩,⟨⟨⟨Z191,Z4006,Z191,Z191⟩,Z1007,(R u37 Z1910 37),(R u120 Z2889 120)⟩,⟨⟨Z476,Z4083,Z476,Z476⟩,(R u120 Z1215 120),Z2217,(R u57 Z3124 57)⟩,⟨Z644,Z1428,Z2430,Z3445⟩,⟨Z878,(R u37 (R u1 Z1678 1) 37),(R u60 Z2661 60),Z3928⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3955,(R u1 Z38 1),(R u1 Z38 1)⟩,Z905,Z1754,(R u101 Z2736 101)⟩,⟨⟨(R u71 Z332 71),Z4028,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1062,(R u120 Z2049 120),(R u121 Z2930 121)⟩,⟨⟨Z512,Z4113,Z512,Z512⟩,(R u121 Z1274 121),(R u60 Z2240 60),Z3211⟩,⟨(R u7 Z725 7),Z1501,(R u121 Z2516 121),Z3663⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3973 u14 14),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z932,Z1817,Z2786⟩,⟨⟨(R u71 Z368 71),Z4049,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1128 u94 94),(R u121 Z2096 121),(R u121 Z2977 121)⟩,⟨⟨Z546,Z4138,Z546,Z546⟩,(R Z1335 u94 94),(R Z2274 u124 124),(R u64 (R u60 Z3276 60) 64)⟩,⟨(R Z782 u14 14),Z1564,Z2577,Z3854⟩⟩,⟨⟨⟨Z164,Z3992,Z164,Z164⟩,Z969,(R u37 Z1873 37),(R Z2830 u56 56)⟩,⟨⟨Z444,(R Z4068 u96 96),Z444,Z444⟩,(R u71 Z1174 71),(R Z2165 u110 110),(R u121 Z3036 121)⟩,⟨⟨Z594,Z4167,Z594,Z594⟩,Z1376,Z2382,Z3352⟩,⟨(R u65 Z856 65),(R Z1602 u96 96),Z2642,Z3913⟩⟩,⟨⟨⟨Z288,Z4010,Z288,Z288⟩,Z1018,(R u101 Z1934 101),(R u120 Z2898 120)⟩,⟨⟨Z480,Z4088,Z480,Z480⟩,(R u120 Z1227 120),Z2221,(R u121 Z3138 121)⟩,⟨Z679,(R (R Z1445 u96 96) u124 124),Z2439,Z3488⟩,⟨Z882,(R u101 (R u65 Z1704 65) 101),(R u120 Z2674 120),Z3938⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3943,(R u65 Z21 65),(R u65 Z21 65)⟩,Z889,Z1728,Z2683⟩,⟨⟨(R Z296 u69 69),Z4017,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1023,(R u37 (R u7 Z1971 7) 37),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z485,Z4099,Z485,Z485⟩,(R u57 Z1244 57),Z2227,(R u121 Z3150 121)⟩,⟨(R Z700 u110 110),(R Z1472 u157 157),(R Z2483 u110 110),Z3521⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3962 u14 14),(R u65 Z63 65),(R u65 Z63 65)⟩,Z910,Z1760,Z2753⟩,⟨⟨(R u7 Z341 7),(R Z4035 u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1076,Z2055,(R u121 Z2935 121)⟩,⟨⟨Z522,Z4120,Z522,Z522⟩,Z1288,Z2251,Z3253⟩,⟨(R u71 Z742 71),Z1509,(R u121 Z2532 121),Z3745⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3980,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z944,(R Z1842 u164 164),(R u120 Z2793 120)⟩,⟨⟨(R u1 Z389 1),Z4055,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u7 Z1139 7),Z2112,(R u121 Z2982 121)⟩,⟨⟨(R (R Z570 u28 28) u140 140),Z4145,(R (R Z570 u28 28) u140 140),(R (R Z570 u28 28) u140 140)⟩,(R Z1340 u94 94),(R u101 Z2316 101),Z3318⟩,⟨Z797,Z1577,Z2592,(R Z3898 u14 14)⟩⟩,⟨⟨⟨Z184,Z3999,Z184,Z184⟩,(R (R Z995 u28 28) u148 148),(R u101 Z1892 101),(R u120 Z2839 120)⟩,⟨⟨Z460,(R Z4073 u96 96),Z460,Z460⟩,Z1187,Z2170,(R u121 Z3041 121)⟩,⟨(R (R Z621 u5 5) u14 14),Z1389,Z2412,Z3386⟩,⟨Z868,Z1614,Z2647,Z3919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3947,(R u65 Z26 65),(R u65 Z26 65)⟩,Z895,Z1734,(R u120 Z2692 120)⟩,⟨⟨(R u71 Z319 71),Z4021,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1050,(R u101 (R u71 Z1997 71) 101),(R u57 Z2922 57)⟩,⟨⟨Z493,Z4104,Z493,Z493⟩,(R u57 Z1251 57),(R u60 Z2233 60),(R (R Z3183 u58 58) u190 190)⟩,⟨(R (R Z704 u94 94) u110 110),Z1489,(R (R Z2487 u110 110) u128 128),Z3610⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3966 u14 14),(R u65 Z67 65),(R u65 Z67 65)⟩,Z915,Z1765,Z2771⟩,⟨⟨(R u71 Z361 71),Z4040,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1109,Z2064,(R u121 Z2939 121)⟩,⟨⟨Z529,Z4129,Z529,Z529⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2258,(R Z3260 u128 128)⟩,⟨(R u71 Z751 71),Z1518,Z2548,Z3756⟩⟩,⟨⟨⟨Z157,(R Z3984 u96 96),Z157,Z157⟩,Z950,Z1846,Z2797⟩,⟨⟨(R u65 Z421 65),Z4059,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u71 Z1158 71),(R (R Z2138 u58 58) u170 170),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z574,Z4151,Z574,Z574⟩,(R (R Z1362 u28 28) u155 155),(R Z2325 u110 110),Z3322⟩,⟨(R u1 Z814 1),Z1592,(R Z2615 u179 179),Z3903⟩⟩,⟨⟨⟨Z188,Z4003,Z188,Z188⟩,Z1001,(R u101 Z1899 101),Z2850⟩,⟨⟨Z470,Z4079,Z470,Z470⟩,(R Z1206 u56 56),(R Z2195 u171 171),(R u57 Z3112 57)⟩,⟨Z632,Z1393,Z2420,Z3424⟩,⟨Z875,(R u37 (R u1 Z1666 1) 37),(R u60 Z2655 60),Z3924⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3952,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z902,Z1750,(R u101 Z2729 101)⟩,⟨⟨(R u71 Z328 71),Z4025,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1056,Z2029,(R u57 Z2927 57)⟩,⟨⟨Z500,Z4108,Z500,Z500⟩,(R u121 Z1268 121),(R u60 Z2237 60),(R (R (R Z3208 u94 94) u110 110) u128 128)⟩,⟨(R u7 Z716 7),(R Z1496 u94 94),(R u57 Z2497 57),Z3645⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3970 u14 14),(R u65 Z71 65),(R u65 Z71 65)⟩,Z922,Z1799,(R u120 Z2780 120)⟩,⟨⟨(R u71 Z365 71),Z4044,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1125,(R u57 Z2076 57),(R u121 Z2943 121)⟩,⟨⟨Z540,Z4133,Z540,Z540⟩,Z1328,Z2267,(R u64 (R u60 Z3265 60) 64)⟩,⟨Z775,Z1558,(R (R Z2566 u58 58) u178 178),Z3823⟩⟩,⟨⟨⟨Z161,Z3989,Z161,Z161⟩,Z961,Z1868,Z2806⟩,⟨⟨Z436,(R Z4065 u96 96),Z436,Z436⟩,(R u71 Z1169 71),Z2145,(R u57 Z3013 57)⟩,⟨⟨Z586,Z4157,Z586,Z586⟩,(R (R Z1366 u28 28) u155 155),Z2341,Z3327⟩,⟨(R u65 Z847 65),Z1598,(R Z2620 u179 179),Z3908⟩⟩,⟨⟨⟨Z284,Z4007,Z284,Z284⟩,Z1011,(R u37 Z1911 37),(R u120 Z2891 120)⟩,⟨⟨Z477,Z4085,Z477,Z477⟩,Z1220,Z2218,(R u121 Z3132 121)⟩,⟨(R Z647 u69 69),Z1434,Z2432,Z3446⟩,⟨Z879,(R u101 (R u65 Z1692 65) 101),(R u60 Z2662 60),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3958,(R u1 Z39 1),(R u1 Z39 1)⟩,Z906,Z1755,(R u101 Z2738 101)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4029,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1067,(R u120 Z2051 120),(R u121 Z2931 121)⟩,⟨⟨Z514,Z4114,Z514,Z514⟩,(R u121 Z1276 121),Z2241,Z3231⟩,⟨(R u71 Z733 71),Z1502,(R u121 Z2519 121),Z3665⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3974 u14 14),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z935,Z1818,Z2788⟩,⟨⟨(R u71 Z369 71),(R Z4050 u96 96),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1129,(R u121 Z2100 121),(R u121 Z2978 121)⟩,⟨⟨Z547,Z4139,Z547,Z547⟩,(R Z1336 u94 94),(R Z2275 u124 124),(R u64 (R u60 Z3277 60) 64)⟩,⟨Z785,Z1565,Z2588,Z3866⟩⟩,⟨⟨⟨Z178,Z3993,Z178,Z178⟩,Z970,(R u37 (R Z1888 u5 5) 37),(R u120 Z2833 120)⟩,⟨⟨Z450,(R Z4069 u96 96),Z450,Z450⟩,(R u71 Z1175 71),(R Z2166 u110 110),(R u121 Z3037 121)⟩,⟨Z595,Z1378,Z2383,Z3353⟩,⟨Z859,(R Z1603 u96 96),Z2643,Z3914⟩⟩,⟨⟨⟨Z289,Z4011,Z289,Z289⟩,Z1019,(R u101 Z1937 101),(R u120 Z2901 120)⟩,⟨⟨Z481,Z4089,Z481,Z481⟩,(R Z1229 u96 96),Z2222,(R u121 Z3142 121)⟩,⟨Z680,(R (R Z1446 u96 96) u124 124),Z2466,Z3495⟩,⟨Z883,Z1712,Z2676,(R Z3939 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3944,(R u65 Z22 65),(R u65 Z22 65)⟩,Z891,Z1729,(R u120 Z2685 120)⟩,⟨⟨(R Z298 u69 69),Z4018,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1032,(R u37 (R u7 Z1973 7) 37),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z486,Z4100,Z486,Z486⟩,(R u57 Z1245 57),(R u60 Z2229 60),Z3158⟩,⟨(R (R Z701 u94 94) u110 110),(R Z1473 u157 157),(R (R Z2484 u110 110) u128 128),Z3550⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3963 u14 14),(R u65 Z64 65),(R u65 Z64 65)⟩,Z912,Z1761,Z2758⟩,⟨⟨(R u7 Z342 7),Z4037,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1083,(R u120 Z2056 120),(R u121 Z2936 121)⟩,⟨⟨Z523,Z4121,Z523,Z523⟩,Z1305,Z2253,Z3257⟩,⟨(R u71 Z745 71),Z1511,Z2537,Z3746⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3981,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z945,(R Z1843 u164 164),(R u120 Z2794 120)⟩,⟨⟨(R u1 Z392 1),Z4056,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u7 Z1146 7),Z2117,(R Z2998 u124 124)⟩,⟨⟨(R (R Z571 u28 28) u140 140),Z4146,(R (R Z571 u28 28) u140 140),(R (R Z571 u28 28) u140 140)⟩,Z1341,(R u101 Z2317 101),Z3319⟩,⟨Z799,Z1579,Z2593,Z3900⟩⟩,⟨⟨⟨Z185,Z4000,Z185,Z185⟩,(R (R Z996 u28 28) u148 148),(R u101 Z1895 101),(R u120 Z2841 120)⟩,⟨⟨(R Z462 u14 14),(R Z4074 u96 96),(R Z462 u14 14),(R Z462 u14 14)⟩,Z1193,(R Z2191 u171 171),(R u64 (R u60 Z3057 60) 64)⟩,⟨Z626,Z1390,Z2414,Z3388⟩,⟨Z869,(R u64 Z1626 64),(R u60 Z2649 60),Z3920⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3948,(R u65 Z31 65),(R u65 Z31 65)⟩,Z897,Z1735,(R Z2697 u124 124)⟩,⟨⟨(R u71 Z320 71),Z4022,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1051,(R u101 (R u71 Z1999 71) 101),(R u57 Z2923 57)⟩,⟨⟨Z496,Z4105,Z496,Z496⟩,(R u57 Z1253 57),Z2234,(R (R Z3205 u110 110) u128 128)⟩,⟨Z705,Z1490,Z2488,Z3632⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3967 u14 14),(R u65 Z68 65),(R u65 Z68 65)⟩,Z916,Z1773,Z2772⟩,⟨⟨(R u71 Z362 71),Z4041,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1121,(R u57 Z2067 57),(R u121 Z2940 121)⟩,⟨⟨Z531,Z4130,Z531,Z531⟩,(R (R Z1313 u58 58) u154 154),Z2260,(R Z3261 u128 128)⟩,⟨Z754,(R Z1524 u14 14),(R (R Z2562 u58 58) u178 178),Z3810⟩⟩,⟨⟨⟨Z158,Z3986,Z158,Z158⟩,Z952,Z1852,Z2798⟩,⟨⟨(R u65 Z422 65),Z4060,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u71 Z1161 71),(R (R Z2140 u58 58) u170 170),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z575,Z4152,Z575,Z575⟩,(R (R Z1363 u28 28) u155 155),Z2330,Z3323⟩,⟨(R u65 Z840 65),Z1594,(R Z2616 u179 179),Z3904⟩⟩,⟨⟨⟨Z189,Z4004,Z189,Z189⟩,Z1005,(R u101 Z1901 101),(R u120 Z2886 120)⟩,⟨⟨Z472,Z4080,Z472,Z472⟩,Z1209,Z2198,(R u57 Z3117 57)⟩,⟨Z635,Z1422,Z2421,Z3425⟩,⟨Z876,(R u37 (R u1 Z1672 1) 37),(R u60 Z2656 60),Z3925⟩⟩⟩,⟨⟨⟨⟨Z35,Z3953,Z35,Z35⟩,Z903,Z1752,(R u101 Z2732 101)⟩,⟨⟨(R u71 Z330 71),Z4026,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1058,(R Z2035 u56 56),(R u57 Z2928 57)⟩,⟨⟨Z503,Z4109,Z503,Z503⟩,(R u121 Z1270 121),Z2238,(R (R Z3209 u94 94) u110 110)⟩,⟨(R u7 Z722 7),(R Z1497 u94 94),(R u57 Z2499 57),Z3651⟩⟩,⟨⟨⟨Z87,(R Z3971 u14 14),Z87,Z87⟩,Z924,Z1813,(R u120 Z2781 120)⟩,⟨⟨(R u71 Z366 71),Z4045,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1126 u94 94),(R u57 Z2080 57),(R u121 Z2944 121)⟩,⟨⟨Z541,Z4134,Z541,Z541⟩,Z1329,(R Z2270 u124 124),(R u64 (R u60 Z3270 60) 64)⟩,⟨Z776,Z1559,(R (R Z2567 u58 58) u178 178),Z3824⟩⟩,⟨⟨⟨Z162,Z3990,Z162,Z162⟩,Z964,Z1869,Z2819⟩,⟨⟨Z440,(R Z4066 u96 96),Z440,Z440⟩,(R u71 Z1171 71),Z2157,(R u57 Z3014 57)⟩,⟨⟨Z588,Z4160,Z588,Z588⟩,Z1372,Z2346,Z3328⟩,⟨(R u65 Z849 65),(R Z1600 u96 96),Z2626,(R Z3909 u96 96)⟩⟩,⟨⟨⟨Z285,Z4008,Z285,Z285⟩,Z1014,(R u37 Z1913 37),(R u120 Z2892 120)⟩,⟨⟨Z478,Z4086,Z478,Z478⟩,(R u120 Z1221 120),Z2219,(R u121 Z3136 121)⟩,⟨(R Z649 u69 69),(R (R Z1442 u96 96) u124 124),Z2434,Z3469⟩,⟨Z880,(R u101 (R u65 Z1698 65) 101),Z2663,Z3935⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3959,(R u1 Z43 1),(R u1 Z43 1)⟩,Z907,Z1756,(R u101 Z2742 101)⟩,⟨⟨Z334,Z4032,Z334,Z334⟩,(R Z1072 u69 69),Z2052,(R u121 Z2932 121)⟩,⟨⟨Z515,Z4115,Z515,Z515⟩,(R u121 Z1277 121),(R u60 Z2242 60),(R Z3237 u191 191)⟩,⟨(R u71 Z736 71),Z1504,(R u121 Z2523 121),Z3666⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3975 u14 14),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z938,Z1822,(R u120 Z2790 120)⟩,⟨⟨(R u71 Z370 71),Z4052,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u7 Z1132 7),(R u121 Z2102 121),(R u121 Z2979 121)⟩,⟨⟨Z548,Z4140,Z548,Z548⟩,(R Z1337 u94 94),Z2276,(R u64 Z3280 64)⟩,⟨Z788,Z1566,Z2589,Z3868⟩⟩,⟨⟨⟨Z179,Z3994,Z179,Z179⟩,Z973,(R u101 Z1889 101),(R u120 Z2834 120)⟩,⟨⟨Z454,(R Z4070 u96 96),Z454,Z454⟩,Z1182,Z2167,(R u121 Z3038 121)⟩,⟨Z596,Z1381,Z2406,Z3382⟩,⟨Z864,(R Z1604 u96 96),Z2644,Z3915⟩⟩,⟨⟨⟨Z290,Z4012,Z290,Z290⟩,Z1020,(R u101 Z1938 101),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z482,Z4090,Z482,Z482⟩,Z1235,Z2223,(R u121 Z3143 121)⟩,⟨Z683,Z1447,Z2468,Z3500⟩,⟨Z884,Z1724,Z2677,Z3940⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
