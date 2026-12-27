import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2478501 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3457321) (lf 155653) (lf 155653)) (node (lf 1400875) (lf 16107724912) (lf 1400875) (lf 1400875)) (lf 1728707) (lf 7047028777)) (node (node (lf 2214731785) (lf 3457381) (lf 2214731785) (lf 2214731785)) (lf 26941055115281) (lf 647239) (lf 140203907735787)) (node (node (lf 32437673631771) (lf 1695751) (lf 32437673631771) (lf 32437673631771)) (lf 9076653869361651925158) (lf 794697) (lf 8523800663)) (node (node (lf 12953329823) (lf 123156845821996) (lf 12953329823) (lf 12953329823)) (lf 35738356244511) (lf 6510338141) (lf 141304359002353))) (node (node (node (lf 4630618117) (lf 3424567) (lf 4630618117) (lf 4630618117)) (node (lf 1053944579064430763) (lf 14228774996) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1035941177349128326) (lf 68726792478821)) (node (node (lf 1204243) (lf 3441009) (lf 1204243) (lf 1204243)) (lf 106114751766697) (lf 132506252353741) (lf 13577312605488510992464)) (node (node (lf 1286173) (lf 16912539772) (lf 1286173) (lf 1286173)) (lf 94905178124558541550665770) (lf 68725987057755) (lf 8389615707)) (node (node (lf 6644080675) (lf 125356540198966) (lf 6644080675) (lf 6644080675)) (lf 106115691405487) (lf 9445746397716005126304) (lf 3227907))) (node (node (node (lf 92368641532038) (lf 3195205) (lf 92368641532038) (lf 92368641532038)) (node (lf 846773498580123788) (lf 123159530176596) (lf 846773498580123788) (lf 846773498580123788)) (lf 1695949) (lf 132507057873069)) (node (node (lf 14295408787) (lf 3219847) (lf 14295408787) (lf 14295408787)) (lf 3691405347) (lf 14698569875) (lf 974965)) (node (node (lf 8117414155484147122316) (lf 125354795368476) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 68723839311931) (lf 121510733455517) (lf 14020088513050675347548)) (node (node (lf 56628003282983) (lf 131953878499386) (lf 56628003282983) (lf 56628003282983)) (lf 9371810785588751548590) (lf 15839568068) (lf 3326221))) (node (node (node (lf 647215) (lf 3391829) (lf 647215) (lf 647215)) (node (lf 11879702695) (lf 139653010145376) (lf 11879702695) (lf 11879702695)) (lf 5167947789) (lf 8855504637150434525356)) (node (node (lf 118209782145171) (lf 11274616839) (lf 118209782145171) (lf 118209782145171)) (lf 12617973938) (lf 5839052823) (lf 2056403)) (node (node (lf 12819095707) (lf 123156577386536) (lf 12819095707) (lf 12819095707)) (lf 139100906021037) (lf 69825498701911) (lf 2089087)) (node (node (lf 8486322024707295297670) (lf 589891) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 141300197744829) (lf 62129454243941) (lf 3326235)))) (node (node (node (node (lf 548899) (lf 3391789) (lf 548899) (lf 548899)) (node (lf 10994520702001000833058) (lf 17047249022) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 55530236715013) (lf 7449960547)) (node (node (lf 5436088337) (lf 3457383) (lf 5436088337) (lf 5436088337)) (lf 62125695672337) (lf 1695943) (lf 140203907735727)) (node (node (lf 10404369013426501148690) (lf 14228185172) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 9076653868811560468630) (lf 6376087579) (lf 7986667575)) (node (node (lf 12953329821) (lf 138550008840236) (lf 12953329821) (lf 12953329821)) (lf 69823350956087) (lf 53332555735073) (lf 141304358904001))) (node (node (node (lf 188423) (lf 3391803) (lf 188423) (lf 188423)) (node (lf 59926672416811) (lf 15034081376) (lf 59926672416811) (lf 59926672416811)) (lf 4899528713) (lf 62129722662989)) (node (node (lf 82814444134824463330082835) (lf 3359091) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 132504104607917) (lf 1008921229322190992) (lf 13577312604388730732592)) (node (node (lf 51131384602653) (lf 94568469331996) (lf 51131384602653) (lf 51131384602653)) (lf 138001394393243) (lf 68725987057749) (lf 8523833403)) (node (node (lf 12013887651) (lf 139650191573046) (lf 12013887651) (lf 12013887651)) (lf 106115691372703) (lf 7181475939) (lf 3326211))) (node (node (node (lf 9887797112474236461060) (lf 3227975) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 1062952877965025420) (lf 138552693194836) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 1794255) (lf 139104396091621)) (node (node (lf 14295474325) (lf 3441021) (lf 14295474325) (lf 14295474325)) (lf 11289668611578869858322) (lf 5704818709) (lf 1007735)) (node (node (lf 2214846487) (lf 139648446742556) (lf 2214846487) (lf 2214846487)) (lf 35738221912093) (lf 123709890928797) (lf 114852565098911132447113276)) (node (node (lf 88859811120685952352403462) (lf 13087801408) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 9371806279240076607646) (lf 15839568068) (lf 3260687))) (node (node (node (lf 1433745) (lf 3277151) (lf 1433745) (lf 1433745)) (node (lf 12819226795) (lf 139653278580836) (lf 12819226795) (lf 12819226795)) (lf 14832771277) (lf 1957999)) (node (node (lf 12416376981) (lf 12214255623) (lf 12416376981) (lf 12416376981)) (lf 12617973908) (lf 999917328870719638) (lf 1024117)) (node (node (lf 14966841503) (lf 138549740404776) (lf 14966841503) (lf 14966841503)) (lf 16980123837) (lf 105785658223678075989245982) (lf 14093884496544902398014)) (node (node (lf 89464347790445215167578120) (lf 1695939) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 9445602264933595545776) (lf 7584161895) (lf 3277089)))) (node (node (node (node (lf 1335443) (lf 3178801) (lf 1335443) (lf 1335443)) (node (lf 129204361732267) (lf 14362001480) (lf 129204361732267) (lf 129204361732267)) (lf 125908377247941) (lf 16846266603)) (node (node (lf 14026940557) (lf 3211631) (lf 14026940557) (lf 14026940557)) (lf 62126769446929) (lf 62127843418185) (lf 8855513644349823500462)) (node (node (lf 120409073885339) (lf 15033491552) (lf 120409073885339) (lf 120409073885339)) (lf 106115288719529) (lf 14832853147) (lf 16577781975)) (node (node (lf 12953329809) (lf 12214362166) (lf 12953329809) (lf 12953329809)) (lf 34638576148511) (lf 123710025212065) (lf 141304224555201))) (node (node (node (lf 1237127) (lf 3350935) (lf 1237127) (lf 1237127)) (node (lf 59927477723173) (lf 15436734566) (lf 59927477723173) (lf 59927477723173)) (lf 5436416009) (lf 68726792429645)) (node (node (lf 12013756563) (lf 3375481) (lf 12013756563) (lf 12013756563)) (lf 132503030800529) (lf 6107603027) (lf 132507191877809)) (node (node (lf 85837127663781805736230924) (lf 10469531676) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 9224227824150620029098) (lf 68725718556749) (lf 16980599003)) (node (node (lf 55528357404707) (lf 12482838586) (lf 55528357404707) (lf 55528357404707)) (lf 105015911309487) (lf 1876069) (lf 3482023))) (node (node (node (lf 112711552966797) (lf 3260747) (lf 112711552966797) (lf 112711552966797)) (node (lf 4228259887) (lf 126458199326806) (lf 4228259887) (lf 4228259887)) (lf 1925339) (lf 139104396091565)) (node (node (lf 47832446984211) (lf 3359103) (lf 47832446984211) (lf 47832446984211)) (lf 1466515) (lf 121510330671253) (lf 1007699)) (node (node (lf 6375596059) (lf 105564391079976) (lf 6375596059) (lf 6375596059)) (lf 12953559227) (lf 121510330736797) (lf 141304224653501)) (node (node (lf 100617059377319) (lf 116561118134336) (lf 100617059377319) (lf 100617059377319)) (lf 1441187619047702576) (lf 108203214782563847118798886) (lf 3424531))) (node (node (node (lf 1433759) (lf 3375457) (lf 1433759) (lf 1433759)) (node (lf 16040583343) (lf 138554572243056) (lf 16040583343) (lf 16040583343)) (lf 15906480325) (lf 62129856897071)) (node (node (lf 12416458901) (lf 12885426183) (lf 12416458901) (lf 12416458901)) (lf 11437512784544503578662) (lf 9076798001593970114710) (lf 8389566549)) (node (node (lf 53330676293663) (lf 105564659515436) (lf 53330676293663) (lf 53330676293663)) (lf 12684992669) (lf 123710025162911) (lf 140204578693311)) (node (node (lf 97318121824393) (lf 14362894422) (lf 97318121824393) (lf 97318121824393)) (lf 9445602263833815416992) (lf 7584161893) (lf 3326245)))) (node (node (node (node (lf 872488965) (lf 3326257) (lf 872488965) (lf 872488965)) (node (lf 102816082649251) (lf 16107044936) (lf 102816082649251) (lf 102816082649251)) (lf 1630279) (lf 1126030764565946538)) (node (node (lf 11879587985) (lf 3309935) (lf 11879587985) (lf 11879587985)) (lf 132503030849709) (lf 62127843385361) (lf 62129856946281)) (node (node (lf 981871590655615122) (lf 15436144742) (lf 981871590655615122) (lf 981871590655615122)) (lf 1581241) (lf 14698569883) (lf 206716105818216)) (node (node (lf 8265006124671624773776) (lf 13893025846) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 69823216672815) (lf 123709890896033) (lf 1157564759124213952))) (node (node (node (lf 22541129293829) (lf 3473729) (lf 22541129293829) (lf 22541129293829)) (node (lf 130304007577771) (lf 16913129596) (lf 130304007577771) (lf 130304007577771)) (lf 876623) (lf 110016382146554406048989228)) (node (node (lf 46731190509587) (lf 3473785) (lf 46731190509587) (lf 46731190509587)) (lf 8855301943827497320592) (lf 14698586323) (lf 1085498367919390896)) (node (node (lf 121508719763613) (lf 13892812828) (lf 121508719763613) (lf 121508719763613)) (lf 9224227823600260169882) (lf 123709890978005) (lf 17114816699)) (node (node (lf 10773348923200854310916) (lf 117660227125306) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 140200551866527) (lf 107598678076773038304280612) (lf 3211529))) (node (node (node (lf 385041) (lf 3211601) (lf 385041) (lf 385041)) (node (lf 4228243495) (lf 125359358771296) (lf 4228243495) (lf 4228243495)) (lf 6241787981) (lf 130307497500845)) (node (node (lf 14429642899) (lf 3473791) (lf 14429642899) (lf 14429642899)) (lf 12550824099) (lf 990909030104334484) (lf 111830139851395718072385586)) (node (node (lf 10805829783) (lf 11274936360) (lf 10805829783) (lf 10805829783)) (lf 12685107373) (lf 9298167940976811278492) (lf 1153060609606910140)) (node (node (lf 127005875364007) (lf 126456722931776) (lf 127005875364007) (lf 127005875364007)) (lf 1441187618913386528) (lf 135255904018598) (lf 3277079))) (node (node (node (lf 1187857) (lf 3539297) (lf 1187857) (lf 1187857)) (lf 35737416622121) (lf 15906480269) (lf 110620845065368920025317422)) (node (node (lf 101165137297544) (lf 1105987) (lf 101165137297544) (lf 101165137297544)) (lf 93696104730988573316399126) (lf 712777) (lf 974951)) (node (node (lf 10625756950164884652048) (lf 11543371820) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 9298023808194401632412) (lf 8265145767599913156766) (lf 9445881521099733975230)) (node (node (lf 96768366002312) (lf 15302418532) (lf 96768366002312) (lf 96768366002312)) (lf 680003) (lf 7047258153) (lf 3326247))))) (node (node (node (node (node (lf 548869) (lf 3522857) (lf 548869) (lf 548869)) (node (lf 32438747504683) (lf 16912449603) (lf 32438747504683) (lf 32438747504683)) (lf 1613893) (lf 1925227)) (node (node (lf 3288473609) (lf 3539301) (lf 3288473609) (lf 3288473609)) (lf 62125695672361) (lf 778319) (lf 132507192090799)) (node (node (lf 32437539397651) (lf 1105999) (lf 32437539397651) (lf 32437539397651)) (lf 9076653869361651925142) (lf 1794139) (lf 8523800631)) (node (node (lf 15100813471) (lf 125355869110316) (lf 15100813471) (lf 15100813471)) (lf 69823350956091) (lf 6510338081) (lf 141304359002337))) (node (node (node (lf 4630814725) (lf 3473719) (lf 4630814725) (lf 4630814725)) (node (lf 1053944579064422562) (lf 14362001487) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 44535120453701) (lf 59930565189677)) (node (node (lf 1812111379) (lf 3457393) (lf 1812111379) (lf 1812111379)) (lf 97318390276241) (lf 123709085556881) (lf 13577312605488510992432)) (node (node (lf 51129505521691) (lf 17046683655) (lf 51129505521691) (lf 51129505521691)) (lf 94905178124558541550665754) (lf 53332555816989) (lf 8389615675)) (node (node (lf 2886000675) (lf 126456051843126) (lf 2886000675) (lf 2886000675)) (lf 106115691405471) (lf 1153045214564843680) (lf 3252619))) (node (node (node (lf 24740957921293) (lf 3227973) (lf 24740957921293) (lf 24740957921293)) (node (lf 1062952877965025450) (lf 125358553464916) (lf 1062952877965025450) (lf 1062952877965025450)) (lf 1679555) (lf 139104127639781)) (node (node (lf 10537312403) (lf 3375485) (lf 10537312403) (lf 10537312403)) (lf 3691405331) (lf 1744981) (lf 1007733)) (node (node (lf 8117414157133615890572) (lf 126454307012636) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 33539064438813) (lf 139103053766813) (lf 14020088513050675347516)) (node (node (lf 56628540153895) (lf 138550948364346) (lf 56628540153895) (lf 56628540153895)) (lf 9371810785588751548574) (lf 1933541) (lf 3162383))) (node (node (node (lf 9961593105864873607174) (lf 3424597) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 12819243183) (lf 126459138850916) (lf 12819243183) (lf 12819243183)) (lf 7315628109) (lf 9298240007368015970476)) (node (node (lf 118209782210711) (lf 11275395112) (lf 118209782210711) (lf 118209782210711)) (lf 103366442500244) (lf 47834326425623) (lf 2056371)) (node (node (lf 14966579355) (lf 125355600674856) (lf 14966579355) (lf 14966579355)) (lf 139100906021021) (lf 69825498701855) (lf 69827243663455)) (node (node (lf 1384489) (lf 1597512) (lf 1384489) (lf 1384489)) (lf 106115691389105) (lf 7047274597) (lf 3391773)))) (node (node (node (node (lf 9518817198302440767492) (lf 3440941) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 10994736874783114616866) (lf 647240) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 55531042086981) (lf 7449960491)) (node (node (lf 5436219409) (lf 3539303) (lf 5436219409) (lf 5436219409)) (lf 35737416572945) (lf 1827023) (lf 140203773485287)) (node (node (lf 102815008792731) (lf 14362001415) (lf 102815008792731) (lf 102815008792731)) (lf 12953526455) (lf 14967087323) (lf 17114783975)) (node (node (lf 15100813469) (lf 139649520484396) (lf 15100813469) (lf 15100813469)) (lf 69823350956079) (lf 12986944728738600452128) (lf 141304358772929))) (node (node (node (lf 319495) (lf 3440955) (lf 319495) (lf 319495)) (node (lf 33538393350181) (lf 15301640271) (lf 33538393350181) (lf 33538393350181)) (lf 5436416069) (lf 62129722662957)) (node (node (lf 10134659219) (lf 3391859) (lf 10134659219) (lf 10134659219)) (lf 132503030833297) (lf 1080978823360118928) (lf 141303419363565)) (node (node (lf 85837127663781805736280084) (lf 100066027552796) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 105015911211163) (lf 68725987057741) (lf 8255135803)) (node (node (lf 97867944738979) (lf 105565599039546) (lf 97867944738979) (lf 97867944738979)) (lf 140200686117047) (lf 6778806307) (lf 3350935))) (node (node (node (lf 9887797121270329483268) (lf 3342663) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1433647) (lf 139652204838996) (lf 1433647) (lf 1433647)) (lf 1925327) (lf 132507057823949)) (node (node (lf 1745045) (lf 3473789) (lf 1745045) (lf 1745045)) (lf 1499315) (lf 102762974726246480931749908) (lf 974947)) (node (node (lf 4228128799) (lf 94569274638376) (lf 4228128799) (lf 4228128799)) (lf 68723839311917) (lf 139103322218701) (lf 14020088509751603462204)) (node (node (lf 96218610196643) (lf 12885491776) (lf 96218610196643) (lf 96218610196643)) (lf 1581121) (lf 1892455) (lf 3293455))) (node (node (node (lf 1695889) (lf 3293535) (lf 1695889) (lf 1695889)) (node (lf 16040452267) (lf 131956831289446) (lf 16040452267) (lf 16040452267)) (lf 15906513101) (lf 62129856929895)) (node (node (lf 10805764233) (lf 12214919222) (lf 10805764233) (lf 10805764233)) (lf 1499191) (lf 1108007568553951382) (lf 958565)) (node (node (lf 8191210140627843104918) (lf 139649252048936) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115557073053) (lf 123710025195735) (lf 14093884496544365527102)) (node (node (lf 10920940888539839889416) (lf 14227767363) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 9445602264933595545760) (lf 62129454243881) (lf 3293473)))) (node (node (node (node (lf 1597587) (lf 3244337) (lf 1597587) (lf 1597587)) (node (lf 102815948431523) (lf 15033172040) (lf 102815948431523) (lf 102815948431523)) (lf 116561924366530) (lf 15906726059)) (node (node (lf 10805715081) (lf 3244399) (lf 10805715081) (lf 10805715081)) (lf 91882494582086001678942224) (lf 62128917192781) (lf 9372026984762365821102)) (node (node (lf 102815008776339) (lf 15301640199) (lf 102815008776339) (lf 102815008776339)) (lf 12953526455) (lf 14967070931) (lf 16577781943)) (node (node (lf 15100813457) (lf 13087719478) (lf 15100813457) (lf 15100813457)) (lf 69823216705591) (lf 123710025113761) (lf 141303419248833))) (node (node (node (lf 1368199) (lf 3375425) (lf 1368199) (lf 1368199)) (node (lf 90673421238059478307651620) (lf 16107044943) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 647245) (lf 68726792429613)) (node (node (lf 14161240211) (lf 3408249) (lf 14161240211) (lf 14161240211)) (lf 132504104607889) (lf 5704933395) (lf 132507057660081)) (node (node (lf 88521223397525) (lf 13087506460) (lf 88521223397525) (lf 88521223397525)) (lf 9224227824150620029082) (lf 68725718556701) (lf 16980598971)) (node (node (lf 55528357437477) (lf 12482895930) (lf 55528357437477) (lf 55528357437477)) (lf 105015911309471) (lf 59930430972003) (lf 3547567))) (node (node (node (lf 94568470151309) (lf 3293515) (lf 94568470151309) (lf 94568470151309)) (node (lf 7449485359) (lf 131955757547606) (lf 7449485359) (lf 7449485359)) (lf 1053962173398220994) (lf 132507057627309)) (node (node (lf 47832447049751) (lf 3383707) (lf 47832447049751) (lf 47832447049751)) (lf 12550856883) (lf 120960574963908) (lf 1007667)) (node (node (lf 4228112407) (lf 11274838056) (lf 4228112407) (lf 4228112407)) (lf 106115557187757) (lf 139103053717661) (lf 141304224522429)) (node (node (lf 127005338443943) (lf 117660629778496) (lf 127005338443943) (lf 127005338443943)) (lf 1441187619047702560) (lf 108203214755541699262988326) (lf 3162391))) (node (node (node (lf 1695903) (lf 3440993) (lf 1695903) (lf 1695903)) (node (lf 1450033) (lf 139654083887216) (lf 1450033) (lf 1450033)) (lf 13758931085) (lf 69826572574767)) (node (node (lf 12416360585) (lf 12886007872) (lf 12416360585) (lf 12416360585)) (lf 11437512784544503578646) (lf 5839167561) (lf 7852564565)) (node (node (lf 35736342732817) (lf 11543273516) (lf 35736342732817) (lf 35736342732817)) (lf 16980091053) (lf 140202833862815) (lf 140203773386943)) (node (node (lf 101716168335497) (lf 15033172035) (lf 101716168335497) (lf 101716168335497)) (lf 1597507) (lf 62129454227529) (lf 3211559)))) (node (node (node (node (lf 2483101701) (lf 3277107) (lf 2483101701) (lf 2483101701)) (node (lf 129205167022243) (lf 16912449608) (lf 129205167022243) (lf 129205167022243)) (lf 56630687899719) (lf 1941613)) (node (node (lf 14027071633) (lf 3342703) (lf 14027071633) (lf 14027071633)) (lf 106114751783081) (lf 62128917192721) (lf 62129856946225)) (node (node (lf 981886983952629915) (lf 16107044871) (lf 981886983952629915) (lf 981886983952629915)) (lf 1515689) (lf 16846119067) (lf 2056315)) (node (node (lf 1335331) (lf 116560447045686) (lf 1335331) (lf 1335331)) (lf 69823216672799) (lf 1153045214564942032) (lf 1157564758318907584))) (node (node (node (lf 40133315338245) (lf 3506497) (lf 40133315338245) (lf 40133315338245)) (node (lf 130304812884139) (lf 17046683727) (lf 130304812884139) (lf 130304812884139)) (lf 745539) (lf 110016824868412175078228012)) (node (node (lf 46731190509573) (lf 3506553) (lf 46731190509573) (lf 46731190509573)) (lf 8855301943827497287824) (lf 14295916691) (lf 9445818464107209818288)) (node (node (lf 6936696433977169445004) (lf 116558702215196) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 1548349) (lf 139103322218715) (lf 16846250171)) (node (node (lf 1368103) (lf 123157785346106) (lf 1368103) (lf 1368103)) (lf 140200551833775) (lf 107598382910851810972958756) (lf 3227913))) (node (node (node (lf 647185) (lf 3244369) (lf 647185) (lf 647185)) (node (lf 7449468967) (lf 126458870415456) (lf 7449468967) (lf 7449468967)) (lf 7315529805) (lf 139104127393965)) (node (node (lf 12282224791) (lf 3539327) (lf 12282224791) (lf 12282224791)) (lf 12550824083) (lf 120960574849172) (lf 2056439)) (node (node (lf 12819112095) (lf 13892911144) (lf 12819112095) (lf 12819112095)) (lf 12685107357) (lf 9298154428528259072156) (lf 1153060609606779068)) (node (node (lf 6715398561535624495238) (lf 131954281152576) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 106115691421881) (lf 130857387475110) (lf 3293463))) (node (node (node (lf 1140957193) (lf 3375461) (lf 1140957193) (lf 1140957193)) (lf 62125695688745) (lf 8707854109071898083468) (lf 110621361578709332567638062)) (node (node (lf 101165808402568) (lf 1597575) (lf 101165808402568) (lf 101165808402568)) (lf 135802505339063) (lf 6510256201) (lf 974935)) (node (node (lf 10625756967207516225552) (lf 13892943916) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 1564735) (lf 9371954918371161129118) (lf 9445881521099197104318)) (node (node (lf 101166412513416) (lf 15435874371) (lf 101166412513416) (lf 101166412513416)) (lf 811075) (lf 7584161865) (lf 3375401))))) (node (node (node (node (node (lf 286739) (lf 3195179) (lf 286739) (lf 286739)) (node (lf 32438613270563) (lf 16913031292) (lf 32438613270563) (lf 32438613270563)) (lf 55530505183301) (lf 7449976939)) (node (node (lf 5435957257) (lf 3359079) (lf 5435957257) (lf 5435957257)) (lf 35737416605713) (lf 909391) (lf 140203907735783)) (node (node (lf 50031738724379) (lf 1695879) (lf 50031738724379) (lf 50031738724379)) (lf 9076626847213796245654) (lf 6376104027) (lf 7986798679)) (node (node (lf 123708011454623) (lf 126455380754476) (lf 123708011454623) (lf 123708011454623)) (lf 35738356211759) (lf 53332689952801) (lf 141304359002305))) (node (node (node (lf 1105927) (lf 3522871) (lf 1105927) (lf 1105927)) (node (lf 1417261) (lf 14362992726) (lf 1417261) (lf 1417261)) (lf 4899528773) (lf 68726792478765)) (node (node (lf 1812127763) (lf 3482023) (lf 1812127763) (lf 1812127763)) (lf 132503030833321) (lf 132505178579089) (lf 111225344864161882050265136)) (node (node (lf 51129237069837) (lf 17046757502) (lf 51129237069837) (lf 51129237069837)) (lf 105016045559979) (lf 68725718605909) (lf 8523833451)) (node (node (lf 11476983971) (lf 131953610063926) (lf 11476983971) (lf 11476983971)) (lf 140200686117051) (lf 1153045214430625952) (lf 3285391))) (node (node (node (lf 24740957888517) (lf 3293509) (lf 24740957888517) (lf 24740957888517)) (node (lf 1062946280693907596) (lf 126458065109076) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 1794253) (lf 130307900350637)) (node (node (lf 14295408787) (lf 3391869) (lf 14295408787) (lf 14295408787)) (lf 3959840803) (lf 6241820755) (lf 958563)) (node (node (lf 1302559) (lf 131951865233436) (lf 1302559) (lf 1302559)) (lf 68723570860077) (lf 123709890928845) (lf 14020088513050675216444)) (node (node (lf 56628540203047) (lf 139650460008506) (lf 56628540203047) (lf 56628540203047)) (lf 9371810785588751483038) (lf 15839568068) (lf 3211535))) (node (node (node (lf 1187975) (lf 3277149) (lf 1187975) (lf 1187975)) (node (lf 16040468655) (lf 131956697071716) (lf 16040468655) (lf 16040468655)) (lf 100344827939109294114897932) (lf 9298226494919463764140)) (node (node (lf 7896026205551422750854) (lf 11543085063) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12349489300) (lf 52232641372183) (lf 1728691)) (node (node (lf 12819095703) (lf 126455112319016) (lf 12819095703) (lf 12819095703)) (lf 12953559213) (lf 69825364418591) (lf 14093884496544902529118)) (node (node (lf 57727649128487) (lf 1695811) (lf 57727649128487) (lf 57727649128487)) (lf 141300197744817) (lf 57731273498697) (lf 3522845)))) (node (node (node (node (lf 1204359) (lf 3457325) (lf 1204359) (lf 1204359)) (node (lf 96218878664867) (lf 1695816) (lf 96218878664867) (lf 96218878664867)) (lf 55531042021381) (lf 109412288176133265261609002)) (node (node (lf 82209907429036952849055752) (lf 3359083) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 62126769446953) (lf 1958095) (lf 131407411994799)) (node (node (lf 102814874558611) (lf 14362402902) (lf 102814874558611) (lf 102814874558611)) (lf 12416639145) (lf 14832853203) (lf 17114783959)) (node (node (lf 106113677893777) (lf 102266795671606) (lf 106113677893777) (lf 106113677893777)) (lf 69823350956063) (lf 123710025212113) (lf 141304224686305))) (node (node (node (lf 581639) (lf 3522875) (lf 581639) (lf 581639)) (node (lf 59926672416805) (lf 15302516836) (lf 59926672416805) (lf 59926672416805)) (lf 44535120437257) (lf 68727060930637)) (node (node (lf 10403094675) (lf 3424627) (lf 10403094675) (lf 10403094675)) (lf 106114751733905) (lf 1728595) (lf 132507192107217)) (node (node (lf 85837127663781805736280076) (lf 102265050841116) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 138001528610971) (lf 53332555702301) (lf 17114833147)) (node (node (lf 24741763391523) (lf 12482797626) (lf 24741763391523) (lf 24741763391523)) (lf 140200686117039) (lf 7181492323) (lf 3416479))) (node (node (node (lf 95118293082253) (lf 3195211) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288719403) (lf 123159664394326) (lf 3288719403) (lf 3288719403)) (lf 1794243) (lf 132507057823917)) (node (node (lf 14295474325) (lf 3506557) (lf 14295474325) (lf 14295474325)) (lf 1532083) (lf 121510330785989) (lf 974899)) (node (node (lf 6375612447) (lf 100066832859176) (lf 6375612447) (lf 6375612447)) (lf 68723839311901) (lf 139103322218653) (lf 141304224768221)) (node (node (lf 100616656707747) (lf 12885549120) (lf 100616656707747) (lf 100616656707747)) (lf 35738356260913) (lf 61029942616103) (lf 3326223))) (node (node (node (lf 1302663) (lf 3318163) (lf 1302663) (lf 1302663)) (node (lf 12819226791) (lf 138553901154406) (lf 12819226791) (lf 12819226791)) (lf 14027432077) (lf 69826572574827)) (node (node (lf 12416458903) (lf 12482723847) (lf 12416458903) (lf 12416458903)) (lf 30239992635415) (lf 1108003719927611542) (lf 958549)) (node (node (lf 1318945) (lf 100067101294636) (lf 1318945) (lf 1318945)) (lf 139101174472877) (lf 140202833862875) (lf 14093884494345342271550)) (node (node (lf 10920940892388331929608) (lf 14228676692) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 9445602264933595480224) (lf 7047274569) (lf 3195173)))) (node (node (node (node (lf 1597603) (lf 3260721) (lf 1597603) (lf 1597603)) (node (lf 129204227498147) (lf 15301640264) (lf 129204227498147) (lf 129204227498147)) (lf 125358017388738) (lf 16846282987)) (node (node (lf 11879456905) (lf 3260783) (lf 11879456905) (lf 11879456905)) (lf 97318524526761) (lf 62127843418129) (lf 9372022478413690945710)) (node (node (lf 120409073868947) (lf 15301927012) (lf 120409073868947) (lf 120409073868947)) (lf 12416639145) (lf 16846151899) (lf 16577650871)) (node (node (lf 15101075617) (lf 12214403126) (lf 15101075617) (lf 15101075617)) (lf 69823216705583) (lf 141302345490593) (lf 1157564759124345056))) (node (node (node (lf 1630343) (lf 3408193) (lf 1630343) (lf 1630343)) (node (lf 90673421238059478307602444) (lf 16107823216) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 745549) (lf 59930162339885)) (node (node (lf 7748434236364146507923) (lf 3424633) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7084346957107568115856) (lf 102157552558725185994768402) (lf 1153054011731837136)) (node (node (lf 121506572230805) (lf 10469572636) (lf 121506572230805) (lf 121506572230805)) (lf 9224227824150619963546) (lf 68725718491165) (lf 17114816747)) (node (node (lf 55528088969221) (lf 13893058618) (lf 55528088969221) (lf 55528088969221)) (lf 140200551866551) (lf 59930162520133) (lf 3383707))) (node (node (node (lf 112160656195725) (lf 3342667) (lf 112160656195725) (lf 112160656195725)) (node (lf 3154468903) (lf 138552827412566) (lf 3154468903) (lf 3154468903)) (lf 1679437) (lf 139104127590605)) (node (node (lf 10256777031044682629126) (lf 3408255) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 12282388643) (lf 120960574963860) (lf 811091)) (node (node (lf 6375596055) (lf 13087604776) (lf 6375596055) (lf 6375596055)) (lf 106115557187741) (lf 139103053652125) (lf 139104127525053)) (node (node (lf 127005875314855) (lf 123158187999296) (lf 127005875314855) (lf 127005875314855)) (lf 11806208975238779502624) (lf 108203214782563847118569510) (lf 3211543))) (node (node (node (lf 1695919) (lf 3490145) (lf 1695919) (lf 1695919)) (node (lf 35737416622125) (lf 139654889193596) (lf 35737416622125) (lf 35737416622125)) (lf 15906611405) (lf 69826438324327)) (node (node (lf 87970997764232) (lf 548871) (lf 87970997764232) (lf 87970997764232)) (lf 11437512780695877238806) (lf 712789) (lf 2023543)) (node (node (lf 53330676293661) (lf 13087637548) (lf 53330676293661) (lf 53330676293661)) (lf 16980091037) (lf 140202699612375) (lf 9445881521099734106334)) (node (node (lf 828759099802173576) (lf 15033983072) (lf 828759099802173576) (lf 828759099802173576)) (lf 565315) (lf 62129454227497) (lf 3227943)))) (node (node (node (node (lf 4630585349) (lf 3359031) (lf 4630585349) (lf 4630585349)) (node (lf 837765199746654370) (lf 17046683720) (lf 837765199746654370) (lf 837765199746654370)) (lf 98530627489893313900199942) (lf 62129722712165)) (node (node (lf 14027202705) (lf 3375473) (lf 14027202705) (lf 14027202705)) (lf 132503030849705) (lf 101553901350691461298487368) (lf 62129856913457)) (node (node (lf 981886983818403986) (lf 16107233392) (lf 981886983818403986) (lf 981886983818403986)) (lf 12953526441) (lf 9224371956933029675162) (lf 8523849851)) (node (node (lf 2617548835) (lf 117659958689846) (lf 2617548835) (lf 2617548835)) (lf 96114251522628260181950494) (lf 1013431976714698912) (lf 3162371))) (node (node (node (lf 9740205138888510980100) (lf 3522881) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 130303739125901) (lf 17047347326) (lf 130303739125901) (lf 130303739125901)) (lf 876635) (lf 132507057873125)) (node (node (lf 10537312403) (lf 3539321) (lf 10537312403) (lf 10537312403)) (lf 1466419) (lf 14698602707) (lf 1153054011731607728)) (node (node (lf 8117414157133615939732) (lf 117658213859356) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35738222026797) (lf 123709890977949) (lf 16846119099)) (node (node (lf 30239321546787) (lf 125356808634426) (lf 30239321546787) (lf 30239321546787)) (lf 140200551833759) (lf 107598678058756990325784612) (lf 3326217))) (node (node (node (lf 385055) (lf 3342673) (lf 385055) (lf 385055)) (node (lf 7449600047) (lf 131956428636256) (lf 7449600047) (lf 7449600047)) (lf 5436448781) (lf 9298240007368016167116)) (node (node (lf 14429708439) (lf 10469212167) (lf 14429708439) (lf 14429708439)) (lf 12685090995) (lf 1761367) (lf 2023635)) (node (node (lf 14966595743) (lf 116559507521576) (lf 14966595743) (lf 14966595743)) (lf 16980091067) (lf 1826911) (lf 1139548160517701820)) (node (node (lf 8486285992611741450374) (lf 138551351017536) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 106115691421873) (lf 135255433986214) (lf 3326231))) (node (node (node (lf 3288473613) (lf 3391845) (lf 3288473613) (lf 3288473613)) (lf 62126769446959) (lf 1695823) (lf 110621361574202983892762670)) (node (node (lf 101165808386184) (lf 589831) (lf 101165808386184) (lf 101165808386184)) (lf 105015642742935) (lf 794709) (lf 974903)) (node (node (lf 10805829789) (lf 116559775957036) (lf 10805829789) (lf 10805829789)) (lf 35738356244535) (lf 9371950412022486253726) (lf 9445881518900173848766)) (node (node (lf 828759099802173576) (lf 15436636262) (lf 828759099802173576) (lf 828759099802173576)) (lf 1614019) (lf 7584161833) (lf 3408169))))) (node (node (node (node (node (lf 548883) (lf 3309867) (lf 548883) (lf 548883)) (node (lf 58827831877675) (lf 17046683715) (lf 58827831877675) (lf 58827831877675)) (lf 55531042054213) (lf 7315742763)) (node (node (lf 3288604689) (lf 3424615) (lf 3288604689) (lf 3288604689)) (lf 62126769446957) (lf 1712335) (lf 132507192058031)) (node (node (lf 10404368998033204142098) (lf 14227767303) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 9076653869361651826838) (lf 6241869851) (lf 7986798647)) (node (node (lf 10805813393) (lf 131952938975276) (lf 10805813393) (lf 10805813393)) (lf 35738356211743) (lf 6510321697) (lf 141304358904033))) (node (node (node (lf 73735) (lf 3359035) (lf 73735) (lf 73735)) (node (lf 26941055131685) (lf 15033172047) (lf 26941055131685) (lf 26941055131685)) (lf 44535120453641) (lf 68727060930661)) (node (node (lf 5570224147) (lf 3539313) (lf 5570224147) (lf 5570224147)) (lf 106114751766673) (lf 132506252353681) (lf 13577312605488242360368)) (node (node (lf 33537319477269) (lf 92369446043676) (lf 33537319477269) (lf 33537319477269)) (lf 105016045559963) (lf 68725718605853) (lf 8523833435)) (node (node (lf 12013854883) (lf 138550679928886) (lf 12013854883) (lf 12013854883)) (lf 106115691372719) (lf 6913040483) (lf 3318163))) (node (node (node (lf 42334217805837) (lf 3211591) (lf 42334217805837) (lf 42334217805837)) (node (lf 1062952877763674252) (lf 131955623329876) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 1925325) (lf 139104127639725)) (node (node (lf 1286293) (lf 3416479) (lf 1286293) (lf 1286293)) (lf 3959840787) (lf 5704933445) (lf 958515)) (node (node (lf 2214846491) (lf 138548935098396) (lf 2214846491) (lf 2214846491)) (lf 68723570860061) (lf 139103322218709) (lf 14020088513050138345532)) (node (node (lf 88859811084653856798556166) (lf 12885450816) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 9371810785588483047582) (lf 1876164) (lf 3244303))) (node (node (node (lf 1302673) (lf 3211615) (lf 1302673) (lf 1302673)) (node (lf 11745452199) (lf 138553766936676) (lf 11745452199) (lf 11745452199)) (lf 14027432133) (lf 9298240007367613317292)) (node (node (lf 10805764245) (lf 11543830572) (lf 10805764245) (lf 10805764245)) (lf 12617924756) (lf 1108007568553951430) (lf 137455463973042)) (node (node (lf 14966579351) (lf 131952670539816) (lf 14966579351) (lf 14966579351)) (lf 12953559197) (lf 105784551419033653416149022) (lf 14093884496544902529086)) (node (node (lf 10920940892388331929636) (lf 1597519) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 7121298999747529801888) (lf 57731273498665) (lf 3178785)))) (node (node (node (node (lf 1335431) (lf 3522861) (lf 1335431) (lf 1335431)) (node (lf 102816082665643) (lf 14227767368) (lf 102816082665643) (lf 102816082665643)) (lf 97926090784102505085681668) (lf 16040960235)) (node (node (lf 10805715085) (lf 3309933) (lf 10805715085) (lf 10805715085)) (lf 62125695639569) (lf 1712209) (lf 140203773452463)) (node (node (lf 120407060603027) (lf 15033171975) (lf 120407060603027) (lf 120407060603027)) (lf 1515703) (lf 16846135515) (lf 17114783927)) (node (node (lf 123708011454621) (lf 105565330604086) (lf 123708011454621) (lf 123708011454621)) (lf 34638576148527) (lf 141302345490653) (lf 141304224686273))) (node (node (node (lf 1122439) (lf 3277119) (lf 1122439) (lf 1122439)) (node (lf 59927477755949) (lf 15435874383) (lf 59927477755949) (lf 59927477755949)) (lf 4899512329) (lf 68727060930605)) (node (node (lf 10403111059) (lf 3252619) (lf 10403111059) (lf 10403111059)) (lf 132504104607913) (lf 5839167571) (lf 132507192107185)) (node (node (lf 85837127663780156267462668) (lf 105563585773596) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 7010609527555859234970) (lf 68725987057693) (lf 16980599019)) (node (node (lf 55528088969251) (lf 13087752250) (lf 55528088969251) (lf 55528088969251)) (lf 140200686117023) (lf 6913024035) (lf 3449251))) (node (node (node (lf 112711552868493) (lf 3244363) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288719399) (lf 125358687682646) (lf 3288719399) (lf 3288719399)) (lf 1925315) (lf 139104396091597)) (node (node (lf 1237015) (lf 3539325) (lf 1237015) (lf 1237015)) (lf 1466531) (lf 117112149942421) (lf 1007715)) (node (node (lf 2080595991) (lf 102265856147496) (lf 2080595991) (lf 2080595991)) (lf 68723570745373) (lf 139103053717709) (lf 141304224768189)) (node (node (lf 127004935774371) (lf 13893107776) (lf 127004935774371) (lf 127004935774371)) (lf 11806208975238779502624) (lf 108203214782563847118798918) (lf 3490065))) (node (node (node (lf 1433735) (lf 3342687) (lf 1433735) (lf 1433735)) (node (lf 16040452263) (lf 139653412798566) (lf 16040452263) (lf 16040452263)) (lf 14832738501) (lf 69826572574823)) (node (node (lf 10805747849) (lf 12483354682) (lf 10805747849) (lf 10805747849)) (lf 11437260579116744491030) (lf 1108007568553853078) (lf 8389566565)) (node (node (lf 35736342749213) (lf 102266124582956) (lf 35736342749213) (lf 35736342749213)) (lf 139101174472861) (lf 140202833862871) (lf 140204578824415)) (node (node (lf 10920940892388331913224) (lf 14362001475) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 9445602264933327044768) (lf 7047274537) (lf 3227941)))) (node (node (node (node (lf 106663500726406) (lf 3309873) (lf 106663500726406) (lf 106663500726406)) (node (lf 129205167038635) (lf 15435874376) (lf 129205167038635) (lf 129205167038635)) (lf 125358554259650) (lf 16040943787)) (node (node (lf 14026940553) (lf 3285391) (lf 14026940553) (lf 14026940553)) (lf 106114751783085) (lf 62128917192777) (lf 1974385)) (node (node (lf 837756402579759250) (lf 15435874311) (lf 837756402579759250) (lf 837756402579759250)) (lf 12953526441) (lf 14967070875) (lf 1144050110474928310)) (node (node (lf 123708011454609) (lf 12214460470) (lf 123708011454609) (lf 123708011454609)) (lf 69823216705567) (lf 141302345474257) (lf 1157564759124345024))) (node (node (node (lf 1122313) (lf 3440961) (lf 1122313) (lf 1122313)) (node (lf 103915728511147) (lf 16912449615) (lf 103915728511147) (lf 103915728511147)) (lf 745551) (lf 68726792233005)) (node (node (lf 1220629) (lf 3449251) (lf 1220629) (lf 1220629)) (lf 8855234388183685070992) (lf 14430150867) (lf 1153054011731837104)) (node (node (lf 88521223348365) (lf 10469629980) (lf 88521223348365) (lf 88521223348365)) (lf 9224218816401005428890) (lf 105180088500219139439820828) (lf 17114816731)) (node (node (lf 55528357404677) (lf 116560715481146) (lf 55528357404677) (lf 55528357404677)) (lf 140200551866543) (lf 107598678076773038304280644) (lf 3178761))) (node (node (node (lf 112161729937549) (lf 3490125) (lf 112161729937549) (lf 112161729937549)) (node (lf 7449468971) (lf 139652339056726) (lf 7449468971) (lf 7449468971)) (lf 5436448837) (lf 139104127590573)) (node (node (lf 12282159251) (lf 3441023) (lf 12282159251) (lf 12282159251)) (lf 12282388627) (lf 117112082825364) (lf 811059)) (node (node (lf 10805829787) (lf 11274879016) (lf 10805829787) (lf 10805829787)) (lf 139101174472891) (lf 8265136760400524181660) (lf 1153060609606910172)) (node (node (lf 127005875298467) (lf 125357211287616) (lf 127005875298467) (lf 127005875298467)) (lf 1441187619047604256) (lf 135255904018630) (lf 3227927))) (node (node (node (lf 927837191354318982) (lf 3514795) (lf 927837191354318982) (lf 927837191354318982)) (lf 62125695688749) (lf 14832738445) (lf 69826438291503)) (node (node (lf 101165808402580) (lf 1597447) (lf 101165808402580) (lf 101165808402580)) (lf 11437512784544503480342) (lf 794711) (lf 1040503)) (node (node (lf 53330676293649) (lf 11543314476) (lf 53330676293649) (lf 53330676293649)) (lf 139100905906333) (lf 140202699579551) (lf 9445881521099734106302)) (node (node (lf 101166882300070) (lf 15301640259) (lf 101166882300070) (lf 101166882300070)) (lf 581699) (lf 7047258185) (lf 3309863)))) (node (node (node (node (lf 1409392645) (lf 3408183) (lf 1409392645) (lf 1409392645)) (node (lf 1053937981860438178) (lf 14227767375) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 963883583311200390) (lf 68727060930667)) (node (node (lf 7674638256168252833928) (lf 3408241) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132504104607919) (lf 101553310987325458780586000) (lf 62129722695729)) (node (node (lf 981886983952621714) (lf 16912449543) (lf 981886983952621714) (lf 981886983952621714)) (lf 1531963) (lf 1810525) (lf 8389615723)) (node (node (lf 2885984291) (lf 123157516910646) (lf 2885984291) (lf 2885984291)) (lf 106115691405495) (lf 1153045214564941984) (lf 3195139))) (node (node (node (lf 11342585993) (lf 3547567) (lf 11342585993) (lf 11342585993)) (node (lf 130304812916909) (lf 117661971955796) (lf 130304812916909) (lf 130304812916909)) (lf 12175328519692063703106) (lf 139104396091627)) (node (node (lf 1220755) (lf 3187075) (lf 1220755) (lf 1220755)) (lf 3959873587) (lf 14430134419) (lf 1153054011597390000)) (node (node (lf 8117414157133615939724) (lf 123155772080156) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 35738222026781) (lf 139103053766869) (lf 2072701)) (node (node (lf 30239724216359) (lf 126456320278586) (lf 30239724216359) (lf 30239724216359)) (lf 7084410014100092207262) (lf 107598678076773038304034852) (lf 3178765))) (node (node (node (lf 647199) (lf 3342675) (lf 647199) (lf 647199)) (node (lf 11879702699) (lf 138553498501216) (lf 11879702699) (lf 11879702699)) (lf 6241755205) (lf 9298240007368016167084)) (node (node (lf 14429905047) (lf 10470088732) (lf 14429905047) (lf 14429905047)) (lf 12685090965) (lf 6376054807) (lf 2023603)) (node (node (lf 10671579287) (lf 117659019165736) (lf 10671579287) (lf 10671579287)) (lf 103916399599773) (lf 69825498701915) (lf 1153060608667254972)) (node (node (lf 8486322024707362447494) (lf 139650862661696) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 106115691421857) (lf 1108016365720617126) (lf 3277083))) (node (node (node (lf 5435957261) (lf 3424613) (lf 5435957261) (lf 5435957261)) (lf 35737416605737) (lf 663631) (lf 132507192090855)) (node (node (lf 1269787) (lf 1105992) (lf 1269787) (lf 1269787)) (lf 7010591510958326464662) (lf 696393) (lf 8523800679)) (node (node (lf 106113677910173) (lf 117659287601196) (lf 106113677910173) (lf 106113677910173)) (lf 35738356244527) (lf 1843297) (lf 9408965512754617893054)) (node (node (lf 101166882300040) (lf 16107044931) (lf 101166882300040) (lf 101166882300040)) (lf 1630403) (lf 62129453998121) (lf 3424553))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x284253bc6df05c1 0x284a53cc4f70a02 0x29e453dca4d09f2 0x28fc27b8a4094fb) (w 0x71433885d094ff 0x2a0e18d82e09503 0x70c2e886d705e1 0x2a1e0ea81fc950b)) (q (w 0x17e450b81d512ad 0x1a0430c4a898bc6 0x2a361b282e09517 0x1dc547c2ab0d6d) (w 0x283415f89b10772 0x22fc4084a9191fe 0x2a4e03182930f86 0xf4c0e181c5010e))) (q (q (w 0x207441b82f107a2 0x22c445a87b50f5e 0x1adc1528956952b 0x151c5074a978bde) (w 0x286a54cca1b0b3e 0x2a6e19d83410eb2 0x1ba43768a9914f9 0x282c47e8a950e32)) (q (w 0xebc4d889cb1536 0x1dc0a2815b0772 0x23fc5068a91151e 0xdec38686f50d2e) (w 0x1c3c4ca82250ef6 0x1dd43858a17152e 0x12a429d8452828b 0x28344f1875708d2)))) (q (q (q (w 0x34c40e82f2951f 0x22c454a8a918f6a 0x2a3c50d86e90e32 0x26c44e582bf1536) (w 0xedc1d686bb1516 0x514034829904d2 0x1a5c50588fd152e 0x28443bd837b0dea)) (q (w 0x8943858a170e1a 0x5163ba870f132a 0x2314545c8c71165 0x1d0c54bc719151f) (w 0x272c39183411533 0x2a6e1db83ad1362 0x1b4c54a80d305e5 0x22c43da881d0e86))) (q (q (w 0x2a5645987ad118a 0x26c449a8111066d 0x2a5419d8341069a 0x1d0a54eca0b11fa) (w 0x24439182410676 0xebc1d280771362 0x1eb44628a9d1396 0x23fc50687191166)) (q (w 0x178c54d822506f6 0x70c4ab4a9f8dd6 0xafc0d282f103f2 0x1dc4d88223012e) (w 0x23fc50683af074a 0x31c1734aa186f6 0x2a541a689351547 0x1ed440e8aa11396))))) (q (q (q (q (w 0x1c6454f88b10476 0xdec34b8a0b11fa 0x19043298453044a 0x178c54d8a0d13c6) (w 0x193450a86eb142e 0x265430d86511436 0x1c2c3868a110d7a 0x1bd436f870f028a)) (q (w 0x1c6254ac77b0eea 0xaa411c89cb153a 0x286c37585e3152a 0x19343288453142a) (w 0x51430d86410ca6 0x1a5c50689e3044a 0x1dec1bd86f50dbe 0x1c3c4ca870d1422))) (q (q (w 0x5163ba870b142e 0x1ea600587ab0f51 0xbcc21f80d110aa 0x1b4c38f872108be) (w 0x1d0c3a581b70362 0x21f446285b90b6e 0x22cc3da87ad103a 0x169c2f187191162)) (q (w 0x2a561a586e90c66 0x24d4253852f1425 0x26c40b0811100ee 0x114c391851f0a3a) (w 0x18f454d87430e96 0x1adc35e861b0c96 0x231441b83d104e6 0x22cc45a87ad0f5e)))) (q (q (q (w 0x23fc50689e30e32 0x28541a586e90dba 0x285c0a28977152a 0x284438789950e16) (w 0x1bd43bd837b0e1a 0x23f44f08a0b0eea 0x129c15886bc9537 0x3bc07881fe953b)) (q (w 0x114c29c859f09aa 0x3be35b864b0c7a 0x231454fc7230e85 0x20d41dc87ad1362) (w 0x9cc14e83d100ee 0x13d45078a9d01de 0x23fc50689e314fa 0x255c3748a1106f6))) (q (q (w 0x186c2e140ef8bde 0x285454d80ef153b 0x278447e834b152a 0xdec37a86dd1416) (w 0x26543868a110ef6 0x25dc3858a170e1e 0x168a077c775028a 0x1dc53e84a7032e)) (q (w 0x3bc4e583af075a 0x1dec38688ff141a 0xda43ac40ef8eea 0x2a5627a8a0e828b) (w 0x1c3450887570a8e 0x2a6e3ba80ef1436 0x10fc3d088af109d 0x10542694aa18016)))))) (q (q (q (q (q (w 0x114c29d84f5141e 0x2a6c324863f0c9e 0x284436e8a0d13c6 0x1dd40778a1b0e1a) (w 0x19c03483be81df 0x2a963758a149537 0x1dd438680ef14f9 0x2a9e32485c281df)) (q (w 0x114a554c5e3142a 0x2182555c53b0a96 0x2aa450b4861918e 0x114a554c0ef0d0a) (w 0x20f2556c53f0a9e 0x22944404aaf8f66 0x2c3d187a09563 0x1e7c46087c48f43))) (q (q (w 0x4043d1c00b00c6 0x4c409580450206 0x2ad645b88369567 0x2ae61e98ab7916a) (w 0x283a55dc30f05c9 0x284c5568abd89fa 0x278c5068aab9556 0x234c40e4abf8d02)) (q (w 0xbc4561c8331583 0x9fc0e183cf158b 0x13f45094ac78e0e 0x2b2e46988849593) (w 0x70c2dc85d110f6 0x2b3638385a70366 0x147450984b91579 0xefc0ad81610b42)))) (q (q (q (w 0x2bc08b4abd85d6 0x2b3e25e851d09e2 0x6cc4ab830d03ed 0x21f42e885b90376) (w 0x22cc3da87ad110a 0x7fa568c5a71162 0x2b4438c4ad3807e 0x1c1450a8a170dd6)) (q (w 0x26541de8acf1422 0xd744bb8453157a 0x1924327836906ea 0x186c32886ad0d5e) (w 0x1de455f87570eb6 0x108434086890cd2 0x285c47f8a0d13c6 0x1c1655480ef0d0a))) (q (q (w 0x6ec55ec31b03ed 0x22c43da88850ba2 0x2afe37585a70e32 0x255a567c31707d1) (w 0x2afe3758acd157e 0x28344f18aab0ead 0x194455f89769557 0x186c3248a150d5e)) (q (w 0x1c3c4ca86691556 0x1a0455487050dea 0x1c160778685142e 0xb92554cac11161) (w 0xb2c1878aab8196 0x2b4625385a0957f 0x24d456ac0c705c9 0x5b45688a1302ea))))) (q (q (q (q (w 0x1d1428f830f07a6 0x1eb43d788c5106e 0xb2c38c88b3116a 0x1dc37c86e906f6) (w 0x1c8c50688ff077a 0x272c1da89b10682 0x231c4624ad18756 0xf4c56cc83515af)) (q (w 0x14e42a2845295b7 0x1c3c568877895bb 0x3bc3428a170d12 0x7f2568c7051436) (w 0x19342e14adf807e 0x20744428a8495c3 0x8a41e84ae38e0e 0x22f2572c3210e86))) (q (q (w 0x6940f04ae78f66 0x2bae374871895d3 0x1eae03187ab0f99 0x32c3e6c31b05d1) (w 0x4fc28f874095db 0x924049832b0c36 0x24d402681f90482 0xcec1a5834d12ee)) (q (w 0x1afc04b81f895df 0xac457787430c36 0x26c40dd83b900ee 0x1b4c36b82bf0ba2) (w 0x1ba438388ff141a 0xf441398abc95df 0x6ec45a87af106e 0x22c43da881d05e2)))) (q (q (q (w 0x30c00b47af8e0e 0x90419582130276 0x1dc0fc804d0126 0x25dc49a83b9054a) (w 0xd041a5834d1362 0xbc40dd87af0676 0x278c571895715de 0xdec33488ff141a)) (q (w 0x22c43da8885103a 0x2bac45987ad118a 0x1a243428a170e0e 0x255c18b8ade8277) (w 0xafc17881bb0386 0xe9403b89b10566 0x207409d89cb075e 0xdec57588b10f6a))) (q (q (w 0x1c1c47f8a0d0d12 0xbd209dc685142e 0xcae38385d10dae 0xb9a3d6c35b05cd) (w 0x32c54a47af819a 0x284436f831b05ca 0x2a5635785c2918b 0x175455ec4e10655)) (q (w 0x221446289570386 0x2bac45887b5103a 0x4ec3bc870d1422 0x2b444ca87070cd2) (w 0x286c0778685142e 0x22a436c413b8e0a 0x1ed62f78a168e0b 0x207607786850276))))))) (q (q (q (q (q (q (w 0x255a442c19300ed 0x104a462c81d0636 0x14cc3a24ad188e2 0x171c56885c295c7) (w 0x7da568c9e30196 0xb3c2e181e10d5e 0x23fc56882e50596 0x30425d84d483c3)) (q (w 0x178c0f08a1495a3 0x1a24342813b142e 0x231440e895701de 0x4ee46988c281df) (w 0x78636c87451152 0x1afa40ec4b709cd 0x193415582490122 0x22a646988328123))) (q (q (w 0x1b04462c1c30ba1 0x22dc4104aef8d8a 0x5a578c8d71043 0x2bd61688af3859e) (w 0x1d9257bc5530eb9 0x2b2c4584af98aba 0x2bf606582e695f7 0x278c47f8af50ea2)) (q (w 0x2bd43768a0e95eb 0x22dc45a4af58b86 0x2a9657a8aa495ff 0xb8257ac7330dcd) (w 0x22dc46b4b018596 0x2342443c8871607 0x1ecc4124b0591a6 0x2c1e37282e4904b)))) (q (q (q (w 0x22a44684b0989aa 0xb2c1ae82e09153 0x2c2e454876691a3 0x2c3616880c505c5) (w 0x2272579caf305c1 0x2b5c44f4b0f960a 0x2c4e25b84ec9623 0x2a9458ac6e91435)) (q (w 0x21d643b8874954b 0x135258bcad907b1 0x1cb43ac4b198a8e 0x2c762a9875a9637) (w 0x1d643ad86471559 0x2c8632285c2963f 0x135a591cac305e5 0x23044264b258806))) (q (q (w 0x18c21f87c5164f 0x2cae1c987689653 0x2bca596c2cf05c1 0x462579c8ff13c6) (w 0x1cbc3734b2f82c6 0x2cce56087fa9663 0x2b1a59ac2cf05cd 0x22fc3e94ac786fa)) (q (w 0x1b0458583d08fa7 0xc6c4a84b0b8d86 0xabc35b4b378632 0x2cee3c189d49673) (w 0x26be4d788ef002d 0x2d243fc8b710fd 0x288403b40b58976 0x17a438c4b3d9212))))) (q (q (q (q (w 0x27b64f68016967f 0x2d0637585e30e31 0x1d725a1c2cd05c1 0x23044024b458dc6) (w 0x2d1e32b8758900b 0xb445a4c0bf05c5 0x2d606280b49697 0x1c62404c8c71011)) (q (w 0xf5a41ec83d15ce 0x2b9e2f88719156e 0x2b9a5a6c70d09d5 0x1e9c3ed4ae78dd6) (w 0x1f6e25c84d48f4f 0xb825a7c6510eb1 0xd0c4e14b5186d2 0xe941994b53869e))) (q (q (w 0x2d5e463887c96ab 0xa6c03b4b59913e 0x21f6545887c96b7 0x232c406c8a51019) (w 0x1ece3d987e49517 0x1da3f2c3a705fd 0x1b7c1834b5d82b6 0x7443f283a7060f)) (q (w 0xe8e1d180768fcb 0x2d7e1d5870f0eed 0x2d862d385e30b79 0x2d8e0e682d50609) (w 0x1d0a5b2c8a51195 0xcca545c2351516 0x2c7a5b3c3030db6 0x1c8c3a24b1f8e5a)))) (q (q (q (w 0x2dae41e83d896d3 0x1d0a5b6c18300ed 0xf625b7c71d0c66 0x1ce419c4b71956e) (w 0x72c5b68a1296e7 0x5c50781fb09fa 0x3ec07c80bf0196 0x2db618d8a0d13c6)) (q (w 0x2db25bac31b1555 0x33c01d8079006e 0x22e25b6c03b11fe 0x220438c8b778f62) (w 0x2dee342877696f3 0xb825bec72d0ead 0x11bc3ab4b7f86e6 0xa940ff4b8188e2))) (q (q (w 0xa9432886be9707 0x1f8e46387e2970b 0xb9a5c3c6570b85 0x1c342764b8986e6) (w 0x2db44ab4b8b896e 0x90a01cc0390076 0x74403b403b8426 0xeb41d7807696db)) (q (w 0x1da458288c2971b 0x2e465bc8b60971f 0x25244948783163d 0x162a58fc93f128e) (w 0x1d6a284c5090a0e 0x114a5c9c55306de 0x2e5e3978b958e62 0xc0a5ccc0cd05c9)))))) (q (q (q (q (q (w 0xd8c3ad4b9b876a 0x15862b08768973b 0x29d21d0c3a10745 0x13521d1c7330e72) (w 0x3242a98b9f896e 0xe241d183329743 0xe4c4ef4ba386f6 0x15bc3868778974b)) (q (w 0xee403b4ba78f06 0x1c3c1814ba9876e 0x297c1a589809757 0x2ebe1d88330975b) (w 0x10fa5d8c3590665 0x1e1458d4bb3909a 0x2ebe1078bae9637 0x1dc08583b30665))) (q (q (w 0x1b4c3a24baf975e 0x2ede3c68b4e976b 0x2ee6381839305e5 0x2902431c8b710c5) (w 0x1da25ddca470f1a 0xc825dec6cd0da6 0x1b243b54bbf8e52 0x18242db476b8eda)) (q (w 0x17ac542476d8c0a 0x2f0638183890cde 0x1d6c31f864f1729 0x58408b4b958ebe) (w 0x2f1638e87429787 0x2f1e37585a70b71 0x1da5e4c5011269 0x1c625e5c09904ca)))) (q (q (q (w 0x13fc49a4bcd8dee 0x13ac25b893b179f 0x24f4495856f01be 0x252437a86fb0dfa) (w 0x2f2449f4bd1979a 0xacc14f807697a7 0x24f427c893497ab 0x2f465e8871897af)) (q (w 0x2f4a5bdc72d16f5 0x7542ec4bd197a2 0x2f662fd893497a7 0x209a5edc29d00ed) (w 0xe241e8413b8276 0x2f7e06d807697bb 0x166a5f0c67f0bad 0x192c56e84530ad6))) (q (q (w 0x2f8e35e86bf0cfe 0x1dc2b880dd09d5 0x2f8c158829d17cb 0x24ec49e84b70e22) (w 0x24cc46f84ff09f2 0x249c5e4893f1272 0x25042fd89450c02 0x24d42f689430bee)) (q (w 0x60c2cf429d97a2 0x114c56e80770ad6 0x2f9256ec67f0d0e 0x1c4456e85d903a6) (w 0x13e449d893d096e 0xa7425084a709fe 0x24fc49c893311be 0x251430089271792))))) (q (q (q (q (w 0x24d42f689430bf6 0x163c275429d97a2 0x12dc06080d909aa 0x170c35585d895bb) (w 0x1c4456e8017039e 0x13fc27c893b127a 0x25144a08943053a 0x17ec2fb85ed124e)) (q (w 0x2f2449f89350c02 0xa7649988df17a2 0x136256ec3691635 0x32c26a4b1b8972) (w 0x2f8e376893b17a3 0x13e45f184b71279 0xa74376893b126a 0x151c280893e97c7))) (q (q (w 0x24ec49a86e9128e 0xa765f1829d0dda 0x2f8e0ae809900ed 0x20ba5f2ca8f0e85) (w 0x18c1ce87c9112e 0x20be1a88b42873b 0xc741f74be78632 0x4625f4c191055a)) (q (w 0x2c6a5f5c0ad0a22 0x11bc5cb4b1b8a7e 0x79a5cacb950eb2 0x2dba5f6c5e70386) (w 0x1b3c3a14b6f8dde 0x13d45284bef8b72 0x1c545f9ca4517e3 0xac17a4bf58e26)))) (q (q (q (w 0x2b641e84bf78052 0x1c8c1be874317f3 0x1c0c5c7874297f7 0x2fea5c7c7230726) (w 0xbc25fec2870c5e 0xc125ffc7070386 0x60c4424c0181be 0x1d2436785b8910b)) (q (w 0x57e0af811e9807 0x301613381a50445 0xe3e0df838f05e1 0x219421f87a510a1) (w 0x214619e83d08f4b 0x170a432c1cd0601 0x3ac0fa4c078caa 0x37c18a830281d7))) (q (q (w 0x302e0c481429813 0xc0a606c37b0601 0x2bc0af4c0f81be 0x30460dd81e682bf) (w 0x922609c0df09d9 0x169c2db4c1588ee 0x30665ab87fc982f 0x26a2427c84f087d)) (q (w 0x3841824c1b8dfa 0x2ad655a87fe983b 0x70c5ff8b3303d9 0x2e5a60fc2bf06fa) (w 0x2e5e5048a3d180e 0x1ffa610c4730b91 0x2ad40f747ff916e 0x11ac234875e956b)))))))) (q (q (q (q (q (q (q (w 0x309627f8a1c9847 0x7541804c278e5a 0x1ec63d888009853 0x2ffa400cb771001) (w 0xb8a5bbc8371042 0x30b61b48c2b8196 0x2ab4617c6e117a1 0x1cbc5048c271496)) (q (w 0x173a556c72d147a 0x1cb45cb4c318b4e 0x1f163e28062972f 0x30ce37786270e85) (w 0x1da440cb651101 0x174a5b2c2a7052e 0x2c443544c358836 0x305a61cc743186f))) (q (q (w 0xd045fd4c17880e 0x30ee44085b897f7 0x1bbc36986d70e92 0x30fe1b382e8987b) (w 0x310617286e509ad 0xb9a621c341153d 0x9b45ae4c458dca 0x13525aec3050606)) (q (w 0x30642dc4c478aa6 0x31262d385e717da 0x312e166835905cd 0x10fa5dac6c71769) (w 0xc5c174485590aa 0x313e2978744989b 0x11dc02a4c518e46 0x314e56587fa88ef)))) (q (q (q (w 0x13b427784bd0af5 0x1f9618887e498ab 0x175a62bc70b0dcd 0x1eea62cc70b0d0a) (w 0x93c17847bb915e 0x31761bd82f098b7 0x2a421c8af1085 0x50a3cec8bf0f3a)) (q (w 0x1da2026c04d030e 0xbf40fe4c5f8e3a 0x318610981aa83fb 0x1da631c617043d) (w 0x33c27548ef91de 0x1c2c34285d898cb 0x31a62fe871898cf 0x31ae0e9868f0bb1))) (q (q (w 0x1af2636c4970d51 0x1dea637c48d090e 0x27a3bdc77d0db6 0xef403b409f807e) (w 0x754348477d8776 0x123437186150602 0x1856387877b0ef2 0x23fa5adc2ad16b5)) (q (w 0x255a638c8e30c02 0x17b44b247b58f6a 0x1dd23dac7b50c02 0xdec5ff4c738dc2) (w 0xea41d3807698eb 0x143428584e698ef 0x31ee0e8830098f3 0xc0c18080db16d9))))) (q (q (q (q (w 0x31f606f84ea96db 0x13aa63fc1bb18b9 0x33c17a4c8181b2 0x321618e83f09907) (w 0x321e34086410d75 0xfb2644c1210ab5 0x32361a98c8b874a 0x2672647c6530d75)) (q (w 0xcca648c6fb0dfa 0x2932649c50f0a22 0x306a64ac4fd09ea 0x1b8c1974c1b8dee) (w 0x13942e9432f866a 0x139644b87c8866b 0x1f2622084490ab5 0x1d123f6c8c10fd9))) (q (q (w 0x1b742774c978e3a 0x19bc2ea44e989d2 0x122c24385a289df 0x326e34587769933) (w 0x1a603480670791 0x176264ec64d0b89 0x22fc3f34c9f8e22 0x17dc4ab4ca18f86)) (q (w 0x2b2627f8ac89947 0x18a652c7110bbd 0x1a1435b4ca19942 0x318c3bb4ca78f12) (w 0xcbc19986df05b2 0xa7c3c48bd50216 0x32a639c83a506aa 0x1b9a655c3a50ef5)))) (q (q (q (w 0x32a464541a7834e 0x2a3c3a04c8b86aa 0x32b638e8ca9979a 0x23ba657c5fd1799) (w 0x37c27448ef936a 0x74437183009963 0x1de230ac6150ef2 0x1de2659c50f0a16)) (q (w 0x38c1814cb58dc6 0x225c3f440e38e2a 0x2c144584815902a 0x21344608890996f) (w 0xf02426c43f0cf2 0xcc21e0c3c300e2 0xa6403b43c38426 0x234c38242998556))) (q (q (w 0x32e6358877a8e0b 0x20b2413c8d3104d 0x17f4532482d907e 0x2c0c3b34cbb8bf2) (w 0x167451448b5916a 0x20a446388d49607 0x2e3cf800a997b 0x1e7e21f8b2710cd)) (q (w 0x1dfa593c201177d 0x323265fc70f0e72 0x13940314c8d8f12 0x33062b7859e89cb) (w 0x1742661c4f11449 0x1e241f74cc58b4e 0x121c5814cc78756 0x4d45f54b038916)))))) (q (q (q (q (q (w 0x2fae1358c62826b 0x1a52210c3ff0841 0xffc20f4695891a 0x15e62458578883f) (w 0x1a4a2bec48b0af9 0xff420b4693891a 0x10561fe8414882f 0x29fa2bdc48b0af5)) (q (w 0xcc0ed4a7f992a 0x1a46246869083b7 0x77a0eec03303b9 0x99c57441df8066) (w 0x39601880e495d3 0x12aa254c4870951 0xbc02044ab890e 0x104e1fe84128083))) (q (q (w 0x2f8a631c2cf16fd 0x12345e54be38916 0x32561da8cbe9797 0x127206ac02901a9) (w 0x11fc24f449d88fe 0x1076016841c893f 0x103a01ec0270079 0x120c2b3440f87ea)) (q (w 0x15a624185688acf 0x19e233ec4850cf9 0x121433d4679890a 0x12d61fc84b48cf7) (w 0x7220e3c02b038d 0x17dc54441c98056 0x2d863758b609513 0x2e225dcc2bf1771)))) (q (q (q (w 0x178c5e34cbf859e 0x32361548c8c978f 0x2d02540c7071501 0xb4c5b34b418df2) (w 0x33263748c6896cf 0x2b1a566c5e71599 0xd2c5fe4ac7867a 0x2e561fe8b9497fb)) (q (w 0x32b2426c4851099 0x24cc58f4ccb8dd2 0x2ebe1698bae963f 0x322a5b6c31516d9) (w 0xd0c5594c8b991a 0x1f1e3e380629567 0x18a3e1c7c300c5 0x1f3c04640638f96))) (q (q (w 0x2a63e880a8811b 0x10fa164c81b0591 0x215c232443f90a6 0x12d642f84b488cb) (w 0x1b62306c88d0c19 0x22b436c47cb9156 0x1836469860c8db3 0x228a3e7c8a51111)) (q (w 0x21dc04647d1914a 0x119643b8464811b 0x1f2a40dc8c71051 0x22dc05447cb918e) (w 0x1b6645b86d88153 0x200a407c83f101d 0x22fc3e14803907e 0x20a646088408f87))))) (q (q (q (q (w 0x2eca005c8c10015 0x22bc424483f9182 0x1f5e45787d69083 0x1fd23f7c8af0fdd) (w 0x225c44a47f5915e 0x214e436886a9093 0x21123f5c86d0fd5 0x21b4031484590da)) (q (w 0x10fe436843e80c7 0x1f023dec8310f79 0x20c43ee47c19062 0x1f8641887e08fbb) (w 0x1fe23f8c8310fe1 0x20c440c47f99062 0xff61fe80169033 0x5a221c443002d))) (q (q (w 0x113c00b44018802 0xfce1f98016889f 0x5a1ffc3ff002d 0x23dc00b444d889a) (w 0x215e4f380169063 0x5a42fc9e9002d 0x25d400b486b93c6 0x21de4aa801690db)) (q (w 0x5a444ca09002d 0x24cc00b488d93f2 0x225e4fe8016912b 0x5a451c9f1002d) (w 0x264c00b48a59392 0x22b650280169157 0x5a457c9f5002d 0x4c22940179402)))) (q (q (q (w 0x5600a84528027 0x1072229c8fb08a5 0x217a20ec48107ee 0x12242104481920a) (w 0x107e244841e8843 0xfca42fc03315d1 0xd41ff43f391f2 0x96012883087ff)) (q (w 0x114a418c90310ad 0x23fc4354453920a 0x21ae473886c90af 0x2222436c8e310ed) (w 0x24544464877924a 0x223646f88949113 0x228a44ac919112d 0x24244f64897921a))) (q (q (w 0x229647988a49147 0x22b2455c8eb1155 0x244445748ad9242 0x5e48e8016915f) (w 0x2c7a45bc2bf158d 0xd7c5d748bf9272 0x231e3c48c8a9183 0x1da469c0131149)) (q (w 0x237e10782130902 0x228a473c3fd09b1 0x84c10b88f38026 0x45422648f79442) (w 0x45416d8336822b 0x136208ac73d089a 0x1b8426b48f98dca 0x45416c833691f7))))))) (q (q (q (q (q (q (w 0x213a08ac5110e7a 0x1d0c29385350e3e 0x1ce45aa49038e96 0x245639c83309213) (w 0x247623a847109b1 0x24ce16983b516e5 0x13a427587110841 0x25d627b8a2492ab)) (q (w 0x28a24c9c73d0a39 0x28a24e4ca0d0a02 0x1a2c30c49e392ea 0x21c3d5886e93cf) (w 0x1d140a685050ace 0x2b5c62f83d307a2 0x22f44598b05155e 0x3da4f4c71d1162))) (q (q (w 0x2ca20f9c0f503e6 0x1e8a4f6c27d0c3e 0x27c64f98a27121e 0x3ce0fc80f303ed) (w 0x25820fcc6e109a9 0x4aa4faca590bf2 0x175a4fcc52f02ea 0xbc24fec70b0d16)) (q (w 0x19c15b4a018e06 0xcfc1a4896e940b 0x170c23884129413 0xcf44964ac78b8e) (w 0x1aa2504ca091252 0x81c4264ae98506 0x23ce00a88f2963f 0x2d5600a80131119)))) (q (q (q (w 0x2dce00a8013135d 0x1d7c39787310cb6 0x2c143b34baf8eb6 0x214613f88509767) (w 0xffc645c2cf0dcd 0x333633485d8991b 0x333e009801510d5 0xb8a668c0cf1771)) (q (w 0x22b2669c2d10186 0x1f844374cd5859e 0x2ebe4da8bae99af 0x234e4e7801511a5) (w 0x1d7c66cc65b0c8e 0x222266dc75b0e62 0x193c6674cdd8026 0x8d266fc97b130e))) (q (q (w 0x1b9a140c2810086 0x19443af4ce1897a 0x1d6a672c36d19c7 0x33a63c28ce786d2) (w 0x179c675c5a70ba5 0x1d9a676c7070386 0x1582677c6ff0cde 0x19b441f45618e02)) (q (w 0x33ce24785a099e3 0xe0c1e888a919dd 0x1ca467748a98e52 0x293c0d9897e99eb) (w 0x77613681dc99ef 0x22aa5accb590d45 0x33e64cc80150026 0x16e267dc60f0d21))))) (q (q (q (q (w 0xe0c2b04cfd8366 0xe343e345618e52 0x5400b4cff8716 0x19a43bb4d018026) (w 0x1d463a885c29a07 0x341639786430eb9 0xb82683cb0f0d45 0x342e1b48d098616)) (q (w 0x1a8a686c3970ed1 0x1d9230ec66d0c3a 0x31b2687c66f0dfe 0xea45ea4d118bfe) (w 0x34561c18cf49a27 0x345e00a801310d9 0xb9a68cc61b0b89 0x32fc4368d1b85a2))) (q (q (w 0x256c68b4d1d86ea 0xe5433987669a2f 0x124c6784d1f8e52 0x3432678c6a90d46) (w 0x1c12690c7290ac6 0x1d921fcc3f907f6 0x1da2691c4850906 0x3432692c14b029a)) (q (w 0x1d72686c72902aa 0xdfc1e84d278cae 0x1e345194d2984f2 0xb2c6844d2b944e) (w 0x342e1658d0a9a13 0x2992696c4010dcd 0x127c3544d2f8cae 0xdcc1ba89289a63)))) (q (q (q (w 0x11fc24286a69a67 0x1e0c3c08a5c9a6b 0x29cc3c68a609a6f 0x2cec4ef4d399a6e) (w 0x1e143c88a609677 0xb2c18582e29a77 0xda41ba892e9a7b 0xfe415f89909a7f)) (q (w 0x350e1c188509a83 0x6e0f3801b03d9 0x351619f817507a5 0x1aa4678849b0f89) (w 0x6be0d785b899e3 0xe6e1cd83990f89 0x351e141828d12e1 0x250266dccdb12e1))) (q (q (w 0x260a6a4c9450c92 0x34ba6a5c9870c92 0x5466e4d2f8ca2 0x33765328a2d0c9e) (w 0x1954680ca351a01 0x196c6804d4d8c92 0x193c4ed4d4f8ca2 0x353466e4d5191a6)) (q (w 0x1cbc39888d299bb 0x355632487569aa7 0x23ca6abc6cb0e31 0x356639888f39442) (w 0x1da26adc601141d 0x4c4564d5d8aba 0xc026afca39002a 0x1c3c165830b0756)))))) (q (q (q (q (q (w 0x358e1688cd49ac3 0x7b26b2c1c903d9 0x79a0cec1ef033a 0xfaa0d6c1ad037a) (w 0x344e18583f11a26 0xf426b3c5fb12ad 0x244c5944d69956e 0x2ca26b5ca2b13ee)) (q (w 0x35b64bc88e512e6 0x23a20d7c5ab035d 0xb444554bf797ee 0x35c604486a89adf) (w 0x35ce298862d0e81 0x35d61b383651251 0x228a29bc7a50a6d 0x1e1c53447a5859e))) (q (q (w 0x26026bbca6514b2 0x2ca26bcc93f06e2 0x5a6bdc90f13e6 0xb3c43b4d7d859e) (w 0x18e421f888e9aff 0x36061c987668c73 0x17626c1c2bf17fd 0xb3c4d74d8583ae)) (q (w 0x36261708d8785a2 0x1f126c2c7131b09 0xe2c1e84d8b900a 0x24c45944d8d84f2) (w 0x1cd43ba4d8f91ba 0xafc1c74d918d02 0x364e129884c871f 0x2b8a0a3c1470645)))) (q (q (q (w 0x79a6cac723068e 0x228a6cbc25b04a6 0x21244344d998186 0xf4a424c5670cf2) (w 0x2e320a3c381028e 0x366e1f583f1054e 0x35ea6cec5a919f9 0x180450a4d7b944e)) (q (w 0x1b9a6d0c5f91b3f 0xb926d1c4c105a2 0x30c1734da58596 0xd946cd40c386e2) (w 0x18bc1418c389b37 0x41c3f088549b4f 0x41e19083230c0e 0x33f26d4c36705c5))) (q (q (w 0xd941f84dab8c66 0x2c443504dad8552 0x232c3a14daf8e86 0x36ac3198ab19562) (w 0x36ce19d8d889b63 0x1a8a6dac1c303d9 0x36de5e28b119622 0x36e63b28b0f0d41)) (q (w 0x1d2a6ddc3671259 0x15bc40e4b17962e 0x312a6dfc70d1b7b 0x12946474dc18196) (w 0x20a43dc44a58556 0x7427e803d081e 0xb0c005442f885e 0x18ac6244c8f8582))))) (q (q (q (q (w 0x6aa6e1c1b30506 0x37c5894dc58436 0xc3c1824dc78e2a 0x188c6ce4dc98596) (w 0xc0c0ec8bde8c47 0x2f7e1898c770602 0x7e26cec6d30ecd 0x134a47dc8fb08de)) (q (w 0x1f3c4114dcb882a 0x373e06484d49b9b 0x374e3728dd18a92 0x30326eac55d0b45) (w 0xd641704c0d8376 0x2f6a6ecc2cd1baf 0x69410f4bdb8562 0xf0e16c83c29bb7))) (q (q (w 0xb826edc2671bb5 0xd046d94ddd8676 0x377e0b883d29b67 0x1c8c4d34de1870e) (w 0x17ec4d84de3931a 0x379e2a78b729bcb 0x12dc6f4c4f91371 0x14044dd854709aa)) (q (w 0x1b9426a4deb9362 0x37be18d8b089bdb 0x37ae3748deb1385 0x255255acab507b1) (w 0xff26f8c0cf0aba 0x31041688df3859e 0x2e0420a4df585ca 0x135423784149bef)))) (q (q (q (w 0x37ee167844e9bf3 0x2b1c4de4dfd85a2 0x37ae6f589b70de6 0x2e563248b950b81) (w 0x379e4da853f1bcd 0x26da6ffc4b70dcd 0x37ae6f586ed0196 0x1d643af872f1bcd)) (q (w 0x2ebc3238de69c03 0x5742be4de79c02 0x63415683f09c03 0x380e1d68690855b) (w 0x25ba702c37312dd 0x14fc3ad4baf975e 0x18ac3514e078e62 0x125c2ff86a69c13))) (q (q (w 0x382e0ba858a8bff 0x1afc35a82650d29 0x383629f84d48d2b 0x2ca2707c0cf09d1) (w 0x6bc1044e118e4e 0x38463928e108413 0x122709c4b717a1 0x38a3dfc7c30f7e)) (q (w 0x13b462a86e502d2 0x1b3c2e74c5589d2 0x19542094e1599de 0xfa270bc5c70b86) (w 0xd2c1e84e1996ca 0x32d665a83029c37 0x310270ec3651a11 0xe2456d4c418196))))))))) (q (q (q (q (q (q (q (q (w 0x32c6fa4e1f978a 0x1bfc3378c309beb 0x17cc61c4c318bc2 0x19b45944e218c4e) (w 0x1c7c3a1466d8ce6 0x9f44f68b291c47 0x388e30f8e229c4b 0x2ca2713c40309b1)) (q (w 0x1d02714c38b071a 0x1d2a715c5b70d9e 0x31dc70c4c37986e 0x32d270cc18d02fe) (w 0x16da65ac15902ba 0x5dc1ec4e2d8d9e 0x323c6414e2f8516 0xe140bb8b289907))) (q (q (w 0x38c61e883d91bc2 0x1d0c2318521109d 0x1c843a24e338e8a 0x7da71bc5211c6b) (w 0xdc46c44e398376 0x232471a8e309b13 0x19bc6834e3b906e 0x2bc417b4d0799de)) (q (w 0x10642764af18ece 0x2b2c17a85d3019e 0x6f43d14e3d9582 0x18b44f647a3837e) (w 0x2ca271fc29113db 0x17846834e418a56 0x2ca431b82929a0f 0x1d2c38f872113da)))) (q (q (q (w 0x27b63e188110e8a 0x390e38f86250e85 0x14ac71288550526 0x1f0c40889ed0a42) (w 0x1f0e1c283870f56 0x1ada408c2a50d6d 0x17bc38c49ed8d12 0x5a43bb4e458df2)) (q (w 0x391e342870b0eea 0x3926290852b1c61 0x1d2c38f86371c75 0x22cc56b8aff0e8a) (w 0x390c45e8aaf1c92 0x1dd271dc8b315ae 0x1d0a724c56f0f0e 0x380c3ba4e4b9c5a))) (q (q (w 0x2f2a659c50b1966 0x1c3c1f583e9196a 0x2143544cb58756 0x5fc03b40838106) (w 0x380e33f85d882ff 0x88a0bfc18d02fd 0x90612482410c82 0x39362aa864f0eb9)) (q (w 0x2dee3c0870b16f5 0x393e2b7870d09cd 0x1aa2728c7f50f8d 0x21f42dc4e539142) (w 0x395e5478bc49cab 0x2d7a6f3cde712dd 0x1c4c5ef4e598d02 0x149e2938e3497bf))))) (q (q (q (q (w 0x136261dcc3b16dd 0x1b542db4e358dc2 0x1c7c31087429cb7 0x397e1b887ae9cbb) (w 0x130626080ad0a39 0x10041ff8e4f112d 0x393e2298013002a 0x2d22730c3430645)) (q (w 0x30825a4c2d10632 0x31cc278447988f2 0x1224245848d0e1a 0x1cdc3868ce09843) (w 0x9a413681aa98e7 0xbfe18382fe99c3 0x2ec2183c93916a9 0xb5c60e4b55859a))) (q (q (w 0x307638e8c4e9763 0x398e0fb809503f5 0x3ea732c2d507fd 0x75c1824e678082) (w 0x19fc2ef4e6985aa 0x169c2f085d09cd7 0x123424587749cdb 0x39c61b882e89cdf)) (q (w 0x2b5c6cac6f11b29 0x169c2f085b89ce7 0x1f142b187689ceb 0x39d273bc7030736) (w 0x1dda73cc6ef0c4e 0x87a73dc3ad0d12 0xe7c1f44e7d8c26 0x134c06283fc9cff)))) (q (q (q (w 0x206442a4e8189aa 0x34f61b38d3c9033 0x3a0e4e8828712f9 0x22aa742c34b16dd) (w 0x334c1708e87859e 0xb341ae83329d13 0x189c6db4e8b8e66 0x11442ab4e8d8dde)) (q (w 0x3a4659688969d1f 0x341e38e86271a0d 0x1bfc1c586770ecd 0x2b2c0dd8e6c9d27) (w 0x1a8c1bd889d0602 0x19bc31385e11a0e 0x18bc5e24d078dfe 0x3a560ea83049cdb))) (q (q (w 0x1d1e3a586c30e8d 0x39e23a5c2d510c9 0xc02432c6271562 0xae274bc1d10776) (w 0x3a1a15cc1f71cc6 0xb3c4524e8785a2 0x3a6e1a3892e9d33 0x3a7601880330609)) (q (w 0x1d1a6fccdf909ad 0x100c28f85b71102 0x305a74fc4d709aa 0x111c7474c178de6) (w 0x1ce41da87769d1f 0xc140b283009d43 0x10142048aa09d47 0x102654e8bc4880b)))))) (q (q (q (q (q (w 0x30d62f285a71869 0x38625f80e109e1 0x2dfa675c5e519d5 0x17626b7cc631ade) (w 0xa6c0bf4ea5839e 0x139a753c3e907d6 0x15543af4ea98dca 0xec41804eab86de)) (q (w 0x1da756c2d303a2 0x107a071cc7701c6 0x190c3ac441f806a 0x3a9c1568c769d5f) (w 0x18ac13b86a2855b 0x169c2f285b884ef 0x119e23384aa9d4f 0x1026e8c6dd1ba1))) (q (q (w 0x3ac607b80f90126 0x37e2759c0e501f5 0x18f42e14eb58196 0x334e66988769d6f) (w 0x2e5275cc0bf10ed 0xd42104b9586d2 0x361e1668d868843 0x333a5b9c9b516e5)) (q (w 0x1e3c6724ccf92f6 0x279e39a89e699cb 0x2cea697cd2f1a95 0x190c6a64b3b9a76) (w 0x352e3238d4e9a77 0x17026a6c0cd1b31 0x1c540704d4f8c92 0x2ec638a8bb081c3)))) (q (q (q (w 0x30a66fcd4b19bd 0xb646e240c385a2 0x304e38a8c129b33 0x3a5a6e2c70d1c91) (w 0x1e2473d4e498e1e 0x17962f28c169cf7 0x27e260bc6ef1cb9 0x1bc46b949f9869a)) (q (w 0x36ae3778daa9ae7 0x314272ec6fd0e31 0x3a745ae4c51868e 0x363e49b8d8e96bb) (w 0x2192156c3110559 0x1bbc6d848658dde 0x2a163838a849b63 0x392a3d1c02b0f45))) (q (q (w 0x1bbc7104e4b8dde 0x19b6242866c9c43 0x32ca70cc36b1c31 0xfd42024cb388a2) (w 0x3a5e3778e9e880b 0x38921e6c3cd0f85 0x111c33347c38522 0x12342ed465f8cbe)) (q (w 0x1cdc5b946678912 0x2c62712c7390e6a 0x1cdc6594b19896e 0x3a1e1658e869967) (w 0x18624c9c1111325 0x85e10b86410cfe 0x3a7e32986411abd 0x3182666c1bb1999))))) (q (q (q (q (w 0x2ef45ff4c6185b2 0x328665081789d77 0x357a75ec3130605 0x175a75fc64b0c7a) (w 0x9a41e24ec18e16 0x3b0e75183010356 0x1d1a762c7c91605 0x3b263188ec78a56)) (q (w 0x3b2e53483891341 0xd6c766c2cd0f5d 0x320625f8c809d9f 0x44639e81110665) (w 0x2e32768c5011329 0x3b4e1f883eb0566 0x226276ac2cd05cd 0x9743b24ed780c6))) (q (q (w 0x6cc5454ed98ed2 0x1ada76dc6ef0c66 0x39ea76ec6bd08d6 0x1b8c73d4edf8e72) (w 0x1534613875a9dc3 0x2d663378b589dc7 0x265248ac3a51229 0x1b2c6644ee589fe)) (q (w 0x17f443f8aff0b72 0x195c398875c9dcf 0xb341714ee986ee 0x28061c98a009dd7) (w 0x4f40a0808f00ad 0x6c146867a80af 0x1f14031800b1132 0x1b243a14eed890a)))) (q (q (q (w 0x2d141734eef8d82 0x1d6423a875a968b 0x3bce31385be9de3 0x5277ac6590029) (w 0x3bd277bc65b0c8e 0xa3452e4ef58c8a 0xa345384ef992c2 0x2c763998b1c9df7)) (q (w 0x2f3277ec87d16c1 0x73c6304e579cae 0x3bfe3138cca98c3 0x3c0636b86cb05e1) (w 0x290a781c0c71895 0x6aa782c95d0bf2 0x7b2783c21303ae 0x3b944cd4f099006))) (q (q (w 0xbdc36682ee9e17 0xbde06382e885df 0x2fb2366c4ff1431 0x2d6473a4b339666) (w 0x1bc43778a4296b3 0x386c56c8b6e9ceb 0x3ab403b4f0d8696 0x12dc5244ead9d46)) (q (w 0x3c4618b8b2c9e1f 0x1c625f2cbe51c89 0x1be454c4f1395fe 0x1c8c30d85e31e2b) (w 0x28c44da83410dde 0x3c5e3268a2d0cce 0xafc5008aa90e31 0x273c18c82e09553))))))) (q (q (q (q (q (q (w 0x6a40d2823b1e2e 0x1d422582230442 0x14bc1834f179472 0x11040ca81891452) (w 0xc1a78cc4490896 0x112c220834d1cbe 0x13f43a18a210892 0x122462c4f1b8dd2)) (q (w 0x235c2c08c5e9e3b 0xaf472f45819042 0x2884183858105e2 0x112c22084fd0a5e) (w 0x28322c0c6fd0892 0x13fc5064f1f8bee 0x62c2ce4f219442 0x1202791c4870916))) (q (q (w 0xc1a09fc13f021a 0x1e4c4e7834d1e46 0x112c22085811452 0x1d0428f8bc50892) (w 0x4fa2c0c71d0dd2 0x28a429783071e32 0x16041c489cf0f26 0x112c22087410a3e)) (q (w 0x199c0dd86e90892 0x1af478e8a3d0e3a 0x1c6209fc48d090e 0x4fc4648aff1e3e) (w 0x84c11c823d0476 0x112c22085b10cca 0x28c451a8f170c36 0x266437e8a390dd2)))) (q (q (q (w 0x19346ed8666827f 0x12242eb42398896 0x28b409f848d0e26 0x4fe51a8a310472) (w 0x8e6245848d1955 0xb3417380c50901 0x8ec78b82131e42 0x1ebc510423b946a)) (q (w 0xcec1a78529060e 0x112c2208bc50e82 0x272211ec71d0892 0x63c2d045298f26) (w 0x1d041a7851f060e 0x121c2458441178a 0x28a438e84490896 0x2b645e2423d847a))) (q (q (w 0x1c344f1458197ba 0x12343bd877f0f0e 0x17b45064cab8916 0x20dc57f8f198e32) (w 0x1ce4655837b07a2 0x1ba41a58581147a 0x1be478c4cab8df2 0x28a46f08e409e33)) (q (w 0x390c51e87210f0e 0x2b5c5e287470e86 0x3c6445e88b3155e 0x9cc13a82850d7a) (w 0x11f4243848d1956 0x1ba41a589e51202 0x232457f8f189957 0x266464a8a3d178a))))) (q (q (q (q (w 0x273c1a586e91956 0x4fc11d897b17ce 0x122c2468a391e2e 0x2a0a09fc61b146a) (w 0x1bac722423b86ba 0x2f1c5ab88b312b6 0x256c0d986671462 0x266211dc61b0476)) (q (w 0x6a411d4be7992a 0x3374110821f1bb6 0x112c09f8d4b19be 0x2c0209fc44900ea) (w 0x1e344e441a9861a 0x32ae37485808477 0xdec1be8e250efd 0x39061668b7299bf))) (q (q (w 0x1bac2f18b79178d 0x3c5e6fa8a2096f3 0x283418d890509fe 0x3c761428b289e33) (w 0x1ba43758cdd1471 0x28c278fc4490896 0x1be451e8f2398b2 0x256a792c4890dee)) (q (w 0xc5c4174f199e32 0x3ca638a881c9e4f 0x1c745b98c951479 0x122c220848d0e46) (w 0x2b12795c4490896 0xe242c08bdd0d8e 0x8f2562c27f0696 0x22cc5b98ad7059a)))) (q (q (q (w 0x11040e187191552 0x8f62f784490896 0x278a64cc1951931 0x8f44cc8c991962) (w 0x278a11ec4890916 0x28c42eb87111932 0x3c94244848d047a 0x175c38889e2847b)) (q (w 0x2dca796c489091a 0xd3c1a283071d9a 0x112c22087430676 0x3912766c97b0892) (w 0x288476688c915fe 0x28a47968a3109fa 0x1c744bd823d0f26 0x1c8c1a28a98847b))) (q (q (w 0x8e451889b50bde 0x8f451e8c590f12 0x8e64bd8f250912 0x39147958e3b1331) (w 0x1e1c5188a2917ca 0x2404244847d18b2 0x8f61a5827f13ca 0x266451887130bad)) (q (w 0x28f438e858117ca 0x9fc1a58c6f047a 0x28e411c89cf056a 0x12343268d3b12f6) (w 0x1224224807500d6 0x3c640f1861b146a 0x200c60842399e3e 0x1c6451888bd0cce)))))) (q (q (q (q (q (w 0x1e0451e86f716f2 0xad40d9827f18de 0x112c220897b0cca 0x78c30d807500d6) (w 0x8f64e78a2d0bf2 0xc1c2c0c33b1545 0xd045b982cd069a 0x1bdc54c844b0882)) (q (w 0x1c7451685f9139e 0x8e411e8d4b1d3e 0x28d42248f191e3e 0x4cc6254c118c36) (w 0xc1c3c383370b42 0x147c5148b731c4a 0x3c6c19d8341069a 0x122c2208be50e82))) (q (q (w 0x2b5c224844b090e 0x3172099ce451166 0x26641ac83310386 0x1c6c3918f2b16e6) (w 0x112c22081330da6 0x22c456086f90892 0xefc3bf41339c8a 0x1b7c37182cb059a)) (q (w 0x1cc245848d0266 0x28f479189cf00ea 0x8f46a58e9f1822 0x186c51a84890892) (w 0x3c6411c8f1f027e 0x4fe2a3859a8267 0x28b411ec6f916f1 0x79c400871896f3)))) (q (q (q (w 0x199c51e81bb0dee 0x17e4244848d1d82 0x199e516897b0366 0x6cc3338b791461) (w 0x1af413982a912f6 0x28b430d8487091a 0x28d411c81330a52 0x177a099cf1f1e32)) (q (w 0x28943bd8c2105fa 0x1bec51e8a311332 0x1bd437b86f90dfa 0x8e6244848b091a) (w 0x3292294c0cd1a79 0x2ffc1788a310376 0x2072333c489091a 0x2de6244848b0e22))) (q (q (w 0xbba500c2bf1401 0x5dc3d54c118386 0x31761bd83d09843 0x1e1c35d877b04e6) (w 0x28d4243848b091a 0x1e1c51e4c6f8266 0x28c211cc6f70472 0xbbc0dd81c3194a)) (q (w 0x122c24684e9019e 0x325c51e4ca58912 0x22cc5578ad718de 0x28d411c8719117a) (w 0x34f60708a2498df 0x352e244848b1e51 0x2a8a71dc35d05c5 0xdf46a24aa3859a))))) (q (q (q (q (w 0x303e38a8c0e9d3f 0x1ad2760c1c103d9 0x28d4243848d0476 0x2b4173423b8266) (w 0xb2c18782e29d9b 0x3c6e06b83049e33 0x122c220848d19bd 0x13f440e8a2099bf)) (q (w 0x28a4244848b13c6 0x31bc3008a0c9e3f 0xd3436e84d50a3e 0x11242258dd1060e) (w 0x1ad43c989cf0882 0x12342438133146a 0xb2c55d4c6f8196 0x289427c8a0c9577))) (q (q (w 0x122c637881d1ba3 0x17b441e4c6f8912 0x2de44cc8a3117ba 0x283427c8a251a96) (w 0x256c152897b0696 0x8e435c827318de 0x1e1c51e8793139e 0x121c0998a350d6a)) (q (w 0x28e44e48f21091a 0x2a9c51a41338476 0x1bac51686e91472 0xd2c6d841338266) (w 0x8ee1658ddc8473 0x1dec7378739077d 0x1d4039848b091a 0x2de60d281da946b)))) (q (q (q (w 0xf2637c0c7187d 0x13d45104d4b8f76 0x28941ae875b0a8e 0x28d43bd870d077e) (w 0x1cc245848d0f06 0x28d639683cb00ea 0xb9c06584fd1441 0xafc5b9835d057a)) (q (w 0x28e422584490882 0x6ec38585de9bbb 0x12345ff82f11462 0x28d45148ddd0912) (w 0x28d651c82eb0dfa 0xb9c06380bf0231 0x1b7c5b9835d1746 0x110451a8cdf06fa))) (q (q (w 0x28e422480730896 0x278c3868f1e946b 0x278c3c1813e93c7 0x22c438c86ed1442) (w 0x121c2458a351582 0x1bf40998a390bfa 0x1da426f8a24827f 0x2b0458282f30cce)) (q (w 0x16740b683d71066 0x1b1c3768a210a8e 0x121c24587190d86 0x1bf4099828d0bfa) (w 0x329451246678712 0x16742a38a2109ea 0xf5c0b684870916 0x4cc14688bd155e)))))))) (q (q (q (q (q (q (q (w 0xe2433388b11582 0x28e409f8a3d1392 0x199e0638f18827f 0x3744244848b1961) (w 0x4fe09f8999146b 0x28e25d1c0cb1e31 0x329609f89cf06d2 0x1b7c66fc3191855)) (q (w 0x15fc27e8f1f1442 0x28a43c88c989ba3 0x4fc4e78ca51ba2 0x1ac46f413f9472) (w 0x1d0a46fc90500e6 0xdc44bd4ca58c5e 0x1bec6614dd18c5e 0x330e244848b0dea))) (q (q (w 0x1ba42fe8dd11531 0xcec09f87230266 0x2cc661811b1ba3 0xc7c0af8073023e) (w 0xc641744ddd8892 0x2eaa05ec0bd1cdf 0xe0c4cc8a3d061e 0xd041e8837b06fa)) (q (w 0x2abc05e89cf051a 0x330c6ee8cc9117a 0x47c0af80b10166 0x1124039831f0236) (w 0x2dca05ec133027e 0x112422080bd1daa 0x30fa08dc0c70896 0x28f20afc0c70632)))) (q (q (q (w 0x123437b86fd17ce 0x3440054bab8916 0x14cc26a8a2097cf 0x4fc3748c970a3e) (w 0x46416d8ecc987f 0x2f45b980730236 0x46e22584490882 0x28c435181c31dd9)) (q (w 0x1c2c31781ad070a 0x32543bf897b1332 0x30fc0b98a3d06b2 0x43405680b3060e) (w 0x2404245848d0142 0xca419385fd13ca 0x388c45c87d11006 0x52c37488b315ae))) (q (q (w 0x22f455783d107b2 0x2f45b98bab1992 0xcec22584490882 0x4cc146813f0236) (w 0x2f41ad8b728167 0x46c22584490882 0x2cc1a889ce821b 0x2dcc08d810d0232)) (q (w 0x1cc2258441017a 0x2abc62e40b38892 0x332438d88bd0672 0x87c4e7862f1532) (w 0xd641a8897b1a8e 0x17f403a844b1756 0x2cc099813f0dd2 0x1bec69e40bd8676))))) (q (q (q (q (w 0x2ff46e8810d9332 0x1224245897b06f2 0x4fc374873f0266 0x43208dc9cf136a) (w 0x436244848b0dfa 0x15454c861b0489 0x110415d811b06e2 0x17f40f1869700d6)) (q (w 0xcec08681330dd2 0x1c8c22580750446 0x4416880bd136a 0x18bc54c406b827e) (w 0x1c8c035836512f6 0x17f416880bd136a 0x44099813f0dd2 0x1d1a035c33b021a))) (q (q (w 0x43631680bd8a6a 0xb9a08dc28d07a1 0xb44035821f817e 0xca633185c280d7) (w 0x28b25d5c3710ccd 0x1c8c6524bfd8b86 0xd441b289b512f6 0x22cc56b86e90676)) (q (w 0x28d44cc86fd1992 0x2cb261fc13f0266 0x1ac2408c5d8632 0x1c845944c3f987e) (w 0xe141c384590112 0x1aa41ec8e230e86 0x18bc1a58e1b0e8e 0x17f44f2890108fa)))) (q (q (q (w 0x2b5c45e8aaf0dd2 0x332445c87d11166 0x4fc51a89990dfa 0x4cc61f89cf051a) (w 0x2dcc7128b549987 0x2f741bd837d147a 0x1124225844107a2 0x332445e8aaf0166)) (q (w 0x4fc51a89990dfa 0x4cc61f89cf051a 0xf1a69eccc312f6 0xb3419783370e72) (w 0xcec1a08b7311be 0x1cc22584411a7a 0x1ac059813f0892 0x1d461f89cf146a))) (q (q (w 0x2832035ccc312f6 0x141c71f40b38bf6 0x2c0a09fc32307a2 0x237e07380df12ea) (w 0x372417f870f0789 0x1f2424081cd11be 0x1cc06380bf0196 0x256c186873f00ea)) (q (w 0xf2c18f82e500d6 0xb2c035895b061a 0xa1c3178db680e7 0x1ba42f4866f00eb) (w 0x1c4c6ec8a3112f6 0x1ac4ad830d0266 0x1cc5b98c95147a 0x122c22584490882)))))) (q (q (q (q (q (w 0x341c5fe4481891a 0x122c64a8a3d0596 0x1a5c3318481091a 0x37644bd82870e7e) (w 0x1124220807316e6 0x1ac4ad830d0896 0x7542ef40738266 0x122424680731462)) (q (w 0x1ce035895b0902 0x2ca2224c5f11cb9 0x524148827d08be 0xf441e98e4b0e8e) (w 0x2abc5ab8ad705e6 0x22c445e88b31582 0x240423e85f10892 0x189c039899913ca))) (q (q (w 0x141c3e144818266 0xc8c1e881470e8a 0x12364138aaf15ae 0x51c54c813f0e89) (w 0x11f439182bf06fa 0x209c37e89e51202 0x2b5c45e8aaf1162 0x4cc3748e5d1166)) (q (w 0x256a09fc0731332 0xd0409f406b80d6 0x4cc6ec89b50166 0x2cc18d806a8167) (w 0x4fe34f83d08167 0x112c22080b30651 0x2ce099873f0d2e 0x26d44bd8f031271)))) (q (q (q (w 0xca61a0834b069a 0x1f0c5948d7107b1 0x1d1c22f8385070e 0x2b5c3e885b70902) (w 0x1c7c3908aaf16ae 0x22cc45c86d30d9e 0x1bf42248a99117a 0x2794480847d0be2)) (q (w 0x28b437781330c4e 0xca403989990166 0xc5c4828df480e7 0x288403989cf00d6) (w 0x13f464c8a288167 0x2ce03989cf0166 0x6542bf84c31d89 0x1d8439f80b30f2a))) (q (q (w 0xc7463781330d2e 0x3c5c03989cf00d6 0x273c035831d120a 0x1e2c64c406b80e6) (w 0x28f403989cf13c6 0x334626406b80d6 0x2ce04286a680e7 0x4ce38a82d31811)) (q (w 0xca6244848b09d1 0x199a220c37d07a1 0xd745a1444b86ea 0x11f619e844088bf) (w 0xd843ae4481850e 0xca40738b188913 0x122c27c859d144a 0x28e44e48547090e))))) (q (q (q (q (w 0x1ae7908a0d00d6 0xc1a182c2d30609 0xca62a9853f0a9e 0x251c2a885411abd) (w 0x195c4bf44879492 0x154c495448b949e 0x29c22a8c9a71336 0x167669789890c9a)) (q (w 0x33f2333cc190b79 0x16e23e4c62b0bea 0x11e420948df8bea 0x1b2c36087c888f3) (w 0x240625e89928f93 0x1b9a482c73b042d 0x189c6d749398a2a 0x25d66fb84d292b7))) (q (q (w 0x1da4bdc3631639 0x1ac1d0407780d6 0x230603588c08743 0x2f52442c06b1109) (w 0x1ac5ae499380d6 0xa6603582989333 0x231a4dac06b16d9 0x1ac5c648c780d6)) (q (w 0x273e0358ba89393 0x31da3bec06b0ef9 0x1ac00a49e380d6 0x27960358b64802b) (w 0x344a009c06b0025 0x1ac5ed4a0d80d6 0x28960358bde9443 0x5fa514c06b1b35)))) (q (q (q (w 0x1ac62a417f80d6 0x28c60358e18945b 0x38a156c06b0559 0x1ac72740e380d6) (w 0x28e60358ed2946b 0x3bda51ec06b1de9 0x1ac5ca4b0380d6 0x2d6e0358b5a9687)) (q (w 0x313a035c06b1d59 0x1722360c6c90d82 0x147c26d44cd899a 0x2d3c4bb4b5d8806) (w 0x150c4794b659436 0x2e363ad864716db 0x2e56520854d1275 0x2ea6018803305fd))) (q (q (w 0x1da5eaccb516bd 0x1de43bb85770d12 0xd42764bdb8efa 0x17f450c40358062) (w 0x18fc6a84bdf8c02 0x5442b4bfd93b6 0x2e6e1698b9a9813 0x2e4a60cc6851b89)) (q (w 0x5444a4c3f8f0a 0x541fe4c4f8026 0x104620884530026 0x31560098015115d) (w 0x31be0098015112d 0x1b9a63bc2d71cc9 0x10442e34c95897e 0x130c19484869933))))))) (q (q (q (q (q (q (w 0x75463b85dc996b 0x17ec2f88a149987 0xed416983089a0f 0x29942fb8a188613) (w 0x153c62a4d139a0e 0x34f63c0875a9a5f 0x1dd26a8c7350dcd 0x364a6b8c72d0f06)) (q (w 0x1c0c4d14d9b8c0a 0x2c443a14daf8dfe 0x76406d80769623 0x3a743be83010606) (w 0x7ee0e681fa9b8b 0x374674e877d1369 0x1ada2eec1d70bb9 0x13a26eec6b5013a))) (q (q (w 0x37de06f856f0842 0x13aa70cca21150d 0x1b8c37083030ee2 0x26043238c548ee3) (w 0x38fe1b087589c4b 0x392e00980151111 0x393e1c2827d07a1 0x19f2732c09d0951)) (q (w 0x15d43ba4ead8c0a 0x60403b4ec58e6e 0x1cd464d4ed38322 0x7541658ec29937) (w 0x7641804ec3861a 0x3a744608077065a 0xcb6085871305a6 0x230676c884d0ec9)))) (q (q (q (w 0x353a76cc7330eb1 0x1c4c7344eed8826 0x3bd6328879a9cd3 0x11cc20a4ef78eba) (w 0x3bde77b875a88e7 0xf5a776c46f1dd9 0x3c5e3e38cff04f2 0x3c7e0b781730f8d)) (q (w 0x82a67fc28b19fd 0x350c4c44d8b9b16 0x2b5c64b89691386 0x3c8645e88b3155e) (w 0x34b2791c35b05d1 0x1ba464b4f25817e 0x3cae13f83d89e53 0x21540b781730f55))) (q (q (w 0xd342938e431e56 0x18045094f2d8dd2 0x3cc613f83d09e5f 0x328277acef50eb5) (w 0x19243cd4f338102 0x328279ac75d0eb6 0x3cde1e883d30516 0x315271fc7331c7d)) (q (w 0xc3c4684f398a86 0x318c1a4897c91a3 0x2fc06588a31276 0x296279dc33b05c6) (w 0x7746e44e179c2e 0x1b3c3b185d083bb 0x239e20088e68ec7 0x3cf637486eb14cd))))) (q (q (q (q (w 0xb9279fc0bf112d 0x32c7a0c2cb062a 0x21c13a8ca09e87 0x1da7a2c3d307a2) (w 0x3d1e0fa82950546 0x304a7a4c8910cf5 0x20aa63bc6e518ee 0x160c1e94f4b8db2)) (q (w 0x22f45828aaf0ed2 0xca449d4f4d9162 0x3d461a48f2a9e9f 0x154c1bb81f90eb9) (w 0x3dc04989989ea7 0x24e38a80df01f2 0x1c5406f84211459 0x26661878a7f0b96))) (q (q (w 0x3d562d385e71b55 0xc3c4cc80cb1b49 0xf4c67f83d89333 0x135267fcd8d1e3e) (w 0x130c25b8b311e9e 0x3d661ac89889eaf 0x283a7adc4fd1489 0x3d7e27e8f5d8a02)) (q (w 0x37c5168e6907fd 0x32c7ad8a7f0e26 0x2aec4cc830f017e 0x3d4c0fc8ef49ec3) (w 0x3bd606483770aa6 0x39a47a9c0bf07fd 0x1c4c06f8093145a 0x2aac53f830f0596)))) (q (q (q (w 0x3d8452d82cb061e 0xa3445449999332 0x28b63948d5c9153 0x36c26aec497141d) (w 0x249c4a189290b4e 0x314e62985d49ec3 0x3d8e2ae837b0ed1 0x1bc5d483050789)) (q (w 0xc16018803300da 0x3e2623c0c9188d 0x35c07c4f65805e 0x1bac52140f9817e) (w 0x3b544c64f678dda 0x6a7b4c3890706 0x323c7b5c4e50516 0x158c06a87d50fb2))) (q (q (w 0xa4242867707ee 0x3c042e982c3177a 0x70c5ff8c11150a 0x22c45828acb1582) (w 0x2d827b6c8bd1006 0x101c77e4f6f880e 0xe0c4c64efd9682 0xe247b64f718712)) (q (w 0x2c1475d4f6d8bde 0x103401e4ebb9582 0x3dd620685bc9ee7 0xbc417980d10f45) (w 0x3dde323896c8f47 0x191c7bcc01310ad 0x3df631f8d169ef7 0x1f543ec8f6b0015)))))) (q (q (q (q (q (w 0xb0c0aa867701aa 0x3aec6088a850582 0x2b041c481c317fe 0xb3457a4f6b9596) (w 0xcec7988d7895eb 0x304478083349e63 0x2b040e185ef1d76 0x22465043359596)) (q (w 0x3e0613f8e1a9eff 0x3c8a7c1caaf10a1 0x114c2004f85818e 0x104426c4f87802a) (w 0x3cd468286e10e62 0x39563678e549e6b 0x3e261a0838f1e6d 0xbba7c5cc631119))) (q (q (w 0x325a014c0290056 0x5c46104f8d95b6 0x3e361a68f8c9843 0xd241e84f8f8de2) (w 0x5cc1eb4f9184fe 0x3c9471d4f938516 0x30d2792c2cd0e66 0xcfc5934c358386)) (q (w 0x19fc4dd8619057e 0x191c3ac879b042e 0x85e4ea83890e5e 0x3aa2593c53f1a5d) (w 0xd8c5514d2f8dbe 0x3e567b68e449d53 0xf27cbc25b05e1 0x31941794f998036)))) (q (q (q (w 0x22f2632c2bd0dca 0x6d47ba4f839f06 0x3dd605f88aa836b 0x94c6cecd9d05e1) (w 0x70c5004f9b849e 0x12fc06c89549f3b 0x33160e18cc49f3f 0x175419584191c1d)) (q (w 0x2f02707c1c30bde 0x236c46c88250f9e 0x23661c4866f0ed6 0x70c2f5876319dd) (w 0x208446b88230f9e 0x3e8631f88f29783 0x1d6c77887590a86 0x2f044438a849f47))) (q (q (w 0x221e33785eb19de 0x2f0444386d317fd 0x2f060b08118910f 0x19b27d2c37719c5) (w 0x3e9e3b587690e4e 0x3ea63368e110ecd 0x255a7d5c5f90e31 0xe247a64fad8a02)) (q (w 0xcd44584f4d8e3a 0x3e561c48f951c8a 0xb346328a2d1259 0x1c447ab8ac1160a) (w 0xa744a180cb1162 0x14fc2084a2d9742 0x32c6c382e698cb 0x2abc6a283d30676))))) (q (q (q (q (w 0x170a6a2c175117a 0x32c26a853f1a76 0x12dc6a287190bfa 0x3b441c48f95145a) (w 0x135c2a78414945b 0x28b425b80cb09aa 0x3c5a516c9991ebe 0xb420e85631082)) (q (w 0x174c7c98d230ed2 0x5d43e7883311ae 0xa744118ac11042 0x17bc7b68bff0a02) (w 0x1b9a2b1c3890386 0x285c38880351bfa 0x135c29f84110e5e 0x12dc28080cb09aa))) (q (q (w 0xb4416788889a8b 0x153c7258b311bfb 0x32c38884d50a7e 0x3b442b18d4514c6) (w 0x1b0c36286c70dd6 0x12dc26e8999145a 0x158e7d68f5f1742 0xcec1a08aa3137d)) (q (w 0x28b67ca8a6d1e9a 0x25ba551c35b1545 0x270a598c9890682 0x37ea6a2cf811a86) (w 0xcec59882e70186 0xf445708efa9bf7 0x35146fd8c971e42 0x28b438880351546)))) (q (q (q (w 0x22f44598aaf15ae 0x399435b4a2d8712 0x2f7c31e867f0d6a 0x28b42808719142e) (w 0x11bc28f8f950822 0x12dc26a854109ae 0x12dc6fc45418196 0x15046fdc0cb145b)) (q (w 0x24b46e089288a83 0x3d34732c3410696 0x15062a08947053a 0x3bee0ba852f1f19) (w 0x3bec78bc5011435 0x150676883890a82 0x3c5a790c6e9134d 0x26642a08f4d8dd2))) (q (q (w 0x3eb42b187991ebe 0x158e1ae8ed48a83 0x1e661ba85531e69 0x1eb22a0c54114f1) (w 0xd341e947ad859a 0x11c43304f3582ea 0xcc45e083369eaf 0x280c38e83f89783)) (q (w 0x3db616682e487f3 0x15047c6c5011395 0x2d865b089d88a83 0x1ca45dc8df10ed1) (w 0x16ec36285be9be3 0xcd44018f6a8b77 0x17bc72288b1117a 0x2b2452045bf8712)))))))))) (q (q (q (q (q (w 0x23627b5c5411593 0x2602443c389110e 0x29f42ae8d2f1712 0x24fc3b484211f22) (w 0x20843cc883311ae 0x1bac5ff8a591582 0x172c2df86c30d8e 0xe2448789f3144e)) (q (w 0x32c4b08999133e 0x23662a089d51ed6 0x24fc7988b1d1375 0x22f45578f911a86) (w 0x1a5c2fe879b0e32 0x18fc62a4b1d93aa 0x1b8425c875d1c9a 0x311e623855306ea))) (q (q (w 0x2bfc726cf2f1cb9 0x311c49f8f91106e 0x267c1c48b1d14ba 0x27547b589611332) (w 0x1c4420f4b1d8a82 0xbc40dd85d90bb6 0x20cc5858ac10cd2 0x1e6449f8f910692)) (q (w 0x2c7436386eb14b2 0x26644cf838904fe 0x27547b580cb12c2 0x1e662a088d914b6) (w 0x1c62585c1f91ded 0x2b844fa8a590dd6 0x20ac3ac8aff0f36 0x2c9c39782170c8e)))) (q (q (q (w 0xdcc77a893f1616 0x236452d87991302 0x15040658999133e 0x37044dd42179ed6) (w 0x2abc5ee83410f33 0x23661468cc9117a 0x2abc4588ac11f11 0x29342b28799117a)) (q (w 0x236452e8ae11bf6 0x317c4c08a27121e 0x15961c488b1160a 0x325c60b84631b25) (w 0xd342938a9907a2 0x2abc56b87670aca 0x22c445e88b3160a 0x2b8452c89f50e32))) (q (q (w 0xe244c088d914ba 0x258437485bf0e3a 0x159651389f3121e 0x20dc57f8f2f0e31) (w 0xe2437485651f02 0x3dac10b8a5f12c2 0x26642a0899f13aa 0x5d41a483d2842f)) (q (w 0x2cb47ba8e3a8a83 0x159618d835d059a 0x1e664b6831b1add 0x236624284830ed5) (w 0xdd44ccc0c70f99 0x2cb45a588a49617 0x2cb45a588a2963b 0x215a6b7c31b188f))))) (q (q (q (w 0x5841e34d939696 0x84c1e1833719c2 0x38ee5a588ac99c3 0x266277ac3ff1a5d) (w 0x3646f94ef78676 0x3f407b802f1556 0x15ea6f9c31b0196 0x347cf415d82ba)) (q (w 0xb3c01a83fc8af7 0x5742bd8b750dbe 0x135c26a853f1be6 0x85c53e80cb096e) (w 0xb3c77a40359ebe 0x1564285857b16ea 0x37cc23782e90272 0x32c25b84d709aa))) (w 0x1398636 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(5,14499438098204019703812),(9,128657491853459),(10,128657491853475),(11,131952268165232),(13,10920940892388331929605),(18,10872832007),(20,170428463505415),(26,76776124606942127798009953),(28,12645524643845),(29,8707709982337003790499),(30,1188989885118226436),(32,11275468937),(38,8117414164280441471121),(43,66498447197157976588894356),(49,14942214005766452543494),(52,1144019321196298385),(53,4989935807690343668851409366941830),(57,959372836119847069),(58,2576175539736601717348068097490989),(59,95668115996806),(65,13577312604388730216457),(70,129660245848911147956273160),(72,9445818459156185981073),(73,968375087236792468),(79,7674638261117061832844),(84,127242468005662085500534803),(89,111225344864159679268397065),(90,959364587500781715),(94,14020088505351476314141),(97,11611119763),(106,1252047977422446610),(112,999917328065290387),(113,532372554352735999789439778950),(114,963870386419851410),(117,6789194545579406139543),(119,9445881521099398430792),(121,96768366002325),(124,101167351881864),(131,234973840395912376422046390803157348393671558875545618),(134,14020088508100255383581),(136,8080529691580627828893),(138,8154447272264659714182),(141,11806425149670295044137),(153,968378386040152233),(154,121506639339669),(156,1135030265829826729),(157,3121467),(159,96718235024281080441585724),(162,1153060609606910145),(163,792376530320781445275872280607),(175,1581213),(191,869290396399935622),(206,10920940892388331905032),(211,1126035160867070115),(212,12617965737),(214,89464347821974261319671843),(215,107598678076773038303813667),(218,881448370657337264749968433157),(227,10847144907794660253730),(228,10847144912193109418018),(237,819750800968704162),(238,74357424268861746055495830),(239,1035927981531660455),(240,2535603293493636200440489587474482),(249,761200156985180308),(252,138003474981012),(253,828762948092846216),(254,57732997112673168381894792),(260,484611606591286300595988332630410715815977),(267,9371954901325374808182),(271,12617924755),(284,309521885896220999688992956457),(285,12349530173),(286,59380540940324),(288,596743925312056704696082251916),(315,111225344864159682825412653),(320,742796666782169733297973993489),(332,1085464828586475654),(334,25234210844),(342,77378373745326065670398086),(348,72542633555360055442088102),(356,14757656497436265562130),(375,1396149973036613654),(379,12617973917),(383,855785096552431766),(386,9372053980518251159687),(387,1053962173263609884),(388,9408947465916823945366),(404,1139539363417989148),(405,886458763938104537794700689430),(406,571984822221138743892529864848),(407,855787295844155546),(410,1022576860198392391532963881001),(455,11437512782895236112425),(461,118479416146543790589607942),(462,2555776747748960717202868393869318),(464,869299743993495686),(465,138001259675772),(480,1144019871287689398),(481,9224227824150619988131),(486,34712057841090989194239576728753608228472872894470),(505,10872832067),(508,124830888606245643549696050),(510,108312768168070),(511,13355991186),(512,116009349562502),(514,2150185509078721673959301611405318),(516,14020556890161304993852),(519,11953868503918762827780),(520,1053968221517553861),(521,14228750533),(522,15302492357),(523,15302557893),(526,179226167279687),(527,1753287),(528,1884359),(535,436890949927436297),(543,14942340130748496445506),(544,11806208974139200823344),(545,112710814679174),(548,1693417239149846583),(549,16980041885),(550,120407396073606),(551,129203489095814),(553,128657491853447),(559,16980074680),(562,129661279064764051601522700),(563,131955422699664),(569,15302434957),(571,121506505031821),(572,125908310073485),(574,11806208973589176516653),(576,11806425149670093676589),(579,9298212976966775767068),(580,9335178530961013301421),(581,9335119972063175688236),(582,21746436922996336034031338341106473134289774748105070453604358),(590,12396716473473078755400),(591,12396644407632368042000),(594,9445818464105129156753),(596,123159329734800),(597,131955422757008),(602,15052948535398095282194),(608,9224371956933029175443),(614,1062975420973621459),(626,14794640053176776130566),(628,122060220711062),(631,886403455877045606638934343718),(644,12986944727088527310875),(659,14020088509750462349341),(660,117110941868189),(667,2150173130585465956269840052797468),(672,11806353092076256993309),(680,8154280603887161753628),(688,14093884482798926438459),(689,16980074644),(690,1139513522277130294),(691,12913153249393756520478),(692,12913288357382577635358),(700,1008928926708973726),(702,1144036915530088606),(704,11946663997),(718,8744788083430233243692),(733,13134568226422339960868),(735,21103888044651992211510612147363454982),(750,1108012515215204515),(754,13134568225872584286281),(767,111225344864155832655675433),(774,124826092376219787239112746),(778,5192928282312656515829352942198953),(782,111225861386506195044180016),(785,107598678072269438676475945),(796,2271899778577775274351287710793772),(815,1135039063399366828),(819,89767022219441209998868516),(822,2576145827663652890332513010057222),(828,13503521126143666995246),(829,13503584177088541573166),(830,13503584176538450182190),(840,1080995317913796782),(841,1144046262788374702),(842,77380624486822979907141840),(864,14020088511400132444189),(870,16107044949),(876,127243944051482240049889330),(898,124826092412252981700476978),(931,1711436585126035516),(933,9076653869361651851427),(936,141304224587965),(945,886403456061535565374166917158),(949,1720444884026638398),(950,107598678090285486655184964),(952,77078282373961330265088150),(957,1153061708313116862),(958,1148522920622030982),(972,1139510772624703532),(974,14351864145614343290884),(975,12950091770787864870978),(976,14647012050793696116740),(977,3456776133506369915429661558438447164485140484),(978,116560246227028),(979,3318039),(980,15089733908562725355524),(981,15089787958356128956422),(982,12550643860),(983,117110606282909),(984,3481897),(985,3547421),(986,15436415081),(989,3252489),(990,3350793),(991,1582216129874555527191914881269764),(992,3350797),(993,34712057841093647893649775689919039503274707501062),(994,14462598659850004201478),(995,14610172612439680614406),(996,13134617770966043172905),(997,126035018231867610875183154),(998,12617851028),(999,3481959),(1000,3481969),(1001,3186967),(1003,3252503),(1005,120960977641620),(1006,3350807),(1008,3350811),(1009,3416349),(1010,869295345141883030),(1013,3318049),(1014,3219749),(1015,3252517),(1016,3350821),(1018,3252519),(1020,3350823),(1023,3449129),(1024,3088681),(1025,3547433),(1026,3219755),(1028,3416365),(1030,3481901),(1031,3547437),(1032,9445818464107209531561),(1034,2498849),(1036,11252991316006586122306),(1037,3416379),(1038,1108007568553976006),(1040,3449143),(1042,3547447),(1043,3383611),(1044,3219781),(1046,3547451),(1047,12953542840),(1048,10872832079),(1054,176479536054376),(1055,14499618272979467206722),(1056,3252551),(1057,3252549),(1058,3318085),(1060,18611443550928947035173901912016011294),(1062,277332120402588647808542720046),(1063,14610298737421724516418),(1064,11806208975238712369193),(1065,3318111),(1066,15053020595190753755202),(1067,10872832072),(1071,126456052408487),(1072,3416405),(1073,3449173),(1074,37783433377474536360345636),(1077,94568872820780),(1078,92369849565224),(1082,3514721),(1083,139648849559678),(1086,3088741),(1087,3449189),(1088,3121509),(1090,123706736386182),(1091,38387748713329258855325737),(1092,125355198398564),(1094,89070912028700),(1098,126454710026342),(1099,117658617004118),(1105,116559105376340),(1106,105563989098560),(1108,38387564200831634429665321),(1109,100066430959670),(1110,138549337931900),(1111,123156175143008),(1114,13909417055807807012926),(1115,31132238197548901095252000),(1119,527419282005045557404830629916),(1120,519972560624373217060128007931353023217730),(1122,886400735498763035597200613417),(1123,77077913200373681049804934),(1128,16980074679),(1129,1053962173263904832),(1132,210015244378174),(1135,881448370989410184924271812644),(1139,8117526748223207784582),(1143,837765198806908986),(1145,1053962173800874068),(1147,65894279507321682803384404),(1148,990909029164671124),(1149,138003005153428),(1152,8191345281056015605917),(1153,8032775075259130370905942308388893),(1154,1085496718316232877),(1156,9408708775686597656730),(1162,9408708775686597656746),(1166,1067470223769706644),(1177,1148520721598988442),(1180,1108008118578200754),(1194,999917328870326406),(1197,2535603292889062664218526616256572),(1210,77380587633862830148198610),(1213,1153060607123480733),(1225,1085473624947933318),(1228,12617851037),(1239,102265454215226),(1242,74355948493304303560294534),(1252,1148524020670529670),(1255,1148522920890466438),(1265,869299743725060230),(1266,869292046472691846),(1267,1148547663124029610),(1268,34438048597090298631148095135720035440374174826502),(1270,9445881516151260184751),(1272,554626153516774707917492453380),(1274,1026943871617933408),(1276,85838345315541998721253396),(1278,140203505017030),(1280,1396185707433091110),(1282,8855234388183685071007),(1284,837764099160416317),(1286,77380144655277889642823814),(1296,1085464828318040198),(1298,8523265057399155851398),(1300,77380661164109753815924870),(1302,125358755717268),(1304,633883637574137179581516587142),(1306,9408893443614365548630),(1308,633902378027315074980767858822),(1310,1067479020399337635),(1339,16577429688),(1340,1753185),(1341,15034138720),(1342,1835222),(1343,15034138836),(1344,108203030288100962167349295),(1345,12617924777),(1346,886458763938104537795170590761),(1347,8523224525002375504008),(1348,100616521982053),(1349,2535603292888877971567018068181004),(1350,106115221569709),(1351,3121529),(1352,124825944698659113875685407),(1353,2271823009066154195719340926566406),(1354,132507192041649),(1355,209464884887656),(1356,37783433399999681792901180),(1357,864796144299327633),(1358,1876077),(1359,14020088509751603200059),(1360,2150158270771006118228631549427716),(1361,1532061),(1362,17247936584),(1363,16980517093),(1364,38387748726840607090597926),(1365,14295695538),(1366,16980598910),(1367,3547457),(1368,13171538285660035973180),(1369,25942680003081725013854013281011702741382419578886),(1370,257511175429753319072771342344),(1371,3088705),(1372,1697892797807820832),(1373,1499284),(1374,7261870194180952373631782448717862),(1375,1745079),(1376,3383607),(1377,2629943),(1378,2576175540340879957025722980442150),(1379,1876180),(1380,15034122336),(1381,3383655),(1382,287235338559208272290812108841),(1383,9445602264933595480233),(1384,14765695123),(1385,101166882300049),(1386,12349489309),(1387,3416445),(1388,3121473),(1389,1715907196317302816),(1390,140204713017537),(1391,828759099802173585),(1392,16175112365),(1393,114852565098911130903347229),(1394,4237577201325211635975854894335718941761355821),(1395,35667481097691519665963040),(1396,111225344855152482161369129),(1397,206716575596648),(1398,14295728297),(1399,108203177889075699699343401),(1400,314473646569911867457222787094),(1401,103366442238024),(1402,139104731414715),(1403,9335178530960543547549),(1404,14094316844858177667182),(1405,3088743),(1406,14295728306),(1407,3449209),(1408,12617973943),(1409,1139541012483776675),(1410,3383679),(1411,14161477780),(1412,120960574750868),(1413,16979927197),(1414,117110606332051),(1415,3137905),(1416,2535603292889062664220725840674864),(1417,1108003720128938134),(1418,16912392264),(1419,309520072655024979795983597600),(1420,1139534415213011092),(1421,1139531116543770772),(1422,105565734240320),(1423,18611443541021799205431631442608496683),(1424,15772459181),(1425,11843341154166113714198),(1426,117112082432069),(1427,9335106466769972928608),(1428,2150158270771006118235229424582662),(1429,115457101795695840444506167),(1430,12617973923),(1431,1004422574141300882),(1432,9297996777242667491372),(1433,93997782959210404656783396),(1434,12617801876),(1435,12415664168),(1436,9445818464107209695401),(1437,1157564200911634496),(1438,954858789118541908),(1439,1693418338862899303),(1440,25233776741),(1441,1153060609002873025),(1442,1139540462862303380),(1443,9445872513899338105005),(1444,12953550995),(1445,12617973907),(1446,1148539965200285846),(1447,9445872513900143411373),(1448,139101174431922),(1449,1135009364772757533),(1450,1126004372998037658),(1451,3416421),(1452,2576153255909015721329265832493092),(1453,869292046204256390),(1454,117107921231941),(1455,9445881521099196866743),(1456,107602884312722561298858020),(1457,9076626847213192241302),(1458,77380476912843994568392748),(1459,57430913249740898260172950),(1460,14020088509750529458235),(1461,35667591791666760671166496),(1462,76473192162263870943240276),(1463,14020097521898190503981),(1464,1697892797673504800),(1465,1053962173263855674),(1466,14295646377),(1467,11843273600171703156777),(1468,819750801170038951),(1469,1148557009375518910),(1470,1153061709319864540),(1471,139100570402989),(1472,1153060609606656197),(1473,1085468676877262984),(1474,9445872508950126370985),(1475,16980418733),(1476,139100167708820),(1477,1148536116775272598),(1478,42540427933788688125379713754247438420),(1479,314474553190480612527532630071),(1480,35667591791687654143721508),(1481,9445872513898264404125),(1482,9335047913369357680668),(1483,139105067114622),(1484,117110337847453),(1485,9408947465916891193494),(1486,9445872513898734117021),(1487,120960709206164),(1488,139102651064477),(1489,14295728311),(1490,9371810715761507786807),(1491,9408979025751650787518),(1492,104465954168967),(1493,12282339485),(1494,9298167914030587977789),(1495,77380587498732848811556908),(1496,968375087236694163),(1497,15237582629114894729278),(1498,1711436584052031539),(1499,9335178533710127923373),(1500,1396185707433091094),(1501,9482765981148183789652),(1502,1720444882952634419),(1503,94905362591999278646181930),(1504,619035913036677177452637946002),(1505,860289793879400594),(1506,14020097521899197530172),(1507,1603340847884836900),(1508,10469777436),(1509,1076457628526428294),(1510,206716709797992),(1511,10469679132),(1512,14765695186),(1513,1108016365720494249),(1514,633902378359356468307539976326),(1515,14362574876),(1516,85769491128348),(1517,5192928283521803781955003379482758),(1518,11806488200064943972400),(1519,16106987561),(1520,1108018015256764614),(1521,1004400035360940166),(1522,37783433390988084155744297),(1523,973047167450103448657668915204),(1524,1153027620230996113),(1525,131403183644834),(1526,89464311135655545251635236),(1527,7708197100478817945883887129821220),(1528,126458199326805),(1529,126458200227942),(1530,135803914608742),(1531,1396215947962236935),(1532,1715907196317302832),(1533,37783211994006760169332784),(1534,9335119974268373172288),(1535,11437445230550093021225),(1536,9076766459352336187558),(1537,63145550647122476612680803369643114532),(1538,128655344099495),(1539,16980418765),(1540,1053962173263528008),(1541,8117436690524915531916),(1542,9076626847213795401767),(1543,968378385838825650),(1544,11437445230550092947478),(1545,118211594469559),(1546,8707858611021116997805),(1547,1711436585059000380),(1548,9408965510005369086167),(1549,17047142519),(1550,114852638899398225428971549),(1551,257522660409556646080314417160),(1552,123616244075262640916799494),(1553,1153060606855192764),(1554,17046683733),(1555,139105066270805),(1556,74357461157846844609806505),(1557,117110606332082),(1558,1139527816666611890),(1559,16846127317),(1560,13208440776058035019846),(1561,14020088513050473963580),(1562,886400735240495098968614035497),(1563,2535588436701712380475322606780464),(1564,2535603292889062655211325952065584),(1565,21104030021520729889866434026722926628),(1566,309517654655852345188011106340),(1567,9408979025750845300893),(1568,14295793848),(1569,14020088509751603241019),(1570,14161510548),(1571,116560850518100),(1572,287234733911821991750637264932),(1573,12550774932),(1574,106115489931412),(1575,1053968771273293926),(1576,14020088509750864994333),(1577,89767096033440752204300326),(1578,1053965472738410592),(1579,1148555359436816562),(1580,140203907670214),(1581,93696104730988573316489263),(1582,12953551011),(1583,14093884498194169839678),(1584,1040434329870999715),(1585,139100570362019),(1586,9335106469518751998149),(1587,140203907670182),(1588,1693418338862899241),(1589,1148553160413274281),(1590,111225344855152483302449200),(1591,1053962173935091798),(1592,11275395177),(1593,140202431144114),(1594,11437841569857289994281),(1595,14429905075),(1596,1108007019066613958),(1597,74355948497810652570968233),(1598,1108007568553951415),(1599,11437841605045889982514),(1600,135254830145683),(1601,7971754542700766831703168538165252),(1602,9445602263833278488736),(1603,77380661380310575825158317),(1604,9298154428528259072029),(1605,137455463973027),(1606,1126035160867332242),(1607,14499438109751106387972),(1608,14362787959),(1609,8154447273364238590130),(1610,1126035161202704531),(1611,14020097521899197399100),(1612,128658230165717),(1613,9445881518899972595902),(1614,132506520682669),(1615,130857387614374),(1616,237708063293524588113074192390),(1617,92366023991336),(1618,114852565098911132782395437),(1619,9408924974859943420080),(1620,38388007008285837147045980),(1621,38388006945207401595723824),(1622,4686036008454570442844),(1623,1693423286665224233),(1624,122060220711095),(1625,633902378211994207992577482945),(1626,1053963823134769180),(1627,3137913),(1628,77380661380303429066801329),(1629,131956697014313),(1630,3137851),(1631,139099832082580),(1632,9445881507354093740192),(1633,1108012514208538793),(1634,886400735498763035597401940009),(1635,77077913200372033326022816),(1636,1693422187287814185),(1637,572025879401398364),(1638,135255433273383),(1639,1053962173263740972),(1640,1396198906136059959),(1641,9371792767340340551806),(1642,138550478782588),(1643,2875675),(1644,9335119974268373672000),(1645,77380587498735047969079340),(1646,9335119983066211024996),(1647,117110941909170),(1648,5152351067382543137367164389269667),(1649,9445872508950931800237),(1650,1139543211641413805),(1651,1153060609606779073),(1652,1148557009979408577),(1653,108203214751036998446268454),(1654,13208332683067693391913),(1655,14093884496544566927422),(1656,33615953909756450349072306871418365109981552033798),(1657,9445746397716004733009),(1658,14093884491596093177915),(1659,8412679162495584509989),(1660,1053962173263822902),(1661,1080995318115123374),(1662,881448370804924729788666847273),(1663,8032626523057476888865985815355398),(1664,1080992568060772464),(1665,9445881521099733713007),(1666,1139539913710731452),(1667,15301746793),(1668,12953551031),(1669,16980123831),(1670,14093884494341919203351),(1671,14093884496544566927454),(1672,111225344855148633400934441),(1673,16107995241),(1674,14093884491596093202491),(1675,1053962173263708200),(1676,15369535597),(1677,12617678995),(1678,9334831716402082250792),(1679,14093884494345543311407),(1680,14093884494344469569567),(1681,1720444884832141391),(1682,14093884496544901898271),(1683,9335178527112722612397),(1684,11806208974139200757801),(1685,1157564199972110415),(1686,9224480020230516654214),(1687,122060220711091),(1688,61151302975540050827818262846335483920),(1689,139100904849436),(1690,1657386792259280944),(1691,1157565308946219104),(1692,1157564200911765600),(1693,1139541013222342768),(1694,9408979025752724570300),(1695,139100905013276),(1696,124828306039557326075617339),(1697,11806488200064876781609),(1698,792357794332039885884364267561),(1699,864785694038827049),(1700,9335119940178143903772),(1701,1787968635558502404),(1702,89070979162196),(1703,139104396026052),(1704,1148553160681996466),(1705,1139548708125802560),(1706,9445872513900143747292),(1707,206715971502179),(1708,9335183033460592312404),(1709,116555279663145),(1710,954825249919762513),(1711,1135035763589218428),(1712,140200686051494),(1713,16912900220),(1714,49187399129987718660769329979488223240),(1715,92366560895016),(1716,1697892797807820848),(1717,564532698138107373520033136656),(1718,425883413369146834369548369936),(1719,116560850395220),(1720,9408979023553500029150),(1721,14020088513050473832525),(1722,106115556016156),(1723,9482653343878499565664),(1724,1008910226822627356),(1725,554629177676250378731163729936),(1726,131953409015920),(1727,139649990410366),(1728,115457101795695841518247991),(1729,11437445230550361497641),(1730,130857387352227),(1731,1466426),(1732,837770697371787322),(1733,2150128550537476016981492537360390),(1734,11806488200064943906857),(1735,386269332112014665571836854288),(1736,9445881518900375281886),(1737,103366442369096),(1738,1711436583582261277),(1739,10920972448372451778596),(1740,129205166981283),(1741,277332120513269112250800029745),(1742,945879886451055143739527192614),(1743,125351372816425),(1744,15301681193),(1745,137455464046739),(1746,12349530260),(1747,2535603292889062637183731960750121),(1748,869295895098925204),(1749,107599010100150317097525289),(1750,9445818439364708245664),(1751,126456052047991),(1752,309521885896220999688657412137),(1753,837770694149808189),(1754,89464348038150891925479432),(1755,2576175539736601717350269737992240),(1756,2576168112700828914875934930878544),(1757,869298644414054428),(1758,9408947486809692741830),(1759,1148541614467752134),(1760,14295720109),(1761,35063018196911195072864297),(1762,77078097838949556261634192),(1763,118211795796151),(1764,135252212498582),(1765,1026941675615437004),(1766,2941239),(1767,120960574963869),(1768,77078097627279823683788944),(1769,123709353779357),(1770,1153045213624926303),(1771,102816686686381),(1772,12550865069),(1773,128654404575399),(1774,1153054011731837073),(1775,11806353092076257116191),(1776,11806353092076122857503),(1777,1135009372893569078),(1778,102262165545018),(1779,77380587467207651419963436),(1780,117660227018810),(1781,12483207226),(1782,120960574709908),(1783,120960574627988),(1784,63476924878084555391530930796763766839),(1786,14295695494),(1787,1148544363917926583),(1788,125358621474964),(1789,15302582485),(1790,15302287460),(1791,1126035161202991282),(1792,1144036915530088609),(1793,1108018015256764582),(1794,1139514622056284204),(1795,1153060607526346940),(1796,111225344864159682825420845),(1797,106389051217826614904102941),(1798,1139531116543885460),(1799,7261870228034970567592403802710057),(1800,2576170576490284032236265043787782),(1801,14765711573),(1802,63477898215840277688793395428265082942),(1803,1139533865254944864),(1804,596756921190862108112477814918),(1805,11806479192865823391789),(1806,12953510061),(1807,314474553190480596584613994528),(1808,309521886228262383120697229360),(1809,14020088509751939129404),(1810,76473302856242410617045036),(1811,990909030103941189),(1812,21103644591356310488466182758950109190),(1813,7708197100478817945883887130083396),(1814,107598936367221066481573956),(1815,11806353092076122742801),(1816,3568263527607189239452275158109090302256349190),(1817,65804493416524609682464924346641563708),(1818,1130524467044843668),(1819,14020088509750865256508),(1820,101166882299943),(1821,1135010472539734140),(1822,562187348275498763073344709732034985476134),(1823,1153060608666984621),(1824,1053962173263798330),(1825,14020088509751536091181),(1826,206715971493929),(1827,9445881521099398504607),(1828,9408668240540568248489),(1829,1053967671761666148),(1830,13872960413524231118889),(1831,11806425149670160785455),(1832,10883930309550351187974),(1833,15495773988054524100656),(1834,113945796920197869648781348),(1835,4686036008454570442812),(1836,77380661420846272818454711),(1837,107598678076773038304157764),(1838,206715971502135),(1839,117109935153309),(1840,777463219196379063835288641562),(1841,101166412513425),(1842,7859015605665978097692),(1843,828754701151551632),(1844,1040432681274597526),(1845,9076883580983415718054),(1846,114852638899398226502713389),(1847,12953550996),(1848,101166680875156),(1849,1878069769794969629),(1850,125358553669749),(1851,65139919988403118505392991128179048454),(1852,13134644792563942072356),(1853,9408965512754818982063),(1854,1067448780742549666),(1855,77378373745328265700499632),(1856,990909030104055942),(1857,7822284272946888998961),(1858,14020097521898190544941),(1859,1466422),(1860,846777897230508086),(1861,139100973129882),(1862,314474553079809160784839671856),(1863,1058469072567173276),(1864,963873686699524182),(1865,14093884496543895527471),(1866,74357461130824696754151574),(1867,4320673225129173158221870147584060),(1868,105565129949248),(1869,7084252354570109820987),(1870,1107986675685277831),(1871,11806353092076055748637),(1872,9445881518900173562039),(1873,9076626847213796245663),(1874,1108016365720379555),(1875,107598678076772488548261924),(1876,16980074653),(1877,9445872506201146138781),(1878,13503584176538651508782),(1879,9445872513899741094076),(1880,101166345273492),(1881,64684320570944889677824136),(1882,15302566098),(1883,16175161573),(1884,139648849584254),(1885,124826276812127627341389865),(1886,9076667383459068919958),(1887,9298244510967307911292),(1888,89464348038147043567673352),(1889,628947897418140034792131207331),(1890,9445881518900173824215),(1891,14020088505352818630716),(1892,14020088501504527933500),(1893,9371972910221762240575),(1894,103366039658643),(1895,14295720093),(1896,12214607926),(1897,106114550341766),(1898,12617998484),(1899,13540261456164526620678),(1900,1153060608666992827),(1901,309521885785355860172880551948),(1902,1153054011731583152),(1903,9408947495604309156015),(1904,9408947495604309090479),(1905,77380587521250845002809429),(1906,12214509622),(1907,1042383296290306739865687236644),(1908,9335083946572678275229),(1909,103366643875988),(1910,9335137994716143583429),(1911,1711436585864364092),(1912,1153060609606656188),(1913,881451091183207301929778053156),(1915,11342684221),(1916,8855446054062535483441),(1917,38388006981253791136333853),(1918,463926292661215268),(1919,4686036006805034541148),(1920,1396170314471628838),(1921,12550774941),(1922,1026937274548166740),(1923,8523238035801391866019),(1924,15975348768584749072392),(1925,14228570166),(1926,38388006913682204338290733),(1927,1135025317758337108),(1928,106115489931427),(1929,231455117443176),(1930,37783433390988084223205436),(1931,16912449633),(1932,12617965716),(1933,9076626847213796245651),(1934,144294678971646624732516993322805295824902),(1935,119686534126683053747314694),(1936,138550679871542),(1937,102816686514324),(1938,9335160489622052814982),(1939,12953542825),(1940,1711437685778513980),(1941,11806208974138261184544),(1942,4237577169921246848400250581401117624841248774),(1945,237708063293524588113074135046),(1946,11806479210458210877469),(1947,435577381976939552254095756204731376304134),(1948,76473192175779617627676768),(1949,76471347294170921631752253),(1950,16913301621),(1951,117658617028694),(1952,12282306708),(1953,14295687337),(1954,53171067135856878937267547814341345286),(1955,55616971036922052636377222),(1956,14462814868921438257198),(1957,95207409831694566920175666),(1958,16912392289),(1959,9335106465116342353948),(1960,11806208965891655467037),(1961,13355991189),(1962,13134644787066249257001),(1963,8855504637150434468012),(1964,1135011022496563244),(1965,126458065109089),(1966,14227873876),(1967,1736801),(1968,38218793869263165352385629577510617116),(1969,14094316880042885333110),(1970,101165137297543),(1971,15302557813),(1972,6936795508219356651583),(1974,12550865044),(1975,13134545706773861965860),(1976,837769594772398143),(1977,79792830719713970235768841),(1979,9335119983613550444588),(1980,1053962173263659080),(1981,76473302829213114191593544),(1982,76473450488741795449864232),(1983,237708971168539468246924099590),(1984,11806479192865823367209),(1985,13909137799641601253417),(1986,12550865053),(1987,1053962173733765266),(1989,9334881258746695270428),(1990,12885696576),(1991,314474552304933298255260024861),(1992,11806208975237772812317),(1993,11806208975237504278545),(1995,93696104951668803683893295),(1996,6004246906456364983595830488465417),(1997,945879886451055117350778314799),(1998,11437553339481406758953),(2000,76473450488741795987030100),(2001,633901773896662846969474162772),(2002,9445872508950931677341),(2003,519972560543231193803855317375378369150982),(2004,34894767849227468224415885537433830870050612051974),(2005,1693418338862800937),(2006,11275083816)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478501,get4 s2478501 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478501 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x57619d8eeb1b65 0x85c01a813914f9 0x1ea425a40359ebe 0x12d625c8e0c8273) (w 0x3ce22accb4b115d 0x2fc172457b9de2 0x2c1470a4db385a2 0x22ba6f9c66f1596)) (q (w 0x38561688e0d859e 0x2b22775c31b1556 0x147c26a4ef5806a 0x1ba446a8ad7192e) (w 0x387e3198e1e9e5f 0x3bd2798ce1505c9 0xd610b80351dd6 0x2872599cb3317fd))) (q (q (w 0xd45308eeb8a02 0x2cb45a58876806b 0x3bd606582e890ef 0x3ce64c58dc11389) (w 0x2f4a738c0c71ce1 0x196c3ae4bd38e26 0x353a7bac5551ed7 0x103a776cd551dda)) (q (w 0xd8c7d14f899086 0x12cc3824f958e66 0x3e3e2998f8e8967 0x2e7278ece431e39) (w 0x1ef442e4b9d8e66 0x3e8e32a875c9f3f 0x1d7a7d7c2590ba1 0x150c4804fb18c9e)))) (q (q (q (w 0xb2c1868b7e9203 0x1d6c3998bae9f67 0x1efe00c87be975f 0xb8e165830d05c5) (w 0x3e8a7dac1d50841 0x94c5784fa38aaa 0x3c0c4954af1849e 0x1d841e580349f6f)) (q (w 0x280466687669f73 0x3d62666cac1160a 0x38144e14f5986ba 0xf40f44e059eb2) (w 0x30a63898c289f77 0x37c4af874b112d 0x179c67e474b8606 0xe247724fbd8b4e))) (q (q (w 0x6cc3158b589f7f 0x3f0627a8a5496b3 0x178633785e11d19 0x173a746c5250e89) (w 0x2b8a7e1c3f707f6 0x39b2571c6f1069a 0x39c44c14e6d8696 0x32c45084fc59282)) (q (w 0x178c50a4fc78842 0xf5614283d49f93 0xc145b180bf0801 0x1c5406f80931826) (w 0x5cc1ea43058596 0x13d450843d58692 0xc145b18f529f97 0xb2c38a80df0126))))) (q (q (q (q (w 0xd745a58af29ea7 0x2ac47794af39362 0x101e37884070c4e 0x2ac650b8e6910ad) (w 0x136026832d0279 0x3f2196c2871c11 0x396c2654e09807e 0x25b4738892a9cb7)) (q (w 0x3f3638e8e6d15c6 0x101a7e7c54b0ead 0x7340fb44078be6 0xb1e16387049fa3) (w 0x250a03ac34b00e9 0x53479b4fd39ce2 0x7b27eacd8d07a6 0xb4013802b18a6))) (q (q (w 0x348c5878d3498a7 0x18345ab8208961f 0x18742d4889d113e 0xe0c1468e290cda) (w 0xe2c1c687c5100a 0x9c01581ec8413 0xfd41fd85b68c1b 0x25047818982900b)) (q (w 0x3f660d181c69faf 0x1a6c1e84fdb8642 0x1361af804c9fbb 0x35921afce711311) (w 0x5346504d65833a 0x250c78189849fbf 0x2e762a68b9c9fc3 0x3f8e323853b060d)))) (q (q (q (w 0x3f962a683770ebd 0x9fc0d9866717d9 0xdcc4bb46678b4e 0x14443098cf89fcf) (w 0xcc43ad87591de2 0x3dc439982cd1d16 0xd247bb4fe986f6 0x3bc4495853b19f2)) (q (w 0x1ccc5ce875b0eb2 0x196c3af4b9d8676 0x1cc41834f778a96 0x3f8c3ac4feb8e5e) (w 0x28247bb8feb0eb6 0x2c0c7bd4fe38676 0x4c6044b0392ee 0x1cbc3988f771813))) (q (q (w 0x2d9639f8b6512ee 0xb3419b8ecd1781 0x894309c6610c26 0x38fe3288e3e9d9b) (w 0x8ea7bdcae31289 0x1c546004fed861e 0x3dfc7f683d89803 0x3a4c57186a7071a)) (q (w 0x2abc56b87d119de 0x22f445988b9160a 0x314c58787191162 0x3ee42bf85eb051a) (w 0x314e337871d0de2 0x375c5828d15129d 0x1d438c894b1162 0x314c2f482cb061e)))))) (q (q (q (q (q (w 0x2632629c66f0de2 0x34545718fef9f6e 0x22c44598b0515ae 0x17ac03a871912da) (w 0x19bc38e86f1110e 0x397465b8cee80eb 0x1d44a685e90712 0x1d638e86f118a6)) (q (w 0x2eac4e08d43130d 0x2b5c57189451f0a 0x22f4459830f155e 0x27fc2df8e45134a) (w 0x1d44b3891b1466 0x343a03ac6f10e3a 0x5b46c68e111baa 0x3d441a4816f02e6))) (q (q (w 0x375c7c28989128e 0x1a8c4e1848f08b6 0x2abc3e88d150d4e 0x22e4165830f160a) (w 0x19bc4d388b1117a 0x17ac14686ed1c8a 0x280c51b8a71110e 0x3ee403a8969123e)) (q (w 0x1d63b083cb0f2e 0x27022f5c3411151 0xd2c1a089871e06 0x26f4063804c9153) (w 0x298c4a08983061e 0x268428f838302da 0x325c1e883d90c4e 0x39b438e8a9917ba)))) (q (q (q (w 0x9c0428208809b 0x21543fc81c903da 0x20140d786a90a4a 0x1c7437886271996) (w 0x8261c58389051a 0x3b2a580c30f1601 0x18741044c539fda 0x826146876118a6)) (q (w 0x332c354851f19e5 0x189c7eb89bc8c3b 0xf5c2ae816d0c3a 0x1e5c7dc82090ed2) (w 0x32ec58787610796 0x2abc4588b05051a 0x1f445ab88bd1006 0x1bc47368ae31172))) (q (q (w 0x33244598ad71ae6 0x2b8c02683410e3a 0x22f44598aaf15ae 0x1bc403a8cbb1992) (w 0x3cca026c28d0e3a 0xc0dc4209804e 0x7243f987ed107e 0x8240f681ef033a)) (q (w 0xf6464b8e230a4a 0x1bc47368ae3051a 0xe2c1c4871d1ae6 0x3fbc4b64003871a) (w 0xe0c1c480031fda 0x1c7457185b10afe 0x2f3a001c6f11cda 0x13fc4d8419d818e))))) (q (q (q (q (w 0x67417382cd0c3b 0xf440cec3410676 0x200c56b8ae30006 0x22f44598b0f155e) (w 0xa340268cc90bfa 0xe38e80751f72 0xc026c4ff12ad 0x2c3e27a8a528007)) (q (w 0xc3c389830301be 0xe244e089a5059a 0x1c62629c37b0706 0x232457f8cbb97be) (w 0x3f543b44cf38de2 0x22c445e8b05155e 0x33cc5718cbb1a1f 0x1c743788fb90afe))) (q (q (w 0x259c6298a331236 0xd34454894498a7 0x1d40018a6b18a6 0x1d6234855a8007) (w 0xc454c4ff1435 0x8c611881ee8007 0xf645718f7f0d4d 0x22e45578ad70fa2)) (q (w 0x17a438c88bd1166 0x1c747dc857f0cde 0x1d9c34c871898a7 0x20cc41b8b0515fe) (w 0x33ce0ea8a508d33 0x2fd418a81330602 0x4ce27a84c305a6 0x17a46f284ff132a)))) (q (q (q (w 0x2b8c4648aff0e32 0xe0c1bd871d0de2 0x3f826eac0030712 0xc545d489b50e26) (w 0x314c1ec8ca100f2 0x22f45578fb90afe 0x1c744588b051a46 0x1bc44598ad71cda)) (q (w 0x3c0c6b64c5385a6 0x3f326b6c2911b1e 0x314a6ebc6f10636 0x1c746b98e6d1ada) (w 0x1bc44598ad71c46 0x25bc1868d8898a7 0xcec0d44d6d925a 0xb401584ee8353))) (q (q (w 0x22c45658c530266 0x22cc56b8c970a4a 0x6a46b686f10e32 0x22cc56b8e6d1bae) (w 0x26c20d4c6f10e32 0x24aa099c4ff0266 0x17a4099898d1546 0xe2c1c68dd50352)) (q (w 0xc1bd83830712 0xf4434e87188267 0x2c145578aff0ece 0x2b8c46188cf1192) (w 0x6a638e86f1069a 0x22f45578fdd1531 0x2fe473644ef8e32 0x37644944525850e))))))) (q (q (q (q (q (q (w 0x14925fcc31b1f0a 0x6a45fc45258696 0x39c25fcc6f10a4a 0x2cc44968c538636) (w 0x13bc45a4d6d8682 0xf42277c71d0e32 0x2c1455787670d3a 0x4fa6b9c8c3119e)) (q (w 0x13bc6b987430d32 0x6a42928bf91ada 0x1c7437880030266 0x4ce38983008007) (w 0x4fe3898cc31851 0x1b320d4c29500ed 0x94c4f440038006 0x3ee42bf84f507a2))) (q (q (w 0x1d9c45e8aaf0de2 0x1a6638e88b1160a 0xc6c7ac8c611c75 0x210478f49e99312) (w 0x2abc20e83d31c9e 0x1c6445888bd1be6 0xc4544bf98bd2 0x35b60b983d88007)) (q (w 0x23440014d738522 0x303c27a89b89b13 0xdec6eac2cb061e 0x117a6ebcd890706) (w 0x116c24f4de5861a 0x359a6f9c6a30d4e 0x17f40f64d678bfa 0xac470828d1c77)))) (q (q (q (w 0x17ec4ca4e6d804e 0x3efa799c6ed0e32 0x112c4934dd79bae 0x2d2c7c54fbf851a) (w 0x2de27c5c44b061e 0xb3c72f426784ce 0x397e3248ebe96f3 0x3c42626c3651899)) (q (w 0x16c42ce4ebf86d2 0x177638985dc8b3b 0x2e6a64dc70b1935 0x1c3c1844b9b8e1e) (w 0x3b163868ec48613 0x1ed2593c547164d 0xd9c7444fcd83c6 0x3ba62a18ee89d13))) (q (q (w 0x330a360c34d0d81 0x1cb469e4cc38dbe 0xee1ac803a9a7b 0x3dd207cc30f01f1) (w 0x1e2451c4f7586ee 0x3bce3778ef29473 0x1dc2224c6eb0891 0x1c4c6e247718e1e)) (q (w 0x374618a8dd09b8b 0x30d27a3c00f1e8d 0x179c6624c358e12 0x1d8e3648762998b) (w 0x3e520dac6f30369 0xc6c58e497b92f6 0x3e5618d8fc4963b 0x2b125f2c6e917c9))))) (q (q (q (q (w 0x3a740354ac58e06 0x2f6e3878bda80d7 0x1efa74ec7131d85 0xc3c7a947bf80f6) (w 0x2d963c68b649d87 0x2fba7a9c47f1efd 0x1ba47734bef8dde 0x395e3748e569dcf)) (q (w 0x2aa278ac6e91e29 0x1ba454c4aa98e06 0x179e2f38b589533 0x1e8a19ac7010669) (w 0x23647d447018e12 0x2d661a58f1c8f47 0x374261fc72d187d 0x1c1c6624dd18e1e))) (q (q (w 0x1bfe37f8886998b 0x1efa035c2d300d5 0x189c77347bf804e 0x2aa63748aa8910f) (w 0x383a2f3c2830bcd 0x9d45ac4e0f8e0e 0x3b9e34b8d8896b3 0xf4c1e880871fbd)) (q (w 0xc3c1658b7e9e3b 0xa34143894b1eff 0x4847bf8a089f53 0x1a5c7d480029f8b) (w 0x13fc2fe89569f53 0x20dc57f87191fab 0x375c3768fa907a2 0x1a5c0018d891f8a)))) (q (q (q (w 0x2aec05f886a9f53 0x25bc68a89851d3a 0x3f5e7d987610796 0x2c1414386970006) (w 0x3f763768bcd1162 0x17ec6898b8712ed 0x375c1e882871fba 0x1a5c0018d891f8a)) (q (w 0x3b0c5084d899f52 0x13d42fd87610796 0x20dc57f86ed179a 0x28226c4cfa91b12) (w 0xcec2258f8b9f16 0xc7df83d11f53 0x3b9c6c486971bae 0x32f665e81469f7f))) (q (q (w 0x20dc57f8fd51799 0x24a27dfc6ed1f7e 0x1da21b1c36306c2 0x3f5a7e2c7291e3a) (w 0xa727eac3d1050e 0x235c57f8fd78896 0x1a5c6eb80031faa 0x3ea47738fbf1b12)) (q (w 0x3b9c6c486970006 0x25bc4728fc49dcf 0x3f144964fa991b2 0xa7dfc8d911ba) (w 0x20dc57f86971fae 0x21b26c4cd891dce 0xb3462580bf19c2 0x1d841e58ce19296)))))) (q (q (q (q (q (w 0xa1c1ae828d0e66 0x21aa773c6970006 0xc6c6ec8b4b165a 0xa1c1ae8ee71f8b) (w 0xf44773c6970006 0x3f566c486971bae 0x18a620586291cb5 0x132a72dc4ff12ed)) (q (w 0x12c427f8d651ee6 0x264470887a319de 0x18a446c88bd1006 0x2f344598b5710c2) (w 0x1f2a6b2c6ed0bfa 0x10343548c8f0b6a 0x1c9c27f84cb093e 0x18a42b3843b0962))) (q (q (w 0x12c63768b5710c2 0x3e9c179800701a9 0x18a46b284b1177a 0x21844588ac109ea) (w 0x22e43e888b316ae 0x1f1437685fd179a 0x23643d5885d10de 0x22ac10d8cf88963)) (q (w 0x2fc2a5853b1782 0x1ccc4d082e71a4e 0x18ec69845b5859a 0x159c21a843d09fe) (w 0xf40dc81ee886b 0x6f406a84ff0002 0x10d45de82f105e6 0x217472d84b10b6a)))) (q (q (q (w 0x1fbc3fa888f10de 0x18c3d587bb0fae 0x1cfc7dc857f1e3e 0x23640908d890006) (w 0x13d40b786971bae 0x22e43e888b11582 0x2f3445e88031cda 0x10d60f186ed0bfa)) (q (w 0x132c2b383f50f3d 0x1b44392872708b6 0x1dac3b386a30d4e 0x19cc21a44b191b2) (w 0x22e443087d10962 0x17f45e684f51166 0x375c3768fb90afe 0x338221ac16f0d2e))) (q (q (w 0x1d84258c7331f8a 0xf5c0938129086a 0x1a5c6eb80030796 0x3f541a4833b1b12) (w 0x375c77383d702e6 0x12c2093cd890d2e 0x235c57f87190bfa 0xcec1a486ed024e)) (q (w 0xc3b083cb1faa 0x3672093cd890d2e 0x2c145608673037e 0x10d66c48f328253) (w 0xb341ae8a830099 0x1bb4258c7190bfa 0xc093883715fe 0x1e644a641278d2e))))) (q (q (q (q (w 0x2abc1e8828d050e 0x10d44c688bd067e 0x362434b8dd70006 0xcfc30e45b5824e) (w 0x2f3445e8aaf07a2 0x1a5c6eb828d0bfa 0x2802314c6ed024e 0x18ee15f87291fb6)) (q (w 0x25bc18d8d8716fd 0x345431d46d1929e 0xa446c8f1f0fea 0x1c965608827160a) (w 0x2943fb87a701a9 0x20b45dc83230c76 0x1a743b388db104a 0x22c427a87190bd2))) (q (q (w 0x375c15f87290e4a 0x18a42da86ed0d2e 0x393c14386d102de 0x375c00183d107a6) (w 0x18a42da81270d2e 0xcfc1a486d08e4b 0xc8c05280d48da3 0x18ec68687f70f4e)) (q (w 0xafc3948bb91a3e 0x13d427f8bf91362 0x209c582802911b2 0x1b4439288331582) (w 0x49c37685b50c52 0x49e34b8dd70006 0x49c6c48ea91255 0x1aa22dac6970006)))) (q (q (q (w 0x8c67a982090462 0x52469286d305e5 0x2f0410d888c8c53 0x152c29d80bf060e) (w 0xb343ae82e70a9a 0x1aa430d833b0e66 0xf441eb86291ea6 0x4a455787d10052)) (q (w 0x22f445c8ac1160a 0x1bb42fe8bcd1162 0x1a5c6eb80030b6a 0xa340938fb90afe) (w 0x1aa430d8b448b6b 0x53419d8f53018e 0x1da46878d1f07ae 0x1ca45828aaf0fa2))) (q (q (w 0x17f445888bd1172 0x265c21a898d0a9a 0x375c001892b11d2 0x36247dc857f0d2e) (w 0x5362da828d024e 0x6ac0b5820d00ed 0x1cc4446811d001e 0x2d143ae80bf0dc6)) (q (w 0xaec23b8248823b 0x14ec18386190422 0x157408e854b0e9a 0x1ca45dc8769019e) (w 0xf2c494892d1fc6 0x2d1208ec33b0d2e 0xcec08e854d018e 0x7b4334861b0376)))))))) (q (q (q (q (q (q (q (w 0x8c435386a900f2 0x18a47a98ca10412 0x23641e883d702da 0x2abc40187d10052) (w 0x22e45608b050252 0x17f45e688b1117a 0x16d41e0814d0dda 0x1d841e581e3051a)) (q (w 0x15fc34b8dd70006 0x4760938d891f72 0x5365a58b2d1119 0x83619d816b8636) (w 0x3f12108c28707a2 0x474493821106c6 0x1a5c0018dd7024e 0x8c630d875c8423))) (q (q (w 0x1a5c0018ea90421 0x20dc57f84b08423 0x1a5c00186ed0422 0x347c1068f1c8423) (w 0x22c43948b050ed2 0x237414e892d124e 0x26644a7420d926e 0xa1c1e8833b067a)) (q (w 0x328465e8fa88577 0xa4413e82bf0e52 0x25e44b788e512da 0xcec1bb83d107a6) (w 0x252c0638d1c84fb 0x474108820d0576 0x375c7dc857f024e 0x3282148c6970006)))) (q (q (q (w 0x266414843638c52 0xc10682bb04fa 0x3ee42bf86971bae 0x84408e81271b12) (w 0x13fc5858956841b 0x83441b8aff053a 0x1a5c0018127023a 0xc04679895e823b)) (q (w 0x215a093c2d3181e 0x1bdc08e420d817e 0x1ae731806a823b 0x3a52108c0151a59) (w 0x30a213ec30d0e26 0x1ca46a04291861a 0xd6458042bb935a 0x132c010812e8783))) (q (q (w 0xb0c64781090176 0x18242b384af03c2 0x1f7c44c8679087a 0x139403187c510d2) (w 0x1d9c3b48bdd04a6 0x2c1455787b310c6 0x5cc46188cf1192 0x3e3c2998ae302de)) (q (w 0x3ee42bf811d069a 0x226a010c71d0de2 0x18ec33c80bb8ff2 0x2efc3b3825b0c16) (w 0x2b044138b051402 0x12bc7a5412f857e 0x182c3048567177e 0x1d9c3b48679087a))))) (q (q (q (q (w 0x2094416863a83c3 0x226c3fb81e111b6 0x9d43d5806310de 0xf541e983d102de) (w 0xf20f0c12f1066 0x3d447b781ef02e6 0x200c55781b304fe 0x17bc2d381b5117a)) (q (w 0x1bb472288b316ae 0x2b5c57188a8836b 0x10d63768e451166 0x1eec0da8f591601) (w 0x247c51b8a6719fe 0x10d4394871d1386 0x1bb472288bd155e 0xd641ad8f60836b))) (q (q (w 0xb401585d2886b 0xd6c21a894688ef 0x17bc0f185cb1602 0x12c67c28940886b) (w 0x25ba21ac1b5086a 0x270c49682391ce2 0x169c23b8d0f0706 0x22c45828d231596)) (q (w 0x16d61c18d0e8997 0x10d42658913137a 0x17bc7dc857f1a46 0x1bb472288b1160a) (w 0x270a21ac1b50dee 0x1ca438e89471f0a 0x6d60da84350997 0x3e441bd8c0f1f81)))) (q (q (q (w 0x2b8c45e8aaf086b 0x1bb472288b315ae 0x18242ce85c28c13 0x2b5c165811d15c6) (w 0x6d43768e451166 0x376421a8988836b 0x6d4394871d1386 0x391445e8aaf0596)) (q (w 0x13d449e41b58dda 0x251c7c0837b181e 0xb2c6ec8f851252 0xe0c56a892c886b) (w 0x3514472459d8596 0x16746878fbf1756 0x3ee42bf8d23086a 0x2abc6c688b1160a))) (q (q (w 0x6d426586f7117a 0x6d611d86ed1c8a 0x255a21ac4ff1f95 0x13d427f8a111d86) (w 0x6d4265c3cb0ec2 0x16762f68fc8836b 0x18261c183411a1d 0x2614607837b1f21)) (q (w 0x39a4106460b94a2 0x182c50880df0126 0x17e450a8ae10596 0x13fc5578aff15d6) (w 0x2b8c46788c909ea 0x2612305c71d0dee 0x3c1c446463b9fa6 0xb2c06380bf1252)))))) (q (q (q (q (q (w 0x24a41ac82e88e4b 0x1c644598ad71d0a 0x3c8c37686f70bf2 0x22cc56b8e850e4a) (w 0x1bb437b85f90e32 0x22cc56b8e850c76 0x1bdc37685f90e32 0x367c575463b8c16)) (q (w 0x182c31d84b08e4b 0x25bc47285b48963 0x22c45828d231662 0x2374304892c8b6b) (w 0x1c744588b051a46 0x3a142da8e710c13 0x17e438c88b315ae 0x1c922dac71d0dee))) (q (q (w 0x26f41c183411a1e 0x12c42da8a2b1226 0x1c747dc857f0dda 0x16d637b80030c16) (w 0xa744598ad70811 0x24c50844099f0a 0x180427a80c70c77 0x1c961658aeb053a)) (q (w 0x10243928ad50c11 0x1bb430585b50476 0xc1658fb90afe 0x30340f3423b8dee) (w 0x8ee11d88a88813 0xffc44b830510d9 0xdec3b386691b0a 0xb2c3b080bf0e96)))) (q (q (q (w 0x2fd45828a170c76 0x2b8c46184f509fe 0xb2c37b84c30796 0x13fc50b43058e3a) (w 0x7540358e9c8b6b 0x31c05f8927111a 0xf2c3b08da50e26 0x1826231810680d7)) (q (w 0xb94305c6e51bf1 0x3c32392c0cb0c77 0x182c5ba472784fe 0x186413781de8c17) (w 0x362a0efc21b1b32 0x3f9210dc27f0516 0x7f407d474b8ca2 0x28844428077007e))) (q (q (w 0x7f618a83b30762 0x12221d8c28b1ad9 0x3c0c49d44898e66 0x1bbc3198c3a8e9b) (w 0xb841678d4c8f33 0xd2c70f479f85d2 0xe2477d47a78dde 0x1f7e586888c8faf)) (q (w 0x136a3fbcb0d1159 0x2b046f847f988e6 0x1c0c6664861960a 0x221604b84aa90c7) (w 0x173e30285ad0b9d 0x1b9a447c73d0821 0x192c2e0489b8e7a 0x22ae1658b988b83))))) (q (q (q (q (w 0x215249bc73b0dcd 0x14da56ac6370c4a 0x148456a4b0b88c6 0x118c2828d9a9663) (w 0x3fa25a2cbc5192e 0x1cbc6ac4b9986ba 0x2ef61b98ce29757 0x28625fccded05cd)) (q (w 0x24a2606ca0f023a 0x35ea61dc35b06b2 0x19bc1964cbd8c62 0x1ccc1ae875c999b) (w 0x28fc27c8a0e99c3 0x33ce18781b499c7 0x33fe165830f181d 0x1c7431985f71531))) (q (q (w 0x292468eca0f1a1b 0x33fc4dc4d2d8dee 0x12c438981269a63 0xc52a8a51061e) (w 0xe0c1bd8d310dee 0x29b41488968824f 0x33fc27a81268963 0x269a093c37b19e6)) (q (w 0x34b409389951a1a 0x25f2679c3890dee 0xe0c09389b70782 0x49e1c48f0b19e6) (w 0xb2c0da823b0961 0xdec52489a7061e 0x3edc4b644b18712 0xd2c1a68fed1ee2)))) (q (q (q (w 0x49e1c481270962 0x2854258c4ff1485 0x6d411d4127824e 0x1bdc7dc423b861e) (w 0xdec4688dd499e7 0x2e62686c1270706 0x26943c68f710712 0xe24679811d1a1a)) (q (w 0x23444cd4b99824e 0xe240938b99136e 0x1bdc34c41278706 0x29b40fe82909733) (w 0x6d4182892112d2 0x1bdc001830f0476 0x35c456400385a6 0x29b44b4827d1d3a))) (q (q (w 0xc3c11d81b5060a 0xc3b083cb0596 0x7f627f8a148007 0x5e2001c00319e5) (w 0x16d2182c293102a 0x8ec0da830f00d6 0x2d8c42b406b861e 0x2a2450880df1762)) (q (w 0x3c720dac3150bee 0xc035423b84a6 0x17941168f6e8007 0x2fd40da895680d7) (w 0x178c2fc85f709ea 0x261a0dac6ed0e32 0x474587422d96fe 0x8b47c889671d86))))))) (q (q (q (q (q (q (w 0xb2c187844b128a 0x2abc08e87610796 0x1bdc00181b5117a 0x3f9c5b2422d824e) (w 0x2abc7c884ff0bcb 0x112c5e74815917a 0x25da265c4cb102a 0x20563c689350e96)) (q (w 0x33cc0da84cb0459 0xe00186f7024e 0x7f20dac30f16fd 0x4bc01040038006) (w 0x1a6446187190bc6 0x47437b834d15c6 0x2b8a010c71d0dda 0x2b5c454822d8e3a))) (q (q (w 0x1bb42fc87191166 0x3c0c4c644cb8dee 0x1c9c5cc896d0682 0x236447489a71256) (w 0x17e438c88b1160a 0x1a6626586ed0dee 0x36341e986291e6d 0x2a2601488d90dee)) (q (w 0x1bdc2df83f719d9 0x26c478189768b7f 0xd0427f8b0f926a 0x22f45578a890e4e) (w 0x22c45828ac10afe 0x1bb437b85f90e32 0x132e26586991152 0x3e4434cc5e51819)))) (q (q (q (w 0x1c6427f88bd155e 0x132c37686f70bf2 0x2e744c64a8999e6 0x25b413f8d4307a2) (w 0x24ac3c6854d1f4a 0x22f4557811d134a 0x1bb437b85f90e32 0x6fc314820896cb)) (q (w 0x9fc0f383d703de 0x23642fc86f70366 0x6fc27f8698837f 0x200c54484cb16ca) (w 0x15fc56088bd155e 0x1c644588b0519e6 0x132e37686f70bf2 0x286a34cc0031dc9))) (q (q (w 0x323c382406b80d6 0x1db42b3840d095e 0x1ac33c843d0b52 0x1bb42bf86f70ed2) (w 0x16da035ca03160a 0x1b3c708840b0c6a 0x10340358766881b 0x18c3e288691132)) (q (w 0xf4c13a816f09ca 0x4741a483d507a2 0xa45ab88bd155e 0x22c458288d91582) (w 0x22cc56b822d1406 0x1ae37686f70e32 0x5cc0b78f9b1525 0xa437b83d107a6))))) (q (q (q (q (w 0xc6c6ec443d91b2 0x262421e833f1386 0x2b5c116896900d6 0x22cc5608b05155e) (w 0x1bdc38c88b1117a 0x159a035c6ed023a 0x139401088690876 0x2c1401488d918be)) (q (w 0x8b427a88c31582 0x5bc50d80218dee 0xf541e883d304ea 0x286a21dc3490afe) (w 0x12be41a8ad7045a 0x94c5d9443b8876 0x1c7411680211186 0x5cc0b78a1b0dee))) (q (q (w 0x12bc2bf83d107a6 0x25a44f48a6c8043 0x8419f834d1386 0x1ac2f185f70876) (w 0x1d9c11d83d08043 0x2abc01488d918be 0x22c445e8ac1160a 0xd8a035c71d0dee)) (q (w 0x2b04582802911b2 0x1bdc5b782751186 0x8b61e883d3010e 0x1d9c69282530609) (w 0x524177423b810e 0x1fd43f581c702f2 0x21c1498813102e 0x3543e987e685df)))) (q (q (q (w 0xbbc02e8af102f2 0x16cc3e582c10586 0x2b5c64b8bc5098a 0x8ec46d88d5104a) (w 0xf441e98087045a 0x1c642f1871d023a 0x1bdc376806b09ea 0x2b5c7428b0e82f3)) (q (w 0x5e44198835025e 0x1ac38c85e30bee 0x1bdc08e857f0e3a 0x3d141af406b8dda) (w 0x2b0458286290636 0x251c48f8a371162 0x286a0bcc6f707a6 0x1bb4116c7190bee))) (q (q (w 0x22f455781788583 0x15fc03589690582 0x5e60ce806b8dee 0x5e44b48ef7128d) (w 0x132c679802100d6 0x8634c81270006 0x5a035c4ff1819 0x334457940179696)) (q (w 0x1da47e5855d09d2 0x2784210831b081a 0xa44598b570b96 0x22c458288d91582) (w 0x1bb437b85e30e32 0xf4c1ea827502de 0x1c6445e8aaf07a2 0x5e637686f70bc6)))))) (q (q (q (q (q (w 0x1bdc39482bf03c1 0x2bca0cec6ed023a 0x23f40ce81e18636 0x13427f81791416) (w 0xc2658cf30afe 0x5e60108699024e 0x2b045828aaf0879 0x17920cec8b1117a)) (q (w 0x5e40ce87190bee 0x1bdc08e8cf300d6 0x49c00184cb0dda 0x259a035c0210d32) (w 0x2edc4a541799f8a 0x1b4439981791f8a 0x33cc035833b0692 0x49c00184cb023a))) (q (q (w 0x18a47a2406b8042 0x2b045828aaf07a6 0x5e637b88b1117a 0x28cc0bc8d130e31) (w 0x474679857f1236 0x1a6409386ed0dee 0x328c38c42c180d6 0x15fc4ac88e102f2)) (q (w 0x5e2177c6ed0dee 0x2b04582802911b2 0x3a947bc41799162 0x1dc0e986871c06) (w 0x15c425384a10e22 0x169450888ff0ad6 0x62c2a68a170b3e 0xa742f185f709ea)))) (q (q (q (w 0x1e3417781790e32 0x1bdc679857f0582 0x49c00184cb0dda 0x5e603580210d32) (w 0x25144b38c53130d 0x1d2c49341d3823a 0x3282160c78d1296 0x8ec31486d318b6)) (q (w 0x23641e883d3010e 0x2b045828aaf0052 0x1bdc08e88b1117a 0x1c642fb88148477) (w 0x15fc0bc81d30476 0x132c37686f719e6 0x8434c81270006 0x3aa44a7417980d6))) (q (q (w 0x117c49641d3924e 0xcf40e9831b05ee 0xb044b341d38676 0xcec4cc89448477) (w 0x3f8a160c1d30476 0x1e3419d89991f8a 0x5e40e9823b0582 0x33cc265802100d6)) (q (w 0x7f4001811d024e 0x18c40b78b288007 0x305c1e98d8d0a4e 0x2b5c38e834d1532) (w 0x22f45578f931166 0x1bac37b85f90e32 0x2edc7bb8baa8043 0x1ae2bf8a471776))))) (q (q (q (q (w 0x23cc24885030cd9 0x196c32386a30d52 0x5e64f589070c36 0x1864089868d078d) (w 0x23cc5e08331066e 0x1d742a5853b11ee 0x5e450741138e66 0x266c2df8a450226)) (q (w 0x26dc1668f3b061e 0xf441eb833f02de 0x29241b9806b051a 0x3e447c9897d0042) (w 0x22e45658aaf0fa2 0x17e438c88b1117a 0x33cc37b87610796 0x27ac4838a1f024e))) (q (q (w 0x4840018a430dd6 0x1ae7618ce28043 0x34b452141139336 0x1bdc2f884ee82f3) (w 0x67408941d38dd6 0xf2c50785f70e32 0x257437586f70ec2 0xd340bc834d03a6)) (q (w 0x1c62089ca431492 0x1bdc2f882871ad2 0xf2c03541798dd6 0x3a9a035c95d0ec2) (w 0x2efc1e882270452 0x209c0978aaf16ae 0x1c6445888bd1166 0x5e437586f70bee)))) (q (q (q (w 0x266c50782bf0e52 0x35bc1ae89b700d6 0x1ae521811312ba 0x1ac4be83731add) (w 0x1b42035c11312ba 0x1ac19d83491f8a 0x49c010895d0226 0x3c0c4db40218006)) (q (w 0x1c9c687897d0682 0x49c2bf8a490e3a 0x8449d8907143e 0x1bdc2fc871919e6) (w 0x1ae0018a430dd6 0x15fc0df844b1335 0x8449d812719e6 0x2abc4588b051582))) (q (q (w 0x17e438c88bd1006 0xc52186eb0dee 0x30c451411380d6 0x24ec03580c7197e) (w 0xc089897d0042 0x3c7402e8f4480d7 0x233c5828aaf18be 0x15fc37b8b6f1186)) (q (w 0x241c50f812719e6 0xc52480211486 0x44e629897c80bb 0x2574010893b00ba) (w 0x44a02ec00300d6 0x24ec524805d0696 0xc035895d0042 0x44e1ba8d6e80bb))))))))) (q (q (q (q (q (q (q (q (w 0x24ec035895d00ba 0x2b1c010c0030042 0x1ccc1ae875880bb 0x6aa093c64900d7) (w 0x8145df419d8396 0x1c7451b41bf858a 0x23d440c41cb9a46 0x3a320e9ca930526)) (q (w 0x1d1a113c6f10e42 0x185c6ed423b8c6e 0xb063e0885c8527 0x2ca2162c5310475) (w 0x11ea177c9ef1216 0x145c59742f7882e 0xd7e5ef8966860b 0x270a177ca2305dd))) (q (q (w 0x24021b1c72d0e72 0x6cc0f343c78aea 0x4c10843d58bea 0x10361ba8ee28423) (w 0x84220bc373168d 0x9ac348421188a6 0x183c108426b8c2e 0xcb221dcef10eb2)) (q (w 0xdf44cf443d9142 0x17ec505447b9376 0x13161da8300895f 0xefa265c51f1769) (w 0x18fc53244ef82b6 0x297228bcd3b19ba 0x12aa2d9cc550c7e 0x35c42d086ad08d6)))) (q (q (q (w 0x1c345d3856f1536 0x35c413883be88d7 0x2e9c2b7846b02b6 0x193c7e7446b8e1a) (w 0x1474193875a8b7f 0x137451a853b097a 0x1c342b78d91174e 0x12f410843278b7e)) (q (w 0x59421084f10dca 0x30642df8327077e 0x1c346b882711b22 0x2df2193cba70ade) (w 0x18fc4f3446b88d6 0x179628686e68b7f 0x185e4bb865b1605 0x2d3a314c627162d))) (q (q (w 0xd04496466d8f02 0x3ecc494468d869a 0x191c5b94699924e 0x1d6c3ac833f0a76) (w 0xcec3c18f771fc6 0x20cc57246d19412 0x207c560881b15ae 0x14da378c7230696)) (q (w 0x1c84719445988b2 0xb343734727909e 0x170620885c08e97 0xdf46288ad91e69) (w 0x398c0d481f68edb 0x1f2e3138a428353 0xddc7ba8b8d0eb1 0x192e32586be86ef))))) (q (q (q (q (w 0x9d61c282751c35 0x3a023e9cecf1375 0x3b5c33d47e79916 0x1c34373467b890a) (w 0x1e8a409c4b70fd7 0xc02248c4910932 0x174a3d1c2cb0616 0x205637d841b0bda)) (q (w 0x8a612682291525 0x2abc190814707a2 0x2a6445888bd104e 0x1d0a40bc72315d6) (w 0xc840a383d10452 0x22cc4138aaf15ae 0x8a639188b1117a 0x22c445e848d1165))) (q (q (w 0xd0439186e915d6 0x181c2838b0a891b 0x2b5c19083230e8a 0x2a6445888b3104e) (w 0xd0439186e915d6 0x23665b089d69033 0x260a455c30f1155 0x2a6247acc171c86)) (q (w 0xdf46c148f79caa 0x25c40d989509203 0xc47b2494b93ae 0x28d63198bee93d3) (w 0xf52544c1cd1e8d 0x114433243d58506 0x1f2438c4ad9888a 0x17d62fa887f15fe)))) (q (q (q (w 0x19823e4c7330eb5 0x1d9a572c44508a2 0x95e1ca832104ae 0x2e421cac5f10e31) (w 0x3bca578c6eb0bc6 0x1d542e14af38be2 0x5d41a483d89607 0xf4c0b787c29617)) (q (w 0x3b62587c52707a2 0x5443b44b2f86ae 0x18e20a8c3970646 0x1d0c3a284630b9e) (w 0x131638784c4872f 0x1f9a099c2d30265 0x2d122e7c711096e 0x1d9c1e88bc50d36))) (q (q (w 0x2c145578ad718be 0x1bdc45888bd1166 0x1ba41a087e78e3a 0x2b845214b458706) (w 0xcc41358776969f 0x210c42d4b618e72 0x18bc1a7874696cb 0x274c27989ca96ff)) (q (w 0x2e461658092971b 0x2e66147827b1651 0x252a5cec4b71d2d 0x1cec4474ba79896) (w 0x223e1ad892e8e77 0x1d2e25c873d0e95 0x18625d5c0c31149 0x19144694bb184d2)))))) (q (q (q (q (q (w 0x1ca46c046458cb2 0x2ece1c988608cb3 0x247626c891d0829 0x11842dd4bb78dc2) (w 0x842230c635046a 0x12d426a86358dba 0xff420084d297df 0x114e22980150026)) (q (w 0x370a5faccd912e1 0x263c4a889d90dd6 0x2ff65fe89d717ea 0x43459487c31ad9) (w 0x2c3a3e1ce230a4e 0x393c08687c3070e 0xbc40a980d4981b 0xdb43ac4c1985ea))) (q (q (w 0xfa40c883a098ab 0x14bc5bf4c5b87e2 0x323e1d58cfe96ff 0x13b625f80d909d9) (w 0x334613d828f09c9 0x35425c8c30f1721 0x352c4494cd98e16 0x337654787469127)) (q (w 0x300e5ab8ad71805 0x16da676c2cf0f5d 0x17ce37786270be6 0x20d45ab8ad71469) (w 0xd342fc81b31ea2 0x2d5c0d98a349a1b 0x9641044d0f95ae 0xf440f381ef0296)))) (q (q (q (w 0x1d0a12cc803155e 0x1162598c7451662 0x1d1c35487210b12 0x2b5c3178e231532) (w 0x1c6445c87d11166 0x31c18c8da888b3 0x4ec3a145898dc6 0x2cb444a413b8646)) (q (w 0x20645ba87b4912b 0x28bc4fd84c31ba6 0x291240cc1210afe 0xafc40c8d238b6a) (w 0x39447ec48198dfa 0x51c127808703ca 0x11041e982f10642 0x1bf45578825105a))) (q (q (w 0x2d62416c37d057e 0x161c5498ca10a4e 0x1a7c0f280870292 0x118c22083d3049e) (w 0x1c8c1a087430e8a 0x1bf417882f30dd2 0x2320a4c37d057e 0x332430081e5093a)) (q (w 0x1fcc42c8039038e 0x2ca43b68123024a 0x181c0838aa1107e 0x29428382550346) (w 0x209c1918321029e 0xbc40a488331076 0x118c1be82bf05e6 0x20b446787430e8a))))) (q (q (q (q (w 0x1c8c1a086fd15d6 0x48c29b40398dd2 0xf4c28386070b0e 0x206c41983230642) (w 0x118c01c881f1582 0x20b446787450e86 0xafc37e86e915d6 0x236391834106fa)) (q (w 0x29428381230c11 0x51c1e98a990e8a 0x20b456b82f30646 0x22cc5608827155e) (w 0x1bf437488b1117a 0x1c8c1a0837d057e 0x2b8c40c8942824b 0x20b427e88cf14b6))) (q (q (w 0x1c8c0928aeb011a 0x27ec48b837d0682 0x2252046c6fd145e 0x68e1b9831b1b66) (w 0x7340e3cadf1ba1 0xc0a127c31505aa 0xb2c00880d703ba 0x32c7ad41dd861e)) (q (w 0xc0e18782cb05ca 0x29bc4ec8abf00b9 0x36f427c8a50893b 0xc0c52d8421142e) (w 0x37dc5f9849d0e1e 0xc0e24e830314b6 0x16d452280cb0125 0xc0e181830b0596)))) (q (q (q (w 0x2a6224ec30b1b49 0x13e450b45b58c66 0xc0c34fca510c13 0xfac1d48b5a8607) (w 0xa7c1f447f387e2 0x20663868776853f 0x395a42ccb491129 0x14cc77f4895869e)) (q (w 0x19c04a8eb295bf 0x1cc43978c4e97e7 0x4bc4618b6e9a5b 0x1c8c1c985b50bf2) (w 0x32e41f7412f8dfa 0x1e4c2d184a71392 0x285e2808a169973 0x32e26a2ca950ef5))) (q (q (w 0x4144244cb98ade 0x398462f8767040e 0x2c145df815104ae 0x384a424c723104e) (w 0x36543a28a450a3e 0x29bc1c988491186 0x1ba43048a511972 0x285c52d81950dfa)) (q (w 0x250c19d89190d2e 0xafc1b2898506ce 0x29b439183031346 0x21641a889bf06d2) (w 0x119401182349093 0x11429a8289092a 0x81c3d4883f09ca 0x95c433886910de))))))) (q (q (q (q (q (q (w 0x203c2b38bbf037e 0x40c0828827160a 0x230c46788cd0202 0xafc5e28b8f0276) (w 0x1ba41c9862f0e46 0x285c51789fb122e 0xd9c4a1833b1b5e 0xd444df83031346)) (q (w 0xda4536884914d6 0x6fe42c8365130a 0x10842348dbf0ab5 0x65466085a31966) (w 0x285c52d878b0ade 0x21641b4884906ce 0x29440df8a6f0e1a 0x313a0dfc3190c12))) (q (q (w 0x152c29d8d2d1d5e 0x1256166891488cb 0x5fa2adc3451949 0x2caa304c3ed13da) (w 0xe6409447a98e52 0xe663178ae88253 0x1a7a05ac2d10169 0x268c0468a6d1632)) (q (w 0x32c0df89d90606 0x2e5c3c1846a8d3f 0x29b40df830314de 0x6fc02e89d888d7) (w 0x216655b84809093 0x2124522846b17e1 0x268c4df808d0d3e 0x296c0df89d90606)))) (q (q (q (w 0x2c0c232446b942e 0x2124537878308d6 0xc0c4d1808d14da 0x296c34f81bf13b2) (w 0x2592232c9bf142e 0xf444c2828d0346 0x112445e8aaf0902 0x268c0468a6d06fa)) (q (w 0x68e0df89d90606 0x68c535832717e1 0x309c3c1840d0da2 0x1194531800314de) (w 0x285c52d869f148a 0x268c4df808d14da 0xe0df89d90606 0xbca046c78116f9))) (q (q (w 0xd3460641a386f6 0x22cc56b88bd155e 0x10361668b74864f 0x3cb2232cd230006) (w 0x3f34575446b84ea 0x259418189a30dfa 0x2b5c235469f88ca 0x1a7c45e88b3155e)) (q (w 0x28bc4fd89170c6e 0x312c4c283031346 0x276423289650006 0x14d423546d1837e) (w 0x22cc5578ad70e8e 0x2614368869f117a 0x28bc4fd89171896 0xd3418180031346))))) (q (q (q (q (w 0x6fc4ec846512ca 0x6fc0658d22837f 0xc7678d22837f 0x158a0dfc1bf1286) (w 0x29b400183038196 0x1822001cd23037e 0x6fe3c482a906d6 0xfac1f882b30741)) (q (w 0x5fc1d0829e86d7 0x6361aa836b031a 0xfc41f582a70741 0x349c2088e34853f) (w 0x31f21aacd051dd2 0x1e143bc44658e2a 0x1826387872d0756 0xcca2adc7230ab5))) (q (q (w 0x1a7e00882d9060a 0xcc419782db0609 0x1ddc3bc869f17d6 0x189c54c42db8e72) (w 0x2ee05d867c865f 0x2ea234fc5e91e29 0x212647586d1861e 0x229402e80cb13d1)) (q (w 0x34424839f05f6 0x23bc1848925001e 0xcc036806500de 0x1c62184c8eb0062) (w 0xcc6e4484998e2 0x23ac18480338062 0xce01988ea8613 0x13dc07d81951221)))) (q (q (q (w 0x23fa437c02f0062 0xc2c475491189f2 0x1c54437890c922b 0x21be48a88eb0066) (w 0x1b443783c50da1 0xc2418f80330e1e 0x23fa019c8eb00de 0x2432184c8af0a02)) (q (w 0x2cf40658b9f1222 0x194037806d0dda 0x151c18c81988da3 0x1b444f480f50aa6) (w 0x1bb44908b3d0196 0x19401780310dd2 0x27a2368c06f00da 0x23fa437c0cb0636))) (q (q (w 0x3418448eb89fe 0x32c58c4911801e 0x244447f84f9121a 0x23ae47588a291ff) (w 0x23fe007800d11fe 0x23ae007800d11d5 0x21ac1be8c4b11dd 0x22f45578f5107a6)) (q (w 0xcc037806d00ca 0xd340b6886f11c6 0x22344f48319114a 0x23ac06580f50316) (w 0x34007802f0062 0x21bc42488ff1242 0x23ac36880330dfa 0x36007800d0612)))))) (q (q (q (q (q (w 0x39ba007c5f10d4d 0xd44484402f8196 0x32c26d4031859a 0x1962e587168067) (w 0x1082036ca870005 0x1a14001406f8b96 0x10862eb80028613 0xa2ebc5d90005)) (q (w 0x177c00145d98bb6 0x177e2e586908bb7 0xa342c5cb10bd 0x1c4400146918e26) (w 0x1c2e38580028da3 0xa0eac1d50005 0x1a2c001467f8cfe 0x1a3e34780028d17))) (q (q (w 0xa343c6870005 0x73c00141d783ae 0x7660ec8002839f 0xa388cc590005) (w 0x172c3da471398ae 0x1ed64fe80028e2f 0xa424c9e70005 0x2894001485f994e)) (q (w 0x21be723800290d7 0xa452cb7b0005 0x172c34a48e39c06 0x23ae73580028d2b) (w 0xa477cc610005 0x177400148ff920a 0x241664d80028bbb 0xa484ce190005)))) (q (q (q (w 0x3714001490d9986 0x24562e58fcc9223 0xa48bc5cb1f8d 0xa4400149199852) (w 0x9f613e80028523 0xa490cbd30005 0x172c0ef49259d4a 0x250e5f0800283bf)) (q (w 0xa431c8630005 0x16fc0014965993e 0x26162e58cfa8b7f 0x23624d1cc670005) (w 0x4fc00148d98b96 0x26fe2e58b60827f 0x2ff24ecccd90005 0x173c00149e78b96))) (q (q (w 0x27a663580028b9f 0x9aa001c1330005 0x172c0ee41338b96 0x1a241d6877a83bb) (w 0x172e37b8aea84d7 0x15fc229cb2708a5 0x27ee1ae87c893db 0x113422789ed00b9)) (q (w 0x1bdc3b080350886 0x239a4f6c00d0796 0x113c4468cb51a9a 0x291a4fec00d0986) (w 0xf1c4e047cb8f96 0x285e0e785d8878f 0x76a512c1330e15 0x3403b4a2f84c2))))) (q (q (q (q (w 0xe8600683a080ef 0x264a522c00d17c5 0x345e54993801a 0xa66006829894a3) (w 0x231a4dac00d1369 0x344e448c7801a 0x273e00689ce9393 0x278a3bec00d0ef9)) (q (w 0x344aa49e3801a 0x110e006844292ab 0x100208ac00d0229 0x342274401801a) (w 0x1136006844c889f 0x27921fec00d07f9 0x3450649e5801a 0x28860068a20941b))) (q (q (w 0x28a2435c00d10d5 0x340bf4a29801a 0x296e0068df482ff 0xab2518c00d1461) (w 0x3407142ad801a 0x298e0068e8081c7 0x2d6a51cc00d1471 0x345ed4a6b801a)) (q (w 0x29be0068bd494db 0x3b4a484c00d1211 0x347924a87801a 0x239e00688e69607) (w 0x6a2430c00d10c1 0x3462d41a9801a 0x2c9e0068bb29633 0x6fa2e7c00d0b9d)))) (q (q (q (w 0x341b541bf801a 0x636006818c86d7 0x1fca14fc00d053d 0x1b44373400d801a) (w 0xc6461647f3896e 0x197e112865e9657 0x441098f031781 0x2cf623884da8023)) (q (w 0x67616c82190339 0xa7c58c818113c9 0xa7e06d80768433 0xbfa5adccb7167d) (w 0xf945358b6181b6 0x278c1f743e5863a 0x4fc01f89e296f7 0xfa41d38a86827f))) (q (q (w 0x1df41df4b97941a 0x37740b489cf04c6 0x2ea63bb87750d6e 0x1d6a5d9cc6914b9) (w 0xc245d4457b8af6 0xe040b783d29753 0x2f4e3878ea09797 0x3ea5eac9e31369)) (q (w 0x7540fb4bdb807e 0x1cbc33f861897c3 0x2f0e5e1877897c7 0x1d64778853f0b65) (w 0x297c5308d391a7a 0x1cb43cd45b394ba 0xdcc32b875f1a4e 0x1566596855897d7)))))))) (q (q (q (q (q (q (q (w 0x2fc618d8db31c19 0xb945fec0cb1591 0x11225f8c31b17e2 0x17d441b4c0d956e) (w 0x3ea614c6eb0902 0xdd40cc80f505be 0x3bc428585568333 0x297469e85b30af6)) (q (w 0x297c69b872d0ec2 0x1cac082832285bf 0x5bc0b98b290af7 0xf3e2308623079e) (w 0x202440d8b571066 0x6cc13f881f1582 0x20dc1e74c2d867a 0x1ffc413880916ae))) (q (q (w 0xdc0f787fb0ffa 0x30b417980cf0332 0x16fc16f8375127e 0xefc3ba824b04d2) (w 0x2294184886f1536 0xd4396870b1a6e 0x297c48789f3144e 0xbac2fc86eb0796)) (q (w 0x2ccc19e831f0dfa 0x9fc15f81b306fa 0x2fc44b08c2914ba 0x18ac69b87588333) (w 0x74449424b8c36 0x214216825b0cfa 0x7bc0f386230b76 0x200c5ab86a9065a)))) (q (q (q (w 0x17d445e88b31142 0x1bac13f8d391cba 0x26ea12dc1b30bf2 0xb7e52f81991d52) (w 0x142c196c3090ee9 0x1c2c74785570cc2 0x14fc34b8612877f 0x1d6477883bf0b66)) (q (w 0x297c1ae87330f92 0x92c624825b0ec2 0x16c413f82250ec2 0x2fc44b081b30dd6) (w 0x6644dd835d0e66 0x1bf401a82df14be 0x102442841998796 0x1c6445e8aaf1006))) (q (q (w 0x2afc4cf424b84fe 0x666564819904b7 0x1bf452e88591765 0x297c0cc8e1685bf) (w 0xefe39687ea8333 0x20520eec70f03b9 0x80c01e83210d9e 0x6c3ce89f10f6e)) (q (w 0x206c3d887cf035a 0x5bc0b9881f1046 0x70c45b8c1f17fe 0x7744cf847b057e) (w 0x9fc48789f30bde 0x2844dd833d12c2 0x12ec1df8a4d0e26 0x297c3968bf105a2))))) (q (q (q (q (w 0x38341df40a18332 0x29ec0eeca5f096e 0x297c1ba893f0142 0x2d40ee40a18332) (w 0xbcc53e80ff019e 0x1b0c56088270646 0x1bf415f82df1066 0x267c23d86970902)) (q (w 0x32c0508f190b66 0x1cb43b08bf112c2 0x26ec19e819914be 0x28652f81990606) (w 0x1bdc5f883cb042d 0x1562050c0a114c2 0x2d652f8373061e 0x29fa0ccc33f0881))) (q (q (w 0xcdc1828519169a 0x6644dd82130022 0x22bc1678c6301d2 0x3be406380bf127e) (w 0x309c1b98a610cda 0x267c5f88a5f19e6 0x2844c08a41016a 0x389408788ae81d3)) (q (w 0x2b242a98af7027a 0x5b47ba80c7166a 0xdf40cc83d7127e 0x1cb41b9866d1df2) (w 0x2d44cf86fd006a 0x297c05089810796 0x312c4c0421797e2 0x85c4dd80e90142)))) (q (q (q (w 0x260410b89bb1b82 0xb441df40e98142 0x195c5f584cd03ba 0x11245208a5914fa) (w 0x3a441b8aff09fe 0xd4396866d14ba 0xf2c05a899f0dfa 0x297c050898106e6)) (q (w 0x385417340359426 0x297c1b480cb0143 0xd6564803513aa 0x2e5c05ac1811325) (w 0x31cc4ec841081d3 0x85e1bd8cfe83bb 0x1dda16fc0db1ccd 0x231a1dfc70b0612))) (q (q (w 0x2ff455d417f82fe 0x24fc0af89d4879f 0xd439f834f175a 0x2bfc01c44099302) (w 0x1104378883717fe 0x243c4dd847b057e 0x10243748a2713e6 0x9fc01a83cf133e)) (q (w 0x1ba4726447b9302 0x11ea266c03512c2 0x25840af89d50f5a 0x8ee29a823a88f7) (w 0x22cc5578ad708d6 0x27cc48784cd117a 0x10244c08035144e 0x10261e7899f12c2)))))) (q (q (q (q (q (w 0x10244ea83191e61 0x2c62204c47b127e 0x6444e4446b86a2 0x382223dca3907d2) (w 0x2fc420444cd8322 0x14cc7c4440997fa 0x1d1c08689030046 0x2d5c56b85b70b72)) (q (w 0x1c6454c88b30d9e 0x176a011c5f10dd2 0x2d9424f453f8cd2 0x268a22bc457081e) (w 0x1c7454c4559839e 0x3b7c0bf82da8b67 0x178c2da417f8f12 0x6a216dc71d0df2))) (q (q (w 0xb2c18681d51d46 0x5260a48aea8353 0x2e6a2dcc2d71e35 0x1c3c4df45bf81ae) (w 0x2d9a309c2d3076a 0x9220abc15902ae 0xd94567415986ca 0x23c12042a18542)) (q (w 0x4fe09f806c8483 0xb2c6e882a315a5 0x74407587e48de3 0xa5403b40eb950e) (w 0x1e2423d42958546 0x1c4e154831908f7 0x1e762f781c31551 0x1f4c3dbc3410881)))) (q (q (q (w 0x22f41938aaf127e 0x243c37485fd1cba 0x258401a8a2713e6 0x2fc434b8ef91592) (w 0x32ba12dcac904b6 0xd041c185eb0fce 0xd945fe80a08bd7 0x96c4ea80a18812)) (q (w 0x30d45168a4c84b7 0x22c456583cf133e 0x284c52c8bf112c2 0x1bbc7228ac917fa) (w 0x2fc44b08a59006a 0x29745708408879f 0xf3e1e7825b84b6 0x1d0a10cc3530431))) (q (q (w 0x1c8c6948bcb197a 0x149c1d883591376 0x1bbc5f889610812 0x2b5c60b88bd155e) (w 0xd412d8a591166 0x10241128d790676 0x1f9618780928fa7 0x397453e8b91133d)) (q (w 0x27d45fe8a590dde 0x96e01a8bf104b6 0x312c4cf81251375 0x289c4f9890f1e32) (w 0x2ff41e78409006a 0x2844ea825b0fa6 0x2861c98862806b 0xbd212dce83148d))))) (q (q (q (q (w 0x20c21e7c5d51b9a 0x3a204c0150026 0x1e4401a400f851a 0x63e0c780348f23) (w 0xd23c5c78b0069 0x1e3401a47838f06 0x151e2a380348f1b 0xd23c9c7930069)) (q (w 0x62c01a454d8a9a 0x15262a480348317 0xd23c3c7870069 0x151401a454b8a96) (w 0x128625080348a8b 0xd22c7c58f0069 0x15b401a456f8ade 0x15ce2b980348adb))) (q (q (w 0xd22cac5950069 0x163401a45718ae2 0x16462c880348b1b 0xd22c9c5930069) (w 0x128c01a44a7894e 0x16662cc80348947 0xd22cbc5970069 0x14e401a4195832a)) (q (w 0x14ee29d80348a73 0xd229ec53d0069 0x61401a456b8ad6 0x60e0c18034830b) (w 0xd20cbc1970069 0x169401a41938326 0x166e2cd80348b4b 0xd22cfc59f0069)))) (q (q (q (w 0x168c01a45a18b42 0x15e62bf8578806b 0x1e6a254c57f0951 0x15fc2ab45a38afe) (w 0x15fe2bf87948aaf 0x9aa3cac5471729 0xc44006426b8f12 0x1e6e38187a8801b)) (q (w 0x133232cc7030cb1 0x56c0ab44cd863a 0xd562a9835482af 0x3a23d4c33f1795) (w 0xe940bf40e98626 0x4fe18e813e82ff 0x1702075c31d01d5 0x1bbc60145c1888a))) (q (q (w 0x4a638181288fa7 0x54210dc2790435 0x1ca412b41518e52 0x16d638e85b484af) (w 0x218209dc7230275 0x189c01147eb8e06 0x20561a68b0e8047 0x1af240bc341102d)) (q (w 0x216603b89930d0e 0x1022430c5470eb5 0x167c28a872f1846 0x14561b48ce70b4a) (w 0x1022431c56f0ee9 0x2bfc5e648938a76 0x36e435086c31142 0x121423f86f70bf6))))))) (q (q (q (q (w 0x170c519861b0906 0x17c6b58a0b154e 0x16c0308433086e 0x151c53146a18872) (w 0x287c28082ef096e 0x17c02d84ff09f2 0x10e421b843300c2 0x6542a38514915f)) (q (w 0x287a28ac4ff143e 0x282c17384ff0196 0x22dc16788ae916f 0x3c4c46b48af9416) (w 0x27344d983830ed6 0x1214457836906ba 0x17dc37586f70906 0x287a350c6a11416))) (q (q (w 0x29ba45bca0b09fe 0x13e451148c78616 0xb2c0ea8c011207 0x303c177490f861e) (w 0x2564428837b09f2 0x265c165830f121e 0x34d44538aaf0882 0x18402f805b0bf6)) (q (w 0xa1c21c84370866 0x27341b989790676 0x22bc1ae89b306d2 0x15bc17748a79416) (w 0x1dd428084f9115f 0x229c51987810612 0x1a8451d872d0e16 0x18402f805b1416)))) (q (q (q (w 0x1a8621c84370866 0x1dd2453c9031415 0x192435689750dba 0x282a487c5470b36) (w 0x152c3af493f8a02 0x1e4428a8a0a92c3 0x151c5e84515927e 0x47450f8975896e)) (q (w 0x14544e6893f114e 0x2df42a388b692f3 0x1de43ba8271130a 0x1cb438687830ade) (w 0x229c34b89791476 0x224a350c6a1127e 0x22da449c93f0a96 0x36424bcc8a71c26))) (w 0x28ec4c0c70d0ade 0x25e42a3889300ba 0x229c3508a331a56 0x145628a89cd127e))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,7010605022307299934310),(5,14499438098204019703812),(6,9445602263833748250784),(7,111225344864158032148832297),(8,75565907353110007013286051),(9,128657491853459),(10,128657491853475),(11,1080967277011288176),(13,10920940892388331929605),(16,125358553686081),(17,2535593388461611150474803902119965),(18,10872832007),(20,170428463505415),(23,14295769276),(24,140200686084250),(25,14765695172),(26,1153043564357484640),(28,62480003658384018352044946061995204614),(29,1062952328209211555),(30,1188989885118226436),(32,11275468937),(38,11274985512),(43,66498447197157976588894356),(46,14228119617),(49,14942214005766452543494),(50,1144050109400924263),(52,1144019321196298385),(53,140754468831419),(54,6789226074625289551974),(55,1630311),(57,959372836119847069),(58,9298154428528259113116),(59,11678236816),(65,13577312604388730216457),(70,1148557009375559900),(72,9445818459156185981073),(73,968375087236792468),(79,7674638261117061832844),(80,124830667245318957118742583),(84,127242468005662085500534803),(89,111225344864159679268397065),(90,132504104607905),(93,10884146518071693852718),(94,14020088505351476314141),(97,11611119763),(106,1252047977422446610),(112,999917328065290387),(113,64986884076261718724296848),(114,963870386419851410),(116,9445818439364976763041),(117,869295345208991905),(119,9445881521099398430792),(121,96768366002325),(124,12282126472),(131,234973840395912376422046390803157348393671558875545618),(134,14020088508100255383581),(136,8080529691580627828893),(137,1139527265299963988),(138,995415926790119594),(141,11806425149670295044137),(142,69826572361793),(146,7646777936416987484418694655172614),(147,1153060609002873019),(148,15237582624162864029737),(151,2576175538527270028807231007809581),(153,131957435752551),(154,121506639339669),(156,1825629815405912092242252031639556),(157,309520072654889869058316320794),(159,869295345208991846),(162,1153060609606910145),(163,792376530320781445275872280607),(164,4237653425576075176235278332209521222257926150),(166,103366442319900),(168,945881095376874730880709836831),(171,6936818046012461686943),(172,1062955626744094860),(174,828743703685767229),(175,1581213),(181,103365435686940),(188,38387564191824435309150253),(191,77078097883990500673282220),(193,10805829728),(194,106113677910112),(197,10805813344),(198,9445818439364909662365),(199,106113677893728),(201,10805715040),(202,12953329760),(203,106113677795424),(204,11806208973589176516637),(206,102816082632867),(209,11437841578103627202582),(211,1126035160867070115),(212,1107986125258301542),(214,89464347821974261319671843),(215,107598678076773038303813667),(218,139100503294125),(223,77077913394031765575016605),(227,77075810226508335158730918),(228,10847144912193109418018),(229,1720513604644421711),(231,92919941062758),(233,152464114477134587713085217838070407348240),(234,100616656707686),(235,100616522457190),(236,100617059360870),(237,819750800968704162),(238,631418638971776211596485214310),(239,619041354936859388411511070823),(240,139099562901562),(249,761200156985180308),(252,138003474981012),(253,828762948092846216),(254,15301640277),(260,29017097570010325697396745),(262,10872856648),(264,9224480051020600803506),(267,14429904959),(268,1153027620029792429),(269,2150128556280058127595566771978246),(271,12617924755),(275,1711436583985127484),(276,34438026284093937199566005752997401879509739896838),(278,13873086518713320898661),(280,1139548159443697773),(284,309521885896220999688992956457),(285,14020088488307905110045),(286,59380540940324),(288,4888526236156368524870305807868049),(293,2743242137651021421796314938590970229519884324),(295,1148518522105962659),(299,945881095376874730880709836847),(300,589386341418315082868859843807320327069724),(301,8855392024066247000113),(307,100067035119783),(309,1148550411030372527),(314,11806479192865353621549),(315,111225344864159682825412653),(318,824256599686299750),(320,742796666782169733297973993489),(328,855784546461098086),(329,131403183644839),(330,97318390276254),(332,132503030833310),(334,25234210844),(335,100616992120976),(336,1153027620231028905),(342,9445602263833748250781),(348,72542633555360055442088102),(349,124828453883730841331204163),(352,2760973),(354,14020088492707092594733),(355,1022575349041176426090307477523),(356,14757656497436265562130),(365,4686036001307274739757),(367,6789226070226639249552),(369,103366375317652),(375,529870376669163829950157144080),(379,71335036063469213077577868),(383,855785096552431766),(385,16980287675),(386,122606016749714),(387,1053962173263609884),(388,140203907735654),(403,62642404889800861115996586984819892230),(404,1139539363417989148),(405,886458763938104537794700689430),(406,77380661420849022000414822),(407,37783433399998032256999484),(410,124826276812123779050692649),(426,76473007658781140608852116),(431,131952670539881),(433,140204577882170),(437,77380144655277889911455904),(443,77380587633854030900600916),(455,11437512782895236112425),(458,1693418338862899301),(459,19084583902737279529970280242140964969524614827044103013236780),(460,111225787599528249327460393),(461,118479416146543790589607942),(462,2555776747748960717202868393869318),(464,106115691405456),(465,138001259675772),(472,11806208974137992650769),(479,9445881521099398168678),(480,12550856877),(481,9224227824150619988131),(483,631425893449058127400869429306),(486,34712057841090989194239576728753608228472872894470),(487,2393596711475411548228010010525718),(490,10920981453922304860198),(498,9482495749231985631398),(505,10872832067),(508,124830888606245643549696050),(510,13221773458),(511,13355991186),(512,14161297554),(514,2150185509078721673959301611405318),(515,309521886228262385869476298788),(516,128657491853391),(518,14295720105),(519,11953868503918762827780),(520,1053968221517553861),(521,14228750533),(522,15302492357),(523,1153060609606852781),(526,179226167279687),(527,1753287),(528,135255903748198),(535,436890949927436297),(538,1753173),(541,633901773896685379813031510194),(542,126941380519149862096740397),(543,14942340130748496445506),(544,11806208974139200823344),(545,13758644370),(548,206715770150967),(549,16980041885),(550,14698168466),(551,15771910290),(553,9335106463470901100640),(555,29017319088586640263872516),(556,11419297443524188061566143629547022389522431483932),(559,16980074680),(560,7221280614359363798183568682098724),(562,122060220809399),(563,131955422699664),(565,1153027620029792432),(569,15302434957),(571,13208400238713586335751),(572,125908310073485),(573,9408924951217557668016),(574,11806208973589176516653),(576,11806425149670093676589),(579,9298212976966775767068),(580,1139540462862295213),(581,9335119972063175688236),(582,1393957206962805633503071737700582262156181510),(584,4259615215970149929739173861203024712002945030),(586,1148524020469555370),(590,12953510036),(591,12396644407632368042000),(592,132505178579040),(593,114912723607648),(594,9445818464105129156753),(595,132505178087520),(596,114912656490593),(597,131955422757008),(599,7584161871),(600,125358553464905),(601,1022575349041176426090508730387),(602,139102919499924),(608,9224371956933029175443),(610,9408681751889541742758),(613,1711489362824757299),(614,106114214690961),(626,14794640053176776130566),(628,122060220711062),(630,135254360244371),(631,7084410014100092207265),(644,12986944727088527310875),(650,2072655),(651,1139541012483276900),(658,38388006981262587229356077),(659,14020088509750462349341),(660,117110941868189),(667,2150173130585465956269840052797468),(668,121510733455456),(669,139103053766752),(670,121510732996704),(671,1107994371125272678),(672,11806353092076256993309),(674,121510330736736),(675,139103053717600),(676,121510330343520),(677,139103053652064),(678,139103053258848),(680,8154280603887161753628),(683,8154442781860312612961),(684,1148550407473356902),(685,14020088509751938736173),(688,14093884482798926438459),(689,16980074644),(690,1139513522277130294),(691,12913153249393756520478),(692,12913288357382577635358),(693,122610245099616),(694,140202699612256),(695,140202699579488),(696,122609976205408),(697,140202699120736),(700,1004422578033639521),(701,94904034426425971558465565),(702,1144036915530088606),(703,1157564759124344929),(704,11946663997),(708,16845906077),(710,122610379268192),(711,141302211256416),(712,122610378874976),(713,122609573568608),(714,141302210764896),(715,141302076940384),(716,121510061940832),(717,1153043565163184224),(718,15301681255),(719,1153043565162791008),(720,9445732885816805687392),(721,1157564758318645345),(722,1153042464845856864),(729,4686036009554082070588),(730,38388006990264841097674797),(732,1107986675685179539),(733,13134568226422339960868),(735,1148520721666203795),(736,1085496168426414285),(741,206716709871720),(743,1126020867551830118),(747,135255903486054),(748,130855172620390),(749,1108016363505762406),(750,108863933407334),(751,1080995317913337959),(752,38388006967746293205008432),(754,1126035161605693618),(755,38387674926352966432956457),(757,314474553190503115132842237993),(761,107599010140682713744089156),(762,15532680989749402771497),(767,111225344864155832655675433),(772,1148557008100139191),(773,125358621139092),(774,1333122667527872519),(777,77380661375781136265306215),(778,5192928282312656515829352942198953),(779,1139541012482949164),(782,12482945082),(785,107598678072269438676475945),(788,2535588436701454072000250395361312),(794,9224425999028509573298),(796,2271899778577775274351287710793772),(797,125358621261972),(802,8744788135112649056320),(805,9445818459157528420528),(812,1720444884026351671),(815,1135039063399366701),(819,2353017036685331531935163225579561),(822,9408979025752724308141),(828,13503521126143666995246),(829,311994743918519630106273644550),(830,13503584176538450182190),(831,132507192090726),(834,100067035111527),(835,132507191599206),(837,140203773485158),(838,837755300987019325),(839,140203772993638),(840,16577388646),(841,1144046262788374702),(842,77380624486822979906961511),(844,9334876745793702002716),(847,4612235519711582675004),(864,14020088511400132485149),(870,16107044949),(872,16577650790),(876,127243944051482240049889330),(888,1148519072331571369),(895,4685981958109330333737),(896,421964591918609231565097876458729044574212),(898,124826092412252981700476978),(901,17114783846),(904,140203907399782),(905,1148550409084174509),(907,11275149415),(914,15302566072),(915,65804493416522795924760078086547456060),(925,1130529414847176891),(931,1711436585126035516),(933,135254628802747),(934,954865936950263836),(936,141304224587965),(945,108203546882503969046519846),(949,1720444884026638398),(950,37783211944467164268257309),(952,9408969999308190834838),(957,1153061708313116862),(958,140200551833744),(961,141304359002208),(963,141304358903904),(965,141304358510688),(966,141304224686176),(968,141304224292960),(969,141303418986592),(970,1139532208202743836),(972,314474552747727231760134938660),(973,1720444882952609847),(974,4686036001304456126505),(975,103366442328148),(976,14647012050793696116740),(977,1107991623957405862),(978,116560246227028),(979,38388006913682203868504096),(980,1441187618846138397),(981,15089787958356128956422),(982,12550643860),(983,117110606282909),(984,3481897),(985,3547421),(986,140203504746598),(987,11806479192865622122544),(989,3252489),(990,3350793),(991,23576857594766550171230217),(992,3350797),(993,34714232176001168765553697312221402214083231719430),(994,14462598659850004201478),(995,14610172612439680614406),(996,1153060607593251003),(997,8855464092652247294036),(998,12617851028),(999,3481959),(1000,3481969),(1001,1032479775680835256241600561188),(1003,38388006981253791136276509),(1005,120960977641620),(1006,3350807),(1007,7859159753296157311004),(1008,3350811),(1009,3416349),(1010,118209782366356),(1011,7646782895129870203403650676015164),(1013,124829523920987902293008439),(1014,3219749),(1015,3252517),(1016,3350821),(1017,1126018118638256230),(1018,3252519),(1019,9298118383236686299260),(1020,1026941675614929037),(1023,3449129),(1024,3088681),(1025,3547433),(1026,13134604257418583777347),(1028,3416365),(1030,3481901),(1031,3547437),(1032,9445818464107209531561),(1033,1148555358363099314),(1034,4237577169922017671576379435372664461132537862),(1035,1393957206796652134026632559982685363604946950),(1036,9445881521099197046974),(1037,3416379),(1038,1108007568553976006),(1040,3449143),(1042,3547447),(1043,3383611),(1044,3219781),(1046,71946939985828455861025151938879479814),(1047,12953542840),(1048,10872832079),(1054,176479536054376),(1055,14499618272979467206722),(1056,3252551),(1057,3252549),(1058,3318085),(1060,1148547663123529830),(1062,277332120402588647808542720046),(1063,14610298737421724516418),(1064,11806208975238712369193),(1065,3318111),(1066,15053020595190753755202),(1067,10872832072),(1068,77380144722834631154597990),(1071,9408924974857393143910),(1072,9445872513898264363104),(1073,77380661420849021799030880),(1074,37783433377474536360345636),(1077,869295345343004774),(1078,92369849565224),(1079,9445881521099397914726),(1082,3514721),(1083,139650594701438),(1086,3088741),(1087,3449189),(1088,3121509),(1090,131955422757001),(1091,15532721522146049073188),(1092,125355198398564),(1094,89070912028700),(1095,864795044853841948),(1098,4686036004056255012893),(1099,117658617004118),(1101,1108005918950777010),(1105,116559105376340),(1106,1148557009375182950),(1107,1753167),(1108,16912449621),(1109,14295687325),(1110,138549337931900),(1111,42373665605458113640286044282482311184),(1114,13909417055807807012926),(1115,1736783),(1119,527419282005045557404830629916),(1120,519972560624373217060128007931353023217730),(1122,886400735498763035597200613417),(1123,9445881521096176926903),(1128,16980074679),(1129,1053962173263904832),(1132,107602810525747365972279332),(1135,881448370989410184924271812644),(1137,1108018015256232038),(1139,990909026882715794),(1141,9076883580981200863334),(1143,842268249416818790),(1145,1053962173800874068),(1146,114856365353375246322589756),(1147,7646777941254092904599440924835876),(1148,990909029164671124),(1149,138003005153428),(1151,1085496715363328102),(1152,11437445232199628939305),(1153,14361944137),(1154,1153061708111528038),(1156,72844569857852184036704358),(1158,100617327812710),(1159,5192928284428645720630662182641760),(1160,9408668240540567994470),(1162,7047274537),(1163,999899729503109192),(1164,7010591510958326489190),(1166,8744783632613942902932),(1168,130854166012006),(1170,1108016361559580774),(1177,1148520721598988442),(1179,1108014715043799218),(1180,1108008118578200754),(1183,794703),(1185,1108018015256494182),(1189,8412580083309285474341),(1194,122060220809366),(1197,2535603292889062664218526616256572),(1200,9445872506201146097760),(1202,130856313471078),(1210,139102651064416),(1213,9445872508948716953684),(1216,9445881516151193395296),(1218,1080995318114664551),(1225,132504104607902),(1228,12617851037),(1233,140203907137638),(1239,102265454215226),(1242,9076653868811560493200),(1252,140200686117008),(1255,140200551866512),(1260,1148547111690059878),(1265,106115691372688),(1266,106114751766686),(1267,5132036482219309250750152371396672),(1268,1148553156655128678),(1270,1139499775965519937),(1276,85838345315541998721253396),(1277,140754468700347),(1278,959355790870675484),(1280,1396185707433091110),(1282,8855234388183685071007),(1284,837764099160416317),(1286,9445818439364976763040),(1291,1071965574308061286),(1296,132503030800542),(1298,1148553710773592235),(1300,9445881489759491432608),(1303,819752450236145826),(1304,77378373727311667429384349),(1306,940942028866989159237881798692),(1308,9408924951217557668000),(1310,1067479020399337635),(1314,122607426191521),(1320,131403519107230),(1325,1745080),(1329,120960574963874),(1333,106114751733918),(1334,77380661420846271476195472),(1339,16577429688),(1340,1753185),(1344,108203030288100962167349295),(1345,12617924777),(1346,886458763938104537795170590761),(1347,12953436321),(1348,55617339989819574940057736),(1349,2535603292888877971567018068181004),(1350,106115221569709),(1351,3121529),(1352,124825944698659113875685407),(1353,2271823009066154195719340926566406),(1354,132507192041649),(1355,209464884887656),(1356,4612235522460361752636),(1357,864796144299327633),(1358,1876077),(1359,14020088509751603200059),(1360,2150158270771006118228631549427716),(1361,1532061),(1362,17247936584),(1363,16980517093),(1365,14295695538),(1366,16980598910),(1367,3547457),(1368,6789226060330094608456),(1369,25942680003081725013854013281011702741382419578886),(1370,257511175429753319072771342344),(1371,3088705),(1372,1697892797807820832),(1373,1499284),(1374,7261870194180952373631782448717862),(1375,1745079),(1376,3383607),(1377,2629943),(1378,314474552895139031122719350822),(1379,1876180),(1381,3383655),(1382,287235338559208272290812108841),(1384,14765695123),(1385,101166882300049),(1386,123315045777652445849600045),(1387,3416445),(1388,1135037413527871660),(1389,1715907196317302816),(1390,140204713017537),(1391,38388006967746842961027101),(1392,16175112365),(1393,14020088513048594620445),(1394,1080994217999425708),(1395,35667481097691519665963040),(1396,111225344855152482161369129),(1397,206716575596648),(1398,14295728297),(1399,108203177889075699699343401),(1400,531481387657101348),(1401,13134644792563807584292),(1402,139104731414715),(1404,14094316844858177667182),(1405,3088743),(1406,14295728306),(1407,3449209),(1408,1540279),(1409,1139545958205816994),(1410,3383679),(1411,14161477780),(1412,120960574750868),(1413,11806353092075317469213),(1414,117110606332051),(1416,2535603292889062664220725840674864),(1417,1108003720128938134),(1418,16912392264),(1419,309520072655024979795983597600),(1420,9445602263834016809136),(1421,1139531116543770772),(1422,105565734117440),(1423,18611443541021799205431631442608496683),(1424,15772459181),(1425,11843341154166113714198),(1426,117112082432069),(1427,124829523920987906051104823),(1428,2150158270771006118235229424582662),(1429,139102516682930),(1430,12617973923),(1431,1153060608667033787),(1432,67798335410201983491780092094249926701),(1434,12617801876),(1435,12415664168),(1436,9445818464107209695401),(1437,1157564200911634496),(1438,1067474072261730452),(1439,1693418338862899303),(1440,25233776741),(1441,1153060609002873025),(1442,113945944534679554886213691),(1443,9445872513899338105005),(1444,12953550995),(1445,12617973907),(1446,1148539965200285846),(1447,1085484070039486548),(1448,139101174431922),(1449,1135009364772757533),(1450,1126004372998037658),(1451,3416421),(1452,4237311748179910415010745120905241682000461830),(1453,1724943536254492775),(1454,117107921231941),(1455,9445881521099196866743),(1456,855785096552431775),(1457,9076626847213192241302),(1460,14020088509750529458235),(1461,35667591791666760671166496),(1462,76473192162263870943240276),(1463,14020097521898190503981),(1464,1697892797673504800),(1465,1053962173263855674),(1466,14295646377),(1467,11843273600171703156777),(1468,117109599527069),(1469,77378373727311667630702736),(1471,14020088508101597437981),(1472,1153060609606656197),(1473,1085468676877262984),(1474,9445872508950126370985),(1475,16980418733),(1476,139100167708820),(1477,1148536116775272598),(1478,117660629770304),(1479,314474553190480612527532630071),(1480,14429905044),(1481,9445872513898264404125),(1484,18777495598732707710884511605890203654),(1485,1148520721666203798),(1486,4361245471976712211351414044901436),(1487,120960709206164),(1488,139102651064477),(1489,14295728311),(1490,9371810715761507786807),(1491,68915856110023666653724709),(1492,633902378359595188228338483302),(1493,864786247083860032),(1495,9445872497403911159852),(1496,9224444023324234211503),(1498,1711436584052031539),(1499,9261333003472972980372),(1500,1396185707433091094),(1501,9482765981148183789652),(1502,1153060609002799277),(1503,94905362591999278646181930),(1504,619035913036677177452637946002),(1505,5192928283521803696370665728991378),(1506,14020097521899197530172),(1507,1603340847884836900),(1508,10469777436),(1510,206716709797992),(1511,10469679132),(1512,14765695186),(1513,1153061708312830135),(1514,9076667379610442604688),(1515,14362574876),(1516,85769491128348),(1517,828755250907365521),(1518,11806488200064943972400),(1519,16106987561),(1520,828762948562657382),(1521,9335137998565373460582),(1522,4612235516962467708969),(1523,973047167450103448657668915204),(1524,1153027620230996113),(1526,89464311135655545251635236),(1527,626473226376195468948147683476),(1529,64684320570954235660877969),(1530,9335119974268372779052),(1531,1396215947962236935),(1532,120960574783636),(1533,37783211994006760169332784),(1535,11437445230550093021225),(1536,968375087236792486),(1538,128655344099495),(1539,16980418765),(1540,128657491853384),(1541,8117436690524915531916),(1542,176479200387127),(1544,11437445230550092947478),(1545,118211594469559),(1546,8707858611021116997805),(1547,1711436585059000380),(1548,767606849055217928368432660498),(1549,17047142519),(1550,114852638899398225428971549),(1551,257522660409556646080314417160),(1552,123616244075262640916799494),(1553,1153060606855192764),(1554,17046683733),(1555,139105066270805),(1556,34155880939182578578333737),(1557,117110606332082),(1559,16846127317),(1560,13208440776058035019846),(1561,14020088513050473963580),(1563,2535588436701712380475322606780464),(1564,2535603292889062655211325952065584),(1565,103916398542876),(1566,309517654655852345188011106340),(1567,1148557007496159389),(1568,14295793848),(1569,14020088509751603241019),(1570,14161510548),(1571,116560850518100),(1573,12550774932),(1574,106114483298452),(1576,14020088509750864994333),(1577,11611218077),(1578,9445872513899807908013),(1582,12953551011),(1583,14093884498194169839678),(1585,139100570362019),(1586,9335106469518751998149),(1588,1693418338862899241),(1590,111225344855152483302449200),(1591,1053962173935091798),(1594,11437841569857289994281),(1595,14429905075),(1596,1108007019066613958),(1597,74355948497810652570968233),(1599,11437841605045889982514),(1600,135254830145683),(1601,7971754542700766831703168538165252),(1602,9445602263833278488736),(1603,77380661380310575825158317),(1604,9298154428528259072029),(1605,137455463973027),(1606,1126035160867332242),(1607,140202162528439),(1608,14362787959),(1609,8154447273364238590130),(1610,1126035161202704531),(1611,14020097521899197399100),(1612,128658230165717),(1614,132506520682669),(1616,237708063293524588113074192390),(1617,92366023991336),(1620,38388007008285837147045980),(1621,38388006945207401595723824),(1622,4686036008454570442844),(1624,122060220711095),(1626,1053963823134769180),(1627,3137913),(1629,1693485409206435881),(1631,139099832082580),(1634,13208364209366676987945),(1635,77077913200372033326022816),(1636,1693422187287814185),(1637,572025879401398364),(1638,911162256478245238453284905005),(1639,1053962173263740972),(1640,121198982731834944844447750),(1641,9371792767340340551806),(1642,138550478782588),(1643,2875675),(1645,77380587498735047969079340),(1646,1697925786243924028),(1647,117110941909170),(1648,139104060407995),(1649,14363033684),(1650,1139543211641413805),(1651,1153060609606779073),(1652,1148557009979408577),(1653,108203214751036998446268454),(1654,117110606160029),(1655,14093884496544566927422),(1656,33615953909756450349072306871418365109981552033798),(1658,14093884491596093177915),(1659,8412679162495584509989),(1660,1053962173263822902),(1662,881448370804924729788666847273),(1663,14429962423),(1664,1080992568060772464),(1665,9445881521099733713007),(1666,1139539913710731452),(1667,15301746793),(1668,12953551031),(1669,16980123831),(1670,37782658398018768581427229),(1671,126035128849273409461657641),(1672,111225344855148633400934441),(1673,16107995241),(1674,14093884491596093202491),(1675,1053962173263708200),(1676,15369535597),(1677,12617678995),(1678,524924964663991499747918053421),(1679,14093884494345543311407),(1680,14093884494344469569567),(1682,14093884496544901898271),(1684,11806208974139200757801),(1687,122060220711091),(1688,855786196063404090),(1689,139100904849436),(1690,1657386792259280944),(1692,1157564200911765600),(1693,1139541013222342768),(1694,1148557009375428796),(1695,139100905013276),(1696,124828306039557326075617339),(1697,11806488200064876781609),(1698,77380661380307278229913777),(1699,864785694038827049),(1700,9335119940178143903772),(1702,89070979162196),(1703,139104396026052),(1704,1148553160681996466),(1705,1139548708125802560),(1706,9445872513900143747292),(1707,206715971502179),(1709,116555279663145),(1710,954825249919762513),(1711,1135035763589218428),(1712,140200686051494),(1713,16912900220),(1715,11275214953),(1716,1697892797807820848),(1719,116560850395220),(1721,11806425149670160572433),(1722,106115556016156),(1723,9482653343878499565664),(1726,131953409015920),(1727,139649990410366),(1731,1466426),(1734,11806488200064943906857),(1735,386269332112014665571836854288),(1736,9445881518900375281886),(1737,103366442369096),(1738,1711436583582261277),(1739,10920972448372451778596),(1744,15301681193),(1745,137455464046739),(1747,2535603292889062637183731960750121),(1749,107599010100150317097525289),(1750,9445818439364708245664),(1752,309521885896220999688657412137),(1753,1507475),(1754,89464348038150891925479432),(1755,2576175539736601717350269737992240),(1757,869298644414054428),(1760,14295720109),(1761,35063018196911195072864297),(1763,118211795796151),(1765,1026941675615437004),(1767,120960574963869),(1768,1148518522240180368),(1772,12550865069),(1774,1153054011731837073),(1775,11806353092076257116191),(1776,11806353092076122857503),(1777,1135009372893569078),(1778,139100771770537),(1779,77380587467207651419963436),(1780,117660227018810),(1781,12483207226),(1782,120960574709908),(1783,120960574627988),(1785,7464758664006427647793953608433680),(1788,125358621474964),(1789,15302582485),(1790,15302287460),(1791,1126035161202991282),(1792,1144036915530088609),(1794,103912170799148),(1795,1153060607526346940),(1797,106389051217826614904102941),(1799,886458768070675113715790438441),(1801,14765711573),(1805,11806479192865823391789),(1806,12953510061),(1808,309521886228262383120697229360),(1809,14020088509751939129404),(1811,990909030103941189),(1812,21103644591356310488466182758950109190),(1813,7708197100478817945883887130083396),(1814,107598936367221066481573956),(1815,11806353092076122742801),(1816,3568263527607189239452275158109090302256349190),(1817,65804493416524609682464924346641563708),(1819,14020088509750865256508),(1820,101166882299943),(1821,10920981424784978264072),(1822,562187348275498763073344709732034985476134),(1823,1153060609002528941),(1824,1053962173263798330),(1825,14020088509751536091181),(1826,206715971493929),(1828,9408668240540568248489),(1829,1053967671761666148),(1831,11806425149670160785455),(1833,15495773988054524100656),(1835,572025879401398332),(1836,77380661420846272818454711),(1837,11543420972),(1838,206715971502135),(1839,1085497817693896828),(1840,777463219196379063835288641562),(1841,101166412513425),(1842,7859015605665978097692),(1846,1333157856262234119),(1848,12349448349),(1849,1878069769794969629),(1850,125358553669749),(1851,65139919988403118505392991128179048454),(1852,13134644792563942072356),(1853,9408965512754818982063),(1854,1067448780742549666),(1855,77378373745328265700499632),(1858,14020097521898190544941),(1859,1466422),(1860,869295895367360566),(1861,139100973129882),(1864,963873686699524182),(1865,14093884496543895527471),(1867,4320673225129173158221870147584060),(1868,105565129949248),(1869,7084252354570109820987),(1871,11806353092076055748637),(1873,9076626847213796245663),(1877,9445872506201146138781),(1878,13503584176538651508782),(1879,9445872513899741094076),(1880,101166345273492),(1882,15302566098),(1883,16175161573),(1884,139648849584254),(1885,124826276812127627341389865),(1886,9076667383459068919958),(1887,139101174309027),(1888,89464348038147043567673352),(1890,1153061708313092311),(1891,14020088505352818630716),(1892,14020088501504527933500),(1893,9371972910221762240575),(1894,41543243233435992865833255967204278317),(1895,14295720093),(1896,12214607926),(1898,12617998484),(1901,309521885785355860172880551948),(1902,1153054011731583152),(1904,9408947495604309090479),(1906,12214509622),(1909,17046683745),(1910,9445872513900143747284),(1911,1711436585864364092),(1912,1153060609606656188),(1913,107599010140684363212816420),(1914,14295728312),(1917,38388006981253791136333853),(1918,463926292661215268),(1920,1396170314471628838),(1921,12550774941),(1922,1026937274548166740),(1924,15975348768584749072392),(1927,1135025317758337108),(1928,106115489931427),(1930,4612235516962535170108),(1931,16912449633),(1932,12617965716),(1936,138550679871542),(1939,12953542825),(1940,1711437685778513980),(1941,11806208974138261184544),(1942,4237577169921246848400250581401117624841248774),(1943,115762506486913437879214140),(1946,11806479210458210877469),(1948,1144031411796656172),(1950,16913301621),(1951,117658617028694),(1952,12282306708),(1953,14295687337),(1954,53171067135856878937267547814341345286),(1956,14462814868921438257198),(1958,16912392289),(1959,9335106465116342353948),(1960,11806208965891655467037),(1961,29017208250474767954706438),(1962,13134644787066249257001),(1963,8855504637150434468012),(1966,14227873876),(1967,1736801),(1969,14094316880042885333110),(1971,15302557813),(1972,6936795508219356651583),(1973,9335178522163913654445),(1974,12550865044),(1976,837769594772398143),(1981,940906971162013054702344380481),(1982,76473450488741795449864232),(1983,16980041901),(1984,11806479192865823367209),(1985,13909137799641601253417),(1987,1053962173733765266),(1989,626454486254937346588199591964),(1990,12885696576),(1992,11806208975237772812317),(1994,1026913630484267036),(1995,93696104951668803683893295),(1996,6004246906456364983595830488465417),(1998,11437553339481406758953),(1999,2760969),(2000,76473450488741795987030100),(2001,9335178527111715979421),(2005,1693418338862800937),(2006,11275083816),(2007,886400735498763035597200678959),(2008,9445872508950931939516),(2010,109413689270439),(2013,49186790657690541945617043362850930692),(2014,107598678076772488548032553),(2016,138552827412565),(2017,13208400242012188368963),(2018,103366643753004),(2024,828762948562657443),(2028,10847144907794861588519),(2037,1139548708125507612)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478501 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26e2cf809b0b35 0x2b5c3bc8bb50345 0x22cc39a834d1582 0x39742048d8f1162) (w 0x151429c85490dfa 0x37c5cf89970a3e 0x18402f805b0196 0x1ba421c84370866)) (q (w 0x2d340678515146e 0x68e38684af096e 0x235c57f84af1799 0x28ec38e86f70eca) (w 0x1ba424184850346 0x22120d1c515146e 0x167c01a80fd0a8a 0x2762241c1950196))) (q (q (w 0x14e44188409059e 0x135c26980c50a8a 0x273418c84828d43 0x68e4538a330346) (w 0x120e25085450b35 0x20c606586dd1bf1 0x2562442c6011415 0x2bfc2e588850636)) (q (w 0x28dc37b81cb11ae 0x14e45e848938a2a 0x1c3448148a78972 0x28ec45384091b22) (w 0x282c0d184831126 0xc6c52d41a394b6 0x1bec4578a3a8813 0x18402f805b0dee)))) (q (q (q (w 0x224e21c84370866 0x28dc0e58cb70b95 0x240a457c515114f 0x224c4578a3b0ade) (w 0x68c20489590c02 0x65407b41a39416 0x145437b88a69127 0x5745838f2e914f)) (q (w 0x72c51b80cb0636 0x25620aec5150dee 0x2734453815d110a 0xa34204895882bb) (w 0x22e43e884af1a6a 0x28ec3c38a33139a 0x1ba438c81a302ba 0x28cc2578515146e))) (q (q (w 0x68c0ae8a3b0f0e 0x77625b81dc8397 0x7741a6895b1455 0xb2c45586a11b1e) (w 0x1bf41778997096e 0x72c36486f90df6 0x28ec3c38a33095e 0x121423f89cd02ba)) (q (w 0x10cc030805f00b6 0x68c3748439086e 0x22ba02dc515146e 0x28ec51986f7095e) (w 0x68c02d878b0f26 0x15cc3bd405b927e 0x166a030c3af00bf 0x16c45b415d8ade))))) (q (q (q (q (w 0x3b407382e480b7 0x29144c2877a81db 0xfa41f582af0536 0xc5c1b4878515ba) (w 0x72e2b784e68347 0x146c37341dd8e1a 0x144c49c42ef8a32 0x10de39b8a6c8867)) (q (w 0xfac1f883a913c9 0xbb42e943a99462 0x3a450642ed8dae 0x4c00a89ec81d3) (w 0xff42e3443991a6 0x1cc43978013002a 0x1c4502447f980e 0x1b6c3718bd4890b))) (q (q (w 0x144e0cb89e2895f 0x167a28ac79112c1 0x12842d24519832a 0x128e25185a48a37) (w 0xe722cdc05b1565 0x16c3e3439d80b6 0x1f1e02d884e8d43 0x1f12031c05b00c5)) (q (w 0x16c27247c580b6 0x1eae02d87aa89cb 0x20fa427c05b10a9 0x16c21f483f80b6) (w 0x14de02d8536887f 0x2ca231cc05b0c71 0x16c1cd485580b6 0x221602d8cf08737)))) (q (q (q (w 0xf32083c05b020d 0x16c71843cd80b6 0x22ae02d8e32914f 0x1012457c05b1ced) (w 0x16c650440580b6 0x240e02d8c20916f 0x3cb2380c05b0e01 0x16c7a2493980b6)) (q (w 0x1efe02d87be927f 0x2d624acc05b1525 0x16c104495b80b6 0x258602d8e288413) (w 0x74a10dc05b0435 0x16c55041d380b6 0x261602d8ad492f3 0x2052246c05b0919))) (q (q (w 0x16c3e1481580b6 0x8a602d82288f87 0xe5a40bc05b102d 0x16c5cc439780b6) (w 0x267e02d8cd0932f 0x49222cc05b08b1 0x16c01c412580b6 0x96602d82588073)) (q (w 0x20b2193c05b064d 0x16c598482d80b6 0x8e02d80229367 0x1c9a0a4c05b0291) (w 0x112c524405b80b6 0x13d414e8aeb1336 0x1efa393c6fb1172 0x7bc11a86a908ba)))))) (q (q (q (q (q (w 0x1c9c3d8880d0fa2 0x110469483d10702 0x1c9e2fe827f067a 0x13dc02482c1093d) (w 0x1ec00c845d09f2 0x1f4411a81ef0d52 0x20dc41c88090ffe 0x9fc19e8727106a)) (q (w 0x355c2de40198bfa 0x2bfc41a8b570dd6 0xa341ec4049906e 0x151429c8cf880f7) (w 0x116412e87c28583 0x2b5c3e88eef0d46 0x52c31788b31172 0x3642393c34b07b2))) (q (q (w 0x306c648856f0f0e 0x1cb467446f58dea 0x103c42187c68f7f 0x2f040388e7c8f8f) (w 0x3e8c009480d8232 0x3542421c47f1a0a 0x1c2c19649bb8e1a 0x65c15983ec865b)) (q (w 0x292c78285ca937f 0x275675b8c98939b 0x61442c49d98a72 0x1c6242cc793032e) (w 0x306c3748a1d0c02 0x32c18c80f693e3 0x27d60658b9093e7 0x13e427f8a571496)))) (q (q (q (w 0x27c64f88a05943a 0x23ca16fc06705bd 0x152c21c4a0b8a76 0x1e543ad4a138a76) (w 0x288e1a6874c943f 0x22f44be8aaf07a2 0x1bdc1468cc90a4a 0x33bc1484a278dd2)) (q (w 0x28ae38e88b1160a 0x1c64516c5fb141d 0x257437486f71456 0x6aa513c2d3144e) (w 0xc9405f88a3039a 0xc961698a831e82 0x1c743748b5b19dd 0x291c1928a269457))) (q (q (w 0x1f9c511897c864b 0x257466485251456 0x1ba437b89eb064a 0x181431c4325948e) (w 0x288435e4a2388c6 0x1df416b89b4944f 0xc540ff803f1146 0x1de20ffc70f049e)) (q (w 0x1da4dac70d0ade 0x1cdc479426984d2 0x1df43ba8d91094a 0x3142252c77b0e1e) (w 0x65c6d64a31952e 0xfa2519c7871392 0x27441548a3306ca 0x21c40b4a338f0e))))) (q (q (q (q (w 0x2abc5ff87b707a6 0x22c445e81251582 0xafc37e8aeb06fa 0x205e2b78ce28f6f) (w 0x321c35d865311e5 0x1a24135856d0b26 0xaa43c9818500ee 0x194c32088f28b27)) (q (w 0x28ee3c98034946f 0x264c7ce846b136d 0xc642b785711496 0x1bc507850109d2) (w 0x291618c8c469483 0xda45244a4d86a2 0x28c40df893a94b3 0x2b040678a40837f))) (q (q (w 0x297652689b69483 0x1be452082f5057e 0xd2520cac10386 0x12f403a4a5f894e) (w 0x139c2cf803506ce 0xc640ca856f1472 0x1d63868a0f0a02 0x2d0c52485cb1496)) (q (w 0x1bc2f78a411162 0x1c1405382f49473 0x1c7433a84050586 0x16dc2818ec51496) (w 0x1adc30d8a37035e 0x36ac334897d0552 0x2b045658b57198a 0x1be448388b11166)))) (q (q (q (w 0x1bac50781c30bde 0x29e51c8a430b4e 0x292405380751399 0x29e51c806f03c6) (w 0x23cc341863f0d6d 0x14ec4c9840580ee 0x167c06e84a1094e 0x28e60ca84e9006a)) (q (w 0x101625084a70809 0x169435f854b1f41 0x15c42b58993080a 0x283c28081951472) (w 0x4ba053c06f014e 0x1ba41ca42db85b6 0x29241b48d6e872b 0x266c0928e5c880b))) (q (q (w 0x27ac16682cb136e 0x23dc72e4a39920e 0x282a47bc6fd0dd6 0x1cb43c1875b1de2) (w 0x287e3c18a1e9483 0x1602530c78112f5 0x3c0c4be4581859a 0x2c45c48a4894db)) (q (w 0x5f44e8811f0682 0x1440a081430312 0x26dc22280c70676 0x3bc431f8a0a80a3) (w 0x291c5dd87590eb6 0x356c34e89588163 0x2bac692808704a6 0x2bfc3b383d307a2))))))) (q (q (q (q (q (q (w 0x233c4648b05155e 0x1bdc4e889071186 0x193c7d0411f8e3a 0x5f623f8d548283) (w 0xc12129caad082d 0x3c0c6258417815a 0x3bc432388f28d3b 0x283a505ca490eb2)) (q (w 0xc9c2244a6f8bee 0xe5443e88de94f7 0x23243a086c90d9e 0x282a43ec627110e) (w 0x282e1ac8a490e66 0x29f616683191519 0x29fe0c2819700ed 0x317c1c4830f1335))) (q (q (w 0x2a4e37b88b1160a 0x172c6ad8a8312b9 0x274416683591526 0x2a0e2ae8a4b1bb2) (w 0x2eba549c2990d75 0x8945248a0b0a16 0x312a54bc359063e 0xcdc10988a3017e)) (q (w 0x2a0c39c8359059a 0x1a7653e869d152e 0x266a53ec6f718bd 0x2baa541c3891602) (w 0x35ba54bc6f71ab6 0xc9c72e4aa186b2 0xe941da89d11336 0x2aa6374890713d6)))) (q (q (q (w 0x1de41988a250ef5 0x28b45544a258e72 0x94c7818a491276 0x1a745128a470ec2) (w 0x14ea516c359059a 0x2924505875b1eba 0x290c2f887391552 0xb3434e8a25145a)) (q (w 0x1d363a68a4706b2 0x28b61a68ab915d5 0x1682336c66d1491 0x2b5c2538bff0996) (w 0x22cc0b681751582 0x17bc7228a2d1162 0x132e1a686e90df2 0x7d409a8685066d))) (q (q (w 0xc6c01f85a105d2 0xb340b68175094e 0x178c0488a42826b 0xf4c41b8aff15d6) (w 0xd34265895d026a 0x27444cd8f031276 0x273c1d283b50532 0xcb437c837b0772)) (q (w 0x1ce43a6866d0d3a 0x33145a7409186b2 0x257472288b11596 0x19a44cd86e91542) (w 0x2443bc877b0e1e 0x1ce43a6832d0cda 0x228a048c69d06b2 0xccc1e18c4b015a))))) (q (q (q (q (w 0x2b61ac86db059a 0xd6416682fb05c1 0x24426e8065015a 0x2b66b7895c80cb) (w 0x1c544cd83590dfe 0x2445258065147e 0x147c078859e826b 0xd3477d811f192e)) (q (w 0x312c1708f031276 0xf2c34e82cd044a 0x1c544cd838906b2 0x29243748065147e) (w 0x292c09a8a471c7e 0x4445140658122 0x13c437084bd097e 0x28fc17680cf0832))) (q (q (w 0x266c19a8bff1822 0x356c37b82cd06b2 0xf045658ac112ba 0x2a0c4ae8a971162) (w 0x1a741ac8d6f06b2 0x3c60488a4b00ca 0x3c60788e3f1491 0x282c39885e50eb5)) (q (w 0x4d616683591492 0x22cc5578ad70f85 0x172c1c5838d117a 0x3c0c49d834d1456) (w 0x291c2f481350dd2 0x241c4f5806501e2 0x1960488a4b0dee 0x2b5c1c5838d0f85)))) (q (q (q (w 0x22f445987e7155e 0x2b2078c34d0dd2 0x24ec52380f1152e 0x241c4f58f0315c2) (w 0x29bc52140ad86b2 0x292c056802081e3 0x82032c0650122 0x29245058731168e)) (q (w 0x244525835900ca 0x274418c821880cb 0xd944e8406580ca 0x28ca048c0211ade) (w 0xc6c49d83470f6e 0x1a5c48389eb18a6 0x4d61a087b6815b 0x15b419685e30159))) (q (q (w 0x28dc39b8065136e 0x290c0488a4b1eba 0x27441b287128123 0x1944db8697026a) (w 0x24ea056c9eb120e 0xbb61a3821982be 0x27440568a4b0b66 0x257437e85f9026a)) (q (w 0x26dc48389eb0122 0x24634b8a4300ca 0x2b61b8830b0751 0x2b417dc02113a1) (w 0x17e42d943359276 0xe9c12043378dee 0x28341508f1113c6 0x257417d82a506ca)))))) (q (q (q (q (q (w 0x26dc19a8347066e 0x7fa120ca4300ca 0x3b1451f41ff854a 0x2f9454c83090df6) (w 0x7fc4ae8f05066b 0x266c1208a4b0e46 0x26dc1a38a370122 0xd9446341ff80ca)) (q (w 0xcd62fc8334866f 0x35342ac85e31e29 0xdc419a895d05c6 0x27441a081ff1276) (w 0x9045258737066e 0x290c03289b70e46 0x246048899b146e 0x7fe22284510cb9))) (q (q (w 0x24c0638f351275 0x906165856f061e 0x1dd43bb837b19c6 0x1cd4224899b0e1e) (w 0x7fc52188f30c1e 0x2bfc4678aaf0e7e 0x24452387431192 0x1944db83410e46)) (q (w 0x1bec57541ff9cea 0x75c2ef877485c7 0x1dc41bd88a30482 0x37c67f826d017e) (w 0xb2c1878c010126 0x9b651f80938e1e 0x17c4224899b05c6 0x290c0ff8447148e)))) (q (q (q (w 0x232457f88cf155e 0xd0439180910e86 0x7fe73a8065136e 0x7fc171c0211495) (w 0x292c2f88e5683ff 0x274403289b705da 0x290c0488a4703fe 0xeb414b83e88123)) (q (w 0x24418c8a29150e 0x2460ff89d106ca 0x7fe1b28b491145 0x1e7a048cac70121) (w 0x1cdc6814337862e 0x292c588869106f6 0x17ac1468be50236 0x1d0c4678aaf13d6))) (q (q (w 0xe3637487230682 0x6d616581b51491 0x274418c8c6303fd 0x1c6445e8aaf1d3e) (w 0xe9e0da899b0dfa 0x26dc52485f10dd6 0x290c3288a4700ca 0xdcc3ad853b0cae)) (q (w 0x23cc39883771276 0x244524865b0c8e 0xdde39f83a68123 0x290c3758065136e) (w 0x152c2aa893b08fe 0x1d7c397873111e6 0xe9e1b980910eb2 0x3c142f88b85148d))))) (q (q (q (q (w 0x290c4798c23074e 0x1d6423f872f0e62 0x283a1d3c09106e6 0x170c52143a98bda) (w 0x33fa265ca6f0783 0x266c5258a3f077a 0x2a6409a86f70df6 0xaa414c89d10682)) (q (w 0x291c391890713d6 0x15667ae84a089e3 0x291c04884f10d7d 0x1944db83a71492) (w 0x24452385590996 0xf062f883c089e3 0x292a0d4c6910351 0x2bac54b86fb04da))) (q (q (w 0x1ba472e899b0d2e 0x27c27b81928ab3 0x374451f804f0546 0x6a468a8a4b0126) (w 0x266c165855912ba 0xf0434b84471cba 0x2abc4618b050122 0x1d0c4648aff119e)) (q (w 0x1c8c37484f1068e 0x1944db83a71492 0x24e0ad8268809f 0xc2c38c86fd1335) (w 0x56e37e8a98813f 0x9a64cd82cb1519 0x13c4e8809f02b6 0xd1c3a188c915fe)))) (q (q (q (w 0x1ba403289b70e46 0x13c41e083a71492 0x2abc136404f8122 0x2a644678a4b0df6) (w 0x27441a087431cae 0x1944db8723015a 0x292434b84470dd2 0x24427883c1074e)) (q (w 0x1232056c04f1276 0xafc48389eb06fa 0x147c028426d8dfa 0x1c644598ad70e82) (w 0x1ba44db87231532 0x2b44cd86fd0782 0x2924032804f1276 0x13e04884f1074e))) (q (q (w 0x11a423680c71815 0x2572028c371009e 0x30e44cd828d0352 0x27441a0826d0d3e) (w 0x1944db872300a2 0xe9c52484550dd2 0x123c04884f10782 0x71c5254051809e)) (q (w 0xb2c1228d15180a 0x25744cd830d0352 0x9cc1e0828d1cba 0x232457f88c3160a) (w 0x26dc39186e90e86 0x2b40ac89d0815b 0x24ec1a38c3904e6 0x13c247846d00a2)))))))) (q (q (q (q (q (q (q (w 0x24422384f10782 0x1ba403289b70e46 0x90a027c3a71492 0x146124808f0126) (w 0x1ba404f8e5d04d1 0x2441e083a71492 0x2b618c83f08127 0x22cc56b82ed0e85)) (q (w 0x292439186e90126 0x24e03289b7074e 0x36b4047813700a9 0xd9418b8c4d0492) (w 0x2b8478240558552 0x2bfc02883e9013e 0x24ec1a387431192 0x1ba403289b70e46))) (q (q (w 0xaa41b283a71492 0x13c0498a4700aa 0xd9405681890122 0x1560498a470552) (w 0x2ffc25383090d75 0x164a047c37b1392 0x24e15483ed137e 0x90204fc4a70d7d)) (q (w 0x1bec4828a3f06f6 0xcd454c84a511e6 0x290c782899b0612 0x2a5c57080391496) (w 0x241c4f581e317ca 0x2abc4618ac1009e 0x1d0c4648aff119e 0x1ba402a89d10682)))) (q (q (q (w 0x26dc1d38a490e46 0xc2440840ad80ca 0x4dc1d48f14826f 0xd041c1811e826f) (w 0x4dc525411f93a2 0x1d0c0488225023e 0x1ba402a89d10682 0x26dc1d38a490e46)) (q (w 0x2b6056895d00ca 0xe341bd890511e5 0x6a4525895d0236 0x39744cd869f023e) (w 0x2bfc0568a470782 0x1d0c46788c9155e 0x13c02a89d10682 0xe9c52487230dd2))) (q (q (w 0x24403289b7044a 0x1562e187ca809f 0xafc1be8b770235 0x48c29b40918682) (w 0x118c28386070b0e 0x1d14190832307a6 0x2b04467881b1066 0x1c6401c882d103e)) (q (w 0x1c8c1a0837d024a 0x2b637e82bf0dd2 0x47e027861b0995 0x19a452588b50b95) (w 0x291c15486b710be 0x274408f87230c36 0x27ac483804f015a 0x47e03289b70dfa))))) (q (q (q (q (w 0x186c08f869700a9 0x11e42e4411f809e 0x1aec23688f28247 0x1f2c1df83090e6e) (w 0x13c30d82490246 0x31741114137920a 0xaa43e58123048e 0x186c0328137052e)) (q (w 0x292c4828365009e 0x274408f837b0726 0x26dc48389eb015a 0x24a08fc04f00ca) (w 0x24e37e86e9037e 0x186c02883191b59 0x292a028c2a9009e 0xa844ae80930f3a))) (q (q (w 0x13c30d8065136e 0x2742028c051023e 0x241c4f58051026a 0xea434b8065136e) (w 0x66c0ff4051823e 0x79c00d87f10372 0x241c4f58997109e 0xd1c2934093844a)) (q (w 0xe4404982190247 0x2b044018ad717fe 0x274445888bd1166 0x25740e180911992) (w 0x189c30f862d1ade 0x186c0288a470782 0x26dc15f86e9009e 0x266c08f86fd00ca)))) (q (q (q (w 0x118c2f1863880a3 0x1d1459f8e5d0c0e 0x2b5c57f83210246 0x20cc41a8837104e) (w 0x1bf415f86e90e46 0xea43db409186fa 0x2cfa049c90713d6 0x24ec4e88093064e)) (q (w 0x14419d837106ca 0x27ac4cd86fd023e 0x1ba403289b7120e 0x1f0c1bf881480a3) (w 0x22cc5578ad70f52 0xd043748b3f117a 0x241c4f5862d0df2 0x24ec03289b7009e))) (q (q (w 0x104c64e409386e2 0x129c6e88a4b0042 0x292a08fc2cb0942 0x28fc2b38765086e) (w 0x181447983970836 0x21544348603182e 0x257469483b109ca 0x27ac25084a7023e)) (q (w 0x291c0288225120e 0x2c145658a310126 0x22f455787a91162 0x118c1b8893b0246) (w 0x2bac4598ad70e8a 0x1ba437c8a0f0bda 0x1944db83410e46 0x574525411f809e)))))) (q (q (q (q (q (w 0x106c51f85670eca 0x21a460b8605072e 0x34a41d884e510aa 0x48c3d4890713d6) (w 0x1c8c3a284630a3e 0xa9435f41378682 0x2b5c08f813712ba 0x22cc5658b05155e)) (q (w 0x2bac51888b1117a 0x26dc1128a0f0bda 0x1ba4027861b00ca 0x291c1b8893b0df2) (w 0xe046ef40938126 0x1440498b00823f 0x75415281f68127 0xc241e24137861a))) (q (q (w 0x2d144e641598d0e 0x24120aec9eb1496 0x129c25088f30efa 0x14042b685731526) (w 0x4dc0ae8309094a 0x26dc027861b15c2 0x154049805100ca 0x2744027861b141e)) (q (w 0x1541858a8c80ab 0xdda028c0510596 0x26dc60a82a51e0a 0x11fc52186eb00ca) (w 0x23cc2a585551276 0x1d643af872f0e62 0x29241b9804f0c36 0xf041bb405580a2)))) (q (q (q (w 0x1bac49d8055148e 0x23cc52185550a96 0x1d64397873108fe 0x14452483730ebe) (w 0x1944db804f0c36 0x33fc1bd8850809f 0x17d451f899b106e 0x25740d980191852)) (q (w 0x1bac315893b1332 0x14667f8a3e8033 0x92c7c886fb06f6 0x20dc38582cb061e) (w 0x30a42fa823d1336 0x35bc525895d0366 0x13c4be862b0042 0x15652185f10dd6))) (q (q (w 0x5e200cc0191485 0x62032c33d0706 0x13c4be89d100aa 0x68c4ae4019948e) (w 0x25f452089051b86 0x10b422b4055809e 0x16ec3548083003a 0x18ac0d9828303de)) (q (w 0xfac0c28a6a8127 0x24a0aec31707d2 0x22cc450880316ae 0x2f34049c5f5117a) (w 0x266a0c4c5f10dd6 0x290402a860f16be 0x6245258aad15ba 0x2574375804f12fa))))) (q (q (q (q (w 0x232202aca4902ba 0x6cc02a855b110e 0x13c4be815d12ba 0x1c8c0ad40558dd6) (w 0x1c620d1c3450337 0x24e2f886eb0126 0x6a6081810512f1 0x33f442a8a9110f5)) (q (w 0x6a473086cf0e56 0x11c02282050406 0x20ac40582350466 0x6fe1a182bf0366) (w 0x16ec00e80d30e01 0x208443f81ef05e6 0x15bc51f81bf0ffe 0x287c301860f0eea))) (q (q (w 0x29245568add1482 0x1bf46e1870b0346 0x27244cd8079057e 0x27ac0c48a4b0756) (w 0x17c4375862b120e 0xa0c0d9805506f6 0x3d7400c804f12fa 0x12aa0dfca43148e)) (q (w 0xd403481c788d2 0x15740ca800d0b3e 0x156c4618b050ed2 0x1ca41bd831f0dd6) (w 0x10145238a4b0dee 0x1544ae804f12fa 0x65c1f841ff948e 0x7fc1d789c914d6)))) (q (q (q (w 0x1540df895d062e 0x291c5218f5d0032 0x14d40bd859a8033 0x1f1441f80b70fd2) (w 0x81c10184cd09ca 0xc840808105040a 0x266c03c82bf0276 0x241c4f583ab1392)) (q (w 0x1c8c1e5837b0c56 0x233c3d988c3104e 0x1b202ac6eb0ab6 0xf741ed8069007e) (w 0xd42cf84690956 0x1bdc67a87690aba 0x230c58280551496 0x24ec52487230ab6))) (q (q (w 0x25f41b3836907be 0xc7c52386eb009e 0x28fa02ac37b0676 0xb2c034c1d51802) (w 0x1c644cd86f90df6 0xf4441b8aff1cba 0x6ec731406d8636 0x6dc22b842319d6)) (q (w 0x1f445e385b70d52 0x22cc45c8acb16ae 0x17c4375862b1162 0x6fe2d386f900f2) (w 0x1544e8825b00d9 0x17c4375804f06f6 0x6419d8a471486 0x6fc59f405592ba))))))) (q (q (q (q (q (q (w 0xb2c1488dd10df2 0xc6c036837d1336 0x274412d80651496 0x17c4375804f12fa) (w 0x6419d8a471486 0x292a036c05512ba 0xd42ae85730f36 0x9cc5358c39091e)) (q (w 0x17c4375819507de 0x1e425741bf8e46 0x19a4525845716be 0x30e458885e10856) (w 0xfba03cc5f10dd6 0x6dc03c827301d6 0xa442d38e790b6e 0x21fc0df899b0596))) (q (q (w 0x156c46188c9160a 0xda418b8a490e46 0x25f4315805500da 0x290c2f886eb009e) (w 0x257400c833b148e 0x14627b805080ab 0x152036ca5913a1 0x68c03640559eba)) (q (w 0x1b62f8862b1852 0x10ac1bd805108ad 0x21fc0d485bb0276 0x11436b85a90b56) (w 0x369c46480470086 0x1c8c2ad8edb1b62 0xd9c1b4893b1492 0x1bac315890713d6)))) (q (q (q (w 0xa0c0d9833b0be2 0x1dda03cc06d1336 0xdec5248669155a 0x2284428855b0d46) (w 0x1a4452588371192 0x274411e80650bea 0xa0c036899b00f2 0x18ac00c80550366)) (q (w 0x17c4375804f12fa 0xe7200cca471486 0x5cc7c086a304ba 0x8441a889f02de) (w 0x17c43158d0f1a1a 0x24cc057830480ab 0x1c3c5cd86150266 0xa442f08a4b17a6))) (q (q (w 0x19618682cd148e 0xdec1da83251495 0x96c02a895d00ca 0xd44524893b13a2) (w 0x241c19d835d06b6 0x291c521804f12fa 0x1561758019136e 0xb341da86130521)) (q (w 0x15400c89b705c6 0x2f4c171406593a2 0x17d445086a30cd2 0x274412d806512ba) (w 0x1bac027897d0c56 0x26dc5238a430be2 0x179c00140658032 0x2f4c4ae82611496))))) (q (q (q (q (w 0x2645288a6b056e 0xc2c73f83eb02ae 0x25f402a8065073e 0x290c3758a47009e) (w 0x22ba001c019136e 0x74367840f1052 0x16ec24b84930936 0x2d5c35481ef19fa)) (q (w 0x228446b81291006 0x17d445888bd1166 0x1bac3158189179a 0x15614181b30be2) (w 0x19f420788451131 0x16ec24b8493003a 0x1a8c0f78d970c46 0x22844018b570d52))) (q (q (w 0x17d404988bd1166 0x1bf42f8862b1cba 0x1bac6e182830366 0x241c036c05500cb) (w 0x57203cc04f12fa 0x24ea04cc351074a 0xdec1e883490b02 0xf443938a48815f)) (q (w 0x2abc6b7833b06ba 0x274412d8e5d117a 0x25f448389eb0132 0x25742f886eb009e) (w 0x266523899b00f2 0x292449d8a7b13a1 0x27ac1ae835b06a2 0x15e2094c6eb120e)))) (q (q (q (w 0x19a408881631032 0x1a8c49d8a250666 0x2abc3e88b0b015e 0xa1c72e88bd1172) (w 0x266c166804f12fa 0x29aa057ca470e72 0xc5c51283e902c6 0x2bc4e88031074a)) (q (w 0x13c4be862b0132 0x257416685f10dd6 0x291c4cd812900f2 0x292c79382fa8063) (w 0x266c03c895d0062 0x291c00c89b70006 0x155c0ca40039486 0xc66858a488033))) (q (q (w 0xcec1a782ad1275 0x2b5c7aa874312ba 0x32c203cc63316ae 0x1e446a8cff1ec6) (w 0x1bac027897d0e3a 0x28fc0378a430df2 0x323c525803109f2 0xbec018c4f9147e)) (q (w 0x14740708bc280f3 0x5043aa8575097a 0x1c5463c40998e2a 0x386280856e815f) (w 0x364447985010a95 0x2643ab80af01c2 0x2ab4170837506ba 0xc52480791496)))))) (q (q (q (q (q (w 0x28fc38a82cb00de 0x6ec600407989f2 0x16dc2128ceb0133 0x230c4648acb10fe) (w 0x178c2d386f90dd6 0xcc41ad893a815f 0x13144da82930a5e 0x1c8c4db83b517a6)) (q (w 0x1d0c3a38a4b0e36 0xd2c31980af1d0a 0x25f401889d100f2 0x28fc52186eb009e) (w 0xc618782cb09f2 0x23cc2cf84690069 0x139c27484bd01da 0x1c342b78d911a5e))) (q (q (w 0xc28080211496 0x1e627c8a3f00de 0x1c12057c345153d 0x230c08181050272) (w 0x1d0c09d81b70362 0x24ec03a8a4b0f32 0xfbc1f8837b06ce 0xafc3918501032a)) (q (w 0x1cfc31989b7068a 0xabc18b840508d6 0x1e44e880a712ba 0x13e451f80311336) (w 0x25f448389eb00de 0x1be43758003009e 0xc652185e30b4e 0x9fc5a0880117d9)))) (q (q (q (w 0xc450740758366 0x14ec2a588f28063 0x1d64285814080f3 0x29e3968d3d065a) (w 0x1452070c67f1241 0x50447989d106d2 0x2ab439787310042 0x205c19640ed8006)) (q (w 0xda44e880211496 0xc34b80ed0162 0x2ea2058ca490062 0x13dc51f85750282) (w 0x1c2c19680a706d2 0x2c452480310006 0x29dc3d286e6814f 0x2d243ac81410a1a))) (q (q (w 0x274418c836919ce 0xc0538a4b0042 0x41442640a79492 0xc8c3b3838f0c46) (w 0x2b044138b0516ae 0x22c44598393057e 0x3a41a187191336 0xda449d895d1e0a)) (q (w 0x274422a8eab080a 0x1bdc01088f30282 0x2ab43978731136e 0x27ac053871b0e66) (w 0xc34b804f12fa 0x29240188a430dd6 0x2c637b85b4814f 0x64419d8cc71496))))) (q (q (q (q (w 0xb2c43580e90566 0xc521804f12fa 0x3b618c80a70062 0xd1449d818d136d) (w 0xd440bf4111869e 0x264c1ee805e8253 0x4a40cd89b680bf 0x1bf42da8a4b0e16)) (q (w 0xc478280ed1336 0xc640888a430c66 0x13c4be8003014e 0x15bc2fb8a3081db) (w 0x36443da841f141e 0x3b741b386651276 0x1c2c184885f08f6 0x26dc37e812f1496))) (q (q (w 0xabc09f846b1336 0x25f418c811101da 0x1bac0018697009e 0x29c39f80311486) (w 0x290c37b8d1c81db 0xc3c04c41118696 0x13e44cd81e7147e 0x9fc68788f70ffa)) (q (w 0x2661a586330366 0x397437d80691335 0x2b4c03b406995d6 0x21bc4db83b71442) (w 0x1d0c38d8723077e 0xc6c03488b315ae 0x18cc507809912ba 0xc0888a4b0696)))) (q (q (q (w 0x3c451c804f12fa 0x1bac07689d1014e 0x2b1c001c0311486 0x13e23f8eec8063) (w 0x17a034c56d0659 0xd444db405f952a 0x1f145f3832a8133 0x390c1c380810cf6)) (q (w 0x9d40f6801b035a 0x2abc4018ad71f02 0x22f44598ac11596 0x70c7228b6b1162) (w 0xd2c383827f0bde 0x261476340a78dd2 0x2404561885081db 0x1c9c70d40f186fa))) (q (q (w 0x1ba457588bd155e 0x9e41c283d08223 0x4a66f08e2f0d42 0x36ca097c5470ead) (w 0x2fc55d41398636 0x36cc6bf82e4827f 0x576065831b02af 0x292a0b1c83f1e91)) (q (w 0x5760ae817f89fe 0xb2c0ea8ea31211 0x5760ae8a1c831b 0x1d1a0c8c7931b59) (w 0x31ec071419b8c66 0xae2071c71513c6 0x3a8c1328a21052a 0x7544908be1121a))))))))) (q (q (q (q (q (q (q (q (w 0x2cb466941bf8d22 0x86633e86a483ff 0x2ce2111c2d11929 0x17449742418f26) (w 0x91e1458db4848b 0x24f2124cb2d0fbd 0x140427c87951c26 0x24bc73289470986)) (q (w 0x2dc414e4245848a 0x1e4c0ca83ee8497 0x9a6324875c84b7 0x9b6103820310a9) (w 0x270a149cb4b1111 0xda44d54297905e 0x324c28b42a186ba 0xa8e1ab87c9165e))) (q (q (w 0xab600980151019 0x2a1a15cca170899 0x36ec4d5429b8536 0xb8c1a8888e85c7) (w 0x26604c89d085c7 0x30aa176c35119bd 0xe243f342fb859a 0x249c75f888c860b)) (q (w 0xc9618c83691696 0x264a19ac54715a1 0xfac1f8813d02c2 0x259209ec319018e) (w 0x5860dd86690b9a 0x1df44e7827109dd 0xdfe3ba87790687 0x1dd404d83430b3d)))) (q (q (q (w 0x8204dc70d136a 0xd0e2618c2708fe 0x1da1c6c4bb0801 0x7721c8c1930306) (w 0xfc5bd41dd896e 0x7d618a81f501d6 0x7da1cfc50b0af1 0x3da1d3c31507ca)) (q (w 0x2a1c18a84cd053e 0x35c06f88968753 0x225a1e0c3a7039a 0x3ec09f803f01c6) (w 0x73416583150782 0x38e1d381d1150e 0x4fc06584f31145 0xe9c0e883a9039a))) (q (q (w 0x4fc42b40e381c6 0x38e1d381cd01c6 0x1da075c29b01d5 0x4fe06d82fd17d2) (w 0x7d453583dd16c1 0x38c075800d062a 0x744071813e801b 0x7c45bd413f801a)) (q (w 0x3ac0718315007e 0x3ac09f80fb001a 0x65407e400d862a 0xecc75b822081c7) (w 0x288415280db05fe 0x7340d58fd104be 0x215a075c31505aa 0x215a075c0eb0272))))) (q (q (q (q (w 0x8209fc31503f6 0x3ac6e88a1d1556 0xc54165813f007e 0x2aaa075c00d1396) (w 0x474507831505aa 0x286442b800d1396 0xb546e840eb81d6 0x287409f803f10ae)) (q (w 0x1da075c13901d6 0x32c02e411d807e 0x295c00689d31e82 0xb5c16a8896827f) (w 0xfc18a81fa83e3 0x225a0fac13f1ba2 0x4fc6e8803f01f2 0x31dc07cc1f103ea))) (q (q (w 0x4fc7da8c00827f 0x100209fc0f9062a 0x2d8c09f8c1309da 0xc5407c871501be) (w 0x1b5c367832281f3 0xbfc4f4829e827f 0x75434883150efa 0x7d641e83d283e3)) (q (w 0x251a0fdc41f0bb5 0x359c1af42219a66 0xa7e1be81f48537 0x147216bc7830eb5) (w 0x29fc1f742ef85de 0xbf217fc79305fb 0x14ec67342fd8f16 0xe9e3c383be86bf)))) (q (q (q (w 0xe2c74987630ed5 0x25f21c5c6770382 0xe9a1d4ce5b157e 0x1cd472c43b38e72) (w 0x264c35d43c18f12 0xf163c4876f0ae6 0x1e241358a7f0b41 0xf7e3c8886087b7)) (q (w 0xfac1f481851325 0x11fc3ad43e58f26 0xb0e16184b2881f 0x108e37e85ef1189) (w 0x4f60c587930279 0x22c456089010249 0x120c7628cce885b 0x15bc3c38d910612))) (q (q (w 0x39c2cf44378e1a 0x1cd4667854511f6 0x15bc2758ec50eea 0x333a073c4b70e1a) (w 0xe442cf85450a72 0x15bc073868f0d16 0x24a42a48dce81cf 0x1e2c4b88aeb064e)) (q (w 0x10dc4c385fb01ce 0x15bc386881d00de 0x25b437e897311ca 0x12dc28086e90752) (w 0x13fc4be84f912fe 0x25c418c82fa81cf 0x25bc64b833b069a 0x22c44598b2715ae)))))) (q (q (q (q (q (w 0xea44b686fd0b96 0x25fa17dc6e9096e 0x260a1d4c4f91c26 0x17ec2fb898713aa) (w 0x24a4073898b05f6 0x151c2a485391312 0x13e44bf85010a3e 0x32c58440e78752)) (q (w 0x1cbc7ab84d285f7 0xea6430875f0dc2 0x2c9a21bc0cb0969 0x1fd43504455896e) (w 0x1bf42168aea88af 0x39e073897688d7 0x1a9a16bc54d05ad 0x11b66b386a91d5a))) (q (q (w 0x37ba073c0e712f9 0x17e423544798196 0x2a64316848c88d7 0xdf415f86fd026a) (w 0x118c08341358e46 0x53c05280910a0e 0xe419187430e8a 0x209c37487230682)) (q (w 0x20dc57f883515ae 0xafc4198ac105e6 0x39a048c6fd06fa 0x38ea052c97709fe) (w 0xe1c17940e79f32 0x7141c28f00820f 0x53e5658ac11502 0x1bf40b8838715cd)))) (q (q (q (w 0x11ee1c28f96838b 0x2602246c8031c75 0x2d5c71644938f0e 0x189c2f888b31532) (w 0x1dea1cac6e9072a 0x1c41d68819073e 0xe7e39d86e680e3 0x1aa2252c1bb0bad)) (q (w 0x1ca405044998932 0x154c16888e6895f 0x12ce3d780cd19da 0x103c3af8bb71725) (w 0x210c7c344bd8aa6 0x154c6828b1b09b2 0x12f606684bc898b 0x43c3d782cf11cd))) (q (q (w 0x33426280570822 0x11fc2a98d051f46 0x43e1ba84b280af 0xcda259c72f1d5d) (w 0x2db219bc9d106de 0x11fc2078fa30966 0x18ac2fa8e52898b 0x1e4452384970506)) (q (w 0x290c37580310f1e 0x1e42265c95d0c02 0xcdc26584c50a02 0x29408789d106de) (w 0x3a2219bca0f021f 0x255a1b7c5290632 0x28641b7807300aa 0x287447e84bd0f1e))))) (q (q (q (q (w 0x272c02b8a15187e 0xdd419b810f014a 0x276c7c6878c80ab 0x1ce27c89d280af) (w 0x1c3c4e586e7096e 0x43e16586970b46 0x2cec7a1818912a1 0x43e02b80a5021e)) (q (w 0x1b426a8b37160d 0x32c02b810f131e 0x1d3c3a988f1014a 0x15c3a889d680af) (w 0x19543ed88d280af 0x170c3aa80cb0c86 0xcde25f89ba821f 0x22945d483e310bd))) (q (q (w 0xdbe3c0870b0e5a 0x25721f1c25d1f5d 0x25a44af89271742 0x8bc1158bc6897b) (w 0x25342b2898c8457 0x18cc057422f934e 0x1ccc1ae8860898b 0x1cc421c8aac8997)) (q (w 0x1a82266c12f0e5e 0xc92275c7a101a6 0x2bfc14e44ed83c6 0x250419d8c331192) (w 0x13b627689470e46 0x53627683170299 0xc640ca879107d5 0x3a1c17044ed86d2)))) (q (q (q (w 0x141e56680a489e3 0x2c5a1cdc00b0735 0x213a28ac52f02ea 0x382a025c04b0f82) (w 0xd4c05245298a5e 0x14de15480a486a7 0x155639c89cf0efd 0x155e15f8393177d)) (q (w 0x1354201851f1c55 0x22c472e455989ae 0x18dc282895a8af3 0x2f7464b83d31a4a) (w 0xe2438e85b314fa 0x22c4582834b0dfa 0x22cc56b88bd155e 0x261405e884e8a0b))) (q (q (w 0x390c49f87ab0a4e 0x2f670d82850696 0x16060ca878b07dd 0x18bc3514593863a) (w 0x16d623f8b468b37 0x229a2e6c7071c79 0x390c4d9872101da 0x268c50c40ed8696)) (q (w 0x2b8405245df8c02 0x236c5578e1b0bcb 0xe240f281610ece 0xe3453141618e3a) (w 0x5400983fe83cb 0x1b4420f85d88c0f 0x13a309c8e30cfe 0x2a9c50d404f98ca))))))) (q (q (q (q (q (q (w 0x170c355836a8c2b 0xd443438a870632 0x1c7405089b10c3f 0x1b442eb85df143a) (w 0x70c0dd85fd1432 0x2a7405740a18c02 0x29430f89b1015f 0x272c05088c315c2)) (q (w 0x286437486d10bae 0x70c2fe86010376 0x2842050c6011422 0x1bf450c80a102c2) (w 0x18042fe85df143a 0x5f2050c1bb0386 0x1852027cd4f009e 0x18046d08a190142))) (q (q (w 0x142c01a40a18bfa 0x13dc3c6804e82c3 0x286c20f85d90cfe 0x137430081bb17be) (w 0x1792027c1c30142 0x1d9c46d8aaf1f02 0x177e38e86fd0712 0x32c5dc80cf1125)) (q (w 0x187c18c80311362 0x1e4c46d882509ea 0x13dc33485df1396 0x2a541f6461f943a) (w 0x19641bd89b106a2 0x1c7437e861f0ece 0x177c4e58a7f0f26 0x287427b86870cd2)))) (q (q (q (w 0x1374300841f0bb2 0x6ec4d1804f0142 0x13e6d08bdf0386 0x29943c782cd0545) (w 0xd9c09e40a194ce 0x4f628f85331282 0x5ee27287e902f5 0x1d7204dc56f0135)) (q (w 0xd3c68742a38a8e 0x177e32680a48bb3 0x168a30fc3730149 0x18e623f840f04d2) (w 0x29232ecbbd0149 0x1e346aa466d98c6 0x18fc32784388cef 0x10f62fa843c8cfb))) (q (q (w 0x1a163c3856f0ef5 0x4d234ecf8318d1 0x230c0a441358682 0x1bf441588271042) (w 0x51c12689588293 0x21c11481490642 0x1c8c04883d30882 0xafc1be86e90682)) (q (w 0xa1c2f88b6a810f 0x5263158ae8828f 0x22c2114c1c91f75 0x9363758e5d164e) (w 0x28043b381bb0a7d 0x339229fcac1160a 0x196c1b682a9182a 0xdb656585788553))))) (q (q (q (q (w 0x2be470746a5998a 0x217236dcacb160a 0x1a9237fc49f0f56 0x2844de46a58dd6) (w 0x1c065c380a48143 0x1c1e386806f1625 0x1c4e52a84f91435 0x2a1c0c08a5100e1)) (q (w 0x1efc18c83eb07d2 0x1c6396878506d2 0x126c42587bd01cd 0x6062ff86a7083a) (w 0x293c5338ba11281 0x145c3ae45ff9486 0x17fc50d871588fe 0x147c28185210a46))) (q (q (w 0x294c1e389448a43 0x11fc13486390e2a 0x14b429585ff1436 0xf2c28f8521107e) (w 0xf1e20e884707ee 0x162c2ae8e0f1421 0x2b043e88181078e 0x16b445888b90676)) (q (w 0x108c6628e5d16d6 0x17bc27e86fd15de 0xf1e28084f70386 0x294c52b8a6114a9) (w 0x9a45d08a468a43 0x15742c5851f1436 0xa742ff852109d2 0x37ac0dc83a31616)))) (q (q (q (w 0x1c645758b410676 0x227445881290302 0xf1c4458acb155e 0xdf41c484fd0dfa) (w 0x211c3f688410832 0xa2c00d81e71206 0x17bc12380850386 0x33c01683850f56)) (q (w 0x1f741c380d5000a 0x140427b841d1096 0x4a6577871881ab 0x21c44398acb15fe) (w 0x4a20c0c5ef0dfa 0x208c56087cf1162 0xcaa123c5ef0dfa 0x22f4565880301aa))) (q (q (w 0x6040e185ef1162 0x200c06a4269848e 0x1b1c57782f51116 0x17bc37e82690e32) (w 0x35612381810386 0x25ec0528b0b0539 0x29220c0caa51c7e 0x38fa134ca750e0e)) (q (w 0x60413f80a5154a 0xf1e3dd86a08303 0x6c0f6849b007a 0x295224dc28d0d4e) (w 0x126c50c818104d2 0x37ac5fb82f5019e 0x22c438c8aeb0d8e 0x2b2c5578803113a)))))) (q (q (q (q (q (w 0xe1406a85d51116 0xbac1c4837d070e 0x13f40e185ef0dfa 0x35612384f70a02) (w 0x2a140c0c6c706d9 0x91c06a826997fe 0x17bc13440d58bde 0xc647584269848e)) (q (w 0x29121b6c0cb1396 0x126e1b689d106d2 0xbd40678b1503c6 0x1bf445887190d8e) (w 0x140427e81c30bde 0x3102290c24701aa 0x2e2c4ef452d8632 0xcec455463993a2))) (q (q (w 0xdb424d8a451492 0x21042d68fc303c6 0x2b5c28084f7083a 0x18e45778e5d1166) (w 0x2c14707855d0eca 0x33c53c84230d9e 0x175420c82470656 0x17bc0e185211596)) (q (w 0x35627e80d50dfa 0xc641b6c3691de9 0x28605089d68937 0x18fc327856d18dd) (w 0x14863c6812f121e 0x19243288507149d 0x24044dc45078c36 0x209456e835d13a6)))) (q (q (q (w 0x293a2d6ccc51116 0x1bb428385ad0b86 0x3545568521147e 0x28fc37685070eb2) (w 0x3543c68aad0a42 0x148627a80308a0f 0x14822d6c4f51485 0x3543c68aad025e)) (q (w 0x13e45668a148a43 0x194405286490c36 0xc421b85168c73 0x148431c86ed0dd6) (w 0x10de06a878d0a0e 0x141e52b84f91439 0xe240504437886e 0x5f45ff8a0106f6))) (q (q (w 0xc44458547104a 0x1b1c37686eb15de 0x3543c681c30bde 0x148627c8a148143) (w 0x13e44e54639949e 0x1745a1870793a6 0x18e423f8649025e 0x1c6231cc0d50f1a)) (q (w 0x18e46628acb1162 0x10dc2f786fd0142 0x10de27c8a188143 0x1a92050c0a114a6) (w 0x312c05246398bde 0x1bac2f786670c93 0x1a9652d80308ccf 0x15e2050c0a10e25))))) (q (q (q (q (w 0x17c52b45798dd2 0xf941a889b90f3a 0xdec0ca831907de 0x15e45608acb150a) (w 0x24e202fc5ef01aa 0x1d14390c20908c6 0x2941a58f2b17ca 0x35140f685730532)) (q (w 0x1d3637485ef04e6 0x2f943a2872103d9 0x17bc1a5827f1e56 0xec79f47218dd2) (w 0x1c840528c4b0c9a 0x2abc4018ad70e9a 0x22f445989b914ae 0x2bac09a8389070a))) (q (q (w 0x27bc37e805f13a6 0x54c21186cf1216 0x2b2c542837b0656 0x70c06a85791582) (w 0xe2452b405f8bde 0x17c3c9878713a6 0x15e45608acb150a 0x29202fc0d50bde)) (q (w 0x6460ca83190322 0x294c02f8639149d 0x13d4352405f8142 0x35402f84370f26) (w 0x31c20b44378632 0x1ce462580ef16aa 0x29c50e80a50f0e 0x9a44d8837b0712)))) (q (q (q (w 0x23f44f089cb026a 0x2842f784f901aa 0x3dea20bc43700be 0x37046258a47018e) (w 0x29c21180a50d9e 0x27041c48acb15ae 0x4d413488b11166 0x246c4ff89db15d6)) (q (w 0x2842f786fd082e 0x39a02fc43700be 0x7b40428427078e 0xb41c2828d0d4e) (w 0x17541238abc8143 0x17c66488b11596 0x29e37e85ef0386 0x29c60c80010371))) (q (q (w 0x9ec35087d90fde 0x7b4141828f133e 0x16bc36b863903d6 0xcac0a9802d0846) (w 0x22c456585d5048e 0x1bf466488bd1006 0x17bc0e1805f04d2 0x29e18c8a5a8003)) (q (w 0x39a059c28f0165 0x109c1e3c49f1f3e 0x2cc35186a70c5a 0xf9e18c83e6882f) (w 0x1eac42584e10839 0x22f4401841704f6 0x2cc2ea802d01aa 0xcac0a988b90fa2)))))))) (q (q (q (q (q (w 0x1bf466488b11596 0x9a412381c30bde 0x2b2c2ea80010852 0x17bc37e8cc91162) (w 0x3152000c05f0386 0x274c245847f0f22 0xb60528a55149e 0x9cc134837b07cd)) (q (w 0x2941b280d5032a 0x13e44e5805f0506 0xb61468283005a 0x18e4000805f01aa) (w 0x2b2c45c812884f7 0x17bc37e87fb0f62 0x116c21883c68253 0x227405986a30d4e))) (q (q (w 0x1bf438c8aef1596 0x4a406a81c30bde 0x39c7cf8df2878f 0x175405986a7084e) (w 0x22c445c8acb0fa2 0x17bc37e827b078e 0x4a402f80d50386 0x2cc01681ec8167)) (q (w 0x17c09485ef0386 0x606a80010c72 0x28a2016c3650149 0x2ac07e405f8632) (w 0xdec27640ab81f6 0x39e08788608167 0x33c17a81810655 0x9cc0f6803701f6)))) (q (q (q (w 0x9a4094837b07de 0x6540e185ef0dfa 0x606123831901aa 0x9a413dc37d1749) (w 0x1534156432b8302 0x1ac77884b30a22 0x94c1ae8e8b13f6 0x1ae1668a750746)) (q (w 0x312c14c803b1d71 0x1c8453980a50c9a 0x383c36780a10ae2 0x2b5c3e884230baa) (w 0x22cc45c8acb155e 0x1ac57588b1117a 0x4a41bd8387070a 0x17bc37e824704d2))) (q (q (w 0x248c06a80010386 0x27140c089df140e 0x18e4534403b8656 0x12cc509403b8076) (w 0x1ae4d582a113f6 0x1c742e586db1161 0xe244eb806b13ba 0xec12382690c72)) (q (w 0x17bc37e81810656 0xf3a01dc0d50002 0x2d3427380cf0832 0x2b2c707406b8e1a) (w 0x1bf457582471162 0x401d856f0bde 0x1bc274418181aa 0xa666088253819e))))) (q (q (q (q (w 0x170c50a42ad8ade 0xc410884ff0c1e 0x10640ee8d2f18f2 0x1bf441187cf0baa) (w 0xd423481c30bde 0x1dd413883910b3e 0xec2b789b50e1a 0xab4195c0d50002)) (q (w 0xec1b189b506f6 0xab60c080d50002 0x1b844da832b18e9 0x1bf415682bf00d6) (w 0xec2b781c30bde 0x26d2156c0d50002 0x1ac5ff86e106f6 0xa62195c56f0386))) (q (q (w 0xafc1b189b506f6 0x331444588250656 0xec2b78181055a 0x35400085ef0dfa) (w 0x1ba4787806a8077 0x22c438c86c70dda 0x15bc3c18e0f1596 0x40e185ef0dfa)) (q (w 0x1ae01d824701aa 0x1c64363825305e9 0x1bf47078acb1162 0x91c00081c30bde) (w 0xe2452689d08303 0x1c52129c9b71496 0x29d459d835d0142 0x1b3c3b28a69138a)))) (q (q (q (w 0x2c143e884230baa 0x397445888b91596 0x1bf470982530dda 0x18e413481c30bde) (w 0x15ac2ae806b0252 0x3540c0858f0002 0x3c0c05240a18076 0x2b8c39089490533)) (q (w 0x4a413481c3070a 0x22f455780d500d6 0x1d947e188b315ae 0x157456584230d9e) (w 0x39744588b050dfa 0x3da094c5ef0dd2 0xc641a88b2d1d72 0x384c129812913be))) (q (q (w 0x108c3678765138a 0x39744588acb160a 0x33c0a980a10dd2 0x1bf417582f517ee) (w 0x91c00081c30bde 0x163c2ae806b04d2 0xec06a81810b2a 0x397457d84228003)) (q (w 0x2862f786c70dae 0x22cc5258e731291 0x3dc4f880cb018e 0x2cec0ca831914ea) (w 0x33c4808a0104f6 0x1ac05082f50002 0x35401d824704d2 0xc1c30dfa))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,60480052191273),(1,140752790913108),(5,14499438098204019703812),(6,12953510057),(7,111225344864158032148832297),(8,75565907353110007013286051),(9,128657491853459),(10,128657491853475),(11,1080967277011288176),(12,66801195268999683408928924),(13,10920940892388331929605),(16,125358553686081),(17,309520677302442764093006250013),(18,10872832007),(20,170428463505415),(22,12953559084),(23,14295769276),(24,17181605972),(25,14765695172),(26,1153043564357484640),(28,7626953571580080311196115892887558),(30,1188989885118226436),(32,11275468937),(36,1445712661769125924),(37,262470491963644308404633182212),(38,11274985512),(39,57728051781671),(40,954867586888900692),(42,1139505274261504064),(43,636377652609953857037566378048),(45,8032775075259130361909189085249596),(46,14228119617),(47,1153061705292816544),(48,9445881514499106922592),(49,1823983139865886726),(50,38085332736931222906052649),(52,77380661420846271743967328),(54,34155881024748771803996166),(55,1630311),(56,1148557006153957473),(57,117660629672000),(58,3800484178484351311913),(59,11678236816),(60,9335106465120100548692),(61,11806425149670160670752),(65,13577312604388730216457),(67,2535578518974933094288564976680966),(70,1148557009375559900),(71,3456963997290004638649332590184345579853070377),(72,794795286588340077791671582726),(73,35667481097708563572564009),(76,954867030489038906),(77,77380661420834726604177504),(79,9445818463003671142496),(82,1409068),(83,1745089),(84,127242468005662085500534803),(85,101165808377992),(86,2535571102215730766344075073740806),(87,14020556889061188919341),(88,4686036001857030553645),(89,139101173710911),(90,132504104607905),(93,10884146518071693852718),(94,4237577169922017629482790916364496760417271814),(97,11611119763),(112,1085496715094859878),(113,869295893085487200),(114,963870386419851410),(115,633901773896608804323969466432),(116,1153054008711545015),(117,12282306632),(118,4549869302869622367166250232575698331840651270),(119,9445881521099398430792),(120,3800322045599231090729),(121,96768366002325),(124,12282306646),(131,93696104744499372198453270),(134,14020088508100255383581),(135,9335083942722575769664),(136,20771581038278425460388211274237190150),(137,1139527265299963988),(138,995415926790119594),(141,11806425149670295044137),(142,95668854309001),(143,11806353092076122890271),(145,14020088509750462341149),(146,933444572316472748785891991558),(147,1153060609002873019),(151,9445872513899808071776),(153,131957435752551),(154,37782769082997806790533126),(155,1085468127121449062),(156,1384595),(157,309520072654889869058316320794),(158,596756014828277543751668965461),(159,11585001168741595570202),(160,9335137999113988767828),(162,1153060609606910145),(163,292188912289537629081137684512),(164,111225344837136434384445481),(166,68915892922440421361541148),(167,124825760307802111104966703),(168,945881095376874730880709836831),(171,139650325971070),(172,72846599040244785240850534),(173,4612235516962534817847),(174,17047036030),(175,1581213),(176,9445728381667422503008),(177,311994743918519654298616873006),(181,103365435686940),(188,38387564191824435309150253),(189,29016581061176261829853190),(190,1153060609002873052),(191,139652204838985),(193,10805829728),(194,106113677910112),(196,38387564191841479215652905),(197,10805813344),(198,74357830065706170340933734),(199,106113677893728),(200,132504103944236),(201,10805715040),(202,12953329760),(203,106113677795424),(204,11806208973589176516637),(205,14020088501504192249901),(206,102816082632867),(209,4612172464365708435501),(211,1126035160867070115),(212,2150123604822501335320604474130436),(214,89464347821974261319671843),(215,107598678076773038303813667),(218,954863737927336020),(223,864792295807197286),(226,34155881083301065189097503),(227,131956228104336),(228,10847144912193109418018),(229,9408947481311798935648),(231,92919941062758),(233,18611342099258987767647473687058432016),(234,100616656707686),(235,100616522457190),(236,100617059360870),(237,819750800968704162),(238,1148536116775272544),(239,619041354936859388411511070823),(240,139099562901562),(242,14765695138),(248,1148518521635995750),(249,761200156985180308),(250,35667591791666760805482528),(252,138003474981012),(253,1108016364579504230),(254,15301640277),(255,1144017671794434174),(260,3541982045879048306697),(262,10872856648),(264,9224480051020600803506),(267,14429904959),(268,500956458844291995273170048441107347800110),(269,262462935181043952552486617094),(271,12617924755),(272,851266099801849884),(273,137455464013971),(275,1711436583985127484),(276,221520354177198895020525615021308211457289020239904772),(277,13134545706772251156525),(278,13873086518713320898661),(279,819723305795108904),(280,1139548159443697773),(284,309521885896220999688992956457),(285,14020088488307905110045),(286,59380540940324),(288,8892402629994643529824),(290,7084252355670225428508),(292,959370087072235548),(293,5755676917961729507356),(294,532377690184247762897934442551),(295,1148518522105962659),(299,945881095376874730880709836847),(300,71946574880161486195829882326192758812),(301,8892199942722040496224),(307,100067035119783),(309,1148550411030372527),(310,1825605051164074658084741137432582),(314,11806479192865353621549),(315,111225344864159682825412653),(317,1144019862696714295),(318,824256599686299750),(320,742796666782169733297973993489),(328,855784546461098086),(329,1026924081482842212),(330,97318390276254),(331,1135013221318492218),(332,12550643756),(333,16107503721),(334,25234210844),(335,292188911957334103418934321184),(336,139100905013306),(337,9335178530960543547488),(340,1139543210634780845),(348,8781636576267134451814),(349,124828453883730841331204163),(352,8634071639123921993782),(353,1022575349041176426090508771347),(354,14020088492707092594733),(355,1022575349041176426090307477523),(356,14757656497436265562130),(363,9408979025749167284320),(365,314474553042875116048699809837),(367,828762948025712799),(369,103908144267292),(374,117110941900978),(375,75566940523918666772398258),(379,71335036063469213077577868),(381,14765695160),(382,77076142299430157857177696),(383,72844901930778955745706080),(385,16980287675),(386,7646782895129870203403650675998775),(387,1053962173263609884),(388,140203907735654),(402,1139516819066126364),(403,7646777940649519125155056166608902),(404,1139539363417989148),(406,9445881521099398430822),(407,37783433399998032256999484),(410,139102516306016),(411,1148547112025604243),(417,139105065934913),(425,106115557187628),(426,76473007658781140608852116),(431,9445872513898667057248),(437,77380144655277889911455904),(438,139102516682936),(439,9408979020804586414182),(443,5131974568590851429880717424156701),(447,633902378359595177780024975504),(453,945894393560827465046751043625),(454,14295916706),(455,11437512782895236112425),(456,11678261344),(458,4612217505312603144252),(459,2329661120939609317623325224870723262881422703981092110380),(460,111225787599528249327460393),(461,2576029446791558767948389159059460),(462,311979932621640291905047756806),(463,74357387474467635791880370),(464,106115691405456),(467,9408965510002616615008),(468,5192923328738667914033985951727712),(472,11806208974137992650769),(473,9408924949568222445664),(479,9445881521099398168678),(480,1148550411902787767),(481,9224227824150619988131),(482,631425289023118373828836204640),(486,4237311748180052362164085083019642046083366918),(490,10920981453922304860198),(493,77077913330996215406927968),(495,9335178518314817650784),(497,108203214755541699262930991),(498,8892199942722308997216),(505,10872832067),(508,124830888606245643549696050),(510,13221773458),(511,13355991186),(512,14161297554),(514,954869235217039444),(515,309521886228262385869476298788),(516,1745065),(518,14295720105),(519,1153060608197492924),(520,1053968221517553861),(521,14228750533),(522,15302492357),(527,1753287),(528,135255903748198),(534,933444570988302668580373471238),(535,436890949927436297),(537,135254897287346),(538,1753173),(540,9335106463470297022591),(541,633901773896685379813031510194),(542,287236245327364463157829804073),(543,1824016129241743426),(544,11806208974139200823344),(545,13758644370),(548,206715770150967),(549,16980041885),(550,14698168466),(551,15771910290),(553,9335106463470901100640),(554,124829523934498704933216311),(555,1328587180855132166),(556,1393957207461448737984147949529803292468846620),(559,16980074680),(560,7221280614359363798183568682098724),(562,122060220809399),(563,131955422699664),(565,309515537633553322256166625286),(566,7464832957032105126657653131837486),(569,15302434957),(571,13208400238713586335751),(572,14765695145),(573,93696104951670452951334959),(574,11806208973589176516653),(575,16980599013),(576,11806425149670093676589),(577,9445818455309573267552),(578,1080961228892078239),(579,9298212976966775767068),(580,1139540462862295213),(582,15975389300981395406856),(584,4259615215970149929739173861203024712002945030),(585,1148550411902967904),(586,1148524020469555370),(588,111225344855152481691631633),(589,16980287681),(590,12953510036),(591,12396644407632368042000),(592,132505178579040),(593,9445723870367992389728),(594,135255902961703),(595,132505178087520),(596,114912656490593),(597,131955422757008),(599,15238118560218256728119),(600,125358553464905),(602,139102919499924),(606,6198664502404840751132),(608,9224371956933029175443),(610,14020088509751133429805),(613,1153060607123480672),(614,77380587570804187953889376),(626,1805968741356404742),(629,14456693229382109350876470473903882244),(630,139101174480992),(631,7084410014100092207265),(632,12617973814),(642,62642445476903896780069682632284545030),(643,17047404670),(644,12986944727088527310875),(649,869299743725199456),(650,309520072655047497794120450077),(651,1139541012483276900),(652,1153043565163061344),(653,9445818454209524400224),(656,15301640279),(658,38388006981262587229356077),(659,14020088509750462349341),(660,106390084249006641032732701),(662,14295793857),(667,132504104607788),(668,121510733455456),(669,139103053766752),(670,121510732996704),(671,68626385245421423702903718667553824823),(672,11806353092076256993309),(674,121510330736736),(675,139103053717600),(676,121510330343520),(677,139103053652064),(678,139103053258848),(680,8154280603887161753628),(682,9408947493956987871376),(683,11585127268431583174698),(684,63145550865028334759502785273844793445),(685,14020088509751938736173),(688,14093884482798926438459),(689,16980074644),(690,1139513522277130294),(691,12913153249393756520478),(692,12913288357382577635358),(694,140202699612256),(695,140202699579488),(697,140202699120736),(701,94904034426425971558465565),(702,1144036915530088606),(703,1157564759124344929),(704,9408708776785907941472),(708,16845906077),(710,122610379268192),(712,122610378874976),(713,9408708776785371013216),(715,141302076940384),(716,121510061940832),(717,111225787599531549472981037),(718,15301681255),(719,1153043565162791008),(720,9445732885816805687392),(721,1157564758318645345),(722,1153042464845856864),(726,125358553464919),(729,4686036009554082070588),(730,1153060608197230765),(732,1107986675685179539),(733,13134568226422339960868),(735,1148520721666203795),(736,1085496168426414285),(741,206716709871720),(742,68626385287536469585213308722051694630),(743,1126020867551830118),(747,135255903486054),(748,126035128849273408454991901),(749,1108016363505762406),(750,108863933407334),(751,132507057823788),(752,38388006967746293205008432),(754,16175112236),(755,38387674926352966432956457),(757,314474553190503115132842237993),(761,107599010140682713744089156),(762,15532680989749402771497),(767,8412273798946702917660),(771,128657491853511),(772,1148557008100139191),(773,125358621139092),(774,1333122667527872519),(777,132506923090022),(778,132506520092744),(779,1139541012482949164),(782,12482945082),(783,16980090924),(785,107598678072269438676475945),(788,2535588436701454072000250395361312),(794,9224425999028509573298),(797,125358621261972),(802,8744788135112649056320),(804,12550570028),(805,9445818459157528420528),(812,1720444884026351671),(814,1153060609002799148),(815,1135039063399366701),(819,463034308748542144226026512425),(822,139100570279980),(827,9335178533710396620896),(828,13503521126143666995246),(829,311994743918519630106273644550),(830,9335137999113988604031),(831,132507192090726),(834,9408924975958381281376),(835,132507191599206),(837,140203773485158),(838,837755300987019325),(839,140203772993638),(840,16577388646),(841,1144046262788374702),(842,77380624486822979906961511),(844,9334876745793702002716),(846,292188912289375497845217796137),(847,4612235519711582675004),(864,14020088511400132485149),(870,16107044949),(872,16577650790),(876,127243944051482240049889330),(888,1148519072331571369),(890,1085496715027341408),(895,237708971094869592689223008262),(896,16980418604),(898,124826092412252981700476978),(899,14362869824),(901,17114783846),(904,140203907399782),(905,16913186940),(907,11275149415),(914,15302566072),(915,34440200619001624468454884728333043203516397887494),(925,1130529414847176891),(931,1711436585126035516),(933,135254628802747),(950,37783211944467164268257309),(957,1153061708313116862),(958,140200551833744),(961,141304359002208),(963,141304358903904),(965,141304358510688),(966,141304224686176),(968,141304224292960),(969,141303418986592),(970,1139532208202743836),(973,1720444882952609847),(974,4686036001304456126505),(977,1107991623957405862),(979,38388006913682203868504096),(980,1441187618846138397),(981,1841997538375368710),(982,12550643860),(983,117110606282909),(984,3481897),(985,3547421),(989,3252489),(993,4237577169922017671572752252058418906726113286),(994,1765436344710070278),(995,262470492258837264976979705860),(997,8855464092652247294036),(998,12617851028),(999,3481959),(1000,3481969),(1001,1032479775680835256241600561188),(1003,38388006981253791136276509),(1008,3350811),(1009,3416349),(1010,118209782366356),(1011,7646782895129870203403650676015164),(1013,124829523920987902293008439),(1016,3350821),(1017,1126018118638256230),(1018,3252519),(1019,9298118383236686299260),(1020,1026941675614929037),(1025,3547433),(1026,13134604257418583777347),(1028,3416365),(1031,3547437),(1033,1148555358363099314),(1034,517282369375246297799777173281673635405830),(1037,3416379),(1038,1108007568553976006),(1040,3449143),(1043,3383611),(1046,8782585447488825119798252865511430),(1047,12953542840),(1048,16577757397),(1055,1769972933713297474),(1060,1148547663123529830),(1062,277332120402588647808542720046),(1063,1837526928123854914),(1065,3318111),(1066,262470491963644309505084358662),(1067,10872832072),(1068,8892267498364174385248),(1072,9445872513898264363104),(1073,77380661420849021799030880),(1074,37783433377474536360345636),(1078,92369849565224),(1082,3514721),(1083,139650594701438),(1086,37783212016544551729963044),(1087,3449189),(1088,3121509),(1090,4103509998749566693001990584835884055947100166),(1092,125355198398564),(1094,89070912028700),(1098,4686036004056255012893),(1099,117658617004118),(1101,1108005918950777010),(1105,116559105376340),(1106,1148557009375182950),(1107,435579043897361967101744708191226041860102),(1108,16912449621),(1110,138549337931900),(1115,29015916919841163728519174),(1119,527419282005045557404830629916),(1120,519972560624373217060128007931353023217730),(1128,16980074679),(1129,1053962173263904832),(1132,107602810525747365972279332),(1135,881448370989410184924271812644),(1137,1108018015256232038),(1139,990909026882715794),(1141,9076883580981200863334),(1143,842268249416818790),(1145,1053962173800874068),(1146,114856365353375246322589756),(1148,990909029164671124),(1149,138003005153428),(1151,1085496715363328102),(1152,11437445232199628939305),(1153,15089873537195483340806),(1154,1153061708111528038),(1156,72844569857852184036704358),(1159,5192928284428645720630662182641760),(1160,9408668240540567994470),(1162,7047274537),(1163,999899729503109192),(1164,7010591510958326489190),(1166,8744783632613942902932),(1170,1108016361559580774),(1179,1108014715043799218),(1180,517282369375147248391350043935178219560966),(1185,1108018015256494182),(1189,8412580083309285474341),(1194,122060220809366),(1196,277313379838514095941922979846),(1197,517249969260242969977534498565568367673350),(1200,2576128490155725788161253572739078),(1210,139102651064416),(1218,15053106174029839482925),(1225,132504104607902),(1233,140203907137638),(1239,102265454215226),(1242,9445881521097653338208),(1252,140200686117008),(1258,132506520862933),(1260,1085493419110473824),(1265,106115691372688),(1266,106114751766686),(1267,5132036482219309250750152371396672),(1270,1139499775965519937),(1272,1693493106324774953),(1273,117110941679766),(1274,14430150839),(1276,85838345315541998721253396),(1277,140754468700347),(1278,959355790870675484),(1280,1396185707433091110),(1282,17047150718),(1284,837764099160416317),(1286,9445818439364976763040),(1289,9335106465118758625376),(1291,1071965574308061286),(1295,77078356178937174299410460),(1296,132503030800542),(1297,277332120513260106701752254508),(1299,9445818464105330450590),(1302,37783285762968656699195421),(1303,819752450236145826),(1304,37783285817033295053414429),(1306,940942028866989159237881798692),(1309,8892330557007442739296),(1310,1067479020399337635),(1320,131403519107230),(1325,1745080),(1326,116561185243194),(1327,9445818455306016006240),(1333,106114751733918),(1334,954865935876522028),(1340,1753185),(1341,2535588436701453954906659748028422),(1342,1720444885033271358),(1343,106114550341728),(1348,55617339989819574940057736),(1349,2535603292888877971567018068181004),(1351,3121529),(1353,77380144857966262831390878),(1356,4612235522460361752636),(1357,864796144299327633),(1358,1876077),(1361,1532061),(1362,17247936584),(1363,16980517093),(1365,14295695538),(1366,16980598910),(1367,3547457),(1368,6789226060330094608456),(1370,257511175429753319072771342344),(1371,3088705),(1373,1499284),(1375,1745079),(1376,3383607),(1378,314474552895139031122719350822),(1379,1876180),(1381,3383655),(1384,14765695123),(1385,101166882300049),(1387,3416445),(1388,1135037413527871660),(1389,1715907196317302816),(1390,140204713017537),(1391,38388006967746842961027101),(1394,1080994217999425708),(1395,35667481097691519665963040),(1397,206716575596648),(1398,14295728297),(1400,531481387657101348),(1401,13134644792563807584292),(1402,139104731414715),(1406,14295728306),(1407,3449209),(1409,1139545958205816994),(1410,3383679),(1411,14161477780),(1413,11806353092075317469213),(1414,117110606332051),(1416,2535603292889062664220725840674864),(1420,9445602263834016809136),(1421,1139531116543770772),(1422,105565734117440),(1423,18611443541021799205431631442608496683),(1424,15772459181),(1425,11843341154166113714198),(1426,117112082432069),(1427,124829523920987906051104823),(1429,139102516682930),(1430,12617973923),(1434,12617801876),(1435,12415664168),(1437,1157564200911634496),(1438,1067474072261730452),(1442,113945944534679554886213691),(1444,12953550995),(1445,12617973907),(1446,1148539965200285846),(1448,139101174431922),(1449,1135009364772757533),(1450,1126004372998037658),(1451,3416421),(1454,117107921231941),(1460,14020088509750529458235),(1461,35667591791666760671166496),(1463,14020097521898190503981),(1465,1053962173263855674),(1466,14295646377),(1468,117109599527069),(1471,14020088508101597437981),(1472,1153060609606656197),(1473,1085468676877262984),(1476,139100167708820),(1478,117660629770304),(1479,314474553190480612527532630071),(1480,14429905044),(1486,4361245471976712211351414044901436),(1487,120960709206164),(1488,139102651064477),(1489,14295728311),(1491,68915856110023666653724709),(1493,864786247083860032),(1496,9224444023324234211503),(1498,1711436584052031539),(1501,9482765981148183789652),(1506,14020097521899197530172),(1508,10469777436),(1511,10469679132),(1512,14765695186),(1515,14362574876),(1516,85769491128348),(1517,828755250907365521),(1518,11806488200064943972400),(1519,16106987561),(1521,9335137998565373460582),(1524,1153027620230996113),(1527,626473226376195468948147683476),(1529,64684320570954235660877969),(1530,9335119974268372779052),(1531,1396215947962236935),(1532,120960574783636),(1533,37783211994006760169332784),(1535,11437445230550093021225),(1540,128657491853384),(1542,176479200387127),(1544,11437445230550092947478),(1547,1711436585059000380),(1548,767606849055217928368432660498),(1550,114852638899398225428971549),(1551,257522660409556646080314417160),(1554,17046683733),(1559,16846127317),(1560,13208440776058035019846),(1561,14020088513050473963580),(1563,2535588436701712380475322606780464),(1565,103916398542876),(1566,309517654655852345188011106340),(1569,14020088509751603241019),(1570,14161510548),(1571,116560850518100),(1577,11611218077),(1583,14093884498194169839678),(1588,1693418338862899241),(1590,111225344855152483302449200),(1591,1053962173935091798),(1599,11437841605045889982514),(1600,135254830145683),(1601,7971754542700766831703168538165252),(1602,9445602263833278488736),(1604,9298154428528259072029),(1605,137455463973027),(1606,1126035160867332242),(1608,14362787959),(1611,14020097521899197399100),(1617,92366023991336),(1620,38388007008285837147045980),(1621,38388006945207401595723824),(1622,4686036008454570442844),(1626,1053963823134769180),(1629,1693485409206435881),(1631,139099832082580),(1636,1693422187287814185),(1637,572025879401398364),(1638,911162256478245238453284905005),(1642,138550478782588),(1643,2875675),(1645,77380587498735047969079340),(1646,1697925786243924028),(1647,117110941909170),(1648,139104060407995),(1651,1153060609606779073),(1655,14093884496544566927422),(1659,8412679162495584509989),(1660,1053962173263822902),(1663,14429962423),(1664,1080992568060772464),(1667,15301746793),(1668,12953551031),(1669,16980123831),(1671,126035128849273409461657641),(1672,111225344855148633400934441),(1673,16107995241),(1674,14093884491596093202491),(1675,1053962173263708200),(1676,15369535597),(1677,12617678995),(1679,14093884494345543311407),(1680,14093884494344469569567),(1682,14093884496544901898271),(1684,11806208974139200757801),(1688,855786196063404090),(1689,139100904849436),(1692,1157564200911765600),(1693,1139541013222342768),(1695,139100905013276),(1696,124828306039557326075617339),(1697,11806488200064876781609),(1699,864785694038827049),(1700,9335119940178143903772),(1705,1139548708125802560),(1710,954825249919762513),(1711,1135035763589218428),(1712,140200686051494),(1713,16912900220),(1715,11275214953),(1716,1697892797807820848),(1719,116560850395220),(1721,11806425149670160572433),(1722,106115556016156),(1723,9482653343878499565664),(1726,131953409015920),(1731,1466426),(1734,11806488200064943906857),(1735,386269332112014665571836854288),(1737,103366442369096),(1738,1711436583582261277),(1739,10920972448372451778596),(1744,15301681193),(1745,137455464046739),(1747,2535603292889062637183731960750121),(1750,9445818439364708245664),(1752,309521885896220999688657412137),(1753,1507475),(1755,2576175539736601717350269737992240),(1760,14295720109),(1761,35063018196911195072864297),(1763,118211795796151),(1765,1026941675615437004),(1772,12550865069),(1774,1153054011731837073),(1776,11806353092076122857503),(1777,1135009372893569078),(1778,139100771770537),(1779,77380587467207651419963436),(1780,117660227018810),(1781,12483207226),(1782,120960574709908),(1788,125358621474964),(1789,15302582485),(1790,15302287460),(1791,1126035161202991282),(1792,1144036915530088609),(1794,103912170799148),(1795,1153060607526346940),(1801,14765711573),(1805,11806479192865823391789),(1806,12953510061),(1808,309521886228262383120697229360),(1809,14020088509751939129404),(1811,990909030103941189),(1815,11806353092076122742801),(1819,14020088509750865256508),(1820,101166882299943),(1821,10920981424784978264072),(1824,1053962173263798330),(1825,14020088509751536091181),(1826,206715971493929),(1828,9408668240540568248489),(1829,1053967671761666148),(1831,11806425149670160785455),(1835,572025879401398332),(1838,206715971502135),(1839,1085497817693896828),(1846,1333157856262234119),(1848,12349448349),(1853,9408965512754818982063),(1858,14020097521898190544941),(1859,1466422),(1864,963873686699524182),(1867,4320673225129173158221870147584060),(1868,105565129949248),(1869,7084252354570109820987),(1871,11806353092076055748637),(1873,9076626847213796245663),(1882,15302566098),(1885,124826276812127627341389865),(1886,9076667383459068919958),(1887,139101174309027),(1888,89464348038147043567673352),(1892,14020088501504527933500),(1893,9371972910221762240575),(1894,41543243233435992865833255967204278317),(1895,14295720093),(1896,12214607926),(1898,12617998484),(1901,309521885785355860172880551948),(1902,1153054011731583152),(1904,9408947495604309090479),(1906,12214509622),(1909,17046683745),(1911,1711436585864364092),(1912,1153060609606656188),(1913,107599010140684363212816420),(1914,14295728312),(1918,463926292661215268),(1922,1026937274548166740),(1924,15975348768584749072392),(1931,16912449633),(1932,12617965716),(1936,138550679871542),(1940,1711437685778513980),(1941,11806208974138261184544),(1943,115762506486913437879214140),(1946,11806479210458210877469),(1948,1144031411796656172),(1950,16913301621),(1952,12282306708),(1953,14295687337),(1958,16912392289),(1959,9335106465116342353948),(1960,11806208965891655467037),(1961,29017208250474767954706438),(1962,13134644787066249257001),(1966,14227873876),(1967,1736801),(1971,15302557813),(1972,6936795508219356651583),(1973,9335178522163913654445),(1974,12550865044),(1976,837769594772398143),(1982,76473450488741795449864232),(1983,16980041901),(1984,11806479192865823367209),(1989,626454486254937346588199591964),(1990,12885696576),(1992,11806208975237772812317),(1994,1026913630484267036),(2005,1693418338862800937),(2006,11275083816),(2008,9445872508950931939516),(2014,107598678076772488548032553),(2016,138552827412565),(2017,13208400242012188368963),(2018,103366643753004),(2028,10847144907794861588519),(2037,1139548708125507612)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2478501 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9ec01dc15f1291 0x2b045ff81c31402 0x2b5c6ca88b1057e 0x1a145c6406b9166) (w 0x2cd45d540a18cd2 0x276c2ad80a506e2 0x365449780c70142 0x1ba403588b315ae)) (q (w 0x2b044808bff06f6 0x28600082bf1162 0x2944c9855b1289 0x1dec02f85810ae6) (w 0x6543c5831902be 0x4334806b0142 0xafc5608bff06f6 0x2b5c6ca88b10dd2))) (q (q (w 0x14d40b1405f9166 0x48c3a187450c0a 0x292a035c723068e 0x286500827b014e) (w 0x169407a80970081 0x27ca020c5490192 0x25e3c58031032a 0x276c0f68b791a8d)) (q (w 0x2b443c3803707fa 0x62c02084db01ea 0x274449780c70a92 0x22f440181e3012e) (w 0x22c456082f5019e 0x138c3824041857e 0x140d08c190ba6 0x6c3ea87f10372)))) (q (q (q (w 0x1a6c41f884f03ce 0x1d0c711855b021a 0xd1c091806b1866 0x350402f80a10082) (w 0x42f786e90e46 0x2b5c45e88031596 0x28041c789011166 0x2b040e182f517fe)) (q (w 0xafc37e82eb1162 0x4bc07389e6800b 0x27444ee872d0f06 0x17e0f182eb012e) (w 0x1ae59d878b13b9 0x2b0415f80b317fd 0x15b402f8fc11162 0x15bc37e82f5019e))) (q (q (w 0x2804002806b0ef6 0x433489010386 0x22c45608bff06f6 0x17c2b78b8d057e) (w 0x19a4035877b0ada 0xdec50089010002 0x2b0417a80cf17fe 0x1bf40e182bf1162)) (q (w 0x13b453a405f800a 0x70c500805f04f6 0x22c45608bff06f6 0x28c2002c005057e) (w 0x30c473405f8dd2 0x174a035c0cd16f2 0xea04bc3f707f6 0x70c0028a0100be))))) (q (q (q (q (w 0x2ffc13d86fd0bde 0xee15f88b11582 0x9ea050c4fd0009 0x292c15f8bff0936) (w 0x2840e18ac11402 0x2b04500803b14ea 0x292201dc1c31162 0x2b0448089dd014e)) (q (w 0x28637e85ef00be 0x1456089011f19 0x28403880b39162 0x22c45608bff06f6) (w 0x13f401d8005057e 0x2e844e9403b800a 0x24bc27e84f713a2 0x14040af893480e3))) (q (q (w 0x16002803b0166 0x2d2459683fd0a59 0x292201dc319188e 0x1bb418c836914b6) (w 0x1c64376803b0dd2 0xee2f786fd000a 0x17fa050c7830061 0xdcc74f829d06aa)) (q (w 0x3c456080a51066 0x1bac37486ed1202 0x1427b86fd0e32 0xec4e580cb0bde) (w 0x32c5c440b38a02 0x275c08782e68187 0x37b406180a501e2 0x1bac05985470196)))) (q (q (q (w 0x17bc00286fd0e32 0x19bc52540b38076 0xc47ae87831776 0x1c6437680010166) (w 0x2ce2f786fd000a 0x1ea4190819f0435 0x29d414e8675067e 0x7ac70981dd0a92)) (q (w 0x13e42148a55183e 0x174c20c8f4d1436 0x206c3d887cf1066 0xdf440f88231582) (w 0x277448f8a491202 0x1bb4374803b0166 0x1438c86c30d8a 0x70c2f786fd057e))) (q (q (w 0x20cc7c840058002 0x2ce33780008077 0x29206ac3fd09ad 0x16d405240e7841e) (w 0x48e06c80f681e3 0x4a601a81c70b3d 0xb9200bcb2d002d 0x31c09c81639afa)) (q (w 0x90c05241818636 0xde41128086833f 0x269426a854714e2 0x246c0658f43160e) (w 0x27040c081e313fe 0x1bc44d241a193b6 0x29c41bc8225010e 0x27040f189ff1236)))))) (q (q (q (q (q (w 0xd20c0c9db0302 0x152c1bf81b98956 0x15bc4da809b1536 0x13d452980f90e1a) (w 0x29cc0c083431a72 0x68452389db00ba 0xc6c00b41818636 0x32c0b140178302)) (q (w 0x291a0b1c31b0272 0x5e00b816309fa 0x296a0b1c6cd148d 0x5c0b18181862e) (w 0x6866fd8a52802f 0xb3427f8b75148d 0x218a00bca19002e 0xe1c33d41c78e1a))) (q (q (w 0x7ae0008bff08f6 0x1bb46ca8a8f1cb9 0x86e1b880a4841f 0x292121c2a70149) (w 0xd640524247854a 0x9a61b080a484a7 0x29213dc6570149 0x194c05242a58ca2)) (q (w 0xab632080a4854f 0x292195c22506f1 0x89410e43438cb6 0xade11282b6843b) (w 0x14a15ac2250569 0x84c0524053844a 0xd5611286608427 0x2921acc2250cc9)))) (q (q (q (w 0x8fc05243618c8e 0xd8e1128662847f 0x29210ac2150149 0x8dc05242ab8556) (w 0xd965c180a4846f 0x28221b8ccbf0149 0x27940524373844a 0xdfe1128d4686f3)) (q (w 0x2921d1c22519ed 0x376405243c79b82 0xf9e6d680a4879f 0x2921fbce1d0149) (w 0xf0c052441796aa 0x106651e80a48787 0x29220ece710149 0x314c05244239efe))) (q (q (w 0x10a659080a4884f 0x292218c2251295 0x191405244379512 0x11a611288f488b7) (w 0x29223dc22515b1 0x23fc05244898912 0x12ae47780a48917 0x29214ac2950149)) (q (w 0x89424240118022 0x4de09b80a4890b 0x2920dac1b50149 0x2a4c05244b39ed6) (w 0xdde1bb80a489c3 0x15a02ac22500a9 0x8945724057844a 0x89611283a889c7))))) (q (q (q (q (w 0x292154c2a90149 0x30c052406b80d6 0x11c423a84d2814b 0xea620c85c28187) (w 0x18a220cc3411d35 0xe32274c6ef051a 0xe3637082530022 0x26aa149cb350525)) (q (w 0x1862296c253005a 0x5c4b34215842a 0x254c0e189908ad7 0x2d458c4571812e) (w 0xacc1d040b587d6 0x2d61a880b51632 0x41a076c90301d9 0x1cc467340d381a6))) (q (q (w 0xe840cb836a820f 0x120c70085a486d7 0xe8620a84450942 0x134a2bcc7ab1309) (w 0x128432543a18742 0x16061a58f2a89a7 0xb9a2c7c1550ad1 0x1f4a062c2d1018a)) (q (w 0x16560d98633069e 0x19742a78b2b0871 0x1cbc3988aad0dc6 0x16be152861f0eb2) (w 0xc642c4801907cd 0x1d64398865d0552 0x662d782a50c3e 0xc00c84fd1425)))) (q (q (q (w 0x3c4556872f0b5e 0xa9432e861f0eb2 0x30cc44088de8007 0x92200cc6ef0c4e) (w 0xd2c68740f185c6 0x162613883908553 0xc1a2d7cc6d1269 0xb4444645b58ada)) (q (w 0x17fe13c8ec08ba7 0x181619d8f8b125d 0x1382314c6d117ad 0xc1c2b982a70942) (w 0xefc482877b0e6e 0x24d21dfc7870612 0x3d0c49d462d8c02 0x18a449b4639979e))) (q (q (w 0xd8c1668f6d099e 0x11c434b82490656 0x2f3c49d85c70b86 0x4d40ea892a86c7) (w 0x94c11f892d03ee 0x24c446e873f06c6 0x170c5ec8249125e 0xa7211fcbcf1276)) (q (w 0x6fc4958441156e 0x88422f8287125a 0x92419d823f128e 0x6fe4978bcf1276) (w 0x24aa11fcc0d0881 0xa1c496823f0c72 0xcec4a3822106ba 0x24bc5e7893b0492))))))) (q (q (q (q (q (q (w 0x4420dfc1bf1282 0xa1c31c892b0dfa 0x2f3c497893111ba 0x24aa1b1c1bf17b2) (w 0x94c49681351e86 0x23745ec81bf06c6 0x24ec124892f1262 0x21c49641bf979e)) (q (w 0x4dc12983639256 0x78c49888dd0442 0x32d417d4137928a 0x2b0417881bb11c6) (w 0xafc37e829d1162 0x24ec39f862906fa 0x5642eb4471979e 0x24640ea827d02ca))) (q (q (w 0x11c449586910596 0x4dc4a2892d0656 0x2f3c49d8249037e 0x2f3c49d840d125e) (w 0x25142fe8458826f 0x252439c80ed074e 0x237437e8bdd04ea 0x22cc56b8bcf1262)) (q (w 0xdec2c086e904fe 0xa7445e8aaf1f02 0x9fc2fe872682b3 0x22f45578f810dd2) (w 0x133c21982ee82cb 0x2754172873b09a2 0x24ec68789410b8e 0xb3414e88b3179e)))) (q (q (q (w 0x1a440b289450c5a 0xd744a381591256 0x2f3c49888dd0676 0x59616682e1053a) (w 0xb2c5e78aab1275 0x9f62da832c837f 0xb8613f8d690539 0xb841be81bf1255)) (q (w 0x24bc0b2892d06e6 0x21520b2c137124e 0xefc0dfce371c5e 0x34a446e837b0702) (w 0x310c23188bd155e 0x22cc56b87230e8a 0xa745a289490dd2 0x38dc6c742ef9262))) (q (q (w 0x118c45e8aaf023e 0x2b5c39187451886 0xcb6374829d1166 0xef43be84a709c1) (w 0xa2c19683bf0f0e 0x250460b82ef07a2 0x2abc69485e50612 0x2b5c621861b117a)) (q (w 0x10b449586e91166 0xa745a2894911ba 0x170c4a0428b9262 0x186c14589451866) (w 0x1ba449687231886 0x92411082530676 0xa744598ad702ca 0x24ec4978137124e))))) (q (q (q (q (w 0xc3c4954137979e 0x22f4557844102cb 0x24aa177c28d053a 0x2f3c49d837d157e) (w 0x212413385d6865b 0x1d747a786050d16 0x2f3c4a4870b0e5a 0x10644a3833b03c6)) (q (w 0x24bc09b892d05de 0xe0412289348703 0x24bc09b892d05de 0x1bf41c742458c36) (w 0x22c456086051256 0x24b420c8947053a 0x24ec2d788be8703 0xa7445c87d1179e))) (q (q (w 0x106419d828d0bfa 0x4dc497892d05de 0x34942c288b6877f 0xefc37b87290ed2) (w 0xe0412286a90112 0x2c1446e832d07ae 0x1f4445e8aaf1162 0xa342fe829d1172)) (q (w 0x24b4497813705de 0x25145e7893b078e 0x22418d89268113 0xc344934089826e) (w 0xcf424082ef1256 0x91614e88bd155e 0xbbe5e780cb1275 0x1ba470d8bd90e4d)))) (q (q (q (w 0x2abc5e7893111ba 0xcb6143829d117a 0x24b41968303128d 0x24bc4a28089048a) (w 0x22609b8bcf1276 0x24b41ae8159128d 0xb840b2833b06fa 0x59609b892f0676)) (q (w 0xdec1c188a51291 0x3b54496837305c2 0x249c5e7893b0196 0x56449642458636) (w 0x24aa0acc34b06fa 0x3e040ac82e19e32 0x249c0b28245128e 0xa7445e8aaf0636))) (q (q (w 0x24bc0658089026e 0x24ea0accbcf1276 0xa2a0b2cbcf078e 0x24bc0b2892d0d1a) (w 0x5964a381590112 0x249c18683c706c5 0x24c446e894702ca 0x4dc4978bcf1276)) (q (w 0x5960ac80890d2e 0x24b41b784af1291 0x4dc14e88b1078e 0x5941528bcf1276) (w 0x24ac314808902b2 0x24f425b824c826f 0x1e043c6894909ee 0x2f3c49d892d0006)))))) (q (q (q (q (q (w 0x17944a085f90dfa 0x122c65a8488848b 0x59412282a50e7e 0x2f3c49d808902b2) (w 0x24ec69980cb05c2 0x2260b28159179e 0x5940448699026d 0x75c4d1408982b2)) (q (w 0x5663c1812e826f 0x1bc0ee84f91279 0x2f3c49d8165926a 0xd7411841d78112) (w 0x1f4468a86a3125a 0xa7445888b9160a 0xa1c0eb89490cde 0x1e5433b89450bd2))) (q (q (w 0x24bc0448bcf08fe 0x147c7098bd683bb 0x1ba45e7893b192e 0x24bc0ee89470696) (w 0x4420eec8b315ae 0x1be42f48231850e 0x24ec0b28948848b 0x22414e81dd179e)) (q (w 0x2f3c55f893a82cb 0x914721867a83bb 0x251c1c483850dd2 0xd7471783d11bc2) (w 0x24b416682e70676 0x237413f89010002 0x5945e780891262 0x22f455788b11582)))) (q (q (q (w 0x24bc14e88b315ae 0x59617781dd1256 0xcac2408aa71289 0xc6c1748f6d125a) (w 0x24ac1778165124e 0xa7445e8aaf03ba 0x17944a24165925e 0xdc4062888c83bb)) (q (w 0x17a409a89470442 0x3d04496892b03ba 0x24bc49888dd0c92 0x5945e7893b0112) (w 0x1ba454e8c4283bb 0x24ac16582e70442 0x2b5c324892d000a 0x774493829d1166))) (q (q (w 0x32c0b2892f0112 0x24aa0b2cbcf1276 0xf1c55d892d026a 0x178c497893111ba) (w 0x32c04481651282 0xb9a0eecbcf1276 0x7741108b350ba6 0x7765e7893b0196)) (q (w 0x1312110c4b90719 0xd2c0cd42458dd6 0x75e5e481d68337 0xe0c3c689fb1259) (w 0x8ac14381f5128a 0x1bac04485e30df2 0x251c5e4879516ae 0xa744598ad71d0a))))) (q (q (q (q (w 0x25040eb894903ba 0x8ae5e7892f02ca 0x186c6f28fbd124d 0x2241b9824d99c2) (w 0x2f243ca8b570dd6 0x22cc56b8e85128e 0x5944a081dd053a 0x24bc1c4892b179e)) (q (w 0xf5c12581d71292 0xa7445e8aaf0456 0x934044422b925e 0x2f243ca8b570dd6) (w 0x24b41c4892b179e 0x2b5c74289470706 0x25240ee829d1166 0x24bc0b2894103ae))) (q (q (w 0x1e542ae859e8497 0x33344a2878d179e 0x251c2f188b90fa2 0xa744598ad71d0a) (w 0x24bc0b2894103ba 0x25245e4822b02da 0x24b2115c08903ae 0x1c6c394886106ba)) (q (w 0x2f3c49d822b0ed2 0x92c4588b050df2 0x1f4466689450f1a 0x2f2404485e31172) (w 0x22cc56b8e85128e 0x75c4a481dd053a 0x22649781651282 0x12720b2cd750491)))) (q (q (q (w 0x2bc17141d78196 0x22cc56b83cb1aea 0x2be04486e9053a 0x77666f82cf0ba5) (w 0x2bc5e7893b0112 0x1e4c1b583e4815f 0x2bc38089468457 0x14043c8812e8497)) (q (w 0x24d45e7893b0112 0x2bc4a3847f0c86 0xa2e24b8934849b 0x2241ab8bc907bd) (w 0x251c5e7893b08fe 0xc9404442a5815e 0x2212170c0af128e 0x140c17082830bfa))) (q (q (w 0xc1c37b8d211a3e 0x186c32a8d491292 0xf7c207875d0f0a 0x2c14044893111ba) (w 0xa7445c87d11162 0xca4125847f0b62 0x251c5e7893b049a 0x34fc152892d015e)) (q (w 0x2241e580af128e 0x251c7aa8308815f 0x249c2b986090ef6 0x2d5c29b82af1326) (w 0x2bc4a0829d1166 0x92e04483ab0f12 0x9ac126c30b05f9 0x9ae12580890756)))))))) (q (q (q (q (q (q (q (w 0x22412583ab0499 0x3ef40ec89a2849b 0x39ec1e2861b054e 0xa744598b57049a) (w 0x1c3c05789410dd6 0x9ac2b683070942 0x39220ecc0890782 0xeac18882ff1dc2)) (q (w 0x764493424d8e1e 0x766044824b049a 0x2f3c3968d3f143d 0x268a125c0890796) (w 0x2b047aa83a718fe 0xa744598b571162 0x25040ec892b0dfa 0x9361258947015e))) (q (q (w 0x2ffc15382ad04f9 0x22c4560837b011e 0x24ac0448789053a 0x102047c24d03b2) (w 0xafc04783a70386 0x22414e83cb179e 0x17e40ec892b0dfa 0x1252020c0af1282)) (q (w 0xfb47aa8a7f01ce 0x2d5c1d283510766 0x2bc4a0829d1166 0x92c4a380890f12) (w 0xf6c06183c4811f 0x1cd418384a10a8a 0x24b402086e10e6e 0x2245e7893b011e)))) (q (q (q (w 0x15cc184877a8083 0xacc4c98f551392 0x92c4a380410a6e 0x250414e88b316ae) (w 0x1060448789015e 0x10449382af0b25 0xc745ed408f8112 0x29fc15f82f3019e)) (q (w 0xe941d689c9125a 0x104493808f06f6 0x2240ec892b0dfa 0x140414e88b11582) (w 0x8042ab4041926a 0x35d41fb819f1256 0x1d0c5b7861b0a6e 0x1bac45888270112))) (q (q (w 0x250402089490e52 0xa744598ad7015e 0x24ec19d81dc811f 0x23e0478089179e) (w 0x1cbc7f58cb51f61 0x251c3c78bcf1276 0x18fc65a40c38112 0x24ec06187590eb6)) (q (w 0x2244a3878f179e 0xf2c04789471a7e 0x2dbc4a3408f8112 0x22419d835706a6) (w 0x250414e88b315ae 0x24b40208949015e 0xc640444041811e 0x24ec0208248811f))))) (q (q (q (q (w 0x522020c08f179e 0x5ac49381890516 0x17c414e88b90fa2 0x25040208945179e) (w 0x2f144a3408f815e 0x18ac047833b06d2 0xa744598ad70112 0x251405789410dd6)) (q (w 0x35d40ee408f8082 0x24ec044808f0187 0xf540b2408f979e 0x24ec1858d610376) (w 0x22f44018089179e 0x25140578941053a 0x23e04789490082 0x24ac03680c31275))) (q (q (w 0x1044a28bcf011e 0x22446e80af1282 0x53418b80f0811f 0x251405780890796) (w 0x1065e7893b0082 0x106020808f124d 0x2cda044c34716d1 0x2ec0e4408f8796)) (q (w 0xf546cb8623035e 0x22f4459880316ae 0x102057c62b0366 0x4d479c40bb82be) (w 0x28144d48a071246 0x30e0ae896b0bf2 0x102078c54b0965 0xc6443b4149831e)))) (q (q (q (w 0xcec77a414d805a 0x17e418c814d1a1e 0x29d44f888b314d2 0x28740bf815d12d6) (w 0x17e415480c282bf 0x5744b589f11166 0x57c4ef8c251496 0x2182061ca7514d2)) (q (w 0x158c061415f9a72 0x2fba0b2ca4b0196 0x4bc6f6864f0c7e 0x14042a38d39155a) (w 0x154c035416b8d2e 0x8fc19f806b8082 0x5ac539828d00da 0x292c0658165138a))) (q (q (w 0x30c50e8a691246 0x57450289a912d6 0x292a0b2ca1d09fe 0x5944ef8369005e) (w 0x141a017cc250186 0x309452585471c26 0x9fc07640c39dd6 0x3b6374858104ea)) (q (w 0x248c21687ad1389 0x30c53a89f1140e 0x28144d48041018e 0x7fa0b2c15d12d6) (w 0x5944ef83670632 0x170c01741658082 0x292c29987490c36 0x25ac4f888b315ae)))))) (q (q (q (q (q (w 0x1ba40b2834f02ba 0x55a0b5c0c314ea 0x32c0b541578632 0xd444e2872302ae) (w 0x29d40a6831910ee 0x1bf40f5414d8186 0x9d4162893882af 0x24e20b5c34d0bca)) (q (w 0x32c32482750476 0x29cc4e2816b1496 0x281c4918327085a 0x22f455786e9005e) (w 0x25ac4f888b315ae 0x5344ef834d02ba 0xbe0b280c314ea 0xbe0178a051351))) (q (q (w 0x30e141862f1a21 0x20520a6c5490081 0x393c08687c3070e 0x59641b88c902bb) (w 0x1020b5c0c90081 0x2fd43ac417f8316 0x336c2a5853b1aa6 0x63e21f88068317)) (q (w 0x2f20cfc0ab17e5 0x2b5c13a83d302de 0xd3445e88b3155e 0x72627c8956817b) (w 0x264c12d41d992be 0x214c27a856683bb 0x15d400941eb9132 0x1c341688c81066e)))) (q (q (q (w 0x13547d6854883ff 0x257425b8041019a 0x160c56d423f809a 0x135428f85490e8a) (w 0x8fe11f81d88493 0x17dc2b585e512c5 0x2bfc38c89570bf6 0x2e7c28f80891192)) (q (w 0x1ba411f804d12ba 0x25740e4895f0196 0x48439f832b009a 0x72618f83cb047e) (w 0x13dc4a689f512bd 0x2d32125c6e90eda 0x25342b784b701be 0x1bec37e802f12be))) (q (q (w 0x257412581c90dee 0x25a20e4c23f009a 0x1344ae81c912ea 0x25720e4cfad03b2) (w 0x317a0ecc04d157e 0xbc2ae83891e5e 0x257c06c81ff12aa 0x12ec26b846f09f2)) (q (w 0xd744b4833b15a2 0x1bf44ab81c9129e 0x257406581d9129a 0x276470940d9809a) (w 0x14942b584f912be 0x255c37487d70712 0x135c64583fc83ff 0x32c25b870d0497))))) (q (q (q (q (w 0x93427c895e849b 0x3640ff802f0e72 0x94c11f804d12ba 0x7244a7835d12d2) (w 0x3660ec894d12ae 0x2b5c2db8b5d0335 0x397436788b316ae 0x258c31985f71532)) (q (w 0x257419d80cb01b2 0x25a43748253009a 0x255c0e4894f06ba 0x3660ec894d0dfa) (w 0xf64293823b12b5 0x2f45578ad7070e 0x257205ec8bd1166 0x2544026819b814e))) (q (q (w 0x1ebc02040d981b2 0x30e06189da8393 0x76613f837f13b5 0x30e4e580c313b9) (w 0xffc27a81cb112d 0x152c63741cb8802 0x163435a41ff8a76 0x23431f878d0477)) (q (w 0x13fc508423f8c7e 0x71e3c6872d038e 0x3ba11fc681047d 0x56401881c709e6) (w 0x1e3411f86810c7e 0x152c46941c78e5a 0x26c51f423f8a76 0x3bc27c84ff00f2)))) (q (q (q (w 0x71c396878d121e 0x3be27c8c088137 0x26c2b7856d18de 0x23204dc64f038e) (w 0x232126c09b0a76 0x4c0e5426b8136 0x26c0ac88f3002a 0x56639681c7049a)) (q (w 0x56438680ef03fd 0x3be0e3824d04d6 0x26c077854b0119 0x302204dcadd011b) (w 0x151c03c80ef89fe 0x26c32781c70a76 0x1e34396808d19ce 0x114c077814080f3))) (q (q (w 0x23c12d408d8c9e 0x2d443718144811f 0x23618c808d0f1a 0x2ec204dc1951909) (w 0x6cc77e40ef8d06 0x18fc39781448283 0x3022046c78d011a 0x258a0acce4b0bee)) (q (w 0x258a0e3c5e30bde 0x72e6d089570bee 0x328a0ffcda112c5 0x844eb424d8bf2) (w 0x9f65c889d284d7 0x84145c4ff1395 0x18fc22384cd053b 0xc403c802f0f1a))))))) (q (q (q (q (q (q (w 0x1e34223863f099a 0x193c2508694854b 0x2343c682a50872 0xa965538079005e) (w 0x249450b86d1083d 0x8dc15a835d043a 0x2f8c35b8ddd04be 0x2343c682a50cfe)) (q (w 0x8de3c6872f0eb2 0x1284158805305ed 0xe4425182b480a7 0x97c34386b484bf) (w 0xc25082a500a6 0x284c3c6875f06ea 0x23455382370872 0x128435f8079005e))) (q (q (w 0x2343c682370872 0x30ba029c079005e 0x1e34029812f0a8e 0x1e4017808d0cfa) (w 0x2360e781aa80a7 0x5f4010828b0061 0x1e3429d8079005e 0x384c1d0423780a6)) (q (w 0x5f403c82370972 0x1e63c680530a76 0x14c398878d06bd 0x1cdc034405380f2) (w 0x82c082818e80d3 0xfaa03cc3210646 0xcba0bec31906a2 0xe4c3f5418f8be2)))) (q (q (q (w 0x3360668b9e8417 0x14fa060c0c110ad 0x114a11bc6dd0e52 0x97e09786550c86) (w 0x124c4c984d31811 0x1a4184841f00c2 0x8aa030c7930e22 0x28044d8806986a2)) (q (w 0x325c4618ac10632 0x18401785e5069e 0x1bb46d085ef009e 0x1860298a1b0a66) (w 0x26c41a883190455 0x1840298a1b041e 0x18044ca40619432 0x8ae1a585e4841f))) (q (q (w 0x24dc2e0873d1811 0xbc4fa805c854b 0x2842153c6011422 0x2a7456242b18c02) (w 0x14c50d85e50567 0x92453e42b5805e 0x8ac02080c91e5e 0xe24374871d0fae)) (q (w 0x12dc01782b50c2a 0xac4027860100ba 0x286401782a7041e 0x180450a85fd0c02) (w 0xd3402040c98bf2 0x147c2a48c97041f 0xacc2f28bde8493 0x13e017804f1b42))))) (q (q (q (q (w 0x2f7c153c0531435 0x32427b804f0c02 0x226a027c601132a 0x30479742b385a6) (w 0xacc4d883830ece 0x19a42e08c090972 0x8ac2ee84211286 0x1bdc3008bdf083e)) (q (w 0x13c34880c909ba 0x174017871d0bde 0x180430a404f805e 0x17f43008a19009e) (w 0x13e30085f9142a 0x3022060c5430081 0x2b1c6d040c98c7a 0x8ac05389ca8457))) (q (q (w 0x1fca027c04f0c02 0x397c538422b854a 0x11c13642a58a2e 0x1862136c2350466) (w 0xc646d942b384ce 0xc640168b2c856b 0x9b6140826c858b 0x1e4c506851307c9)) (q (w 0xf7404f42d38616 0xc6405a409f93c6 0x229c13c8854816b 0x50e0a1804085c3) (w 0x1352171c41d0081 0x26f2177c4b90a72 0x290c02a833d1d9e 0xd9c6fe87ae85ef)))) (q (q (q (w 0x15417b8bdc85fb 0x33426f8a4e85ef 0x1b0c363876905e6 0x2b045828aff18d2) (w 0x299417b8833106e 0x154029827f1d96 0xbc38184c305d6 0x33617e89d680ab)) (q (w 0x13c06685050b95 0x299c48989f7005e 0x4f464b40cd9e7a 0x275c4598ad709fa) (w 0x27dc48985cb0a0a 0x58c521804f005e 0x2ea179ca671e7a 0x275c17982f7869e))) (q (q (w 0xbc48985cb0a0a 0x27dc5338f3d009e 0x14c431b874085e7 0x1e7405a89bc85fb) (w 0x172c28289d70f26 0xbc4fb89130dd2 0x157428c42ff809e 0x147c3c982ff1182)) (q (w 0x1041a78c97183a 0x1cfc37b82f3019a 0x2b5c4588b050e3a 0x172c28289d71166) (w 0xbc4fb89130dd2 0x102179ca65009e 0x290c1a782ff819a 0x1bdc31b82fd0b66)))))) (q (q (q (q (q (w 0x2b5c38e86e90e7e 0x13c01785cb1166 0x141417b89d685fb 0xbc2e589f71226) (w 0x290a183c6e9009e 0xc1c113852705fe 0x22cc56b86e90e7e 0x89e027802f0b96)) (q (w 0x33452184fd0279 0x18941a787410082 0x1cfc53282f308d2 0x275c4598ad70e3a) (w 0x172c4fb89130a0a 0xbf4374804f005e 0xbdc2d940cd844e 0x14144eb80cd0c5e))) (q (q (w 0x244c4fb86e90b96 0x13e01786f7009e 0x3b2066c53b1d99 0x290a09ec8371192) (w 0x13dc27e8a4f1026 0xb34533804f0e72 0x2bfc6d08aea844f 0x3c22179ca670dfa)) (q (w 0x391433d88bd0102 0xecc00081c3038e 0x1d840f1891314ca 0xe640b28f5285ef) (w 0xdec1c382f70bfa 0xf4413a8e43137a 0x2324450847d1e56 0x244c4fb82f3106e)))) (q (q (q (w 0xd2c0278f3d04fe 0x89c4de404f94ce 0x208457f8e450072 0x299c79e804f027a) (w 0x285201cc91313ee 0x2a8c4de404f8a02 0x4f61a4833d0082 0x27ec77880cd0eb1)) (q (w 0x1ccc02982d70f06 0x32c59e40cd86ba 0xa8c02a84e31d9a 0x334017826b0a8e) (w 0x14c1e5873306ba 0x2ab202ac039009e 0x293c2e784b7164e 0x1a747b385470a42))) (q (q (w 0x14220837d1066 0x14c5328055137a 0x9fc01c813d009e 0x1e4c04d40398dfa) (w 0x15bc0174055855e 0x33614c89b68137 0x228a09ec787005d 0x16e4033803f086e)) (q (w 0x1c2c18a81d503e2 0x7563368a4882cb 0x228c25589b7026a 0x17dc4f589071b66) (w 0xbc0b2899b141e 0x596521831b00ba 0x1044518a7b03a9 0x1bac4f58907084e))))) (q (q (q (q (w 0xa520eac31b0272 0xb540e6824f1d46 0x736451870f062a 0x17401781d51336) (w 0x15520eaca430272 0x7c638680770aee 0x26dc0188e9f0f0d 0x7c2113c05d005e)) (q (w 0x1740178365007e 0x19a471c85d083e3 0x28fc0ce824703e2 0x109c020822709f2) (w 0x169c37c88a3141e 0x22f455788b11596 0x4e40e6899b1cba 0x58c2f1805d005e))) (q (q (w 0x5940ea831b0dd6 0x47c0df41659486 0xd0431886211a52 0x292453689b71886) (w 0x2b5c01887810f0e 0x391445e88b3155e 0x17401789eb120e 0x5944ae8a430dd6)) (q (w 0x61c06b80f6823f 0xb2c09b89111146 0x4d44cd80c7061e 0x26dc01887811492) (w 0x17401789eb120e 0x594782811f14da 0x305c764804a81af 0x1444cd404b8a4e)))) (q (q (q (w 0x232457f8e5d00a3 0x27e4096801f0096 0x3cd41bd841701fe 0x27ac55787b30762) (w 0x14bc1a681750dd6 0x7e02e802f0e72 0x22f446786c115d5 0x89c1bd80508097)) (q (w 0x12c557801f1e6a 0xc43c087871492 0x17401780d70082 0x5944ae8f051486) (w 0x28fc10b811a803f 0x63c46786fb155e 0x14637587231886 0xed42df83c31145))) (q (q (w 0x1444db873904a6 0x29ec1a6899b061e 0x27ac4838a490f96 0x290c375805d005e) (w 0x7c0b1816512ba 0xf0c10f88a281af 0x5d437e8ae706f6 0x6d416687831336)) (q (w 0x1cb439f828d0062 0x3de134805d005e 0x26dc01883770f05 0x17401780d701ee) (w 0x58c7828a430dd6 0x35e0b2895d003e 0x18c44c8d5d08d9 0x2b043e88177071e))))))))) (q (q (q (q (q (q (q (q (w 0x71445888b915ce 0x1bf4002844906fa 0xc43c1844b1336 0x1740178907136e) (w 0x18e536895d051a 0x4d41a080511335 0x18c52487cb019a 0x7c0b180d70082)) (q (w 0x241c0b2895d1e0a 0x10200fca4313d6 0x29243c18b0b0896 0x1b2436582390062) (w 0x266c11e80af18d2 0x1b421e81b3106e 0x17401789070bea 0x18ac14385f10dd6))) (q (q (w 0x3e2028c01f1486 0xbc050899b09ee 0x18e028895d00ba 0x1bf40a381750141) (w 0x290c375805d005e 0x18e031801f0692 0x257403181130081 0x3e44cd406380a2)) (q (w 0x241c08886fb0dfa 0x18c524828713d6 0x290c2f8805112ba 0x3d743c3401f803e) (w 0x58c02e802f0062 0xdd4020401f803e 0x7e563801e80a3 0x18e13f85fd0221)))) (q (q (q (w 0x2daa050c35b0081 0x2be37c85ef04fe 0x1702066c37d05e1 0x1e4408340d7888e) (w 0x4c402281a881ef 0x38dc17040ff8256 0x1fcc20f41079d92 0x44e3c1802e8223)) (q (w 0xba08fc54f0965 0x3784083412b8ada 0x1b745e84107982e 0x59620586fe826f) (w 0x5de1438d690891 0x23844a98135129d 0x83c3a3418792d2 0x27420cec51f0a92))) (q (q (w 0x27420dac9cb09fe 0x9547ec41bf803e 0x26600f8098838b 0xa920e6c2cd0441) (w 0x14ec07b41d58b62 0x7c61348fc481ef 0x42107c405037d 0x1be4578401185b2)) (q (w 0x636186818c842f 0x1f1a10fc71d0ecd 0x1c24069422187ea 0x89e23f825e81a7) (w 0x2fba066c2bf0199 0x1bac2fa423983f2 0x68e2fe81a2849f 0x27a02bc4c300ad))))) (q (q (q (q (w 0xd3428a409f87c2 0x896207822484ab 0x115212fc34505b5 0x1bac0a342698e06) (w 0x9ae1a687c2828f 0xba14ac6ef0ab1 0x1c3c01742998e72 0xb56386802e854b)) (q (w 0xba16bc735005d 0x1c2c01742d98e6e 0xb863c0802e85b7 0xba179c789005d) (w 0x1dcc01742f7876a 0xbfe184802e85fb 0xba183c681005d 0xeac01743098d12))) (q (q (w 0xc361d2802e8617 0xba188c68f005d 0xeec0174315877a 0xc7e1d6802e863b) (w 0xba192c3af005d 0xedc01743298772 0xcbe345802e865b 0xba19bc78b005d)) (q (w 0x1dec017433d8ae6 0xd5e3bb802e86a7 0xba1adc779005d 0x1dfc017435f8eea) (w 0xd8e3b0857c805f 0x1e5a1b5c7610d25 0x1d841e4436f8ec2 0xdd63b0857e86e7)))) (q (q (q (w 0x1021bbc7610b45 0x31c020410b8216 0xd9e1b38040818f 0x1021bfc5530081) (w 0x153402043818a7a 0x10610d8040871b 0x46208bc121022d 0x48419541198242)) (q (w 0x176c04d841e8243 0x53210dc32f06be 0x136a195c51f0b2a 0xd5a1d0c16b029a) (w 0x46419c43a585ee 0xe9e0b58b9e8673 0xeae0b5814d09a9 0x4561ae811513f5))) (q (q (w 0xeb625b809b12a9 0xebe4ed805313b9 0x1e3c02984fd0061 0xed62808c088767) (w 0x1d7c39783b78a9e 0xecc1b48053028a 0x18fc1da41458f1e 0x381c02981450c9e)) (q (w 0x5163c783b306d2 0xb6416b86070841 0x31c17443b385b6 0xee6563847a876b) (w 0x3921dac3670769 0x11944e943bb9bf6 0xb7c0ee43bd89ea 0x59c4f98c8885bf)))))) (q (q (q (q (q (w 0x1acc0ca80350a16 0xed406c83f11326 0x6543c9847500a6 0xb6416b8e4a877f) (w 0xf1601081b48783 0xd5c2c68169144d 0x32221e4c2db06be 0x15602a83670e4a)) (q (w 0xc7e192831f00ed 0xfc202ac05300a9 0xd20a4c14906ce 0x296c20943d382d2) (w 0x2b1a1eac3590b8e 0x58464443db94b6 0xd21eec0cb018e 0x7ca1efc6ad0d56))) (q (q (w 0x1dc1ee83df02ce 0x11d40298365007e 0x59e1c886ad0d56 0x59c0ed81610029) (w 0x1ab430786ab08ea 0x44d341618722 0xf3c5b9416792d2 0x941f98aeb024a)) (q (w 0x234c37e80011b42 0x345c6af80150026 0x14c01a850b19f2 0x183c355866908ea) (w 0x7dc0c885df0d5a 0x96357839102c2 0x7dc0e38cad02cd 0x9413786870612)))) (q (q (q (w 0x186c28f80531e7a 0x962ef86af0cd2 0x143429c83bd0061 0x1aac23a88d30a16) (w 0x3022092c0250c1e 0xe4427f80350a16 0x840e3c30902c3 0x183c35584750062)) (q (w 0x2afc09285df0d5a 0xb41694125804a 0x14c1ea8025024a 0xd2012c4750c1e) (w 0xd344d584170b12 0x1ab4355834f068e 0x11d43438160824b 0x586356860f0d56))) (q (q (w 0x395c02e85ef166d 0x143c2888125038e 0x186c0298c890a16 0x94356860f08ea) (w 0x496355803102c2 0xe0467c80011a2d 0x19a423a8161024a 0x9418d830f0c1e)) (q (w 0x352092c6ab0062 0x32c00a80130802 0x17417f41618a72 0x58409289dd02ce) (w 0x11d4029830f0636 0xc64012860f0cd2 0x11d40b04025804a 0x76e18c825a824b))))) (q (q (q (q (w 0x113a0f9c9430249 0x175c20f84b7034e 0x494308802503e6 0x49431e8830834f) (w 0x1b9a0d3c1a703e7 0x69c16884bb03e6 0x3222092c1250c22 0x16640a483e70772)) (q (w 0x49423a80530d66 0x49456341a78f26 0xd9c1e983e483e7 0x264c0f9847b1912) (w 0x69c35e88590a6e 0x494012847500a6 0x177a012c3190f26 0x32a20d3c61b112a))) (q (q (w 0x69c0f9c71d1e7a 0x11ea0d3c9150c36 0x5820fbc05307b6 0x322402a826f8c7a) (w 0x14c157814903ee 0x64418c879308ea 0x7de27c8a5480ab 0x75450d82d39bf6)) (q (w 0x14c34b8c89034e 0xefc01284750a3e 0x69e18c8055076a 0x14e40188e571151) (w 0xed448a8b53034e 0x64405a8055077e 0x1e4c30d80530632 0xa941d241a7804a)))) (q (q (q (w 0x255c2ce83c88613 0x4f437d84f915d6 0xd7a1b2c60f0c22 0xf2416d895f0136) (w 0x16745754381827a 0x2bfc1b283810df2 0x184430d819d1192 0xb5440e43658c1e)) (q (w 0xee60fb83a58136 0x286c4b483c900de 0x183c308813d06ca 0xd96029847506b2) (w 0x13e44e5805512ad 0x1544af43bd86ca 0xe0403783a513a6 0x183c3088365077a))) (q (q (w 0x156029847506b2 0x30241d284f9112d 0xab430380150026 0x14e423a80550027) (w 0x14e423a8012802b 0x186c0d9823c8027 0x4c00a81250a42 0x947c089d280ab)) (q (w 0xe8c52787d3106a 0xd7c1ab809b06f6 0x4f430d851f05b6 0x11d41ac860f0c22) (w 0x8f4527402580a6 0x9403783a50746 0x186c009834f00aa 0x4e00a8da1029a))))))) (q (q (q (q (q (q (w 0x5604d82d506bd 0x357c308860f03ee 0x11d429c80131436 0x2922009c053027a) (w 0xd4a012ca1b09fe 0xd435684a7063e 0x28fc0df81950136 0x4c09e84f909fe)) (q (w 0xb6416b8c0880ab 0x183c35681c6824b 0x4f427a8a11002a 0x49623a8125141e) (w 0x3022009c01300aa 0xc202aca0f0a72 0x31ba0e3c13d0a72 0x23cc30383a509f2))) (q (q (w 0x4c31e8055038e 0x13fc092401388ea 0x139a009c0130986 0x156303809b05aa) (w 0xe64d0803913ad 0xd2c092ccdd0e31 0x69c02e89ca838f 0xc429c801309fe)) (q (w 0x1e4c0da43598a72 0x4c29c805d06b2 0x302431e802086b3 0x69c0df84ff1396) (w 0x69e23a801306b2 0x3262ce85ed0191 0x9be23a826f034d 0x12dc105840d1379)))) (q (q (q (w 0x13e42fb8a4f1342 0x97c20689b086cb 0x3841b28a15132a 0x1a5c1378159055a) (w 0x172c06481a71186 0x1c743a088c915fe 0x4c374861b0a3e 0x345a064c47506b2)) (q (w 0x72a0accc090c02 0x172c06481590c7a 0x1c743a088c915fe 0x11d430d851f0dd2) (w 0x92009c3590026 0x1a5c0ea8a1b05a6 0x4e1ac801300a6 0x4c35b85970d71))) (q (q (w 0x20dc57f822c8193 0xe24064827307a2 0x19fc37580e1134e 0x1bdc2a285391abe) (w 0xc3c4d340e180a6 0x32c1c4803701fa 0x2abc4018f9103de 0x1c645b588bd02da)) (q (w 0x25a412681b304fe 0x1bdc0a686eb01c2 0x37ec20f40e180a6 0x6ec41888eb02b3) (w 0x6cc2fc85b103ce 0x5662d88158834f 0x270a0e5c5b11061 0x96a0eaca01016a))))) (q (q (q (q (w 0x7544d3831313c6 0x5640e588eb0376 0x69c13986bb094e 0x22c445e8ac11006) (w 0x1bdc37585f90e32 0x19fc07089dd0f26 0x4c2a285391abe 0x9044b4415980a6)) (q (w 0x4c07089dd02b2 0x151429c8d5f0cfe 0x337c4ee40e180a6 0xcec5a98349059a) (w 0x386029814d01c2 0x99c0d283090439 0xd5c10d861901de 0x4f416d82d70792))) (q (q (w 0x14e46af867f01c2 0x9400980530a8a 0x3744aa40e180a6 0x1adc25b858d1326) (w 0x13e43348a550d6a 0x286c3c9801302ce 0x27c16f40dd80a6 0x292406e80e90626)) (q (w 0x4c0708a1b0282 0x65402989690f26 0x142c1b182fc813f 0x37600980350d76) (w 0x36cc02e8cd51555 0x284173405d80a6 0x82070c16b059a 0x2fe2074c1f71bf6)))) (q (q (q (w 0x5ac02080ef829a 0x3a60748a1a82b3 0x59e4de80931381 0x27b20d2c6eb1f55) (w 0x34c20d3cb2d161a 0xdec46889b109f2 0xe24074822f0706 0x3da20e5c1e30706)) (q (w 0x5ac78c816b00a2 0x59a0eac02100a2 0x187c7a8817500a6 0x22f455780cb1e32) (w 0x1bdc4a789bd034a 0x7541c180210986 0xc0c7b8416791a2 0x3a401081cb02ce))) (q (q (w 0x3a4181802082cf 0x14c143856a8397 0x7561a4854107a2 0x151c22284b91b95) (w 0xd84151421b8042 0x1b8c052421d8e5e 0x86c10e8439023e 0x29630f80210796)) (q (w 0xcfc0fa86eb009d 0x2940ba83771bce 0x1bdc01083cb1a26 0xc6c0d340a58c3e) (w 0x294029850112ae 0x2652052c0210c3e 0x28447a184b70416 0x140427b89b112ae)))))) (q (q (q (q (q (w 0x2940ea88330042 0x13e47098a4e834f 0x151c2b58179142a 0x2941a481a700a6) (w 0x1f9452740a58042 0x32c0bcc4f90596 0x6940d3ca150072 0xf2c7c8883715fe)) (q (w 0x7d20eac6f70042 0x28544d886eb067e 0x2fe42a381750a02 0x368437b80210196) (w 0x72c05281d50c3e 0x2472052c16701d2 0x19f41bb416782d6 0x59c37084b90eb6))) (q (q (w 0x144010837f0796 0x59c0bf814282cf 0x7e426d875d08e6 0x2941bf805102d6) (w 0x50a052c0e90042 0x2cb43fb40e98ff2 0x39e07383308287 0x59e17f82f306ad)) (q (w 0xd5c1f78311056d 0xacc2ed416782ce 0x72e16d832f05ae 0x4d20eac2ff06ad) (w 0x7d64d289ff1236 0x299c4fb81351341 0x7d60fa89c08437 0x197a116c09b06b5)))) (q (q (q (w 0xd144c640138026 0xa941ab422f934e 0x65451d42418616 0x30ec085833284b7) (w 0xe17080028217 0x3bc41b080c11c95 0x26f2060c7590eb6 0x346c444425f8c92)) (q (w 0x187c0ba80c706e2 0x12d4521426f94ce 0x187c060811309fa 0x392c53380a5155a) (w 0x9ce533834306c2 0x1d741bf84fd003d 0x30408980c704e6 0x299c052861f155a))) (q (q (w 0x2abc0cc825e8183 0x3047b38c69117a 0xa3478c89a10dfa 0x187c149831b12c6) (w 0x299c052800314ca 0x47c20a8b1a84bf 0x294556861f04be 0x13c10e427394ce)) (q (w 0x97c08f82731c96 0x299c052861f155a 0xf5a10ec0cb023f 0x4541bd811304de) (w 0x26f400882130786 0x1c6445e8aaf0332 0x258c6b386fd051a 0x2cb4187831b1342))))) (q (q (q (q (w 0x8747b380bf1112 0xc53280c1023e 0x299c0528aad0c3e 0xa6419680e68023) (w 0xa64194810a817f 0x7e0fe801e8183 0x13c1d540e7957e 0x7c02080c7188a)) (q (w 0x2b44678c428217 0x1c8c10d8005105a 0x1ba439f89f71226 0x73475a40ad9342) (w 0x42c1a680ad137a 0x130c008896301ce 0xf1c00f40ad803e 0x17a441688ce81cf))) (q (q (w 0x1ba4043809102ba 0x2684048c723069a 0x444fb89131e86 0x26f405681e3003e) (w 0x3d0c10d410b81ce 0x244c07389bd0216 0x2b400f80110e7e 0xc02008c0ad1f2a)) (q (w 0x5e401c40ad863a 0x28541e580c70022 0x28417440e792c6 0x39c18d82e48217) (w 0xd7a073c0c71bfa 0x2dd44b141158476 0x45436f82a50072 0xf2c5328d77060e)))) (q (q (q (w 0x392c2a380110026 0x13c2a283c10a72 0x4c68382308027 0x27dc4898a4f0df6) (w 0x151c53384c30022 0x4843e64013809e 0x37fc01c82cd12c6 0xf2c00982d51722)) (q (w 0x32c2a380e70022 0x4e02785450782 0x7fc01cc0cb0c15 0x3ca44648aff0e32) (w 0x299c79e80130dee 0xd2428f804f0a8e 0x258a009c01101ce 0x11e400883cb034e))) (q (q (w 0x3a2008c01f0026 0x2fa009c16b029a 0x4cc16d401f859a 0xa641a9833106b6) (w 0x19a400082fe809f 0xd4c19e81dc817f 0x3742d240e785e6 0x28546fd84b081bb)) (q (w 0x293c39285ac81d3 0x444eb831901d2 0xfac19283788023 0x419740e987e2) (w 0x37c1d641158cd2 0x3cd414283cc823f 0x4ce41b88c91616 0x5e6138832900ed)))))))) (q (q (q (q (q (q (w 0x69e557825907b1 0x5fc02080130369 0x7fe777839483fb 0x4f4109c51b0829) (w 0x4c19d81ff13b6 0x100c0a6817f0022 0x16ec43f88c90742 0xa2c0df83a10806)) (q (w 0x17e40fe86330862 0x1da0fec01112a2 0x26c2060c01f0182 0x13fc4ca8bfb0c92) (w 0x31c02082e9061e 0x44313828d0dde 0x30602080c083ff 0x130c0fe81ff02c5))) (q (q (w 0x86e14c830883ff 0x30425382ab0d7d 0x1af210ec13d059a 0xb3406084a70556) (w 0x2b5c621861d027a 0x1bbc05f8e5d1166 0x30677280110bf2 0x23f44f0846b1361)) (q (w 0x186c10e8ee509fe 0x104174830f0182 0x7f40ff8011018e 0x5640df40c1809a) (w 0x233c51a40c18182 0x6cc13f81a71106 0x93402681a78696 0x7fe00881fd0182)))) (q (q (q (w 0x3640ff8013037d 0x7f4060824d034e 0x1d6a009c17f0022 0x44c1c680c180a2) (w 0x19a400741a7955a 0x26c01a8015091e 0xe34699875a801f 0x4c4548aad0226)) (q (w 0x7fe02988a883fb 0x7f60ac81fd037d 0x53470986fb14a9 0x29c445481bf0126) (w 0x69c00881fd0026 0x53410983a083fb 0x7f409e81ff037e 0x25a20fec01302fe))) (q (q (w 0x4e00981fd034e 0x542cf858906b5 0x69e0898aad0136 0x181c16b81150029) (w 0x384c1d2898f0a8a 0x45606582ef023e 0x49408fc3471355 0x1bac43e8627174e)) (q (w 0x1c1a0fec0110bf2 0x2fe2109c1b5022a 0x263a10ec3950676 0x7f437e823b9576) (w 0x100c37d821c83fb 0x147c709803313a6 0x84c09e89db03fa 0x4400981b50196))))) (q (q (q (q (w 0x84e370801483fb 0x87616b83070029 0x8620c5c61f0315 0x224401e8059010a) (w 0x5044e540598f72 0x540d3823f065e 0x2ab427a89d305aa 0xb1a0a0c1130316)) (q (w 0x4fc41f800b0e56 0x13e401e81a90f72 0xdec0228047040a 0xa0411a823303de) (w 0x209c407880306ae 0x21ec44186030c1e 0x1bec25685bb0472 0x4dc26a84031702))) (q (q (w 0x32c01989d31bda 0x1bac4e388f1022a 0x18ac0ec81b30bf2 0x4bc02989db0316) (w 0x2184150833b0a8e 0x2ab40898141037e 0x4400981fd13ba 0x16dc12e8164822b)) (q (w 0x200c43f811b1cda 0x233c4648b11155e 0x5cc0b786c90d96 0x13a40928747186e) (w 0x13fc379828d0c4e 0x46e1a685330bf2 0x2fc4d8829906bd 0x4fe47e89e108d6)))) (q (q (q (w 0xc3c06f89171561 0x26c640813f132a 0x13fc27a8a1105aa 0x454009811b02c6) (w 0x9b206fc011037e 0x220c560880f01a6 0xafc1a4827f10f6 0x1d6c29d861681a7)) (q (w 0x286c556861f0eb2 0x2ab452a413f89fe 0x3e441bd835709ea 0x8f4334883705b6) (w 0x6cc315843d049e 0x442fc86f3027e 0x228457f8448827f 0xe4417b800f134e))) (q (q (w 0xb3414c801f009e 0x7e04d86971386 0x14ec1b08e410875 0x3c40d3875906be) (w 0xd2419f801f155a 0x7e04d82d50676 0xe4441c87d1001d 0xd6c1bd827107a2)) (q (w 0x7c4548aad06be 0xa3409f82d50136 0x7fc0b1400f8022 0x45400980df001e) (w 0x46c454400f837e 0x44c09e81630022 0x6fc08a8013001e 0x7e2a28160801f)))))) (q (q (q (q (w 0xd5c33d800105b5 0xf440b7837b070a 0x572027c3b116d6 0x2abc56b83f517ee) (w 0x22cc1ca86d31582 0x1bf40ad88b1117a 0xd3437782eb0892 0x3a5a06fc6270bf2)) (q (w 0x1cfc3678de3039a 0x1b2c5ce8c9081e3 0x63c04980f08237 0x189c2fc84c30236) (w 0xa5206fc34d01be 0x13c42a86e10c62 0x26b4476816f070a 0x1bf42208b6b07a2))) (q (q (w 0x22f455783b116ae 0x22cc56b8c170a4e 0xd3437785f91cba 0x14d43188124809f) (w 0xe1c51640f18dde 0x215209fc6fd02de 0x11aa0a0c9ad11da 0x1c8c1be8d410052)) (q (w 0x9e4078813f0282 0xf1c0fa80bf009e 0xaa41d88527182e 0x22cc5608aaf15ae) (w 0x1bf472e88b1117a 0x32c2fc834d0dde 0x1ea46948854809f 0x149c60b83c7131a)))) (w 0x22cc5578ad70762 0x1bbc57580f1117a 0x264447485f9069a 0x283)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,60480052191273),(1,139104395182124),(2,56628808704041),(5,14499438098204019703812),(6,12953510057),(7,68916594002304611696508969),(8,1867876),(9,8412580081107443908636),(10,9445858996502446194784),(11,16107511920),(12,309521886228262393015429308452),(13,10920940892388331929605),(15,128657693253728),(16,125358553686081),(17,309520677302442764093006250013),(18,16913170556),(20,170428463505415),(22,12953559084),(23,9224480053219892379774),(24,17181605972),(25,14765695172),(26,1153043564357484640),(28,15302566057),(29,15200409884800330309661),(30,1188989885118226436),(32,12683935772),(36,1445712661769125924),(37,15938549886819588644893),(38,11274985512),(39,348484538114139306509179983389757758840861),(40,16980090908),(41,16980516960),(42,70730204196261326381629536),(43,77682818922113507938271277),(44,4371446975493742870483945363098186787349143556),(45,8032775075259130361909189085249596),(46,8892159375686750699585),(47,4612217500364532310045),(48,477878708629263703434624049181),(49,2535593388460983907129252548780038),(50,38085332736931222906052649),(52,1085473625619234912),(53,139102515462172),(54,34155881024748771803996166),(55,1630311),(56,1139516265351086108),(57,117660629672000),(58,3800484178484351311913),(59,11678236816),(60,28683330122368432716989370272080975888956438888477),(61,11806425149670160670752),(65,13577312604388730216457),(67,2535578518974933094288564976680966),(68,14020088509750529450013),(70,801734203503042662),(71,8892199942721502969896),(72,20771317250575426346718956658211659782),(73,35667481097708563572564009),(75,13208400238713586081830),(76,116560916807738),(77,122609975935072),(79,596753899208286886129065263149),(80,12685107228),(82,125352849408065),(83,1745089),(84,127242468005662085500534803),(85,101165808377992),(86,74355727132375419448508542),(87,35062649090870394382262304),(88,4686036001857030553645),(89,572019281995685929),(90,140753663172795),(93,1581084),(94,4203860630382236145042177743259778914755780614),(95,1085498910291976233),(96,1153060609606778908),(97,911200040095977503803411111977),(98,14295728275),(99,1220636),(100,1085498366912495712),(102,11437512786194039496742),(105,32610959645702600800861352445504006729480907497478),(106,959382180223680658),(107,132506520821965),(108,12684951592),(110,5192893610318969237024618317070432),(111,35394387152789284449835616913192198173),(112,14295719964),(113,869295893085487200),(114,963870386419851410),(115,72846562151259687558824032),(116,77378373745326614821978156),(117,12282306632),(118,63144820480371001205200203911025467398),(119,959370084655824924),(120,37783285762988448915357725),(121,96768366002325),(123,139102919336032),(124,12282306646),(127,25942836127355588952794822908137608699918113996806),(131,34714232176001168522211823789894201582110923423750),(133,102816686440476),(134,14020088508100255383581),(135,9335083942722575769664),(136,1126017018187104358),(137,141304223744096),(138,68915856024432180499841065),(139,837756402512576541),(140,981871590588432413),(141,4320603900486973226468270922309692),(142,95668854309001),(143,7084387462558930935837),(144,9298023808194400591901),(145,968375085693042835),(146,37783285817035494546702396),(147,1153060609002873019),(148,9445813951706388627552),(149,122610244370528),(151,9445872513899808071776),(153,571695147967610452269872943515583880863750),(154,37782769082997806790533126),(155,16577691861),(156,1384595),(157,309520072654889869058316320794),(158,141303418437728),(159,4612154428526453579805),(160,35394387095841926579639788220008701981),(161,1135024216703697020),(162,16980517057),(163,35667481097691519531720736),(164,9445602261634254635036),(166,121510329843740),(167,124825760307802111104966703),(168,945881095376874730880709836831),(171,421971072594789657149136515808716294062086),(172,117104431169564),(173,4612235516962534817847),(175,76473782422032233255534688),(177,16107864176),(179,2854835708656516546492534892663752247881809965),(181,14295408668),(187,34155880939184228181401645),(188,1076465326852538494),(189,29016581061176261829853190),(190,1153027620231143584),(191,10805313564),(192,14295769257),(193,10805829728),(194,106113677910112),(195,76169189581178974325104680),(196,38387564191841479215652905),(198,9076883552391952138342),(199,4612235522460697272380),(200,132504103944236),(201,10805715040),(202,12953329760),(203,106113677795424),(204,11806208973589176516637),(205,106114147057704),(206,114856107283605798574096449),(207,64684320570954235660869768),(208,1080989269189591126),(209,37783101313539019108622377),(210,206716105695273),(211,9335160507766074753120),(212,2150123604822501335320604474130436),(214,89464347821974261319671843),(215,107598678076773038303813667),(218,14228652096),(220,77380107892402925966852192),(223,14228652116),(226,1324114368425951271),(227,309520677413154771326586069037),(228,117110606282780),(229,71335294218790557849731174),(231,92919941062758),(233,18611342099258987767647473687058432016),(234,77380476935391134193008742),(235,14295769271),(236,1080969466973888553),(237,1085473625820495968),(238,8892199942722040348768),(239,619041354936859388411511070823),(240,139099562901562),(242,14765695138),(245,13540342547899881267230),(248,139100771655724),(249,76170738923045128963424348),(250,72542412185397029610782785),(251,138552827412553),(252,138003474981012),(253,1108016364579504230),(255,132499473432661),(260,3541982045879048306697),(261,15237978994261218517047),(262,10872856648),(263,116559574958164),(264,9224480051020600803506),(265,9445804940662265593952),(266,9224444023324233981996),(267,56631627382820),(269,1153052359041409150),(270,9445818462456532418656),(271,14093884498194169970750),(272,32039855012065095822385156),(273,137455464013971),(274,633901773527633390452863664173),(275,9445872502353728020576),(276,221520354177198895020525615021308211457289020239904772),(277,40878649498142168759131524751420080200),(278,77380476935376840541847648),(279,9297996782739957137453),(280,2535593388461721857957545321537542),(283,8377157636851232390965923869581367),(285,105563048902710),(286,59380540940324),(288,9445858996500970266750),(289,106114751537196),(290,1711436584656003117),(291,132503030800428),(292,940901230867307718465444118593),(293,9224480039475191382162),(294,11275149413),(297,12685107244),(298,37783211994024352757973021),(299,945881095376874730880709836847),(301,1085489569947197536),(307,100067035119783),(308,15237978995910485958711),(309,517282369375246297799408233886152309055494),(314,11806479192865353621549),(315,111225344864159682825412653),(317,139104127590444),(318,864791743701893184),(320,742796666782169733297973993489),(328,855784546461098086),(331,1135013221318492218),(332,16845856894),(333,16107503721),(334,1026937276158959701),(335,292188911957334103418934321184),(338,16577388670),(339,132499473432648),(340,126035128849273409797201961),(344,117654791307305),(346,1581203),(348,8781636576267134451814),(349,124828453883730841331204163),(352,8634071639123921993782),(353,1022575349041176426090508771347),(354,12953346092),(356,14757656497436265562130),(362,16577650814),(363,16846250110),(364,16846119038),(365,16576921702),(368,141304224686206),(369,12348391452),(374,117110941900978),(375,120410818642016),(381,14765695160),(383,132507191197798),(386,7646782895129870203403650675998775),(389,106115691372670),(390,106115691405438),(394,105015642677374),(399,106115691053182),(402,106115691176062),(403,7646777940649519125155056166608902),(405,8458312038600022753794833166737449),(407,131407411134566),(410,139102516306016),(411,141300197212256),(412,5071142200200922347499324775219229),(414,122606217838688),(425,1153052361390276734),(426,8855504637150434525229),(427,9445859000902036734078),(429,9445859000900962992254),(431,9445859000902036996222),(433,1004422578033639551),(435,12953559068),(437,1080995317913337983),(438,139102516682936),(439,1157563658807017599),(440,139099160870956),(441,7047494005754975993983),(442,1157563658806485089),(447,139103053717532),(453,945894393560827465046751043625),(454,139103052759068),(455,11437512782895236112425),(458,4612217505312603144252),(459,2329661120939609317623325224870723262881422703981092110380),(460,111225787599528249327460393),(461,2576029446791558767948389159059460),(462,311979932621640291905047756806),(463,74357387474467635791880370),(464,117111142481948),(466,968391031161602144),(467,120960709206044),(468,125908712448044),(469,117112082006044),(471,864759305693036608),(472,11806208974137992650769),(473,1130534362044940390),(474,12953518108),(475,9335106465120504160353),(476,76170185840479042049671241),(477,8412674664398348017810),(482,125358554218623),(483,14295719980),(486,4237311748180052362164085083019642046083366918),(497,108203214755541699262930991),(508,124830888606245643549696050),(510,13221773458),(511,13355991186),(512,14161297554),(515,309521886228262385869476298788),(516,1745065),(518,14295720105),(520,1053968221517553861),(527,1753287),(528,135255903748198),(529,16980041772),(532,15772459052),(535,436890949927436297),(536,8412580081103282741285),(538,1753173),(540,9335106463470297022591),(545,13758644370),(548,206715770150967),(550,14698168466),(551,15771910290),(553,9335106463470901100640),(555,1328587180855132166),(557,8744788135112648163372),(559,16980074680),(560,7221280614359363798183568682098724),(563,131955422699664),(571,13208400238713586335751),(574,11806208973589176516653),(575,16980599013),(577,9445818455309573267552),(578,1080961228623568941),(579,9298212976966775767068),(581,1085496715362746412),(582,15975389300981395406856),(584,4259615215970149929739173861203024712002945030),(588,111225344855152481691631633),(589,16980287681),(591,12396644407632368042000),(594,135255902961703),(595,132505178087520),(596,114912656490593),(606,6198664502404840751132),(608,9224371956933029175443),(613,1153060607123480672),(626,1805968741356404742),(629,14456693229382109350876470473903882244),(630,139101174480992),(631,7084410014100092207265),(632,12617973814),(644,12986944727088527310875),(658,38388006981262587229356077),(659,14020088509750462349341),(660,106390084249006641032732701),(662,103908144267308),(668,121510733455456),(674,121510330736736),(675,139103053717600),(677,139103053652064),(680,8154280603887161753628),(683,11585127268431583174698),(685,14020088509751938736173),(688,14093884482798926438459),(690,1139513522277130294),(692,12913288357382577635358),(693,16107044904),(696,108205576227021756977438787),(700,2535571098588289134630544395599878),(701,94904034426425971558465565),(704,11806479192864682483744),(711,12913288357382577635351),(712,122610378874976),(717,111225787599531549472981037),(719,1153043565162791008),(720,9445732885816805687392),(722,1153042464845856864),(733,13134568226422339960868),(741,206716709871720),(742,68626385287536469585213308722051694630),(743,1126020867551830118),(748,126035128849273408454991901),(752,38388006967746293205008432),(754,16175112236),(755,38387674926352966432956457),(757,314474553190503115132842237993),(761,107599010140682713744089156),(767,89464348038156389416509448),(773,125358621139092),(774,1333122667527872519),(777,132506923090022),(783,16980090924),(785,107598678072269438676475945),(794,9224425999028509573298),(797,125358621261972),(804,12550570028),(812,1720444884026351671),(819,463034308748542144226026512425),(822,139100570279980),(828,13503521126143666995246),(829,311994743918519630106273644550),(831,132507192090726),(847,4612235519711582675004),(872,16577650790),(876,127243944051482240049889330),(890,1085496715027341408),(905,16913186940),(907,11275149415),(914,15302566072),(931,1711436585126035516),(933,135254628802747),(950,37783211944467164268257309),(968,141304224292960),(969,141303418986592),(973,1720444882952609847),(974,4686036001304456126505),(977,1107991623957405862),(979,38388006913682203868504096),(985,3547421),(989,3252489),(994,1765436344710070278),(998,12617851028),(1000,3481969),(1003,38388006981253791136276509),(1008,3350811),(1009,3416349),(1011,7646782895129870203403650676015164),(1017,1126018118638256230),(1018,3252519),(1025,3547433),(1026,13134604257418583777347),(1028,3416365),(1031,3547437),(1043,3383611),(1046,8782585447488825119798252865511430),(1047,12953542840),(1055,1769972933713297474),(1062,277332120402588647808542720046),(1063,1837526928123854914),(1066,262470491963644309505084358662),(1067,10872832072),(1072,9445872513898264363104),(1074,37783433377474536360345636),(1078,92369849565224),(1082,3514721),(1086,37783212016544551729963044),(1087,3449189),(1108,16912449621),(1110,138549337931900),(1129,1053962173263904832),(1132,107602810525747365972279332),(1139,990909026882715794),(1148,990909029164671124),(1149,138003005153428),(1156,72844569857852184036704358),(1170,1108016361559580774),(1179,1108014715043799218),(1180,517282369375147248391350043935178219560966),(1194,122060220809366),(1196,277313379838514095941922979846),(1200,2576128490155725788161253572739078),(1210,139102651064416),(1225,132504104607902),(1239,102265454215226),(1258,132506520862933),(1273,117110941679766),(1278,959355790870675484),(1280,1396185707433091110),(1296,132503030800542),(1297,277332120513260106701752254508),(1303,819752450236145826),(1320,131403519107230),(1325,1745080),(1326,116561185243194),(1327,9445818455306016006240),(1333,106114751733918),(1340,1753185),(1341,2535588436701453954906659748028422),(1342,1720444885033271358),(1349,2535603292888877971567018068181004),(1351,3121529),(1356,4612235522460361752636),(1357,864796144299327633),(1362,17247936584),(1366,16980598910),(1367,3547457),(1370,257511175429753319072771342344),(1373,1499284),(1375,1745079),(1376,3383607),(1379,1876180),(1381,3383655),(1384,14765695123),(1385,101166882300049),(1387,3416445),(1391,38388006967746842961027101),(1395,35667481097691519665963040),(1397,206716575596648),(1398,14295728297),(1401,13134644792563807584292),(1402,139104731414715),(1406,14295728306),(1407,3449209),(1409,1139545958205816994),(1410,3383679),(1411,14161477780),(1421,1139531116543770772),(1422,105565734117440),(1423,18611443541021799205431631442608496683),(1425,11843341154166113714198),(1426,117112082432069),(1434,12617801876),(1435,12415664168),(1442,113945944534679554886213691),(1444,12953550995),(1445,12617973907),(1451,3416421),(1460,14020088509750529458235),(1461,35667591791666760671166496),(1463,14020097521898190503981),(1466,14295646377),(1471,14020088508101597437981),(1479,314474553190480612527532630071),(1487,120960709206164),(1489,14295728311),(1491,68915856110023666653724709),(1498,1711436584052031539),(1506,14020097521899197530172),(1519,16106987561),(1524,1153027620230996113),(1532,120960574783636),(1535,11437445230550093021225),(1544,11437445230550092947478),(1547,1711436585059000380),(1550,114852638899398225428971549),(1560,13208440776058035019846),(1561,14020088513050473963580),(1566,309517654655852345188011106340),(1570,14161510548),(1583,14093884498194169839678),(1588,1693418338862899241),(1601,7971754542700766831703168538165252),(1605,137455463973027),(1606,1126035160867332242),(1608,14362787959),(1621,38388006945207401595723824),(1626,1053963823134769180),(1629,1693485409206435881),(1636,1693422187287814185),(1637,572025879401398364),(1643,2875675),(1655,14093884496544566927422),(1663,14429962423),(1664,1080992568060772464),(1668,12953551031),(1669,16980123831),(1673,16107995241),(1675,1053962173263708200),(1676,15369535597),(1684,11806208974139200757801),(1688,855786196063404090),(1693,1139541013222342768),(1696,124828306039557326075617339),(1697,11806488200064876781609),(1713,16912900220),(1719,116560850395220),(1721,11806425149670160572433),(1731,1466426),(1734,11806488200064943906857),(1737,103366442369096),(1745,137455464046739),(1747,2535603292889062637183731960750121),(1752,309521885896220999688657412137),(1755,2576175539736601717350269737992240),(1761,35063018196911195072864297),(1763,118211795796151),(1776,11806353092076122857503),(1777,1135009372893569078),(1780,117660227018810),(1781,12483207226),(1782,120960574709908),(1788,125358621474964),(1794,103912170799148),(1795,1153060607526346940),(1801,14765711573),(1805,11806479192865823391789),(1808,309521886228262383120697229360),(1809,14020088509751939129404),(1811,990909030103941189),(1815,11806353092076122742801),(1819,14020088509750865256508),(1821,10920981424784978264072),(1825,14020088509751536091181),(1826,206715971493929),(1835,572025879401398332),(1838,206715971502135),(1846,1333157856262234119),(1858,14020097521898190544941),(1859,1466422),(1864,963873686699524182),(1868,105565129949248),(1871,11806353092076055748637),(1885,124826276812127627341389865),(1886,9076667383459068919958),(1887,139101174309027),(1896,12214607926),(1898,12617998484),(1901,309521885785355860172880551948),(1902,1153054011731583152),(1906,12214509622),(1912,1153060609606656188),(1913,107599010140684363212816420),(1931,16912449633),(1932,12617965716),(1936,138550679871542),(1940,1711437685778513980),(1946,11806479210458210877469),(1953,14295687337),(1958,16912392289),(1960,11806208965891655467037),(1967,1736801),(1974,12550865044),(1976,837769594772398143),(1982,76473450488741795449864232),(1984,11806479192865823367209),(1990,12885696576),(1992,11806208975237772812317),(2006,11275083816),(2017,13208400242012188368963)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2478501 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x324437a82c11c25 0x50415488b282bb 0x13c4d2815d15d6 0x32c2fc8abf01be) (w 0x32c55d80de809f 0x22cc15483c681bf 0x1bbc1758e5d03ea 0x2aec4d2415d8bf2)) (q (w 0x4f406f815d02c3 0x4c00880cb009e 0x24da027c00f022a 0x270c33382cd05b6) (w 0x135c2a3801f0806 0x6647028c4517f2 0x112403288bd155e 0x37e14680cb0986))) (q (q (w 0x32c0aecabb134d 0x24c55f8c9082cb 0x151c4308e130c3e 0x37c0b28aad0226) (w 0x120c02a40df8986 0x1c4c04d84b7043a 0x32c1778a71027a 0x454007804f01be)) (q (w 0x15ea02ac0110026 0x16ec43d80d3104e 0x100c1be82bf0366 0x186c30f833b14a6) (w 0x246c70980331382 0x132c097815f13fe 0x2ab408980530a8e 0x13c06f85f900aa)))) (q (q (q (w 0x440098115001e 0x594029816080ab 0x13c06580df00aa 0x3c08a80130022) (w 0x4e1e3894e801f 0x136007804d037d 0x3c644a68ed5030d 0x93406c873f0196)) (q (w 0x440078951009f 0x3644304055809a 0x25a45568113009a 0xba2007c00f00aa) (w 0x16da026c0c7166e 0x7440564055898e 0x34e59b8724815b 0x37e0da800f03c6))) (q (q (w 0xa6400a817906b5 0x6e208ac09b05aa 0x152c13884ef1536 0x26c0d3801506b6) (w 0x14c0898aad05aa 0x2b615280ac825f 0x4920afc31b05c5 0x6fa0b0c5f10c4e)) (q (w 0x11244ca4179886a 0x14cc3a388c915fe 0x137407c815f069a 0x62e0df84ff0c4e) (w 0x26c20c9c19314bd 0x265447e89e1010e 0x5c0c9811509fe 0x26c0df81e30316))))) (q (q (q (q (w 0x3b92043c4dd01f2 0x1d1c4648aff0892 0x189c0af834d0a66 0x6fc043813d002e) (w 0x22a40bc84dd01f2 0x4400780df037e 0x62e17f86bc810f 0x29ec063810b1361)) (q (w 0x265447e89e1026a 0x137407c86f30be2 0x13fc00784350636 0x20b2063c01101be) (w 0x4d439188cf0bc6 0x23f44f089b1048a 0x454085c34b132a 0x31c00b813d0326))) (q (q (w 0x26c06f801109fe 0x3c21a84dd01f2 0x21e04381bf1152 0x187c18d8b4b1d21) (w 0x3c0df808709ea 0x187c18d84f0818f 0x4d60f8812e822b 0x31a097c565025d)) (q (w 0x108c0078087026a 0x5dc09740c7810e 0x69c1bd838d0692 0xb5404d80f906b6) (w 0x5c063817909ba 0x21c556811300a6 0x21e06f800f0022 0x3e0438039001d)))) (q (q (q (w 0x8e1ca83f50045 0x5f2043c095033d 0x100c01940c7861a 0x6cc5ab832b0b76) (w 0x7c0fc40df8c66 0x59a097c0cb05ae 0xeea09ac2db063e 0x59e0ca89f300ce)) (q (w 0xcf409584bb0231 0xb341ad86e70666 0x46619b83510532 0x129c0c9809b01b9) (w 0x41978d0081bb 0x167c33485450a72 0x37418f417786a6 0x3760ca8337064a))) (q (q (w 0xcdc0ca831901d1 0xd5a074c00f005a 0x5e616d82d7065e 0x1820bec0bb001d) (w 0xc429984ff10fa 0x18637581b3066e 0x376192899301b9 0x1840c9c2b502cd)) (q (w 0x44007831f05d6 0x420cfc17d01d2 0x392030c00f00c2 0x27cc19e80e58136) (w 0xbac19b8177056a 0x39a0bbc00f032a 0x5dc0d3c0bf0632 0x3c03084c30126)))))) (q (q (q (q (q (w 0x5f40cf80110dfa 0x2ac072406181d2 0x27404a803501f6 0xfac1f88325063e) (w 0x1840ca831901b2 0xd6175800f066e 0x64c52440619152 0x3c18f82eb00c2)) (q (w 0xd40124061806a 0xad40b38134804b 0x370c0128319025e 0x25a417586eb066e) (w 0xd400781950022 0x69c538402581d2 0xd44b48061004a 0x6a409d4025801e))) (q (q (w 0x16a42d58045008e 0xa0c00c8edb0dae 0x264405d80dd134a 0x8bc4c68de311d2) (w 0x3c1bd830d0616 0x6cc31980250dd6 0x5e201ac01101d2 0x378c01882c110ca)) (q (w 0x267406384f50b4a 0x11e1a78195066e 0x34c405c81030151 0x101c01380590016) (w 0x16a42d5804509ea 0x232436b86d507f6 0x219401880cf03d2 0x6ec61980191516)))) (q (q (q (w 0x1e8c38d812f1d7a 0xa94120821b0596 0x19a41a9809b008e 0x227c1cc86a3091e) (w 0xcdc14185d90ffa 0x6cc2fc86330dd6 0x1ac412d400b869e 0x76c0ee80e7067a)) (q (w 0x38a00cc9a50632 0x77404a81630196 0x3af413080db00ee 0xc4c1f782cb0f46) (w 0x5f40058019054a 0x9419b8011006a 0x2e007819501d2 0x39c19e86b10b41))) (q (q (w 0x3641f5401983ba 0x2c4a6830b0626 0x940078337032a 0x32c27a8a488017) (w 0x295403b809501fa 0x12143d18cff04c2 0x6541f782a50d2e 0xd619b830b0626)) (q (w 0xd4538809f0031 0x654185831307de 0x94074800b134e 0x2e00783370022) (w 0x80c0e2810108ad 0x2a00cc3210646 0x2942012c00f062e 0xd61f583e9030a))))) (q (q (q (q (w 0xbbc26081170a39 0x11e16c85390972 0x2b4a02cc2d50459 0x2c18f832514d6) (w 0x4a2030c025001e 0xfbc1578a6b067a 0x18419b819517d2 0x2e007800b004a)) (q (w 0xd52012c319001d 0x1863ac8ef10c1e 0xd41a985910eb5 0xd6556833707d6) (w 0x90c0308015010d 0xc2c18f819707e2 0x2ab40078337006a 0xda4012800b00a6))) (q (q (w 0x41a005c00b001e 0x13f40df400f9c5e 0x967c6800a802b 0x6fc01ac4fd0015) (w 0x169c16d86e680c3 0x22cc08d8aea80ef 0x17e4319834b0552 0x361c0208afc810f)) (q (w 0x32c00880870682 0x22f4557800e8127 0x263447689ad1cba 0x2fe2007c5f90dde) (w 0x27602080958196 0x3e3778b69001d 0x2bfc2808e5d1329 0x147c007c00f1192)))) (q (q (q (w 0x17e43778093013a 0x4400580cb010e 0x14bc1a6800e8127 0x17e404383c70126) (w 0x32c00580110dde 0x182007c02500c2 0x1292007c00f157e 0x1406682db065e)) (q (w 0x27465a83c71386 0x39744588ac10dfa 0x4437585f9134e 0x27e25b81fa8127) (w 0x1dc2438e270b79 0xa6416d84c3126e 0x6ec05f82cd013e 0x79c16d8a711386))) (q (q (w 0x6cc03a806d08fa 0x247c261809304fe 0x22f44018aaf0196 0x269c72e88b316ae) (w 0x1d600886eb0bf2 0x3a7c7a883c71385 0x22f4557807502ea 0x2c37589a71cba)) (q (w 0x32c55d80110bf2 0x3e0128061001e 0x3c4b4804f0021 0x26c2007c061004a) (w 0x1bf4573837d078e 0x3c64280828d132a 0x5d430f80110196 0xd40df806b0016))))))) (q (q (q (q (q (q (w 0x2702027c00f004a 0x22f45578e9f078e 0x32c78c89a51cba 0x1bac2fc806b009e) (w 0xd40df80030c3e 0x94007800b0022 0x1d616d81d4809f 0x1de2a885cf1339)) (q (w 0x19403b816b1e31 0x8f427e84f7037e 0x6cc556873f0c56 0x13dc529406580a2) (w 0xdfc0608e1305c2 0x2ab40058065002a 0x1960078011009e 0x21429185090259))) (q (q (w 0x188c21782210086 0x2d5c43a801d08c2 0x20ec02487e31012 0x13f47a88ab5106a) (w 0xd2437585f90a02 0x9fc0d9806502ea 0x2c0088025009e 0x2abc74f8012803b)) (q (w 0x108c4a68e5d117a 0x3c2f8806100d6 0x254400580110dd6 0xc2b54013803a) (w 0x4e00e800f0026 0x1bf40ba8349028d 0x3c6427b894d097a 0x10e26180d90196)))) (q (q (q (w 0x381c3ac8ef11ef9 0x10c2b582e101b2 0x2c0088013002a 0x25440078aad0e7e) (w 0x3e44ca400f803a 0x584009c6fb0dfa 0x14040af852f069a 0x2c00780110dde)) (q (w 0xd343a3401d804a 0x4c09240438a5e 0x1bbc0af852f069a 0x42466b85688093) (w 0x4c409684f70146 0x74c045807d0b16 0x22ec56b88751c6e 0x39743b68de11166))) (q (q (w 0x3cd412887b30a5e 0x5d40258aaf07b2 0x2aec4ca404b869a 0x78c0af804b0196) (w 0x12431886210dde 0xeca024c0150a02 0x157405b802f11f6 0x22c03e85290262)) (q (w 0xd340ba852f05b6 0x13e1e388ec8097 0xdec128804b12b1 0x21d479a8de10097) (w 0x233c4668aaf0f66 0x10e1a682550086 0x4c409680a30211 0x37841ec83cd00fa))))) (q (q (q (q (w 0x14bc55787b31e6a 0xd3471b876d02ea 0x37841c38b2280c3 0x21e429485690b1e) (w 0x20fc3f0886700c2 0xd3471b8bb5109e 0x18629786fd09ee 0x3cd46f0804b07b1)) (q (w 0x233455787b310ea 0x123c4f08061119e 0x186c31086310d72 0x78c3b6804f0086) (w 0x5c17f82470dde 0x2652021c34d02ea 0x178c0af80431e86 0x7400a80490bee))) (q (q (w 0x94007800b0022 0x7478b800a803b 0x3c30f8b1c803b 0xc00b4025803a) (w 0x10e16783fc8007 0x782024c15f001d 0x3a7c57681bf09f6 0x4422488bd155e)) (q (w 0x2c024801d001e 0x9600e861f004a 0x2c6c47c863509b1 0x3c01281148093) (w 0x3c00e8003003a 0x540b5860a8007 0x265200ac00b001e 0xc54484401d81d6)))) (q (q (q (w 0x1034090402580ea 0x78414f801c8097 0x1bac28085e30df2 0xfc0128a9a803b) (w 0x28840c58edd0952 0x24941af8b0302d2 0x7416d82ff00ea 0x7618d8aad05c2)) (q (w 0x286c319852f0249 0xd2428085e30df2 0x103408540258dd6 0xd40df85011436) (w 0x540ba8349003a 0x44005800f0006 0x2b418a811c806b 0xc6c165818d0522))) (q (q (w 0x74012803505b6 0xc1a48175001e 0x5c0058011002a 0x14040094017801e) (w 0x5c1a48175028e 0xc007800b0022 0xe0058f8d002a 0x3e1e583670099)) (q (w 0xc6427e8725141d 0x2c280800b0006 0x2574006899a8007 0xafc00c82f88017) (w 0x566b182e48027 0x21b200bc5011431 0xc6417140199692 0x29403889dc803b)))))) (q (q (q (q (q (w 0x272a012c0bb0006 0x158407c40218042 0x2844e5810b1362 0x2dbc28088c3160a) (w 0xd600180110676 0x36401fc5f915d5 0x2dbc4648aff006a 0xc37b80110676)) (q (w 0xe242c18a7c809f 0x230c4a68b050f4e 0x1f347c68e85010e 0x5ac00180111e32) (w 0x13f401281bf009e 0x95c58f40258176 0xafc2ab86590abe 0x34c107404f8f36))) (q (q (w 0x13f400180a503c6 0x85c25b8b2480c3 0x32c00884f713a6 0x2bd410589aa80cb) (w 0x274c45884b70da2 0xc37584f71cba 0x19411d80110bf2 0x277421889510196)) (q (w 0x13f400180a5037e 0x144e1406580c2 0x25a41b6895c80d7 0x2e8c4a640718632) (w 0xa5a03ac95d01b2 0x295445884b70416 0x5142fc8e5d1492 0x4437584f700e2)))) (q (q (q (w 0x269a03bc3190006 0x1dc0a28a4903ae 0x18627e806100ca 0x2922032c40311b1) (w 0x1f3203bc0310f1e 0x12e39f80cb0096 0x254403ec5f91cb9 0xc00886eb0fae)) (q (w 0x21401f8074810b 0x2bfc37b81bf0096 0xd3c0018c1d1192 0x1f201fc0110dd6) (w 0x29c507404b8dd6 0x13f4030803f0a02 0xd2c0584025804a 0x5a01fc0030022))) (q (q (w 0x960ff8017804a 0xc64012872500ed 0x5c00180a5075e 0xda43c88224804b) (w 0x940b18a710a8e 0x5c00180a5075e 0xc261829c804b 0xb3409083aa80c3)) (q (w 0x32c5ba8b070f9a 0xc6c03081bf00ef 0x186012873f002e 0x6fc06f88b30b95) (w 0xfc4a889cb09fe 0x5c0018061049a 0x1b62030c011004a 0x19e42d385e300aa))))) (q (q (q (q (w 0x95c103810503d6 0xafc2ab832302a2 0x5c27f89b1132a 0x21fc413871d0c66) (w 0x317c10f86ef1192 0xd3c5b788c3160a 0xc37b8011004a 0x1f6392803080ab)) (q (w 0x34047837b00aa 0xabc0a4806903c6 0x18400b83170f26 0x95c0bd80fe80ab) (w 0x30f420584c902a2 0xa0431181af0b76 0x26c44ab81b30bf2 0x14cc27f88fd13c2))) (q (q (w 0x1bdc31986ef002e 0x1ecc4618b05104e 0x232443f88cf101e 0x94001834f16de) (w 0xc641da807d0022 0x1843c983cb016a 0x68200bc055002e 0x5c0b18a1909f2)) (q (w 0x12141318372802f 0x65418c84ed07e2 0xe6a012c79106d2 0xb0c0d881b70512) (w 0x169c43285e119de 0x30cc4618b050dde 0x1c0c38e80170022 0x117c01240558006)))) (q (q (q (w 0x13f403640258632 0x272a030c011002e 0x215a034c003014a 0x1a41b48b491d7e) (w 0x1b427e807080db 0x19cc13b407180d2 0x1c60388a1a80fb 0x22f4013802b0919)) (q (w 0xa0c008804b00c2 0x342c4ca8027802e 0xae03880691436 0x12e50d806d12ad) (w 0xc1b48d090049 0x286c012c0170d2e 0x1a402581e30056 0xbea025c5010057))) (q (q (w 0xc6c27f81bf0a8e 0x344c03e801080c3 0x1a600b80030d2e 0x27744a8804b00c1) (w 0x1860158003014a 0x113c22984ff1add 0x3dc0158ebf0886 0x12c01283691692)) (q (w 0x1c94524402580c2 0xac18c802509fe 0x14040c4402580c2 0x44015802509fe) (w 0x482012c0170006 0x32c18d80351eda 0x9427e81bf0e7e 0x6fc18d80cb05d2)))))))) (q (q (q (q (q (q (q (w 0xfc4a8402b89fa 0x9400b86971a26 0x860108002806b 0x2c1c1d5834f0045) (w 0x4418d80210196 0xc01286f7002e 0x6fa010c0350056 0xc6c03b402389fe)) (q (w 0x8c01580250e7e 0xc2010c0350042 0x8e39f84fd06ea 0x2844106812310ad) (w 0x155c41789b08057 0xb3c0e781ab0402 0x230c27a88270056 0x5c0088c3300aa))) (q (q (w 0x23f400180250e3a 0xc640ca899513c2 0xd3c026400d801a 0xf2c507800d0676) (w 0x5c34b80250046 0x364ab80210006 0xae06583190c75 0x4a006c021001a)) (q (w 0x12440678e210512 0x4ec0a88955020a 0x2e3c1c982bf0aba 0x209c560800d0dee) (w 0x21fc40288c3160a 0x1bac34b8d131192 0x232c3e880690c56 0x9438e80171866)))) (q (q (q (w 0x17ca009c0110006 0x442d38c31084a 0x2b2c01280170006 0xd6464887f1186) (w 0x1b9425f808d0801 0x209c2ab80130402 0x1c7400b8c331186 0x4e0088003004a)) (q (w 0xd400980991add 0x2c483871d1866 0x5c0088025001e 0x13fc27c8a3f0006) (w 0x3c1a78021001a 0x2e01c80250042 0x3400584ff0335 0xfc0da400b8042))) (q (q (w 0x5c34b8d13004a 0x1eec3fa8228801b 0x16ac339849f10b6 0x1ff422e807f008a) (w 0x3b6c6d38db11b6e 0x18ac1a785d902b6 0x9438e86971a26 0x2c2f382830366)) (q (w 0x4437580170006 0x3605d800c801f 0x2324215887f1de5 0x3c6198da70027) (w 0x1c74375800d069e 0x94011800b0366 0x5c34b80111a26 0x9f44c7400d8006))))) (q (q (q (q (w 0x135c25b8a108043 0x232443f8af30806 0x32c01080bb16fe 0x344c012803f0366) (w 0x1404013800d0d2e 0x13dc00880170016 0x5fc1b785a48043 0x123c39f814d0176)) (q (w 0x3406f889f0732 0x344c00180110042 0x2c01280170d2e 0x3c0098c328047) (w 0x227c1cc8023069e 0x1c7434b8d1301be 0x2c010800d0366 0x4400b8003004a))) (q (q (w 0xb418b81428017 0xebc4b480530016 0x15ac0298003014a 0x2c0c88950801b) (w 0x252007c0390ad6 0x22cc56b824901b2 0x255c2fb800f15d6 0x1bdc008800d0dde)) (q (w 0x47a006c0030072 0x4e0ac800f869a 0x2c06c82c50031 0x147c04e40178072) (w 0x17c472b81f3069a 0x2544052873f0c4e 0x440068039002e 0x2862006c00b0006)))) (q (q (q (w 0x3442754017854e 0x8614784988033 0x2c30f85470129 0xac00180a513ba) (w 0x9619d80948047 0xc00685f91cae 0x9e01180110c4e 0x17e4013851f1995)) (q (w 0x443138003001a 0x213432c40278046 0x263c296879d071e 0x2c14560800b138e) (w 0x2b5c19d8c171162 0x1bdc00881a51166 0xa442a40358006 0x3dc46c683b1027e))) (q (q (w 0x2b5c29380350282 0x188456082bb155e 0x3c445888bd1166 0x94c55d81a51cae) (w 0x1bac00580cb17f2 0x9400885f90dee 0x19426b40258006 0x4c6228ba70916)) (q (w 0x2d5c56b8f290676 0x340f1800b0006 0xac01389db0046 0xa445987188053) (w 0x442fc86f70dd6 0xa60658003001a 0x1bdc5758a8f0491 0xd401488d2806b)))))) (q (q (q (q (q (w 0x9428f85390a8a 0x442fc86eb0056 0x9c0018023001a 0x42006c00b02b2) (w 0xf12011c00315be 0xa012c003001a 0x19b46c94027853a 0xc6401684ff1436)) (q (w 0x344c01180250016 0x34005819102c6 0xd1c52e4023804a 0x291c00886f7031e) (w 0x1e44524871d0f26 0x8c00680250062 0x2c00e40238006 0x340138023003b))) (q (q (w 0x9400e81be804b 0x1e2006c023001a 0x13f40064023837a 0x9e27b800c804b) (w 0x2782014cf5f0019 0x31146fc402d8a02 0x6fc005816b0082 0x32005c01d004a)) (q (w 0x76014802b1f1a 0x1bac00587d70019 0x3b4400180a50022 0x6944ab4025801a) (w 0x2bfc013802501f2 0xd3460e85011192 0x44375800b014a 0x7400680030dee)))) (q (q (q (w 0xa005c5b10007 0xc3408c400d8bca 0x26c4166822a8023 0x7600186d1096e) (w 0x9616682990fe5 0x19240628b35135d 0x34643a0402782d6 0x1c8c47383fd0a3e)) (q (w 0x5ac59a80c5004e 0x170c00140298006 0x18bc1a78bc48057 0xa602080288063) (w 0x35c1d981110841 0x2cd4456403985fe 0xb6c01c403f818a 0x2f7c7d640398006))) (q (q (w 0x1040138b450e32 0x179437b86e91f1a 0x1f5c7c640458006 0x2632022c6e9008a) (w 0x263c4a689a50bd6 0x2440c3404b8dd2 0x1364a888e1129e 0x43415f83930045)) (q (w 0x26ac1c78a011c46 0x2b044138ad713b6 0x1c6445888b3060a 0x564009804d17be) (w 0x1924204804b008a 0x1ba438e80cb0bca 0x8e00180a70dee 0x2c14158804f0039))))) (q (q (q (q (w 0x1c642808637104e 0x3e043f38cab1066 0x1ba41c4834b04fe 0x3e3434b84f70dee) (w 0xd2c3f38cba803b 0x3e3437b86e90712 0x3b442048fad003a 0x19fc51780c8803b)) (q (w 0x257c68b8b9f0c26 0x14942b584f901ae 0x3644ab8389166a 0x11600186e912a2) (w 0xc06582ef13a9 0x119c03383628097 0xe8470985a50b3e 0x32c177814d02fe))) (q (q (w 0xc418289da809b 0x2f7c38c88b315ae 0xd3c37b86e9008a 0x23a4031894c8063) (w 0x13401889a5131e 0x74177804b06de 0x32c26186f70046 0x61a00ec0a70812)) (q (w 0x25444ab856b0bf6 0xa637480288047 0x26ac4e0817500f5 0x2b5c014800f00be) (w 0x1c6445e88b3155e 0x1ba437e802317be 0x147c0f2400f9da2 0x2b5c1978089042a)))) (q (q (q (w 0x33242e488b30822 0x17944ed845b1356 0x39b2014c0030dd2 0x2bac19388bd1006) (w 0x8c5ef802903ea 0x3c0ac86e90dfa 0x9aa014c0030bca 0x5bc5578ad71a52)) (q (w 0x31a45b588bd1166 0x92a018c28d0dd2 0x324425b80458446 0x26944c68bdf0062) (w 0xa44c788e9129a 0x4bc17781590026 0x32c2f28649001e 0x7416d80a70812))) (q (q (w 0xb3c1ff400f8006 0xbfc01c842105a2 0x3b54011402985b6 0x39b448d402381b2) (w 0x2b5c3e880c301da 0x22cc45c8aaf1006 0x8c5ef8e5d117a 0x62018ced10dd2)) (q (w 0x6c17882f504ba 0x27c54c81bb0da6 0x1b9c4e9833b0cd2 0x3b540d6859b0042) (w 0x200c3e882cd004a 0x22f445c89ab1582 0x18bc66481a31162 0xb6c47889db1396))))))) (q (q (q (q (q (q (w 0x665ef81d90dfa 0x24e429a86370249 0x246c0fa8ed50142 0x18a010c34b0dd2) (w 0x2b5c13a80211cda 0x22f44598aaf1006 0x8c5ef80191cba 0x6637484c30dfa)) (q (w 0xe9425b82231919 0x25344d280631922 0x4bc00c898f11d2 0x102406584c30062) (w 0x108200cc02905b6 0x104420f8021865e 0xb6c0a683a11c26 0x8e00180cb05de))) (q (q (w 0x7ec19e82670671 0x1a8c1bd8669005e 0x232c55787d11f02 0x94317827f119e) (w 0xb6c16686e70976 0xcc0108410805f 0x9420f802f033a 0x4bc31782db0812)) (q (w 0xc01180cb05de 0x7400c800e8043 0xc6400a400f814e 0x358c1cf40158196) (w 0x1b4410584d71386 0x12a00cca55096e 0x295200eca1b0a02 0x66441984f904d2)))) (q (q (q (w 0xa3450d86491386 0x20cc27c8018804b 0x140402680251f22 0x286c065836f0712) (w 0x2774538840912d2 0x1fcc0fb40198006 0x32c01f8a5b05ba 0x72c20840259436)) (q (w 0x92017c0030b92 0x7400c8501025e 0x3c4d38a1b002a 0x562e28002801f) (w 0xa00cc6550005 0x190c001401d8b8e 0xc669d8002804b 0xa01cc4110005))) (q (q (w 0x10a4001403f958e 0x13600583968097 0xa005c00b1445 0x11fc001404f824e) (w 0x186087800280ab 0xa031c3a90005 0x89c001406584f6 0x3e55f800e8007)) (q (w 0x1d741fe84d106e1 0x19402a861f018a 0x84200ac065002a 0xbb2032c019004a) (w 0x19e15d83f9057a 0x22c42e5860113c1 0x1bdc0c0895300ce 0x1922033ca030dd2))))) (q (q (q (q (w 0x22f415d8aaf1f02 0x278430085cb1162 0xe2437486f70196 0x271c20489531322) (w 0x2afc0078a0300ce 0x35044588cc880cf 0x254c4d689ff0e46 0xf1c00686fd0dd2)) (q (w 0x3c4c88a030812 0x4ac29c859e801b 0xb6016800e80d3 0x26b40088021138d) (w 0x254c4ff862f0346 0x102401480230536 0xb6c00789911406 0x2afc016800d00ce))) (q (q (w 0x3ca007c015001b 0x32008c36b04ca 0xb3c06a40218936 0x12dc3f980cb0446) (w 0x29e400680550da2 0x6401284388047 0xb64ba800c8053 0x113415c81cf0021)) (q (w 0xaa008c45105de 0x14c19a80110052 0x13e411b899c8023 0x2bfc38c8aa51bd6) (w 0x3dc47c88833106e 0x15c1ae805101b2 0xbbc26a8b350006 0x4414d80cb03ca)))) (q (q (q (w 0x151c029802d083e 0x3c00686f70046 0x32c022400f8042 0xb6c0068055096e) (w 0x940e54011801e 0x368c645844c8043 0xba011c0550972 0x32c02a80490032)) (q (w 0x8416d80230072 0x8401183b70812 0x340088409083e 0x5fa008c00f05b6) (w 0x4ac3a58183008e 0x44089800300d2 0xe006800f05b6 0x36015805500c9))) (q (q (w 0xe01f8abf0005 0x25a2007c14d074d 0x294a008c56b00a6 0x139a00cca5500a6) (w 0x6404d82d50426 0xc000866909f2 0xc6452d803e8043 0x9602881c88047)) (q (w 0x1b3c39183e30739 0x14ac0e340298006 0xb600186f90c6e 0xb92017c0231f19) (w 0x2cdc4a881391d32 0x10c00e40458046 0x7609c831b05ca 0x1cfc38b80e1030d)))))) (q (q (q (q (q (w 0x32c02284c300ea 0x1c5c57540438006 0x253c324813315fe 0x23844a980430eda) (w 0x130c022801d00ea 0xc37486f90196 0xb9c0028e868087 0xc0658041004e)) (q (w 0x106c1d3899c804f 0x1d1401e851f1576 0x974014801b0baa 0x21544b085ff0382) (w 0x3b43dd80030196 0x3e044588acb00b6 0x38dc7218e2f005a 0x16040b886e90696))) (q (q (w 0x9c13f860d155e 0x22f440188b315ae 0xc2f786f915d6 0x350c16483f88053) (w 0xf8c0e1867b09ca 0x241fd8fc3012e 0x5c43068029000e 0x3e042c08e2f1c86)) (q (w 0x1cfc013827f0696 0x2abc4588acb0dd2 0x22cc56b88bd1006 0xc37c85ef15d6) (w 0x11dc0ab898c800f 0x1b3c38f8abf0c92 0x2ed43a28f511c5e 0x5d41a6805f1e52)))) (q (q (q (w 0x2abc56b80070a5e 0x22f44598ac11596 0x17bc0178aeb1162 0x1ba437c80cb0086) (w 0x161c5b540078006 0x17a437486f9024a 0xd2c00182870c5e 0x260118f8d004e)) (q (w 0xa340ba834d16d5 0x17a40218009005e 0xc37c86e9000e 0x2600e8968800f) (w 0x9416782d113f9 0x960038f17000e 0x1924013c06b134d 0xc00380cb157e))) (q (q (w 0x9fc7a68b6a8053 0x5d42f780290692 0x1c37c802513ba 0x1c00480230006) (w 0x3b544d540078196 0x1c0658061000a 0x11411d80030046 0x3eb2004c0230196)) (q (w 0x2652014c0cb003a 0x13c6e389b1000a 0x1bc50c8aa51422 0xa4057850109ee) (w 0x9400481750692 0xb60018007002a 0x2cc0e182d50b99 0x284425b8dc7132a))))) (q (q (q (q (w 0x13dc36286c700de 0x3d4405785011066 0x240ba83490052 0x54012802d0bd2) (w 0x239a003c003000e 0x1c1778ad100c6 0x267420d804c8013 0x15e200ac0031322)) (q (w 0x674293816f02e6 0x2b5c1a580bd04ea 0x19241d584d5155e 0x61c62288bd1166) (w 0x1c5c02986e915d6 0x1d406c88e112a6 0x742b5801112a2 0x32c37c80070986))) (q (q (w 0x26aa008c0230006 0x2afc324898f000a 0x7601180030196 0x3ca428f8e1300e5) (w 0xd3c07740258046 0x2b5c00e80250676 0x32c37c87191166 0x8c00389cb0bde)) (q (w 0xe9403940258006 0x1c4e5806f004a 0x1c1d780030046 0x2a012c0230022) (w 0x87c72b8f290a4e 0x2b5c58285ef0026 0xaec00381591166 0x391445886f9157e)))) (q (q (q (w 0x8c06586490022 0x19247b880270006 0x9400880cb157e 0x186c0ef400b8006) (w 0x395c01c8abb131a 0x2b440fc88e70712 0xd470d834b0066 0x78c00380cb05de)) (q (w 0x2abc6a1827f0bde 0x9e0018e45117a 0x3e441eb81550411 0xe246088ebb03da) (w 0x17418789a70386 0x2c13f802714e2 0x2c1455788030716 0x22c445e8ac11596))) (q (q (w 0x942f780071c8a 0x26c2005c0030022 0x9e00180051bd2 0x9c4ca8de30029) (w 0x22cc5658ad70a4e 0x1be457580131162 0x192455f80110bde 0x1bc1d281590196)) (q (w 0xc011800b000e 0x5c09e80208027 0x1bc009816514e2 0xc0058011000e) (w 0x7b4040867a8027 0x183400081c304ea 0x2abc70d814b1006 0x17bc37c8aeb117a))))))))) (q (q (q (q (w 0x2672000c00304fe 0x4f44ca805909f2 0xdec003812f134a 0x386c72180011576) (w 0x22cc0578aaf15ae 0x1be4575834b117a 0x4413f85ef0196 0x840ae40018006)) (q (w 0x29c409e806f002e 0x9400580130002 0xc00880cb000e 0x192401d800e8003) (w 0x2ffc6f580191582 0x3c841c4800509f2 0x44065805d061e 0x29c400b83af0d8e))) (q (q (w 0xc00380010dd2 0x1bc00b83b90046 0xc00380010dd2 0x4018802a8003) (w 0x600380cb05de 0x36459a80c510d9 0xbd2005c4090196 0x1b4c42a8bff02a6)) (q (w 0xd3c293869f021a 0x70c71d808301c2 0x200c4588ac10dd2 0x19c44598ad7117a) (w 0x22e43e886a30cd6 0x17a431786f91992 0xc000800b0506 0x2b5c2ad89ab0476)))) (q (q (q (w 0x32c37c8cc91166 0x7437488f1138e 0x8c001800b0002 0x7a007c02313ba) (w 0x32c00380090096 0x2aec2b882308013 0x22f456588031cda 0x1be42618aeb1162)) (q (w 0x102400085e90196 0x3d2008c0030012 0x5bc0b687c51906 0x3841a48d731ea2) (w 0x38ec00d89c3006e 0x1be40e18005029e 0xa3400485e90196 0x280c48f80010016))) (q (q (w 0x22c4560800f0022 0xc45e8803155e 0x3c00880cb02ba 0x1bc1dc8a1a800b) (w 0x3c840598011000e 0x3c0028e45157e 0x600180010016 0x151c09b8ded0019)) (q (w 0x1c06582ef0002 0x7e 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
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
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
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
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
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
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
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
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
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
  intro h28 h44 h60 h64 h66 h76 h82 h90 h100 h113 h116 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478501 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3512,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1023,Z4096,Z1023,Z1023⟩,(R u101 (R u65 Z1703 65) 101),(R u60 Z2667 60)⟩,⟨⟨(R u7 Z339 7),Z3780,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1194,(R u37 (R u7 Z1971 7) 37),Z2834⟩,⟨⟨Z602,Z3918,Z602,Z602⟩,Z1389,(R u60 (R u44 Z2240 44) 60),(R u57 Z3011 57)⟩,⟨⟨(R u76 Z790 76),Z4010,(R u76 Z790 76),(R u76 Z790 76)⟩,Z1556,(R u44 Z2436 44),Z3292⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3575,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1073 u69 69),Z4115,(R Z1073 u69 69),(R Z1073 u69 69)⟩,(R Z1814 u100 100),Z2758⟩,⟨⟨Z387,Z3828,Z387,Z387⟩,Z1219,Z2051,(R Z2880 u64 64)⟩,⟨⟨Z652,Z3936,Z652,Z652⟩,Z1469,Z2332,(R u57 Z3111 57)⟩,⟨⟨(R u1 Z821 1),Z4044,(R u1 Z821 1),(R u1 Z821 1)⟩,Z1581,Z2485,Z3321⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),Z3633,(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,⟨(R Z1123 u82 82),Z4133,(R Z1123 u82 82),(R Z1123 u82 82)⟩,(R u101 Z1889 101),Z2783⟩,⟨⟨(R u76 Z470 76),Z3868,(R u76 Z470 76),(R u76 Z470 76)⟩,(R u57 Z1250 57),(R u121 Z2109 121),(R u57 Z2914 57)⟩,⟨⟨Z703,Z3974,Z703,Z703⟩,Z1504,Z2362,(R Z3179 u64 64)⟩,⟨⟨Z924,Z4061,Z924,Z924⟩,Z1601,(R (R (R Z2588 u113 113) u116 116) u122 122),Z3380⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3708,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1161 71),Z4152,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u37 Z1912 37),Z2802⟩,⟨⟨Z535,Z3899,Z535,Z535⟩,(R (R u90 (R Z1336 u82 82) 90) u122 122),(R u44 Z2179 44),(R u121 Z2940 121)⟩,⟨⟨(R u71 Z745 71),Z3992,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1535,Z2388,Z3211⟩,⟨⟨Z969,(R Z4079 u100 100),Z969,Z969⟩,Z1636,Z2648,Z3449⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3528,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1044 u5 5),Z4102,(R Z1044 u5 5),(R Z1044 u5 5)⟩,Z1728,(R u37 Z2712 37)⟩,⟨⟨(R u7 Z343 7),Z3789,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1198,(R u101 (R u71 Z1997 71) 101),Z2841⟩,⟨⟨(R Z625 u5 5),Z3922,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1393,(R u37 Z2291 37),(R u57 Z3015 57)⟩,⟨⟨(R u76 Z796 76),Z4015,(R u76 Z796 76),(R u76 Z796 76)⟩,Z1560,Z2450,Z3299⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3591,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1080,Z4119,Z1080,Z1080⟩,(R u44 Z1827 44),Z2765⟩,⟨⟨Z410,Z3833,Z410,Z410⟩,Z1223,(R Z2059 u100 100),(R Z2885 u64 64)⟩,⟨⟨Z668,Z3961,Z668,Z668⟩,Z1483,Z2341,(R u57 Z3118 57)⟩,⟨⟨(R u65 Z854 65),Z4049,(R u65 Z854 65),(R u65 Z854 65)⟩,Z1585,(R u57 Z2493 57),Z3327⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3645,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R Z1128 u82 82),Z4138,(R Z1128 u82 82),(R Z1128 u82 82)⟩,(R u101 Z1895 101),Z2790⟩,⟨⟨(R u76 Z479 76),Z3876,(R u76 Z479 76),(R u76 Z479 76)⟩,(R Z1256 u26 26),(R u44 Z2132 44),(R u57 Z2919 57)⟩,⟨⟨(R u7 Z710 7),Z3979,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1514,Z2368,Z3183⟩,⟨⟨Z943,Z4066,Z943,Z943⟩,Z1605,(R (R (R Z2592 u82 82) u113 113) u122 122),Z3386⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3754,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1169 71),Z4157,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u101 Z1933 101),Z2806⟩,⟨⟨(R u76 Z575 76),Z3905,(R u76 Z575 76),(R u76 Z575 76)⟩,(R (R u90 (R Z1340 u82 82) 90) u122 122),(R Z2218 u108 108),(R u60 (R u57 Z2947 57) 60)⟩,⟨⟨(R u71 Z751 71),Z3997,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u90 Z1539 90),Z2408,(R Z3234 u64 64)⟩,⟨⟨Z993,Z4084,Z993,Z993⟩,Z1654,(R u60 Z2652 60),Z3472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3545,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1053,(R Z4106 u100 100),Z1053,Z1053⟩,Z1755,(R u101 Z2734 101)⟩,⟨⟨(R u71 Z364 71),Z3820,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1202,Z2023,Z2855⟩,⟨⟨Z635,Z3926,Z635,Z635⟩,Z1425,(R u101 Z2311 101),(R u121 Z3039 121)⟩,⟨⟨(R u76 Z801 76),Z4036,(R u76 Z801 76),(R u76 Z801 76)⟩,Z1565,Z2465,Z3306⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3613,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1094,Z4123,Z1094,Z1094⟩,(R u44 Z1836 44),Z2770⟩,⟨⟨(R u65 Z430 65),Z3858,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1227,(R u57 Z2070 57),Z2895⟩,⟨⟨Z678,Z3966,Z678,Z678⟩,Z1495,Z2346,(R u121 Z3137 121)⟩,⟨⟨Z871,(R Z4053 u100 100),Z871,Z871⟩,Z1590,Z2541,Z3335⟩⟩,⟨⟨⟨Z293,Z3666,Z293,Z293⟩,⟨(R u7 Z1137 7),Z4142,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u101 Z1901 101),Z2794⟩,⟨⟨Z509,Z3880,Z509,Z509⟩,(R u121 (R u90 Z1271 90) 121),Z2161,(R u57 Z2924 57)⟩,⟨⟨(R u7 Z720 7),Z3984,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u90 Z1527 90),Z2373,Z3199⟩,⟨⟨Z948,Z4070,Z948,Z948⟩,(R (R Z1628 u28 28) u64 64),Z2616,Z3405⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3758,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1175 71),Z4163,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u101 Z1937 101),Z2813⟩,⟨⟨(R u76 Z584 76),Z3909,(R u76 Z584 76),(R u76 Z584 76)⟩,(R Z1363 u28 28),Z2222,(R u57 Z2952 57)⟩,⟨⟨Z768,Z4002,Z768,Z768⟩,(R u90 Z1543 90),Z2415,Z3253⟩,⟨⟨Z1002,Z4088,Z1002,Z1002⟩,Z1658,(R u60 Z2658 60),Z3496⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3551,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1060,(R Z4110 u100 100),Z1060,Z1060⟩,Z1765,(R Z2748 u113 113)⟩,⟨⟨(R u71 Z368 71),Z3824,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1212,Z2030,Z2860⟩,⟨⟨(R Z647 u69 69),Z3930,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u90 (R u76 Z1432 76) 90),(R u101 Z2320 101),(R (R u60 (R Z3074 u28 28) 60) u64 64)⟩,⟨⟨Z808,Z4040,Z808,Z808⟩,Z1571,Z2476,(R Z3313 u124 124)⟩⟩,⟨⟨⟨Z153,Z3617,Z153,Z153⟩,⟨Z1106,Z4129,Z1106,Z1106⟩,(R u37 Z1880 37),Z2776⟩,⟨⟨Z447,Z3862,Z447,Z447⟩,Z1232,(R u121 Z2096 121),(R Z2908 u116 116)⟩,⟨⟨Z694,Z3970,Z694,Z694⟩,Z1499,Z2356,(R u121 Z3144 121)⟩,⟨⟨(R Z889 u26 26),Z4057,(R Z889 u26 26),(R Z889 u26 26)⟩,Z1595,Z2563,Z3352⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3690,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1146 7),Z4147,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u37 Z1907 37),Z2798⟩,⟨⟨(R u76 Z523 76),Z3884,(R u76 Z523 76),(R u76 Z523 76)⟩,(R u121 Z1279 121),(R Z2168 u122 122),(R u57 Z2929 57)⟩,⟨⟨(R u71 Z736 71),Z3988,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u90 Z1531 90),Z2379,(R Z3206 u122 122)⟩,⟨⟨Z961,Z4074,Z961,Z961⟩,(R (R Z1632 u28 28) u64 64),(R (R Z2642 u113 113) u116 116),Z3427⟩⟩,⟨⟨⟨Z334,Z3764,Z334,Z334⟩,Z1187,(R u101 Z1941 101),Z2829⟩,⟨⟨(R (R u76 Z596 76) u108 108),Z3913,(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,Z1367,(R u60 (R u44 Z2231 44) 60),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R Z780 u12 12),Z4006,(R Z780 u12 12),(R Z780 u12 12)⟩,Z1550,Z2430,Z3260⟩,⟨⟨(R (R Z1019 u82 82) u116 116),Z4092,(R (R Z1019 u82 82) u116 116),(R (R Z1019 u82 82) u116 116)⟩,(R u37 (R u1 Z1677 1) 37),(R u60 Z2662 60),Z3506⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3515,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1025,Z4099,Z1025,Z1025⟩,Z1712,Z2700⟩,⟨⟨(R u7 Z340 7),Z3783,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1195,(R u37 (R u7 Z1973 7) 37),Z2836⟩,⟨⟨Z605,Z3919,Z605,Z605⟩,Z1390,Z2276,(R u57 Z3012 57)⟩,⟨⟨(R u76 Z791 76),Z4011,(R u76 Z791 76),(R u76 Z791 76)⟩,Z1557,(R u44 Z2442 44),Z3293⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3577,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1075 u69 69),Z4116,(R Z1075 u69 69),(R Z1075 u69 69)⟩,Z1819,Z2760⟩,⟨⟨(R u1 Z392 1),Z3829,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1220,Z2052,(R Z2881 u64 64)⟩,⟨⟨Z656,Z3937,Z656,Z656⟩,Z1470,Z2333,(R u57 Z3112 57)⟩,⟨⟨(R u1 Z823 1),Z4045,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1582,(R Z2486 u108 108),Z3322⟩⟩,⟨⟨⟨Z261,Z3635,Z261,Z261⟩,⟨(R Z1124 u82 82),Z4134,(R Z1124 u82 82),(R Z1124 u82 82)⟩,(R u101 Z1890 101),Z2784⟩,⟨⟨(R u90 Z472 90),Z3873,(R u90 Z472 90),(R u90 Z472 90)⟩,(R u57 Z1251 57),Z2117,(R u57 Z2915 57)⟩,⟨⟨Z704,Z3975,Z704,Z704⟩,Z1508,Z2365,(R Z3180 u64 64)⟩,⟨⟨Z926,Z4063,Z926,Z926⟩,Z1602,(R (R (R (R Z2589 u82 82) u113 113) u116 116) u122 122),Z3382⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3710,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨(R u71 Z1163 71),Z4153,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u37 Z1913 37),Z2803⟩,⟨⟨Z538,Z3900,Z538,Z538⟩,(R (R u90 Z1337 90) u122 122),Z2185,(R u121 Z2941 121)⟩,⟨⟨(R u71 Z746 71),Z3993,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1536,Z2392,Z3225⟩,⟨⟨Z970,(R Z4080 u100 100),Z970,Z970⟩,Z1637,(R u60 Z2649 60),Z3452⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3530,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z1046 u5 5),(R Z4103 u100 100),(R Z1046 u5 5),(R Z1046 u5 5)⟩,Z1729,(R u37 Z2716 37)⟩,⟨⟨(R u7 Z344 7),Z3792,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1199,(R u101 (R u71 Z1999 71) 101),Z2843⟩,⟨⟨Z628,Z3923,Z628,Z628⟩,(R u90 Z1421 90),(R u101 Z2304 101),(R u121 Z3036 121)⟩,⟨⟨(R u76 Z797 76),Z4016,(R u76 Z797 76),(R u76 Z797 76)⟩,Z1562,(R Z2459 u64 64),Z3300⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3593,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1087,Z4120,Z1087,Z1087⟩,(R u44 Z1829 44),Z2766⟩,⟨⟨(R u65 Z415 65),Z3835,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1224,(R Z2060 u100 100),Z2887⟩,⟨⟨Z675,Z3963,Z675,Z675⟩,Z1487,Z2343,(R u57 Z3124 57)⟩,⟨⟨(R (R Z859 u82 82) u113 113),Z4050,(R (R Z859 u82 82) u113 113),(R (R Z859 u82 82) u113 113)⟩,Z1586,(R u57 Z2497 57),Z3328⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3651,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1129,Z4139,Z1129,Z1129⟩,(R u101 Z1896 101),Z2791⟩,⟨⟨(R u90 (R u76 Z482 76) 90),Z3877,(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,(R u121 (R u90 Z1265 90) 121),Z2142,(R u57 Z2920 57)⟩,⟨⟨(R u7 Z713 7),Z3980,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1515,Z2369,(R Z3184 u64 64)⟩,⟨⟨Z944,(R Z4067 u100 100),Z944,Z944⟩,Z1606,Z2594,Z3388⟩⟩,⟨⟨⟨(R u71 Z322 71),Z3755,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1171 71),Z4158,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u101 Z1934 101),Z2807⟩,⟨⟨(R u76 Z577 76),Z3906,(R u76 Z577 76),(R u76 Z577 76)⟩,Z1341,(R Z2219 u108 108),(R u60 (R u57 Z2948 57) 60)⟩,⟨⟨Z754,Z3998,Z754,Z754⟩,Z1540,Z2409,(R Z3235 u64 64)⟩,⟨⟨(R Z994 u28 28),Z4085,(R Z994 u28 28),(R Z994 u28 28)⟩,Z1655,Z2654,Z3473⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3547,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1054,(R Z4107 u100 100),Z1054,Z1054⟩,(R (R Z1760 u66 66) u100 100),(R u101 Z2736 101)⟩,⟨⟨(R u71 Z365 71),Z3821,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1205,Z2025,Z2856⟩,⟨⟨Z637,Z3927,Z637,Z637⟩,(R u76 Z1426 76),(R u101 Z2313 101),(R u121 Z3040 121)⟩,⟨⟨(R u76 Z802 76),Z4037,(R u76 Z802 76),(R u76 Z802 76)⟩,Z1566,Z2470,Z3310⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3614,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1098,Z4124,Z1098,Z1098⟩,(R u37 Z1873 37),Z2771⟩,⟨⟨(R u65 Z431 65),Z3859,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1228,(R u57 Z2074 57),Z2901⟩,⟨⟨Z679,Z3967,Z679,Z679⟩,Z1496,Z2348,(R u121 Z3138 121)⟩,⟨⟨Z877,Z4054,Z877,Z877⟩,Z1591,Z2542,Z3339⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3668,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u7 Z1139 7),Z4143,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u101 (R Z1904 u69 69) 101),Z2795⟩,⟨⟨Z512,Z3881,Z512,Z512⟩,(R u121 Z1274 121),(R (R Z2164 u108 108) u122 122),(R u57 Z2925 57)⟩,⟨⟨(R u7 Z722 7),Z3985,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1528,Z2374,Z3200⟩,⟨⟨Z950,Z4071,Z950,Z950⟩,(R (R Z1629 u28 28) u64 64),Z2618,Z3422⟩⟩,⟨⟨⟨(R u71 Z331 71),Z3760,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1182,Z4164,Z1182,Z1182⟩,(R u101 Z1938 101),Z2815⟩,⟨⟨(R u76 Z586 76),Z3910,(R u76 Z586 76),(R u76 Z586 76)⟩,(R Z1364 u28 28),(R u44 Z2225 44),(R u57 Z2954 57)⟩,⟨⟨Z772,Z4003,Z772,Z772⟩,(R u90 Z1544 90),Z2418,Z3257⟩,⟨⟨Z1004,Z4089,Z1004,Z1004⟩,Z1659,Z2659,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3559,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1067,(R Z4112 u100 100),Z1067,Z1067⟩,Z1773,Z2753⟩,⟨⟨(R u71 Z369 71),Z3825,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1213,Z2031,Z2863⟩,⟨⟨(R Z649 u69 69),Z3931,(R Z649 u69 69),(R Z649 u69 69)⟩,(R u90 (R u76 Z1434 76) 90),(R u101 Z2322 101),Z3105⟩,⟨⟨Z811,Z4041,Z811,Z811⟩,Z1572,(R Z2482 u108 108),(R Z3315 u124 124)⟩⟩,⟨⟨⟨Z154,Z3618,Z154,Z154⟩,⟨Z1111,Z4130,Z1111,Z1111⟩,(R u37 Z1882 37),Z2778⟩,⟨⟨Z458,Z3863,Z458,Z458⟩,Z1233,(R u121 Z2100 121),Z2909⟩,⟨⟨Z699,Z3971,Z699,Z699⟩,Z1500,Z2358,(R u121 Z3149 121)⟩,⟨⟨Z917,Z4058,Z917,Z917⟩,Z1597,Z2564,Z3353⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3691,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1148 7),Z4148,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u37 Z1908 37),Z2799⟩,⟨⟨(R u76 Z525 76),Z3886,(R u76 Z525 76),(R u76 Z525 76)⟩,(R u121 Z1280 121),(R (R Z2169 u108 108) u122 122),(R u121 Z2935 121)⟩,⟨⟨(R u71 Z739 71),Z3989,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u90 Z1532 90),Z2380,(R Z3207 u122 122)⟩,⟨⟨Z964,Z4075,Z964,Z964⟩,Z1633,(R (R Z2643 u113 113) u116 116),Z3428⟩⟩,⟨⟨⟨(R u7 Z335 7),Z3775,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1189,Z1957,Z2830⟩,⟨⟨(R (R u76 Z597 76) u108 108),Z3914,(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,Z1374,(R u44 Z2234 44),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨(R Z783 u12 12),Z4007,(R Z783 u12 12),(R Z783 u12 12)⟩,Z1553,Z2432,Z3261⟩,⟨⟨(R (R Z1020 u82 82) u116 116),Z4093,(R (R Z1020 u82 82) u116 116),(R (R Z1020 u82 82) u116 116)⟩,(R u37 (R u1 Z1678 1) 37),(R u60 Z2664 60),Z3508⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3519,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1028,Z4100,Z1028,Z1028⟩,Z1724,(R u37 Z2703 37)⟩,⟨⟨(R u7 Z341 7),Z3784,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1196,(R u37 (R u7 Z1974 7) 37),Z2837⟩,⟨⟨Z609,Z3920,Z609,Z609⟩,Z1391,(R u37 Z2278 37),(R u57 Z3013 57)⟩,⟨⟨Z794,Z4012,Z794,Z794⟩,Z1558,Z2444,Z3294⟩⟩,⟨⟨⟨Z88,Z3579,Z88,Z88⟩,⟨Z1076,Z4117,Z1076,Z1076⟩,(R u44 Z1820 44),Z2762⟩,⟨⟨(R u1 Z398 1),Z3830,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1221,Z2053,Z2882⟩,⟨⟨Z661,Z3938,Z661,Z661⟩,Z1475,Z2335,(R u57 Z3116 57)⟩,⟨⟨(R u65 Z849 65),Z4046,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1583,(R Z2487 u108 108),Z3324⟩⟩,⟨⟨⟨Z264,Z3639,Z264,Z264⟩,⟨(R Z1125 u82 82),Z4135,(R Z1125 u82 82),(R Z1125 u82 82)⟩,(R u101 Z1891 101),Z2786⟩,⟨⟨(R u90 Z476 90),Z3874,(R u90 Z476 90),(R u90 Z476 90)⟩,(R u57 Z1253 57),(R u44 Z2118 44),(R u57 Z2916 57)⟩,⟨⟨Z705,Z3976,Z705,Z705⟩,Z1509,Z2366,(R Z3181 u64 64)⟩,⟨⟨Z935,Z4064,Z935,Z935⟩,Z1603,(R (R (R Z2590 u82 82) u113 113) u116 116),Z3384⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3746,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1165 71),Z4154,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z1931,Z2804⟩,⟨⟨Z545,Z3901,Z545,Z545⟩,(R (R u90 (R Z1338 u82 82) 90) u122 122),Z2188,(R u121 Z2944 121)⟩,⟨⟨(R u71 Z748 71),Z3994,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u90 Z1537 90),Z2401,(R Z3232 u64 64)⟩,⟨⟨Z977,Z4082,Z977,Z977⟩,Z1641,Z2650,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3531,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1050,(R Z4104 u100 100),Z1050,Z1050⟩,Z1732,Z2722⟩,⟨⟨Z360,Z3801,Z360,Z360⟩,Z1200,(R u101 (R u71 Z2000 71) 101),Z2845⟩,⟨⟨Z631,Z3924,Z631,Z631⟩,(R u90 Z1422 90),(R u101 Z2307 101),(R u121 Z3037 121)⟩,⟨⟨Z798,Z4034,Z798,Z798⟩,Z1563,Z2463,Z3304⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3596,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1089,Z4121,Z1089,Z1089⟩,Z1831,Z2767⟩,⟨⟨(R u65 Z418 65),Z3837,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1225,Z2064,Z2888⟩,⟨⟨Z676,Z3964,Z676,Z676⟩,Z1489,Z2344,(R u121 Z3132 121)⟩,⟨⟨Z865,Z4051,Z865,Z865⟩,Z1588,(R u57 Z2499 57),Z3331⟩⟩,⟨⟨⟨Z287,Z3663,Z287,Z287⟩,⟨(R u7 Z1132 7),Z4140,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u101 Z1898 101),Z2792⟩,⟨⟨(R u90 Z485 90),Z3878,(R u90 Z485 90),(R u90 Z485 90)⟩,(R u121 (R u90 Z1268 90) 121),Z2148,(R u57 Z2922 57)⟩,⟨⟨(R u7 Z714 7),Z3982,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1516,Z2371,Z3187⟩,⟨⟨Z945,Z4068,Z945,Z945⟩,Z1608,Z2601,Z3390⟩⟩,⟨⟨⟨(R u71 Z327 71),Z3756,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1172 71),Z4160,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u101 Z1935 101),Z2808⟩,⟨⟨(R u76 Z578 76),Z3907,(R u76 Z578 76),(R u76 Z578 76)⟩,Z1355,(R Z2220 u108 108),(R u60 (R u57 Z2949 57) 60)⟩,⟨⟨Z758,Z4000,Z758,Z758⟩,Z1541,Z2411,(R Z3236 u64 64)⟩,⟨⟨(R Z995 u28 28),Z4086,(R Z995 u28 28),(R Z995 u28 28)⟩,Z1656,(R u60 Z2655 60),Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3548,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1056,(R Z4108 u100 100),Z1056,Z1056⟩,(R (R Z1761 u66 66) u100 100),(R u101 Z2740 101)⟩,⟨⟨(R u71 Z366 71),Z3822,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1209,Z2027,Z2858⟩,⟨⟨Z644,Z3928,Z644,Z644⟩,(R u76 Z1428 76),(R u101 Z2316 101),(R u121 Z3041 121)⟩,⟨⟨(R u76 Z803 76),(R Z4038 u100 100),(R u76 Z803 76),(R u76 Z803 76)⟩,Z1568,Z2471,(R Z3311 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3615,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1102,Z4125,Z1102,Z1102⟩,(R u37 Z1875 37),Z2772⟩,⟨⟨Z436,Z3860,Z436,Z436⟩,Z1229,Z2086,(R Z2906 u116 116)⟩,⟨⟨Z685,(R Z3968 u100 100),Z685,Z685⟩,Z1497,Z2349,(R u121 Z3142 121)⟩,⟨⟨Z880,Z4055,Z880,Z880⟩,Z1592,Z2547,Z3341⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3670,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u7 Z1141 7),Z4145,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z1905,Z2796⟩,⟨⟨(R Z515 u12 12),Z3882,(R Z515 u12 12),(R Z515 u12 12)⟩,(R u121 Z1276 121),(R (R Z2166 u108 108) u122 122),(R u57 Z2926 57)⟩,⟨⟨(R u7 Z723 7),Z3986,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1529,Z2375,Z3204⟩,⟨⟨Z952,Z4072,Z952,Z952⟩,(R Z1630 u64 64),Z2619,Z3424⟩⟩,⟨⟨⟨(R u71 Z332 71),Z3762,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1184,Z4167,Z1184,Z1184⟩,(R u101 Z1939 101),Z2817⟩,⟨⟨(R (R u76 Z594 76) u108 108),Z3911,(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,(R Z1365 u28 28),(R u60 (R u44 Z2226 44) 60),Z2999⟩,⟨⟨Z774,Z4004,Z774,Z774⟩,(R u90 Z1545 90),Z2420,Z3258⟩,⟨⟨(R Z1017 u82 82),Z4090,(R Z1017 u82 82),(R Z1017 u82 82)⟩,(R u37 (R u1 Z1666 1) 37),Z2660,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3572,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1070 u69 69),(R Z4113 u100 100),(R Z1070 u69 69),(R Z1070 u69 69)⟩,Z1787,Z2754⟩,⟨⟨(R u71 Z370 71),Z3826,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1215,Z2032,Z2866⟩,⟨⟨(R Z650 u69 69),Z3932,(R Z650 u69 69),(R Z650 u69 69)⟩,(R u76 Z1437 76),Z2325,(R u57 Z3106 57)⟩,⟨⟨(R u1 Z814 1),Z4042,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1579,(R Z2483 u108 108),Z3317⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3619,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1112,Z4131,Z1112,Z1112⟩,(R u37 Z1885 37),Z2780⟩,⟨⟨(R u76 Z467 76),Z3864,(R u76 Z467 76),(R u76 Z467 76)⟩,Z1235,(R u121 Z2102 121),(R Z2910 u116 116)⟩,⟨⟨Z701,Z3972,Z701,Z701⟩,Z1502,Z2359,(R u121 Z3150 121)⟩,⟨⟨Z919,Z4059,Z919,Z919⟩,Z1598,Z2565,Z3359⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3696,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1149 7),Z4149,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u37 Z1909 37),Z2800⟩,⟨⟨(R u76 Z526 76),Z3897,(R u76 Z526 76),(R u76 Z526 76)⟩,(R u90 Z1315 90),Z2170,(R u121 Z2937 121)⟩,⟨⟨(R u71 Z740 71),Z3990,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u90 Z1533 90),Z2382,(R Z3209 u122 122)⟩,⟨⟨Z966,Z4077,Z966,Z966⟩,Z1634,(R (R Z2644 u113 113) u116 116),Z3430⟩⟩,⟨⟨⟨(R u7 Z337 7),Z3776,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1191,Z1958,Z2832⟩,⟨⟨(R (R u76 Z598 76) u108 108),(R Z3915 u100 100),(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,Z1384,(R u60 (R u44 Z2235 44) 60),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨(R u76 Z785 76),Z4008,(R u76 Z785 76),(R u76 Z785 76)⟩,Z1554,Z2434,Z3262⟩,⟨⟨(R Z1021 u116 116),Z4094,(R Z1021 u116 116),(R Z1021 u116 116)⟩,(R u101 (R u65 Z1692 65) 101),(R u60 Z2665 60),Z3509⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3524,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1032,Z4101,Z1032,Z1032⟩,Z1726,(R u37 Z2710 37)⟩,⟨⟨(R u7 Z342 7),Z3787,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1197,(R u101 (R u71 Z1988 71) 101),Z2839⟩,⟨⟨(R Z621 u5 5),Z3921,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1392,(R u37 Z2285 37),(R u57 Z3014 57)⟩,⟨⟨(R u76 Z795 76),Z4013,(R u76 Z795 76),(R u76 Z795 76)⟩,Z1559,(R u44 Z2448 44),Z3298⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3589,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1077,Z4118,Z1077,Z1077⟩,Z1825,Z2764⟩,⟨⟨(R u1 Z402 1),Z3832,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1222,Z2057,(R Z2884 u64 64)⟩,⟨⟨Z664,Z3960,Z664,Z664⟩,Z1476,Z2339,(R u57 Z3117 57)⟩,⟨⟨(R u65 Z851 65),Z4048,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1584,(R u57 Z2490 57),Z3326⟩⟩,⟨⟨⟨Z267,Z3644,Z267,Z267⟩,⟨(R Z1127 u82 82),Z4136,(R Z1127 u82 82),(R Z1127 u82 82)⟩,(R u101 Z1892 101),Z2788⟩,⟨⟨(R u90 (R u76 Z478 76) 90),Z3875,(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,(R u57 Z1254 57),(R u44 Z2119 44),(R u57 Z2918 57)⟩,⟨⟨(R u7 Z707 7),Z3978,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1510,Z2367,(R Z3182 u64 64)⟩,⟨⟨Z940,Z4065,Z940,Z940⟩,Z1604,(R (R (R (R Z2591 u82 82) u113 113) u116 116) u122 122),Z3385⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3752,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1167 71),Z4156,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u101 Z1932 101),Z2805⟩,⟨⟨(R u76 Z573 76),Z3902,(R u76 Z573 76),(R u76 Z573 76)⟩,(R (R u90 (R Z1339 u82 82) 90) u122 122),(R Z2217 u108 108),(R (R u121 (R Z2945 u113 113) 121) u122 122)⟩,⟨⟨(R u71 Z749 71),Z3995,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u90 Z1538 90),Z2404,(R Z3233 u64 64)⟩,⟨⟨(R Z992 u28 28),Z4083,(R Z992 u28 28),(R Z992 u28 28)⟩,Z1653,Z2651,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3534,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1051,(R Z4105 u100 100),Z1051,Z1051⟩,Z1734,(R u101 Z2729 101)⟩,⟨⟨(R u71 Z362 71),Z3816,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1201,Z2011,Z2850⟩,⟨⟨Z632,Z3925,Z632,Z632⟩,(R u90 (R u76 Z1423 76) 90),(R u101 Z2310 101),(R u121 Z3038 121)⟩,⟨⟨Z800,Z4035,Z800,Z800⟩,Z1564,Z2464,Z3305⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3610,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1091,Z4122,Z1091,Z1091⟩,(R u44 Z1833 44),Z2768⟩,⟨⟨(R u65 Z424 65),Z3854,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1226,(R u57 Z2067 57),Z2889⟩,⟨⟨Z677,Z3965,Z677,Z677⟩,Z1494,Z2345,(R u121 Z3136 121)⟩,⟨⟨Z868,Z4052,Z868,Z868⟩,Z1589,(R u57 Z2503 57),Z3333⟩⟩,⟨⟨⟨Z289,Z3665,Z289,Z289⟩,⟨(R u7 Z1135 7),Z4141,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u101 Z1899 101),Z2793⟩,⟨⟨Z493,Z3879,Z493,Z493⟩,(R u121 (R u90 Z1270 90) 121),Z2152,(R u57 Z2923 57)⟩,⟨⟨(R u7 Z716 7),Z3983,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1520,Z2372,Z3188⟩,⟨⟨Z947,Z4069,Z947,Z947⟩,(R Z1627 u28 28),Z2615,Z3397⟩⟩,⟨⟨⟨(R u71 Z328 71),Z3757,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1174 71),Z4161,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u101 Z1936 101),Z2811⟩,⟨⟨(R u76 Z583 76),Z3908,(R u76 Z583 76),(R u76 Z583 76)⟩,(R Z1362 u28 28),(R Z2221 u108 108),(R u57 Z2951 57)⟩,⟨⟨Z761,Z4001,Z761,Z761⟩,Z1542,Z2414,Z3251⟩,⟨⟨(R Z996 u28 28),Z4087,(R Z996 u28 28),(R Z996 u28 28)⟩,Z1657,(R u60 Z2656 60),Z3491⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3550,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨Z1058,(R Z4109 u100 100),Z1058,Z1058⟩,(R (R Z1762 u66 66) u100 100),(R u101 Z2742 101)⟩,⟨⟨(R u71 Z367 71),Z3823,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1210,Z2028,Z2859⟩,⟨⟨(R Z646 u69 69),Z3929,(R Z646 u69 69),(R Z646 u69 69)⟩,(R u90 Z1431 90),(R u101 Z2317 101),(R Z3050 u124 124)⟩,⟨⟨Z804,Z4039,Z804,Z804⟩,Z1569,Z2475,(R Z3312 u124 124)⟩⟩,⟨⟨⟨Z141,Z3616,Z141,Z141⟩,⟨Z1104,Z4128,Z1104,Z1104⟩,(R u37 Z1879 37),Z2773⟩,⟨⟨Z440,Z3861,Z440,Z440⟩,Z1231,(R u121 Z2093 121),(R Z2907 u116 116)⟩,⟨⟨Z689,Z3969,Z689,Z689⟩,Z1498,Z2351,(R u121 Z3143 121)⟩,⟨⟨Z883,Z4056,Z883,Z883⟩,Z1594,Z2562,Z3351⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3677,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u7 Z1145 7),Z4146,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u37 Z1906 37),Z2797⟩,⟨⟨(R u76 Z522 76),Z3883,(R u76 Z522 76),(R u76 Z522 76)⟩,(R u121 Z1277 121),(R (R Z2167 u108 108) u122 122),(R u57 Z2927 57)⟩,⟨⟨(R u71 Z733 71),(R Z3987 u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,Z1530,Z2377,(R Z3205 u122 122)⟩,⟨⟨Z958,Z4073,Z958,Z958⟩,(R (R Z1631 u28 28) u64 64),(R (R Z2641 u113 113) u116 116),Z3425⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z3763,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1186,(R u101 Z1940 101),Z2824⟩,⟨⟨(R (R u76 Z595 76) u108 108),Z3912,(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,(R Z1366 u28 28),(R u60 (R u44 Z2229 44) 60),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z778,(R Z4005 u100 100),Z778,Z778⟩,Z1546,Z2427,Z3259⟩,⟨⟨(R (R Z1018 u82 82) u116 116),Z4091,(R (R Z1018 u82 82) u116 116),(R (R Z1018 u82 82) u116 116)⟩,(R u37 (R u1 Z1672 1) 37),(R u60 Z2661 60),Z3505⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3574,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1072 u69 69),Z4114,(R Z1072 u69 69),(R Z1072 u69 69)⟩,(R Z1813 u100 100),Z2755⟩,⟨⟨Z386,Z3827,Z386,Z386⟩,Z1217,Z2033,Z2872⟩,⟨⟨(R Z651 u69 69),Z3935,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1447,Z2329,(R u57 Z3110 57)⟩,⟨⟨(R u1 Z817 1),Z4043,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1580,(R Z2484 u108 108),Z3319⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3620,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1117,Z4132,Z1117,Z1117⟩,(R u37 (R Z1888 u5 5) 37),Z2781⟩,⟨⟨(R u90 (R u76 Z469 76) 90),Z3866,(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,(R u57 Z1248 57),(R u121 Z2106 121),(R Z2911 u116 116)⟩,⟨⟨Z702,Z3973,Z702,Z702⟩,Z1503,Z2361,Z3158⟩,⟨⟨Z922,Z4060,Z922,Z922⟩,Z1600,Z2567,Z3372⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3706,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1158 71),Z4151,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u37 Z1910 37),Z2801⟩,⟨⟨(R u76 Z529 76),Z3898,(R u76 Z529 76),(R u76 Z529 76)⟩,(R u90 Z1326 90),(R u44 Z2177 44),(R u121 Z2938 121)⟩,⟨⟨(R u71 Z742 71),Z3991,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1534,Z2385,(R Z3210 u122 122)⟩,⟨⟨Z968,Z4078,Z968,Z968⟩,Z1635,(R Z2646 u113 113),Z3446⟩⟩,⟨⟨⟨(R u7 Z338 7),Z3778,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1193,(R u37 (R u7 Z1962 7) 37),Z2833⟩,⟨⟨Z599,(R Z3916 u100 100),Z599,Z599⟩,Z1388,(R u60 (R u44 Z2237 44) 60),(R u57 Z3010 57)⟩,⟨⟨Z787,Z4009,Z787,Z787⟩,Z1555,Z2435,Z3263⟩,⟨⟨(R (R Z1022 u82 82) u116 116),Z4095,(R (R Z1022 u82 82) u116 116),(R (R Z1022 u82 82) u116 116)⟩,(R u101 (R u65 Z1698 65) 101),Z2666,Z3510⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
