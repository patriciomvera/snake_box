import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s2462741 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 14228774996) (lf 155653) (lf 155653)) (lf 11879702695) (lf 9298167940976811344076) (lf 3326221)) (node (lf 1302663) (lf 8523309103) (lf 108203214782563847118798918) (lf 3391829)) (node (lf 102815008792731) (lf 7315497029) (lf 140203773485287) (lf 3441023)) (node (lf 11476983971) (lf 9076798002144061571270) (lf 8389615707) (lf 524328))) (node (node (node (lf 2483134469) (lf 126458199326806) (lf 2483134469) (lf 2483134469)) (lf 1548467) (lf 140202833862815) (lf 3391773)) (node (lf 14027202705) (lf 1613893) (lf 7047258153) (lf 3318163)) (node (lf 88521223397525) (lf 1695943) (lf 1007735) (lf 1105999)) (node (lf 15369347237) (lf 15101272277) (lf 14020088513050675347516) (lf 11543371820))) (node (node (lf 1122439) (lf 1126003273486385306) (lf 9445746397716005191840) (lf 3440941)) (node (lf 46731190542357) (lf 12027736546106338197510) (lf 1941613) (lf 3408231)) (node (lf 10805829787) (lf 14295916691) (lf 2056371) (lf 10469212184)) (node (lf 1333122667058085924) (lf 16846119067) (lf 8523833455) (lf 123157785346106))) (node (node (lf 86321394720901) (lf 12685107357) (lf 8634112179769926238370) (lf 3522881)) (node (lf 117657878806662) (lf 876621) (lf 130307900350637) (lf 3391859)) (node (lf 53330676293657) (lf 121510599237843) (lf 2023655) (lf 94568469331996)) (node (lf 1053944578930204834) (lf 123709890978005) (lf 3162371) (lf 1597519)))) (node (node (node (node (lf 1204357) (lf 16912449615) (lf 1204357) (lf 1204357)) (lf 16040452263) (lf 53332690034775) (lf 3260687)) (node (lf 1187857) (lf 11732696719620588290078) (lf 131407277777123) (lf 3539285)) (node (lf 120409073901723) (lf 15906513101) (lf 7315726417) (lf 10470088732)) (node (lf 8338730055520019054755) (lf 9076798002144061472918) (lf 17114833147) (lf 1695784))) (node (node (node (lf 78582687194285503361908741) (lf 126458870415456) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1548453) (lf 1843297) (lf 3178789)) (node (lf 82814444134824463330082835) (lf 11953940561512599404548) (lf 1908965) (lf 3440993)) (node (lf 88521223348365) (lf 6510223437) (lf 1007699) (lf 14362001415)) (node (lf 2751782947) (lf 6376104027) (lf 14020088509751603462204) (lf 123156845821996))) (node (node (lf 1122313) (lf 35738222026797) (lf 1859683) (lf 3408183)) (node (lf 14295408787) (lf 15637995717) (lf 59930565189677) (lf 3539303)) (node (lf 14966579351) (lf 8043744303020015894674) (lf 1126035161941164210) (lf 524312)) (node (lf 1400875) (lf 68725987057755) (lf 141304358887647) (lf 139650460008506))) (node (node (lf 112710479093893) (lf 12684992669) (lf 107598382910851810972958756) (lf 3227973)) (node (lf 48929945346069) (lf 12175328519692063703106) (lf 130307497500845) (lf 3449251)) (node (lf 123705863954589) (lf 121510599237829) (lf 16577781975) (lf 13087506460)) (node (lf 11068532865973856059404) (lf 121510733455517) (lf 3252619) (lf 14362894422)))) (node (node (node (node (lf 1335431) (lf 117661971955796) (lf 1335431) (lf 1335431)) (lf 417827) (lf 69825498701855) (lf 3375385)) (node (lf 5435957257) (lf 565315) (lf 9076870068535266394278) (lf 3473751)) (node (lf 1286173) (lf 15906611405) (lf 202317522370640) (lf 11543830572)) (node (lf 24741763391493) (lf 48934106603545) (lf 17114816747) (lf 15301640232))) (node (node (node (lf 13221666949) (lf 138553766936676) (lf 13221666949) (lf 13221666949)) (lf 319511) (lf 12986944728738600517664) (lf 3457321)) (node (lf 14161191059) (lf 14295801989) (lf 16040960235) (lf 3539297)) (node (lf 8117414157133615939724) (lf 1008921229322190992) (lf 679987) (lf 15301640199)) (node (lf 6912598055) (lf 14967087323) (lf 141304224522429) (lf 139649520484396))) (node (node (lf 9740061023700435124228) (lf 68723570860077) (lf 7181492323) (lf 3195197)) (node (lf 14295408773) (lf 1044953874766020804) (lf 7315693613) (lf 3309935)) (node (lf 35736342749209) (lf 51132995510293) (lf 2023543) (lf 14227767320)) (node (lf 102816082665643) (lf 53332555767885) (lf 1153061709118554334) (lf 1695808))) (node (node (lf 139271) (lf 532539) (lf 130307497435301) (lf 3162443)) (node (lf 10330573011789929414664) (lf 1925325) (lf 1135037413930401964) (lf 3391869)) (node (lf 1335331) (lf 972894631594852500) (lf 2023641) (lf 117658213859356)) (node (lf 6936768500368374268044) (lf 123709890928797) (lf 3482023) (lf 15302418532)))) (node (node (node (node (lf 873787397950718084) (lf 138552693194836) (lf 873787397950718084) (lf 873787397950718084)) (lf 1466531) (lf 105785658223678075989245982) (lf 3490073)) (node (lf 11879456905) (lf 1614019) (lf 1908841) (lf 3490139)) (node (lf 51131384569877) (lf 647239) (lf 1007733) (lf 1105984)) (node (lf 11611185315) (lf 14564384981) (lf 16846119099) (lf 102266124582956))) (node (node (node (lf 73735) (lf 139654889193596) (lf 73735) (lf 73735)) (lf 1531963) (lf 141302345474257) (lf 3195179)) (node (lf 1220629) (lf 125908377182341) (lf 16040943843) (lf 3457381)) (node (lf 6375612447) (lf 5704933395) (lf 2023635) (lf 16912449543)) (node (lf 22542605918217) (lf 14967070931) (lf 1153060609606779068) (lf 12482895930))) (node (node (lf 24740957888517) (lf 68723839311901) (lf 15369789603) (lf 3408193)) (node (lf 2080579607) (lf 1044953874766020744) (lf 68726792429613) (lf 3457393)) (node (lf 53328528777241) (lf 102762974726248130400632852) (lf 7986798679) (lf 15435874328)) (node (lf 102816082649251) (lf 68725987057693) (lf 141304359002337) (lf 15301640256))) (node (node (lf 9961593105864873607174) (lf 1040449) (lf 1062975421309026468) (lf 3342667)) (node (lf 32437673631771) (lf 1053962173398220994) (lf 8523735143) (lf 3506557)) (node (lf 87650737709102135901454371) (lf 103367511432038939215151174) (lf 140753999036632) (lf 138548935098396)) (node (lf 7449468971) (lf 139103053717709) (lf 3178761) (lf 16913031292))))) (node (node (node (node (node (lf 286725) (lf 14362001487) (lf 286725) (lf 286725)) (lf 16040468655) (lf 8265136760400524181660) (lf 3162383)) (node (lf 1433735) (lf 8523309087) (lf 108203214782563847118798886) (lf 3424597)) (node (lf 102814874558611) (lf 5167947789) (lf 1076488969238724782) (lf 196615)) (node (lf 12013854883) (lf 8191327264458147414166) (lf 8389615675) (lf 548904))) (node (node (node (lf 4630618117) (lf 138552827412566) (lf 4630618117) (lf 4630618117)) (lf 1466533) (lf 140202699612375) (lf 3522845)) (node (lf 1204243) (lf 55531042086981) (lf 15638257893) (lf 3342687)) (node (lf 88521223397517) (lf 1827023) (lf 974947) (lf 1695879)) (node (lf 15369281669) (lf 15101272277) (lf 14020088513050675216444) (lf 13892943916))) (node (node (lf 1237127) (lf 9224218816401005428890) (lf 9445746397716005126304) (lf 3457325)) (node (lf 46730922074117) (lf 15503909063) (lf 7315742821) (lf 3424615)) (node (lf 10805829783) (lf 14698602707) (lf 1859795) (lf 327704)) (node (lf 10920940888539839889416) (lf 9224371956933029675162) (lf 8523735135) (lf 125356808634426))) (node (node (lf 95117487743109) (lf 16980091067) (lf 1876069) (lf 3547567)) (node (lf 117658348609670) (lf 745551) (lf 139104127639725) (lf 3424627)) (node (lf 53330676293649) (lf 121510330785989) (lf 2023639) (lf 102265050841116)) (node (lf 1417261) (lf 139103322218715) (lf 3187075) (lf 14227767363)))) (node (node (node (node (lf 1335429) (lf 16913129596) (lf 1335429) (lf 1335429)) (lf 11879694480) (lf 69825498701915) (lf 3293455)) (node (lf 1140957193) (lf 4362575905) (lf 131407277777095) (lf 3359063)) (node (lf 120409073868947) (lf 14832738501) (lf 1657385143260479568) (lf 327687)) (node (lf 1351717) (lf 9076798001593970114710) (lf 16980599019) (lf 14227767336))) (node (node (node (lf 10000343173) (lf 138553498501216) (lf 10000343173) (lf 10000343173)) (lf 1548437) (lf 53332555800657) (lf 3375401)) (node (lf 10134659219) (lf 14295867589) (lf 1925227) (lf 3473761)) (node (lf 121506572181645) (lf 6510223377) (lf 1007667) (lf 14362402902)) (node (lf 3154452519) (lf 6376087635) (lf 141304224768221) (lf 125355869110316))) (node (node (lf 22541666164741) (lf 35738222026781) (lf 6913040483) (lf 3473719)) (node (lf 10537312389) (lf 13356277897) (lf 68726792478765) (lf 3457387)) (node (lf 999887088878043286) (lf 1744981) (lf 8389566565) (lf 548888)) (node (lf 58827831877675) (lf 53332555816989) (lf 9445881521099734106334) (lf 548928))) (node (node (lf 112711552835717) (lf 16980091053) (lf 107598678058756990325784612) (lf 3211591)) (node (lf 48930482233353) (lf 1695949) (lf 139104127393965) (lf 3187075)) (node (lf 123705863938193) (lf 121510599237781) (lf 17249001705) (lf 10469629980)) (node (lf 11068532865973856010252) (lf 139103053766813) (lf 3326211) (lf 15033172035)))) (node (node (node (node (lf 1335443) (lf 123159530176596) (lf 1335443) (lf 1335443)) (lf 417811) (lf 69825364451415) (lf 3408153)) (node (lf 5436088337) (lf 581699) (lf 8781695141208057757862) (lf 3490135)) (node (lf 33537319477269) (lf 14832738445) (lf 202317522337872) (lf 12482723847)) (node (lf 55528357437477) (lf 53332287348761) (lf 17114816731) (lf 15435874344))) (node (node (node (lf 13221798021) (lf 139653278580836) (lf 13221798021) (lf 13221798021)) (lf 974887) (lf 12986944728738332016672) (lf 3506473)) (node (lf 10403111059) (lf 15369543813) (lf 15906726115) (lf 3375461)) (node (lf 8117414155484147122316) (lf 1728595) (lf 111830139851395718072385586) (lf 15301927012)) (node (lf 127005338427555) (lf 14832853203) (lf 139104127525053) (lf 12482773050))) (node (node (lf 79174032212100) (lf 68723570860061) (lf 6913024035) (lf 3211583)) (node (lf 954848892909928580) (lf 972891882010476680) (lf 8389501005) (lf 3375473)) (node (lf 53330676293663) (lf 64327672045589) (lf 8523800679) (lf 14362001432)) (node (lf 102815948431523) (lf 68725987057749) (lf 1153061708850118878) (lf 14227767360))) (node (node (lf 647185) (lf 4362559519) (lf 1062977070778040516) (lf 3195211)) (node (lf 10330573015638421454856) (lf 1794243) (lf 1957999) (lf 3416479)) (node (lf 2617548835) (lf 990909030104334484) (lf 2105577) (lf 123155772080156)) (node (lf 8707709976289488486564) (lf 139103322218701) (lf 3490053) (lf 15435874371)))) (node (node (node (node (lf 1089541) (lf 139652204838996) (lf 1089541) (lf 1089541)) (lf 1466515) (lf 123710025195735) (lf 3522841)) (node (lf 14026940553) (lf 1630403) (lf 7047274597) (lf 3162463)) (node (lf 85837127537679366701088780) (lf 778319) (lf 958563) (lf 1597447)) (node (lf 125905692565667) (lf 14564384981) (lf 9372081034554964132026) (lf 11543248940))) (node (node (lf 188423) (lf 846779546229620890) (lf 141302345441441) (lf 3309867)) (node (lf 15944596496403) (lf 8412670172895966150788) (lf 16040943787) (lf 3506533)) (node (lf 6375596059) (lf 5839151123) (lf 2023603) (lf 16912539772)) (node (lf 57727112241161) (lf 16846151899) (lf 1139548160517701820) (lf 13893058618))) (node (node (lf 9887797112474236461060) (lf 68723570745373) (lf 15772475619) (lf 3440961)) (node (lf 5838675991) (lf 1044953874766004360) (lf 59930162339885) (lf 3482023)) (node (lf 53330676293661) (lf 102762974708232082422267924) (lf 974951) (lf 16912449560)) (node (lf 129205167055019) (lf 68725718556749) (lf 17249067233) (lf 15435874368))) (node (node (lf 1187975) (lf 483375) (lf 1062977070777794724) (lf 3178833)) (node (lf 32437539397651) (lf 1679437) (lf 7449927727) (lf 3539325)) (node (lf 11208532131) (lf 103367511432038939215151126) (lf 2056315) (lf 139648446742556)) (node (lf 385063) (lf 121510330736797) (lf 3211529) (lf 17046683715))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15033172047) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11745452199) (lf 9298167940976811278492) (lf 3211535)) (node (lf 1433759) (lf 1040431) (lf 108203214755541699262988326) (lf 3473749)) (node (lf 120409073885339) (lf 14027432133) (lf 1144045712696787118) (lf 1105944)) (node (lf 15235080355) (lf 9076798002144061571222) (lf 8523833451) (lf 1597480))) (node (node (node (lf 4630683653) (lf 139652339056726) (lf 4630683653) (lf 4630683653)) (lf 1466517) (lf 8265145767599913156766) (lf 3178785)) (node (lf 1543675923) (lf 55531042021381) (lf 15638257893) (lf 3375457)) (node (lf 86322065875085) (lf 1958095) (lf 974931) (lf 14227767303)) (node (lf 1026915284114751620) (lf 1777877) (lf 14020088513050138345532) (lf 116559775957036))) (node (node (lf 1368199) (lf 1126002723126591642) (lf 9445746397715736690848) (lf 3522861)) (node (lf 10537312403) (lf 8486466157489704943750) (lf 8389501035) (lf 3457383)) (node (lf 10671579287) (lf 14430134419) (lf 1859763) (lf 11543085080)) (node (lf 1333122667058085896) (lf 1810525) (lf 14093884496544902529118) (lf 126456320278586))) (node (node (lf 95118293082253) (lf 103916399599773) (lf 107598678076773038304280644) (lf 3178821)) (node (lf 18143619768341) (lf 876623) (lf 139104127590605) (lf 3539315)) (node (lf 87046200935750735069642768) (lf 121510330785941) (lf 17114783975) (lf 10469507100)) (node (lf 11068532865973856059428) (lf 123709890977949) (lf 3195139) (lf 14228676692)))) (node (node (node (node (lf 1597573) (lf 17046683727) (lf 1597573) (lf 1597573)) (lf 1466419) (lf 69825498701911) (lf 3326223)) (node (lf 5435957261) (lf 175926223011872) (lf 131407143526599) (lf 3408215)) (node (lf 981871590655615122) (lf 15906480325) (lf 202317522370664) (lf 1105960)) (node (lf 24741763391523) (lf 1777753) (lf 16980599003) (lf 14362001448))) (node (node (node (lf 11074084997) (lf 139653010145376) (lf 11074084997) (lf 11074084997)) (lf 1351829) (lf 53332287299617) (lf 3408169)) (node (lf 10403094675) (lf 15369609413) (lf 7449960491) (lf 3490145)) (node (lf 6936696433977169445004) (lf 12396644407632502292496) (lf 811091) (lf 15033171975)) (node (lf 56628003282983) (lf 6376087579) (lf 139105067180253) (lf 126455380754476))) (node (node (lf 22541666230281) (lf 68723839311931) (lf 7181475939) (lf 3506487)) (node (lf 117108525670533) (lf 15638143175) (lf 8389501029) (lf 3162479)) (node (lf 1318945) (lf 51132995625029) (lf 8389566549) (lf 1597464)) (node (lf 10994736881380318601250) (lf 68725718605909) (lf 1153061709118619886) (lf 1597504))) (node (node (lf 112711552966797) (lf 16980091037) (lf 107598678076771388835266596) (lf 3227975)) (node (lf 10330320810210796666888) (lf 1679555) (lf 1135037413930598604) (lf 3219847)) (node (lf 88521290514576) (lf 990910679573217476) (lf 2105591) (lf 13892812828)) (node (lf 95119232770189) (lf 123709890928845) (lf 3350935) (lf 15033983072)))) (node (node (node (node (lf 1597587) (lf 125358553464916) (lf 1597587) (lf 1597587)) (lf 3959840803) (lf 105785658228184424664121374) (lf 3424537)) (node (lf 10805715085) (lf 680003) (lf 9076843046387410583718) (lf 3539287)) (node (lf 33537319477261) (lf 15906480269) (lf 202317388120144) (lf 12483354682)) (node (lf 55528088969221) (lf 53332287332377) (lf 17114816699) (lf 16912449576))) (node (node (node (lf 7231862348606289805445) (lf 138553901154406) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 974871) (lf 12986944727638820388896) (lf 3522857)) (node (lf 14161240211) (lf 125908377247941) (lf 16846266603) (lf 3391845)) (node (lf 8117414157133615890572) (lf 5839167571) (lf 2056439) (lf 15435874311)) (node (lf 95668720124038) (lf 16846135515) (lf 1153060609606910172) (lf 12482797626))) (node (node (lf 1155085) (lf 35738221912093) (lf 15504023779) (lf 3350935)) (node (lf 1237015) (lf 1044949476048404616) (lf 8389500973) (lf 3408241)) (node (lf 18143888220177) (lf 102762974726248130400632900) (lf 8523800663) (lf 15033171992)) (node (lf 129204227498147) (lf 53332555767837) (lf 1148555360443678942) (lf 14362001472))) (node (node (lf 647199) (lf 532527) (lf 1062977070778040484) (lf 3244363)) (node (lf 10330573015638421438472) (lf 1925315) (lf 7449960551) (lf 3441021)) (node (lf 2886000675) (lf 990910679573102740) (lf 2105561) (lf 125354795368476)) (node (lf 8707709974640019669132) (lf 123709890863261) (lf 3514795) (lf 15436636262)))) (node (node (node (node (lf 872488965) (lf 123159664394326) (lf 872488965) (lf 872488965)) (lf 12550824099) (lf 140202833862875) (lf 3195163)) (node (lf 11879587985) (lf 1728707) (lf 57731273498665) (lf 3211615)) (node (lf 85837127663781805736280084) (lf 909391) (lf 958547) (lf 1105987)) (node (lf 15369281699) (lf 15101272279) (lf 2072701) (lf 11543273516))) (node (node (lf 319495) (lf 1126003273486450858) (lf 9445746397716005191888) (lf 3375405)) (node (lf 46730922074131) (lf 1630279) (lf 15772442795) (lf 3539301)) (node (lf 6375596055) (lf 14430150867) (lf 2056419) (lf 17046683655)) (node (lf 57727112224777) (lf 14967070875) (lf 1153060608667254972) (lf 116560715481146))) (node (node (lf 9887797121270329483268) (lf 11658900736126696767516) (lf 15504007331) (lf 3473729)) (node (lf 5838725143) (lf 647245) (lf 68726792233005) (lf 3539313)) (node (lf 35736342700049) (lf 102762974726246480931749908) (lf 974935) (lf 17046683672)) (node (lf 129205167022243) (lf 68725718556701) (lf 17249050849) (lf 16912449600))) (node (node (lf 1302673) (lf 483359) (lf 1892455) (lf 3244369)) (node (lf 50031738724379) (lf 5436448837) (lf 8523735087) (lf 3359103)) (node (lf 11476967587) (lf 103367511405016791359471638) (lf 8523849851) (lf 11543085096)) (node (lf 7449468967) (lf 139103053717661) (lf 3178765) (lf 17047249022))))) (node (node (node (node (node (lf 1106053) (lf 15301640271) (lf 1106053) (lf 1106053)) (lf 16040452267) (lf 1826911) (lf 3244303)) (node (lf 927837191354318982) (lf 1040415) (lf 108203214782563847118569510) (lf 3490133)) (node (lf 102815008776339) (lf 14832771277) (lf 7449976913) (lf 10469212167)) (node (lf 15235113123) (lf 9076770979996205891734) (lf 8523833435) (lf 647208))) (node (node (node (lf 4630814725) (lf 125359358771296) (lf 4630814725) (lf 4630814725)) (lf 12013838485) (lf 9371954918371161129118) (lf 3359011)) (node (lf 1812127763) (lf 11953868503918561476612) (lf 1908967) (lf 3408225)) (node (lf 121506572230805) (lf 1712209) (lf 1007715) (lf 14228185172)) (node (lf 1368103) (lf 1843417) (lf 114852565098911132447113276) (lf 117659287601196))) (node (node (lf 1630343) (lf 1548349) (lf 9445746396616225063072) (lf 3359031)) (node (lf 117108525670547) (lf 14564253893) (lf 68726792478821) (lf 3506535)) (node (lf 14966579355) (lf 14698569875) (lf 1728691) (lf 12482723864)) (node (lf 1333122667058069512) (lf 53332555817045) (lf 141304358985967) (lf 138550948364346))) (node (node (lf 95118293049477) (lf 139100906021021) (lf 107598678076773038304280612) (lf 3195205)) (node (lf 13745439023113) (lf 876635) (lf 139104127590573) (lf 3252619)) (node (lf 87046201075363972919820304) (lf 117112149942421) (lf 17114783959) (lf 10469531676)) (node (lf 11068532857727317475340) (lf 139103053766869) (lf 3227907) (lf 14362001475)))) (node (node (node (node (lf 1204359) (lf 17047347326) (lf 1204359) (lf 1204359)) (lf 483379) (lf 53332690001951) (lf 3358995)) (node (lf 2214731785) (lf 1597507) (lf 9076870068535266394310) (lf 3424599)) (node (lf 981886983952621714) (lf 13758931085) (lf 1657385143260479568) (lf 11543085063)) (node (lf 55528088969251) (lf 53332287348821) (lf 16980598971) (lf 15033172008))) (node (node (node (lf 11074117765) (lf 126459138850916) (lf 11074117765) (lf 11074117765)) (lf 103366039732372) (lf 12986944728738600517712) (lf 3424553)) (node (lf 12013707411) (lf 15369674949) (lf 109412288176133265261609002) (lf 3514795)) (node (lf 8117414157133615939732) (lf 15101206733) (lf 811059) (lf 15033491552)) (node (lf 6912548903) (lf 104576584825608357357961242) (lf 141304224653501) (lf 138550008840236))) (node (node (lf 9739988966106397196292) (lf 33539064438813) (lf 6778806307) (lf 3522871)) (node (lf 14295474325) (lf 15638077637) (lf 7315693645) (lf 3285391)) (node (lf 18144022470681) (lf 51133264076821) (lf 7852564565) (lf 647192)) (node (lf 96218878664867) (lf 68725718605853) (lf 1153061709118619870) (lf 647232))) (node (node (lf 918828891648401540) (lf 139100905906333) (lf 107598678076773038304034852) (lf 3342663)) (node (lf 10330573015638421454868) (lf 1794253) (lf 1067481769849749676) (lf 3375485)) (node (lf 123156108132496) (lf 990910679573217428) (lf 2023657) (lf 116558702215196)) (node (lf 130303739125901) (lf 139103322218709) (lf 3449251) (lf 15301640259)))) (node (node (node (node (lf 1597603) (lf 126458065109076) (lf 1597603) (lf 1597603)) (lf 1532083) (lf 105785658228184424395685918) (lf 3473689)) (node (lf 10805715081) (lf 811075) (lf 9076870068535266164902) (lf 3359067)) (node (lf 51129505521677) (lf 663631) (lf 974965) (lf 524295)) (node (lf 10773348923200854310916) (lf 123709622509781) (lf 16846250171) (lf 17046683688))) (node (node (node (lf 1105927) (lf 139653412798566) (lf 1105927) (lf 1105927)) (lf 1396180759026647062) (lf 141302345490593) (lf 3162411)) (node (lf 7748434236364146507923) (lf 117111747289221) (lf 15906726059) (lf 3424613)) (node (lf 270367) (lf 6107603027) (lf 2023651) (lf 15436144742)) (node (lf 126455515504774) (lf 14832853147) (lf 1153060609606910140) (lf 13087752250))) (node (node (lf 24740957921293) (lf 68723839311917) (lf 15772459235) (lf 3375425)) (node (lf 1677910035) (lf 1044953874094915720) (lf 68726792429645) (lf 3441009)) (node (lf 35736342732825) (lf 102762089264516544363790356) (lf 1040503) (lf 15301640216)) (node (lf 129205167038635) (lf 68725987057741) (lf 17249067261) (lf 15033172032))) (node (node (lf 647215) (lf 532511) (lf 1044961022799544484) (lf 3293515)) (node (lf 1269787) (lf 1925339) (lf 8523735147) (lf 3473789)) (node (lf 6644097059) (lf 1761367) (lf 1908953) (lf 126454307012636)) (node (lf 8707709976289488437388) (lf 139103322218653) (lf 3547567) (lf 16912449603)))) (node (node (node (node (lf 2483101701) (lf 125358687682646) (lf 2483101701) (lf 2483101701)) (lf 12550824083) (lf 140202833862871) (lf 3326235)) (node (lf 14027071633) (lf 1859779) (lf 7047274537) (lf 3277151)) (node (lf 85837127663781805736230924) (lf 1712335) (lf 958515) (lf 1597575)) (node (lf 11611185285) (lf 1777879) (lf 14020088513050675347548) (lf 13087637548))) (node (node (lf 581639) (lf 1126003273486450842) (lf 8302034753247350751392) (lf 3391789)) (node (lf 15944596496389) (lf 12027664488512300269574) (lf 9224444023324234498218) (lf 3359079)) (node (lf 778271) (lf 14698586323) (lf 2056403) (lf 17046757502)) (node (lf 1333088032240467976) (lf 14698569883) (lf 2089087) (lf 117660227125306))) (node (node (lf 9887797121271134814221) (lf 12685107373) (lf 15772442787) (lf 3506497)) (node (lf 86871553228934) (lf 745549) (lf 139104127639781) (lf 3359091)) (node (lf 53328528744465) (lf 102762974726248130400518164) (lf 2089207) (lf 10469310492)) (node (lf 1053937981860438178) (lf 68725718491165) (lf 141304291885280) (lf 17046683712))) (node (node (lf 1433745) (lf 1040443) (lf 65428391796839) (lf 3375445)) (node (lf 10404369013426501148690) (lf 5436448781) (lf 110621361574202983892762670) (lf 3383707)) (node (lf 15235063971) (lf 103367511432038939215052822) (lf 8389615723) (lf 12482723880)) (node (lf 909359) (lf 139103053652125) (lf 3195149) (lf 14227767375))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10c241dc2af06d9 0x120a41ec3cb0812 0xd7a0d8c1b109f6 0xdf21abc3570a3a) (w 0xd7e2ae80db0726 0x20fe0b58169010d 0x21062c8859305f1 0x16d2421c5830b41)) (q (w 0x1b9c33a484587de 0x211e00282e90bce 0xbe2424c0b9045d 0x1a02425c3e307e6) (w 0xfe417c484d8de6 0x17dc330484f87ce 0x214636d86b88cc3 0x179e00285e90bcd))) (q (q (w 0x1e42f286ed0c09 0x3ec07c85e9800a 0x214e08f811d00b2 0x118242ac6e90cb5) (w 0x4c0d2485782fe 0x1bfc32348598012 0x216e37f86be8c8f 0x6bc23384830d66)) (q (w 0x21762ad844b0326 0x196442fc6f30de1 0x218e379865890c3 0x10c22fac5f50d0d) (w 0x17b4306468787b2 0x183633785ed80f2 0x8da432c06503ed 0x219e2ad84830a5e)))) (q (q (q (w 0x17e2434c0cf045d 0x1e402886030dd6 0x21ae36f853280a3 0x1bba436c3dd0b45) (w 0x14cc2d186df0dfe 0x21be37986128dbf 0x120a438c33d0701 0xc9c2874873835e)) (q (w 0x145c439450f8982 0xcfc2a448758a36 0x21e6374868e90ef 0xa3243dc3fd0b75) (w 0x1034218487d82ae 0x51405980de90ff 0x5162c785488167 0x193a37ec6ff0df9))) (q (q (w 0x1ba4361464f8bee 0x220637e86d28d87 0x1b52441c50d0b8a 0xcf41c3488590be) (w 0x222632c828c910f 0x1bc4445c6f30d4d 0x1ab635786ac8de3 0x16e2446c8610519)) (q (w 0xfc41b7488f87fa 0x224e17b84049123 0xba430286ed0ce5 0x13ec27a889580f2) (w 0x226637f86d2912f 0x152244dc1470219 0x116423b489d88be 0x15842518578913f))))) (q (q (q (q (w 0x204c2ed881a9143 0x1edc38a80189147 0x1ade37486b6914b 0x200404346418c82) (w 0x1f9400c48018e4e 0x229e43186208fcb 0x16da31cc6ed0c71 0x218c35a48a989ce)) (q (w 0x222e445868090c7 0x196431fc6f30c7d 0x1876376861c9157 0xd6a456c5670709) (w 0x17bc35448af866a 0xb5c18282ba9163 0xcfc1b7430585b2 0x7ac320846e9167))) (q (q (w 0x1bcc35a464189b2 0x190a45ac6d50d6b 0x22de37b86438db6 0xb62311c5f70c45) (w 0xb5a45cc31f0642 0x6445dc2990536 0xb5c1558330917b 0xabc23b48bf85b2)) (q (w 0x230e36d86f69183 0x22de0f588b70b41 0xb1245fc8bf0609 0x168a462c5610ac6) (w 0x160c2d148c78a52 0xb0c2b483869193 0xb6415683309197 0x16d2466c8b905ae)))) (q (q (q (w 0x1882467c30d0616 0x139c23a46218de6 0x66411748d18342 0x11ca46ac26b11a7) (w 0x175c2bc48d788aa 0x226435f48d98abe 0x22661e984348d7f 0x236e2c5858d05f1)) (q (w 0x20e246ec54306dd 0x1f2246fc58f0b2a 0x237c11f48e184f2 0x74c12148e384f2) (w 0x239e13f87de91cb 0x23a620f85670b9d 0x23ae41582570f51 0x16e2476c2490f8d))) (q (q (w 0x97c11f48ef8bae 0x19ce33982e891e3 0xd72479c45908e9 0x11ca47ac337079a) (w 0x14ac2d148f7855e 0x1a0e374868291f3 0xcd41bd48fb8dea 0x51c1de842691fb)) (q (w 0x232c2a1849491ff 0x15f42d049018586 0x8fc1de85d49207 0x241e1958514920b) (w 0x19c62f1867105d1 0x80e04e8203010d 0x213e42782ab06d9 0x11da484c6470ddd)))))) (q (q (q (q (q (w 0x242e22a82af094a 0xcb2486c09d010d 0x1e430185e30cf6 0x24e04981c103f6) (w 0x178e05683b70219 0x1682345c6ff0d15 0x702487c161111a 0x1682488c49d035e)) (q (w 0x245623389138a4e 0x245e01d803d046d 0x240248cc0db1049 0x125248dc561094e) (w 0x11542b482c3094a 0x169c2938466923b 0x248642a8614923f 0x16d2491c2b308ed))) (q (q (w 0x212e29e84571096 0x7da30cc6af0c31 0x1774416492580da 0x24a60c881c6924f) (w 0x213a495c2b508f1 0x203c46d858b0a7e 0x15e2427c5890ffa 0x24b61d388db8952)) (q (w 0x14b41ad492f8a6a 0x1344233493188d6 0x58407749338896 0x1ad43164935872a) (w 0x1a064378680926f 0x1b6c30b486f81ea 0x19d417449398c62 0x215642a862e8ceb)))) (q (q (q (w 0x18ba49dc1a1045d 0x21540e3493d8dd2 0x14f42b9847490ab 0x250613887c8927f) (w 0x250e2c487df0b1e 0x17be2f7862f1221 0x7d22f8c5f10c61 0x129c2bc462f80da)) (q (w 0x25160a3810e8c63 0x251e3e482710fbd 0x1e24a4c44b0901 0x17dc30d46058c0a) (w 0x185637486148bef 0x152c30dc4cd0b41 0x1ae646186b89297 0x56421a48c38b3e))) (q (q (w 0x253e4428514929b 0x23ec1ac49518b42 0x2556345862a92a7 0x255e06c80d70bd1) (w 0xd624acc52906b1 0x211a4adc54d07a6 0x10d24aec45108a6 0x151c117495f8d52)) (q (w 0x23ec2d1496186e2 0x158441b496392b6 0x244449b846692cb 0xa3249bc44b093a) (w 0x8ba4b3c0f31242 0x23e24b4c21704be 0x8c407648f98a3e 0x25b619e837092d7))))) (q (q (q (q (w 0x168a33cc67905d1 0x25c62c1896f87b2 0x12144b9c85b0c55 0x25de2ae882492eb) (w 0x10c4347c8b10d1d 0x36c0ac837b1163 0x159422e854892f3 0x19a6373866892f7)) (q (w 0x178637585e10009 0xe124bec4bb03bd 0x21024bfc0d5080e 0x10023dbc5950f6e) (w 0xcd41be484185ee 0x174c29a85d09303 0x174e15082d08ba3 0x260e185830705a1))) (q (q (w 0x26161d983b10701 0xd724c3c33506b1 0xaea1aec2a10172 0xedc11f42bb8532) (w 0xc442004989876a 0x9042a0823a9317 0x90636786088477 0x18262b482c30711)) (q (w 0xe0e1c185390711 0xe260d784f9090d 0x1e430186eb0c49 0x26360eb823c8d9f) (w 0x254c2d1498f8b2e 0xed41d885ce92a7 0x264e20383809323 0x8f24cac1d50311)))) (q (q (q (w 0x74c11e49978b2e 0x21ae37f886a9333 0x8da2f2c5e50009 0x1e24cdc1a701b6) (w 0x36c1bd42418482 0xb0c247499d866a 0x107c220499f8ad2 0x268e4ac85a29343)) (q (w 0x13e44d2c44b0905 0x2ce02180b2934f 0x178a47fc32311fd 0x81c4be45e3824e) (w 0x38602180e092fb 0x1092162c29b0589 0xa7c23044258646 0x215e14f885688c3))) (q (q (w 0xd22282c3250a09 0xc8c2134349853a 0x6d602281b4884f 0x6da281c3250a05) (w 0x10c0714045808a 0x37e02180de81c7 0x14a0dbc31f0661 0xa6c46240538082)) (q (w 0x80e1928202863f 0xcb2198c31b082d 0xfc15f432d862e 0xb0601f82c0857f) (w 0xa9a027c039009d 0xc6c20a42a78522 0x105e18d8418882b 0xaa220cc31d09fd))))))) (q (q (q (q (q (q (w 0x86446a42a98522 0x23162a688f489ff 0x6c246ac39f1235 0x15a448041b18ab6) (w 0x212e14f884a91eb 0x142480c3911339 0x127442e40518072 0xc1645d830490bb)) (q (w 0x2572482c5991209 0x152c320491b852e 0x24c62a789308c83 0x22fa4abc03b12ad) (w 0x93c42948bb9176 0x24e18b809290a7 0xa2002c5eb0009 0x181c03c40298be6))) (q (q (w 0x17ce30180788bd7 0x2a203cc60b00f1 0x189c0bc40a98c1e 0xba633b82e882f3) (w 0xeba301c699075d 0x1b2c25743af8d2e 0x181e3708532895f 0x14ca305c6e30a65)) (q (w 0x1bfc05445338dca 0x5e637f81788153 0x1b121d7c6ff075d 0x1b6c36c460f8db6) (w 0x12be36d84ae8c4f 0xa233bc6af0d25 0x1abc30140298d5e 0x181e37986068c07)))) (q (q (q (w 0x1912305c6e90c15 0x198c31a46458cc6 0x198e375869a8c6b 0x1b3231bc6eb0c6d) (w 0x1bac2f946938dd6 0x17fe37685fe8be7 0x199a328c6ed0ca1 0x1bb42f246678dda)) (q (w 0x19ce37686728bcb 0x1e2336c6e70cd9 0x1a8417440798d42 0x180632a860085d3) (w 0x1230fc6550c3d 0xa7c00c40058caa 0xa6614c8018853f 0x62176c2ed0031))) (q (q (w 0xbd400c429d853a 0xa3e147801885eb 0x6214dc29b0031 0x1c6c00c42f385e6) (w 0x1a5e3f080188cab 0x6234cc79f0031 0x1ff400c469b8f0a 0x1abe3f880188d43)) (q (w 0x62362c7690031 0x1fa400c46cb8fea 0x1b663e680188d9b 0x6236dc74d0031) (w 0x1fb400c46e18ff2 0x5600a82f88033 0xbe2006c00d05f1 0x1c7c17c4017802e))))) (q (q (q (q (w 0xafe14982be85f3 0xafa160c2930581 0xc6416042bf8632 0xb1619082c48583) (w 0xa3a18fc321063d 0x11c14d428f8e3a 0xde01b86548537 0xbe2190c7210d2d)) (q (w 0x1c4434c42f98e46 0x1a5e386869a8cab 0x1aba34cc73f0d41 0x1c24362469b8e66) (w 0x1abe39b86ca8d43 0x1f92362c72b0d99 0x1c6436c46cb8e4e 0x1b6638286da8d9b))) (q (q (w 0x6236dc73b0dc1 0x157448040198e5e 0x1b8e46688ba8dc3 0x1b32049c1370125) (w 0x42c17946e5802a 0x124c29b84968dcf 0x1b9c10f82428927 0x90a24bc59905e6)) (q (w 0xedc2cc8497043a 0xf7c2bf8674892f 0x1b9e2d485a1079e 0x21aa374c4cd0f21) (w 0x87417946eb889e 0x115c2a446ed843e 0x87c4c780148de7 0x74c4cb80168dff)))) (q (q (q (w 0x1c4613288648e13 0xdba38dc4c51129 0x1404247471d8a7e 0x9c43e9471f8aca) (w 0x1c9e1cf88108e47 0x1452391c7230f79 0x9543cc472b89a2 0x12640e047338496)) (q (w 0x158c2eb818d0af2 0x1ee43df87c912ae 0x9d411887c70f6a 0x12c49e827104f2) (w 0x3bc06d80f5009a 0x55c146865b0c2a 0x9c43cc473b8182 0x1d1a39dc73b0e9b))) (q (q (w 0x1cee39d876984e2 0x1cec3c2c2710efd 0x1e7e13887628e77 0x9243b1473b8e76) (w 0x2442124c7330ec2 0x129c3e187c50326 0x158c2ee857911b6 0x9c43e387bf0f82)) (q (w 0xe54146865b127a 0x1d343b481570722 0x92439d879f0f0a 0x64c2a789328e67) (w 0x1cce39987228e77 0x7123c2c5630fa9 0x24f436b47cd8462 0x1f9630a895e8fc3)))))) (q (q (q (q (q (w 0x25923f4c5cf0fbd 0x101c3f487ed8abe 0x8dc3708943035e 0x83c323868b04fe) (w 0x1f623f4c0db0aba 0x153c49b47f189a2 0x1fc43ed87d90326 0x1fc646d8579094e)) (q (w 0x45c28a81bd03d5 0xb64150832706ae 0x124260856f05ae 0x19fc36980f101de) (w 0x36c3f486110c7a 0x14d418f87850b6a 0x217208bc0c10fe2 0x1f720dec54f09a2))) (q (q (w 0x255a08bc765022e 0xc9c16d47e98352 0x1a941ab84350542 0x175c47347f58cfe) (w 0x1ecc08b87dd0ff3 0x6a402b8852822f 0x93c3b247fd823e 0x45e08b87b3049f)) (q (w 0x1f5a3c2c7850fe1 0x1e143ee88538bba 0x1e0408b8391072a 0x1c8c39987490f36) (w 0x36c13887be822f 0xa3432d861501de 0xe7c3cf80c102ae 0x173a399c249071a)))) (q (q (q (w 0x250c3ef87858abe 0xf544bc8407081a 0x1e7e19a855d0fae 0x1f5242ec40d12f1) (w 0x1d941d3839f0f3e 0x1ff411b479f871a 0x184c323862104f6 0x157406d80ef0c22)) (q (w 0x20ac41183d502b2 0x202406083a7073e 0xe343bc87390fee 0x21723fec7b3041e) (w 0xe7c2ab87d5066a 0x175c3b283d50fbe 0xe343fe879f10a6 0x1fa2127c7b3049e))) (q (q (w 0x1ccc127479f8356 0x9c43a447238e46 0x45e08b87230e8e 0x45c391c74d0f35) (w 0x1dfc1388780822f 0x1ef208bc1170e67 0x129c41a47e984e2 0x5c00a86a08ffb)) (q (w 0x5c00a88a490bb 0x162c2c684eb10cb 0xb4a45dc5b90b7a 0x175c47048bf8586) (w 0x1f1c13588bb119b 0x9c43e3490184e2 0x45c13887149267 0x1c562b985b8822f))))) (q (q (q (q (w 0x257600a80170ca9 0x9e43e4894311dd 0x45e08b827104da 0x324afc5610c61) (w 0x16f42c5858d09d6 0x9ac46689658b72 0x45c13887bb1202 0x24061948894822f)) (q (w 0x4d24c7c4a70921 0x150c247499d8196 0x22ee4b288ba9353 0x16fc2efc4290bbd) (w 0x26b61cf85789357 0x17244d449af894e 0x24ca4d4c383070e 0x1eec45d4117822e))) (q (q (w 0x259400b86e49177 0x16f427584e30fa2 0x9ac372c5b90b1a 0x3436649338ff2) (w 0x1fc24b2c017002a 0x175c3ef424f849e 0x9b42af824e8fe3 0x16e43e9879b0fbe)) (q (w 0x24cc13f87f11286 0x24ce19c8358849f 0x7aa4aec00d12b9 0x35c054405780ae) (w 0x12c0e140a98672 0x45c12787489363 0x3bc0268956849f 0x57c07a49b381ea)))) (q (q (q (w 0x104444a49b5809a 0x3443249b78816 0x45c12787b290cb 0x26e61cf88da849f) (w 0x6bc24e844b0909 0x19b416049bb8ab6 0x198c31249bd8bd6 0x13409c8167082a)) (q (w 0x3c407786e10752 0x213430c867706b2 0xcd41c886490c9a 0x93c3ee413981b6) (w 0x13cc2864117822e 0x11d20b3c5cd0c4e 0x14140da84b102f6 0x115448e848f0412))) (q (q (w 0x824282424f8586 0x34a312c48f092a 0x11d2331c0130016 0xd624dfc4550946) (w 0x27061ca80c107aa 0x18424e1c8b50a19 0x24d41bd89c58d16 0x26ba4e3c335072a)) (q (w 0x55c3b949c98ac6 0x64c23349cb82c2 0xaf4279848e939b 0xec01c80f0939f) (w 0x2176006885c93a3 0x112c4e9c4a70fb5 0x25924eac49908ce 0x9b42dc49658fa2)))))))) (q (q (q (q (q (q (q (w 0x2206440850c93af 0x216042807d0415 0x70422481a70921 0x13e444149d988ce) (w 0x12942394883893e 0xf1c1ac49db855a 0x113423349dd866e 0x154c2e244c38986)) (q (w 0x5434b49df89f2 0x16ea4f0c00d002e 0x24fe0d084e7127e 0x1cca3c4c78913c1) (w 0xa8c3394733822e 0x17924f0c4c308de 0xea41ac49e3854a 0x4f407743a9866e))) (q (q (w 0x1294127413d82a2 0xa441ad424f8ad2 0xf442174295852a 0x9c0e349e58652) (w 0xc041ab40278096 0xc5c18d84328603 0x85437582a893cf 0x19e433880050cca)) (q (w 0xa7414f8548800b 0xc5c18e8512842b 0x27a613687648dd7 0x27ae01d803901e5) (w 0x10c24f6c4530909 0x32c36c49ef878e 0x7c0e249f1818a 0x249400b401f8382)))) (q (q (q (w 0x57407a49258332 0x32c45249f3809a 0x63c23349f5818a 0xa1c142860493ef) (w 0x1b96372879a93f3 0x27ee026815501e9 0x27f62c5858d12c9 0x5c00680150db5)) (q (w 0x133c339480b9016 0x71a4f0c4c313c2 0x11e24ffc04b032a 0x116414f4a0188b2) (w 0x28160ae85ea9407 0x281e0c681a90381 0x179c494c04b1251 0xd0c2a44a09940e))) (q (q (w 0x1fbc39888949417 0x1e7444a4731900e 0x22523d0c7a10e1e 0x27da14ac9d1052a) (w 0x9c15449d1889e 0xf6c269859e804f 0x314065801893ef 0x9a43bd4a0d8ee6)) (q (w 0x28460ae828c941f 0x284e39687eb1129 0x285639e87fb1129 0x285e38387671129) (w 0x286633a844f0bcd 0x286e06280cb0641 0x28762c1825310d9 0x287e06580c50d95))))) (q (q (q (q (w 0x2732510c04b01e1 0x39c11b4a23889a 0x31435740e78352 0x20145094a258eee) (w 0x1bd434183549427 0x1bd43418356944f 0xd1c10d85489453 0x160c126890e9457)) (q (w 0x9f413d85ea945b 0x28c61ca895a945f 0x14341958329112d 0x53c08e48978a2a) (w 0x57c44c40f981f2 0x261a0a7c3950656 0x28a42cf49878722 0x28a62a6839507a6))) (q (q (w 0x28ce13480c5045d 0x28d62af85db1259 0x2892457c391115d 0x2542512c7770196) (w 0x289c2d14a3789aa 0x289e2a68337079a 0x28e61ad868101e1 0x28ee2b1839d0af1)) (q (w 0x123c51ec2090369 0x273251fc561092a 0x62c0df4a4189b2 0xde44e785c49487) (w 0x273e2aa868b0dfa 0x28b62a584cd1459 0x29162aa840d0b89 0x136442886f70b41)))) (q (q (q (w 0x129c3e24a479482 0x292e30a86a89493 0x293613b82750c09 0x293e48188850a19) (w 0x120c528c4f30b99 0x2292529c55b035e 0x22342d44a558062 0xe5445886e094af)) (q (w 0x15fc2c086789163 0x150c1b84a598b3e 0x2976157847714b7 0x297e10882130bc9) (w 0x29860c984d1126d 0x3d2264c4c91445 0x192a511c04b017e 0x183415f4a638c1e))) (q (q (w 0x3bc4bf84308c1b 0x18324bfc6190d5a 0x18362418481035a 0x299615f866d0ce9) (w 0x8dc52f82770c09 0x6c40e2804d12ae 0x185c323885b0be2 0x299e0d7855b0c22)) (q (w 0x8fa534c6ad0d8d 0x2662535c21f0206 0x29ac36d8a6d843a 0x179433582be94df) (w 0x158c1cd887094e3 0x29d61fc886494e7 0x219253bc54706dd 0x16cc1fc847908ae)))))) (q (q (q (q (q (w 0x21541464a798f76 0x24f432d828c90ab 0x29f6157837094f7 0x6744528341074a) (w 0xae44524a7f8346 0x151c10d821906e2 0x169448482369503 0x36c3e387c5035e)) (q (w 0x1efc53c84a30982 0xcf41d9847708f2 0xdd41b88a5b078a 0x1dfc28f85190a2e) (w 0x2a0411782470e8e 0x128e1578a7f074a 0x1eec26f84e510c9 0x152411085b69213))) (q (q (w 0x175c2e684b90962 0x162c13c87c90abe 0xdbc1f388650f66 0x1f1c3dd83a50556) (w 0x88625187c30a96 0x88453cc3a506e1 0x22064408a448443 0x3ca53fc3a506e9)) (q (w 0x16d2540c1c71272 0x1f242eb85cd0962 0x1eec155886504f2 0x14e453f854b0f8e) (w 0x8843d9833f0a7e 0x244253fc4a30f86 0x15e425387c514f6 0x55c53f83610b62)))) (q (q (q (w 0x9b43cc87630326 0x1ecc29c824704d6 0x8843bf854b0f8e 0xd8625187c30e8e) (w 0x175c2e684b10b6d 0xdd253dc2790f92 0x29ec43283f90556 0x14fc29c87bb074a)) (q (w 0x1f1c11087b3067e 0xd8425187c30a96 0xfbc2ee85b88443 0x16dc1f1890886c3) (w 0xfcc2de44a38b72 0x16342c5890910ca 0x24ba251c7bb0946 0x1e143e4492f8bba))) (q (q (w 0x1b8413c84070f0b 0x36c07786110d16 0x30451d87bf0722 0x9b43b187b302ae) (w 0x153c3e185dd0946 0x24bc254854d0f8e 0x153c3e1854d0f8e 0x24be3a382210f7a)) (q (w 0x1f0a53dc5d70b99 0x1ef42a78a7f8952 0x1b8433b86c69507 0x13cc20387bf10ea) (w 0x175c2e685cf1372 0x15343e387c91286 0x157c43ac54f0f86 0x1ecc24f82790f92))))) (q (q (q (q (w 0x271a542c2210f7a 0x145c06d88b106a6 0x26bc3df435382c2 0x175c2e7840706a6) (w 0x24bc3e087c91286 0x15842a687c70f66 0x1f1413c82210f7a 0x1dfc3a387b3150a)) (q (w 0x86452a84768443 0xd4e1108545015e 0x29d2497c15901dd 0x21924e3c7bb07ce) (w 0x16342c589091256 0x177451d492b8f76 0xe443e387c10f7e 0x238252ac54d072a))) (q (q (w 0x1ecc46685790abe 0x29d60ce88c091c3 0x152c3e18a8588b2 0x1ef41c688e10f8e) (w 0x298c24148e194aa 0x127c0d784f9046e 0x1f243e287bf01b6 0x145c2af85610ac6)) (q (w 0x29563bf851f0a36 0x298e3e482790f65 0x1ef43e089350f65 0x1a541d283a70bee) (w 0x145c2e7840706f6 0x238411080b90a3a 0x29542bc87bf01b6 0x147653185890bae)))) (q (q (q (w 0x23861bd89c501dd 0x1ecc4668a551359 0x1164460451d8a3a 0x152c3de87c3045a) (w 0x88428e87c70a9a 0x162c4e3451d8e8e 0x882466c5b70b7a 0x216c5294a878456)) (q (w 0x18ac3e4884f1513 0x129c3e2891104f2 0x295424c851b074a 0x1dfc3cc81930e8e) (w 0x138c4e3484f8f66 0x2422545c8cd1176 0x11640ce892b10ee 0x2334545884f0f86))) (q (q (w 0x8643a38a55150e 0x15cc28e8a830a3a 0x152c53f484f8a3a 0x147628e884f0f8e) (w 0x213e06480d11149 0x298a495c51d0442 0x9e443a4a7f8bae 0x11543e2849f0f66)) (q (w 0x1f0c3a38a550efe 0x21d649587bd0a9e 0x1524254822706a5 0x88452a81170766) (w 0x163443a854f0f86 0x24ac3de854d0f8e 0x2424113c7470efe 0x153c3e1854d0f8e))))))) (q (q (q (q (q (q (w 0x11ca1a9c92b0f7a 0x100c1858a838952 0x14744fa877f022e 0x153c3e1854d0442) (w 0xd4c43a892b0f7a 0x17744964117844e 0x153c3e387c3022e 0x295449587bd0a9a)) (q (w 0x8a423a41178e8e 0x212c25182218952 0x2192113c5dd0f76 0x16f42c6858b07e6) (w 0x3ba1a9c7bb0b6e 0x55c251c3590d02 0xe4406d80c10a3b 0xf141fb87630e8e))) (q (q (w 0xe9c2bc85350b6a 0x28ec3df8335022e 0x29843e2484b8bba 0x1dfc3cc84a710eb) (w 0x1ecc08b884b04d6 0x17741a982270f86 0x16d4115871c844f 0x89c3de83a307de)) (q (w 0x2922113c5dd06a6 0x1dfa1a9c193126e 0x1e6408b84a710ea 0xfcc1f1886509c6) (w 0x212e3e182270f76 0x16e443ac2791285 0x212c3d985dd1257 0x1e641a9877e9097)))) (q (q (q (w 0x1f0c11384c1022e 0x89e254884b04d6 0x17742bc855f14c5 0x1932113c3a7044e) (w 0xfac43243538bea 0x24b6426868c9097 0x27d619a835906f2 0x16da4d6c5631359)) (q (w 0xffc48488650b16 0x242252ac7bb07d6 0x29542dc85bd0b1a 0x298e35f848094ab) (w 0x2a1e3d988750b6d 0x1d1c0e0895506bd 0x1efc15e81a7066a 0x129c4d7848f0922))) (q (q (w 0x64c53087c50ac2 0x12c427184b30f32 0x128411387c1022e 0x13bc188892a92ab) (w 0x2a1c3e189550f66 0x22ec275884a9257 0x1f0c4aa892b0f76 0x24aa425ca8714aa)) (q (w 0x27043a3492b88c6 0x12a44d687bf066a 0x213449587c312ab 0x45c124828d0cb2) (w 0x1f04425876302b6 0x24d2124c7b3044e 0x36c06089c10d02 0x26b43df83350e8e))))) (q (q (q (q (w 0x9e43c2484b822e 0x13ac2d688650762 0x2a1c12488bb09c6 0x18c2124c7b30f76) (w 0x1f142d6c561074a 0x18c63cc811714c2 0x24242c683e70b71 0x2a2c46686310f86)) (q (w 0x20ea124c2490f7a 0x242419f8785874a 0xad454145b38b66 0x14f42c6858b10ca) (w 0x9242d987bb0b6a 0x271c22b82208b6b 0x88612485b30b6a 0x8843e1826b0c61))) (q (q (w 0x134428642218492 0x1f14253884a8b67 0x9b43cc876314c2 0x89c3e0811704d6) (w 0x8843de82490f66 0x1f0408b89548b6b 0x56c1468659109a 0x89c3e0826d0ec6)) (q (w 0x1ef412482470f66 0x1dfc2da87c30442 0x89e19589008443 0x1522124c3e706dd) (w 0x161c44a45b588b6 0x212e19e836c8c63 0x18c21bcc33506f1 0x222c1aa45858b0a)))) (q (q (q (w 0x222e2fe805a8c63 0x29fc11048bb8be6 0x52405580de8443 0x1192466c3870702) (w 0x126c4d349018542 0x154c27c89489213 0x1ab435d492b8936 0x25561e2836c9293)) (q (w 0x269e06380cd1149 0x258e19a83d312c5 0x13de27e84f71129 0xdbc15883411149) (w 0xf643b189a706ea 0x15fc2d044fd878a 0x149c2cf49a7898a 0x253e4a785a8935f))) (q (q (w 0x22524e3c85f0d19 0xa3413b827502c6 0x29fe426835494ab 0xf5c2bf866114a9) (w 0x253c4a886dd0792 0x14e41b849518a2a 0xc9c2bb82d29507 0x145402482a1057a)) (q (w 0x189c0e28465090a 0x45c2f888510c1e 0x13340d7855b0932 0x1f0c22582210f8e) (w 0xafc4ba460f8952 0x1794026866b038a 0x156c06b80db12ae 0x2e40764975835e)))))) (q (q (q (q (q (w 0x91c145804d045e 0x14ac52f85a10c0a 0x1bdc4ba8237041a 0x9d413b860f0c96) (w 0x62c0ca818f14ce 0x1f0c266844b126e 0x1c4c3da87b90952 0x1d1c11087c7022e)) (q (w 0x183e0d7855b0932 0x3ca4baca5f046d 0x1f362fb86350f9a 0x1792307c60f1491) (w 0x15e2524c0bd0186 0x33c4484a878bb6 0x2a2e52f86049123 0x2a362af83a7150d))) (q (q (w 0x2a3e1ca83d30861 0x23cc3e14a9182c2 0x28c2549c4c1099a 0x297c524804b10de) (w 0x21be1ca85310422 0x19cc01383ab06a9 0x296426684c50a12 0x18142f686670652)) (q (w 0x17c4324885f109a 0x1ab421a8a910c96 0x5841ca83d30c9a 0x1ee432686ad029e) (w 0x1f1c08b87130f6a 0x1f0413b82750442 0x183c13c87c9151a 0x290c11740278e8e)))) (q (q (q (w 0xb0c4d489c89487 0x36c3e287bf073e 0x1f34079849f01aa 0x1340a786b10bee) (w 0x5842af82210f8e 0x1f2454687c1072a 0x2a563a3860f04f2 0x12124d4c2c31351)) (q (w 0x127c22987cd0d92 0x8c452489a90f8a 0x1ed407980f501aa 0xe7c2af87470e26) (w 0x30c26682a8952f 0xeac4ee8a5906aa 0x2a4421a84170652 0x1854426885f0d52))) (q (q (w 0xf4c1ca81610c26 0x39c52443ab8d46 0x1f1424f89ec81cf 0x354118885b1352) (w 0x39c49a89b30fea 0xeac54b80490096 0x1efc15f839f0af2 0xf4c1ca855f022e)) (q (w 0x18144378667004e 0x1f2454687c102c2 0x1f1c3a3860f04f2 0x17b433787b50442) (w 0x1ee413b8275152a 0x24b44c340e78e26 0x6a41608a491302 0x39c06d8237035e))))) (q (q (q (q (w 0x9c1e98395022e 0x1f040b0860510de 0x183c13c87c9151a 0x1ed411087c70e8e) (w 0x9d454a85ed0cde 0x9e38987b904ee 0xc9c15086311131 0x3cc02482d905ae)) (q (w 0x1f141cf82c30756 0x15742ad82350f7e 0x17b433380270a4a 0xe541e98a950c0a) (w 0x45c38987b50f72 0x9dc13a82210f8e 0x1f2454687c102c2 0x9e3a3860f04f2))) (q (q (w 0xdd419f82ab10c9 0x19cc06784ab06de 0xf641e483d70ec6 0x1eec3da87b9078a) (w 0x8bc0cc879881cf 0x133452b824704ae 0xabc15887c3114a 0x8d61a08547022e)) (q (w 0x1e640cf81991149 0xeae123825712c2 0x130426684730f85 0x45c11a83ab14ae) (w 0x295a11ac3410a86 0x1d8c54983ab84b2 0x45c11680cf109e 0x86410d88a4882f)))) (q (q (q (w 0x62c49b87c48c63 0x18c42a4822f08b6 0x9643b183e910ca 0x1edc2668a57048e) (w 0xabc15882ab0f86 0x105c11a836f06e2 0x8843e381170f76 0xe9454687c102c2)) (q (w 0x183c3a380270f7a 0x45e13c87c90abe 0xd7c34a83930f99 0x1f0c3df82bd0942) (w 0xabc199833d0dc6 0x1341ba836f00a6 0x2c30280cf0112 0xf6427e80e70ec6))) (q (q (w 0x1ef41d28117078a 0x2a343e08161004e 0x9d413c82770f92 0x1eec38987b90c1e) (w 0x9e3a382210f8e 0x107c1c0853f0b9d 0x35415e838681cf 0x191c42d8237090a)) (q (w 0x8861a98236822f 0x3c211ac14901bd 0x6a42f441b98372 0x189c30b43538356) (w 0x105e0af80f30a2a 0x3ca013c0270f65 0x23e411b44fd8bee 0xf4c4638a308bd3))))))))) (q (q (q (q (q (q (q (q (w 0x2a1a307c85f109a 0x584146466f8abe 0x15fc26585a08d47 0xcf41cd836e8e27) (w 0x9e013877e8ec7 0x10ce048808f0865 0x115448e8a3d133d 0x178433282a68eff)) (q (w 0x11362268a188f6b 0x1ede2bf84c70b41 0x167a3dcc26910d1 0x6e411b47c192b2) (w 0x25820dcc0d70426 0x37c1c547c38562 0xa6c362841f0ace 0xbe400a8017053a))) (q (q (w 0x164c2b38a0a81bf 0x5060a0890c8f9b 0x23c23b6c76d10b9 0xf744c347f5842e) (w 0x10742c985ce909f 0x1d541c78752883b 0xe4440e485d8ea2 0xe4c408486f872a)) (q (w 0x217642e886f1026 0x120a437c3910fa9 0x1bbc42d844b0936 0xf544bc448389f2) (w 0x60c10d86cc9133 0x167c2a98482914b 0x231e2a68a1c8907 0x120a478c5531211)))) (q (q (q (w 0x258a241c4cd0afa 0x126c233490d8a9a 0x152c26689638896 0xdb4064829892f3) (w 0x175c3d849ed86de 0xc3415d4a0b8f5e 0x254e2a689528577 0x163c10b8263047d)) (q (w 0x1a6c06287749433 0x254e1ee8952943b 0x119a52cc97d0ba9 0xcd444c4a87916a) (w 0x2a4e2c180269133 0x22020dbc309036d 0x167a440c49b09f2 0x13341e9850d110a))) (q (q (w 0x2a5e35f850c952b 0x16962d485190b49 0x16922d4c4b90a91 0x5641ec84350de2) (w 0x119435c85a48de3 0xdc41b782a1078a 0x298e531850a9533 0x287254dc3490a91)) (q (w 0xdfa50ec7750196 0x40c099468f8d1e 0x2ac14f4a9d84ca 0x2a7e1b6836f0062) (w 0x16da550c4d51061 0x102c5324aa389be 0xb341c24a65881a 0x14dc23a42cd8716))))) (q (q (q (q (w 0xcd406d84a2954b 0x5c00a86988947 0x32453e4aa7901e 0x157c34c83a30a72) (w 0x20e41f785b89553 0x20e412c87de9557 0x1cfc29c89ed07de 0x1d72556c55f0746)) (q (w 0x191c37a85e901b6 0x112c23586b30d6e 0x2abe2a581af093a 0x64c3d88969128d) (w 0x2abc2af87970316 0xfbc1b888390542 0x1e5c4f680c9078a 0x20dc39f85510a72))) (q (q (w 0xe8c2b188250ac2 0x2ab42af88330d32 0x2aa62af877b1552 0x2ab61f083ed002d) (w 0x29d2557c4c10b49 0x24041b64a758a6e 0x295c32c83c50d6a 0x14e42a584cd10fa)) (q (w 0x98c2dc4ab182ae 0x112c558883907de 0x9c40138a751066 0x1f7c3cb875d093e) (w 0x20dc29a856f0ada 0x29d61d1855f0ac2 0x15b43ef82591555 0x29d4123855f0a6a)))) (q (q (q (w 0x29d62af877b1552 0x95401389990f61 0x14d429d87df0496 0x52554c2470abe) (w 0x1ec42db83e709c6 0xc2c12c82551072 0x15b41b8836f0fbe 0x2aa434c80c90ae2)) (q (w 0x203c29a8539048e 0x64c2f74aa98abe 0x17be14687970cb6 0x157c2b0883702b6) (w 0x138c41987b10fbe 0xc441f38aa709be 0x20b429a85b90b6e 0x157c3bd8aa914ea))) (q (q (w 0x11c416b4aab8ada 0x12441988c111ee 0x36c1c989670bde 0x15c43ef875d02b6) (w 0x158441b85370ade 0x1cfc18f8563104a 0x1dec5548a75105a 0x68446044718abe)) (q (w 0x217c2f445ef8a6e 0x17a630886130c8e 0xc9c23589490869 0x8bc16c82a10316) (w 0x3cc05c804906e2 0x152c24e85e901de 0xe4c2f788330896 0x1d740ad81af01b6)))))) (q (q (q (q (q (w 0x15bc2b887df0f2e 0x20dc2a885390a76 0xc7c2b188250ac2 0x1ec41ec855f0e7e) (w 0x20b4555883908e2 0x157c3bd8aa914ea 0x17a6131894088e3 0x12742f48ab11071)) (q (w 0x1d7446088330896 0x15c411487df0f2e 0x20dc29b84710ade 0x157c3bd8aa90ac2) (w 0x36c1c9892e88e3 0x24be3f885b88bdf 0x20e42a584d9126d 0x14e41d2836f07fa))) (q (q (w 0x157c3cb8561106e 0x20cc4a4c471019e 0x29d62af87b10316 0xb5c554c09b00a5) (w 0xe9425482af05a2 0x157c39f831f14ea 0x2aae0eb824294eb 0x1f7c13880270206)) (q (w 0x1a641f483fb154e 0xe940cc826913da 0x14d429c853b14ea 0x29d62af84710e7e) (w 0x1ee43d881931291 0x157c3cb84710a76 0x15bc460447194ea 0x11c44198a750a6e)))) (q (q (q (w 0xac41b844718abe 0x11c429c80d10ae2 0x252631a81c088e3 0x121a53ac55f0eb9) (w 0xf7428e46bf8d7e 0x28e404d85d28a3b 0x118c182804900a6 0x9a411745d38a9e)) (q (w 0x3ba558c53b0196 0x2ac43bd815714ce 0x1cf43fd87df0ba6 0xcd439f831f101a) (w 0x15bc0c5839101b6 0x206c2b1882514ea 0x20dc24e844b08e2 0x1ec40ca818f0ac2))) (q (q (w 0x174e2b8855f0326 0x2e40608a0f045d 0x14ec0c987b10ba6 0x62c53a84711036) (w 0x9844a345d38abe 0x2e4060822f0ef6 0x29d4238881b0a76 0xd6a4a3c18b0abe)) (q (w 0x1f242a6820f0442 0x88613682611072 0x17dc0dc85e51499 0x13433f86890c8e) (w 0x6340c88a3906b6 0x275c1f58aa6941f 0x6e42f04a4d89be 0x65c32385f70c52))))) (q (q (q (q (w 0x283c025867f0d12 0x20e42a68a3906b6 0x1a643ef8a4d02e2 0x88411780c50ada) (w 0x1fec2a885350a76 0x36c19a880d0e7a 0x6bc238881b0722 0xacc15682a108ea)) (q (w 0x14dc0c5856f08ee 0x209453a85d31066 0x157c2b088370ac6 0x14743ef4197928e) (w 0xe4406d83350a9a 0x11c440d8563104a 0x65c3bd894714ea 0x146c53341b98abe))) (q (q (w 0x1f7c0ab8a0f01de 0x1ec40c8818d093e 0x1dec0dc883911a2 0x11dc1508947032e) (w 0x154429b85d31066 0x20dc406873d0ff6 0xe4406d83350ac2 0x206c2b1882514ea)) (q (w 0x15bc2af818b08e2 0x1e5a0cbc55f0f2e 0x15ac16b41b98abe 0x20b420383a70882) (w 0xa841e2814d0092 0x3bc07889350dc2 0x186433b88af130e 0xc7c324864d109a)))) (q (q (q (w 0x206c1c880db0e7e 0x158c4128a7508e2 0x12c54542218abe 0x110607889f306b7) (w 0x70a1adc04d06b5 0x185c2f8835b093e 0x8dc13a82770882 0x203439e87fb0442)) (q (w 0x20dc0dc81af0722 0x209406d81970ac2 0x11c440d8a750ac6 0x6fa0e1c55f0aa2) (w 0xd6c0ae80f31272 0x297c13a82770c0a 0x127c0e04221846e 0x147632585f10883))) (q (q (w 0x15440e180c30442 0x36c406873d0ff6 0x65c238881b0722 0x209453a81b9035e) (w 0x157c2b088370ac6 0x147c28e82368387 0x15440dc81af0386 0x29d406d8561106e)) (q (w 0x65c2af8563104a 0x29820cbc55f0fbe 0x3455341b98a9e 0x40c34c41c3901e) (w 0x99409a812f00ce 0xb1602382c48443 0x18c218fc047063d 0x1eec4324471842e))))))) (q (q (q (q (q (q (w 0x15463d1895c8a3b 0x26e22b5c45b0e3d 0x33c50f45d38ac6 0x18a622a89da8c2f) (w 0x1eda318c21b1465 0x84c054464b8a96 0x1936135893e8153 0x289a38fc54d13ed)) (q (w 0x152c52047a38b02 0x1dfe252877e8f6f 0x1c223ddc25312e1 0x1dac50b4709843a) (w 0x23464068a1490cb 0x183a49cc26514dd 0x15944d4460f8a9a 0x1ed614887b4927f))) (q (q (w 0x120a486c38f1219 0x150c54f44838a96 0x257618d8a64928f 0x26da371c8b90dc5) (w 0x9a449248b98636 0x25c62a58a46924b 0xd4a441c5531105 0xc5c1134353807a)) (q (w 0x13de18e84f6844f 0x22623e0c54d0f81 0xe41ad4899872a 0x26a62a789e086b7) (w 0x105a44bc6eb112d 0x152c54c44178656 0x161488004936f 0x16542c885930a39)))) (q (q (q (w 0x2a605e80a88a3b 0x22624aec29312b9 0x153c54a48998aba 0x105e02684169373) (w 0x11ca4edc1970af1 0x41409944738a86 0x173c2ca802693c3 0x1b3c0b249f784e2)) (q (w 0xf5e1eb85a482cb 0x9e441946cf89ae 0x265e25b8996941f 0x28562cc8105047d) (w 0x285e426885f0f81 0x287e0af804d01e5 0x22da513c19d045d 0x28ce2a584d90326))) (q (q (w 0x10ba4e1c4f91385 0x161c20585c50a0e 0x141e05e8932885f 0x23922c3c2171319) (w 0x99408285990dda 0x139c2c685ba8b8b 0xbc444948e584de 0xbc617888409127)) (q (w 0x4bc099809500dd 0x1f7c2ed87d69083 0x1cf42ed872c9267 0x145c29085a0931b) (w 0x29062ed87b09473 0x291e2db83110b71 0x14a526c5d70b12 0x13342374a65805a))))) (q (q (q (q (w 0xdb4093837094cf 0x1e4424d879294df 0x128424f882e94eb 0x13a400b4a7594ea) (w 0x2a560cc87b89517 0x2a6627584e3002d 0x7d4545c4e11515 0x129c162419b8336)) (q (w 0x120a169c2db05a6 0x1b43844a9f835e 0x4400585c504ca 0x2ac610e8a94954f) (w 0x22fa559c19903e9 0xaf44c948bf873e 0x216c37e892b13be 0x74c5538ab29257))) (q (q (w 0x36c1be499384ca 0x237c5364ab3866a 0x2a643ee826504f2 0x2c00885c51326) (w 0x2ad635b846691bf 0xb6a4c7c561131d 0xd2255bc3a7094e 0x4c4bd8ab9917e)) (q (w 0x66400581f50576 0x171410e81d30b2a 0x283c00582650022 0x80410580990142) (w 0x8740cc81f10312 0x17140e98aa70336 0x2ac413280110016 0x80410540a188ba)))) (q (q (q (w 0x299a507c1f10312 0x12842a58195054a 0x4c55c85489577 0x9943844ab98aca) (w 0x1c26008800b0b8a 0x24da55ec3d30905 0x8040224abf899a 0x62429e823c808b)) (q (w 0x8740cc81f1008a 0x2b0613281d3154e 0x258a561c2790f2d 0x152c40a49c39386) (w 0x2843ec4ac58a9a 0x17140e98aa70336 0x2b0413280110016 0x12c01486328143))) (q (q (w 0x7e0ca801f054a 0x19fc5188ab71059 0x7c2f280a90672 0x206c30285ff00be) (w 0x1d743fd873d101a 0x9d413b8a6d0b2a 0x5c408884a104f2 0xaec17d88df03c6)) (q (w 0x442e2819b1562 0x6240d383090016 0x25a405c80990112 0x283c04e813101ee) (w 0x6640f8821d08ba 0x264c188826503a6 0x2a9c3848ac10142 0x256c496835e803f)))))) (q (q (q (q (q (w 0x1f543eb82bd066a 0x22fc55b82d510ba 0x7c3e98749094e 0x283c4b480990172) (w 0x117446f819903e2 0x66c55882bb043a 0x442e281d3154e 0x264c184800b04ca)) (q (w 0x2ae200fc7091582 0x2b0c22e821d0b2a 0xaec1848a0f0132 0x1e040cc81f103ea) (w 0x1c24560845d003e 0x74c553819b1562 0x4400582650b8a 0x129c4cf400b843a))) (q (q (w 0x15341e98a56803f 0xe8c4ed402984ae 0x17741fb85b880bf 0xffc1f580168143) (w 0x84c06b82368337 0x9c428e85d481af 0xc8c19285d08427 0x39e2b380e68577)) (q (w 0x84a16ac1a112d1 0x84e19182eb064a 0x6d215dc2bb101d 0x23ec2cf41818302) (w 0x1f4413c82ba85d7 0x84c40742bb8ada 0x84e3e882bb04f2 0x6740d183410539)))) (q (q (q (w 0xc8e29489de8577 0x44e08c81130861 0x21f208cc1af1211 0x13542d0432584b2) (w 0x17461a982368b8b 0x1692384c173046d 0xe9452e47d189a6 0x49609281f4901f)) (q (w 0xff41f383f90ed9 0xfec1f4880a91bf 0x19ea405c8190ef2 0xe7c304467b8d26) (w 0x23ee46a88348d27 0x2732484c09700a5 0x119a496c4d10942 0x145c49649938942))) (q (q (w 0xe6441d492d8a46 0x2ade1dd8548954f 0xdba55cc2eb1461 0xdd2561c36d0062) (w 0xbe410a4ac78542 0x84c4c48015001a 0x33415b83749593 0x2b2e2ae8822856f)) (q (w 0x1f6a566c55d0fa9 0x84c41f4acf8ab6 0x21e1098086907f 0x1bfa00bc213002d) (w 0x84c00a46ff8426 0x36109800c802b 0x37a492c2131249 0x84c0a040df8426))))) (q (q (q (q (w 0x2ab61098aac8283 0x2a62545c2131515 0x84c5604a998426 0x2e109800a9583) (w 0x2a9a0cdc2130335 0x145c4b74213867a 0x11cc3c2496f8a42 0x8d41c04473855e)) (q (w 0x150c1b18478846b 0x2a9e2ae882086c7 0x15663ea85590fb5 0x2592553c55b154d) (w 0x156c41a4ad187f2 0x206c2eb881895a7 0x175c2ed882a95ab 0x2b5c493883895af))) (q (q (w 0x20cc2ed8826924f 0x20b41fb877a95af 0x223e4a1888e95b3 0x145e29085170c35) (w 0x186e0218047070d 0xdd255cc3d31571 0xfec15b4adb8562 0x5c00686ae856f)) (q (w 0x5c14c4add802a 0x2b8617c8adf802a 0x6215ac2b9056a 0xae600a800d002e) (w 0x3400a80170d89 0x5414d887095c7 0xfb41cb8aad001a 0x2ab61a2854890e3)))) (q (q (q (w 0x8fa572c3e70385 0x2540b7426784ce 0x25609781330286 0x202e1a588df1015) (w 0x1bca46fc3f90571 0xf8443846f38b22 0x25de2ab897690e3 0x29ea573c5570fbd)) (q (w 0x138c15c4a7b8b12 0x3406f4ae98f52 0x5400b869a81bf 0x22344b74aeb801a) (w 0x15743a9496f82b6 0x2bbe00a86d895db 0x29aa200c30b0801 0x108c2ea4af18b2a))) (q (q (w 0x138423c4af38b26 0x16442c9801695eb 0x3400b8aee95ef 0x2be6018847695df) (w 0x2bee06480d10429 0xec01f89810e51 0x26f618c89bc8077 0x1b321bcc40d06f1)) (q (w 0x59257ec19d0346 0x271c4c0408f811e 0xcec052837c82cb 0xcee20589ee814b) (w 0x102e225849d0f6d 0xd224e3c25f0f5d 0xf9c5684aff877e 0x12fe22b84be95a3)))))))) (q (q (q (q (q (q (q (w 0x8ba191c32306f5 0x67434b437b95fa 0x14fc05b4afd8346 0x1002580c10314d6) (w 0x4d40968035076e 0xa94235440180ce 0x51610b81449607 0x1254247817b1479)) (q (w 0x237e1f388de947b 0x8fa048c0910869 0x182446588ff0a8e 0x2c160cf822e8c13) (w 0xb5a581c1951605 0x2692583c3050066 0x2aac00a49a5835e 0x11ba555c21f0206))) (q (q (w 0x64c2688a0713c6 0x9343cc49e38942 0x12a447b47998f5e 0xadc0eb800c9613) (w 0xcfc1a0829d047a 0x2ac413285470a7e 0x11a428d846e856f 0x92619f824888d3)) (q (w 0x11be4c0866b0581 0xdc2220c1af0881 0xabc4b082bb8576 0xabc15d890a8a37) (w 0x11d41598a028577 0x10d2501c4a908f6 0x100a558c3d10652 0x2c2e2dc8a471312)))) (q (q (q (w 0x142a586c669054d 0x12c07a4a87950e 0x10ce21980f2961f 0x259230ec61d0c09) (w 0x16ea588c3ff07d6 0x13ac4b24b1389ca 0x16ae2d58732962b 0x256258bc07f02dd)) (q (w 0x229c08e49598a32 0x22ea453c255051a 0x24407a401d803a 0x196c32f86150d5a) (w 0x31406586968123 0x2c663af877d0016 0xa3a304c39f0c11 0x2c6e3b380c50196))) (q (q (w 0x2c763f388d50fe5 0x27164c089c501e1 0x27c2589c3ff1625 0x188430949f18016) (w 0x2c3e0618b0e963f 0x66c54c81d503e9 0x229a0cdc12b07d6 0x229e0b080c107aa)) (q (w 0x1b429f83471555 0x40c04a8a9d016e 0x2de0ce88f2812b 0xd21a3c15d0c09) (w 0x66434b4035861a 0x271a479c77d033e 0x9843af49c784c6 0x64c26889c29643))))) (q (q (q (q (w 0x2c8e1e685a29387 0x21b2592c3db0ce5 0x4d2436c54d04b2 0xb52593c00d07ea) (w 0x28963bb8ac1144a 0x2aae55585970029 0x2aaa560c3e507ea 0x2a74036823f0b32)) (q (w 0xa3a560c1031582 0x25a4097819f0206 0x1a6a147c00b1636 0x28744b4819f1582) (w 0x85c3ba87ab0016 0x1df458c8968943b 0x2ca456088f29653 0x2812560c2171632))) (q (q (w 0x67c4b44a0582a2 0x8f2595c0cb1633 0x2cb627784b7042e 0x11821a3c151068d) (w 0x9b40504b2f8966 0x2cce1d3895e9663 0xa52047c039011d 0x3ba09ec13d0752)) (q (w 0x1721d4c1570182 0x8140c04b358046 0x81610c8a948303 0x2bca53dc55f14f5) (w 0xfbc46f4a958ace 0x251e021894691bf 0x11ca472c3eb11c9 0x163c13344738952)))) (q (q (q (w 0x2aae1328aaa84cf 0x299a4dec03f1379 0x154c08c4a678a96 0x2bce10f8b008233) (w 0x26921bcc55506f1 0x153c58149a5893a 0x66e137819a9603 0x25ba110c00b0441)) (q (w 0xa5c226426f84b2 0x76045801c852f 0x242045c54b1229 0x12744e1409182be) (w 0xa3e134828e889b 0xde248ac54f13c5 0x156c4d24379871e 0x7601c801c92df))) (q (q (w 0x180a147c111051d 0x5c10a4603866e 0x2d457f49a5801a 0x278e0e781889387) (w 0x2bfe25e818708c1 0xfe01f803d0909 0x2c0e06880c90db1 0x95c3a382d50e89)) (q (w 0xfa45554b37849a 0x2cee04a8b3987f6 0xa6259eca990b75 0x2c30b4b3f8066) (w 0x2b0c06382989683 0x2b0c4f64b4386da 0x2d1630880ee93db 0xdba066c0cd0269)))))) (q (q (q (q (q (w 0x185c16a4b439686 0x158c44346178016 0x12062288480910f 0x625a3c5990569) (w 0x179a5a4c0d10192 0x21a2229c48508a6 0x64c42a4b4b84c2 0x13742658678969b)) (q (w 0x2d2e10b8b4a969f 0xe2e1c580b30785 0x1d825a8c57506dd 0x252a5a9c26104be) (w 0x11744f64b558afa 0xac52e4b578a86 0xb4404d8053005a 0x2cd2029c2af05ae))) (q (q (w 0xaac57045ff8bfe 0x163452ecac306da 0xfbc1b0853f0b16 0x12a40294361874e) (w 0x22ac0f24053874a 0x98c2dd48ab8d46 0xe4c43f4ac38b1e 0x1efc130877090ff)) (q (w 0x3c00386d88f7f 0x1d144f8874695c3 0x96412b824d0e82 0x23b23a3c75b166e) (w 0x1e663cc88ed84ae 0x27c654e806d1555 0x1db254ec0c515e5 0x18c03580870212)))) (q (q (q (w 0xa5c2354063800e 0x4262c08b2280d7 0x4223b6c3db0fa1 0x165447441098a9a) (w 0x23ce4798b288fa3 0x2d4c3af879715e2 0x290e1188a429557 0x1345a9821712ce)) (q (w 0x2aac508865b127a 0x211a579c2790172 0x6040d481af163a 0x8f43b682370166) (w 0x14842bd857f047e 0x3a41a785a311f2 0x217c0848af30722 0x284432b86590c8e))) (q (q (w 0x153413c80711556 0x30c05e8b53042e 0x1f9c2ed87d080e3 0x2f644a88d11426) (w 0x195c34586e1134e 0x90434f8415051a 0xf4c084854d04f2 0x23a4345803a81d3)) (q (w 0x1cb44c686110b2a 0x9e407489eb0e7a 0x24ec3f740e987a6 0x269c28b88950f42) (w 0x1f443944517842e 0x1f4639e872d131a 0xf4c074855d0a2e 0x42405c854d04f2))))) (q (q (q (q (w 0x24ec266873081d3 0x16942bf85178f42 0x85c2a680e90b46 0x42403880b916a6) (w 0x145a074c88d0eda 0x168c2d2857f0eda 0x2d4c10b854d0212 0x1c4074834f111a)) (q (w 0x2842038c2770172 0xa52074c9f31242 0x185408489a70eda 0x196432d884d10be) (w 0x2aac074854d051a 0x3b214ac07104f2 0x196c30a893d1486 0x180a1a7ca11009a))) (q (q (w 0x23a228bc581079a 0x1cc63f386038bb6 0x4244d3876d0179 0xd3c146865910be) (w 0x1c45a982170a9a 0xe541c887d11556 0x270a05ec279052a 0x8fc53685490efe)) (q (w 0x26fc26085a10af6 0xd3e10b8a2508aa 0x2b5c1a78a410f51 0x62c2bc84a1093e) (w 0x8c40e281bf0932 0x217c30a893d01da 0x284402686590cb6 0x2aac5a9854d0696)))) (q (q (q (w 0x9e40cb8395071a 0xf6c26b85a4837f 0xd3e084864b112a 0x135e5a98a1d104d) (w 0x2254432800b1635 0x4244d3876d0f42 0x6fc146865910be 0x1f44038854d017a)) (q (w 0x9e414a83950722 0x183c3538a8e80e3 0x9d413b8070817b 0x217c4ac886c80e3) (w 0x3041468659109a 0x16543cb41bf87ba 0x1e9c52088e8852b 0x1fd43d8860f8f52))) (q (q (w 0x47443680f70af6 0x22241ee862110be 0x9e40df83950722 0x8da038c0710182) (w 0x290a0bbc52302ee 0x24f407489670172 0x3a6026828d0cb6 0x15341ed84dd14ad)) (q (w 0x62c42480f4837f 0x7240f481e5003a 0x1dca07ac217047a 0x9843df877b0c06) (w 0x19bc3c745238472 0x145424c864b8f2e 0x3d41c688bb011a 0x196c30a827504ee))))))) (q (q (q (q (q (q (w 0x843e8865d0c4e 0x8f40e481e903ca 0x196431f82170a46 0x1cc43fd40f5851a) (w 0x2a4423466f8fd6 0x8407a818d0cde 0x3dc0e481e903ca 0x1f44291823f047a)) (q (w 0x18fc32b821704f2 0x19ca07ac28d0cb2 0x10544c0869d0526 0x9e413b86e101b6) (w 0x15ec07a869d8722 0x13540148a390b42 0x217c0848713037e 0xa3432b86590d16))) (q (q (w 0x295a014c0710a9a 0xf74038854d09aa 0x840f240298052 0x2a432285e703d2) (w 0x1692038c6ef0df6 0x1c40848713164a 0x145c37c40f58a9a 0xd5a0dfcb4f0212)) (q (w 0x192c11b838d01ca 0x144424c841908fe 0xf6c17f8303129e 0x79445d817305c2) (w 0x1914341862703d2 0x1bec37a86f70c8e 0x1e4368854d0dde 0x5ce108800309aa)))) (q (q (q (w 0x424389876d0ce5 0x3dc0e480f502e6 0x148c337823f047a 0x1f4426a82170a9a) (w 0x5443e88a05068e 0x55c14a816102ba 0x297c384417384f2 0x28141a3802100e2)) (q (w 0x191401d81e903ca 0x1bbc37d86470d16 0xb86385889480e3 0x42438985a507b6) (w 0x5740a8854d00e2 0x5dc36f40718f06 0xf340618a4914be 0x1a7409e83470b02))) (q (q (w 0x17dc34186e10076 0x1bec37a86470d16 0x5840ae854d0dde 0xe4419a837704ea) (w 0xb8209ec55d01b6 0x1374265813d0212 0x8f407b81c900e2 0x85c5908783047e)) (q (w 0x55c14a815d02a2 0x36c1c8837704f2 0xa413a81730aba 0xb7c173813c80e3) (w 0x904149869f082a 0x1a2c370803b1302 0x5740a882790dde 0xe441bb827502c2))))) (q (q (q (q (w 0x16a01dc55d01b6 0x860f481e50042 0x190c0bc86f71225 0x6340d481e50c7a) (w 0x6fc2a680f50422 0x8fc11e80f70392 0x1f4410b85230cde 0x20cc127883680b7)) (q (w 0x2a45048915093e 0x840e4823b01ee 0x1bd432286350d6e 0x13542d086ef0df6) (w 0x20940e1826105f6 0x165c2cc87fb0ef6 0xcc402d857b0b2a 0x17b4302869f0bfa))) (q (q (w 0x1f4412085f30bd6 0x6a40e6405b8a9a 0x14ac1ed82370042 0x153438985a10b4a) (w 0x1a54327864509aa 0x18ec2fe84150dc2 0x90403c85f30d3e 0x1e6084855d01b6)) (q (w 0xd244be81870a91 0x285453585cd047a 0x65c13080f58b2a 0x1e4383873d131a) (w 0x9d402d83770076 0x85c11c82790696 0x5840ae815102ae 0x16e03881e30052)))) (q (q (q (w 0x28345358b050429 0x159c30187730e5e 0x2672038ca6d042e 0x1b1403cc3f500da) (w 0x2854535810101be 0x75c0388771103a 0x8f411f860f14da 0x1a62038c21716a6)) (q (w 0x285453581c300f2 0x1ec43bd8a6d03ae 0x85c11e8071105a 0x32c34c407196a6) (w 0x1b41108131015a 0x1dec0e1800b07ea 0x165c2cc882d0f62 0x3d206fcb530b2a))) (q (q (w 0x1d843d48a41032e 0x225209ecb53042e 0xf141ed8917051e 0x16842d2852b0afe) (w 0x135a0b9c1090a9a 0x5cc28184cd08aa 0x8f40e881d70aba 0x135a0b9c21716a6)) (q (w 0x4341a780ad1276 0x193c0b987670e0e 0x101c0a386e10d2a 0x176c20e89f70b9a) (w 0xec13a815d02a2 0x65c11f89c30a92 0xd2c0388377027a 0x16c06f821716a6)))))) (q (q (q (q (q (w 0xa40a6815702c2 0x2c1414f417384f2 0x1dcc3978a0d14d6 0x29b40cb854902e6) (w 0x1c41bb89c3027a 0x5340b080df047e 0x55c02d8b5304f2 0x5ce1a582170052)) (q (w 0x135c34c80cb1275 0x1dec1a78a6d14d6 0x5cc39e87fb0f62 0x54410b82750076) (w 0x37c0388b5302ba 0x5340ab816100b6 0x2252014c2790052 0x8ba01dc7e70e52))) (q (q (w 0x1c4202dc0cb0346 0x67c4c584010132 0x9e40384099826a 0x4f2038c25704b2) (w 0x96413c813d8696 0x2a320a8c37704ae 0x2e449d84610912 0x27dc2e6840711c2)) (q (w 0x9e40cb85db0a92 0x157406d8391066a 0xd2c11f83771386 0x85c11e81d714da) (w 0xa2c038815102bb 0x2620b9c029048e 0x283400c808700ce 0x29b40e881730e5e)))) (q (q (q (w 0x16741a5807102a2 0x29ac50a823d04b2 0xa4123823f0202 0x4441f4071842e) (w 0x107c2ea820712fa 0x26647587a70ace 0x107c474843b0705 0x20fc00380470d8a)) (q (w 0x25c01a871082a3 0xae40b78141033e 0x54401ac72f0032 0x26453681d703a2) (w 0x4045358a15047a 0x91c11f81230242 0x96409e4099842e 0x8fc059809906ee))) (q (q (w 0x167412b8217048e 0x506145815c827b 0x95c0598099027a 0x8fc03882790b3a) (w 0xd40148247042e 0x4f453681d703a2 0x40403881210246 0x8f413c8a1514d6)) (q (w 0x85c0148247047e 0x180c0a08770806b 0x91c12b87610ee6 0xd60148259006a) (w 0x1a640e1883f00f1 0x75c0e88a1514d6 0x20b43d8877b14da 0x9e411e80350e7e))))) (q (q (w 0x95c12c8247042e 0x67c17640358052 0x8ec0908103045e 0x70c41f800b03a2) (w 0x1cfc41687b10ef6 0x16542cb859901be 0x91c10b8279006a 0xd6014825704b2)) (q (w 0x15cc2ba802d05b5 0x17341238217045e 0xc1c185855f005b 0x15440658069026a) (w 0x76c103816f0caa 0x10a412b807f03b2 0x4045358a15047a 0x1a610b8247047e))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,309054435489329930952084327941565454580820586231021572),(5,102815948365981),(6,128657491853445),(10,128657491853459),(11,128657491853475),(12,1008895386771816544),(14,23576857594766550171230217),(15,130857387704535),(16,6085386449600359395946432357957648),(19,1523770),(20,56521894135851194947960857),(22,42374213577183544455817345549930111037),(26,56521894185394640012189721),(27,89070240825351),(29,4340698125673790103975380327317520),(31,13208400238713586335751),(34,15436488871),(39,1188963496839159812),(40,23575750763100529028571140),(41,15369674950),(43,90673421238057828436123665),(45,1031427680707518597),(47,1153049063056908414),(49,4746546889423840040759105162354716),(52,42374213431087577910142294921493094461),(53,3969690553638714926067063953873865666218475524),(66,1450143),(67,95668115996806),(69,940942028867007175288410308644),(71,237708063293524588113074257929),(72,97019876106803836830777361),(73,6003850763226274190172720623525894),(74,4543804501661673148192130451275923),(80,1139548159779242141),(82,103367511405016790553763859),(84,1860033377093230611),(89,1269911),(91,129757943210147),(94,309514329740841448295486398484),(102,66498779238544706290942085),(107,1396180758221234195),(112,14362534034),(113,14362591383),(115,9445881507353825304774),(116,3813533738739266013569891193528337),(122,42540468488697423790902677188344381597),(124,703177749821822150881258446868),(132,1711436583985127484),(137,106389051217824414605484053),(139,562187348295793579883199598435617405812774),(140,1612358492500041769),(146,584364524439560528934246506645),(156,423332202143578285781845620160614044475412),(162,1139545960823275707),(167,12987070831176964055057),(178,115154538146259426014183446),(179,128457814215575449545572456),(187,1396170313666158614),(192,1400999),(203,2023550),(205,76472712330718781350584469),(216,1612345848116297775),(218,11678310562),(219,130307161989264),(220,463926292660985897),(222,4058747622508762341417),(225,1144042962843959422),(257,1076457628526428294),(258,117109599527069),(265,125908847091925),(266,75566940325728392431321220),(275,262472608100405034160608231430),(282,74356907868128918665093266),(285,103366643761306),(292,1139531116745236628),(307,1139513522008596634),(311,563015380873256989),(331,250093812170447533423001124868),(332,887298196832829572),(333,109412279795844),(334,950348591616016516),(335,1022406185653944452),(339,1459212463857246212),(340,1459221259950268420),(346,1053968221517553861),(347,65289853522527713026613382),(349,8523427205130031890566),(351,21878194247),(352,21878325319),(354,15436792007),(358,9076847545038497530006),(361,972895181216448648),(362,125906632155284),(372,14942340130748496445506),(373,12581242475301330321500),(374,923326993851793540),(376,1135036313747824852),(377,986377388634980484),(378,1058434982672908420),(380,128657491853447),(384,102762716471831098466869268),(386,70126110225840184721735812),(399,2023623),(400,89070240825423),(401,7748727257969557970344197315289110),(402,1441220604597608473),(406,1513262256791060496),(413,106390158035981287140532256),(419,118477608307068424572575750),(420,981902380739747986),(425,193138594917351635189179219972),(427,12544200349672429617172),(429,193138595286318047908881178633),(430,102765963355508643740688466),(431,12618009843415447552025),(432,139103322153148),(433,8707894648615906992292),(444,12618144956902162473030),(445,8449455560355388473408),(452,108203546859985970909462569),(453,619044376771941718199822336198),(468,84628054382822719511273494),(469,37783211994021603978772509),(471,124826092304153396034289690),(491,14020088505352818630716),(517,13134644787066249257001),(523,267426484136016809345281081361),(524,13503584176538450182190),(530,1008928926708973726),(531,1144037465621479582),(535,7748752016770343704972942597906520),(537,7140101456227307312058351917121553),(544,162734633459748),(550,4685995468910628282409),(553,540427884016843510856642487596038056099844),(560,1053968771944571042),(564,13134568226422339960868),(567,970648358311206203257147531286),(568,12013568058),(569,129757741809877),(576,108203214782565496453390406),(577,4686036001307275001894),(585,1071984270166769830),(587,66801232054392092378579076),(593,287229897655078177119469248532),(599,128452869835063674763231274),(607,9224444023324234522794),(609,13134604256868827963428),(612,107598678072269438676475945),(635,314470320990737138909272211462),(638,15975276702193544249352),(639,139099832082580),(641,131407344877742),(642,139654017663150),(643,102762974726248130400165907),(647,1657454969026887784),(653,8449581680389092704390),(654,140204578537530),(665,130568490055422470280331314),(680,1053962173263740972),(684,126458199466048),(693,1148547113166889158),(706,2576170576490284032236265043787782),(707,1126029112076886189),(722,1711436585126035516),(724,9224480053770520772786),(725,9482766002595372155004),(726,17181761749),(729,1657385142992019501),(730,9224480051571229081778),(738,14020088513050674954285),(744,421969742677092894486811320950697526165508),(745,17181745367),(751,141304291885153),(752,14351864145614343290884),(753,121506639339669),(754,14499438098204019703812),(755,14647012050793696116740),(756,1144053406257627201),(757,14610172612439680614406),(759,10330613578271906013204),(760,3481897),(761,14351918195407746891782),(762,3514709),(763,3547417),(767,14499483153443491807245),(768,3350797),(769,140204511600855),(770,14462598659850004201478),(771,126035018231867610875183154),(772,628949106344103780552636063894),(773,127243944051482240049889330),(774,3991994022093162792976291258330381132134219782),(778,3449113),(779,1031427130616160340),(780,3514649),(781,1108004270019068039),(782,10441208451781321949190),(783,3350811),(784,3416349),(785,3547421),(786,76775866397583089350754502),(787,3481969),(788,129757876101325),(791,71334187369105191335133341),(792,95118762942611),(794,3547433),(795,3186987),(796,3219755),(799,3416365),(800,309516445619203629735683063820),(802,3547437),(803,3383607),(806,1157564207824863405),(807,3547447),(808,3219773),(810,774708206148550700),(816,3547457),(817,116559172567189),(819,3219781),(820,3252549),(822,3252551),(824,14352044320389790793794),(825,14499618272979467206722),(826,14610298737421724516418),(827,3514711),(828,15053020595190753755202),(829,3006801),(832,2793753),(833,3449173),(835,106390084249006641569333277),(837,3383639),(839,106692057435979169445494806),(841,127008492937366),(843,89070240825384),(844,1144003375592931454),(845,1026909785281298532),(848,729668911339962396),(849,1441205211435073561),(854,3514721),(855,1035916984536039526),(858,3416421),(859,3449189),(860,3121509),(863,111527760786504077349011494),(865,3449191),(866,963859390498111574),(869,954852191243370580),(870,89070240825408),(871,14020088501504527933500),(876,89070240825368),(877,1134996176338190460),(879,2535603293493636200440489587474482),(880,1540282755446382617),(881,70125962651879894840049796),(882,9445872497403911209004),(883,8032775075259130370905942308388893),(884,125352715067432),(885,24696913999),(886,986391134744920196),(888,309517654397539374763851620377),(889,9408947492308190380210),(894,3383679),(895,8043699253827991871635),(905,14020088509751536091181),(906,1139548160316375228),(909,20771398439638892475251492388058824710),(910,1130524467246309524),(911,1711436586065502285),(913,12483657772),(915,119311239397460),(917,1657381844255637549),(921,120960507658364),(925,107598235332395620796571689),(931,1135033004541321240),(934,102266124640300),(945,120960709206164),(948,12482781208),(959,127008962699426),(962,125908847075538),(964,128657491853352),(972,1135009372222005309),(975,193138594917351632440735694852),(976,425883413369146834369548369936),(977,4612095894377695051836),(986,25390246427773483714920452),(987,107599010100150317097525289),(988,959364588775964829),(989,14020088509750864994333),(992,940937193163728710173769506836),(993,7969952809928256290949),(998,1148542164492017842),(1008,3023145),(1010,10367507069172064059424),(1012,116560715481153),(1014,16576921702),(1016,141304223744064),(1018,137451504246938),(1020,141304223236155),(1022,138554102480998),(1024,954858789118541908),(1029,1053963823134769180),(1031,1044961021926867092),(1053,1031445275444158674),(1054,106389051204313617468227613),(1055,1013405584475791494),(1056,544755279439118144216222564484),(1057,14020088509751603200059),(1058,9445872513899808170197),(1059,2150158270771006118228631549427716),(1061,990910679707459780),(1062,3416405),(1063,841837009925958029092501790740),(1064,3481957),(1065,141304223498304),(1066,31434469656948460830851080),(1067,1053968771944571045),(1068,125355869642899),(1069,3383655),(1070,123159665344601),(1071,3416445),(1072,3121473),(1073,2924865),(1075,108210298332288151586127894),(1076,959370086669648029),(1077,124826092412252981700476978),(1078,14020088513048594620445),(1079,963819254229499929),(1080,74357571995958167096451285),(1081,108203214782563847118798889),(1082,16980598849),(1083,9224480046622621474994),(1084,3449175),(1085,9335178530960543547549),(1086,1441187618913230873),(1087,106390158035981836828803097),(1088,38387896264763852811149399),(1089,4686022493257306193961),(1090,3121521),(1091,972895731307823254),(1093,14315015690164528848900),(1095,9445872493555621273726),(1096,1013428677710069917),(1097,1135036313747824796),(1098,2150158270771006118235229424582662),(1099,7464194160628172134310155701698566),(1100,3579091736499086139417),(1101,1004422574141300882),(1102,9224480051569819533475),(1103,1044961020786016419),(1104,140752992379096),(1105,1157541660923265108),(1106,98417498947648),(1107,29319587364906004847476761),(1108,9445872513899338105005),(1109,267424367335114764437411889177),(1110,9408839395470833500310),(1111,102762974703728481855021076),(1112,29319919527919615060738073),(1113,990912329042010260),(1114,3023205),(1115,309521886338974361763350609932),(1116,2576128492272046993798200480104454),(1117,1582216129874555527191914881269764),(1118,70125667260751747770007684),(1119,1040449725382819976),(1120,1044961022799683748),(1121,13171538285660035973212),(1122,12544348970109400285204),(1123,1711436583582261277),(1124,14020088509750529458235),(1125,1040450275608510614),(1126,9076770979996205891733),(1127,1153060609606656197),(1129,846774598091694228),(1130,127008022773910),(1131,1062977070912282820),(1132,140204712984792),(1133,140753999012056),(1134,1022438076189417620),(1135,1139539363417989216),(1137,6936818042711980343361),(1138,1139536614504374429),(1139,17046175803),(1140,1153061709118447831),(1141,9298167914030587977789),(1142,1135009365041324077),(1143,1148557009979408572),(1144,1612358492500041766),(1145,842253397620228124),(1146,8560329700476840099990),(1147,1062977070778040533),(1149,9298127378339031122022),(1150,103367511432038939215175702),(1151,139653010940059),(1152,107601666485343975495213154),(1153,14020097521899197530172),(1154,77078097870493995442331826),(1155,1657384043480358929),(1156,10805649540),(1157,127008962683044),(1158,37783433305408145155653652),(1159,309521886338974382105658097689),(1160,1333122121328828452),(1164,1144031961552199703),(1165,255045572327589054522597621764),(1166,127008962699430),(1167,63145550647122476612680803369643114532),(1169,1044961022799282309),(1170,71335257415371104779002013),(1171,141295700901984),(1172,10920940890739064381445),(1173,8377244298097395597152884615864421),(1174,1603346895064113193),(1175,9335178522162772295744),(1176,7221379649562506678158901750562836),(1177,141295700672576),(1178,84628386424216046014742548),(1179,4280131070491999150116),(1180,76171550850026741393555580),(1181,1031427680707649684),(1182,3449129),(1183,77682892794679637986435222),(1184,139650460008513),(1185,16980598910),(1186,1004422576154566802),(1187,8375812720143709257879),(1188,1950115816007843876),(1189,1711436586065633340),(1190,106389051208817216625811481),(1191,37783211994028202860871740),(1192,170160459457165871053799129825350523518982),(1193,309521885305853122939820679188),(1194,972894631594852445),(1195,193138595101796555179694358532),(1197,102763306790159455309414420),(1198,4685950429615417294919),(1199,17181761752),(1200,7969952814327913545876),(1201,13134604257418516668452),(1202,128657491853376),(1203,26598766378484995591421960),(1204,102815948374164),(1205,10330352339256680284168),(1206,972895731307806868),(1207,1612349146651205673),(1208,309521885896220999688657412137),(1209,2941225),(1210,973114566983057889694809374724),(1211,17047404663),(1212,1603350193733672996),(1213,9408965504506401276067),(1214,131403183644834),(1215,583965419778733641544080756008708475133972),(1216,103367511405016791560798230),(1217,1044956624082018502),(1218,9076793500193768792262),(1219,102762974726247580644352020),(1220,995415926790119602),(1223,130857387704486),(1224,1153061708849979611),(1225,107598678076771388835045412),(1226,71032730632416633300484259),(1227,1067482316921069746),(1228,9224218816401005453475),(1229,11437733491714717794329),(1231,1071984270166999255),(1232,77380661308244735987212448),(1233,7708157486397560741648699153154068),(1234,619044377214654560520776073350),(1235,1711436585663029308),(1236,7971868418978875625020946746196004),(1237,141304156643425),(1238,17181769943),(1239,14020088509751603519580),(1240,89464347758918368374235141),(1241,381130874041596084227757177187676652208132),(1242,84628386437713650757304337),(1243,35893476559417857741561012497716887612),(1244,37783433363964287234351189),(1245,1612345298226036777),(1246,459406197741830160),(1247,129757876101284),(1248,102762974748764479068282905),(1249,117661972979867),(1250,2393542236975084175330592359088136),(1251,103916399198252),(1252,17181761751),(1253,1008892082800304153),(1254,881448370804924729788666847273),(1255,562187348620351752458918858299258488676434),(1256,107598678076773038303813667),(1257,15637200960),(1258,107602994650917282381299748),(1259,1153060609606779037),(1260,3969935580539473968679928652049837540841431076),(1261,140753059381374),(1262,102762974748767778006278164),(1263,1720444884832018526),(1264,66499000599488434212601996),(1265,68310876637341842658328739),(1266,12986944728738332057677),(1267,1585320401054588960),(1268,139100905013276),(1270,8117540287063797284998),(1271,106389051217826065685323808),(1272,66498963701488990584733843),(1273,84628054292737532555853841),(1274,2393611563733162676467502080901140),(1275,1153061708849987649),(1276,1765480878152220678),(1277,84628054184644544429195281),(1278,139105066909760),(1279,10920940921525389959173),(1280,1062975419295498403),(1281,1062975417147867270),(1283,1333122667326545955),(1284,8052849504587476586312412143173638),(1285,1157519670690938924),(1287,4584290089683631130798050187018380),(1288,1441187618913198097),(1290,986391685037965469),(1291,126035128867282862048190484),(1292,16980074650),(1293,89070979162191),(1295,84628386437713650757320721),(1296,84628054184642345204613125),(1297,84628054184646193965113349),(1299,1031427680707567764),(1300,309521886043776930733535469588),(1301,1126035161941237907),(1302,4612140935320428830745),(1303,1783468337351753734),(1304,102763306790157805840179220),(1305,37783433323407697573650444),(1306,17114636513),(1307,37783433390985883588984877),(1308,1711436585864364092),(1309,140753059455191),(1310,9076843046387410583717),(1311,1044962122311188642),(1314,14093884496544365551703),(1315,1153060609606656188),(1316,118780098020886115820675078),(1317,2892057),(1318,140204712763580),(1319,38388006981260940847939644),(1320,1153061709118619759),(1321,7261736540485657606886018826125353),(1322,53171270007002193323556708665327583238),(1323,37783211994021603979001888),(1324,77078245480477030331277474),(1325,1022435876964696212),(1326,8634067138275356352722),(1327,1769950940862922756),(1328,522474188402171945),(1329,292187098716354298092433571910),(1330,11074142345),(1331,13134644787616005259300),(1332,2941281),(1333,1126003273486278803),(1334,1126003273486409891),(1335,7969952822025031753883),(1336,25994524856629262324645892),(1337,122060220833990),(1338,15436906601),(1339,990910679572963476),(1340,117112082825364),(1341,17114833134),(1342,1031443076219551892),(1343,126034796753829742013726788),(1344,257518126052185780245493891080),(1345,1112507869512106132),(1346,127558718496931),(1347,287235338559212775893325447204),(1348,8377269068686499480203117646856233),(1349,1067479020399337635),(1352,106390084249006641368277017),(1353,12483272827),(1354,140203706245335),(1355,197369720045672),(1356,1139541012483776675),(1357,619044376919506660841263349906),(1358,846779544820170899),(1359,4686036001307275001897),(1360,1135032457738616877),(1361,9445872513899741094076),(1362,1112518865903722660),(1363,15436791927),(1364,14026875012),(1365,842242402503950364),(1366,9224480046622352752787),(1367,1711498158918041660),(1368,12986944725439595782176),(1369,103367511405016791560798233),(1370,127243722645510762393255972),(1371,9076816020391130185906),(1372,2535603292888878138220547728941076),(1373,13134644785965663854597),(1374,38388006922709197151445030),(1375,4612208492615790043172),(1376,557129844091804503893340389404),(1377,139104060407995),(1378,125358553669749),(1379,990910679572709445),(1380,5071211538142560840256140160155810),(1381,138552827412599),(1382,14362271808),(1383,15436013632),(1384,1139539363417989184),(1385,138553901154423),(1386,1157541660923494484),(1388,9372085521654668328988),(1389,990910679572709509),(1390,1053968771273293926),(1391,8634058123378244501636),(1392,10872741912),(1393,1053962173935091798),(1394,76776124651994072762384510),(1395,17046626368),(1396,76473302856242410617045036),(1397,1053967671761666148),(1398,14362271768),(1399,128657491853336),(1400,1148521271623131283),(1402,8671001163216125796516),(1403,140204578537635),(1404,8560320698771720806533),(1405,75566940483363176556175494),(1406,125905155538984),(1407,126459139874987),(1408,107598235323386772274356229),(1409,117108861214744),(1410,846774598091571333),(1411,70126110225840184721973384),(1412,129757741859029),(1413,5192923331760834853075428230709404),(1414,1787975236655292420),(1415,84628054382809525573066757),(1416,1139539363417530432),(1417,9335178527111715979421),(1418,9335119983066211524672),(1419,123157047681182),(1420,102815948243077),(1421,89070441619484),(1423,2335001),(1427,4746640986165563165758628195041413),(1429,102815948316805),(1430,75566608509538139591106732),(1431,1067479570826682530),(1432,139104999973021),(1433,17181761761),(1436,8154420250116200046739),(1437,4543787170501123152868281863536787),(1438,76473782453573927482794147),(1439,887299847174111366),(1440,842268248611397716),(1441,66498890031626627358892166),(1442,15200513451097743081492),(1443,9261319493223376789691),(1444,1008923425392205920),(1445,117110539059357),(1446,257522055946651336867326459912),(1448,1157546064809181332),(1449,103916398542876),(1450,1711437685778587708),(1451,8523418200130002264198)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2462741,get4 s2462741 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2462741 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a42fb8b0f0bc9 0xccc4ad867f0d12 0xe5410b8aab0a92 0x65c3ce870f1492) (w 0x61c04380890c0a 0x1c6387801102e2 0x65c0168033045d 0x27c123821704f2)) (q (w 0xbc40438061026a 0x19540ef80070196 0x9dc034807112fa 0x167413c834b04ea) (w 0x10a412b82590516 0x29ac07b823d006a 0xa4123823f0202 0x277438d402d842e))) (q (q (w 0x17dc4268a1713e6 0x101c54886b10d4e 0xf4c1ca854d0baa 0x18613c81970172) (w 0x1b12034c8d50a05 0xbec03080690946 0xdc0cb821505f2 0x153405c8b1b0196)) (q (w 0x2cc1e98395042e 0x260a01bc2791556 0x18614d85730aea 0x27dc2e680690849) (w 0xbe40b7813500c2 0x65c214821500f6 0xdc4b4819f03da 0x96414582790302)))) (q (q (q (w 0x29ac50a803504ae 0x7440eb8a6d0202 0x9dc13a823d005a 0xa4123823f0166) (w 0x2354169402d842e 0x82c28181f7036e 0x51c4fb85d50aea 0xde059842900fa)) (q (w 0x15d4281848d05ad 0x24144fb85490ae6 0xdc08683bd077e 0x25a40c080310056) (w 0x29b43508063033e 0x8f40e881d7047e 0x95c3b08217048e 0x15d447a403784b2))) (q (q (w 0x17542e684250ae6 0x160411340618852 0x13344dc8a870afe 0x215c03084f30942) (w 0x6040c585490892 0x153413c8aab12d2 0x8f40eb87070ece 0x2d4059827704ea)) (q (w 0x24ec3ba810b020e 0x85c11f8037015a 0x96412382570ec2 0x157c014802d006a) (w 0x29ac5958698805b 0xb43d8877b14da 0x95c12c824704f2 0x32c582402d8052))))) (q (q (q (q (w 0x22fc55f8836806f 0x25c2ca8aab01c6 0xc1c185814302de 0x254096818b1066) (w 0x40c3188a9d1276 0x1b401b8699018a 0x1ec43bd81c30016 0xb42ca85970b32)) (q (w 0x96412b80350852 0x153413c8029048e 0xef444d4029842e 0x286c5938320805b) (w 0x21c41f8a6d00ca 0x8f408082070976 0x98450a8a6b047e 0x98407a8721042e))) (q (q (w 0xd62ca85cd042e 0xf744a9852113e9 0xd43b582590182 0x176c40183350722) (w 0xc642a6834b0c06 0x65c40685950636 0x68c10a403584f2 0x1364117880702fa)) (q (w 0x95c05e85a50172 0x9e40cb87210636 0x279c353885f07a6 0x852030c161072a) (w 0x1843d08a6d006e 0x85c1308a6b047a 0xb7403b807500e6 0x165439082e505c6)))) (q (q (q (w 0x201413c8197101a 0x30405e4061806a 0x584030876b04b2 0xa418d8035100a) (w 0xd613880268053 0x252435e40298052 0x18624e840b0326 0x261a031c39d01cd)) (q (w 0x200c01d40698d02 0x297c0bb86068077 0x75c28140719492 0x16242ca87c680f3) (w 0x1fe1f18ae280fb 0x108c25d80171591 0x173c2e68a470b72 0xf5408e4089847a))) (q (q (w 0x8f425b807e812b 0x98c52385b70b72 0x1fe10b88230bb2 0x25e014807d0c06) (w 0x127c0d78b0f08a5 0x216c0548615057e 0x196c3368ad3106a 0x1a8c2f588d50cae)) (q (w 0x2cc0c0879501d2 0x85c11e823f01ee 0x9d43fb88090e72 0xa4415816104ee) (w 0xeb430e80fe8133 0x24d40488431014e 0xf5445386150d5a 0x1de432d865f0182)))))) (q (q (q (q (q (w 0x2644e382610d46 0x20ac13a827702c2 0xa403e87391012 0x175c0444091812e) (w 0x159c04882630113 0x24610b802900fa 0x16e425d898915c5 0x8f42eb8a7b149a)) (q (w 0x1f4048882304c6 0x24601382170052 0x25e41186031055 0x98c10b85670111) (w 0x22403f885c8113 0x2441ca8027012e 0x1fe014834b00fa 0x22625081930381))) (q (q (w 0xd62048c0151349 0x9c403f4097866e 0x26601b893880ff 0xea43bc826101ea) (w 0x101c37086950bee 0xe441bb834b0b9e 0x1f1c10b807d01b6 0x1742053c02904e2)) (q (w 0x12c1ad86470152 0x1a8c4b380e90cae 0x9843ca823f01ee 0x9dc13a87f71012) (w 0xa413887c7042e 0x196c35140a982c2 0x1de41d480bd8c2a 0x1f405389270152)))) (q (q (q (w 0xddc565827101b6 0x9e40cb80290722 0x4c54d407f80fe 0xee41a440a9830a) (w 0x37e00981850a92 0x12ec048c2f90121 0x98c11e83bd148e 0x173401a82171432)) (q (w 0x157c13c89430b9e 0xea458f809481c7 0x38a073c1610182 0x81c28140e38bae) (w 0x98c58540e98976 0x16dc2588090820f 0x17342dc8991148e 0x1fe071807e8217))) (q (q (w 0x81c25d89c90a05 0x9c43e38217047a 0x159c2e6807f048e 0x2c5c09a41218052) (w 0x1b6c2b980b68247 0x298447d412d80b6 0x26610b8098827b 0x61c186857308ed)) (q (w 0x1b6c4cb817d002e 0x85c50a805b025a 0x20c42a7813c825b 0x2cc04c87af025a) (w 0x2bc411f87950302 0x9c43e38217047a 0x152449d8460825b 0x17540168345015a))))) (q (q (q (q (w 0x60405988d50a06 0x8fc53681d103ae 0x1f1c3d78217047a 0x4b43bc824b04aa) (w 0x159c03f82470242 0x1f2090c0291046 0xa4090812d84e2 0x4f623085488243)) (q (w 0x9e40cb85db014d 0x10940c38a58814f 0x2641a481010a92 0x8f4578823f142a) (w 0x11f44de4099842e 0x46c21a8503011a 0x188435485d506be 0x184c30a84070d16))) (q (q (w 0x9d413b81d10c22 0x12f43d785ef1162 0x152412a80c107aa 0x26407b89c30ef2) (w 0x1f1c10b823d047e 0x65c053882b04e2 0xa2c12382790696 0xcd41bb802900fe)) (q (w 0xa409681210722 0x29e09181de8133 0x4864fd832b0fc9 0x65c091c5d70215) (w 0x9e44a1807f048e 0x85c01a407f8132 0x139446b407f80fe 0x265c0e14099919e)))) (q (q (q (w 0x291c2db83e3025b 0x50610b82630b72 0x1f2401488391286 0x54613c807f04e2) (w 0x414523812d0b6d 0x85c50c8263020e 0x250c1a58151020f 0x9c43e480291072)) (q (w 0x472096c27900fe 0x16ea0a8c1570182 0x5763bd8ad904da 0x16c45584d11065) (w 0x5f40eb86990f62 0xffc11781c30316 0x28644938a6b024e 0x98c11e81c91312))) (q (q (w 0x21f2093c2171072 0x5460a886210cb2 0x3dc1e281270ef6 0x9c40138a191586) (w 0x4b403f88391286 0x1ec20b7c2790052 0x9540e187c90b0e 0x5741f183f30496)) (q (w 0x57612385bb105a 0x16c41b81b91065 0x6d417a87970922 0x76c25e85730f62) (w 0x70c0eb84bb03ba 0x65c39f83ff14d6 0x85c4c48943047a 0x67c04281f680b7))))))) (q (q (q (q (q (q (w 0xe141a2829d021a 0xc4c3d88a6d073e 0x16c3bd840304aa 0x85c4c480b311fe) (w 0xd2c13887c91432 0x91c2dd88250e7e 0x250c0b7815d0852 0x9e403f8839032e)) (q (w 0x1e5a086c029025a 0x20cc3d888ab0326 0x70c0e48b1309d6 0x85c50a823d132e) (w 0x250c138802702df 0x1fc41c85af0982 0x9e4014812d124e 0x9e403f810d0ef6))) (q (q (w 0x286407b815082e7 0x1fc41c8271004e 0x5cc1ea82790052 0x9e4014812d124e) (w 0x2984304883682a3 0x20cc3d8854f0f2e 0x2cc0e18b1309d6 0x286410b8a15132e)) (q (w 0x20e44a182710f92 0x1dec13c802900fe 0xe120b9c27900fe 0x2cc0e183430aea) (w 0x85c4cb84eb11fe 0x9543e487b11432 0x65c2ee81730496 0x4342d7882502a2)))) (q (q (q (w 0x9e4014807f1072 0x9b42db410d825a 0x49c4a0412d9286 0x4b44a1826d0b76) (w 0x9e403f80291072 0x2cc40838940824f 0xa441c89430696 0x4b603f82790ef6)) (q (w 0x1dec4a084c102dd 0x49c09685af124e 0x1dec01488391286 0x39a093c07f04f2) (w 0x20e450c80f701b6 0xe4413c802900fe 0x9e44a08127021a 0xa449380e780fe))) (q (q (w 0x5044a0412784f2 0x20e44a180e7105a 0x49c13c802900fe 0xdc18a80a681cf) (w 0xa7c2dd81c30196 0x51402d84bd030e 0x270c0828101047a 0x29ac50c8107042e)) (q (w 0x1cfc1a582710f92 0x20e44a180a1032e 0x9e4014807f0ef6 0x39c123810d06ee) (w 0x46c2ff860480b7 0xf1455883570242 0x203439e85bb02ba 0x286407b80c10516))))) (q (q (q (q (w 0x91c4a182550f2e 0x2134310827704ea 0xea430a86a90c26 0x20e412587c901b6) (w 0x16c13c807f0052 0x286073810d0722 0x2cbc56487150925 0xaf405084e709d6)) (q (w 0xea4308868b1302 0x7440eb80db0a0a 0x8f44bb8181028a 0x286410b8a6d1386) (w 0x92c12a87c90f62 0x250c1a5819700b6 0x9e4014807f1072 0x91c086839106ee))) (q (q (w 0x127c39d402981ce 0xd0c211838a80b7 0x28629889c080ff 0x29e060854d109d) (w 0x17ba073c613109a 0x13cc4b7406980d2 0x1d7c560877c81ef 0x4362938992820f)) (q (w 0x108c1c2411b8b3e 0x81c2ea41218686 0x2a2c23c4127847a 0xf1c1a8806a825b) (w 0x2a84286406b87a2 0x22c3c841418b66 0x62c57e86b510be 0xa345a583410cb2)))) (q (q (q (w 0xe8c12b84991122 0x1df426a85db00be 0xa43c587950f1e 0xdd20a8c0350b7e) (w 0x111c2bc80cf059e 0x1e3c1f883a30bb6 0x5440a681970f16 0x10920a8c5bf0052)) (q (w 0x17342ea857512da 0x2bf40d2897d0066 0x21a4067817d0202 0x8f411f8a6b142a) (w 0x165413082170f16 0x16fc0cb8271004e 0xce0a880290852 0x175c4eb83fd0f15))) (q (q (w 0xce01480330b12 0x135435188610b49 0xd42ca85cc82a3 0x17c24c850d09e6) (w 0x16941ec878f0bb6 0x196432e885f0c4e 0xa43c584d510fa 0x1df412a85bf032e)) (q (w 0x48a019c0330ebe 0x16fc0cb8263042e 0x38c3ca405f8b12 0x27c0b640338066) (w 0x9541ec8150813f 0x48e5368afa81c7 0x97c10b815d92d2 0x5b613880270b2a)))))) (q (q (q (q (q (w 0x20520b7c3971341 0xa43c54173899a 0x12340e8850282ef 0x13f20bcc549048a) (w 0x169419586fb00a2 0x2a52028c3d90de2 0x1bb4539859502f2 0xac42028423076e)) (q (w 0x1d8c1b888930616 0x16fc0cb839b0c36 0xfa44f04179867a 0x99410f8b3a830b) (w 0x33c44888f3034b 0x140a0dac1e30222 0x172c093848b0972 0x176c031841f1476))) (q (q (w 0x85c2ca85bf032e 0x97c2ca812280c7 0x6d40318179042e 0x65c1cd833d0a92) (w 0x97c2ca870d0b7e 0x48c16a4063842e 0x692091c21704be 0x44406788f3020e)) (q (w 0x1e2083c25f03c6 0x2ccc11e85cd03a2 0x165410b825f0bb6 0x1e601985bf032e) (w 0x1442fb80bf0bdd 0x169413a82770df6 0x1e3c1ec83930dd2 0x1d7c0ab825900f2)))) (q (q (q (w 0x1e3406d8123020e 0x16fc0cb803300c6 0x1e543c3870d02ee 0x1e22028c0350b2a) (w 0x16dc2dc84e307ce 0x9ac2eb8589149a 0xa401980510f16 0x10f40a1809e8067)) (q (w 0x107c19e88ad02de 0x16444744063872e 0x159c448806310e2 0x18e1cb841f067a) (w 0x1e62ea85db0849 0x10941dd82f70279 0x2fe2c983c2813f 0xa6a083c5910b69))) (q (q (w 0x49e485819d0346 0x1eca09ec89d0121 0x1e643ee879b04a2 0x5be2b28a3c8287) (w 0x1f643cd81930f01 0x22e26c808a82ef 0x1e6c3d984d91085 0x1e6a0bcc7d90fba)) (q (w 0x3244b441b584f2 0x31e06381a4836f 0x13e424f81af10cd 0x16da0d2c85b0c8e) (w 0xe6c42541bf90a6 0x75e2c785b883a3 0x1f6c3ea80db0349 0x6960cb85610ac6))))) (q (q (q (q (w 0x14f422b823f03c1 0x76e4a1892e83b3 0x16f42dc858d1531 0x14c18f88da83bb) (w 0x9ac2db41df874a 0xa43ae41e18b12 0x17ba0f4c2791036 0x95414641ed8182)) (q (w 0x13d4240420782b6 0x8e6206837e8443 0x165411e80e90b99 0x213442f89a28483) (w 0xe7c1c242458a9a 0x92e3ea85630666 0x30412580d501dd 0x1a9c34384070c26))) (q (q (w 0x19f2125c159072a 0x29c125424f8cd2 0xf742a682451382 0x172125c0c1072a) (w 0x187c07f800109aa 0xbfc2bf86790c02 0x16942d1813b011a 0x25408f88c70212)) (q (w 0x1a2434186230dea 0x1a9c21a86870496 0x15343e787cb048a 0x5641ca83dd0182) (w 0x15fc263859e8003 0x135412d85a480bb 0x62c4b48176812b 0x4262cb8b4681ff)))) (q (q (q (w 0x1d9208fc8770569 0x30c038413b84c2 0x1814327884d1462 0xa140af86950d1a) (w 0x36c45886e1050e 0x155c2be840d066a 0x8fa038c3d30a9a 0x8644694245815a)) (q (w 0x1d9412980008497 0x39e07381ec84cb 0xd6a034c0690fa9 0x6bc4b7823703fe) (w 0xa3e354887e8517 0x8da14ac5c110d5 0x270214dc5330c9e 0x191c42682370a3e))) (q (q (w 0x36c0f686110c26 0x9f42e8429f866a 0x138c58a42b9841e 0x112c0d7829a859f) (w 0x13a427089648537 0x8b4568837485bf 0xabc47b88c109be 0x115c568878485c3)) (q (w 0xb8625482e10a86 0x6b627d81ad090d 0x155434586fd0645 0x7ac181846885cf) (w 0x14e404842f189b6 0xdb2181c24906de 0x3400a8299053a 0xd8217cc2f9002e)))))))) (q (q (q (q (q (q (q (w 0x117c52e43078456 0xb3c3cd43238a86 0x1f7c2f483608663 0x211425885cc8693) (w 0xdd415585470606 0xfbc1d0836f0a72 0x250c18383490bb2 0xac41558ade8607)) (q (w 0x16442d485cc8557 0xd262c488ee860f 0x12121a7c3d90129 0x25121a8c1af093e) (w 0x217c48f4357877a 0x64c04543618d6a 0x23a1c1c85f0d6a 0x7040e3813703f6))) (q (q (w 0x4b414e408f8c6a 0x2802096c5430682 0x12a4407438b9516 0x101c4de837e8753) (w 0x8c411980eb1042 0x18c13a89f704ee 0x28441468089038e 0xe0c32c868d0c5a)) (q (w 0x205c181883504ae 0x65c3ac87db0052 0x28d441781930bb6 0x20dc51a8a75106e) (w 0x9e40cb40eb8f26 0x19e03380cc8467 0x3360cf81990d5d 0xdfe40b80290eb1)))) (q (q (q (w 0x33411743ad819e 0xd9c09643b784d2 0xf8415a412d867e 0xad6379836f06e2) (w 0x16aa147c683051d 0xf544a643678b3a 0xef635a892c8777 0x26f433581ab12e9)) (q (w 0x9442e242c18582 0xffe26a851487a3 0x10062c083c90b3d 0x102e3ed82710f89) (w 0x332031c5db00c5 0x90c3bb87ad0206 0x91c12c8257045e 0x29d4224839b136e))) (q (q (w 0x165419e854915fe 0x8cc41784cd042e 0x1f6c13c88370816 0x1ddc1ec83aa882b) (w 0x152c2668415075a 0x1d64031882902c2 0x20bc3ed8279106e 0xf9c2598adc882b)) (q (w 0x175c2dc8a4d0b6e 0x9e441b859504c6 0x54220ec40b0fb6 0x27b421dc257078a) (w 0x105409184590f5a 0x18c414841d106a 0xcf41cd85490eb2 0x165411982170e6e))))) (q (q (q (q (w 0x102c3ed8279106e 0x95c0a8875880c7 0xe8c15a44158fb6 0xad420a8828856b) (w 0x48c22c87ad15f6 0x20dc2ca85490e6e 0x85c3ed823304f2 0x2cfc53742b58816)) (q (w 0x173412185750206 0x224c25c82611696 0x16542a48aff08c2 0x136452b4415842e) (w 0x1f6c20589690f5a 0x2f42f7441d8a96 0x96420e80b90eb2 0x5fc5a5877702b6))) (q (q (w 0x208439b8429082a 0x20dc2ca854900c6 0x85c3ed823304f2 0xf1415a882f0816) (w 0xc1c56e40bd906a 0x20a42ed83ed07c2 0x8cc13c8837017a 0x2f620582170fb6)) (q (w 0x8cc2a48aff0479 0x9e441b8595042e 0x1eb4205825f0fb6 0x9841038776856b) (w 0x169437d8661047a 0x20dc2ca854915fe 0x102c10b823304f2 0xad426c87db04ae)))) (q (q (q (w 0x3ac4144415905e 0x9e415a841501d7 0x40c59f42b58fb6 0x2d2c1b9824302fe) (w 0x152439b83ad04c2 0x8cc13c88370b2a 0x5fe20582170fb6 0xe8c1b7822b0479)) (q (w 0x5fc3bb83d91052 0x16542a48aff056a 0x1f6c1198279106e 0x2f43c2840b042e) (w 0xeb41db40bd906a 0x96412b87770f5a 0x5fe20582170fb6 0x1a2c13b82c106f9))) (q (q (w 0x195c026804b0c8e 0x5841c986a312ce 0x3340ae42b581b6 0x8cc10b873704be) (w 0x1f6c13c88370b2a 0x3aa066c3410816 0x20843f98735056a 0x5fc1998063154e)) (q (w 0x3343d688350682 0x9e441b8051017a 0x102c02f87590fb6 0xdfc3ed8279106e) (w 0xbc42040518fb6 0x17e1778185020a 0x18e1e984cd0f81 0x2f6215842d14ad)))))) (q (q (q (q (q (w 0x46a066c3d31191 0xf42075c6f90d76 0xb411f41058b06 0xb208dc013043a) (w 0x25f411e823b043e 0x16542e685cf0236 0x5760af84328237 0x5fe0d0845715e9)) (q (w 0x1c6204bc3cd012d 0x6163658ae10052 0xa4382421f8746 0x3c37183a50d96) (w 0x11c0208011000e 0x11f4162423380f6 0xb0622a8050856b 0x215a162c45b00a1))) (q (q (w 0x123c028437f88fa 0xeb624a80508747 0x1421dbc49100a1 0x129402843cd8926) (w 0x102e253805087a3 0x14220ac56100a1 0x1594028441d8ad2 0x10ce22e8050885b)) (q (w 0x142229c50100a1 0x6cc02842c38586 0x115645080508367 0x14222dc8cb00a1) (w 0x23d4028445d923a 0x11e6485805088c3 0x14223fc97b00a1 0x15ac02844819392)))) (q (q (q (w 0x122e4ec80508913 0x142246c9bf00a1 0x28fc028448f8c52 0x124e4e780508923) (w 0x14224ac5ad00a1 0x24fc02844a38efe 0x129e3128050894b 0x29d2259c99f00a1)) (q (w 0x263c02844b788fa 0x7e00f80508973 0x2b3a022c47d0089 0x235c02844bb88fa) (w 0x131e23e8558897b 0x142265ca3d00a1 0x11f459742bb8576 0x136e4af805089af))) (q (q (w 0x14226ecb5700a1 0x41c02840998132 0x49e0938050820f 0x142120c47d0481) (w 0x11f404f44e18d26 0x1460b78050813f 0x2bfa074c47d01d1 0x97c120416f88fa)) (q (w 0x9c432a8027042e 0x1a642ed819700c2 0x44007800704f2 0xa436c447d835e) (w 0x11f436d83031002 0x1a6c041808100f6 0x176c0cb869711b6 0x3c36682790d32))))) (q (q (q (q (w 0xc1203dc0070022 0x236c03d840b092a 0x9e434c81970bb6 0x3c02380410d9a) (w 0x3c10f80070022 0x612020c011000e 0x1ee0088007001e 0x11c021839b110d)) (q (w 0x20e13c86cc8087 0x10436685730465 0x6160038011001e 0x27dc21283b9013d) (w 0x104040827108e2 0x125402380530086 0x1ec34c8185032e 0x1b340078011000e))) (q (q (w 0x20c0088007001e 0x1e0088007001e 0x2692007c235070d 0x75a008c007032e) (w 0x1474008404184c6 0x1a6417682f305ea 0xdc41388007044a 0xa436582790532)) (q (w 0x1b2c1d28007053a 0x10e36c80118052 0x11da023c3990701 0x21a03dc2c107a2) (w 0x1c1014081800e 0x21e00382ec8107 0xa7204fc007092d 0x1c17a4185800e)))) (q (q (q (w 0x80e00388bc83af 0xa6210fc00705e5 0x1c10a4233800e 0x8d60038afa842b) (w 0x280a14cc0070a35 0x1c15d429d800e 0xade00382b68577 0x1372176c00713d9)) (q (w 0x1c5a142f3800e 0x5b6003816c85eb 0x2cfa091c0070245 0x1c1554303800e) (w 0x1e003812c8557 0x116a096c8df14b9 0xa43aa43058732 0x16dc57483e71026))) (q (q (w 0x78c1358349149a 0x249c4158943105a 0x223a23ec7d704f2 0x2cb401a449784da) (w 0x11f44a18a4d0b6e 0x9e4493882b105a 0x9c43eb447d8fae 0x20ac23e8263004e)) (q (w 0xa40ef881288fb 0x9e4493847d0eaa 0x227c5a4447d8fae 0x12a41578371045a) (w 0xad402944dd867a 0x60c08f44dd89ba 0xeb424885c708ee 0x157c1d180510912))))))) (q (q (q (q (q (q (w 0xaea08fc2c107a2 0x47c093c1270192 0x1f5a0c1c4dd08aa 0x60c15dc82d04f2) (w 0x6640b64183874a 0xeaa26ec279105a 0xbb43b989cb078a 0x67c00c8341018e)) (q (w 0x9c26e8b4912d2 0x13343eb854b04e2 0xbf4320401988fa 0xa3428a809305fe) (w 0xe0c32c862d0daa 0x643d488eb0326 0x1e3c3eb84a1099a 0x16743968415074a))) (q (q (w 0x31e0c1882708fa 0x152c53080190f51 0x27fc586401988fa 0x217c49e84650dce) (w 0x196432d83df0d6a 0x13342a5887d14ae 0x157c00c43ab84b2 0x60c41380c70f1e)) (q (w 0x29a00cc3a50576 0x31e2a683dd05d6 0x6440980290fad 0x69c1d640198eaa) (w 0xa9c127832c8307 0x1342f5424f85fa 0x233215dca09038a 0x3a175c41d0586)))) (q (q (q (w 0x158c16184910026 0x11f635b848a87bf 0x43226ec0d11631 0x138c572410d8d6a) (w 0xbd2273ca470b72 0x251a15bc00b056e 0x102c22d82c31306 0x13a61cd84330a86)) (q (w 0x1f3a275c0290ffd 0x140640684fd84f2 0x62281c44b14c5 0xb0c1d643a7874e) (w 0x16340964517883a 0xc82096c53f0b16 0x146e00b8015001a 0x621d0c3a10031))) (q (q (w 0x177400c451d8bb6 0xe761ce80188a43 0x62291c5d90031 0xfdc00c43ef87de) (w 0x5ae0b5801887ef 0x621f8c3f10031 0xfcc00c432f865e 0xfd61fa801887e7)) (q (w 0x621f6c3ed0031 0x108400c441f883e 0x10de21b80188843 0x6221cc4390031) (w 0xf8400c4397872e 0xf8e1f1801887c3 0x621f2c3e50031 0x5a400c441b8836))))) (q (q (q (q (w 0x111e223801882d3 0x6221ec43d0031 0x10fc00c44438886 0x662228018887f) (w 0x109a212c4290849 0x10a420144278852 0x101621484048807 0x172096c3a10259)) (q (w 0x95c351405d8a96 0x8e62aa82388853 0x5420d6c49f0359 0x157414f415184ae) (w 0xd862a58360853f 0x5e202fc3e900bd 0x133407541438286 0x5e62ad829a81d7))) (q (q (w 0x46a14dc40b07bd 0x156c14540f581ea 0xa2e1f785b88237 0xe94275412d825a) (w 0x102c40688d90e9e 0xdc21efc7cf04f2 0xb0c19e84890556 0x1f3c014874e87df)) (q (w 0x127c3c344458ffe 0x13ae24f83de8913 0x156c0d786bf0a25 0xf7c18e8319062e) (w 0x11a1efc78709d6 0x133428140478586 0x202418e8319062e 0x68c55444eb87be)))) (q (q (q (w 0xabc23c82d705a2 0x126423cc3a1024e 0x126c24a44898912 0x1baa244c489100e) (w 0x6bc243885b0da6 0xe8422a855b0f0e 0x1226244831d0632 0x276a23cc3d108f1)) (q (w 0x25bc24a449b89fa 0x142c369885b0f0e 0xe8424d8499099a 0xc7418b8489100e) (w 0x140218bc3df1012 0xfba18bc3170a3a 0x1d8c1f4855b0816 0x2034137876b019e))) (q (q (w 0x157401d87cf04f2 0xb7403b807500e6 0xf7c40482e505c6 0x146a01dc3a5062e) (w 0x1d8c27482c5130a 0x116c00780ab0536 0xe942b1833d0586 0x1d624e84ea80e7)) (q (w 0x324116889f0641 0xabc2548a7901a2 0x1d44034077867a 0xec3c3807300ee) (w 0x36c34789e680e7 0xc6c18c87cf02c2 0x1cc40183170726 0xee222874f0076)))))) (q (q (q (q (q (w 0x1ce3a280290f35 0x31436c800b0ed1 0x20203ac0290196 0x1d40394077839e) (w 0x21404e807680eb 0x7741b385ba80ef 0x2c0cc82690336 0x27606280cb0d9a)) (q (w 0x8040fa80650415 0xa720eec99503aa 0x1f7426687d90332 0x31406586cd013a) (w 0x18bc00b409d8982 0x1164219816f08be 0x19fc0d285488403 0x1f740fa8a31030e))) (q (q (w 0x4ac1f283b50766 0x272105c0b907d6 0x9fc0ed409d8696 0x1ecc0cc82690336) (w 0x31406586cd0016 0x7dc03b81f483b7 0xf042a440778252 0xee455b41f7877e)) (q (w 0x2040d989e285bb 0x4c403282dd0296 0x1054219807703ee 0x36c27681790416) (w 0x1d2413480e1041e 0xbbc3c082190332 0x153c19a837705ee 0x1f640ed87dd0b06)))) (q (q (q (w 0x32c366800b0f66 0x73c5074065818a 0x3860b4816b0102 0x3820a5c54d1571) (w 0x9fc0cb40e18252 0x9fc09c41b38f66 0x2b3410780db046e 0x4c40f78189034e)) (q (w 0xf9407081b303ee 0x1f742a685830296 0x19422c88e5053a 0x44405c8377066a) (w 0x8640cc874904d2 0x32c366800b0f66 0x19604e8781018a 0x1f7c005827f0f65))) (q (q (w 0x32c36682190f9a 0x1cca09cc7d5018a 0x13b409241db8b3a 0x1164219816f0786) (w 0x66413481390a7a 0xbbc06280cb0d9a 0x106c1f2834305ee 0x2c1f281db0faa)) (q (w 0x49606280cb0d9a 0x4e6005819b03b5 0x1f6422c84a908ed 0x26d430285e51576) (w 0x184c35b827d04f6 0x167c50b82a10dea 0xf4c0a583391452 0x4e43ee854d0b06))))) (q (q (q (q (w 0x2e41a58125072a 0x5c43e587490e2e 0x1b3400587b30332 0x2743c080c50196) (w 0x1732032c03b00ca 0x14f447385d5086e 0x7c404180e10a6e 0x5a40b58081039e)) (q (w 0x1ecc10c819904d2 0x31406586cd0016 0x6944bf40818252 0x1bbc37c87d5073e) (w 0x52c2cf8333066a 0x1f742a6858307a6 0x1ecc05c8077059e 0xe540a687810016))) (q (q (w 0x6643a482690102 0x27406280cb0d9a 0x7c054407780ca 0x12d42588045082a) (w 0x117c0fa81f10312 0x4ac1fa896503aa 0x43c09840458696 0x24cc5294081810a)) (q (w 0x181c13f86c10fbe 0x20e107844b0976 0x15240548333003e 0x117c25a84b10312) (w 0x128400587b303aa 0x10fa00fc2df0fb2 0x4c41ab84430aea 0x7c00b83150612)))) (q (q (q (w 0x20200fc7810016 0x9a400b892500da 0x7740f9406d8016 0x7c100806d03aa) (w 0x153410c80450366 0x1f7403287b30b06 0x2c03b834b0272 0x31406586cd0332)) (q (w 0x2aec2f2401f84d2 0xe2c35b86050fb2 0x1bd413e827b136a 0x167c19c86130542) (w 0xf4c0a58a171452 0x15342c1801f072a 0x27403281390fba 0x1d2438b80b90696))) (q (q (w 0x1ecc0cc81710f96 0x31406586cd0016 0x1cc03a803b0f02 0x5c00680428017) (w 0x564b2800d802a 0x163c013827f1285 0x7e01d8956802f 0x26ca022c03b1235)) (q (w 0xec33a40658076 0x1d601d879e80db 0x181203bc03b0be5 0xec33940818076) (w 0x27601d8670810b 0x26a2054c03b05d1 0xec00240e18076 0x43e01d8894800b))))))))) (q (q (q (q (q (q (q (q (w 0x28ba092c03b13f1 0xec30641298076 0x4c601d88ba8257 0x254209cc03b06a5) (w 0xec1ad414b8076 0x5be01d829682d3 0x720b8c03b0b09 0xec52a401d8076)) (q (w 0x66e01d83468313 0x1aa0d9c03b108d 0xec15c406b8076 0x46e01d811a839f) (w 0x23a038c03b00e1 0xec1d5408f8076 0xee01d82ba83ab 0x1b20edc3a711b5))) (q (q (w 0x11a0eec2a70cd2 0x1e02023c41d067a 0xf840e141ef84f2 0xf8441d41c387da) (w 0x5f418141f1867e 0xf8c1f9801483e7 0x7de49e847c802b 0x185c16a80ad0059)) (q (w 0x264c43183248403 0x62c224875102e6 0x2b405a822f0a92 0x20542e7876f005a) (w 0xb60858819158a 0xb401b8af10d95 0x85c2e7823f0402 0x97c3e985950f16)))) (q (q (q (w 0x165410b89990abe 0x9e43e9402d84be 0xb601680379036 0x71205ac0db0e4d) (w 0x4940aa804d12d6 0xb43f44085810a 0x684246402d8fa6 0x3ec07e81b28217)) (q (w 0x3d4120848081f7 0x206c0cb802d042e 0xe0c32c415584f2 0x1d443c584a110fa) (w 0x98c13088190ede 0xb43d28155048e 0x5563e988150fd2 0x3ec1e785c3075d))) (q (q (w 0x8c14184f70262 0x293c296808d0502 0x13244e882f108d2 0x128451b89711466) (w 0x9442be84d10326 0x3ee1288842811b 0x4c600b82630b6d 0x98440c80e30edd)) (q (w 0x1ef410b824104c6 0x206c01687a504e2 0x1d443e98279032e 0x55413c819703b6) (w 0x3d43de40e38fa6 0x1ec111822904e2 0x115440d802d058e 0x12043e98279032e))))) (q (q (q (q (w 0x27da016c0e302aa 0x8641868af701be 0x12441d6848d00f6 0xf44240802d00a2) (w 0x206c0cb80e30582 0xb60aa87d304f2 0x10f2028c3eb13ad 0x277c2858407064e)) (q (w 0x93c28a40df89f2 0x38e313885108d2 0x55620f839d0701 0x1dbc3d286170f79) (w 0x80612c8257049a 0x5a611b827702d1 0x35406d84e11021 0x164c4c2807e8417))) (q (q (w 0xa062a1849080ff 0x712141c4d90b49 0x9dc3ef4297809a 0xf4416083b68573) (w 0xbd41a086988577 0x9a41d0820500ce 0xb8e0b0875c80cf 0x55c3bd83f100cd)) (q (w 0x534171875d03d2 0xb8e0ca89b080cf 0xb964a184e70b6d 0x119458082a30365) (w 0x1744e8859f0a4e 0xba610d8aac80bb 0x11d217ac2630f65 0x2bc12243178582)))) (q (q (q (w 0x4ee09d87b2815f 0x612122c44f0529 0xec421242958682 0x21c20282f88633) (w 0x15220ebc1d7043e 0x1adc046431b89ae 0x1bbc37d86f50c8a 0x236128854b16aa)) (q (w 0x136a18ec1b50f61 0x6d45054321874e 0x1b4c38080de836b 0x120c42d86c3078a) (w 0x1334250857d0232 0x2f44a740df835e 0x1e940ef87aa817b 0x9e43d8851d00e6))) (q (q (w 0x98c3a643478f36 0x1ec428e89430516 0x1e6c13c80730f4a 0x21f40b3865c86a7) (w 0x24dc24a416784b2 0x59c3b08b4b0316 0x65c13880270b2a 0x1e941d089db0932)) (q (w 0x9e43d8851d00e6 0x1e6c3a2877d0a96 0xd4c3d78347099a 0x15442588a7a82cf) (w 0xd2452685b707ce 0x1cc3d289430f62 0x16740da879b04f2 0x6d44e38722836b)))))) (q (q (q (q (q (w 0x85c12041b58b3a 0x7540138b53068f 0x1eac25b844b145a 0x1ebc3ce81df092a) (w 0x1ec40b38161036a 0xa43d28279032e 0x12f21a9c7450efa 0x15f4440435787a2)) (q (w 0xd4e1a9879a86b7 0x129c26584b10919 0xe221b3c2c10746 0x11241a84381893e) (w 0xe9458482bd024e 0x130426687ab00a6 0x196442d885f0b4a 0xf64192826f0cae))) (q (q (w 0x59c0da87af04b2 0x1e6c3be80730f4a 0x8a414c426f8e8a 0x33c14cc3a50752) (w 0x1e94137876106a3 0x25f403c438980e6 0x8fc11e810102fa 0x24dc1f785950abe)) (q (w 0x2d4c02f85730316 0x9c1d282171696 0x1eac2a584cd145a 0x9bc3b080cf0712) (w 0x1e6c03987a50efa 0x6d43d78353063a 0x8f202fc74502ce 0x1c741ba834103e6)))) (q (q (q (w 0x5c2dc407386de 0x6d61ed830082cf 0x7ce2bf858100d9 0x87622c821d0a91) (w 0x10920f8c3a103e1 0x3441b8426f828e 0x288c03243018562 0x16dc52384ee80cb)) (q (w 0x2a8a18ec53d058a 0xe9452e43538b16 0x163415583728713 0xeb21b9c53f0b16) (w 0x6ca1c5c549114a 0xcde1aa8339066e 0x58e0a981630101 0x37a19cc2630515))) (q (q (w 0x1721d5c1af157a 0x1ad442f85070802 0x25ba02ec3d3109a 0x18aa1d7c6c114a2) (w 0xea1dcc0891512 0x1b74323863501ae 0x143414282870da6 0x127c0d7855b09aa)) (q (w 0x2a5c4b743bf89f2 0xf640ad8a568783 0x860e680208787 0x8c414b82e3003d) (w 0x49409c8974879f 0x167a09cc557050e 0x3ba1edc3d30a9a 0x56406083bb1496))))) (q (q (q (q (w 0x10541e8836681df 0x21c10f840486cf 0x128426689b6810f 0x1f743c087d904a6) (w 0x262401382710eca 0x10141da85490892 0x21c1a083710616 0x160c2a588c2810f)) (q (w 0x1f642508a67099a 0x9c13887dd0f02 0xdc415082331672 0x15b42ba8087052a) (w 0x684114822d0446 0xf140c5819f0332 0x225c161800e8467 0x47407c87d501fa))) (q (q (w 0x29e405c80c90bde 0x94c0ac830b074a 0x1f2c38b8765080a 0x1bec31185f70942) (w 0x152c2cf86f70c4e 0x1f742668583078a 0x15d4180400f8e92 0x3f610286310d9a)) (q (w 0x11fc03f82bd1375 0x17bc10f87d50432 0x1fe3a480b90192 0x86410d82cb0405) (w 0x112c43b840b0716 0x1fc4db8a790892 0x3c1d28301076a 0x8cc07e876504a6)))) (q (q (q (w 0x216c25085df0abe 0x167c37d85f70dde 0x13342c183c50a96 0x2ec0b7407f8fba) (w 0x83c2f786df107a 0x2b340ac82fb1446 0x1d9420282470726 0xd943dc822f0faa)) (q (w 0x151c199833d067e 0x1be42fb86ad00fe 0x152c266859f0df6 0x1d2438b8233078a) (w 0xd8a03fc7dd0b06 0xa7207ec33f05be 0x47616f83a90192 0x3244608459043d))) (q (q (w 0xe9418083a90952 0x1fc3ec80fd023a 0x266411a407f8466 0x85c12f89690b2a) (w 0x9c03f878081fb 0x8cc2ef855f01fa 0xce019874280ff 0x1fc13c819702d9)) (q (w 0x217c557407f8466 0xc4418981f481fb 0x75c0e9809f080a 0x25a426e81b706d6) (w 0x22142d2409f84be 0xd6a08ec4d507fe 0x5c454416d899a 0x5740b88a448407))))))) (q (q (q (q (q (q (w 0x1844352870113ca 0xe3c37082e710f2 0xa1c06d840d09f2 0x1464440415d850a) (w 0x87e25083c082e3 0x246208bc55b022d 0x298428f823714f6 0x6bc47886470ab6)) (q (w 0x8ce42d896f09e6 0x24dc0ca818f14e1 0xa4c01f864701ae 0x1284225855b090a) (w 0x152c26681af10b6 0x51c03c418f81b6 0x1fd42ea85cd120a 0x83c013859504be))) (q (q (w 0x156c0c78237041a 0x6bc47881970c8e 0x17c42d896f09e6 0x3b203cc54b14c2) (w 0x1f7c30c80b90336 0x654319896914be 0x9c49b81c50316 0x36c08d8237041e)) (q (w 0x191c03c88250572 0xa4c0d888f1007e 0x156c0d7885b090a 0x17c26684a10896) (w 0xb201fc54b14c2 0x13ec28640798052 0x152c26689d1003e 0x6bc25082e3052e)))) (q (q (q (w 0x65c13c87d481db 0x6bc190411b8ac6 0xa43ab41478a3a 0x12540cac815031f) (w 0x1fc15b419b835e 0x6c602f8775004e 0x1a8c2148325049a 0x9640d842938b3a)) (q (w 0x6c62ce8257049a 0xbcc1c98517103d 0x17c284807f086a 0x12641ec834f0b4a) (w 0xaaa126c3a50b3a 0xdd445983b708a6 0x17a15bc42d05e6 0xadc1e2807f02a2))) (q (q (w 0x6c41268775019e 0x196432f885f0d5a 0xe943ab81610526 0x69c0a3819b032a) (w 0x1f642ce8499035e 0x1d5c01487d8828f 0x12540cac81502a3 0x6bc0a388310bae)) (q (w 0x66e03f805e828f 0x10c20a3c4a1028d 0x260434586a5026e 0xf4c2ae80dd081e) (w 0x942f381f281bb 0x285c1aa859f014a 0x1b54345884d10be 0x153419a85110da6))))) (q (q (q (q (w 0x36c06089c4814b 0x14456687d50eca 0x259422e802d0e92 0x236404c8495071a) (w 0x6ec3ee85890bae 0xedc22983ad057a 0x126421681a70582 0x6842784051835e)) (q (w 0x1a320d8c07b06ae 0x14744c083d314fe 0x136c1c8854d066a 0xa8415782c70fa6) (w 0xaf43a480db0362 0x1d920d8c2ef0b3a 0x1f4c484813501ce 0xb6c28e822d0452))) (q (q (w 0x68c3a484db024e 0xcac04041f380f6 0x3744e280a51492 0xe941d387d307a6) (w 0x1d2406d81f3071a 0x13041888309062a 0x259417d82ad091e 0x117456687d50362)) (q (w 0x6a40d5803d0f96 0x13cc1d682bd0376 0x69c16083b708a6 0x1440d78499085a) (w 0xe9c22a403d828e 0x9a040c51d00a3 0x88c114827101ea 0x1174163807b0342)))) (q (q (q (w 0xeb401e8455092a 0x10b40d384990582 0x259a052c1af028e 0x2b5410583930402) (w 0x58422e81271022 0x16fc0dd81270ea2 0xedc2e483ad0102 0x10b424c81a70582)) (q (w 0x8c40b240dd835e 0x3d61c783d30b4a 0x130426a810b00bd 0x11743a98aed01ea) (w 0x374014875b0e8e 0x20405285d70aea 0x51c16083ad057a 0x6bc21681a70932))) (q (q (w 0x2063ae803d807a 0x204052c2790e91 0x20cc13c87d88103 0x296052875c81eb) (w 0x7a4085c3a5024d 0x25f411d41278fbe 0xb541bd80130206 0x9fc3d9813b042e)) (q (w 0x271405c80c10eca 0x36c08587d30722 0x155c13c845d0faa 0xaec1b382bd024e) (w 0x6ec0d384a101ea 0x2040d78415007a 0x36c524846e807b 0x22e44ae81ac8103)))))) (q (q (q (q (q (w 0x1034208812b08a2 0x127c27c832b0652 0x4ae12d8382824f 0x51e266854b14ad) (w 0x12a44ed416584b2 0x1fc23941b184f2 0x9e43ae859d0362 0x17c1ec85a50982)) (q (w 0xa3432c885f069e 0x1fe3a4825902b6 0xb54254835d08f5 0x21b401385290342) (w 0x1304426854d118e 0xd3c02f83d90b4a 0x56c146865910be 0xe9403f41b184b2))) (q (q (w 0x1fe3a481b10ea2 0xdd20bfc17f00bd 0x248a0d8c3fd019e 0x17a0d1c1a307a2) (w 0xfcc57741a18342 0x29843a141bb87c6 0xc8446d87570a9e 0x9e40cb8521074e)) (q (w 0xce43b441f38e92 0x14840f987511286 0x6ea0f9c74904f2 0x784135834909c6) (w 0x1d2413c875d0a42 0x17a0ddc1f300be 0x175c05241f384d6 0x241413785d4814b)))) (q (q (q (w 0x3a611f823d01d2 0x2baa100c219144d 0x291c2db8989132e 0x82e13182170082) (w 0x7842dc83e3059d 0x9c4473423184d6 0x159c20f83848477 0x1f4c3ea833d072e)) (q (w 0x80e101805e849b 0x4e2135c45f1329 0x4fc1444139943e 0x121415f86e10b86) (w 0x19ac014852f041e 0xea09fc1ff0ca6 0x7fc09f823701b2 0x6bc06b81910bca))) (q (q (w 0x28842f2418d831a 0x8dc108813f1492 0x71a09fc1af01ae 0x163c11e4191809a) (w 0xd6429689cc83ff 0x17a137c84d0d6a 0x67c02f426984d2 0x6660cc805e833f)) (q (w 0x17a12fc25f00bd 0x78c03741f583ea 0x74e0e9805e80df 0x17a144c1e309dd) (w 0x78c278429389c6 0xade27f805e855b 0x17a15cc96900bd 0x193402f42bf8dfe))))) (q (q (q (q (w 0xb3e536805e8597 0x17a102c20500bd 0x24ec02f42e79532 0xb5616a805e85df) (w 0x17a091c12300bd 0x78c0bb42fb9672 0x50e0f1814282ef 0x17a125c24b00bd)) (q (w 0x9ac02f41b7836e 0xc2659e805e84d7 0x17a0ecc1e303b1 0x78c42c42df85be) (w 0x1e003805e8617 0x17a189c99900bd 0x27c402f433f89ba 0xb96172805e86b3))) (q (q (w 0x17a1adcb4100bd 0x78402f406780ce 0x78e0f1831c83c3 0x17a04fc09f00bd) (w 0x6bc14f405f8462 0x97c0e981f48463 0xbe42cd830d061e 0x74e29f836d05da)) (q (w 0x16640fac27f004d 0xc762cb81f485f3 0xdbc11682f903a6 0xc744b242f98a7e) (w 0xe8417c83e107da 0x250217cc2790fa6 0x70a084c9330212 0x20cc084836d02fe)))) (q (q (q (w 0xe8432c885f1296 0x1d7440d8259064a 0x14fc17c877b1266 0xe841b741098af6) (w 0x8ba0bfc3f1019e 0x151c1a083750606 0x5fc1f880cf040a 0x9a0bfc3a104d2)) (q (w 0x97c18941c38476 0x70a102c5470386 0x70e1028295067e 0x752102c34b03d1) (w 0x152407a84490942 0x1d7408481c30246 0x85c40d817f0ef6 0x148441c87fb00ce))) (q (q (w 0x9c13c8797032e 0xbaa084c2050476 0x216c08c82c30502 0x31c2cf87d50dde) (w 0x15342be8781099a 0x2be40c240c787ba 0xb7a0c2c5430162 0x8162a484750b32)) (q (w 0x21423d82a11189 0x1c7c2cf84c1098a 0x17dc31a884d10be 0x13e443986c90d82) (w 0x81422482c1093e 0xf7406380f5030a 0x2c11687650cc6 0x1f2c3a482170172)))))))) (q (q (q (q (q (q (w 0x1f7c2be87810e2e 0x216573854d0696 0xf743b28a1506b1 0x104c2494185878a) (w 0xb0c3ea42818722 0xa8c03684cb0502 0x27442f384490a5a 0x2aec23384c314ce)) (q (w 0x1bd442d86b70232 0x28c0c2859f0dde 0x67c26684a10d9a 0xae407f824b01ea) (w 0x15d42b6808505aa 0x97c10b854d0ae6 0x1e0438b87cb0e92 0x1f7c2be823b004e))) (q (q (w 0x1b629081090fba 0x119c189823501fd 0x97c10b86f50d6e 0x2163c084a10246) (w 0x167c1e282cf05d9 0x1124266854b010a 0x70c091854901ea 0x1f4c1d0856d05f2)) (q (w 0x1f7c3ee857d00da 0x9c10b825f0212 0x1252036c5210476 0x1b446d80f501be) (w 0x2161d087810fbe 0x1f7407fc1f30259 0x6fa042c06d010a 0x1b9400a858b0526)))) (q (q (q (w 0xeac26d401583e6 0x3d416a81f48213 0x48e3ef87810212 0x42608488db01e9) (w 0x543ee8781074e 0x2143e9806d0fbe 0x1e0408487de810b 0xb3c36641098fa6)) (q (w 0xbbc23b82b3015e 0x9c07a825f0342 0x15bc2b8827f01be 0x14dc29d8535082a) (w 0x1e0400a87dd010a 0x20e200ac06d0fbe 0x3d422581d501fe 0x1fec03388db0642))) (q (q (w 0xd2c3ae8797032e 0x276c24c817f0ef6 0x9e403681e90742 0x24dc26d4015802a) (w 0x6840a883a7099a 0x1d0c00a851d0316 0x8fa033c75b0a9a 0x111c00c84210bc6)) (q (w 0x5944a7814d064e 0x2c3a083dd04b2 0x9c10b82b90b2a 0x15343a484cd04e2) (w 0x16fc28e89db0932 0x66033875b002a 0x11541388347004d 0x14742af80190eae))))) (q (q (q (q (w 0x661d38749002a 0x19e00a851d0641 0xaf42e5853f02a9 0x157c4b789bb09e6) (w 0x9a036c41f0a3a 0xb8c07681cf0482 0x1b4c06b86b5052e 0x1b0442d864f0c6a)) (q (w 0x14742af806d0d92 0x21624f81af0ab6 0x5428e855f11b5 0x3b411b40d7873a) (w 0x18d435a86d301bf 0x1b0442d820d0c9e 0x54403680850d92 0x156c3e5801501ae))) (q (q (w 0xa43c08067035e 0x85c5498178810b 0xfc33f40d7841a 0x25e401f86b281db) (w 0x1d94005822f0316 0x54406b80ed014e 0xcd406d83a711b6 0x153403380850faa)) (q (w 0x6401487dd0f02 0x6600a851d0abe 0x20a01fc377007d 0x14fc18980270b06) (w 0x4f2033c54b0666 0xdb41f083ed15ee 0x34406486cd00ce 0x62c1508961044a)))) (q (q (q (w 0x12642af897908ca 0x16fc28e83a113b6 0x13342a58781002a 0x1b43ea40678896) (w 0x1acc01fc85b007e 0x1e043a4801500ce 0x1b646d87d880cf 0x5428e855f00ce)) (q (w 0x67c14a40678742 0x169c19989548107 0x83c2c182530c0e 0x29e2ca8312810b) (w 0x5428e80670929 0x147400c802d0fba 0x12540164067802a 0x6600a851d0032))) (q (q (w 0x5428e855f068d 0x6603380350032 0x17a033c51d0929 0x250c14581bb00f2) (w 0x5428e85bf0032 0x17e12f80348033 0xfc37740798032 0x236c3ec84cd0b4e)) (q (w 0xc842a6851d0abe 0x160c1ee83a70f02 0x1e43a487dd0eca 0x91c00a851d005a) (w 0x97c013826903e6 0x36c126403f8032 0x2404042407981aa 0x1ad42a5844b099a)))))) (q (q (q (q (w 0x1924036808590be 0x19c25d81af046e 0x1d943c0820f00f2 0x157c1a587490fba) (w 0x14741d089db0932 0x97c01382710b7e 0xfc00c81f304d2 0x66c1b74015802a)) (q (w 0xa5400a84950aea 0x1f413c8197046a 0x97c19f8217014e 0xf9c0484019804e) (w 0x41c00c8349149a 0x97c19f80a7052a 0x65c013807d042e 0x66c24a401984f2))) (q (q (w 0x661388018807f 0x14fc14a823515b5 0x19e1d282ed0a8e 0x29a036c279032e) (w 0xbaa03cc21904be 0x1e401a407d8736 0x1f43b1406d80da 0xfc0364079867a)) (q (w 0x6600c859d002a 0xd201fc54316a1 0xfc115806d81d2 0x6400a85d70336) (w 0x1f629e8279032e 0x108c09080b3017d 0x29e1cd85430646 0x66c01f823500fa)))) (q (q (q (w 0x9e40cb80150bae 0xf9c173403f8a7a 0x5203ec1e10692 0x65c115801900da) (w 0xd2036c53d04f2 0x1f403680a7013e 0x33c11a81990456 0x65c01f853d002a)) (q (w 0xc1c1bf406d84f2 0x150c00c82ef045e 0x1b413c8197007e 0xa4c048401980be) (w 0x7841a48a4d07ce 0xfe0f985890bae 0x8ba036c59310ed 0xd203ec24b0106))) (q (w 0x14fc03e82350626 0x20e02f8279032e 0x20c2a485950069 0x6613c81970032) (w 0x7442a485910555 0xc02036c06d067a 0x86c2a38043074a 0x6600c80bf8432)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,37782510914148618087931929),(2,37726371519693595086924356438105558272892785967108),(3,69218862436262611849871404),(5,86321662697516),(6,128657491853377),(7,2810228769588254195559376613028329979751391273),(8,729663412841750553),(10,786476),(11,2072827),(12,140202027261996),(14,2804112281281264459785),(15,19948973277232295430979588),(16,27406478875789654846479911641550478249087817973776),(19,1523770),(20,5704785945),(22,17181605972),(25,17113292840),(26,1523777),(27,17047388244),(29,402911603737089282573536062488709102190598),(30,7046766631),(31,9408979023551821922348),(32,140754468700347),(33,89070240825409),(34,31133492715769044853112836),(35,122060220833894),(39,1188963496839159812),(40,140752857120864),(41,15369674950),(43,90673421238057828436123665),(45,13134545706773861736489),(46,38091780377420530408509117333757692326060186869766),(47,12684107820),(48,4612149944717364502566),(49,940937193163697187725156982804),(50,46524764867939166244012473015764983828),(51,135254695911586),(52,4340722886590417388353963061092372),(53,3969690553638714943402758307590014266570227716),(54,77078097816451351481852082),(55,918813498284212269),(56,314474552489409757186994937862),(57,544758907138986265877547360404),(58,19948788832309556472315908),(59,1751925545827958790),(60,120960709206118),(61,125907236061286),(62,7859263338287683764268),(63,1031393040654376984),(64,465525886129805328843679224658783881043974),(65,959382731052556332),(66,69290390808163368657257502280455249949),(67,23021394089995383165161775659793278972295616954465),(68,1333121018059104294),(69,940942028866989159237881798692),(70,314474552636889119889436254214),(71,1072087509634408827951564161048),(72,9224480051020600803506),(73,6003850763226274190172720623525894),(74,1711436584051908637),(75,102763306875729497698246676),(76,77380587633865029775368294),(78,1751958535203815490),(79,623988580810520605512071651372),(80,102762974748764476987908121),(82,17249050648),(83,77078097820954951109222563),(84,1824016129241743426),(87,1126003273486213267),(89,1269911),(90,977397673009291287),(91,129757943210147),(94,2535588435190407500479249674412092),(95,14295654465),(99,315817928944636387133864604181882705518617),(102,114852565071879087778660411),(110,5213210686777487482196149636767783),(111,33618507613255424523005066531505542319996599058457),(112,973128469113632278444939690020),(113,8620291508036243556991954011160580),(115,4612122915425703141401),(117,129359674907256837367996452),(119,29319698135461681105674262),(122,17047519332),(123,1612420065151197225),(124,703177749821822150881258446868),(125,14020088509751603191853),(126,1878131345130750012),(130,1711436585662636077),(132,77380624509329981450461248),(133,125908377198694),(134,126035055116344161194024996),(135,262470491963644309505084358662),(137,106389051217824414605484053),(139,68626385290013864731772837536035389478),(140,1612358492500041769),(141,2023510),(142,4612154443371538513965),(143,9482774997700066197606),(145,633902074873320271013504090156),(146,215512802000902),(147,59485528969579631764890265624804401158),(148,217707261853702),(149,126035128849273408454991901),(152,140754468831419),(156,3456996643126660082731604709196065473480933380),(157,103908144267292),(159,2194789557622372523839502743094510827220205264212332822534),(160,13577938670708035747885),(161,114857251049325898618109997),(162,1139545960823275707),(163,4612140932571649769504),(165,20771540461079818243871957492871692294),(167,12987070831176964055057),(168,15301640277),(174,314467903397401876726534053894),(177,14462684238689358585862),(178,4612140932571649540125),(179,140754468700348),(180,51509978324426452899656606630688243721),(181,88521223315552),(182,4686036001307275042903),(183,30529029805961730265759748),(184,38387711797323115715633239),(185,1026937271662518356),(187,125348620902437),(192,1400999),(193,9076843043636751679527),(196,6490633545776634918179284158218246),(198,2194789557622550929801090988079642205570950889740167225350),(199,125351037149249),(200,10920940888539705581585),(202,15302557796),(203,2023550),(204,11074297900),(205,77682892884746132773412908),(207,11074052140),(208,15369281580),(209,125909249073254),(210,1860122440085348377),(214,13208400238161615511593),(216,1139529467276329117),(217,262470491963644302907209203716),(218,102763306844202650837819412),(219,959369535974170668),(220,463926292660985897),(221,16979329048),(222,4058747622508762341417),(232,120960709206212),(233,42208100654907829184900358589826498604),(235,623987069653133492836201693281),(236,567045151469744802577043898413),(237,140753999011936),(238,32039855012065095621033988),(239,17181745365),(240,1153061709319864364),(241,77380587534783086441840685),(244,17047388225),(246,10330613578275664142361),(247,1040424),(248,125908779966560),(249,16980090924),(251,573076384483518683545574342303810735906852),(255,1139514072368562346),(256,125906699182228),(257,1153060608197230636),(258,40878466956459060329317597273959956524),(259,1441205211434950685),(261,9445872513899270987876),(265,125908847091925),(266,9224480020230516654212),(270,9224480048271284723875),(271,495455339551694889),(272,13208400240362920927302),(275,262472608100405034160608231430),(280,31133418915286900478812185),(281,1022614944903485122199641464857),(282,9224480039473044013205),(284,103367843486943064869093398),(285,2080827),(290,8376949638745710194891789907148835),(292,1139531116745236628),(293,103365032968236),(295,3542153209055784599556),(303,12685107244),(306,47152719087884862596014105),(307,1139513522008596634),(308,12684861484),(309,8670771446647633502252),(311,567610264020821997588389257824494290280468),(321,14020088501504192249901),(324,1067481769849749549),(327,103065612032041606598361113),(329,139104127639596),(331,10920940888539839799313),(332,15369674900),(333,1017932277471658086),(334,129757741351058),(335,3579060210199028801561),(339,1459212463857246212),(340,1459221259950268420),(341,128657491927237),(342,1135037413930401837),(346,14362927207),(347,139099160870956),(348,102815344263212),(349,1108016365586137190),(351,8043699253827991658540),(352,15369789542),(353,14430036070),(354,15772442726),(357,1157564207824863276),(358,9076847545038497530006),(359,1126003273486327852),(361,972895181216448648),(366,1108009768114151602),(368,1139536614303375424),(370,77380624540853527964008492),(372,1126035161941205139),(373,972895731106095206),(374,990910679573217442),(375,1031427680707444780),(376,881503981245039526145455136804),(377,1022438076189417574),(378,139100905013306),(381,8154420250115126222892),(384,118761551708293),(385,108312969625746),(386,968391031967105126),(388,76473782453573927482712108),(389,125355399733293),(393,9224218816401005371436),(395,1062977070777532518),(396,1004424227301081185),(397,619044377325380064257842102375),(399,2023623),(400,17180704864),(402,1441220604597608473),(406,1513262256791060496),(407,14027432032),(408,1139541012482883628),(411,3791284592382594393244929773927636009186541572),(412,9445872513898264354912),(413,106390158035981287140532256),(415,117110538805292),(420,140204712886460),(423,1711436584387452957),(424,15369674909),(425,1153060608600219836),(427,129757741613158),(429,842259451980972076),(431,12618009843415447552025),(432,1032479775680835256241600561188),(441,1139548709199716500),(444,12618144956902162473030),(445,8449455560355388473408),(448,13208440778806813835305),(449,126035128849273409461657641),(452,1053963273715228882),(464,14564368480),(465,9076870068534930620518),(467,1777760),(470,9076843043636752203878),(471,1030043493346857237728809754665),(475,9076870068534930358374),(476,348491517940618129628062214119224439545894),(477,106389051190801168848887833),(478,1878066472333713449),(479,314474552710676088487424499718),(481,37783211994024352758071325),(486,1071984267951915110),(487,6003850764736877927260806849962007),(488,15638241382),(491,14020088505352818630716),(493,14020088513050138386517),(502,121510330736736),(504,121510330343520),(507,139103053258848),(511,1657393389329055789),(512,14020088509751603503195),(513,8154442781860312612961),(514,9298154428527721807969),(517,1908838),(522,2023526),(523,267426484136016809345281081361),(524,13503584176538450182190),(526,16577650790),(531,1144036915529629793),(532,11806479210458210738201),(535,7748752016770343704972942597906520),(537,15235047526),(540,141302076940384),(541,8154023883863719518233),(544,162734633459748),(550,4685995468910628282409),(553,140203773485158),(554,140752858054758),(557,972895731106103398),(560,8560262145929385263206),(564,13134568226422339960868),(568,12013568058),(572,125908376404064),(576,17181630566),(581,3969935580539473968645171739569996274694692900),(582,129757741351014),(584,1044959371652776038),(586,17181614182),(587,1153060607123234942),(593,125908511113318),(594,77682892794671391581585510),(599,128452869835063674763231274),(601,1071984269831364710),(604,130857051668582),(605,7986798656),(607,9224444023324234522794),(609,13134604256868827963428),(611,117655730970688),(612,107598678072269438676475945),(613,9076843043636752195686),(621,17181638758),(642,139654017663150),(643,102762974726248130400165907),(647,1657454969026887784),(654,17249067104),(656,17249050720),(657,141304359002208),(722,1711436585126035516),(729,1657385142992019501),(745,17181745367),(751,141304291885153),(752,14351864145614343290884),(754,14499438098204019703812),(755,14647012050793696116740),(759,10330613578271906013204),(760,3481897),(762,3514709),(763,3547417),(773,127243944051482240049889330),(778,3449113),(780,3514649),(784,3416349),(787,3481969),(794,3547433),(795,3186987),(796,3219755),(799,3416365),(800,309516445619203629735683063820),(802,3547437),(803,3383607),(808,3219773),(816,3547457),(817,116559172567189),(819,3219781),(827,3514711),(829,3006801),(833,3449173),(837,3383639),(844,1144003375592931454),(849,1441205211435073561),(854,3514721),(858,3416421),(859,3449189),(860,3121509),(865,3449191),(870,89070240825408),(871,14020088501504527933500),(880,1540282755446382617),(882,9445872497403911209004),(905,14020088509751536091181),(917,1657381844255637549),(921,120960507658364),(931,1135033004541321240),(945,120960709206164),(977,4612095894377695051836),(986,25390246427773483714920452),(987,107599010100150317097525289),(989,14020088509750864994333),(993,7969952809928256290949),(1008,3023145),(1014,16576921702),(1016,141304223744064),(1020,141304223236155),(1022,138554102480998),(1029,1053963823134769180),(1053,1031445275444158674),(1062,3416405),(1064,3481957),(1066,31434469656948460830851080),(1069,3383655),(1071,3416445),(1075,108210298332288151586127894),(1079,963819254229499929),(1082,16980598849),(1083,9224480046622621474994),(1084,3449175),(1085,9335178530960543547549),(1087,106390158035981836828803097),(1089,4686022493257306193961),(1093,14315015690164528848900),(1099,7464194160628172134310155701698566),(1100,3579091736499086139417),(1103,1044961020786016419),(1105,1157541660923265108),(1111,102762974703728481855021076),(1113,990912329042010260),(1114,3023205),(1115,309521886338974361763350609932),(1120,1044961022799683748),(1126,9076770979996205891733),(1133,140753999012056),(1134,1022438076189417620),(1137,6936818042711980343361),(1139,17046175803),(1142,1135009365041324077),(1150,103367511432038939215175702),(1153,14020097521899197530172),(1155,1657384043480358929),(1158,37783433305408145155653652),(1159,309521886338974382105658097689),(1160,1333122121328828452),(1169,1044961022799282309),(1172,10920940890739064381445),(1173,8377244298097395597152884615864421),(1176,7221379649562506678158901750562836),(1177,141295700672576),(1182,3449129),(1185,16980598910),(1189,1711436586065633340),(1197,102763306790159455309414420),(1201,13134604257418516668452),(1202,128657491853376),(1209,2941225),(1212,1603350193733672996),(1215,583965419778733641544080756008708475133972),(1216,103367511405016791560798230),(1219,102762974726247580644352020),(1224,1153061708849979611),(1225,107598678076771388835045412),(1229,11437733491714717794329),(1235,1711436585663029308),(1237,141304156643425),(1238,17181769943),(1239,14020088509751603519580),(1242,84628386437713650757304337),(1246,459406197741830160),(1249,117661972979867),(1254,881448370804924729788666847273),(1256,107598678076773038303813667),(1257,15637200960),(1258,107602994650917282381299748),(1261,140753059381374),(1262,102762974748767778006278164),(1268,139100905013276),(1271,106389051217826065685323808),(1275,1153061708849987649),(1278,139105066909760),(1279,10920940921525389959173),(1283,1333122667326545955),(1288,1441187618913198097),(1291,126035128867282862048190484),(1301,1126035161941237907),(1302,4612140935320428830745),(1304,102763306790157805840179220),(1305,37783433323407697573650444),(1307,37783433390985883588984877),(1308,1711436585864364092),(1315,1153060609606656188),(1317,2892057),(1318,140204712763580),(1325,1022435876964696212),(1328,522474188402171945),(1330,11074142345),(1331,13134644787616005259300),(1332,2941281),(1333,1126003273486278803),(1339,990910679572963476),(1340,117112082825364),(1342,1031443076219551892),(1344,257518126052185780245493891080),(1345,1112507869512106132),(1346,127558718496931),(1359,4686036001307275001897),(1362,1112518865903722660),(1369,103367511405016791560798233),(1370,127243722645510762393255972),(1373,13134644785965663854597),(1378,125358553669749),(1379,990910679572709445),(1382,14362271808),(1384,1139539363417989184),(1386,1157541660923494484),(1395,17046626368),(1399,128657491853336),(1400,1148521271623131283),(1409,117108861214744),(1411,70126110225840184721973384),(1412,129757741859029),(1416,1139539363417530432),(1442,15200513451097743081492),(1445,117110539059357),(1446,257522055946651336867326459912)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2462741 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x35e068819f0f85 0x9c4074c2bf004d 0xadc008806707f2 0x35c05281970492) (w 0x9e400c82e5074a 0xb3c01340ed83e6 0x32434c894304e2 0x7cc1d280d701da)) (q (w 0x20a076c01904f2 0x6411d40838a8e 0x32417d808681ff 0x6840cc801105da) (w 0x1d7400a80ed032e 0xcfc041801904f2 0xc4c2cb81d2820f 0x2d2c0db809f0d32))) (q (q (w 0x3fc013833f020e 0x6413c80ed002a 0x86c180869881ff 0x21a083c2790432) (w 0x8d452d82ef0562 0xbb41f483b50a92 0x3b4041810701fe 0x5413c81970032)) (q (w 0xd42cc8312810f 0x20c08380ff010e 0x6602f83a50032 0x17ba041c02711ce) (w 0x21e0ac887f1496 0xcf41b682c91199 0x21c3ea811b0af2 0x1f741ec85df074a)))) (q (q (q (w 0x1d9405c87df0e92 0x20c5a582b9013e 0x1252041c019002a 0x8b43b183c5153e) (w 0x1f540b6849481db 0x3d43c085df01da 0x6400a87df0fba 0x35a041c0830342)) (q (w 0xfe44fe85b70aea 0x20c1f3833103e6 0x9fc07440ed8032 0x7cc1fc87df0d9a) (w 0x3b4041801907ce 0x117c1b2854881d3 0x15b407482b70432 0x2b4419889fd0b6e))) (q (q (w 0x7cc00c83e707f2 0x162c18440e98106 0x14fc1c440ed85ee 0x87a076c0ed0612) (w 0x16ec21984c109f2 0x7bc076858d10ee 0xb2c07a856d0fbe 0x20c0f980e90dca)) (q (w 0x8d403e40ed8032 0x15d407682ed0a7e 0x7cc07486e50ada 0x29da076c0830032) (w 0x1b942ba80ed044a 0x6404181f301d2 0x1e003883a8107 0x167c013857b0625))))) (q (q (q (q (w 0xf64309885f0f76 0x1f54053806c81d3 0x152c26680e90bde 0x8b43b280070fb2) (w 0xe940eb87490fba 0x34406480cf044a 0x157c00c80150172 0x19a003c0830692)) (q (w 0x1c041855f0496 0xebc2bd859e800f 0x299c35b86b50dea 0x1f7424a854b099a) (w 0x86c250803f0336 0x62c0d083030fb2 0xa841e2855f002a 0x2b4201fc0190106))) (q (q (w 0x1b62eb81e10526 0x8bc10d80d70d99 0x641b48781007e 0x1b201fc24b000e) (w 0x29e2036c0830032 0x29e2053c03f0a8e 0xfe01f80a700fa 0x2140078593075d)) (q (w 0x125446d84bb0fb2 0x9c4ed87810932 0x1d9404f819b0fba 0xdac1b2822d00da) (w 0x54003803f019e 0x20c2af85bf0032 0x9aa007c22b000f 0xaac3ea8acd1336)))) (q (q (q (w 0x22cc3b1806714ee 0x191c1d2874906ea 0xa643ec894b0dde 0x91c2c180830abe) (w 0x3c10781f30fba 0x1c12f80270032 0x12ec0d780de807f 0x83c01f819b092a)) (q (w 0x191c3c087cb0e92 0x1adc37d86350dde 0x252c37b86270dea 0x3c04182990fb2) (w 0x91c12f80270b06 0x1c0f987dd002a 0x1e00382290032 0x9a43ee80010ec9))) (q (q (w 0x248a007c24703e6 0x86c36685450952 0x3c125822f0033 0x543a480070fa6) (w 0x45c06a8b44807f 0x6bc14f87d5059a 0x3040ac840b0896 0xcc458883b10eca)) (q (w 0x15cc37285b70526 0x1b625083950aee 0x1d9406089ad00d1 0x16dc1e282931622) (w 0x1fe4034c54f0dca 0x1f6107878100da 0x141c4e885e70251 0x1bd40a786830d6e)))))) (q (q (q (q (q (w 0x133402e859f0d4e 0x1f43ee83d30b06 0xfc0a8854f0942 0x151c10d86cd0036) (w 0x9c117853b0a82 0xe5438b87cb0572 0x1f4c00787810496 0x6e00a8749000e)) (q (w 0x160c3b28af1004d 0xf4c031859f0182 0xfe2a78395099a 0x258c4c984490535) (w 0x177c01f86f50d6e 0x16741cf89ad068a 0x1e0407585f5099a 0x2ad2031c54f07a6))) (q (q (w 0xfc15186f502de 0x1f7c1aa80c30812 0x1c419a89870dc2 0x12841ca87170f96) (w 0x19dc2fa84cd0146 0x1c62a783d301d6 0x48c4bc86b9007d 0xe7c03185730816)) (q (w 0x3ac2fa80710faa 0x153c0c5878107a6 0x67c36681a102a2 0x1f4c007824b0036) (w 0xfe00a8749000e 0xaf416183790fa9 0x163c0348575160e 0x12413f840b004e)))) (q (q (q (w 0x12840c587d3038e 0x1b0c08c8879127a 0xa94061893080c7 0x1ac227833680e3) (w 0x11a4498846b099e 0x492035c54f0986 0x17940d9833b02be 0xd34122407d872a)) (q (w 0xa5c28984350c56 0x153c1ca832b02be 0x20e10881a90942 0x10ba042c7170249) (w 0x20c04280e1078e 0x1ac151807d13a2 0x18c35486d70e02 0x1c5c3e584c300e2))) (q (q (w 0x1f4c2a7818b072a 0xd1422d40638942 0x35406d87d5073e 0xe5438b87cb0272) (w 0xf3c078406b8146 0x1ac001804b0186 0xa142fb86350232 0x1acc35e864710b6)) (q (w 0x1f2c3ef8ae700c6 0x28c25087d3072a 0x1d94050806c8007 0xcc458880690766) (w 0x7841a485890526 0x3c001855f0bae 0x5442a780150e92 0xe00387d30342))))) (q (q (q (q (w 0x162426089d500d1 0x1d2400785d703c2 0x1c3e9854f002a 0x4644ff806a80c7) (w 0x18d442880630fbe 0x1a14323885b0bee 0x1f74001867f0d12 0x54436684a1007e)) (q (w 0x6c0c581a1033e 0x1f4c007824b0f02 0xe00380150e92 0x27da00dc00703d1) (w 0xfe1498aef0762 0x2941a48a4d0b6e 0x9e40cb875b10ea 0x18e02f801b0052))) (q (q (w 0x1d02034c15b02c9 0x67c021806914d6 0x9c401385950572 0x17c125801b0052) (w 0xc00a806307a6 0x243c08686588037 0x2bc43b7405f8d46 0x67c008805f04b2)) (q (w 0x97c15c824b0316 0x543a88a2d004e 0x118c56a8173158a 0x9e4003881b005a) (w 0xc003801b0f16 0x1d6c03f87408037 0x9c138800280c7 0x1c0ca81a10572)))) (q (q (q (w 0xf640b240038036 0x5643e9827915aa 0x1ae01482648037 0xeea036c28f130d) (w 0xb0c193838114d2 0xac16b82db057a 0x121a038c3950062 0x127c0d782bd0d8e)) (q (w 0x116c1c3897f09f2 0x1c436680ab0162 0xf540ac80870faa 0x2c1ca86630eca) (w 0x1f7c01b87810e92 0x2e400a81e915ce 0x15d42b9856d0006 0x16540574037800e))) (q (q (w 0x6d404b810e80fb 0x285c0d68221136a 0x36442d85f7109a 0x3bc35286b10d4e) (w 0xc9c2ad849f0776 0xb5c16d82bd0586 0x1f406980310056 0x1ac07380270faa)) (q (w 0x1f743b283d30a9a 0xe543c087cb0e2e 0x2e400a80290016 0x15d42b980030456) (w 0xae01b85d7000e 0x205432c80fd08f5 0x6c1ec8259064a 0x1f4c01880cb0ede))))))) (q (q (q (q (q (q (w 0x9c403e80268037 0x1f63e9811101a6 0x1f43b7835b0069 0x206400d87d30456) (w 0x15cc01b85d70056 0x540038003045a 0x18c03487568037 0x1d6c00583d30e82)) (q (w 0x175c00d87510e92 0xc0038015006e 0xae1e980688037 0x2c0158063031d) (w 0x6c01680290006 0xae2ce8015000e 0x6c01680290e81 0xc005802b000e))) (q (q (w 0xae003801b005a 0x7cc526803f0691 0xa40f4875b03c2 0x65c003801b005a) (w 0x2642015c02b04f2 0x2c5238403032e 0x3c37287df0006 0x543a48007005a)) (q (w 0xc6a01bc02b0036 0x1f5408d8481044a 0x100c1d9803700da 0x198c05c8a470b6e) (w 0x2c3b2815907aa 0x1f642a786e50006 0x543a4800f0406 0x1c00d802d0056)))) (q (q (q (w 0x464240400f802e 0xe542668a170d82 0xde3c0802d0e92 0x68410285770211) (w 0x1b43ea80370fb2 0x14fc29a85950fbe 0x5641ea80b90a7a 0x9c10b854d0eca)) (q (w 0xb4001800b00d6 0x1f743a480070036 0xfe00a802b001e 0x1f5401b85d30fb1) (w 0x5641ea80b900da 0xc005854d0eca 0x1d24003801b005a 0xac00a800f0fba))) (q (q (w 0x133402e83ae806f 0x26b424087d90932 0x1f7c07387d50ba6 0x1e0401f8037032e) (w 0xe5400787dd0a9a 0x1d243e587170eca 0xc00a800b0056 0xe003801b005a)) (q (w 0x1e3ad80291031 0x64c26c825b06c1 0x252c35c89928017 0x1b4a007c54b099a) (w 0x9e43b240159256 0x112c1dc401b8ef6 0x1dd2015c1af093e 0x175c2c4802b03be))))) (q (q (q (q (w 0xae001855f0ebe 0x147415a843b03a1 0x1dd40ef8053055e 0x1dbc015877900c2) (w 0x6bc00187650052 0xae00d87410ebe 0xa43b7810b023d 0xac00d87410eca)) (q (w 0xfe0148764806f 0x1d0401b84950ede 0xfc3a040378056 0x18612b8382807f) (w 0xac01f84950edd 0x13340c9805e8057 0xc01fc2570a96 0x175c3b2877900c7))) (q (q (w 0xdc3ba802b0a3a 0x6e00d87410ebe 0x26ba015c40913dd 0x217c35a87b709b2) (w 0x1a619e8304806f 0x32406880111605 0x1b612b828280d7 0x10c417e840903b9)) (q (w 0x3e40e6407d886a 0x18dc03b80bb0796 0x12b433287b503ba 0x15c15381fd02ea) (w 0x11a404485b303ca 0x128426889ff05e2 0x188412a80290326 0x24f432c86b50c7e)))) (q (q (q (w 0x81c32e86270cb6 0x1ac116889e80ff 0x20e2548299055e 0x1fec39e807f01ea) (w 0x1f7c3cb81e90006 0x1acc11983b6810b 0x8bc23484b102f6 0x21ec15082ab0ae6)) (q (w 0x6c412488dd14ee 0x1d8c1d2837300ce 0x20e424b826d07fa 0x64c25084d1007e) (w 0x6c06783511066 0x1e5c3ef81e9010a 0xd201fc003032e 0x19e29089430672))) (q (q (w 0x24c12782ff0c81 0x2844146892907fe 0x95c32c862d0daa 0x7a4033883900c2) (w 0x64c01f873d0052 0x1f7c3cb84a10006 0x1f7c04181e8807f 0xfe3ae803f1066)) (q (w 0xf5a033c3f10035 0x49c289408389a6 0x1bbc37b885b0c4e 0x220c24f84f90aa6) (w 0x2162be84d507b6 0x1692043c5210641 0xe6453e409387a6 0xcc01f4097867a)))))) (q (q (q (q (q (w 0x332019c78104f2 0x33c00d409f84a2 0x28e06d88108143 0x6a052c0070fb9) (w 0xfac00d40a787d2 0x5144e182668157 0x226401384710036 0x1d5a057c40d04fe)) (q (w 0x83c30540b18942 0x4d400d40bb8aba 0x3361a480f48193 0x13440c9805f0ea1) (w 0xc12b8ac5102a 0x9e401f802d0a3a 0xb202fc8190f16 0x9e401f805f0bae))) (q (q (w 0x1964214875080bf 0x35425280a2819f 0xfc06e849f046e 0x28e02f84a904f2) (w 0x241c50382750041 0x1974313865b127a 0x2d411b40218d46 0x8401ec03d0146)) (q (w 0x27405485fd0c76 0x9c42d089a70a56 0x20c1a78a390c7e 0x135442f85a50792) (w 0x195c32387e3005a 0x1e2c06787510d46 0x69c15d402184ae 0x9dc0798169112e)))) (q (q (q (w 0x10ac2798275003e 0x14344838a071252 0x8428f803d0a2a 0x217c2d283c91472) (w 0x1f8c016816109aa 0x185432b86470e4a 0x1974313865b127a 0x157c06787510d46)) (q (w 0x1e2c02f8279007e 0x2b54016401f84ae 0x7e0018279003e 0x9e400f88a30059) (w 0x86130801a803f 0xb627a84fb044d 0xfa01ec30d0559 0x137c25f405f8a46))) (q (q (w 0x27600f87d28107 0x68a041c58b0105 0x61c0ec40a38582 0x2d625085b28153) (w 0x772067c4a10e55 0x153404f40d18522 0xae1c7802a813f 0xa6a000c0290001)) (q (w 0x9641e140d5873e 0x1ce53b807281af 0x20206cc54f04dd 0xa4403e40818aba) (w 0x1762a6805c80fb 0xfa06ec595007d 0x114c01f40df8bae 0x39e28e803e81c3))))) (q (q (q (q (w 0xfa074c5cd007d 0x175401f40eb8b9e 0x3b62df8504807f 0x6a077c5bf084d) (w 0x40400d40f18206 0x3d61fd801a81e7 0x6a062c0c50035 0xff400d40f984da)) (q (w 0x32e065801a81fb 0x6a07fc3f70035 0x4bc00d410182d6 0x6e099801a8207) (w 0x1012069c11101a5 0x156c09f41078222 0x21444e9848a8213 0x43625084150be2))) (q (q (w 0x24cc0ed410f8d22 0x1f52088c54d1206 0x45e15e82c31566 0x82407684b1016d) (w 0x10541d683a30922 0x45a05bc2c107a2 0x2dc076c2c310de 0x1a2c02889330aae)) (q (w 0x259208bc7490dde 0x59c52383530156 0x1f62055c01713d2 0x236c3c0811f8372) (w 0xe9c00181971266 0x2a9428782d88243 0x7040e2818b0092 0xc7c0d2862b0da6)))) (q (q (q (w 0x6f43ec84a911b6 0x13e41d38749035e 0x48e24f80030242 0x48c29083bf0fb9) (w 0x1d2400187cb0e2e 0x90a090c7810242 0xba407880a98152 0xd0c4b24123842e)) (q (w 0x85427284df043a 0xdec11680cb053a 0x49e10b80030246 0x34c05680a905d1) (w 0x1c610b834b00e2 0xd140e0897f0c65 0x1c4117837b0316 0x49c1ea81590182))) (q (q (w 0x5c3ec82170952 0x6bc0de87dd0f66 0x1e0424f808504fe 0x5743ea811b073e) (w 0xe5400187cb0e2e 0x4842a984f90e92 0x1f7413f82f480e3 0x1f2c38b8781010a)) (q (w 0x1c603881210006 0x2163a488990241 0x3e4042840701d5 0x1c40cb89430fe2) (w 0x72c27a84ae810b 0x1e02002c005008a 0x160c17e8a37093e 0x15341e9839506aa)))))))) (q (q (q (q (q (q (q (w 0x135404986f50d06 0x23f2022c7d5066a 0x14015840901ca 0x141c1aa80c3008a) (w 0x1a0c35685831462 0x1bdc37c813b0d16 0x24c00086ef0dea 0x1f742a684d507a6)) (q (w 0xe540018717010a 0x131c12387490242 0x47a002c7d5066a 0xae3c080030ba6) (w 0x13ec13e81af0075 0x1a0c31385070a1a 0x1bd437b813b0c6a 0xf4c04980010df6))) (q (q (w 0x1fc43ee854d09aa 0x143c0849f0056 0xc3e58717048e 0x1c43a48121072a) (w 0x9ec31a803a800b 0x127c08286fb04fa 0xccc10e403b835e 0x2e4065895b0d9a)) (q (w 0x85c06e812306f6 0x1c5c283803b0f66 0x1f641e983950f96 0x1432022c54d14c2) (w 0x18d431381c1031a 0x1a14323868b10b6 0x6bc24f867f0d12 0x2a612d8000810b)))) (q (q (q (w 0x1c5c25d80850089 0x48405484d50f96 0xc00281970e92 0x11603887f10fba) (w 0xb5c117809b14c9 0x1ecc2ba821705a2 0x12a405c803b0542 0x1f644c3850706aa)) (q (w 0x131c19a8a61010a 0xf4c02287d5056a 0x1fc43ee854d09aa 0x4841ca87cb0e2e) (w 0xc00280710e92 0x186408488668077 0x18cc323868b10b6 0x62022c1af0c56))) (q (q (w 0x261a00cc22f0402 0x13541e980b9010a 0x2ac3ee80190a9a 0x1140e0818b02ee) (w 0x131c11881af01b6 0x127c01d802b0faa 0xe5400187cb0e2e 0x1600287490242)) (q (w 0xae06580c50d99 0x8fa002c0050f01 0xf6c3d9857b01e2 0x1fc201dc4d5013e) (w 0x1f740558045815e 0x1054001834b0076 0x14160821b0012 0x217c0f687490faa))))) (q (q (q (q (w 0xd7c34a868d0bee 0x1425187d5066a 0xd5a01dc0130e92 0x4040378315061e) (w 0xf1407881030036 0x240c2cf87b304b6 0x135408b857d01f6 0x24cc29087dd0a9a)) (q (w 0x132c15e803b00a2 0x2418583d10582 0x2600284150006 0x6e369868b01d9) (w 0x3b44e684490995 0x18ac316868b0d6a 0x43201dc54f0f02 0x1be05a869109e6))) (q (q (w 0x2c1c038c01b01da 0x155c01d81c70092 0xd2c2ba89330ae6 0x62c3a48005082a) (w 0x12842a7800309a2 0x1419087810fb2 0x18b41de803a810b 0xee3c084a109a2)) (q (w 0x2b344c0801b00dd 0x2c1c15e82c30faa 0x102c2a7834b0aea 0x62c00187d909a2) (w 0x1c200dc0050e92 0xc268854f000a 0x22d405a406f8e92 0xf3422484f3139a)))) (q (q (q (w 0x12842a7806f0996 0x102c01d8089034e 0x1420a818b09a2 0x2b343c087490006) (w 0x1d4024801b0902 0x64404489ff038e 0x102c04283950076 0x1f2c1bd87d90942)) (q (w 0x62c3a48005082a 0x88c00480030f02 0x6e566806e8013 0x5dc20580d50922) (w 0xc3c080050fb2 0x15142a382190032 0xab2004c009045e 0x4c25880d30156))) (q (q (w 0x136c16384910746 0xb041e884150006 0xab2009c031061a 0x2dc1d187f10962) (w 0xb041e884150006 0x1f7402285208033 0x1a3442688af0a9a 0x2b341c880db1302)) (q (w 0x6415e82c30faa 0xa8418680310026 0xf44160831700f6 0x1420a87490696) (w 0x6a009c0090172 0x60a00dc0050586 0x18b401580890866 0x1c5c1ca805d0152)))))) (q (q (q (q (q (w 0xc625084d10f96 0x13cc04487e10169 0xee1d683a3034e 0xc41d380c71265) (w 0x102c01d84330056 0xc20a87490f02 0xa140324045800a 0x1fc4503839502b2)) (q (w 0x1f742fb86350a42 0x273401580450d7a 0x6c01d84490866 0x153c05c84150f96) (w 0xc268840b0942 0xae00287490f02 0xec01881e30fb9 0x1420a87490006))) (q (q (w 0xc8400d87d90012 0x1f640bb840b0056 0x1400187810026 0x26004822d0012) (w 0x98c009c5b10e65 0x91c1a580010fba 0xea000c7490012 0x15f400d800f0892)) (q (w 0x24cc3ee878102ee 0xc2058001010e 0x241238005082a 0x2343c040018fb2) (w 0xc3e587171266 0x2ec2278080801f 0x222a00dc3350a9e 0x274451982f10bc2)))) (q (q (q (w 0x1e0425081931576 0xe541e9814f0a0e 0x1d243e58717001e 0x4ec2c184d1048e) (w 0x1a0c37d86450fba 0x1be435686f50d6e 0x153c00180210286 0x2400089e90fb2)) (q (w 0x1bd4346801a8003 0x1f54049805d121a 0x136c2408321071a 0x27a409d87dd0b06) (w 0x91c3a487cb0e2e 0x128400184d10012 0x1f6400280010f02 0x36430985ee801f))) (q (q (w 0xc841c687d507aa 0xc26884db0902 0x1400087810942 0x1d2400780c10fb2) (w 0x135408b81108003 0xc02885210fba 0x241238005082a 0xb1c0c1400f8002)) (q (w 0x8a43ea807b053e 0x98c00984550902 0xc1a580a90fba 0xf4400484150e92) (w 0x3c00280010582 0xcd44de837c8027 0x1f5413d827d01b6 0xe540028481159a))))) (q (q (q (q (w 0x53c377868b0276 0x24c3a486f90d5a 0x1f74007824709aa 0xc004801313d2) (w 0x6429280ec8037 0x1ec150830d06aa 0x41e88229062e 0x15343a48395000a)) (q (w 0x1a0c377868b07a6 0x1f7426a80930dea 0x91c001801313d2 0x600d800f0012) (w 0x162a489c3047d 0xdd4541843911b5 0x259422b88c1045a 0x12a415783a5065e))) (q (q (w 0x26000809d03e2 0x8b44b2845708ed 0xad4109809707da 0xe940f8800905a2) (w 0x12a4000809d055e 0x116411a8a5a8013 0xabc29b853d0a8a 0x3e000809d074a)) (q (w 0xdc41d98311020d 0x2c24460822d06ea 0xabc2548009001e 0x404e83a505c2) (w 0x40ef809c8013 0x216c07b400f8fe2 0x1254488862b01d2 0x3c3ec81770027)))) (q (q (q (w 0x65c000809d0006 0x3e3c089430fe2 0x5dc08c89731221 0x404e84950066) (w 0x663ec8003001e 0x113405a85190029 0x1f5408d833d0f02 0x404e83a50006)) (q (w 0x5c4226401589f2 0x3c00a878109a2 0x6429087d90006 0x44c08a8064802b) (w 0x7940f38a0704ba 0x17dc32286350d4a 0x19440e486950d16 0x49410b81ff0472))) (q (q (w 0x105c3d982f5137a 0x36c13f8287050a 0x1f2c38b840d0726 0x924077401b8b3a) (w 0x1a402382eb0292 0x128400d87d5067a 0xe9400a878102ee 0x1d240078001013a)) (q (w 0x148400187d909a2 0xe94170400f8032 0x3e000809d001e 0x5600083a50139) (w 0x11a41e280a1158d 0x18b435a80370256 0x1f640bb854b038e 0x54000809d08f2))))))) (q (q (q (q (q (q (w 0xc00787dd09aa 0x284039822e8033 0x167c123825b078a 0x1ecc37b82171296) (w 0x15f4046854b01c6 0x11e449987d902ee 0x64026804b092a 0x404e87cb0e2e)) (q (w 0x1f7426a8749002a 0xd7a00cc003001e 0xaac19980e1021e 0x54459836f06ea) (w 0x1f742a584d50e92 0x12544d580030326 0x27403c87d5001e 0x4ac309401b8002))) (q (q (w 0x6c05c80a10bde 0xbcc3ea803b057a 0x5400787dd00f2 0x102c00c87490006) (w 0x259200ac001013a 0x1bd41a780f5014e 0x13cc25c81f7058a 0x1b54044850d034e)) (q (w 0x541e280370c5a 0x1354000809d0816 0x3c3ee854b0032 0x14a00ac0030326) (w 0x5400cc7d90216 0x6200ac001013a 0x404e80150942 0xa6400480a0802b)))) (q (q (q (w 0x600a8001013a 0x43ec854b14c1 0xc00787dd002a 0x65c1df84148003) (w 0x1f743e587170002 0x1e043a48003001e 0x26014801e8003 0x272007c4b10511)) (q (w 0x65200ac029017e 0x543ab40198142 0x19c1d080728037 0x72411e401f832a) (w 0xae32c863f03ca 0x8bc0c5801f0852 0x9c4013802101ba 0x6c00c825709aa))) (q (q (w 0x6613c80030eae 0x20c407c80fd0199 0x3a200cc1950032 0x276c24c814109e6) (w 0x65c418834f0742 0x1974313865910be 0x82c12a8157051a 0x9c401380dd032a)) (q (w 0x9e400c80030eae 0x39c1a788308037 0x196442f801b01be 0x9543ab8157051a) (w 0x1f64001801904f2 0x7040d5801c8033 0x23c146401b838e 0x1bec045401f8cc2))))) (q (q (q (q (w 0x95c0c9801f0d7a 0xc607c85b8803f 0xc201bc4a10031 0xee4a1805f01fe) (w 0x7a022c1bb0eb5 0x64014801f8162 0x7e00f8018808f 0x160c0be823d004d)) (q (w 0xbc45b80110af6 0x32411780550616 0x6426c854b0326 0xa32008c01504ae) (w 0x374008814d0056 0x64c13880270042 0x19c12b801909b2 0x27400f80150142))) (q (q (w 0x460008003008e 0x1af431a84410ff9 0x2841ba82a108d2 0xe844ed803709a2) (w 0x44003806701ce 0xc0c980010076 0x1062003c0330032 0x16c0fc832d0cf6)) (q (w 0x15c0f282f10992 0x1bec37a86450d6e 0x47436a85b300da 0x64c2a783dd0016) (w 0xc26884a104aa 0x6404e8029008a 0x4a003c001000e 0xd40cb819301ba)))) (q (q (q (w 0x400380190006 0x3a003c03301ce 0x7aa005c5b7148e 0x71c32281fb003a) (w 0x1bec0a983290112 0x51c06b811d0c5a 0x95c1e9806100da 0x64c26884a10a9e)) (q (w 0x2740198003014a 0x3e00c80070002 0x7ac236802301a1 0x62432c863f0d6a) (w 0x168420086cf0a4e 0x13640c9854b0e26 0x6c0f5401184ae 0xca4322863504ee))) (q (q (w 0x12840a580d70df6 0x64c26c82570022 0x1c0c3a5854b0006 0x1c00c800f0696) (w 0x3e3a1875b0002 0x400380630031 0xc6401f4011801e 0x1cc07980b308c2)) (q (w 0x2d447181a709e6 0x1adc31a86d70112 0x102c06e80150d7a 0x64c35e86351222) (w 0x33a009c3a5032e 0x1f419386ab0c4e 0x2a04024804b05a6 0x12ac411839301b6)))))) (q (q (q (q (q (w 0xdc41e2880b067a 0x12841d282a106ea 0x4c117401b8326 0x1984351824711da) (w 0x5400d84690d7a 0x1344050802902c2 0x6400181930942 0x3c3ee8007014a)) (q (w 0x1fc00140138022 0x1f7439c87f70026 0x3c00380190022 0x65c074400f8066) (w 0x37c07c89430016 0xc2005c00f0006 0x732008c0fd01be 0x17e431c807704e6))) (q (q (w 0x1640ba804f0bf6 0x22428681f9095a 0x189c02b81e503d6 0x197401c863f127a) (w 0xa3442a86590cb6 0x128412a815b0326 0x2c003801909a2 0x42005c0010006)) (q (w 0x4014809d1286 0x1fc14884688023 0x2d3432c80390d6a 0x13440088255040e) (w 0x6425080030326 0x40038161001e 0x3aa003c0330016 0x3841db400b8762)))) (q (q (q (w 0x2007c7ed058a 0x1e003801184f2 0x12a4003401388c6 0x662728006802b) (w 0x1a009c0130551 0x11dc003401b833a 0x7e26f8006803b 0x1a011c747000d)) (q (w 0x128c003402980a6 0xbe24680068057 0x1a018c099000d 0xa6400340358582) (w 0xe60518006806f 0x1a01dc10b000d 0x76c003403f950a 0x1e0418006808b))) (q (q (w 0x242014c03b0051 0x6600b8019003e 0x102c16184cb005d 0x4a00fc41d006a) (w 0xf400e4013804a 0x12cc00f801b01c2 0x6e20580350056 0x3840078181000d)) (q (w 0x8406e8004800f 0x6c138802708e2 0xd401c80010022 0x160148003082a) (w 0x3e190801101cd 0x1bec33082070001 0x2741ee8003012a 0x3c01480a5000a))))) (q (q (q (w 0x86416e80ea800b 0x1054003800d006a 0x4406f80310002 0x3e002840b002e) (w 0x28ac00780390085 0x37c0188007001a 0x1400b80010022 0x1601a840b082a)) (q (w 0xdc00a803f00d5 0x4c4ee40078002 0x58c01686670f46 0xca42a6828d026e) (w 0xffc286800509f6 0x1c0c3a58743093e 0x1bd434186fb0cc2 0x135404986f70c4e))) (q (q (w 0x2404e800304ae 0x360028001000e 0x4c4020800b0031 0x37c1388027042e) (w 0x40088197002e 0xcc24f80bc8017 0x13542a683d3001a 0x2400580a50046)) (w 0xc0008007013a 0x39c0224001800a 0x88001032e 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.H4 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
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
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2599 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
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
  intro h24 h27 h31 h56 h64 h90 h92 h100 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u91 := (R u27 Z1341 27)
  have u28 := (R u92 Z1394 92)
  have u96 := (R u124 (R u92 (R u90 Z1433 90) 92) 124)
  have u84 := (R u124 (R u92 (R u90 Z1435 90) 92) 124)
  have u76 := (R u124 (R u92 (R u90 Z1436 90) 92) 124)
  have u95 := (R u31 Z1553 31)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u90 Z2976 90) 121) 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2462741 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4115,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u71 Z1161 71),Z2376,Z3380⟩,⟨(R u71 Z327 71),(R u31 Z1568 31),Z2615,Z3708⟩,⟨Z628,(R u37 Z1911 37),Z2843,Z3883⟩,⟨(R u65 Z849 65),Z2217,(R u57 Z3111 57),(R (R Z3984 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4142,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u92 (R u90 Z1315 90) 92),Z2418,Z3452⟩,⟨(R u71 Z370 71),Z1712,(R u56 Z2660 56),Z3756⟩,⟨Z679,(R u101 (R u71 Z1997 71) 101),(R u57 Z2919 57),Z3919⟩,⟨(R u90 Z908 90),(R u100 Z2260 100),(R Z3180 u64 64),Z4006⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R Z1497 u95 95),Z2484,Z3530⟩,⟨Z453,(R Z1788 u36 36),Z2753,Z3786⟩,⟨(R u71 Z733 71),(R u121 Z2100 121),(R u121 Z2941 121),(R Z3939 u76 76)⟩,⟨(R (R Z992 u24 24) u28 28),(R u101 Z2322 101),(R u31 Z3226 31),Z4058⟩⟩,⟨⟨Z284,(R u90 Z1532 90),Z2537,Z3619⟩,⟨(R (R Z543 u76 76) u91 91),(R u37 Z1876 37),Z2786,Z3835⟩,⟨Z777,Z2144,(R u124 (R u121 Z3027 121) 124),Z3961⟩,⟨(R Z1074 u69 69),Z2356,Z3317,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4128,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u71 Z1174 71),Z2383,Z3386⟩,⟨Z334,(R u31 Z1577 31),Z2621,Z3715⟩,⟨Z641,(R u101 Z1934 101),(R u56 Z2871 56),Z3898⟩,⟨Z859,Z2221,(R u121 Z3132 121),(R Z3989 u84 84)⟩⟩,⟨⟨⟨Z61,Z4148,Z61,Z61⟩,(R u92 (R u90 Z1325 90) 92),Z2435,Z3488⟩,⟨Z410,(R Z1735 u36 36),(R u124 (R u100 Z2687 100) 124),Z3760⟩,⟨Z689,(R u56 Z2025 56),(R u57 Z2924 57),Z3923⟩,⟨(R u27 Z919 27),(R u37 Z2278 37),(R Z3184 u64 64),Z4010⟩⟩,⟨⟨Z141,Z1502,Z2488,Z3574⟩,⟨(R u90 Z476 90),(R u100 Z1847 100),Z2760,Z3792⟩,⟨(R u71 Z749 71),Z2112,(R (R u121 Z2945 121) u122 122),(R (R Z3945 u76 76) u96 96)⟩,⟨Z1023,Z2332,Z3245,Z4064⟩⟩,⟨⟨Z291,(R u90 Z1543 90),Z2564,Z3635⟩,⟨Z550,(R u37 (R Z1888 u5 5) 37),Z2798,Z3861⟩,⟨Z788,Z2154,(R u121 Z3039 121),Z3967⟩,⟨(R Z1100 u24 24),Z2362,Z3322,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4132,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u57 (R u27 Z1250 27) 57),Z2392,Z3432⟩,⟨(R u7 Z341 7),(R u37 (R u1 Z1666 1) 37),Z2642,Z3721⟩,⟨Z652,(R u101 Z1939 101),(R (R u56 (R Z2883 u24 24) 56) u64 64),Z3902⟩,⟨Z876,Z2227,(R u121 Z3142 121),(R Z3993 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4156,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u31 (R u27 Z1358 27) 31),(R Z2458 u64 64),Z3512⟩,⟨(R u65 Z422 65),(R u100 Z1753 100),(R u101 Z2729 101),Z3764⟩,⟨Z702,(R Z2061 u120 120),(R u57 Z2928 57),Z3927⟩,⟨(R u27 Z935 27),(R u101 Z2304 101),Z3200,Z4016⟩⟩,⟨⟨(R Z164 u36 36),Z1509,(R u57 Z2499 57),Z3599⟩,⟨(R u90 Z486 90),(R u100 Z1865 100),(R u56 Z2766 56),Z3824⟩,⟨Z764,Z2135,Z2999,(R Z3951 u76 76)⟩,⟨Z1051,Z2340,(R Z3261 u95 95),(R Z4069 u96 96)⟩⟩,⟨⟨(R u7 Z303 7),(R u31 (R u27 Z1554 27) 31),Z2586,Z3661⟩,⟨(R Z570 u28 28),(R u101 Z1892 101),(R Z2803 u120 120),Z3874⟩,⟨Z811,(R Z2167 u122 122),(R u124 (R u92 Z3088 92) 124),Z3972⟩,⟨Z1123,Z2368,Z3335,Z4092⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4138,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u121 (R u90 Z1270 90) 121),Z2408,Z3437⟩,⟨(R u71 Z366 71),(R u101 (R u65 Z1692 65) 101),Z2647,Z3739⟩,⟨Z671,(R u37 (R u7 Z1971 7) 37),(R u57 Z2915 57),(R Z3910 u96 96)⟩,⟨(R u90 Z895 90),(R u100 Z2251 100),(R u121 Z3150 121),Z4001⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4167,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1447,Z2475,Z3519⟩,⟨Z440,Z1758,(R u101 Z2738 101),Z3780⟩,⟨(R u7 Z714 7),(R u57 Z2074 57),(R u121 Z2937 121),Z3935⟩,⟨Z973,(R u101 Z2313 101),(R Z3207 u122 122),Z4054⟩⟩,⟨⟨Z264,Z1516,(R u121 Z2523 121),Z3615⟩,⟨(R u27 Z499 27),(R u100 Z1869 100),Z2771,Z3829⟩,⟨Z771,Z2140,(R u57 Z3013 57),(R Z3955 u76 76)⟩,⟨Z1060,Z2345,Z3293,(R Z4073 u96 96)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u31 (R u27 Z1560 27) 31),(R Z2592 u122 122),Z3670⟩,⟨Z602,(R u101 (R Z1904 u69 69) 101),(R u56 Z2811 56),Z3878⟩,⟨Z833,Z2191,(R u124 (R Z3099 u122 122) 124),Z3978⟩,⟨(R u7 Z1145 7),Z2372,Z3351,Z4100⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4116,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u71 Z1165 71),Z2377,Z3382⟩,⟨(R u71 Z328 71),(R u31 Z1569 31),Z2616,Z3710⟩,⟨Z631,(R u37 Z1912 37),(R Z2855 u120 120),(R Z3895 u76 76)⟩,⟨(R u65 Z851 65),Z2218,(R u57 Z3112 57),(R Z3985 u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4145,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u92 (R u90 Z1316 90) 92),Z2420,Z3458⟩,⟨Z387,Z1729,(R u124 Z2675 124),Z3757⟩,⟨Z680,(R u101 (R u71 Z1999 71) 101),(R u57 Z2920 57),Z3920⟩,⟨(R u90 Z910 90),(R u124 Z2261 124),(R Z3181 u64 64),Z4007⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1498,Z2485,Z3531⟩,⟨Z455,(R u100 Z1799 100),(R u56 Z2754 56),Z3787⟩,⟨(R u71 Z736 71),(R u121 Z2102 121),(R u121 Z2942 121),(R (R Z3940 u76 76) u84 84)⟩,⟨(R Z994 u28 28),Z2325,(R u31 Z3231 31),Z4059⟩⟩,⟨⟨Z285,(R u90 Z1533 90),Z2541,Z3620⟩,⟨(R (R Z544 u76 76) u91 91),(R u37 Z1879 37),Z2788,Z3837⟩,⟨Z778,Z2148,(R u124 (R u121 Z3028 121) 124),Z3964⟩,⟨Z1076,Z2358,Z3318,Z4085⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4129,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R (R Z1233 u84 84) u96 96) u120 120),Z2385,Z3388⟩,⟨(R u7 Z335 7),(R u31 Z1609 31),Z2626,Z3716⟩,⟨Z644,(R u101 Z1936 101),(R (R u56 Z2880 56) u64 64),(R Z3899 u84 84)⟩,⟨Z864,Z2222,(R u121 Z3136 121),(R Z3990 u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4151,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u92 (R u90 Z1326 90) 92),Z2446,Z3508⟩,⟨(R u65 Z415 65),(R u100 Z1749 100),Z2700,Z3761⟩,⟨Z696,(R u56 Z2031 56),(R u57 Z2925 57),Z3924⟩,⟨(R u27 Z922 27),(R u37 Z2287 37),Z3187,Z4011⟩⟩,⟨⟨Z155,Z1503,(R u57 Z2490 57),Z3577⟩,⟨(R u90 Z483 90),(R u100 Z1848 100),Z2762,Z3806⟩,⟨(R Z754 u95 95),Z2117,(R u57 Z2951 57),(R Z3946 u76 76)⟩,⟨Z1032,Z2333,Z3258,(R Z4065 u96 96)⟩⟩,⟨⟨Z292,(R u90 Z1544 90),Z2565,Z3644⟩,⟨Z564,(R u101 Z1889 101),Z2799,Z3866⟩,⟨Z799,Z2156,(R u124 Z3083 124),Z3969⟩,⟨(R Z1102 u24 24),Z2365,Z3327,Z4089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4133,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u57 (R u27 Z1251 27) 57),Z2394,Z3433⟩,⟨(R u7 Z343 7),(R u37 (R u1 Z1672 1) 37),Z2643,Z3722⟩,⟨Z664,(R u101 Z1940 101),(R (R u56 (R Z2884 u24 24) 56) u64 64),Z3907⟩,⟨Z877,Z2230,(R u121 Z3143 121),(R Z3994 u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4157,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u31 (R u27 Z1359 27) 31),(R Z2460 u64 64),Z3514⟩,⟨(R u65 Z424 65),(R u100 Z1754 100),(R u101 Z2732 101),Z3775⟩,⟨Z703,Z2064,(R u57 Z2929 57),Z3928⟩,⟨Z956,(R u101 Z2307 101),Z3204,(R Z4050 u96 96)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z1510,(R u57 Z2503 57),Z3608⟩,⟨(R Z488 u76 76),(R u100 Z1866 100),(R u56 Z2767 56),Z3826⟩,⟨Z768,Z2136,(R u57 Z3010 57),(R Z3952 u76 76)⟩,⟨Z1054,Z2341,(R Z3262 u95 95),(R Z4070 u96 96)⟩⟩,⟨⟨(R u7 Z306 7),(R u31 Z1556 31),(R Z2588 u122 122),Z3663⟩,⟨(R Z571 u28 28),(R u101 Z1898 101),Z2806,Z3875⟩,⟨(R u1 Z814 1),(R Z2168 u122 122),(R u124 (R u92 Z3096 92) 124),Z3973⟩,⟨Z1124,Z2369,Z3336,Z4093⟩⟩⟩,⟨⟨⟨⟨Z35,Z4139,Z35,Z35⟩,(R u121 (R u90 Z1271 90) 121),Z2409,Z3439⟩,⟨(R u71 Z367 71),(R u101 (R u65 Z1698 65) 101),(R u56 Z2648 56),Z3750⟩,⟨Z674,(R u37 (R u7 Z1973 7) 37),(R u57 Z2916 57),Z3912⟩,⟨Z897,(R u124 Z2252 124),Z3155,(R Z4002 u96 96)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R Z1494 u95 95),Z2480,Z3524⟩,⟨Z441,Z1763,(R u101 Z2742 101),Z3782⟩,⟨(R u7 Z720 7),(R u57 Z2080 57),(R u121 Z2938 121),Z3936⟩,⟨Z980,(R u101 Z2316 101),(R Z3209 u122 122),Z4055⟩⟩,⟨⟨(R Z269 u5 5),Z1520,(R u121 Z2525 121),Z3616⟩,⟨(R u27 Z503 27),(R u100 Z1870 100),Z2772,Z3830⟩,⟨Z774,Z2141,(R u57 (R u27 Z3014 27) 57),(R Z3958 u76 76)⟩,⟨Z1064,Z2346,(R u124 Z3296 124),(R Z4074 u96 96)⟩⟩,⟨⟨(R u71 Z319 71),(R u31 (R u27 Z1564 27) 31),(R Z2593 u122 122),Z3689⟩,⟨Z605,Z1905,(R u56 Z2813 56),Z3879⟩,⟨(R u65 Z840 65),Z2193,Z3105,Z3979⟩,⟨(R u31 (R u7 Z1146 7) 31),Z2373,Z3352,Z4101⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4118,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u71 Z1167 71),Z2379,Z3384⟩,⟨(R u71 Z330 71),(R u31 (R u27 Z1571 27) 31),Z2618,Z3712⟩,⟨Z635,(R u101 Z1932 101),(R Z2856 u120 120),(R Z3896 u76 76)⟩,⟨(R u65 Z853 65),Z2219,(R u57 Z3116 57),(R Z3986 u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4146,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u92 (R u90 Z1317 90) 92),Z2430,Z3469⟩,⟨(R u1 Z389 1),Z1732,(R u100 Z2676 100),Z3758⟩,⟨Z683,(R u101 (R u71 Z2000 71) 101),(R u57 Z2921 57),Z3921⟩,⟨(R Z913 u84 84),(R u124 (R u100 Z2263 100) 124),(R Z3182 u64 64),Z4008⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R Z1499 u95 95),Z2486,Z3534⟩,⟨(R u90 Z472 90),Z1817,(R u56 Z2755 56),Z3789⟩,⟨(R u71 Z742 71),(R u121 Z2106 121),(R u121 Z2943 121),(R Z3941 u76 76)⟩,⟨(R (R Z995 u24 24) u28 28),Z2329,(R Z3232 u64 64),Z4060⟩⟩,⟨⟨Z287,Z1534,Z2562,Z3632⟩,⟨Z547,(R u37 Z1880 37),Z2796,Z3841⟩,⟨Z780,Z2150,(R u121 Z3036 121),(R Z3965 u96 96)⟩,⟨(R Z1098 u24 24),Z2359,Z3319,Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4130,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1235,Z2388,Z3390⟩,⟨(R u7 Z338 7),(R (R (R Z1632 u24 24) u28 28) u64 64),Z2632,Z3718⟩,⟨(R Z647 u69 69),(R u101 Z1937 101),(R (R u56 (R Z2881 u24 24) 56) u64 64),(R Z3900 u84 84)⟩,⟨Z865,Z2223,(R u121 Z3137 121),(R Z3991 u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4152,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u92 (R u90 Z1328 90) 92),Z2453,Z3509⟩,⟨(R u65 Z418 65),(R u100 Z1750 100),(R u37 Z2716 37),Z3762⟩,⟨Z699,(R Z2033 u36 36),(R u57 Z2926 57),Z3925⟩,⟨Z924,(R u37 Z2291 37),Z3192,Z4012⟩⟩,⟨⟨Z158,Z1504,(R u57 Z2493 57),Z3578⟩,⟨Z484,(R u100 Z1852 100),(R u56 Z2764 56),Z3818⟩,⟨Z758,Z2122,(R u57 Z2952 57),(R Z3947 u76 76)⟩,⟨(R Z1049 u5 5),Z2335,(R Z3259 u95 95),(R Z4066 u96 96)⟩⟩,⟨⟨Z293,(R u90 Z1545 90),Z2566,Z3645⟩,⟨(R Z567 u28 28),(R u101 Z1890 101),(R Z2800 u120 120),Z3868⟩,⟨(R (R Z805 u76 76) u96 96),(R Z2164 u122 122),(R u124 (R u92 Z3085 92) 124),Z3970⟩,⟨Z1108,Z2366,Z3328,Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4134,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u57 Z1253 57),Z2406,Z3434⟩,⟨(R u71 Z362 71),(R u37 (R u1 Z1677 1) 37),Z2644,Z3724⟩,⟨Z666,(R u101 Z1941 101),(R (R u56 (R Z2885 u24 24) 56) u64 64),Z3908⟩,⟨Z880,Z2236,(R u121 Z3144 121),(R Z3997 u84 84)⟩⟩,⟨⟨⟨Z87,Z4160,Z87,Z87⟩,(R u31 (R u27 Z1360 27) 31),(R Z2461 u64 64),Z3515⟩,⟨(R u65 Z431 65),Z1755,(R u101 Z2734 101),Z3776⟩,⟨Z704,(R u57 Z2067 57),(R u121 Z2935 121),Z3929⟩,⟨(R (R Z964 u84 84) u91 91),(R u101 Z2310 101),(R Z3205 u122 122),Z4051⟩⟩,⟨⟨Z247,Z1514,(R u121 Z2516 121),Z3613⟩,⟨Z493,(R u100 Z1867 100),(R u56 Z2768 56),Z3827⟩,⟨Z769,Z2138,(R u57 Z3011 57),(R Z3953 u76 76)⟩,⟨Z1056,Z2342,(R Z3263 u95 95),(R Z4071 u96 96)⟩⟩,⟨⟨(R u7 Z315 7),(R u31 (R u27 Z1558 27) 31),(R Z2589 u122 122),Z3665⟩,⟨(R Z572 u28 28),(R u101 Z1899 101),(R u56 Z2807 56),Z3876⟩,⟨(R u1 Z823 1),(R Z2169 u122 122),(R u124 (R u92 Z3097 92) 124),Z3974⟩,⟨Z1127,Z2370,Z3337,Z4094⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4140,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u121 Z1279 121),Z2411,Z3443⟩,⟨(R u71 Z368 71),(R u101 (R u65 Z1703 65) 101),Z2651,Z3752⟩,⟨Z675,(R u37 (R u7 Z1974 7) 37),(R u57 Z2917 57),Z3913⟩,⟨(R u90 Z899 90),(R u124 Z2255 124),Z3158,Z4003⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R Z1495 u95 95),Z2482,Z3527⟩,⟨Z444,Z1765,(R u101 Z2745 101),Z3783⟩,⟨(R u7 Z723 7),(R u121 Z2093 121),(R u121 Z2939 121),Z3937⟩,⟨Z986,(R u101 Z2317 101),(R Z3210 u122 122),Z4056⟩⟩,⟨⟨(R Z270 u5 5),(R Z1523 u26 26),(R u121 Z2529 121),Z3617⟩,⟨(R u27 Z512 27),(R u37 Z1873 37),Z2773,Z3832⟩,⟨Z775,Z2142,(R u57 (R u27 Z3015 27) 57),(R Z3959 u76 76)⟩,⟨Z1067,Z2348,(R u124 Z3302 124),(R Z4077 u96 96)⟩⟩,⟨⟨(R u71 Z320 71),(R u31 (R u27 Z1565 27) 31),Z2594,Z3691⟩,⟨Z609,(R u37 Z1906 37),(R u56 Z2815 56),Z3880⟩,⟨(R u65 Z843 65),Z2194,(R u57 Z3106 57),(R Z3980 u84 84)⟩,⟨(R u7 Z1148 7),Z2374,Z3372,Z4102⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4120,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u71 Z1171 71),Z2382,Z3385⟩,⟨(R u71 (R Z333 u69 69) 71),(R u31 (R u27 Z1572 27) 31),Z2619,Z3713⟩,⟨Z637,(R u101 Z1933 101),(R u56 Z2862 56),Z3897⟩,⟨(R u65 Z856 65),Z2220,(R u57 Z3117 57),(R Z3988 u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4147,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u90 Z1322 90),Z2432,Z3477⟩,⟨(R u1 Z398 1),(R Z1734 u36 36),(R u124 (R u100 Z2681 100) 124),Z3759⟩,⟨Z685,Z2011,(R u57 Z2923 57),Z3922⟩,⟨Z917,(R u124 (R u100 Z2266 100) 124),Z3183,Z4009⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1500,Z2487,Z3572⟩,⟨Z473,(R u100 Z1846 100),Z2758,Z3791⟩,⟨(R u71 Z746 71),(R u121 Z2109 121),(R u121 Z2944 121),(R Z3944 u76 76)⟩,⟨(R (R Z996 u24 24) u28 28),Z2330,Z3239,Z4063⟩⟩,⟨⟨Z290,Z1536,Z2563,Z3633⟩,⟨Z548,(R u37 Z1885 37),Z2797,Z3854⟩,⟨Z782,Z2152,(R u121 Z3037 121),Z3966⟩,⟨(R Z1099 u24 24),Z2361,Z3321,Z4087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4131,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u57 (R u27 Z1248 27) 57),Z2389,Z3401⟩,⟨(R u7 Z339 7),Z1659,Z2641,Z3719⟩,⟨(R Z651 u69 69),(R u101 Z1938 101),(R u56 (R Z2882 u24 24) 56),Z3901⟩,⟨Z868,Z2224,(R u121 Z3138 121),(R Z3992 u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4153,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R u90 Z1339 90) u122 122),(R Z2456 u64 64),Z3510⟩,⟨(R u65 Z421 65),(R u100 Z1752 100),Z2722,Z3763⟩,⟨Z701,(R u100 Z2048 100),(R u57 Z2927 57),Z3926⟩,⟨(R u27 Z926 27),Z2299,Z3199,Z4015⟩⟩,⟨⟨(R Z163 u36 36),Z1508,(R u57 Z2497 57),Z3579⟩,⟨(R u90 Z485 90),(R u100 Z1856 100),(R u56 Z2765 56),Z3823⟩,⟨Z759,Z2130,(R u57 Z2954 57),(R Z3949 u76 76)⟩,⟨Z1050,Z2339,(R Z3260 u95 95),(R Z4068 u96 96)⟩⟩,⟨⟨(R Z296 u69 69),Z1546,Z2567,Z3651⟩,⟨(R Z569 u28 28),(R u101 Z1891 101),(R Z2802 u120 120),Z3873⟩,⟨(R (R Z809 u76 76) u96 96),(R Z2166 u122 122),(R u124 (R u92 Z3087 92) 124),Z3971⟩,⟨Z1112,Z2367,Z3333,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4135,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u121 (R u90 Z1268 90) 121),Z2407,Z3436⟩,⟨(R u71 Z365 71),(R u37 (R u1 Z1678 1) 37),Z2645,Z3733⟩,⟨Z667,(R u37 (R u7 Z1962 7) 37),(R u57 Z2914 57),(R Z3909 u96 96)⟩,⟨(R Z889 u26 26),Z2250,(R u121 Z3149 121),(R Z3998 u84 84)⟩⟩,⟨⟨⟨Z88,Z4161,Z88,Z88⟩,(R (R u27 Z1365 27) u28 28),Z2471,Z3517⟩,⟨Z436,Z1756,(R u101 Z2736 101),Z3778⟩,⟨(R u31 (R u7 Z713 7) 31),(R u57 Z2070 57),(R u121 Z2936 121),Z3930⟩,⟨(R (R Z968 u84 84) u91 91),(R u101 Z2311 101),(R Z3206 u122 122),Z4052⟩⟩,⟨⟨Z261,Z1515,(R u121 Z2519 121),Z3614⟩,⟨(R u27 Z496 27),(R u100 Z1868 100),Z2770,Z3828⟩,⟨Z770,Z2139,(R u57 (R u27 Z3012 27) 57),(R Z3954 u76 76)⟩,⟨Z1058,Z2343,(R u124 Z3291 124),(R Z4072 u96 96)⟩⟩,⟨⟨(R u7 Z316 7),(R u31 (R u27 Z1559 27) 31),(R Z2591 u122 122),Z3668⟩,⟨Z599,(R u101 Z1901 101),(R u56 Z2808 56),Z3877⟩,⟨(R u1 Z827 1),Z2170,(R u124 (R u92 Z3098 92) 124),Z3975⟩,⟨Z1128,Z2371,Z3339,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4141,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u121 Z1280 121),Z2414,Z3449⟩,⟨(R u71 Z369 71),(R u101 (R u65 Z1704 65) 101),(R u56 Z2654 56),Z3754⟩,⟨Z678,(R u101 (R u71 Z1988 71) 101),(R u57 Z2918 57),Z3914⟩,⟨(R u90 Z907 90),(R u124 (R u100 Z2257 100) 124),(R Z3179 u64 64),Z4004⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R Z1496 u95 95),Z2483,Z3528⟩,⟨Z451,(R Z1787 u36 36),Z2748,Z3784⟩,⟨(R u31 (R u7 Z725 7) 31),(R u121 Z2096 121),(R u121 Z2940 121),Z3938⟩,⟨(R (R Z991 u24 24) u28 28),(R u101 Z2320 101),Z3211,Z4057⟩⟩,⟨⟨(R Z271 u5 5),(R u90 Z1531 90),(R u121 Z2532 121),Z3618⟩,⟨(R (R Z540 u76 76) u91 91),(R u37 Z1875 37),Z2784,Z3833⟩,⟨Z776,Z2143,(R u124 (R u121 Z3026 121) 124),(R Z3960 u84 84)⟩,⟨(R Z1072 u69 69),Z2349,(R (R Z3314 u96 96) u120 120),(R Z4078 u96 96)⟩⟩,⟨⟨(R u71 Z321 71),(R u31 (R u27 Z1566 27) 31),Z2599,Z3707⟩,⟨(R Z625 u5 5),(R u37 Z1909 37),Z2832,Z3881⟩,⟨(R u65 Z847 65),Z2195,(R u57 Z3110 57),(R Z3983 u84 84)⟩,⟨(R u31 (R u7 Z1149 7) 31),Z2375,Z3373,Z4114⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
