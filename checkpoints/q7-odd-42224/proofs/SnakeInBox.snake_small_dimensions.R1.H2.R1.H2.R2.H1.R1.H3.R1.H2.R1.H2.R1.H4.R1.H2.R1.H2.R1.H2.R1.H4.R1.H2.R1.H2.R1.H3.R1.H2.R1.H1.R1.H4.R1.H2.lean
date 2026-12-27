import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s2446757 : Store4 := (node (node (node (node (node (lf 286739) (lf 1515687) (lf 1013431976714764496) (lf 3522861)) (node (lf 46732801122323) (lf 1859779) (lf 7047028777) (lf 3187075)) (node (lf 55528357404677) (lf 14832738501) (lf 132507192058031) (lf 125355600674856)) (node (lf 59926403964965) (lf 6510288969) (lf 8255135803) (lf 126457259802696))) (node (node (lf 11074117765) (lf 11585104749883086422042) (lf 15772442787) (lf 3227973)) (node (lf 10330573015638421438472) (lf 117111747289221) (lf 16040960235) (lf 15033171975)) (node (lf 125905692565637) (lf 132505178579145) (lf 132507057660081) (lf 138550008840236)) (node (lf 16040468655) (lf 14698569883) (lf 139105000063196) (lf 17046683727))) (node (node (lf 92368641532036) (lf 12148121757) (lf 1062975421309026468) (lf 3424597)) (node (lf 14832345229) (lf 114912455614661) (lf 68727060930605) (lf 14227767320)) (node (lf 11745419427) (lf 1744981) (lf 1007699) (lf 109963645616186)) (node (lf 16174686383) (lf 121510733455517) (lf 925793) (lf 139653278580836))) (node (node (lf 3288473609) (lf 17114325167) (lf 7047274597) (lf 3506535)) (node (lf 11476983971) (lf 1695949) (lf 139104396091565) (lf 116558702215196)) (node (lf 8560118005452542083208) (lf 972894631594852500) (lf 958517) (lf 15033983072)) (node (lf 1482931) (lf 1826911) (lf 3244303) (lf 1482931)))) (node (node (node (lf 1597603) (lf 31339638497305) (lf 1013430876934635680) (lf 3375413)) (node (lf 46730922074117) (lf 55530236715013) (lf 132506789404873) (lf 3416479)) (node (lf 125905424130211) (lf 8707854109071898083468) (lf 8855513644349823500462) (lf 139649252048936)) (node (lf 15906218149) (lf 15101272277) (lf 16980598971) (lf 14227767375))) (node (node (lf 73735) (lf 1532085) (lf 107598678076773038304280612) (lf 3375433)) (node (lf 84628054252200188107194376) (lf 7822338331541218279556) (lf 16040943843) (lf 16912449543)) (node (lf 8412490009117514285188) (lf 132506252353737) (lf 1085498367650955440) (lf 13087703092)) (node (lf 16040452263) (lf 53332555817045) (lf 140204578824415) (lf 126458065109076))) (node (node (lf 24740957921293) (lf 1564735) (lf 108203214782563847118798886) (lf 3359067)) (node (lf 53328528777241) (lf 114912455598217) (lf 68726792233005) (lf 16107044888)) (node (lf 1384489) (lf 102762974726248130400632900) (lf 679987) (lf 123157785346106)) (node (lf 16174686381) (lf 139103322218701) (lf 3252619) (lf 138554572243056))) (node (node (lf 11879456905) (lf 12819308705) (lf 7047274569) (lf 3408241)) (node (lf 1351717) (lf 1794255) (lf 130307497500845) (lf 131951865233436)) (node (lf 32438747504683) (lf 14967054535) (lf 7852564565) (lf 15436636262)) (node (lf 1482805) (lf 17114587355) (lf 3408153) (lf 1482805)))) (node (node (node (lf 2483200005) (lf 1515701) (lf 6778806307) (lf 3506485)) (node (lf 46732801187861) (lf 97926681079912863791333380) (lf 132506789388457) (lf 3359103)) (node (lf 99517413531813) (lf 909391) (lf 62129856946225) (lf 109962706092076)) (node (lf 3288719399) (lf 123159866671304) (lf 16846250171) (lf 15301640271))) (node (node (lf 22541666164741) (lf 12550774941) (lf 107598678076773038304034852) (lf 3539273)) (node (lf 12483526811) (lf 12027628456416746422278) (lf 9224444023324234498218) (lf 11543085080)) (node (lf 56627600613411) (lf 8265082710607389065360) (lf 958563) (lf 116560312827956)) (node (lf 26941055115281) (lf 53332555767837) (lf 140203706269886) (lf 125359358771296))) (node (node (lf 918828892453707908) (lf 1564859) (lf 131407143297191) (lf 3375461)) (node (lf 15100813457) (lf 8560226109437932765320) (lf 132507057873069) (lf 94568469331996)) (node (lf 89464347826477860678582308) (lf 102762974726246480931749908) (lf 2056371) (lf 138550948364346)) (node (lf 132503030800529) (lf 121510330736797) (lf 3449251) (lf 132503030800529))) (node (node (lf 14027202705) (lf 104465954111648) (lf 62129454227529) (lf 3252619)) (node (lf 55528894275619) (lf 1053962173398220994) (lf 9298226494919463764140) (lf 98967321215016)) (node (lf 129204227498147) (lf 122060287918278) (lf 974951) (lf 16913031292)) (node (lf 93091568007182266614972436) (lf 123710025212113) (lf 3490077) (lf 93091568007182266614972436)))) (node (node (node (lf 10000343173) (lf 11584834533905444192282) (lf 15772459235) (lf 3162431)) (node (lf 98966516703364) (lf 125908377215173) (lf 1080992019110232232) (lf 10469212167)) (node (lf 125906229469349) (lf 1958095) (lf 132507192107185) (lf 123156845821996)) (node (lf 7449600047) (lf 14967087323) (lf 14020088513050675347548) (lf 16107044943))) (node (node (lf 79790579942186610048679940) (lf 2072757) (lf 125909316706469) (lf 3342667)) (node (lf 10478164982626875818004) (lf 57729259970569) (lf 59930565189677) (lf 1597464)) (node (lf 127004935774371) (lf 5704933395) (lf 974947) (lf 131953475846196)) (node (lf 11879702701) (lf 123709890978005) (lf 1040481) (lf 139653010145376))) (node (node (lf 9961593105864873607174) (lf 2089151) (lf 1071984270166769830) (lf 3506533)) (node (lf 11208532131) (lf 647245) (lf 139104396091621) (lf 13087506460)) (node (lf 128105521160329) (lf 119311307415701) (lf 137454121795762) (lf 1597519)) (node (lf 3557187619) (lf 9298167940976811344028) (lf 3547567) (lf 3557187619))) (node (node (lf 15944596496403) (lf 811075) (lf 57731139051561) (lf 3449251)) (node (lf 55528894308389) (lf 14027432133) (lf 132507192090855) (lf 11274936360)) (node (lf 1053944579064422562) (lf 53332287332377) (lf 2056315) (lf 13893173320)) (node (lf 12416622757) (lf 123709890961617) (lf 3211559) (lf 12416622757))))) (node (node (node (node (lf 9518817198302440767492) (lf 1564839) (lf 1013431976714764448) (lf 3359023)) (node (lf 15944596496389) (lf 1613893) (lf 132506789404901) (lf 3219847)) (node (lf 55528894275589) (lf 15906480325) (lf 140203907735727) (lf 126455112319016)) (node (lf 59926403915789) (lf 53332287234073) (lf 17114833147) (lf 131954818023496))) (node (node (lf 11074183301) (lf 12819325107) (lf 8634112179769926238370) (lf 3342661)) (node (lf 10330573028833030774804) (lf 125907840311429) (lf 15906726115) (lf 15301640199)) (node (lf 125906229436549) (lf 132506252353741) (lf 1085498367919587536) (lf 139649520484396)) (node (lf 11745452199) (lf 16846119067) (lf 2089087) (lf 17047347326))) (node (node (lf 109960827576452) (lf 16980025517) (lf 1062977070777794724) (lf 3473749)) (node (lf 1318945) (lf 119310502125765) (lf 68726792429645) (lf 15033171992)) (node (lf 15503515811) (lf 48933972369477) (lf 1007667) (lf 12482895930)) (node (lf 11879686313) (lf 123709890928845) (lf 3162371) (lf 131956831289446))) (node (node (lf 3288604689) (lf 1564857) (lf 57731273498697) (lf 3539303)) (node (lf 15235080355) (lf 1679555) (lf 132507057627309) (lf 123155772080156)) (node (lf 8560118009301034123400) (lf 990909030104334484) (lf 8389566565) (lf 15301640259)) (node (lf 12148170915) (lf 15101321435) (lf 3326223) (lf 12148170915)))) (node (node (node (lf 13020446852) (lf 3825639465) (lf 1859683) (lf 3391797)) (node (lf 46732801155093) (lf 46734412128261) (lf 132506789404841) (lf 3441021)) (node (lf 99517413499043) (lf 663631) (lf 9372026984762365821102) (lf 98967589650476)) (node (lf 15906218125) (lf 14564368585) (lf 17114816747) (lf 14228774996))) (node (node (lf 319495) (lf 1532077) (lf 107598382910851810972958756) (lf 3408201)) (node (lf 32437673631771) (lf 8412634141899923931268) (lf 16846282987) (lf 17046683655)) (node (lf 8412526040113556504708) (lf 123709085524113) (lf 1085497268139327664) (lf 109963242962996)) (node (lf 16040583343) (lf 68725718605909) (lf 140204511707358) (lf 131955623329876))) (node (node (lf 24740957888517) (lf 69823216705583) (lf 108203214755541699262988326) (lf 3318163)) (node (lf 10805813393) (lf 128106595131529) (lf 110016824881924623630434348) (lf 16912449560)) (node (lf 22542605918217) (lf 102762089264516544363790356) (lf 111830139851395718072385586) (lf 125356808634426)) (node (lf 132503030833297) (lf 123709890863261) (lf 3326211) (lf 139654083887216))) (node (node (lf 14026940553) (lf 1515697) (lf 7047274537) (lf 3482023)) (node (lf 24741763391523) (lf 1925327) (lf 139104127393965) (lf 138548935098396)) (node (lf 32438613270563) (lf 1827033) (lf 7852564533) (lf 16107044931)) (node (lf 11363446580124630417428) (lf 1144037465621479630) (lf 3473689) (lf 11363446580124630417428)))) (node (node (node (lf 4630683653) (lf 12416622761) (lf 7181492323) (lf 3522869)) (node (lf 99516339626117) (lf 117111747322053) (lf 128108474212521) (lf 3383707)) (node (lf 95119098552453) (lf 1712335) (lf 111225344864161882050265136) (lf 11543371820)) (node (lf 7449485359) (lf 1794139) (lf 16846119099) (lf 15302516836))) (node (node (lf 40133852209157) (lf 16980074669) (lf 130307766132963) (lf 3195211)) (node (lf 14631010459) (lf 15503794375) (lf 1941613) (lf 12080021528)) (node (lf 56628003282983) (lf 8855446076609906966672) (lf 958547) (lf 123157382692916)) (node (lf 62125695672361) (lf 68725987057693) (lf 1040509) (lf 126458870415456))) (node (node (lf 647185) (lf 12819325103) (lf 1071984270166999238) (lf 3391845)) (node (lf 123156108116112) (lf 8560262138234951729288) (lf 139104127639781) (lf 98966515908636)) (node (lf 89464347826474012186542088) (lf 102762974726248130400518164) (lf 1859795) (lf 139650460008506)) (node (lf 16174686353) (lf 139103053717661) (lf 3482023) (lf 16174686353))) (node (node (lf 7674638256168252833928) (lf 565315) (lf 62129454227497) (lf 3375481)) (node (lf 29140078370853) (lf 1679437) (lf 1957999) (lf 102265856147496)) (node (lf 837765199746654370) (lf 1777753) (lf 8523800679) (lf 17046683715)) (node (lf 11363716796102272647188) (lf 123710025212065) (lf 3522845) (lf 11363716796102272647188)))) (node (node (node (lf 11074084997) (lf 11585104751532957909034) (lf 15369789603) (lf 3350935)) (node (lf 116558702747780) (lf 117111478853765) (lf 1925227) (lf 12080021511)) (node (lf 125905424130181) (lf 1712209) (lf 132507192074417) (lf 125355869110316)) (node (lf 91277957943850287122169894) (lf 14832853203) (lf 16980599021) (lf 16107823216))) (node (node (lf 92918464454789) (lf 1417373) (lf 1062977070778040516) (lf 3178833)) (node (lf 10478164980977407000588) (lf 99135754527527676485877828) (lf 68726792478765) (lf 13422362648)) (node (lf 11745435815) (lf 1745107) (lf 974931) (lf 138550545711156)) (node (lf 132503030849709) (lf 139103322218715) (lf 8523751521) (lf 126459138850916))) (node (node (lf 1433745) (lf 17114325167) (lf 1071983720075411622) (lf 3539301)) (node (lf 11476967587) (lf 745551) (lf 132507057823949) (lf 109961632350236)) (node (lf 6789194545579406164104) (lf 121510330671253) (lf 1024117) (lf 14227767363)) (node (lf 3557187603) (lf 9298167940976811278492) (lf 3211529) (lf 3557187603))) (node (node (lf 29138736029715) (lf 1614019) (lf 7584161865) (lf 3473785)) (node (lf 55528088969221) (lf 14832771277) (lf 140203907735787) (lf 13892911144)) (node (lf 1417261) (lf 5973385289) (lf 8389615675) (lf 116561655005256)) (node (lf 12416622741) (lf 123709890961569) (lf 3408169) (lf 12416622741))))) (node (node (node (node (lf 1335429) (lf 104465954128038) (lf 1013431976714698912) (lf 3244337)) (node (lf 29139004497941) (lf 55530505183301) (lf 128108608659657) (lf 3375485)) (node (lf 95119098552483) (lf 15906611405) (lf 140203773485287) (lf 131952670539816)) (node (lf 11068532859376786292772) (lf 6510288921) (lf 16980599019) (lf 138551887888456))) (node (node (lf 13221666949) (lf 12819325099) (lf 1876069) (lf 3211591)) (node (lf 10330573028832560971784) (lf 125908377182341) (lf 16846266603) (lf 15435874311)) (node (lf 6641602578041397330052) (lf 123709085556881) (lf 1085498367919587504) (lf 102266661453876)) (node (lf 12819226795) (lf 9224371956933029675162) (lf 8523735103) (lf 123159530176596))) (node (node (lf 109962438189188) (lf 16979959965) (lf 1892455) (lf 3490133)) (node (lf 18144022470681) (lf 128106595147973) (lf 68726792429613) (lf 15301640216)) (node (lf 15503581351) (lf 46734814781461) (lf 811091) (lf 13893058618)) (node (lf 132503030833321) (lf 139103322218709) (lf 3195139) (lf 138553901154406))) (node (node (lf 14026940557) (lf 1564849) (lf 57731273498665) (lf 3441003)) (node (lf 12013887651) (lf 1794253) (lf 139104127590605) (lf 125354795368476)) (node (lf 8560118009301034107016) (lf 990910679573102740) (lf 8389566549) (lf 15302418532)) (node (lf 1532083) (lf 140202833862875) (lf 3490067) (lf 1532083)))) (node (node (node (lf 1089541) (lf 3825639449) (lf 6913040483) (lf 3424565)) (node (lf 29139004465157) (lf 55531042021381) (lf 128108608430249) (lf 3473789)) (node (lf 125905692565667) (lf 647239) (lf 9372022478413690945710) (lf 102266124582956)) (node (lf 8707655931444491223180) (lf 15101272265) (lf 17114816731) (lf 15033172047))) (node (node (lf 581639) (lf 1532061) (lf 107598678058756990325784612) (lf 3457353)) (node (lf 32437539397651) (lf 8412670172895966150788) (lf 16040943787) (lf 10469212184)) (node (lf 8412526040113757855876) (lf 132505178546321) (lf 974965) (lf 12080242740)) (node (lf 1450033) (lf 51133398294557) (lf 140204511707326) (lf 138552693194836))) (node (node (lf 42334217805837) (lf 69823216705567) (lf 108203214782563847118569510) (lf 3490145)) (node (lf 123705863938193) (lf 8560262142083443769540) (lf 132507057873125) (lf 17046683672)) (node (lf 57727112241161) (lf 102762974726248130400632852) (lf 2056419) (lf 126456320278586)) (node (lf 11879653521) (lf 139103322218653) (lf 3350935) (lf 139654889193596))) (node (node (lf 11879587985) (lf 1515681) (lf 57731273269289) (lf 3359091)) (node (lf 55528088969251) (lf 1794243) (lf 8855504637150434525356) (lf 139648446742556)) (node (lf 58827831877675) (lf 14967005383) (lf 7852433461) (lf 16107724912)) (node (lf 11363716797751741530148) (lf 1843297) (lf 3490073) (lf 11363716797751741530148)))) (node (node (node (lf 4630814725) (lf 1515689) (lf 6913024035) (lf 3359035)) (node (lf 117108525670533) (lf 125907840344261) (lf 132506789159081) (lf 3408255)) (node (lf 125905692598437) (lf 1695943) (lf 132507192107241) (lf 13892943916)) (node (lf 4228243495) (lf 6376104027) (lf 2072701) (lf 15435874383))) (node (node (lf 22541666230281) (lf 1482925) (lf 128108474425541) (lf 3244363)) (node (lf 1286173) (lf 1035941177416278210) (lf 62129722712109) (lf 12482723864)) (node (lf 10846892702916925472774) (lf 1728595) (lf 958515) (lf 125356405981236)) (node (lf 11216124826914795126800) (lf 51132995575837) (lf 8523849825) (lf 131956428636256))) (node (node (lf 647199) (lf 17114325179) (lf 1071984270166999206) (lf 3424613)) (node (lf 1335331) (lf 8560262142083443769480) (lf 130307900350637) (lf 102265050841116)) (node (lf 89464347826477860678582280) (lf 121510330785989) (lf 1859763) (lf 13423370312)) (node (lf 1466419) (lf 9298167940976811344076) (lf 3514795) (lf 1466419))) (node (node (lf 10109185075051814354963) (lf 581699) (lf 7047258185) (lf 3408249)) (node (lf 24741763391493) (lf 6241755205) (lf 62129856929895) (lf 13087604776)) (node (lf 1053937981860438178) (lf 53332287332425) (lf 860249) (lf 17047249022)) (node (lf 11363716797751741415444) (lf 123710025179297) (lf 3359011) (lf 11363716797751741415444)))) (node (node (node (lf 13221568645) (lf 11585104751532957909018) (lf 15772475619) (lf 3547567)) (node (lf 48929945329673) (lf 125907571875973) (lf 7449960491) (lf 647175)) (node (lf 99517413499013) (lf 101553901350691461298487312) (lf 132507057856721) (lf 126455380754476)) (node (lf 11879702695) (lf 16846135515) (lf 16980599005) (lf 16912449615))) (node (node (lf 110512261111941) (lf 2072749) (lf 1062977070778040484) (lf 3211601)) (node (lf 10478164982626875768844) (lf 99135754527527676485877768) (lf 68727060930661) (lf 647192)) (node (lf 127005338443943) (lf 14698586323) (lf 974899) (lf 139650057355316)) (node (lf 11879702697) (lf 123709890977949) (lf 1024113) (lf 131956697071716))) (node (node (lf 13825851536) (lf 12819325103) (lf 1908841) (lf 3359079)) (node (lf 12013838499) (lf 876623) (lf 132507057823917) (lf 10469629980)) (node (lf 8560118009301034123428) (lf 990910679573217476) (lf 958565) (lf 14228676692)) (node (lf 3959840803) (lf 9298154428528259072156) (lf 3162383) (lf 3959840803))) (node (node (lf 46730922074131) (lf 1630403) (lf 7584161833) (lf 3506553)) (node (lf 29140078338053) (lf 15906513101) (lf 132507192090799) (lf 116559507521576)) (node (lf 26941055131685) (lf 48933972287513) (lf 8523833403) (lf 123158724870216)) (node (lf 12148056213) (lf 123709890896033) (lf 3457321) (lf 12148056213))))) (node (node (node (node (lf 1597573) (lf 1515577) (lf 1013431976446263456) (lf 3326257)) (node (lf 46731190542357) (lf 55531042054213) (lf 128108608659625) (lf 3391869)) (node (lf 99517145063587) (lf 15906480269) (lf 140203773452463) (lf 138549740404776)) (node (lf 11068532859376786243596) (lf 5973286937) (lf 16980599003) (lf 139651399532616))) (node (node (lf 13221798021) (lf 9224227823600260169882) (lf 107598678076773038304280644) (lf 3342663)) (node (lf 10330573028833030774792) (lf 8412670172896167502018) (lf 15906726059) (lf 16107044871)) (node (lf 8412526040113757855906) (lf 132505178579089) (lf 1085498367919390896) (lf 12080144436)) (node (lf 16040452267) (lf 1810525) (lf 115457101795695841518534718) (lf 125358553464916))) (node (node (lf 1155085) (lf 1135009372759752860) (lf 108203214782563847118798918) (lf 3539285)) (node (lf 18143888220177) (lf 128107132035271) (lf 59930162339885) (lf 15435874328)) (node (lf 1035923583082487970) (lf 51133264076869) (lf 811059) (lf 116560715481146)) (node (lf 11879686289) (lf 123709890928797) (lf 3227907) (lf 139653412798566))) (node (node (lf 10805715081) (lf 1564833) (lf 7584161895) (lf 3309933)) (node (lf 8338730055520019054755) (lf 1925325) (lf 139104127590573) (lf 126454307012636)) (node (lf 1400875) (lf 1777875) (lf 8389566517) (lf 15435874371)) (node (lf 1466531) (lf 17114603743) (lf 3375385) (lf 1466531)))) (node (node (node (lf 4630585349) (lf 3825541145) (lf 7181475939) (lf 3473717)) (node (lf 46731190509573) (lf 97926090784102505085681668) (lf 132506789388489) (lf 3539325)) (node (lf 125906229436579) (lf 778319) (lf 1974385) (lf 13087637548)) (node (lf 1433647) (lf 123709622493385) (lf 17114816699) (lf 15034081376))) (node (node (lf 1122313) (lf 2072763) (lf 107598678076771388835266596) (lf 3490121)) (node (lf 50031738724379) (lf 1630279) (lf 16846250155) (lf 11274616856)) (node (lf 1368103) (lf 132506252353681) (lf 1007733) (lf 13893009460)) (node (lf 26941189365801) (lf 68725987057749) (lf 140204511576254) (lf 139652204838996))) (node (node (lf 112711552868493) (lf 1432213954964602910) (lf 131407277777063) (lf 3514795)) (node (lf 15100813469) (lf 7969930299079227113608) (lf 139104396091627) (lf 92369446043676)) (node (lf 89462576903014139050622984) (lf 102762974708232082422267924) (lf 2056403) (lf 131953878499386)) (node (lf 16174686377) (lf 139103053717709) (lf 3416479) (lf 16174686377))) (node (node (lf 14027071633) (lf 1450145) (lf 7584161893) (lf 3391859)) (node (lf 55528357404707) (lf 1925339) (lf 9298240007368015970476) (lf 94569274638376)) (node (lf 96218878664867) (lf 1827015) (lf 1040503) (lf 16912449603)) (node (lf 11363716797751741530132) (lf 106389051217826615441096736) (lf 3522841) (lf 11363716797751741530132)))) (node (node (node (lf 78582687194285503361908741) (lf 12416622761) (lf 15504023779) (lf 3391803)) (node (lf 117110136283269) (lf 112713432342661) (lf 1049465172316979368) (lf 196615)) (node (lf 99517145063557) (lf 1827023) (lf 132507192107217) (lf 116559775957036)) (node (lf 7449468967) (lf 104576584825608357357961242) (lf 8389501021) (lf 15436734566))) (node (node (lf 40134926082057) (lf 1482909) (lf 130307497681093) (lf 3293515)) (node (lf 51129505521691) (lf 1646665) (lf 68726792478821) (lf 548888)) (node (lf 11342766243) (lf 6107603027) (lf 1007735) (lf 126455917625396)) (node (lf 97318524526761) (lf 68725718556701) (lf 1040497) (lf 138553498501216))) (node (node (lf 647215) (lf 1564847) (lf 1044962122311188646) (lf 3457381)) (node (lf 87650737709102135901454371) (lf 8560262142083443753096) (lf 139104127639725) (lf 10469531676)) (node (lf 89464347826477860678565896) (lf 121510599237829) (lf 1728691) (lf 647235)) (node (lf 3959857203) (lf 8265136760400524181660) (lf 3522821) (lf 3959857203))) (node (node (lf 1220629) (lf 680003) (lf 7047258153) (lf 3424633)) (node (lf 55528357437477) (lf 7315497029) (lf 69826572574823) (lf 109962437656616)) (node (lf 1053944579064430763) (lf 6510288981) (lf 13872483031964266987576) (lf 13422420040)) (node (lf 12148170901) (lf 123710025113761) (lf 3457315) (lf 12148170901)))) (node (node (node (lf 10000375941) (lf 11585104751532957843482) (lf 15504007331) (lf 3178821)) (node (lf 10330428900450345582600) (lf 125908377247941) (lf 109412288176133265261609002) (lf 14227767303)) (node (lf 125906229502117) (lf 123709085556937) (lf 132507057856689) (lf 131952938975276)) (node (lf 12819243183) (lf 14832853147) (lf 16980484317) (lf 16913129596))) (node (node (lf 110512261177481) (lf 2072733) (lf 1044961022799544484) (lf 3391829)) (node (lf 10805813397) (lf 99135754527527676485861384) (lf 62129722662957) (lf 1695768)) (node (lf 15503532199) (lf 1794259) (lf 1007715) (lf 13087752250)) (node (lf 132503030849705) (lf 139103053766869) (lf 1024097) (lf 138553766936676))) (node (node (lf 1187857) (lf 17114325179) (lf 62129454243941) (lf 3408231)) (node (lf 15235063971) (lf 12175328519692063703106) (lf 139104396091597) (lf 13892812828)) (node (lf 8560081976655523119240) (lf 990910679573217428) (lf 958549) (lf 15033172035)) (node (lf 3959840787) (lf 9298167940976408625308) (lf 3211535) (lf 3959840787))) (node (node (lf 46731190509587) (lf 1728707) (lf 62129453998121) (lf 3539321)) (node (lf 55528894341157) (lf 14027432077) (lf 140203907735783) (lf 123156577386536)) (node (lf 24741897609229) (lf 5973385241) (lf 8255266875) (lf 125357748158536)) (node (lf 828761849185206420) (lf 123709622460577) (lf 3522857) (lf 828761849185206420))))))
set_option maxRecDepth 524288 in
private def p2446757 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x23ee2b8837b11f311a42bb48f7852a10ea47ac583041a1b32479c4950a5523c614b801f061123be09b820491db0a7c22048eb81ea055a474c54f05260e2c1ae48e7834603840bc48e391c60292472c0a311c719f42f6c64f0bd91fa62a684190fd21682470c29d087d1746306860f0ba2174c345865711bf166429f842891bb075c40948b7882e121c45b48db914e046c0b0843d087e0c0c00e82a891b3105c159848508ad235e2b087e311ab1f6c0f648c9877e2322096c56d011607d2093c127000a04b2469c11b02c12346036805c919f0a7c1ae47e38fc6156c3758561119b08e436948c9867a0d8a458c4170532121421f48a782360a9421f47e38db21b7c3f1845d114e1b8c45886db08f61ba423486e708ea1b944648323119a1bb424086cf0b66073c37584d90a4a13e43f482f10b0e1682466c4ff0fae0f9c2d548cb87c61002464c7e311621b6c23486e708ea1b9423d86e909021b3c22e86df039e230c29586ed09b2231e2d986ea9163229c371838d1161230e27f88a10a5122c63f188b111861ba423382b30dcd230e3f188a70dc60ca446186df1141230e22e86df0db214a429584a111861b9c23086e509b6136417886eb07c616cc20386ed117f034443448b18fc6229c371845d0dbe22c4373846708d6118437486cf0dca0ca416a803f105a073c29584d90dd616cc43486ec916322fc3f188a70dc611744588329059a0b5400e88c30a5201a40e7804091871b7c36c850109fe1bb42d986eb0fd2203420448b18fc61174374846f08fa1b943678417116122fe3f188a70dc6117446183290dd211bc23386e50dce105c45f48c38fc6117446186e708ce11ac23086e90d9e1b9426688c5839e14aa461c7e308ba107445fc8bf08a523062678522917f13e428286e90b6e1bb245ec3e3067e0dc245dc33b103a0a641ae83f1059922e619e835c916f042421e41bf837e017245ac4cd1167106421d48a79166229c37448b38fc61174237847d08ce11ec37286cf0dce1b6c20b82b3116304fc22b48a7914e22be2df86ea915b096422988ab8a9a16b2453c8a70b0622aa453c7e3114e22ae2dc86ec914f117436f88ab09fe140c373846b08c211a436786e50db6073c26c88a70a5522ae2d6845d0dbe096c02e88a10a4a14a426c832d0dca11d436d48a589fe215a3f1c7e30ade15c437686e7114a1b8c2df85c10dd622a6374825910cb160c43248a58fc615c4373856f0dda22941f386e909fe227612c85b08fc71b7c36c857706e61f8c37685b90b6e16cc37186e90dd622a445686db0d5a0dfc37083c506760f8c1ae889d052622aa456c3870d5922ae2c282f091530dcc45486e1078a100419486ad070e1b6a454c37f0d591f8e3f185769143074c0e0805c913b0f142d084cf11411f8e3f1889d0dc5229e196805c9143137c17847e386e61b7c1f387e30dd216f437585830b5616bc0d5805d01a2101c201832b078a22823f1c3730dbe1b6445387d70b56140c3f1805c914f0dcc191840107861ab41bf86e0914b16dc37683e70b7a1bac451c25911052286370837b0db5227e03681a100b922761c286ac9137157420684289133022c1be81ef112f15241a748958afa086a449c42d11231fc40f6488f8a0606fc294488d835206840b1488b8d16190633c864091130a6421d4887883610f22f8c5d50be1221608c81fe9107160c2d7488187ce16ba43fc2b30e6d21f619d835e84a7094c02e487b863e102243cc5850b0e0bc243bc25b00b921d6336834e90e7071408a816490c7218c39885690e6921c620b843a90df136421e486d838a1384295486b86060c042d048698a060172433c5830b41219627f85ac90c715ac2b687a690c3174c33d468d8cd61a3242fc299087d217640f81f090b71034230842c90b3160c42bc2590b5921560f888538fe210b2428c6570cd6190a0cfc19f00b9213e0de813b02c521362e9860e90970c4c18a82d48be717642f947dd8fba194a424c1bd00b9211e3448652908b13740e48843865214aa420c2b308ad20fe1d8837706a520f60e181cf0e3d20ee33a857690730d3c3f586748ebb1d7400548378652102232ac6790ca920d639f800a9067073c29248318e6a123c39c482f8b0616aa416c1cf0a5120ae19f85589053155421f4633884215622efc05905be177c3418632904f0bbc1ed4825878a0d7a326c64f0c991a4634986908cef19e433b482386761562410c3cb077a0bc240fc5d90c25207619d83709037029440cc60b102f1a242f4481584b216ba336c8010c21178e336854a8b9b189c02c85cd0bc5204e07981ec902303fc0f6480f81960172406c0d100b9202e1b988098c2615dc2ec867e900f06b4295480589ba10f2401c7e10d1520062ea86448fff075c0f746878d121a1a3fec1190fed1fee19784048ff3194432ec6930cb91fde24881d102ca01ac29547f5817a02e402580ad0156172600180590b8a1a0c2ef45c7800617242e347f388521fc630787ef8cd6195a3f6c3bf079e0bc23f5c6890c7d1fa61dd83c905e11f9e00182df0b8e19c431a47e5878a16823f1c32f01a2101a3f0c5d10c191f7e19781d10a511f7634486748fb719d43ecc6890c151f5e2c5858d05e11f56083811700151f4e245813f02c50d2e1a5853306a51f4614c835c8f9f1f3c3dd84670f791f3e23784610f85) (q (ReplayFast.packedGroup 6 0x25ae10586ae92d30c6418a845892cf16cc36649658416204a4b1c13b04092586294852b060a1284178495f8b7a1b224aec46708f61e024adc37b0d7525661cd839906e123d62b788f492af0c0417d82cc8faf095c02e463587ce101c17d832b0fae18d24a7c9050ba207b2461c0ff01e61c02338c4ff11860cbc1f886709093212424084690e05234e22e86af0d7e120423586bb0d8e0ca4461486984f609f416648498dee11ac3c0467190ee16c21fcc3f9001e05ec2ca81e90d721afc12c83e70c4216ba322c1cd109118d643b85ae8c43163c3eb83cb048d150618c83130a510fe62df83f88983131426087bc87f3003c36143df80ba140c2928527091e0bec19843d9891e10ea1eac3df05ca0f621a9c03d11a5003e1bf808b041a003c2b383a704a616fc2de87b506a607bc0fa87ff0a86152407480ff01e61d240e387b10dfe094425981cf042a1fdc138822d01a50d4e1d385b30f721e3c3b083410b2a182c30686110d1219e432786750d1619142bb834d08ba15042cc84b306a60f5417d87d70b5e16ac12d84ff00ba1ecc19688fb0ef90f5622e852b0a46073c27f86ff08d61eca1a9c3e907aa228417d852a84a714f429d893a801f0834045837f074e159c129860b0c1a184434486790c9e17a433a868b0c8a0d4c1a683350a76150419b85770b3216f42d9845d0966131426484bb001e1e8c3e583f907e221a21fcc37f074e022c308864f0c8a0d34106860b0d1219d429d857706a617a41fc89570f0d0fe6194894e801f0834045837f04e60f9c1fc879905be18d4338862112b20a4400780a492b30834045837f12af0ae4052494f841a182c344867506fe022c308864f0c8a0d3429d857708ba253a1fcc45d12a20c4c194832307f20dc413e82b50fae13fc2d54955882e250a434c8a10a55094e1d3856703de07d43ff853d0a86152407981c7069a12cc260863f0d1219d42bb85b308ba094c3a787cb04a2163c440425392a20c4c19783fd06460fc443487530e12094c10a81cf04e121a64a988690b55254e2c7873f0fad2546295852303a6070418c805c929f0e3420380c30116182c30886890c9e17a4322890f06a600bc14182d6929b105c20c850c929707444a4c03f02c5251e0eb81f28b871a042e18002928b19c4310494389fe114a4a0c41f0ab124fe26f85a0926b15842bd85990b7a12cc49a493d80ce0064021493b83de19b41a6493986760d8a49bc085126118e631c82de926b14ac3e5493383de206404f4931815220640f748d18ada2342497c33b07160d7a493c3bf0749243e106808b015124162b185430a8e16642f784289117104c20a87e690f315941d7834c909b15041a647ed850e243a346c1f10caf15241a645fd909a17f20e3c5650b32222c1a641b9838e06e402e45ef8d1a195a2e7c38312090a862c185cf0f721e8c2c287750baa1ebc3f6854f05420e241af42a18b061dd43d185d50f5e08e42e787b90b0a1fb443c854f0bde0d7449082a1017f02fc04c45ef8b0617543d785cf124d17662ec85ee8ba717f42e985eb014d248e3ec862a91ff206405445cf8b06173c462c2390e79173e2c186cd0f461dd42ea87af10f22314149878711fe173c0428928918b160c49787c10f4616143ba85d50f5e1fb443c854f06c601dc2e7845d08ee11bc23a87090f961e1c26f83211189173e49185830d9a08341c285890ea6075c2c287750f4621e449787c10aba07bc30585cf0bd202a401786750baa1ebc3f685770b8215c43e587c7047e23a43768787120a1c2410a81cf0fa524be2c186cd070a1e8c2c287750baa1ebc3f688790b121d4c2a7854d09ca0a7c21d83630882117407481fd0e7a075c10688d50b8215c43e584830f8d24b620684469247160c49186cc9257082c2bb48d58ac223542bb49238b0616143ba87a310f217543d787ed12561ee4061892292570324494c23f0dd9249e1c487b8924b20240f74923871224862a7840905f20d72430c8610bf9247e1c68408923b174c2fe491b825e081248cc213122f04fc10245d58472175248ac4830879244e04389048ca715a432985cf0cea15dc29c853b085a21441a749118c6a0b7a329c5690c7e194c48547d58eea1f5240bc8170c7d243e206842688e30a1c2388430921b0244483c3b1120d242e2168545069d241e1ba8906921303240514907850e0d2a482c0c911ed240e141834a92030df447bc037015123d62b887c68bab08fc2ea48d181160d3a2eac5830e7a23d42b685890ea6075c3ba87a310f21534376809103de182c30885cf0baa17ec33a864511ee1f1c468878706f623fc2bb853b069e0a0c14387c109ca110421d80e90906121c3e58709047a1c8c0d98157006e1b3247fc5830eea1e8c43c854d08ba11d423d84810f821f2c38484e508760be446248d18b061b342c485830ea602442b681d711ea07bc30885d50c8a183c2e986570c16173c33a85e906fe234422e8485091212342bb87c10f961c2429c80f9085212fc47ec23d0e4523461bf82b30b061dd43d188790b0a153422b84530352142c26f83210a56234416682d1071a00bc3dc80c9015123463d18283060220fc3dc838d11a221ea47bc5830e7a16243a986ed012215b40eb88f503de182c2e786750eea1e8c43c854d0ae223ec3c386cd06fe15dc22e846708c21f2c3e084df11ed) (ReplayFast.packedGroup 6 0x276e37d80070012186248fc329123d276606489c293af27140f843a9866e0ea41a643d9852a0f624eac3e90b55274e14a848508751db6003876c93a310b432d8659103e20040f8854911a1273e01b837d014901d604581d702d605b448885c7067202b403a49cd9036267a4d4c37d13511dc6003877092f303cc4bc49cb864614aa014c0290149272633689ac938f267c4e2c611138717b405149c1881a119421449bf908e18aa4dec65b085926de2fb85d9136d26ee27284d313431cbc4d049b981ee10a24dbc1e102ae03a44dac1ff136701dc05249b1894214224d7c3eb06e126b61bc808707620d324d5c45308ae06a428549a988f20a1c45d49a781be15623bac0070ee911fe01b847f02ad061e0b5841501ad01260d88049030d269638a871f09be244e003891293470ce41a649a18012001c31b499f8ada022c0f74471897e11c2493c5dd0bd5244e0048616921700243244775801220d23b8c0090c591db6004875c8b9305a42e44769887e10f418182a88ecb141422947618f6211dc37f47598a9e0d7a3aac32f0a551cfe282841d09611ca63bc83810f1d1c3e36683850f711bd632783850c911b6636683870f0d1ae634986c3070e1df2349c38507021aea344c4190ab11a0e0ec81db0b8d1a062b788f50286186a337c03b00e519ae2a783608ccb1b3c07c86e485e31d1439f42b58b0e249a158c315056909d618682750561002600482f0800f001c178400b8eda002a327c7610015192e3b8800a8c931ae400546378e52002a317c769001518b636c800a8c3b1d94005461b8eea002a30cc6f50015185e387800a8c0f1d5400546038eb2002a176c2ed001509f613e800a84ff09fc00542e385c6002a13dc27b00150a06140800a8007186c00146018c36181a16fc64b05bd171634185c480b31a0402c45ff8d02186200bc61d002d17de30e85fe8beb1874300454b8d12152a2f2c6890c2d01d632780748bc3193c31745d78cd6175a2eec66b0c590e5e349839683371a4c0cd40d78d26035a2a5c66f0a95127e332849e872f19241cb42df8c6e0b7a0cdc6030335035e2fa80d68baf17dc06b40758bca01d202cc5dd00b1172e2f08058802f175c00b40038b96000a434c54110d1236e00388da917715a448548998ada2262309c56d0c25094e2968252911709e4445437586ea244a2e8c5630ba114ce1c688ba868b14cc1a244718ad211c2487c37f121d24861e189208fd30a043f4483f8abe20fa4cec567128d252e24a894a924f0cf449347ff8ace1ffa44dc461113523ee2af88fa90e71244439484f842a213a422c48f1089216e2ae885a826b00ac09a429184e60a42147c273051d00e60148038856300b4158431d86160c724a6c3191299227e18c889e855309ec154433186260cc2199c3130665142618c850887d70c5c1f542a784f60a9a155c27b0555142e18c850a88470a04211450d8632143215ac27d0569266e206844893330834356499784b209c24bec3e70805259e159845292c311f43da45c58b8a000a410c03b02b519c623b847d0f79185633d87ef0861067e349861480db01b40cf46218836039a306c5470851182e1f384048bc712042bb43dd87ce0f56194838d080106e634985e282e305c4073400f801e06e4358800f03720f7430586d1012216541a083d50e2a0e9c2b3837f041a094c2d986130aee16f4391845d0e3e20f433886ef08d61c721eec60b0da2024438a870f074e0d042b385950d6218341bf820d04a616cc30985770e4616f422e871f0c7e0f7417d89608c17182c310463586021102310c7150e1e16540f485b30b7e1c8c2de87190c421c7c4c888208c1709641efc5b30e4506e61a08595047625f40dc8595068225f41ea83a70ace18342d9822b0c6a0fcc30583df0b6216bc2a8880d035209b410243df8b661b3410683de8c17085430585af0aa2234e102813b1019182e06186cd06fe022c106860b0d1217a405146358b2a0d04306822b0b7a25f41ea83a70ace09c4103821507be18fc1ee82e305f6259c46986c90e0a022c12986130aee120431a878291a716541a083dd05f60b8c4be83d5074e258422e88d292cf0dcc1f3840691a7159c469808b04a624d630985768c7f0e741cc85ae8c17182c31f46138cfe19d430e86890c2618fe31f86578cae07ba469c5670d5a1ad44698091132d0f7e2d9859506820f541f683a70ace1b344c987530e1226641bf808b03ae0f7c12989670f8119e62a882048c1b16541a0897d07aa0e9c12882590ace16cc4c986cd0ea61f5c1bf808b041a0cbc12987ff0c16183434486790cea1a2c2bb845d126926662b387090ea61bb43c3820b01220dec24089978ffe094c40449938b7a264a4cac5030a4d264e2d987ca932313ec2d6496b841a25aa4c7c6af01f21b124c6c5bf0f71262e07c87bc9313072c0dd805c930f1374221498588ea15da4c1c4ff0a49260626e8115088505660ac82ce92ff14142d6473f8e7e18d24bec2e105d20f72455c4ff1156250a4bdc37706fe1b0a4bcc0f90e3525de271852690d321a44b042ad84f60ab24bac48912e713fc2944971816a0f724b7c4fb09a2149a31ac38d0c6925b61f980d1101a21dc28185b092cf11dc07c88d487bf072426e848f0a561504422832d07be1ee21fcc2b306e10d162a283450859003e00783f912cd))) (q (q (ReplayFast.packedGroup 6 0xeec55c880d0a021ad44aa83870e812ae61b983e308052ade5498ab50e8a117423a846108de1d043a6874f039e210c4aa84df099e14043ba880d123f0eec48f4ab195622ad60fc875095631ad40428ab101fe08f43864a9394ae1bcc23b820b01f21ad404281f90ea22a4c3a48ab3156a2abe5578576956b1bcc23b820b01f21ad4549874903f21d4405a81e906e60e1c1bf87410e8e0f1419d835f06ba0a6c04c4ab38ade1d4c1508a12952707e43a88a57070a17042dc874f05422acc2bb857115261d32559c0851563295c557c67f103e07d2556c15110c215da555c28706f6194a554c4fb10ad234e43288a111a52a9e2e1861f051d2a963ee84289547141c12d85ac85e30bc45084aa186fe1ad254fc3c5153b0d7c1ae80770506214c0fa4a9b87ce0dc254cc1ed0a8e10b254bc48310e12a5607c8430952716e44528752952313e420e896694eb073c10b815c88ab13e420e8454945325dc2ac4459856611624a9c95310ee16b24aac3290a51234e4ba832d10ed22fe24189548c6b0e1435a41f98b7e1d242de874f0b661d4c46987451526228412c84b307ce1d1454888bf0b6213ec27f8a950a5610145148747001e29d43928497110207e42a6863512a52a563a2832312a62202549c5bf0e9216f43a785b30ea6234c12c84b30e8a073c10a88be95232034281852707ee16c245fc271117e20341fb899494531d141e183b90ee9234e2d987530b7a1d3c2df874911a61d3412c84ff14f9234e3a285bf0e9216f43a785b30ea6234c3a3844514512a3e44d8a8d8fba15da514c3e7071220741588329080e25b420048d38b7a1d3c3a288a10b661d4c2df874907ce234c2d987530b7a1d3c2df87490e8a2a34197832310ee28a2546c5b30ea616f43a785bf0e921d14294852b0a062034202830512a6284a469c5b30ea609642de874f0b7e1d242d9875311a61d041f38a758e8a16c4281880d05e227d2469c6b511a629d410888d294eb081c1bd845d0b7a1d3c3928a8d0e9621d414386f31132122c33a8a750e992a36392808b040e0dec2de874f090612443a686f311f619fc309881f076e04b436a80f304761c32469c5bd0e9e16cc3a988d309fe16cc3a985bf0e92096453ec3e70b61234e2df87490b7a1d3c2d9875311a61bcc107803706f61d3447d867f0bb229f245fc271117e16c253ec74504b229f44508271018602a2469c45d14ae1d1424881cf09161d2c3a687ed108e19d453a872504b207844694a8b8fde17aa544c28306b92a1e074843e950b12dc07687e6950701f404485c4950303fc38649bf884e26fc15d4a7f8c1a07b243ac28710e927de27989f694fb022c0438a430e4929de53b870c94f70cec3e844f788be15cc27b892c94f30a0c2134a77821a048441a489f8a46227c2954a75841a23ea537ca6f087518a615d84470cba18a2539c33b06b929c61df835e885f15142174a5589f629524a6c0850b9d06862958523034225324e0c0f9138129be01382a88c47000c3114a6d806e029a535c1b308fd21462138851069129a62fe847e90eb022c43a4a5594aa1682533c023087d299615280230885298e1c587d094c319fc2ec85ce94bf00941404a558e8a0efc52a4a5d882e115a52dc21303fd29661508a0494af1584392855b04721d4252ac3cf0ee921be248886e8167089c11680b2834714ec19c844b0b8a189413a4175834603840ba41bf83a206fa469c8d304e122663ec87eb113127460f0820490eb15a410480f913a2151c2a2887503e127462b480f913a1173622484470266173413a4a5386ba0d7c528c0250555293e1e183230811293601880830151292e042856103dd28ae25c8a2a92ef079c13d41cb83960c9c4bb4a498532291421f4a4787ce2072522c55306c1290e11b86d49483153c1b84a3d92aa13fc51e4a3f898a26e208fc11f130d28f61b485b09477109c2a2834894731c6451bc23b0dc528d6369823b0e1528560918a14946707840ff4a318156031405c487986f221e250dc78d143528be3dc891f0f0d28b6159877c9457103c4dc4a2992a616ba513c4fd0a4d152e0ee84110a95077e0ef83390a95064e0cb819302a128962078426944713ec2c585aa8daf244420885c68d331a6436b85de94230f9c5084a21883e050c22a4a1f908e1fac14680fb1175287619b834894371a843af85de94330e1c3bd4a17846e08d436840938dc6024c3274a15821e185a4f7c27704e60d221cbc3970521240648080a9069600c414849e1882227ba3b1c417090a10f2014c02913c2177a351c7910ec61a8c2ef4a1384b22202508c38d080523ae01888ea941f106c1404a0d88361102505c1e10422282612c8204940f1e7c00480070c951db63c5876c9217161c2c286bf000e242a502c4d90b4127ee4ff89fa940706c40ab4a01806a031c05444eb89c213ac4fe49ff89b213944fec79b0012001c00549fb8f7a1e4c26f8009000e18724fcc73909b21cd24f2c4e113c927de097844893eb0ca420249f38e3e136438d49f183ae267a4f7c0ed085127b605a809a92171afc2c28587121527ae01b815293d3043c30d49e78bb2028a4f2c4e70f79278e13f82810ab10e5e018801502ad0bd61a682f5069d0e5619b80af075a0e541cb49e184ee09cc1a74395866e0e541a649df83ba03b42088345037127761a7828d0b89) (ReplayFast.packedGroup 6 0x2c742dc87a285d30c5418b837306fe2c6a170c79b0626150418c852703921c5439486bf162e117417482eb062e0b842bb867f0cea207c3f58b210f3e2c5436f8745074e0f143c5808704721cbc079868c8e8b0c4c18b826f080915061748b290a811ca618a8317063215bc2b887a30f2e16c4561854d0406116a2a0c7930f36212c22e87450a8212cc17482eb05c22c9c4d280f712d21e8c2b78a970f2e12243bc8b170c2a1e2c55080f70ef215bc18a83190e5215dc33f86750bee211c4dc840b08b604bc5918152952f25a43d18b170ade0c4c18b8ae70b720dcc3c78401078a2c6230ac37b050e18542bb4969862e0c6444e484b8e8a15043cd8b2b0f2611dc25982eb06260b8418c8529035a072438a84f101ee25a43cb85711136196c42385f70cea2c5c2bb815706e62a5c017884b0e5125a63c98477062a0c6445689690f4604bc2b785b90f1e2a5c58b8aac952f0c4c18b8373152e0f142004b2b85d22ca64f98b2796421e7a592c8470fd92c8e01b86be8a831e6c2a082e909ae2b54590c317063216cc44e87a2963720743c545418a821bea3a2c2e905d6156c2ae89fb0f3d150638a84b30f360bac18982e10632073c2a085290f2613c4245855d0f2e08bc3a282390e5e03fc0eb8b1b11352c7e248811914e92c0e581860e963b160c5614b1b8cb6207c0f6820d0d7d2c663c5837f0d7d150624881cf0a812a5e3c5837306f62a5c3bc4b17841e1afa448c0f91122270258ac0cf079a1012589c6710e092c463dd80f90e6d1f763ee885a93171c144c5873891db043427488ec961f13542748008961b0a4c1e8835c96170a6c04a83609613009c13d482785ce209a583c5610c6a07c250fc089143d268e03e89a2960b163c56242fd8a520bf42924b038fde226a4b9c48312e51606143837b0b01217642e867e960315342d74953898a0a1c4a949918b16264257fc67f0cea207c3f5868c95fb037c0924afb898a03fc401499d899a10f2401c57b0ace2674401859895f3136c2668a0695cf15742068a8d13712b96281852495ab138c2688a06948b291421d4ac98542203e1df85a084ef085440741a384ee068a4e0c56b138129562b58a54949708345254825867620920d1c5450345277e2b489de954f2b0c02e49538aca2b52346c56d0d191b5e24489528b0315a436b43958b020e52420c215108118d629a863494bf154c52f4a3d84e62a9a46dc48314791a6636e869886a70d4c46d4a55841229523b8c4870ee12afe10a8ae4947f158c51f4a4b83ae292a0c3c1dd030d1fb623187ec952f2afc4254a9189262b2248ac4171229274e20b89d287b3136c1ec49a589ae269251ac20f15cd285e2448a9093ff136454b44eb942e28d226bc4d709d527ce26989fe93cb27944f9473f8b161cfa3b2c41d0ec9244e38a89128eeb1d143ba4a938b222a4a576c7a3000e2bb2481c3a7120610ea2fec5fd03d92bde08b81fe924f0af449380a695eb01ac0204af385320d822f7c5ef0b312bc61dc83c300112bbe2b58289020610b2576c7a30012186a0fac40d08c610a20f5c1eb0a6a07d2575c1cd157920860e68820869f0a1c1a74acb84a22b2a53cc4b314f12b2e0f282049083191409f848d159621021a9c49306a52b2e2aa813f091a2b2a574c3bf067a298a459c299092622ca52ec48714b92b9e10686f095cb213c09d81bd15ca006c0ae4ae580b6010c4274ae3956e010c0b04ae1821218ba12ec1e5027609741024a5f86ba297c1af4adf8aae0dc222fc56b01fe12fc22f4add839a00ec0b24907810e241a155c2ab06c52b6e343859895b3045c32748298032007441481fe89eb2b04294449f89ea05b424f4ad7820e045c3254ad58b321a2c320865514751fb62b487ec95a70d841af830105552b4609d826104092b3e0ae801b02c52b36254855891df079c4774acb840a058c01f87d6959300f408d8164958f0acc169480f84b20814138813b101d2b1612d85030b59117e206845f08512b0e18c83170b552b06250850c957f0b841898315055a0b3255ec03f02c920961c4882495770f942c685ae855b00741564ab983ce09f243ac37d08f221d255bc15d00d20582559c091010a1b023b8c4170236042413e84568dbf1b7c3b84ab1874e24ea552c5c10b6e1ee2550c33b07120f145294459891a1162549c5890b26281a540c58d1055295e0038098927715b449d4837871e20da52ac0f903b601ec0f846d7869e151421346358a7a151c552857685e30bc43a4863505e21d245408a570dae1d342b884610aee19d452a874701220ec43094a5595261d4417887490b821d3c11e870d01fe16e43a982a1108e226c2598a5510ad1b5e17887490b821d3c2dc875315261d4415088a4881f103c36b4a9f839e085409f894b0fae034c1384a9385e216fc3a44953930625d427f82fd065a254a178c2f11503083435a42f195261d143228ab515622adc54982f10e9a103435a8ab515662ac452b8ab70aee0dcc1bf8747067608f45408a9e85e32acc52b85770e8a2a84178880d027a1ad41c3837f0e821d1c24687e50566153422b42f18e8a0bc42db874f0916149429584f906461dd41dd8ab885e31d4c15087e50e8e0dec178874095432acc52b857715761d3c2db875305422a8c55e83c515421d1a55ec745101a0dcc4be4abb8e8a122c26f84cf0eea)) (q (ReplayFast.packedGroup 6 0x1f145aa8785090200dc2e087c909060c625aac7b716a72cd459f4b4f969e2d4611f87b6969f1a34189881b14c708fc5a0481b86fe022c2b8856f0f8a2cc4394c5c10f851a362b7823f0f990c4e34687290b060c4c3d285fb8b7e1eb2189c68d0e52163c2c185710a7a17ec46d881b062616f453185bf010a1d243da87ff166a184435c877d158f17b43c94a638cca235a189c5710d1a1ca42c185fb11b61edc3758385062600dc2e08785166a1f2240dc68d0e52162c2c6829f0bf6163c2c1854f103616fc3718749010a292c30885ed14c61ae43c9877c94c71214531838b0566255c1ed481b8f6e1bac1c28313005e00dc3c2848507162b1a2fdc68d0e52160c2b888db103614e429e852d0bf616fc3d8876101f207b430787ef147e08ec38c4b4d8636149a585c48108ee1dfa2fdc81b016a1a34394858d0b16163c2c1854f0a9a14b43db8751140e1bec3df85c104b223a407c84770f921e1442a84ff006e16c41b4845b025e054c2fd823b0fb22374390481b8d1a1ca42c185711036236e5a187c490371a34394858b0b1a0a7c2c785830a9e1534296881b0b7e1d2412c85bd0f6a120c46d843f087619ac53980e9096601dc1d3880291db001c092481b853e02d43db8751140e1bec1c28b0b06c61e1403b8095006e192c476872110362372394c68d0ae21ca43d287a9114a2d162e087aa968716fc3d947f38b7e2d0a394c7290d1a15c43f98b438f662294578c5bd0f690a7e152829f1587002413d47f38b7e1ca6346857115e22d0c2b8853d0a5a08fc39487b30dc61ec412c808501f221940f887b50c1e1fbc3cd8ac28e5308fc2b881e90a7a14b41c287f30b82173c3c08b110dce00dc04280c90e51173e45488a5010a07a429e852d0f06262c2e747f38ae207a43f987bb1622096442b847706760e2c2d7885507d20f3c2e087c309f62c7600480070c5d1fce1c2823f03d214f42968b350b82262c3f986e895e31a342b88b45168615c45788385163a2d32578cb4b0f66105c19d825910ae15642d7850503ce0fa45784b4d8ae217045a78781169a1b9a5a7c8a50f061ba45a6c03706252d2e1e784e510cd2d262828856963b15c42b781e905322c742e08b470f86215c26c8a05091e0e2c27d8ac9079e29445224b47882e12144448ae913e52c763d9833b14c60efc58e49d9810a27625a2c571047e2d0e3db87c51683229459fc5c10f911a362b787b90f5e1a341508b3c8d1b15bc3dc868d167b16fc3e6468d8ade1c3c3dc88f50d1a1e1c01b8929862624a259dcaa50f951a3619d868d07160acc2ac89af03ce0efc4dc861a9673106c2ac4b37853e13a422149b393660d8259ac2b309fe12244564b3383a60cb443443f9871a0fe218cc31915f22cb2598c53b0a7a2ac452c40bf87ce0cec1c483c5104a26e405f840294f70e341e28a7a965f0a64194848f05ae0cec54b836100320262596c4ff090622fc29182af06360af2595c81b03dd2ca627f84890a452c2e19d8299090a0e2c15982d3059a2c2c57a4b278012181a591c81f03d92c86240847d0f052c76159838b06760a64531848506c20f3c1e9876514a12c6e1c682b3142e1e3c1498aec9057285c4ff841707b20a74576897710552c6643b85ad162f140c02e4b1585620dc2587c70710ea1e1240cc8190f0d21d63df88750f590c4e29e852d0625206638487c110ea1eba18bc53b0a7a1e9440c87a5062e1ec2583c7b10fda1eca578c0070c9d2b8e3d283cd0dc10c5e1be831695871edc550c23d0e3125e646189790ddd2a7e20d864e900b045420b8804895f12bc0734a97878e210619d8a6285c30b844204a8785c22c3a52bc2e115e129461708a568daf0b8436b427785c209da4f2c2e1153d234e17088d2837f0b840df400785c2001a004c2e100111f5e17087d680db0b84036487785c221da4b6c2e112d92626170898891430b8445047e985c21fa2406c2e110190176170805c852f00f414b8ac6854713a409082a30885275e1be89d7133d24de243893693af19b418b49b986ba00941af464585c219124b4c35d06be21ac5284937882e1dc41a98ae2924701ac038816290f3270c30881ee8e2b06d430086268b9f1c542e748558a7214f4296835d06be01dc14188548fe7021406489d6897b14f4296843b087a0a0c07482bf124607b218cc08b0a7614f4296831888e714e429e852d01f211cc25e87f303e1212e3d187be863318c4315881f0fd60c6240cc66d133d1e8e07c82090a7614f4296808b10ea07c43c2877d0c22200443c478b8f7a1e2c3c1479b8a7214b43cd479f853a21c23cdc4bf08e626e20a7c483099a13e422a84430a4a04bc07481ad029d1e5e03380408f2700dc052478f89120ca4166478b90ea1eaa2fec53d0a5a17f40ab47798ab20d741af8745804a25da397c9e50e4213743e4472981521c5640c81f08df71eb437583d10782281a35fc3d3077e0f3c36f468d883e154c159838b103a26bc1cc8a5e8a8319d43f5867f103e14ec29e852d01160c6646881f105062a1a18bc28711a10b86590879f062e160c170431795860b863d185b705c10c5607c8b068627032449b42e185c21584397855b04721e7a175c0f303d50b8618c83130a821e6c170852285d302140f542e18a821e6c189831905c21bec0e7852685c31afc17482e10f1e0bac2df879e85d7) (ReplayFast.packedGroup 6 0x1bec09f8259052e085410289370aa217f44528af10f6d1bee2df814f02c61bec0f4813f04b208541028551114a2cfc2fec215027e096432282050aa223bc14b833b047e08f42fe85af04e2034c1f4836b00ce25a40ad83cf000e04aa387c555027e115c5678ab88df7121c20b88a7027e096410a8473040911662c58688852f04fc19d838b0566123422c837108ae1d941f485a90aaa107c4f18297000d0b0e1af82c306c514ce2438417114e14ca305c3cf0a81173e2e787bd08ea1e0a2e7c47b08de1dfa299c55908e704fc55c8a5c87f30d0435f86fa864b0a7c21f41638ade1ee459e856f11ea053c10a813f0e1e1ee4192848b039e058c0178928864b15bc59d431386760e2c586414f8ade053c38485710e06096418983e7110216c42c184ff0e0e16f43824313829e1bfc2df814f0dfe15bc38482590ae21c0c38388650b821c120a7c31307f20c940a78259001e15c455d83e7110216c42c584730f461ea2239c3c30712295c003827d1039053e192825906260c941fc85710a66053c04587a90b7a1e2a0a7c31307f2053c19285710a660f9c2d888810b1e1de4239878b0f520dfc2e7860a8f170c4c192814f0a660f9c2d8850709fe1e2c4068a108ef31eec27f87598b7a1ef2299cabb03d20f9c44083890b62162c4be8759019e29442a783e707121de42998507101917f62c58b48864b053c1fc83130ade14f429688f50f8203e43c78325078e0ee4376808508e607c43e58611163617f23c7c56f029e1f0423b80f911ea0fe418987af1032022c1bf838d056611cc32987cb05061e3a192c56f08ee23d41c483250f360f8c45e82af05661e1c36c803708061004061831b124d1e6e2b7838915da1e6c03b808506ca1bb417c80cf08111e6e2b7838901f223d429e852d08e607c43e58611149e2c6c2f680c30f0e1b6447b43258ade11dc07c88f50a7a14b4192847303e21f2c3088a170bfb17b43c386d90f250c9629c853d0a5a01dc1b282831125053e0a78259029e17f42c6858b0a9e15c41fc831303d20c94007879b0f520f9c2d887a389fe1e7e2de87aa8f370f0c1e38389053e1a065288360864b0c4c0a785fd0b1a162c2c7857107f21a04045837f0b9e0c94305c6e70e9a033c3ff8a110c222b1c3c0432587ce16c428384ff101a182c2de832513f91a0634083e70b621ea43b68507064a2034202468187120a7c53945fd8626284c0a7453386e2100418f82b0897b0f0c539414f87f20c4c2b7853d0bfa12f43d7808b06fe003c2e786ed019e053c3c380371399053e1c6887b029d12f62b78533097a1bb2299c56f11ea14cc3c380370db214f42968085165514ce24282b30a6512f62b78389019e2a5c1e387790db212f22fec56f07f20c4c29e85fd0f5e022c1bf800f0b9e1bb4067899f0c2217b43cf86810f351e7e2b785fd0f5e022c1bf814f0d030e343c98786829f15bc47a840908060f8c3408aed029e1e1a2e7c53b0a7a173a3cdc0cf0f5e003c20483231325053e01b837f11ea14ec29e899f0c22183c4c98801123a2344141814e897b15bc47a84170812100c18d83e315da1a043c38481006e264c24184cd09791a0646c832b028a01722fec56f11ea105c19d83890ab2264c0f384830c360a94533836087f30c4c2fe86810ae20c643e2825907ce220455d85b10a9e162c2838a07101a1de41fc8b0e8ef30e24490468d871a101a340c3130bfa15bc29e852d11ea1f343e080f908ee1a043d7881901160dfc32982b3071a07c4141860f0f1e1fbc3e5879b11f91a061e2833b071221522fec53b0a7a15c42fe868101160dfc50985830b1616343e28a0704b20f9c2d88507101a0c94558860a864b0c9402e46819426153c2c1858b0b1a1eb4503829f07120f0c1ae45fd8ade23d43e6841705420dd43d7808b06fe1a043c38481006e08f41298723074e03cc2fe8a5903661f2a340c2a111ea105c415848511b20acc4d5868109a61e7a1bac3c506760e243bc43198b06284a189c53b0a7a0c4c045837f06320dd42df86e30b9f0edc49d43758626022c2b8853d0a5a1e8c1ba85cf0f661edc3d8825901f221940f887b50c1e1fbc3cd8aa08b9f1e8c18c831306fe022c29d853d0d1a15c4189831906ea1fcc3d18341102e2c3c2e085ce8fe7022c0f4853b0a7a14b458887f30dcd205e3d18b4106ea1e8c18c8313011607a429d853d0a5a2cd42e0898b11521fce4e481f086eb1e8c189837f011615c41ba87b30f6e09642c188570b5e14141f4854109ca219c1d382528a83001c004864e86eb1e8c18c831306fe022c29d853d0a820dd4346c5830d1a1baa1bac81b06fe17041ba88a50f910dd6045856f0a7614b459888a90f0626b440b83748a830c4c40d831906260dfc045853b0a7a105c24285410d1a1f8a3d1c31906260dfc045856f0a7614f43dc86ed0d1b0ec449d431986260c642ca868d10961e8c2df87b08d1b0c4c18c868d06fe022c2b881e90a76212c3f9854d0b1e162c2c685bf0f661df43a48481006e1ffc30885bd0bc220043da88d109fe120c11d8b2d0506288426d88ed087d1fce34685710fe5212e18c868d0ae2212c3d98b3515e1212e2df83188d1b15bc4c6431986261a3418c8b4f16a2298c2c18b531095298e5a88a63169f15c411f87c494c7298c34643198d1a0c4c1bf8571169e15342c1858d0f6e)))) (q (q (ReplayFast.packedGroup 6 0x6961e28b9482e708940d2817296a32d442154b998fb219d45cbc3850aed1a3e1c389848beb008c04c43b38fb607aa024c0c9076601220c2c037014101262b184c50af6166434785f30bea01243fa8169035e06125cac38914e52e4e17282ef09e12e461e2835c971f11e451f4b8d88ea2b4e106838711a911662488ad288ab0d8c22c84550ab1278e0f089e295ef07841098af68c3b118430e49a790f6269a5c5c8b1021e048c13e4b8982322e1e2488164970b073c4cb80d1101a2c642a88ad081bb036406e8204970707841088204970303e40ab463b810e08dc375431386260cec31d884107820a2a5bfc4db0a552df609f89170aaa115a3c7c3610f1e0d7a5bdc5670ad61efa4bec38912f92cb655b8b2d02b92d5e5ab866296ab0a7c5aa4b79821205721e8c3d1078215025bbc583140907d607f81f4948f0e2452349a5805e029226bc4d7134a133c38f4899829e157c1bf8475050e15dc44c86749207281426c87e9091e240a58ac39116292c5e19688f2961b0f9c541c877162e16c2445c4df1619066e0b4819a8baf27cc4fd84cf0f7912764458449093a175a346c32907ce1a324eeca8313b924ee0eb893a96eb21ac272887096e7137c36f4b7181fe2dbe31a88d496db23942bb4b6b866e0d325b4c0eb0262061a5b3c6eb07961eda5b2c9890a4d2a160df8a8481070224041416b83ba05ac44a4a85807e01ca50ec213161d09e650e8279085a2a142134a938a9a0f6454949cb939629be537843c96c7161c1dd8a04943b0eac50e4b61892a14a25afc9b906ba2b0e1498ac296bb0a6416982cd00d6010400d801914912d6e03d80a295cf153c2c2858715cd2d6604288fe96af207c0f548ff91fe07aa31dc5910d11016602c863b06392d5626d843a96a7025c32745938b2615625a8c28314e52d3e1ae89b904f52d2604b800a968326e404c499d88322672573c29f06b92a7620c84cd1111224623484610efd00b6016802b0895185626184268517001c00489e281070a2c1a540178106005a25ac4750c2910be2b8842e893f12d424f42898ad62a7200bc289002d18562ae8614885f1194573440f8ad210ba13cc279081d15fe2b58890893f15fc24f48d5829e235207dc56901f502062b680808a63105c298480589062012538c3ed14e12cee0a488488c170f14305472f884a1cba56ac4e115a92be626c8af886a315141a8408181022cc60ed81ee965b06dc02e4b2b8966148a593c007164d2c6e2c285870dbd26f601b8154809707f458740338a5214ac267850c802f012c0808033002e26f2587c495037e2af409d815c957b12540df8abd00b92c361e485a095c3124426c87e908752b6608781230015186626c87e910dd044630c8111020e045c30b46198dde047430c4887821e221a30cc10b0c312b4e26e852a958f00dc24081569577006404d484d8a5e21320d3c1a70a192ae604380a2832b06542244ab1805e057a468ca0511a227fa54ac4cf115129c61c2897b0d81299e2f082bc94c715540ff45fd883217f2496c33d14e114c6243843e88e707fc08c8472885f1954320842f069110c6230892c885710ac298843094bf15ac54a4a5d83d225a252bc121021a09ea07dc0fb14ad182e1df860a94af0a3421647dd91f60a1c3ee4a4f850e216a50cc0ff03d517762ee867a9427157c2ae87a693af157c2b0873093ab10342328a3e939b0a6424782cc93930bdc51e49c38276056a4d5c10715b126362e285f9026925fe2ad855d0f7d25a62ad85610e7524a63d889278246043c32746578ada1f643f586569243137c4d048f789b2123c21e48db85e21d2a468c301112727fc26c82a9004e2452336c66d03d511ce0ff811715a50ebe20f83ae8633006c01382d0829f053c2b883190d8d094e2aa813f04a611ca42ac3cf11510c6642a814f11a20c6412c86cb07ce16f444985b08633234418c885491a323440a786c311af16fc36548d190aa053c2c186c3114a22f62e086c89153001c0048648912713fc364487b8b16163400448558ade053c366484b865a25d2415c8a104e1058e2c681629037162c4bf481983a614aa40bc2a5024211023f9c31b057d1e8e2c689d48f37001c004861c8f1f0f0414f478b8b160a7a29ecb190a5b148c038c0710a4911562c6829e875f050c22b43538d120a7a129c48706a5053e106814e839b2afc02e416387d216ba0a7c14f02c607340b1814f0ade23d409f82e1075e1ebc1c482530f9a16f43e5848b08aa2afc406852d149e0f8c576452d85c2122c55f880d042a04fc32287d3159e010c035840684a715bc1d787af11ea0a8412943af8ade053c47a82e1075e1f043c3853b0a7a275a1d7c215027e0b8449b41cd87ce096410a85af0aa22b4402e880d039a265a1bac11b15c10c5e1bf8a18852f141420e845a84a7058c1ba8555078a0e2419d8559083e297a0b1c2970ae2058c3d487b301160dfc12983af07621f1411f86e682c70a5c0a78163027e0854170877d126e0c5a0b1c385052e058c0a7813f04b208541028551114a14b43bc808b04a60ebc59f47798f3e1eb2296c14f027e058c12c8215040a15441c2853d0a5a2a8c11f864500ba09c4061806702b603a40f688d70df7184404289c2852f0a5c2b887b311b615c41c2853d0a5a08fc3738085019221e22fec4d308810a5e0b1814f03d2) (q (ReplayFast.packedGroup 6 0x90c52c87810d1e1eea1bac0310f660dd427a874d04ba012439b856106321b1c01887b3029e0f1411f86e714961f6433a8645017e1f0c41b8781070e1a3c2bb87bb08ba13642e1cae1140a14ac17c8116817f012401887b30b6e02fa27ac0310f6608bc1bac7c50b7a16cc3e18b850f8d09763d4825d06ea13d22dac4d90fd2210c4e544f584ba00c43d984f50c321f145d58031170a1eca27ac6c706fe012439b85610632053c3e185bd0f8a13d42bb895d0f8616f43e2825d0b6e17543e380310f66124c5758877110113d636380490e6e0c6433f881f07bb27c42da425d8f760f743e286c7063200c43d980490e6e22643c0825d039e0ca424a852b10da20b42678495039e00c43d98049170a01d428687d7109e23bc587803d025509763dd86c706fe012439b85610632053c3e187cf0aee19fc33a881f108e097410181c30e390f7636380490e6e0c6444c878107ba16f43e143dd80921cdc00780310f6616cc1ee87c684bb1b1c18c80310f66012439b89f10e9a094412e880d04e102fe05f87c686331b1c024820d0e6d080e2b5881101fe12fc306403180621ca20a6c41b03ce156205cc1d703d900c602487370062053438180f90ad6053c101874d03ae02e40f687d90cea1a3436340b9829a02e43814203845e2eca0a6c14d0f021b1c10a81cf0062012439b831904e209443a681d70406170c5c686e701fe0e0e11d871c840708540e7831904e2095c4cb820309ea00c40a68215039e0c6413880490e6e09443a681d70fae1e04363850f00d62e945c642038fae08540e7852b0406248a18cc6c7029a1e041c1803107da0c64373896d0b8601740e7850f0f021b1c10a80490e6e019c0378ba50a5612cc352c20d08ea18d45c645c38d8e05343c0838300921cdc018856b029e117410685bf0aee1f1433f881f149616d6117874c86331e0436380490e6e08b411d874d0e3a08ce0eb80ff1719053602483ed0062109410a814d0f8e073c4cb825911de2c3c5d98495047e08f415080d3025616bc01f832d004e0c641b482d6829b08540e783ed0b46035c138814d0b6a1f1411f80d2829b073c03ac32d00b6125403a40d7842a1f5c101894a80eb14a45608b168063012439b8075006102e6024820b0e6d01d610686c6809b04dc5bc403180621b9c11f8bb280631eec02487370f2a1d9c3528b150f02123c2b0888d0e061b1c1c280850b7e032411987c509b208bc11e874d0e3a075c52589310c1218442dc8031029a17b42f887c714b20e9c05c80bd16b602bc02680750f5222245648b4b168501d640085ed01e6075c0648085135a240403a85450c3e035c2e1488d8d8e08540e780490e6e158458a8781091e0e1404285bf01921f1426c822f0a56149458b874d0642075c08b8931005e16e44468aa70f8d2c562dc8b3b0e0612442df87c509b2073c292852b056e0fb43e38a5909f60bec58e8ac907320e6c58a4b3b856e012439b814f167615841c085770cfe207c5d788130e3a08f45d9c5bf0f892ebe024873703ae16fc3a6822f0f8908ce02487370ac2053c2bb867f103e07bc0f581d701e616fc3a6871d04661f125acc383006e2d625a1c41916392c36247888891d706cc475496d80b6034a346c55d08ee2e5a317c68d12da0f7208bc5870b0a2c7206ac55d0d1d012611c87c5009209645d54049809208e43e281e1042207fc5c180dd0c5e045c0a3805b0b662c343e34049809208e43e280d50b661f1c12c8b83028e016c586c5bf0b7a1ecc58687c281ab084404dc5b30b7e16f43e387b3170a1f0a024c049000a08dc04d4049809208e43e2404980920e245a14049975e08a411c823503fa1d343e2871d176629cc5d580970c5e035403b82370dce0cec363821103c21e543b386a504b22e0c47780e30e0615645c78305078611043d987bb01ee01225d9c2390f8a2ecc14982b10b661f1c5238b4297672ebc04b862f067607845d987c704b22e3c5c180e30ab12ece11c8bb18b661f125d7c33b042207840ff836106be08e418087c51612269c5d543d587aa0f8c4128585099e1f925d6c29314e60f0c2dc87b2975716cc3e34b8f8b1a162c58e4b71899a136c0034a87950e28325a8c385070e1ecc53d87808d030ee434048df908e1a1c46f4b31891213e4292407b80f62cc2075c0eb01ea1f9a56ec14f03ae15f40dc4a6382362b72387c48b0e1e245a44ac2a50246298c22045ef8ac617bc4ea45c98afa087444a80ab015a1722566cb8f0bdf13142f7415982b20b32561c58b159a16b2412c29b1585090e121882490d715842ae87348487222c1e2838f054201dc1218239017e1f2c39e87e510d612cc117823d17521d4c39184d303ae1f042b580ff03e6183c3f7846f16a121ae1e2838f10d629ca465c46f16e1129e2a9842116bd091621084a701cd090e1e2838f067a1f444dc82ef05ca222c15087e509da090c122809891170f141c782a10fca222c26788cb17530024003827b04fe0d72465c38f078a0ca44654ba781e60542408c56b10212e9607480ff107a05925d1c9c9085926f623b857680d301a4168446d88da26f2429c56b10a607ca112c0f304492e86196852890fb0dcc43e4b9f8d5e08f411c86b10d66075c0798b9a973b0dcc1bd8ae70d812e6e4b588d490ab0efc42a48ff83ae2042442c1e104262212112c03711fd) (ReplayFast.packedGroup 6 0x24564a186ff0d8608343d2808b029e1edc48c87b508fa234c1d989430dfe24543db49198dfe08343d28561029e24644918973847e1b8a48cc6ff0f4a0dfc46985e308ba11ac3b0877d09b21ca43c08765075624642d0823f07ae009c4bb839b0ab1250e361820d0f4a0dfc045814f0f6e250c0e7823f042a1b8c1178749149618443ec85ed0cea234c22e895d08c211a43d8877d12cf0134548864e92bb26941ba4083876a020a4a1c7b50d861e943db8941154a09643228215041a0dfc04582710186271a4a0c1d7126f08bc3a4492d8fae09c2491c67f103e02441758aa0923315342c38585122f0f642a0491581e62a8222fc90508be04bc39b82969213134c433490583662e9a0fac56b03e9240e11d871e9203264c3e448f58b7e1f2246cc14f03c21ce2469c55f06fe15da468c1d701e622fe2408ad2916f0e2c1b848b1810a2422456c583029e278c31b46f584fe09f41b98a9b0de922ae0f0828a914b122c09f84528ebb0f842d346498c9209ec13f837306fe1bd45c8875c84b7140c12d85b091270edc2b28091088a07cc30887e110021a2c426c84d0b3111162a18549038d045e222811680eb111403a41a7888a069a018cb3100611c3e3878030911f2e2c018488d888a26c2440cb7d006121c65ba8030806711140194865923200c2425c917006114c62988030909323440184845912600c2129c2530061210e5a38030903711145834811909600c2402c80500611fee22288f48fe3206c01847e9965200c214bc297006114ce29980308fa72cd401847cf914a00c21d7c3af00611f1e49b803085c30b8401847c5915a00c23e1c97300611dc63b880308f772a8c01846d78dae00c23d9c9e500611ea64b380308f2b22ac018478190e200c23b3ca1700611d9648a80308ec72194018475593fe00c23a6c8d300611cfe45f80308e6f28b4018472993a600c238ec76300611c0e4c180308dcf288401846c78e7e00c230cc7650061183622288488b8725d4018450d928200c2284c9430061141e45b80308a0b22c4018450191b200c20a2c145006104f609e803088a311440184139827200c20a1c14300610ace159803089ff1404018444f889e00c227cc507006112662828030892f13e4018441f883e00c209fc13f0061122e2458030890f121c018448d891a00c2244c445092d12162428030890712240184147888a051a22dc4450a11115e22d803088a7115c018442388a600c220ec4450f9d105e27f803087bb111421143d5883a00c21d5c41700610e0e222850c8563111415843758fa600c218cc48300610c1e222849885d31fc422f4269899a148a12ec1cf092214aa0ddc3ab16d50186556806102a502fe1bd85e2813713142b385d1120a204a024c1bb15c900c602487a9006202fc3e14031813600c43e380490f52085412e8bb0822f06ac286403184b200c43d98269022e20342818a7c84d300c43d980490f520f0c1ba411780621ecc024897d0f51012604d804904d60c1a024c1170f8a012439b85b30f8e16f43e182e9001e026c01887b309b613345c78b1d07ca220413487fb10ed0c1e08b87c50d8e0c6402487370ac2053c18385b30f8e16f43e1837f0aee117401887b30a561d54191887706eb2e3c4404307822e1f14363837f00921cdc0458319060d0ba608b87c50d8e0dfc024873701160c6417483078cfe19d440f84f50ffe0f52174c6c7013609ac13680490e6e0c6408b87c50f7622643c0800f06fe158401887b3029e15dc2d9845d0f9e11dc3e38843065227d44aa8703111e0f94250805d163a0c1c5424117822e1b1c18c804907ba1cda08bc6c706fe0c6404d80490e6e15840a787d90cea15dc08b87c308fa0ba208bc0490e6e158418c86c706fe053c3ec86750aee11741a0809b022e1eec23b82e9842a1c0a08bc0310f6609ac2da409b80921cdc2b083190d8e00c43d9814f01361c0c1ba87a901160dfc1c1857708fa11dc42487c30f76211438e80f305d21f1426c87e9025a0f6430881171002240a174c09b0e06012439b86c706ea1ea42b0831906fe053c1c18577109200c43d9847d05d21f0a27ac3b70cad0dd61ba809b04ba1f1405f87c300621ecc1c184f508ba212414c8b9507860ee454e8b1c89eb012439b856106321b1c01887b3029e15dc2d983870f8e18bc3c043838cfe207c024873701361c0c18c86c707061b9c0428a4b03d61d34079822b0e390e0e04d870300921cdc2b08319045a1d3446e838286eb012439b809b04ba1f1438180bf0f86158418c86c70f762c441ba867f103e07ac05c808507ab1d3411686e686eb012439b856106321b1c01887b3029e1a3c3c082e98b6618bc3e3425d8e0602fc3e180490e6e158418c86c700621ecc0a783c504ba1f6433a82e90f761a3c3c083d517290ba6381825d0fb219d401887b3078a02fc3e180490e6e158418c86c7029e2d445028ae70aee0e3c424425d86321b1c0248737047a08fc38e86e7037b03cc17440bf8b7a02fc3e2409b84ba00c43d98375101a06f404d87c5078a02fc3e184f509b212442e144f589ea1d3412e86c700921cdc01887b306ea033c3738a4b0fb219d404d87c5017e1f0c306823d0e3a20340de81d70f7603fc5c68781071e12545d68955108612840d48b1d159e0264496460d80621ecc1e280490e6e158418c86c7029e))) (q (q (ReplayFast.packedGroup 6 0x4a406f87330526041c1ee813701be1ccc10b8201039e056c53a8495127a265a149c7b10526037c39981290e321b0c37f820f085e050c50543dd83c6041c52d42938402037c399812903c600c405a859506e61ae419d83dd05260d741d3863f07b60c8418282010fd21c6401880df0e6608a445087490a5615ec24a85ef0dfd18fe12c863e85270cec1ad829310f6156425383e910290f760f1835f06c2209c1498825134e18fc13181fe825302d406f87330d8600c42ca8b530b661ee409483730d720e1c43e833b104e0d8414c829b104a11fc4ac8a8107ba1cda094c91b006216cc3dc80df0e66078410888031356037c39981e10422200c12c87b116a6080436187190dfe04a4107842f004e105c3e785b106d619aa48dc0df0e66078410889271005245e10080df0e660464248821710061554453847e8e7f08042b785710f721cfc20b825906df0dbc2d8491591661df2401cb5303fd1fd624988e08fc300c42ad85990af608a43a446f58b6600c2189c8a1132d037e36180310e3207a410687f506e625ec35c87a50676037c37f80f30b7a1ed4189848f053221041b0807703d61f84345880309662c342218a6515f90c4e01886ff0b7a1ed4079820d0f6213142d987b9122e2c0c3e940df81be08063db87b481bf0dcc35c897b0f4a08043f0868b0c1e1fbc018856706261ec442083a70b661ee406f84b3099a136c2cc85410af618fc12a874881bf0dcc4bd87a506761ae414c8361092a2c342218a6501be1bd2401c0310ace0e9c2d987b90b32200c2bc87491632097c31f8b32862700c426280ff05d3226c45942018d86083401885670f6e1ed410087b101fe23fc1744201892a0cec018856703d20a641b0807703de1ffc0f581d50e9203a442f854d0626026400c81bf161e08040af47f580622bc4361820d0062159c0a78719122a1bfc2d987b904b2245c3ec86750aee178c3b0846b0efa0eac3fa87ce922f03cc018856711ba0ba60f58749010a0ba248ac6c3041a00c438c88610f62131407f86a516de1df4482c461116704fc10a81cf12961f5c38748818b661ee2430c491042a073c0268861157e0174531864e90c308540e7849112cd20e601885b313221ee23d9c30105f60b5a1a3c7d90cea183c3f780310ace053c2d98577085617443dc83a7068e1ecc30547f58fe2163448b47b78b7a00c23d9c7a50a9e0b1a305c4170b5917f61d585588b4b2c241b044ed876e254a23fc1e30c9d11c607b847080631edc01882390e65117e10786c2886f13643b242c58abe20e42bb4113882e16aa018c7b7122a260c0188113077e161c2d08719058a1bfc22f894105ca143c17784ed08fe2ba419e85870ac2053c35c85770cfe207c0f7807711920a9421b8a2888ff0cf42c384670a65117e37f833d077e161c2b087b50b42281411f822f09661ec43a480ff11fe183c3f7889b058e11d43d9877c858f2dbc215837315110b1619e83bf0b0e1c642b0814901e60b143da85a1140a08bc25987b10ec22dbc3a4837311ba0d7430782830fde297a162c7190366143c07983bf0b0e0bbc1728561029e0b1416384ed0b410b1e19e83bf0ac2053c3e8829906e6232416380770cfe207c17542e9845a1b8a018c983122a00c43db42c58d861df435c847f10c2178a018c71900621bfc36182c50cfe207c4b98a4b126d0b1619d82150d8608342b0814f058a1ed40e7823f045e1b8c3a4808514961824308865d0bda0ba41b986b9013a0b8424a8585099e22cc4e38b170a4a1ec458c84f3081a26bc157844685d31ed419d857712ba11a4230877d0f62175c1c588b301390b1610a86c3041a15840a782c50aee2a9422e846708f6096439b8880858b0cec361820d0ac20dcc35c809d05c216145528941047e215c37184a1010a22cc0f782e90f6100c6361820d006207542a8855703ca079c3a4864f11a20b12163c1490aee278c4b042c5847e1b8c3be829b0ac2237430787ef123a182432e819f001a03cc0a48341029e0e2c04e8361004617f43d88761058a215c22f84fb0f690b1635087b9135e15f41578737081a216c44d844b088e131c09885a5147a02b410e4031858a0524361820d0ac2053c018860b0f6a272c3ec867513c60dcc35c833b013a16142678ac30ab226bc254826b0a4e0b1c292460b858a03cc361820d0ac2053c23e81b31396183c3ec891d0cea11fc2db85770efa1ee41b9833b158602763058b5e80631b0c10685610062272c23e860f123a246c482403181e60524361820d0ac2053c0f487b513961824308860f0fb217c448e867513c60dcc35c89d306760814450812f04e208bc0a88153047e030c3a481b1035e0274371803107d72d041af40318d421d7c3c683a70c16167c3fa818700610b160a486c3041a15840a781e90d421d7c3c6824904b2094412b87d70f721d2402f83eb03ae237446886090fb21df40cf86750b6e1ed40e9832d13c60dcc19d83710e6e00cc1628a7306c20f4c3718099001a05aa071c0e30409274e37f846b13a61d824f1c6ff0aee178c23587610efa274e14c87549397237449b49c788d211843be88b30f6126c626988b28b93122c0e784cf092e14920b5c16b0b91269627281091419260e11e87b68227083436141058226041432749758d86250e52589238fb61a3a407c587101d246620b848b0a79) (ReplayFast.packedGroup 6 0x342b880490dfe11ac0b381c3020a00c42ad85770cfe1764097815f0676013415289770d86069c052864f0dc601dc086841b02e21e3a118c15f067604141b08077014a1b0a0e1c1050062156c2bb867f0bb2207c02686c3034e1b8c0e1824f04621d22127c0310ab6057c02687b70f6a137408280b90ffe03a403b8441127210641e841c382be0e2c3be81050062156c2bb867d0bc20a0c15f835706b200c418d815f054a25dc19d804d0f6e1ed426e89890a5610d42d984550f71069e04280a482cf012437f815f02ce0e2c3be86c3006e003423581050ae200c42ad83730aee19fc2fb815301d211b40d6867d0bc219cc32e804d0f6e1ed426e836b034e1124279852706360afc14184410a9a16ac44041a782be059c1c5877d00921bfc3618037001a11ac2b881050062156c1b985770cfe176405280770bee054c074846d035a19f42f0833b009a1edc3da84dd0816110414182a506ae0afc4bb831b08aa156432785270956069c1c181a90c41059e02486ff001a11ac0b382af0ae200c42ad815f067601343db87b509ba04140e1877d0d861ae401b85770cfe19f42ec85f70bc211b40d6824f05060a9415f831b0a5610d4052807712ee0d7c4ac85590f1626ba127c33b1365070e2478b5c82cf00342b8804d0f6e1ed426e815f020a059c3be848f05322c341c5811f130e2914205873301d201dc5ab844a82cf012437f82b70d8600dc02687b70f6a003426e81050062156c35c85770ce619fc33e865d0bee1784226846d057a13cc0d68b4c801b00343be87b1081a012437f84650062158c3db87b5020a1e343af86a10912070c39980f902ce19fc33a881f0bee211c05c89c115de1d2425984c3096e093c0ab8153035a04c4292852b0d8629543f3839311021edc3da858f09f62c641938540849f012437f800d02f31df401b86c282cf15c43be80310ac6041434786c2801b070c361804d0f6e1ed40e4845f00ee1ec415b840d00921bfc232803102be0d04082873301f206740f587490c1218442bd81d7033e17c42bf88530b6612cc26185970f72096441c863f016a28c42fa86410132003400f828f031a187c0b381790bfe086c0c7824e8c83001404c463f946e013222fc7b1009a08d439986c3033a1d242b882b7081a012437f84650062158c3db87b502be04143c686a101f2075c05c88d50afe1824308860f06e619742f887ef085a16cc14185970f720d94335825910ae2c6441c84f300be0f442e686e3010a28c20afc03115e201340bd8a3902be0bfe39981c3846a0132032c06505fd057e01887a5076e0244361804d0392053c0188565020a012437f837f0b66184c2bb87b908ba1d8423584dd0e050416024845f0dfd012602680490d8608341b7404980622bc4026810510c21ec431f80310ab606743a481290dc601340e180490d16085c39986c3029e292c32086090efa197424a803f065a2044294815f08c210344fb468b8092016c43087b10062156c0ce874902521b8c0268abd0efa1b0c32ac36f0c83053c4a140498c7e012402684d109c615042c68b1886df08d43994049809212543be848b0ae221843d880310ab606743a481290dc6013411a89750e650bfe17f833084031f6c52540498c7e067402681c300921494100852a8527207c525420189f60174032806b031a239c0af419d84560132094c23b0099037e473818c8127078452d404d81be1ccc10880df0e6600c402681e1040a0964440404d806219043a4857b033a04a406f8733009a1e94100814301260edc14985b30f72105c12c836f0f89190606f82290e65067639f812900ee1b0c06f8733009a1e941bf82010062156c38c86a103fa08a411b87490dc615ec1db87e1033a1cdc0e3868b0cbe151432086550696200c3d8881b08c210a4146877d01de068c24a812f14e9200e02680df0e6608dc094873f042e08040e78abb17111f8606f8733025207f410b8201039e1c6401884b3098a1ec4248843d0a9a16cc29287f70f72140c553473f81be1ccc2b8812900ee1b0c02687a506fe00c42ad87190f1a1d7c35086ff041e11ac2bb86730cfe19d432e85d90be617dc3f581bb0e7e12ec2648229046e1d2437183b71402268c1a68a31143603ac2a281330326112239fc0df0e6600c42b886c3009a1e941bf846b0ab6083c2bb86750d0e067239bc6870fd60edc426419d806208dc37183b70fc104a606f8733025201343d28201006208a411b87490dc615ec2d983b70f7207841088259081e0374102819d028e105c149836f0f2906760ce896d132d103e0f0821103fd0a4e361837f04021c64018845d0632120c3d889530ef904a606f8733042e08dc3718a330062037c399804d0f4a0edc38c86c306fe080407481190f6213143f0868b0caa103c44d82871229013606f8733009a08dc371404d81be1ccc361804d02521bfc10780310e3213143d8873f0402156c0f082110526200c0ff841b00ee1cdc3be86b90f9f00dc47185e28527037c399804d00621c642628928825300c438c84c50f6212cc10080df0e6612444438916809b037c399820102520a4c3e781cf0922085c02647cf81be1ccc10082930252043c20d87370d721df4018873f03c61b0c2ad86ff041e00dc2f1867f0bb208444da4737891e217a149c2930c7f1bd43dc43dd820e04e42458a748527)) (q (ReplayFast.packedGroup 6 0xf6a1e4c3ed07ad0cc61f6833086670fb4199400d880e00321e3c40500190f16201800c8787100400643bd88120032068c0d100190eee1f1800c87730ef40064393877600321c7c3b900190e361fd800c87130fd4006436f871200321acc38d00190d5e1fe800c868f0ffc006432f865e0032195c3f700190ca6195800c864f0ca4006432387e6003218fc3f100190c3e1f2800c85ff0f9c00642bd86460032147c3c30019093e1e5800c84870f240064231863e00320fac3c700190336066800c83970f3400641a5878a0032067c0cf001905e61c7800c82e3069407e8777007205e4006817109061e642db87a10baa1eec4068a1107920eec0c6849907ce20ba0b8c03901fa1ddc0bc800d034a05c43cc85b70f4217543dd880d14220f241dd818d056618620b8c03901fa1ddc0bc800d034a05c437c820b029e0ca40d381cb09fe203448f818d047e067411e86dd0f2225e435e809108ee0ecc46941cb8652070e4508528834f125c46041a581fa1ddc01c878902f200341e282430b6e1e642418837101a09bc27f8954833b1394394418d8012001c30141798b7217043d0874d0f3105c601c80fd05c21dda08fc54f0b0a161c04e41058566114a07ec6bd007204143c4837b06160c3408f847b041a053c469867d0bc20aec1438791050619fc40f808b01fa1be429880e903d5041608f8105001a00e42db85bd0f421e742c183c50f7620344be411f820a003407e86f900721e64245811f0f42105c3ef8877082e29f208fc11f02530e1c35e411f8f32053c01c856101fa1be4082800d023e04a40af867d0bc2122c186830b0b9205c43c8847505760a0c14381a50f1105c60e785b515c22d8c14f4129891615dc2d984750f3a1e440e78ae116c6172414f85b4820b16e409487a10072105c2df88590f3903f62b0830d0616053c10586bd009b12041c38037057a17742bb404986220c34185840d08c60a1c31440398092151c08f8039001a03f43bb814f0ac20e0423485770cfe207c2df879d0b821e6411e804d0e26204c37c40fd807200340408049081a1e44082878901fa1e6401c800d06ee047c2a3840b009a23dc37c80e908d62352082c039001a0124206879108160414094c5c10f31041658684d9010316fc3ce4039820a1e8407e87990c5e012408287a1023e10542a385610eae014c34e8311061a0c2c0a782b10eee11a4523878911f60dec339867f0cfa235432e881f0bc211340f7899f01020af400885c50296176c01c40fd88ce047c02484150a8e0c44186814f0d7a04a4339867f0cba207c22680fd0e2608f40b7c5bd0f3903f62b0875700ae1a744b281ed00f603f44c64105820a16dc3cc4105809210343c8811f02be15840a7804d0df211ac1178743020a16e400686bd00ca234c3bb8a7b0f1104162b0867f103e23740b7404d809210343c8854708161584026886f0cfe03a45914049823e04140af804902df08f4389404980921e44230814f00621584331881f11fe08bc3a1410580921e44230814f006215840b787990cbe211c331881f0f4205c43ce85bf001a041438984c501fe10a2082c1050df203e405c822b0e8505c60a780490f221184018865d0ce605bc3cc85610aee1e840b887890cbe211c0bc800d172e1af20bcc2a10fca222c11e84b30eee07d4389417186ee23ec006862f0eed0126024879902df053c23380310cba19cc35e812988ce15840a7820d00ca2e5c46985bd0b6e1ddc006878904861e72024c049023f083435e404980921be40a7804d0ce619fc32e881f006211a43bb812902be047c35e415f8b661e72094c04d0cfa19343d0862f061e0c2c00686bd070a057a026c6bd02521844326816f009a00320b7c30f06160e142dc815f8b7e1e843ce8b77074e08fc1f780c90db904a6026800d0b7e1e7408fc22f047e1d0c52586dc809b053c2b080650eee12440f4811f009a0a641c784bc823f12440e785b50f3a16cc3d08105842a2e12032c38711f1013614c838f116a0cec4208a970d0101262b0814f03d211ac10580310cba19cc2bb83730d7a2e5c4698387001a1e24597877680630c341888446801b0bfc00687b70f6a04a42418049023e1d8403280310f62158c0af8105009a053c0e4816f0b6615dc3dc8373082e0cec2e187c505820d820b7c04d0f6e1ed40e480490dfe047c3d880f90062158c00681050cfe207c05c86d71101059e0eb88d4825304a4026877d04561b0c371804d023e00c43d88563020a19543a4406580ca06743a440658dea1ee40af81670e6601345a9810b001a107c04b847f0f6e1ed420b833b0ab221ec27181cb02e205e42938065031a05bc02e41798f6e1ed40e4804c82e30c843f4416780ee00c408f87b1001a1edc3da810500921bfc02680f90ffe1d842d987b90392059c24188110e0621dc259834682cf00c408280770ffe1f6433a8049023e1d843d88563029e1ae42bb411f801a1edc3da804d09ba0c643b28a570f01018e0318605036900363db87b502be013400684dd023e0dcc35c848f05322c345228a65153d047e02486ff02ce003423585710062156c08285770cfe207c0b8814b034e05e402687b70f6a13740af8105091e0a64522811f00ee07ac39941a782be012437f838b02f105c6026836f00921bfc006846b0ae20414018855b0aee19fc2ec81c30462) (ReplayFast.packedGroup 6 0x57e02a823f156604763f187db023904e63a380910da90476370899f0d5901562c385850a9a0a7c02a81388217043c17140558b0a161c14f854f02160f3c1b181fd02be015411f823d0239042e2c2858700aa042c0b7c239134105862db89fa82bf161c2c2854f0046001c1e7836280ab16142c3829f0a9a015409cc59b0881015608d810902320a8402a85b9034901562c28587053e153c1b1863700aa04a605a8098821704e402ac23f03d2042c02a82a10b7604a2085c5850b0e0a7c2a786bf06c6153411f8b1b09ca269422080230c5901562c28587053e153c35f83630a9a10944fd84410876008c02a849102120b8c4fe40558b0a161c21289fb053e153421d810b08ba057c11f805482bf08fc3744139816a0a840f485b9025316142c3829f0a9e15340d2836314a219042728441004608f409240558b0a161c14f82a10b12153c2a681e909b21104074805506c608f4011811d8c820492089c5b70f05042e2c286bf1081041e10481b301e629a417540fd8b6e1eaa040c90b10aa23a2036c00911d9015e043820f14c2234a02ac5870b0a015400480070eea242c30381d715a501562dc824280a70bfc089403987420e8c2ac4031806200e2024c087046e1ba201cc2390b7e2cfa018c1e1042e2b440e78997046a09dc11c80c300ba019c5c485bf0d962b5c3df87210dd618ec55e83b10f0a241c32386430be61fbc05e87ed0306293a012c1710f3a16fc0b8879d083e00942b880310eee07ec16e805300ae0b6416d805502521e24012857106f60124351846900721cb4188830d0616085c0b78799163e073c0978b89089a00bc533866080630d6401280390e5a00c437c806900ba1f5c09d8b8280d30ca4068800c807f084c083813711de1f5c322803f02b500c601282dd05b60b6402b805500a611ac03480310d46009401c872d03c215c40b88311061a084403686850cba11340af812f14121e82036c1710f3a009401c872d02521e2411487430af60b74029805700aa0b6416d82370d320edc2b285b30b3216f43d084b30f3209642478b01087900c601280390e5a15c40b8879d0062197c42389d5046a1c4a034c02500721cb42b881710f3a12f43c880310cbe211c4ea871302160474301402582e21e7420a802502521e24034837306ee0dec3bb82b309060c9c2a082d5055a0c04181889f077901a60b8849d00d2020415e841705fe1e8c298406981fa0634034806d02e21e742d987a102c2105c41686f880d301b407e80250f2205c43ce81290f121594186830b0a7215bc03487a10eee105c23a8287165626fa036c0250f2205c43ce81290f121594186830b08ba120c24587770df20a1c15d80810c561fac0b085390a7615bc09c89bf06921e8425983a7082e0f1c293806d0b6103f6012879102e21e74094878905ba0b6c16c805700aa014c186830b05060204153845d0906122c3bb86f901fa12dc15d872d01ee18ac38987eb04821a641db834b010e1af2153c02502520c8415382ad06b20acc16a432182e21e741818523082e11920c6c5c30eed01a6241856f0f42105c15987670f461e540c68877064201a417e4541890604a43c483770a81170e04085b5864e159e241856385660d64166454185660d6419382cc896f05c43ce81290f121594186830b06f611d414382bb0c561fac42388bb08560d142cb8348804b0eac25b877701fa1cb40b78799063212f43bb80fd0e5a04a421f8769004a103a25ec1230979130e0f084870232219409f826502b912de0b8879d08ca05c43ce87d3082904a6094808182e20202236c483082e1ea2018c4610061114e241832702f20eec1598767104a0b32094c12902e21e7420fc2ff08c900c6206803082df05c40b741fb8df2058635e81710f3a156c186830b009b083c02641398ade0bfc3d04129861a0c2c20f836f08c611b4261877701fa1cb40fd8129096e063419e838f078a0f0c5a7835d06be030c1418077127a1af409c82bb0c6217640c286f909222e242908886827303f4396810f08ba114c23486f90272058225bc41f02e212da094c1290eed12f6087860283f7107c1b78463097a1e840fd8531944606320fdc33d071e07ec1af44c388da107c1b78463064e0a6424783c3116a0e3c0c644bd82e2057a229c46b0902114c3bb446d88da0dbc25e82b1103912f60b8846d0ae21e44230840d0062057c3d0865f108e107c1b784630f3a0c9c1e1800d071e063427d85b100da25bc2948713092a275437c446d883e0dbc231846d064e0f0c1c78767031911b61b7841f08c611b423f44b7944612760af87a088ff0cec529446d883e0dbc23181710f3a0e3c0c68a2308cb16cc3d04463857a0a3c1e1445f8b621156197887688a712140bc888f0532141416982cd0232048c57a4435890a0eac444441f82e21e7420ac5bd0f3110261e2806f0785101e17f8a22880b027408f84cf0b41100e28b85aa88030c9c295417182e208e439643ff85fe16aa1fec483064e0fee1ac83bd07ef034402e88a109fe14a2000c001093909e62b18278813703cc04d43f584122d621f9c56315990fc62b58a9887df158c46f43ed897e232a1f3c2e516a902760bc809c87cb08244a643e38ace02e21edc56b11fd047e0bc811e87af12444c043d1834a2b8a1e6c59512d10e461f6839081a70fb406943cb87da))))) (q (q (q (ReplayFast.packedGroup 6 0xe0a025c2130d9a0dfc36c87af00960ed22a0c11913390ed636683730db20e1443e8327071e15021d6c1f50dd905c619382d68023131c25c85c280070dec23a82870ad2109c2c0842b144a1514208801100fe0d2400183ad076a05c22e3c5690fd6211c1a4834b066e0ce404783450b8703bc16d40158fd6211c51d4013802a004c0f545bb834a16822cec32f00b90be621d82f90a4515e61ac85788b2f0e9c1e345918b661eb22c4c39304861db22bcc2ff00d22a0a03ac1d100e9150624a81cf10d114c61e282fb00191276108849c87230e4c1c88958893b12742a087af0b6614c22a0c8a1132e08e43d685bf05fe0344541453784861682298c2390f5914b63228270897b0bfc2d8449d8f5608e424e44b7815a02bc16d44b1838a23ca253c2ff06e112762de87ac88cb0d641e1445381a20172226c3bb078510f60108a04868f0cbc1a3892c883f0bfc40a42558b1e0954188440189c613443b643a386e600321d0c49508010c4617f85ae85bf008442440db8756125c4ce88b5099a164425880db1611071e36680478b7e071c4c9820f008e16cc2ad832107420b7c0a7873d0746083c02385b30ab6264c0e383a105be053c39e82350e460dbc29b800d077a0eec1d3828f06222bb216fc3210aee178c22e84770f0e1f040bc832707560b7c1de43a18642034402e841f029e0e8439e441f864215dc2f1845d0f0e105619383f687431f5c1d041c79326083c02385b30ab60c843d781c70f8211dc469814f0b7e1cf41928787050e08dc37680870ca603dc11a8722864b0c9c241835905660fdc2b183bd05aa255c15641c78b7e156c10780470642264c18c85b30f5e0c943c380370902178c29b853b029e1cf40e383a3865e1f5c02e83a1828a2e0a0e3c211046e1bb41db8087069a071c32384b3100e26da192c55b041e011c19085b302921214193826906b20acc2b182d5052a0a745768041077601a2023c37f008e0e8a184c99d0649031619e838f0fa1011e02383850b66264c36c809f891e0a6442088b501370a3c1c78aec808f0e1c1bf838506e6083c2ad83a3074211ac3fd85b313261aac36c87c1064e103404d83bb1142105439e80f9008e0e9c0fa828f0dda2bb404281eb0c12184430785d10cba17b43f784b3085a149c14184f309fa111c02e82af00be0b3c16c802f018a027a023c73d114228bc06180d1019e0174376808503d6184430785f10fde10a421684b30b2e0a0c29380bd06ca13f4023830914a110564c9846b013622841dd833b064e10545a78a2f14e6078c25380d1104a017427e8527094a156220ac3a7082a08d42f78722882b15ec1f9409b864e01a41e18463074e0e3c57688a100ba13f429384d10e4617bc04d857b0e7a0fce1148752874716cc3d743a18b7a0e142d986d90f960ca619d82b308a622da188c20f0ab60c443c383210ece264a190c46b0ff615da188c55b0bc614e42b8899307e6125c3e084cd0632149429681c100b90c363e588fd118a0dfc107808b061a022c079814f06fe157c1078aae861b175422e846b08ee1f0426c8a0507560e9c16e4107810a041a185c1e10ab109a624b826885bf0a3c444838f099a2bb20b0c94502c102de2e380b685bb10ec21e828301d219b41a5416b940200a2012c02502d503ae01280ea800300940004279804a09e216dc0250fcd0b6601285cc857700942ef4029804a00a2153c02505bd05c6012863882c3009448840b7804a172a02cc08b10ba234a02ac0c3014d00862c2858700b208e40108149047a01b402a89d70542153405b816107b216dc39c4161847201544eb80210b0a161c02c8149047a01b405b817102c109de06c814682c316142c38059029208f403680b705420154398823f02c21b4a0fdc5d902710586395837b0ade178c33f85d90d6604e601b8087014902de150856f047e016407480550b12082c09c87d90cea16dc0b081fb016e2c843c1837b0aed02de11f820b0b12015402c80e902721f6433a82a10ade05840fd82410bc602dc0eb8740816f015412080b700b203a415088d508ba16e415e895084830c5c4ad41fb8e8e1dec0eb88bf0d81063615e83bc82c30a842db80550a9a06741ec846b02c21eaa09cc1ed03d6075c09c41618ade16dc46986c8804308e4150854d031a058401083d90b6e1c12010c059047a1bc42ce80b70542008402c86f7016e15340fd845d08f610ec38282f90a5609ac13280dc83f7015437e86f706f6162437981d700b203a45698b9e804304945848021061216e42db82bd0e0905860c6816100b1063605b80590542161c2c2854d0012276c584843b092216dc4fe416182360424171415f88f61bda05bc5870b0a0a84212816080b3009402a82a10b0e16142c485790a9a15bc11c89d702be1a6c392873113762684220843d05e60a0c14a845d0e560dec2dc85b7047e1ce411e86d309221c2c37881710aee19cc33f86750cfa067c2ec87eb0bc21acc01b808701520afc162834b1402031405b80590a9205a41104171946a1aca0afc2a10b0e16142a6842502be0024003827b02c211020afc15f0a9a0834150896b10de16dc364415f8a9a139421e845d08820c0414a828300aa08e44eb82a10ade16240af817103de1f6433a8577062e2e7435d41718a92075c3a3874106f60b120afc0550b12057c0eb823f0271) (q (ReplayFast.packedGroup 6 0x15540ea81e10e16049c0a780590c9a12142df872f087501862b884af056e135c0a980e901b2157c0888149041e11ac2bb86730cfe19d432e881f0bee211c08d812f04ee2ab4030818f0b3e285438d840d1136112422585110e2a09d22cfc4d702a603a406c812d0e15046e26b815301d203642af8b83040a1c2c0ea8058822315c425784d702a6037430b817101d203642af86ef0222046c385871b07a611842bb80590cea15240eb87eb135a1c3411686d0895f05c412c85b90e4505c6257835902e21c8c17f83110b6201a42a8817300b9150e50a871a82e318dc26b815301ba185c00d8b0906b203a411c822f0e161c3428685b708ba05c438f44af89ae12ba286c4d707a6059a26bc50d01b1054e0a984af8492096412887d70e461c341328267083e150a221c4810ddd107e2be856f01b2157c1e981d70c6e16dc2dc823f0e3e1b44197809103de18243ec86910cea15dc22e852b0a52167c0fec4f30eba0f1a0a9c0d902a61c2c20d86d1012207f220dc163047e1c842de85bf0e3e228425741fd82a61c2c0a783d301b2157c0b1870d03ae07bc3ec86750aee184440086d1048e0db439182a103f90db606c855f0aee11742db865f0e3e1bbc2f1847708d61c4438d83ab11ed07f622e80d911460c442e0883f0e3e0a0c30583e908c2135c221871a82c708bc39085b30b7a16fc391871f160a228431041538d6208e439081e102a608140a285bd0e3e2284335415384721c842de871f114203642af81e909d615c4043836d0e46265c06180310dde083c20d403183c200c433140d982c61c2c32a8b830e2e058c385815306e6107c06c81fd0b4b0cec2d2441f82a6058c385841f0caa1c5c108840f012e1ac430b8385028218820a9c1630e1608e4390841f0caa1c5c1088153081e025c30b81410cd716fc31041538cd61bbc33687110902058c38582390e42156c097841f0caa084407486b1041e00dc0a9891d0cf615dc2df8571028a1882336c6b102c61c2c11c87210cda16f438f466d8b7e156c33586ef041e107c32a871702c61c2c108862102f20c9c0a081a9028a08a4293857108d60cec38684b30aee2d3c2bd8675074e2b6a20fc41f11421c7a20fc1630e1608e420f466b82c61c2c11c87210caa08440f085b30b7a16fc391883d0cc72b44310465582c6150e385848d84b21c8c1b6c5b304721c820b1c71707a6058c391836d04ae1f5c24687110a8616e422985b70e3e16cc39081a50ac2053c197843d077a1c6c1b989848a871c8c128870d0c6e19fc40f86b1149608fc368448d8e46095c2db87230e3e16cc39085b9034a114c2ed43df827e12342a1436d8e2e058c391865507be1c841b685b90e3e06940bc8327023e16841e183bb09ad0db61e9871104021bbc3588561029e0e1c2f1867f103e0db2100c71f07a615840a7883d042a08bc11f86b10e1e1c34368820100c90f7e0b183de8cc3033c0fa85da8cbf20f410a815d0b7204ec310465582c6193e2db87228c9b11f423386ef027e0854129820486db08fc11786d106da1c3220fc5bd0e41058e0b1841e8b8b2b442e246258c8a12ba2e2c6450c41107e38f82590b8216f4390858306210d8e2b0814f06c60d7403b83731249058e1e987170b8a1c840b185f9122616fc20f828f057a18fc2a7858f0b521c3426d83030c4a1c6a31fc25b0c77114c1e345a98b5218e645085268c4b15840a7836306ba01dc0bc87ff0d62248c38845f98b162aa20b1c25902c5171628785831146215c27d83e909ae244c1e785a0888f04bc4cd813e832f0dbc53941358b8a18942fc8275088e112c0cb81348c6f16cc390401383da0fc453f81d903b6004c4e4463183c2208a20dc46b16d9073620d81cc8a1b0dfc35843d3841a1ac21b6ca4b0d610a5e1e98b4e81c3168407083930486244a0b9c1a9040903961df88b881c3167c2c287f109321b1c2d5817301ca1434070836d052d00ce21e8033079e0cc2317c38b05ad18b603a87d68c43188402e40d3847e09c406980b107760e92315c0ff10a518a610a82048c430344138438d871a09c230fc491065e14a429584a1022d12be13880cf048d108621084af0ab1150e10a87d70c8a252201cc039074906260e281890a55087e1878393078d02be05780ab0575086610c8543043d037e1978072809f0b9c181804f01bd186e30d874a836f06dc4e1461b85e21b5230cc5b713261f32302c5c10b721f2a301c55b0ac21f242ffc2390e7117d64208782894f0dbc19d84a68bbf042408d800a85bb15840a782dd08ba24d22eec0f3090223522edc1790ba30c9c1de45cd857a0f1a2e5c3270a45170e1148a428b03046c3fa42e3812e0b8a2a0c0ff098a1a9228ec215027e2b2a1a8c1d712c9023e047828d06a203ea101c46f040513b633f85d91161130e042814f076e0dfc1dac61311a50736249885e809708dc11c87cd04521bb43a985bf0af6078410985bd0f96073c11a872300960ed43c381cd08e603443fe832f04e21f04295852708ea122c08b84ed095212ac41187ae88e71f5c4b1805c839b0ed4239832f0a3a0732239c04b076a073c1098473092215042618abf070614a2239c7870e4616540f082130f8211d427687af06760dbc23987d5012e186c477813704ce0ef4147824509e10ed60e781e1042612544598327074214a4250811712c6) (ReplayFast.packedGroup 6 0x73c01d83db0c1e1fbc04686bb08ea23541b9837b0d820cec1af89b9051213dc320893d081a114c136812b027902360e783a109660ba201dc403039e081c04682710076034e31683de811b073c11781b901a2099c1a385510aae168449f80d3152900ee35d84030d9a06e411e8239087a081c35981cb039e006c36280ff0ac208bc35a823f0d5a1a5c35b83c7077a09c412487d700be02340cc836906ea04fc24583af007604ac0ae4199837208e4359823d003610f436280ff149e0662046c1d70ca2196c0cf881f004a02340f9434781a211ca0e5c1cf065e0c9c1a387d704e21c3c19582b115be11ca0dcc1b904721aca0dcc633034a1b040e586ad0ace2acc0dc81a70b92117418c848312d61b144c78aab0d7506e60e586ad034a2acc20186cd0ade1b042af86330ace133c31b86af08d608bc11e862b0d6a006c1a8857d03ae2e7c0798609114214ac24786c5081a214c1a181b88c6f159c26781cf074218aa319c3270c571aec2b384cf0936069436081cb0d5a090c1d386970d6e08bc11e82390d6a006c3598ab30c66080431584190d8918ce2b3822f0d6a1aec0d286c106f60b7c2e486c508ea2e7a315c2390d662acc35d86c106f61a5c35b846904022e7c3628615892229ba201c61510ce137c26788a9061e100c1e1831306b21aea201c4df099e22a418785830805159e1c985668c2f0bfc31f4313862612f436546158726090c20388a88bcb0dec275c61311f512f645185f9097a0fa445444bd897a11a426f823f047213ac35686b30d822acc2f28b77047a1b1400d822f081a0a1c35a81d70c55179626f84eb047e1ab411c86b315661b042e38381097a0bec26f8469045e08f435a801b03ae2e7c0e7852b09221b1420682870c55171e17f88a2862716fc12c85f905fe16bc12d858d08a622a415e863f051e1b0400786b304220c4a25ec4170b8e12f436545d586320be626d82f88b8f105c42c4567848622a229ec56f0ae21b3429e86c9082e159c42c86ca84c7105c3d1858309061d9c13184df115112f612c85bf0979159e2b786cd0ae214f43648417113a15bc36685bf05fd14f62b786cd0a7a15bc36682590acd167e1bd86c08acf15bc36685af0b0616f4365454382461214470453d8b820bfa288c1790fa114361d5830a8103161404044f786e60ef42ed82bd08fd13be19d853289bb137400d42ab82f2069415544318ae210c2275c3cf10cd135e2c185fc893f0ee420944798bca1a542d3410d821a006a226c009000e09f20b1c58d061e058a08ac1150035104e209824316cd104e50381cb0dbd1016209849e8583094c425429786e60e141bf8731070e1cac26b82c1052d0fae193844d08090b0608f81a50b4212cc275873d10821cd423c8a73050621ac19d82af10fe0b0420683c3084e0eec32884050cba13dc39c4297834a29cc497811f06760dc41dd83eb0e8a0274319829689d7069453982ff103a0b041e144d7870e1cac1bf8731070a12bc39e81710b1616344d0828f11d111e62308478895f16cc39d4479865211bc39c437d827e1f1a06cc47906fa0a1c3f58847143e03641a4448d85ce0bbc484823f079107260e4801a8887133c490441f879e24fa115c22b0035106e193842b11360a0c2b343a9875210562de86ea87530ea437243d3847208f436983db00350ea646686ad041a1f8c33f881f07b60db611e801a86cf292c46d43218ac22e6216ec08514310b4e1b7881c83330dbc36041958332065213cc4c709721fac2ae8475050e27bc2e34263882e14f2100c28706f60d2c32386430be61fbc52787ed020203bc2638183096e02ea05fc20b029e157c05f407180e20cc20eac46f039b0cec1634109821207320adc42f0de104f609e815a831f0ea416d417186b20bfc0b1c31100d221da0a9c29b012e0d82093c1a5082a176a08dc33b06de0d7a062c179018904462308a8d10b503861d5843f08820c6427740d98a8a0ce430a82788037006c108870b029e1ac410a86ef040e036413580e10e46046c469811108ba11dc235847d0b7e1c6c38f872f0e05046e06c801b04221c2c358808b040e135c33f8613103e27c4386822f045a1c841db86d08223006c108870b029e1ac410a86ef040e135c06c855f11a6178c23b846b08fa1c4438d871f064e1f0a070c01b04c60364108870b0d62022c0a782150dde081c26b855f0b4616dc2d9871f0e4208bc38689f10fb219d41b68321024e0eac21e84d9074e0b7200dc4d702220384391801b0492095c12887d708a61c34246870b04ca107a00dc0e10e46006c38884d702a603a408d85b302c61c8438682390e16143410084428237193c070c6b102361c2c1e9814f022209642d1801b0e22135c0a980e901b2157c096889902c6106c3ec871b0e1a091c33a850d0b2a1754032847b0e5e038208dc6b103d209645c184eb01b208e439083b709ae054c043854300361c4426b815301d2036423a82870ca60d2c10786430dde1fbc527813e822304440c7870a822316e4391825900361c4426b815301d216fc390822f0e1a1704286871f08d21d8a030c481041e27aa00dc4af02e2135c0a980dd0c2e2c2400d86b100c20b84088811b031f08e42df872082370acc09384850b7e0b4c3908367004217f2088c4d702a612bc06e86b100c20b84377820f161205c407480d90abe))) (q (q (ReplayFast.packedGroup 6 0xa3404488ba80370b0c00d417b8312006a070c17b01c1013e027801a866b2d9400d432b8802006a181c4b100350c0640b801a80db05ec03642e982f62e4a159c45900350a8e596801a85370f5c00d4253966e006a123c805003508f6151801a84772b5400d417582f605d20e2c873003506ee436801a80a305ec028418b8316006a0dbc17b09e104960bd812482ef05ec0bb419b89d2006a0cac17b048d064e268801a82d7138c00d412b89c2006a090c4e7003503ae090801a81cb071400d40838476006a014c6c90052012611c87c8806b00d450140298f56020c11a804900161c14107837f01d6011c07285e9014a028c01b8783046e1ba4064802881d719d4072c7eb06fe157c11b86e9076e1cdc1a585bf132612cc260828304b20bfc5058781089e16c2041c7ab00161c14107837f0abe1dac353846b0ae2234c339867f0cea17642f985f70fd608d402481bb046e08a4374874f076e1cdc51889a3069a12ec26480eb0a8a05ac32e8193035e04cc0ca819a80530bfc1ac82b3148205c2005c0290f92002c2df8255132500fe5758472805308bc005c2e9001600a410a85bf0b721f243e5825915a20394425402980161d3c17486e903c21b2439c83850192083437d8a4a801700a401f80830aae079c0db800b0f060a6c0bc836081070c4c01f802902561e0c0bc823d0e72020c22e83010bbe292211ec313047904ae18987cb056e0c0c39c8239025500fe01f8783036e0c4c12983038f9615bc3a782150f061b2430182e90dd2083452587d90cea1a3c032837d0f7906de364860300521d3c17486e90aa2155c0f088d90e72083452587d90cea1a3c03285330f7900fe03b821500521d3c1748179007e15542ab81e10e8a1ce404c835d0046160400c83a7034a1ef43e48afb003620f448081b704b2188201fc02906260c0c01f8b490e72020c22e83010a22154c453827e81071b2417486e90e9e292c3ec86750c1e1fbc10687cb0ade0adc30180290aee020c170403f85d200fc320430386261f2c01481a5025716cc3e440838f060cec1b789010aea04ac0d2811f0f7a16841ae840d14f100a617486e90e9e1eac364802901060c040b68739060608e43e485bf06250c0e17486e90e9e1b240b682538e7208f611c890082db053c18140838f7a1b243a782e90dd2078446c8739041a22641818783083a0b82014c7ab0d9208543a782e90dd200a42aa81e103ce2364129873900160c0c2c0808280531eac17486e90d92021c1bf82150e9e00a41d8816d0f9208e439c820d0b7224ec3e5833504b22b4407284d682db16fc014408388d21e0a014c74f05d21ba4364808706fe157c3b586a706261f2c480857d047a08e400d8739041a075c52586090c22067c2f68801072a0cac12487d70436087402f816d02d202ac012808300510cae36482e90dd21d3c189890104721ce452586110bda1f2c2b7830308ba0854322862104e2213c061802f121d0c4e10a82590b890c0e1068a4b0fb6234a180c2150b9e10741ef884a85d30ba411f87c885d3264c10a8237045a240c0bd823f0f9216fc12c862485a30a5c3594235846a006a164c327091e14aa161c4d509d227f2131c4d90b7507ce24e873083972a1c00d41b98f0a21043d641a1847a204c00d419991a615dc24e89d68257069421e85f481031ef43df87a70efe019e0d2833b07d500ce2298ac504b60cac2d44027807622f401d802714e2019c36280810d5e11dc0194081847e1ab411786b5039e019c36280270d82157c01d8239047a1acc00d809101fe251c308860f10021fbc48686bb1166226c25985b9162e1b341508b1880cf009c01d84d9087a08fc03386bb05be066415881cf092214ac17d83910791019e11c86b3004e1b0426c8021047e1ab4048822f0d6a075c21e855f007629c4247808105060a741808977107e0f24323839b0732207c2fe8559114607bc03384390342081c0e782c902c9020624784d9045e1ad43aa843b0aaa019c10a81cf162e11ca033c6af08d62e7a013c067004e1b1414c81b90d92123c095402780ce072c01380810b41009e01386af00ce00ec2598239045e1acc35a896b03ae15fc2e085b90d92098c36641cb90aa00ec2e086c90b7217e436640678d7600ec0dc86c90626019a0ccc6af090200ec1c08033845e2e7c35a402780760854013802103321aec1be81b90d92073c248843d097a2afc019812b10aa298c1aa89770d1106e62e0803a833326c442a8840825710f445a885480cf16e43664027804e1b342dc803a804f00ec01386bb097a22f2013c03b117a085412c88ef047a08e42c181cf0bf22b1424a899710aa2a9c575833b00de019c0958023004e0b0c16840e58b0616b422d888d05ce0bbc56185a106760f2204ec3df0581023618788a2807700ec36485c70b6e1b3201dc4030d9a06e411c86b3045e1ad40eb823d003610f42b086c501fe00ec357896b08ee237446a86090c1e0dcc3f7808d064e0ef4229826f027a103442d889b15ba0a0c25983350686149c36084fd01ca027209ec32709060fda046c1b904721acc01d896b045e1ad42b0823d00361abc46e87d90cea183c3f7843d0d8a03fc0eb847711aa0dcc35d80bf0d8229cc27b847f05060c0c229826f057a216c27f8526807706e411c86b3047a006c21e86c501fe08bc35a81d7047e) (ReplayFast.packedGroup 6 0x1bb420b85d501b3096430587f10b1a1b7a069c7e30cea211c374809f0dd600c423b85bf0b661bb420b825901a6182c3f88a3f01ee13142c68539096a1b7c45086db09060bf2069c4170c161fc42c686df02d60af419a409b898e0b6a03ac09d06f900c604f86eb0b661bb4018809f115d00c601886e9013e1052019c20f0d5900c603a86d3046a00c401986ad041e1b3a019c7e30cea211c03a86d3013e1bac10885f904b200c436789d50dca228413886210066096c26d830f0dbd00c612c8211039e00c203ac09f0dd6026c36a85bf0b6601d204fc22f0daa08e4369809b9332075c1a0811c80f7082c0b34001881a19d442380fb0fd619cc32e867b0a96277c4f081dd026203b419b88bb05ee061c00084cb054e199a03ac2550dd9012e18c8702808f011c03d8b3c808f01ec3e6855b01361f040258709041e11dc023867f0cea207c42380750e7a03e453f83e3098a0a8a03ac07b0f9a026c0258709008e19d43e08075074e11dc11a80f7098a0fba03ac07500f61f3404d804b0e12011c33e85e10f8211dc06182370dda027c3d785db0f0e1b6401b8134813f01d403d87cd0136012c38480470cea1f042ad80c30ee61aac1db80d9145d012e0e7807b0f9a012c39e820d029e026c3e0855b00ea030c10a827101a609443c386d90ea6150434780830cfe0a4c376409b82061ebc04f809b0e12073c10a83510fae187c1be409b80ea030c04d81030f5e027c3c386d9006e120403d87cd008e19f42f0813482b304340e5413586de065c1de82830fe5040e03d87cd06fe040c04381bb02b21cf410684f5098617a42408469026906ee04d8075018628ba081c09b00ea030c51786ed06fe01ec3e6855b056e08dc39e814f041a022c08186110fb217b433a81c700ca04d6384811b839e08544ae41038ffe046c3a9870904a20d42051c3bb078d026e051873d01361ebc081813502b3012c384837f00f61f34023867f041e07ea081c8a101361ebc1bf807b0f9a028c39e804b0e12011c33a855b0f0e08dc16486ed0966021c39b409b81461cf404d8419099a040c220835b081d040e09189e8814708340a7807b0f9a156c00787af013e07d404d87870db2133405187d90cea071c2bb80650e12117424b883281471bb4042820d149607ac3a980e904560624175870880f701d4287823f0dda0324150807b0f5e0dfc18680870e12012c0e7873d041a028c3e084d9059228143c382df074e13aa051c50f00f61ebc186870900961cf4106823f0dda08bc44c87530f0e24140b6407b80ea08fc37680c90542030c0d2836d04c6176c27b82390f821e1c081873c80f301e4051407580ea1cf403d85bf04721f3203dc0750e7a0fcc03a873d00961c240dd87cd008e19d4343884702b2156c03d857b05721f042628599074e091a15cc1bb0f9a01d439e804b0e12011c33f85d900f6083c04f87870db229b2123c47701ee10ac112c283032d06ee03a88c482b301d411a873c80f701d439e87af00f604d611b86ec80f701d439e804b0e12143c18687cd008e19fc2ec837f041e2ae203ac07b167a08fc376807b00ea083409a89d90c2104d6525822f0ea504b60328786823707ac3ff813480f70834287807b0f5e046c384830d0f9a011c33f881f025a27c409ac0f30545046e03d87af00ea08340a7811b0f8222643c381350fb219d40cc8461064904d610687c111321e1c24a8327011604b40ac80ff03761f3208dc07b0f5e073c045811b0ea6089409a8347045504d611282b702361d4c03d87af011601d4106814f0c221f642f688010cea243c0cc88fb05720b7c1a587cd076e04d2112c11b0ea6124403d87af039e022c03a8561041a1e1c19383a10a5212cc26c84cd0f9a08941c1822d03521bb41db8893088a03a45588930844b22cc3c3411b80f61ebc0458075041a27144f8407b80ea1584106807b0ea6075c1a1887881e30af45bf407b8686046c12380f10f8201ec3c380750ac208340a782250e12073c2488833068e1f6433a80650756141c3c08497114e0bb414f411b848e03c43e0807b0f0e01d410684cd0136046c1288351044a1c221a8c1cf0922085455f8620868f01d42b0820d029e07ac074834701e617b4384867d00ca14721a3c18501521c240178215170d046e03b811a868701dc04286ed03ea046a123c0f10f8201ec3c38075041a0db43e680830dda021412387ff054708ac3a942478ac208340a786110fb217b433a818500ca091c3844103846615043a9822f0f9903c62b0814f00f61e1c106868f0cea211c33f881f08ea0dbc08180f082b308343ff83470ea604d611686ec81e30fc407881ea820715840a7807b0f0e0834347867f103e109407f822b01060d9c37640f18506056203dc34100ea1584106814f0ee61aac15b809f0f820ca4230840d0aee19cc33f86750cba207c423807b002603e407881030269056603b8085075a0d9203ac38506fe1b643d7809f06e60e1436c837f0f5e019c3e683430db20e141bf87af06521f042068461064e0dcc2b0866111421bb41a386090c1e1f6432e87ef0cea071c3848495074201d429484b300ba13cc0d4889b084e10c407480ff05060abc0ac82a2868f1f041068367143208aa1a1c6d9070a0dfc3d780850cc21bb2161c0f301920fd2146c00b0e090626248899c80ff0ce403f834c8113)) (q (ReplayFast.packedGroup 6 0x15dc33f881f02722acc52582eb0de504e62ec831700621bc40f981390e5507f607b87dc83ab0db411780bf008e15bc11f8031099e16142dd823913ae0b9c2e4812b146a211418b85770cfe19d440f87eb108e0d9c37881f30e561cd404380f71351069e10585dc82df114c1ab8a2682d3133c17384190c2904ae1938483034d045e0e783a080cf02fc023856f0256019c08b820702d20db40b7843d045e08e411f826b04da268443587350da61c9c34d872505e60af40c680f70afa0f1c293837300760f8427985770ce619fc33a86910bee1fac42385a7006a28ac125824d057605cc1b7873082e7021c1ca416f848605ba0b4c36d00ce03cc08b8207017e011c2b7817302d200ec0d0c8d301160eca0b4c23f02d210f4117861a82e7019c0798117040e075c46a83730076027c08b806702da23440b4826d02a105a60d2858882a306341de8327164d045e033812b017e011c2b7811704860af411f843d03f608bc11c803110d600ec107815106ce1f6433a857706e60634229826704de05cc2934151817e011c01d820f087a08e4435822f03f60db42b787350e4a0b442be85770ce61a440a8824904ca099c0fe8526815f086c10e8169015d054610780bf008e15bc2bb867f0bee03dc102812f02a206b429381a90c41045e0338009000e045c21e836d0f3608bc11c80f70eea26840eb820b0c92235208bc1a50b12157c2ca8413074e001c0048067017e011c2b7803b0c92021c10785770cfe19d440f87eb069a152411c81a11341019e11c812b017e075412182bd00ce1bc40e7852b0a4e122c08b8383035218a40fdc5510b41019e0ea8243087a21ac095823f006208bc1b682bd03f61bcc46181d700ce0dcc5cd4067848610f4380836d007608cc0b686f700ce1bf20fdc36d087a02fc02381cf074214ac24581fb0ade00ec1b387d90cea15dc0328373062e1dfc19d840d01fe0a220eac9db134207540fdc20d007507560e7812b07422c9c2b080bf008e15bc0ea803b00ca19fc40f822f047e1dd4525803083ab0024003827d05022292095c4df0012001c01d864903f6075426f8007001209f4140850f13f604ac25988a513b603dc11c863511aa110a0fdc4df041a05ba0eac4df000e0024324850f13f604ac25981d501fe05ba05fc2ff017e18fc22a8882817f02fc26f84070a1e0e4c4fd8009000e0a0413e84030c9207ec22e84610a1107ee1c98009000e22b40d285890b2a104c1d3858303da22ac4d041ed810e08341da40bf83da02fc30b41e382da1bca05fc40303da078c229821f017e08e42c185bb080e165412184130b12002400389a113b6083412e81cf074224643cd8b270c3a1f740b680ff04560bc20f6c58303d902fe2c180bf03db0cbc43b8310817f15e42018239029228d42c185bb080e16540f18453043e185c12184130b1226845938087017e0ecc079836c83c707044ca41dd88c207562b8855d151d072e01481ca83a702d424f41cb8e721f2400787aa838f16fc38341bb894e011a0c3c33b07162bca09ec2390e0e16fc09e82ff0422096450585b10352017431081d30b7a0a3209ec5b3008d000e13c8002825b1f6c50c40fb8ad6053c10589bc81b3024450c40b9845a00c2041c0830061027e11f8030808f02e4023409d8b820a3203ac21500e9012e0fa8030808f012c07d875301b2027c39e82a1047e00c41b686cd008e0a341068a4b0c1e1f643f78675013a1ebc0d285bb096604b43e080ff03a904b604f873d041a158406c8709029e134c2728aed067a03140968532813b036438486cd013e1cf41068047051a08540a7837f11a60fb423d84670f8202743c340fb845e012a06cc0d906da012a06cc0d900621b3402387cb047e186206cc6cd008e1f2c30c809f0e7a082404282eb0fb219d430787ef008e1f2c083878701e6053c150860508fa234c3d781a50b76210419d84b3058e1f02067c179027a174205cc6cd008e181204fc23900950236067803080971f344c980470d9900ce17880f9017100c601986d300621ba402583a90b8500ce02586e500621ba401987e30cea211c33f881f040602341b686ea811b00c42de86e88063023436a80310dda08bc463408d80961b9401987e30cfe207c04683d30dd5023601885b30dd900c604686d5045e1bac2df8030811b00c402586e500661f8c33f881f011a0f6c07d408d80620db4457403180621b842fc809f0dd60fe404680d8813f0bfc4508259009600cc3f1867f103e096c2d786210b1e085410886d50da619941f1404b813e1bac2de86e91142061c04f86eb0b7a1ba42d986ed0b7e00c437081bb0095061e0c3809f0dd616f437485b30dda16fc01886e109b61b7c1c7830f0c7e145c22f41bb894e15e41584187813e1bac2de86e90b6617e4376409f80621b8401987e30cfe207c2ca836d030e1ba421e8239045e027c1fc418780621b842db85c10dda0f445a58909011a1b7a04fc6d30daa15840b381d70d9e027c0f641678ac2237208ec28f078d042e14781968207078c59c40338066266407dc6d3047222ba019c9990da603ec37680330d9e078418940fb918e266446640d990ce133c5b940d38246042a04fc0e9031100c604f86eb0b7a00c437480d30d9e122c0e780fb0dda105c17e80d881f7027c46340d380661ba406986e500620eac04f86eb0b66) (ReplayFast.packedGroup 6 0x8d40db838d07820e6c1ce83430a190f4628c83ca878325c410d438d894202fc1828519071e281c2d983ca848b2c943c241e784c201720c5c495064e20b20b2c48b008e0c7c41641038a52059419780428183122c09f815c803f040c10383c106ea099c3eb832f017e094400f81cf07960c140f381370489007e0e7866f0182062c00f8093019909162d9864a83cf073c103882102ba12442d986cb0c9608340f3873b046a09140db4375839e0dd41c6827101a20c8c58782b115be044a1e0c103040e073c1e083cb84b209c4310832307930c4419243c1817e0efc10685b3020602fc56b873a877f16cc36543b9894a12841ad43a985fe0bdc3cd4103875a0ea41cd839d07320bbc4b5820709660e9c05f86cb0d661abc2ad822903c214f435a82350af60ba42cc86850cba0ebc2ac8103075610cc1dac7d704ae099419783430a51040e0f081030ab22e0c20583ab025e051c235844b03820abc1c68370875f096419a43a992d60c1405f83a9075e25c41d6821b0d650ebe25184a512d60eb431886b2875b28d4107813c8753276c10788a8874b153417f82f7089a108a1d0c38305420e4618682d584b20ca2166c28701ee194a156c2cd055a0b521c3c20d0d890e0e2dc80be8703120c5d04375842a073c387415b867a056a1b5c0dd07890da63ec87eb112e07c21afc4830b95004e33f8675103e211c009435d862a0d6e06e8046806300c41a383c6837f06fc5b0434f86220ca205ac0b50791065605a83ca819b02d40ca4051816a0142018c0cd0061093e1278030868f0ee401840c1818200c204ac0950061032e06580308687168c1c1433f8b46142a023c5ab008d0cd62d78046865316b402343258b62011a18ac499008d09861308046862713e4023425984b2011a188c503008d0c3e27d8046861b105c02342ff8b1a011a17bc58b008d0bce2c78046802715ac00942d98ad22772016c02d05b106860a781a083db0dfc0f642ed8ad22142047c569011d01662af805885cb082c18a41118aba044206dc31901b50b7e2b2873680af120402b42c7870e1a9205ec3b101790aee1948324806715ac01942b987561752159c20d09850aae2b4834e830b0e1c0c240658ae20192153c20f0d190a8e04884f4852f083444c4209841e2b1a0dec2090379059e105816685270eac2a14269863209a204bc0971129039607282b283a3074458b41d5884a075200dc4dd00350a2604b8af681c7079c071427d83c2219213cc00b162509be005898a80cf0e1c033426d8a4e148c0df848884d702fc131c0290e7107d60fa803084bf0c3c02340bd810e032405e425b85ce0f9a12ac3e9008d093623680468497097c0234247818a05e414c8327091e0cec4e688b5024e1132029c053008d07d60fa8196834f0e040d3423f810a027a038c0710a4508de3eb8265065e14aa116c3590776003210fc32d103108761df843c843708dc018420389fe16744a841fb81a2037a0eac5d715f21f220e9c0bf095d05c62df878482d30cf42c3830a82c7074c018415b83ca164a0a6c481164204e605f878482570f04018411f88fa23d4235814908fa2c4c0ce8843029211f45898605091a27f41f488a280cf019c08f804680cf04ac033831706760e141b981a508fe26e4010814d0c91019e08f804700ce04ae2d98784822708542394067823e011c1c282e500ce044a093c28f119d047e1c3838506e60bfc08f8317094e0ac4093812b071e0a3c593412b88120f1443b845309f216c2093c58b09320ffa08fc38505fe0dfc1b981710af2058c2a785830b160dc4080844d051e1de2080c3c304622ea43b640dd85fe011a058c23f016102fe0338393067e161c1dd83a5047e08bc05840af8776119204dc087010a1cc204cc73505a2056a001c37b0fd6211c001401182020042040c11f0b75019e033850f01020264230860d0112175c45082c88133019c040809908ba026c11c836d004221c416f8437025601b204dc08100ce026404d8701064a2c2a04dc08100ce026423b8475064a1bda04cc45d034a10f4044812716161bdc23a87008113118423587008103019c2878081034a10f4044846908c2175c08b877e811302040d2843d047e073c033845d0b92049c044852b0b760af42a78239000e2ea404c82aa8113143c26f808913f50206033850f0102172404d84df13f60024003827b08ea16d4303409b810217240e7806708ba045c29582df057a1e6c044c475164d02060e7806708ba143c23484610bae045c295877f057a05a45934067817e011c033849b099e16142dd823913ae08fc018856f045e0db401d81d50102045c0b48317011208344048366811316ec08b823903e61c9c34d87250e561cd40438201074e07ec10a8473065e03441e3836b0779020605f8047007607541b6822f0ade08fc01884cf0b0a16ec11c89d7093616542878a350272020437881f30e4e1a6c14b872511a615f433986750fd605cc04d80f70111026e26782390a1e1cd44188419059223dc21d826b04ca0374584408991a619d442387eb081a10bc044800103be026a040c327056e02fc023803b0ade16542878ab303c603cc17581a10c12183c3ec869f0eb61d1c0cf865d123a19d42be81d7006a15dc1b988a10592149c04084f3081a15fc16c84c7049a02ba0f1c1e30df904e62b78031062e)))) (q (q (q (ReplayFast.packedGroup 6 0x75c28e8750800702fc00f86cb075a000c19380110f5a0d6419d828f071e023c4508a07095612a40b7800d005a0c2c39d4003817e1b2c1d680030ae21c1c07b84770aba109400f87850912019c0fe85e3006e1eb433f828f071e012c40f85f7140e06f40ab873b035a08440b7823704e1023e00f83270c7100b605f86cb075a1c1c212802d00961eb443a80110f0900b605f86cb075a000c206870701ee11dc00f831f011e15bc177855d074e06f404286090c22183c3ec865d0be2247433a803500ca228429384f3095612b40168a310ea2079412880b2811f0c3c31c401186b202fc1a0801105ce0bbc4b883270006109400f80d9011e0abc08b80930c12228432e852709e610c206cc0bf092a11842b880930fb219d446986ca812702fc383855d04361cec03bc8dd009b02e43a8401186820c9c00180bf08c215c42ae842502c6004402685770ce619fc32e881f01b21cec03b84f308620abc1ac808f0a3608441e5408f92ae0ab203bc3a7003e013405f855d02c6000c2b884610aee19d43f5807f108e0c9c3b786a90a46149c24a81ad0e0e03dc217808f14562ab4263813105b62dac04386ca809b02fc026401182c60c9c00180bf003e0044026c37f0d95004623085710aba15dc33f881f01b21cec31c8343035206ac5c14003817e10943b786a9074e01343d68011061a125c2b7816300060aec3c240038aba11d41bd80031075004605f804d0f5a1574212876f0d52007c1d381b70ade0d7c3c2801508ea0dec14385770cea1fac423834906960cdc19c80110689013605f828f071e281c02682f706b9013605f828f071e281c24b801f012602fc36580bf051e0e3c503856f003e125c1af878501ee0f5406a867f0bee01dc03081ad025e149c18d804d08ad024e383848b106501363c2855d055e0134365407781ee02fc3c282090d95007e05f80ed0d9603b405f810300961eb4049823b0a1e07543df8305140e128403b818b0e0e03dc23b81650ade007c259837f085e18d414080590e75040e04980ed047602fc28781d50f7e0c1450384a100ee062c38380f708ee12cc4b880730e761b2c0de860f0fde106a03bc0bf012603b428781d50f7e08ec0b284b30f0a01dc39d80ff058e1b2a076c5b302c902a6450886881270d1c1c781650ade007c25983a7017e143c0498591048216cc03b80150d961cec081808703da053432b87070bd2046a049c38f02ca02fc2c880bf01521b2c00780930d6502a6193834702ca007c25983a7010e0a140c580a90a52070412240a986fe16cc05f87070d52157c19382b70ade1174241848f0aee1efc339867f0cea0774116865d0bb21fac50f80ed018602a41a6814b03450a1600f8165074e0dfc2d98347010e157c19380bf0a2a0e3439d8359045a030c4f38647069a0d2c2a4828305ae00bc498424588a608b20b2c2cb036e0e3428c84a10a2a05941938305017e281c43489a102f207de007876c83e70984194417f88a609840bf416582ca06de06e8259064905960b2801f017e143c1c6830d0562040c0db84cd060a0b2c0dd876c82071e140ea81030e7506de186838d02ca0914266801f060a12cc0db800f134106de47d867506f60d041a382a305be026c3594165803e0c1425983a7017e06dc00a81650efe1e9c1bd81f309420e34186879b0e6a23ec1a382a30ce907ce182816507520d6a0b2c30503e61174448847516160c341d281650ded07ce18281f303ee0d6c0db81f30ef602fc1d384b3003e00541c68245801e1caa0fbc2ff05ee2c9a0f9c0bf074e12cc00f81b7002a25fc0f980670b3d07ce00f84b3074e07dc2bb8675108e1a1c142828703e6091421480ff06560b2e1cc839d075d091625983a704890a16343884709660e9c21382458a7e16620fbc5390a76053c0f9828705d900564bf87850f7e1eb423a837b050e005433a85770a7214ec17641b7871e0c140db8193089a06ea0dbc0bf060a0ee40db41c384960cd20bfc3230792114a081c3a7071e0d1c3d680910bc902ee06e832481270c9c1c68093091e070a049c073060a02fc11a82e9078101ce1c68093042201ca049c327038501ce0bc83270a3e024c00683cb00960cec039409382f2091c1c7838d03160c9c182809303262094003844d0f2e0b3a049c0bf073606da039c07702f2054c1238305071a02fc1918235036e014425284a3064e2284294807303ee1562039c179064e22841388361059601cc3eb40778b6602fc00f828103d2040c0f9838f009609142b983050966143c36586a90ede07543df8785140e1c1c11d806712fe224420681dd01aa005c24d80ef0ce619fc33a8229033e17cc4238751084e0a1425b821701d20e9c049837500ee092405d817f04310916259850f0b661b2c0ea87bf0476019c217410385020e3400f80bf0a1e0d04120824506ae040c2b9855f0aee16cc33f86cb03aa1e142ec8347010e1e4c3834103842e073c2488119171220a40814357850202fc2d984690f09091614088910682284c12082810ae6007c25980bf0aee16cc33a82450f7d0a0618280bf05020d5c17783c086af0d5c18c8305017e06dc11a435784220e340e1852106ae0cbc496428185020e6e25184a50c610a061c7838d060a02fc003844d00120a0411a81b70632108a1c6c211071a06ac0d489d0871b0f4425080bf060a) (ReplayFast.packedGroup 6 0x235c2df8707039e085c23085bf0aba09640f088ef170604ec138805d00de02440e884b3020102463c28091093a0476144864a820315c42308b0f037e03a4279889b0ff2111a05dc239013300340028099017602f62df873a817715c4230855d0b7e1b2c1068b970cfe207c1ed875105ba02e204cc571000a11842ae840d001a0a8405d8149017a1a6c39382d10d66170410782a70e720264339867f0cea12cc26384b90cba17643f5809f0192293416a84f3061e1124098807f0e62107c40789a080ff0ec4043807f031d02f60068005004e082c07b8571017a0a9a05dc00d013a0014006809f02020a8416a83af061e02ec398841f04aa268205dc005001a027c08086b301761bc415083af00ba11842ae80910e56074412a8442820315c4230855d004e0e141068085025a15da05ec67f103e08fc0f540bb854209841a74091881a241c14386470c8617cc3f78a4f084e060c05e40898116054200ac37701220ec457f8092801b0034150822c801f00142378278801b036400280890176037412c83af064a0bfc17b8a07001a1f240018311057a18ea006c00f0112037400280bb075e0bfc17b8015140e096419284f30e0e03dc10784bf03ba0c4c2298531000a12fc0d98477001a0d641b786690f0a1eb44238470802b281c1bf8015051e1eb205dc00f01121c1c107800508ee08d439d814f01f203741d782f305fe0bdc3a88a0703ae01643d6828f11aa00561b9810100cd0036289831b001a0f1c1ac836f074e0052044c00f000a022426280bb04b204f451a86f101fe0b1c2de86f7051a0c9c06e832506220c3422983a303b902ee0028089098a003c10785bd04b2037419283af05fe0bdc08e8311061a114c217807b06e6019c05d800c823b0ebc17b82ff04b20c942de820f01ee11dc262811d085e2dbc39c8029170611440dd411d93fa0dcc1bf80670f560a3c0804089801e05ac2de828d0392037412c832501060c44186830f08a61884115808904220ebc37882ff03c6276c15e811c82d7003c0028477041e16f411a80dd075e0bcc17f816b03921ce4137874f0342075c3d588bf036e1e0a0b5c3af05ee0bfc12c8325046a0014041817f0e722684188830d02d60af4229852b001a0d64244417f85ee0bfc179820f08ee03e415982f103ae23541b98067020202ec006817f036e1eaa05dc2fb064e27f2007c14d001e001435782590b7a1b2405d86b3042208a45c1821b0d6a15ec415845302fe0c440f9814502820c942a785ef07120edc5a786c081771abc2de86c904b203dc23b84c50aba25ac4a78b6f074e01ec05d845280f70dcc1b5400f8d5e053412c82350d6625ac2de81ab000a08d4359825901f2020c2de86c908ee1574115807b06e60374192800f075e0f1418786c105fe0a3c454400f829e024400781eb10160f120e0c2f7062a0ca20c6c28f031906de2a782f713fa209414783628357114c36480bb862202ea0d3c40f06de16920c9c2f3038504ee09d81b682a30dfc07c83b301f5053601d86ca828f0bdc187835a800b07f400240ed89060e0417e814c800b051c3df85b3000a036610a80d904b20854229813b0cf208b2002c1ff000a1cd40a38b7b0f7e053c3808259041616f40d580ed0d8a06f415987d90f4e19d42bb837301ba0702076c0050e6a051c3df81ff0e0216f43de825903561b1415987a703260adc0bc8327038203b412f8311061e114c3cd828f02a1064e0ff80050e6a051c1058b7b029e1dfc03385e30cfe207c115836681db051c3df81c90a4e03b40c9816b034e0f0a0ffc1ff0486051c2d987be848707f41218245811a096410a852c8487020c0a387bf000a1cd4380808d0486012c36285bd0f7a176c3bf88d101721d2a121c083000a1cd446187010f4e06ac0d086c483ff00141c3873483fb051c2df87be834f097c3cd4165894612843d4414782ca16e40b2814705420ebc2e082550bad059605f87bd0b6e051c2cd822c828f001439a81470b0a07f42dd822f06da1d2c0eb81ff0e02069c3bf85c10b721ef41878165065107fe002873503fa08bc0a38585013e16ec435814f0d8a08341b385c10b721f643de830f0cea073c292845d172d07f63d381470b0a0bbc17380050e6a08bc2d0874b013e02d405f87bd0d8a05b420e85b706b9051e0fe87a7028e1e6c1e785a1054207fc0fe87a7028e1e6c1e785a107060a82116c0dd075d07f60fe85b9017e07fe2db87bc83fb051c3cd809f054216841d3824305f6001439a838706ee001439a856d0122053c30985c10aee1ef422e8950828f161c0a38255075d051e2dc85870726168209ac25f075d001600282390f7d001610885b30009015602a8134800b16fc12c8b83000a1c0409d845301b3191406c40058b7e086c0a481fd01ba09645c181e1075e0c9417b83a90352116c15e8453028e09dc1e3800503fe0a3c4f641fd84b20374192830d0eb106ae33888a10355032e065805c83831ef419a8463075106de13082048357052422e8b0b01120c9c186852882df0bdc19a416583ce0994196852682af0d54152897706a501ee35a807b0d65053618681e7074a040a0a5c4810599046e06e833482070c3419440d984b209c2059c55f005a15dc10786ca8127053c495408f8d960834458402d88f61e1423787bf08ce0eac22e810508fa1c1c233813e8023)) (q (ReplayFast.packedGroup 6 0x1fdc000405b89fe05da01ac73b006a012e2de873880730bfc09a403580020eac18c825b0b660c3405d403380ea0002017c2ff05ee2682015c00107560c64186825b074a208a012c2ff04be0e3c19e8038802f000418c899c801b000418c84dd0392080c2924005884a0006037800080071f5c02e8141170500060008003001a16cc3d680bf01f90006002800104690016040814d004a083c0028477000600d404c8016804b00040128035051a02fc19387070606007c057823a804b05340028003006a005c14b8054802f09ac39d4003801a16cc0018001046a0092001c00d0b66000401a802b06da1f24001802b006a00041b687c9064e07240bc82b7029a001400b80f9029225ac23b800d0ade1574042822b00660bc4304860f03ae197448e87ef0576106c206885b09660a0c29384f3089210c409982af04ea0b3c313802f0c0224cc5c080c7036900ae01a814d000a005c0a4896b08ee15740008067012601540158085010500ae00280f90cfe17dc030802b103e157402581f080ab04e43c1404b800a11dc33a884701f215742a3842d04e619fc2fb85d900020824030818515de06443418062809302543254017802e00d62db800c804b0db439d4017801a16cc14680bf0e0e02fc36580bf000208d439d820d001a15bc00282150456020c1b387d90cea03543c28327092a05ec5874001801a16dc000400f8f52059408281a9067d000600685b30001000e046804b0bb500060078049001a15bc002855d00de003c05f8089002e000c38383ad08ee000424e8025019e019c3c28577006e19fc33e85d90bc20152012c00f00de0034000849d000a02fc00b870701ee02241d680030ade0094033822502210096007806f0002127400b8005000605e42ed84530422095c19d8b4f01c6050433c830a8003001403780bf002e1c1c23b80f701120eb43b786a9001a15bc2ae837f11a619fc33a867d0bee1fac42385e1006a00043c28037050e052c25a82bf085a01f41a284c7063a104416c863c8003000403782ba800301bc05f80170e0e001423b855d01120eb4006856f11a619d44238a2b06fe287c3f5867301ee1dbc354800f081a0774263822904361d442be800102e6077c16d401780de02fc0078017093a00941ee811c804b01bc0078017093a0094158833b0512078405f836f05a6044c1dd80d115ae192c0c681370842281a012c06f017e003c0c5811700e60ba42508825032d005e037800f042e02fc0e7801715ae030200bc06f001e085c0e7821b0112021c1bf80bf04521d443b786a9000a1574206846103c202843c28017022600141438461081a157402f805b01a20cbc3108249004a109c06184b907c2165c1004025801a00143288659033e200401285490555030e0028461081a00342be856f0aba109c42d84b3098e12e4077818104da12dc27984790431028610b81cf0436021c1bf8117092a035c259862104e2213c0618a1d005e03a40508a8b11350226037814c810316cc006400f801a01bc00781d30e71003e00685b301da001407f806f001a15bc0a6820d05ba183c3ec87ef0cea035407d87c9001e0a343c180890102069425981cc81f705341068005001a15bc16e87d90cea035430787ef01fe02fc3c28327025a1c1c001847701f6234c1b987ad077a0f0c06784530776106c42d88a109660a0c293836509fa04a44788a06825b001408b84b311360aea076c00d0b6603b439c800d07061cea076c00d0b660014076806f025a027c3e4412d829a023423b820b029203fc05f800302021eb42ed8785009b2344026410183420532076c28d000a01bc05f814d0e0e02340e78215017209c43a880d704661e12037c5b90019004617f82550669003600685bf0021004e18885248023004411a8012802b09644774013801a001400a834101da1cec354814f0ad601bc0098477041603e436583850192021408082a6802703b439d8013041a1b2a009c0ed00de1cec006812d070a004c047c08f0cfd004e096800501da1cec2b5814f001a2e5c06a84610026003a096c0ed0d950056006800510c601bc076873b0f5a1b2c106812d08ee0052096c20d001a0de40a780050e0e023c323867f121a2e5c3c284611166003a047c5d9011d005607c8014820319fc33a881f0bb2211c52a82e503e229341f2854703b22e8a076c01106d9026607c81a080df020c008c00d0b8200342df80110092026403783a10d96083c0068385000a03dc00880790f0a00dc10d80c904b22e0c09785d300c102660068099038e01bc008825904f9026611c8011801a004404c80bc81770e9416a4099802201bc00680918742170439c4013861a1c1c3c281cf01d90046009814f000a01bc0068011041616fc36582a70cfe207c1ed875105e6092c0818b3e8023004c0068011041a235a008c013000a01bc006809d01fe02442df87070d9600441c288d481230c3422e8475072215341d2824d05fa073c37b4013800a03fc0a7855d00de00341d0800f013e01fc2e0828d0d4e1b2400a82a70586004a044c6c901121eaa03fc20d004d01e618688a101d901be0068005013202ec03785bf04361aa4365876f00f208a43a84079841e03241c28571054e19fc2ec8a4d0cea1fac21784b9098e19cc07b81110aba2da403f8a6d00f228f2037c00501760264006809d0436) (ReplayFast.packedGroup 6 0xb4067800f014100b6092827b01c500ae0c18121031a04640c24017809600b40f0800d0056014c00b87ad0d961c1c108823504b20dfc043820f040a04bc0a2806d0f0a120401b80a50bd624740aa81ad036609c4023845280db078412c8211040a050c0c54017805a012c029800d0b7e005a029c56f005600342d987ad0d961c1c2af837f010e083c02987cf0f09014e2d981bf02fe050c3254017802e16f4014404b843600b2015c13f02fe00aa016c053001a275c12c80db00961eb439d86cb029e0dfc036802d01821e1438385e3090201ca016c00d0f5a0dfc03c82e10f921c1c016809300e705b433f8751103e06f4115406d801a012c3d686cb06fe1cec029825901b6275c0368039002e09143e481c10e0e00b450380930cfe17dc03987850176020a036c6cb0e7601b40608707001a1eb4045878506fe053c3e7406d80f22cfa025c0530186012c2df801701ae030401a806d0566257a06bc2590382005c01c818301ad036e10381b7016101ce0c180728187014c00680db0186030402585bf002e00d4041879f0b7a0a3436480e181e60682025c5bf002e012a06dc05304b2060c03c85bf0072070406bc5bd00e627f2066c25905e6046a029c0530b7215bc00689d7019a030c06085b30f5a1cec0a687850e0e090455987ce819b014c2dc800d030616cc3d6873b029a035c3a8816d005a1f24066802281af00340c181e504a216dc3e4813b00460c9c0cd817f02ea089c1fe839f003e0d644b8835f08a2255a029c5b90ade00344eb8053018612bc2d987ad029a1e14120808b01821f3c38340538b7200340c184af0b6616dc3e483270336014c1fd407380e608c42b140c1827e064455f821501820172061c207016206dc09f81910fae03060918ab6816328d44b586b281330084060853680e30084125811a80db003400b879e80a70d1c12781f702c5005e0bd8016804b0d1c12789a080470c9c0e480890a55005e029818f061a06ac1d2400d81b600340138017004609640e0836d0042077c2dd813502ae027c06080ff13b6041c5934023801a009c00b81e907420db403880c1004a036c006825903820db400b81e90042077c037818100da232404f8023025101c61d081b5004b027c00dc5c101ad005e06d800d002e00840c780250b7607840b480c101da0a2a00bc00d0b8201c2006c0db001a1b2c12c85bd0d920c340bd8103039a0e92006c00d002e07a406d82590066006c01c81c10272042c03680e08037036c2df80fb036a17040af400d802e297406d8259006603ac01c800d03820264061801b0b7a281a04cc13902b2005c106814f031e06d40e88067006a15dc33f881f0c9604e404c80e902b2074413f83e301621564179883481d7036c0ad8181021a03ac2df864a82b716fc07dc5c1008d036e06d802103be009c2b7815b01f625ac2b083a10b72055c0338035045e027c2bb867f103e06760de8a4b0de503ee06d85b9033a08e42db80fa833b00842dd415b804204842dc85ba81b70efc2dc8017031e056c2d980db0f0a06d40c181eb001d036e019870703d2063c2db80da82b716e42d9800d00b5036e46887c90ea205ec0f9815b01b601b40ce4119821a2c22058c97703ca026408c80e907c5009601085bb020a097c0128335056a088c0584071874217fa023c7c9061a05ec0e683a500e2011c12a81d482bf1f240ea82ff0721055e0d281b5018a05e40cb80e781da2ea206bc783051a0b0c39c40d58102002a01acb21006a0a3205dc0f314d500d6590815e8057084c0e14017806a055c0f0801704b22e0c0a1802b0f9217040e08039140e0b8c0d34017802e016e2db87c8802f063c0bd80bb02f6078411a818f0452192c06a81430dce039c00b805a817702ec06b80e2831706fc3254157806a16cc12c8b830286078401585bd1692062c207400182ae00020feca0f000107ce12d8000824f049c00041f1843a00020f5c247000107560ea800083c709740004189831200020efc4ef000103c60788000830f061c00041dd86a20002075c0eb0001045608a80008243048400041d3859200020e8c3010001073615c8000838b094c000401b80360002086c10d000106e60dc800083870df400041bf852600020dbc2c10001038607080008213042400041b5886a0002010c021000106ae17c8000818b0314000419d861200020cdc2690001036e06d8000832f067400040d381a600020c8c4870001063e1d58000831b1e04000418b95b200020c2c71d0001060e242800083031414000417f8a0200020bdc319000105660ac800082ef2dc40004097812e00020b9c885000105ae5c4800081cb0394000416594c600020a8ca0d0001052e14d8000828329bc000413b9526000209cc29f000104de4208000826708f40004131963e0002096caf90001048e3b88000823b2a44000411994ee0002089ca650001044621e8000821f0f640004005800a0e5a082c9bb000103fe4f9800081f700144fc40f9838a000207bc005106103be266800081db134c00040e3887e000206bc12300010356087800081a3123c00040cf853a0002063c0050521030e0cd80008183139400040bb854a0002050c43b000102662208000812b1064000408989ba0002040c491000101f626c800080eb04640004073852a0002037c2990001018e249800080bf))) (q (q (ReplayFast.packedGroup 6 0x15dc33a82a30cfe207c158822b001a008c013c1bb0d81008e003857108d615dc33f85d9006e008a012c01b00120f34000801d029202c40038005001615c423585770cfe207c2ca808302ce02e455a401b800e002400083cd000a002c2b8801d029202c423585770cfe1764158872b0d661ce401b80230002002404680dd028e006c01285cc804706ec04d80a4803b001c1e68005000200240058571003a008c30680b10d5e15dc33f881f000e001415881bb01ba1bf40c989f10de5008e14680090002007e002825903b9002e00382b10376002a00ec00100120364378401b805e037408d814703ce26841978030801300242d985b70025005e39d80bb0f09004e003800500020534033846b0026005c00d8561008e06f200dc73b017e1ce200bc001002605340028055013e013439d40138106001c235836d0e7600140a6806712d2024c33f881f0023292c1158750801b1aec5258740801316dc004400b80ce0904360400980020a3405f800b00020354002800903b9002e2d987068013001c1da80ef046d00062e080070ae2002c2dc809f06da0084002800d022208bc01382d5075e0c3c1cc80110ac201fc000860d172e19fc40f80088003044403e809f0002078c17d80b48023001c088807d0ae2001439589a1079e0bec39881e300ae1bc2005c00712d20014349800b017a05c42df86cb041a023c032400b8b7209640058005017a05c42df87c90d9602e4008875111a21c1a008c005042a03540e78271157e032a005c007000a1a4c4b4857100220d04005860d016215dc33f86750bb2020c05e81c7054605c41f286ca802323d4003800501061a4c05e81710bf625a42b880110c1a02c40e385770cfe17641f288d680230224002821501aa0454072805f038a0cc2005c005042a002c06a81cf022a052c07c815d003a08ac021804f05510026525801a8003008400580d5022207c40008008800b001411c80110026005a00dc725037a1bca009c005002200ec00985b7000e027c05f822f051a1ce43d5874f08d605b200bc00500420d6406e811b00d2079a009c005013200840628179034a039c2dd4011800a08e400285b9013e0db42e0800d000a01f4009400d800e15c4005828d0d921ce4058846b064206f2004c02100fa107c050880f001d001600380110ae21dbc3548009056e1b2c011801f002e1eb42af808706fe0034233801b0e0e083c0598259046a19cc33f86750cee08a45c181b30cba17dc3f58751025e23ac1ca8b69080a068c16282f502c2001200dc02d0045003600b801f0019005e00b801b003f008c0088033003e00a62db8028803f005c06883271142007c2954023800e0044365801700121cec01a80230f92119c01e87ad02da03343a8403d806a005c00d40238022005c0f580230f5900d600880330f5a016c011c00700221b2c39d820d002e008c01a870708d6038201ac017064e045c00fc01f015e04b2019c011002e07ac02d402b83520d0a008c5bd0b6600ac006c01706b2037403481e70022046c2a782f706e21134118800d03960f0a015c0170b66006e0bc833b024e03140dd80dd00d211340f3816e802f001c00485bf0d9615c41c280c9002e00b4383820f08d600ac3d68199010e239200bc0070d960e142b880090e76083400b87ad00361c1c23584ed11a5006e10a85c10b72006c3e44017800e0024365873b010a08344b48385026e0e2c00b870708d616e42e0809304b21f2433f801101a2207c0ca8b3305d604cc02087b2805b0784108806300ea00fa015c06f067604dc0c3838b02a607f4185839d032a0b8c18280d302a1004e068821f0025005e0c3813700de018c10a8129022600f408e8165060a18bc0e783328013086c0038009056e15c44b4802b0d521dbc365873b041a00cc383846b006a1f2404180f3005a0dfc04588d300b219fc33a854903b2076c2fb87eb06d223ac17a8016805b00b43d64035800e1cec019870708d61b2c10681eb00461eb407981008067023401987c90b6e0912019c327022e007c051812c8057001c004802b029211ac0588083006616f407980350d920684016879e808f1f6433a8092806b001c079846b011a02e40fc85b303ae00e446a8373064e0344054807a806700242de873901ee16cc01c88a103a603c407789a08057002401585bd051a16cc06880391142074c07880ef13b500b603781f480470344011402b8b660912004c21b0011004e450801300b9002600380b900120d044eb85710b7e1b2c39d8751011608340eb81ef0b8216e43ec87c90cea234c2358707042a006e0e78015023a192a00bc623018d00362a6810e801317ec10d8007001a16fc365873b0e0e15c40588969070a11ac2bb867f103e01dc03782b70012056409581b8801f15342aa80950515003608485bf001301240c34007800e08e400b4007802e009c00689d700660e840588009000e00d4007802b04b2070400d803900e202644d0877502da1db2015c3a1006a003418b809b0ade03f42bb867f103e176401581bd139e1caa007c36d002d001e00b8033031e060c0cb836d001e09640e0802d0072001a016c0170012009c1d0802d07620274023814f023e07b2023c091002d00b60068b44805716dc1464009813e005a003c009000e00b2007c00f028605fa007c017006600ac0c183a1031e) (ReplayFast.packedGroup 4 0x24003800d0002086c1088235000a0ac419d82d306de0eec09388a1002201440228003001e0c8c1384015801a00040f082110b66004e12c82050026001c06e811b064a0bdc0d4845a8027003412c80010422037419288a106221882008c001042205dc04b400f801a1f5c132826701bd000e0068001046a0cec1b78b4f024e000c450805103f500362dc85bf002200041088259170604bc11a80050d2608a411c86cb0f0a1aa43b787510192004c09e8173002a003c2e0800c8027001c2348571006e083c05385e70bd617b40cf8b69123a19f403081550bc603d40be81af036214bc29a8221015a02ac05b401184360002007c001042200140e7816b02e624f41384009800208440028075031204c40e7808102d605cc00480190a5201ac021400d83d22d24131400b8002001411c8784801300ac0034001800e00242b88001000a002c006814d001e1584106801308ce15dc33f881f0bee03640088017013e01c40ce4017802e1c1a008c36d0022020a009c00d00120004009828d017e007c383400f800e000401c80050e76008405f8099020a036400785bb060e0502006c5bd000e0f3400280010012002c2b8801d029211ac05885770cea006c01282a3001a001c005857108d615dc33f881f056206f4013400d800e11ac002800b0ae2)) (q (ReplayFast.packedGroup 1 0xc00280290001001600380030ae60054006814d0002001411c821b0012127400587070c1a0904043855f075a00dc471857680070054000823900b6) (ReplayFast.packedGroup 0 0x1a00040f082110026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2446757 : (runProg 6 (evenMask 217) (s2446757,get4 s2446757 0) p2446757).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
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
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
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
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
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
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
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
  intro h60 h64 h75 h91 h94 h96 h107 h122
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u76 := (R u107 (R u91 (R u75 Z529 75) 91) 107)
  have u73 := (R u107 (R u91 (R u75 Z535 75) 91) 107)
  have u79 := (R u107 (R u91 (R u75 Z538 75) 91) 107)
  have u27 := (R u91 Z1341 91)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u107 (R u91 Z3041 91) 107) 121)
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s2446757 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u91 (R u75 Z1375 75) 91),(R Z2482 u128 128),Z3534⟩,⟨Z450,(R u101 (R u65 Z1704 65) 101),(R u60 Z2667 60),Z3866⟩,⟨Z883,(R u101 Z1936 101),Z2839,Z3993⟩,⟨Z1083,(R u60 Z2240 60),(R u57 Z3124 57),Z4109⟩⟩,⟨⟨(R u65 Z67 65),(R Z1472 u30 30),(R u121 Z2532 121),Z3635⟩,⟨(R Z568 u11 11),Z1756,(R u101 Z2729 101),Z3925⟩,⟨Z909,Z2049,Z2901,Z4015⟩,⟨(R u71 Z1165 71),(R u101 Z2320 101),(R (R Z3205 u122 122) u128 128),Z4130⟩⟩,⟨⟨(R (R Z188 u67 67) u76 76),(R u94 Z1543 94),(R Z2592 u122 122),Z3710⟩,⟨(R u94 Z698 94),Z1845,Z2768,(R Z3951 u76 76)⟩,⟨(R u91 Z954 91),Z2117,(R u57 Z2924 57),Z4053⟩,⟨(R u96 Z1217 96),Z2362,(R u64 (R u60 Z3281 60) 64),Z4157⟩⟩,⟨⟨(R u7 Z340 7),(R u91 Z1597 91),(R u60 Z2649 60),Z3791⟩,⟨(R u65 Z849 65),(R u101 Z1889 101),Z2794,Z3971⟩,⟨Z1020,(R Z2167 u122 122),(R u60 (R u57 Z2950 57) 60),Z4090⟩,⟨(R u121 (R u91 Z1265 91) 121),Z2382,Z3385,(R u121 (R u91 Z1265 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1408,(R Z2487 u128 128),Z3563⟩,⟨Z455,Z1728,Z2679,Z3875⟩,⟨Z894,Z1957,Z2855,Z3998⟩,⟨(R u94 Z1120 94),(R u107 Z2250 107),(R u121 Z3138 121),Z4114⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u96 (R u94 Z1527 94) 96),Z2563,Z3652⟩,⟨Z572,Z1760,(R u101 Z2738 101),Z3935⟩,⟨Z913,Z2054,(R Z2910 u128 128),Z4021⟩,⟨(R u71 Z1174 71),Z2330,Z3251,Z4135⟩⟩,⟨⟨Z261,Z1553,Z2616,Z3733⟩,⟨Z771,Z1857,Z2773,(R Z3956 u76 76)⟩,⟨Z970,Z2138,(R u57 Z2928 57),Z4058⟩,⟨(R u96 Z1223 96),Z2369,Z3322,Z4163⟩⟩,⟨⟨(R u71 Z366 71),(R u96 Z1638 96),(R u60 Z2655 60),Z3827⟩,⟨Z864,(R u101 Z1895 101),Z2798,Z3976⟩,⟨Z1025,(R u107 Z2201 107),(R u57 Z2954 57),Z4094⟩,⟨Z1288,(R u107 Z2420 107),Z3433,Z1288⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u96 (R u91 Z1421 91) 96),(R u57 Z2497 57),Z3569⟩,⟨Z459,Z1735,Z2686,Z3880⟩,⟨Z901,(R u37 (R u7 Z1974 7) 37),Z2863,Z4005⟩,⟨(R u7 Z1135 7),(R (R Z2275 u76 76) u124 124),(R u121 Z3149 121),Z4120⟩⟩,⟨⟨Z155,(R u94 Z1534 94),Z2567,Z3660⟩,⟨(R (R (R Z646 u69 69) u73 73) u79 79),(R Z1787 u43 43),Z2748,(R Z3941 u76 76)⟩,⟨Z921,Z2059,(R u57 Z2916 57),Z4025⟩,⟨Z1194,Z2342,(R (R Z3262 u123 123) u128 128),Z4147⟩⟩,⟨⟨(R Z298 u69 69),(R u96 (R u91 Z1580 91) 96),Z2639,Z3775⟩,⟨(R u96 Z804 96),Z1867,Z2783,Z3961⟩,⟨Z992,Z2142,(R u121 Z2941 121),Z4063⟩,⟨Z1227,Z2373,Z3333,Z1227⟩⟩,⟨⟨(R u71 Z370 71),(R (R u96 Z1657 96) u128 128),Z2659,Z3854⟩,⟨Z873,(R u101 (R Z1904 u69 69) 101),Z2804,Z3981⟩,⟨Z1056,(R (R u107 Z2217 107) u123 123),(R u60 (R u57 Z3001 57) 60),Z4100⟩,⟨Z1312,Z2463,Z3456,Z1312⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z1468 u30 30),(R u121 Z2519 121),Z3606⟩,⟨(R (R Z487 u73 73) u76 76),Z1752,(R Z2698 u124 124),Z3897⟩,⟨Z905,(R u101 (R u71 Z2000 71) 101),Z2889,Z4010⟩,⟨(R u7 Z1149 7),(R u101 Z2304 101),(R Z3183 u30 30),Z4124⟩⟩,⟨⟨Z162,(R u96 (R u94 Z1539 94) 96),Z2577,Z3670⟩,⟨(R Z675 u30 30),Z1834,Z2760,(R Z3947 u76 76)⟩,⟨Z947,(R u57 Z2074 57),(R u57 Z2920 57),Z4030⟩,⟨(R u96 Z1210 96),Z2356,(R u64 (R u60 Z3270 60) 64),Z4152⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u96 (R u91 Z1586 91) 96),(R Z2645 u123 123),Z3782⟩,⟨(R u65 Z840 65),(R u37 Z1873 37),Z2790,Z3967⟩,⟨Z1016,Z2158,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4083⟩,⟨(R u57 Z1244 57),Z2378,Z3339,(R u57 Z1244 57)⟩⟩,⟨⟨Z441,(R u37 (R u1 Z1678 1) 37),Z2663,Z3861⟩,⟨Z879,(R u101 Z1932 101),Z2833,Z3988⟩,⟨(R Z1075 u69 69),Z2236,Z3105,Z4104⟩,⟨(R u94 Z1325 94),Z2472,Z3500,(R u94 Z1325 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u91 (R u75 Z1384 75) 91),(R Z2484 u128 128),Z3536⟩,⟨Z451,Z1712,Z2674,Z3868⟩,⟨Z884,(R u101 Z1937 101),Z2841,Z3994⟩,⟨Z1095,Z2241,(R u121 Z3132 121),Z4110⟩⟩,⟨⟨(R u65 Z69 65),(R u94 Z1474 94),Z2537,Z3641⟩,⟨(R Z569 u11 11),Z1757,(R u101 Z2732 101),Z3927⟩,⟨Z910,Z2051,(R Z2906 u128 128),Z4016⟩,⟨(R u71 Z1167 71),(R u101 Z2322 101),Z3211,Z4131⟩⟩,⟨⟨(R (R Z189 u67 67) u76 76),(R u94 Z1544 94),(R Z2593 u122 122),Z3712⟩,⟨Z758,Z1846,Z2770,(R Z3953 u76 76)⟩,⟨(R u91 Z958 91),Z2119,(R u57 Z2925 57),Z4054⟩,⟨(R u96 Z1219 96),Z2366,Z3317,Z4158⟩⟩,⟨⟨(R u7 Z342 7),(R u96 (R u94 Z1633 94) 96),Z2650,Z3792⟩,⟨(R u65 Z853 65),(R u101 Z1890 101),Z2795,Z3973⟩,⟨Z1021,(R Z2168 u122 122),(R u57 Z2951 57),Z4091⟩,⟨(R u121 Z1270 121),(R u107 Z2409 107),Z3390,(R u121 Z1270 121)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),(R u60 Z1409 60),Z2488,Z3564⟩,⟨Z456,Z1730,Z2680,Z3876⟩,⟨Z895,(R u37 (R u7 Z1962 7) 37),Z2856,Z3999⟩,⟨(R u94 Z1122 94),(R u107 Z2251 107),(R u121 Z3142 121),Z4115⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u96 (R u94 Z1528 94) 96),Z2564,Z3653⟩,⟨Z602,Z1761,(R u101 Z2740 101),Z3937⟩,⟨Z915,Z2055,(R Z2911 u128 128),Z4022⟩,⟨(R u71 Z1175 71),Z2335,(R (R Z3258 u123 123) u128 128),Z4136⟩⟩,⟨⟨Z264,Z1568,Z2618,Z3756⟩,⟨(R u96 Z798 96),Z1860,Z2777,(R Z3958 u76 76)⟩,⟨Z973,Z2139,(R u57 Z2929 57),Z4059⟩,⟨Z1224,Z2370,Z3327,Z4164⟩⟩,⟨⟨(R u71 Z367 71),(R u96 (R u94 Z1643 94) 96),(R u60 Z2656 60),Z3830⟩,⟨Z865,(R u101 Z1896 101),Z2799,Z3978⟩,⟨Z1028,(R u107 (R u75 Z2203 75) 107),(R u57 Z2955 57),Z4095⟩,⟨(R Z1309 u30 30),(R Z2432 u79 79),Z3436,(R Z1309 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u91 Z1422 91),(R u57 Z2499 57),Z3570⟩,⟨Z483,Z1749,Z2689,Z3881⟩,⟨Z902,(R u101 (R u71 Z1988 71) 101),Z2882,Z4006⟩,⟨(R u7 Z1139 7),Z2276,(R u121 Z3150 121),Z4121⟩⟩,⟨⟨Z156,(R u94 Z1535 94),Z2568,Z3663⟩,⟨(R (R (R Z647 u69 69) u73 73) u79 79),(R u107 Z1799 107),Z2753,(R Z3942 u76 76)⟩,⟨Z924,Z2061,(R u57 Z2917 57),Z4027⟩,⟨Z1195,Z2345,(R u64 (R u60 Z3265 60) 64),Z4148⟩⟩,⟨⟨(R u7 Z306 7),(R u96 Z1581 96),(R Z2641 u123 123),Z3776⟩,⟨(R (R Z806 u76 76) u79 79),Z1868,Z2784,Z3962⟩,⟨Z994,Z2143,(R u121 Z2942 121),Z4064⟩,⟨(R u96 Z1228 96),Z2374,Z3335,(R u96 Z1228 96)⟩⟩,⟨⟨Z386,(R u37 (R u1 Z1666 1) 37),Z2660,Z3858⟩,⟨Z875,Z1905,Z2806,Z3983⟩,⟨(R Z1070 u69 69),Z2223,(R u57 Z3010 57),Z4101⟩,⟨(R Z1313 u30 30),Z2465,Z3458,(R Z1313 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z1469 u30 30),(R u121 Z2523 121),Z3613⟩,⟨(R (R Z488 u73 73) u76 76),Z1753,Z2700,Z3903⟩,⟨Z906,Z2011,Z2892,Z4011⟩,⟨Z1151,(R u101 Z2307 101),(R u94 Z3193 94),Z4125⟩⟩,⟨⟨Z179,(R u96 (R u94 Z1540 94) 96),(R Z2588 u122 122),Z3689⟩,⟨(R Z677 u30 30),Z1839,Z2762,(R Z3948 u76 76)⟩,⟨(R u91 Z948 91),(R u121 (R u107 Z2093 107) 121),(R u57 Z2921 57),Z4032⟩,⟨Z1212,Z2358,(R u64 Z3272 64),Z4153⟩⟩,⟨⟨(R u71 Z321 71),(R u96 Z1588 96),(R Z2646 u123 123),Z3783⟩,⟨(R u65 Z843 65),(R u37 Z1879 37),Z2791,Z3968⟩,⟨Z1017,Z2161,(R u60 (R u57 Z2947 57) 60),Z4085⟩,⟨(R u57 Z1245 57),Z2379,Z3352,(R u57 Z1245 57)⟩⟩,⟨⟨Z443,(R u101 (R u65 Z1692 65) 101),(R u60 Z2664 60),Z3862⟩,⟨Z880,(R u101 Z1933 101),Z2834,Z3989⟩,⟨Z1076,(R u60 Z2237 60),(R u57 Z3112 57),Z4105⟩,⟨(R u94 Z1326 94),Z2474,Z3509,(R u94 Z1326 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R u91 Z1389 91) u123 123),(R Z2485 u128 128),Z3547⟩,⟨Z452,Z1724,Z2676,Z3873⟩,⟨Z891,(R u101 Z1939 101),Z2843,Z3995⟩,⟨(R Z1098 u30 30),(R u60 Z2242 60),(R u121 Z3136 121),Z4112⟩⟩,⟨⟨(R u65 Z70 65),(R u94 Z1475 94),Z2541,Z3644⟩,⟨(R Z570 u11 11),Z1758,(R u101 Z2734 101),Z3929⟩,⟨Z911,Z2052,(R Z2907 u128 128),Z4018⟩,⟨(R u71 Z1169 71),Z2325,(R u64 Z3220 64),Z4133⟩⟩,⟨⟨(R (R Z191 u67 67) u76 76),(R u94 Z1546 94),Z2594,Z3713⟩,⟨Z759,Z1847,Z2771,(R Z3954 u76 76)⟩,⟨(R u91 Z961 91),Z2126,(R u57 Z2926 57),Z4055⟩,⟨Z1221,Z2367,Z3319,Z4160⟩⟩,⟨⟨(R u71 Z364 71),(R u96 (R u94 Z1634 94) 96),Z2651,Z3805⟩,⟨(R u65 Z854 65),(R u101 Z1891 101),Z2796,Z3974⟩,⟨Z1022,(R Z2169 u122 122),(R u57 Z2952 57),Z4092⟩,⟨(R u121 (R u91 Z1274 91) 121),Z2411,Z3408,(R u121 (R u91 Z1274 91) 121)⟩⟩⟩,⟨⟨⟨Z35,(R u60 Z1410 60),(R u57 Z2490 57),Z3566⟩,⟨Z457,Z1732,Z2683,Z3877⟩,⟨Z897,(R u37 (R u7 Z1971 7) 37),Z2858,Z4001⟩,⟨Z1125,(R u107 Z2254 107),(R u121 Z3143 121),Z4118⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u96 (R u94 Z1529 94) 96),Z2565,Z3656⟩,⟨Z605,Z1763,(R u101 Z2742 101),(R Z3939 u76 76)⟩,⟨Z916,Z2056,(R u57 Z2914 57),Z4023⟩,⟨Z1182,Z2336,(R (R Z3259 u123 123) u128 128),Z4138⟩⟩,⟨⟨Z267,Z1569,Z2619,Z3762⟩,⟨Z799,Z1865,Z2780,(R Z3959 u76 76)⟩,⟨Z980,Z2140,(R u121 Z2939 121),Z4060⟩,⟨(R u96 Z1225 96),Z2371,Z3328,Z4167⟩⟩,⟨⟨(R u71 Z368 71),(R u96 (R u94 Z1644 94) 96),Z2657,Z3833⟩,⟨Z868,(R u101 Z1898 101),Z2802,Z3979⟩,⟨Z1032,(R u107 Z2207 107),(R u57 Z2956 57),Z4096⟩,⟨(R Z1310 u30 30),Z2435,Z3437,(R Z1310 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u96 (R u91 Z1425 91) 96),(R u57 Z2503 57),Z3589⟩,⟨Z484,Z1750,Z2692,Z3882⟩,⟨Z903,(R u101 (R u71 Z1997 71) 101),Z2886,Z4007⟩,⟨(R u7 Z1146 7),(R u37 Z2278 37),Z3158,Z4122⟩⟩,⟨⟨Z158,(R u96 (R u94 Z1537 94) 96),Z2570,Z3665⟩,⟨Z652,(R Z1814 u67 67),Z2757,(R Z3944 u76 76)⟩,⟨(R Z938 u27 27),Z2064,(R u57 Z2918 57),Z4028⟩,⟨(R Z1206 u32 32),Z2347,(R u64 Z3267 64),Z4149⟩⟩,⟨⟨(R u7 Z315 7),(R u96 Z1583 96),(R Z2642 u123 123),Z3778⟩,⟨Z811,Z1869,Z2786,Z3964⟩,⟨Z995,Z2148,(R u121 Z2943 121),Z4080⟩,⟨Z1235,Z2376,Z3337,Z1235⟩⟩,⟨⟨(R Z410 u11 11),(R u37 (R u1 Z1672 1) 37),(R u60 Z2661 60),Z3859⟩,⟨Z876,(R u37 Z1910 37),Z2807,Z3986⟩,⟨(R Z1072 u69 69),Z2234,(R u64 (R u60 Z3069 60) 64),Z4102⟩,⟨(R Z1314 u30 30),Z2468,Z3477,(R Z1314 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z1470 u30 30),(R u121 Z2525 121),Z3620⟩,⟨Z561,Z1754,(R u37 Z2716 37),Z3917⟩,⟨Z907,Z2035,Z2897,Z4012⟩,⟨(R u71 Z1161 71),(R u101 Z2310 101),(R u94 Z3194 94),Z4128⟩⟩,⟨⟨Z183,(R u96 (R u94 Z1541 94) 96),(R Z2589 u122 122),Z3690⟩,⟨(R Z678 u30 30),Z1843,Z2764,(R Z3949 u76 76)⟩,⟨Z950,(R u121 Z2096 121),(R u57 Z2922 57),Z4033⟩,⟨(R u96 Z1213 96),Z2359,(R u64 (R u60 Z3275 60) 64),Z4154⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),(R u91 Z1590 91),Z2647,Z3784⟩,⟨(R u65 Z845 65),(R u37 Z1880 37),Z2792,Z3969⟩,⟨Z1018,(R Z2164 u122 122),(R u60 (R u57 Z2948 57) 60),Z4086⟩,⟨(R u57 Z1253 57),Z2380,Z3382,(R u57 Z1253 57)⟩⟩,⟨⟨Z444,(R u101 (R u65 Z1698 65) 101),(R u60 Z2665 60),Z3863⟩,⟨Z881,(R u101 Z1934 101),Z2836,Z3990⟩,⟨Z1077,Z2238,(R u57 Z3118 57),Z4107⟩,⟨(R u94 Z1331 94),Z2476,Z3512,(R u94 Z1331 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1394,(R Z2486 u128 128),Z3551⟩,⟨Z453,Z1726,Z2677,Z3874⟩,⟨Z892,(R u101 Z1941 101),Z2850,Z3997⟩,⟨(R Z1102 u30 30),(R u60 Z2243 60),(R u121 Z3137 121),Z4113⟩⟩,⟨⟨(R u65 Z71 65),Z1499,Z2562,Z3651⟩,⟨(R Z571 u11 11),Z1759,(R u101 Z2736 101),Z3931⟩,⟨Z912,Z2053,(R Z2909 u128 128),Z4020⟩,⟨(R u71 Z1171 71),Z2329,Z3237,Z4134⟩⟩,⟨⟨Z247,(R u94 Z1551 94),Z2615,Z3715⟩,⟨Z769,Z1850,Z2772,(R Z3955 u76 76)⟩,⟨(R Z966 u67 67),Z2128,(R u57 Z2927 57),Z4056⟩,⟨(R u96 Z1222 96),Z2368,Z3321,Z4161⟩⟩,⟨⟨(R u71 Z365 71),(R u96 (R u94 Z1635 94) 96),(R u60 Z2652 60),Z3816⟩,⟨Z859,(R u101 Z1892 101),Z2797,Z3975⟩,⟨Z1023,(R u107 (R u75 Z2200 75) 107),(R u57 Z2953 57),Z4093⟩,⟨(R u121 (R u91 Z1276 91) 121),(R u107 Z2414 107),Z3432,(R u121 (R u91 Z1276 91) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u60 Z1414 60),(R u57 Z2493 57),Z3568⟩,⟨Z458,Z1734,Z2685,Z3879⟩,⟨Z899,(R u37 (R u7 Z1973 7) 37),Z2859,Z4004⟩,⟨Z1129,Z2260,(R u121 Z3144 121),Z4119⟩⟩,⟨⟨Z141,(R u96 (R u94 Z1530 94) 96),Z2566,Z3658⟩,⟨Z609,Z1765,(R u101 Z2746 101),(R Z3940 u76 76)⟩,⟨Z917,Z2057,(R u57 Z2915 57),Z4024⟩,⟨Z1183,Z2341,(R (R Z3260 u123 123) u128 128),Z4139⟩⟩,⟨⟨Z289,(R (R Z1578 u27 27) u32 32),Z2627,Z3763⟩,⟨(R u96 Z800 96),Z1866,Z2781,Z3960⟩,⟨Z991,Z2141,(R u121 Z2940 121),Z4061⟩,⟨(R u96 Z1226 96),Z2372,Z3331,(R u96 Z1226 96)⟩⟩,⟨⟨(R u71 Z369 71),(R u96 (R u94 Z1646 94) 96),(R u60 Z2658 60),Z3835⟩,⟨Z871,(R u101 Z1901 101),Z2803,Z3980⟩,⟨Z1050,(R u107 (R u75 Z2214 75) 107),(R u60 (R u57 Z3000 57) 60),Z4099⟩,⟨(R Z1311 u30 30),Z2457,Z3439,(R Z1311 u30 30)⟩⟩⟩,⟨⟨⟨Z61,(R u96 Z1431 96),(R u121 Z2516 121),Z3591⟩,⟨Z486,Z1751,(R Z2697 u124 124),(R Z3895 u76 76)⟩,⟨Z904,(R u101 (R u71 Z1999 71) 101),Z2888,Z4008⟩,⟨(R u7 Z1148 7),Z2299,(R u64 Z3172 64),Z4123⟩⟩,⟨⟨Z161,(R u96 (R u94 Z1538 94) 96),Z2573,Z3668⟩,⟨Z656,Z1818,Z2758,(R Z3946 u76 76)⟩,⟨(R u91 Z945 91),(R u57 Z2070 57),(R u57 Z2919 57),Z4029⟩,⟨Z1209,Z2348,(R u64 (R u60 Z3269 60) 64),Z4151⟩⟩,⟨⟨(R u7 Z316 7),(R u96 (R u91 Z1584 91) 96),(R Z2644 u123 123),Z3780⟩,⟨Z833,Z1870,Z2788,Z3966⟩,⟨Z996,Z2154,(R u121 Z2944 121),Z4081⟩,⟨(R u57 Z1242 57),Z2377,Z3338,(R u57 Z1242 57)⟩⟩,⟨⟨Z440,(R u37 (R u1 Z1677 1) 37),(R u60 Z2662 60),Z3860⟩,⟨Z877,(R u37 Z1911 37),Z2811,Z3987⟩,⟨(R Z1073 u69 69),(R u60 Z2235 60),(R u60 Z3076 60),Z4103⟩,⟨(R u94 Z1320 94),Z2470,Z3483,(R u94 Z1320 94)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z1471 u30 30),(R u121 Z2529 121),Z3632⟩,⟨(R Z567 u11 11),Z1755,Z2722,Z3921⟩,⟨Z908,Z2048,Z2898,Z4013⟩,⟨(R u71 Z1163 71),(R u101 Z2311 101),(R u94 Z3204 94),Z4129⟩⟩,⟨⟨Z186,(R u96 (R u94 Z1542 94) 96),(R Z2591 u122 122),Z3708⟩,⟨(R u94 Z690 94),Z1844,Z2766,(R Z3950 u76 76)⟩,⟨(R u91 Z952 91),(R u121 (R u107 Z2102 107) 121),(R u57 Z2923 57),Z4052⟩,⟨Z1215,Z2361,(R u64 (R u60 Z3276 60) 64),Z4156⟩⟩,⟨⟨Z334,(R u91 Z1592 91),Z2648,Z3786⟩,⟨(R u65 Z847 65),(R u37 (R Z1888 u5 5) 37),Z2793,Z3970⟩,⟨Z1019,(R Z2166 u122 122),(R u60 (R u57 Z2949 57) 60),Z4089⟩,⟨(R u57 Z1254 57),Z2381,Z3384,(R u57 Z1254 57)⟩⟩,⟨⟨Z447,(R u101 (R u65 Z1703 65) 101),Z2666,Z3864⟩,⟨Z882,(R u101 Z1935 101),Z2837,Z3992⟩,⟨Z1082,(R u60 Z2239 60),(R u57 Z3123 57),Z4108⟩,⟨(R Z1338 u122 122),Z2479,Z3515,(R Z1338 u122 122)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2446757 ok2446757)
