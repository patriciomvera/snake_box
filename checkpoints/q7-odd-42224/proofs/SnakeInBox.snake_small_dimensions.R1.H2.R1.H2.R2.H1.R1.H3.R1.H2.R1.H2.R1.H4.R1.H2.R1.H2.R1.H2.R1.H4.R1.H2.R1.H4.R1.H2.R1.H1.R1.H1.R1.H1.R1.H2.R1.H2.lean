import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2226918 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 9224227824150620029098) (lf 15772475619) (lf 3449251)) (node (lf 14161207443) (lf 581699) (lf 110621361578709332299202606) (lf 123155503644696)) (node (lf 103914386186381) (lf 663631) (lf 69826438225983) (lf 116560715481146)) (node (lf 58826892337187) (lf 136904298930329) (lf 3326247) (lf 16107044943))) (node (node (lf 1630343) (lf 12953559227) (lf 1908841) (lf 3506559)) (node (lf 14295441557) (lf 98531217821735768159698950) (lf 13577312604388730732592) (lf 116558702215196)) (node (lf 10805829783) (lf 132505178546321) (lf 17114734785) (lf 123158187999296)) (node (lf 12819226791) (lf 53332555817045) (lf 3547567) (lf 123159664394326))) (node (node (lf 647199) (lf 69823350956079) (lf 136905372803273) (lf 13422878792)) (node (lf 7895918115861830975622) (lf 119310502109321) (lf 1040471) (lf 1695788)) (node (lf 53328528744465) (lf 990910679573217476) (lf 3195139) (lf 1597540)) (node (lf 16174686353) (lf 139103053766813) (lf 3490133) (lf 16912449636))) (node (node (lf 5435957257) (lf 35738356260921) (lf 68727060930661) (lf 16912449543)) (node (lf 32437673631771) (lf 1794243) (lf 17114816699) (lf 13893025846)) (node (lf 10847144912193109417990) (lf 136903762043093) (lf 3260687) (lf 13422592072)) (node (lf 100617260679318) (lf 105785658228184424395685918) (lf 3506533) (lf 100617260679318)))) (node (node (node (lf 872488965) (lf 1548349) (lf 195720049893444) (lf 3187075)) (node (lf 15944596496403) (lf 1859779) (lf 140203907735783) (lf 136349643374616)) (node (lf 6936696433977169445004) (lf 1712335) (lf 17114718431) (lf 126456320278586)) (node (lf 59927477755949) (lf 9150593986187843141784) (lf 3178801) (lf 16912449615))) (node (node (lf 10268844169) (lf 12953559197) (lf 66528037642343) (lf 10470088732)) (node (lf 30238650343447) (lf 8486466157489704943750) (lf 2056419) (lf 126454307012636)) (node (lf 14966579355) (lf 14698602707) (lf 16980582593) (lf 136352327729216)) (node (lf 35737416622125) (lf 68725718605853) (lf 3342663) (lf 136353804124246))) (node (node (lf 1302673) (lf 106115691372719) (lf 1630363545496281130) (lf 14362001415)) (node (lf 10330320810210796666888) (lf 8560262142083443769480) (lf 712759) (lf 819244)) (node (lf 123705863954589) (lf 990910679573102740) (lf 3416479) (lf 16107724912)) (node (lf 1466515) (lf 139103053717709) (lf 3539291) (lf 138553901154406))) (node (node (lf 10805715081) (lf 35738356162593) (lf 68726792429645) (lf 85772107743256)) (node (lf 87421711769747) (lf 1679437) (lf 2072701) (lf 12214632502)) (node (lf 127005875364007) (lf 123709622509721) (lf 3408153) (lf 138551887888456)) (node (lf 66524816023607) (lf 140202699612375) (lf 3211631) (lf 66524816023607)))) (node (node (node (lf 1105927) (lf 33539064438813) (lf 128108608413863) (lf 3416479)) (node (lf 46730922074117) (lf 55531042054213) (lf 8855513644349823500462) (lf 100066027552796)) (node (lf 4228128799) (lf 1712209) (lf 17114833145) (lf 139650460008506)) (node (lf 11068532865973856059404) (lf 1558297154291458074) (lf 3277119) (lf 117661971955796))) (node (node (lf 24740957921293) (lf 1564735) (lf 66527500738633) (lf 12214919222)) (node (lf 118207768879251) (lf 12101532530700077023300) (lf 1859763) (lf 139648446742556)) (node (lf 1318945) (lf 1744981) (lf 16712081633) (lf 1597519)) (node (lf 62126769446957) (lf 68725987057741) (lf 3195211) (lf 126458870415456))) (node (node (lf 1433759) (lf 105015911309471) (lf 16040943787) (lf 819207)) (node (lf 119307817394327) (lf 876623) (lf 16712016089) (lf 16912449580)) (node (lf 123705863938193) (lf 119311441649815) (lf 3178761) (lf 16913031292)) (node (lf 1548467) (lf 8265136760400524181660) (lf 3408225) (lf 139654083887216))) (node (node (lf 7674638256168252833928) (lf 11806208975238779568176) (lf 138554371817676) (lf 105563317338136)) (node (lf 981871590655615122) (lf 5167947789) (lf 1711436585126035516) (lf 138550679928886)) (node (lf 1908903) (lf 123709622493385) (lf 3522841) (lf 14362001487)) (node (lf 1405189058262908952) (lf 1585320401457348688) (lf 3441009) (lf 1405189058262908952)))) (node (node (node (lf 581639) (lf 68723839311917) (lf 1071984270166999206) (lf 3539325)) (node (lf 117108257235091) (lf 97926681079912863791333380) (lf 13577312605488510992464) (lf 13087506460)) (node (lf 4228112407) (lf 53331750363153) (lf 17114800369) (lf 12885549120)) (node (lf 12819243183) (lf 14967070875) (lf 3440961) (lf 131955623329876))) (node (node (lf 9887797121270329483268) (lf 69823350956091) (lf 16175145191) (lf 12886007872)) (node (lf 100615985488019) (lf 119310502125705) (lf 991335) (lf 548908)) (node (lf 35736342732825) (lf 186922681532436) (lf 1144052860462170336) (lf 14362894422)) (node (lf 12953460911) (lf 68725718556701) (lf 3178833) (lf 139653010145376))) (node (node (lf 1187857) (lf 140200551833759) (lf 68727060930667) (lf 16107044871)) (node (lf 972861642219094152) (lf 1794253) (lf 16980599003) (lf 12214362166)) (node (lf 8265006124671624741008) (lf 999917878962077846) (lf 3195149) (lf 13893173320)) (node (lf 105015642742935) (lf 69825498701915) (lf 3514795) (lf 105015642742935))) (node (node (lf 10403094675) (lf 11806208974138999439392) (lf 62129856929839) (lf 10201194520)) (node (lf 85837127663781805736280084) (lf 14832738501) (lf 16980353213) (lf 13087752250)) (node (lf 1400875) (lf 119311307448473) (lf 3522845) (lf 819279)) (node (lf 1414164371881811994) (lf 1585320401323032608) (lf 3539313) (lf 1414164371881811994))))) (node (node (node (node (lf 1204359) (lf 9224227824150620029082) (lf 128658297348290) (lf 3473785)) (node (lf 14161240211) (lf 1614019) (lf 110621361574202983892762670) (lf 10201366552)) (node (lf 121508719730843) (lf 647239) (lf 1720444884026638398) (lf 117660227125306)) (node (lf 58827831877675) (lf 136903761928345) (lf 3391789) (lf 16107823216))) (node (node (lf 1122313) (lf 139101174472891) (lf 62129454243941) (lf 10200743943)) (node (lf 14295474325) (lf 127008023060679) (lf 16175194289) (lf 117658213859356)) (node (lf 12819112095) (lf 14430150867) (lf 17114603713) (lf 12885721152)) (node (lf 16040452263) (lf 68725987057755) (lf 3195205) (lf 14362116182))) (node (node (lf 647215) (lf 96114251522628260181950494) (lf 16712081641) (lf 1105999)) (node (lf 7896026205551422750854) (lf 7969930299079227113608) (lf 1040439) (lf 14227767340)) (node (lf 53330676293657) (lf 990910679573217428) (lf 3227907) (lf 15435874371)) (node (lf 1080969475564880016) (lf 123709890928845) (lf 3539285) (lf 17046683748))) (node (node (lf 5436219409) (lf 35738356260913) (lf 62129722662957) (lf 16912539772)) (node (lf 32437539397651) (lf 1925315) (lf 16846250171) (lf 116560447045686)) (node (lf 12282355879) (lf 119311441764505) (lf 3326223) (lf 126457259802696)) (node (lf 104465886920854) (lf 105785658223678075989245982) (lf 3539301) (lf 104465886920854)))) (node (node (node (lf 1409359877) (lf 35738222026797) (lf 195720318328900) (lf 3219847)) (node (lf 46730922074131) (lf 1613893) (lf 132507192058031) (lf 138548666662936)) (node (lf 8117288054694580748428) (lf 1695943) (lf 17114718399) (lf 131953878499386)) (node (lf 59926672416781) (lf 9150593986187708924056) (lf 3211577) (lf 16913129596))) (node (node (lf 13490069641) (lf 16980123837) (lf 62129454243913) (lf 360455)) (node (lf 47832447000599) (lf 1646665) (lf 2056403) (lf 131951865233436)) (node (lf 12819095703) (lf 14430134419) (lf 16980517089) (lf 138551351017536)) (node (lf 62125695688749) (lf 53332555767885) (lf 3424585) (lf 138552827412566))) (node (node (lf 1433745) (lf 106115691372703) (lf 15906726115) (lf 14362402902)) (node (lf 10330428900450345598996) (lf 8560262142083443753096) (lf 2039929) (lf 15435874348)) (node (lf 106113677910169) (lf 1761367) (lf 3449251) (lf 16643981379)) (node (lf 12550856883) (lf 121510330736797) (lf 3244383) (lf 139653412798566))) (node (node (lf 11879456905) (lf 35738222010417) (lf 68726792429613) (lf 10200907800)) (node (lf 102815008792731) (lf 5436448837) (lf 208915598770268) (lf 126456051843126)) (node (lf 1035927981531652230) (lf 136903762043081) (lf 3424537) (lf 139651399532616)) (node (lf 66524279136281) (lf 8265145767599913156766) (lf 3285391) (lf 66524279136281)))) (node (node (node (lf 73735) (lf 68723570860077) (lf 131407143526599) (lf 3441021)) (node (lf 46731190509573) (lf 55531042086981) (lf 9372026984762365821102) (lf 102265050841116)) (node (lf 2080595991) (lf 53331750395977) (lf 17114833137) (lf 12885450816)) (node (lf 11068532865974057410572) (lf 14967087323) (lf 3350935) (lf 123159530176596))) (node (node (lf 24740957888517) (lf 35738356244535) (lf 66528037642313) (lf 12482723847)) (node (lf 100615985504407) (lf 12101532530700077006856) (lf 1728691) (lf 12214255660)) (node (lf 35736342749209) (lf 51132995510293) (lf 16712081601) (lf 1695939)) (node (lf 62125695672337) (lf 53332555702301) (lf 3244363) (lf 131956428636256))) (node (node (lf 1695903) (lf 140200551866551) (lf 15772442795) (lf 1106020)) (node (lf 88520954912905) (lf 12175328519692063703106) (lf 16712007896) (lf 17046683692)) (node (lf 106113677861009) (lf 999917878962176198) (lf 3211529) (lf 17046683715)) (node (lf 1548437) (lf 9298167940976811278492) (lf 3440993) (lf 138555109113976))) (node (node (lf 1204243) (lf 11806208975238779568160) (lf 1957999) (lf 10201096216)) (node (lf 981886983952629915) (lf 100344827939109294114897932) (lf 1711436585126035516) (lf 139650191573046)) (node (lf 15637733513) (lf 136904298930389) (lf 3195163) (lf 14362992726)) (node (lf 1531963) (lf 1585320401457348640) (lf 3457393) (lf 1531963)))) (node (node (node (lf 1122439) (lf 68723839311901) (lf 1044962122311188646) (lf 3359103)) (node (lf 10537312403) (lf 117111747322053) (lf 13577312605488510992432) (lf 109961632350236)) (node (lf 6375596055) (lf 62128917192721) (lf 17114800353) (lf 13893107776)) (node (lf 11745452199) (lf 14698569883) (lf 3473729) (lf 136353669906516))) (node (node (lf 112710479126669) (lf 35738356211759) (lf 136904835915977) (lf 1597447)) (node (lf 118209782145171) (lf 128106595147913) (lf 991319) (lf 1597484)) (node (lf 53328528777241) (lf 1531274456545656852) (lf 1144052859925168320) (lf 15033172035)) (node (lf 16174686383) (lf 123709890978005) (lf 3391829) (lf 15435874404))) (node (node (lf 1140957193) (lf 7084410014100092207262) (lf 62129722712109) (lf 16107233392)) (node (lf 972865490711134344) (lf 1925325) (lf 16980598971) (lf 13087719478)) (node (lf 159432004911139) (lf 999917328870719638) (lf 3162383) (lf 116561655005256)) (node (lf 855784546461073558) (lf 69825498701911) (lf 3391845) (lf 855784546461073558))) (node (node (lf 14161191059) (lf 12953575613) (lf 69826572574823) (lf 13892780056)) (node (lf 85837127663781805736280076) (lf 15906480325) (lf 1139548160517701820) (lf 109963645616186)) (node (lf 32438747504683) (lf 136903762026649) (lf 3359011) (lf 1695844)) (node (lf 1414163272302936090) (lf 15101321437) (lf 3252619) (lf 1414163272302936090))))) (node (node (node (node (lf 1597587) (lf 9224218816401005428890) (lf 1603340847951945796) (lf 3506553)) (node (lf 7748434236364146507923) (lf 1630403) (lf 132507192090855) (lf 126454038577176)) (node (lf 121508719763613) (lf 778319) (lf 17114816735) (lf 123157785346106)) (node (lf 15704899755) (lf 8265118743802991411352) (lf 3457325) (lf 16643981391))) (node (node (lf 40133852274697) (lf 12685107357) (lf 66527500755045) (lf 10201653272)) (node (lf 954848893111279762) (lf 7896134315035445444742) (lf 16174948529) (lf 123155772080156)) (node (lf 10671579287) (lf 14698586323) (lf 16980582641) (lf 126456722931776)) (node (lf 16040583343) (lf 53332555816989) (lf 3227973) (lf 126458199326806))) (node (node (lf 9961593105864873607174) (lf 106115691405495) (lf 16175145161) (lf 1695879)) (node (lf 1253401) (lf 8560226109437932765320) (lf 843863) (lf 14362001452)) (node (lf 53330676293649) (lf 972894631594852500) (lf 3252619) (lf 15436636262)) (node (lf 1499315) (lf 139103322218709) (lf 3359063) (lf 131956831289446))) (node (node (lf 10805715085) (lf 35738356260897) (lf 68727060930637) (lf 17046683655)) (node (lf 50031738724379) (lf 1925339) (lf 16846119099) (lf 117659958689846)) (node (lf 15503581351) (lf 123709622509769) (lf 3277079) (lf 131954818023496)) (node (lf 855784546461073558) (lf 140202833862871) (lf 3359083) (lf 855784546461073558)))) (node (node (node (lf 4630585349) (lf 35738222026781) (lf 1603340847951945796) (lf 3375485)) (node (lf 15944596496389) (lf 46734412161093) (lf 140203773485287) (lf 139648178307096)) (node (lf 8117414157133615939732) (lf 1827023) (lf 17114587327) (lf 136351925076026)) (node (lf 11068316686594672508940) (lf 6376104027) (lf 3359035) (lf 17046683727))) (node (node (lf 13490135177) (lf 16980091037) (lf 66528037642341) (lf 1105964)) (node (lf 84023517546408279781031942) (lf 57729796874309) (lf 2056371) (lf 136349911810076)) (node (lf 14966579351) (lf 14698569875) (lf 16980517057) (lf 139650862661696)) (node (lf 62126769446959) (lf 68725987057749) (lf 3457353) (lf 139652339056726))) (node (node (lf 1302663) (lf 140200686117047) (lf 16040943843) (lf 15033171975)) (node (lf 10330428900450345598984) (lf 647245) (lf 8121032761) (lf 16107044908)) (node (lf 123705863954585) (lf 1540282755446259734) (lf 3514795) (lf 16644595832)) (node (lf 12282388627) (lf 139103053717661) (lf 3277151) (lf 136355548954736))) (node (node (lf 11879587985) (lf 35737953509409) (lf 59930162339885) (lf 100065759117336)) (node (lf 102814874558611) (lf 5436448781) (lf 208915598770236) (lf 131953610063926)) (node (lf 1450151) (lf 119311441666201) (lf 3473689) (lf 14227767375)) (node (lf 66524816023577) (lf 9371954918371161129118) (lf 3342703) (lf 66524816023577)))) (node (node (node (lf 188423) (lf 68723570860061) (lf 127008828350631) (lf 3473789)) (node (lf 86321931657363) (lf 55531042021381) (lf 9372022478413690945710) (lf 105563585773596)) (node (lf 4228112411) (lf 62128917192781) (lf 17114833121) (lf 13087801408)) (node (lf 4228259887) (lf 14832853203) (lf 3375425) (lf 14227898452))) (node (node (lf 42334217805837) (lf 35738356244527) (lf 136905372803303) (lf 12483354682)) (node (lf 118208171548823) (lf 119310502125765) (lf 137454121795762) (lf 12482723884)) (node (lf 53328528793625) (lf 186923151433796) (lf 16711950529) (lf 14228676692)) (node (lf 62126769446929) (lf 68725987057693) (lf 3342667) (lf 136354475212896))) (node (node (lf 1695919) (lf 140200551866543) (lf 1941613) (lf 15435874311)) (node (lf 720660063086346376) (lf 1695949) (lf 17114833147) (lf 102266795671606)) (node (lf 123705863905425) (lf 999917878962176150) (lf 3227913) (lf 17047249022)) (node (lf 12617924756) (lf 1826911) (lf 3473761) (lf 139654620758136))) (node (node (lf 1812127763) (lf 11806208975238779502624) (lf 62129856929895) (lf 13087473688)) (node (lf 981886983952621714) (lf 14027432133) (lf 16980598973) (lf 105565599039546)) (node (lf 1908913) (lf 123709622493337) (lf 3391773) (lf 15033172047)) (node (lf 34638576050203) (lf 12986944728738600452128) (lf 3482023) (lf 34638576050203)))) (node (node (node (lf 1237127) (lf 68723570745373) (lf 1071984270166769830) (lf 3383707)) (node (lf 14295408787) (lf 112163609419970) (lf 13577312605488510795824) (lf 10469629980)) (node (lf 6375858207) (lf 101553901283135817486237712) (lf 17114800321) (lf 116561118134336)) (node (lf 12819226795) (lf 9224371956933029675162) (lf 3506497) (lf 138552693194836))) (node (node (lf 253969) (lf 35738356211743) (lf 16712016103) (lf 1105987)) (node (lf 118209782210711) (lf 119311039013061) (lf 991287) (lf 13422362668)) (node (lf 53330676293661) (lf 121510599237829) (lf 1135043461647171776) (lf 15033983072)) (node (lf 12953460881) (lf 139103053766869) (lf 3424597) (lf 16107044964))) (node (node (lf 5435957261) (lf 9371810785588751483038) (lf 59930565189677) (lf 16643981319)) (node (lf 972865490711117960) (lf 1794255) (lf 17114816747) (lf 109963377180726)) (node (lf 1368103) (lf 123709622509781) (lf 3211535) (lf 117661166649416)) (node (lf 104465887019174) (lf 53332690001951) (lf 3424613) (lf 104465887019174))) (node (node (lf 10403111059) (lf 1597507) (lf 62129856897071) (lf 116558433779736)) (node (lf 85837127663781805736230924) (lf 13758931085) (lf 2089087) (lf 12482895930)) (node (lf 58827026571307) (lf 136904298930377) (lf 3424547) (lf 15435874383)) (node (lf 138001528627387) (lf 15101321377) (lf 3408249) (lf 138001528627387))))) (node (node (node (node (lf 13020315782) (lf 9224227823600260169882) (lf 195720318353509) (lf 3539321)) (node (lf 1220629) (lf 1728707) (lf 140203907735787) (lf 131951596797976)) (node (lf 121508719730829) (lf 909391) (lf 17114816703) (lf 12483067962)) (node (lf 26941055131661) (lf 9150593986187843240088) (lf 3522861) (lf 16644694136))) (node (node (lf 9740205138888510980100) (lf 16980091067) (lf 57731273498697) (lf 10469212167)) (node (lf 1237015) (lf 8486430125394151096454) (lf 8892402629997261095088) (lf 10469802012)) (node (lf 12819095707) (lf 14295916691) (lf 16980582625) (lf 131954281152576)) (node (lf 1450033) (lf 68725718605909) (lf 3227975) (lf 131955757547606))) (node (node (lf 1187975) (lf 140200686117051) (lf 16712016073) (lf 14228185172)) (node (lf 31338296188949) (lf 8560262138234951729288) (lf 843831) (lf 15033172012)) (node (lf 88521357631641) (lf 990909030104334484) (lf 3350935) (lf 16107044931)) (node (lf 1532083) (lf 123709890928797) (lf 3490139) (lf 136354877866086))) (node (node (lf 11879456909) (lf 35738356228129) (lf 68727060930605) (lf 17046757502)) (node (lf 10404369013426501148690) (lf 1053962173398220994) (lf 9372081034554964132026) (lf 123157516910646)) (node (lf 15503646887) (lf 136904298930391) (lf 3326231) (lf 136352864600136)) (node (lf 35737953558553) (lf 123710025162911) (lf 3457387) (lf 35737953558553)))) (node (node (node (lf 4630618117) (lf 68723839311931) (lf 1892455) (lf 3391869)) (node (lf 46731190542357) (lf 55530505183301) (lf 140203773452463) (lf 10469343260)) (node (lf 8117414155484147122316) (lf 1958095) (lf 1148555359906676926) (lf 138550948364346)) (node (lf 11068532865974057410602) (lf 6376087579) (lf 3195197) (lf 17047347326))) (node (node (lf 1155085) (lf 1135012671898730652) (lf 62129454227529) (lf 12214255623)) (node (lf 100615582834835) (lf 57729259970569) (lf 1859795) (lf 138548935098396)) (node (lf 14966841503) (lf 8043744303020015894674) (lf 16980385985) (lf 13423370312)) (node (lf 35737416605713) (lf 53332555767837) (lf 3162443) (lf 15033204832))) (node (node (lf 1433735) (lf 105015911309487) (lf 16846282987) (lf 15033491552)) (node (lf 10330428900450345582600) (lf 745551) (lf 206716307046456) (lf 16643981356)) (node (lf 88521223381137) (lf 119311441748119) (lf 3547567) (lf 16912449603)) (node (lf 12550824083) (lf 139103053652125) (lf 3342687) (lf 138554572243056))) (node (node (lf 14027202705) (lf 96716463925156082222497824) (lf 68726792233005) (lf 102264782405656)) (node (lf 120409073885339) (lf 6241755205) (lf 208915598639164) (lf 136351656640566)) (node (lf 1368201) (lf 136903762043033) (lf 3490073) (lf 14228774996)) (node (lf 1405189058732695606) (lf 1843297) (lf 3408241) (lf 1405189058732695606)))) (node (node (node (lf 319495) (lf 35738221912093) (lf 1071984270166999238) (lf 3506557)) (node (lf 10268876947) (lf 97926090784102505085681668) (lf 1974385) (lf 10469531676)) (node (lf 6375596059) (lf 62128917192777) (lf 17114833089) (lf 109964048269376)) (node (lf 4228243499) (lf 16846151899) (lf 3408193) (lf 126458065109076))) (node (node (lf 9887797112474236461060) (lf 35738356244511) (lf 132506789404873) (lf 12885426183)) (node (lf 118209782161559) (lf 128107668906183) (lf 1040505) (lf 12885426220)) (node (lf 53330676293663) (lf 186923151433748) (lf 16175079617) (lf 14362001475)) (node (lf 11216124826914795126800) (lf 68725718556749) (lf 3457357) (lf 138553498501216))) (node (node (lf 927837191354318982) (lf 140200551833775) (lf 62129722712165) (lf 15436144742)) (node (lf 972865490711134356) (lf 1679555) (lf 16980599019) (lf 105565330604086)) (node (lf 8265006124671624773776) (lf 972895731106496662) (lf 3178765) (lf 13422420040)) (node (lf 1499191) (lf 53332690034775) (lf 3490145) (lf 139654889193596))) (node (node (lf 10134659219) (lf 11806208975238511067168) (lf 69826572574827) (lf 109961363914776)) (node (lf 1286173) (lf 14832771277) (lf 16980484285) (lf 12482797626)) (node (lf 127555161342088) (lf 136903762026697) (lf 3440925) (lf 15034081376)) (node (lf 1414164371881812010) (lf 1585320401457250336) (lf 3506545) (lf 1414164371881812010)))) (node (node (node (lf 1368199) (lf 11658900734477227884572) (lf 1071983720075411622) (lf 3408255)) (node (lf 10537345173) (lf 1630279) (lf 13577312605488242360368) (lf 13892812828)) (node (lf 10805829787) (lf 114912724066449) (lf 17114734817) (lf 117660629778496)) (node (lf 16040452267) (lf 1810525) (lf 3522881) (lf 139652204838996))) (node (node (lf 647185) (lf 69823350956087) (lf 15638257865) (lf 1597575)) (node (lf 6715326495144419672198) (lf 128107668906181) (lf 1040487) (lf 647212)) (node (lf 35736342700049) (lf 121510330671253) (lf 3187075) (lf 819267)) (node (lf 16174817457) (lf 121510733455517) (lf 3473749) (lf 16643981412))) (node (node (lf 3288473609) (lf 1581121) (lf 68726792478765) (lf 16644104312)) (node (lf 1269787) (lf 1925327) (lf 17114816731) (lf 12214460470)) (node (lf 56628540137507) (lf 119311441764553) (lf 3244303) (lf 123158724870216)) (node (lf 104465887019158) (lf 69825498701855) (lf 3457381) (lf 104465887019158))) (node (node (lf 12013723795) (lf 565315) (lf 69826572574767) (lf 117657945423896)) (node (lf 103914654638235) (lf 15906611405) (lf 8523604031) (lf 13893058618)) (node (lf 32438613270563) (lf 123709622395033) (lf 3457315) (lf 15436734566)) (node (lf 7010609527555859234970) (lf 15101304993) (lf 3424633) (lf 7010609527555859234970))))))
set_option maxRecDepth 524288 in
private def p2226918 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17fe257841e8a970c5c267854b0bfd24762ef840692370e0c22382c7805a0b1a48cc3ad066d232e10788ca922f0a44202491589e2244e2de83369223199c3aa8006921f0c5c4864909888624243e8490d89da242e41684a0921311843e149078bbe1012482c13b07f121d627585df90ea177a2b8c46109d915ae300856a8a9f153c2b84903836207b42ed48ff8b2e09ca2aec55d0089238e0f681b110f922de25d87ac914702840ea47d9814607522a4c31d09eb01142dc86090ab5136626a88ff0e5a1d5426d87110cce12b426c87d509ea228c04386b10a4a149c10687d10f72001c1d7813d0da601dc19b81b111c6170c2cf827489b313543e1854909aa23fc26c872c8a9313543ec876b0a92108445b454989aa1f643b585490fa2111445b48ed82ce077245bc4bb116e1eb243ec13d0bb721f4267454989aa133c2fe85490bb623b420348ff89aa23fc3798529120312f43ea48ff845612b426a81d50eaa199c003807703c2059c3e5852911fb12e43ea48fb80ee07523ecc4d50fb21f0a47bc83907f11f6626a87d9086210bc3ea85250fa123be29387b889eb12b427a81d48ff30c5c0a182b304ee1fe42d547d989ea0a4447785490ba2135447b87d509aa199c3aa84ad11461f6429485250a4e1ac4346872d0fa21ee409c83af11f30c5c1fc48f789aa1d543338007095a12e425e84bb0f961bcc3d6816711eb02ec0f044d983da07a434686f3095a135433387550fb2228c26d84d90956074c00380af03be021409380f28b6716cc16948f3827209ca478c4bd0de523be2ed8408902b13143d645bb902a16ea476c4630da523ae05b835691d3111c473c38309a52396148842f0819238e25682310466077c37948e18286032a07ac07d01e9237e1b784d291bb0ebc46dc2910675236625c87ca916f12a425c84bd0f9622dc37948d7816e077a46ac2910f8503d609280f48adf133c06586050bb215ba137c1e103ba029c11880cb04de234e3fc856a91a307140f0480f829a203a467c0b703c123360d88467119708cc27688c9900209c20ffc20103fe139409280f0918f050c462c83b09d9171630e85c49187011412185610bd61642460c7ef09d922fe0598056917b04c41394699847e09c2314c6990c52001a409c8130b1922ee22784b4837706ec02b45af917616bc35548bb899e22e621686a6916f0a8c0b3841a8b5f133c2d7869b084212dc25c84bb097a1ac435486a30d22122445ac2a302ce10722d7c4cf08621a9a29fc53f0b5e0b4a459c0b710fd22c60da88af86361282456c2a9087e0a92094c12907320fb2455c23309de200413a45bd8c26094630085bc81d703ac128820291530e7c1a348a7834205da452c47b0931208610c866a8b6316c41694675846607e2312c6250cea208433a8625114708b444548a184161c3a44fc7b704321b1a44ec1c503a9226e2dd82310a92165c13a489984321a3a36dc6db000d0676118823f033a080a44bc3cd06460d0a0cec4db09c21f5a08fc11f04060814091819c912b197c3a6882103a9224e12981de91232234447c09b03a922363128675000d222e0ea809b000d22261d683f8910f09140ef488582c6015a308c1cf000d06760ce80568aeb18442ba488384b2077a440c4e1040d21fe151835690fb1fec13c487b88d613b243cc807081921de0c9858509d921d62fa861490e7001c1418285058d21c62ef85f50b7d21be0b1824903c521b60cc886b8246015a2bcc54f0af1161630a85f50b0921a60dc805690cf17bc432c6110bb5218e123820290c315242e883f88a970fe42a585d290bf0a8c20d45738c1615ca42ec5970b0718442c1485b813a213242cc65b0e921f3c003822b10af072404b81d490ab0fe4418c8310b75201e40385da90a7201c2ba48518bb615242f784a08e6b1cd4003484f87060de43cd484d864e02122eec6010bb91be637c8635000d212e28a87209093152c2de833a837f06fc0bb484781420de406c48458f261e7c28d879a90870e0c1b687a888fb11f423a8841808a0b4c2ae860b0b6120fe17283d28e5f07740f0812b01811906320872f000d20f61e383429077200413c48398b3a175e2ec85d6906f0dec269483587e620ce30788318c221742417c32306ad20b63ff85ee9057072404e81d490530ebc09e83f28c37187430d4827838a077a412c6010bfd208e19384b490430724003481f824a01f405f481d87b60fca40dc1c502ce077420d841d080206942494819864a12d240bc32306a52056308856890271874306409981320c9c1a14811877213ba407c15500ad16a601180cc8aa30114013855b0c1215422b1c5a90a8f01142a38562901b0ed41f945c186de1d722a6c54d0b81202e0a188049013200413948078c22165a402c273100713bc400c5970fff1844307432d865a12d23fec2730ff717fc3fcc6010b31151607e80f90066038c0708001008a1504305855c8a8700042a285428fef17d42ef459f8a9e167a3fac6110b751fce00082d30a8617ec2d947f18bfa15242ed84068fdf183c30885fc8fdb01140db855b0c1216223f5c1510292015a3f4c42502ce1d8a3f3c43902ce05da3f2c6fb0e0e1c043f1c29106690b8e17180068fc30c541d983f88fbf0e941eb83f28fbb1f743dd84290f791f7621684250f891f6e374842d0dd91f660ea8097000d) (ReplayFast.packedGroup 6 0x7140ee48878396221a2d9c0f901fa045401c85590ab9169e2d385b29397023c3db813b075e110c22387cf0ed21f0418b885590aa236a03fc07f018522fe49f81dd03be05a445f483b907613ca4e4c2290d25271e2b585d2938b086435a49c38fee185427649c189da20b424c4849811e0ee442489a2937f184c12883ad09820cdc3a686b1010e08a40ea49bd874e26ee4d684ee93731a3c4dbc7150b6d26ce4d18833136526d618d8141111126ce18b813b111111f6250849b06360c5423e49b1875a247427549af8bba101a405c3ad101521264248612935b184c4d5c251066926a6354809b0b91269e0a183ad07f20cd4175831c8acf159c2e749a5813617924d1c2151021268631386971081267e0e4888c933b19943a98840933719643a38840933304fc13c499784521a3a4cac6a5013617ea4c9c301060a0fc24c8c1c90c011cfe13f83348d730c0418384988c571afc31586b9108119463bc873f0ca221024b5c13304e50f8e3f4896b07c5263e3c580050be926360a18272931704e42ed49898f060014003456f8286176a09ac135023215ba4c3c015002603324c2c22b045a1a524c1c5170a5e1ee2425c84b0e5914ae4c087d10a561ee24c0c5150a261eca4bfc301060e127a4bec22d0d1d25ee1438289096925e6180830507ed25de3c685170e310bbe19b82ef067125d6099823704e525ce099811b01950a5619c8295000125b61be896c92e3075447dc09b0be909ee0e281dd03c21cbc13d88fa92df10ec1b584d292db10ec269496b88ae101a4b4c3a1066d259e26087a892cb064c0c78037030614fc2ab49638e9a1ec24b0c35103c11cf638d873c817b02f41ab495f828604e4352495d8dc2001430049378fea1d32440c867093502f605e83ed06a5218e2eb85f68ea3026c2f3474d811e0ebc19b4749810212d20d1c4170836068c2494745851610221ecc3d907be21022ffc5ff06b5056e0bf815a8e8314a4288872c8e7b00142f34739813617ca39ac46311c91cce1ac83570a1212bc20b47318bf61c560e4888e8db710ec3ae4333800a16da159c2b306660fe235dc0050df1192e00286288c8b00142f945638a52149c39043038606158c00c46438362128231fc63d0d1e082c349463d841a085c35a448d891a105a31dc3b5027a03e222cc1ad08b2210230ec1cb04a6220217fc2ff05f60d1a305c4e110c512ae25583448c130a0c1a3411f809a047a003c65b000d17ee32785fa8beb198c2fa45f38cbe17ca300c6310db5179e31c85e68bcb191c39a45d98c9617922e4c6570bb1171e32985c88b6f18b42e344838616120a173c64505cd16c632185b08b2700442c9428580420a1213ec63d04f905ae00f816a85530c2c15442a586160a92153c30b054d0a0632285b680330c0c140801885cf18fc1734005800a0b9a003c749000d17ee39e80068beb1d4400345f38e9a001a2f3c715000d179639c80068bb31d1400345c98e82001a2e3c6bb000d16de39980068b631cc400345938c76001a170c2e1000d0a16142800684fb09f40034287850e001a16bc2d7000d0a0e141800685130a2400345818b2616022b3c5930acd169e2fd85a68b47182c2d840018c1600022d0c60b0b45163e305858e8ab3182c2ac40458c1201122c3c5a10b0d157e300855e8b5718042d5457b8bb215ea2bec5f50af90bce2fa82f28ab717d42ad45ad8bea17ca2bfc5f50b59112630e844882b718740ad44498bca11222bec5e708910e462e483908af7171c1c842f38b6e0bca0adc57b02b5157e2be815a8ab715fc0ad40458ab601122a2c55f0089084610885449157083c455454b8866152a471c21711c5233610c88cc823f014c08f455180261542456c445126d1fa6212840689070a144564481860e12020b0c4310fd1005e00b8160863b0c0418e429984fe0a621f1c30709050a8618283e2852f09fc14b40278026009a00cc01905410f8618283e0815b0054056475984a61d62060c01d0181030e00e80c2817f007405f416b833605aa248c30f0921125600f816a87db0c341f6432f850e0cba14ec2830539124e187849288070a2420143eb861a0faa154c28505510a9614282a488a30c3c24a42a7850a0a9a0cfc19f08a104a61868128903f007440f495b8546105a163c2a3058d15862b080448eb313842874541858a1d62000c5410001163630e858c90db01b443649598176077a4abc0bd03bd255600e801f03c9254e1f2850e92a3244c277494f816e0d623f7c0f1040502d605a83e706b117ae3f784ee8ac317ac2b0494d896e23c24a5c4bb129312f437249478e0a1c441ed8702928b02c41aa4943861e0c2c20e488583be07740598884928302bc06a4395872a0e4c1a948d9896e236249fc24b0492015a434c1bd10d124f612b825900ad13362668406927710b4203493988d6119c3de445188a2061249bc1c1126b00ac0bb45a58bf61692499c50b03b924c601681768aab17ec2aa492f8912105a194c35706b20ca41f6492d8f96131c37948618f5a1324379460f90c2183a445c3b509dd1d5635885b5842e1b4a169c5b505a518463aa86670c220894445492b89a6110429d4929819a234c13c492788aa13ea492c32306be0d0a435c1e103be068443548c1885a118446084ce9247083c27741db82de076a490c9190b7a13ba48fc20f09d9)) (q (ReplayFast.packedGroup 6 0x284e1d684ee94231fd448c4a0d8d6a06c43854a0b87460ec42d1473385461cca4ffc14313fb0eb41f944f5934e0f7427a483d814620f24fdc08b01220002146c3e7051919be33783e70daa132426387030e1227de1b782b293e30e8c27749ef8fea0cd2452c4eb105a22924f6c27104f204dc11d8145108127a621a84d293c70f741eb884092170ed448549e1841213b2485c90b09e5251e223892088b31164276492186ee134a41ac3ad124115fe41a84ee87e30c5c21588a487cf0094387857f0dea14741f3834b0a6a251c38285330e160fc433781c5141a278427584ed076a0eb410486930fb21c024f0c1c50c2e26fc2eb870113d2227411486930c6b04ec406457f838a15fc31a81e08aff15fc31ac1670e1213141f3457f87e219bc1f3834b0afe071412f86350e5e077405c86f9106627b2403c80704e920ce21e841c8df3142c0d2825c8aff0714012870f138a1bfc31a82a9054a120c0b3896d13ba0ae40ee81e102ee1c141bb82310256069c0a18701037609d435a8939075a11fe2cb87ff09e50f9e1f8866f004a1c3c38183e70e1614cc29886f50e0a27140a1883313c2110c26983610e020eb427786170bae0fcc1ea847f0afe0d6c19586f888ff18d423f83d893c3009438783e70e16146438885330dea0fc433785310e0a050c4e2870313c20d8438084ff875a202c27786170bae13fc1f949e187ce27ec385483387ce1c2c381836b0882134a1f3c3e710661c021f3c70307ce1bd428e871106c2282c26948338e0620cc2ea86fa90671c0c1f386f50a6a1c144198706936327dc2e84833804a1c3c40bc461085e26c23fcc461085e24322eac36b13b90f9e38383e7004a1c3c4e283f10cde11842ea87050286134c1b583610df61c0418b83ad111220cc27945d587ce13461b384d287cf009438789c507e219bc26883e70e22146c3828143087a1084012870f0c6a111c37d82a70e0e11843fc8701102e0c8c1ea85d50ba221943ff840509e60a2c1cf83408ff3118418b89171112175c2f043e789a213f4012825f092e14ec223857f07cd1f9627685df122d0f9e12f83e687e30fc429a851b0702134c22389e307e2146c4f743f1804a1c3c38287f907060dbc1bd86fb0e020eb43f286f50a3a14cc4a3870b062e0fc44f885d08fcb009438787050ff20dec38083ad06de0e0c4e289fd0a321c2c3f2861313c213ca3f2c3ad04a21f924fec70313df130438847f98dfe18d426989ef016e10f43fc870b0a32110415383288ff3134c4f787f9087a009431a84970a7627fc05b88eb06b212cc28681de8ff302dc37f851d06521fe420889fd03c127be4f784d2941f13ac41983f0941b00944f0870e93f7110c26949e38e0602dc1f3c9e306ae0d6425983e703be07840d0825c93c718d421e82a693c3118438348d1838a075410484071063177c279417382e6036a3fcc36f0dfe18d429a851d13fe0ca237bc21904e1175618b83f6817f0d5c1a9812d00ee02fa280c83907ed0ca61ac8357065212cc0978956804b009428087088aff02ec37c45018a2212fc388449f8e9a20c41f943d985520dac1534025804a144429285290dea0f6437d843b09a60e0c33781e7093e1b5415c81c502ce05dc0ee81e1033204ac12e43d985661c1c35a85250e1610bc1ec449f8dfe079c4f0447f8c6a0a941a8836f0cde079c36a847782ce23421ecc5250e1614a437a81b10a4e1c1418b851108c612842f785f710ca175c1ec88e50e010f66382837b06c219bc4a3814307ed0c0e0228557006d0ace21e84d2804b2834288871105660094292870b085e1c1a0d6c3510835009650684d10a4e14a437a85250a221c443858705004a06b40a1866f06de0c0a0d6c1ad062e0ace1ec86fa835b0fdc2e985ab035a11cc23d8709056618d420e829f0e0e0f6437d82a505620d84148870087b30dac181c4c10e050ace0b3828d89861b520d6c3f7051a1752012ca0d0a4e14444a3836b06c21bec3808a0f0a4e1c14292870b0a221c44506894706d61bec1b087010a521bd41b7866f0286009425f81ac851b16b41ec41ad8dfa1bdc319828d062e0f7c1ed82b30b3606b418182b10b5617c41ecc9fb093d06b612081ad04ed0ace2bf85ad0562127c0d68302851b0c5c1ef83db08f611fc23b830307b20eac14683f913c60ac2012c317028606d401282b3093e14043fc8a0f85221c1a159c5f90be217dc2a785ab0bae0acc0674a0d8a22134c3888a0b887a12fc3844a0986460d02503c09f03a9281620084b4940707341424a01877a0d0a4ffc447054d27f60e686f893f706c435a49f988c6126a4fbc7f5066d27d638384430e16118c35a49f3862e2156047813b075e21524f8c7f50fc927be381843d13db131438449eb880a21c419a45bb82720cdc2dd80ca8fcb0cc43f24863875e0c5c09e886293d3027437c49e789aa12d24f2c13b0195218e1fc88630941278e2bf85d493c3206c36a49df86860be414e4137847a04dc13949c5841e27124eec44709a5276e0d8846713b309d44ebc4a1134716b42cd4913811e0ee448989a293ab06c4233827513a7200427649d18dea084c35b49cb86c2205a0cdc19b030907060e780ed040506ee0e081ba9103111c3b487c1052210f43e484430f9e272c21085350a361cac3eb847b0da2118c0d888810809273e10b86d0939b) (q (ReplayFast.packedGroup 6 0x50c332878d0f861b4c02ec46b043213cc30c86130c2e167c2c382510bae09d40c9818f12321d3419a89fd07f2065c02e809105260f7418144f5844a25c21efc4c1048317540c4867f0f4617543d385250f5614c428c82410f590bb6030855084db079c135c5d50dc9090615589470baa1e8444787910d8a19243b8814304320eb4235887b0afe21dc30c861707be167c2eb827507f2090402e82ed0a91062622382ab145a06244a384d30baa0df453484f50f42223c3d387910f461b14324877104d609b42928519035206bc3d587ad10f60eb42bf86130c2e0f7c12885d7134d13d627a87bd0a3213043e144f5888e134c1be8947034e0aac54384c114be09ac1368a8d09ea14642628a88934f01142dc89a689eb1b4c3c686650f3e11ac0d481af075a13cc309861704a2175c27a89fc951b2a2c29285190fad2a2e3e785110fa12a2653187c4950f1ecc28c84c10f7129a60c485d5034e125c5318a6914fa29ac262871f03621b12542ca8103622a0e3a0872a95031b4428886d294ff1c740d886c294fb14742948a6f944e1f5a534c1a70312125c531844709a60df42ea894714d214745378a7b8f8629e626087a294df14740d3849714c6111c269837d0baa251c5378a7314ef1e7c53ac4c10f2129ce43a83ad07721a944ca8a7184522272537c51d0f9629b626087a494d3299c5348a6b8e4a06c43654a6988c2108c52285e10bba15343098a690e3a1c841d68919010e2342534c46104d606c427986c7075a1b0a533c72303621b2243ac46110ea2912532c46113862912531c44709a6059c0bb82b9083a22ec3104a6194c214cc29487ce94c31c9c292872a94bf28ec3968a5d8a321c9a52dc5310a6a1c9a524c7c50a661c92447c71f0a661e9a0c4ca2d0312223c0f389470dc5223e0c48447145a223c4a38a358e3a14a43ce488f89d2223c28d85310a6a28ca2efc5df1489223e269837706d6179438e8793039214744478a4a937f179c299800686830d0c1a0809d0505062622384d3145a0df41b58189137e079c52a85250de126fe52385290e3e13043a04189831229244df86e703ce1c841148221146a1a924dfc1d1137e1304527851914aa296626486d694ab079c0924a4f8e5a079c37949bf875a082428e89bf09dd292637281e70e3e147426187ac8313292437287a10bb2079c0e4871f03aa147404d87ad0d4606243a64181800206042244a49949e1b1c2fd87af039211ac0ea8087132a0ee45244a4f949e295452b81c90bce079c3004a5783aa021c41a4a5584d6179c35b8a53839208740ea809b0d29293e28e8a4f004a071c0ea8087123220d40c48a518da6244410e809b0d61293e1d689131372084c41a84ef018e26fc2bf81c907b624423a8c225038e1d42526c01b003e05da525c79f0f221a8436183db02760ed410e857e8313094430983ad098213bc27581890d89292610e8914893f0f6c1d7813b093d1d463a881d4948f1eac51fc4c90de1223e114888e945b28fc3468a2d0a321a1a516ca3f0d1a28b428e8670948b11845204a43898619b2520c423080d28fe4ee836b147b130433f49b193620fca51dc51d0a661f4251cc7210a661eca519ca3309a528de11482210d6228d6489802494670df429d4a3188ce1ada517c7ff10f528b60d8866a824b1acc0d886ec818304940604a2b87720cda512c167087a104c5128621094605da514c3b50afd22ee0e681dd034a142c0f08081144a22ec24948f5839a23d2512c4b10802077428584929443059c21e883308320d4425881e08c43006c0b3843d0512106a13dc43d09a6059c0e281e1003a09ec50f83510c41287e0b381c503c2007421e872f11ce0a94310c41b095225ea13dc167038a077411881e10256007421e84d3128601dc05d80af03aa09ec1048a2112da05dc5118833103611cc37c85310a4a287c34a87210e5a1cac38f83db0c42140a511c2b90549287e21e8167038a078400e8943015e02ec13d81dd00ee0754510896d02ee082409584d3049e089c02b802b054a206c2988385143e289434687b90f861b4c3eb876b02760ed423588d1144613ca512ca25144f13043d54a2589821e8c3d0867f0d8a1d742358143076a21ec4688a238c26185c2ee85d708160ab41fc46218c3e18843ff85d7144621ec27783b50d8d288e34187af0f4604ec1ed880c94431444129822e92db07140b381dd03c204ac0dd819900ee075405d843d10360974152822712da14ea325c69f0c95287e221851909a61ac41b08a1d89821a8a506c711042a1ac245ac1bd037224fc02b80b303c51c0648e887a87530ea427746fb81ba048406c466f804a133c386460f890a10044ad43e7804a1c3421084b9097612f425b87090e061b54388828d0e1612243838431116a1bea146c0250e1a10b4383402587ce1b54337802503ce1bd4146851d0e21162630784f2804b0f9c36a84c3004a1c3c3888589138a1c022c4c7110b121c44380c51d0de91626380851914190e8e1918361068506de11d823d0a8e01142c484ef07460ec422c82d3036e27d622f84ec8e0300943878a1d0b2e1ffc28d870513ea284c38049f587ce1b544fa836109921c0a4fac51b0e0a134c012870f0842110c4fa84470e16243418b86fa943b19bc50d851b0e09286e0a1827894330d842694a17828609e42cb8a158ffe) (ReplayFast.packedGroup 6 0x1d4434a465b83ce1b9c37486b3062e050c217821913b5123e38b81e70db90f66269851b0a3a144427e81c507b207840ee801d046220b432d80bb03aa0a94104848f0a1b21b4542872b0ed21edc3e487c11502050c13a83170856118c4eb43d98a361474288801f02ce0f644168889070a02ec19588270a1a0d6a444c5110a3a146c416816706c220ac10488890f92224626287aa9113059c28d851d10db21b43b08a650ec521b643687af0d921eec533831708ce21d6215890c90db1184532842f0f6229ac487482d8bce19042fd85f50b8e16dc18b81b104321fe23fbc16304ae077232dc51b0006027403d807701360e14413827b0a1a0f641ad434f8a3213f402e8a5f03ce1bb41a787bc8a0f0274003434f8a32196c269834f0f320d8415287a7091e13143e244918a321d943e2842709fa2a340e2865b0e5e077404e83270a0e12d420186cd05b611ac14e88a911a10d3e0e285190eca146c3d984fd14be2a341988385069e1f140b3893314410d3e1d68519081e102430985d313fe0f541a789c509dd102621382910bba1022247c51902ce107420d88bb091e28921a7c4e104a6072c3ac81dd03be058c1a78491089a12d2339c16703c1191e23384ec80470a2c18880230589030603e80c08c6f29340ee8177005624fa311c1670832162e0ee81e103e304ac37c41ef905a13aa063c0b9110501762ea80c70cfe0174260868c833304f41d789b08313267c0ea405d8baa031c33f805d0312251c33e851b0a221a043458199099219b20ccc4cb03ae07140f8858b03de066444841ef875a09ec34288750d05066610483ad0ce6188c112866b004a119c27886190c26161c1288877111a063c19a800f00e605fc00040c780ba062422384cb018e191c0eb84d303de251c1be858b03321d0431b851d0fee1f5a31bc7130c6e2a0c38e8721075a21b41048889011e27ec34a82250e461adc012846102fe13c42c2c585031d066606385d5033216fe260871e88eb179c38a86948333111c32384fd09a60df402e85d5033209ec53e85bf08ea1ec453987ae88eb130423a419989820662323c0c70c8e25b4541851d0a521f5a4b6c647018e17544a387f711f7296438f4889875a0cdc1288613146213ca436c5e70d6e072438a8a57043a1a523fbc51d0a6a1e7c3dc8a371222072452b8a5103a91dbe41589108c8f17542e1c4c309821b922dfc37714961e4a136c2290e61066611487150bb1031e02e85d503ce031c0cc894713ba1b8c1be8793028609b22b6c867080d09b64a3826d098a1e5a22dc19f0a1d09b60e289470ede191c12f84970baa059c13d8a63143e07744b6871504621b0c288820913aa1e720ccc9470f21031e02e85d50312031c13689dd038a0df43d0814308b608240cc87ab0ada059c0ee823113aa1b122b6c5d513ba0df43d0814308b606643d58475875a1e9443a87a2833314440cc87ac88b707140ea85d90f461b1403b871508c6209c351827b0462085c23a87a4833308b413d80e5897e1e92063c1e700ba06240728511018e116c378856d0da207140a18511092e17d43e0888903aa082447d8225004a16fc0cc84c50f91066607b874f0f121e2c3318143088e097c0b38a63117607840ee841d033221b40e180a700fa08c414f805900ce042c13a839f0b2a165c19b83350b8a160c0488293069a0f5c4b245bf8b8616fc2cf87f704ea2904118891991da1f2247dc6af04f61d343e485bf0fee2902444c8fb00ee1abc413821704622a1a2b6c0e50a22116c02e856d0e7f118c3e0456d81ca1444368845b818e079c02e818908b615b4316c4610d9115b62b6821b122915b60c4805d03ce031c22d856d041226e22b6c189018e0eb40a184f30c32184c30b859f04a2175c13a8335111208c41458311031201740f38447018e116c2ea86b30c5a07140ee816702de0aa4162445b875a050c2338219122a13cc309861704a217742eb873f12320cd44da8979111227fc043809105d60f5c22d8025038e15b4544c22503a915b6348827b0d522904353445b875a086423384f30c32161c4b240c781ca144428d81e704be017424b85d5031215b4373864f0eee1edc10481c50d8e119c48a86a508b62a2430c87b10b3e059c5318a1f03c207740cc886d0386026c03e823100ce09d408580c7073e254248ac08f07722452544c45b0c261774519ca410f5d226e04783b912a1116e27684670d8d03960f3825f00ba125c0c4844701ca116c2b689dd14660df411686e704f6201e25f87b08adb27741be86e7038a07544ca85fb0f5e1b1c07b8139042e01dc231827b104e1ec41188475900e290222dc7b905db0df44ee40e584be017424b8189088e0aac0a184c1149e28cc0e280e503aa2444369809b00ee1ac4413874d042e226a072c1c50f1a050c1048227045a0094358827b0da6023c1d787cb150e08c411b823503be029c07285770aea15ac12885d101920cec1fc800d05d903963c680f901fa03940fa8031006a00cc4ce855108ea116c2be856d01912a1e0a18275126f24dc2cb4a698b8e026c3534a2d89b6071c113820292e31a44116888f8d22090638a860080bb090402e83df8982297a02ec24103120f7c546888f0d0e19643c087d10a36251c3d9879902860eb43de805d0d99223e1ef8a8d0482062429885190d1a1ee44a3879f075a)))) (q (q (ReplayFast.packedGroup 6 0x28a608c80ca944711842064a2186de0e0c15249e58d9e146c36949e38cca146c32649db8e5a146c39049d98de6146c37349d78faa27563da851f0f9926fe3e185190f7926960e381d4907f0b6c41f494581160cda418c46b106103be27280ef04051596195894488d315842b280ac876311a41d884f29343027c544499d888224824cdc7150be9260e19180bf069d245e01480d48b77023c2dd48dd8432275246dc43d144122ce27084dd09be1aea22cc1b508b106de13181b688fb25fc23e48a9860a278a447c2191151162610d858890e31e344ce486d8f02266a435c69d1341217e248886a90ab0db4459463b843618ea425c427122d04a60628128823f012408f482394b628e2307c4370c1d206605189a4900f260c425448d88021232199c6c106651aee37f86ba8c8b1e1c322472f8042288a241c02109050aa601082a8854f0084153470d804a1c3231bc2290b1516ee1dc85ba8c431bec061461f8156279230dc78f000a24422c5c7151221158e3cd83230f51123e213840685ff07342f9424f848a072c0ee41bd887e059c15182ff083606f40dc824e856f0d6c15b835485ff059c21f885f0962059c21f8636849f12c412742fb89221cba152c0210549093e49f895700ad07f60e58163049e0772094c0e504c2017417f81fd0a76294443680e50252017424785e70d6e1184454887b0c26177453288e51462275c21e837309a507f602e826101ca0bfc35b85e700ba123c07281290ac60c5c1308a4f14a2118c0fe84f9130a21544eb809d07460bea0fec1c903aa1c54415808703fa275c46e887111c90bfe24781e7025218045288a550d6610bc231888f05fe2764293886d10f6299430986eb0bba10f447284d306e6275a17fc1e70252293c1f7896d0a7608e44b8802510c6089c41589d682531bb40f3872681cb098402e8497088614cc292853114ce03942478a4f10da276417f89d714a2298c10481290e2a07f410d821d0d6d0bfe50c82fb8982276a0fec69103ce1a52094c60103ce26fa072c12914ce14c4299844304c2017426983850a4a29bc0e28491054a110c2988525092e186c0ea820903fa089417d80e505b20c941df829d068d03960e282ff073e187c31081430b1615fc1ed80e48b171dac3e186d30b161f2a310c7170e461adc2c587248c3f1d7c3d786c70f62162e23584e7884e2342228c40309690bfe17f845109ce208c4bd445185b60b8c14e8327068d0bfe2578403068e0b6c14e42fb82ce162c20e41fd8922110c13d822f0c3e0c9c22882ff068e0a7416d82fb05ea07f217fc2ff07a5114617284e510310bfe16d82ff05ee07f620184b503fa07740b1816d08a2129a30fc28305ae0b8414383d3068d186e04e80a3122217644df85fb12be18a41ed844f843628a2094c44304c22864094879f038a179405d81e102ce102625f87968253149413081290fae07142fa80bb03c2059c0ccc4bf0f9104a653385310a66098402e81990e5a07143dc866712220cac05d81e102ce0a9c25183d5025227fc04285d1010e28420ccc199046214c402e81c5104e077405d81670b92190420485fa833301740cc81c50c8202ec0f08167097e1d8a0ccc5310a6609840cc81c5089e0ee4352899503aa08942fd832b017607840ef808502c6140e093825c889f14942988199092e28e444f844309de183430d844f08e6288440341998a660eb40cc861f0fea1ffc2778209075a07140ea808711b61c8c10c86c8833314c4221849704c2017422784731442140c00181cd065602ec153835b07aa04a404284bf010e29240cc89a88a07110c227847314421724204c497137e0eb42db821909de184c20485c6889f110c130805d0a060f5425f844f1442195c15385c909470cac05d835a889f12fc2518621038a29cc0b18451089e113425a832b0b9129ce0e281e114d702ec2e4462188861f9c0b381c509a6078405d83510c41288651084d286330c640a283f894cf098434685250d1614c434085330ce2017433b84431042134c3418a590cfa298e14883ad137529661b08a3c9487290c346488f8412085c4474a578e3619ec0f386e094a7078409581dc94a31c8c0f386e8949713143d34a3784122992518c72503ce1baa50fc21d14c9277e1098a6493b71c7c0f386e493b31b9c0f3872093af1b8c0f3871c936302ec2fa499f813a17d24b6c143062e276240cc403103124ce41585f4923b1f2426386f0921f007400f81e291130c5c48648319062245a130c5110a3a146428d82610d1619c434386810d06208402e8677062e19ac3fcc1b10ff120b619382868b130ed409e85888cb71ffc277450d868a0d0c145839f07b320c4202434f93be0d12130c26100ba0f641a74491803a007c0f043d987b2071421e851b0a3a144427e817103c20774118882d00ee0754104850c87b3071421e84210a36146427e8a8d0f661ef40b881e1000e1b3403b80bb08d6124446883ad0f310d3e130843d0a36146428e851109fa0d3c52f81e70dd90d3e444886c84c3146c28c851d0a2201741a783d910da0174247890f03ce295432d82610dce1ba418b87f8921f179c39186b708c210bc454891d09d9243609d83b50b11222602e848f1112179c39287230d6e2994454c20914a522260f38a550dce1ba4375831708c210bc4288a4490db1bc40f3872a8ea3) (q (ReplayFast.packedGroup 6 0x11141644281803a007c026804f121e0a0412e4adf898a1c7a164c32105910ca605b832895bb13043624adb838a02dc56b8329012e0a1256cc1c5158e2b5a197c39b065d2b5e05b80d781b2035c0348758940712cc50188ea95ab14943eb4ad3815e17ea568ca650f5d2b3e171819a8c130a1c3044aaf8052053c06a4147828e2aba566c0970bcd2b2e1ed844f827a113a564c09712f527be14889ee958f025c2f94a2184a2174c47c41a582ce288421e81a4958b134c21a853a89ff050c27f44d789ae281244bc0a3112d2b0e260875c943b28743584abf845a1c5455f4ac1813a25ea55fc9110982176255ec9670fa92aee0768084910702cc441478382ce1e0a55cc4e10381052e0a9814b00ad019e033810a956f1f4426087a6833306643eb4ab58f7213043d04ab381620362558c00f0b652abe0a780569557146428d87b2955300142e34aa783761f9a4abc0570eee255a3b9c4910eee1dca551c3eb0a1d24b64968861897e130c37543fd8e5a130c36b43598b8621820b9c381056602dc2ea84d3054e23ac1ac84b307fa05cc4674a9b887a111c15341a58836107425881e103ba02bc0d28a248823233c20888ea953328f434645bf8b7e1cb240ac815152f12fc5364a958d1a12fc34242ff85fe25642f9441f883e120c20c4a8f8872122420e4a7d929a1f52537c11d1185298e52884b914af12ec3d24a518f5213143e349db8962059c501841a93a708c428742b586860ad41a349c193821ef42188764938310cc2168760882f0cc420b849892871374243850e8d330d4c05f848d07d21a641a14121821a043c090806502b124fe00285d8927b00142fd48ef85ce001414148938396224a45fc437125d22d627081cb096922ce00e802106ad2296223876a910b22144ed4815902a1f2a442c5350a3a1ee2434c86911de1f5a434c51110cf146c3db485f8362286a40dc6dd09921d72407c6e90fd713243d1478f8f6213143d0450182861404139478b89921e9a029c05314a106f602981bc8f0f014c434478380a622d2194c05306511dfe02988be8377014c0dd400580a600123bdc053127d1dde029893c8ee7014c442475980a6217a38dc053101d1bfe029881a80af014c02b46e180a61faa360c4c90f551a7e1de86998792191233dc42f0c9711844e045ff82ce23d446d843d039607f451281ad835a07822a0c79b0d5a0f343e944998f3a1abc1e583bf131d105e1e683bd0792192a1d1c7ab07461e72140c1cb03c1096e3e384430f89014e0298787050212fc261877f15561b82029c25b0f161d6425b84bd1546105c37f878f0dc2108433d85170e3607b402984ce861f10f441b42d59096219c24c428184b6298c3c5400d801a1542029c7830e36096c3c586c10362181c2cf81f30416014c16a878f0a2a1ddc09e81430d3e19ec02ac22d154d014e02a805309fa12fc12e82810efd0b5612d878b05aa09d2186c14312050c2e0a281b504f10b561188239152e1e3a140c30b061e059c0ee84b1083d096e16a878f05021e1c12d871b061a0c3c54784b9097a1dfc3708a951551105e54784b9097612f43bf87730dc202dc2ff42dd905a0d3a16aca9905030b7425f82d504b61c6c14082130d810c26211840485bf0c5c21583ad11490b763bf825b0e3614743c78aab09861b8216ac77b0f0611841858309061e0b543bf8833087a05bc27686130bba101c205842f0a810b56557877a850322cc3c7425b8f062a6c3bd846109da18642cf87830d8206c454d89430dc2097c12d82d50502295a16ac69904e229f43c7425b8ef60b54029894300aa097c12d86e1061a0c3c16e850f09861e3a16ec78312861b8425e878706160c3c2548a650efe10f420b42d58ef61e0c558878308c213b430c859f038e250c37082dd05be0b540ea82250d82192c0d889d30f1e29f446e8271027a07a43bb851b0f0d274e3c181b108c2250c370825f047e274c53788dd14ae1e1c09e843d09a60e043bb494392861dea558ca650efd250e3c1846109da184c2ee8aaf12861dfa557ca650f05250e0b38943155b10842034aab82ce10f44a1446588ca13ca554c24d0a1d22ce16f82dd05aa1aec186830f1166091c2874759861a0c3c25b84bd0eb21e3a2ffc30b061a0c3c2ff4927873e249a553c09f11392a5e186830f09aa143a546c1c70fb1299e148846111bf0cd42dec5bd09d51e0e3c18a9711be14cc38d48df8ef62a5c546878306120c3c46f8443094e069c29285190d821e2c3c7821908d6274c3708a67097e1dfa46fca970f06110c54b87830a321e3c07284c111be1dca54bca9715461e1a533c16714cd29f618682d5061e29f2552c0af03c12a8e25c8a8f12861dfa4d0c1c713412a8611381d4953f184c2ee848e953b0d1c1a182bf05392a6e10c86c0953312dc3c34a978f0e1e0c21c84b90efd2a56185830f0952107a538c0a314e12a4611580a5113915061458540951f12e425e8a90951b1e0c5478787151a1e2c28984b70f1d2a4e0d7884095231dfc0b386e0951f1e0c54685250f152a3616f82d509d211c2543c1ed04e129f611882331166143a539c5a3035206bc2ae4a6f83d2274a3acc7590dc1299e21c894293a7274c34c4281812e0a02428c42f062e2142531c5110f1d295650c89210549294652981fd00ad28e61be8367054928c610c83ad1075) (ReplayFast.packedGroup 6 0x18f61bd894700391896016834e85770aec58e417382e610242e5c4c30dc510260b984fd082210243cd8ae506c62af2204c173082210242aac37b15c910260d08408882305cc27e867d0d1210443458527025a28f2208c82114b2134c22186830d0e299415986848653027c04b862882e713f425f84c3065205cc34443298986130425f80b509fa097c19485550502149420843298986130425f80b509fa097c2aa828108220ca429881a10d161a0454c8821075a284c30982510fc61a0a194ca95102a0dbc269853108820a9c1944411838a1a1c3d384110f89155652186ef125a0d64376836f13d1044e089807508d102d625b80b48a07077c48780bb12f5101622984028337136c11381c7040228b40cd81d5121e01e4171419b8336078a135c5cb0aaa009a11cc4230f7d02d611c80b50247130c37740b5824602d426084c312e209ac29381390dba1b9c3a683af144108e609184fd04be08e425f8abd0f8e059c5a28ae90a050cbe1b282a68473071409180b5092e13f425f80250a4e08e419780f7045a22744d4843d02ce0acc4b086fe865f09ec4af87b10d5217541d786cb0ec6085c5794239902a2afc13d402589fa097c118823900490aee118823f15ce28b457480790c01020e041832e8247125c25b84c309fa097c091892d06b21bbc21e84d10a75048e25b84bf09fa048c0dacabd0f8e06960b388f50be5048e24b84fd04be2cac25f84fd033220542ea876316a21eea05ac625096e130c27e80b5125a0d644fb86ee816b02d431284b7098213f412f81c50502048c55e8ad9036a1b3c46b8aa106d2210c31e81b104621ed40d287668247189427e825f050202d425b84c1097e2a843868239057502d631284b7098612fc27e81730c4a130c27e80b50de224b41ac896f0dd21b74230842f052210142ee861310222d2c5a940b58c4a125c27e825f024602d2312c4b7098613f43368a950d1218945b142bb84be0a0455082bb0362068436542bb8e1a149c12f8281038a015450e82bb06de2b6a15dc7a50f420aec36d8b0a8c4b189413d42bb841a06961d7813d107102d605a81a1834a0aca0b9cabd0f8e1bbc05b847682472684091892d13ee0d62091c27b102a05cc57f40b5838a205446b80b7119e0dbc0d084d304ba14ec09180b50576036a50eca1d0d5210461b784d315ae2ccc2084b63896e130c24b84fd04be19b454a868916572cac29d4b0b8f52239c3ae4a99952a2a64344896f0ced0eae57886ac836b0154356414583520eaa02dc1450369004e009805a80a7072c02942c7887e0b1a1d5c219075505060e28b0a80c3050403042d588560b5251cc53114712bf64be89b8825b0d84096405b80b62bf2208c36f0821014e2488052965714c459542c786da0b1a074c1cd01d12bbe1b78aee81d7072c07542c980560b2248bc21b11150906114824082a7054c48b40b586d202d25b0c2fd053926460e2899096bf1c5417d4b5d8272023c0654b5b91ea1b125acc8ed0d952d5e0d886ce919306c44648b3096ab112c2014b2382662c8a5a9c461138a13b25a8cb1b166d2d3e35382170d912d36260877084ff09fc2024b4b93421a425a4c9a10d512d1e4008810968b07145a081e081d302e40748084968707042f94b4180ee17ca59bc42f166d2cfe3ff8810967b1b740f48766967707a43784b3990ae171a4fcc1b113f12cde14884611386288a59ac8570c812cce04b828696630864323481184362042597c3b70b452cb647a888c9473059c21e82b306ce28e441988bb13b60bea595c43d056628e437f4b29874e13ba593c46110951fbe17284e30fdd2c9611386d0964704fc2ae4b218bae23e2429c143011e0ebc4294b1f8d1607b43e947398e721ab258ec23f0de113d60e384f488d300542344b1b8412086410d89b896330174072876492570dac4954355865602ec1aa4b17817617ca58ac1c5136326c40ef4b138aea15a246fc29111bd2c460bc818e804b0094587c1c509b6089c5858a2c961b07144ca81d48a0707142f982ff01760cac47a80850342140a585c89d00f20a044bd48f78136001a030c5990b3a15ac2eb8061019d06d60da831b11ee09da584c45303092c1e229819a960b021c0ea4afd80120c0a429c21704f2214c07c400d91f2003255dc1c7157617ca549c0ed0be515ce2b9855c875727d4549431587560c541fc49ed826e27b2539c21b15fa027c35849ed94e627b243cc275051621e2581c8571221280642b85fa864b0c945004933841224cc57ec209134a2712571cafd143100760508ae3003a0c9c1a74b0195c600723fec7fd0b5d04b657c85d5139620bc09683ed05b20ef4504c29d14112bfe1b784d315fb110c29d4afb88621ba257cca9b09a5190e2178463062e190a57bc69b0baa1a8a57ac06307f12256563889495e706c441cc8f9107209d2578c22d10a31c542f9473588c606c4428873495df0cac05884d315360d5a576c13d042e09ca078c20101e20812575c13d043609ca402c13d076a2012196c6d1041e1ad2078c12701e1073e0e7832c959310ec473406180c20fe2550c1c709b62b24550480584362012574c1c715412b9e11f82390da92aee1958aba941727d42778a0b0ab90aee15d82a695cb2b8c570801c95c700b400d80a105b9007605080d9003a0a1c141834495c3025c05780d88593))) (q (ReplayFast.packedGroup 6 0x2e06284ff0462002c0f381ed022a226c00ac1c712aa005408c8203040226940ee8079159d046611286b104c21ab208ac1ed03ce194c377401589c2138c27286ff0cce1ac430d809b05ad002e0058803001607cc27f8195002a12f42dd81190485005600a819500160ee427f818b022a04642dd418b8772023c30c857901fa062c48a400b802a064413c85970ffe191c005446f8e961cec28d875288bf1ed44a987a8874f089435886a50a361ab2005c19104f2165c50a84ff001608c4178c45f05e2157c55582d28323002c00a81f3046213fc12f81b1035e06540c883e102830bc40e3855f04060e9c0a086f287c3284c30c86170a9e175c4c38a6f13f90e9e1d38aab0e710e9e178855f05a622744ec42d396861ab20c8c015032a06bc0d8800b09fe08f416981150992185c2eb861304a218642a782f1038e06444c389fd0a8e173c1508b0512d104565948115060711bc27942f1844a1ac435585190d59005e00b87a68323185c0e382310abe228440885570a8e080c2e780df07c215ec41c81c70462157c40882011142186418181c70462157c408820102f2184c12886190b0e06441788334860705e42c3854f0a7e0244181819085a708f400a8195035e06c400584ff074e0edc08a8615075a157c45082d28abf138422fc7b90fa214c43ea42d38a8e17b41db83a7075a071c11888110aae0804169883902f2117a29fc179019e004c0c8445f8afa131c2404115835e06c44fa887110da00dc0a285190cb900de28c874a802f14643d4400b802a13fc0058195002d002e00a84ff0016005e13c85970ffe20ba005c01503e608c427f81b1035e12f4417860d0c32184c30b854f0b0e094441285d7130e16bc46182250972045408c811d0af6033406589ff0016021c04586ff0aae005c1db846f066a0bc42c84017838e1bfc1008179006e117c41c87f30abe160400b4037838e1bfc10081790a7e112424085e90ab200da417c4ef075a20ba37fc4e10de61bfc358482f89da11ac3e1846b1272147c3d745578e761d4c28f87468a7f14fc2ab8037806e1642408c2250d621aac28f86a48b23071c1008179032100560f984ff018a235c2c880150b671b4c13086ce802b235c59f8597002a065413c401591ae200c2dd80150772023c40886190c26153c2bc8251019e03f419d805f00120bc42d9459183da16440ca8803968e09e22c8c1ed0b7604641dc84ff097a090c401827884870ee404782430b22196c2b48987019e017c2b0457b874e15ea177c82f05de210246bc1a5137122864f1865c88cb0edc232485d96b21aca37fc2251139188e01580708b8708642db432d865a140610c88a089ff12dc01244db91da1e5a234c8ed0e1110260e288d682e705cc35643fb845a048a1acc65f068106d626d822709f505ce10b86ce825b0a2c2054025804a130c0da86ee804b00942ea84fd06b204b40b980c5152e09ec0b381c516bd0f6e50d885d031d0aee14d88ee833312bc1a0412d804a1754012812d13ba14941bb8408825b04b40128447124200940b980c500ba175415d412d825a009427e825f144e0dac5628198857704b4104817314ea13f427f8ab4834b0894347412d85da00960968025097e130c3e381a50ddd07c6234817b03ed04b60128966817b028c549810c804b07c405e84fd0a4e04b405e852509fa009455b42818a0e2ba2012c0bd03e200940b982810e1a2b0c29385c3054a13f415d843d0dfd0aee53c8add085e082c23181b1097e25b43d842818a4e13f412f84db044e071c5468281105604a42fd85d90c5216dc32083db062e085c28041f1804a02f40b984fd04be243c4968525057625840f884bf0f2e0fec2e54413845a1c542f243fb887a071446d86ff0826188a0f8c25f016a0fec25f81c50f8a236c47681f10ce5258612f8ae912c21e543c987990d8620642178a7f08c61a8410b896c92c302d41fd88f7097e09ec3e2492d817a1494204490f8a4e02f215dc75b016a1d92140c89d05022b02012c0bd09d2009415d483988de117c169482f874e2542091c82b0be502f605e8123017a071441784bf107106d627e84bf036920e63e38b170ce520be05e8966904302742fd45ff839617fa329c25f02510fee05a84c30dd906b647687b0817b06b405e83fb06c20c8c4cf834e87f7289c05ec1ad09fa097c05e865314f20d841918ae314322a6c4e583fb068102f658d80bc872720ac31440bd835a05cc05e8821018a0e4c1b08af8904302f42e146db838e17fe11287d8817b06b40b985ff09fa097c05e8411018a28e41b082a714d620ba05ec40f14ca0a9c1b0882f017613f405e8531000d17fe0d682a5097e29b412f81c50ce623b413d816702561f6441982250df110461b080bd158a0a9a1c9c361130502f61b08323139602f416c8393141106b636d8173018a13f412f84bf098610441c285ff0f2e1b8c0d68b2a8bff130c25f80b50bfe1f2437887cf035b10d40b388db038a06b22ffc0b5098612fc06288210f7a1eec37487af01ca17fc4e284fe9043130c12f882102521b9c58d84fe904302d425f80c5038a2c6c41083ad09fe26ec1488b1890431ecc3d8844302ce236c0d6c1ad11ea122c51246db8a621b6a380c46b0e011b6e25f840906ce104626982b30f2e02d412d440989fa29dc05a8ab682e71024091841102e6) (q (ReplayFast.packedGroup 6 0x214a22fc1c7001608c428d845f0a2a1f4c25c891888bf002c28d8515076f1f4c175c4bd0de10446118800b007a044417587a70e16071c2814319875e03e2175c00b05d60c64289870e8633144c11881cb001626c2088c00b09fe044454586ed060712f43e641118a320442178cab90be90bae28987aa833f1b54092c4bd0e19044600581110a261bc2088c00b097a144c3e9403d89aa1384387403b822228a201bc77105e1002e11884ff0016067c25680370e2208d411b82330de600ec2ab87d4807713fc388820f066203140ee8319060623b440a4037807600dc118803d024a08d411b855e824b002c274832d001600dc0f6803b11821c1a01ec03b006e07b401e820f046615ea01ec49d006d00ee01b800b046200ec01e870b0f66083c11a82370466161417586ec807b00ec01b8231024a00f411a8237076d00f601d812503ae00dc00586330dfa1c144e2803c824b00dc0f6819f0952002c22f820f04661b9c0a183ad0b0a12e450984cf0dd6184c30b8421091209442eb833507f20ab44a5895b0db900ee01b819f095a08c401d851f063e0494234c4bb0f4d0c7e26e84df131104964aa81df01760b5a01dc00b0a3e1c2c11986ec806f067c2568231024a2554005870d046e08d410784dd09be13a4198825f018a23b43fb81dd03be057405380f508de15241548a5104c214642dd8581113a00dc0b8816f0b2208bc26980b9000a0e1402b82ab063e0b1402c803b05f2042c0988469075a15fc32d8569019a238404883050aa111a656887b0806f083c27f80370f6619643c08143075a11a4277457d898a1ea22a4c4ad03be031405d8549092e15f413085918bf616dc0a181b108ce28c22c0c087132a28442b488e08afb13a412f853c8a930bfc28c800688df08c4092819f095a13fc005870d041e11bc476851b0f8e29943df446f8a360fbc4eb44698c1a18642cf854f04f20334065805f011602442a287ed02b6150a092c00b0e1a08cc09286ee833f002c11884ff033e11a438882330de607142ab4469833e132c274823104be15f42348235046e164429e83b7892e083c17586070bfa167c3ff8b2909de0eb41db87750e7619342c086c685d707140f684cf08de284c0a183ad0bd2186430986170afe153c12885d7060a261c19a83f905d60ab403185488b23147c2c8855f8972071447685eb0e861df432a855e8b2312e42c84611838a132c11c45eb838a2d622c8c1c507c323b43e2403d828607b427f85e9032a164401e83e08bd307b450b4591875a050c0f684ff1186196c2cb85d115ea286a234c00b0afa08c40cf81c5097211a22bec19f099613a4118825f0afa164410782330dce050c1d684b90afe1bac1ea850f091214f22c8c49d033d16161d685ea8b0307b44fa8145133221022bec19f03da147c24e820f04661bb42bdc8c10dd1157e10781ed0362119c27686190b3e065c13c449d8016117e25e86d4833f002c118870d046a08dc119819f09fe1bcc0e287d503ba1c341078331018a117c18cc7b902860eb4277857f0c26185c12885d707f20c4418c8335051623b40b8816f0552134c162838486331ee41d6878d0cca13a412f834b12561dac18c85470b9e0a8446a89bc88bf13fc3ea83030f5a1bcc0e288ed08b713143e5430389fe134429887d109fe22945a887c285df1464376419f80161c341198231033e04940cf851b04d2004641381c511da004404080b9096a100c172844d154500460e2801084d3071428141258466146c10786530dce050c1d684ef0c32167c28c812504f1067e377870d041e13a412f819f0f6a050c1d6857f07aa143c29e848904cf0bfc531419f8dde1c340e2820f09fe067c11cc8ed14c506960dd8622833f1b3c1f7834b08be275c2398467036213b430a85ad0936071447682390f8d065e10784ed0c26094430c8587027e2c8c0c78191830605fc4fd82ee8017002c16882cf059a010c020803f03221dd40a189790ba21ffc50982190c55064627f878d05a20b3c1668043008200fc18383010a3e1e0431582190362119c24e85ef0ffe13b20c5c601002325544bd400b8016086427f81910016086410d868f0462002c10481c10b85002e27f80110da6071c11884ff001604e40088191034a080c062830303160d2c060819711261a420cbc191034a07042db418b8272050c27f81c70322069410086c7033e1b12008c011038e08c427f818b09c212f42af418b802212ec008800b04ce09a40a1813f026604e40f984ff0606116c11288110c4e16bc23388c30c0e065c0c5445b860600440e3823109fe116c2afc6f30aaf23b446c445b838e08c4100817906060044005826704d2050c09c845b12be16bc303851f0b0e1aac233818e88b708c40e085d9038e08c422d846f0dcd14fe23587ae88df12e40d6445b838e067c1004303897a0042178c7370c922102121c3b70605067e1f2845a8023002c00884ff02862794363419189c21b4a0a0c19f040100460058269028604fc099813903e608c427f825f03220504233824305e2071c0088627074f08940e0897a8487230c2768197048506460058269046208ec27f813905e2050c450819116450bc627086110d6106461788467038e0e9c237820102f20642121c4670b0906462c28b2913ea2cbc279418b8b0e063a08cc08f106900de3a980370e8d) (ReplayFast.packedGroup 6 0x4cc088423b8a3e002c0da88c9136d08d60e28490836b23dc44e419f90a21ab20c5c27304e204cc0c54013876e06d4009800b033d004e009821f8016202a0dac51f001606d40fac6ed11921aca0dac4bd07de002c27f89d711921b3a0cfc80b0dcd0446088868e831b12f4356418b88ca2ca422c41458d9e06c44eb411184862ca40a24013897a1ed2006c7d314221ed2005c00b09fe004c2da818a8017003427f8013033e062c07b800b022a09ec22d400b8316067c27f800b00261f5c11888690a4a2a2c088871104661b4c379885f104e1664053856b16b904460c5800d09fe002c00987d70462097c5168b0f01be1bcc0558110824b08b4092418b802613fc358800b0fae13640da84f70d6208c40c687110466062c37941b589fe004c00587d709b2199c11684fb079e0f0430d871505c5067e006801309fe12ec3ea4125913a026c488400d801a13fc009875509fe002c00987d7036a13dc3d684d9046209a400984ff00161f5c26c82310de608cc0c68710801b13fc00580130fae1eb426c8231033e21a42928a8b03ea09a41d7808f028613fc00580130fae1e34118825f149e1bcc119823b047a049451680df001907d627f819f0016004c3eb81b509ee136411886b103ea075c0c5c1c50e2a062a0fac4ff001621a400987d70a4a2a2c27b845509b208c412f8a4f0de608cc09281c7040205e43698a8507b506d600984ff0f5a08c40fa800b09fe004c3eb8231036a082437982330e221d5426c818c836b004c27f87ad046206d40fac827038302ec48841b589fe002c0cf88690286004c3eb8525151613643c6823104be293c3798233047608f40928a2d036a037c1cf81c10d62023c00641c18fae089c0c6419f8026067c0e284ff0f5a002c3eb84d908bd067e00984ff14f906360e0891081f304e404780f88283017c2a841358a2a0faa009c0c50016004c041811503da08c428880ef838a03ae4768266815b07542888b408107098458f4013810602b4009851101d612ec0b940eb815a12ec04180130a2203ac386820b0d9d03ae11880130412020c288818c815b004c07580ad038e0714077819e815b03ac00980ad0d46085c36240ad8462020c2bb80eb002602b4077c20d04661a42056c013010613fc28a80eb01de050426786070bfa18142a787f50bae07d43738691011e0ebc5ae8829026a25a44a280ad0ace0a820fac013010613fc005851501d6098c07781410412099426c8513099e181c2a785fd0fea18142eb81f5051a180c2d6897f130e08ec11e86c7046a15742a3858f0b9e087c047882912d20a82146c4cf0c0616b4131897f04ca181c2a789870c0a175c2fe886509fe136410482170d221a9411d823d046a151c2f686a708c60f8c4fc41f593021d3435541418a2605042168b4e82831aac10b86cc81df14440b940eb8026020c075820b0466264411886c509fe15cc35940eb89fe08c404184d903ea071407585030e0503ae0fa81c509fe08c400980830a2a136410480ef01d60a340a08aa2851b08c40fa81c509fe15cc04141f583ea067a11ac31b1162249c1fc41f58462004c04182091572144442881e5897a1802041c013047207d4009800b007a0d2c10482310662031411a832d038a080410180c10106079458388b48473138419641f58026002c01e81f500161eac005828c83eb002c009820903e908d600581f584621bc411982f10e1d039e11986f0807b273c357401381ce004c25d803c828308b40e38140807b00f4118834b0a22071411c403d846200f428885150dde1ed4119870d145a089c06f81110d5a063655c85f28223050c0478b5d16260c62045c2e70b0100f6055849c8027039c25d800b0f121984073834b04621f4c0888827014e11bc26f84dd007a263c11a82e90a321f3c2ab814300261abc0478b5d075e15a42b585750fea166407e833b10be0c2c5584013828608dc11a8231104e029c005874f0f12198407b86d110be06c42cb85990b3e24a42c1856b002623840458091031a060c0fa817f0fe60e841eb83908aaf002c433446f80161f4c118886707de0042088c00b147d039e07382330462044423786e50a2218443d4446f8222039c118823308de155c118857b0a2a1b9c0a184970fb6240c3594557846208cc2bd85568b0300144bd457b838a15de27f857389b2140a2abc5130dd911be28a846f093a14445ab87b5143616642b581c503be029c5788b5d0d59127628886ee88df11bc28882fe88df0bbc377411181ce08cc088428d84622c52088c23100161eac58a86f081cf044400580e70e1e1c3428a870502860a3448186b481cf002c11880c501ce11bc3d58a2d033703040cd446f838e002c01e845f8462140a073c00b01ce1eac4a485110f51039e088845f0462039c113846f028612744af446f8222039c1188511145a037c22f846f0aae023c2af83190aee09443a6455f897a1b9a2abc231044e12f434885499572180224ecab90bf511be0628231145a207c06f87b50dde1e1411d823d08de023c1d7800d863215dc2ba856b04a2165c2e880cf06760c2c006446f8d5a1ce455d40e788be002c01e86610f121bc43db823b047a050c2378b25044a217c0d886af0b32167404783af10a615ac2eb88e100c20fcc03a838f0ae6039a237c00b0f6e071c118820301be13d435786d10362))))) (q (q (q (ReplayFast.packedGroup 6 0x13fc0048013038a12ec46c87ad038219ca009c00109fe23c4004400f88c22392004c4ff0002003c3dc80130fa2008c3eb800900921ac2004c143001609cc2ce85d7062a16642b585970fea15d42ca84ff00021d4c3c6808f075e0c6407e8829019e25cc02d88f906760e3c00480270aa2154c2ac85a10b4600e414c845d02fa11e42244049845a162a011c00104be13a429d400f800213fc1f787d510d2000427f87d500461eb400987d10ea61e3433280c5001e13243798a3905da1f2c3b58b270f85008e1f7800109fe004c3e887d50ea61e343328869001e0d9c4ee84d105661dac48487c310961f2a009c4ff00021f5427f80010a621ee410f8ad4801f002c2f185dd0b3e184c0c5400d84a60bfa000c0c5000209840098061000203dc13d8075000200340078013055214441d7800b0272023c0248331018a220413984d30b2e16642ce83850fea15ac2eb833b019e008c1fc40758002002c0098139001e012428887b680c3002c0098139011e003c00680490002018428881390de21eac30f88d304e5018637384c90f41003600680010baa003c00080130272002c27f851104e6012403087b70b3a2a2c1d78b2080c31d7c10f876880b315a43fa8031811e28aa007c51b0001003628c80018026023c09c800b000207b402c8273097212ec25e85970b3224dc3fa856b104a0ce45ae80cf099e029c21082af001a003c23b87b0801f14543e487ab0ed20d94399400d8de2145437340018026023c09c800b09fe0cc4062865f0f0a046c0eb8001001a1ed41d780610a261f342d98b5715e609d43b385950b2e16642ce858d0aea1fd42b585d701f203f419d882907f2045c1c78031001e0a2c18880ef04a61ddc386802b01c601d41a583870596120c161407583e20a8413580c880c3046c00081c5018a020c489870d04a603aa006c0c50026000428a808309fe0fbc4eb84ff018a245423385b28003046c0478139001609cc2cb85990b3a15d4006856b0bae1f3409987b516ba033c1d780610632029c03a88f904e6165c2ba80fd001216540e2874b0cba009c2a9889303c21b3c000870d02ba056a099c00b027209cc2cb8515167e1f4a08dc08f0272002c27f81150dde09cc2cb85990b3a15d43fa856b0bae00343e681330a2a1ed45ae80cf10520ebc30f80610632046c07e88f906760e3c150800f04d50036289851f00190ac62cb886514810a5625d87aa832f0d6c15b82a6831f0a4421383d8828b044437741338272002c0998139001601243e94133897a0124378411189921ea202cc139001601265a38272802703140098261002604540f6800b09fe0cc412f80c50d5a197432f8785075621440e280830b66016429e87b5092e050c1d6857f09de0f5430c86130c2e167c12885d704ea0fe40d781a90622254404385f300921efc3d489ab07ba0a444d34059818a004c0f683ab01061ab442882250e1a13fc2d9874b0f0a197400583ef13ae051446e846700b101263fb895700920cac05d8355010a0e2c07f81010349016609984ed0c32161c0cb817b031d004e009800b00b204444af87fd0a221ab2146c6430d4d09be28c86aa82230164009800b045a0444137828d161a050c1398599104a133c2168a6911390a36289822d036909be009800b04c6157c0a182730b32209426784bd085a1ba2131c513027f12f43764113897a1ba2088c0130a222bc202cc51500250066243808a8027044c3578019038a004c36882630e1e1d3c33186610a321f3c0d8813f0f6e050c42f85970b36160c3fa88650b5a099c15587c108c617d4520818f00e61f240bf81110ce6059c4768553014e09bc3bb89290122016401342678ed2190c3e040198226004c28d87b702861bc43a78789001614643e782730b2e16642ce88650b56175c26483150f5617543b4831711f20e8448e840f0f8210bc14888e50562115c2d3801884c7071424884e104a60e9a0c8c25303b9044e089813f043e1a92089c0130322044a0fac939036207d20c8c00b0322202c28d86c70a321ecc0d8846703eb09c440089e08323002c44e851b010e2c34508814311fd044e00984cb0016044c112870d1016146409f86c70f66233437341138226004a09fc51b0025044e005880b0a361cc2088c9fb0529004e00981f5038a044400586af0fa6089438786d10976044c3e781b104e2166441284cf085a1f02089c6630fee1eac4ab804900b206ec28f87b702861e240eb82730b2a16642c6856b097207dc0fc87c902f6044c2d487e68223002c09f8111027e12ec112813f0016098c13388c903221e9a133c6cd11821b220c8c00b04ce08d40e288c90cb21e043a387f712ae01640c8893909d9098e11a821f038a098c28f87a10fee255c02c86c7043e19343ba873b032214fc27641918016183430c86130b1a167c128827304e225d40c84263844a087c28f8704827f1ab4112870d0d9e19743a587850f7e11ac00584ed0c1a1864309858d0b3e0944139827112ea04fc0c8c1a9164606440fb41f5876e07d41314269897a1a420fac2690a3e07d2134c21f0abd07d600584bd03e9099e35a88c90e15099640484ec84c71ab411286cf00161c3440584ff0dde23344eb4243898e1f1a009c0130477266c35740138026067c10f8b0d001608ec088c6970c4e1a742d786070bfa167c3ff827304e2) (q (ReplayFast.packedGroup 6 0x1cc3df846307b6064c0bf818300661fca00ac00d001600043cd801104be031432f8123045e07f444980c10c3a20b40c284531169004e0b38a8e801b002c35686cf042e004400685150a261ed43e6885f0b3616b428987cd0a2a1ed4000879b0d9e048c27c801506460d62006c0010f36097c091800d045d004600885110022002c36786ad00261bbc08886ef0a2a1ed403a821710be166c2d6859710ca00043cd80c506461efc23186430ece0d7c06587c7084602f406480a881970d7c19182a30d3102a610b885f0b3215ac05440c980021e6c10b885f0b3616b4321876706be0c8c053887f048501d60888421042e217c2ce85d70b3616b42cc856b0b2e21940d8813900021e6c3a5865d06461efc23186430ece10fc1af87c700ea02a405ec087068a02b6145840c815304e406540758646108405380a9032e11f41ea83a507e5004e28987cc8023002c009801100ea020c05686d1042e217c2cd85ad00021e744a38266815b086c1da80ab00021b0c4a386bd0c5a2222055c46708fe217a041c0010d421abc347821910be166c2d68947051a1a6a03ac08310ce01d428d86c680eb119c03a40838a361a92008c013002214643e740118026004428c86cc8023004c555808301560bbc1da821b028613f4000851912721e6432c87470f021ef4279860d0c32185c41d859f0a9e175c0d781a909a604dc2a3855d06c20ddc2f6890d0c6a1e9c3b2831307ae187c00889ed011a022424081808157110c223843d0f7a1d94008825a8107002c137401380161b3c35687d30f7e004c2358075842e04e4030c1b11189004e3e987bf0d9e11ac00586ad042e1bbc3e689d5076a13cc30c86170b3e175c575823104661c3427080130f8e1224287804587aa18d2009c6ef00161b3c3e987bf13aa1ab423583b5042e13cc30c859f15d608cc3868139107606a40d7865d0f0a04dc02285b90462185c2eb86130bba153c0d38001081e2ab400880130156187c066808d0281004e0e384e10f9a158c25a80130a1e121c201401387aa14241fa8311063a129c174844b08e1004623583b5042e2a7c279400b8026144400980110da2146436686c908c2004436880010016004c36486c30a361b1c0a185190d9a075c0e287d91636278430c859f14ca09cc118885c8023004c008851912721cfc3e740278f3a11ac3ca40118026002c01389470a32004425684e1065a01d40a187d900c2217c2cb859b0ffe16b4276826680c31ef43b280610c32184c2cf85dd04e6123c11883e080eb146c3db8aab036213b430c86130b3e177437b8231146606b201cc85f1346190a008c0130016009c28c80390286146c4a385ff038a08d405187d9105a0d3c1968361002208c413985970b361ffc2d6806113c2099a030c9e10f9d00e60058013004e146c3db889f1556146c3278519128e028c398882d069e07d41b082310021008e3b480230f91009e00980010f3a146400980010432097c3cc8a7f0a36231c3c94013802600041fd879a80470c5c21584a080271b3c00587d3043200043cd865f02460714051882d0be61efc235802309be137432283cb0025008e07480010f3612d4009839f078e0f2c1df810309e21ed4002884d0c32050c22680bb0b3e09cc1f589d280271efc1a3828b1386102a005c0130a22004c26a84e901ee000412f80c50f361b3c2a0851500460824105870d0146071c01385f3023e002c0ac40238a2a1ed4000879b0dde144c3e6885f0b3616b426487a9112e00561af80230ecd004e00a80390026016c35986f105de00f623381b1118d004e01c80150286000401e80610da2004c28c89c504e61b342cb87ff0ae21b22030c001007a050c030879d09ea028c28c832d128e1f3c3b48af309920e7c1d14061800200f40a1821904e6165c3ff84ed0a3224e201ec23300261c3201cc0150d9e1bbc3e9821900021e6c0a183ef018a00e4386823304e6165c3ff887b0f7d00e6051821901ee097c2708225038e17cc16980ed109a1efc118812108d609cc1cf847e804f089405e4015802a009c3868aab0a361edc37388cd0d8d009e000879b0dde1ed41e380a309921ea42b1835d068500560008013844a071c38a87d90bc9002e07680608003002c00084ff0eaa13fc00580490025002e000820909fe031400581e703da04540e28015041a086c3868083015a224a00ac0150e1a083c1058afd0105005612980148017000401e863f004e03dc01c80010412145400581431619002e0008209007a002c0648075136d032601c80010412009c28981b480eb082c0d883e704ee1fec337403d89fe00e426c80270002082412980c50396080c281819a804f00e4013803d028614542af403d807a009c005849700ea09dc2cc8825097a1f6c26740758362019625e86b2807b00e413180268073000411c8001007200f4000821b113100e60008039065901860878065021900e60e38001041200e40ea81c7013625ea02dc6b304321bc201cc0030b86198a013c0130a2200040b9800104122142011c6430f7d004e0098001065a000427a803c80272c6c000400993de1742000c4ff018a000400481ed022a1f54072805d0fa21dac00984e900921b4c358827b03621f2c21587c308c6218c434401389fe00043eb87c3000213fc00481ed0faa0314072805d0ed62d443e840098002) (ReplayFast.packedGroup 6 0x2f61da80bc823f0dec4ee411b81420d3a08bc5330f3104361bd801c820702741a740cb8ba6207202cc0590195040634a82150231006653086b70032223c2f340198032040c36b401994b61c9c28c80ff0ce2006435b8a5f1046149453081010bfe267434a83b502761c8c43d86170bae2074208871e820303fc33880191046298438e81010232041e11286948207006435b8a5f14c2208c391875110f6185c2eb81d701fe19c408c83b502761c7440e80110e3d040653088230e3a046423a40198e4e149400c86b70a322984080871d133a1c5c391846b10f6184c2ee848f0e4a10d450c85be82031c9c29286b714c214644118a5b075a0f7c38f892b0e2e03ac39140678032019a07fc0ff0e3a02840818639105a041c39580ff0e3a1c8c27e8a5f08c2040430985dd106e10841bd80a1068a0a2c511410781fe1c74050810681ff23a43918acd021a03fc293872a81ff1c8c38b8acd021a03fc59b8a5a821b1c5c14887210206041c39583ad066a0944309810108c22972083c511020716fc1fe836f038a2b5a080c4ed01ff1adc274821d0032268434a40bd88ce0874279407989c2071c4bd807900f602f410140f1838e215c50384e1040a03c4172839b08a103e627184b481df0c8c1a040eb88d6237a06cc13d042e09e2066c1dd115a1dda065c08f0c3d03260f6821b0192286c0ca83b5096e050c06581af097612f448b844f0c1a1864182811d0b1a153c2bc89870ac2230c2e682a1071e07ec0c380fa819708c425c84bd0d961acc0e288ec8193165c3ff89168183009436785290d6d002609e83af001223e2041c37b13ba0d3a03ac35f129501c61a7806d86c6252a034c4bd0cd9019e391872b10f61ada026c62101b1011e02381c31499000e05181c500061244026882d068d013605181c503aa0894001804d128e028c0e281d5045a12440018a7100da0a6c14187f700d220b40748343153a015c1af837905820dc415e806702ce05b406480710202213406581d9000a250c29e406783c205dc060806680db028c0e281d5044a000c026cb61053a0b6417a80690105006619689d10e55000e0e28003092220b2001c0bf020608241e583bf078e29c40e280a301ee006403a80e9000a213426e806d017612d4064844d0a1e000c19e829d13ba013203ac1c500ea137425a81c509220a2203ac39f082e24f439e864506662aa427786150a32251c2d680070c86190200cc1c5077e0f2c26580750116033400284dd00320cf402640cd8116172421285c681171084036800501162aa42548285085a24bc18f407581460714538839f077e0f2c05f820900ea03dc066806d000a022c20b82e709de0a0c30984ab104a12ec267893f03da0d8c44640cd89960334026c0a3068a02fc08183c7079a29c40e2834f09220134141884d0fee02ec02b82a9059214f2066c3cd038a29c41cf83bf079602fc104807509960cf40668663131e13744bd8019817e040c1e38a71038a028c074884d000602ec0648018819b132c27786130972298c4128363099e07b434240758e7a01b425c872480330efc1e38018800709640e280a300060c9c3bb8347068a033403a80bb109a040c44e4075814622741e583bf000a0c9c0e283c7014601b41e6823114e213f41048103109a02bc1c4807501d61cac52f872314ca1c92075c26109960824005868b0cd607d434340cd81460c9c1a383c7079a0d140018a7100d20ddc29e8321017e041c0d240bf8146227200cc50f079a0f2c00c853c809b0134074828280db13745024069814629c40e2889d0fee08d4104822d01fe04140a386e1105a0d0c1a386090516213407480bf017605641c4806d00d20afc14d817703b2059c064853d0196250c00240cb89be0e72064c3eb072e0b9422840bf89960ddc28c8261017e002c33b868b0d0219ac3418687062e1fe205fc72b0e2e1c9c35b872308ce15c421789068107071408580f503be0784248877702da05bc03840758a320e2202dc0270016031404186b300b612e44a586eb064602fc36e80750a3e0d7441e86ed0d2206c4219898a80eb1b9c03a8afb099d02fe191835f087e0a8c2468353017e0fa41a2834305f2257205ec255030a114c25a40758c0e167c4c68a1b035206bc0a186df0c5e1b642fe86050ffe175c05e80750da902f611886df0c5e13f40f988c3023a203434882250a9102a611e896a810712f4005407592ea282a013c075001600043ce86c30432020c3c98027038a000430c859f131a08c425c84da8107000404184bb0f21009e01384ec81070f942f281c501760d542518673065d01d6005800100e712f43714015887a059c47684b1083500461b089dd14322a6c4c1400d839a2562005c00d0022002c03980a9128e09ec28d8511017a01d4041851b0a2200543c740bd8a32144427e87cf15561aac36687c50eca26fc283893901570ed427340a984f6251c15383610646272c4598505038a2b041a740838da21b2436386bd0436008e2308888802b085c0d8885f0b3616b400a87c108c6008a00ac217002901d604186a480e70034288800b00021a843618217001a13f43ce8519108a1e6400ac3b50155003600586cf0d5a085c09c800d0f52005428a85130f6a1f3442f859d0bae1f7c3f0821710be165c2c181b100021e6c3a587850cba048c113870d0be6))) (q (ReplayFast.packedGroup 6 0xa8e3db8517053712dc3dc4289824200a4023428786460d84081800685071c54003427d90ae001a077c82b000d006e00d80ee819b006c066419980360662130c01b1059085600d82a28297006c0a541bd80360a6a0ddc01b0379065600d878682b3006c1a041378036085208fc01b0375038600d8282819f006c144405f803621ca02bc01b05c5013e00d8286808f006c3bd403b80361dda010c01b00ad007e25e81c50dd9002e1af83528013006c16b82e105c600242fa800b0c8a12dc00f400b8042132c0054021803600242fa82870512079c0f68991004a279c4884009818a00242f9802512220984004800b804a002c488400980360a1c16b82e103da12dc488800903da00042d8859304fa181c2fe859f0a9e1ffc0108087103218a409c821b075209e413980cf032a00ec02f8547023e13b2010c01b096e07b400085e50c1200841cf89228013133c25e84b913220022010c01f1222006c14482e305ae0b8435d8287116a016c2fa401f9222006c26a897b097a264200dc0e1003604dc0278021003e07d410f81ad089a124c0ac8046826f04dc32f408b881e1012004c08b00110af65648008824304840044015802a0022009c013001106860d08008856f103c5aa42b38ce60022157c8ed00110aa61598008854f135c00442a38f060022150c40f14c50a6e55380088533103c40a428d917e002213dc2c7001109de20f800884df0c3c00441bd837a0022135ca250011099e42a800884c7236c004425b91760022121c27b001108f64ad80088347068c004423992de002211ac60f0011087e4198008842b1dfc004416982d200220b2c1650011083e151800883fb122c00441fb890a00220b3c167001107e621c800883eb10f400441f3887e00220f8c43b0011070e21b800882d7103c0b541c1881e12520dfc41d001106d620c8008835b106c00441a5891200220cdc4150011065e2078402832710040044187881e0aa20c2c40f054d06063f3800882bb10d400440e1898e0382023c04f008d056609b851d0cbd006e09b81590cce009400d863882b304dc28c865e803704dc32f8443003e006c0df4141838e08843054137897a0382096c7ef0309047e41c85b681e3028403c40e1846a18c2065c33d067e037203cc32300ab0d8c1a1400980121bac02a865701c21c9406584cb004a1f2c08f879700021a1403c87c913421aa40ae851b030e1ec203cc22715d201e4078411f81c21c9426580250f9614440968327023e1a141bd8b00823f047c070872509960502096c7c90302032c0e380e10e4a132c01287cb09c212d432b8405023e04b409b86a9076a1ec41b98340826f032c0e380e10e4a132c01287cb09c2195c0ac8225068e08140768282823f038439280090cae194c08f8684825b038439284cb004a1f2c0c987bb0d9611ac07087250432032c0e384cb004a1f2c27084b5080a13cc30c86130b3e15e42ee813704620804103822501be1aa431d8087025a0d1a09bc0cb01c21c94575898d026d06060708725099600943e581810327146c3d841818196038439284cb004a1f2c32b83ef038e138425a8ac108062a2441f413796921a12065c65701961f1c0c08137023f0dec050811f05b904de0708725019600943e581370f8d060606581810f8e038439280250f9614443e4418b852227aa0c0c79701961f1c0708725004a1f2c00086850a361ec4384820f030d05f60e4885a82e7084c32340e181c21f2c065851d0f8d056e50c8a9b1395038600488608197002425e86ea813f03840fc4055897a1f1a011c42f1061003612880ca8013008c53180230f8e00242e4800d049a2362004c725013e1e5c000868500aa00243d881c50cae1fdc3b9871b00521724072c0971281027e02a809f00aa002428a87b080ab1f2c27f87248013008c3e384b70f9600243cb8055013d03260f680a58192201204fc0030b9220ac193822f112622d403e84050c39015639280090f2e000c35480230f8e071432b851309aa1b2c3e28055113a20b427c87dd096a0d0c1a388e308061a1416d8379053901560e286571581002639281c500021a143b98029013e1f2402a85130d521f14000868500461f1c2e48ae10f7600243b1836d14ad027e39280010d0a039427485c9013e02bc449822e813f027c0ad85c88047008c0be8797014a0396392800102e61a12052c17d0f2e14743e580e50f62071401181d51352008c0b980f70a521f2412f8a4902fa1e5c0e2802303aa1a14052807703c2221c0b8870909a626cc260876306d61e920bec02310561722011c4cb00461ec429a851b0315039628d85350a621f2c39280b50f89008e10483ef00461e5c0c0822904561aa43e486cb075e14cc3e280bd0c260944072817d0ec6299c3dd40e589a627743dd842101c905f61c189630d09039641887628047132c011822b02fa1c92011c4cb03261aa410487c9128e1d8c2aa86850f76008c3e2853301ca05043924193800608a40c5c7cb004a1c920c0c4cb0e4a00943e5820900021a140c087c9030f1eec1d688e90a321d8c3e28291085e11841ec41818e4a132c0bec0250a221f2a0b9c8570b91057610b86ca82b702bc0e68aaf0ee50566051809f0f2e0004342414783f2204c2764141804a002c3e5413789961a14099c2610015048621c89db11d902c619580b106ad) (q (ReplayFast.packedGroup 6 0x1f0c02481ef0e222684358818f021a1e7a024c7c30ed6097c3e8842f08c6083c1b38643009217bc3588865031e1e7c17380a106f613e40568348841f1dac3e187d110d20c3c107801d0f3d083e5398b36809301241b341ef84160c6c29287d708d613b430981ef0f3e110c41b41ef85220eb44d5418f842e07bc3e881b1085e118c4318869061e0ee40c741ef85220c6c29283af0fae11ac4d684f283b708a438a409987aa002e191800a80f301e404c804c806f00dc4f641b7806e06da0aec0371081010e01b8964808300dc2a2403f842200de0f7875703b61e141b9878902ba1db41828301096e1e341b583ad141e00dc290837f0f0100de1b581db0f0a12e4168803f0086010416682cf097600dc10784bd0dbe12dc3c6815d0eda0dcc38c835700020a3433c84af04cd0dae0ed878509720b4401f804300820b3416784bb006e083c25e86df096e1e340ae876d06720df417a894f06e907be0ed878502ba1db416882cf059a010c020803f03de12dc25d837d0f1a00dc17a8719000219e419e85650b6107be1b9878902ba1db416882cf059a010c020803f03dd076e0ed875709960dcc3c4815d0eda0b4416782cd0086010401f838103df0eb44c985d10fea1f8c32841db83de05743b688e709a619e41b58001169a076a0f7c15d0eda0dcc3c484cb07020eb421084410f021de423081ef0d7105760ae820907090c1e1b082a882bb0b4416782cd0086010401f865107121d5c1b88785060e1e040ae84bf071d05761c48757060e1e041b8878502ba0e42183c3730f120c1c180867a87230dc43c282d1059e0b340218041007e0e4450c803687230dc43c284c1071f14643c6415d86e61e241838301084205743258780871707c4269438986e2251c3c2437186e20b4416782cd0086010401f84b7097212f43c686df000621ac1b98789038a0c142278719070f0934157423586be06641078235072a0aea1b8c38106e20bd425b878c86e30dcc3c4838105a20b3c1668043008200fc18383010e320e1c3c683210f020dc425e86df000621ac10d864b0ef10dc61b88380870f12dc1c0c78505f20afc1c04385905616c21c0c719004a1e321bec2d1059e0b340218041007e12dc25d837d0f190dfe23386be8017083c005437d865e00da1bac719000219e21b9c37506e613fc38c43758ef21e341b9871906ea1afc1be85130f010df6216837d08c615b21bec42d060e27e435f437586e61c643c280250a221e321b9c3730a521e121b9c25f096e25da1b8c2d1059e0b340218041007e10b4328403d843200f2054c1e7015104ce0628132858f0db41634369897e23f21b3c3ef0a75055e1f7815686cb0fbc1e9435d87de0f421adc3ef07110d661f7838486af0fbc29e415587de0fb203ac15500e905260a48074829b053403a435387fe01d21a0c3bb00e90cfe1ae8074867b0da403a433986ca01d2199c37f00e90cbe1f28074865b0f0c03a43218a3e01d218fc3c700e905460a88074863b14dc03a431b8a6201d218cc37500e90c561e28074861f0e0403a430b8a2a01d217cc53500e90bd6291807485e30dcc03a42d78a4e01d215fc51b00e90a6e297807485130dc403a426d86fa01d20edc78d0a3a1c62031c3f907e6018c454418184b6087a090c289030102fe0e68aa480eb02fc27482d70f6a076c34080750e4207b40008793024209b40a0822f057d09b616b829b0f690506274800300b504860ed868100ea1c840e3814105ae1ed40f680bf09d204843dc819100b5050616b87b5097204843dc81db0d020b5c3da80750e4207b405f84e902ce016a090c2d7096e1ed203ac26d0d4a02fc03a879307721b1c10e82d702821ed43d7846b05ea184c2ee89ab0fd20a443af81210abd01d603a86a504520afa03ac0bf0d8e14fc41087af0d8e02fc10e82f10c261774130814105ae1ed43f4840b05160d1420384310ebe048403a414185ae1ed436380bf0f66119c3d7814105e2184c170c5dd127505062fd81c902821e4c17086c6828302fc36381db0d02000439082f90426087438286a505ae02fc27485fb01da050429c42f98f660be405f82d70f6a23043d742f9817e0b5c3da87b30d8e119c3d784ed05ef184c2ee84cc85eb13cc05f42f189da02fa0edc2d70f6a076c2af42ef86c600720edcad305de0bb20a9c1c510de054c0a5804703b60352177c2d709721ed2176c1c505650ba600981bd005a0a920e5c1cb032104860b388ad008e048216ec2f905ee0b2a0c7c18f05510b5e16b868105ba2802173c85701420dec0ea84b305c703841a242dd84120b5c34080bf0f5e0b7417182bd0ebe09bc59b879285c71ebc05f8a3705bb132c4118aab05b90b5e16b879300021c8405f826d0d4a208c3d78461077216f401842d785ae1ebc17180bf146e0afa171c4cb05c61ee4012882285c70314265851d02661c8216bc2d705510b8605f8209043a1f6435242d78f5e02fc1bb875f05ae0afc4118209085e1c0436342dd804a1ee216bc0c50996009409987b8817f02fc3da82d70e42009443442d7817e1ed429487b6858f083c05842c186c62b5a05fc55f017e28040e885fb015e0a8e25c82b2817f1b1c16087af085a0a8c3908681058e0a8c390868100021e4c3db822d017e157a163c6a512be085c48142c383f206fa160c7b713020a6a15fc82b0bf5) (ReplayFast.packedGroup 6 0x4e36782bf05f2004a040c6cf0a220304369406f8d9e009409986d28077146429980138da6009435b400380060da40094003802615f4001824d05fd000e037803b0e5200943ea80950d12072c000879b0246000c2f981d3045e23d4193834f06b60c2a037c0950d121ca40e280250faa002406380950d121ca4000879b024600943ea8003002617cc0e9832700d608bc44988b500fa022c30e406b864e000c0e284d515d212d40cb82e5089a03cc0be81d9017604d4287403b812a1a2439480250faa07143fb80010f36048c001803b0026072c5298021005605dc2f981d3045e0c9c26a84b5032e0b6c27c8a9c8077004c04a8689034e00ec3b380810e52009400087d50f3607140b68003024603343fb8a5303ba1ab410487cd004208c409c86cf00d601bc3df8463084605d42f988f5030e21e4162403b807602060ca816d017217ca01dc1c502da294c01d811f0f9900ee0d38729004a1f5404a8689038a0644000879b0006048c11786cf03ba08c4009842b04121efc23180ac8027025434481670026025c394802500021f543cd8003038a0acc157812314a6064411882090076069c367822f0f7e118c04080b10ecd02060f985f303a60204153869f056a1be40df403b8e5200943ea81c5055e00ec0b380b70ece07cc49a40b78d121ca4000879b024600943ea81c502ce0644001822f0d121ca4000879b024608240e282af046200943ea8b570d9e1efc23180b1885e02b64b6830a808f059c0f989cd0496011c0ca8934812f059c4e68167049a17cc47a8abc80271f340b381c50be623d404b8729004a1f5400980cd0549025e3d481c5055e09342608022812b005c2f980bf02ce0d2c150409387561f4a042c97d0d5d013e0e280d6807f150c049803e802f005c05b804f06da02140c282ec810b005c04a80ad039a23d40b18097010902b600b804f06de17cc00b80b7038a0a8a027c017015a23ac058804e815b005c06d80ad15ae034c570828481b7280c00b40ad812a005c05b80db005a00a450188cf02c6059c056802080eb025400b80b7067a280c467816302ce01d43ac8021026e02b60978185129d01d6014807501b502562048016810b2b5c19e80b70656025404284a3024e0e64056889301e5005e14c8017017e038200bc16702e2005c47382a085330a640b882ce85330adc00bc2d105321d743d184b90f52005c28888370f561e4440b82be856f0adc168c167059f02fc2ec42b7830e246c150429982421c7c27f87ac82a700a40104121824212e40a941e386f22b920a9c153016e21bc0f1814b01b603541b78ac683c705bc014804703c5054e09084c502a6176210ac8430b821d9a09bc02d0666036a090c2150242059c09b804b038a0abc0a988cf049a015c067849304ed04de0e28136803f12e425d801f02ce233c3d3414d80ea05340104241835e06a402041fb87261a82083c1fb0442041a0fdc9c90de903be077879883df089c11586f4837700b41bc80dc82b308b43e74125838a12dc25c83870d6103a612086908157059c1274059813a05641a382890539008e02c836900461a3403d80010f3e24441308059128e040c1b0829880b3016405587d7024a090c0b387d500461a3403d805903760022055c05900461a3403d80010f3e1dbc12f891103a61b4c3e1832708d607bc3ea89470ed6040c1b082a501561b6c4f086130bba123c074801502ce1be410f40ab80f607bc3ea805900461a34000879f12220c9c4a3810305e21dac3e186d308d61dbc0e986b10156090a0f7c91100b212e40b381bb91ea22da03dc72d0c6e1cb402c807b0fae06ec110889d110e01dc488407b8e5a01640e2802303f608ac3cf8a91113a136403d80770566201c25a82b7032e13ec16d81ee83771ac43968a0d03760b3c44287d4859f1ac43888a0d03760b3c18e87d0859f1b4c0b986130bba119c49d87c283770b3c0dd86d2859f28ec02c87d509761eb41b4816711ea24420ddc05900461a3405e84670c262224128876b059e1f5425c81bb116d0b3e011868d128e00c43cf42c188d613ca00dc33f0035016601180590f3e1bcc26487ad002229f20fdc22b0edd01663e181fb05221dac3798a7d00461a34000872d0a5218dc442805d0baa1f5c35880590f5907ee011868d00021bcc0fd87d70e8224020fdc2c104a2184c37981fb0d620b3c011868d00021cb425e87d5147602f436942cf80461a34000872d05f229f2160c0230d1a000439682c1011e0b3a160c2c10fae008c34680010e5a0cec1dc82cf8c6e1ac2160c0230d1a000439686370d62023c19d83af100d07ee011868d000218dc39641bd838a059c52981bc83a307e40fd402380461f5425c84bb129a059c3d68049838a233a011cb0304120744474876b0f3e1f0c36980490e5a08ac11485330fae1ac43e883b90045012636988e900910746050826103a2020c3ea41d192222c0c0e880a1129a0b0405787ad098a0aca0a9c097015e054a04ac0af012a2abc074802082a3054401040b9849602e40f142cd838a0b3415980b705d107ee0c981fb02ce06d2166c1c511050a3610984ec84cf190c4d1827484bb071452282ae8423071425c82ae841f19f425e820b8dc612e425d81c502ce233c3c841fd84160c320f7c2e506b9063e0fe81a504b9055610d88f2815b0e640aa40498ed6)))) (q (q (ReplayFast.packedGroup 6 0x1d43508695039a1ab434b86270726082400980a5044e1abc029869103d216bc30385fd09fe167c3ff86b113ea016c334801d13e21a9c1d8803680a7073435680750d420e4c05282270d5e021400986ab0412059c02988ad0d4e1a6c2188700814b01d43508393010a1aac0fc822f09d2063434881c5055e059c15981d1037a04ac0c78417036a06fc0cc83510e5d021604284e900ea1a841c980a5045d021635382430d2a073435680750d420e4c104808508c606c425e8691038a0abc0b38231135e16642f88a870936059423980bf119e033c13b40a5839a1ab403a86a10726089c357801308ce1a54598861305c21a9a03ac1cd0d5a074c109823d00ea1a4c0e380ab0d2a02d40f486b1014a1a42055c0750d2602ac33481cd0d5a074c1348221038e0914127888710ae05a4059812d03fd02ae03a8693047a074c0e686ad000207ac055869480eb076c357821300ea076433480f3020107660c681d90d21078625d801680eb08f410981cd0d5a01d434881e903c101d612586b100ea19a400082f50d2901d60e686ad097601d2125c21309fe078211ec23d002502ae05586908487073445c86ac847b076c35781cd0d5a084c2d785fd08ce219449d86a68427084c34a80010cd2074c35581cd0d5a13fc35882cd04d1084e35582130a421ac2109c1cd096e1ab20ecc1d303b1076e0ed8695042614b4355421383b60786079869483b7073435681d3000219a413481d982ce02fc314418d839a06320e9c1cd09721ab20e6c1cd0d2a132c01286b1026619a431e86a7039a1a540e984cb004a1ac409986690d420764474869a83b3070c35588170a221aba0e9c1cd0d2a132c01282bf0d6107360e180f30d55072e08383928387146426584970046009429980188383005c37241b38d1600043ce41598cee00043ad4141838205da006c00d066d04fe36b86e3000219b2080c001020104d638b85290ed101ae0358794822f04ec40e89c70c3d027604e80ef80122232063c00100321c5c39585e708c2239438a85e10d2a1534018406b826a1c8a00fc1c90b8d001e08b87cd000e01ac06381170f9a007c3e781cd0d0e01ac00381410d5607b409c821b038e06cc37682af0462004c49c8264803f045c3e6800700d6007c063c727015604fa00fc1cd003e1a1a052c253055d00760e380a1063209841a2801d068601bc1a082ba80d7045c25c87cc803f001c00082810f31001e08b87cd003e001c25e86ed096e12e41c387d0800f0724003401f8e4e03bc08b87cd02b204fc08b87cd02821aac00f868703da02943e7806b09fe1f42035c507022e1f34003806b017611a2035c1c5018e0acc03581e0803f045c00f87cc82b3045c3e687270f3200040e5868681df1c9c0ac827d0d0e00040774159828208bc2958117096e1f320a0c1170f9a050425b87d08283073434381410f3200040e141418662074c393814102b203ba0e9c331045203ba0e1c1c30e4d05060e68687022e1f3400081ed02821e620e6c1170f9a072e0d9801f0dd906ce08b8302826f07143fb4117822e1c9c265813702661a1c47481b3021a1e620d9c4cb022e04dc39381330d0e23a43b282bf0366045c39384cb026e04cc34387bd0522072c4e2821b0432268434741cb875a0cd4128861309e624e400941b3822e1c9c26580251515045e0d9868710b206cc34388e9039a045c0e186ab0eca072c3de41cd83661a1c12f82a906de0f7c3d341cb8772109c366821d106106ce2658117018a070c0d986aa822f045c0e686ed0396070c35541cb839603dc5258242839b045c3c581cb8baa0a1a0e1c229050506ce3e686870002298439382f903660944309888b043a004a0d9c687000200c453041a3858e00b40f9805e832f005c36b419180d2059434481910a221a320c8c1650d1213fc2948670830b0c2c14d868d09fe19c20bec1650cd905d625d867e82e30a34009416d838608f20b2c4b90976059c596867e82a30c5c230858882931c3408389a4826f1f440128018826b0004341412f8cfe00043c840578696291c02b84c50485015e12f80f700ae2982093c0ff0ce1049610e891482470eb4275407b876a04f441d405781e6125c12f81db019e0a1402b851d00f612fc0fa81a281e703cc35682f901e6048c35786ad024a049c28e86b0824f12fc26081f514321a8a092c6a70d42205c57b851d09821ac2091c5290d5903e6109801281e7049413440e187f20e341fb40db85521f4a06bc14902a1034e0d988ae819b000c37740c18392179a05cc165126102de1da8904815b0c8c19f8342810302840dd40658e8a0d1a009c0130102019204bc4bf055d02062db8013097212ec0b38b5a80df064c07c403b84c20d3a009c6cf012e004c28e806e8027020401d801306ce02b405b8097002604ec04086d1076a1b3c01d86d30d9a185c2eb88f9103a1af42ea86c4816f004c04086d1076a00ec366862d09d502c61bb838a815b265c4dc406f80de1ada04bc0970cd500ee01d86ce812f1b3c04b80ad0886111c36686bd0d9202c436982bf1502205c3618a6504120b9a058c4bf012d02b604b86cf015a144425f86d2815b025c05686b70242131c35940ad8da21b243678013004a1b4c28c88370d9a1b0c40b88e90d79025e36486cf012e0af435e40978d9e09bc361801301021b4440b803b0d99) (q (ReplayFast.packedGroup 6 0x13fc00a804f0d0604e400f8013042e014c49280ad01921f040578903041e1ef2057c20f1381013e00f80f1022d007e0098015042e0e7c00f83150f82013c18c80c1015e13bc30c859f0142004c00a821715ca09843748625047e22f406e40c1803e013c18c81e915ca1ba2057c01f009e0c6405081170646063c2b282e2809f007c1a0832d15521a0c06284b70182045c19184b50972064a00fc015003e1a0c06487c10226014c027401f802a097c050801f09d212f437481c5113a005c2e380f7015e2b2c05fc22103bd007e3e080bf0dd207a400f40bf8142013e27c889c803f1f041de83c9155213fc0ec80a1002a04f41cf8013042e083c3de81b10a96176c3b0842903c600b41bc818d0326211c37d80c2802b097c027806b003e053c00980bf113a0604104822d01a21efc0e180b3128e24e40d8876100760bc41b08317054a21d400a40d1817e171c25c84bb02ce23d43d14059868e016407682fd021d02fe02786e904be01ac25e87bf00221faa027c25f029e007c05f87bf009e171c577880e817f097c0a7801f097a1ba4027c5c7015e02fc027816f01a203920c0c7c1045a07520b9c23d03b9053e19480a300d5052625d84bd002e1bc2068c0d1029e1d62048c3130121031606281c901dd039e073870e8277270400387bf085e1d9a05cc0b90295049e029893282330744378411789761e8a083c7690f821e74218818a8207070c24b81a300021ca2080cb3b0e5503fe09486710cda07a434440c7963e1caa060c1fb03d62aa2053c8ad0041024623683b3006a0a3c179408f801a1ca425d84b9097a1c7c36b85e7010f059c47a4067834a0b0a00cc36d030d003600c800d039a277408185e6808705cc05e80a3029100560e18167002a092c111821e8033006400681cd06c20ddc152837b001e23ea00cc00d039a0d8456f400f838607140b38181020100363918087003200344c281330e56019c30985dd001e021c00689850e46004c09980670c2e175c00c81270e5608bc0838717011e26d41d681f10c26094430c85870c1a1714231820901fe070c38982a904721c7c41a833501220a4c26486d7038a0bb40b38101014e096c0df829f05720d340bb83d7034e010a006c723045e030438b800d011f09b4154400d824e023c0438209045e04641d7813b0e561d0400682390e3d030604381270032094c0f7872b0772299a043c22f0182021c03bc5e700ee0bb2043c7230182049c09486d7010e08bc154824d022e09b416b80c6822f08bc0938013003227cc12783af0e2e1cac11c8741022e1c7a129c019052227cc42482d70e55093e10e8118845f08bc2ea8ade849b026c2f3422f897e1c5c00c8723110a205c54140c18182075207bc0f7045d055e07b8156821303dc1b2401d82120072085c10b0039043e087801c820b041400e414f829e0072116c22d003908a6114801c8137026c00e40ed81da0072125c4fd06cd008e2878022848f0bd40114245857e008a121c255004508f612b8022846f0964011422b848e008a112c24d004506960d280228447142c011422184a6008a109c5210045083e2898022841b145c011420b8a22008a0ffc51d004507ee26f802283d7137401141db89c2008a0ecc4d5004501ee10d807a807b07b401e409f841a027a02cc32700b1040e1938102839f13940e740a5857e02920e9c511014907460e282ae804f009c51a4129822a04a20e6c0270e3904a636b812903d61ca2061c0c300fe1d220e5c76703861d9206bc0d70039027e11b809e836b19740e1865883471a240e18686829b1d2c0e18746826f0c2c0114133844a0072013c4ff00461e5400980270f36070c3cc82bf026604dc3ad4133804e1e6c27f8023026623a433e413788c6190c217856c804f009c0394029858e033c0b640278052001c27f80230976005c33e81ed0a26009a014c4cb09fe008c12f849703460d5c0da81e903da1b8c33e81c5026e1dcc0a6802901ca17920dac4ff0046009c10741a38346104c00e41a3802606c43ca842d09fe008c10b84bd041619f40f6856f061506661908022831f0cbc011418d86f2068a0b4c7a91086068a04ac38309920254377412d815e171a095c1b30e5500c637180310cd904060b382fa81f3117420340a381460072079c51d014903ae1d684f281b709ec37240ab875a03aa052c1c3000e008c2658025014a14a407f40a58156029401184cb004a031409382f901b6132c2608817042a134c25f81f481b71304009846309961eac1b788e90ed20c5c06d80b588f60b52055c0ab06de29ea055c8e9004602ac265802505f21c8a055c2a9014a02d401180b30ec202ac16f40b58996008c01280ff0a521f02052c0a50046132c0128a35014a008c1bd84cb004a031409382e7045612fc06d40a58046132c01280ff014a0be2059c1c3000d029601180a509d2070c1b381210b95029605280228157119c00940a5897e09ba04ec5d50ec102161b681a280eb0c7c00ec01d010a1aaa00ec075014a1a4c35381cd0d5a02742d785fd0ffe00741048223002621ec35740a5814a007429686ae80eb01d40fd40a5839a1ab404e85af0bfa1ffc35380f910f6004a04ec1cd0d5a007412f80750d420e4c4c286af0396004c353846b05ee0a32042c0f30039016e10c82c0803b073435684b90039014e050809c803b) (ReplayFast.packedGroup 6 0x73406c815880b70c8c1af816d046a0d12024c04902920042024c0150036004c008803d000e01841948049039a098402d809500b6005400d8013002200f400380610092020c0e6405b897a0042024c46b01b20eb402d8613097a12e402440678dba02741a58016809306942ee8407009200b4014c029037a252a024c6dd02c2012404e4061807a001c00884bd0dae071406185e70972059c0338a5311ea029c152403d802a004426580130036118c2168061011e00f434581b3018e03140fe80a3099e1c3c2fe886504c22904032403d897a00f40be4061803600440098015018201841948261097a020c04ac08106f20d0c4c881051145020e17780d080c305240e6842d08c6086403a80d9075a12ec0f483d9002e1b9425c801d851609ec36e40118026006c00a800d0022001c05987d3019a000c2358219003a040c0d180ff039a03140a180630e1a04cc2f9826100c1018e119826480c3076c07684b5040608141218b08803b005400d801300220ca400e802f04c201840408379020a0d0a030c0b3019a0bbc088401d801a02cc0a681b50fa603341948219039a0eb402d860d0c26185c2c682510bae0074099870d046607dc0bd81830156072c0168061115617cc03187a9042a2aca031c3350526018a030c13101ba025410a401d81662252008c00d0026006c00a846303620044066801d00c2028c4a38127017e04cc38680830d161bc43b4842f007625b41b08231015e1eaa041c1b108c6247c30c86150b3e16b432186770dba050c13a823114ca0742030c1b108c6073409f812b043203ac40b86190c2605642cf85dd00ba1bdc118825c803b0044066800d0036004c00a832911d2018404d81cd003a1cd43b4401d902e1b7453281a08023003400981b1002a118c00d81d7003a020c00887d30d1203fc10c88c68023028c0eb8011128e02fc099870d0d82075c231891f119a185408a85ad0c8619da05fc189018a0752041c01d0146004c00a8463001a006c01781330e1a08cc03087d302e2185446e85ad0262190c0dd876680c3028c1308082805f0b9c44a401d801a004c0d8801508c6006c0e68001003a1a2c344821901d6205c30c81590b3e161c02e8271119608c43868b1100c1007600a81cd001a004c0d8801b06520074099870d005e1f4c1d6881711561d9c098802d01ba132410a402f8136005447481d70e6a1da453282a906de206a00ec013001a0ca404d8015039a06c4231801b0e6a26943868233015a1f4c1d68147115621dc06f8131005e0072056c8e91669026e10489a50a01022e1da821b09e501d63f884ce80df026c077406b8416083c3e64045808a008a032c33100de1264032406183b6071c099820080b3005421680068037091c09b801b00d6023c06580c500b20184378826101e2030c03a80f703b6088405f84b503a2022c067807d040d01d6078826100ea028c072813301ae0d1c1448b61053a12e408582d901ea0bb2030c08f0036032c0f68015015a086c09c801303320182089c94b04ca08c40e8406188d6018400340ad8196006c035808f00ea004c05180ad02260664003411383da00540d8810f0b2e1bdc25c823103a2252a087c219145d03c6029889c81cb01d405183428197032c02c866d02ca006a02cc4bd003704dc00d82450199006e00980cb00d6023c00a81d7048a1a243e980ff08d6086407289d7119a06c43868059027220ec1cf801a81cb09140884059826601d405185f304c20162065c06b063202841308343068a18941a980ca81a312ec0e040a588c60ac2035c08f039a000400a8013014a01ac06880d902b203940c7833901e20d5444640f1800201a2072c08f014a073406884bb025d034600082450d11029605280d1067a063c2b2834b002e079206cc21908d610c43f240a581a20cf40c78565014a17ca068c0d103c2252a04ec2a509720272068c0d1014a000a068c0a50289030e0b181728183003425d84bd032d02760b38066804308dc010406b830a1a2a006c00d0e51013e2cc861301b22bac0d781b6803f08940e84015802a1c8c00f87bf097a1ba40278225003e08443df404f803e12dc3df401f8026007c3e080150e46013c104822900d603cc34182f9038624e43de8889128e1d82035c01f0f82005439182290412070c00989390f2a24540798682809f171c0e18b390d06004c00f87c11272072441581d50f2a049404d401f802a14a439140158026007c3df81c30f7a06c40128015042e013c03586830272045413c85970ffe070c3de820b048a02f43e0406b8026007c3df8025002a0294105813d03861ef43e083b5017a185c2eb88f911d21d82027c01f002a004c02787a3002e1efc0e187bd004a085c341820b048a1f0449c88890139013e00f87bf0026070c3de81b1004a005410b806b009e1a0c09c82790b2e1ffc12280150026007c3df81c30f7a0094061404f803e1efc0e187bd004a005400980a5009e165c3ff80c280d7007c3df81c30f7a009400a80130182165c3ff806b01860292035c01f0f7e070c3de8025002a004c12f806b00ba0984029834f05e2030e05e820b0f81030600f87bf0026070c3de81b1002a085c0278683027209d411880af898a0742027c01f0f7e004c0e187bd0362005410b80a5027a09d4118812d104d007e089801f04be0784035401f822e))) (q (ReplayFast.packedGroup 6 0x7c00d80170032087405e86170bae007401484bd0cda222436e4029897612f433686e50dc6026431a401d824a01a200cc01f05d5005e00880010012007c00a800b000a006c001800700b2118c0a4821d076a12ec00e801700e602841308070802f00a400c879106da00b40f9801701b900a605080850f21007640b83d9097a00744a5401983e606ec0a581b9017100460008009003e002c25e80e880170014004800100360054001800708c600a400881ff019a1f4c344821d017a222430b87670bae24543cd863507aa002c088401180520054001800708c600040028009003607fc3a5865d019a1f4c10e83b5017a184c30a85dd0b5a00ac3cd80a104c2006408d8767027600441b183170122034c0d587a9141e03e4454402b80360054004881700561d9a014c00103fe008e114819e804304843714019805a07cc42781bb002f1bec0ca80b8801312e40028001003600540018007001207fc3e985df0179002611481ff0fa6277c38681db04560b4a002c20d0001000e1098001811e0024009801b002a00040028003085a238c00b8677032205443454017836210b4231813d002e07a40f086dd0c86218c2fb81cd0bae028447c826112960e7c02a4017836210b410b887c8007001400d8001099600240098217027a005400380170006006421884b903f20694010845508da11ac22e86610e9e031c267887d0c0e18140d381a9035e167c2eb84a715da0c441fb80e1023a0572010c4cb012a12e42188217027a133c30385fd0c0a180c2cf88650ffe175c0488aed04fe022c118866103a2039c37881db00460f541f983a501f200da00cc769019219da00bc001002a004c10784b90032008400b4019838a06f415780c3046e054a00bc0150026002410b8001000a083c2658019039a02841308017167a0404218806d0a19005e00b843100e90066004801b075e0cc400a801300020014107810701b2005e25e8066800b006c0008015099600240098019092e10b4471800503220d5a002c019092e0004265801b06ae00b400c80010012004c00d8015097207cc00b81cd0142078c1bc8847031a098419286fb00f20b74026807f054e001200bc42d08c60ebc25e84bb13d60a2c00b80da8033006c0008009000e000c00c8029039a12e40d2805300b60a54064817480530cc425e803a80330064000402188d6052200cc02d000e12e40d280288007083c00340018012004c10b801b027a005401080010006118c0d88011003201840e6802f01160ed403d86190c2a167c2d682750c8608c433b811503a2108c02988d0805f06c42318061039a085c09e868b0ed210bc321831712da17e42fb82310b3e175c50d83f7022a0f540e8815b1121006600c810d039900660d8846300320aa40d0836f0092206a00cc1b108c6108c43187690bbe022a008c49702761d9c3e983171215000e05987d308d6022c30985dd0396162420382ad081500060108009003604f400980150022000c23181b1000207344a380cd0d121f4c0f3807a80030cc4000812b0d12017451840038556085c09e8007016605340da81a30206033400187d3018a04a4235808b076a01ec031804f0c32185430b81a9035e1c342ee859f0af2175c0ed8155015208c40208019034a011200cc5a5003203ec07e80df011a0224103854302f2057c2ad4019806600d414b840a8023004400d8497004223a41ab4011805a0084004801b000e02cc22280030032073442780a1005e020403c86fb01ee055c16e811f03b622b416481090022017c0cd81ce8033006c00a8013004202cc3e9846b0012022c30982510c3215e4306858d076a03340da814d027a2b1c01c870d03b600ac0038445005a0044252801905160cd2008c1c70166000c0038445005a05dc0a080110be605ac0258051040e055c03e80d48073085c455823303ee19d404f81a9035e05fc071803f048100860048013042e006c00a802100d600f410580cd0d121d9c0f3803880c30cc40ac8049885e218a01ec01300360024010806b002a082c3448001039a1a2406681e7042e217c2cb8865018a000423184c90ac61ea41af8053124a0d1434f828b06120a9a010c0090026085c00d813d002a01ac0d88021007a073405081d315d203343b3870d0466099a01ec021002601ac0d8801508c6002400d820b092e04ec43187668043004c035801b0012005447480cd112a089c3868021005713240b44021836204f410b8233014a09d200cc2cb00320b12008c8a7028100260048021045a004425c84bd0dae01dc44e402180560044004822d007a03c4010403d839a00040c8402b802200241168329113a008625e897080230024009801b001a08b40358011004200040e680a3017d0086116806f03110046116800d002a00bc44a81cd0e6a02b2004c0130036005400884cb007a001c030804900121a2c0d980c7018a00843b484bd0de2030c25c802a8043050c06284310972133c30385fd0b3e21940108273046204640eb80e70266067407685f48043028c280826100c9002623584bd001200ec25c80a30996069402d808301fe07140de81d101860082041c21902fa050c089403b839a04fc0008164805706f40e8802180560082004c4cb0106028c04d86770dba00ec1ad84b9010e002204dc4cb0862043c2fe84cf012b07b40b280fe8107) (q (ReplayFast.packedGroup 4 0x118c00580f30086185430b85ad0bae000c00b831707e20aa40fa836114aa003c33680b701d1005e00084c1097e0c1c3ae400b802200140008025001a00240038015002e205c00186e30042002c15482ed06b202ec2f2401780020014012800d0012000c36e81c5012e1304124875d097e0aa40fa82ed02ce098c1a880bb04d606b2008c001004a003400282f9000a0004012800d002203cc261800b055207d4294836114aa003c3784011800a009c0088001000e0014012800d002a0c5c00b82a90a52015c3d5836f0d1627cc114823a802f00540038463016a0002008c0050002009409a8009800a00240088017016100460008025001a00142ea8529144d00260028001004a0034008801701e6001c00a8009043a15c43098251008e130c0184017800e005450f8008802300140008025001a0be400080050012009400680f30baa14a43ce868b093e1eaa005c4bf000100260008025001a002417c8010801300040088009097e02c2004c01100020024012800d0baa002c02384c301d1002e0008a75002a001c231800b02450046000802500460032005c6130bba001c52280148013024c0008025001a08a411d8001004a14a40064007800e12dc0004007800e070c002c0cd0007130c000c013002a0014001800708c6002c00880010012) (ReplayFast.packedGroup 0 0x4c00084b7000a0004012800d05f2001c0008011002a0014012800d0012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2226918 : (runProg 6 (evenMask 217) (s2226918,get4 s2226918 0) p2226918).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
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
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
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
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h58 h59 h64 h82 h84 h90 h92 h122 h128
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u81 := (R u90 (R u84 (R u82 Z892 82) 84) 90)
  have u86 := (R u90 (R u84 (R u82 Z901 82) 84) 90)
  have u66 := (R u90 (R u84 (R u82 Z904 82) 84) 90)
  have u114 := (R u90 (R u84 (R u82 Z905 82) 84) 90)
  have u20 := (R u84 Z970 84)
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2226918 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1495,(R u121 Z2525 121),Z3861⟩,⟨(R u65 Z428 65),(R u37 (R u1 Z1672 1) 37),Z2831,Z3953⟩,⟨Z686,(R u37 (R u7 Z1962 7) 37),Z3231,Z4056⟩,⟨Z1030,Z2268,Z3506,Z4124⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u90 Z1527 90),Z2647,Z3885⟩,⟨(R u90 Z482 90),Z1791,(R Z2885 u64 64),Z3971⟩,⟨(R u71 Z736 71),Z2056,(R u128 Z3299 128),Z4072⟩,⟨(R u71 Z1172 71),Z2330,Z3620,Z4140⟩⟩,⟨⟨(R u7 Z315 7),Z1562,Z2690,Z3916⟩,⟨Z541,Z1859,(R u59 (R u57 Z3011 57) 59),(R Z4007 u86 86)⟩,⟨Z776,(R Z2164 u122 122),Z3319,(R Z4092 u114 114)⟩,⟨(R u84 Z1227 84),Z2365,Z3713,(R Z4156 u114 114)⟩⟩,⟨⟨(R u7 Z341 7),Z1607,Z2764,Z3935⟩,⟨Z602,(R u101 Z1898 101),(R u121 Z3144 121),Z4040⟩,⟨(R Z942 u20 20),Z2252,Z3386,(R Z4108 u114 114)⟩,⟨(R (R Z1391 u92 92) u123 123),Z2407,Z3782,(R (R Z1391 u92 92) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1500,(R (R (R Z2565 u18 18) u49 49) u58 58),Z3866⟩,⟨Z441,(R u101 (R u65 Z1704 65) 101),Z2837,Z3957⟩,⟨Z699,(R u101 (R u71 Z1988 71) 101),(R u128 Z3245 128),Z4060⟩,⟨Z1091,Z2274,Z3545,Z4128⟩⟩,⟨⟨(R u84 Z184 84),(R u90 Z1538 90),Z2652,Z3898⟩,⟨Z499,Z1817,(R u121 Z2939 121),Z3975⟩,⟨(R u71 Z746 71),(R u121 Z2102 121),(R u128 Z3303 128),Z4076⟩,⟨Z1184,Z2339,Z3651,Z4144⟩⟩,⟨⟨(R u71 Z320 71),Z1584,(R (R Z2722 u49 49) u61 61),Z3923⟩,⟨(R Z568 u44 44),Z1869,(R u59 (R u57 Z3015 57) 59),(R (R Z4011 u86 86) u114 114)⟩,⟨Z788,(R Z2169 u122 122),Z3331,Z4096⟩,⟨(R u121 (R u90 Z1271 90) 121),Z2372,Z3741,Z4160⟩⟩,⟨⟨(R u71 Z365 71),Z1614,Z2770,Z3939⟩,⟨Z626,Z1905,Z3158,(R Z4044 u114 114)⟩,⟨Z961,Z2256,Z3433,Z4112⟩,⟨Z1401,Z2420,Z3820,Z1401⟩⟩⟩,⟨⟨⟨Z88,Z1508,Z2630,Z3875⟩,⟨Z455,Z1726,Z2855,Z3963⟩,⟨(R u7 Z713 7),Z2011,(R u128 Z3291 128),Z4064⟩,⟨(R Z1101 u18 18),(R (R Z2299 u41 41) u61 61),Z3610,Z4132⟩⟩,⟨⟨Z261,Z1553,Z2661,Z3906⟩,⟨Z523,(R Z1839 u44 44),(R u121 Z2943 121),Z3979⟩,⟨Z758,Z2117,(R u128 Z3307 128),Z4083⟩,⟨Z1197,Z2343,Z3663,Z4148⟩⟩,⟨⟨(R u71 Z330 71),Z1591,(R u101 Z2742 101),(R Z3927 u114 114)⟩,⟨Z579,(R u37 Z1880 37),(R u128 Z3095 128),(R Z4015 u86 86)⟩,⟨Z799,Z2205,Z3351,Z4100⟩,⟨(R u90 (R u82 Z1319 82) 90),Z2377,Z3759,Z4164⟩⟩,⟨⟨Z386,(R Z1628 u64 64),(R (R Z2804 u86 86) u114 114),Z3945⟩,⟨(R Z647 u69 69),(R u37 Z1912 37),(R (R Z3183 u58 58) u61 61),Z4048⟩,⟨(R u84 (R u82 Z1000 82) 84),Z2260,Z3439,Z4116⟩,⟨(R (R Z1418 u20 20) u26 26),(R (R Z2456 u44 44) u64 64),Z3828,(R (R Z1418 u20 20) u26 26)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1515,(R Z2642 u123 123),Z3879⟩,⟨Z470,Z1735,(R Z2880 u64 64),Z3967⟩,⟨(R u7 Z722 7),Z2029,(R u128 Z3295 128),Z4068⟩,⟨(R u71 Z1163 71),(R u101 Z2317 101),Z3616,Z4136⟩⟩,⟨⟨(R Z270 u5 5),Z1557,(R u84 Z2680 84),Z3910⟩,⟨Z531,Z1853,(R u59 (R u57 Z3001 57) 59),(R Z4003 u86 86)⟩,⟨Z770,(R (R (R Z2141 u41 41) u44 44) u58 58),(R u128 Z3311 128),Z4088⟩,⟨(R u84 Z1213 84),Z2348,Z3689,Z4152⟩⟩,⟨⟨Z334,Z1598,Z2755,Z3931⟩,⟨(R Z596 u92 92),(R u101 Z1891 101),(R u121 Z3137 121),Z4036⟩,⟨Z809,(R Z2221 u123 123),Z3373,Z4104⟩,⟨Z1384,Z2385,Z3763,Z1384⟩⟩,⟨⟨(R u65 Z418 65),(R Z1632 u64 64),Z2810,Z3949⟩,⟨Z675,(R u101 Z1936 101),(R u128 Z3200 128),Z4052⟩,⟨Z1023,Z2264,Z3458,(R Z4120 u114 114)⟩,⟨(R (R Z1470 u25 25) u61 61),(R (R Z2461 u44 44) u64 64),Z3832,(R (R Z1470 u25 25) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1496,(R (R Z2537 u81 81) u114 114),Z3862⟩,⟨(R u65 Z431 65),(R u101 (R u65 Z1692 65) 101),Z2832,(R Z3954 u114 114)⟩,⟨Z688,(R u37 (R u7 Z1971 7) 37),(R (R Z3235 u61 61) u64 64),Z4057⟩,⟨Z1032,Z2269,Z3528,Z4125⟩⟩,⟨⟨Z141,Z1530,Z2648,Z3895⟩,⟨(R u90 Z485 90),Z1799,(R u128 Z2894 128),Z3972⟩,⟨(R u71 Z739 71),(R u121 Z2093 121),(R u128 Z3300 128),(R Z4073 u114 114)⟩,⟨(R u71 Z1174 71),Z2332,Z3633,(R Z4141 u114 114)⟩⟩,⟨⟨(R u7 Z316 7),Z1579,(R u84 Z2691 84),Z3919⟩,⟨Z545,Z1866,(R u59 (R u57 Z3012 57) 59),(R Z4008 u86 86)⟩,⟨Z777,(R Z2166 u122 122),Z3321,Z4093⟩,⟨(R Z1232 u86 86),Z2366,Z3715,(R Z4157 u114 114)⟩⟩,⟨⟨(R u7 Z344 7),Z1608,Z2766,Z3936⟩,⟨Z605,(R u101 Z1899 101),(R u121 Z3149 121),Z4041⟩,⟨(R u84 Z948 84),Z2253,Z3390,Z4109⟩,⟨(R (R Z1392 u92 92) u123 123),Z2408,Z3783,(R (R Z1392 u92 92) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1502,(R (R (R Z2566 u18 18) u49 49) u58 58),Z3868⟩,⟨Z444,Z1712,Z2839,Z3958⟩,⟨Z700,(R u101 (R u71 Z1997 71) 101),(R u128 Z3246 128),Z4061⟩,⟨Z1092,Z2275,Z3582,Z4129⟩⟩,⟨⟨(R u84 Z186 84),(R u90 Z1539 90),Z2653,(R Z3901 u86 86)⟩,⟨Z503,Z1818,(R u121 Z2940 121),Z3976⟩,⟨(R u71 Z748 71),(R u121 Z2106 121),(R u128 Z3304 128),Z4077⟩,⟨Z1186,Z2340,Z3654,Z4145⟩⟩,⟨⟨(R u71 Z321 71),Z1585,(R u101 Z2732 101),Z3924⟩,⟨(R Z569 u44 44),Z1870,Z3052,(R Z4012 u86 86)⟩,⟨Z790,Z2170,Z3333,Z4097⟩,⟨(R u121 Z1274 121),Z2373,Z3753,Z4161⟩⟩,⟨⟨(R u71 Z366 71),Z1617,Z2771,(R Z3941 u86 86)⟩,⟨Z628,(R u37 Z1906 37),(R (R (R Z3179 u58 58) u61 61) u64 64),Z4045⟩,⟨(R Z969 u81 81),Z2257,Z3434,Z4113⟩,⟨Z1404,Z2430,Z3823,Z1404⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1509,Z2632,Z3876⟩,⟨Z458,Z1729,Z2856,Z3964⟩,⟨(R u7 Z716 7),Z2022,(R u128 Z3292 128),Z4065⟩,⟨(R Z1102 u18 18),(R u101 Z2304 101),Z3613,Z4133⟩⟩,⟨⟨Z264,Z1554,Z2664,Z3907⟩,⟨Z525,(R Z1844 u44 44),(R u121 Z2944 121),(R Z4000 u86 86)⟩,⟨Z764,Z2135,(R u128 Z3308 128),Z4084⟩,⟨Z1198,Z2344,Z3665,Z4149⟩⟩,⟨⟨(R u71 Z331 71),Z1592,(R u101 Z2745 101),(R Z3928 u114 114)⟩,⟨Z583,(R u37 (R Z1888 u5 5) 37),(R (R (R Z3102 u92 92) u122 122) u123 123),(R Z4016 u86 86)⟩,⟨Z801,(R Z2217 u123 123),Z3352,Z4101⟩,⟨(R u90 (R u82 Z1331 82) 90),Z2379,Z3760,Z4165⟩⟩,⟨⟨Z387,(R Z1629 u64 64),Z2806,Z3946⟩,⟨(R Z649 u69 69),Z1931,(R (R Z3184 u58 58) u64 64),Z4049⟩,⟨(R u84 Z1006 84),Z2261,Z3443,Z4117⟩,⟨Z1447,(R (R Z2458 u44 44) u64 64),Z3829,Z1447⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z1516,(R Z2644 u123 123),Z3880⟩,⟨(R u90 Z472 90),Z1749,(R Z2881 u64 64),Z3968⟩,⟨(R u7 Z723 7),Z2031,(R u128 Z3296 128),Z4069⟩,⟨(R u71 Z1167 71),(R u101 Z2320 101),Z3617,Z4137⟩⟩,⟨⟨Z288,Z1558,Z2681,Z3912⟩,⟨Z535,Z1854,(R u59 (R u57 Z3002 57) 59),(R Z4004 u86 86)⟩,⟨Z771,(R (R Z2143 u44 44) u58 58),(R u128 Z3314 128),Z4089⟩,⟨(R u84 Z1215 84),Z2356,Z3708,(R Z4153 u114 114)⟩⟩,⟨⟨(R u7 Z335 7),Z1600,Z2757,Z3932⟩,⟨(R Z597 u92 92),(R u101 Z1892 101),(R u121 Z3138 121),Z4037⟩,⟨(R (R (R Z833 u18 18) u25 25) u49 49),(R Z2222 u123 123),Z3382,Z4105⟩,⟨(R Z1388 u92 92),Z2388,Z3776,(R Z1388 u92 92)⟩⟩,⟨⟨(R u65 Z422 65),(R u128 Z1636 128),Z2811,Z3950⟩,⟨Z676,(R u101 Z1937 101),(R Z3209 u122 122),Z4053⟩,⟨Z1025,Z2265,Z3477,(R Z4121 u114 114)⟩,⟨(R (R Z1472 u25 25) u61 61),(R u128 Z2464 128),Z3854,(R (R Z1472 u25 25) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z1498,(R (R Z2562 u49 49) u58 58),Z3863⟩,⟨Z436,(R u101 (R u65 Z1698 65) 101),Z2833,Z3955⟩,⟨Z694,(R u37 (R u7 Z1973 7) 37),(R u128 Z3240 128),Z4058⟩,⟨(R (R (R Z1072 u69 69) u81 81) u86 86),Z2271,Z3531,Z4126⟩⟩,⟨⟨Z159,(R u90 Z1532 90),Z2649,Z3896⟩,⟨(R Z488 u66 66),Z1813,(R u128 Z2905 128),Z3973⟩,⟨(R u71 Z742 71),(R u121 Z2096 121),(R u128 Z3301 128),Z4074⟩,⟨(R u71 Z1175 71),Z2333,Z3635,Z4142⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1580,(R u84 Z2692 84),Z3920⟩,⟨Z546,Z1867,(R u59 (R u57 Z3013 57) 59),(R Z4009 u86 86)⟩,⟨Z778,(R Z2167 u122 122),Z3322,Z4094⟩,⟨(R u121 (R u90 Z1265 90) 121),Z2367,Z3716,Z4158⟩⟩,⟨⟨(R u71 Z362 71),Z1609,Z2767,Z3937⟩,⟨Z609,(R u101 Z1901 101),(R u121 Z3150 121),Z4042⟩,⟨(R u84 Z950 84),Z2254,Z3427,Z4110⟩,⟨(R Z1393 u123 123),Z2414,Z3801,(R Z1393 u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1503,(R (R Z2567 u18 18) u58 58),Z3873⟩,⟨Z451,Z1723,Z2843,Z3959⟩,⟨Z701,(R u101 (R u71 Z1999 71) 101),(R u128 Z3247 128),Z4062⟩,⟨(R Z1097 u18 18),(R u37 Z2278 37),Z3589,Z4130⟩⟩,⟨⟨(R u84 Z187 84),(R u90 Z1545 90),Z2658,(R Z3902 u86 86)⟩,⟨Z519,Z1830,(R u121 Z2941 121),Z3977⟩,⟨(R u71 Z749 71),(R u121 Z2109 121),(R u128 Z3305 128),Z4078⟩,⟨Z1191,Z2341,Z3656,Z4146⟩⟩,⟨⟨(R u71 Z327 71),Z1586,(R u101 Z2738 101),Z3925⟩,⟨(R Z571 u44 44),(R u37 Z1873 37),(R u59 Z3061 59),(R Z4013 u86 86)⟩,⟨Z791,(R (R Z2192 u41 41) u44 44),Z3337,Z4098⟩,⟨(R u121 Z1277 121),Z2374,Z3754,Z4162⟩⟩,⟨⟨(R u71 Z368 71),Z1623,Z2772,Z3943⟩,⟨Z631,(R u37 Z1909 37),(R (R (R Z3180 u58 58) u61 61) u64 64),Z4046⟩,⟨(R u84 (R u82 Z997 82) 84),Z2258,Z3436,Z4114⟩,⟨Z1413,Z2432,Z3825,Z1413⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1510,Z2636,Z3877⟩,⟨Z467,Z1732,Z2858,Z3965⟩,⟨(R u7 Z719 7),Z2025,(R u128 Z3293 128),Z4066⟩,⟨(R u7 Z1137 7),(R u101 Z2307 101),Z3614,(R Z4134 u114 114)⟩⟩,⟨⟨Z267,Z1555,Z2678,Z3908⟩,⟨Z526,Z1846,(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z4001 u86 86)⟩,⟨Z765,(R (R (R Z2138 u41 41) u44 44) u58 58),(R u128 Z3309 128),Z4086⟩,⟨Z1202,Z2345,Z3670,Z4150⟩⟩,⟨⟨(R u71 Z332 71),Z1594,Z2753,Z3929⟩,⟨(R Z593 u92 92),(R u101 Z1889 101),(R u121 Z3132 121),Z4034⟩,⟨Z802,(R Z2219 u123 123),Z3353,Z4102⟩,⟨(R (R (R u90 Z1337 90) u92 92) u122 122),Z2382,Z3761,Z4166⟩⟩,⟨⟨(R u1 Z398 1),(R Z1630 u64 64),Z2807,Z3947⟩,⟨(R Z651 u69 69),(R u101 Z1932 101),(R u128 Z3188 128),Z4050⟩,⟨(R u84 (R u82 Z1009 82) 84),Z2262,Z3452,Z4118⟩,⟨Z1461,(R Z2459 u64 64),Z3830,Z1461⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z1520,(R Z2645 u123 123),Z3881⟩,⟨(R u90 Z476 90),(R (R Z1761 u66 66) u114 114),(R Z2883 u64 64),Z3969⟩,⟨(R u7 Z725 7),Z2034,(R u128 Z3297 128),Z4070⟩,⟨(R u71 Z1169 71),Z2325,Z3618,Z4138⟩⟩,⟨⟨(R u7 Z304 7),Z1559,(R u84 Z2682 84),Z3913⟩,⟨Z538,Z1855,(R u59 (R u57 Z3003 57) 59),(R Z4005 u86 86)⟩,⟨Z774,Z2154,(R u128 Z3316 128),Z4090⟩,⟨(R u84 Z1225 84),Z2361,Z3710,(R Z4154 u114 114)⟩⟩,⟨⟨(R u7 Z338 7),Z1603,Z2760,Z3933⟩,⟨(R Z598 u92 92),(R u101 Z1895 101),(R u121 Z3142 121),Z4038⟩,⟨Z917,Z2250,Z3384,Z4106⟩,⟨(R (R Z1389 u92 92) u123 123),Z2389,Z3778,(R (R Z1389 u92 92) u123 123)⟩⟩,⟨⟨(R u65 Z424 65),Z1659,Z2813,Z3951⟩,⟨Z678,(R u101 Z1938 101),Z3211,Z4054⟩,⟨Z1027,Z2266,Z3481,Z4122⟩,⟨Z1477,(R u128 Z2471 128),Z3859,Z1477⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),Z1499,(R (R (R Z2563 u18 18) u49 49) u58 58),Z3864⟩,⟨Z440,(R u101 (R u65 Z1703 65) 101),Z2834,Z3956⟩,⟨Z698,(R u37 (R u7 Z1974 7) 37),(R u128 Z3241 128),(R Z4059 u114 114)⟩,⟨Z1079,Z2272,Z3534,Z4127⟩⟩,⟨⟨(R Z164 u20 20),(R u90 Z1533 90),Z2650,Z3897⟩,⟨Z493,Z1814,Z2908,(R Z3974 u114 114)⟩,⟨(R u71 Z745 71),(R u121 Z2100 121),(R u128 Z3302 128),Z4075⟩,⟨Z1182,Z2335,Z3645,Z4143⟩⟩,⟨⟨(R u71 Z319 71),Z1583,(R u84 Z2693 84),Z3922⟩,⟨Z558,Z1868,(R u59 (R u57 Z3014 57) 59),(R Z4010 u86 86)⟩,⟨Z785,(R Z2168 u122 122),Z3328,Z4095⟩,⟨(R u121 (R u90 Z1268 90) 121),Z2368,Z3739,Z4159⟩⟩,⟨⟨(R u71 Z363 71),Z1612,Z2768,Z3938⟩,⟨(R Z625 u5 5),(R u101 (R Z1904 u69 69) 101),Z3155,Z4043⟩,⟨(R u84 Z952 84),Z2255,Z3430,Z4111⟩,⟨Z1400,Z2415,Z3806,Z1400⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1504,Z2594,Z3874⟩,⟨Z453,Z1724,Z2850,(R Z3961 u86 86)⟩,⟨Z703,(R u101 (R u71 Z2000 71) 101),(R Z3263 u123 123),Z4063⟩,⟨(R Z1098 u18 18),(R u37 Z2291 37),Z3599,Z4131⟩⟩,⟨⟨Z247,(R Z1550 u86 86),Z2659,Z3905⟩,⟨Z522,Z1834,(R u121 Z2942 121),Z3978⟩,⟨(R u71 Z751 71),Z2112,(R u128 Z3306 128),Z4080⟩,⟨Z1196,Z2342,Z3661,(R Z4147 u114 114)⟩⟩,⟨⟨(R u71 Z328 71),Z1590,(R u101 Z2740 101),Z3926⟩,⟨(R Z572 u44 44),(R u37 Z1879 37),(R (R (R Z3078 u44 44) u58 58) u64 64),(R Z4014 u86 86)⟩,⟨Z795,Z2200,Z3339,Z4099⟩,⟨(R u121 Z1280 121),Z2375,Z3757,Z4163⟩⟩,⟨⟨(R u71 Z370 71),Z1627,Z2773,Z3944⟩,⟨Z635,(R u37 Z1910 37),(R (R (R Z3181 u58 58) u61 61) u64 64),Z4047⟩,⟨(R u84 (R u82 Z999 82) 84),Z2259,Z3437,Z4115⟩,⟨(R (R Z1416 u20 20) u26 26),Z2435,Z3827,(R (R Z1416 u20 20) u26 26)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1514,(R Z2641 u123 123),Z3878⟩,⟨(R u90 Z469 90),Z1734,Z2859,Z3966⟩,⟨(R u7 Z720 7),Z2028,(R u128 Z3294 128),Z4067⟩,⟨(R u7 Z1143 7),(R u101 Z2316 101),Z3615,Z4135⟩⟩,⟨⟨(R Z269 u5 5),Z1556,Z2679,Z3909⟩,⟨Z529,Z1852,(R u59 (R u57 Z3000 57) 59),(R Z4002 u86 86)⟩,⟨Z768,(R (R (R Z2140 u41 41) u44 44) u58 58),(R u128 Z3310 128),Z4087⟩,⟨(R Z1205 u20 20),Z2346,Z3675,Z4151⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1597,Z2754,Z3930⟩,⟨(R Z595 u92 92),(R u101 Z1890 101),(R u121 Z3136 121),Z4035⟩,⟨Z808,(R Z2220 u123 123),Z3372,Z4103⟩,⟨Z1341,Z2383,Z3762,Z4167⟩⟩,⟨⟨(R u65 Z415 65),(R Z1631 u64 64),Z2808,Z3948⟩,⟨Z652,(R u101 Z1933 101),(R u128 Z3199 128),Z4051⟩,⟨(R (R u84 Z1021 84) u92 92),Z2263,Z3454,Z4119⟩,⟨(R (R Z1469 u25 25) u61 61),(R (R Z2460 u44 44) u64 64),Z3831,(R (R Z1469 u25 25) u61 61)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z1525 u26 26),(R Z2646 u123 123),Z3882⟩,⟨(R u90 Z478 90),Z1765,(R Z2884 u64 64),Z3970⟩,⟨(R u71 Z733 71),Z2050,(R u128 Z3298 128),Z4071⟩,⟨(R u71 Z1171 71),Z2329,Z3619,Z4139⟩⟩,⟨⟨(R u7 Z306 7),Z1560,(R u84 Z2683 84),Z3914⟩,⟨Z540,Z1858,(R u59 (R u57 Z3010 57) 59),(R Z4006 u86 86)⟩,⟨Z775,Z2161,Z3318,(R Z4091 u114 114)⟩,⟨(R u84 Z1226 84),Z2362,Z3712,(R Z4155 u114 114)⟩⟩,⟨⟨(R u7 Z340 7),Z1606,Z2762,Z3934⟩,⟨Z599,(R u101 Z1896 101),(R u121 Z3143 121),Z4039⟩,⟨Z932,Z2251,Z3385,Z4107⟩,⟨(R (R Z1390 u92 92) u123 123),Z2392,Z3780,(R (R Z1390 u92 92) u123 123)⟩⟩,⟨⟨(R u65 Z427 65),(R u37 (R u1 Z1666 1) 37),Z2815,Z3952⟩,⟨Z681,(R u101 Z1939 101),(R u59 Z3230 59),Z4055⟩,⟨Z1028,Z2267,Z3483,Z4123⟩,⟨Z1494,(R u128 Z2477 128),Z3860,Z1494⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2226918 ok2226918)
