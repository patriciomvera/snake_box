import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2264376 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 90673421238059478307602444) (lf 103367511405016791359471638) (lf 3309887)) (node (lf 1433759) (lf 3959873587) (lf 1013431976714698912) (lf 11543085063)) (node (lf 10404368998033204142098) (lf 35738356244535) (lf 1957999) (lf 123156577386536)) (node (lf 93469629776035) (lf 15638077577) (lf 17114710238) (lf 1597524))) (node (node (lf 2483200005) (lf 3288719399) (lf 123709622509721) (lf 3375445)) (node (lf 7674638256168252833928) (lf 105015642742935) (lf 1892455) (lf 1106020)) (node (lf 121508719730837) (lf 140200686117039) (lf 9372026984762097385646) (lf 12214255668)) (node (lf 94569275629700) (lf 6241755205) (lf 3293443) (lf 15033172047))) (node (node (lf 1122439) (lf 8781505959783715651750) (lf 6241869909) (lf 3457381)) (node (lf 85772108734610) (lf 35737953443865) (lf 62129454243881) (lf 13892780056)) (node (lf 12819095707) (lf 96716463925156082222497824) (lf 974899) (lf 12214362166)) (node (lf 6715398561535624495238) (lf 1712335) (lf 3244303) (lf 131955757547606))) (node (node (lf 42334217805837) (lf 106114751766697) (lf 140202833862871) (lf 3539315)) (node (lf 7895918115861830975622) (lf 4094124077) (lf 130857723322538) (lf 123155772080156)) (node (lf 123705863954585) (lf 55531042021381) (lf 1007723) (lf 123157785346106)) (node (lf 128104984289447) (lf 6107603027) (lf 3440941) (lf 128104984289447)))) (node (node (node (lf 1597573) (lf 103915460059301) (lf 119311441649815) (lf 3178821)) (node (lf 1140957193) (lf 11363464596172608782372) (lf 7181475939) (lf 12214919222)) (node (lf 120409073885339) (lf 34638576148527) (lf 110621361574202983892762670) (lf 139649252048936)) (node (lf 29140078370853) (lf 1044953874094915720) (lf 1040497) (lf 15033983072))) (node (node (lf 11074084997) (lf 4228243499) (lf 1843417) (lf 3539285)) (node (lf 1220629) (lf 12282282134) (lf 108203214782563297027211302) (lf 17046683655)) (node (lf 8117414157133615939724) (lf 140200551866551) (lf 111225344864161882050265136) (lf 1597492)) (node (lf 30239724216359) (lf 14832771277) (lf 3457285) (lf 16107044943))) (node (node (lf 1122313) (lf 26941055115281) (lf 53332555767837) (lf 3408231)) (node (lf 1237015) (lf 855787295844155546) (lf 132506789404841) (lf 10201366552)) (node (lf 14966841503) (lf 106115624304800) (lf 811091) (lf 12214501430)) (node (lf 22542605918217) (lf 12396644407632502292496) (lf 3375385) (lf 131956428636256))) (node (node (lf 95118293082253) (lf 132504104607917) (lf 8265145767599913156766) (lf 3219847)) (node (lf 84628054252196339615170568) (lf 4362575925) (lf 59930565189677) (lf 139648446742556)) (node (lf 123705863938201) (lf 1630279) (lf 8523833435) (lf 139650460008506)) (node (lf 8560081976655523119240) (lf 51132995625029) (lf 3391797) (lf 8560081976655523119240)))) (node (node (node (lf 1597587) (lf 103915460010125) (lf 999917878962077846) (lf 3227975)) (node (lf 10805715085) (lf 11363464596172608667668) (lf 59930162520133) (lf 12886007872)) (node (lf 85837127663781805736280084) (lf 96114251522628260181950494) (lf 132507192058031) (lf 105564659515436)) (node (lf 55528088969221) (lf 1695949) (lf 8523620417) (lf 15436636262))) (node (node (lf 11074183301) (lf 12819243183) (lf 6376104027) (lf 3539287)) (node (lf 29138736029701) (lf 31339772813353) (lf 130857454854342) (lf 94568200896536)) (node (lf 4228112407) (lf 140200551833759) (lf 1085498367919587536) (lf 14362001460)) (node (lf 100616656707747) (lf 15906611405) (lf 3383707) (lf 15033172052))) (node (node (lf 9740061023700435124228) (lf 62125695639569) (lf 6241820701) (lf 3285391)) (node (lf 47832447000599) (lf 103366643761306) (lf 1974505) (lf 92369446043676)) (node (lf 35736342732825) (lf 565315) (lf 8523800679) (lf 126456051843126)) (node (lf 57727112224777) (lf 132506252353741) (lf 3277083) (lf 17046683748))) (node (node (lf 918828891648401540) (lf 132503030800529) (lf 6510338141) (lf 3441021)) (node (lf 88520954929289) (lf 4094074925) (lf 7584194605) (lf 102265856147496)) (node (lf 106113677861009) (lf 8486466157489704943750) (lf 1007709) (lf 12885590080)) (node (lf 1400875) (lf 51132995510293) (lf 3522869) (lf 1400875)))) (node (node (node (lf 872488965) (lf 8707655931444491223180) (lf 48934106603545) (lf 3244363)) (node (lf 14026940553) (lf 93696104730989123407855654) (lf 13134568226422340206628) (lf 14362402902)) (node (lf 86322065875085) (lf 140200686117051) (lf 140203773452463) (lf 11543543852)) (node (lf 95119098552453) (lf 1925339) (lf 3187075) (lf 17047249022))) (node (node (lf 73735) (lf 16040452267) (lf 122060556427418) (lf 3514795)) (node (lf 46732801187861) (lf 31339772715033) (lf 130857387475110) (lf 105563317338136)) (node (lf 10805829783) (lf 35738356260897) (lf 1085497268139327664) (lf 16107044916)) (node (lf 127005875314855) (lf 663631) (lf 3178765) (lf 17046683732))) (node (node (lf 11342585993) (lf 132503030849709) (lf 121510666272924) (lf 3482023)) (node (lf 100615985504407) (lf 4362575931) (lf 7449976939) (lf 102265050841116)) (node (lf 87046201075363972919820304) (lf 1614019) (lf 7986798647) (lf 12482895930)) (node (lf 89464347826477860678582280) (lf 16174948497) (lf 3375401) (lf 89464347826477860678582280))) (node (node (lf 1302673) (lf 3691421747) (lf 123710025212113) (lf 10200743943)) (node (lf 972861642219094152) (lf 103916399599773) (lf 132507057873069) (lf 11274936360)) (node (lf 8264866511433774596240) (lf 14564253833) (lf 1711434935858593852) (lf 126456722931776)) (node (lf 1053937981860438178) (lf 12544200349672429617172) (lf 3506487) (lf 1053937981860438178))))) (node (node (node (node (lf 1106053) (lf 97318390292645) (lf 103367511432038939215052822) (lf 3350935)) (node (lf 1695903) (lf 3691405347) (lf 1013431976446263456) (lf 11543830572)) (node (lf 10404369013426501148690) (lf 35738356244527) (lf 62129856929895) (lf 11275108392)) (node (lf 1351717) (lf 1044953874766020804) (lf 17114710206) (lf 14362001475))) (node (node (lf 4630814725) (lf 4228259887) (lf 1777879) (lf 3391829)) (node (lf 10134659219) (lf 104465886920854) (lf 108203214782563847118798918) (lf 15436144742)) (node (lf 6936696433977169445004) (lf 140200686117023) (lf 9372022478413690945710) (lf 12482723892)) (node (lf 1368103) (lf 7315497029) (lf 3326211) (lf 15034081376))) (node (node (lf 1237127) (lf 1450033) (lf 6241869853) (lf 3506533)) (node (lf 83572884127876) (lf 94905178124558541550665770) (lf 62129454227497) (lf 10201235480)) (node (lf 14966579355) (lf 106115691421873) (lf 1007715) (lf 13087719478)) (node (lf 8486285992611741450374) (lf 1695943) (lf 3260687) (lf 139652339056726))) (node (node (lf 9887797112474236461060) (lf 97318390276241) (lf 140202833862815) (lf 3252619)) (node (lf 7896026205551422750854) (lf 4094124061) (lf 1941613) (lf 10469802012)) (node (lf 123708011454623) (lf 11953868503918561476612) (lf 1007707) (lf 12483067962)) (node (lf 128104984289417) (lf 5704933395) (lf 3457325) (lf 128104984289417)))) (node (node (node (lf 1204359) (lf 130303739125925) (lf 122060287959238) (lf 3227973)) (node (lf 2214731785) (lf 11363464596172608782356) (lf 6778806307) (lf 12482723847)) (node (lf 102815008776339) (lf 34638576148511) (lf 132507192090855) (lf 11543150636)) (node (lf 24741763391493) (lf 1044953874766020744) (lf 1040481) (lf 819267))) (node (node (lf 13221568645) (lf 4228243495) (lf 15101272217) (lf 3359063)) (node (lf 46730922074131) (lf 104465886920854) (lf 131407277777095) (lf 17046757502)) (node (lf 8117414155484147122316) (lf 140200551866543) (lf 132507192107241) (lf 647220)) (node (lf 56628540153895) (lf 15906513101) (lf 3482023) (lf 16107823216))) (node (node (lf 22541666164741) (lf 62125695672361) (lf 6510321741) (lf 3457383)) (node (lf 30238247673875) (lf 104466222637226) (lf 1908967) (lf 126454038577176)) (node (lf 1318945) (lf 869299194305052832) (lf 811059) (lf 117659958689846)) (node (lf 57727112241189) (lf 12396716465226540220432) (lf 3408153) (lf 139653010145376))) (node (node (lf 112711552868493) (lf 132503030833297) (lf 9371954918371161129118) (lf 3375485)) (node (lf 84628054252200188107210760) (lf 4362575917) (lf 7584194661) (lf 94569274638376)) (node (lf 106113677893777) (lf 12027664488512300269574) (lf 8523833403) (lf 12885450816)) (node (lf 1044928033423917192) (lf 51132995624981) (lf 3424565) (lf 1044928033423917192)))) (node (node (node (lf 1597603) (lf 130304812884133) (lf 122060220711062) (lf 3342663)) (node (lf 11879456909) (lf 1499191) (lf 55531981545509) (lf 688135)) (node (lf 88521223397525) (lf 106115691405495) (lf 140203907735727) (lf 11543412780)) (node (lf 55528894341157) (lf 1794253) (lf 925793) (lf 16107044931))) (node (node (lf 13221666949) (lf 16040468655) (lf 14967087323) (lf 3211615)) (node (lf 46730922074117) (lf 31339772813337) (lf 130857454854310) (lf 10200973336)) (node (lf 6375596055) (lf 7084410014100092207262) (lf 1085498367919587504) (lf 15033172020)) (node (lf 127004935774371) (lf 14832738445) (lf 3178761) (lf 819284))) (node (node (lf 10268778629) (lf 91882494582086001678942224) (lf 123709890977949) (lf 3309935)) (node (lf 47832446984211) (lf 104466155389082) (lf 16175145129) (lf 94568469331996)) (node (lf 53328528777241) (lf 581699) (lf 8523800663) (lf 131953610063926)) (node (lf 89462576903014139050622984) (lf 132505178579089) (lf 3326235) (lf 131956831289446))) (node (node (lf 385041) (lf 132504104607889) (lf 53332690051105) (lf 3473789)) (node (lf 119307817394327) (lf 4094074909) (lf 62129722466349) (lf 105564391079976)) (node (lf 123705863905425) (lf 14564335815) (lf 8255283261) (lf 117660629778496)) (node (lf 102816082665643) (lf 12544200349672429731860) (lf 3359031) (lf 102816082665643)))) (node (node (node (lf 1409359877) (lf 8707709976289488486540) (lf 53332287348761) (lf 3342667)) (node (lf 11879587985) (lf 93696104730989123407855638) (lf 13134550210374361710628) (lf 15033171975)) (node (lf 103914386186389) (lf 106115691372719) (lf 9372026984762366017742) (lf 126455380754476)) (node (lf 94569275629730) (lf 1053962173398220994) (lf 3195139) (lf 688207))) (node (node (lf 188423) (lf 12819226791) (lf 1810525) (lf 3375461)) (node (lf 46732801122309) (lf 35737953542185) (lf 1908841) (lf 10201096216)) (node (lf 12819112095) (lf 4362592317) (lf 1007735) (lf 17046683700)) (node (lf 100617059360931) (lf 647239) (lf 3195149) (lf 123159664394326))) (node (node (lf 11342651529) (lf 106114751783081) (lf 1826911) (lf 3359091)) (node (lf 118209782161559) (lf 33539064504365) (lf 7315742763) (lf 105563585773596)) (node (lf 106113677910173) (lf 1630403) (lf 7986667575) (lf 13893058618)) (node (lf 89464347826477860678565896) (lf 132506252353681) (lf 3408169) (lf 89464347826477860678565896))) (node (node (lf 1433745) (lf 3959857203) (lf 123710025179297) (lf 10201653272)) (node (lf 972865490711134344) (lf 106115557073053) (lf 132507057627309) (lf 13892911144)) (node (lf 11208532131) (lf 15637995657) (lf 2089087) (lf 131954281152576)) (node (lf 1053944579064422562) (lf 1761367) (lf 3522871) (lf 1053944579064422562))))) (node (node (node (node (lf 1204357) (lf 97318390292621) (lf 122610110881991) (lf 3440961)) (node (lf 927837191354318982) (lf 3691405331) (lf 1013430876934635680) (lf 1105972)) (node (lf 102815008792731) (lf 35738356211759) (lf 69826572574823) (lf 126455112319016)) (node (lf 55528088969251) (lf 972891882010476680) (lf 17114579134) (lf 14362894422))) (node (node (lf 78582687194285503361908741) (lf 7449485359) (lf 14564384921) (lf 3424597)) (node (lf 10403094675) (lf 12752183462) (lf 108203214782563847118798886) (lf 16107044871)) (node (lf 8117288054694580748428) (lf 105015911309487) (lf 1974385) (lf 12885426228)) (node (lf 30239321546787) (lf 7315628109) (lf 3350935) (lf 819279))) (node (node (lf 1368199) (lf 62125695688745) (lf 53332555767885) (lf 3539301)) (node (lf 85771907383428) (lf 94905178124558541550665754) (lf 16175145191) (lf 117657945423896)) (node (lf 12819095703) (lf 869299194305052832) (lf 1007699) (lf 12214460470)) (node (lf 8486322024707295297670) (lf 1827023) (lf 3293455) (lf 15033204832))) (node (node (lf 9887797121271134814221) (lf 132503030833321) (lf 140202699612375) (lf 3449251)) (node (lf 1253401) (lf 35738221977645) (lf 62129722712165) (lf 126454307012636)) (node (lf 88521223381137) (lf 11953940561512599404548) (lf 1007675) (lf 126456320278586)) (node (lf 792726454291169416) (lf 5839151123) (lf 3178801) (lf 792726454291169416)))) (node (node (node (lf 1335431) (lf 130304812884139) (lf 122060287959190) (lf 3162439)) (node (lf 3288473609) (lf 11363446580124630417428) (lf 7181492323) (lf 12483354682)) (node (lf 981871590655615122) (lf 69823216705591) (lf 140203907735787) (lf 100067101294636)) (node (lf 55528357437477) (lf 1044953874766004360) (lf 1040449) (lf 1597540))) (node (node (lf 10000375941) (lf 7449600047) (lf 15101272217) (lf 3408215)) (node (lf 29139004497941) (lf 104465886920854) (lf 131407277777063) (lf 85772107743256)) (node (lf 8117414157133615890572) (lf 140200551866527) (lf 132507192107217) (lf 1695796)) (node (lf 56628540137507) (lf 14027432077) (lf 3514795) (lf 17047347326))) (node (node (lf 22541666230281) (lf 62126769446957) (lf 6510321693) (lf 3539303)) (node (lf 47830433718291) (lf 104466222637210) (lf 15638257833) (lf 131951596797976)) (node (lf 35736342749209) (lf 106115624206496) (lf 679987) (lf 123157516910646)) (node (lf 57728185999399) (lf 15101206733) (lf 3490073) (lf 15435874404))) (node (node (lf 95118293049477) (lf 106114751733905) (lf 9371950412022486253726) (lf 3391869)) (node (lf 84628054252200188107194376) (lf 4362575901) (lf 62129722662989) (lf 11274715176)) (node (lf 123705863938193) (lf 12027736546106338197510) (lf 8255266875) (lf 13087801408)) (node (lf 1044931881915957384) (lf 46734814781461) (lf 3473717) (lf 1044931881915957384)))) (node (node (node (lf 873787397950718084) (lf 130303739076749) (lf 1777753) (lf 3162443)) (node (lf 10805715081) (lf 34638307581975) (lf 59930162274341) (lf 1106004)) (node (lf 88521223397517) (lf 106115691405487) (lf 140203773485287) (lf 117659287601196)) (node (lf 55528894275589) (lf 1925325) (lf 925761) (lf 16107724912))) (node (node (lf 13221798021) (lf 11745452199) (lf 14832853147) (lf 3318163)) (node (lf 46732801155093) (lf 35737953558569) (lf 127558852591782) (lf 100065759117336)) (node (lf 6375858207) (lf 9371810785588483047582) (lf 1085498367919390896) (lf 819252)) (node (lf 100617059377319) (lf 15906480269) (lf 3211529) (lf 15435874388))) (node (node (lf 92919001391241) (lf 97318524526761) (lf 123709890863261) (lf 3441009)) (node (lf 47832447049751) (lf 1548349) (lf 16175145129) (lf 10469408796)) (node (lf 35736342700049) (lf 680003) (lf 8523800631) (lf 139650191573046)) (node (lf 89464347826477860678582308) (lf 16175079633) (lf 3490077) (lf 139653412798566))) (node (node (lf 9961593105864873607174) (lf 8855234388183685070992) (lf 6510321753) (lf 3539325)) (node (lf 720660063086346376) (lf 106115557187757) (lf 7315693645) (lf 11274838056)) (node (lf 123708011454617) (lf 15638077639) (lf 893021) (lf 123158187999296)) (node (lf 102815948431523) (lf 12544182333624451366932) (lf 3408183) (lf 102815948431523)))) (node (node (node (lf 2483101701) (lf 8707709974640019669132) (lf 53332287332377) (lf 3178833)) (node (lf 14027071633) (lf 93696104703966975552176150) (lf 13134568224772871192612) (lf 15033491552)) (node (lf 121506572230805) (lf 106115691372703) (lf 8855513644349823500462) (lf 131952938975276)) (node (lf 92370051022980) (lf 1679437) (lf 3227907) (lf 1695828))) (node (node (lf 319495) (lf 16040452263) (lf 53332555817045) (lf 3391845)) (node (lf 86321931657363) (lf 35737953542169) (lf 62129454243941) (lf 13087473688)) (node (lf 14966595743) (lf 4362592305) (lf 974947) (lf 102266795671606)) (node (lf 127005875298467) (lf 778319) (lf 3162383) (lf 14362116182))) (node (node (lf 6198790635083801870468) (lf 132503030849705) (lf 105785658228184424664121374) (lf 3391859)) (node (lf 118209782210711) (lf 33539064504349) (lf 16040960235) (lf 10469670940)) (node (lf 123705863954589) (lf 1613893) (lf 1900760) (lf 12482936890)) (node (lf 128104447402149) (lf 8855446076609906966672) (lf 3457321) (lf 128104447402149))) (node (node (lf 1302663) (lf 3557187619) (lf 1013431976714764496) (lf 11274616839)) (node (lf 972865490711117960) (lf 103916332482716) (lf 131957302051020) (lf 11274977320)) (node (lf 11476967587) (lf 15637979273) (lf 8523604031) (lf 139650862661696)) (node (lf 1417261) (lf 103367511432038939215151174) (lf 3359035) (lf 1417261))))) (node (node (node (node (lf 1335429) (lf 130304007577771) (lf 122610110881943) (lf 3547567)) (node (lf 1187857) (lf 3959840803) (lf 6913040483) (lf 12214255623)) (node (lf 102814874558611) (lf 35738356211743) (lf 110621361578709332567638062) (lf 131952670539816)) (node (lf 55528894275619) (lf 1044949476048404616) (lf 140203706269886) (lf 15033172035))) (node (node (lf 10000343173) (lf 3154468903) (lf 14564384921) (lf 3490133)) (node (lf 10403111059) (lf 12752183446) (lf 108203214755541699262988326) (lf 16107233392)) (node (lf 8117414157133615939732) (lf 105015911309471) (lf 7584194609) (lf 548916)) (node (lf 56627600613411) (lf 14027432133) (lf 3449251) (lf 15435874383))) (node (node (lf 1630343) (lf 35737416605737) (lf 6510321749) (lf 3359079)) (node (lf 85772108734596) (lf 105015911211163) (lf 16175145191) (lf 123155503644696)) (node (lf 14966579351) (lf 106115624304816) (lf 1007667) (lf 13893025846)) (node (lf 1384489) (lf 1958095) (lf 3326223) (lf 126458870415456))) (node (node (lf 95117487743109) (lf 106114751766673) (lf 140202699579551) (lf 3187075)) (node (lf 84628054252200188107210772) (lf 35738221977629) (lf 7315742821) (lf 131951865233436)) (node (lf 106113677893785) (lf 112163408068740) (lf 8523833451) (lf 131953878499386)) (node (lf 1044931881915957412) (lf 51133264076883) (lf 3375413) (lf 1044931881915957412)))) (node (node (node (lf 1335443) (lf 130304007577765) (lf 118761685827734) (lf 3211591)) (node (lf 5435957257) (lf 11363464594523139899412) (lf 6913024035) (lf 12885426183)) (node (lf 1286173) (lf 96114251527134608856825886) (lf 140203907735783) (lf 102266124582956)) (node (lf 55528894308389) (lf 12175328519692063703106) (lf 8523751521) (lf 15435874371))) (node (node (lf 11074117765) (lf 11879702695) (lf 1777817) (lf 3490135)) (node (lf 46731190542357) (lf 35737953558581) (lf 128108608413863) (lf 92369177608216)) (node (lf 4228128799) (lf 140200551833775) (lf 132507192074417) (lf 688180)) (node (lf 56628540203047) (lf 15906480325) (lf 3547567) (lf 14362001492))) (node (node (lf 9739988966106397196292) (lf 62126769446953) (lf 6241820749) (lf 3211631)) (node (lf 30238650343447) (lf 855787295844155546) (lf 15638257833) (lf 139648178307096)) (node (lf 53328528793625) (lf 106115489988768) (lf 13651140118577370775602) (lf 12214632502)) (node (lf 57727112241161) (lf 16174948557) (lf 3522841) (lf 16107044964))) (node (node (lf 112711552966797) (lf 132504104607913) (lf 1843297) (lf 3416479)) (node (lf 119307280507029) (lf 33538661785629) (lf 62129722662957) (lf 100066832859176)) (node (lf 123708011454621) (lf 15503909063) (lf 1007725) (lf 13893107776)) (node (lf 1044931881915941000) (lf 51133264076869) (lf 3506485) (lf 1044931881915941000)))) (node (node (node (lf 1089541) (lf 6936768500368374268044) (lf 53332287348821) (lf 3195211)) (node (lf 11879456905) (lf 93694038668630720082395158) (lf 13134568226422340206660) (lf 14362001415)) (node (lf 121506840682651) (lf 106115691405471) (lf 140203773485231) (lf 123156845821996)) (node (lf 95119098552483) (lf 1925327) (lf 794689) (lf 17046683715))) (node (node (lf 7231862348606289805445) (lf 12819226795) (lf 14967070875) (lf 3408225)) (node (lf 46731190509573) (lf 35737953558553) (lf 1071984270166769830) (lf 102264782405656)) (node (lf 10805829787) (lf 1581121) (lf 1085498367650955440) (lf 15435874356)) (node (lf 127005338443943) (lf 8707854109071898083468) (lf 3227913) (lf 16107044948))) (node (node (lf 10268844169) (lf 106114751783085) (lf 123160135155916) (lf 3457393)) (node (lf 100615582834835) (lf 35738222026805) (lf 1908905) (lf 100066027552796)) (node (lf 53328528744465) (lf 811075) (lf 7986798679) (lf 105565599039546)) (node (lf 89464347826474012186542088) (lf 15101206673) (lf 3178785) (lf 139654083887216))) (node (node (lf 1187975) (lf 8855301943827497287824) (lf 106389051217826615441096736) (lf 3383707)) (node (lf 972865490711134356) (lf 106115557187741) (lf 7315693613) (lf 13087604776)) (node (lf 123708011454609) (lf 15638143175) (lf 761917) (lf 12885721152)) (node (lf 129205167038635) (lf 12544200348022960848916) (lf 3473719) (lf 129205167038635)))) (node (node (node (lf 4630585349) (lf 8707709976289488437388) (lf 15101272279) (lf 3244369)) (node (lf 14027202705) (lf 93696104730988573316399126) (lf 13134568226422339960868) (lf 819207)) (node (lf 121506840682645) (lf 140200686117047) (lf 9372026984762365821102) (lf 139649520484396)) (node (lf 94569074278532) (lf 5436448837) (lf 3252619) (lf 14362001487))) (node (node (lf 581639) (lf 16040583343) (lf 6510321755) (lf 3424613)) (node (lf 86321931657349) (lf 31339638497305) (lf 57731273498665) (lf 10201194520)) (node (lf 10671579287) (lf 4362592289) (lf 974931) (lf 105565330604086)) (node (lf 127005875364007) (lf 909391) (lf 3211535) (lf 126458199326806))) (node (node (lf 24740957888517) (lf 132504104607919) (lf 140202833862875) (lf 3473779)) (node (lf 6715326495144419672198) (lf 4094124085) (lf 16040943787) (lf 117658213859356)) (node (lf 106113677910169) (lf 55531042086981) (lf 1040507) (lf 117660227125306)) (node (lf 97318121824393) (lf 5839167571) (lf 3522857) (lf 97318121824393))) (node (node (lf 1433735) (lf 3557187603) (lf 1013431976714764448) (lf 11275395112)) (node (lf 1269787) (lf 1564735) (lf 130307833036972) (lf 117659019165736)) (node (lf 11476983971) (lf 14564335753) (lf 140203773386943) (lf 688195)) (node (lf 90673421238059478307651620) (lf 103367511432038939215151126) (lf 3277119) (lf 90673421238059478307651620))))))
set_option maxRecDepth 524288 in
private def p2264376 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1140e2446b878a11aa28dc3c70a35147e1e3851e8a430f1c290446d878a11b2234c3c508d10dc61ad83708a470f1c29148d38472234a49cc3d7010924de2828935890e1292499c31f069924c6230847e925f0dbc258467787be03441ff45c38b8601d22cdc59b000117f633b85fc905f026c417492d8a9612622d9c6770b6524ae1358259010924a60fa82ca924f08fc04242c7858e085a06ec0dd054d24962198584905720ac14543b387620ecc10d492380660312151c043008a0a8a490c50d0b05247e357818f0d9124660c787ce921f0bdc48c890e923b0bcc16f86d8923709841a7491986320bdc403886a922f143c29945d780ea16f433385d68ca30f141e084828bff0dbc208430f848a094418785ff00e9170e32885c2922b063c38c49138762115a481c27910fd23b621a82cc86cf23b4481435986b20d9a488c2f5121f0c641a5490d898e143c29b490b851a17740ea49098a920fb424d490787be0fca25bc3c7078612da482c1b50549240e29b8539076213741cd490180620312339c2f70ce523fe0a2808491fb016c07d48fb81920ffa47cc31d0636021247bc8ab0b4e0a2247ac19303121c0a479c045008e12da478c279100923be230840a91db0d641ad838291d72144231858691d309b441448e7865e0cc404248e587ae120a471c0db01f511661ca845891c30f1c1e0853691bf0bdc16648dd86d2236e1ef840091b313dc27887ce836f06dc28c84b291af150429f88b691ab21843e048d389be07e2468c19703ea085a467c1f503012336138805903d9232e13d82df051d232628788c7898e12ca305c6630c1523163ba88c38b261dea2dbc6630b6d230621784d700b60e3245fc50f096122f63ea85590ea922ee3e1855b0ea922e620f840c916f0a2c40483f2916b134c2ae461b85d21df21c7c61b071d22ce0c784c303b5224624384bf10f2224424c48b181da17a414542d784f60b5c14548af84f20a72416c2a9054e08ec41648ad881a0de420948ab8a8e152c2bc85cf093122a6246848f0fc1229e22383f2914b1344451c4290ab922862a283f290ef09e443b489f819e032c2cf489d831e226e13c828c8feb0b7c3fa4899857a0a4244bc28d105715341f945dd90561772312c5790c4a0fca0d8c1b1101d2256068855b053519ce18b82c9820a0b22320c26704ae02122f2c5e500e9173e33986408b5f16bc2e745bf8b7e01d2449c7e9051d16ae2d585dc9017068c1b484b48c3318641c746239016188a448c63d0bb5223e06d840e88e711cc073488d8092076a445c48709de1262444c0db054d221e05a83f481e303c40f2488589aa14e2441c1b10549062e0c581da8bd706a418482988b9b18e42e645a78bd617b42d385ab0ce219042bc854309311f7e16d827b100905860b087de9103036c154487f8ab206ac14c487d8976125c24f84870326063c38d84cd0dd51ffe17d8347069e0c8c3ff487b807600f414e4879897e06ac0ea462b816a0a420d0c6770c55066e0cd8007034121de178828890eb05c4136834c90e701d418885ff8b8619442ff4871827a026c042486f81b2021212ec25d010921b60dc84b490d709cc12f808490d30f640424615813608cc04245998b3218541c7486784f60b5c1444865890e1262267c4cf06e1218e26e851f047e08e4165486187be0ffa42fc7e9051119960b381690ee9189633886178cca1892192c325010a041419382cc864b07cc19245d58c2e0e3a192c325059516b62d685d4865b0cac196808490bb11842c245b18b6217f4162485b83ea0b42419c3151065211e09b82cd05a204ec423485984aa021242bc329054d21561e6848490a70d24428c32106460212427c1ed02f607ba426c313054d212e40483f4909320241474847846e0212422c26503dd210e0dc81ea9083135c41e483f86de103a41ec42f0ab919ce32c8672907705d421680fa90730c7c2c1483786b20d6c1c448358fd2126a419c317010920c60da831b055520be118882d82760212415c5ab0bd9178e32c85e29053096c042463d8cde18f2413c1ef03da05ec0cf482586320b321d3c38b07120e9c1b3482387be0fd2410c2f308a215e22f0c5eb0cca178240fc81f04c209943bd481f8e2209bc38e47818f02005240ec6950f3a021231fc6650c7d206e3bb81750f8920663f585d8902f050c086481581ce17ce2f986770b91204e03a838f0b7e19a430b4811828e1612407c2a50552051407045fb8b5e17ea2f8c5af0be1203607485e98bd2202e33785ca9013189c2f747df82e6021232dc31f0fbd16ce32d854e80a301d402885bd0cce16ca403c1050599171e034821e8b4b01d42d285c6900b0624144480385e220060c982888fff05ac04247fd82c605dc04247df864609bc04280550fbd1fee0c782888ff309ec2bc828b0fef1f7433846278b5a189a3fac27b05151fce02480a082fb087c10d817d03f519b6337866c8fe31564243818d035612643f7c4a50fdb18ec323c6770c8d1fae33b85f28b3f000403a859b0cd216fa2cec0010b3e16723f4c5ed0fcf196432047e584f20a2a3f1c66f0c450cce03c807b06651f86000838f0b3a198c30c4459873211623efc1ed03de05ec0e247dd8b4e17aa3edc66f0bd117962de86670bc91f6617c82c7043505760b6815d0109132626481b903d90ade15782b70d65) (ReplayFast.packedGroup 6 0x204a4e2c2790e45270e29c85310466148a30ec18f0c39270613c80b508e6250a3fdc2790ff5267631e899c93130c8428e40c785661c8a060c0c1000a031a414c9bf131223e40ad8829068d26fe0b5826d069d17ce14e85f301d126f61ef83f313770ff43f1862c937302d4239889c8c5f18bc2f7487d8fce21f22fcc6270bf126de05a879092c712ec4b18498936b064c1484967816a259a4d9c15107e6188e31180e6936316cc2f349af87fe255c07349ad8aca1cf24d5c2d305960bdc08649a7883a269a4cdc2d9133526a607d80f902ca03124d3c279016a0acc4538809051525f64be8756934708ec11e8582816308d44d1401f8162007c07685cb0fb61f8c1468023110d26860ca828c803f007400f89a0934b041c16649a382fe07e212ec27104b923be20f88ee92cf0afc0c789670a9615244d0c84b0519259e0c7896693030c7c2c2493987aa0e32437c47f090a118c49c41bf91f20a9415381bf10dd166e2748980850b063412584ef11210a0e14182850b35267e28984610ffa120a28bc5170b0525d615c85590356129428089750531267624c818f0e45266e1748722933309a417d834a92bb13dc4ae4997896a12c411e81c0932b0f544c9c4290909136e16182c509b604042e9838e93231c5c17d86e090471064411498f8832241a4c6c267069d262e18f8348931323e41a4498789961cda4c2c41d114d053e3d0814e93070dbc3dd45c784ce171a4c0c48912b91e5603487948bd70a042f5430b8502033c185497f8a1a16022cec1d503460a92245c619091616724bec2d905be1c920a7c69b0f0e204a075c14f019e03aa4bdc31f054d21ee43d8686830b122c0c2450392be175c409418b8a06128a025c04b031524fe14c893f053525be1b584a686170c2c14d479d89ca25bc27685d48cdf1e7433742498492076a4bcc1a3094925de13d894292eb0bfc2c14185830a1262394c03b007203aa2ccc60b06c90a1e1c785990b461824143872906c925ce1f983a107e9175e1aa835107e910c61f0843107e50b5e05a82d682b3175c0ac497186aa0d5c2d9496f89ca127c1af85d48df71bec004801300220f0a4b6c00f01c113962728489093110f61f0843d07e525ae0ea81a3096525a6040807904ed19be004866e92cf126c32286430be2189c146854d110d25961a78349063a19024b1c4cb090e1d924aac7c712aa1efa4b0c1a301920ab24a2c76f128925561ef8954922b062448a495f807600e407445dd8bba076a13fc60d04fe0dac14684a30b8b17142f6461d890e12fc24c43b98772166430e49478e5a251a4aec18d0931256e06480e892b3028c070465d8e8e004c00480110cb9255e0d085c892ab1074057844907e5254e211895189961572200c0d10ab60a0415c85e70bde1fac0d085cd112a0a7420080e906160c240d5804d129f1684306836c88e703441ef841d0bce17bc0d085cd0c4e11ca4a6c42309960dbc1c48049096a068c0eb429789960dbc21184b5081e068c064829688e7198c23983f29297132c25949498f1a0a320abc04d02ae03b2498c41f1261251e00980110012195a4a2c0130022002432c4943816a0a2a337c0130cdd24fe0d4893e9283225433182ff08b6161249fc1a510c5222e0c6888a927b01e413a493b8aaa0a62476c2f900d2085a46fc7870f421a6c2cf48a987b614e244fc2f90b8d145628a84e08f330c4c17a83450c820364153479584ce0f5c050479184f21a54145878d8fb617d23c4c32905a51e1602b83d901411e0608488de84ff09f413f859c864f041419382ce8edb0ca416542c985ea095c13382c88e8712242d94729891616ca37bc70309d61c1a164c8330592021235ec6d1031e1b8a34ac279053519de13c82988cdf004431c46698436085c27c80130012067232dc3210cb5199e17c88ec864b0be4192408380fa020a331c55b0ced005635380148cc31a74331465f8cf6198232ec6890cbd1966348865c8caf1a1432c46398d2a1e0231ac6990cad184635186388c071a8431a44cf8d5618421e1c67f0c050e6e1e184ce86b7011c1ad437187860dc21b6c3bb06d90dae1dd836a86db0d4c1b6436b86a60daa009c01307350026004839a802300441cd40158f2a0052331c7890029198635e80148cbf1d0c00a465d8eda005232cc7290029195e3c280148c731e4400a46358f1a0052308c7990029180e37b801486b70d6c00a45a38c06168a2e9c6030ba501d631a8074800318d4000460d8cc618422eac6690ba9166e334859a8b7719a42dd45a98cce16a2303c6670c19177e30385de8b7b19bc2de462f8c7218ba012c6590049192e32c86568b8b1964325454f8cbe153a2e0c6610a9d16f632e854e80eb171403a45a98b7a01d22d0c5c100e900962d480248003168400045a38b460002187c24f061d0d9e470836690c700ec44f484786ae22a241bc3c710c5020e0418846874f20dc1d347f1897e1fc2028c03900a119de20c867691bf0c4c46f48cd89aa2332283c423107d133e1ad84ce87970efc28343b987720f2a1b2c35106c914261df850888bb0ef422e436386a20d8a027c039009d0db601f836c86d700fc1b543c987720f2230ac3c70c2921c61e2887080bb010402e43dd87820f72070c04301c1038e02180e281bf010c06f41c3808a070a28ec3c70a39070602281c0838b)) (q (ReplayFast.packedGroup 6 0xacc3a349958efa0af439d45d18ba226521e2c3c7078a16024ecc08510a20d344ebc13d0b09174615e85d093a71d4c1598738939f14e429b823d0a4713742914995932a1cfa4e5c487097a12924cec99d138a1ec420d87ae938b107420c87ba933b1b0c36384170d89265639282b30d71174615b87208b87135c162c05903dd04062e185d1102604042b682c4931304fc070496388be1612475c8eb0de60af435748eb85760afc35c486990ca1bcc15786ee90cb0aec158873e8ecf11444c7475f8f961c3e2c487c8833b0014007819c896f13340dc84b710da12cc15482a5008e08fc0a280850eb61c3c06b805503da10bc417890101f91d6e0f3809703d51c3e26681b910da0a94259823f096e011c1548145010a1574204c047055210241bc880f03d607b4002800f04c6067a336c0b9015a1b0a1adc7db0cda0a242a38578846f08dc11d818081bf0044009835b0c6a1184209840b0842037a0e4c1c905391bc618f83468db3152424b448b8912122a35bc26d04b623e404282ab81b20aaa112c5190642160a110c22504421292346c18f093d18ce0b586328a17142c497463382b6021230ac90d0a8621a22e4c31f06920d1c4f186148b3f10cc49289890b01150e28785810292160a199c5430af10c3e139886b0a5e23aa063c9d30e7a0c3c06385c913da1c8c2e4859f0de20ccc13789d68667274c39e82790c6617242aa833300920c3c35b870f0d1a0d3c1a682fb05fe1b64056828b0bce17b43f587e70cee068c3ad46b7866601242cf86f10ebe07b40d186b68ebf17242cf86f109a6275a35bc9d30e7a09e42e48555066601242cf86f1061e15740f7818310ee179c3f5829d01a21d9c3af468d93a61cf413c86330b9215541998049061e1a3436c80ad0516179c2f687eb0fce1d6c0d1829d01a21d7c35b855d0ecf162c4ee475b8b3e1bc40f681e5097613344e58763030621943b2468d8b9205bc4f846338b3e1bc44cd875705aa172439182f1123a1c3c130880b13e117262cf86f10eb61a343b485c905aa266c3ab8963068e21444df89ea8b931da4391875d13a61cf413c830f1286179c3f581a10d6e15744a089de8667274c3ad868d0b921d5c3b386330ebe107c2c6876908c216142c0840d0666051449346338b921d5c4cd830f13a618cc39e47678b9227a43ab45c98b3e1bc418789d30e7a172416a89950ec2164c3b384d30aba1c8c3ae85f913bd26562cf86f109ae172416a830f13a61cf42ae841f0ebe18ce319875c8b93167c378875b0d1a17241378767139e258e136825b10a20d2443885848b931d744ca876112c6167c378830f13a61cf43ad868d068e0d3c17f814b13b221444df80950db202bc07685c90b961fac3f189850a9a14fc14c81a30d6e07b24cac963061e202c1a786d902961d74057845101da172c3f1898f0ebe107c35b855c92c7167c3788415101b135c2ae480b82de0d3a35bc59f09ae1bc2319c7230bf310640688279016a20344a1459f8bf21d9426586b688bb18cc22e41a5835206942cf41c9839203a235bc9d30e7a0c3c4b180d10ab61adc2fc876505721d743918763083202d444e85e70fd6068414e880b11b5258e2fc8765061e274c0e380e50ebe132c211836f107e265c205800f0eb3051c06f45f9861e274c39e82b90ab206ac3ac84150852108c3b0875d0ebe1c8c0688279139a17e414e47598eb212fc3b147598e461d743ac876713a61cf418782b9016a1d8c44e87e913cd1d664e9873d04f206ac2ac84a1061e0ae40e380e50d1a13443ac875f06e20344015829d0ec217d420d87e3139a1d723acc9d30e7a09e40d58559061e0ae43b1875d090e02d444e85e70fd6191c14e84a701920da420746b793a6271439e468b898a22fa015c42907aa0e0c1c5802b00ba025404b8995090610cc1b3450585060a72208c461083e1042187c9f70de21adc21789d30e7a1a2c3ac85050aba1d8c26884cb0e461d9c3b282b104f2063c27585590356258c448863b0fd619dc14e8131061d14164fb86f113a61cf42aa89f90976134426587670ec61d9427581ab0a0a121c252899d0c9127e641e86b693ef210435b49f5884e15724e5c4d313961d9a4f9c4cd0ab927c62c5876093df13142ae49ed8b1a1d5a4f5c91d0e45274e4e9872293d3165c3b048b389d6063c45985db0fb618f4496c92d0511279e275818f10c92796297883893a7274c3ae49e382720a9a4ecc7610b161da22dcc16b02b623e42dc49d393b21d9c4e984290b261d824f0c4cd10d927664e989d9085e1ada4efc4230ebd277620f876093b70c7c203c585080e0a9a4ecc9d3082a108c214875f0ec20f7c2c58597139a1da43ab8621063e0a9c0d080c910721614287845b0eca155c1ff49d38aba13444e985950ecd274e3ab89d30ebe27643b4831f10ba1d844ea85930ecd27664ea89d78b121d9a4eac4d10ab9274e3ab87630aba12ec26884cb09ae1d9c3b286f109d6121c2ab818f093218ec32389cf063e20e44e8c2a512f314044bc49cf8b121da24e6c3df016a229a49bc4bd126d272e275876293730ae44dc49c986f605c407d44958b8216cc2f886210cd60a3c1fb84950af120564c5831f02b616e632083468b53205434a456988460dc2031c5a90b72018a2b3c5670ad10ff61ef83fc938f032407d41d983b2012407d45698ad2) (q (ReplayFast.packedGroup 6 0xb6016834e80e309ec4ee402d8e8e1a2408f8755086a03fc435834902820524094802d00e20eb42408a3e886b1a243a38a4701fe049c0a0834881ff03fc390411f940e04740ad886a80eb01d4329411d869e0d24139885081ff291421d86890e8e1d2428584d114721ad405a811f0e9a03fc386858b0eaa243c51e40ff8a16047c3a68a450e9204741348999086a1cf416f80ff13d910d63448747106601a409187d9086a0ec432e40ff85fe2914525811d09a228e435a8a1f016a1a243a3890f10a21cf44d6806904f61fd409185e701fe16c251cc6890e8e29241a783490e9a21ac19189ec8a17291451c84d1072a0e6422b874914961bbc21d8a490d6a02d450f842907aa1d3c1b3818f04d218ac285870c949310b42ae4a398d121d1c16f82f10e7a1c34134899909f207dc51c8832948b1a243a3863302de1d342c589ff0ea928f6522873c8a1717bc2f686270fce263c285874a823f114c22a865c823b1c8451e870d023e04740548a48912f1f8c44b4a4b84de0d3a524c43b0d121d1c3a78a430e7a0b3418b8a4790d60d3a522c74f14870bc427b81930fed142e3a784f70c3a142c3a847f78aca232c3fb8578948309a41a74a3f8b161d3251ec269023e0d3a51dc1f3042d23fe020834f069208c404b88fe947301a410d4a3788c2108423f48cf832e233a446c4bf090e063c2d587e70c3a126c271835d0a720e34121888c894f12fc2534a358bf61912519c5130a65129e2438559035622742e284a68257042409549e7889202e41ef8417116d276621688b48873042421c420980f608224d9c0af136522ce26188b2933f0f1c4cf49b7856626da4e0c2b313811fee15887fa85af0af416b428786a20a1a0e4c2b9039124fe15c893e90df0f144ec459f8732167a2dcc2fb0b7116a615985a8834b00f40d246518ca221ba4a4c2b31291278e26089e6902b0bec40a482d8d8220b20d8c00d036117e615985f8939b0cc44f1499b883a2732015c4d100552276158889c8f2b05dc3ca497d933625f22e3c2fb0b8d020e03c80828a17131c2854569808e15a21cdc04707350dc602383708c470be4096812700da041c26745a38f5a0024311418b87c20f8c2d1818a82ff05fc0e1418b8c260e3c1b5818a929309e405a8949053928c644a8a2f8bf617024d9c4511365116622c87ca945b07cc165446d886611b2515c5df03a928a62d9863a8f4707dc16845cf8b9e15e2311c7ad0026004426744598f461d54072827109ae28a422c814b05aa28ac178891b0e3d11663d1875501ca09c426b8459083a02d44e680d10c4528ae3be82e90f461d54072827109ae28a64e084588f471e8c23ec5970ef9116647087c2841314741eb848308fa05b422c406780ce001401a80290412080c10582cd01420edc08b810c827f0b4c09f89aa84db09b41624a2786260a921bbc41306ee1032407c6c1101d037647c80dd010928960c984ef13ed288e1a3834904b618ca510ca1f0e420ae43764a1f85660afc3774a1d8e061cd4158874e8363003c0d84a1b8d9e163435c45d18552051415242b78ba20ada50bc6cf0b161b1a3f6c57f0699128e3f684a2941b0ca42c14a0b8b2616543ba4a07869e0d1c190863293d70f7c22880af0c49224e2778193112627da4f4c5950e49277e17f858493bb0bc40c9828e93a710142c049cf85ee031a408c8110109265620f872d8b2e1b1a15bc2b70d691b0602180450551170e0da832f054909c64e785c30d82135c39682bd04e2265445187750aba0c7c21189d2932b28543e5427189ae15744e786c10b8609c44ca87a38f4623362c987d684e3108c20a846f0d821cb415e89cf09ae0f144e9831f06520cc419788cd0d2223144f580c7010a02d41ef827107b214e4271897d088e159431249d389ae16141e282a3054a0a9c2c189a30372051c042837101c211a402c800507260e641ac851d07b20e1a396c5c309ae1a14396873b11461ccc5088a170b2e1c924e7c6c10b860d1426b85d1143627744e98a0d142e273a4e9c26f139f164c4e945c38abe170a4c4c4d711c3108c2ae42e185be0b8438545c38b16170a053c0a713112336505872e8f47135c1378a0d11c21e8c15288cd11f11e8e137837909ae238450681b5139e0f644ef45c38af61b0426b8a1b0aba10a421187c50e661ec434e87a30f761d7c15e80b507be154c3ba826f06f21f1c24385c3018e0b7c13d85b3092a179c228828f0dc2064c4c888288b87135c2ae84230626281c15285c313d1286e36084d71146283a360c4d70d82228c3634a19837210221bcc4d70aba06e44f0837903d909c6138825d1023239c40882a6942f135c2ae8423142d1b06360867b09ae1574211858b0d9e165c2c986b90d9a285e4ff826f13b2185402c83d90b860dc41c38539006a284a50ac4d71145284e1d78358868b1cec159875484830d1412086329423164c39c4a0f8e660acc3a64a0d808201140f64a0b857a1dc2504c3d90a71281e18982a5054e0d341a3817b0272038417a8005033d281618983469407031c2b2857894030c7c152834d036a18ca4ffc32113fb144c2c149fb863e23ee2c282a708b623ea4fcc4eb13ef121c25e8498856f0adc35c41c5909e07124f8c4e30a7124de2a8893693db162c3aa49eb8ee60af439849e9808a06d44efc8f9010a278c1a649dd8e5a) (ReplayFast.packedGroup 6 0x27c0f6426393e61dba0d8c2af0dfe278426681b90362011c407894b054a1744002823f010a1d6c02c819f04c607b23b7c5b70b1e1c02334c53d0a82063c261828d0bda1f9c27584988b6f16242a985510b6e1efc3e98653884627522dbc553057e071c29f85410b6e1f043db80b512320a342f783c70c4e26143e445b78aa613142ae82bf0a7e150421188a50f5e1ef43dd80b5031e2614404828c8b63130c24c43c78996107c2ae43c189a61f4a1c8c0d1136d0abe15785890f560f1c1e0839109a214c22d0c18905210f1602785b70b410e5e140865287230e5c1c883c509fd14861588890878b0f143d5451b831e0ac40eb43c5855e0f041e3858d0ede09a41e244e18562240a1e2c4d10a6d0ede2f081fe864f0ac447842af878a1eb213bc18f0c3a1fa44334237831e217c30e41f5944a064c42f41bd85ee26fc4198a22836709e41578288828305040d982770dda050413b880b037a07d41db84fb13d21ce20fac6690281065e09880e682830be40fa81410eda003411b81bd064e08741ca851b032e0b465298a4684831ecc05a86c88463165c3e4421d925613ec10d41978626065a0a0c1bd072a0be400681f5046e0504164850b043613ec28d8a59032f07d417c8237001a0b2410b817b048105060de82f9001a07d411b814104620b4441784e1032e216410e8105149d1386006823105f208dc0de814105a21bcc4c9826b065a27b2168c1f511a2086c37984fb127508c617c892882830be41188141125108c611881c7037a0be400681f5046e086c10b84e309f6060c25e87cf0ef60ad44328738828308c40e381bd05f207d411b82430282087427184fb0f9e1dec3e9875314ae2464448414184860bfc1188183056a050440c423185f224a417f8595056a29320dec2f9001a16c40fa8237002624a416882ff020a26b410e821b09c2060c12182c9125608c452081bd0a421db415a88190b2a293240cc7d30a2b1d4c3e788190e7106f64d681f505f20b4408281bd0a2929060fa82f9001a0b440828237135a086c49582c910b2264a4d6c2f9046e07d4168810510b229444d68a450de6142c5204a45935a294417c892905fe07d452d872504ee1de4529876d056a291252dc00d05f207d449482c914b320cc0b5834e94ab16243ea49ad94a200342d8801309f2138c17c823703ea0b44082885912520bfc3e7877b0e0e0b244058313042e12f43e987530306121c39c8499056226b2528c00d0b62004c27c859505f208dc0fa82d1020a21643838a5714aa1f3c271873904ee12f4432876d14a1295e15d873894ab16c400984f905f208dc0fa82d1020a21642ca891892631f340c7873690d3130c0c883610e8d19a639a8277901606cc334814104ee063c48c85950eed09de0a0827710d2233e2ca87ce90d30be40fa800d101606f40d988690cd2050413b83b709c6219425d84c30b2e228c3e4486585d2165c2ca858d0f921ea435287930f6e1d4c3eb87fb0bce17b42d382cb0fd61f9c21d844f08820bfc195832d0932127c467815d010e14f424483f1035224c4409879101aa1f021dbc23703ea0be41db821c84ef0504334880b05f207d411b87770ef609dc1218865042d09de17c80070b6207d411b880b0eee19a40a0877b098606f439f8279036621a44328217043a060450981a3045e242c13b80a90136025c04f812d0762115c21484cb071921960bd880b10c919a640581b30de6050433449ed8b1a1c22334c1b31275083e1ac88ec837b0be40fa8327001a19a449581bd0302083c3b6880b0366264c1db8a530f9d20de2ca87b68cd30be42d881f5037a06cc11b866904361db441b49938de624ee2ca8706901707d417c800d0592202c49d49698b121cea49dc00d03ea0be411b82c90b62142c0d9866913da24ec3eb45e98bd2039a49dc5930ebd219617c85b1076e083c26584b309ba004c1d5892903ea0be400685b100260ecc11f8a0b02ba264a41bc4cb106e12ca1dbc2f9001a07d411b821b059205041db876d14a607d43b68a46876f065c0fa823705f2086c00682c9028225a428a83b70ef6291c165882f065a027c2cb87c908aa264a28ac1f5046e0be410d800d0b62004c494851512750ede432814105f207d40c1800d046e086c16484c3032e0b2c41782310b2a09dc39f809f14aa1d1c1ae83b708aa231252ac6450be22274054812d08aa282a432c1f5001a08dc17c821b059227a215ac8650e4a0ad43904a538b2a16243be4a518b1a1f5a527c3b10251233e2a5853d0531206643c8819120508de17c8237125106ce0d988ce90b30034468826310b1246638389190e7129365228778948f1f5c2c6877a948b1c943bb873f135a278a514c487145129062c4870891db0e341c284cb06e105060fa82f905960b440a08237001a16c449588ed0cd128f639f833584f2225211bc1f5001a16c417c806f00d2004c419832d05a205041928335046e08fc10a84e091db07d400682f9032e23b4168823702820212334c21b09f619a251cc58b0e0124ee118893a897b12f451a87cd09821f3a51ac4bf09861f4a25ec7030e0e12f438249ed8b161d7a4d6c279146a21fa49dc2c90669216e2ca86cc8e8f13ac24f4653861a24ea2d8c2f90212216a285c319059510d618a82ce823f14dc1d58532805b2914520802d04e60d3a07fc4471485)))) (q (q (ReplayFast.packedGroup 6 0x36c3608881036a058447e451f837222021cdc42d13b2131c26681b9096e27840b4804707360a942e8805b047e021442180fd0a3e1d6c018839506b223022c8c4af00d60ddc20f88b510b512be03584af0b2219a6213880c8b2301ac36385910d9d12be263837706f710bc4f942af855e0dec216855d0cd21df42a885530ef212bc3b94669855e0dec216855d114a1aac21685510aa619a42ca86fb914a1f4a334c4c50b9212be44084af111d17262ca87c086f701ac50d43778d9e154c36242af8b920ddc37d82af0cd10dde263842701b61574207804711020a9c1bb837b0476070c0a4800f000e26a404242af8b1a0aba37dc42701b622042ae84af081d19a63be85530ee5172603586cf0d721644363452f801e001c02b89a8898f29142a885530f7d12e636785510d9512ce2328584873712e41cd84b288b30b7c3ae440982120de2156c32905590de60088009002619820d8c50f107105ee00880130012184206ec50f098e14c2035c0e5081209c407281b106f2102415f8a5d11e614fc29d8a1f0e121bf438186c113b60c7c41c80b50aba21742c282a50b921c0423289a3038605fc16a841d088e03740bd862509c61bdc27b850d0a5e1bac37d806b0431102620484d7142a15742118a4e881323cc22c83790cd210542118a0708521022334c8f308b20de452b86691432217423088510b020f5c4cf82088cd30de45118965135a229405a8669137d295e5278a1914ae1ec43e28701016a19a44ea87c894af23cc22c83790a7e150452b80b5083a111c4c288b70c520b5417982df0be2031c14683190a161af43ac858309be07cc31988590a39295e2ae84d114b5293e479845906f203944c9899d0813102452c445983621ee45278a1508b1293e0d883790f7202d43e88a450e1219a421189d50fad23ce07288f311ff09c447548f391fe108c40688f291ff23cc26b837913de165c451899291e723fc21189d511e528660218047081d274e43285850b06119c4a9c513010923fe479837901ca0dc44f7802b13d923ce1bc8a5f148e290420f8a5f11e60de452088ff10ba23bc2308047117216040a2823f0412021247fc379148d23ce1bc81b10a821f5452287090fa21ee43be861b11e6165c4a1842309a21f2c2f683d5111923ce0d888d78efa1aae2ca87d686f3254c1bc45b7898a143c45f89d30ab90de6072837904e20de415f81b101ca14fc29d8a1f11d61c2437f86fd0d8220e41b98419016a172437b82d514ce1894223870086f306c407285b7099a157420a88f306f206dc4088a61016a1aac46b844711fd1aae266855d085210221bcc6ab117612dc0dc837910520d0c15248f38b6e133407288f3036e0dcc40887ab0b2a249a408c4cd0aba1b044088a1913c123ce2db84cd0aba06c43be859708521f2a2dbca6506e616dc3838a670b261c022dbca6506e629a453380e5133a10242db87b714ae1f222dbc5930f6216dc3e2440985aa293c2044373898a143c45f85430aba16041b9842908d224342988393073213fc479885294d329a452fca5f0de529a65208a678996228a520c597148129960d885410f861c243e887b9031e02d4334828d0fae17bc452862713361f2a0aec15d0ca1297e52f877a88130b5416f82f3018e102418c82cd14c71614084810508d129863d7855b0e91297e3b885b70eed297613889ac94b7164c3db4a599446295e05a844711ad294e4d181c28b7316e44364a5189ae1c22527c8390d821722526c5c91071291e2ca89be948b1f542ab87c2948316543e44a3f8f8e15643a648ff884610a447f4a3982f60702511c7b50aae1eba503c4230852264a500c5970f6124ae27582369207240c49549ef8ee6155c3bc49ed8b2e264a4f4c74f0ab61ef24dfc7d30aae1f024d6c7050aae1bfa4c9c7c70aae1eea4b2c7bd0aae1f32481c559120524ae3a8855b0f7d249e3a9855b0f8124563a985590fa5243e38a85570e35240e2ab874a91ff1eec2ad874c8eb323d448a86ea88171d6420542af8b2e1f2a0dec2af037905061578140843b0abc10e48f9855e23fa474c2af11d123c61578a06823b0abc08e46b7855e1ada473c2af1445037e15780de81bb0abc06e4811855e2042414c2af105123461578a008b730abc2dc4615855e1852187c2af061d205615788148c670abc319486d855e25920dfc2af037d0976157825c80130abc0044011855e0042320c2af0c810b2615782c880270abc0094799855e1e62435c2af11f1219615788e6865b0abc1964851855e214242cc2af121d214e157892a905b0abc4164833855e21aa0b0c2af02c11ff615787fc8fff0abc3ff482f855e214a192c2af0649206615788328cb70abc32d4085855e02120aec2af02b9203e098887290170ba43bc47ad8e7e15643bc47ab8e7e156c3b9476f85e21c7a2dbc0b50cd10ece03782170766163e018812c88131b5c2ad86de878f0ba4178871084c70bcc17486da8363155413181b10aa61d2c20f8a3e84c706c42a9855104c61efc20f858b0f8d098e0d88429055e06c40728263099a06e443684b30d820a942e88409124d06c62db85550aa206c43a889f30ddd06c62db855103621c1450a85510b6e06c438283c7078215721e3c5510362163c3e341b193e606c42db89ef0e0d098e2db8a38836303942a985b703620f1c131475b8132) (ReplayFast.packedGroup 6 0x258c22d83df083203442ad850d128e26bc22a812691771124427489f866e039415b82ff0e721d4c42e80b513be1f043f2845b1133179c0d086628c5f002c001800d0d0a18d405a86630c5e1f9244bc00b000600343428635016a0f7c447c0d1135d2206043884e90cf19d42f8866b0342198c333873090cb12fc21c818d1456191242dc3bb07fa1e7a427c5850b06118c4a94817886e205a425c7830d2e204a422c8d30b05210e42e874a905b1c5c42e871490571c9c4094127815202d436a81270e15204613d89b10fe90a0e14185bc836f02e40db480d8016000c32f41ad85320a6c0d781ad10c520260c788988fef1c6c0a080110c21093612687068f5b063c43347ab8b2e1d323d1c5970e651ca627d853886ef1ca44ab83768f23135412e884e8f1b1fec3adc78d09c1181e2438a2f10fd14fe3c6889c85830b0415e86ec89db0dd41c2440586be13b4303418b87be062a033c39300cd018e0098404807300e403145318ab214c21b2c41706c9062e29f818a84ff004c13f406780f2019a24ac0130929122e2ad8a30824f0be409340638112018a1abc357091509de15d82768c47050431145a9802616a2396c0130f2114c625f85308723156c1c84521831e148236cc01312911aae16f87f68d2b004c4db442b82e610aa187c03f061d112602c844880230be4008467780261a52336c0130ced19a62a483f682a3054405780e68ccf09e44a1449389260fda24bc35106ae125a093c141025a049c03681070cad182626a825d058a06d40f342c589aa097416280848c0f1b641fb45e580aa03f2215c42b11c90e3621184d10719164646d895701d1018e00c80628aaf0d5c1a8849d0f1501761d3835900ba02641c14325864a09ac44f42538bca094a1fcc35f07f10e963ed889686ab0d541a8877f110e1aea1d0c3a1074a127a23ec4af08fa1f2a2aac8db0c1e0db22a9c4870b65150605d83611096095229ec0bb06c2095440483f884ab02ec4d0411184aa28ea081c1030221004608387a3002114c60d5893489e70e9c01a838883230644279451f81721f92279c361093510162b28404898f1e742da804e8973134c42244b189a609740f6444989aa1122257c58b0b1a1dd2202c27b080911261ec838a830307c40c04439890e12fc4ae40f981b603e407b80951059109e3eb8a250e3d10164d8886686f71f6c3f1882a846b0b2c152817f846a05fa1bbc03b007e100a1bac041095d0d9622480b9120d0c3e1dd894e85cf00ec01f88db0d2d083e4048290836f0b9c14840dd81ba16120d8c3d912190376233808480c313cc0308200812706e435b81ec80d705c40af80848027037403580130362024c0db842d149205d40f0890308c223bc1ba848283c310b40ba8a49063e181c49986c1054e20e415281e1061e08cc06c851d038602141eb8395000e015c10741b781ba024c0358013036206dc213890313260c7c2138903054e010c07980d90b260d3441989be836f024c0358013036215740db8a3f09a2164c48a41b7863e1b041538839054a161406d80d9047a11a4042839902e214744f2834c812701ac00981b106ca155418f885d00d6004c2aa836503621b1c4ed806b0aba134404941b18972131c28f8125884e036c2ae86c1054e223c4e4886a8027132c41e837700d6004c265855d083e06dc363850f0127164c366401380d60ddc009831f0d9214f429d8541054e161402180a7028e0a940d88225149a256404281b90d9a0b54357891f09d6130c24c86450c7e17c4338828f0af219b42c9843b0d5a1b1c0b78933012604921bbc06b06ee254420f8427142d0dde0358377085e25421b9c0db109906de2c0840509610586232858081bb06dc03580dd02c221041b2c6b50ab21b2a0b0c0dd036e01ac26681610d7227d43d5416181ba13340db816106ca27d41b2806b0b2e1b1c23085810a1e216a1b2c4cd00d6004c2ae842d06e6165c1bd839a80271ad42ad86c48013002400880130c050706333843881bf002406f40dd82c206dc1b280dd084e07043d6859513aa24520e0c161036e0d9406e84cb13e9037606e89030f561654464892681bb0d943d5842f008a240c2ca89271346150c0e08615010a001c04b809f11da284c06e437b8ab61eea1b2c06b0d6a15642ad86cb0d8a01ac35c8365098a0dea297c531013e14ca0dbc1610a5e06dc33481b700d61ae426b837b80d626542ae41b780d606dc4f7855506f62764523437b8aae06de1bd84cd036e2042297c16100d614bc2a986070b221ae2303c41f08c2174606d840c8b2322941b245538a5e01ac2a989ef0aaa10b42ae84d1148d154e533852e8aa31314451452f82c201ac2a885570aa614bc35c45538aae154c297c0db084e220436082a7065e219429781c28aaf27b44f745558d8a155c365455180d615442aa86b90eea109c2ae84c511851556265855113ea154e035872c8aa3154c26285511189154e0358551107a1ae22a8c16106e629020b2c05702c912be02b808482cb059407e436580d6216a157c36506da181c304416182c20aba1cdc5950ea50abe03582af0736109c28f84af0aa2157426286aa8aa31634257451f917a15442aa8750895f1df42aa873e873722ec2aa85530e950abe36785550d690586157806b02c21ae43be85510aa61de428f877282c312bc2c8842d0736)) (q (ReplayFast.packedGroup 6 0x18341b688da82bb10641ef801311f505464678013016a005c2e4841907be285425e80a702a20cbc19480c705d60a54243843b08a210a4351815d0dc9054620c83df002616142c1845b0a0205442ca87d282a3121c0a840a7816a179c404893a8057000400b82e6800305342cb80b50026005c000802b138a0ce43dd87a10d360f7c1a980a70652031c16b827b05d60a542f38541090e110422781a106ae13443e380cd11ba22fa053c14d00560d4c2cb80170f760f7c0008339138a02d400985850b06116c280850f0f8e121c17580c7014e1c0425f88090bce05460d0864707fe2584252414d85b21e8c015c551002e0dc40728a1500550166042832d13f9005e00b8a41002e118442e88ef083e22e40a280470b0208fc04282090956157200bc001114a0d4c2db80170b0a165c39987870f421f1c00980b5090e0554064872d0e9a0ca402c80c709ea15bc16b827b05d6179c2f783e107c617f42e68283000205440a680e682ab10342b48412802f16dc1a984670b2e1ccc34e87c7002e1d344e9805909c613dc38b885309a2282202cc0b500b21c0430e87e91011016626988e0802f0d4c2db85970f8e121c39980130d3a1a6c3d0878708ce1494000866704f21e342f387dd0e021fac33884d304ba05540d781e9010a021c1ec833b00b206b41c68017142507a628985830a660cac2718a02835f15c41f385b282ab199c2f687e70bce1fac13c8487002600040d78155035a06541b0853d0aea12720d7c0010cce179c3f5866d035e068c3ee86050bda1f9c3c68695019e09e424380b5002622c41a08049011a07a40d6825303060d8427b849c86a7165c3e2433986721d32160c2c10f7d0ce619c8732867b02bc3b3433b87b2221219cc3910f750c4622283f8860709e413d873c860301641c342eb8aca2042173c39b00020b641c885c885b3165439c42c18e6e0e443a842bd8982222a156c329054905360a684da852b09ec45b423983261f12118c2791281053e26f82390a39037e1f083f28157130c0c681d48003000419b82d10b1a0004011c597114a1f2a00fc0e50529000600082ff04620f7c20c802300260af42cb80b505d21e8434d80df0156159418182d704f620442f385ef116e06843138441089e208c2ca87c90b0a160c22d850f10c21f1c066848d050e053c0aa801e8157165400080230b2e1d8405580b5057a004c118841907be0fec17f87c90b0a160c22d850f014e0cfc4d780c9055a05fc3c48143086e11a2053c0e51106215c06480a713661e2416686e105f2234a118c595000202ac01185970f761a7417482bd05fe08c42c1850f0a1a16144e987c708ca0de4093870109a20abc41681890c5617b43f382b788721f12157c3d304d61ca2093c4d3080e1572011c7a3000302ac17f833f0b2a049c05a82bd0026161422d82b707be10644d780c900020c0c42b80c680030bfc055812705d2165415b82bd0b0a116c00980b5067e10641ef89af019a039401180df032e2174149858d055e216c318862d0be21f8c315894305ae00041fa42af85fe02ac09382e90b2a0adc15e858508b6004c05a833f08320f7c4d780cd0192037c0cb84630b1a0b042b282d704f620442f385ef116e007c0d086270882113c1ab83fd07ea211c15742c185260bfc0638873055a021c15189a301090ade42e87c1056e134c451427d877a216a011c01306a626ec1aa400184fa0c4401180010c01065e20c83fb05ce255c4af40df826a037a097c12f032d0ade42e85830a1e0dc4072802a824f0bfc093429584e20b02093c5950e721a14072885d0b06213c2878371005610a422440ab866e039415b82ff01560b6418087210f5609ec2ca875310860f7c17540ab8676165405587ab060e0c1419b80e5056e0bfc1188597067e16142c187330d3a1404289850f04f2199c3e385e70fd606844a087bb08ce02140438127050710544ea41278d361e842d286130cce17bc2e685e70c8e09e405a801301ce0a5406581270a92123c00f88de824f0dac25440ab8b2a02aa06fc12f026226ba055c0c7024e02ac2a3853b0a8a15842b1889f066e039415b82ff0b0a160c4b1845b08c614341758283073a251c06f833f016a106444742eb90ba160c28783710a1a258c39088430cba250c20c83d10bde189c443835d085213441c1428385fe161422d885d066e039415b8305060e18bc44082830cc618c42f885fb0cce21ec395882a85071e7c42540ab818e049c055889e845302d43338419016703442f440ab85fe031c42e8127066e039415b85850b06116c2878371016602ac20a8419108618bc45d802a81670bfc42e85830a1e0dc4286858508c6258c19e833701ca0adc11483050e421a2432e83d1016600ac0b6c25d110902ce27184fb0e1a1d3c0c983b70c5502ae17f80c710ba160c28789030b0a116c19f8127066e039415b858d01561c843a286870d12210c05a884f07be26bc043880e81570bfc42e85830a1e240c1b8850d0b0a118c22d8963066e039415b8307112e213c01583db010e219c481889704ba134c45484e30af21104227845102da0f7c068866306ee26bc31680b5015602cc39587270e6e211c14185be82db1cc406f86df016a09e41da816d0fe622c2093c33701ca0adc17f833905da0bac17487390d0a1b54390885d109e05b44ef87310b06) (q (ReplayFast.packedGroup 6 0xc4163834a8227044c1064127869e0d241338818803f007c2c987d280b309ec16f828880470bec40c82530045007e00f8705024e01643b2856502761b94226873705ba09ec3e6801f0e0a063c2cb87790d460a243ee86710b1615e43ea84e309ee1c6c13487b513ce1efc268853903d20f64017413b8f6a1cdc02c876504f61f3400f8705031e165c3bc86a305be1594223813b05121f7433885790b1613dc3ea871b04d20bec478413b803e049c38240598b2e1de4351805901070bdc041816b0c66206412f408386920d3c139881880b31b9402c82d50105049e09387368107007c38287370106049e15f81268107020c093c2af0d95020e39b87cd003e1c140c7846f015a0a442f784d10c4e157411587b480b3165c3bc86a3010609cc2c580590fa9020e0cf801f0b2e1de4237831906961a8c02c850b059a020c4ff85830b0a024426f8437102e11a4007819d03f2072410f401f8b2e1de4351801f024e0b5406ec26f09a61574525834701ba04ec042823b047e12c41bf8536824f007c2cb877904de149435183c1024e0d340ae865b033f162c3ea415d8b2e1de4137801f0a4a0f04093834d05fe1574365842305821ed2093c55d0ea2052c42086cb04e21cdc21187bf04521ed206ec07b00f202540e284b0805f214406e401f8b2e1de413786a30b161f54468846f0b2e1de4017858b0faa09bc49986f1063e2734351860902f20cec10981b3024e007a079c3d900f6135429b8523067500be2cb877904de1a8c079831f10d60c6c18e815d00aa135413687850f2200bc1a740f38b2e1de429283c101e500be108802f033d0cae034806d10322694308421b8c6608340f981150435012e125804a861f0db4187860f03521412192c55f064a21743ea426388c21a8c0ba842b146e120c428859f0752098c0bd43258aca157c3b283190fa9097e12f8346862b0d3c1a4831d11d108ae217842312aa1b2a0e4c4f909f612cc0bd41ad85f2083409440cd8912121c0d64051819a155200ec0d1016a09e400986210c521fac2f885af066a0a7414680e901ce04bc11581c9003a022c02842eb802609ec2b585b285cf0624125828f0bc20802156c2ad08710b5e1a7834702e22062151c2af0f6d03ce151855d054e03cc06c883306990abe268883c855b13dc2e7426b8ffa1942131c5850a2e11e4328425184f208da0c6c303051105360c481d48287140429440ef82a611da019c1430ee61dec01984d30aba1054452883d0d7209c439287710eea004c16b80b51336188431480ef034217c422d87f510c2198c3ab80c910ae1cfa019c6f30ef61344392883d11fe00ca0a1c6530ef500ce3bd84d100661c92095c3cf138500ce019818f0eed00ce2ae80330ef61a44217842908461dc416b86b90eea1dcc05a814305aa25f413183c700b2266c03c826b00d20f640778469025615fc29b41438ee21ae43b987750c5617bc313899a80b30cb402c858502860b3207fc013090e12fc251861c80671dec268855d006602a4217842908461dc435c87730e4a030c47f82d7014603fc22d814d0c4218a40d085f10cc61cfc3fa88570ead0536392877113361dd207fc2d70ee21dd44cd80ef8c4218a43f585f101de161417f8329147903be3fa875680671dec013803301de1dd421484d1127103be3b8877b01520634268871108de1c941e3814d0eee03fc27b81930eae09444ee829104f223fc077873e84a3111c2f787dd0c4e19c42bc85451082261435c414d8eee11bc39282d70ef602a40c684d10e2200cc013800701fe1d5c156825101de0ca40608a6302990ab63798033004e02a439f82e7113a02fc2f786db0c4e0ab20c6c02700621dec392818d0e7e0abc268877b0eee12e4173c6b90e7e1bcc2ae89b908461dca16bc4af0ef90abe3bd803100661ddc01380a9017e1b6c13184d1055a18a42f887fb09721bca156c3650ee610bc42083890de60da41b784a70ef106363bd803100661ddc392846f004e001c05484b90de6063c128877307be105c45386290be2232c3ab818d08fa03bc15684c514a5063639280a9018223fc148818d095e186a0c6c6910652063419240ef88fa1574077885684a31dec348838d07b212bc4e9877c848b0944122881284fb182c30f42658596053c2c1425d87b214da0f5c1eb03da09940cf418183460602129c315145909360fb82c90435083617c863303e610d20c6c5830a1e1de4286858511d61bcc295825305aa0634169820d0e22062427186b9049a1dda0c6c2d509c623ac35c86f30d2210dc0a1894500b20abc3bb818d0499094e2c1852b09c6143c3bc850d0b0a23ac35c86f30d220b3421b8143128a01641578777031a0f1c126c61d0c8a17c43158770841f083c4c742098b1a1ee400086ce83670e4c1cc84fe8157092c055418d8eee1c440c686f2835f091c1264133826619da0aec17300d611f20a8c19b006200bc17d812280eb0efc03a83ca829b21143c4412b924a04aa059c001142a2802053c193036500ae05987e48047201c042401f88d21612000c00105d20b6400082e9114a1e8a00bc5010a6100062c68001066e235c2c680230003007c0008a410002053405a8013002e00ac2e483df0832065c46781510942285405381a104fa057419480c70aca09ec175829512e215042448441089e06b61ab8619019a) (ReplayFast.packedGroup 6 0xed2001c0030629030e00180c28227000c08941278006049a1fac0030b71008e00180228107000c04140dd80060372017c003005d086e001821a835b000c0d6424d80060932106c00304190b5e00182d682db000c0b642c580060b121f9c003096101ae001806a8127000c049421d800608720dec00303790fc600188e887cf000c478411d800604721eec0030d6d0f4e00188e6879b000c43743cb800620a21e3c00311a10db6001836c8787000c40a43c1800618ca1dbc00310d906fe00181be876b000c32042c980060b221d3c0030f310c06001886a849f000c4284213800621620e2c00310a505ee00188328277000c43840df80061ffa052c003105d0216001881880ff000c109407d8006021203bc8170b09019e15887e480bb0bbc2d0404780060be41d483b100da041408b86410766087c3ec81f300ce0212016c73f0dae00b43a9404589aa0f641804043815a0bcc3f240418816103a00fc5130642161a00ac45101720bcc005828f0bde1f743138671001b22842bc400b8a8e15343124003803e0034001800b027600540e2401f801a002c001801f0cbe0114001842f06b2017200fc00d0016000c00f863500ee0054022804700820d642118043074d007e006800b000601dc03f807d103a0054330801f0786195c4dc860280bb00540228077008e01042ae8043870a13441ee40158852285400680030016010c45280148087037c02180411076000c006800b0786011402380a5099e180c0bd81f900b90296006800b0006010c02080df1076197c1e1801f00fe01f403b8047014a18d432b860301a2063c40e83a70db206ac0fc40df8006003400580470082037c00a824f03f20e9a06fc3d501bd093e001800d001619641e18603049e007c006800b000613ac2908656827704ec35340dd89420372079c4a101e5053e250814e84cb128413241558942055211ac4a1046900665338018873b128448741b1836200621c6c5b70031024e049801882ff12840bf438b8bfe00621c4c94b00310e1e2508a3486ff128425e4377918e0062112c22500310dc625b801886df12842b4436d8c2a00621a9c92f00310d062a1801886731a2c00c432d932e00620dfc1bf00310cae4c18018864b245c00c431b92d60062173c94d00310a5e14b8018858f232400c42c18a0e0062135c83f0031098e1b7801884bf144400c4259895a0062115c519003106e60dc80188427128432d4211899a00620fcc4cb0031070e25081c283d7128428e41e9896a00620f0c50f003107262508370828b132400c412b898a0062022c12b008a0eac1d78047008210a41c2412b808a0eac1d7801f008e01040068003001619840958385070e108c26b86390d32051433f412b8cf601141d583af008e01042178384808b0034001800b008a1a9c09581c58b261982095c12b142a19fa095c0450d4e003400580030256165432c412b825619ec021804110760034001800b0cc201142c986a682571a8403f807d00ee207402286a7098601040e286990256106421483cd11da1a141ae89668257007c0e28699001a000c005812b0cc107162118a1883770c642c2417b803e06ac49b86490c7a278c34241458d4204ae4dc8684808b011c022812b0d46131425a412b828a12841ca84d1025505160a2813b0cfe007c023868b003206ac00684d1055e0f3c40685390572090c134868310ca1a820a2c00d0006002c32c83cf01be18e42178001101904ee0228041001a000c26981ea81bf011c02084d10715029602380430821022622080de803f1b04344401980321c6c00f87c7014a05ec3bc86a3085a051417d86e5011211443da4089814a0abc3e6817b0ef2006438d86a3003e1f1c052842d028a0bd43b285650e6e09ec17d86e505aa1f4c0f484eb0af219c430b87b501720f7c35584930929006639b87cd032600643da81fd003e1f1c05282f109ee292425d81bb0e0a02243a882b10ff6067c2f683f110f902263da873702f61de400c80b90dca029405481c5027500663da81c90fa6007c3e3817b0ef21f3439b8193142a1c1412584ef014a292425d80e50f4e1e3c17885890faa07843a88279056221dc173819f116617b4220808900321f9c26341e98fa602940bd8779003e1f1c21687bf0b12098c3ea41c9855e02920a2c17506920d3c524864102920514241838110750716052801f085a1f1a0ddc8410149067e27b85a7115620120bdc0a50b2a0abc3e9415d84b228ca052c01f0f8e029450a8704814b007c3e387370d46067c16a82f305be0bc440586e50eca1c6c0b7815d014a1154229817b0fee07dc164834b042e20640148794814b04b405281ac833f007c3e386fb0f6a149452a801f0f8e10a40cf81c50d4609ac0e4832108a2258c28b86e502f605bc42a419f8f6a067c3658737037624c431541bb803e1f1c3da843b038a06ec36585ef0fba189c338898f0f7e0c942bc87cd0392138c27b84d107aa14e4134871a83931f4c0e3819f0d961cdc3e684bd126213ac2d3862a838b1b2c3bc80010f6906ee3658737016a1ed20cfc6cb0e6e0afc13887048187016c06d80c3106201aa09fc0d7027d059618982ca82bb0504351832a82771a8c0b3816501fa03dc435805301ae03643088085023306ec152411183320442061c42511c502960608113014a041408c80c30c82))))) (q (q (q (ReplayFast.packedGroup 6 0x16ac3f381610f8a13ac261818f13c61a341ae82e682c3020c3e48a0b019a058437083c30e9a1ccc3d880a50d8e02d416f811112ee02cc38087a10d361eec4ce83df080105863d8873305be044405286c712ee1f7433880830f9215940b08820814b020c3e48a410e660b7c2b287b10222029422880b90fea1f74338857902c313ac3e240a58dc203340fe87750cca02944c8898c814b1b8406681fd0eea19944c880a481070abc11d86e10f62044406681fd0d8e00043ba89910106079c3b0812b02c21ccc1fa814b07820b7c3a6825f04520d4c3dd41e7819a1ec436380010eea09a411d86e103ce058604180cd03fa08ec3d886c700021dd44c88269022202cc38083b70e660d2c3a680b505fe1f1429f8296810703340fe823b0f621b1c000877513221b8439983f5016a13443a6816101061d820b0c73304f202cc38081ab0026033413481110fea179c3f584e1072e0a7417f87cb01a226643dd8161078108fe0668123049a102211dc23b0e65069e0d3860f12dd08ee268823a8083098c196800f008108ee15786c70f6202e4179811101661c043e2818f052215742f784230c4e0cf43dd411181661c0439982bf0d8e0abc3d8873301661c0415f86c70576044433286e105e61f2422880b90f8a063c27584c3047322ac1474111822202cc380873305621d3415d877512661d7a088c0b30e021ccc158874d05761dd415f86c7019a0ed406c831d054d03c621780fa81bb01ac0da80f1106102ce420827101661d84399827b01ba1b8417184d70aba1ec420a8423047100be4ff802e81671ccc08880b30eea033417a82611409044608880dd0dc20bcc00980b30eea033417a82610e9a09e411d86c7015a1f942f387eb047e01e404a834705fe0c6414c81a307e61d7a11fc0b30eea033417a8261010a0d1a11dc0b30eea033417a826105ad04460598775019a0bd448d40dd819a02cc3ba826105f603743b0834f019a050417d83c1041a041c08a81110cc1079e06682fb0436083427d84f90811037606680b30eea0bec1e980b30eea033417d83cb0e9a0a0413082ff0e66004c0f3818300b2179c3f5829903460f9c1a787cb078208fc38780dd06ed079e0598775019a0bec130834f078208ec26b81e681672904059837884731eec1ef832a819b0334399400d88a20032118c39f06c609f41e4422d82e2179208ec11d068e05c4127422382f60db2110c0a900e103360668221055e1f22110c7c50e2e0adc3a680cd0a4a004c3af8a0b108220f418f8701097607e42c182a5057a121c28081a30fdd033638b82f10d8e03343e281930446088431587b0844708c43e440cd8d8e0a0c4ea84d104720bc400987a10f0e1a6c3e284f708461ec43dd80b50002005411183df0eea1b842f385ef01061fac0d086270ec208b4044882312e60bac1b080cc856f1c5c16083c505e20c3c38083270bda1f9c18682b702550c3641e830c865702e422888b6861f2104186c7c504f21b1c15988030bda1f9c17882ff09ee0fec38084390fba19c42f785cd0bce06843f582930f6200043ba830f05ba1f2c186855f0ec220842be86e10cc60bdc3dd832b134a0102187c0b5056609e400987870d361054211812f0f7603441ef88db005617e42a0808b061d0fee15980b309a61dd4137855d069a052c3d8822908461eea1e2c2790e2e1f241e286c705661f1440182318bda1f9c11887b0878b1c5c17883c50e020c9c2f687e70e2e1f1421c83f983f220f21e2c7c90b2a0fe438b42c1878a0b021fcc7c503261f24278877504f20bc400983f9090e27e4322863f0fce17c433889dd0f6202e437081bd0ec215942a783eb0af10fe6108883c878b0ac438082b310821b1a1bcc2af0d8d058628981610a2e144c08f837885831c5c13c83f9078a17b43f387c509ee064c1fd82c113ee1f24269855d1082108c36383350f750b0613c801305360324108883d0d8e0cd416087ba852f09e414b86c687f71c5c1fc87c504f20f142f687e70e0210e40fc83fb107a1b1a1fdc279052f0cd414b87ba878b0bc41e243f984f21c5c17885f50fb60f1640087c485bb07842c1420585920ed4102810503590a3e2d3828e8553020c06341b984f60b74144414583720514154804912b50b3604282cc87470c041a6438785de26d21b5c24f0b090536125814c862b0b74147422184421b1a118c6c7144a064c17881f90446179c3f581a10b1208b600087750f96004c2ae841508461eec1ef89fb0e9a283c11842238d8e18ac110c2bf04e21c02098c3370e3a207c17d83e681770c4c502809b869208bc09c809b00f901d648c87070f521a941c380cf0e0e0e1c24382b112321ea435280751136179c2f687eb0b561f9c0c8808c80eb1c1c05d87fb0bce01d42f640bb81761c1c1c3848704f2246400987a90d4a04c42d587e7011a187448485f50ae616f2098c0bb0e0e0e1c24382791232004c3d486a50bee02342ec85db0c7a187448485730b6502360d582b104f2004c14e84e1026221e428d8223011a0f1203ac7070fd613843238531045a06ac158827900260a740988387090e24643d486a50f2616ac3f388790a36187424d8909011a13641d185b30ace01d2067c1ab090e0ac413c8013016a1b6444d84a71216034406785e70bda0dac32385ab0c26088428d804d0b49057e09382d702be) (ReplayFast.packedGroup 6 0x164c0af4203808e08340a082f50306080c10d82ff010a0c5c18980690eaa048c05480310e76133c05e80a30d9e0d1444d85e70fd60af43e182a30b46057c1d48297115a0282151c43308461032023c109008e168a10dc2f50406086c1a540478282041c02384ce8507050410f806d134a133a113c013115d082e1058366842b02fc05e84ce838b28344bc8a26831b135c0bbc0830ab905b6289807c82c70e4c1cc84fc82ab071429a410182c605dc03e40df81ea03f410b83490626038a002c0050f720336268855d0163162c04140a585f60fd2002c72f0506001437e80b1063e1d240668501014a0782066c0b1049e09cc04380050dfa0abc36182bf0506134410a853309c61ecc0c78100814b02943d940b1855e001437e828309a215742c287b313fe0b742c18501014a1d2415389db054a051c015c96d03850016292838d09a2157420a826f13fe0f34141821501ca09c4002871301be1b74226828b02a602c417f8319063e1d743a483b9005616a427187af019214bc192857f02a902c603c826f068e0d3417a809d0eba05b427183b8800b0394138826f13fe0f3403c808709a21ecc141821503fa13dc0c98101068e0d342c180cd013a025428682fd02da0fcc41381b3016200144d5410180261a4c3bf82ff06320c7c3ae8749060606342b285e70fba1fac2fe867106160a6c33682c30af2032c113844d020103361418013042a1494349877f021e033417d875d0e26159413d83390dfa09bc4ff83cd0f660f0404383c709ee064c1a6874905fe0a8c361827100b2179c3ee87eb0bfa19c4185829b0cda0b0c2bc80cb044e040621f844b02010e3615186c2867303343ae82fb0e2615941418013042a0abc36182bf0fbe179c2f687dd03421f9c33887b309ee10e42bc8339071a11c423a83690f5e100c06480d112f61d22141c45905e6033436e421593fe085414181e7071e1c4c26883ba850727fc10a85850b020a0c127852d036605dc1cb839f0db908561de8585049e09cc10a83bf89a214e21dec20702f601f40bb82150fda14d21ddc9ff03fa06cc141820702f601f40bb82150fda14da141c58512fe1604127866f0a5a05dc1d88282873f0a0c21d802309c60e7c134812d0d861cbc05682f3077208a43ae43b98aca1fe21cfc5250e5e0a8c3618271057e1bf21cbc10b047e0a0a1c7c4fb09f219ba1b1c16f0b0909d60ba8349069a160c17e823304ea027c04b825f024203f2184c2f300550a2e056872e84530bd4093834702ee021205dca270176213206dc0db02ea03ec02b8301111105661b1860b061d0236009827b0516179c3f5830b08e6225411485f90612022e045815880ef01dc04640cf80ee033a00ec0770039091603b8244870b01dc1dc437980ee1f8201cc07700710d5e03b8356831701dc0c5410180ee04020d2c0770349056603b815886ef01dc49f428780ee0a1a1b6c0770f390d4e03b8502866b01dc2ea432d80ee0e3a195c0770b7d0c3e03b8618861b01dc43142e582ee0c02040c08112790b8e109838485af01a404242cf8d62000438842c9842605dc011407780ee1caa067c4bf019d0076159801c85831564303419f8312067a015c2b3005508a61598228857b0acc19a40a785ca029a15bc2bb0f590a76159866682f311bc0bc429988de115a14bc46f08d50a3e23784688047120c01142838902008a13ec47f0045097e242802282e705cc011417782ee008a0b1c163004508fe229802282eb05d4011423b88f6008a10bc421004508561ed802284270f5c011420b87aa008a103c4630045079e22f802282df1184011416987a2008a0afc455004505460b48022825b10b40114111883e008a085c16f0045033610989ff0781024613181e8808307e4211804080ef033435f809100ee07e2066c077019a1ea407fc12b1079033603b80c18b26006600c8022812315743cd8091010710a4011407781061be442080768167292401140a58ff61714298408380ee02cc41e40778d7e01dc04186f900460294059c3bf077613443d487a509d603fa041c023010602963cd8091877a0eec009841d088e02d44de88e10f3d020e26985930f5101de3d28077142a1be203bc3bf077603fc27588a50f5100de17a815e8047020c3e48a0b019a02943b081e70f960bd418c892900461984412810b076a0d1a011c023014a1d840f387cb0632033417a8005006e01dc167403780461b8439982f3025a02943b080cd03e61ec422881e70f960c6404187c9022202cc380891100d61b1c06089d702f202540488037030618ac3e284eb0986169a01bc12d019a02943b081f705ea020c01b821f075e13f2096c0a50ec203340f981e70f960c64096813b0b0904b60528761019a0bd40934023814a1d84066812d02a2171c0114151814a1d8406681e70f960bd418c8929134a1984036812d02c20544103891082c30bd4164821682a30bd40ad83c1076a28ea096c0a50ec2079c3e580cd05ea0c6449489a50cc20cdc04187c90f6202cc38087a10d36060c39987c5098604b410581610eda19941e0874d0d8e033c112412d819a00c4101806d05ea02cc10d812d02a2011c11f420384060b220f3c0830e1d058606680a50ec205041058215059e041c08486611226163a052c0830ebe020c3e487b1022202cc380873305be029436389770bda)) (q (ReplayFast.packedGroup 6 0xab424a80bb04f60e9c06340a3825a15740fc80db039205d418f898112660a94103822f014504961b281250f8104ce42086cc81db0c641a340eb832602ec07580c705ea2812075c6170ce218840c381950026159413d88210b66139c27a817281d304d40994047808e186a00dc1ab0a62063c32685f10bf6177c44e801b00ed02c6035834c81230c041a3406585b607d2012c057012202c40d68191016203940e781cb039a06ac14981c7113617bc2e68199039a072c44d85ed0fce17bc31385cd012202c407281cf035200f42618165083a10f407680e906220d54075815702a6032c1a9832b034a12242dd8361093a00942748064835b039412080b5098605920ccc7b3033201043de419981a210640744191810612ec2ae4091816203940488191041200ca0c8c09109861f442c68776816312ec2ae8091097620f405886ce81c3079c07040918322130c0d581cf039a12ec0d18293058e07a404880570f6e0da43e0892703320fe4366419981a202d420c8590832306ac0e781cd0976068c14981c70f660fe436480410f7a27a420c80d103d2015c1b482410b21022e211826303f209ac04581e881f70d3448283c0814704b40ba807d06ea03ec171815f0146248a02bc0dd0e7602c402b40dd80ae03740414147828e25ea06eca1101ba015a078c9ff0211037639a80dd0e4a060c243841508460abc26880830e5e1cc435983df13fe06441e683d90a7214dc078858505fe0c7c18c87210e4615941408199091609c43764199838e288416040f189c601e4398857f051e0d341a381b302d60b5417a86d501e21c8a0c8c0dd0e4a060c39a826904e605ec13780bb049e1bb427b85850b06051c28082a70fe21c820c1c9ff0682088a06ec0dd0e5e0004359417784d202ea0b8c2f501750586123886480af015c392855d09a20b6202bc9d500ad0386164836a80af0384390855d130e0584398855d0e6a135c37684bb0e721cbc275858907be1cec02b80c7063209940bb858280af121c0d585590aca0a042de85f50c92272c4ba85010d66160c17f824f053e05c402b89c682c31ce42c4873b0b2605820bbc2f50a021fc405d40e18e7215744c380e112d21ce418f859306c5038639c855d09ae07242c4873b063e20e44bd8585054a08f40a3807d038607ac0078007072a0e640708359051e0dd4171405b80b61f420b9c3e307c20de20a0c50d028225fa0b2c0050f6d058e0c9849e82c304440b783630592093a0afc12d02ea03f206fc10104fa097c10380de82930c1c14d41418b060524147411387d616ca010c5610ac60c3a00dc01b0042075a011c175025a036c1a4834f063e0c74180809f004611b412f409b81360d1a05dc0bb022603940a0871d0e260004167841d0e16057c375881f09a60584386858b0e3e0c7c2e18933078e0a941e6809d0da6041c136416182261c4c0a0871d02be1bac45a870b017604dc2118714826f107409b415f8e16044c15f81c70e2602d407282cf02821c7405d875909a215742118715133618a42f8862b11960bcc15486d28283164c05d4137803a266a08ac1ab044d02ee08a81130d0204dc041855d09ae07e4375871909d61c2c38982bf0eb2187405a80cf0c8a1c342f887f50522031c16a80ba826f1c74094c4d102ed045e18f893302f6081c2c2411582260394167871282271ac40898115025a16543888117024707e42ae41178e32121c08986b110821bac2618115025a14940ba81170e1a036c1ce870b13c618ec32381230b121c7a091c12d063e071413a411789d6162438f870b00d20ac412841158b26044e358842f13aa1c72084c1010699041e0c181dd13e20052082c34d068e042c17e40f18aca27aa073c3650172212206ec5970259030e4b98431066a117201ac045006a0b1202dc4270e75015613d80e68007000c02a805b0186135c21781c909e5024e13d8314810b16243e74003810a000c04980f08007000c0da80dc80070214001810507e20d0c15540dd81b20a8443a807c810b021406e40e785b6224a049c0e703be0f7202ac09300aa06fa049c211012504160f280e781ba01541d140df842601f2011c1730426008a05bc0910716022e0d180c9044d021e1f280d307fd021612d806a80df039c04580e880db0894035406985aa0d3c1a4824f0632099c17080c6808f0b7c179876f0ed2004437440318a1214a2014c0b706c219a40c840278b4e1fea008c2f50282009c1ca839903ee004433984cf00da05840188029008e01a403786cf0532037a037c7b90282009c1ca83990022133c0fb806d02c20664384873b05ea09343e8818309ba05943aa86a9019e0e241298a3880d3045c10640478282009c1ca83990022133c0fb806d02c20bd412684f90fae00c431185930215009e17a8047040a021408980270b4604240d680690599009e0a0806f0252041c08284cf00620ecc013821f03e60eac050807c810b011c17a8623041a042c09b83c1022a04240f985a3043a2332023c2f5008e08340af83b10b4610cc04281c105ae048a042c15f0762168c3c0823f008e08343dc843b028202a410a873b0d9e10741a287810eaa09e400982f50f2e1f440b1853d1496266438482ff010a063c04383a50bea0dda0afc2f50406171c042828304d21f5c0af85a30b2608fa0afc2f50b8e021414182690fae) (q (ReplayFast.packedGroup 6 0x20c2ae805b03f1023619b800311ad01fe00187d680f30bcc22880b904710186125818900c101ae085800880cf031c0c781b8808b15b43a1400980ae000c37380790da21b8c35e808d00d6019c35682bf008a0304261801313c6121c31d86450c8e17c40e28008808b01e436880670d5a0afc371808d00d6000c37384eb0d7a1b5c04c807f11220a141218044813307e404ac55d00da020a033c6e3011a000c37384eb00f21b4403380950dae0ac413c823707f10256035808d000601a4051408d8db6000c2ca86e680ff1b5c13c80790da2000c373891d12561b8a03dc1ad039501e60c6806d800601a2035c6e900061624373406785e200dc48e404582e203b201fc45b0023226414e400785221fd40c480110ed1001605a82b30119000e292800700660abc00286530252059406686cf0f86015c09b8002806b162c096402f89ea0d7c2278333093900ae06a8148803f0b7c02b401b89ee005200bc487031e20d415b4005800a149401980078b2e04a2002c33713fe007c28081e1000e09cc0bd826f049e00bc2c2813b040e0abc00280dd06920b5400b806b00560ac400d402b8dfe27043574007800e007c0f089ff055e00fc00280dd0ca60f340e4803500561abc37f81370ddd005e2bd85250005001e06e89ff007e134400f81e1066e15ec29283cd000e0f6429c84e30c3a18ec3238017000500fe268808301be0384105401b897e003c33c801a803f160c191824f02f6134412e400f816a129c01f818f019d002602c80c6800f037402283370af61494003800301e1001e00780670e06001c00286c9057e004c022892100fe002404a81ab09a20f3c1b3811f0a72140428984e303220ebc06f88f505e20e0c223835b134e0da432485490951001e0228921001e1b24002801f00fe001c004401f866e15ec29280030e9e045c036823b003d001e04a807b001e001403386c900f213440c880670a4a057429c8169075a00bc003409583c204ac08f407b80f601b203fc58503ce119409b87bc80f31c0c0d588f50db2034421187bc80db003c0028045066e15ec292834702120b54001842300d5019e02288b509a60d344ff83cd082a03741e08095013a001437181ef020e07b2022c24f0642011438188b503060dbc01a4045849e003c0d8831f0e9e0c64063828105fe1b2415c887f0bea1f6c06e82410fe9003e07f811d05aa011417f8067063e1c0c3a7800f01b9019e07f84d300fd003e3ad800e808b27fc058400f8562071c13c832700ce1fec14481770482001408e851f02a61af2003c177000e06ec0b881b5027a0a3c21b8824800f031c16f8007001e05dc0be8153008a052c03680790dfe1fec2f38647002e0f3203cc27900f2247c35680e702c901e64e0816480db1ef437186c9083602b4184404582ee0d34191824f008a0f64050406b8f7a27043644045849e05dc0224007801e05dc0be8153052601ac1a68323049e001c022c099077d003e1cc8140800f003c07180f5018a24040038044801f003c0ce804583f60692001c033008a000c036802b863e0abc4ea82a70b0a101c0c18147054a27fc015406d8e12011c3e8818f055e2754367800508460afc05a8447041e1f0a001c033008a000c13788b504e21054002844700da1b3c02380b506f6172c0a280f300060c0415380fb069a04e40bc406d916a09bc0018183126627fc1e3836f139a00d40bc404580661d54036826f116a060c4ff836f079a00d603c833b008a00d4509406d8e9e1d54019816500da03bc15786b481df1bbc0c780e5057e18ac2f785ed09a2189c4cd874b0846010444683d9005d01b616a82f3005901a62c585970b261f5c034875300660594223873901d604143e7891900da0dfc4c0845b01de1b3404986e70382059c17882ad131615944e740ef890e004c2238793020a107405a82bf12ce0e941af86490b9618dc0e28157018e0b7c1dc82951486139c1f081c1070a03bc373406d81d62464019831f0e72004c0b28447020a0fe4366841d016a0afc1d281f90c5a15741538585080e032422d88d480d3164c2c587d70e72165c019816501d604143e78075039a01b40aa80690ff5073607587cf00ea0a4c366813702db01043e041558f9e03ac03a81f90bce1fac08282b10aba10bc04586cd026e1f02082c0eb0e0d005e26883d90362005c29b40a182aa02840b640bb83fa041202dc1fd00b5004600880ba82ab055405d41cb845202ea052c0a5017502060fe8080806f00dc05d415d82ba02ea093c127017507061e180ba837f0edc05d41bd876a02ea0dac911017506ce12b80ba835b098405d417d82fa02ea0d2c2190175066e0fe819a833307f417e419189f602ea0b9c2670175054e17d80ba826b0be405d4133809a0922075c0eb0ef604c62cb818c81d704cc39c8165026203ac19e89890f8103ae09882f30f9e043c0b280b501ca0cdc3c986a50c5217c414e875306e209c424383870c56207c07541318dce06340728271037a031c0b280b5088e0b7c1dc858b0fae2364098409381261d4c3e78125885e054a049c7cf0ef6000c383818f026a02e409286290be2024c0638373006e1f0405d841711b2005209ac0b9021e05cc00187070f9e0bcc228813482e71f3c3a9812d02a715740fc884100e904d6096855d02ea036c0fc87c1090e0f7c05187d70abe) (ReplayFast.packedGroup 6 0x11c17984510a3e02e42f385ed0fd616ac04180810d9200743de80d1010b0b2407c81348103020c00187cf066e1cd440d803707f21d8c26081ab01de03d4064852703b101260b8814102020452023c06d00d2012402380a902621dda024c06d028e1c0c024873500061f3c15d8777057e1b24023812d0b1201f609c811f0212048c0408349046601f404f809704be04840af404980d201b40238049010a02a60358109069a0fc40948134810b1ddc0988049808e052408481470e6a23d438180030f9e026412587630fbe17b42d580830aba12ec2ce4047800602143a78735008e287415986c90006033c26b80b2808f1d3c023806d031a012204cc06b021604dc1a44049828e000c46c87cf0d921cd417882790f66250c2f685e3048203843bb806b0d3e1c0c47a824b03fe07c404180490ec603d4002843b01321ef2024c10b026e0b2a023c1450e9e012403680470e6a051c17880a90fca17b42f185ab017e02f43018147016612ec42080bb89e21cd4178870311ea066c125814d030207fa024c74f00061f3c2c980030f9e1ddc09c8147025a02cc07e80f70976012447c8137018208b40f180f90175030639a870311ea030412585dc8013008c004414780da051a093c02302720d3c1a481270379051e0a38149828a1dda0a3c023027a000c3e78589004601ac09381bd069d051600188ce822b042c09a834b025206f205bc11101a202da080c11502010506085812a803b02d400e413b821604d200ec01d131d037606e80da812306fc172813c801306fc004813b037a024209ec347069206cc0804123821204aa08fc1090699046e3ee811a823b19d433885f1023718fc496400781a2001a08cc19311ed03e6093811f00f9036e08481348133034413e405380a60352046c18f10be1a32013c18f004d0226083812a80a7014c3bb407781b601da029c09900a501de083823480a7022435c812d027a1bcc392818f0066130c2758079011a048c4f1863b0c8a1fac2f885df00ee1574029858901f202a44658757020e08d4152811b02fe0b4a07cc0f901fa03dc0e4838106fa035c06c84ed0cb2047408c405380a602fc07e40778e4a1a3c39f82b504f2095403b412381121ae40968122811300cc2758725027a1bcc15f80b5031e00cc2c9808301121dcc0a0828d0bda1f9c30e812282831c94019827b04f21d5c0a0873e811304f437980330e4a0afc05a818f09861dac347841912ce0d841af8051051a0a442a585b10c86189c2bb898e80a3106405a818f0986004c2f385ef0bda068431387e7011218742d8836d00a20d5a0a0c58901a2041c09a412f861a19dc097806e827b02640c64117822e04d2087c10f03310436087810c8013056c00440bf817e0022090c121001104ee0b580088273059c004413785ee002205ec0bd0011046e08d8008800f160400341358b0a001a095c583000d04a61038006824f0c8c003411f8642001a08ec32f000d045e1988006822b08ac003410b8632001a084c31f000d041e194800680ef063c03b40ff8a92062a061c5d7018501be4af806e81f7145408240058002001200bc4bf002d03d616f83b881e70bc40cf40f1883227aa00ec4190039019613d806480870acc02140c58ab60312015c55b00550186177806081d70d440ac407581d601d2056c2bf015903be1588114810f156c04340ed82e2049a073c0eb1231035606a877081c70284070c00101a9037e00186a481bb079c003403d80061e4a01dc03b007a089c34340db826a002206ac003106d03460b78006819f164c3e740ad815a0172066c6c909861b32062c279004a0afc05a80d108321b640e885f281830bc419340b180061b3435786c30d92130c03c40af889e13d42bc40a5815e0a2a051c48909d21262050c595013b000c366400b816a10641ef800b116d026e08289f90e0502662c98032812b162402d401b8326006a01ac58d00061dec0498009006a157425d816702e6025c04f84f70b160bc407e825f015210ec11c408d82a2002203fc89d0ff602a416a80fd11f203da034c589008f000c3e7403f8b12003600187b6800f000c034873b000e003415986cf05622944059400d801a12ec04a400d801a1ee2011c153001100363e8800d0d9e008c05980030fae13ac39d8047000e09e4528823703f10036011818d000e1cec023829d0bda1f9c006800900021df408580b501ca000c3eb82930e121f4427589e3031e08e421d804101061f0c01f827c801b1f44000877d0e7602d400187d700fe17bc3ee86710c4e003420e804709d6114403c83b9031e064c3b4807b0e11003639d80b500061f5c39d804709d6003203fc73b000e011c3f2405b80060412003c05b000e000c2c9810480b7001c0c68708800f1d5401180070e76000c02382d1014a00243dc80b908a201fc02d8769144e0c4c0b8809b109901fe39d804700061f5c2ae84bb0fa2063c275823880b71cec20a812d02221b3c3e182bf07be0a52003c0070047000c46640078e76008c367808d00fe00243dc80b50efa000c39d82bf05e2001c2f687e70131008e3dc808d00fe002439d877d0026008c09682f701b61da43e1827b0aca0f7c00180b303f2016c51487d080ff01fc04e86cf0e760624292873b09e201a405987b9097601e43e8409d8e760afc00180ad00ba17b43f380690133)))) (q (q (ReplayFast.packedGroup 6 0x3cc051844301d500960728003002a1144018800b02d9004600a84f70326004437e86af00f212ec059401184f2005427b819305de0ac411b8010800f001402b8003000200541798025000e1bd433e86fd0dde1bdc22880b90212017c09e86ff02e2031c13d85650d5600bc078891e800f015c1798003031e001c15f80a5052217bc2f686270fce00643a987b700be11444c787c08033278c00c400780060cdc00380378062024c04e4031831e130c2758078800f1b0c3a48175023e001c0de402580ae0bcc0018001002a09e401286f50cfa1bf437b8451017200bc35782b3001603d437f80c701a204ea017c0b908a2000c0828013006e02cc06384bb0aca1aac4108187032a19ac33886470c2e18fc20281f901fe154a012c29300ae0bcc0018001002a1fec2f78627004a039401787b700ea010419e87c0805f0ac414982f30ff6179c3f5803b0bda1f9c0c78013098613ac4fc88f7092e13941d080490886031c19a85eb06160cac122804d1165009602b800300020cdc012809d004f024c3db402580ae005417987fb0bda1f9c0c784eb13f200461fc80b0800b015c0028001002a000c00880250dfa041405a80990106031c2ae805503f100960088057000a000400a82bf004a003404c80c700ca0062012c0570022001400bc2bf002a064c178862b0bda1f9c21c80188023015c0098011000a000400a802505e2009c00b80830aba02640fc80c7090e278c02a827b0aca18ec08982ac802f000c00086af002e1bba013c00300021b0c00b8748804b000c000809d0ea6005e096807c8023015c00b82b304f20054002819305e213dc40185ed0b561f9c32580110dfa003411b84c30496012c0fc816302660c6c11881428023005400284f7032609e415988030bda1f9c2ab85e70fd60bc407280030526000419b80250136010437f8011112a116c17f8134804b02d413c82b3100617b43f385ef0c4e179c3f584f705e203940018193052608dc02080250f8203141ef84190022028c07480c2804b02d413c82b3100617b43f385ab0bde17342f387eb09ee0bc40c984c30156012c08c8163030a04cc0d483ef025d005e002800300ae09e400a819305e213dc00b86af0d76027436182b1064e0334013824b050a023408d85ed088222cc1b086550fce0db42cd8030802f020c00a84f700ae0bc400182790326004c000806b07f20264243837f018e12642b2863b0c8a18fc2d985f10ce201fc038857907d61bf2002c0150002005c002802500ae02d4072802300d6000c00487530dde1a1c3a08a21022a13ac0c784c3018e0c0c02c86ab05be113c046823706c20104028874a804b00243a44005802e000c02b800100d6008c0728293022a031c16f8015004a041406f87b7001e00140b640258002009406881110109009600a84eb00ae000403580230526045406382df14420cdc01786fd0f5e020c2618027004a10ec17f834b037a04a413e402f89d60b7c13c8013016a25dc01580f50bce17bc2f686ff0f061a5c220844f0fd617343f3818f098602342f5830b10d2061427283ef00de032c1bc402b802602d40cb8004804b0af41c885f50dfa1f6c3fd40178002005c093802180121ad200bc001004601ac00a8057002609e401086af123e19e404e86c30562130c2758115018e007c2b28059023a23dc04682370bce17b4057843b08820fbc1ae836107d206842d58045050e020c173827d002e1b12010c1270001005e22d8086800300040988052800f04a408b40018042014c06a80010142014c00b8053000e009406a821701a2005402b80030b2a00ac2f387eb005e17443a9402f80ea07e405b402580a6005401280068057063c0db402581aa04b402b80130006063c2ca87c1036e0f7c2f38647004a1d4c2ae84bb03f2121c03180c70112041c4e84025817211441ef818f036e17bc31383f705da17b43f387dd0ce200bc2d685e70fd617c42ca803d002609e4015803900f21aac41080250ac615843368227065a0cfc06985d3020500e6248856f0b8100c62da864f009e01cc0478030800f001c010c6f30b2a016a003c053000e005e15d8056800f001c0718052800f015c06a80150006014c00381af09ee04b42ca8105002e1d4c2ae81f902c209dc0d180c7020e0a9200bc105032613dc17480a704f214842f385ed0fba1fac2d585e30fce19c40458201005e1f040158017004a19b40e983050071005e0ed81d5035200e2003c05305d204b400a800301aa00842ae84bb03f2121c03b80c704f616543c986a5020a039c00b823700c60d7c1b084e707c20f7c1f6830f0f8209fc280800680430e6c00a8595024900560368069031a05240108109066e1c0c0238735002a0afc364881b0166047c1a482a5054e037409180d901ae09640de810d02fe0b4c08740158292008402f87bd008e1cd43d980b908a2000c3e7870305e6020447a88d900ba0054355800b06b617b420a87630d92176c2f1855d144e0fe425d8123047a02ec0e14081804205243d9805f0f7a0f7c023873501721144084833705e602440b88763052a1064364881b054e047c06c81bc80bf034406d4021943a1d3c3818735008e0bcc3c580030f9e1ecc228851f017202042f785ed0fba23d446c824b0c4e178c3388821040201842a2805f004216641fb4081943a1d3c0a487030e6a) (ReplayFast.packedGroup 4 0x2c0b8800d000601ec02b80910dde00c43a9400d88a200042c68015052600340e3800300ae00dc018800f003a05b2006c0950001002e00a8001018e00342288057002602e4018806701ea00f406f809d0bce17bc2f684e709ea191c31387e7067a020c2ae84bb03f200a424382eb07c20f8c005400d802a114402b80b901ea13ac02d400b86f20cd40d34007800e16240004007800200542c68057000e13dc2af805b0016027405687dd0ce220840064007801a015c02d806d000e005c1fc809c800f00042c6803300ae016c036806b00060bc42af8015032610e400382ad0c8a005c21d85f1013a04b4008855d04be04dc1c080c70442057a008c001002a04e41a4834f006a0c02003c7b7000e1ce2005c003004d00060368000800f01d43a9400580061d4a000c18d000e015c0028001002a0044012800b0dfa1bbc00d805f08321bfa005c4f705de000c05682bf0bda1f9c00c87530f6e017c228800b0f8100960028057000e004400a84f70326000c0008337004a01e401b837f07f21aba012c0030d861d240ba80b302120d24152812b054e03740878259029e04fa008c01509ee064c1778003052609e400880e50566010c2f685ab0bc61f9c01286fd0136114400580410dfd009600a84f703260bbc11b8025001a130c02580610e8e)) (q (ReplayFast.packedGroup 2 0x160008095000e00042c68053000a015c001817501ca00540c78037004600241a7813d04860bfc2c480fb07f10016000858d00a6001c005800500d603b2002c00700021634029800b004601ac006800900ae000c00a80c7003e162404e800500ea010401587c0801b06b41a7400b800216340298007002a) (q (ReplayFast.packedGroup 1 0x254004800700ae00042c680530006001400a82b1057e00dc01040098002025400380010b1a014c02b80e50006001400a82b1006e008c00485890059) (ReplayFast.packedGroup 0 0x858b000600fc00040038002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2264376 : (runProg 6 (evenMask 217) (s2264376,get4 s2264376 0) p2264376).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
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
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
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
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h58 h62 h64 h90 h92 h100 h122 h123 h124
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u126 := (R u124 (R u122 (R u121 Z2973 121) 122) 124)
  have u114 := (R u124 (R u122 (R u121 Z2974 121) 122) 124)
  have u106 := (R u124 (R u122 (R u121 Z2975 121) 122) 124)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2264376 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1102,Z2194,Z3611⟩,⟨(R u71 Z330 71),(R u57 Z1248 57),(R Z2485 u128 128),Z3901⟩,⟨(R Z621 u5 5),Z1554,Z2806,Z3992⟩,⟨(R (R Z859 u89 89) u113 113),(R u100 Z1863 100),(R (R (R Z3258 u123 123) u125 125) u128 128),(R Z4086 u106 106)⟩⟩,⟨⟨(R u1 Z43 1),(R u7 Z1135 7),Z2256,Z3707⟩,⟨Z386,Z1384,Z2594,(R Z3928 u114 114)⟩,⟨Z697,Z1588,Z2857,(R Z4017 u90 90)⟩,⟨(R (R Z916 u90 90) u114 114),(R u37 Z1910 37),Z3325,Z4118⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1177,(R u62 Z2335 62),Z3780⟩,⟨(R (R Z489 u90 90) u106 106),Z1411,Z2654,Z3950⟩,⟨(R u71 Z745 71),Z1627,(R u57 Z2922 57),Z4036⟩,⟨Z964,(R u101 (R u71 Z1988 71) 101),Z3385,Z4143⟩⟩,⟨⟨Z267,Z1219,Z2414,Z3841⟩,⟨Z541,(R u62 Z1509 62),(R (R Z2748 u113 113) u125 125),Z3973⟩,⟨Z791,Z1732,(R u62 (R u57 Z3110 57) 62),Z4058⟩,⟨Z1003,(R u57 Z2070 57),Z3530,Z1003⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1107,Z2205,Z3632⟩,⟨(R u7 Z335 7),(R Z1310 u58 58),(R u57 Z2493 57),Z3906⟩,⟨Z635,Z1564,Z2832,Z3998⟩,⟨Z875,(R u100 Z1868 100),(R u64 (R u62 Z3266 62) 64),Z4090⟩⟩,⟨⟨(R u65 Z64 65),(R u7 Z1143 7),(R u124 (R u100 Z2266 100) 124),Z3715⟩,⟨Z440,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2620,Z3937⟩,⟨Z702,Z1592,Z2882,(R Z4021 u90 90)⟩,⟨Z922,(R u101 Z1933 101),Z3334,Z4124⟩⟩,⟨⟨Z141,Z1194,Z2342,Z3786⟩,⟨Z493,(R Z1494 u89 89),Z2680,(R Z3954 u114 114)⟩,⟨(R u71 Z751 71),(R (R Z1655 u92 92) u128 128),(R u57 Z2926 57),(R Z4041 u106 106)⟩,⟨Z973,(R Z2033 u36 36),Z3432,Z4149⟩⟩,⟨⟨Z287,Z1223,Z2430,Z3868⟩,⟨Z570,(R u62 Z1513 62),Z2760,Z3979⟩,⟨Z797,Z1765,(R u57 Z3117 57),Z4064⟩,⟨Z1019,Z2122,Z3564,Z1019⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1119,(R Z2221 u123 123),Z3645⟩,⟨(R u71 Z362 71),(R Z1314 u58 58),Z2547,Z3910⟩,⟨Z675,Z1579,Z2839,Z4002⟩,⟨Z880,(R u101 Z1889 101),(R u64 Z3274 64),Z4094⟩⟩,⟨⟨(R u65 Z69 65),(R u71 Z1163 71),(R u37 Z2278 37),Z3724⟩,⟨Z454,Z1396,(R (R Z2641 u113 113) u123 123),Z3941⟩,⟨(R u7 Z722 7),Z1598,(R Z2906 u128 128),(R Z4026 u90 90)⟩,⟨Z945,(R u101 Z1939 101),Z3341,(R Z4133 u106 106)⟩⟩,⟨⟨(R Z164 u36 36),Z1201,(R u62 Z2348 62),Z3823⟩,⟨Z503,(R (R Z1498 u89 89) u125 125),(R u124 (R u100 Z2690 100) 124),Z3960⟩,⟨Z770,(R u37 (R u1 Z1666 1) 37),(R u57 Z3010 57),Z4045⟩,⟨Z986,Z2051,Z3446,(R Z4157 u114 114)⟩⟩,⟨⟨(R Z296 u69 69),Z1227,(R u64 Z2438 64),Z3876⟩,⟨Z577,(R u62 Z1518 62),(R u62 Z2768 62),Z3983⟩,⟨Z801,Z1817,(R u64 (R u62 Z3161 62) 64),(R Z4070 u106 106)⟩,⟨Z1023,Z2135,Z3570,Z1023⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1125,Z2227,Z3665⟩,⟨(R u71 Z367 71),Z1363,(R Z2563 u58 58),Z3924⟩,⟨Z683,Z1583,Z2850,(R Z4011 u114 114)⟩,⟨Z902,(R u101 Z1901 101),Z3318,Z4102⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u71 Z1171 71),(R (R Z2325 u105 105) u125 125),Z3763⟩,⟨Z459,Z1402,(R (R Z2646 u113 113) u123 123),Z3945⟩,⟨(R u71 Z736 71),Z1609,(R Z2911 u128 128),(R Z4030 u90 90)⟩,⟨Z952,(R u37 (R u7 Z1962 7) 37),Z3372,(R Z4139 u106 106)⟩⟩,⟨⟨(R u100 Z186 100),Z1212,(R (R Z2380 u106 106) u126 126),Z3830⟩,⟨Z525,(R u62 Z1504 62),(R u37 Z2703 37),Z3964⟩,⟨Z782,(R u101 (R u65 Z1692 65) 101),(R u57 Z3014 57),Z4054⟩,⟨Z995,(R u100 Z2056 100),Z3508,Z995⟩⟩,⟨⟨(R u71 Z320 71),(R u57 Z1239 57),Z2463,Z3895⟩,⟨(R Z596 u92 92),Z1534,Z2783,Z3988⟩,⟨Z806,(R u100 Z1853 100),(R u62 (R Z3183 u58 58) 62),Z4074⟩,⟨(R Z1072 u69 69),(R Z2143 u58 58),Z3578,(R Z1072 u69 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1103,Z2195,Z3613⟩,⟨(R u71 Z331 71),(R u57 Z1250 57),(R Z2486 u128 128),Z3902⟩,⟨(R Z625 u5 5),Z1555,Z2807,(R Z3993 u114 114)⟩,⟨Z864,(R u100 Z1865 100),(R (R (R Z3259 u123 123) u125 125) u128 128),Z4087⟩⟩,⟨⟨(R u1 Z45 1),(R u7 Z1137 7),(R u124 (R u100 Z2257 100) 124),Z3708⟩,⟨(R u65 Z415 65),(R (R Z1388 u89 89) u92 92),Z2615,Z3930⟩,⟨Z699,Z1589,Z2858,(R Z4018 u90 90)⟩,⟨Z917,(R u37 Z1911 37),Z3327,Z4119⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1182,(R u62 Z2339 62),Z3782⟩,⟨(R (R Z490 u90 90) u106 106),Z1469,Z2660,(R Z3951 u106 106)⟩,⟨(R u71 Z746 71),Z1634,(R u57 Z2923 57),Z4037⟩,⟨Z966,(R u101 (R u71 Z1997 71) 101),Z3386,Z4146⟩⟩,⟨⟨(R Z269 u5 5),Z1220,Z2418,Z3854⟩,⟨Z545,(R u62 Z1510 62),Z2753,(R Z3974 u114 114)⟩,⟨Z794,(R Z1734 u36 36),(R u62 (R u57 Z3111 57) 62),(R Z4059 u114 114)⟩,⟨Z1015,(R u57 Z2074 57),Z3531,Z1015⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1109,(R (R Z2217 u105 105) u123 123),Z3635⟩,⟨(R u7 Z339 7),(R Z1311 u58 58),(R u57 Z2497 57),Z3907⟩,⟨Z637,Z1565,Z2833,(R Z3999 u90 90)⟩,⟨Z876,(R u100 Z1869 100),(R u64 (R u62 Z3267 62) 64),(R Z4091 u114 114)⟩⟩,⟨⟨(R u65 Z65 65),(R u7 Z1146 7),(R u100 Z2267 100),Z3716⟩,⟨Z444,(R (R Z1392 u92 92) u123 123),Z2626,Z3938⟩,⟨Z703,Z1594,Z2886,(R Z4023 u90 90)⟩,⟨Z926,(R u101 Z1934 101),Z3335,Z4125⟩⟩,⟨⟨Z155,Z1195,(R u62 Z2343 62),Z3789⟩,⟨Z496,(R (R Z1495 u89 89) u125 125),(R u124 (R u100 Z2681 100) 124),Z3955⟩,⟨Z758,(R Z1656 u128 128),(R u57 Z2927 57),Z4042⟩,⟨Z974,(R Z2034 u36 36),Z3433,Z4152⟩⟩,⟨⟨Z289,Z1224,Z2432,Z3873⟩,⟨Z571,(R u62 Z1515 62),(R u62 Z2764 62),Z3980⟩,⟨Z798,(R Z1787 u36 36),(R u57 Z3118 57),Z4065⟩,⟨(R Z1020 u92 92),Z2124,Z3566,(R Z1020 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1120,(R (R Z2222 u105 105) u123 123),Z3651⟩,⟨(R u71 Z363 71),Z1341,Z2551,(R Z3921 u106 106)⟩,⟨Z679,Z1580,Z2841,(R Z4008 u106 106)⟩,⟨Z882,(R u101 Z1891 101),(R u64 (R u62 Z3278 62) 64),Z4095⟩⟩,⟨⟨(R u65 Z70 65),(R u71 Z1165 71),(R u101 Z2304 101),Z3752⟩,⟨Z455,Z1397,(R (R Z2642 u113 113) u123 123),(R Z3942 u90 90)⟩,⟨(R u7 Z723 7),Z1600,(R Z2907 u128 128),(R Z4027 u90 90)⟩,⟨Z947,(R u101 Z1940 101),Z3351,(R (R Z4134 u106 106) u114 114)⟩⟩,⟨⟨(R u100 Z182 100),Z1205,Z2359,Z3824⟩,⟨Z509,(R (R Z1499 u89 89) u125 125),(R u124 Z2691 124),Z3961⟩,⟨Z771,(R u37 (R u1 Z1672 1) 37),(R u57 Z3011 57),Z4046⟩,⟨Z991,Z2053,Z3449,Z4158⟩⟩,⟨⟨(R u7 Z305 7),Z1228,Z2439,Z3877⟩,⟨Z579,(R u62 Z1519 62),Z2769,Z3984⟩,⟨Z802,(R u100 Z1849 100),(R u62 Z3167 62),Z4071⟩,⟨Z1051,(R Z2140 u58 58),Z3572,Z1051⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1126,Z2230,Z3670⟩,⟨(R u71 Z368 71),Z1364,(R Z2565 u58 58),Z3925⟩,⟨Z684,Z1584,Z2853,Z4012⟩,⟨(R (R Z912 u90 90) u114 114),(R u101 (R Z1904 u69 69) 101),Z3319,(R Z4114 u106 106)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u71 Z1172 71),Z2329,Z3775⟩,⟨Z460,Z1405,Z2647,Z3946⟩,⟨(R u71 Z739 71),(R u64 Z1610 64),(R u57 Z2919 57),(R Z4033 u90 90)⟩,⟨Z954,(R u37 (R u7 Z1971 7) 37),Z3373,Z4140⟩⟩,⟨⟨(R u100 Z187 100),Z1213,Z2382,Z3833⟩,⟨Z529,Z1505,(R u37 Z2710 37),Z3965⟩,⟨Z787,(R u101 (R u65 Z1698 65) 101),(R u57 Z3015 57),Z4055⟩,⟨Z996,Z2057,Z3509,Z996⟩⟩,⟨⟨(R u71 Z321 71),(R u57 Z1242 57),Z2468,Z3896⟩,⟨(R Z597 u92 92),Z1540,Z2795,Z3989⟩,⟨(R u65 Z840 65),(R u100 Z1854 100),Z3211,Z4075⟩,⟨(R Z1075 u69 69),Z2170,Z3579,(R Z1075 u69 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1105,Z2201,Z3616⟩,⟨(R u71 (R Z333 u69 69) 71),(R u57 Z1251 57),(R Z2487 u128 128),(R Z3904 u90 90)⟩,⟨Z628,Z1558,Z2811,Z3994⟩,⟨Z868,(R u100 Z1866 100),(R (R (R Z3260 u123 123) u125 125) u128 128),Z4088⟩⟩,⟨⟨Z61,(R u7 Z1139 7),(R u100 Z2258 100),Z3710⟩,⟨(R u65 Z418 65),(R (R (R Z1389 u89 89) u92 92) u123 123),Z2616,Z3931⟩,⟨Z700,Z1590,Z2859,(R Z4019 u90 90)⟩,⟨Z919,(R u37 Z1913 37),Z3328,(R Z4120 u114 114)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1189,Z2340,Z3783⟩,⟨(R (R Z491 u90 90) u106 106),Z1470,(R u124 Z2678 124),Z3952⟩,⟨(R u71 Z748 71),(R Z1653 u92 92),(R u57 Z2924 57),Z4039⟩,⟨Z969,(R u101 (R u71 Z1999 71) 101),Z3388,(R Z4147 u114 114)⟩⟩,⟨⟨(R Z271 u5 5),Z1221,Z2420,Z3861⟩,⟨Z546,Z1511,Z2754,Z3975⟩,⟨Z795,(R Z1735 u36 36),(R u62 (R u57 Z3112 57) 62),Z4060⟩,⟨(R Z1017 u92 92),(R u57 Z2080 57),Z3545,(R Z1017 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1111,(R (R Z2219 u105 105) u123 123),Z3642⟩,⟨(R u7 Z340 7),(R Z1312 u58 58),(R u57 Z2499 57),Z3908⟩,⟨(R Z647 u69 69),Z1566,Z2834,Z4000⟩,⟨Z877,(R u100 Z1870 100),(R u64 (R u62 Z3268 62) 64),(R Z4092 u114 114)⟩⟩,⟨⟨(R u65 Z66 65),(R u7 Z1149 7),(R u124 Z2268 124),Z3718⟩,⟨Z452,(R (R Z1393 u89 89) u123 123),Z2627,Z3939⟩,⟨Z704,Z1595,Z2888,(R Z4024 u90 90)⟩,⟨Z932,(R u101 Z1935 101),Z3337,Z4131⟩⟩,⟨⟨Z158,Z1197,(R u62 Z2345 62),Z3792⟩,⟨Z497,(R (R Z1496 u89 89) u125 125),(R u124 Z2682 124),Z3956⟩,⟨Z764,(R (R Z1657 u92 92) u128 128),(R u57 Z2928 57),Z4043⟩,⟨Z979,(R u100 Z2048 100),Z3437,(R Z4153 u114 114)⟩⟩,⟨⟨Z290,Z1225,Z2434,Z3874⟩,⟨Z572,(R u62 Z1516 62),Z2765,(R Z3981 u90 90)⟩,⟨Z799,(R Z1788 u36 36),(R u57 Z3123 57),Z4066⟩,⟨(R Z1021 u92 92),Z2126,Z3568,(R Z1021 u92 92)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1121,Z2223,Z3661⟩,⟨(R u71 Z365 71),Z1358,Z2560,(R Z3922 u106 106)⟩,⟨Z680,Z1581,Z2843,Z4009⟩,⟨Z884,(R u101 Z1892 101),(R u64 (R u62 Z3279 62) 64),Z4096⟩⟩,⟨⟨(R u65 Z71 65),(R u71 Z1167 71),(R u101 Z2311 101),Z3756⟩,⟨Z456,Z1399,(R (R Z2644 u113 113) u123 123),Z3943⟩,⟨(R u7 Z725 7),Z1604,(R Z2909 u128 128),(R (R Z4028 u90 90) u114 114)⟩,⟨Z948,(R u101 Z1941 101),Z3352,(R Z4135 u106 106)⟩⟩,⟨⟨Z184,Z1209,Z2370,Z3828⟩,⟨Z512,Z1500,(R u100 Z2692 100),(R Z3962 u90 90)⟩,⟨Z775,(R u37 (R u1 Z1677 1) 37),(R u57 Z3012 57),Z4049⟩,⟨Z992,(R u100 Z2054 100),Z3456,Z4161⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1231,(R u64 Z2447 64),Z3879⟩,⟨(R Z593 u92 92),Z1528,(R u62 Z2770 62),Z3985⟩,⟨Z803,(R u100 Z1850 100),(R u64 (R u62 Z3172 62) 64),Z4072⟩,⟨Z1054,(R Z2141 u58 58),Z3574,Z1054⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1127,Z2236,Z3689⟩,⟨(R u71 Z369 71),Z1365,(R Z2566 u58 58),Z3926⟩,⟨Z685,Z1585,Z2855,Z4013⟩,⟨(R (R Z914 u90 90) u114 114),Z1905,Z3321,(R Z4115 u106 106)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u71 Z1174 71),Z2330,Z3776⟩,⟨Z467,Z1406,Z2648,Z3947⟩,⟨(R u71 Z740 71),(R u64 Z1615 64),(R u57 Z2920 57),Z4034⟩,⟨Z958,(R u37 (R u7 Z1973 7) 37),Z3382,(R Z4141 u114 114)⟩⟩,⟨⟨Z188,Z1215,Z2406,Z3835⟩,⟨Z538,Z1506,(R u101 Z2729 101),(R Z3971 u106 106)⟩,⟨Z788,Z1712,(R (R u124 (R (R Z3103 u92 92) u123 123) 124) u128 128),(R Z4056 u106 106)⟩,⟨Z1000,Z2061,Z3512,Z1000⟩⟩,⟨⟨(R u71 Z327 71),(R u57 Z1244 57),(R Z2482 u128 128),Z3899⟩,⟨(R Z598 u92 92),(R (R Z1551 u90 90) u126 126),(R (R Z2800 u114 114) u126 126),(R Z3990 u106 106)⟩,⟨(R u65 Z843 65),(R u100 Z1860 100),(R u64 Z3221 64),Z4078⟩,⟨Z1076,Z2191,Z3589,Z1076⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1106,Z2203,Z3620⟩,⟨Z334,(R u57 Z1253 57),(R u57 Z2490 57),Z3905⟩,⟨Z631,Z1559,Z2830,Z3995⟩,⟨Z873,(R u100 Z1867 100),(R (R Z3262 u123 123) u128 128),Z4089⟩⟩,⟨⟨(R u65 Z63 65),(R u7 Z1141 7),(R u124 Z2259 124),Z3713⟩,⟨(R u65 Z424 65),(R (R (R Z1390 u89 89) u92 92) u123 123),Z2618,Z3932⟩,⟨Z701,Z1591,(R u64 Z2874 64),(R Z4020 u90 90)⟩,⟨Z921,(R u101 Z1932 101),Z3333,Z4122⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1193,(R u62 Z2341 62),Z3784⟩,⟨(R (R Z492 u90 90) u106 106),Z1487,(R u100 Z2679 100),Z3953⟩,⟨(R u71 Z749 71),(R (R Z1654 u92 92) u128 128),(R u57 Z2925 57),Z4040⟩,⟨Z970,(R u101 (R u71 Z2000 71) 101),Z3390,Z4148⟩⟩,⟨⟨Z285,Z1222,Z2427,Z3866⟩,⟨Z569,Z1512,(R u62 Z2758 62),Z3976⟩,⟨Z796,(R (R Z1763 u106 106) u114 114),(R u57 Z3116 57),Z4061⟩,⟨(R Z1018 u92 92),Z2118,Z3563,(R Z1018 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1115,(R (R Z2220 u105 105) u123 123),Z3644⟩,⟨(R u7 Z341 7),(R Z1313 u58 58),(R u57 Z2503 57),Z3909⟩,⟨Z652,Z1577,Z2837,Z4001⟩,⟨Z879,(R u37 (R Z1888 u5 5) 37),(R u64 Z3272 64),Z4093⟩⟩,⟨⟨(R u65 Z67 65),(R u71 Z1161 71),(R u124 (R u100 Z2269 100) 124),Z3722⟩,⟨Z453,Z1395,Z2630,Z3940⟩,⟨(R u7 Z713 7),Z1597,Z2892,(R (R Z4025 u90 90) u106 106)⟩,⟨Z935,(R u101 Z1937 101),Z3339,(R Z4132 u106 106)⟩⟩,⟨⟨(R Z163 u36 36),Z1200,(R u62 Z2346 62),Z3820⟩,⟨Z499,(R Z1497 u125 125),(R u100 Z2683 100),Z3959⟩,⟨Z765,(R (R Z1658 u92 92) u128 128),(R (R u57 Z2929 57) u58 58),(R Z4044 u114 114)⟩,⟨Z980,(R u100 Z2049 100),Z3439,(R Z4154 u114 114)⟩⟩,⟨⟨Z293,Z1226,Z2435,Z3875⟩,⟨Z576,Z1517,Z2766,Z3982⟩,⟨Z800,(R u100 Z1799 100),(R u64 (R u62 Z3160 62) 64),Z4069⟩,⟨(R Z1022 u92 92),Z2128,Z3569,(R Z1022 u92 92)⟩⟩⟩,⟨⟨⟨Z35,Z1123,Z2224,Z3663⟩,⟨(R u71 Z366 71),Z1362,(R Z2562 u58 58),Z3923⟩,⟨Z682,Z1582,Z2847,Z4010⟩,⟨Z891,(R u101 Z1896 101),(R u64 (R u62 Z3280 62) 64),Z4101⟩⟩,⟨⟨Z87,(R u71 Z1169 71),(R u101 Z2317 101),Z3759⟩,⟨Z458,Z1400,(R Z2645 u123 123),Z3944⟩,⟨(R u71 Z733 71),Z1606,(R Z2910 u128 128),(R Z4029 u90 90)⟩,⟨Z950,Z1957,Z3353,(R Z4136 u106 106)⟩⟩,⟨⟨(R u100 Z185 100),Z1210,(R (R Z2376 u106 106) u126 126),Z3829⟩,⟨Z522,Z1501,(R u124 (R u100 Z2693 100) 124),Z3963⟩,⟨Z776,(R u37 (R u1 Z1678 1) 37),(R u57 Z3013 57),Z4050⟩,⟨Z994,(R u100 Z2055 100),Z3469,Z4164⟩⟩,⟨⟨(R u71 Z319 71),Z1233,Z2457,Z3881⟩,⟨(R Z595 u92 92),Z1529,(R u62 Z2771 62),Z3986⟩,⟨Z804,(R u100 Z1852 100),(R u64 (R u62 Z3174 62) 64),(R Z4073 u114 114)⟩,⟨Z1058,(R Z2142 u58 58),Z3577,Z1058⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1128,(R u124 Z2255 124),Z3691⟩,⟨(R u71 Z370 71),Z1367,(R Z2567 u58 58),(R Z3927 u114 114)⟩,⟨Z691,Z1586,Z2856,Z4016⟩,⟨(R (R Z915 u90 90) u114 114),(R u37 Z1906 37),Z3322,Z4116⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u71 Z1175 71),(R u62 Z2332 62),Z3778⟩,⟨Z477,Z1408,Z2651,Z3949⟩,⟨(R u71 Z742 71),(R u64 Z1616 64),(R u57 Z2921 57),Z4035⟩,⟨Z961,(R u37 (R u7 Z1974 7) 37),Z3384,Z4142⟩⟩,⟨⟨Z264,Z1217,Z2411,Z3839⟩,⟨Z540,(R u62 Z1507 62),(R u101 Z2742 101),Z3972⟩,⟨Z790,Z1729,(R u62 (R u57 Z3106 57) 62),Z4057⟩,⟨Z1002,(R u57 Z2067 57),Z3515,Z1002⟩⟩,⟨⟨(R u71 Z328 71),(R u57 Z1245 57),(R Z2484 u128 128),Z3900⟩,⟨Z599,Z1553,(R (R Z2804 u114 114) u126 126),Z3991⟩,⟨(R u65 Z849 65),(R u100 Z1862 100),Z3257,(R Z4085 u106 106)⟩,⟨Z1098,Z2193,Z3610,Z1098⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2264376 ok2264376)
