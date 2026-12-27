import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2478430 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 141304224751841) (lf 286725) (lf 286725)) (node (lf 56627600613411) (lf 105564391079976) (lf 56627600613411) (lf 56627600613411)) (lf 8560262138234951729288) (lf 15772459235)) (node (node (lf 647185) (lf 3375401) (lf 647185) (lf 647185)) (node (lf 12819243183) (lf 15033983072) (lf 12819243183) (lf 12819243183)) (lf 132505178546321) (lf 136904835915945)) (node (node (lf 118209782210711) (lf 3539287) (lf 118209782210711) (lf 118209782210711)) (lf 34638710399027) (lf 48934106505241) (lf 69826438324271)) (node (node (lf 12819095707) (lf 3539327) (lf 12819095707) (lf 12819095707)) (lf 11806208975238779502624) (lf 123709890863261) (lf 8523800679))) (node (node (node (lf 2483101701) (lf 3350935) (lf 2483101701) (lf 2483101701)) (node (lf 10920688686960707141640) (lf 1597612) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 1925339) (lf 130307766132963)) (node (node (lf 3288473609) (lf 3440955) (lf 3288473609) (lf 3288473609)) (node (lf 97318524526761) (lf 16644636744) (lf 97318524526761) (lf 97318524526761)) (lf 8043744303020015894674) (lf 7449976939)) (node (node (lf 14563942553) (lf 3539297) (lf 14563942553) (lf 14563942553)) (lf 855786745484361882) (lf 119311307448473) (lf 62129856716849)) (node (node (lf 53330676293661) (lf 1695879) (lf 53330676293661) (lf 53330676293661)) (lf 55530236715013) (lf 53332690001951) (lf 16712016089))) (node (node (node (lf 73735) (lf 3293455) (lf 73735) (lf 73735)) (node (lf 102816082649251) (lf 1597622) (lf 102816082649251) (lf 102816082649251)) (lf 15906480325) (lf 131407277777123)) (node (node (lf 1812127763) (lf 3178821) (lf 1812127763) (lf 1812127763)) (node (lf 1499315) (lf 16644735060) (lf 1499315) (lf 1499315)) (lf 117112149942421) (lf 68727060930661)) (node (node (lf 981886983952629915) (lf 3211631) (lf 981886983952629915) (lf 981886983952629915)) (lf 12684992669) (lf 14967070931) (lf 9445818464107210014928)) (node (node (lf 3422871587) (lf 105563317338136) (lf 3422871587) (lf 3422871587)) (lf 7822338331541218279556) (lf 9371954918371161129118) (lf 114852565098911132447113276))) (node (node (node (lf 6198790635083801870468) (lf 3522841) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8707709976289488486540) (lf 16644522042) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 44535388905489) (lf 57731273498697)) (node (node (lf 117108525670547) (lf 3342667) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819292327) (lf 131956697071716) (lf 12819292327) (lf 12819292327)) (lf 103367511405016791359471638) (lf 132507057627309)) (node (node (lf 8117414157133615939724) (lf 3449251) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 140200686117051) (lf 68725987057693) (lf 1007699)) (node (node (lf 11342749859) (lf 13087506460) (lf 11342749859) (lf 11342749859)) (lf 44535120437257) (lf 141302345441441) (lf 14093884494345342271550)))) (node (node (node (node (lf 1106053) (lf 141303419248833) (lf 1106053) (lf 1106053)) (node (lf 127004935774371) (lf 116559507521576) (lf 127004935774371) (lf 127004935774371)) (lf 630851) (lf 15772442787)) (node (node (lf 647199) (lf 3506473) (lf 647199) (lf 647199)) (node (lf 16040452267) (lf 16107044931) (lf 16040452267) (lf 16040452267)) (lf 1728595) (lf 132506789388457)) (node (node (lf 1253401) (lf 3211615) (lf 1253401) (lf 1253401)) (lf 34638576115739) (lf 53332287234073) (lf 132507192090855)) (node (node (lf 14966841503) (lf 11275395112) (lf 14966841503) (lf 14966841503)) (lf 565315) (lf 139103053717661) (lf 16712130791))) (node (node (node (lf 2483200005) (lf 3514795) (lf 2483200005) (lf 2483200005)) (node (lf 10920940892388331913224) (lf 14228488276) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 6241787981) (lf 1062977070778040484)) (node (node (lf 82209907429036952849055752) (lf 3211583) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 97318390276241) (lf 14362001487) (lf 97318390276241) (lf 97318390276241)) (lf 51133264076869) (lf 109412288176133265261609002)) (node (node (lf 50031738724379) (lf 3457381) (lf 50031738724379) (lf 50031738724379)) (lf 68723570860061) (lf 9150593986187843240088) (lf 13577312605488510795824)) (node (node (lf 53330676293649) (lf 14362402902) (lf 53330676293649) (lf 53330676293649)) (lf 97926090784102505085681668) (lf 105784551419033653416149022) (lf 8389615707))) (node (node (node (lf 1122439) (lf 3358995) (lf 1122439) (lf 1122439)) (node (lf 1053944579064422562) (lf 14228570196) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 8707854109071898083468) (lf 131407277777063)) (node (node (lf 10403094675) (lf 3342663) (lf 10403094675) (lf 10403094675)) (node (lf 12550856883) (lf 125358687682646) (lf 12550856883) (lf 12550856883)) (lf 990910679573217476) (lf 13429734148749317144652)) (node (node (lf 51129237069845) (lf 3375473) (lf 51129237069845) (lf 51129237069845)) (lf 9298023808194401632412) (lf 1810525) (lf 9445818464106941382832)) (node (node (lf 11208532131) (lf 117657945423896) (lf 11208532131) (lf 11208532131)) (lf 56630687899719) (lf 12986944728738600517712) (lf 140754468831452))) (node (node (node (lf 1207006482650996740) (lf 3326235) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 3288719403) (lf 116561118134336) (lf 3288719403) (lf 3288719403)) (lf 53331750363153) (lf 57731273269289)) (node (node (lf 10537312389) (lf 3342673) (lf 10537312389) (lf 10537312389)) (node (lf 105015642742935) (lf 131956831289446) (lf 105015642742935) (lf 105015642742935)) (lf 9076798002144061571270) (lf 139104127393965)) (node (node (lf 4228128799) (lf 3391869) (lf 4228128799) (lf 4228128799)) (lf 140200551866543) (lf 68725718491165) (lf 679987)) (node (node (lf 11611218085) (lf 116558702215196) (lf 11611218085) (lf 11611218085)) (lf 99135754527527676485877768) (lf 9445746397716005191840) (lf 1153061708850118878)))) (node (node (node (node (lf 1204359) (lf 9482761497348356702400) (lf 1204359) (lf 1204359)) (node (lf 8486285992611741450374) (lf 126455112319016) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 876623) (lf 64328745918501)) (node (node (lf 1433745) (lf 3309867) (lf 1433745) (lf 1433745)) (node (lf 1450033) (lf 17046683715) (lf 1450033) (lf 1450033)) (lf 6107619411) (lf 132506789159081)) (node (node (lf 48930482233353) (lf 3318163) (lf 48930482233353) (lf 48930482233353)) (lf 94905178115550791936065562) (lf 136903762043093) (lf 140203907735727)) (node (node (lf 35736342749209) (lf 1491079) (lf 35736342749209) (lf 35736342749209)) (lf 1614019) (lf 9298167940976811344028) (lf 17114783959))) (node (node (node (lf 13221568645) (lf 3326217) (lf 13221568645) (lf 13221568645)) (node (lf 58827831894059) (lf 15436447846) (lf 58827831894059) (lf 58827831894059)) (lf 7315497029) (lf 1892455)) (node (node (lf 11879456905) (lf 3350935) (lf 11879456905) (lf 11879456905)) (node (lf 132504104607889) (lf 2031695) (lf 132504104607889) (lf 132504104607889)) (lf 102762974726248130400632900) (lf 16040943843)) (node (node (lf 102815008792731) (lf 3408231) (lf 102815008792731) (lf 102815008792731)) (lf 12685107373) (lf 1794139) (lf 141303419363565)) (node (node (lf 8265006124671624773784) (lf 15436144742) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 112713432342661) (lf 140202833862875) (lf 8523833403))) (node (node (node (lf 1122313) (lf 3211543) (lf 1122313) (lf 1122313)) (node (lf 95119232770189) (lf 15436529766) (lf 95119232770189) (lf 95119232770189)) (lf 909391) (lf 9076870068535266394310)) (node (node (lf 1220629) (lf 3457353) (lf 1220629) (lf 1220629)) (node (lf 12550824083) (lf 138552827412566) (lf 12550824083) (lf 12550824083)) (lf 990910679573102740) (lf 139104127639781)) (node (node (lf 85837127663781805736280084) (lf 3482023) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 69823350956091) (lf 68725718605909) (lf 958563)) (node (node (lf 15235080355) (lf 16644243480) (lf 15235080355) (lf 15235080355)) (lf 127008023060679) (lf 12986944728738332016672) (lf 1153060608667254972))) (node (node (node (lf 95118293049477) (lf 3490077) (lf 95118293049477) (lf 95118293049477)) (node (lf 3154468903) (lf 16644571200) (lf 3154468903) (lf 3154468903)) (lf 101553310987325458780586000) (lf 62129453998121)) (node (node (lf 7822122132367603810436) (lf 3473749) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1499289) (lf 138554572243056) (lf 1499289) (lf 1499289)) (lf 9076798002144061472918) (lf 1957999)) (node (node (lf 4228112407) (lf 3506557) (lf 4228112407) (lf 4228112407)) (lf 7084410014100092207262) (lf 123709890977949) (lf 1859795)) (node (node (lf 15369314469) (lf 126454307012636) (lf 15369314469) (lf 15369314469)) (lf 128106595147973) (lf 1859683) (lf 1148553160883421374)))) (node (node (node (node (lf 1597603) (lf 3252619) (lf 1597603) (lf 1597603)) (node (lf 22542605918217) (lf 139649252048936) (lf 22542605918217) (lf 22542605918217)) (lf 1794253) (lf 107598382910851810972958756)) (node (node (lf 1140957193) (lf 3309873) (lf 1140957193) (lf 1140957193)) (node (lf 35737416572945) (lf 123158724870216) (lf 35737416572945) (lf 35737416572945)) (lf 14295916691) (lf 9150634525732254580904)) (node (node (lf 10330573015638421454856) (lf 3440993) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 855787295844221098) (lf 136903762043081) (lf 9372022478413690945710)) (node (node (lf 35736342732825) (lf 1597575) (lf 35736342732825) (lf 35736342732825)) (lf 1613893) (lf 1826911) (lf 16577650871))) (node (node (node (lf 11074183301) (lf 3162383) (lf 11074183301) (lf 11074183301)) (node (lf 102816082665643) (lf 17047060606) (lf 102816082665643) (lf 102816082665643)) (lf 14027432133) (lf 108202919607636519910162470)) (node (node (lf 14027202705) (lf 3473729) (lf 14027202705) (lf 14027202705)) (node (lf 1466419) (lf 123159530176596) (lf 1466419) (lf 1466419)) (lf 102762974726246480931749908) (lf 1941613)) (node (node (lf 102815008776339) (lf 3539303) (lf 102815008776339) (lf 102815008776339)) (lf 139100906021037) (lf 104576584825608357357961242) (lf 141303419363505)) (node (node (lf 2617548835) (lf 17046683655) (lf 2617548835) (lf 2617548835)) (lf 125908377247941) (lf 140202699612375) (lf 14020088513050675347548))) (node (node (node (lf 40134926016521) (lf 3408153) (lf 40134926016521) (lf 40134926016521)) (node (lf 130303739076749) (lf 17047142526) (lf 130303739076749) (lf 130303739076749)) (lf 1958095) (lf 9076870068535266164902)) (node (node (lf 46731190542357) (lf 3195211) (lf 46731190542357) (lf 46731190542357)) (node (lf 1548453) (lf 131956428636256) (lf 1548453) (lf 1548453)) (lf 52232641372183) (lf 132507057823949)) (node (node (lf 121506572230805) (lf 3391859) (lf 121506572230805) (lf 121506572230805)) (lf 69823216705567) (lf 68725987057749) (lf 974947)) (node (node (lf 55528088969251) (lf 11544002588) (lf 55528088969251) (lf 55528088969251)) (lf 1646665) (lf 141302345490593) (lf 14093884496544902529118))) (node (node (node (lf 918828891648401540) (lf 3211559) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 7449468967) (lf 14227767363) (lf 7449468967) (lf 7449468967)) (lf 132506252353741) (lf 128108608659625)) (node (node (lf 47830836387863) (lf 3408215) (lf 47830836387863) (lf 47830836387863)) (lf 2039977) (lf 48934106603593) (lf 69826572574823)) (node (node (lf 10805829783) (lf 3408255) (lf 10805829783) (lf 10805829783)) (lf 35738356260897) (lf 123709890928845) (lf 8389566565)) (node (node (lf 15369281669) (lf 139648446742556) (lf 15369281669) (lf 15369281669)) (lf 119311039013061) (lf 7181492323) (lf 141304358969585))))) (node (node (node (node (node (lf 286739) (lf 141304224751809) (lf 286739) (lf 286739)) (node (lf 56628003282983) (lf 13087604776) (lf 56628003282983) (lf 56628003282983)) (lf 8560262142083443769480) (lf 15369789603)) (node (node (lf 253959) (lf 3408169) (lf 253959) (lf 253959)) (node (lf 16040468655) (lf 15301640259) (lf 16040468655) (lf 16040468655)) (lf 132506252353681) (lf 128108608430249)) (node (node (lf 6715326495144419672198) (lf 3227993) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 34638710399019) (lf 53332287332425) (lf 69826438291503)) (node (node (lf 14966579355) (lf 10201653272) (lf 14966579355) (lf 14966579355)) (lf 1441187619047604256) (lf 139103322218653) (lf 8523800663))) (node (node (node (lf 4630585349) (lf 3449251) (lf 4630585349) (lf 4630585349)) (node (lf 10920940892388331929636) (lf 13423181896) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 1053962173398220994) (lf 128108474425541)) (node (node (lf 5435957257) (lf 3506491) (lf 5435957257) (lf 5435957257)) (node (lf 106114751783085) (lf 138551887888456) (lf 106114751783085) (lf 106114751783085)) (lf 1744981) (lf 7315742763)) (node (node (lf 1269787) (lf 3375461) (lf 1269787) (lf 1269787)) (lf 1548349) (lf 136903762026649) (lf 62129722695761)) (node (node (lf 35736342700049) (lf 14227767303) (lf 35736342700049) (lf 35736342700049)) (lf 55531042086981) (lf 69825498701855) (lf 1153058410315186392))) (node (node (node (lf 188423) (lf 3326223) (lf 188423) (lf 188423)) (node (lf 129205167022243) (lf 13423263816) (lf 129205167022243) (lf 129205167022243)) (lf 13758931085) (lf 128108608643271)) (node (node (lf 3422740499) (lf 3227973) (lf 3422740499) (lf 3422740499)) (node (lf 1532083) (lf 138552693194836) (lf 1532083) (lf 1532083)) (lf 121510599237829) (lf 62129722662989)) (node (node (lf 981886983952621714) (lf 3285391) (lf 981886983952621714) (lf 981886983952621714)) (lf 16980091053) (lf 14967070875) (lf 9445818464107210014896)) (node (node (lf 3422904355) (lf 13087473688) (lf 3422904355) (lf 3422904355)) (lf 8412634141899923931268) (lf 9371954918370892693662) (lf 14020088509751603462204))) (node (node (node (lf 7379454317793297612932) (lf 3195163) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 8707709974640019669132) (lf 13087801408) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 62128917192781) (lf 57731273498665)) (node (node (lf 14295408787) (lf 3178833) (lf 14295408787) (lf 14295408787)) (node (lf 12819292311) (lf 16644866148) (lf 12819292311) (lf 12819292311)) (lf 103367511432038939215052822) (lf 139104127590605)) (node (node (lf 8117414155484147122316) (lf 3187075) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 105015911309487) (lf 68725718556749) (lf 1007667)) (node (node (lf 11611185315) (lf 109961632350236) (lf 11611185315) (lf 11611185315)) (lf 99135754527527676485877828) (lf 141302345375905) (lf 141304358887647)))) (node (node (node (node (lf 1204357) (lf 9482770506747171569856) (lf 1204357) (lf 1204357)) (node (lf 127005875298467) (lf 117659019165736) (lf 127005875298467) (lf 127005875298467)) (lf 745549) (lf 8634112179769926238370)) (node (node (lf 647215) (lf 3522857) (lf 647215) (lf 647215)) (node (lf 12819226791) (lf 16107724912) (lf 12819226791) (lf 12819226791)) (lf 5839167571) (lf 136904835899593)) (node (node (lf 18143619768341) (lf 3244383) (lf 18143619768341) (lf 18143619768341)) (lf 94905178124558541550665770) (lf 12691792317210438565960) (lf 140203907735787)) (node (node (lf 1318945) (lf 1409031) (lf 1318945) (lf 1318945)) (lf 581699) (lf 139103053652125) (lf 16712130775))) (node (node (node (lf 78582687194285503361908741) (lf 3547567) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 15637749927) (lf 14362706006) (lf 15637749927) (lf 15637749927)) (lf 7315529805) (lf 1044961022799544484)) (node (node (lf 10805715085) (lf 3244351) (lf 10805715085) (lf 10805715085)) (node (lf 132503030833321) (lf 15033172047) (lf 132503030833321) (lf 132503030833321)) (lf 51133264076821) (lf 16040960235)) (node (node (lf 10404224882845128286226) (lf 3506533) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 68723839311901) (lf 9150562459341049888920) (lf 13577312605488242360368)) (node (node (lf 123705863954589) (lf 15033171975) (lf 123705863954589) (lf 123705863954589)) (lf 97926681079912863791333380) (lf 105785658228184424664121374) (lf 8389615675))) (node (node (node (lf 1237127) (lf 3391763) (lf 1237127) (lf 1237127)) (node (lf 97318390292645) (lf 14362787926) (lf 97318390292645) (lf 97318390292645)) (lf 663631) (lf 131407143526599)) (node (node (lf 10403111059) (lf 3375433) (lf 10403111059) (lf 10403111059)) (node (lf 12282388643) (lf 126458199326806) (lf 12282388643) (lf 12282388643)) (lf 990910679573217428) (lf 132507057873125)) (node (node (lf 33537319477269) (lf 3408241) (lf 33537319477269) (lf 33537319477269)) (lf 1564735) (lf 53332555817045) (lf 9445818463007429755056)) (node (node (lf 11476967587) (lf 123155503644696) (lf 11476967587) (lf 11476967587)) (lf 98530627489893313900199942) (lf 106389051217826615441096736) (lf 140754468831420))) (node (node (node (lf 1207006483456303108) (lf 3375389) (lf 1207006483456303108) (lf 1207006483456303108)) (node (lf 3288719399) (lf 123158187999296) (lf 3288719399) (lf 3288719399)) (lf 62127843385361) (lf 62129454227529)) (node (node (lf 117108525670533) (lf 3375445) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076653868811560468630) (lf 16644882534) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 8191327264458147414166) (lf 9298240007368016167116)) (node (node (lf 2080595991) (lf 3416479) (lf 2080595991) (lf 2080595991)) (lf 140200551866527) (lf 105181121531399715726917660) (lf 111830139851395718072385586)) (node (node (lf 95119098552453) (lf 117658213859356) (lf 95119098552453) (lf 95119098552453)) (lf 99135754527527676485861384) (lf 9445746397716005126304) (lf 1153061708850118846)))) (node (node (node (node (lf 1335431) (lf 3187075) (lf 1335431) (lf 1335431)) (node (lf 8486322024707362447494) (lf 131952670539816) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 876635) (lf 59930162274341)) (node (node (lf 1433759) (lf 3326251) (lf 1433759) (lf 1433759)) (node (lf 35737416622121) (lf 17047249022) (lf 35737416622121) (lf 35737416622121)) (lf 5839151123) (lf 136904835670185)) (node (node (lf 10330320810210796666888) (lf 3342687) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 94905178124557991190806554) (lf 123709622509769) (lf 140203773485287)) (node (node (lf 53328528793625) (lf 12483354682) (lf 53328528793625) (lf 53328528793625)) (lf 1630403) (lf 9298167940976811278492) (lf 17114783927))) (node (node (node (lf 10000375941) (lf 3178765) (lf 10000375941) (lf 10000375941)) (node (lf 58827831861283) (lf 16107536496) (lf 58827831861283) (lf 58827831861283)) (lf 5167947789) (lf 61029808136231)) (node (node (lf 14026940553) (lf 3375425) (lf 14026940553) (lf 14026940553)) (node (lf 8855301943827497320616) (lf 2031823) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 102762089264516544363790356) (lf 16040943787)) (node (node (lf 102814874558611) (lf 3424615) (lf 102814874558611) (lf 102814874558611)) (lf 12685107357) (lf 6376104027) (lf 132507192107217)) (node (node (lf 8265006124671624741008) (lf 16107233392) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 125908377215173) (lf 140202833862871) (lf 8255266875))) (node (node (node (lf 22541666164741) (lf 3227927) (lf 22541666164741) (lf 22541666164741)) (node (lf 130303739125925) (lf 16107618416) (lf 130303739125925) (lf 130303739125925)) (lf 1712335) (lf 9076870068535266394278)) (node (node (lf 15944596496403) (lf 3490121) (lf 15944596496403) (lf 15944596496403)) (node (lf 1548467) (lf 139652339056726) (lf 1548467) (lf 1548467)) (lf 1761367) (lf 130307900350637)) (node (node (lf 85837127663781805736280076) (lf 3506545) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 69823350956079) (lf 51133398294557) (lf 958547)) (node (node (lf 15235113123) (lf 138548666662936) (lf 15235113123) (lf 15235113123)) (lf 7896134315035445444742) (lf 12986944727638820388896) (lf 2089087))) (node (node (node (lf 112711552835717) (lf 3522845) (lf 112711552835717) (lf 112711552835717)) (node (lf 4228243499) (lf 13422362691) (lf 4228243499) (lf 4228243499)) (lf 101553901283135817486237712) (lf 132506789404901)) (node (node (lf 1237015) (lf 3490133) (lf 1237015) (lf 1237015)) (node (lf 2039991) (lf 139654083887216) (lf 2039991) (lf 2039991)) (lf 9076798001593970114710) (lf 62129856929895)) (node (node (lf 6375596055) (lf 3539325) (lf 6375596055) (lf 6375596055)) (lf 9371810785588483047582) (lf 139103053766869) (lf 1859763)) (node (node (lf 11611185285) (lf 131951865233436) (lf 11611185285) (lf 11611185285)) (lf 119311039013063) (lf 6913040483) (lf 141304359002361)))) (node (node (node (node (lf 873787397950718084) (lf 3285391) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 26940786663433) (lf 1491116) (lf 26940786663433) (lf 26940786663433)) (lf 1925325) (lf 107598678058756990325784612)) (node (node (lf 3288473613) (lf 3195187) (lf 3288473613) (lf 3288473613)) (node (lf 62126769446953) (lf 125357748158536) (lf 62126769446953) (lf 62126769446953)) (lf 14698602707) (lf 9150666052579047833768)) (node (node (lf 10330573015638421438472) (lf 3473761) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 855787295844221082) (lf 123709622493385) (lf 1974385)) (node (node (lf 53328528777241) (lf 13422362631) (lf 53328528777241) (lf 53328528777241)) (lf 46734412161093) (lf 53332690034775) (lf 17249018103))) (node (node (node (lf 13221666949) (lf 3211535) (lf 13221666949) (lf 13221666949)) (node (lf 102815948431523) (lf 12483739706) (lf 102815948431523) (lf 102815948431523)) (lf 14832771277) (lf 108203214755541699262988326)) (node (node (lf 7674638256168252833928) (lf 3506497) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3959840803) (lf 125358553464916) (lf 3959840803) (lf 3959840803)) (lf 102762974726248130400518164) (lf 62129722712165)) (node (node (lf 120409073868947) (lf 3359083) (lf 120409073868947) (lf 120409073868947)) (lf 139100906021021) (lf 14967087323) (lf 132507191877809)) (node (node (lf 2885984291) (lf 17046757502) (lf 2885984291) (lf 2885984291)) (lf 117111747289221) (lf 140202699612319) (lf 14020088513050675347516))) (node (node (node (lf 40134926082057) (lf 3424537) (lf 40134926082057) (lf 40134926082057)) (node (lf 6936768500368374268044) (lf 13087752250) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 1712209) (lf 9076870067985174806694)) (node (node (lf 46730922074117) (lf 3244363) (lf 46730922074117) (lf 46730922074117)) (node (lf 1548437) (lf 16644833376) (lf 1548437) (lf 1548437)) (lf 65427317907479) (lf 132507057823917)) (node (node (lf 121506572181645) (lf 3424627) (lf 121506572181645) (lf 121506572181645)) (lf 11732696719070832476190) (lf 53332555767837) (lf 974931)) (node (node (lf 55528088969221) (lf 12215091228) (lf 55528088969221) (lf 55528088969221)) (lf 44535120453701) (lf 141302345474265) (lf 14093884496544902529086))) (node (node (node (lf 139271) (lf 3227943) (lf 139271) (lf 139271)) (node (lf 7449600047) (lf 14228676692) (lf 7449600047) (lf 7449600047)) (lf 132505178579089) (lf 136905372803303)) (node (node (lf 10256777031044682629126) (lf 3424599) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 2039961) (lf 48934106603545) (lf 62129856897071)) (node (node (lf 12819112095) (lf 3441023) (lf 12819112095) (lf 12819112095)) (lf 11806208975238779502624) (lf 139103322218709) (lf 8389566549)) (node (node (lf 8412490009117514285188) (lf 11544100904) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 8560262142083443769540) (lf 6913024035) (lf 141304358969569))))) (node (node (node (node (node (lf 548899) (lf 141304224686305) (lf 548899) (lf 548899)) (node (lf 10846892702916925472774) (lf 109962437656616) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 8560262142083443753096) (lf 15772475619)) (node (node (lf 385031) (lf 3424553) (lf 385031) (lf 385031)) (node (lf 11745452199) (lf 15302418532) (lf 11745452199) (lf 11745452199)) (lf 8855446076609906966728) (lf 136905372803301)) (node (node (lf 7895918115861830975622) (lf 3359067) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 34638710399003) (lf 53332287332377) (lf 110620845065368920025317422)) (node (node (lf 12819095703) (lf 10469212167) (lf 12819095703) (lf 12819095703)) (lf 1441187618913386528) (lf 139103053717709) (lf 7986798679))) (node (node (node (lf 1409392645) (lf 3457285) (lf 1409392645) (lf 1409392645)) (node (lf 10920940888539839889416) (lf 1409103) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 1679437) (lf 130307497681093)) (node (node (lf 5436088337) (lf 3277117) (lf 5436088337) (lf 5436088337)) (node (lf 132503030849709) (lf 139651399532616) (lf 132503030849709) (lf 132503030849709)) (lf 51132995624981) (lf 7449960547)) (node (node (lf 32437673631771) (lf 3391845) (lf 32437673631771) (lf 32437673631771)) (lf 35738222026781) (lf 136904298930377) (lf 13577312605488510992464)) (node (node (lf 53328528744465) (lf 14228185172) (lf 53328528744465) (lf 53328528744465)) (lf 55530505150469) (lf 69825364451415) (lf 8523849851))) (node (node (node (lf 319495) (lf 3457297) (lf 319495) (lf 319495)) (node (lf 837765199746654370) (lf 1491023) (lf 837765199746654370) (lf 837765199746654370)) (lf 15906611405) (lf 128108608643239)) (node (node (lf 82814444134824463330082835) (lf 3162439) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1466531) (lf 139652204838996) (lf 1466531) (lf 1466531)) (lf 121510599237781) (lf 68727060930637)) (node (node (lf 1286173) (lf 3309935) (lf 1286173) (lf 1286173)) (lf 16980091037) (lf 14698569883) (lf 8892402629997261095088)) (node (node (lf 6644129827) (lf 109961363914776) (lf 6644129827) (lf 6644129827)) (lf 8412670172895966150788) (lf 1843297) (lf 141304224653533))) (node (node (node (lf 1155085) (lf 3244315) (lf 1155085) (lf 1155085)) (node (lf 8707709976289488437388) (lf 109964048269376) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 53331750395921) (lf 62129454243913)) (node (node (lf 10537345173) (lf 3211601) (lf 10537345173) (lf 10537345173)) (node (lf 12282290327) (lf 138553766936676) (lf 12282290327) (lf 12282290327)) (lf 119311441748119) (lf 139104127590573)) (node (node (lf 8117414157133615890572) (lf 3219847) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 105015911309471) (lf 51132995575837) (lf 811091)) (node (node (lf 125905692565667) (lf 10469629980) (lf 125905692565667) (lf 125905692565667)) (lf 99135754491495030974873608) (lf 9445746397716005191888) (lf 141304358756543)))) (node (node (node (node (lf 1335429) (lf 9482770506746634698944) (lf 1335429) (lf 1335429)) (node (lf 127005875364007) (lf 123156577386536) (lf 127005875364007) (lf 127005875364007)) (lf 876621) (lf 1876069)) (node (node (lf 9961593105864873607174) (lf 3195179) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 16040452263) (lf 2031683) (lf 16040452263) (lf 16040452263)) (lf 6107603027) (lf 136904835899561)) (node (node (lf 13745439023113) (lf 3277151) (lf 13745439023113) (lf 13745439023113)) (lf 94905178124558541550665754) (lf 123709622509781) (lf 140203907735783)) (node (node (lf 18144022470681) (lf 1409159) (lf 18144022470681) (lf 18144022470681)) (lf 680003) (lf 9298167940976811344076) (lf 16712130743))) (node (node (node (lf 10000343173) (lf 3178761) (lf 10000343173) (lf 10000343173)) (node (lf 1400875) (lf 15033794656) (lf 1400875) (lf 1400875)) (lf 5436448781) (lf 1062975421309026468)) (node (node (lf 11879456909) (lf 3277119) (lf 11879456909) (lf 11879456909)) (node (lf 106114751766673) (lf 15301640271) (lf 106114751766673) (lf 106114751766673)) (lf 51132995510293) (lf 15906726115)) (node (node (lf 10404368998033204142098) (lf 3539301) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1423205656064114716) (lf 9150593986187843141784) (lf 13577312604388730732592)) (node (node (lf 123705863938193) (lf 15033491552) (lf 123705863938193) (lf 123705863938193)) (lf 117111747322053) (lf 105785658223678075989245982) (lf 8523833451))) (node (node (node (lf 1368199) (lf 3522835) (lf 1368199) (lf 1368199)) (node (lf 103915728511147) (lf 15033876576) (lf 103915728511147) (lf 103915728511147)) (lf 647239) (lf 131407143526567)) (node (node (lf 14161240211) (lf 3408201) (lf 14161240211) (lf 14161240211)) (node (lf 12282388627) (lf 131955757547606) (lf 12282388627) (lf 12282388627)) (lf 972894631594852500) (lf 139104396091627)) (node (node (lf 51131384569877) (lf 3441009) (lf 51131384569877) (lf 51131384569877)) (lf 35738356244527) (lf 68725987057755) (lf 974965)) (node (node (lf 15235063971) (lf 125354526933016) (lf 15235063971) (lf 15235063971)) (lf 98531217785703672605851654) (lf 12986944728738600517664) (lf 140754468700348))) (node (node (node (lf 95118293082253) (lf 3391773) (lf 95118293082253) (lf 95118293082253)) (node (lf 4228259887) (lf 125357211287616) (lf 4228259887) (lf 4228259887)) (lf 62128917192721) (lf 62129454227497)) (node (node (lf 14295474325) (lf 3391829) (lf 14295474325) (lf 14295474325)) (node (lf 1581239) (lf 139653412798566) (lf 1581239) (lf 1581239)) (lf 9076798002144061571222) (lf 8855504637150434525356)) (node (node (lf 4228112411) (lf 3441021) (lf 4228112411) (lf 4228112411)) (lf 140200551833775) (lf 123709890978005) (lf 2023651)) (node (node (lf 125905692598437) (lf 123155772080156) (lf 125905692598437) (lf 125905692598437)) (lf 114912455614661) (lf 9445746397715736690848) (lf 1153061708849987774)))) (node (node (node (node (lf 1335443) (lf 3195139) (lf 1335443) (lf 1335443)) (node (lf 1384489) (lf 16644374568) (lf 1384489) (lf 1384489)) (lf 12175328519692063703106) (lf 107598678076773038304280644)) (node (node (lf 927837191354318982) (lf 3457327) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 62125695688745) (lf 116561655005256) (lf 62125695688745) (lf 62125695688745)) (lf 14430150867) (lf 9150666052579048063144)) (node (node (lf 10330573015638421454868) (lf 3375457) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 105016045559963) (lf 136904298930391) (lf 8855513644349823500462)) (node (node (lf 53330676293663) (lf 12886007872) (lf 53330676293663) (lf 53330676293663)) (lf 1728707) (lf 9298154428528259072156) (lf 16577781975))) (node (node (node (lf 11074117765) (lf 3195149) (lf 11074117765) (lf 11074117765)) (node (lf 1342130966160039970) (lf 2031788) (lf 1342130966160039970) (lf 1342130966160039970)) (lf 7315628109) (lf 108203214782563847118798918)) (node (node (lf 11879587985) (lf 3408193) (lf 11879587985) (lf 11879587985)) (node (lf 8855301943827497287824) (lf 17046683727) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 102762974726248130400632852) (lf 15772442795)) (node (node (lf 120407060603027) (lf 3457383) (lf 120407060603027) (lf 120407060603027)) (lf 16980091067) (lf 8255168603) (lf 132507192074449)) (node (node (lf 8265006124671490523280) (lf 2031623) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 117111478853765) (lf 123710025162911) (lf 2072701))) (node (node (node (lf 22541666230281) (lf 3277079) (lf 22541666230281) (lf 22541666230281)) (node (lf 130303739125901) (lf 2031798) (lf 130303739125901) (lf 130303739125901)) (lf 1695943) (lf 8781695141208057757862)) (node (node (lf 46730922074131) (lf 3539273) (lf 46730922074131) (lf 46730922074131)) (node (lf 1466533) (lf 125359358771296) (lf 1466533) (lf 1466533)) (lf 52232641470487) (lf 139104127639725)) (node (node (lf 85837127663781805736230924) (lf 3539313) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 69823350956063) (lf 68725718605853) (lf 958515)) (node (node (lf 8338730055520019054755) (lf 139648178307096) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 8486430125394151096454) (lf 123710025212113) (lf 69826975096895))) (node (node (node (lf 112711552966797) (lf 3359011) (lf 112711552966797) (lf 112711552966797)) (node (lf 7449468971) (lf 13423370312) (lf 7449468971) (lf 7449468971)) (lf 101553901350691461298487312) (lf 136904835916005)) (node (node (lf 17044108140563) (lf 3539285) (lf 17044108140563) (lf 17044108140563)) (node (lf 16711606441) (lf 16913465468) (lf 16711606441) (lf 16711606441)) (lf 1777753) (lf 69826572574827)) (node (node (lf 6375858207) (lf 3359103) (lf 6375858207) (lf 6375858207)) (lf 1581121) (lf 121510733455517) (lf 1728691)) (node (node (lf 15369347237) (lf 16644276252) (lf 15369347237) (lf 15369347237)) (lf 128107132035271) (lf 7181475939) (lf 141304359002353)))) (node (node (node (node (lf 1089541) (lf 3293443) (lf 1089541) (lf 1089541)) (node (lf 26940786647049) (lf 12483657786) (lf 26940786647049) (lf 26940786647049)) (lf 1794243) (lf 107598678076771388835266596)) (node (node (lf 5435957261) (lf 3227955) (lf 5435957261) (lf 5435957261)) (node (lf 62126769446929) (lf 126457259802696) (lf 62126769446929) (lf 62126769446929)) (lf 14430134419) (lf 9150666052578913616040)) (node (node (lf 88520954929301) (lf 3490145) (lf 88520954929301) (lf 88520954929301)) (lf 855787295844155546) (lf 136904298930389) (lf 62129856946281)) (node (node (lf 35736342732817) (lf 13422878792) (lf 35736342732817) (lf 35736342732817)) (lf 55530505183301) (lf 69825498701915) (lf 17249018089))) (node (node (node (lf 13221798021) (lf 3244303) (lf 13221798021) (lf 13221798021)) (node (lf 129204227498147) (lf 12886392896) (lf 129204227498147) (lf 129204227498147)) (lf 15906513101) (lf 108203214782563847118569510)) (node (node (lf 1204243) (lf 3522881) (lf 1204243) (lf 1204243)) (node (lf 3959840787) (lf 126458065109076) (lf 3959840787) (lf 3959840787)) (lf 119311307530437) (lf 68727060930667)) (node (node (lf 837756402579759250) (lf 3539307) (lf 837756402579759250) (lf 837756402579759250)) (lf 16980123837) (lf 14832853203) (lf 141303419347153)) (node (node (lf 3422855203) (lf 92369177608216) (lf 3422855203) (lf 3422855203)) (lf 125907840311429) (lf 140202699579551) (lf 14020088513050675216444))) (node (node (node (lf 79791760605864921497911300) (lf 3473689) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8707709976289488486564) (lf 117660227125306) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 53331750395977) (lf 1908841)) (node (node (lf 10182981046450943836164) (lf 3260747) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1351829) (lf 138553498501216) (lf 1351829) (lf 1351829)) (lf 103367511432038939215151174) (lf 139104396091597)) (node (node (lf 6936696433977169445004) (lf 3506547) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 106115691405487) (lf 68725987057741) (lf 974899)) (node (node (lf 1315106069256880132) (lf 102265050841116) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 40136939708425) (lf 141302345441489) (lf 14093884496544902398014))) (node (node (node (lf 253969) (lf 3309863) (lf 253969) (lf 253969)) (node (lf 91277957943850287122169894) (lf 14362001475) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 132506252353737) (lf 132506789404873)) (node (node (lf 100615985488019) (lf 3473751) (lf 100615985488019) (lf 100615985488019)) (lf 1116998272919339160) (lf 53332287348809) (lf 69826572574767)) (node (node (lf 14966595743) (lf 3473791) (lf 14966595743) (lf 14966595743)) (lf 1441187619047702576) (lf 123709890928797) (lf 7852564565)) (node (node (lf 1368103) (lf 12215189544) (lf 1368103) (lf 1368103)) (lf 7969930299079227113608) (lf 7181459491) (lf 141304358904033))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 141303956250849) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 10847144907794593103878) (lf 13892911144) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 647245) (lf 15504007331)) (node (node (lf 385055) (lf 3457321) (lf 385055) (lf 385055)) (node (lf 12819226795) (lf 15436636262) (lf 12819226795) (lf 12819226795)) (lf 8855378520966094717072) (lf 132506789388489)) (node (node (lf 7896026205551489900678) (lf 3277149) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 67624193466427) (lf 48933972287513) (lf 110621361578709332567638062)) (node (node (lf 14966579351) (lf 10470088732) (lf 14966579351) (lf 14966579351)) (lf 1597507) (lf 121510330736797) (lf 17114800375))) (node (node (node (lf 4630618117) (lf 3482023) (lf 4630618117) (lf 4630618117)) (node (lf 10920940892388331929608) (lf 1695916) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 5436448837) (lf 1062977070778040516)) (node (node (lf 5436219409) (lf 3326269) (lf 5436219409) (lf 5436219409)) (node (lf 132504104607919) (lf 14228774996) (lf 132504104607919) (lf 132504104607919)) (lf 46734814781461) (lf 7449960491)) (node (node (lf 32437539397651) (lf 3424613) (lf 32437539397651) (lf 32437539397651)) (lf 68723839311931) (lf 8265118743802991411352) (lf 13577312605488510992432)) (node (node (lf 53330676293657) (lf 14362001415) (lf 53330676293657) (lf 53330676293657)) (lf 55531042021381) (lf 69825364418591) (lf 8389615723))) (node (node (node (lf 581639) (lf 3490065) (lf 581639) (lf 581639)) (node (lf 1053937981860438178) (lf 1695926) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 14832738445) (lf 131407277777095)) (node (node (lf 10134659219) (lf 3227975) (lf 10134659219) (lf 10134659219)) (node (lf 1466515) (lf 123159664394326) (lf 1466515) (lf 1466515)) (lf 121510330671253) (lf 68726792429645)) (node (node (lf 15944730714125) (lf 3342703) (lf 15944730714125) (lf 15944730714125)) (lf 139100905906333) (lf 999920078253867162) (lf 9445818464107209818288)) (node (node (lf 87650737709102135901454371) (lf 116558433779736) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1630279) (lf 53332690051153) (lf 141304224522429))) (node (node (node (lf 15944059559941) (lf 3277083) (lf 15944059559941) (lf 15944059559941)) (node (lf 1433647) (lf 13893107776) (lf 1433647) (lf 1433647)) (lf 62128917192777) (lf 62129454243881)) (node (node (lf 14295441557) (lf 3260753) (lf 14295441557) (lf 14295441557)) (node (lf 105015642841239) (lf 139653278580836) (lf 105015642841239) (lf 105015642841239)) (lf 122610110881991) (lf 130307497500845)) (node (node (lf 2214846487) (lf 3375485) (lf 2214846487) (lf 2214846487)) (lf 140200551866551) (lf 68725718556701) (lf 811059)) (node (node (lf 15369281699) (lf 13892812828) (lf 15369281699) (lf 15369281699)) (lf 99135754527523827993837576) (lf 8302034753247350751392) (lf 140203773386943)))) (node (node (node (node (lf 1597573) (lf 9482770504547611443392) (lf 1597573) (lf 1597573)) (node (lf 6715398561535624495238) (lf 125355600674856) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 745551) (lf 59930430971973)) (node (node (lf 1302673) (lf 3244331) (lf 1302673) (lf 1302673)) (node (lf 16040583343) (lf 2031811) (lf 16040583343) (lf 16040583343)) (lf 5704933395) (lf 136905372803273)) (node (node (lf 18143619751945) (lf 3293535) (lf 18143619751945) (lf 18143619751945)) (lf 94905178124558541550600218) (lf 119311441764553) (lf 132507192058031)) (node (node (lf 35736342749213) (lf 1490951) (lf 35736342749213) (lf 35736342749213)) (lf 811075) (lf 8265136760400524181660) (lf 17114783975))) (node (node (node (lf 11074084997) (lf 3227913) (lf 11074084997) (lf 11074084997)) (node (lf 32438747488291) (lf 15302230116) (lf 32438747488291) (lf 32438747488291)) (lf 6241755205) (lf 1062977070777794724)) (node (node (lf 10805715081) (lf 3309887) (lf 10805715081) (lf 10805715081)) (node (lf 132503030833297) (lf 16107823216) (lf 132503030833297) (lf 132503030833297)) (lf 64327672045589) (lf 15906726059)) (node (node (lf 10404369013426501148690) (lf 3359079) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 106115557187757) (lf 9150593986187708924056) (lf 132507192107241)) (node (node (lf 7084274890716363292816) (lf 15301927012) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 125907840344261) (lf 123710025195735) (lf 8523833435))) (node (node (node (lf 1630343) (lf 3195157) (lf 1630343) (lf 1630343)) (node (lf 130304007577771) (lf 15302312036) (lf 130304007577771) (lf 130304007577771)) (lf 778319) (lf 131407143297191)) (node (node (lf 7748434236364146507923) (lf 3424585) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550824099) (lf 16644751446) (lf 12550824099) (lf 12550824099)) (lf 990909030104334484) (lf 132507057873069)) (node (node (lf 85837127537679366701088780) (lf 3457393) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 35738356244511) (lf 53332555816989) (lf 1007733)) (node (node (lf 11476983971) (lf 131951596797976) (lf 11476983971) (lf 11476983971)) (lf 98531217821735768159698950) (lf 12986944728738600452128) (lf 139104060407996))) (node (node (node (lf 112710479126669) (lf 3440925) (lf 112710479126669) (lf 112710479126669)) (node (lf 7449485359) (lf 131954281152576) (lf 7449485359) (lf 7449485359)) (lf 101553901350691461298487368) (lf 57731139051561)) (node (node (lf 14295408773) (lf 3424597) (lf 14295408773) (lf 14295408773)) (node (lf 1499305) (lf 16644964464) (lf 1499305) (lf 1499305)) (lf 9076770979996205891734) (lf 9298226494919463764140)) (node (node (lf 6375596059) (lf 3473789) (lf 6375596059) (lf 6375596059)) (lf 140200551833759) (lf 139103322218715) (lf 2023635)) (node (node (lf 11342749829) (lf 125354795368476) (lf 11342749829) (lf 11342749829)) (lf 119310502125765) (lf 9445746396616225063072) (lf 1153061708313116862)))) (node (node (node (node (lf 1597587) (lf 3227907) (lf 1597587) (lf 1597587)) (node (lf 26940786663461) (lf 138549740404776) (lf 26940786663461) (lf 26940786663461)) (lf 1679555) (lf 107598678076773038304280612)) (node (node (lf 1187857) (lf 3178801) (lf 1187857) (lf 1187857)) (node (lf 62126769446959) (lf 117661166649416) (lf 62126769446959) (lf 62126769446959)) (lf 14698586323) (lf 8855486620552901755048)) (node (node (lf 10330573011789929414664) (lf 3408225) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 105015911211163) (lf 123709622509721) (lf 9372026984762365821102)) (node (node (lf 18143888220177) (lf 1105987) (lf 18143888220177) (lf 18143888220177)) (lf 1859779) (lf 9298167940976408625308) (lf 16577781943))) (node (node (node (lf 13221601413) (lf 3244301) (lf 13221601413) (lf 13221601413)) (node (lf 96218878664867) (lf 16912842876) (lf 96218878664867) (lf 96218878664867)) (lf 7315496973) (lf 108203214782563847118798886)) (node (node (lf 14027071633) (lf 3440961) (lf 14027071633) (lf 14027071633)) (node (lf 8855301943827363070096) (lf 117661971955796) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 102762974708232082422267924) (lf 1071986469458690218)) (node (node (lf 120409073885339) (lf 3506535) (lf 120409073885339) (lf 120409073885339)) (lf 103916399599773) (lf 6376087579) (lf 132507192074417)) (node (node (lf 1335331) (lf 2031751) (lf 1335331) (lf 1335331)) (lf 125907571875973) (lf 140202833862815) (lf 68726792364093))) (node (node (node (lf 40133852274697) (lf 3375385) (lf 40133852274697) (lf 40133852274697)) (node (lf 103915728511117) (lf 16912924796) (lf 103915728511117) (lf 103915728511117)) (lf 1827023) (lf 9076843046387410583718)) (node (node (lf 15944596496389) (lf 3162443) (lf 15944596496389) (lf 15944596496389)) (node (lf 1466517) (lf 126458870415456) (lf 1466517) (lf 1466517)) (lf 47834326425623) (lf 139104396091621)) (node (node (lf 88521223397525) (lf 3359091) (lf 88521223397525) (lf 88521223397525)) (lf 69823216705583) (lf 53332555767885) (lf 1007735)) (node (node (lf 1351717) (lf 92369446043676) (lf 1351717) (lf 1351717)) (lf 8486466157489704943750) (lf 141302345490653) (lf 69826438225983))) (node (node (node (lf 918820095555379332) (lf 3309861) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 4228243495) (lf 1597519) (lf 4228243495) (lf 4228243495)) (lf 123709085556937) (lf 128108608659657)) (node (node (lf 47830433718291) (lf 3359063) (lf 47830433718291) (lf 47830433718291)) (node (lf 2040001) (lf 17047683198) (lf 2040001) (lf 2040001)) (lf 53332287348821) (lf 62129856929839)) (node (node (lf 10805829787) (lf 3383707) (lf 10805829787) (lf 10805829787)) (lf 35738356260913) (lf 139103053766813) (lf 135255098540210)) (node (node (lf 125905692565637) (lf 138548935098396) (lf 125905692565637) (lf 125905692565637)) (lf 128107668906183) (lf 6778806307) (lf 141304359002337)))) (node (node (node (node (lf 872488965) (lf 3326211) (lf 872488965) (lf 872488965)) (node (lf 57727649128457) (lf 1409091) (lf 57727649128457) (lf 57727649128457)) (lf 1925315) (lf 107598678076773038304034852)) (node (node (lf 2214731785) (lf 3359035) (lf 2214731785) (lf 2214731785)) (node (lf 11216124826914795094032) (lf 131954818023496) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 14698569875) (lf 1925227)) (node (node (lf 88520954912905) (lf 3514795) (lf 88520954912905) (lf 88520954912905)) (lf 846779546229620890) (lf 136903762026697) (lf 62129856946257)) (node (node (lf 53328528777233) (lf 1105999) (lf 53328528777233) (lf 53328528777233)) (lf 55531042054213) (lf 69825498701911) (lf 17249018073))) (node (node (node (lf 7231862348606289805445) (lf 3260687) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 129205167038635) (lf 1491011) (lf 129205167038635) (lf 129205167038635)) (lf 14832738501) (lf 108203214782563297027211302)) (node (node (lf 1543675923) (lf 3547567) (lf 1543675923) (lf 1543675923)) (node (lf 1378133375235407890) (lf 131955623329876) (lf 1378133375235407890) (lf 1378133375235407890)) (lf 121510330785941) (lf 68726792478821)) (node (node (lf 981871590655615122) (lf 3309933) (lf 981871590655615122) (lf 981871590655615122)) (lf 139101174472877) (lf 14832853147) (lf 141303419314353)) (node (node (lf 2886000675) (lf 12215058456) (lf 2886000675) (lf 2886000675)) (lf 125908377182341) (lf 8265145767599913156766) (lf 14020088513050138345532))) (node (node (node (lf 110510650499205) (lf 3490073) (lf 110510650499205) (lf 110510650499205)) (node (lf 8707655931444491223180) (lf 131953878499386) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 62127843418185) (lf 62129454243941)) (node (node (lf 10537312403) (lf 3293515) (lf 10537312403) (lf 10537312403)) (node (lf 103366039732372) (lf 126459138850916) (lf 103366039732372) (lf 103366039732372)) (lf 103367511432038939215151126) (lf 139104396091565)) (node (node (lf 8117414157133615939732) (lf 3252619) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115691405471) (lf 53332555702301) (lf 1007715)) (node (node (lf 95119098552483) (lf 10469531676) (lf 95119098552483) (lf 95119098552483)) (lf 57729796874311) (lf 123709622460577) (lf 14093884496544365527102))) (node (node (node (lf 385041) (lf 3326247) (lf 385041) (lf 385041)) (node (lf 11879702695) (lf 14362894422) (lf 11879702695) (lf 11879702695)) (lf 123709085524113) (lf 136904835915977)) (node (node (lf 118209782145171) (lf 3490135) (lf 118209782145171) (lf 118209782145171)) (lf 1531963) (lf 53332287348761) (lf 69826438324327)) (node (node (lf 10671579287) (lf 3506559) (lf 10671579287) (lf 10671579287)) (lf 1441187619047702560) (lf 139103322218701) (lf 2023543)) (node (node (lf 25841275035683) (lf 102265856147496) (lf 25841275035683) (lf 25841275035683)) (lf 8560226109437932765320) (lf 15504023779) (lf 141304224751857))))))
set_option maxRecDepth 524288 in
private def p2478430 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe4c1fd4c9d86da0dbc04a45958836165264dc45908a61d2264cc7bd0ec212c264bc48b09c13256210858c9927119c39645978d0e189a2c8c59708321642648c5ff0c021c62647c7990eed323635982469917077c11d825a991308ec0ea4c878922166c26e4c8592da1ee2641c7a50fb9230e4af88c2905f257c4174c818f1e1c343284c7f8f1e23ee30387769047173441188fa823f02bc016811f00c131f658a888098f71eac63cc5610f792386470841497cb1d545f24c7785860cc416f4c75823230441c24c738d721f3a638c5730a8d31be23483e898db1acc3a24c6b899a31a63ba82de98cf0c9c57e4c659232174a3b1c7790ec61d9c3e089290c2d318e24584f9073e12dc5ce86148bf317e42fd8b0098c31dec2ac84b498bf100c32c805118ad31763b084b491db23b41f3896b1199309e1cf8c2698b71dec3e08be797ce12d262cc2010c75315e0fe822698ab1eec5ac872c97470f2431d4897912e0232494cba312512e662848c2e91bb142446e485f9732217a629c77910c31b043dd485b92c2216a415c82b10c120ee41d808c98a30f24627c5f30c6931361cc83e69897060c0a14c498cfe1e8a443c07504c5209e4138886988f02344718963107131165888228910b25844424c4383ea0b7a620c6730c5130fe06c88dc987b2d842e94c3b845230e61c18b119622221261bcaf7186b0bcc52c4c3388ce069c1f5838318632c444674c2f88ce174a616c3251855236e46d8414985706641bf4b39967223b2614c9251105309e2f98614984b0e7c335861e984714140d381149843186c3b284b6983b140c60e4c1f873e2e3260ec39f096523760cd88dc98370e642594c198a4a305e34587a2982b141c46ec05b0235206e20a881b11b9304e03a8264960f180458387c898232c4442d43e38e560f8c37883c70cb5303e19c823f04c53036338846707d1302e2ff879507a219dc32b4c0996360df2603c6170ebe1eea602c1a716ca1eea601c57b0a3a134247bc97711ed3006064853f027d2ffe046835b107e250c4564bfd8bfe0ecc33b862a97f71c24302865091af16bc24d84e88563125c26442a785620a9c04a48139026235c20a4bf992ca20525fbc29d08da1cb25fac31b0a861fc25f9c7a50f752fc63558717051e0a2418c41b58ee2195a0d8c1b1011e06d204fc0a1013e0e0a5f7c6a10d4a18525f6c1830a8617023f0c48b09bd1f7e3f087570fbd2fae3d8830a97d31d743b187dc97cf25b4477c96111dd2f963b187bc97c721c404a8be182620d9418d4871847221c25efc48d0aa212e25eec3d109e52f6e301862897b3236420a4bd786620c6a438c363063120a6414887097ab1fcc3e64bd386d20dac04a4bd18fee2f3e2d987910fd92f3611d831e9797162424a84ca86bf0dcc18d435d86ba0d7a5e4c59f0fb92ef618d831f02f62ef2150c2a101292f1e19d87cc978b1a3c3d14bc38ee2132a5bdcb5312cd24be5bd892e97831e1c3f987a2977f08ec12e4bbd850e02525ddc5ff0c4d2ee61a18bb783c60b7a5dac1f50dca18a258fcb1f02a921b64b5886c97671b5c3144bb18bca17bc0be81ae975f110421f87c8975b1c343f54bab87a21e542774ba98ec21ef2327c64f0fe12e9e3c4878b07ad2e96477896110dd2e8e4a8896e97430ecc3154b9f87220e4c200435f86be02525cec92912a223c25cdc94b0e592e6648f8970972f0a040bd809490e720ac4394b95929624964b5892497271b7c3e54b91892e132a5c7c403080210e41e24823904624625c6c48b096d2e2e3c884ec97132144431c96510c52e1e0718a5a96bb2d744764b858dca1f2a446c96511192c7e58f886c94f729ec00d4a5b8932033a493c961124d264e52d899300352e0e3c486750f450e064ba838097032d4c48a4b7f8c0618aa5bec183027d2dee4bb894896f31bec5bbc6f316eb023420a883b12ca23625b9c399099912f63b884bd0c552dc62be84ca96df1a143d14b6d88821f425b5c5890f992da607980ce96cf15ec2654b6596360e125b1c5cd16c322ec48ec91f12392d7e2e6896992d22d764b5891696b712542774b599632252a5abcb5312912cf61c18975967a25d2499c96112652d562ad81a10b992d4e4bb897496a324cc4b0897a969f0bcc5214b27964e290a5a6c17f0196040a5a5c59f0b992d260cc8384968f12542764b4592f6258447d4b43892e1dda5a0c6b90f952cfe0d38382967b25dc4594b3b892a13a259cc96b10b1255e3b587bd12ae25dc4b34b378ace1ef259ac9570ed52cce046805d1072258c4164b3181da0b7a421c8c9104302344108842965f15842e64b298d0a2ca2596c6db165707d43144b298db618a2593c2f315412c960d3837e91e720a44794b2384ca09840e58248963b069c58e4b2196360dfa58fc96b11692c761bf87bd163722d458cc96b12d12c5e24185ea962b25dc4974b13839a182a588c961116d2c3e003808d102a259441d483782aa05440348127106e206600388179032205a586c95112512c2e24d84f2917b20ac45e4b0992d623b2583c56f0afe108a582c08f01220dc2581c0d105bd2c060038415102e257c46d4aff8af61f222cac4210b292bf63d587ba95f704dc18f48979072258c44b44bb835a06ac04a441f883e006a259c4b30ea612ea2afc4630abe174a2a7c54f0b36173257cc3b30991) (q (ReplayFast.packedGroup 6 0x28cc36e8bd9801e2f62667c48f096924ee00c8017001e24ea661c37505f9323607480df12851f8e27584ef0fc6323264fc67f193714643d14c3380b60a6c3388c329923213442e4c8d8ee21942631c46316e930a60038891046930963c48c48981b05940b080df02852f8e0d38a9297b3005c00c88e696071dc42744a938a0a016c3388467182a0fac25685d2951f016c338829b184a30a41144a8b83ae2c0a53dc19b0ab6141453d8bf0950f0f441fe490f8032005c4874a8580b614246064935803224d2540c5990b9929fe00c8017128529ee2338a7790b6319253ac44d10860f3a50eca1d13b1298e3c4878b1595290633a85ff144318ac3148441078128761928a1c9407304408d49e18f121ffc4e1c67b0f4526ee2b081a102a126ce19b806d04b526c635e8b74935f208448949a98bde1f942f349a585a2330c00b49a185a204cc18d499d89d613b43ca83d4933318043bb499585a20b3c20e4477875a11dc2bc8448931b25dc66782610886133a4bbc4450882133a197c13106ca0c72156c2c906ce0c62151c32f05460ab44bb49898bea2cd24c3c5f71669260e1688a5a92ef0d7404a8131063925ae3e187bb0aaa15a43d388da92c314fc4b08965859e0c7a4b1c775099d258620e895f05a20c7a32ac6550eda19624afc13b083924d600b893492bb0e44267495b806e01da4acc33717c5006e4d9801a92a326b44a8494f9306253a4a1c9b7128524f64c8893c9277265449d4935934a29ea48fc9a9126924464d8891e921f261c4884905935e243a481c9bb120923fe4c4890291cf263447f48b1933a239a211c9a10845121e4cf88b08727013c1c94387932e0e1a22ac455090d0f5e22a83d687a711541e943d588aa0f521e7c44d079d0f3622683cc879711341e543cf87160f3a1e6c38b07990f2e1c583ca8847266421140198032108a007c00f0845005e00b842280372a2c00d49519502006a4a7c9c30035250e547801a927b290400d493b94c6006a49aca7f0035247e543801a9223278400d490f950a006a482ca930035240e501801a91ff288400d48e794ea006a458ca770035107620e801a87270e4c00d4387870e006a1cac3950035105e20b801a87230e4400d4397872e006a40fc8b1103d229e45888a6912722c4449487f916221fa434c8b110d120c64588830882b244420a408d92220232003c911000d237e488890e91a7250c47342bf92be0afa468c95f120521ee4af887a90a7257c42948c792be231a422c965108923164b28bd8902b259440a484f92ca213a41ac965106920964b18824917f258c46240c5917e0312445c8bf1115212e4b0884a919f2584467484992d6212241ec96b107920e648f8838913b247c47f489b923e234a13ec95104f902a64a880a880572544015489592a2253a43ac951126921364a888d08d5325dc354453992ee14e20e3c977038d21064bb88408ed725743b5484b92b61daa424c9590ed51aa649d86a8908f24f43544539920a14e220ac8df08290afe44e82be908b226c15f427d912a09f20e3c875038d031642680c490832124062483d90960312054c845015120e642380a8811b210404648259072023240ec83d011900ae412802a800f2074003481f903e001a1edc4fd07b530fe64d8c9e98431df46104be385922f8a46cc45111b117e61c785f897e3140c61f4b9f8efa318a22cc45917e12e3e5cf8b8e9667010459944a78ea6129a612c77d18492c1e1cb8b0698e3125c6384c0f8daa303a438c2c910e12f7e3bd8bde97730b145dc4207808a081a102c04504091c1e228870688e7112c23943ab87120eaa382c4510e0916b622785ac8b53113c2d445ab889e16aa1d4c38907510176020805c879f011c1e743cd808e0f321e5c047079511c6225847088eb112c23a446f889611ba07dc04301f52e9e22c8c908e2b0d9c66f448787262e9a1e0c39107810186024806088a7114c243448588a61212082c04b0209040e0258102820f012c0834213809a084a108c04d0421170622c8714841f0134107445788ae1702250c39509410f0e1c883c28e2f116438b4b13872e2c4a305c3970c1516fe22b85be8b87115c2e143d787260f5a1e9c39307a51c6622c871887ab0e4c1ea40638092018a600c2891919047e024811e82b305646004bed88ae2fb25a6c04b1699339637c85f30c6d338e2d985e899c31e541e88650907f20fc0464bf9800e2fe44284cdf8f261fc266ec76d0c59205640a8006913f25dc44f4b97816a2e5a66dc60303a9193e32782ea99b316cc23e85130bc92cd64bb8b34854b0abc152809499af08ec18c4cd5893e033a40bc12d000e205c43248d9882a1c1446c89651281334e18b825a99a314ec3f64ccf888a111c1304ccd809601344dd879305d5332e2d987f099932f9c3de401d803a2062663c2c9066e330a662c2c9198708fc18c4cc18e161faa65fc6db0c5d32f64bb822d113e0c2a65dc5a70b4a2dd265cc4a709610f6e2e483db09b932de38987ea89e31bc439544eb89d61dbc2784cb58f4a1ef2659c79507a213c241fc943107d32c629f831a995f01b40ae4ca78dc21d1a64fcc9f194d0f161c883c4995b1c2c367874699570f4427444a78eca129c30d4ca9891612d2653c7490e9611143558422994b14f429d84e8994703cc26f4ca1887e10ec1fd4c9f8722) (ReplayFast.packedGroup 6 0x2dd24c5ca251316287c5ba4dbb89361dda5eec79517b936e66d381189b6f180c1cb4db58c0618b26d9c687078136c602981db045136be11481b9044d36b635382349b27364c3294dab80aa36a610382269b4f299c1134d699aa635a436188c48d771b0c35d861311c2207c24780d5096d369615e8818988f1c9c3968279154f311c2384935954e24d26d1c3990c59368636b87c89b3f11e42f5419780aa065c08d4d9d8dbe1ba45574d9b8dae1b8c557caaf0032003c00b801a9b33076430b4d97903234f26cac0550346046a0cfc19f0ba5364e0fe81d70445364627984ed07a214ba6c7c32503420dfa2b5cd75096a10bc2b54d8d8446008411346f7902a206441d86f711b5362e2a585cc9b13010c02081189b0f0b7c16082fc9b0b112c228872a9b0710a421384b29b030d0c1a289d89aff0e541cb8776852b0a5413b827b0446184c3934987852a1cac39682790c26088a460c8e11026207c46082bb130e0eaa483c44b089e1742217c4b5085e12da2b5c81b120e15aa6bec38d071212da686c7950cee34326bdc191069e0dfa6bcc293069a0df26bbc19102e604526bac48d0a6612d26b9c48d0a96167429c4bf997f203ea1acc7b102e60d626b8c8251076230440a848f096a12dc21783aa9adf114422787d89adb1ec42d183589ad707642fb84a716690d5e3d883570dfa1f6a6b4cd530c3e0e8c46246338c66359e50a8d6585e627f2503ca07001e006400b88fe9ac70d4462f46338c66357e52b8d5d85e62bd267fc2f314ad2f8e14d81a717c60e1243bc19b0ab6119c67f41dd800e21dc0ee49f793ee0d0451b480390f6081a319c8030c65356637c87810fb1355e2e887210fbd354e35d85f50c2d33a6246854b0969165e37a86bb0e4d0d661ac87dc875f0ebc2cb4633971e18cc3e64b8f868628d2319ca550c660bb453846338c662bbc51a834311271b7c3e7463394aa28d46a98ae3053627441608a6115820d0c31989f5064a355c4494b778f062b3a449c29b064a06641c288bb123a22e444a88b710b622d44928b0910da22cc44f80d90cda1df45598ab1136a2a343e786b90daa1ba43938a7f0a622ddc56d87f715ee0d443d886f50dfa2e3c3bb85f10c2e18540ec81db07462384449881f046a0af41854b8f8a621df455889b5151a122424d8acf09f6046c08a84b700aa03e41d18b7496ef0364282855b167a05442e68489024616642a346338686354c571866d05361c6c53087cf0d722ddc6ae86950c652dde3c9879715ee358c57546339aa629846ae86328127024c04782b48c672b8c57585f3068619b4560877d0536274416089b715662ac44da8a8d0f9e1ae436a86e919d229fc0688c8d01d214c40db83c51abe076c3198aa11ac62bdc3fb8adb034e14145c7877703a22ddc1c188b5116e22e4492885b112a18546118ced0e4e0e8c37d86f31ab12dde2f9877d06960d3c1a682eb01e6308c42c885d124a225430a872717ee0e8c5bb4b8f893615141eb852902c22e3c03680609ac70d4437c8c5f1ac32d5c39346338be619b43be805b0a0e0e7c30a892d12562494445889b1296089c1f386330e4d357e57585f30cda0a6c4db8617125a249445e888b129633ac114872d0e4e2a84028845b0de21be41ff8af707ae1fdc2dc8adb0fe2069c1a583829abb0d0c1608ab30f9e1b543748ce914fe0b746468607041607543bb82550a8a05826a9cd531469356e36887ce9ab3238441080f5103d355e3c9879715ee34145754d5591c203e44104d538686354637287ce9007200c6a7c2f3149124d600789349a9b0d446164d4b868a1f32533c1fd01e60baa49dca671275243e007890e9a931e1c3c68a589a8f11e43a54d458086010408b4d4381ee206268ccd1909dd35061e386f10ca134fe4598b530fbd34f61a98355103934be10b838497e303642ad8d2f17e134ee1f3861b1a7324944664d2f90b22c2460e480390060bcc6974d378f620d445e44d358d561702699c0c7020934c60d3819913d934be3e68d2d8686286a695ca470032003c00b893c9a530a6c0d38be30705327e3c58c9e90071ffc4018d2785e6294a401c8031a4b0bcc51d4d23923a1732690c48b0a0a308c68fc4df152723dc42b480390062a4c68ec2f31479346e5ca87269a33040422b84e899ff33fc3954d17923a254a59ec50501b2156c25a4a938fe62004680829b15261e243c68a51149a29640d38351167a317a549cd0105e62a4a68ac7b11791344e2ff86750c51317e3d88cfc97c722ec48e88b7119e216c5f14a9385361fcc4008a4d14b2069c3d88351070622cc45b88b911762d4c42d8885119e225448e8cfd152629445218c5f1a232f245254c5f8cfe1ffc3f9851907a23434527866d14360d0c6398c5e9a1f194432b828d0e2d317e393872d0de2116c62f4d0d87a217fc6058651051a1c5c10786ab039218a25a2c7d9168a1372685c39f0c3534262a5855711c1341e35c86f10e4d34163d883511a070df44ba8cfc9a030bcc4df4cff92a624742e94bc98f062f2267ec7810df21f6a67dc81d118e0f3267cc8cf129933de28c8c1699eb19fc3294cf38dbe1f4253fc00f14fd33c6046883f1122219c11a812d062533be2ce85a316e933b602a81a5023533ae02d8671045133a637486d515662ee40b2815f00e229fc09a894299cf014c1124cdf944e))) (q (q (ReplayFast.packedGroup 6 0x3c4e386878f1e231fa40c487ea9e1f34945304f0d96f61f6a38cc3c108361c62785c4950a22132a784c1a707093b863c38ee09e0f197c76a4f0592522fca5d4cb19161215645d48c609e071bfc5ba4d1f92ea2c920c9c1930b42347c08c4f01912a217277fc18702053bf63c3867b0cb13bee2d984e909d6127408181850fd9264e16282c713251f8e1e887e29df33abc2eb84ca9def069c77ac5050ab21732779c7870a4a3b8270ac525100e11f41fd84030062018405780b11c2a17b429d8c3e9de3069c5e481191056260232cc70d175a320432c86071ddf0a2c1074eed8fba2e042e64eeb892a14443c58e5316b63abc0c384cb1dd314ec22b4ee7900e3882772c0ed16e13b8e0fa8d129ac335843ed4ee18ff61e8a76fc1171dbb035406d88149db715445ba4cf98e5a33e41f54ed9868231a60768c6916e13b5e06881129dab33f437c8d609da71e1c3fc87a29da32c6444148f98f52321c47c87bc9d9f1534766c7a90f793b2e3de87bb086a153446d49c38f12270a764c29903520e1247ccb1911f13b1e2d0859b16e92f1628f8bc49d8b0d4c1aa8b749d871af43d387ba9d831bf437a8b7496bf2d7c3de4ebf96a6320a75ec6bf16e92cbe1bf8c110231066e0cd8b2e9d033a0448b4ebb8d8219ac62a4eb983ae398231ec6f906a6080c67e8b510c793ade33283c907d1313e32f87810df2313a672c65f19c931463c186f918a139ce3478e7296ff1a145bf4eb585961e5c10582ea9d67075c16f4e699cd2138a758c4670ba13abe27784e9030e031c0814ead99fa1d7c31a47218e42318c3d687da9d57344c745ce8b0c4d3aa61c18e550e513a9e5ae84b09d371eb474d4ea589161372751cb1511953a861a9829707053a7e24a84c89d3b1be467e87df0f5a33ba74dc7af16e93a6607984ea9d2f1d9431a4e958c0a1dda749c5730995318e2368c629d231d9430e4e8f8be62c5431a47198d0a189c21c874b0e820a0c38c4e8d8d1e326a745c03d078139fe33085f31cfd3a261e486349d0f1fa43f5859906961744742cb6107053a0e2cc87e898931e2428f8c489d032c2425a4e7f91f223f4492884d10ea186c1f382190c7539f631a8937126622744bd84dd0ec2389a64dc78b193539ee24584b509ba2c2447c4e79925a222c6754b39833212d459c811480730efc01c862e9cef39543934e75834e0a6c02d84670ce2046c42e885b112a22dc48c872b07061f5c2e84a9389be2a4c08a4e738a4a1e8a738c8011c4139be54984e09cdb1e1c3bb4e6b8dae1f2a734c89d126d399e3f987ea9ccb15ec40087cc986714246194e63909a246a730c29b19d5397e0f281f7083d397607985991339311662283849cb722f45924bb38eea132a344c6891765009601280689cb328ec3d58a569caf06541bf4e55912a22e25f3c77b01b2159c5f38de69ca71e2c2888b3a9ca30a2c14687ea973b1df41cf866f183a2e7430f4e4d850a3932727c2cf19ad39360e782469c97201c3d1867b0d1e0f52724c15102aa05b403488351075391e46388da908718dc31a8203108539163ad8b3c9087210c1e54e43851a1702720c179020538fe23e84049c7b1324265803b078538ee02980d7023538e62488493160138de16582cd07212c3e07c80f7161d329e157847b194d38d61d98e310c5538ce3fe83670f263302718c771099938be3dc87a70f5223825b2cb650f8538060568c0c9a73119c283805b0ef61b04700839f0ebe185469c83ea9c5b2fcc715cb590e4d38a633483c90f0a0f9c1f4839908b6189c3a085f10de218d2713c7830b3e1f6270dc7bb16b21c926fdc7790d8237ea6a0c78311ee2d4c26e8d410fb135ae28185590ef61ef44b6892711de259c1cf866f183a386c70684b10d8e1afc3b4875b091e129c4708d6b03b6207a712c7890cae1944711c28d041d38863c585150f45387e25b8b39022d38760fa8cbe9c370e7c3378e198c2a1d942584e178c062cb270ac80708fa14942f74e13861a0304708c30b061a1a8c096886911c1383e06c8199182938363bd848d0aa237cc3de4ce38ff614546714df193e203a46f84e0b93b603a449e4e0981fe12745d54b8d89f62e32703c7870ff63062702c34101be0b7a6fac77b0a0a15646fa87b89337112c4cd8aa696930a6c5a44e03858e0b144a14ca989f632a20c6c125031a05425bcc72d0e4e11b42318b789bfb1dec2ac8dfc9c031414360866d00b60e7c3bd855908ce1ee41f58dff919e25b2630c50518c12c763bd8559163937f63d58327034e0a6c5b287bc9bf71eac1938df9853630126fbc49f058e1dda6fac96d11de12ca6f9c96d11de12c26f8c9f101be24426f7c5ff165937b603681649ba703446e9416782ce05cc2e64deb857617dc4244de9857a123c424427984f209bc1114de78f560ca459b4de584de23626f1c5f50c29378638587e89bbf037c07484869bbb236c2fb8818930b26144ef8b749bb70a4c1a9837c911b223441d4dd98cfa1e5c303820b0ca5375e4928b09074e076c6104da59b4a0c2a6eac6c9082a24fa6e9c1f51b0d374638087da9b9f0a640d183849b9b27cc1a08a329b972b8456a87fd15cd37260b5830c9b8f27b406f80e912a1071659a81c5062537162b186c50f71370e1c68389096137060fa8a1a9b7f238c2384d998bee36626dec5ff0cee18a26a2cd451afa) (ReplayFast.packedGroup 6 0x3ef637486d500313eee0f18f289f6f1b9c00c4fa1941a28145058fa1142134466888a4c95d30a047db4adf9f762ba456f866715c12ba6331866d15d13eee5078a130cbe28427dcc23b066e0b3c009828b04b63ede15183729f6b3ed4336867115353ed6570866f153d3ece360861e9f630eb42c384c89f5f0ed407584cc9f5b1fcc7d5c7cb088a1f327d4ca350ff628e27d3c74d0eae1eea7d2c9b90ff626aa7d1ca590ff629326c6caf715b61ff45774c6f88a220ec0468815128a363414d870680b301646374fa19426199450c4c95883632527cfc5730b0a34aa5e6c3471aa1265619b8137132a2f326ebc0db1bad333e06a8cce9f3b03e407b86f686c30d8418c4d1b8df2346a7cdc5830f99018e01680629f3307d47944243848625927cbc7dd04f61f627cac1a500aa04627c9c05b14852e863008ba09e572c2458c8f2a9b6718b4314843f1b653e4636586289f1f161c2ba8d2a9f1b04dc18d4f8b8d5e0c627c4c7cb1e3615dc3668d2a9f0f02fc07d4f69907e215407d4ebf964a3afc4594f598f4a3c9c5f987bd0d8e15345ba4c89859e181c0ef8c889ea7132c7ac8f56987330e41134eab892a2cec75781871eae002c0814e758efa23d449684b71516186a384c23f0d9e1c2435b4e4b826e151a713cd490f4535f671886268e43112c3904c47808a311a2cac0910b2915ae6be856a9673036459c4d398efa3d4a5b3c7891d5523062848e748fc319ac69c43db88aa392a15bc49516cd0136026804f0ca902962ac877b0f4a1ef44b38b531c4e13dc47b848b0f06167c26e896d11de12c44b8891d07b62f2413d87e102e2114402185cd0b92029440e88c7079a109c41288e30df211ca159c2b301220ada35dc3891181184630886ba9ae335f46b84c479b0a311a2cac04f0b292de66c28b788ad7113c2b546f788a21bda59cc77b167138663bd8e189e43241c790463d8f0218f24c3c66d130d0a56336829490ef141c43b4d698efa35a27b0c3891ec13d163c18f449e4b1df47924f2b8ef63caa760c4511d81318e2258c629d771de475d4ec7889e3b1a587c043161d32ee2278cba99df113c6774e978f0a3a5a71cc7711ed132663bd8c9892d30cac4b446598f1e19623f1c78f0fc52ea63bd8ba8871b0e3471c498593ca26127b3c2150c6534663cc8d1898f70ca463d4c518cbe314277ec7f91df938563478e149c97013c7254e0d8f5238326e2c77b1b8926ee19589ba9e4f1de47934c278cc2309a78ac7911e2931062ff8c409ce7201c7394ed38cf63b4a702c2c71c0935ce3d78d72875f1b641d74a75808e29d266fcd9b19bd36763cc8f6699c319f46704d9b8daa367267bc6d11b352f663c58cf6944f289c5ec4a7f956629fa4c9c2c31325256e221895a88ab013c22a43d7809e0f5a1eac04f07a93e160e782109f07199c14d82229673159c59c4f818ffe2e4a38cc1f90e32189a7bfcc9102313df63b6868b17412dce0688b729ef708fc18f4f79876613327bbc6d50f953dd6608811483f707ec16f4f738ada15e400c4f71916e0e0a2cac5c107aa11fc2f685e5035a16527b7cac1092a2b3a7b6c5f30cc2185a7b5c1890a82115a74bc8f7162a3a5c27043f789e60fdc2764eab8bfe1944687841b0d563aaa1e9c04f07a53da626484cb0076031c1cb46658cca1be45a24f67893a03fc2794f6588d206a42e94087810e08d27b1c3370266058a5d1c6610be62e8a765c7791e4e3b2a7b0c39d07422c027a2c59f17921d8426e489d93de03a47a2476b913a1daa7afc3430f953d763f687e9051e170420d84210d561f243e583450b1d3a0e250877689c7138c3788e829c331f044b688ef124e3862273c4e70fd1309e3be8c2692d315840d0896899332c2458c8c989eb704cc4c14f598b0e15d40074f57899a132c21f83c292d3174c4b487be8f871ac43bb47bf8f861d3c3df492f925e1c9a7aac06d02c13cd60658f349ea71b042ac872716b21ee27a8c78106a61c0c3ed4a618342156c5304f078f4a1b047834f4f8ef21b047164e818ef23a025cacb950c2d3d3660087f09e9703647a4c56719913d1e31580d107322e327a2c90501be27ba7a1c34b1dd93d06161833506353cfe2a4855b1a96276a664c77b19913cf657887f315e53c1622083c49d031b047828e809e77132c26480e307213ce61e283fe994716646514e818ef21b046f3c5f30cbe185a530ce810b99272e3bd8de6938f271c4e48ab909fe2ada4e4c50509f62b1a4e3c9c7139613dc4e4433d866a0cf4530835114e13cde0d38f2c9e6b05fc082423191b608c440e4b678a1a2d9a799c5b10fd900c601883c49cfb15845af4c218f4a31e25ebcb09124a30824f3c2c317ad243e4f3890e968b0f243c184fd0b3e39f43af8765168938f624a850d0af638f2798cab30da21b8c53f4f2f95661b743668a7e9e5b016c284811a85170a1c14581d49b771e446dd4b0b883a247c1c9804b0f222c2a28bc423002e00641ca8393123e16cc3c884f309d2145c0814f2b98ba1ee2794c34116613c9e3d386bf0f753c9625b87650c2937762fa8ddc9d9b15547664f23829605342e94f2184da174c2e680a702ea207278fc87b10393c763fa8bad8f1e2eb26f7c6731bdd3c6e2c586dd0f9d3c66132825b0d9e0922670c7090c0a338278bc7090c0a194a45fc8bf11c53c562d987fd0fd1)) (q (ReplayFast.packedGroup 6 0x269615089a480330a8400c4b9785422e5a64ec2a119392f4e1508bd2854b0a8415242a785420a9a583c2a1160d2ef61508bbc92b30a844ac40958542025225dc2a109750ef637383bc9dab2fb427643bb81d60eec26843bd877a18ba73bc2a11962005c00784231afd39562ff87769c6f31fc51a4e2f899200ec2654de78ae6161453f4dbf8a0a141c54c471785121c5a650cce10cfa0f4459d8ca10a7629fa384c6050e11346e1e38b5a9a2f143c57c4ce38936392a645c66d0c2d31fe3e6857f0ade3ddc53f4b89818204b45c480fa98e71a147734c6f8de239da630c4cb007638da62fcb5f0f7a1f5459044578ffe27ca18ec42117da115c0c4831b063a0b2411f8a1a98172bac5678aa118162b8a623cac113ea162457a44298b9a10a42e84c398a3232ca5cfc85301f52e6e2c485730b0a243a449caf5146a224c577496592ca0e0a361c6c319dd2cce0118b32968321ec69e4b0387320ffa0cfc46d033d2ba601e83c295672d04393402180422cca543c51f1c6929be1e484dc94db1b143df4a6b81d201c40b14a6985360df2532c42916e9291e1958b48829b1524639414b829a052c2e64a3d9e3e081a08fc11f07f90e061c08c5e941f079c0fc849907292806245859f14c126f612982de93531cb468b8eb0933717dc0e34995839e083a4b2ce550e550f160fa8c76865f2c0c32d41eb83d60ba6019826485430a8455942b585d2196a154c0f309e50a8e3c88efa85430bcc523420996362fca0efc58b0aee00620b0c8011f3502d6292851507a502c607282091fa627f407280b11f921b847e980b514a5039619b801304760aa405880e5065e077c0b0834b1c9d0a2e0b8811484ff1dec3bc8aba84c31b04109cd1b1bcd077e15286e104c1058619b82a90476039419782a1055a3f2c009800d132a3f1c56f81e304b6098c17982910d722bbc57b87a51daa2baa072c337002608ec1548fcd01623f2c19b8013001a265411d82a91f8e0394109827f172e0a2c0ef82a104c604c40b0428b81ca27f213fc23b1916098412d86e1039a283a109c0e5066e08ec154831d02620a844fe40e581ca02c419b823b055236fc3708a5281cb085405884251f960d7419b8013001a265411d82a91f8e0b3c0db871b03c6096c131829101261ae4222843d0426075463b8319063e03440ab80e515d22f4c17e80970be228f41a582150e362b7c527877904fe185c4968927117a222c4a68383044626fc59f8e610322311a13fca5103b60d2c2f989bf148a263c5248a3f0516086410182a311d209fc45a894b167e1cb4526847119c62e7c52542a3903e208407a819107063044089428b8516123c1518b09124a31846138a4d1352290a151c34b116a220c4a58383167e089c393872d0322293402d86fb1352266a145ca3f131e0d2c783881f04fe22d4441894b07061c9c0c886f30df631ba13fca3f148a1de44928b19184e38bc521855913522932109c27f042502c619b823b055236fc19b82a90476259409882a1137a02c47e88a0081630aa411d83370026078c12d82a3059e08ec009800d132a006430481e303aa0cdc72782a904b62e5c145896502620a8436789bd14de3f1c1ae83c51f9629b415a80b101720b847dc821314e229a40f182cf002a0bec63b8c7f138205642508ce3150e29ac3f08a6494df26f4009800d132a00643678337055208ec7e68a6e937b004c006899500321b3c4de8aef002600344ca80190d9e26f419b82a90476004c00689950032259409882a114263f1c1ba8e4f069618241ae83c5059e00540f182f304b6075415a828b18ee3ee41098291016202e45cb81fd02b2039463f89cf09422e6c5438fb497371e3c57787770942338c5438ad9153e069c02d8c38937b0dd4009800d132a006436786b9066e0aa411d896502620a8472786091f8e0d741e28fcb059e3f545078fd303c6096c15a8fb9052202c405c8b9705be1e3c504801501a2056407289bd142a1ddc2508ce3150e283450285590a0a3f042338f2b1735283e0f1834b04760b3c12d81d505160a4410982ad141d3f567ea8013001a265400c8337055208ec4b281310542393c11d8609059e078c0ea828b05c2084a7eac71b066e08ec15481e304c602d605a8fd89f6719b43bc81db074e3eca05ac013059e08ec19b831917a600344ca82a91f8e0d747828fcb1faa3f4c0f1825b016a02c405c8a5503c62924167823b06320dac18f801518fe31dc25082fb02b22a1c67189bf14861f845264fd99fa2082430382a904760cdc1678fd903c60ad612d81d504fe0ad27ecc3371fa63f44048808f06e6393a7ebc8bd167d3f567e98337002600344ca823b05523f1c5274fd3859e08ec303820b03c607527e8c2a90476004c19b8fcd85463f3267ac78919e926a629289a89f9f249c30b4fcd83c6096a7e5c00d002626547e48fbd1abd058622281609f930cdc11d82a91b7d2a1e28c8a869b7f078c1314803900634f2644c8131b7d0d761678fba85530cdc1ae8e4e8413082464442a18026322c15482a094332b8c57786c115e9283e5078a1314323c1c5084fc783ca3edc1314ebb88ce3aea7e2ca0d05362b627e1c7a517913f0638d8fb50cd6283a7dbc6d31f6d3efe14d8ea886bb08ec009800d132a0cdc167807500da00641ae8bd30c1225940c0895906e60a2c14782590d6d) (ReplayFast.packedGroup 6 0x168c82a46898706174c1378720835306a41c180a70ba507b60f686e5068e1f3c80186011f7a1a24407475188a2113c3ef458d924a186a128c15d02be01d412889610b19187e3c58f0b099a0ecc1ea8e5309de061c77446198c321d4430f4f598ef23d621aec35d066e1dd424b8499072a0c641dd823f001d42ee18c90bb063d431e7c08a52859f181c1678776a18b0684195837e88cb318c38288d9128e119441050a38342158485150c38cea17fc3c481c91a1e1b4468950c1876e18ba85fcec11d361f6a85ec7df0fba1ebc7604ea79dda17343b08ea68a07140c61750bb830204fa85cc6f90536167c2d1838312ca22cc233846d08c62c545a988430ebe41ca69fc29b0df234fc1c14f7b8ffe2dba520c3d314810b4616881331ef6005a85bc33b047e094c80287ce9f131ffc7c487cca16b1ffc73550b38ba602740a74899893604fa390c0a7011a1c8444c829e977f078c5df44f78b3e13da856c3271e1e28d463b80b1215942c651a90af977242b60f98942a11f076c8474f6b99662eac5f687751ed542ae05185d2a0c70f443ca86770bfe34340e490629d0b0a6c7428eb0a1530a640ce8382a14f19dc2ff8bb4a14b1dec851c32b164232d2850c1f3127942360f3908ca13f00dc1e147b78f6e12c2520c7890cea290284ec7a51b8a3b02820c2d12081426e5758e238cd22a820e4c6570ca20724711509983ae186a84bc2c30eed422617d908891631b5400b800f1161425636a8a1a948317fc7128657001a0724520509383e60b7a848c6f103fa1952847c3a70c3542360fc893ca1170d0c6214a3b86a228ea838d071158142261788a54a10f07e40f38942a08312748205085852228d462186db03ea09940388e02a1073d5c01e84cca10323341f34c1f8efa307a83fc33b0f9a1f2c7c5900289ef13dc5aa4e69974613f41e48e689d770a6c75d507d8536341282fc545094128de1988a369ed73dac18d505d9bb641741bf905f070941ee1d9868707f541e619589f497370f2423949e9973627a2832c2c920c9362e2ce8d8a9097212c45050778be62b8a751cea307cd41d60dc863a92bb0e544ae504b859a412a839c7db1ea21bfc677506d8efa41b2838c77d15c541be56c8fc51a0941b61cf8e7ea0d71b6c2e4c2a504c906563d2859f196a2d7c47c8971032a06a448e8b7508ba17227c2c2851f0941a61bc85cca0cf1f3c3e686d7101d41960e79060995f00440998caf0129418e36b86870c51073e17581cf063141861758319050a084273ec1a1065639f248fc91f03e628aa188c89f166a0c3418885f5069a22364468234a0bf0a6469e505d831e067440e505b8672354214ac29517fd33ee2268cfaa0b3207469e82930705415e3e687cf0dbe203a65cc39f124a2c2465c8c1ca0ab06542e6505391b2376c58882789f2f3e5c46c87d896cf19d45b350519b1e25d469b504f8f2e08341b182eaa09b3cbc3e7504b893a03fc0678bed1b39384e0f081ef128537266e48e1298bf1d5c3a68c5ea093069c3ab874d0a0a156458e87d516bd3b56166849d01fe3b540674c6591de116c632501f8c0e407a823c02f007a0ffa822c7cd0e7a1f3a5e5c0ed17952b165628783156d2a965528783152d410e07180ef1afd2dde5bb8af6a08304cc067503f8b0a253e0078019129d40f601d862ca077181c32d50398a92173251ec045147940de369862ca06b16e43f841f7877e07dc3164af395e61e0c5665033946a1b843678a7ea06310cc0138e48a05f1b9c3698a7e929f005c4a7502d8d0a389a815c6d1144d40a6007801700322412813c3390f95145e00785169f8f275c7e389fa9fd328b436a8fe8a04b1d5c3ae830d0616049c0948125103208c2811c74101721d0a810c57914fd0ac631686e70da629fc2b682b0a03f082c32b501d93323f9a80dc69f1d8d40665b083849c5738ac3dd501794b21e04528501594b21e0c5254d0b8eb21d343378d0aa027209c1134ad39be632d2565cad30f021e0c56550119e6629fa807c7f70fd13bee2b68efaa01b1c4c53f500b8e26181432d50098daa29fa803c01100122442802c5770b1634aa5c4c16b1711400e2bb858b14fd4006368862c9fff2b3c3c28aea9ffb286c36a8f9e9ff7132c1f784ce9ff31fd43e64ff786ce0b241754ff582be058c0bc80ab03653ec624a850f1f613fce24e87769df715e42868efb001e005c1c98b3a9fe314347f38e9e9fdf126c2a34fed8a2617b27f5c00f002e006448f4c618af61254286877718c23a7a7f4c017001e00644a84fe7877e0ee47f2c4231fc7005c00c83908777161c1dd4fe18e1a3c527efc7f70ffa2bc2656ccad14fd3f762bf856f14fd3f6e386867d0e813f6607981189fab0ed42684fd385921dda7e8c04b009e13ba7e6cc9d0fda1fac2de8fcb8e2202522cac595012921863ab874d10c13f2638d87cb0f9a1cbc3668cdf0a761fa27e3c5770daa281a576c17102312b4e5698aec9f8317fc0f6862a95a71e145694fbd868e2e127dcceff14a12a7654e850115953ede7db8a050cc228427dbc66f0cc62a725d6cbad0e1a0b8432a4eff8f0a292a755c4951d5613ba5b5c34716d5345e77f84e88543125468b41df8542077a058c2a10161039615080e49ea70a847a94f7385423ef278fc2a11f6d3bee1508f728a2f0a8428b400f8542003a00bc2a1002d)))) (q (q (q (ReplayFast.packedGroup 6 0x3aa43ed80a31d8104be3e689f501b226d45468ab1034e14141c18d4d1d420a6c14e8f0f142a0b0c5c28fab05de41c4571858f1402118c29d8cb10a7e14f45678aeb063e1e5411c8373030a364204fc1b513ea156c87080d9136a2ac40d385050e36027c4c0897912fe22f44158b09123a0e0c08d84b30e42174c0d480231b060f84239883111c60a4c412409f8e3606d44fa855b21c203644da8a8d1562069c282809f116a22dc45d8b0910b62474259811b1b161c842e980a31b06119204fc71b146a06d44fa855b21c203644da8ab1034e14141c19057025e248448b882b1612249408d84b3013e0e642538eed0fb6168c137829f00b6087c27b8aa107462b8c3438e1c89ef16743ed871b136a2a348398aeb1bca37bc35086a520e2185c57144a78e9e3172097c9f51a9a069c1c1855b01b226d455885051b162d5427b87210ba606a42cc8acf094e109422e842d1b06163c55088eb11ea14f458a882b10e604540a780f3018204bc5ee886510ce2bac463883f1ea20f2c137826b0ebe18fa253c505034e156c2e9845b03521c845aa8d8b070628d436f871b136a2a345588dd1094e1eb650a868985de2952253c291136a2a34558829317e23a6c8738ae288cb0f846e841b5836a203c51a84098f9a3ddc80141b5a15e06d20f6cce3209906d687081a7036a10244c08979117a2c241c1829103da1192204d0e1034e06d420484a7124222f41c1829108cb2a8451a869103d21b7c232826500e2380c16f815b2089129e0d385050ba6116c5508691146a11960f482ab0dbe097463690030f9d10260da840908ca245a204d0e1034e26d40da82150a0a362c20488b508cb2c240f6ca3503da07a415586df15c6099460e807101a2380c16f4409834e2a342e9845d0ea205143da8409164906d60da8a1488131c8434484650fb506d687081a7036a2454490891716a622f45848925164a0e0c1498299146a1024253854920ad129e51a86df0ea243840d389b50e36051428287b50f5a103445385a3107e023487588a5128a41c4571832d07461ec425984b10fb6129c3318704914f10944db87dd0e9e1ec475387cf1e1e0e641d190030aee0b445718e5f20011eb651a86df151a1d440a287b508ca3bb467787cf0d3e400a232c7b10f5a1ebc19688a711c1102687081a7036a248445e838305320a4c592891516a61d444158917028a141484483d900b63cdc297811901a203cc6c39085216241c45718465044319bc65c41b5a15e438420488bd11662d4c45b885b21d22a340d385051b16241c4da871b0e42174c0da829921d637448388e9115c506d68708409116e14140d385cd0b3e2b3c2cc85d30e4222f44598b5310b622148748aa1151a362c48389b50e3643b48388ae31d22374402a8f9504520884079865d0cc607f4575879507a206d45ee4e91884e10ac74850eda1c2102445b88bd11662d4c42d90e921d5374623988e511c6231441287ad1ba143ae5508687146a419c5968601200543a60d3850521120f6402d8f370a5e046406880f31b0e42c42e687dd0a921294256875f14aa419c1608ae30cde39d2858c3d9136e16642cf8acf133a12748584409a1c21024857c5492103415c51a44658f6a11943ee87b10659119602d81a7136a141484488a5114e20fc23287dd130220ac79b811901a203e452a8a35159e361c76a90ae88cb15243d69057143e3422204c1a707060a641498b250a0a362c48389b50e3605143da87210b9a174c40e883f104a20ec2cf845b118e2294471832d0f62420423983cb08121034213842b21d243ac23287db12f641c47488ae2a1d7141457186630be61864491892b162a23cc31d84b304023b72874c2910dae2a8434387450de21f6c4bc8b0921d212ca840c7b1034e26d41c1829905262074429845b0b3e141402d845d21d642044c0882b0236046406a80faa1032a343d887db0de2117402d89b505320a4c22d859f052214148398a75146a1b7c3a2865d20e22b8c1cf8cb9210143ae0d3838305320a4436b90e7034e14144c0882b023643a60689084a1cf26d43ed86f10e8a19cc546907315d543965b0837e9aaf0e0c14e8d5698db1b346364ce38aee338a818c0d910b2216c4368b09116e0554259837f1bb6373c81850e388663922827c2c909423cd474a8eb5209e091a823cd0121713b563cc8ed4806b00d4823816302ca12040bb81b2a1c342e486cd0891a0142e684489d092771ba449d4e9d8dc61f3a418c5050966174c08d80a31b060f84239805d106223a26b8c7db21b21f721d5c5672149000e2828d71000603ec2cf8b8d08520eaa5cac05302351b0e85c8d3e88c71be432f8cfd1d3a118c3d6875f0fbe1b0c5ca8724a173199c85c50df91860ea286ec7cd1f56225a86dc6d5047e097222bc5490ab6115c3e648979962163a14fc897053d42f637e827c9d53155c23185d28b8f3b0485f90bd052e171c7544d579d420e0c85f85a31aad43662d18ec0a1af180431450d58b16434e37487cea1a324842e950cf8676415a5f4c5a317d141a63d7859d20d21f726dbc68b0c5e18a41db8db6941f0ecc5078bfca19b0ecc6358a0f941e133201fc3b1007d3ab637c8b1516a63ab2800c60120013a4e24b8e928ccb29445298a4b0cca290a865cf8b1a55432651a834113e941564b68e91924e23bc74884b08e43) (ReplayFast.packedGroup 6 0x32d44b98971117a24747848ec905361c82432c3511e1e27d419980b1191a0d2c4d090ac90171dec2ac87a50a0a20ec4318721122a245c5848b19199e1ee409586c70d7e35cc5ba4721904223a43bd85590f4a362c2e984f716ea11cc35f839f20aa1ee227bc77b0d8e3a44642432d8ef615643d286c10cda1ee469c89710fae247477b421fa112001440589d1034e285410f855b214a2bd210fc4f7034e26d4282821f116622d445b88bb16a62c2458c8885123a1d446c58a8d15ea2bbc3d285590ef61f6c3dc8ccf0ba61bc435086b908b610ac3a38741082a23846ea82910cba25146d8827904461c14100881e843f27d427b8b25043e2bd41938f0e843f2cfc1498299164a0c8c0d389b50a0a087c4bc897f163224744838d8b10ca2a3451a8af515de02c42ac877b191a1ee439085d3210a10ac75e8ae2843f0bfc59f829305322c944da875110ca1f742d1883f114a0cb45468aef034e26d459f829305321d443ee85a3107e215441d87db17922c941918a35043e02c4646908515c621a42ac87dd0b4616743a885051bea3cac5ce83a3122e37442e9421f8ef615642d182930532069c28280d101aa3b7407d908515c6087c434c6a10d8e33ba10fc7b912e625b441589270232087c6cc48658f4a2bd227bca15034e26d4282829b151a2bd459f87a50ab222cc45a8eed10ce2d4c58c859d1b8a35c2002c0050b8e13da2c5c58b1d39209e7ba83828b8f0bcc52644f7800a2b6a252c9af0b5100168708005066a12946928d81095f156c06c8351034e141422b8c2c894b2e3c00244579506027a0e2c1a70a0a034445b885b022a22ec48e8ea91b1636244598b53013e0be42a487cf0d7203cc3a881a705e628fc4fe86c30b8e34a452880f9148631b4525409f917624740d385051066209a002c09f21c21414844800506960d4469282c31e820c645f68057028a03640e280c905e603c450d8b4d03e600cc17c823f036a3e040ac41b594361f343e78d510f361e7c3748a4f1a561df42a281b482b332c40ac858f0126111413241c585860bcc16f8a1b169a072c0f981f504a624f452787cb019a1df43cd879f036b28042768a4a80af0b0c18c8f4100ae03241798a1b1c9e382a02bc2c305e606d416f4005813e438400284f708ae015c14f401b81be006a096c1a719da0a6442d8f7080af1ec403e808100f6069c282829d070622cc45b8b5310b634543ed8d630fba1bd42cc812d02360454676805701e60be45028a111872282a096c89f0a96155c2ad80db01aa129425782f3147e342446d881910d20aec09681c488af152469287cd05861ffc3e78457034e141414e8383116e216c43282f319da2bea432c5490f9e0b0c2ad80d105e62cca27bd0e1013e00142ab854b09ee229c432829e983b0bcc57dc2f913f9298e4ef80df01d20e1a432c1a70a0a0bcc17c8865116622dc5a9885b0ea235b41ab8d89147e42fa453c5491a4a1f3416187ff0f9e298c22bc4571466229c05882df1c0a006e074801a94c7152469287cf0d72156c0d3850505e62bec1c188b3116e2d4c42d8d89022a307462e854b0aae156c5314c6d8a323daa531c7510586069c51f8a1b13b626442e386c30162037c07480f914c635fa57dcd250ab62bec14d8c5d85f230f64eb89fb0162037c07488fe89ef438404f80050a96155c0d3850501a20bcc27b8383116622dc5a9885b1b1230743d88a3f1ae20f8260ec2f30ab6152469282c30f9e2cce16f8a1b13b62ee412c81f31ec624f257dc2f90ab6152469287cd05861ffc3e782df114e0a6c4eb89fb016209640f98f6311fd229e22b8a3304a62bec6cd4005914e0012541c8b71176216c48e90ab0235229e28281a7053e219e14e846d187a0e0a1cdc2f3131d053e1c4802305363b041cd805c800b0be40a78d2505e6069c002846490cb069c1c1829b13f911960d384650705001628287b11dda168c45988b5116e22ec44f8b531612216c48e8d89104e036406a829f0f621f6c77685a30b3a113c37e8ea90dea35c40028dc30eaa33c2419c5a30e423bb448b88319612129a0a7c4f7029d209e28285d31b1622cc45a88b716a62c2442d812e89ef0bcc17c846593fa118e14d83e0829f069c2828383116622d445b88bb16a62c2442d891d0e42174c0a7846d053f0bcc1f0414f8a0a174c6c58d89058604bc06880d9029e0bcc16f81b5063104be2828d890ea2046c25984a71b060e24097414f8a0a362c3a882c301a2036417982df029e0a7c1f08ea9217d0f868638a1a853f099c1b98181063e06d650d90b713b5053e50f8dc321161df4541409f813e0d440a785490ab63c3c51a90cf13e9053e87081a7136a027c1a9835506a20d2c2828ab114aa3c3c51a8cc51e82415c091853f2006163c4fa84251f560364407871b05de28540a7806980d2065c42c885b10da2464859406990422094474883308e601a4868414f81b22ac40d385051e6e06d41bb903080d320ac4398e3b00d2053a0dac3d901b2016c79b8bf110ba2b8c4138def213608a2097c3e11ae2374204fc1b513ea156c87080d91562069c282809f15de04bc4c0897912fe22f44158b09123a0e0c750811b09661c840d4850305362cca097c09f15de203c51a81b513ea156c87080d9136a2a340d38505211204bc45a88b711762c2442d891d094e046c6c587210ba6)) (q (ReplayFast.packedGroup 6 0x1b7c155905702b60992010c0d1038a069c03485050ab600841488457070500860e28505034e01a4068855b10660dd43e99089000602940ac8073095e05142518af5136a075c5468ab11e1e285451a90db20ae027c36f844515de29fc0a785310041027e17781eb04ca0974078844700ee08e4064808f06e63d02039c159014a2bd45c787d306ea000c052806902b207148448af5042a075c6c380d1215e141409681a7136a01cc419809f02362c9459f885710b2216c14d8b53161224643a89069094e12cc2e985cd0712360c6e88a3515de41cc1cf8aeb1bde2b8a0e2d0b902b3056460e4021894e2d74010414f8a0a069c433809f1d42209441683831dda167401089151242245c5a9882b16121f6c08d814f096500860d3850510ce027c75085031d52355c4c0882b0042046a0acd0d9014a07142758d25095e05620e2d0d905e60be4034800303ae16440e28d250f62152c16f8773058a069c522898f147e0f842328d290d8622cc5218a5116a619fc71283d11a21152e86c81c51a4a1ec42c882f300d20344282812d131e28fc1f0829b167e22cc04f8b530a96155c6b841c5a1b21414034800303ae0b0c16f80d1025a164417982f90fa611940e283e08b230bcc0528a56877b056c2bb81df1ee608f413141b597023ac20accd8113ed01a61a88f0f2112000c05281b50f5a1f4c00180a506960d4c1aa9089036a42e44da82c303ae2bd419a82df00d2156c051406983ae069c1ba8a3505860cd416f8f410192048c10a84a320ae393c4328cb11286163c0198425088a3eac0ac82650e361cfc1de806889ef2474483406981a2141455880a315c62fc403441b586a20d2c0eb8d2505860be41798a57066a3d0416f84f7036a0cd41a5814500ad06d60688b4d01921f4c5f689bf0a0a0d44692834b09460dd44ed80f10066286c6078159036913de38d83e089d70cd451b41a98db61a143178c1304ca00dc1e040a58f4a1dec00181d721c206a405290a3163a0c8c1938f0f0586028c16f421f991a27d2095c2ef14290296844800303ae43840d480a506460cac1a8812b043e27fc1778a3a843f0b0c16f8c3d05de286c4ed80b11c0a382a095c35106ea08540958d86814b0d541a981a914aa2ac417780a5142906a628281a70ab21e943bd81d705f20bcc0d490a3163a3bb41918327089e167469282c305be034461e8073025a046c04f885710b2216c59f8b5316123cac48c829b0fb6370c25985d30d42184c2138dd48353075c1a98355147629144fe82c3014a0c8c19582df1436276c06f80b11c15029628281a70ab21dec0528cb512e625b445e882b11de373c7848ccf043a001408c412b9e1e028e51a886513e901ce282812d043a027c59f40038fa60dd42518003142100160218f6880071f4c1ba84a3114a1f4c1ba84a30006028c00290890a0a0d4478782c3069615643bd82f905e627f403989151242245c4158b091632333c65a83230656286c4ed80b1025633b406882df13424282095c5590ef632d450d832b0f4a1ee45228a3f131e0d541a983511076218c0958d73035237144d841a993b626445228a3f131e069c1a88f0f06aa0d4c529880b035101ce17982f913fa14140d383511e1e0d2c2ac84a31dee174c2cc859f08b6292c3c5821f09ee294c39080971eca290c28c8a1b13220b0c19889e71c9e0c645a68239047e13b42758095019a151409883931a56164403986e107621122390c721143513de3e983750e36119c196880d09ed1c861a88f0f06623bdc2cf8a4b0f1626445228a3f131e14140d382c306aa0d4c1a5872114a6293c3428e171886387401d8d7f0192279a10fc5050ab2069c2e9845b05e6291451f898f05f227f41a88f0f06aa0d4c3e9829105320a6c50d872114a60cc45278685025d028e3e98375094622943e983750946001400182f9014504be0fa8a04814714140d387a50ab23bb42d1844f163a0c9c852877b05e627f44c78a3f025e028c48a8921122e2d4c45e8b190fb62cfc3dc86f105220a6414d82930d72294c40587430d0a293a051c505034e1e942ac8eed0b3e292c51f898f0ef6028c5298d291d52087c27bca4317b2293a051c1a70ab242944ed8a1b132228fc4c787a5163a0c9c692871b014606a65278685140104be17981a70ab242944ed8a1b132228fc4c787a5163a0c9c69285051dda168c227880d0f3a1c6c5008a4f0146248445e8b3f053204ba051c505034e1e942ac8eed0b46113c58e8327214a028c59f81a9025f0a4c40540a38a0a15643d281a70ba613dc776859f0b461674227877b116622d445b812f16a62c64110885b01aa1ee46e8807f01452846001800519fd08863be8220940b1b6c596874504ba08e45d34a0181620f1459680e901be0e5a453c0db172904be45b885b116a2c244598b53034e1414096812e914b4224680800290d3127407f84ec90cb02c464640038d12000a051c5050ab2028a10fc7a51dda167443386c11ae22dec3dc4003a112001410f89d100062852051cd8b0ba61c8436386bf0146236c5cf81188007069c4da850506a60d5443280d915ea1dec1958c21175225b45588a8d116a216448b88ef20ba3b245a48e3b1c1e308c46188530e42000a432c1a7136a14141a9835506a22bd42ac877b15622a344fa8a3514aa3c3c19980b1058232346218ae310ca) (ReplayFast.packedGroup 6 0x290c528878b00e6145446b84d30756276c522898f147e07bc0038d2483df0ccc50d80b110be07cc16e893d10663d8c03a82d081cb293c1d580731f6e07bc19183271a4a0394521850700b6056c52540e5858627c40728a3083df290c5258a510ef60e7c02d84fb09161e941e48a45147e286c83683e703de325c46588d5119a34945a988bd1bae37ac7a8882c89530f543d2834b1476293c5288a45131e290c7db850700b6286c0f7878b0a2a235c39683310952276a0f7ca43073e17cc3bd8a4b094a0dcc1e480b107ce217c0f788cc82b70e7c3bd848b07920f9c4668b09124a056a003c507073e383402d86630ef605bc5a98c830b323a6433185f3000e036c6eb8859022d05be02d88b31196259c6e78d7b1bb60fac65a8f2714c9001e70687a50ef601cc2e2889f16a6320c3ed8f510b321bfc27484891c3e2cd406a82bb102a001c48488910b5208d40b7830e862f0c5c0ae482d9b9e2c3a396c32b04c3141c13046278332036441681e0894b293c5218a4b13b60e7c1b943ed9b5e36a203cc07919fd0e1e3368507073e39845eb888286bf344c683865280f301e469342618332159c8188e0e80f301e46b2411193f630f463b40798f4a098414d8079089611446b7886712fa19743368895155a1ca42ff8a250d722caa03cd0d90f4a1edc14d82610c621f4c1ba8111120e0c8c1938d2505e60e1c33a85ff05860fb435c86271a2602940fa803d05ba239c4ec8133094a0e0c0c5815d02be111c03c8091011e0d7a252c7a50f6e21fa1f6c4a30fa601cc2ff86750f4a1edc14d877b0f12171443f8383031606440d18a1b03ea0f14689862b01a21b9c369839900760f0468785251a1a0fb402784a50f7215242f38599190625e45848b8d0e5912963d2877b12ce25b45a988ef0fb6320c5ef8b8d0dfa269c252487f8bfe19d43d2877b0fa6128c45988b516a62c243ed86f1009a286c0fa83c51a2618ac06886e70da60e6401d8b8d07823434396c9eb1fd602c4702841c895b35841c186fd0322068c4b7909d0aa21ee21c3c7a50f6e01cc22f86c1070d117e16189ef145e02c444e8c7703e612b448243878f4a1edc14d877b0cda358437a86fd143625bc6e287b90a92154422f8383031606440d18985070e263c84e43878162298c63b815f03e604cc1c3445f8cda1dec45a892508be263c010c29b0cda22e444a872d0ef622d44928d991f6622dc44287a51ac21bf44b787b90aa2371437a80730b8a008447088c510fe23946d5847092df19b414d80730b8a25cc4b6896f117a222c4778927112a0e0c6cc872d0322068c0208a3d044d117e1c4838f0c2900863d2829b0cda358437e86f50ef6141c02d839f151e33e40ec845f08d626c43dc855111b62dd440c8191004126c64b3897312da2d4c45e88cf19060e0c1f38cbb032229d2483c7a505361dec1be88b3116a22dc5a98b19110a1f6c5f986f10e3a1ae4360890710fb0bcc5274111a1b21e943db826100e60d2c1a88d2502220c8c17989db14360b0c7c684a98162217c0f9893d01be20cc4d280751ec5081e336877b12e625b4254882b124e07f46cc82eb040e03cc43c887d1dba023402a8112895319b43bd897312da25bc44588ef124e22546d882271b321cb402a84a91076158c1d18edd102a123c25c41118f1218c403985c5021e0bcc527867502221ae46e08d12822301cc2e28631021e293c2ff898f06aa0d4c14d87a50ef61f4c3dd896712e625b44b788f7117a23bc44a8dcf070a208408888c911d219c41e68a431a1a292c24584fb1a82325c3eb810b0e5210bc2384803816a2d9a088c7a50ef61eec4b688ef12e6222c7168c550de2010462b8652821f1b0414d87a50ef61eec4b988bd070a373c4b6892711de222c1aa83530cda366462a8041044e01144014041808204440878d8309512446099883302bd241e3c486750bfe364c68948ff85f626fa130c26119fd229602d822690c7068c6e78055116e216c4428da7022509866b282611a4d12b600888628953015402d8aa6843318543dc8219095212b408d48679ade2d5c6c2426185f60bcc1308a5081cb03948038df118ee07cc4888863826620cc7b1815f00da2ef2419c5710b020b42130c29b0f4a1dec33389bf0f6e286c4ed8833064e3494072885f03ae07d41308a4e90bf276c7028e0b18ed20ce4ed829b20fa053c6928a4f01ca0f1406f8e0a905b217c08a43ab83320eaa405ce0f18222d223dbc32b16921c8658d81e08d87003c2c8c58102c908165a082048aaf0a6c681438186a20c941c0454b9e5e29fc257c57f0f910dce24584f906e5119651a845783e6078c4a143738ef6159c6f981e0855720143d88f0f066a09763e687cb0ade3cba0f7c925213107ae3bd87bb12da249c6138ae283c31dec1958b36838b122c27c8a6e82b71edc61341598aa21ef20a7c6f90cbe3d3a096c12d03d207840f788e6825b27ec0f981e311fd03d60d1883a814b079c5ed409f82663fd47b180cf00ea127c1684073800601a652682f315b5008606a80f5104d000e052815915ea2e3c00181d700421f4c1ba80a502b207148448af505be0b0c6c38e031e1e12bc4fa8a350812415c038880f0f8a0aac1324021814a05640e28af5004213ac1a28f0f095e27d2010c0210fa60dd400180a502b201cc57a81d7142a27d451a8409101e))) (q (q (ReplayFast.packedGroup 6 0x22d41a0889f16320c345f58fa70f7a048c11686b9143215242ff81f5140236f4316888707812d06179871b004243843ab8af50f6e27d43e98b77146a028c5998b3788ae31da599c0ff20811d463ca85ff1fe6421a2b2c5530aca1d4227cc23b2175065627e8194826f04dc4ed415b89f2056a595c79918c12ab62878aac832713fc0c941958f0606523a8c751217d0cee27f8ef0821f0cdc08741ed867607b247cc54d11f1056e330815a95070694541464f8f26193a583c7f51f912ab63ca8ca0954f1de4603419381f2064a547c7811d59073e16581ce871f0e3c6ee4a758f0a39a2535c337195d299e3c98fcc8c7b199c31e4911866e244212ec80504b90ef61a383bc88130d1c2044a6586a24142531c77d211d29062228fc6946f0d1c86a43398672436a0e2c7850389011e0238cfa944b0b245f04a218f0a2e8a508c331177d0b4619b82d0940b1e4c7e946798cf23f02500c34114d527fe2bb8bcc8097012c71c48698f3221a24fbc791206927c63c38e66937b1e4c7fb49b18f1e32da4cac78f201526163cb901e87b70b147dd40b5816a0f6a4bec443213d0a1614289948e4b19dc1e9471d9b4612e22c8c79715d511c6393872b085611c20cec19d070912b60cc80d902290f8e6bb8d751a89084e0f480a318ed043e05889b71f1a0c644d08239047e250c25d8a7f00e21642010c021000e1a22010c00715ea001c5778007142a1c94109810f0041081e5338118821f1e943db829b02121dec003837515d627d42ff810f040e22cc45a88b711722d4c58c88cf112a1f6c51a890703ea0d041938d8717e6323435c871f0e3a36f431682fd15420e643cb820b0a0e0f8a103c37d064e241a087c7a50f6e0d44483402185361e943bd800700e6171454689b515622b8c50c866d021e0084256410f8f4a1edc4fa8aeb156226d4546829b0ef60d2c1a8835306aa043c7878a5506460de416180a30f2e3e3451a8207198e1ee453f854900ea3d8c8564979864e25be19589068427001c109872515ea001c5778007142a1e9400387b711ca241a4a5c77b1b9e3b6c65a4907946a3c3c05183c491cb0c9c83e42138e4a084c0038af48427001c1098aee8cbf1dec2b186c70f71086616090611e6a279a109c63115be197c0038ae3000e285436085f30df21e943bd829b1e0e1c9c1098379129225544a58b151056249458c821919c91c96392800714a91c9600382f113a1197e3bd800715c6053e37c8f4f0536053a254c62914421b9c369800e88971494612429d8332036441342058d5a182a0fdc6150e4e1c941d1829d191103d60c880f4837313e460f414f8cbe1be436087a517e63a040a78e1b12ce0a7414b844b162a2d4c67287db008a06e4102400785f2001c6b241a999fa2d44628400780e6001c40088e50a4a309486c810900f206a460c868b0eda1e345da84a91002241c19a81fb1a49241e3e687cb1f5615bc3688d2a8353001c039880111ca43640848079094606a4692890706460c940b087d0920f01cc4008525184a0bcc529907d14a106a640081a9066a1f343e58fab0ade0b0c00586d5002e003c85d80f1137907ee519907d1461002e37686af05860c7c85d800b002a03240fd48038fa6128c405871910062d3a38cc8010e31202e4008323170a12a619184a89007128c3e98801100625bc4058d25113a0584483480b83521f2c3e68fab0da215bc67b880b121d25be1a283351a4a2274483c9f320fa27c2472c8e5000e1c6c14f834311cf0bcc50d48e591ca2d3a458ca231ee622c2472d0d9000e219c03947d1864628743e888178f9a205c3e547d18afe1ba43e8489d9c1e30446a6486790020bcc5298867111f0c8c3e687cb1f5615bc84a8d2a90ff0d2c51d82c31e820c643e687cb1f5614fc3578d2a90cf202c4ed8845868a058238cc6850dae31cc1798b0714821c64314480390062e0a40bc6d50ade243a254c7cb0f9a3eac368856f144d12965208515170506a62c18bc6800f33fc0038d6480f314941ed8e14800f01e486c81a9000d083e40c8817111e0c3c13a8dac838323544c083e709b2320a0dec8bd1116373c6ed883b108a06f40e08224835319ec3c487a500e6201c25182f31ce63b9c3d18a4109ea06a4193832b1a4a129409bc137143506a62518a41149e06a43378a428353128c5208073035212a41e98a4314360d041cf8e0d00b60eac3c487a50ef601cc522898f147e292c24581371a4a05bc5a98c830fb6169c37886550ca207f40e885f10ee6083c73a8b3504ce22f444582bd0576373c112881d03df076c40c413793220d0416180b110be07bc16e81370ae2057c0d68bbc89531e9425241a98f4a0d2c51d8a45131e290c25282c3066609847c681ee800f4364084807300f2201c003868f0a4a385422a87a2800f436403c800705e61a140d48327065620cc69241a980e61a1477387a51496122c27d8f4b10ce06a451889f1165a0d0470b87731be2310a0d4c4fb0f4a122c7a5877b00e6201c25189db14861a1402d84a9117a0df450d829103ea0d040d4486789f61e942458f4b147620ce4c889db1402286a254c8d5127225cc71486b917e5039645e882b1116373c6d7883b161e3b7a003d0d905e601cc25480e5149e1e2c039851507aa235c1d58007064e07bc692482d81d21cb60f98c7683df07bc4ed400787aa) (ReplayFast.packedGroup 6 0x1ed408484a3027600cc2c18f67146a26dc25d820d068a0b0463f85e10bb221a422b82df191a181c11b81d4806704343e990e1065a0bcc5bb878115d6040409d8f0f0eba0b0410a87b50212128c4fa8c2d064a22744598aa1113e0f442898e0917d608b451a834318fe115c16f80f1007600cc08f82630f8a18ca08fc5e3023d04ee4db82c105361c6c19a81fa82030434179878115d61f4c5bb82c1065a438438d84a306ea0d2c1a8833d1e1e0404407907f21b904362ee807305e6438414d8215065a1ed408484a306ea26dc09d8797027e3c3c3d8810d048627d41a285831ece062c25d8383041a22cc45b8b5310b622143ee87db0b321bc41338aa1182a33ac06881d71b0d099e1e88513065d090e17985dd027604fc0868f0f0f621e5c03990e1185a22744598aa116a60f4428987dd0fb616643788cb309d21dc4172865a821b3c3c3d887970c622a344db89b500e61714870829b065a1ed408484a3159e13ec245824313ea160c7b3818b09760e0c133820d116622d445b88f716a6216c44287dd0fb6169c37886f5056a04342ff865b0e4a194a086cb09151a26d4251907115c615ac3368deb021a3b7443c83ec856b13ec64b811900b601540234243a1c213ec3d8829b033230b419280d9104e22cc45a88b701f22d4c4368b0910b60d5c3ee87db032e16942b28ec1096610cc0aa413f82760bcc4db85dd00e60b0414d832d21c21c6c3e98335027e07ee080836506c6025434a83630f2e05140cc8383116e216c7078aa107a2144c70488d7217607ec3e587cf0afe175c53f8cb30c0a1acc15a41fb88b21abc53f86e91c9a40ec123413f865a0cd409d82f3136e17740398acf027e0d941b18095012e1a54870832d066a0a6c0cc8383116e216c7078aa103f6429c51a41fba1c213ec0cc829b070622dc42d8e3b1c1e22e444a88b5124a2c244598b5301b2209c07c80f709162ac454689b500e6171419684a320e22b8c654842f0cda165c2a485650aa61f3c37e838f0d7207ea09fd0e105e62b3c27d832d066a04ec3cb863115622a344da85dd00e60b0414d810909463d0418c8b5d1e6a033411689f505d61ddc0cc80d903fa17fc1c1882720e22b8c45c80f9070e42f41f1413b8bba01cc17990e105360cb43da810909462bac09d8f0f1ac634144c08325117a27d41c1858303163d9a09dc2f315d626dc2ee8073065a438419a813b09a612a41b28363012a1edc09f89f50b061f3c79885af19c504fe19a89b7058205140cc88611a7e1f2c3e785990afe15bc2ed886914fe04fc8438243083e400401d82de8f6f025c196833515622a344db89b50b8a128c8388ae3146a1edc4fa80a30b0612ec6f647b78cce1be4870829b03320e1c1c188b311722a3c44a83cb117e11c2254c32d066a0bcc5a8889882770cb419a82f315d626dc2ee8073159e04ec1b28363012a12a434ac9f50b0612ec4fa8a35014637b2254d0e109f6199c14d819901b20e0c4138d3f11661364547413b87ae0cb419a82f300e6085438d8b510d2a12a409d45dd86a23c3c2ee834b00e60bcc870832d1106040619a87970582042425181010bfe1edc3a8909705be127424d80f11e6240f2080c33505823d0408089f50b063e343e78f8b16f729fc51b8a3482032b8c251907115622a344da8797028a0e1c55083d10a26382446b813f0202060c659438781b219b4283839f1c1e0e1c42c81d903b62c2449284b71e4a123430848838bba1e5c19682c109460d2c7a080cd0eee17fc87081091e6a0bac0fe833500e60bcc5678b5d110627d2066c0cd20bd220e1798ab1151a26d42ee863106a60d5416084a320e22b8c44183e296bb3d0479a8eb5066a0b0418c879713423e34646810f209d0f8e33690e109f60a6c0cc83e3105638ec5ae43e3a1c20364336848b09f60a6c47a890112aa10bc25a85970aa60f8c5ba885d00aa404a5aec0d909f620ac44584ad032e088c0ec8b0e910719b424590e109f60a6c02d839f044e220c444888b1612375c44d8e7503720fac2fb80d508d6365a2eec3511e1e0d2c03982f3065a0cd45a885dc96af003c00c8d7e8bbb0cb41a585dd05e6226619a82150f32419407f81011e820b0451a8e4f198a115c305894305be425c07488988bbb0d2c196833500e60bcc2ee8b51865a21843e7857f0ade29fc443ccc5146921863728a348f6f160c7c6858b1ab629fa2eec7b7042a0f5c179871b0d2a17721f1c48b1b2a10bc1f1804709b91776196834b00e60bcc09dc33505820c647a08aa1146a393c63f8cc50bba31dc22b825302761f3c2bf8a7e8bbb03244a1803b005a0ffc2ee84008f6f0d2c10a832d066a0b0418c8f8521c204247a08f3505d61db4179871b07b21a6c2548bb5146912a61798aeb21c2141c338805b05e62b3c5718c5107920e7c751432d910e295457d88870e36008452a87d3202e295c14d832d14763c3c1938a1b06fa22d458c8fa710c21ae47718a4e865b438438d80210eae221c52b87b714aa0dd43e99015202e0cb409b880d149a327c6948a42865b43843ab87b713b60ccc161821514aa1f4c80a90170e36128c1a58f8d065a293c33a85ff1a1a286c0fa84a8865b43843ab87b705360cb45a0c1371499221e179812b0e3600843c082f315d62bd43ab875d0e9a4384251829b0f6e27d45a08f0f06a20c9c1be8a351166)) (q (ReplayFast.packedGroup 6 0xd541a989fd148628fc4c78a4b149a0b0c02d81a70aae29443c486750bfe072425e87768aaf167c1e48669100e18f45a2845d08d23c0a260c51d092a1e2c7298ef91c410d5e24a88d713323fc20cac2f9111a016487084c11e1e0bcc4fe832706a206541ab8a5305360df445b88b9110a2254521835f853617fc33a878900b619c41af8e60832b065452888e514a5065628e819486bf089c0eb81fd06bd1306446805905e6208c28e84c1032b1a140ca876d165a286a260c5570f1219d42ff8a1b058607d41e2862b09821dda2abc9fd14a61e94528855714360d2c19883c501de038c727893c911b223402c48bf9a9e001c1798899a0922932446cd4f000e1e041798a510ca637bc50d4883a02a22060038a488f6f2924329c03314a503ae075816489ef1b843a5433b8f4a35bc555897f034e13da022c59f008a0cea228c50900b6216c4678f3716e60f9a02cccff10fa194c8708059064e3c3c22887b70a22125419582f9187a420c08847b782120cac19182f305f2275c61e8111025a04cc4c18107030a2682228c059064e3c3c19583230ca643841798451092a144416189db01da1eda43cce2f1e75218614d8a8518622cfa425c1e30476098a228c3d306560c8c0848823104e276c4258a430b3e069c1618b3101da04241ba850108a21c0c50d8a5114a602c40f987890cf62fec49e8f8f013d212e19182c3166203b41ba8a2d016207cc172895088a328fc3378451131e0cec526482785860c8c1ba8a2b13d602c479480ed05ca247a411c32b026d1c0e33786c10536119c4d4433b80b613fc2cf81a70f061e9433183c9168a1bfc381863d08ba11a44038ec516ea03e419d4807990e1534411463d8ba2398c1f443e38792198c3d2829b0c7a0f8c62747b7a1062cc202cc2f315f62d3c02c90e10ca6042417988070a2212543c586951fa20f5441388610f6e212a433c1a71d7e3974597484b842a294c4ed867b01da286c7a984cd21060d043678f1712fa0a1413147b780b61de43d28a45147e263c52685090f6e39f2413c511092a02d44138ee513b5209e1048a52900f1f4c1e99015100e209c51f884b03ae292c52689db1436167c0768c7714763afa430c7a51d762932425c05b0cde1f4c80a879714a2294c33d8725149608543bc87a5148a263c52689db034e167c6228a1b1d7e2d7c149829907b60d542ae854d1eb238945ba896d0be21afc7e74827900e1474528835714a61e5c4ed81d71db2286a403c20914a629441ab87250ef2292c526872b8f4a1caa3dbce5d0df91e5e3bc86c11cc23b445f9472b8b3e39f21abc51d06ad08263bc86c104122d2202cd0e10ca6042431883d505e61a5402c8a428d2b14443c58eaa80b343843bc8a45147e1a54525898f1322286c4ed805901da0d041ed8a4d0a3a2dc4634849903e60e5234ac6950f021e94525898f0e551a565228a3f131e1a5452546fd83321de43d28b2f18ea046414c885916321bf43dd472b879214040ec81db0ef2066439587bb1e4e3b3430986c711b60e3473f881901ee1382395c96712e62c5445e8d2f14410116021804514e901663c080590b3e3afa228c45115522d1455547258a12140456342378ef21e9411b8cb5073225cc266882b1dad1bf67938ecd0d8e3b12352c5330922137234ac3c90a02016c33185f30332311414982990d2a15542b486a510ae220471d8119044a080458746a58f022c545a986350dfe32ec7628c828d2b0664280805b0ef21e9411b8cb50742259c4b98b15117a20ac510905d023208046a1465385f218442ec8d4f19fe1d6c3a690e105e6293c4fe8a43149a141c1cf90490ab22fc425883271436276c4788f0f161a02c468581d710bd18462ee87d30bc717642f0c80705e6405c80a8515138517766a785db8066349a2ecc0071a9d165e3e98ac500662bca2c8c6011f2115ae2b690208acb20146d0419d8532067227ece5507a900f601e8390895326144a144098af620046d043e38df21e9458a8933129225ec393872b1ab21af4362846b19750e3e14c888c86af201c4e1405989fa01620cac80716dd01661a9866907922d1402c86ff0aba065202cc3c9168a23e437f8ec500b230c4764432f946a0cb61a1845705bd0b9604f82b58b0e15d4168426786863e020e6c1cd2085090e3c68590846f1de433185f30c3624a43de421380e600cc577820d971e09720fdc7db0fba1c1420986a70d4a16a45f5848b109507564888456827f197434390770c6904ee0b580c10009043635a81d30c1504061098a348067040452a803315f5040617980330255015e28983d4806700cc870829b042a0cb43e9810100e61d343ac8781202e405451f898f148a295452681a70a0a015c6948b3f148622d445b88b9117619fc831851907a22c24492885b110a225448e8a4f114e3aa46c5866d0b2e231443c810d0c2a186c0ec8610821b19b41cc840107f6014422d898707d9015e1968033020201cc526810d13b60d1452a834b00ae28ea086d0e10a0a1d6c3a6829b01b22cf453088f50faa3f5a080c03321c20cb438d87d30202405c80a8a551ce219fc4338a42820300cc870821502120dd400382fc80670a6c19690e10e361f4c1ba82f3021a1d343ad810100662b6c4078b3f116a2c2459e89f5023f102451a403382020bcc086878115d61f4c5bb90e1065a) (ReplayFast.packedGroup 6 0xd9424b85750b86392a010c0b10b0e01d41dd80208003016452a82ef0001030e24587790f4a22cc45a889f16a62c246f58c830fb62e342d380d501b6083a000c059142a295402c80011e1e0d445718af521c228d4550805b064e1de44db82c101862b040af837f116a22dc58c885b196a152407a8799092a1434265887901a2044c079877716b6181c1ea40f5956226d487087d3159e2ddc07a415f831606644fa83411e5215f4076845702ca126423a40f58a02016c19383510ef21e941bf8b2f116622d45a98b1919063c9c65a853309aa37ac1c640c380b20004787835115c62bd48708a351542016c33783270b8a1de43d28ab1136a2a34283889d073e27d4706834102de227c5a980f5037a134c061818b0322068c0e0875d0eb60c345698123171215240af80d11c3d07063d28c830fb616a4485890d118e20fc1e787010922206a061c32706fe2cbc45a8b891632375c186865f1e4e030c15d8b00837b438402c8aa10a0e2bd41938ab10cde0e7c3bc89b5151a38340b78b530946016c1a887a502121f4c5678b770a56122c64187db15a616642d385490ac606f40c585e708b60fac46a88cd117a249458c8ddb17de252a0dec32706a20dfc59788bd038103d6283839f1c1a016c33787a50f0207ac7a88c830d8e1afc462890901ea0dfc59788bd038205cc2d4400180b22954177800081c30cdc1648cc71f1a29fa010c94301c23d8a000c05921c200040848cc28003016450a8ae315ea43840108a35059200042698779154226dc0de8ac11ede14341b982bf06620dfc45a8b1917e632d435c85491d3e21e44be884a837b438451a8331136e00cc1d581bd15de27d4051836506c62ccc15284bb012a115c0368317136500861a5800100b2008450a41bd897a0b2455889b521c209844fa81958676331c51a402180b22bd425e82c909a62a844db8ab1136a438451a8331198a0cec1308ac11ede14342b58cd710f1000602c90e1142a04241ba82fd00b22a8457a8ae300422b040ca800121c20b241b982bf06fe25d40de42bf946a0cc416489b7065612f44fa80a306c62cc40eac4bb03a906f656787d316ee320c2d287a50fb64384280805b0cde1de4546837f165e1e5c45a88bd09b22c640e084911e4e2fcc309905280032b8c1a582c90ef22ac44da8a8d21c212f400088b312ce373c7938bf3146a1b1c1988cc5037a3b12000c2c9057e0d2c25e87970486438456785010fa62ddc02d866f11ee00041f142bf86e64382000cb53069612f416490e10ef21e945468001116a22dc58c885b1e4e2fcc08c8a350d8e13641988cc51f2e06f6766833a80032d4c1a584bd06a60d5416490e105fe1de43d28ab1136a2a346e78d3d011a251451a8331198a0cec37e80f709b2135c0de87d900021c1415f8988867728d44fa80a3067506f61a98355011a25145a987790f4a03dc58784d909ae17dc3ec8b350e0a06f44b98f268f2f4384104879713ea075c352c33316610f8e1a584bd0592438456787d316ee171455889b5151a0dcc1f144bd85920c8c1958a3513ea028c662833a87c70d4c1aa834b0a02016c33787790f4a12441f188b5116e2c6442d8885119e2fcc6dc83e90d8212f21f1c7a50cde016c28084911b9e0e1414d83e289231de41ce86c707ce37fc3dd43e386a60d543bc815d07d2233458c8f27196a1a94762419580b22a84571802115820b248708acf0a02016c33785c515ea2ac44da8a8d07c60f240ca849110ae22cc46583e707d20e741b98119070603e414984bd85320572248c059159e2a8457a8ae30b8a06543e98b7716a6320c2d285f3079219bc58a86350dfe28841008a3500422b041648ab1136a43841b9838d065627d4051857d215a12647b1847592fa133a1c6c50100b619bc1bf8b2f117a03dc7b081c086e728d40c5819913ea028c0ea8f28832b28d456783c9136a2a341f190e10a021f4c5bb805b0cde26dc558835506a6065445988cb07ce0fa41ce815d012e373c4ac9078832b0f242f9866f0ef223dc58a8a210c6a08043eb86ff09ba12442498f6107ce233449286150c361b1c0ed838c82bb2094471847480430b243e98b77159e0bfc57a87a5136e2ac44da90e100420e7c1b989f5014628d419b819515d61c2419d836506c60a9404a84bb00da0754669815c86770cdc7c68a7f18ee160403a8f6308ad0656245839f0a02016c33787790f4a17cc1e4815b20da325c1f380f901ee232c46a81bd1669016667f82f9032a223402c90e102121f4c1ba84bd06763c3c1a8832705e6201c24a878b1dd63f441ea8b83101a37bc51681a7164a22dc42d89fd14863cdc02d80d1099615242848c5f10cd0cee08487d305e60cec24a878b0aaf3bac1ea85ff212d0cee17987d306ea0f4c19d87890cea17fc5c18651039220343988d1286771c9419d8a4d034e1f4c80a87a51496167c77685610cca1a14419433b8e4a1f4c80a833b06aa0d4c4fe8a43147e263c5258a4d14a2016c0d385568f1b1e3424a8fd105920f5430f8b5b1ca63464063853b1d3e38bc3bb860307211c963928a990e4a13fc54b44bd832a223402c90e10a2212f478782f3100f1f4c80a832706a2293475f859f149512f617984bd0a221f4c80a8a4d100e167c75f83230656276c50d82c301da310a403c51105e6292a25ec4f50a221f4c80a833b07a6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3f4416781cd21050b3e288878b092a3f44161833505e60b7c7759043059e0f52130cfb5036a09842ed8abe84c3016c019829b1576268c53c8ab9167e069c2848467186622e461d8e8512ca0e7430988950b4616745fb8ec083d7068c000851510020bcc3db81c3892a0adc71e857b09920b6c5b641b5952a00cc54f41a380b2000487081a3036a3c3c6b281c303d642d41798323068a34c43d8837f11662d4c68841eb84c2070e3e981c308121c620e1c80307a61f4c0f582f3108a430c52187d3202a1ec402d8a5313b60a6c0cc8381153a070a0f5c3d30fa607ac5b3880b20fa2af20dac7d3036a282c3c1800714120f4c19a90b51cca0bcc8618fa0836b0cd485a81b504c30f4c3e982f32186199452641b59002399440187cd1f561f2c2b786d11269068e02c800121c2068c0da8f0e8383347c69b41b5969e09840da81c10e360d1414f41c185e607044ed8a65149907061338a2a836b098439281c11416284c506859f1a6e069c0da41c184c2070402d8fb5066e0d14179835503ae118c61d81a714990d5607683450b120b7c3ba87cd06771e7c26543378f6234c419b838311662d4c1798d10866f0a6c7e28acd14ca27ca18bc34319e509860e088450fa60bcc80a81a313fa016c13089db03320c5c40087b1066e0dfc61687d0866f15ec28e8801116622dc5a9885b0fba046c2cc80d10bca300c749847907862bfc366800e84c30bcc13083178a02292a130c7b114a6016c3e990150536070c0cc89da838715ec28e8801070622cc45b8b5310b61f7408d859901a217a42f28c03087202dc22941c1821209840e187250a4e1f4c0e089e1159617620e0c59703d6001c5048ab703822ae2130c7d3154a001c54a420f800e099c51441eb8b2e001c55f41c38fa6178c2cb85d88383167c0d38e84837f1f2c3e686cd0ae6337a0d1c33502923994179872513fa290c5258a4d034e167c74283e082931f4c1798882828f0f547754117892a14443c582c90eee17fc1ea878d0af60d5a02cd0e100020d4478782f9021201641a587d305e63d040a38991169a20043ff879f17da194c4ce84951491016608b8058828f0bcc19a887e822f0c8c1e9834b0fa60bcc161887f063220043ff879b0f3a0a142e386650cae195435a871680b30bcc19a89fd1486292c43f850110021ffc2e38a53034e167c14d8f0916c23ac2000c05900022952070c2c30d490006177800100b228540708f0f022e068c3cc8a35037e1254269805915ea0c9c1a88aa121c2016c3d289b7156226d45468199185a22cc45a88b71176227c5a98b1910b6233c0e0874d0eaa320c3ed830d17d616640938125025209d4353814909ea14244ce85a901e624244868113118a20fc0a38461053220e20a4c199165e046c00280fb0292051c14c883910a21efc21588c4838343840cc84950002016457a8aa1136e428c5f98cb515b61ae42a4850d1d3e21e42658399014a034432e811301e62d6c4ce83c707aa16641f28def0fbe1c7c57741a3822e016457a80e11e1e2a8450a80010fa62b3c5bb8a35034606fe4fa82c11f31068e51a90e10a020c9c1a8805b0f4a2ac44da8a8d033230b459788b3116a22dc07980f7113e2d4c58c885b110a320c3ed8e3b02360b042d280d103461d541868beb024609d43538a5b185206dc0dd81bf1286398411283bf15de197470e41a38f4a2fcc65a84350d420524470830f061a070c40f411780b22bd40708f0f064e0d448708a1500021e94550810906ea2b04019889d163a2bbc4fa8adb022e28d436d89b703ea0d046c38c8d01d2180c0528db30c5a0f042218439182641ac39f85b5035617aa08bc05901c23c3c8708a1515422bd4560889d13ea00cc57785070ef6016c000810906ea2b3c51a86db0916285455081f5068237bc6c38aeb2136034464683c90c0618b41cc88ed096d038602c8a1501c2068c16482ff21c2000402c8af5154225bc0e08799022e2b6c5928a35116e0f1442d80d11e6d070602c8aa121c22b3c28082ff00b6000451a8907078a06640688a0306fd068e02c8af501c22b0400090e107560bfc48340e181c200041a5805901eb03d451a4117892a045c4cc856a822f143424a84fd06ad03d61e2833101de038c727894281c301640008ac100662bbc0708adb00061e045758def1469038602c8aa121c22b0457a834b05fe28540008ab1136a12f4130890680eb20ac4458da7022d01162a8848d1991000602c8a5505de0002010c02101c1000602c90e102120dd417e80591542438450a805b00022b6c28481a715ea2b8c3bc87a515622a340228f0f06a20c9c07a90a3164a2cbc26988b3116a22dc44f8b531632216c7658bf3196a3cdc42986c70a9a02fc6e48be901f5011602c8af515c6000456d8a1515421de40228075214627d40d190e10ef2428c4fa82c90f4a28d455889b5151a35ac5928ac1116e216c79b80d11666115c79440758f32134c16490e1142a2ac44da8a8d00ea0cac0dec9f50347028c0b7cb33215901d61a983550696016c3378509034e01d445a88b71632216c4428f59053236e203ac35306aa016c28481a71d9241647ac885312e620ac79b8f870231011602c90e115ea2b8c0008adb146a2a8428481a70ef22ac454681090fa62b3c5bb852d0b3e011439580730e062bac4fa8ac115de1c2401080e114fe) (ReplayFast.packedGroup 6 0x83e87081090002001c179815f0292147c1eb81eb029e012634583b308020fec02480b3219a03bc03041eb94ae06a6193832b026e3c3a0a7cadf029e294a003c2f9000207ac3c5800703520c8c87081090fa60cd478783510f62083c1798b2511662d4c1098eeb07a2405c3ed8a510df2294c3ff8bc484270bcc1ba81a921c20424003834503620cd40f587b5000218cc3e38e8d0f6d083e1ba81a921c20424003834503620cd4787800103d61ed41918a0d041e326c3e382db1e163d9a107c68f0cfe41bc56b41eb800e06a419190e1066a0d0c7878a2d028e28aa0e0c5992071001e17c8cff0002001c0f5851f0766070424a82db0999070600081eb0a3e001c34581c121c204241798a53041e00e402783d705b6283a107c20f178900e61d9907b0802120439e8061007235f20f5c1a9064622fc870400799fe06a417982130fa6438400081a9000e0424775849505b63fec2a48a4d149e1e94191877903d61ef451d8e5b12e5084e19190e1149a07ac7878147149507ae1988a1a800f43840d482f314ae0c8c5248899000d070600087d303520dd438d880d03821a2c0f5851f0f46083e16c8f7c83d700cc6a741c185f21f4c0d483750e36203400090e106460704624871b15be0c8c179814e839b1e94629414f8fa6405c5278a5714a21de40a741c180662b0c55d8ab914121e9413f86c11bf106a6308800103522004624832321c2042417c83350686057c7878a33146241f44fd41a98c2200040d482d90d16149416d8e3483534384084800102be06a469341b58752186c0ec82351b4906a60d48f0f19fe0be43d88351064606d40e0829b06fa22d458c8c53145e0d044f741c193ae0d044fd41b58f6243846a688b51632314c43e41a980b20cc419190e1021200040af84eb145e28cc10481a393f60bd450d415f85f201e202cc33306622762001c2f313b500060af8059034606a456d90e1034e000c550800102121f4c1ba8a15036a07040e68f0f06a207ac61688b710b628d46e98f2c83d7128c3da8c4720cd073624a82c320ce379c4cc879905f907060da84a300b2068c0d480010f6a1f4c1ba8ae3146a0704623905683830dd43e990e10212000402c80030352068c0da8adb034e2854550805b0cde28d40e08f0f0f620d4424a850909a62ac41928d4d165e22cc45b80f3113e2d4c42d88851e5a03440698d8703ae115c1128c3b058e033c135829902460014186875d1ad9070616190570ae6379c2c486d5047e409c18f90bb101e032438482fd07aa412a0dac059034606a400080031542438408487d3158214bc019807315de1d643ad878115d6295416081b515c61b5c3a88c40836b0b0450a8adb0a12069c08483750cde0e7c73a882b182a03446c38ed508c906a6000800309a601644db90e10212068c12e8aef00662b047b7857b0a1a21e426481a91ab6180c7f38b2b0b5e31c45a6899c835301640d1800104ba2bbc0198ac10006134c7b7850d0af6132471e84410f9d051e1a881c0800706a478781470fa601645bb8acf00021ed41ba81b515b6000c53289f5188e0d1483341b58002051c02c81a304ba2bbc0198ac10af6354451a41a9828e016455090e1159e14043e98b7700020dd40d48adb0006069c2cf8ac1036a419c2a48de70b9a248445e81c307060a4451a81f50671070e1a5888714a906d619a8000835301640008147066a09745778033158215ec82d8a34834701645c78000828f051c0afc0590d11051e02c815f15b600043e98b77028e128c56787b506ea2e3c0d18f0f14ca311c84041a380b2057c56d800121c2069c5678b8f154214043e98b77028e167c0d18aef0f6a28d444986df1bce1c242cf8ae315422854337805b0a0226dc575869907922d1452a863d0de2116c3a28cc506ca0a920d1d0e1034e016450a8aa1000204241ba88c11d623a140688921067a361c4458eb882bf00043e9805916ee051c2bd815f100a062e18b8a3482bf068c78787b106a200043e9805916ee051c2bd8ae31542285433790e100b60f4c5678aef0d3a0a6c0d48aeb036a30b41c18a3513ea36040c5815f01da05944be8962836b22cc45b8b53110a1f6c8488226834700043e9805916ee051c2bd8ae31542285433790e107a62b3c0848375066a0b0c12e87cf08b22bbc34e86b90536068c52a8aeb136e090c4c2865120861dc46c384cf12ee2ba20d1cc510df224ba0a3c0590002084c56041178f121a043d1405985f235940d1878b028e00040da85111ef6438402c81090fa62f2c0e1811705e63bac1ea86750bfe2ed45168a1d164a22dc45c8885112a290c1af8a52822f070c24a878b022e155a0e1c801056e15ec16d87cc836b051c00087d3036a1b5c85a82f306860b646899017000e28a20dad0e10002051c0e180590fa606d42ed8abf15720a6c338846710c2069c4b283c70df22d9c55e41c39006353a0a3cd65038600040e681a321c204243e981eb0a222784179814683d7073400090e103d63c3c5a78d4f0e36227417983e1068a276a0f5c3350e360a7a0e1c0010346073428a87ff0fa617840e1820e839b43840d18059000207ac0e68f0f1f6a09845a78511179634c424a878b00b60b3c56c89f30a120c946c78b2f116e03cc68d8450859f04243e985c710c20bcc1e38eea839b1e2c08487d3058609842888495212e)) (q (ReplayFast.packedGroup 6 0x2954164847d025625e4343810906ea08540b789f5033207844b988bd070a0a4451a8331025d05be1998f8d02de32346c389a1210d05be343860303ce0ebc2c88a7e8187001c5608af521c2030c56d807302de065478783272091065600387d316ee2954870877b2092428c0de416f800e01cc3c08aeb14aa00040198aef0cfa1f4c5bb83d1130a438456d85590a0a069c3bd87a506a21f547878e7d16be27d4646816e8187001c5608ae315ea030c0ca8a54837f085417e4195837e000428984d3000e2b040198aef08fa2b8c0188aeb025643843c083ab0be61714003877b0f4a2ac44da8a8d00020f64331814f1e1e0c9c0ca88b3116a2c544928b191bd2298c32f8cb51e4e154446d88c710320f2c62c4195864e198c2f990e11b9e376c1be8d7b0392259c7938194839300041ec8007136a2ac441088c90796244c19387810f4a227c58a8b53108618ec64186ff040216a41c78537061d06fe000851309a6001c560803315de11f4571834b06a20d4c7878a5500622bac09585f30f02001c52a84bd0f4a2ac44da800107b2438433180790332078406c856712ce25cc58a88bd105621cc6e7838520ba0544463813b0796044c10d863a80630f44704867d130a0fec2018943076200c2061c00715ea030c0a4c00714a9030e003812b02920b0400385c521c20eac0a78f0f064e1f4c0038b7721c20eac567877b00661e944da8a8d037e072445988b5116e2d4c58c888519061f6c32f8bf31e4e169406188d90c1e184c13c41c98fa6001c5bb8acf0ef600cc3d28ab1136a2a3400083d921c2373c6ed837f1af6208440e80471226251c0e4865f1e4e252a0e4c4fb12ce25b447b8b5311de325c0fd80f702160aec40c83a7171906fe00387d316ee43841d589f5146a0d04567848b09f61e9455889b5151a00041ec85f3037e373c6ed8d7b104220ec0e485510ac6238479386ff1e1907263bd8cc912ae0aec76e41bf8be6198c24584fb0ef61e9445988b5117a2d4c58c8dd71bd239d4641865f1e4e169435d41958f4a001c55889b5151a438432f894a829f27d451a8341058226dc03c80a306c6075416f4149800e2b3c24590e109f61e941a583511e1e12f47a5807993ea0b040ca400785f20bcc00389fc8073180c82140078002001c870810900f205243e982f31dd60f4428f878b092a3f4401c814f17b20a8430f82dd0f8a038c6db414fa1c201e401c81490002001c0a782f302121f4c77583d1149a0f1c24a8adf0392294c14d8b3f11662a3c52840078002052428f803905e627f40df863113c2001c0f590e1034e00041ec8a4b148a28fc52984ff0b3e0a6c59f88b3117623dc5a9891d1e8a1f7c5e48429079a1bd43d78e4683d70bcc03c8a4c800f052401c800700021f4c1a58a3b13220b0c18c828503d63e7c30286b319e907ae161851f13c208d43e7845919e906fe0a48039000e07ac38d87ff037d083e3668cde83d743840008149000e147c17980790072083c2c480ed06aa3a4c26882d5075a1f3c52681a703d6084a107d0e1021200040a483d7005e0bcc03c8d31149a083c109ca4b14a629442cf8d3e841f00040a4851f0072001c1a58a3b0392264416183190ede126450d8e4f047e410c1ca8f9f1fa907ae1a590cb147500be28f868b005d072601c8007069628ec43f82c306321e6c086909682930bcc000803902921edc0a7c7ff1d1901e601c80070002438408480791cca1772059ce2f09920eb47f24039807233fa024c7810cc617cc31d81fd042e086c17580f3046d00e602480010072438408487d306ea0bcc0598eeb0392053c193832b1e1e000424a851913b603b47d88faf1e1615d450d80b105a224f20e4c3d1092a14645ec83b30c3e203407780e305ba2dfc1c9414f800200e487081090fa6012417980b31dd60f4424a878b000e053c00080390a32012417990e1016612543c5800701da3ec47d78f0b0a9215d452681a703920dfc45a8b19196a1de452741c986960d4451d89931a561ddc35a8318829f276c5278779029e428c526414f869628ec1618a1b1c9e1ddc18c823f0c1502ce1ba87d3000200e428c804905e61e2c00390e1021202cc193832b1e1e0b0c0a7867f07a2276c0e48771093a195c7b58103050a061418c41c987a22eac2748eaf169a061c7748ff4829f1f4c1799017110102ce87088bf00930124193832b1e1e0bcc09b4049800200e487081090c22012433f83d105e61302024d0e1021200040af80070072184402482f3029d012628c878b092a3f443458bd9054243342eb8efb05ba2e82017c3b308020fec0598061005e00b471a4039800e000487081090fa60dd40a4851f03920bcc024867f1892203401c81eb041e295a01ccbfd00720b7410940498002052428f81c905e64384003810907ae295c107804903d5083e3e9901521c204243d2832706563c3c41382c302120dd45268a1b13b6069c27f859f01da03841ed81f3127a027c2a48f43134107ae52b8a4f0ef21e943e9901521c229344c88a4b034e13fc2cf81470e563afc5af8a1b1e1e276c1a5854907b60d7443c41c98002052428f82f3041e1e2433f81eb17fa17fc16e81c90427013c50741eb84260bcc0f542358ee2181c43c421385e627f452b90e1021200040af8a530536084c51d837d116a2c640e68a4e842743845278209026d) (ReplayFast.packedGroup 6 0x7451a83430e3643840cc80310f6a2ac44da8a8d00021f4c27a850f159e2ddc2cf8a651e1e224c2a48de7098a030c34f870903860b7c48a8921122e2bac77681d711ee2d4c45e888b124a17cc331874f0ec21ebc3ef90a904f2185c30d84df08623552061c4ff169501ce00e8031000e1f4c1ba880f146a0d0c030c7cd1eee379a019c007003a00c40198aef100a2bfc024c6df146900ce0038033006b0a6c0954033800e2b8c01982c100020074018851b0af643840cc89b7070622e444a8a3506860bbc3e78a150d721b54374866d14fe1c9c24b86f910f22bac12188fa806700c400381bd146900c60038a550002001c560803315de00c4343801d0dae1f4c01a89f5009201cc3c08b7715d605bc1e880df209501262c18564806b00040038ac100662bbc0188687003a1b5c87087d300c22b6c03985050e9a1d6c3c08b7700422bac2cc816f07a23672018c1490092001c560803315de007400090e102121f4c1ba82c1006227d41a2825d00e61e045bb8aeb0cfa38241e88ce1130a400c6468034806301240039071158200cc577800121c2066406c806115b601cc282855b0eb600c463284b480c3001c0308ac080631f4c3c08b7700622baa030c03315de083400e404989ea001c560907100662bbc00e800121c204243e9837500c20c8c160804904ba01cc294875b0f022bac33e83d119c2261406b80c313e9035e191825d15b6069c1608b3d004228d447a85990dbe22f46ce838312860cb422b829105d10186003907115c62b040198aef003a000487081090fa60dd4160804900c227d41a2825d00e614a43c08aeb0cfa0f4467089850187400c646904b006b0b7c01a894280c313d4003803315de007400090e1033203641bf88b3116a22dc584885b023604540308adb1c8a01ca030cb0916a6036427a8ab1136a2a341ec87d30a260aac12e8acf16ee1f6c19a848b19522e3407b8f0f085e154c1d386bb1bd61c0458780550255012600e84f5000e2b040198aef0002438408487d306960d4419e8f0f04ba3d0456d80730a522fb43ad87810faa2bac670802113ea400c0f6402181b2298200ec0c3000200841d9800715ea25e400e8adb094643840308049164a22cc45a8b5316323f0c5678f6f054213342a480ef01c61efc84389430d7236d2030c0c30042001c57a897921c2007456d80010fa6143c5678b770b3e3afc024c0c30042001c1a5835101ea3c3a010c00715c6001c52a80610186001c57a8a3500920c9c1958f0f13ea008407080a305c63d6c22b4049800e28d4160806115ea1de400e8adb018643843e9804921462c944fa88b301da3ca45a984571f863b545674049800e28d4160806101862bd43bc90e1003a2b6c0d384a3156226d400083d906960d44787802113ea0bbc2b08c2101ae28544b38973159e3dbc1048b15117a1e64577905d1e12231c1e5812f009206540a7caad15d5035e27f872a80c3001c52a80c3000e13d400e8adb15ea1de4000850f159e1cac4fa80ed21c204241ba82c1146a0d04794845700c20c9c1728f0e80c3001c00e8adb15ea1cac4fa859f21c2069c3d2810906ea2d7c0a38549013e3c3a00ec0c3000e000428d801d0766018451a81f50561018628d87710c0215ac57c401d800e29540038ae302560b040038a350186000428d80d7003a27d47728b310932115a00ec00715ea030c51a81bd00c23c3c193814f0ef2000428d85c509461e9455889b5151a0f6487081991a9a22cc45a88b7113e2d4c4928b1910b6073465a8ecd1e4e15242b488db082a230c4688891003a1e042f986631ea2075464181b5053232ec2858e3a803b2a3455888db0de22bbc4db89b515d623646ec827510f20c3c1858499072a049c15d801c81af001c57a80c3146a06f40308f0f064e053c3bc80010a36128c3d28ab1136a2a341ec90e1068227d40cc8d4d116622d445b889f16a6249458c885b196a3b34793856911b6105447088c3112207340e4826f1bca0a643c085f30cc620840da835900a6035c08941c98002001c57a87a50186128c28d8a35037a018478790e1068227d46a688b316a6073437883270ef222d458c8bf30d7232d42a4814f15de11f44db81c90e8a093412b847703aa2bac11a8dd910f2125c35b8a7e83ab001c57a8779064e43846a688b5163232d42b48a8d15623c9c76684151122236c46188b7110a24944598b53113e030c25187a5136a00041ec85f30cc63d446d881b4839b1f4c3ed87df0efe1e043c18b770b322bac7b78caa8393001c57a8779064e43846a688b5163232d42b48a8d15623c9c76684151122236c46188b7110a24944598b53113e053c57780c309461e944da800107b2197433e8db115d617cc7a881b4829f0a6c60481cc80c3030c0038a35037a0b0457a87790002146c870810906ea0afc198814f06e60bbc0a2837f142a22d41048b1915de32d45f9847d0a921ae40ca8a11001a078c11d82af04c601845d8895b0e7e10120dec2c10002146c003834b06a23c3c1988cc50ad6393c0cac9b710f21dbc24c9043166d04be1988e4e8187001c57a90e11582030c4bc812f15b64124039412f800e2bd456080c314aa001c09790e1075627d4000803315de1a1c1608a351c2e07d41a08c8d05bd05be05290872182250a097c00700662bbc3d2800121c21f4c1a583511e1e))) (q (q (ReplayFast.packedGroup 6 0x26d45468f0f0f560c9c3bd80010b8a28d41a0807b159e13ec037812b01121eec4b688ef00821974333866d15d62b8c0ac85ff03ea3d1a020c29b0ef61eec4b988bd070a25b447784fb18aa010403a808b81b60392044c71b156226d454687b514321b1435e8c4301a2020e041804516e9020652a82c10cba19b45718159205e029410f406f8b8a363457787ed0fd63ccc2db806e80f70d042e281450f260b0455889b5151a1dec3da800106ea04242698bcf025601743fe829b00f61ae450c86c50d7a310c068821f0c0602943bb865d0912218c5ba8551006625c447981f50e3901ee3dd8b5900d7051416084d300d61bc4393812b042a199c336867115d62b8c605820b0ea2087c6c3406f936e1c4438584bb012a29fc2c0806f1819006e1a5801b089e2ac403d8aab034e02044f2832b01b20732040cab1000235244cf8411081e101c045808901020b0c19989a11316393c01f8d7e80f700046a48ab5089e11343bd84a3038e1fec554848b09f601ec4f2832b01b2159c7a487571cf501ee3f582c3066601ec4cf82c306663e344d0831b063204c414486b3012a12ec727806d1bbe1b0c243409b8a862df202fc00113ea2b6c577805f00ba048c24584fb06422ce40798a55137a38cc726405f8ef627d456d80d90ace01740a88ba5195100fe07490928037006c19583230696000401f8a3913f2393c4d0882d120500fe00d832b007e000e00189f4807f026c00d832b06460d2c0b7800100630b0c18c823f1c9e0c6c09889a11f1a01640188e0b0f26030a018c2c302b200c40f582f3214100c64a18a5508ae29fc4db807112b200c457787e11542017c01f40318dc200c2061c0e91c1633346bf40a985e628d204dc34b00360cac03c408581d235fa03ec0e903f20b7a00dc01b034e06641a5807880f73e344d087eb0632128460081d30eed01ae56d8acf0f22332a02ecd8d00a72f3c567402385e62bda00dc34b0036014c45a802304da0e12029c56701b21dec0008b09175232a4096402385fe006c2b380d906960004035850509f602a409688b5070a008c4b9887302a205540b6809b17fd008e000834b0036036417f806b0a0a13ec09688b5070a0a4442c80a90a0e159c161877b03c22f943df875f0ec21e9c011829905362ffc0de80c302da05c4198815102260c64435886f043a086c029822d108223bc0e184310971008e2b387bf0d7200cc06c814505fe1dec1a584a3021203d4042833113ce01ec091815110de23bc25c83891036236c456882f06b601f40b8811300460172096c56710da054409189e7147228b45158fa9179d03d60d18a34810b0cc44f380c901e204b4174406b8ace03640358385116a2c2458c84a703c101ae03580430ace0364042897312da20ac43988ef0236055425980a1003e438a042c06b0086159c06c81e10f7e129c47a882b10e6046c0aa80a1003e10dc724406b8c4e1d8459c405981ea04ba00dc34b021201ac042827704da09cc1c288b3116a22dc45d89251632216c48e80f5025e016406880a3175230541798a1b13b6293452181c90162057c00d405996322c2402c82c30ef601e428285590ba6229c3de8ccf0f7e370c215875f0f4e3acc0e1406b869601ac0da8175039a01e20e4c1eb03ae07d40e4866d0d822a9a0f5c2f303ab217c05889da839b2ea448b8ef4836b0d2c0da850500f1072602c845f15a9071e3fd8bce836b00041a580f5025e01ac17f81b5010736546088dce80d70164161834b01aa036c07a812f00d6020c0b8817500f23bd449088bd070a141477a8917163215643df8b09124220ac48a877b16be1d7c3d38c99063204646e1822d043a086c21881c380662f940e38b0080f3070c56d807914a9070e1798b4080d7000417f806b036906f65468a9114fa2a2453987f91d1906d65ff80d7873626d2054c9b5137226ac7d28bcf134d01ae068805905fe1dec1a58001012e03d40978dcf116a2c64019806b0a0a13ec25587bd0f7e1e9c03d835b115223144cb89df143e256451f407b80e61b1c06b406b80020d2c06880f5025e373c45b8885116a2c6445988f711720a6402a80db01aa016416182ff18ea0d6c45588a9115a22bc429887b106a234c46f80fb028e15642b1807b00d61e147d380a907da1c8c237866f032b05640b7c8e714690566621814990fa2b8a0a3cb1900662c243bd87bd0f7e32646e187a70862206a03dc8d3006601ec3bd85590ac601ac2d58ea501520e2c40d88191d8636bc1ef846e825f01644eb89a1022304b408840f585f2040206bc2c30186310c5648ae71b962f3c56a40c3947228b45198a2b0ffa2f3a019c77b006501ce2b18a6c80671ea40ac4031801201c40f985c8803b351c7458628800f15bc2b24001800e2954018801d000e000401983b3146a1b941a181f52002379c3e74033803a00c425187b5000e1f4c1ba803313ea311c0398a35068e415a039c001000e0074018851b006627d416080ed1dca12641974033800e2b8c019800715b643840cc8145003a00c425189b70fa60dd41608073146a0d0c1778a1501ae415c2a485731bce030c7878325028e2b3c7b787990eee18248218ed50659030e51a82c115b61f4c384831d047e331457590bb06961e042f9866301c6126443484cd05be2b3c1cc81d709fe167c0618eed122e1d3c2c640d7800e) (ReplayFast.packedGroup 6 0x93410e8ada846f0bcc3c98236849b1fac10b89f503323c245b081ea846f1fac10ecf3304372e3c10d41bd837a084210dcfab0f961aac53f4217868a352c3e586ab2005084e16f8e1305f9077e19a82c30632425c0e9833505860c647a089a11f1a04c464685bf065a3d320b6c42302d9008600084fb09160d2c52a8d490fe627c43f6859903da276c0ef8a4d00421df45278a1b041b0d0c5c241df800229543f9834b13e2352479987f31a5a3eac0ef41ed868a352c3e586ab200903f6269834b094607b410980f301fa0bcc57740fd85820004666879309f6122c26987f51e3a0bcc07e87ed1ffe27d42cc820c84270b043c982f305d62bbc17787f51e3a1fb4104ce51042200540e887770a8212820f6c1ed04121e1c52a42098696134c10480010036084c10b8d3104362bbc56c8f3d13e61fb406c85991a41086e27d848b06961fd43f68599152603644ed42178696294c1a287f51ff21fac3e585770e16337a109c34b09a6082427d848b0fee1fb40fd859913b608360cc80d9152508267dc8f1d14a507ee1a28f9a83db0004269834b008605c45228a5515f6294c6a487f313e23c743f6870b14a23ee42cc81ed149a3cfc0fd89db04121df452790b50d0a368436b82d919a218bc5d78d2a841303640d384fb09160d2c59e8e7b11ea23bc1e4882b10e6246467681a302aa172c091842d08e63d044718f0f069a20920fdc3451f1107b627d810902be3ccc5218d2b00b6022c0e241bd802a3a0a03ec01b069601f42828d5f037a2f44034407d80fa06f60de8a4a83c31fdc7cd40fd868a073203ec12f01fa0d2c1a7834d00f902161a281f5188638141de8084839b1fd478d8ff90fd63344385816d802e2d5a03ecbd102da0784179803515b62ac478481a7116a22dc436885b05de285403e89f501b2156c2568151032e04ea03ec00105e62f4456d80351e1222dc42d82ef142a2f8c55081a71176247444288b516120b04666837500fa03cc07f81cd022901f65e882f315b60b0438d879105d607f403e84210b7227dc24d8bdd1c8501f61a28a151d522ac4251810900fa2b8c838866d0446089c51a81d700aa28dc6c38a7f01a21a7c6748d4480fb0d144da8a8d1562162c798807d14fe1f3c30085490eee174c24e839508da421c0db883b20023b7460d41eb8fda16642e68b550a92352c4fa41e18f2229543f989f10fda16e450d83431f5a077e3e586ab1a5505b63c8816d05e62bbc3fa87ed0b723cbc0e1cb8f0f9505b63c88a5314aa1fe44f887ed0e1616e46958d2d1f5904be00d8d5e81fb006c1a584a3021203f42828f0f025e05b407a89c682db0cd4161879117a205b43f98ada825f2b4456e81c715e9044e2dc8ce281fb3c3c07e812f022606f61798ace82271e4c08982c30696070c19a816d0fe606f40e1834b066a1e4c161816d0fe62b6c0e4c34b1e82048c00080351e1222d443681c913ea03640d141c9806a3c2445b885b06960b0c19a89a103920736068832e83930d2c19a82c3134233343c9811501e6073c042832e8387006c6ae412f8586006c1a5812f15a20cd418c8acf0fe627c47d687cd0d6632c47f541bd834e2b6a097c12f06961e44161833502da06d63f98a54825f006c52b411380360d2c08980f585862b443fb83351f561f2c3e683190d5e03d2089c01b0696071c5e787f715e903f61a5801b01fa044c3c9812f15e22b3452f8335058605b43f98aee8347156c0a8416d86321fb43f58fab0f9a16e435981bc825f006c1a581b51e1e0bcc16487930696128c0b6812e8227294c1a5801b01fa128c0da8113034634920dec0191ced05b63fa83350fda1fac3e68fab02d906d65688a5d0fea0cd41618ff91f561f2c65886cd1fd5044e1a5801b01fa044c78741a38f22295c3fa83350fda1fac7fc8fab0b721c2c802858e8227006c1a584a30586044c57a87f5066a1f3483f88968227044c57a416d8b721c2c73b81df0b1d04be00d8af482271fd419a8faa81fb3f7c5e78ad1159a297419a8fab0f963fe436680f58ade3faa074c47b055e13da023c5990b6e3a9404a83dd012e011a072c1690515030e33d8c80813b2a344da8ab114fe10945ba408b879223f4836884d10ea293c36c80898d0a38a2041c515054501ee0cb8e4880eb0a443a386e11469017625d8581162d01063fe87ed0fd616dc7e5401b800230dc00d8f0f069e0d341a5804105e60d2c00d834d069e01740008d490f560c9c3bd8a4d034e14142ac8b5f0b321fb43fc8a531bfa2bea02ec0011a92071c3fd87ed0fd63ccc2cc85b705e61bc43d583270ef6291451f898f1496122c27d8be713b60be44fe8a1b06820174529829b00ea38ac35c86c50d7a1b0452781f51c0e344c5218a5100b60714041808b120101d64fe865d0ce23bcc521405d93221c4438582a5012a34ac03686e11645010678783270ef600044da8ab114aa01044fa819901b2272c2b3897312da25c445e887311de24740aa8151195204a402e8adb0a0a07342e985ad013a26ba02ec5c500ba2d24095404194aa1e4c16089b7156226d45468f0f0f560c9c3bd87b506ea010456d81a70a0a15645af87bd0b3225cc4b687ed0fe222f441588ef1022333c39887390e1a1c4438582ef142a3b24453881d146a20641a081b716460844038806d05d6250c07e8094808329543c982c11562)) (q (ReplayFast.packedGroup 6 0x6c0008375021217142d9805d1b1a1ff414d837d116a22e458c889500d63c3c3d587bb0f7a28642a48a351886034464680df0c0636ec022836f06da32740a184bb1ea901163bd801b05360df445a8b190f561eec35c8a3503ea180c3168399014a19747618073151a2ac4019881311c622e444a88b710b62c24459889f05821e4c43180450a0e11c437887f0808b1eac3bd801b008a12dc08a8769091e0644708406b93ea0bfc1b3813100d5017656785b313ea04ac4db82c10f2601740298f0f06da32743d584bb037e2bbc14d837d116a2c643dd87bd0d7228642a48a3503ea17ac03680b904c901163d5877b0036011415e82bb01aa22d458c803300e63b0c20a881b1712224442a830f010e03ea06ac37d1af60a5c00240458f56006c1868b8902d6011408580d4837f26dc09dc4bb162e15c409d405d86ce0172087c2c310ca043a098c9071431017618d83191f1a04c44db87ed0fde1e3c359828914fe170402e809481ab1eac3bd801b06fe22cc45a88b7113e2c6442d80330f761ef421a8e111b92035408a41978a0a2b6a09dc7e90e1605b4097c5811b3d03d657a8ba915b5026e0288b028133066406c81508047036441580990235006e04d801b0002008a04cc0d9033220ac43984ad02a2055404c813a8137000400d8a58810b15fc37487c880ab2ebc3718bba807714145678bd115b500863498c9a8037008400d82c3058200ec00d82c1025e0d2c0e4401b825e006c000802106460d2c04d8055010213ec24584d30646128c08489f5064a03647878f411e6a033452a879305de26f450290650bfe193483887f10b322982040c32315b61fdc71b4055800204bc010832303c20d2c04d801b09f60de41bb84a315b62ac454689b501922bbc07a8f0f060a0c1c1818301069a0d3c51a8a5505de28dc3c98a150102065c48a8921122e20ac4458b09124a36e402a883b104202140b6900313fe1f3c8388ae30d7206cc06881be810b29541778a15010226d45468ab1136e128c34f86d51a121f3c0e6808520e1073627d848b096a12c40688edd02b207641d18d691d8e14e20cbc2ef142a28dc4da8a8d156213ec2518ea902e21f3c6a886b90daa41c4571816d0a6206cc0688c8d036e065c0a68f0119d9065e27d848b16ea17d40df885710b21aa46eb86f7032e20f20dfc4fb114e065c61141b385be0cb412c813502c5065e0798b0f05d636640ec81fd1336248a0b8c54902e211b42e940f580020d2c0108323025e026c0f081450036134c251837502123d044d080cd03be1e4c051821281931fd43e687cb0aee3cba04dcd4900b31fcc0e8401b8042016400d82c3058200ee0648f0e80370164010812f01360d2c00083230f2607443fa87f3199a006c07a837900d22b3c55889b513ea2bbc28282ef064a03642ad8a151e1e28d453d8e4f198a21c45508197005a248448b891b1056222c5848895095a12cc0799065214e039414a8ae2805b156c3c98b550ba6166422d87f10b820f446ce8d7f065a00ec01683ff07fa1904324877709ca0baa0cbc19708da29da078c6670cda2bac8538ae281370164010809b01930c944ed409b80b20d2c00d8021025e03d41bb832309460dd40848f0f1e820c640d98b4d0fe61fd45678adb13ea2bbc3c88a35047e08e417e81e9039a0b7c06480f1013600ec01687f10de2170443b8aa117ba0f4434181be839b19743c88aef03d20b7c06480f1013600ec01687f10b8219e4571866b15422f741e881bf8a8a0ffc0b6843b087a1f3a02cc34b0036008409780f506f20ddc191805905fe06fc16081c994aa1fcc0f689f0837f000400d834b037e1e4c66681cd03831e4c0e487f3094604245678adb15de04ac51a82ef0a0a28dc040815705be0cb40eb849d01fe1ddc06782eb026a07f40b682230d621ab444487f10f9e24740e04157991a078c1de87cf0c663dcc0ab85b91fdd02060a280810cda27fc57141bf94961e440da81c880b33c3c010832300b204bc1a58793058207243f989a1065e1e4c16081c90fe60514051405980b21e443c38ace80b30164787414d88da2fdc0a685d280b30d2c09782c303921fcc084834b06ea06fc0a2805881eb1fdc5e881fb01ea27ac1928a5c80fb182c3bb402180fa008409742098f261fb410482ea83a31fac3e68cd1037b3eac0de87ca83930d143f58d4b1f561f2c2bb81bd8d5605b20d9c33521b903f635982890b8101ee50d854906861f32010c4fb094603f401082c105e62ac454689b5006a08743fb8adb034e3c2445a88b71176249442d891d1d5201ec256811513ea03441a282ef142a07247ca8f0f069a0d3c41d8edd02e21f3c35c8a351aa20564838866d1b3105c64da8a8d0a92400c80d85cc80f7128c1a580fd00420bcc10e87f715b6069c27d80351e1222ec48e8ea9116e216c45a886d136a2ac400d817105de285445381c91e1e0d340d989f501b2156c03d41b39e1e0b043c980f305de0bac45c8895117a042426982f315b6069c01a89b5151a2ac41ba8345037a14c42bb87cf0c661ae40d987f10de21ca42368c63161e1ecc2fe8233108d06ce0a285410a8616ec3bb81b303a202ac10f8162837b285445d891d15b61e4c12687f1051a2dec3588713037907260d381c8849b16642df85cd02fa28942a48f66843b03f4010834b05e600d43c984fb0fd6) (ReplayFast.packedGroup 6 0xb9c6dd811f0e5e004c71f411f8e961a1c3058b1303a6097c51a40578f56159c3bd80d90332006c20c843f187e0ff43488687078e2854571813f127224c445e887316320dec0c680990f820a4c09486bf0139008e4db8a5514ce120c5e783671fc21e4c2d98de115ea007408f8a7f0936008c3b48b3901e6015c279402395ea3c3c3d5809709a6159c3bd8a8d156226d40cc801b025e0dec09d86b90f82259c4b9889f004609a4185413b85221d2c1718142825f1eac2b3877b01b2066445a813b10da2c640aa84370f8101b624d8fe10b6601b42a383d51b3a04f208fca55179e0d9c78789b714ce025c00e8af50ace1dec54689b501b20664212811f0ed20aec25a88f5105621cc08d8155003e20da08fc42515ea29545e783671e1e1eac4db8a670906025c1b68fe10f2616cc6f084d3003a159c3bd8a8d156226d406c8199028a006c1ba811f088a111c09d837b05221d2c0858349028e122424e812f0969051e1608777028603fc22b825f03a609220a1c4f307ee0f5209dc7ab0ace1dec06c801b116622d445b889f10da216c185818d095a2c24098c4b5199e12345cf823082170a44085411f95ea2f3c1b38f0f0f5626dc53384831fc22bac1b687930b6637842b380d9028a006c1ba806d162e2a841ea8b970156367408f844902160e641a484b3025f115c4758cbd04bd047e35c86d915c60e7c3308e1882172c8c51a404597a216cc3c8900f051e37847f080a901aa02e41b88045030a0f542798775093605b206ac0a90f2216cc6f08bd109a60dac28b856f0936151c18a87cc81531b74257405780ae13b2052c37b1822383a045cf0f0f560042009c6251e0a003410240118e420dfa004c0110012004c5858422803b000c00e83450116006c2518375021202943c982c101521fcc3fa819715b62ac454689b515de04ac0d38035042a0dfc45988b5116e22e445d889f1612249442d8885112a24744538ea901aa41c4571866d029a28d451b80db0a9215dc80185cd199e1a7c06681d708ae088c06f82d11e1e042c56781710b36043e0ff8b0082171a7c4da8a8d1562127407f8e95019e2bac0918203040230a45808535061d03361a280cd1b0d036e51b866d042a26d454683450f6a04243e786b90daa1c9c6cc816d0a6206cc0688865022a055c7ce8ace81ab1fcc1608345146a07d48458d51019b0ef464640a985821e4c1a28d4b0f963eac2bb816d0daa02a2052c08b014a06d400e40b982f60dc2052c01d000202941a28d4b0f963eac2a485770d72047c6a480b905f20334520829b0cda3fa40d38f09117222ec44a891d0e4e1bc43f48505150103366cd8a32817300046a48d4b0aee15241a28fab0f96006c05c8ad52052069c28286ab06fe1fa445d85991a4502e66a58577068a3eac3e58fbd205502961a2871b0fea3fe43e58577041d022e00e87f703f627d4039c7f71b0227647d6881680df1e4c16487ed19460822036c7fd19b101163fe847d0b663fb2019c793136e3274020401d808a0bcc52b804505e6276c037806d0ef6011400d801d019a13ec3bd80011a92006c38d87f9147e263c5228991149a069c2ac8b1d06fe1d5c3af87a70f52396445988b511762c545848b191752326448e8ccf0f7e036c2188ef70ba62c04409859911c61fa43f686f10e1a2f4c528809704022e6c31f401d80de01b410a8001008a006c25187fb003a294c53488b3116a23dc58c8033026e396462980a5149d00ce0398033148a28fc3bd8ec3103624342e284fb0916134c7dc8a51026e39646298a4f1c0e290c1e481c509c205cc2d5401d8ff613ec2698215000235242518375021202d40af8efd1f7226445218a5100b60f2433480890116290c4c887e90fda1bc43858711160a12ec04a812f030234ac2b885470bd61dc422d87350e761ccc1f4801d11963a3c527408b858602e2044c215016a3bf452883c909a63ee43fd85990b623a9447e808b20da213443a8d2b149e1b2c04440b98fd21fb4388813b17a501be4ed806d008a01bc52580b90ef6006c066ca53149a37f414d81a70ab234941be8b6505860ccc45a86c11752286c068815881731fe47468dbf0ef6006c5228a4d1486069c2ac805b06fe2cbc45a88bb1612051c48e8ccf10aa059c07d40758ff2270c33d870d09ce1962037c04500de01d452540a59c0e129203ac04500da00046a484a30212013c78784a3042a04243fd808300ea1eac00d8a5305360df445a8b1918a6293a043cf7f07cd01d63fd8e07094a0f52037c7fb021202d40418a4a80db01141798afb0089013e0e387fb1c4214542d9808306d60da43f4804f0c8e1652022d0c9008901ae36586010eee1adc25080150489017659087ba808b2bd452a89f502560b0400d80010946042402e804509a601ac78787ab00de1ff478787ab136e1dec160879300da0dbc1b68c9d097606fc24185b10fce01d445a8b190f761ef435c85491c021d1a03ac37d052201d46568a3480df27d43bd801b15de0a6c1be88b516122c643dd8c530d72286451a81f502b203446468b8d0c06368a036c71b00dd01ae095821505821e4c1568367021e0c6c79a80cd05d6419450286051c990176160801b15b6069c58e837f0f5622d445d8f0f01ea2474156836701a23bdc4d082df0b32115c0e58c010e2901165678a5513ea04ac4db877b0582)))) (q (q (q (ReplayFast.packedGroup 6 0x295a003c0010026352408487fb000e13d428384fb1dc2008c2258a970b660bcc04186470fd1008e00982f3002600046a4800709f6141c1ba81090046292c019801d0332001c27d8109002600046a485070046292c00d84a319fe013c04540238ff602d47398083152d001e00382f30025001e00380130ff60074251802305f2112c2528a3f131e291452189fd14a6293c3be838680771fec2d980831c42191c8074023800e000401180130ff6352400e80d90332006c1ba8109006600ec70382f9149627f45298a4f05361df41bd88b5161201ec654403b800e00740cc801b006a290c4fe8a530536029201ac2f9002500ce3fd85b30a2a020c7108bd1201e0f541478d3507ea1f2c2f683350171001e0118013003a0dd43fd8001008a02a46a48e7301b2292c57d8a431c1e016c42c8089161237840dc8d2b000e293a011c01319fe006c00e819901b2004200fca170023159c1bf8011106222d2009c013003a29545468ab1136e26d406c8199028a006c251837502120dfc45988b5116e22ec44f886d161200cc42d891d15de00ec0cb81b115b6008c256811b16aa157c2ad8a83034603cc060817300a216640aa8c2f0ba612cc25381230a6e019400f8aa108b60e64160803505de01041b38c9d1e1e02ec15990a7106e41c415d8ca902620c2a020c79305d61fc4327864907fd00d6577803506fe22d44368155003e22e444a88b7110a22cc58a889f151a2ac44da8aeb0bf204ac10a866716f21c7c02083671e1e20dc10082bb1f0606ec185404185821e4c17587f11e8207f41468f0f0c6e08440db90248077036400d819906fe22d458c8b0914aa00042e287f715ea1dec2b389cb19523c3c1b3812c80671fd43fe80f4804f368436b862f0a92306a009c375003a051408480130362065c06c8199003626dc56d855b004629543c980270e360dfc45a88b7117222ec436885b112a24740aa811b185e2d542e98065006a07ac0288aa10b32116c64e87e901761bc41778a1505660d0c0788ab2804f0074009802315de012400e80130386008e56d80d900362bd407a88b52189004e00e8a5500661e4c4db8027002613d428384fb00762a845678c9d07a211fc2d988d70bca1fa42bf900c8027009c3188a8d156226dc4da801d14aa004c019879301b206640a2801b0946008c567848b008215242bf856f14fe1a7c38989b10fd20db41b38f0f058200d474a837b094222cc45a88b7017a227c47b886d1612216c04c8155031a12d425384b3023604a400f874d0eaa0c2c2198b01045e011a020c01b003a066452a80130066009c4db871b0f261f343e480410fda1fa464e871300d629fc01a837b116e216c160834305de1bb450a85ff1c1e1ddc550849f0cee11fc843862b0bca0edc1f784a88083007452a80330f9216c4035806c80471e4c2d987e90e263f743c985b30fd21c4c5e8836706de017c0118a7e804f007452a801300661c6c3c9802709f600ec567836d0b6601043f44027951a2ac44db89b5003a2954009803301b2066400d8053159e015c1b38c9d1e1e025c03785490afe15bc53f869f006a0dec45988b5113e21b4584818d0132055465484a70966049c09480270eaa10cc580830b045e2dd2037ca5500ae0db400e801300661c6c3c987c900d601bc69a87e880df16c4036ca7f0daa28d2035ca55003a00cc02fc0851469015e00e8a55046e00ca029c01d14aa004c019871b0f2616cc5e887e906da01062e08421043500ce06c819900362bd43bd856706fe004445a87ab16123c3c654836700a5008e24d8547027a0b346ce864b1b75004e5778013008200740a28a5500462b3c0548057136e1e4c06c81990036128c797854b00661f243858091011e120c2a4874705220a941bd88b505822c240359071195101062b7818a804702a402b87930b662f446f0836f0a9615bc0364013803600740cc8af50ace03643bd8aef00262b3c65488f5117a0dec14884fb091626dc52a879300461c343f58367193a3c3c24187ab0e8e1ae462d4023803a066457a856701b21dec5778013159e32a447a887302aa13ec415811b003e006c45e837b014202642458b3901ee23ac5468ab1136a29547ff8aeb0046015c78787ab0252316c21b804080af1e4c71983672021008e5758aef00263ffc00e819915ea159c06c877b159e32a447a887302aa13ec415811b003e006c45e837b014202642458b3901ee23ac5468ab1136a10940118f0f0f5604a4020c5f9166a0aec41b402395de004c7ff801d15ea159c06c877b159e32a447588f7091613ec59c80f3136e29543c985c5033205142518367059226f402f804100de08ac074401394aa004c3ac87570eba1e4c2d98de1136e00745e78f151fc2299c011836d06ce1bc404b848309ea141c2f685e515422e5c05780ab00ae29fc24d82e31715015e4348f0f15d62bd42b3877b01b2066400d8419084a111421f8c3f07fa19743488687078e2854571805706f622cc45a889f162a21b458c830b061a18e40c687c10d4604a4138809c80af3c3c57a8567151a26d406c8199028a006c1ba810b0692115c12f822d04920c2c0db88a11146249c4148a63106d004e52a87930b66378457a89b7003a128c5e78f151fc2299c1b386f115d6025c2418f0f004613d428385ed0bca2a845cb80af0156015c53f849b1716) (ReplayFast.packedGroup 6 0x3840719043168613e2016c2c300720f12011c6d321ad00862888021022e389c1ea868d0d29007e37490088037119c28484f11d0d002e6a48bc50a2240b44e183d50d29001e003801e80130cac19389dc800f002401880010046001c191802d0fe61f2c35c87cd1f5a352401a801b1e1e28741928f81170a1b5403989d713e627bc4878d31053619b429d838318de1fa2004c0310002008c0038323005a1fcc3e586b90f9a15247d68d49006a006c251837502120b0c02c836906ce0024019800b1a62163c4e484210a7614f429f87e9212e0c7c37881d3048e3e041298d3518ee19fc32580d114a627f414d8fbf0706116c45a88b71612216c259809b0235002e16187f30f961f347d6815f1c0e15bc00586d502d900ce3f98c9f00663a342c7853b1eb9002600383230002008c0168d490586016401887f30f961f347d6803509460dd408480090076163c293853b0a7a2f043f490970c421cbc32086968077001c1918023000200b46a482c300b20d9c3f9888e80130d9c1b482c30fe61f2c3e68fad09a600cc0d8858f084214ec29f8dbb063e00240e98bd3048e3e0412a8253049e121463b8063017500ce3f980d5007600ca018c023005a000400383230fe61f342bb8161028a1f2c35c85491f5a352401a801b094629047f481a70a0a00c438d8d29053622c41c188b91176225448e85cd0b321fa437881bd0d561c9c7ae82c5058e289c007866d214e2412018cd9b19be1b34519402d806a008c003832300360dd40848a15007e27d40cc832501b23c3c51a82c30062020457785050ab60a6c694829d07062a8407988b5116e22ec584885b123a12cc08d8b550ba60e64028859908b601141b3802d0f26073c0208218805b0d9c6628871058626dc3c881cf0059011608482fc807f00d450a8a8d156226d401180070646006c2518375021207840648adb032e2bbc0d3829b1a520e0c55088b5116e22e445d892510b6221444a891d114e3aa401f8acf14aa1e4c1608a3501e205340228549019a400c0b885cd03ae115c34f859b044602f4087404581922bbc6a8907101b62b8a01fc023000e0c8c3da81e1032e2b6c0d380c915de006c01a8a1505360e0c45d891d1d5222dc42d88a71172225444288b5124a22cc58a889f1a522a8454689b509460dd408484d30f2200fc0228f0f146a03c40ab814d1b0e075c22b81f5044602f4163849d20e22b8c17e877701b6354c0e082e30be2152480187e509e6033c64585d31d2a0f1c091871f15d618d410182010eba1d5c6148312808b008c0a282c3022628d40518a3705a20cb201fc7cd042e152454087e8806b0be434440318fea2e4a013c49b0b7213b2011c02315ea0bcc52b8023800e042401382f3000e0c9c787832b0ef6008c00d8031006a293450d81d514a615640eb81f50536293c59f86c1116a249458c87b90ebe322a01ac00702122bec01340318352001a013c3271e1e0cac08080448047008c57a82f314ae008e0038023021201141798109000e008c02287f9000235241938f0f065600d4013860d0946011c024868f1c4e013c018870d009a3bf478987e907e616fc3a48fdb0832108415286ee8063001c1938f0f05860cac30683230002128c1eb899113b6286c058803f0062075449e836906d62f4c16e8a6b090203a40578f38809f0b0c1918a2d135a27b4058803f1b8e35fc16f813313420c7c1288bd304a6092c05b874a8093042400380450ff2128c29389c313fa292c5218a5100b6056a023c109000e008c02287f9000235241938f0f05860cac01a80270c1a0c8c25183751d1a01d46df8047143629344c881d51486276c0d3855903ae07cc0f1805b044235fc42c80df1fb24102023c2c313ae27ec0888c3d0162027c24e8c9500f901161938f0f06560c8c1ba89f5014642b44d0836705f900d66af85c5000e0cac1938f0f026e0d9c03c40279abe052400383271e1e0cac4b7868505e620ca011c2f915ea0cac19381011e1d007e0008c36803b000452c40078002001c57b82f30002001c52c40139b5e089c1018b0e80231b045b2400780260bcc003801f1392008c00080131a92007406c81990036009c0088a4d14ae156c3f982f9009e19fc5258a5313fa0a6c1bf8049053a22d42cc80f310da2c243f481a3096632a4389812307321df452785ff00aa18ac695908d05ba0b5466a4027800e011400fc023000e004c00e80d90332006c00080270a0a011c0088035009e146464f867f0fe63cf43f1801f01e60a6c14e404f809e290c2ad81990036014c5098bf115c217fc33a8bb51465011e01180010026352417c8074804f001c5264023803600740cc80d9000e009c01189c9002200040098d49094629342ad804714ad014e8728502808f1fcc7ae85990091008e00380230a0a2932011c027000e00040098d49003a066400d84a300461fcc7ae85990b72011c2ad8048809f006c0cc80d91b7e004400f8a4315ba34a4578404996c60dfa023ca2d06861f2c7d58fe8804f001c0138045803a01140098267143501164e48022804f00d400987f91d1a0f54003801d008a009c1338a23145a28bc5f889fa804f00043fc8e8d1b7e352406c814509461a147358da10dae0b64013862f0c5223d45d787711056163c25685b90551011600987f91d1a001c6df801d004703640cc801b0022)) (q (ReplayFast.packedGroup 6 0x3474146c9bf051700044fe8a5714b2293c6fd807514a5027e14d809e83473e4c4fe418b8316068c11f42858d82324a014c3c90a02016c3388171188a0e1445b885b110a233c08d8daf1d6e00a423580128087010c12e427b8526080c1428d788087069c284805b0cde1afc793897312da20ac4938f370232378c7b68d99017e0e84021817b80b619a40ec81db04c2004c101827a82e31e1408c885711ee138c74b401381ee206407c824b0526004a00dc03b003504ee367828a823f1fe414640e984422cea05ac70b016a3782059c13b020a036c3a1817102f5011e16087710ede125424c8497008e18a43168fe707660efc0cb83d30166047c0748cda85430ed407784cc853f060c119426f83a209ba074c6b301d1050e267897715d20b7a05ac7eb031208ca027c0b5009e050a0f3c49503cd05fe0bf8546848309042a3429d821e1fa214bc7670ebe0c32036c1970346062c11f806c84ef088424a879104ed064624c81908457074410d822a81bb086c3a0403b8a12016c14d84670cd625544a68953117a20ac44588cf123a2cfc1c28f37023236c454285d100763c8c26c80bf01f6214442780dc852b076c673410d8eea0b1c086428d8d1e389a0f3c21103ce13a2145c70b1bc2085c13842859622018a0e3c213038d09ee63e8a20849309ec124427f869e395a13cc3710fd509de10884e884eb106421086ea823b29241798ac08203040408e8ca484e70cac615427182e61d1a137c49704462be2136c12701a605420e3c105038d09361d488c30499091e10582231a55072612381c884d7091c51e4013848e004a134c24716010576123815c800b091c0024267848e0c42132c2471ec109861238b0e84bb091c5ba4257848e231212ac24711c1094e123882084a3091c41f424f848e20ea046c2470119093612388da8497091c40e4249848e2ffa120c5450eed07361798007137d020e24a8083019207320bbc497044608c40de84cb016e151c00a82c501ce03b416d8177027a06bc04a824106c1083e107820b045902de11880b70459091e55882f3148907b60f687cc831f0c940c742458f0a29ba02ac77900a908fe2e28592846f171429642358b8a2042119c5c50b7d01a62f68068846317a4034422d8bca01a2115c5ef00d106ae0d58068844f15bc03442238ada01a2110c50d00d1087e2ef8068843b120c034421b88fa01a210cc5d500d1085e2db8068842716c403442118b6601a2107c47900d1082e2bc8068841315fc03442058ffa01a20ffc57d00d106b60d6806883f7160c03441f9901201a20f6c57b00d107ae3fb806883cf145403441e18a3a01a20efc80100d107563fd806883a3146c03440758ff201d2027c13f009e1e8a053c5d30b9a029c763414d88ba15742e94143829a050a0e7c0ef0e5907366dd8fe68397180c0d241c986560a6c360877916922d9445a88b70ad2249458c88850c2a25ac6d890de81eb03d40898b430161071e06d87e88257143c09541c58226090c1658776831f0d3c0c7837e82f71fac3f48743204606240bc828102f60dc20e1cb991cc62a12058c015047602c485d41c184860baa0dfc49502021dda051c5850ae62aba023c0a3008d01ce0518072807b028c01e402d814600b20b0c0a302c106f605188788377028c6db41b9814625720dac0a3208506ce0518d7e8363028c4af41a981460e420d2c0a3072d068e051841c832f028c20f419181460e520c6c0a312c1062e05184168303028c4ce417b814632720bcc0a317a505ce05182a482e3028c153409581460252097c7a1025d05ae064810b0c55010e0218bf882d3147c2664045808a24f20b3c511021b345c27740fd8c620432048c63101f9015e02b80908107020c048404180820242061c0c30121058611a809082bf2fec048415b8c6208120acce950121055e3188ffe82ab26c4048414d975a02420a3cdef0121050e32c8090827f3124048413b9e26024209bcefd012104c67698090825f3894048412d97fa0242095cbab012104965c18090823f082c048411d87a2024208bc70f0121044e3038090822318c434b410f8c8e0242085c675012104163c7809082031e5404840f58f120242079c6310d3103c633e809081d718c42e040e98cb60242070c6550121037e328809081b71c3404840d98c86024206ac6450121033e3188b12819b18c430540c98bfe0242063c63107ad030631883d4817719cc04840b58cf60242059c6310d3502be37887ee815307d43009036814b06942e940a393220bcc4db40a1867e3dda04fd019185d027614d8f0881230244528409b858e2e1a04cc76d0fd9025e092830c81230bcc575408b80e203aa044c68b150d021678f8db481071e3c74a40819a3a29c203ec543189501ee3e187ea80f304740638e4080eb1e1c5e24073876a0eb47f1406f8ee21824059406d88460064007801707220e54264406b8daa24ea031c6691149017e3428cbe80b30b145db4057932a3bbc4d840558f4e1afc3dc401b834e006a029c573207d008617a802080a3147c0178455182d013e28883d2809b144474f404981c631da023c1f903ce0e52022c2f3128501065fe81e703f20e4a01fc179020900ee0b48aec80731fcc7d687cb0f9a1b542b98a0680171f4c3fc800a806730743d640318fa61fe4816402d85860cc40fa83c5005a) (ReplayFast.packedGroup 6 0x295a035caf103be1f343e582a90145007610a801d00d60b5c07780e3013e295c3e684bf1cd901ae0008d49027e049403382ff00b20b7c6358775176625f47ab843f050600a41e98a5700ae3a4c0074029824a0004713813f1a920dd434a810d021e16f413c401d83be295a009c01d03aa0bdc00983230522077c14f8f0f05f601ac0f082f31a3a00cc0148131024a295c3d5802a80f30a7c4ed402980260a7c17989db0026077c1798a57003a1e1c0ea806b05f20bec17b801306460a7c1488f0f05b6347401987d303c2389c32e82f30f5600a403c89bf131e28fc527802b03321de438d80751486068c03f839909a2091c6f08219027501fe1e485010be61e141f380871a76232c46680f703b2076c0bd8b15124a205403f863512822fbc38340298f0e075401981e10fa640b460b80c104ee294c14d89bf131e292c51f8a43033200a2035c2f71a3a0bec0e6811c80270bdc00e81d505f6004c0f680a100be01aa009c2f314ae00740ea829d023a078405782fb020e00cc3e98e270cba0bd4179878700263c3c16181cf005a02c40da81911eae1ddc1ec811f0be226fc4ed8a3f14a6293c0cc81c8815f084c0bb4013803a0bec083803303aa0a7408e82f503c20bcc3d58327002604c4092802b937e276c5298a4f18a62c6c5234013820e0c9c3d580d9003a0be417d80330fa6075414e811d03c2389c32e82f505e61e1c4df89db147e0664009829b148e22d445b8b1910b622144678c53149e305c52181a30a0209ec75b8c751b5e38ec23582608027041c17d82f3003a075417c829d023a078417a80d9137e276c0cc8a3f131e1e1419387ab00661f4c713865d0f0e294c3428075149e290c0d187790be614041e4801306960d341a780670236122405782bb02d20af401581848237054406882d7023601ec42e8247109a3134264415189963304123406785ba02740f18191210500ae15c850102a20b7c48580d11032046c03383a103b600ac42e40af8f0a212410489310b3202bc31a41518a020ae418482df01a2046c42b885911ee21b412281510aaa16aa009c3c90a0206643c2815d1442004c100820305721da40b4818505320dec45b885b110a046c5458228830b0f2428085f304c205ec1d08d3a82d339bc08c415d8a0224e449b88bd1056226c1bd811907ce0fa414c8293020703e41ce815c80270f2428085f30f0a288431a82010406004c185830d024e04a408140138332228444f885b110a22cc71d811906f60a6400941038d4e099461481db1a75036600e829d023a036403cc2f302061f4c0ea81e11c4e1e1c52581e7042212541fa83f100d22e2c03c81688207030413b8a4a81b300740ea829d023a07843c3813f024a036416181cf01ea06d40c88f5681b300740ea829d023a07843e98e2705f60bcc17b87871496079c108810f01b2043410884951b761fbc0ac8b8b030a0dc408182870502038c1588016860702740c8429d85ee0a2686c80071a39043614e810c85070c043f58283051206e2180c287050206e200ec2f3003a041a01ec1e300790bd60f0829f05ea07fc07682cd0eea1264268803d05bd0bd60ff80ed03c2132a0b7c2f31f45022e045816e80d701ac0b74031806205ba036c06d02dd09c6138816e85d33d7c0b742e7a1a605ba09dc13b02dd0836106816e83ef07dc0b741cf839e05ba07ac0f502dd02c6058816e828f051c0b74049809205ba02cc05902dd0186030816e803f007c0b742b5856a05ba011c02302dd00b6016816e807300e40b742e5965205ba171cb6b02dd0b661e2816e85ab28040b742d1988605ba167cf7302dd0b361ed816e8597393c0b742c993ce05ba15fcf6302dd0ade78c816e856726940b742b1931a05ba0b9c17302dd0abe662816e855b31dc0b742ab977205ba11ec23d02dd096612c816e85531b540b742a78da605ba038c07102dd098e131816e84bf097c0b742a58d9e05ba151c6e102dd078e0f1816e853f0d040b74291866205ba12dca1102dd08e614780ea818b0af409380d30926031448084e0844f08e40b741b984b605ba045c08b01da0f6c70281b880d70d0c7af87cd044e01aa042c08502dd024618d831901222fd414f87f084131dac26e41df868605ba050c16f0142270400089d503be3d7c1a18bd50daa0822050c1df014205bc19f87cc8143077c10480a102dd08261138209129d0a36653816e815302a40b7423b88ce1b044b4412b8ac2068409541f585221d2c0a7c6db02dd04ae73e85cd0ec2245447b82448097044c3b8850f0256053c02541f38dca05ba0f2c1e502dd07a60fa816e83771b9c0b7418d820a085409f804f1f690226044816e831706440de409f8226069204ec1f302dd017e003811c80a338740b74031842a0c9c17d854900a200c404d8b268063349c01884c300bd026e28481a7013d01b61988c77039e0124262806d0476063411f8445088e098a044c1070002352404d87f90316349401990d91a4e33fc0d38549064e37ec04e88b511762c6448e87bf17321ae4593808910f9062e161833118ee073c0da823b031a02c2044c08901c606ea083c2f71a39026e17b81e903e6078c0fa82fb05e60b6416e82d50f361e7c04d8191099a06a415a8d251a3a04061468f568137062c24c84cd1eae10fc11f84210a7e1ddc04d80cd0202041c0c28cb11a4a))) (q (q (ReplayFast.packedGroup 6 0x15cc154800e8013002c16282c7000235243ba8045013a03bc161801b003a00243d184cd05420be416983bf006e044414182b70e6e3c440b94009803a002c16282c70002352417d804505863c3c16087730036004c288851f004215244df80350066002452b85750b0e0c9c0078a43016a026c52940218a3e144400e800b058a0b1c0008d4905f6011404e80ef05820b0c00d83750026258c1df803700420be4141802901160b5405c807d0fd9008600582c10586006c0098323053e008200ec00b058a0b1c02280ef002602243cf8bb280170bec01680130002352400e808900560be4005402b81da00e419d400b85e600046a4800b168600ec017802a807700c43bb402f892a1dda015c033005a1fe40008d49003a002c00d80c7005600bc004402d800235240058b43003a006c17d802d092a0be401882f3006600e4004851f178a305c01540098066004c52b89db001200a42b081e905ca3404529809b148500e614f80ed004d00a6014800914ad00c614881cf01620642016c0011a92002c3bb402980523c3a013c05906060b7a00bc017001e011200ec1df0fe60ba45ea8fad0ae60aa40b6400b80360074013800b05d20834155815a80170bcc00d801300020074013802d053e002c06382911e1e0c8c17d8771004207a417c802f0066276c52b85611a02292c52181a30cd20f2401c803109fe026c45988b70996133c5298b15119e1e843128e28807306840008d49218a0e141a587ed0b3201e40008685205a13d40fa845b0c79008678782fb004201d417c80298066276c01489db1dfe295c0ce827f1af21eac4c78a3f149626fc5278a4309fe068c33187790792124447c8042805322d458c8a4f14ae39643bc8c7880433c3c17d80288017352417d80211e1614441798e310f46002c21f8623022208fc1f88ca4805b009c0008d49003a0bec3b8801b00260b4417c805905e60b7c067809d0836108403d81970d621fa40c482331e16144411f8101056a3c3a013c0011a92007417d87710036004c07180ed036a078c30182f305f20b6c01c802d004e059c4df806d01820a2c787402d803a00046a481b505b60be417981d30c12180c0f181b7005900e61748bd50ae60b3a016c01b1dfe00046a482fb006603b406885f10946004c51f8a4b137e276c52781a70cc600e43d1802d07b22f1452981c914ae0ba47fe8bd4805b004c4df8a4b09fe293c4ed80011a9204445218b0714ae0cac3bc802d0b3204aa01cc663034e13fc51f898f01a200046a4851f098a290c0d18bd511ba0f2452b885902e20cac2b0877904762c6407b88f900fe0154132402d8002352400980990fd20d2c14780eb0e6e1cbc12f806513b6295c0d08561163e431200ec01b0002352400987f30112007407180e7036a00b417980278a221dc40b380c100de16e40138b4d0a8d00b60008d490036004c3f98089003a06d40e9860303c6039c07680e30ff20bcc16d80330056024485d817904ea096c05682628057295c78787ab001200aa014ca570f5600ac019401d8ee20cea00dc2f3002600743da802d0112006c0f4816b0986049200dc01d0f6a004c016808905f626fc01981a705f204fc2a480390052006c4f78a9b059a15d42c381c320520f1c02b401b803a1ed4009802d011200046a482fb137e00cc014829b007206340d3813f094637ec78782c3039e01ac0d982b50036278a014c039002600b400e87b5011200046a482fb05f2013c09f89f31b9a0b342ba858700a62abc02b815502b20f4c16382c30a2200a4022806700e20c0201cc01d0f6a004c01680890002352417d89bf0066069c17c804f027e152419580a114a600463bc829b002100b600e80011a92004c01d832b0ac2013478782c30522073c016806b05f606440d981b50eee00e40de8049099e050c2f880330f3e1e840eb839901663ed44df8083013e028654d809b15c1027e3bc861a81070cac49688bd00f32d24529404d807600740008d490026027c01c804d0ee61dd416381bd09ea144429183d3018601140778963077e01e44e689c50476273a026c2fb013e0074009803b009a07a404e8191037a144403c89be809b00046a4804d0192020a04fc03b003a00046a48013058a078c08982fb010601364df804d00f1020e0b5810b00462d0c7f34079806a1ed401987ab06560514145802b07a604da026c0330f560cac0a2800b009a020c015403b80760b344ed406b858a0a4407a403b91fe00046a480390026007425181a7006600d402981bd0a220f4c09b806b008a038c16384cf00f23c3c0168fb512fa0afc4f189ef13e600ec14d828480f3004c4ed8a53053e37ec0ca406b8002352401c81bd0a220f4c077809d00f20b7c3b9812e80a700046a48775032206d404e807905bd00e628f81bd0eea06440da8fd4803b00e400e8323064a295c25187f305d20b8c5ea82a913d100e60008d491e1e0b0c14881cf01ea06440ac803917aa3eb42b9816c80733c3c14881cf058603d40008d49036a064400980390f3e02242654039802600046a482fb13a6069c787802d15ca0be401984a3027e013c035818d15460a6c00d401d803a00d4029401d85f6077c17c801d0071014e17d8a17003b0854009801d0a22147c1e98137013e01ac52b81df0f9a3eac3e585730a920aa4458809b00a5007600e809f8fe6) (ReplayFast.packedGroup 6 0x4e406380a1056607040b9809508f603543a2402da1c20204003811d006e05243bc81090002002408b80ad004e361c05881d7013a010c7878dfb15de018c32e804f0cc619bc063802d0d721b1c033854900ea133c7fd83ad07f2057c070874514fe0b8408280ef02e500b63d58327136a2a340d38779180a319c02e8293053225b41a7892704a600b42a4855d0a9a133c12a8399029500b63bc8c6712e224744b689271bf62bbc0d38155000e019c206802f0096187456783a509fe00b2031c327029200046fd809d017a075c0138009136a2a340aa877900921afc363806300ce15242a684cf04ae0e64017809f125a22f46bd8d791b9e093a033c7ab064e26d40d387bd12e625c445e891d1af635e46e7825311d211cc2e985cf09ea13fc2cc8869159d018e0a481d7017a012436386bf0f560c9c0aa8009034e1de408483d900b6019c622823705260a6426980ff14b6048c029892d12e63b3c3de825d0a92002c13f834f073222cc04f889f052d014e0d388bd1056042a024c7ab064e069c3bc8c0518ce0174149829912e625b41a7824b1116249c6cc8617103217cc13582948087030c08382c8807f045c073802700ea133c290897d024201b2017c5f10be602d43bb4001805e0194000403b841604f2017c2f7000300d46b380010156002457a805303be07b2000c00101020cac0558149211200bc059800101024224823819901ae02ac0a4800914aa2bbc0218acf00de17cc01d86f101b201243318aa1007e00641498299127224dc415889b00d101260e8821b00c60122034c05b0a020f2409a811902060fa201dc0b1007603d201fc00901662bbc0218acf208e066401f834b01ca03ac1bd80951166087458a803b0de20364062801915420744024c20f011608b201dc0eb01ca025410e803b012201f201fc00901662bbc0218acf0162411c0cc815501ea1bc406c803f127220ac4458049154203dc031c091013201e2024c05b0a02081c031403f82ae2b3c0588aef0166055400c8637154207f40e8821b05d601240718d33007e03cc034404983a2012400b807304161342037c0b300122bbc0588071018e037407a80e501d605cc0378094816705bc6c6402f86561de433686c1016605bc4e88a55148e22d44928b19154e00bc0eb8f0f055a030c148814481671b04336877900120a6c4e88a55148e22d445c8b19112a00bc3938f0f0de204ca055c081023a001c87040798456086c0be8125012202ac01d80d9002e01cc1518448808701e407884950442083c0218017044604dc11880b70249010e06c80b2807704bc14680168063030c16540019ace4224087803b02ba0474000803102aa00dc08b80750202009c0e8821f022604440a18042821f014c087815082bb052401d811d0062020401b8117001201d46c3800b13a22bbc50c81d103ae0e64336829b0c3239e455041519b021f320a3c0c3055d03b616180ec820300dc0a3803100160744080410b9af60012021c09502e6010a076c0ed02a1000e085800281f703ec40c83c904020134112406b8d0e01aa0aac009058229520a8c2270631052e2fa861c828f00dc08b803100e905161658028820325f403640b380f202cc08040e980f202cc0744133816204ca0a0cac10276422401d413f8582323a09ec22314fd00ee004803b208d01f603e80b1020104ee176800914a904de0c3817e81e3125411080b300f202bc0c040dd81e2037209ac3c90a020f9a099c0c301e904c6080823901ed04be15282708257051411f4125828a06ba03bc14500ed047e0a281408237051409e400382c6000a08bc29f0005044e0d58002822306b4001410f83f6000a086c5890005042e09a8002820f04cc00141058fe230da080c7e9186d03de3f68c3681eb1fac61b40f3842e30da077c5bb186d03b61b48c3681d70db461b40e586de30da06dc5b9186d03663858c36818f036c61b40c58fce30da061c367186d02fe3fa8c3681731fcc61b40b5820a30da059c791186d02c63c98c36815f143c5a340058a120012016c389005902b600482fc814703dc0624097864a025a00cc78500310156300805481430024819402b858600aa04ec00908c9025e1a780968133082c00b4091842630da045c223002d02260dd82a7002d02160048a8c80af1614173405383d630da028c05115de014c333805680a319740a380510766388a041c6f30df6318a03fc17502960392002c05b1e5a046405f800480fb081461b407b8816104c3644079842230da013c775004d01d62658bb3004d01c661b8aef1b1a071c819406f95de023c61b8d8d043a09c43a580f301b501b60b2800280d70ecc028406585da2952025c04b037d016627f819a80af07a40964055854e07da029caa10ce22bba027c009154219bc571404d8bf641d2024c22317210006004871b03f200046c6404380121d2c3a380f3022d00ee0038a7080730024000c00114e100de0768002806712542878f7880430ecc1378020806307fc001402f86522bf2016c5d30b9a109c2cd824c8057125c018402981c603bc022402183ca021200ec0ef03ee1dcc168401b858e038c16840198cd23a2200bc019002d004e304823d0d6d003e0f481f30c59002617b828900120472005c963004e133a004c2f71a3a000461a800b058a0b1c022800903be1fcc1748bd51f5a)) (q (ReplayFast.packedGroup 6 0x359c0cc8051000200840608aa101d2016c0ab8acf0792140452a80411e1e028c0028aef16920a6c45988b7188a2c5442d804d1c76019a002c0030012438401c805f00022954058815500de009400280270022005c06c8012800b000401c90e100be0024014800500d200ec00a4005801a000c00490e10072017c0008021154200d46b380c101d22b3c52a80b100b601440aa8399006204d40c888cb00b21ddc58a80910be20064378807c800300e4870805f001200cc000850909fe2a840168ace800304ec006803921c2017c01980411e1e00240078af5006a002c2b08d6700a206640278a8d136a01bc00f8aa1008e016c577802504f600fc3a68753000a0f240c980a30002015c00e8399049e04d47318f64800304ec0068009003e0014269823715420f2401a8d670072438402f800b001e2bd4027804715de00940148001000e006a00ec00d00b606dc02b8815073238ec6488134803704ec0018033016200e4870805f001200d4005800f032201140c584cd006e00f46fb812a800f00c4718806c800304ec01290e1006a359c02d80090072017c028800b033205540378023005e00ac00e877117860e64018853f010e2da40004005801a04ec01c90e1001226d4546805f001e2bd402780350016359c028803300823c3c00f8aa1007e1d5413d87ab0ac2066400388b3116e22ec44f885b123a025c00d8004800f04ec00680090072438402f800f15ea00d46b3801f1542013c01980411e1e09ec00580470ac226d4001819d031e014c128808d124225cc486893f03361efc00385ac807f003413d805b0f5615840cc8c7b1cfa259c4b98971162a22f44158873111624740ce838506fe063c71d8119000a09b479084db007e0032019c13b006a02b200fc13b001200e4870805f001e2bd401a800b0ac2359c027806f00d6007c11a8aef00d22d2445a88bb163224743df819b0d72166402180328083000c0618291028a012201fc85301f500e609d8080804301bc00f806303a2008403480291c62005a019c00d000604c2007c1df001d0076050804b0055006e23480a4801f01c4007801b003a0002016c4950066143c15080e3000204fa00ac4cf0ede133c4b18771092e06440368055007e05b2006c00902820024006802d15e9003e038806d002a003a016c06f00c201c4036802d002b01c40ef801b0f9e06a426382aa801b1ed40048a5500ca2bd417882c10072005402e82ef14e21eb44e88aef1542013c160801504860184037800d008e00440398041002d011e2b0809a8083011c02040178096005c01f802c80bb01bc02e400183960002035c06b0001015602a800080e702240004007800e01ea028c0510001007600e80008037006c000403380660002010c0210001003e007800080e307cc000406f83d20002036c1f7000101a6054800080cf001c0ee4047808e0002031c26f00010186064800080bb04b40004059a03a000202bcdb50001008e0118000809f25e4000404b9fce0002024c2d90001010e66e800080832664000403f8376000201ec623000100de1dc800080630efc000402f8c520002016c62d000100ae3178000804f180c0004025829e000200fc3b30001005600080b5019202ec06380df037e1ddc1e98499008100460488223092e0902006c0370212045c005800103e2055416f400b800207a401b81171b0d001e30680018002000e09d8038800304ec01a8d6721c200440408007023a000401281df00120182000c08105360524336871b21c2001c08e80110212000405681df0012000c02b802b1ede2b3c09f800b01fa009c3e782a9003e056c06780db002a003401885470236023c04980770371009e058800903be05542a485731bce051c3048f0f00520c94197809b01fe2a8452d80af0306047a005c081000e04740aa8109015a02c4013800b09ea0582015d0e1010200244da8a8d000e04740aa8011021202b4058800303be0a6c0a4866d0002069c27f800b00561f3c35c82a9003e14c424b8777019a0aac06880311e1e0c945a488b71172216c44a811501f22de2015c4ff001226d454681df0536069c2a48de70d3e051c7878325169222d445b88b9117621b442d891d04da38ec2a7855f033e17342e982690b423b1c1008083069a08bc13e400b810200244da8007023a055408480ad0162077c0d380270f9e1ae400f8497038a00a40058d870732075c30c892d1256249c45e882b123a25341c283830e4e2fdc192807f0491009e00481df1bce056425f80268007077c02b8009021a00dc01f800b0f9e361c1548259007a000c00b4025817202fc57740119ace357c8708081005a001c08e80010ac2069c0a4832b0022035c04281550ef204240048aef015a02c40158f0f18f625cc4b68971117a20ac493891d04e63c246e7818f1af20d2c0178aa1004a010c33180c7020a012c2cc8059159d009612788350ef231ec4b988730656158435f86c704ba04a40a980251375010e0d3856106561de463d897310e609b445e8d7901ae373c0c7824b12da249c0428d9903de1de463d896d124e36644b988bd031e0cac6e789670f56158406b80850c2e01243b187590eca049c133402f849e15843bc866f0a12053479680051c76034c05388150d7e3662015c0b1052203b40e7802b0186051c3bb82cb0636069406681b10196) (ReplayFast.packedGroup 0 0x844813b001a00e4001800921c226d4546805f001e2bd402780350016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478430 : (runProg 6 (evenMask 217) (s2478430,get4 s2478430 0) p2478430).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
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
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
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
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h22 h27 h60 h64 h90 h92 h122 h125
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478430 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3302,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z921,Z3984,Z921,Z921⟩,Z1868,(R u121 Z2519 121)⟩,⟨⟨(R u7 Z306 7),Z3508,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1163 71),Z4090,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2056,Z2682⟩,⟨⟨Z538,Z3724,Z538,Z538⟩,Z1448,Z2232,Z2821⟩,⟨⟨(R u71 Z745 71),Z3886,(R u71 Z745 71),(R u71 Z745 71)⟩,(R Z1630 u64 64),Z2370,(R u57 Z3010 57)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3328,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z991 u28 28),(R Z4004 u22 22),(R Z991 u28 28),(R Z991 u28 28)⟩,(R u101 Z1901 101),Z2568⟩,⟨⟨(R u7 Z340 7),Z3593,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1209,(R Z4111 u60 60),Z1209,Z1209⟩,Z2112,(R u37 Z2703 37)⟩,⟨⟨(R u92 Z591 92),Z3764,(R u92 Z591 92),(R u92 Z591 92)⟩,(R Z1499 u125 125),Z2264,Z2869⟩,⟨⟨Z774,Z3920,Z774,Z774⟩,Z1728,Z2389,(R u92 Z3098 92)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3388,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1060,(R Z4037 u27 27),Z1060,Z1060⟩,(R u101 Z1937 101),Z2621⟩,⟨⟨(R u1 Z398 1),Z3632,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z4137 u60 60),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,Z2152,Z2764⟩,⟨⟨(R Z649 u69 69),Z3820,(R Z649 u69 69),(R Z649 u69 69)⟩,(R u90 Z1543 90),(R u101 Z2313 101),Z2906⟩,⟨⟨(R u1 Z825 1),Z3945,(R u1 Z825 1),(R u1 Z825 1)⟩,Z1760,Z2432,Z3183⟩⟩,⟨⟨⟨Z188,Z3439,Z188,Z188⟩,⟨Z1126,(R Z4062 u60 60),Z1126,Z1126⟩,Z2024,Z2650⟩,⟨⟨Z473,Z3670,Z473,Z473⟩,⟨(R u92 Z1372 92),Z4154,(R u92 Z1372 92),(R u92 Z1372 92)⟩,Z2194,Z2795⟩,⟨⟨Z702,Z3861,Z702,Z702⟩,Z1583,Z2345,(R u57 Z2924 57)⟩,⟨⟨(R u90 Z892 90),Z3967,(R u90 Z892 90),(R u90 Z892 90)⟩,Z1831,Z2480,(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3310,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z947,Z3990,Z947,Z947⟩,(R u37 Z1874 37),(R u121 Z2532 121)⟩,⟨⟨(R u7 Z315 7),Z3514,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1171 71),Z4095,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2064,Z2686⟩,⟨⟨Z546,Z3752,Z546,Z546⟩,Z1459,Z2241,Z2833⟩,⟨⟨(R u71 Z751 71),Z3900,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u37 (R u1 Z1666 1) 37),Z2374,(R u121 Z3027 121)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3337,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z996 u28 28),(R Z4008 u22 22),(R Z996 u28 28),(R Z996 u28 28)⟩,(R u37 Z1907 37),(R Z2589 u122 122)⟩,⟨⟨Z360,Z3608,Z360,Z360⟩,⟨Z1220,Z4116,Z1220,Z1220⟩,Z2128,Z2722⟩,⟨⟨Z609,Z3780,Z609,Z609⟩,Z1510,Z2272,(R Z2883 u64 64)⟩,⟨⟨Z778,Z3924,Z778,Z778⟩,Z1734,Z2404,(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3401,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1075 u69 69),(R Z4041 u27 27),(R Z1075 u69 69),(R Z1075 u69 69)⟩,Z1957,Z2627⟩,⟨⟨(R u65 Z418 65),Z3651,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1274 121),Z4141,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R Z2164 u122 122),(R Z2776 u22 22)⟩,⟨⟨Z659,Z3826,Z659,Z659⟩,Z1550,Z2329,Z2910⟩,⟨⟨(R u65 Z840 65),Z3952,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1773,(R Z2456 u64 64),(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u22 22),Z3449,(R (R Z270 u5 5) u22 22),(R (R Z270 u5 5) u22 22)⟩,⟨(R u7 Z1132 7),Z4070,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2029,Z2657⟩,⟨⟨(R u90 Z483 90),Z3696,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1384,Z4158,Z1384,Z1384⟩,Z2217,Z2799⟩,⟨⟨(R u7 Z713 7),Z3874,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1594,Z2349,(R u57 Z2928 57)⟩,⟨⟨(R u90 Z901 90),Z3971,(R u90 Z901 90),(R u90 Z901 90)⟩,Z1843,Z2484,(R Z3258 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3316,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z966,Z3994,Z966,Z966⟩,(R u37 Z1880 37),Z2559⟩,⟨⟨(R u71 Z321 71),Z3524,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1182,Z4101,Z1182,Z1182⟩,(R u57 Z2076 57),Z2692⟩,⟨⟨Z564,Z3756,Z564,Z564⟩,Z1472,Z2252,Z2841⟩,⟨⟨Z764,(R Z3906 u27 27),Z764,Z764⟩,(R u101 (R u65 Z1692 65) 101),Z2378,(R u121 Z3037 121)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3359,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1038,(R Z4012 u22 22),Z1038,Z1038⟩,(R u37 Z1911 37),Z2594⟩,⟨⟨(R u71 Z366 71),Z3613,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1228,(R Z4126 u60 60),Z1228,Z1228⟩,Z2138,(R u101 Z2738 101)⟩,⟨⟨Z628,Z3786,Z628,Z628⟩,(R u90 Z1531 90),Z2276,Z2887⟩,⟨⟨Z807,Z3930,Z807,Z807⟩,Z1751,Z2411,(R u57 Z3118 57)⟩⟩,⟨⟨⟨Z141,Z3424,Z141,Z141⟩,⟨Z1108,(R Z4045 u27 27),Z1108,Z1108⟩,(R u37 (R u7 Z1974 7) 37),Z2641⟩,⟨⟨Z440,Z3656,Z440,Z440⟩,⟨(R u121 Z1280 121),Z4145,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R Z2169 u122 122),Z2784⟩,⟨⟨Z675,Z3830,Z675,Z675⟩,Z1557,Z2335,(R u57 Z2916 57)⟩,⟨⟨(R u65 Z853 65),(R Z3957 u60 60),(R u65 Z853 65),(R u65 Z853 65)⟩,Z1799,(R Z2460 u64 64),(R Z3210 u122 122)⟩⟩,⟨⟨⟨Z290,Z3456,Z290,Z290⟩,⟨(R u7 Z1141 7),(R Z4076 u60 60),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2033,Z2666⟩,⟨⟨Z488,Z3712,Z488,Z488⟩,⟨(R u92 (R u90 Z1423 90) 92),Z4163,(R u92 (R u90 Z1423 90) 92),(R u92 (R u90 Z1423 90) 92)⟩,Z2221,Z2806⟩,⟨⟨(R u7 Z722 7),Z3878,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1600,Z2359,(R u121 Z2942 121)⟩,⟨⟨(R u90 Z905 90),Z3975,(R u90 Z905 90),(R u90 Z905 90)⟩,Z1847,Z2488,(R Z3263 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3322,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z973,Z3998,Z973,Z973⟩,(R u101 Z1891 101),Z2564⟩,⟨⟨(R u7 Z335 7),Z3550,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1199,Z4107,Z1199,Z1199⟩,(R u121 Z2100 121),Z2697⟩,⟨⟨(R Z571 u28 28),Z3760,(R Z571 u28 28),(R Z571 u28 28)⟩,(R Z1495 u125 125),Z2257,Z2858⟩,⟨⟨Z770,Z3914,Z770,Z770⟩,Z1712,Z2382,(R u121 Z3041 121)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3382,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1051,(R Z4016 u22 22),Z1051,Z1051⟩,(R u101 Z1932 101),Z2617⟩,⟨⟨(R u71 Z370 71),Z3617,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1235,Z4133,Z1235,Z1235⟩,Z2142,Z2753⟩,⟨⟨Z637,Z3792,Z637,Z637⟩,Z1535,Z2299,Z2894⟩,⟨⟨(R u1 Z814 1),Z3937,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1755,Z2420,(R Z3179 u64 64)⟩⟩,⟨⟨⟨Z160,Z3433,Z160,Z160⟩,⟨Z1121,(R Z4049 u27 27),Z1121,Z1121⟩,(R u101 (R u71 Z2000 71) 101),Z2645⟩,⟨⟨Z453,Z3663,Z453,Z453⟩,⟨(R u92 (R u90 Z1325 90) 92),Z4149,(R u92 (R u90 Z1325 90) 92),(R u92 (R u90 Z1325 90) 92)⟩,Z2188,Z2791⟩,⟨⟨Z685,Z3835,Z685,Z685⟩,Z1569,Z2341,(R u57 Z2920 57)⟩,⟨⟨Z868,(R Z3961 u22 22),Z868,Z868⟩,Z1818,Z2471,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3500,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u7 Z1148 7),Z4085,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2051,Z2677⟩,⟨⟨Z500,Z3718,Z500,Z500⟩,(R u92 (R u90 Z1435 90) 92),Z2225,Z2811⟩,⟨⟨(R u71 Z736 71),Z3882,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1609,Z2366,(R u57 Z2951 57)⟩,⟨⟨(R u90 Z910 90),Z3979,(R u90 Z910 90),(R u90 Z910 90)⟩,Z1855,(R u57 Z2499 57),Z3295⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3303,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z924,Z3986,Z924,Z924⟩,Z1869,(R u121 Z2523 121)⟩,⟨⟨(R u7 Z311 7),Z3509,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R u71 Z1165 71),Z4091,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2057,Z2683⟩,⟨⟨Z540,Z3727,Z540,Z540⟩,Z1449,Z2234,Z2824⟩,⟨⟨(R u71 Z746 71),Z3896,(R u71 Z746 71),(R u71 Z746 71)⟩,(R (R Z1631 u28 28) u64 64),Z2371,(R u57 Z3011 57)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3333,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z992 u28 28),(R Z4005 u22 22),(R Z992 u28 28),(R Z992 u28 28)⟩,(R u101 (R Z1904 u69 69) 101),Z2570⟩,⟨⟨(R u7 Z341 7),Z3595,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1210,Z4112,Z1210,Z1210⟩,Z2117,(R u37 Z2710 37)⟩,⟨⟨Z599,Z3775,Z599,Z599⟩,Z1500,Z2265,Z2871⟩,⟨⟨Z775,Z3921,Z775,Z775⟩,Z1729,Z2392,(R Z3099 u122 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3390,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1067,(R Z4038 u27 27),Z1067,Z1067⟩,(R u101 Z1938 101),Z2623⟩,⟨⟨(R u1 Z401 1),Z3635,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z4138,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,Z2154,Z2765⟩,⟨⟨(R Z651 u69 69),Z3823,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u90 Z1544 90),(R u101 Z2317 101),Z2907⟩,⟨⟨(R u1 Z828 1),Z3947,(R u1 Z828 1),(R u1 Z828 1)⟩,Z1761,Z2433,(R Z3184 u64 64)⟩⟩,⟨⟨⟨Z191,Z3443,Z191,Z191⟩,⟨Z1127,Z4066,Z1127,Z1127⟩,Z2025,Z2651⟩,⟨⟨(R u90 Z476 90),Z3689,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u92 Z1373 92),(R Z4155 u60 60),(R u92 Z1373 92),(R u92 Z1373 92)⟩,Z2195,Z2796⟩,⟨⟨Z703,Z3866,Z703,Z703⟩,Z1590,Z2346,(R u57 Z2925 57)⟩,⟨⟨(R u90 Z895 90),Z3968,(R u90 Z895 90),(R u90 Z895 90)⟩,Z1839,Z2481,Z3245⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3313,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z958,Z3991,Z958,Z958⟩,(R u37 Z1875 37),Z2537⟩,⟨⟨(R u7 Z316 7),Z3515,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1172 71),Z4096,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u57 Z2067 57),Z2687⟩,⟨⟨Z547,Z3753,Z547,Z547⟩,Z1469,(R Z2244 u60 60),Z2834⟩,⟨⟨Z758,(R Z3901 u22 22),Z758,Z758⟩,(R u37 (R u1 Z1672 1) 37),Z2375,(R u121 Z3028 121)⟩⟩,⟨⟨⟨Z61,Z3339,Z61,Z61⟩,⟨(R u92 Z1005 92),(R Z4009 u22 22),(R u92 Z1005 92),(R u92 Z1005 92)⟩,(R u37 Z1908 37),(R Z2591 u122 122)⟩,⟨⟨(R u71 Z362 71),Z3609,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1221,Z4118,Z1221,Z1221⟩,Z2130,(R u101 Z2729 101)⟩,⟨⟨(R Z620 u5 5),Z3782,(R Z620 u5 5),(R Z620 u5 5)⟩,Z1516,Z2273,(R Z2884 u64 64)⟩,⟨⟨Z788,Z3925,Z788,Z788⟩,Z1735,Z2406,(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3403,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1103,(R Z4042 u27 27),Z1103,Z1103⟩,(R u37 (R u7 Z1962 7) 37),Z2632⟩,⟨⟨(R u65 Z424 65),Z3652,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1276 121),Z4142,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R Z2166 u122 122),Z2780⟩,⟨⟨Z664,Z3827,Z664,Z664⟩,Z1553,Z2330,Z2911⟩,⟨⟨(R u65 Z843 65),Z3953,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1787,Z2457,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u22 22),Z3451,(R (R Z272 u5 5) u22 22),(R (R Z272 u5 5) u22 22)⟩,⟨(R u7 Z1135 7),Z4072,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2030,Z2659⟩,⟨⟨Z484,Z3707,Z484,Z484⟩,⟨Z1393,(R Z4159 u60 60),Z1393,Z1393⟩,Z2218,Z2800⟩,⟨⟨(R u7 Z716 7),Z3875,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1595,Z2353,(R u57 Z2929 57)⟩,⟨⟨Z902,Z3972,Z902,Z902⟩,Z1844,Z2485,(R Z3259 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3318,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z968,Z3995,Z968,Z968⟩,(R u37 Z1885 37),Z2560⟩,⟨⟨(R u71 Z330 71),Z3525,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1187,Z4102,Z1187,Z1187⟩,(R u57 Z2080 57),Z2693⟩,⟨⟨(R Z567 u28 28),Z3757,(R Z567 u28 28),(R Z567 u28 28)⟩,Z1473,Z2254,Z2843⟩,⟨⟨Z765,Z3908,Z765,Z765⟩,(R u101 (R u65 Z1698 65) 101),Z2379,(R u121 Z3038 121)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3372,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1041,(R Z4013 u22 22),Z1041,Z1041⟩,(R u37 Z1912 37),Z2613⟩,⟨⟨(R u71 Z367 71),Z3614,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1230,(R Z4127 u60 60),Z1230,Z1230⟩,Z2139,(R u101 Z2742 101)⟩,⟨⟨Z631,Z3787,Z631,Z631⟩,(R u90 Z1532 90),(R u37 Z2278 37),Z2888⟩,⟨⟨Z809,Z3932,Z809,Z809⟩,Z1752,Z2414,(R u57 Z3123 57)⟩⟩,⟨⟨⟨Z155,Z3425,Z155,Z155⟩,⟨Z1109,(R Z4046 u27 27),Z1109,Z1109⟩,(R u101 (R u71 Z1988 71) 101),Z2642⟩,⟨⟨Z441,Z3658,Z441,Z441⟩,⟨(R u92 (R u90 Z1315 90) 92),Z4146,(R u92 (R u90 Z1315 90) 92),(R u92 (R u90 Z1315 90) 92)⟩,Z2170,Z2786⟩,⟨⟨Z676,Z3831,Z676,Z676⟩,Z1562,Z2336,(R u57 Z2917 57)⟩,⟨⟨(R u65 Z856 65),Z3958,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1813,(R Z2461 u64 64),Z3211⟩⟩,⟨⟨⟨Z292,Z3458,Z292,Z292⟩,⟨(R u7 Z1143 7),Z4079,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2034,Z2674⟩,⟨⟨Z493,Z3713,Z493,Z493⟩,⟨(R u92 (R u90 Z1424 90) 92),Z4164,(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩,Z2222,Z2807⟩,⟨⟨(R u7 Z723 7),Z3879,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1604,Z2361,(R u121 Z2943 121)⟩,⟨⟨(R u90 Z907 90),Z3976,(R u90 Z907 90),(R u90 Z907 90)⟩,Z1849,(R u57 Z2490 57),Z3291⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3324,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z976,(R (R Z4000 u22 22) u27 27),Z976,Z976⟩,(R u101 Z1892 101),Z2565⟩,⟨⟨(R u7 Z337 7),Z3555,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1200,Z4108,Z1200,Z1200⟩,(R u121 Z2102 121),Z2698⟩,⟨⟨(R Z572 u28 28),Z3761,(R Z572 u28 28),(R Z572 u28 28)⟩,(R Z1496 u125 125),Z2260,Z2859⟩,⟨⟨Z771,Z3915,Z771,Z771⟩,Z1723,Z2383,(R u92 Z3085 92)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3384,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1054,(R Z4034 u27 27),Z1054,Z1054⟩,(R u101 Z1933 101),Z2618⟩,⟨⟨Z386,Z3618,Z386,Z386⟩,⟨(R u57 Z1253 57),Z4134,(R u57 Z1253 57),(R u57 Z1253 57)⟩,Z2143,Z2754⟩,⟨⟨Z644,Z3801,Z644,Z644⟩,Z1536,(R u101 Z2304 101),Z2895⟩,⟨⟨(R u1 Z817 1),Z3938,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1756,Z2424,(R Z3180 u64 64)⟩⟩,⟨⟨⟨Z161,Z3434,Z161,Z161⟩,⟨Z1123,Z4052,Z1123,Z1123⟩,Z2011,Z2646⟩,⟨⟨Z455,Z3665,Z455,Z455⟩,⟨(R u92 (R u90 Z1326 90) 92),(R Z4150 u60 60),(R u92 (R u90 Z1326 90) 92),(R u92 (R u90 Z1326 90) 92)⟩,Z2189,Z2792⟩,⟨⟨Z696,Z3837,Z696,Z696⟩,(R Z1579 u27 27),Z2342,(R u57 Z2921 57)⟩,⟨⟨Z880,(R Z3963 u27 27),Z880,Z880⟩,Z1819,Z2473,(R Z3233 u64 64)⟩⟩,⟨⟨⟨(R u7 Z303 7),Z3501,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u7 Z1149 7),Z4086,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2053,Z2678⟩,⟨⟨(R Z519 u27 27),Z3719,(R Z519 u27 27),(R Z519 u27 27)⟩,(R u92 (R u90 Z1436 90) 92),Z2227,Z2813⟩,⟨⟨(R u71 Z739 71),Z3883,(R u71 Z739 71),(R u71 Z739 71)⟩,(R Z1627 u28 28),Z2367,(R u57 Z2952 57)⟩,⟨⟨Z913,(R Z3980 u22 22),Z913,Z913⟩,Z1865,(R u57 Z2503 57),Z3296⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3304,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z938 u27 27),Z3987,(R Z938 u27 27),(R Z938 u27 27)⟩,Z1870,(R u121 Z2525 121)⟩,⟨⟨(R u7 Z312 7),Z3510,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u71 Z1167 71),Z4092,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2058,Z2684⟩,⟨⟨Z541,Z3733,Z541,Z541⟩,Z1450,Z2236,Z2829⟩,⟨⟨(R u71 Z748 71),Z3897,(R u71 Z748 71),(R u71 Z748 71)⟩,(R (R Z1632 u28 28) u64 64),Z2372,(R u57 Z3013 57)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3334,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z994 u28 28),(R Z4006 u22 22),(R Z994 u28 28),(R Z994 u28 28)⟩,Z1905,Z2573⟩,⟨⟨(R u7 Z343 7),Z3602,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1212,Z4113,Z1212,Z1212⟩,Z2124,(R u37 Z2712 37)⟩,⟨⟨Z602,Z3776,Z602,Z602⟩,Z1503,Z2266,(R Z2880 u64 64)⟩,⟨⟨Z776,Z3922,Z776,Z776⟩,Z1731,Z2394,(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3395,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1070 u69 69),(R Z4039 u27 27),(R Z1070 u69 69),(R Z1070 u69 69)⟩,(R u101 Z1939 101),Z2624⟩,⟨⟨Z410,Z3642,Z410,Z410⟩,⟨(R u121 (R u90 Z1270 90) 121),Z4139,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,Z2156,Z2767⟩,⟨⟨Z652,Z3824,Z652,Z652⟩,(R u90 Z1545 90),(R u101 Z2320 101),Z2908⟩,⟨⟨(R u1 Z830 1),Z3948,(R u1 Z830 1),(R u1 Z830 1)⟩,Z1763,Z2435,Z3198⟩⟩,⟨⟨⟨Z247,Z3445,Z247,Z247⟩,⟨Z1128,Z4067,Z1128,Z1128⟩,Z2026,Z2653⟩,⟨⟨(R u90 Z478 90),Z3690,(R u90 Z478 90),(R u90 Z478 90)⟩,⟨(R u92 Z1375 92),Z4156,(R u92 Z1375 92),(R u92 Z1375 92)⟩,Z2200,Z2797⟩,⟨⟨Z704,Z3868,Z704,Z704⟩,Z1591,Z2347,(R u57 Z2926 57)⟩,⟨⟨Z897,Z3969,Z897,Z897⟩,Z1841,Z2482,Z3247⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3314,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z961,Z3992,Z961,Z961⟩,(R u37 Z1876 37),Z2541⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3519,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨(R u71 Z1174 71),(R Z4097 u60 60),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u57 Z2070 57),Z2688⟩,⟨⟨Z548,Z3754,Z548,Z548⟩,Z1470,Z2250,Z2837⟩,⟨⟨Z759,(R Z3902 u22 22),Z759,Z759⟩,(R u37 (R u1 Z1677 1) 37),Z2376,(R u121 Z3029 121)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3351,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1023,(R Z4010 u22 22),Z1023,Z1023⟩,(R u37 Z1909 37),(R Z2592 u122 122)⟩,⟨⟨(R u71 Z363 71),Z3610,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1222,Z4120,Z1222,Z1222⟩,Z2135,(R u101 Z2732 101)⟩,⟨⟨(R Z621 u5 5),Z3783,(R Z621 u5 5),(R Z621 u5 5)⟩,(R (R Z1525 u22 22) u26 26),Z2274,(R Z2885 u64 64)⟩,⟨⟨Z799,Z3926,Z799,Z799⟩,Z1749,Z2408,(R u57 Z3116 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3410,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1104,(R Z4043 u27 27),Z1104,Z1104⟩,(R u37 (R u7 Z1971 7) 37),Z2633⟩,⟨⟨(R u65 Z431 65),Z3653,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1277 121),Z4143,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R Z2167 u122 122),Z2781⟩,⟨⟨Z671,Z3828,Z671,Z671⟩,Z1555,Z2332,(R u57 Z2914 57)⟩,⟨⟨(R u65 Z847 65),Z3954,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1788,(R Z2458 u64 64),(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨Z287,Z3452,Z287,Z287⟩,⟨(R u7 Z1137 7),Z4073,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2031,Z2660⟩,⟨⟨(R u90 Z485 90),Z3708,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u92 (R u90 Z1421 90) 92),Z4161,(R u92 (R u90 Z1421 90) 92),(R u92 (R u90 Z1421 90) 92)⟩,Z2219,Z2802⟩,⟨⟨(R u7 Z719 7),Z3876,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1597,Z2356,(R u121 Z2936 121)⟩,⟨⟨Z903,Z3973,Z903,Z903⟩,Z1845,Z2486,(R Z3260 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3319,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z970,(R Z3996 u60 60),Z970,Z970⟩,(R u37 (R Z1888 u5 5) 37),Z2562⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3540,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1189,Z4105,Z1189,Z1189⟩,(R u121 Z2093 121),Z2695⟩,⟨⟨(R Z569 u28 28),Z3758,(R Z569 u28 28),(R Z569 u28 28)⟩,Z1476,Z2255,Z2855⟩,⟨⟨Z768,Z3910,Z768,Z768⟩,(R u101 (R u65 Z1703 65) 101),Z2380,(R u121 Z3039 121)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3373,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1046 u5 5) u22 22),(R (R Z4014 u22 22) u60 60),(R (R Z1046 u5 5) u22 22),(R (R Z1046 u5 5) u22 22)⟩,(R u37 Z1913 37),Z2615⟩,⟨⟨(R u71 Z368 71),Z3615,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1233,Z4130,Z1233,Z1233⟩,Z2140,(R u101 Z2745 101)⟩,⟨⟨Z632,Z3789,Z632,Z632⟩,(R u90 Z1533 90),(R u37 Z2290 37),Z2891⟩,⟨⟨Z810,(R Z3933 u60 60),Z810,Z810⟩,Z1753,Z2415,Z3158⟩⟩,⟨⟨⟨Z158,Z3427,Z158,Z158⟩,⟨Z1112,(R (R Z4047 u27 27) u60 60),Z1112,Z1112⟩,(R u101 (R u71 Z1997 71) 101),Z2643⟩,⟨⟨Z444,Z3660,Z444,Z444⟩,⟨(R u92 (R u90 Z1316 90) 92),Z4147,(R u92 (R u90 Z1316 90) 92),(R u92 (R u90 Z1316 90) 92)⟩,Z2183,Z2788⟩,⟨⟨Z678,Z3832,Z678,Z678⟩,Z1563,Z2339,(R u57 Z2918 57)⟩,⟨⟨Z859,Z3959,Z859,Z859⟩,Z1814,Z2463,Z3230⟩⟩,⟨⟨⟨Z293,Z3477,Z293,Z293⟩,⟨(R u7 Z1145 7),Z4080,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2035,Z2675⟩,⟨⟨Z494,Z3715,Z494,Z494⟩,⟨(R u92 Z1429 92),(R Z4165 u60 60),(R u92 Z1429 92),(R u92 Z1429 92)⟩,Z2223,Z2808⟩,⟨⟨(R u7 Z725 7),Z3880,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1606,Z2362,(R u121 Z2944 121)⟩,⟨⟨(R u90 Z908 90),(R Z3977 u60 60),(R u90 Z908 90),(R u90 Z908 90)⟩,Z1850,(R u57 Z2493 57),Z3292⟩⟩⟩,⟨⟨⟨⟨Z35,Z3325,Z35,Z35⟩,⟨Z982,(R Z4001 u22 22),Z982,Z982⟩,(R u101 Z1898 101),Z2566⟩,⟨⟨(R u7 Z338 7),Z3557,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1202,Z4109,Z1202,Z1202⟩,(R u121 Z2106 121),Z2699⟩,⟨⟨Z573,Z3762,Z573,Z573⟩,(R Z1497 u125 125),Z2261,Z2860⟩,⟨⟨Z772,Z3916,Z772,Z772⟩,Z1724,Z2385,(R u92 Z3096 92)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3385,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1056,(R Z4035 u27 27),Z1056,Z1056⟩,(R u101 Z1934 101),Z2619⟩,⟨⟨Z387,Z3619,Z387,Z387⟩,⟨(R u57 Z1254 57),Z4135,(R u57 Z1254 57),(R u57 Z1254 57)⟩,Z2145,Z2755⟩,⟨⟨(R Z646 u69 69),Z3809,(R Z646 u69 69),(R Z646 u69 69)⟩,(R u90 Z1539 90),(R u101 Z2307 101),Z2899⟩,⟨⟨(R u1 Z819 1),Z3940,(R u1 Z819 1),(R u1 Z819 1)⟩,Z1757,Z2427,(R Z3181 u64 64)⟩⟩,⟨⟨⟨Z164,Z3436,Z164,Z164⟩,⟨Z1124,Z4057,Z1124,Z1124⟩,Z2022,Z2647⟩,⟨⟨(R Z465 u26 26),Z3666,(R Z465 u26 26),(R Z465 u26 26)⟩,⟨(R u92 (R u90 Z1328 90) 92),Z4151,(R u92 (R u90 Z1328 90) 92),(R u92 (R u90 Z1328 90) 92)⟩,Z2191,Z2793⟩,⟨⟨Z699,Z3840,Z699,Z699⟩,Z1581,Z2343,(R u57 Z2922 57)⟩,⟨⟨(R (R Z889 u22 22) u26 26),Z3964,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,Z1822,Z2478,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3505,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1151,Z4087,Z1151,Z1151⟩,Z2054,Z2679⟩,⟨⟨Z531,Z3721,Z531,Z531⟩,(R u92 Z1445 92),Z2228,Z2815⟩,⟨⟨(R u71 Z740 71),Z3884,(R u71 Z740 71),(R u71 Z740 71)⟩,(R (R Z1628 u28 28) u64 64),Z2368,(R u57 Z2954 57)⟩,⟨⟨Z917,(R Z3982 u27 27),Z917,Z917⟩,Z1866,(R u57 Z2506 57),Z3298⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3307,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z943 u27 27),Z3989,(R Z943 u27 27),(R Z943 u27 27)⟩,(R u37 Z1873 37),(R u121 Z2529 121)⟩,⟨⟨(R u7 Z314 7),Z3512,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1169 71),Z4094,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2060,Z2685⟩,⟨⟨Z544,Z3746,Z544,Z544⟩,Z1451,Z2238,Z2830⟩,⟨⟨(R u71 Z749 71),Z3898,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1659,Z2373,(R u121 Z3026 121)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3335,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z995 u28 28),(R Z4007 u22 22),(R Z995 u28 28),(R Z995 u28 28)⟩,(R u37 Z1906 37),(R Z2588 u122 122)⟩,⟨⟨(R u7 Z344 7),Z3604,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1217,Z4115,Z1217,Z1217⟩,Z2126,(R u37 Z2716 37)⟩,⟨⟨Z605,Z3778,Z605,Z605⟩,Z1504,Z2271,(R Z2881 u64 64)⟩,⟨⟨Z777,Z3923,Z777,Z777⟩,Z1732,Z2401,(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3397,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1072 u69 69),(R Z4040 u27 27),(R Z1072 u69 69),(R Z1072 u69 69)⟩,(R u101 Z1940 101),Z2626⟩,⟨⟨(R u65 Z415 65),Z3645,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z4140,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,Z2161,Z2770⟩,⟨⟨Z657,Z3825,Z657,Z657⟩,Z1546,(R Z2325 u125 125),Z2909⟩,⟨⟨Z833,Z3951,Z833,Z833⟩,Z1765,Z2437,Z3200⟩⟩,⟨⟨⟨Z258,Z3446,Z258,Z258⟩,⟨Z1129,Z4069,Z1129,Z1129⟩,Z2028,Z2654⟩,⟨⟨(R u90 Z482 90),Z3692,(R u90 Z482 90),(R u90 Z482 90)⟩,⟨Z1379,Z4157,Z1379,Z1379⟩,Z2201,Z2798⟩,⟨⟨(R u7 Z710 7),Z3873,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1592,Z2348,(R u57 Z2927 57)⟩,⟨⟨(R u90 Z899 90),Z3970,(R u90 Z899 90),(R u90 Z899 90)⟩,Z1842,Z2483,Z3257⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3315,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z964,Z3993,Z964,Z964⟩,(R u37 Z1879 37),Z2553⟩,⟨⟨(R u71 Z320 71),Z3521,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1175 71),(R Z4098 u60 60),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u57 Z2074 57),Z2690⟩,⟨⟨Z557,Z3755,Z557,Z557⟩,Z1471,Z2251,Z2839⟩,⟨⟨Z761,(R Z3905 u27 27),Z761,Z761⟩,(R u37 (R u1 Z1678 1) 37),Z2377,(R u121 Z3036 121)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3353,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1034,(R Z4011 u22 22),Z1034,Z1034⟩,(R u37 Z1910 37),(R Z2593 u122 122)⟩,⟨⟨(R u71 Z365 71),Z3611,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1224,Z4125,Z1224,Z1224⟩,Z2136,(R u101 Z2736 101)⟩,⟨⟨(R Z625 u5 5),Z3784,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1528,Z2275,Z2886⟩,⟨⟨Z805,Z3928,Z805,Z805⟩,Z1750,Z2409,(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3413,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1106,(R Z4044 u27 27),Z1106,Z1106⟩,(R u37 (R u7 Z1973 7) 37),Z2639⟩,⟨⟨Z436,Z3654,Z436,Z436⟩,⟨(R u121 Z1279 121),(R Z4144 u60 60),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R Z2168 u122 122),Z2783⟩,⟨⟨Z674,Z3829,Z674,Z674⟩,Z1556,Z2333,(R u57 Z2915 57)⟩,⟨⟨(R u65 Z849 65),Z3956,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1791,(R Z2459 u64 64),(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨Z288,Z3454,Z288,Z288⟩,⟨(R u7 Z1139 7),Z4075,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2032,Z2663⟩,⟨⟨(R u90 Z486 90),Z3710,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u92 (R u90 Z1422 90) 92),(R Z4162 u60 60),(R u92 (R u90 Z1422 90) 92),(R u92 (R u90 Z1422 90) 92)⟩,Z2220,Z2804⟩,⟨⟨(R u7 Z720 7),Z3877,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1598,Z2358,(R u121 Z2937 121)⟩,⟨⟨(R u90 Z904 90),Z3974,(R u90 Z904 90),(R u90 Z904 90)⟩,Z1846,Z2487,(R Z3261 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3321,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z971,Z3997,Z971,Z971⟩,(R u101 Z1890 101),Z2563⟩,⟨⟨Z334,Z3545,Z334,Z334⟩,⟨Z1191,Z4106,Z1191,Z1191⟩,(R u121 Z2096 121),Z2696⟩,⟨⟨(R Z570 u28 28),Z3759,(R Z570 u28 28),(R Z570 u28 28)⟩,Z1487,Z2256,Z2856⟩,⟨⟨Z769,Z3913,Z769,Z769⟩,(R u101 (R u65 Z1704 65) 101),Z2381,(R u121 Z3040 121)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3375,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1050,(R Z4015 u22 22),Z1050,Z1050⟩,(R u37 Z1915 37),Z2616⟩,⟨⟨(R u71 Z369 71),Z3616,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1234,Z4132,Z1234,Z1234⟩,Z2141,(R Z2748 u125 125)⟩,⟨⟨Z635,Z3791,Z635,Z635⟩,Z1534,(R u37 Z2291 37),Z2892⟩,⟨⟨Z811,(R Z3934 u60 60),Z811,Z811⟩,Z1754,Z2418,Z3178⟩⟩,⟨⟨⟨Z159,Z3432,Z159,Z159⟩,⟨Z1116,(R Z4048 u27 27),Z1116,Z1116⟩,(R u101 (R u71 Z1999 71) 101),Z2644⟩,⟨⟨Z451,Z3661,Z451,Z451⟩,⟨(R u92 (R u90 Z1317 90) 92),Z4148,(R u92 (R u90 Z1317 90) 92),(R u92 (R u90 Z1317 90) 92)⟩,Z2185,Z2790⟩,⟨⟨Z679,Z3833,Z679,Z679⟩,Z1568,Z2340,(R u57 Z2919 57)⟩,⟨⟨Z864,Z3960,Z864,Z864⟩,Z1817,Z2464,Z3231⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3495,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u7 Z1146 7),Z4083,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2048,Z2676⟩,⟨⟨Z497,Z3716,Z497,Z497⟩,⟨(R u92 (R u90 Z1433 90) 92),(R Z4166 u60 60),(R u92 (R u90 Z1433 90) 92),(R u92 (R u90 Z1433 90) 92)⟩,Z2224,Z2810⟩,⟨⟨(R u71 Z733 71),Z3881,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1608,Z2365,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨Z909,Z3978,Z909,Z909⟩,Z1852,(R u57 Z2497 57),Z3293⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3327,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z989,(R Z4003 u22 22),Z989,Z989⟩,(R u101 Z1899 101),Z2567⟩,⟨⟨(R u7 Z339 7),Z3589,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1205 u22 22),Z4110,(R Z1205 u22 22),(R Z1205 u22 22)⟩,(R u121 Z2109 121),Z2700⟩,⟨⟨Z583,Z3763,Z583,Z583⟩,(R Z1498 u125 125),Z2263,Z2862⟩,⟨⟨Z773,Z3919,Z773,Z773⟩,Z1726,Z2388,(R u92 Z3097 92)⟩⟩,⟨⟨⟨Z87,Z3386,Z87,Z87⟩,⟨Z1058,(R Z4036 u27 27),Z1058,Z1058⟩,(R u101 Z1936 101),Z2620⟩,⟨⟨(R u1 Z389 1),Z3620,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1256 u26 26) u27 27),Z4136,(R (R Z1256 u26 26) u27 27),(R (R Z1256 u26 26) u27 27)⟩,Z2150,Z2758⟩,⟨⟨(R Z647 u69 69),Z3816,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1541,(R u101 Z2311 101),Z2903⟩,⟨⟨(R u1 Z823 1),(R Z3943 u27 27),(R u1 Z823 1),(R u1 Z823 1)⟩,Z1758,Z2430,(R Z3182 u64 64)⟩⟩,⟨⟨⟨Z180,Z3437,Z180,Z180⟩,⟨Z1125,Z4061,Z1125,Z1125⟩,Z2023,Z2648⟩,⟨⟨(R u90 Z472 90),Z3668,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R (R u90 Z1339 90) u122 122),Z4153,(R (R u90 Z1339 90) u122 122),(R (R u90 Z1339 90) u122 122)⟩,Z2193,Z2794⟩,⟨⟨Z701,Z3854,Z701,Z701⟩,Z1582,Z2344,(R u57 Z2923 57)⟩,⟨⟨Z891,Z3966,Z891,Z891⟩,Z1824,Z2479,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3506,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1161 71),Z4088,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2055,Z2681⟩,⟨⟨Z535,Z3722,Z535,Z535⟩,Z1447,Z2230,Z2817⟩,⟨⟨(R u71 Z742 71),Z3885,(R u71 Z742 71),(R u71 Z742 71)⟩,(R (R Z1629 u28 28) u64 64),Z2369,Z2999⟩,⟨⟨Z918,Z3983,Z918,Z918⟩,Z1867,(R u121 Z2516 121),Z3301⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478430 ok2478430)
