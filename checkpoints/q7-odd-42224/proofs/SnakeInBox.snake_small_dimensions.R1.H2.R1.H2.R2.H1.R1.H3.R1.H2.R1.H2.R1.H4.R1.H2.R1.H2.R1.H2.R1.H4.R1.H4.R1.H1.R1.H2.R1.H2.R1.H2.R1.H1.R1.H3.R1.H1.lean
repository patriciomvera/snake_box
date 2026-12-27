import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s2267080 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3490121) (lf 286725) (lf 286725)) (lf 2886000675) (lf 12819341473) (lf 108203214782563847118798886)) (node (node (lf 9887797112474236461060) (lf 3359091) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 89464347826477860678565896) (lf 1053962173398220994) (lf 62129856929895)) (node (node (lf 810731505810817156) (lf 16644472884) (lf 810731505810817156) (lf 810731505810817156)) (lf 12819226795) (lf 119311441649815) (lf 7986798679)) (node (lf 51129237069837) (lf 12282282134) (lf 69825498701915) (lf 3277079))) (node (node (node (lf 2483200005) (lf 3490133) (lf 2483200005) (lf 2483200005)) (lf 2751766533) (lf 5167980613) (lf 7047274537)) (node (node (lf 1433745) (lf 3539327) (lf 1433745) (lf 1433745)) (lf 58827831877675) (lf 647239) (lf 140203773485287)) (node (node (lf 100615582834835) (lf 15033172035) (lf 100615582834835) (lf 100615582834835)) (lf 11879702701) (lf 6510288921) (lf 69827243663455)) (node (lf 8117414157133615890572) (lf 104466222637210) (lf 140202699612319) (lf 3359011))) (node (node (node (lf 1122439) (lf 3375457) (lf 1122439) (lf 1122439)) (lf 56627600613411) (lf 7896134315035445444742) (lf 132506789159081)) (node (node (lf 11879587985) (lf 17046757502) (lf 11879587985) (lf 11879587985)) (lf 1417261) (lf 114912724066449) (lf 111225898279995991998988336)) (node (node (lf 84628054252196339615170568) (lf 15436734566) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 3691421747) (lf 1117015867454570648) (lf 211114890494048)) (node (lf 10671579287) (lf 12685058221) (lf 106389051217826615441096736) (lf 3522861))) (node (node (node (lf 92918464454789) (lf 3539303) (lf 92918464454789) (lf 92918464454789)) (lf 127005875364007) (lf 119310502109321) (lf 62129722712109)) (node (node (lf 1946329107) (lf 131951865233436) (lf 1946329107) (lf 1946329107)) (lf 8707709976289488486540) (lf 5973368901) (lf 974931)) (node (node (lf 50031738724379) (lf 139653412798566) (lf 50031738724379) (lf 50031738724379)) (lf 11363464594523139899412) (lf 6241869853) (lf 3178761)) (node (lf 10805829789) (lf 12819325111) (lf 876643) (lf 3391803)))) (node (node (node (node (lf 1335429) (lf 3244363) (lf 1335429) (lf 1335429)) (lf 11476983971) (lf 12752224432) (lf 131407277777063)) (node (node (lf 95117487743109) (lf 3539315) (lf 95117487743109) (lf 95117487743109)) (lf 97318121824393) (lf 5167947789) (lf 69826572574767)) (node (node (lf 17044108140563) (lf 109963377180726) (lf 17044108140563) (lf 17044108140563)) (lf 16040583343) (lf 122060287959190) (lf 16712007896)) (node (lf 85837127663780156267462668) (lf 31339772813337) (lf 69825364451415) (lf 3473689))) (node (node (node (lf 10000343173) (lf 3424599) (lf 10000343173) (lf 10000343173)) (lf 95119098552483) (lf 630853) (lf 7584161865)) (node (node (lf 1140957193) (lf 10200743943) (lf 1140957193) (lf 1140957193)) (lf 96218878664867) (lf 1695943) (lf 9372022478413690945710)) (node (node (lf 118209782161559) (lf 2031683) (lf 118209782161559) (lf 118209782161559)) (lf 16174686383) (lf 123709622509769) (lf 115457138711704186634747966)) (node (lf 4228128799) (lf 1548349) (lf 9371954918370892693662) (lf 3309863))) (node (node (node (lf 1122313) (lf 3514795) (lf 1122313) (lf 1122313)) (lf 30239724199971) (lf 40136939708425) (lf 1117020816129196200)) (node (node (lf 1204243) (lf 109961363914776) (lf 1204243) (lf 1204243)) (lf 90671650296583557193433100) (lf 132506252353737) (lf 132507192107185)) (node (node (lf 88520954929289) (lf 2064591) (lf 88520954929289) (lf 88520954929289)) (lf 3959873587) (lf 6376104027) (lf 3227907)) (node (lf 14966579351) (lf 16980091053) (lf 106390194929469984315408416) (lf 3391797))) (node (node (node (lf 110512261111941) (lf 3309933) (lf 110512261111941) (lf 110512261111941)) (lf 1384489) (lf 7969930299079227113608) (lf 62129722466349)) (node (node (lf 1946361877) (lf 98967321215016) (lf 1946361877) (lf 1946361877)) (lf 4228259887) (lf 6241689621) (lf 1007667)) (node (node (lf 10404368998033204142098) (lf 17047683198) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1499191) (lf 6241755165) (lf 3178765)) (node (lf 15100813471) (lf 12819292335) (lf 7047241797) (lf 3326269)))) (node (node (node (node (lf 1335443) (lf 3178833) (lf 1335443) (lf 1335443)) (lf 29139809902627) (lf 12617908384) (lf 130857454854310)) (node (node (lf 774704907479523460) (lf 3219847) (lf 774704907479523460) (lf 774704907479523460)) (lf 8560081976655523119240) (lf 14027432077) (lf 110621361578709332567638062)) (node (node (lf 47832447000599) (lf 16644489270) (lf 47832447000599) (lf 47832447000599)) (lf 62125695688745) (lf 1777753) (lf 8255266875)) (node (lf 121506840682637) (lf 34638576050203) (lf 123710025195735) (lf 3244315))) (node (node (node (lf 11074117765) (lf 3342681) (lf 11074117765) (lf 11074117765)) (lf 95119098552453) (lf 112163609419970) (lf 136905372803303)) (node (node (lf 5436088337) (lf 14362402902) (lf 5436088337) (lf 5436088337)) (lf 129204227498147) (lf 62128917192781) (lf 62129856913489)) (node (node (lf 6715326495144419672198) (lf 17047249022) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 11879686289) (lf 119311441666201) (lf 115457101795695841518534718)) (node (lf 4228112407) (lf 33538661785629) (lf 53332690051105) (lf 3457321))) (node (node (node (lf 40134925950981) (lf 3457381) (lf 40134925950981) (lf 40134925950981)) (lf 88859811084653856798556166) (lf 99135754527527676485877768) (lf 7449960547)) (node (node (lf 10134659219) (lf 16644243480) (lf 10134659219) (lf 10134659219)) (lf 90673421238059478307602444) (lf 8855446076609906966728) (lf 132506789224625)) (node (node (lf 720660063086346376) (lf 16913186902) (lf 720660063086346376) (lf 720660063086346376)) (lf 1482805) (lf 104576584825608357357961242) (lf 3326211)) (node (lf 53328528793629) (lf 34638576148527) (lf 123709890961617) (lf 3522869))) (node (node (node (lf 110512261243017) (lf 3309935) (lf 110512261243017) (lf 110512261243017)) (lf 57727649128487) (lf 8560262142083443753096) (lf 132507057873069)) (node (node (lf 1946329093) (lf 126455112319016) (lf 1946329093) (lf 1946329093)) (lf 4228243495) (lf 1531274456344330260) (lf 13651140118577370775602)) (node (lf 102814874558611) (lf 93696104730989123407855638) (lf 139103322218701) (lf 3211535)) (node (lf 123705863938193) (lf 17114325151) (lf 1603340847951921188) (lf 3211591)))) (node (node (node (node (lf 872488965) (lf 3375445) (lf 872488965) (lf 872488965)) (lf 24741763391493) (lf 811075) (lf 130857387475110)) (node (node (lf 253969) (lf 3408255) (lf 253969) (lf 253969)) (lf 1400875) (lf 14832738445) (lf 132507192090799)) (node (node (lf 84022336846697872777953286) (lf 16912957498) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 62125695639569) (lf 53332287348809) (lf 16980353213)) (node (lf 6936696433977169445004) (lf 94905178115550791936065562) (lf 123710025162911) (lf 3522845))) (node (node (node (lf 73735) (lf 3211615) (lf 73735) (lf 73735)) (lf 810742502000967812) (lf 98530627489893313900199942) (lf 136904835915945)) (node (node (lf 14026940557) (lf 2031623) (lf 14026940557) (lf 14026940557)) (lf 837765199746654370) (lf 101553310987325458780586000) (lf 70926083956785)) (node (node (lf 31338296188949) (lf 16644636744) (lf 31338296188949) (lf 31338296188949)) (lf 16174686377) (lf 136904298930329) (lf 17114579134)) (node (lf 10805829787) (lf 16980091067) (lf 70925010313249) (lf 3244331))) (node (node (node (lf 40134926082057) (lf 3408231) (lf 40134926082057) (lf 40134926082057)) (lf 100617059377319) (lf 114912455614601) (lf 16040943787)) (node (node (lf 1220629) (lf 109961632350236) (lf 1220629) (lf 1220629)) (lf 130303739076749) (lf 745555) (lf 1085498367650955440)) (node (node (lf 972865490711117960) (lf 139653010145376) (lf 972865490711117960) (lf 972865490711117960)) (lf 93089501971846011145191444) (lf 122060556427418) (lf 3482023)) (node (lf 53328528777233) (lf 69823216705567) (lf 1013431976714698912) (lf 3473719))) (node (node (node (lf 1155085) (lf 3441009) (lf 1155085) (lf 1155085)) (lf 57727649128457) (lf 1925325) (lf 139104127393965)) (node (node (lf 99516071190675) (lf 16644407340) (lf 99516071190675) (lf 99516071190675)) (lf 11879702695) (lf 103367511432038939215151126) (lf 16913465524)) (node (lf 981871590655615122) (lf 105015642742935) (lf 1135030266232520908) (lf 3326223)) (node (lf 15100813465) (lf 140200551833775) (lf 1603340847951675428) (lf 3375433))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3539273) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 87650737709102135901454371) (lf 12819243169) (lf 108203214755541699262988326)) (node (node (lf 9887797121270329483268) (lf 3391859) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 97318121824421) (lf 1679437) (lf 69826572574827)) (node (node (lf 810733704834072708) (lf 16912908340) (lf 810733704834072708) (lf 810733704834072708)) (lf 16040452267) (lf 122609976533143) (lf 7986798647)) (node (lf 51129505521677) (lf 104465886920854) (lf 69825498701911) (lf 3326231))) (node (node (node (lf 4630814725) (lf 3539285) (lf 4630814725) (lf 4630814725)) (lf 3557138469) (lf 5167980613) (lf 62129454243913)) (node (node (lf 1433759) (lf 3211649) (lf 1433759) (lf 1433759)) (lf 10994520702001000833058) (lf 778319) (lf 140203773452463)) (node (node (lf 118207768879251) (lf 15435874371) (lf 118207768879251) (lf 118207768879251)) (lf 132503030849709) (lf 5973286937) (lf 69827243663423)) (node (lf 1302559) (lf 855787295844155546) (lf 140202699579551) (lf 3457315))) (node (node (node (lf 1237127) (lf 3408225) (lf 1237127) (lf 1237127)) (lf 30239724216359) (lf 8486430125394151096454) (lf 136904835670185)) (node (node (lf 14027071633) (lf 92369177608216) (lf 14027071633) (lf 14027071633)) (lf 59926672416811) (lf 132506252353741) (lf 111225898279995991730552880)) (node (node (lf 84628054252200188107210760) (lf 2031695) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 3959857203) (lf 1117012018962432152) (lf 3162371)) (node (lf 12819095707) (lf 12685058205) (lf 106390194929471084095537184) (lf 3178801))) (node (node (node (lf 110510650499205) (lf 3359083) (lf 110510650499205) (lf 110510650499205)) (lf 6715398561535624495238) (lf 128107668971721) (lf 7315742765)) (node (node (lf 3556941843) (lf 16644276252) (lf 3556941843) (lf 3556941843)) (lf 8707709976289488437388) (lf 6241804357) (lf 974899)) (node (node (lf 32437673615379) (lf 16644964464) (lf 32437673615379) (lf 32437673615379)) (lf 11363464596172608667668) (lf 6510321741) (lf 3211529)) (node (lf 123705863954589) (lf 12819325103) (lf 811043) (lf 3440955)))) (node (node (node (node (lf 1597573) (lf 3260747) (lf 1597573) (lf 1597573)) (lf 93469629776035) (lf 12752224416) (lf 128108608413863)) (node (node (lf 95118293082253) (lf 3252619) (lf 95118293082253) (lf 95118293082253)) (lf 128104984289447) (lf 14027432133) (lf 69826438324327)) (node (node (lf 30238247673875) (lf 117659958689846) (lf 30238247673875) (lf 30238247673875)) (lf 8781505959783715651750) (lf 118761685827734) (lf 8523833451)) (node (lf 85837127663781805736230924) (lf 31339772715033) (lf 69825364418591) (lf 3490073))) (node (node (node (lf 11074084997) (lf 3473751) (lf 11074084997) (lf 11074084997)) (lf 99517145063587) (lf 5167947781) (lf 7584161833)) (node (node (lf 2214731785) (lf 10470088732) (lf 2214731785) (lf 2214731785)) (lf 102816082665643) (lf 1827023) (lf 1974385)) (node (node (lf 100615985488019) (lf 2031811) (lf 100615985488019) (lf 100615985488019)) (lf 11879686313) (lf 136904298930391) (lf 115457138711704186634616894)) (node (lf 6375612447) (lf 33539064504365) (lf 9371950412022486253726) (lf 3326247))) (node (node (node (lf 22541129293829) (lf 3375461) (lf 22541129293829) (lf 22541129293829)) (lf 56628540137507) (lf 44535120453641) (lf 1117024664621220008)) (node (node (lf 1543675923) (lf 117657945423896) (lf 1543675923) (lf 1543675923)) (lf 90673421238059478307651620) (lf 123709085524113) (lf 132507192074417)) (node (node (lf 119307817394327) (lf 126458199326806) (lf 119307817394327) (lf 119307817394327)) (lf 3691405331) (lf 6241869907) (lf 3252619)) (node (lf 14966841503) (lf 16980091037) (lf 123710025212121) (lf 3424565))) (node (node (node (lf 92919001391241) (lf 3211631) (lf 92919001391241) (lf 92919001391241)) (lf 22542605918217) (lf 8560226109437932765320) (lf 7315497005)) (node (node (lf 1677893637) (lf 100066832859176) (lf 1677893637) (lf 1677893637)) (lf 7449485359) (lf 1531274456747098180) (lf 811091)) (node (node (lf 10404369013426501148690) (lf 17047715966) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 34638307581975) (lf 139103322218715) (lf 3195149)) (node (lf 88521223381137) (lf 12819292319) (lf 7046996005) (lf 3277119)))) (node (node (node (node (lf 1597587) (lf 3244369) (lf 1597587) (lf 1597587)) (lf 2751766563) (lf 565315) (lf 1071984270166769830)) (node (node (lf 918820095555379332) (lf 3416479) (lf 918820095555379332) (lf 918820095555379332)) (lf 1044928033423917192) (lf 14832738501) (lf 110621361574202983892762670)) (node (node (lf 30238650327059) (lf 16912924726) (lf 30238650327059) (lf 30238650327059)) (lf 26941055115281) (lf 6510288983) (lf 8255135803)) (node (lf 103914386137229) (lf 94902964506261946789871642) (lf 140202833862875) (lf 3277083))) (node (node (node (lf 11074183301) (lf 3359067) (lf 11074183301) (lf 11074183301)) (lf 99517145063557) (lf 112163408068740) (lf 132506789404873)) (node (node (lf 9731940489) (lf 15436144742) (lf 9731940489) (lf 9731940489)) (lf 129205167038635) (lf 62128917192777) (lf 62129856913457)) (node (node (lf 7895918115861830975622) (lf 117661166649416) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 16174686381) (lf 136903762043033) (lf 140203773386943)) (node (lf 6375596055) (lf 1423171021246398492) (lf 53332689952801) (lf 3506473))) (node (node (node (lf 22541666230281) (lf 3506533) (lf 22541666230281) (lf 22541666230281)) (lf 88859811120685952352403462) (lf 99135754527527676485861384) (lf 109412288176133265261609002)) (node (node (lf 10403094675) (lf 16912678936) (lf 10403094675) (lf 10403094675)) (lf 130304812884139) (lf 8265082710607389065360) (lf 1085498367919587536)) (node (node (lf 972865490711134356) (lf 139652339056726) (lf 972865490711134356) (lf 972865490711134356)) (lf 33538930286629) (lf 14967087323) (lf 3350935)) (node (lf 53328528793625) (lf 34638576148511) (lf 123709622460577) (lf 3359031))) (node (node (node (lf 6198790635083801870468) (lf 3342703) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 57728185999399) (lf 12175328519692063703106) (lf 139104127639725)) (node (node (lf 3557007381) (lf 16644374568) (lf 3557007381) (lf 3557007381)) (lf 7449468967) (lf 1531274456746983444) (lf 2072825)) (node (lf 120409073885339) (lf 93696104703966975552176150) (lf 123709890863261) (lf 3244303)) (node (lf 15100813469) (lf 105015911309487) (lf 13134568226422138634276) (lf 3227975)))) (node (node (node (node (lf 1409359877) (lf 3391829) (lf 1409359877) (lf 1409359877)) (lf 3020234789) (lf 1614019) (lf 1908841)) (node (node (lf 385041) (lf 3441023) (lf 385041) (lf 385041)) (lf 32438747504683) (lf 15906480269) (lf 140203907735783)) (node (node (lf 84023517438318590189256710) (lf 13422362691) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 11215841098488869093392) (lf 53332287348761) (lf 139104060407996)) (node (lf 8117288054694580748428) (lf 94905178124557991190806554) (lf 140202833862815) (lf 3440927))) (node (node (node (lf 188423) (lf 3277151) (lf 188423) (lf 188423)) (lf 810742502202318980) (lf 98531217785703672605851654) (lf 128108608430249)) (node (node (lf 10805715081) (lf 2031751) (lf 10805715081) (lf 10805715081)) (lf 1053937981860438178) (lf 101553901283135817486237712) (lf 111225898279995991999184976)) (node (node (lf 84626873552489231146975240) (lf 16913072200) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 132503030800529) (lf 136903761928345) (lf 140203706269886)) (node (lf 10805829783) (lf 103916399599773) (lf 70925010280529) (lf 3309867))) (node (node (node (lf 79790579942186610048679940) (lf 3424615) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 127005338443943) (lf 128107668906183) (lf 130857723322538)) (node (node (lf 29138736029715) (lf 13892812828) (lf 29138736029715) (lf 29138736029715)) (lf 6936768500368374268044) (lf 679955) (lf 1085497268139327664)) (node (node (lf 1269787) (lf 131956831289446) (lf 1269787) (lf 1269787)) (lf 11363464596172608782372) (lf 1810525) (lf 3514795)) (node (lf 53328528744465) (lf 69823216672815) (lf 1013431976446263456) (lf 3506487))) (node (node (node (lf 24740957921293) (lf 3457393) (lf 24740957921293) (lf 24740957921293)) (lf 89464347826477860678582308) (lf 1794243) (lf 1080994218401956012)) (node (node (lf 86321931657349) (lf 16912842796) (lf 86321931657349) (lf 86321931657349)) (lf 12819243183) (lf 103367511405016791359471638) (lf 8523800679)) (node (lf 981886983952621714) (lf 104465886920854) (lf 1008927827197264028) (lf 3358995)) (node (lf 15100813457) (lf 140200551833759) (lf 1892455) (lf 3408201))))) (node (node (node (node (node (lf 1106053) (lf 3162443) (lf 1106053) (lf 1106053)) (lf 11208532131) (lf 12685025441) (lf 108203214782563847118569510)) (node (node (lf 9887797121271134814221) (lf 3424627) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 92919941079177) (lf 6241755205) (lf 69826572574823)) (node (node (lf 810733705035423876) (lf 139650057355316) (lf 810733705035423876) (lf 810733705035423876)) (lf 12819226791) (lf 122060287959238) (lf 7986667575)) (node (lf 85837127537679366701088780) (lf 104465886920854) (lf 53332690001951) (lf 3375385))) (node (node (node (lf 78582687194285503361908741) (lf 3359063) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 3020201989) (lf 598085) (lf 62129454243881)) (node (node (lf 927837191354318982) (lf 3244417) (lf 927837191354318982) (lf 927837191354318982)) (lf 10994736874783114616866) (lf 909391) (lf 8855513644349823500462)) (node (node (lf 100615985504407) (lf 16107044931) (lf 100615985504407) (lf 100615985504407)) (lf 11879702697) (lf 53332287234073) (lf 69826438225983)) (node (lf 2214846491) (lf 103366643761306) (lf 8265145767599913156766) (lf 3211559))) (node (node (node (lf 1368199) (lf 3440993) (lf 1368199) (lf 1368199)) (lf 56628003282983) (lf 8486466157489704943750) (lf 1117024664621465800)) (node (node (lf 14027202705) (lf 100065759117336) (lf 14027202705) (lf 14027202705)) (lf 59926403964941) (lf 123709085556881) (lf 111225898279994892218925104)) (node (node (lf 84628054252200188107194376) (lf 2031823) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 3557187619) (lf 1117015867454455960) (lf 3187075)) (node (lf 14966579355) (lf 16980091061) (lf 106390194929471084095471648) (lf 3211569))) (node (node (node (lf 92919001325701) (lf 3441003) (lf 92919001325701) (lf 92919001325701)) (lf 8486285992611741450374) (lf 128107668906121) (lf 7584194637)) (node (node (lf 15944596496389) (lf 16912711708) (lf 15944596496389) (lf 15944596496389)) (lf 1433647) (lf 5570600981) (lf 1007715)) (node (node (lf 50029859659795) (lf 16913399920) (lf 50029859659795) (lf 50029859659795)) (lf 12685058213) (lf 6510321693) (lf 3227913)) (node (lf 10805829785) (lf 12819325087) (lf 7181492323) (lf 3195197)))) (node (node (node (node (lf 1204359) (lf 3293515) (lf 1204359) (lf 1204359)) (lf 1351717) (lf 104466222547104) (lf 131407143297191)) (node (node (lf 95118293049477) (lf 3449251) (lf 95118293049477) (lf 95118293049477)) (lf 792726454291169416) (lf 14832771277) (lf 69826438291503)) (node (node (lf 47830433718291) (lf 126456051843126) (lf 47830433718291) (lf 47830433718291)) (lf 1450033) (lf 999917878962077846) (lf 8523833435)) (node (lf 121506840682651) (lf 31339638497305) (lf 105784551419033653416149022) (lf 3522841))) (node (node (node (lf 13221568645) (lf 3490135) (lf 13221568645) (lf 13221568645)) (lf 99517413499043) (lf 565253) (lf 7047028777)) (node (node (lf 3288473609) (lf 12214255623) (lf 3288473609) (lf 3288473609)) (lf 129204361732267) (lf 1958095) (lf 62129856946257)) (node (node (lf 118209782145171) (lf 2064451) (lf 118209782145171) (lf 118209782145171)) (lf 97318390276241) (lf 123709622509721) (lf 115457138711704186097745982)) (node (lf 2080595991) (lf 33539064504349) (lf 1843297) (lf 3375401))) (node (node (node (lf 22541666164741) (lf 3391845) (lf 22541666164741) (lf 22541666164741)) (lf 56628540203047) (lf 99135754527527676485877828) (lf 1925227)) (node (node (lf 1812127763) (lf 126454038577176) (lf 1812127763) (lf 1812127763)) (lf 90673421184014633310388236) (lf 132505178546321) (lf 132507191877809)) (node (node (lf 119307280507017) (lf 131955757547606) (lf 119307280507017) (lf 119307280507017)) (lf 3959840803) (lf 6376087579) (lf 3285391)) (node (lf 1318945) (lf 9298010295745849426076) (lf 123710025212065) (lf 3473717))) (node (node (node (lf 110511187435657) (lf 3260783) (lf 110511187435657) (lf 110511187435657)) (lf 57727112241189) (lf 8560262138234951729288) (lf 13429734148749316948012)) (node (node (lf 3556974613) (lf 109962437656616) (lf 3556974613) (lf 3556974613)) (lf 3154468903) (lf 1531274456747098132) (lf 811059)) (node (lf 102815008792731) (lf 93694038668630720082395158) (lf 123709890977949) (lf 3244301)) (node (lf 10805813401) (lf 17114325175) (lf 7315431461) (lf 3350935)))) (node (node (node (node (lf 1597603) (lf 3293521) (lf 1597603) (lf 1597603)) (lf 3557072931) (lf 581699) (lf 127558852591782)) (node (node (lf 918828891648401540) (lf 3359103) (lf 918828891648401540) (lf 918828891648401540)) (lf 1044931881915957384) (lf 15906480325) (lf 132507192090855)) (node (node (lf 47832446984211) (lf 139650191573046) (lf 47832446984211) (lf 47832446984211)) (lf 62125695672361) (lf 5973401673) (lf 16980484317)) (node (lf 121506572181645) (lf 94905178124558541550665770) (lf 123710025195679) (lf 3326235))) (node (node (node (lf 13221798021) (lf 3391835) (lf 13221798021) (lf 13221798021)) (lf 99517413499013) (lf 1630279) (lf 132506789404841)) (node (node (lf 10805715085) (lf 16107044871) (lf 10805715085) (lf 10805715085)) (lf 102816082649251) (lf 62127843385361) (lf 70926084186193)) (node (node (lf 7896026205551422750854) (lf 126457259802696) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 132503030833297) (lf 136904298930377) (lf 17114710238)) (node (lf 6375858207) (lf 12685107373) (lf 70925010329633) (lf 3522857))) (node (node (node (lf 40133852274697) (lf 3539301) (lf 40133852274697) (lf 40133852274697)) (lf 100616656707747) (lf 119311039013063) (lf 16040960235)) (node (node (lf 10403111059) (lf 139648178307096) (lf 10403111059) (lf 10403111059)) (lf 103915460010125) (lf 8855378520966094717072) (lf 1085498367919587504)) (node (node (lf 972861642219094152) (lf 16644833376) (lf 972861642219094152) (lf 972861642219094152)) (lf 33538930286613) (lf 14832853147) (lf 3449251)) (node (lf 18143888220177) (lf 69823216705591) (lf 1013431976714764496) (lf 3408183))) (node (node (node (lf 7379382255801213173892) (lf 3375473) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 57727112241161) (lf 1679555) (lf 139104396091597)) (node (node (lf 3556941829) (lf 16912810024) (lf 3556941829) (lf 3556941829)) (lf 7449600047) (lf 1761367) (lf 2039989)) (node (lf 102815008776339) (lf 93696104730989123407757334) (lf 139103322218653) (lf 3260687)) (node (lf 10805780625) (lf 140200551866551) (lf 1603338648525766692) (lf 3260743)))) (node (node (node (node (lf 2483101701) (lf 3424597) (lf 2483101701) (lf 2483101701)) (lf 29139809902597) (lf 1630403) (lf 7584161895)) (node (node (lf 9961593105864873607174) (lf 3473791) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 32438613270563) (lf 8707854109071898083468) (lf 132507192058031)) (node (node (lf 84023517546408279781031942) (lf 14362001475) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 11216124826914795126800) (lf 48934106505241) (lf 2089087)) (node (lf 8117414157133615939732) (lf 855787295844155546) (lf 140202699612375) (lf 3522847))) (node (node (node (lf 319495) (lf 3318163) (lf 319495) (lf 319495)) (lf 1368103) (lf 98531217821735768159698950) (lf 136905372803273)) (node (node (lf 11879456905) (lf 2064391) (lf 11879456905) (lf 11879456905)) (lf 1053944578930204834) (lf 123709085556937) (lf 111225898279995991999184944)) (node (node (lf 84628054144109948558278664) (lf 139651399532616) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 16174686353) (lf 1117015867454570696) (lf 70927023743073)) (node (lf 12819112095) (lf 139100906021037) (lf 53332287299617) (lf 3440941))) (node (node (node (lf 79791760533807327459983364) (lf 3457383) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 127005875314855) (lf 119310502125705) (lf 1941613)) (node (node (lf 1677893651) (lf 117658213859356) (lf 1677893651) (lf 1677893651)) (lf 8707709976289488486564) (lf 6107619411) (lf 1007735)) (node (node (lf 32437673631771) (lf 16644882534) (lf 32437673631771) (lf 32437673631771)) (lf 11363464596172608782356) (lf 6510321755) (lf 3522821)) (node (lf 10625473221738958618640) (lf 69823216672799) (lf 1013430876934635680) (lf 3522871))) (node (node (node (lf 24740957888517) (lf 3482023) (lf 24740957888517) (lf 24740957888517)) (lf 89464347790445215167578120) (lf 1925315) (lf 1135037413930401964)) (node (node (lf 99516071190661) (lf 100067638165556) (lf 99516071190661) (lf 99516071190661)) (lf 16040468655) (lf 122610110881991) (lf 8523800663)) (node (lf 1286173) (lf 12752183462) (lf 1135028616763637916) (lf 3490067)) (node (lf 8264866511433774596240) (lf 9371806279240076607646) (lf 61029808365639) (lf 3424585))))) (node (node (node (node (node (lf 1204357) (lf 3195211) (lf 1204357) (lf 1204357)) (lf 11476967587) (lf 104466222547104) (lf 131407277777095)) (node (node (lf 86321394720901) (lf 3506547) (lf 86321394720901) (lf 86321394720901)) (lf 128104447402149) (lf 7315497029) (lf 62129856897071)) (node (node (lf 1237015) (lf 102266795671606) (lf 1237015) (lf 1237015)) (lf 16040452263) (lf 999917878962077846) (lf 16712016089)) (node (lf 85837127663781805736280084) (lf 31339772813353) (lf 69825498701855) (lf 3408153))) (node (node (node (lf 9463472261) (lf 3408215) (lf 9463472261) (lf 9463472261)) (lf 3557072901) (lf 4899512325) (lf 57731273269289)) (node (node (lf 1187857) (lf 3277185) (lf 1187857) (lf 1187857)) (lf 10994736881380318601250) (lf 1712335) (lf 9372026984762365821102)) (node (node (lf 118208171548823) (lf 16107724912) (lf 118208171548823) (lf 118208171548823)) (lf 132503030849705) (lf 12691792317210438467608) (lf 115457138711704186634747998)) (node (lf 2214846487) (lf 104466155389082) (lf 9371954918371161129118) (lf 3227943))) (node (node (node (lf 1630343) (lf 3490145) (lf 1630343) (lf 1630343)) (lf 56628540153895) (lf 1646665) (lf 1080992019110232232)) (node (node (lf 7674638256168252833928) (lf 10201096216) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 59927477755949) (lf 132505178579089) (lf 132507192107217)) (node (node (lf 119307280507029) (lf 2064463) (lf 119307280507029) (lf 119307280507029)) (lf 3557187603) (lf 1794139) (lf 3195139)) (node (lf 12819095703) (lf 12684992669) (lf 106390194929471083827036192) (lf 3375413))) (node (node (node (lf 110511187370117) (lf 3195245) (lf 110511187370117) (lf 110511187370117)) (lf 8486322024707295297670) (lf 8560262142083443769540) (lf 7584194605)) (node (node (lf 29139004497941) (lf 139648446742556) (lf 29139004497941) (lf 29139004497941)) (lf 3288719399) (lf 5973254165) (lf 1007699)) (node (node (lf 50031738740763) (lf 2064632) (lf 50031738740763) (lf 50031738740763)) (lf 103366241058964) (lf 53332555702301) (lf 3293449)) (node (lf 123705863954585) (lf 17114325179) (lf 6913024035) (lf 3244349)))) (node (node (node (node (lf 1335431) (lf 3342667) (lf 1335431) (lf 1335431)) (lf 24741763391523) (lf 12752126112) (lf 130857454854342)) (node (node (lf 112711552966797) (lf 3187075) (lf 112711552966797) (lf 112711552966797)) (lf 1044931881915957412) (lf 15906513101) (lf 110620845065368920025317422)) (node (node (lf 30238650343447) (lf 131953610063926) (lf 30238650343447) (lf 30238650343447)) (lf 62125695688749) (lf 122060220711062) (lf 8523833403)) (node (lf 121506572230797) (lf 1531963) (lf 105785658223678075989245982) (lf 3195163))) (node (node (node (lf 10000375941) (lf 3539287) (lf 10000375941) (lf 10000375941)) (lf 99517413531813) (lf 112713432342661) (lf 62129453998121)) (node (node (lf 5435957257) (lf 13422362631) (lf 5435957257) (lf 5435957257)) (lf 102815948431523) (lf 1712209) (lf 62129856946225)) (node (node (lf 118209782210711) (lf 2064579) (lf 118209782210711) (lf 118209782210711)) (lf 132503030833321) (lf 136903762043081) (lf 115457138711701987074490430)) (node (lf 6375596059) (lf 33539064438813) (lf 53332690051153) (lf 3408169))) (node (node (node (lf 40133852209157) (lf 3424613) (lf 40133852209157) (lf 40133852209157)) (lf 88858040197222780681601030) (lf 99135754527523827993837576) (lf 7315742763)) (node (node (lf 82814444134824463330082835) (lf 131951596797976) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 90673421238057828838834188) (lf 132506252353681) (lf 132507057660081)) (node (node (lf 119307817394313) (lf 16644751446) (lf 119307817394313) (lf 119307817394313)) (lf 3959840787) (lf 8255135771) (lf 3293443)) (node (lf 18144022470681) (lf 1564735) (lf 123710025179297) (lf 3506485))) (node (node (node (lf 110512261177481) (lf 3285391) (lf 110512261177481) (lf 110512261177481)) (lf 26940786663433) (lf 8560262142083443769480) (lf 139104396091627)) (node (node (lf 29139004465157) (lf 117659019165736) (lf 29139004465157) (lf 29139004465157)) (lf 7449468971) (lf 1531272257321074708) (lf 679987)) (node (lf 120407194837147) (lf 93696104730989123407855654) (lf 139103053766813) (lf 3162383)) (node (lf 10805813393) (lf 17114325167) (lf 1603340847951921220) (lf 3547567)))) (node (node (node (node (lf 873787397950718084) (lf 3342673) (lf 873787397950718084) (lf 873787397950718084)) (lf 29140078370853) (lf 680003) (lf 1071984270166769830)) (node (node (lf 918828892453707908) (lf 3383707) (lf 918828892453707908) (lf 918828892453707908)) (lf 1044931881915941000) (lf 15906611405) (lf 140203907735787)) (node (node (lf 47832447049751) (lf 16644522042) (lf 47832447049751) (lf 47832447049751)) (lf 62125695672337) (lf 5973401625) (lf 16980484285)) (node (lf 121508719730837) (lf 94905178124558541550665754) (lf 140202833862871) (lf 3490077))) (node (node (node (lf 7231862348606289805445) (lf 3539291) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 810742502202319010) (lf 56630687899719) (lf 136904835915977)) (node (node (lf 11879456909) (lf 16107233392) (lf 11879456909) (lf 11879456909)) (lf 129205167055019) (lf 62128917192721) (lf 62129454063665)) (node (node (lf 1253401) (lf 131954818023496) (lf 1253401) (lf 1253401)) (lf 11879653521) (lf 123709622395033) (lf 17114710206)) (node (lf 86441664369572614550798358) (lf 12685107357) (lf 53332555735073) (lf 3195179))) (node (node (node (lf 40134926016521) (lf 3359079) (lf 40134926016521) (lf 40134926016521)) (lf 127004935774371) (lf 128107132035271) (lf 15906726059)) (node (node (lf 84672462880915) (lf 13087506460) (lf 84672462880915) (lf 84672462880915)) (lf 130304812884133) (lf 712787) (lf 1085498367919390896)) (node (node (lf 972865490711134344) (lf 16913268832) (lf 972865490711134344) (lf 972865490711134344)) (lf 31339638464533) (lf 14967070875) (lf 3457285)) (node (lf 53328528777241) (lf 69823216705583) (lf 1013431976714764448) (lf 3424567))) (node (node (node (lf 7379454313395251101828) (lf 3408241) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 31339370061833) (lf 1794253) (lf 139104396091565)) (node (node (lf 86321931657363) (lf 131952938975276) (lf 86321931657363) (lf 86321931657363)) (lf 11879702699) (lf 103367511432038939215151174) (lf 2072757)) (node (lf 120407194820755) (lf 93696104730988573316399126) (lf 139103053652125) (lf 3293455)) (node (lf 123705863905425) (lf 140200551866543) (lf 1603340847549022244) (lf 3342663)))) (node (node (node (node (lf 4630585349) (lf 3473749) (lf 4630585349) (lf 4630585349)) (lf 3557105701) (lf 1613893) (lf 7047274569)) (node (node (lf 1302673) (lf 3506559) (lf 1302673) (lf 1302673)) (lf 58826892337187) (lf 663631) (lf 140203907735727)) (node (node (lf 87421443301523) (lf 14362894422) (lf 87421443301523) (lf 87421443301523)) (lf 97318524526761) (lf 6510288969) (lf 70927023825007)) (node (lf 8117414157133615939724) (lf 104466222637226) (lf 122610245099679) (lf 3178785))) (node (node (node (lf 581639) (lf 3342687) (lf 581639) (lf 581639)) (lf 30239321546787) (lf 127008023060679) (lf 136905372803241)) (node (node (lf 14026940553) (lf 2064519) (lf 14026940553) (lf 14026940553)) (lf 1053944579064422562) (lf 132505178579145) (lf 111225344864161882050265136)) (node (node (lf 84628054252200188107210772) (lf 15033172047) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 8855234388183685070992) (lf 1008925627905540248) (lf 1729453183866896480)) (node (lf 14966595743) (lf 139100906021021) (lf 106390194929471084095537232) (lf 3457325))) (node (node (node (lf 79791760605864921497911300) (lf 3506535) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 127005875298467) (lf 128106595147913) (lf 7584194667)) (node (node (lf 29139004465171) (lf 126454307012636) (lf 29139004465171) (lf 29139004465171)) (lf 8707655931444491223180) (lf 5839151123) (lf 974947)) (node (node (lf 32437539397651) (lf 16913317990) (lf 32437539397651) (lf 32437539397651)) (lf 11363446580124630417428) (lf 53332555816989) (lf 3547567)) (node (lf 10625756950164884652048) (lf 11732412989545260630046) (lf 843875) (lf 3359035))) (node (node (node (lf 42334217805837) (lf 3539313) (lf 42334217805837) (lf 42334217805837)) (lf 89464347826474012186542088) (lf 1925339) (lf 1957999)) (node (node (lf 810733705035423890) (lf 117659824472116) (lf 810733705035423890) (lf 810733705035423890)) (lf 11745452199) (lf 122610110881943) (lf 8523800631)) (node (lf 15944730714125) (lf 12752183446) (lf 1826911) (lf 3211543)) (node (lf 2617548835) (lf 12819341489) (lf 108203214782563847118798918) (lf 3457353))))))
set_option maxRecDepth 524288 in
private def p2267080 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xfac1f480a4934b0d044d24b1b8b2e141258cc41b083a119a533ca1b14cd2c5e19b89ee962b04941bf4b1387f20fec0524b118252055a587c06b018d25d623c8974961b12b425386d896171b7c2f84b09876e0e82583c6e109d92c1626b84fa9607096c351861096031b8c3708ae295ff041c2bf850895fb196415d4afb84520abc16d4af98452095c157820a95ef096c34e861095eb0cec579c06f05292bc634d86330c211d0e447874300052bbe17386bc95db01c414a476591161d92414c69b0c1d1d563aa882895d72584381891495d3254c382891495cf0cac2044ae5931e1eb2571c35d15c326cc276480f901e11ca56dc52101da2b6a56fc21f0c560a0256ec5df0c4229e455585f095b705143e4835c95b30d041b949f787020dfc18289f695af142422e850e95ab21142e44ad3809208341464ad189ae145421284ef10a217ba567c68112ed2b362f285e712ed2b2e31e8ac98a6a1c22563c6e709d92b16087810b13092b0e10f8ac186820d7a554c425155127c61af86ef09d91ec64f887b0957f09544e64abd82221c141b8439d82da0e7255dc4370c050c6e1988321014907c618d81f101391e360eb85c88ebf1d7c3c647718ee2027255cc7c30ff52ade3e48144956b10dc559c5df0bfd2ac64bf8360838b07140bd47598eb21ec2557c25d06f92a460748a90936b04b41c04809901211ca40dc9b510352ab62fc8aab909a1eba554c5df0bdd2a9e094850a954b16c409f4aa3884a18a42fc4a8581aa2a12550c0f3153f159454c4a9d8bea1bac2774a998a3e2a6254dc42513cd2a6621284f2952f04a41bf4a95879e0df2548c1d715212a4e2918a9180b20512547c20d06bd2a3607684ee89370f2c0f6871b09360682545c3390db505260a4828c9513190436d480b84aa0df210cc21905011d36239874d10152a1e12183d106dd2a160e0817a8f1721243c54a8387560d0c4d249af83ce26ba540c62f0966114253fc129070129f6381824706dd267e1e3840908220fc44cf4a7b807600f41b94a798c42091c13d4a77848e189c13f4a75881e166c52d4a7381da0d8a412c897104908ee1f083a0846f08dc004823a94e307d419b840e8fd71dd443787ea94df06fc536c0c1014929ae2cb873494d3049c2844a678b361cea532c66f0da5298e34a860e94c316442824a5f824a029244ac895112e1f1a193c3270149297612e861494b70cf419480a494b31334052480581820bf405247458e8a20142394a578d0a160c3964a5591221d1a529c4b70d892946222863b0881293e26b84f8949b113c057844c949703b4291835d14931bbc277472f847a09744ae85df0df61802396c72f0dba1cb2523c70f0729291637186e90e55290e2fa8a4192fe0d6a51fc21f120128f618382fd05292076446881c94770cac5144a398dfe0f541b8479785561e5a51bc325080e28d6182829494671a1435d4a31887e143a517c80708e51e5e1f9839e8eb71d6c3cb4a2d8fa20d82515c5970e7128a6114828c8ea71e0c2398753101d27ee1f189fa944f160c3954a258dee259a511c643142128860f68150943f12f42ee4a1d8816286e1f783f10149275e14a8205052d215e4eb885694330f841bf4a1784b2029250ac9b309dd284e1938294942314ec3844a0f93660d82506c69b0e6d1fd643787f4941710fc28549919322180a504c411037a1022503c255070128161f687369407005c500c41b083a11b24ffc97f0be927f616d82dd0936024a4fdc3e501492146428887d103d27d612c89f493f30bec4fbc1bd014927d61f4837a93e70c9412c829493e31d643e647998ebe1e623dfc87d0f7d27be19280a493db1b142fc89eb90ee2136449884c93d30a5c14a82050471122e237846d091610ca3aac7551089279e26b84ee93cb10fc30a478f91221e3a3e5c7cb111a1ef24f1c5c91397272c40d48f786560ce447b47b791221eda427c88d109d278619c86d493bf14ec298894e93bb1c9c4e3884093b7041c4e9837293b326343d649d7912e21d24eac3d50e55274e09f87d38fa6225c3c249d1813a11cc3b88891100d273e0e48738939b0df41c081c70265211e42488469397224c421485b911a216a3eec75f0fb9272642589c7912e22524e2c1111265270e0e080d5026127062c185c2937f226c3ebc88d0fad26f627c89bb913626e644688288fa31d7c3e849b782821f263e489b591261e1a4d9c8210f9d26c61068296935f07dc052497387da25ca440c8810de126b619c81e5081d26ae04e805f0ede223c3b049a981160b8a4d3c7f70ef302743a98778934b085c1ad49a384460d6a4d0c20904cd267e0f780a4933b07a40fd80a492e70fc419c8973014926564ca893a92e701ac4b9499b87da1ce24ccc21f06b5265e299893290431d6c410420785c60b8410382be932b1bcc49c49938e06177c10d82470be218044c8c84b131f225c42b498d912e1f4a4c5c0bf0db526260c5818700fa261e0af815d130b000c04e874711221dc24c1c18b030e020c0af876d0e97000c3a4c74b0e9126062f8897f8f9a25f643e885092f70d041ae49799126206a4bbc00308e61d24445880892eb11fc2be4973852a0a5c102826692e31d543e547c391261f220f8c76f111e1f0a0f1c1f103c602924b7c63504ba0a5223ec47d002d25b612686870c01159e25885670b91) (q (ReplayFast.packedGroup 6 0x219c1218a39021e042c1a48a7d157a1c3c38e83ab148e0e5c150868f106e153441d87930b1a05a4490c5210b5a0e2c0eb892096e70e2c31585f9082610b4528805306320a025b8c4db09d92ae610f842506be2ae42294b6f8dfe090c344836f16c726fc39449898f9e1d6c3e387df030e062c0ae816100f601fc3bc8989101e0a74388839496bf03b41ae4b498cce2a8a3c4c7ff0f112c660838a38961312c44e84b078c5a2d7a57bc57f086a141a001c0030f760a92528c3d50dfe0d241c58a3912560dba49fc52f12751fb600a80130fd924860748145027e013402989210aca1724279849f082624ac583836e9243248449f8959115624ae121892a8fa701643e94a2f957a218c1e7857f0e71264e2a6874892e70054009884892630a6c4c2492f80a601341a4898d0fbe0dbc44b892b847e2b12493c6f30dea240a48fc66713251f4e0a087d31471235e3ed882d09f5153e18a86c4872703a42b284f30826172424f803b0a9e0f441c948b78942269c21e454f81d215942e484f3093e104c5624393821603a41a48751158a0a6c1c983950a9e1b9c38884ed0ad2203a19fc09f067d22c610d828091571bfc1b748978692090c14d836f0dba0e52449c6a10c1d22460e080d50269223e26786da911b0f841da8407162a0c6a445c32b080d22261a0886d06ba221e3e187d4910b05cc57b4883868a0d1c3a5487d80c2031a1cec3b506420cc41ce487b8bc20cd2437c5e306690e764fd839d014921b61a0837090cf0d041b7486587de25ca201c4031631218e3828b08802f22dc00b485d917e218a424c8bb10b920f645888488fdb22ac41e46a591821fb2254c4a914a11076023841c89030114352444589521112220c4a90881110e2548442887b128421e443b894210ea21cc4a1087110f620a843c8877105421d4439882a10e200ac0150901002e00584808027004c2404017924e005a431c92f002d217649580169093247c00b483d91ae005a3f6c931002d11ee23d8016883b107400b447588ea005a3a8c7ed0ea11fa63f687e88f571fb43d547958fda1e523c1c7ed0f0511ce41e8472813b20f404e4003907a000a40ac83d10291d9e41e8766906f21bc43647a791161e9a3f9c88b0fe520d64488a2e8e8f22443a347ef9122219a3f2c8910fc91dae448876a8ebb223c3ae41b78fde06da012c7ef00491ed63f787b48f831fbc3e047a1911a1e823fec88d0ff91e76449879c8ef7224c3bd47e191261f823b7c8490edd20b6424882c90032124400477790fa1dda3a7c87d0e9d20ce43e887a901b21f442e47ff90fa1ffa3cdc8970f35154644b85508407225c10140cf912e033a378c8870de11e8e44486f08f432214378479d91061bc2329c8650ca51e6e43186528aa320cc2a8477d906e15423bdc8350aa111ce406847284071e8410147778f46080a0dbc79d036d1dce3cd81b6819f1dec067476f8efa033a04ec77701391d763b7809c8eaf1dcc04e40258eba00923a7c7570049000e3a780028ea31d440014989875e262258fc043163d2c660fd8b48959b2c3458c4ac580762b12403c4a5100d2a4620c8acc9403147c548448b9402122a4c9c621132526ae01c89aa9613145c5b14a578e7a295a24dc577093525b6381896c95ef0f845844af58c822bd2537c52f1415294620e8a5094730d2451c4253807a094a127c03d049d046601d811884a300f41284691894a1a4225dc49f09751a3e252868e8d271294349458f8946163a2c6c4a30b19017e01c805e80bb00e402e405b8072016a21ec03f087910ee01f843a887300fc21c44b9893e12e208ec03b0239046e01d811a934318d457b4805895a201226ac4ab14dd01de020807680e701040394075808201d2253c4a709a9134e25384d289a3129c2684133808604ca09ac043026904c602181308d4b0bfc4d04265808a09922d3c4ad0d49098e022826284cf011413344318956169a20dc41b08611a9e25686a68b5712ac2d545a5895616922d4c4ab0b51111620e84448883107422046a9895a1aa2221c41d08852bf61818afc9387010c4e14b6d8d0a2dae2ef860096d30fb42074b678b2e175a5b2c43f0c1d2d8e26b811109f11dd63ba809c94ab000c52a877e8fd70d1c1a2821d0e950f7e3f583de8e8f1d1c0014b6180c20a325afc425089d2d76083850a96b70ac416e47df912e1f7a4fcc0c113f12d6637685f0910304b41bf4335912e2202191c335064602923c8c2af073d047e08f80d68e9305a400187490f21201e239868f100e22444354b57861202925aac06b161e056424c802f012d2d4e2bf8504969307a45a44b51825e0dfa5a7c37d04b2267224bc49709320b825a6c69f0dad2d2e118828c969302945a3c043008a0dea5a2c07102b12d0e159839e9683123424b86d6967f162c2c489d0967b1394275479f8f3e02720eec09d03ba1e7e3b7888f0f3d2cee050809f07f9143621f850c8fd71fac04e477590de1dd2594c34114f92c6658c8b288867106c2194b398c661a6c36c4b3794360294190840c8f630d7c3d8827a966b071c06b44e58dd613942fa4b3382461422598c4d709d92cbe25684a90c2d285e1bf837d024a285a596cb1d06f92cae12c837c96531b6436d84970caa1202593c03302052c960e380a49647154c2824b21892612342334b1f881610440e389ee963b) (ReplayFast.packedGroup 6 0x28fc315835f0f9e1f34410897d153a2edc5dc85f10852203c2ef85e30f56205a2b3c1d70aca1e2c3ad8821108e159c09f818709da2edc0ae815f09ae1dbc08e86610ea5040606981009773197c2f085f0976f13642ae84ec976b1a0c32f86bc97670f64395481786be1f3441986bd0f620bcc12944bb80fe12ec08e8783102d2ec60ad857f0ab12ebe0248144975b17d442a88530fa220841af86ef15192eae0af83988edf085c1c68a730f9a1efc3e78b6705a20b2c03f807d0edd2ea616882cb01020a843a28768974f104420583eb06352e962808380974708f408383848edf03b41a1829d05360a84404880f0e961de426d815f02121dba5d0c5230fa51fb600587ec973f00ec01c814095732ae42854b9d8bbe1a1437d8b9b8fe6220c21c835f0bfe2e6640687cc972f177c31085f0902312ec3a28810972303a42b28b9114012e5642687fa972721542fa4b918f0e25e454c4b8f843617c25c6c37d0702071c06881329717159442385c2971320943c24b8793d61af255cc12f08621412552c52101d215942764a938e1e0e42540c70f042129ae07180f512ed289e39389bb09ed27b618a8667096627b250ec4250be926262ae8563101d20de341883487231bf451342118df61a143944183830622f44a388d31232259c1c58349124e03b4108896b0722255c41b89510a2e135c2a6892f82221c141a4838b0f8e1f3c4c688250f162af41b984fb02820f4c1e8824700b2014c44bc7570fe610ea1c8c8d301da24641a4838b0722259410f835f112e08744a8489789ea148407683490716251c45e835f0f8e1f3c3e6898d131e1e2c410875912fa2dec44b83cf07a60f443ab87f3125e10e439b869b12be261e38182470c422482497c38b00b205041b5862d04fd225e1c58a7d12be225c3e9893a890f13f439a439191a603b41a4838b07220f4c1e8848712a2153410ec11109ae14843e387cf104a1e2c410821c890f087c27a852101da0e2c4a388bd06be1f1c3e787cd131e1e2c410875912fa2dec3ab87f3090e24ec21c862b153a107c3c9895f0e06091c490c5df0c051e4e2978637087e11b40248615047a09fa243c0ed07160d7c3e6875900b229dc3c94391890e1484076838b157a29f44a8895f112e0e423c9c0ed07160d7c3e787cd0f1620043ac8792912f18dc21f852f0c2a142c11e87e1820e0db23c9c38b0a422dec02c862f152609fc54081d3048622da243c0ed07161e4a10ec863154a13b2108c0ed06920e2c4a3892d0e3a1bfc38783d5090e255c290821112ca1e4c53e836f12be08f4318821d11421ca433f86108fa718b42128a9c843b0d241c5875f0fa22dec1af821d14a11e4e3ea87c30a99121e1ea870f0dfe0d241c584870bae15fc39588a10fa2153610f835e890f0e2c288852b0a6a254449d81110fa508464b5838b128e24b445e84870faa08443e18a82890f03b429083d506920e2c55e8a7d147225444af810714de0e4649d80590c5e12cc55c421181da0d241c583d50e1e2dbc29086ff0faa1f6c4c687d70f861f844bc878b1242226c1af8b7b0e561ca4108821d0b0e16043418b750f2616c45b84359924e259a0c1c1830de6245a164c6370c21060e1a486f31252234445c894307160d641e783d507a60f444b4892f11f2102c1d483c50796240447180ed042e2a0c20783910f8e1f3c3e68955131a1e2c41087bf1456253c28b84d70222060c4c38a8d09da04fc2b081d50ef20c34164864f090e203a1acc8d107160d242a68969125e23e41ac8963170e0ea41e283cb1202238c54187c7131a1f7c55e8a7d112e253c4ae89890d3629ac4aa4359925e23e4468838b128622e44948315143a0ea41e283cb1202238c10b8a830f8e26343ef88970cce0d6250ec92f11f20c54468838b117625144a1892906921c6c32e86f7147e240431580ed07562a0c50e87b10f9a029c121823f0eb225f456f85f1009a1b7c5628888925f22ec4a283c908220cc450e454d91a20e2c37f870f125e258c5b988f9170e0f144808a830f8e1f3c4c687df138e1e2c41088470e5615343944b879176251438d866f0cea25cc208840b14b62dde0e181cb0ab12dce1e486770e3524be38786ff11a20e2c4a1892906922dcc47c83150dee240407683ab042e2a0c44487c70f9a04444c689c7125e1d644a78a7d0e520a044ae867f16ed25ce005897296e70e2c1a483c90e361bdc4808a3f01da2dcc5c2c88706bd2e0e32e871a8f2702743ba87bb0f260a940b4839a96e703b41a8838b12860d2432e8a3f06be1f343ac897d16e52e0651f835e96ff1bdc4804b7d8b02161c4e84b7b80a6076c0a24b7980b218bc1404b778c3618bc307843f127124862b281d707162dbc29086ff0f0a206442089210ace170c2e487d70b02226c39486830b0e12dc4e84b758716051409f80531589261e1c587050a2e04440c18373028209bc1684393853a179c1014391842e0e2c1a48b5f0f9e211c410875b0f161f1c3ef80ed0a42075c2b28adb027e061c276804d00a60dac1c983910dd6080a0c1c51709ae04442768183027d1b7626d810b019d0d661a480e706b21f343df87c70fbe0b44165807b00fa0a74562886d0dba261c1cb4b67862601ec168498996be1f3c423882101da14840eb856515b6170c27680390946105c4c448378a562d9a2a6c38b0dfe))) (q (q (ReplayFast.packedGroup 6 0x135c4a889db10be214c56785f50bde088410986650cbe25da567c5df085a10a456784390fe21d1c1098aca959f180c2ff8241159d276e3c58847027e2bfc2e146b98a12254235ac1d70a4203a439e896b07da0dfc1be8a05020e08f433f813f0f0a1e1c4c789790c021b84552450781d2255c0eb85650e0e308c290861b128e22f428388f5172224ec31e863712ca257c2ef8703048e30945528c110dde25444ed82470e06177c2858509086a15fc301885f108e17042e186b50d722b7410f8926984b091c38188191046263c3af896d0c0604fc5ec8111021e269e4d384388a0f308c29088bf0c7e190c31c89651276110c2598a99104620743af8845027e170408381110afe141c4a84c238712249a610c9650b8217242bf873d133625aa60fc80d0fb13076374872894bf2c741be837f04c2297a602c6631809137626e84df12ed306e10d83150cce2b7260cc67f0bfd305e37e85830e4d305619983c10821206e30a860f060e098a3cac4ef103605020b4c5ef0dd613aa066c397019a0e541cb864f02d21e5440749dd93ba16fa4f3c51713cd304e3ff881e9823145c5984c0f82ba073c0c34c0d87da102a605cb1d081526fe1a483d514fa26fc5404c0982c22ef24d4c3311351301e26d84ee980b17845c74c03834e06cc2e14c01869a178c3ce4bff869e136c3ce4a8786922a1a5f1c349021e2f8a5fec8090bc61d2a5aec83517a22d744e84bfb8c66097c3084bf987aa1ca25fbc1d3021e050a5fac6830e512fce1f6837e97e306b41cb4bef893e129435d4bcf8bc62f3a5f6cb9f178227423c9c6810bfd0866208879308150136026821897d7083c11f827a97d30dbc495837097cf10e43014be5809a08841404be387a60dc2565cbb91596199441a4be187da0df25efc6650cbe17b4407875109b603742774bdd92920054005801310b92f6e189828097b3014c0ea814497af08f43004bd5816e10425e9c34316bd2f461ee83db0ee12f3e10985f0979b07642e448378d8a20dc25b8770979715742e14bc986221b0c36282f30bda09ea437c80f0ea20d344374bc78962158c2df448589da12142774bc58e8e1e925e1c4d902c215845df85509783105c20984ee97671c3c3cf8bb3027d2efe26c854909d92ef626c855d0b0215425ddca5502392ece38781b317651e7e0d481ab0e55077e3cf81de974312942518726973b105c20c833497171c3c2c38bb2906f1b1435e84b1106d2de638783d716bb1a243944acb977217e4214883494030164447c8f5102b1bcc47947a18f42226a403c23506cd159e32e8ad083071994404416f87922e9a02cc18302de244c469891912ce01642b389268f270fac52d456792ca0d0c076838d117e25244a3892d117a1e4c3e387cf0f9a1f444e3878b104225f410f8ba1127618f4565870912ae14442978b7b12a2159c4b583ed16d20dfc39c81c914b5016637a80588ea70044099405992262464481834311a603b402c896b07da103c18688d3071a087c31587b1047a0df202cc7930f9a25f43e788210f8e271c0768059061a0c4418c840f079e2a044af821f0ea62e8449d87ab8a6a18dc38440598f261f343ac834301da01644ab838d117e252410f862b16f21ec449d823d0a6a17742658b2c8f270d0c1c688bf12922d7c54183a9174e23ea02cc5210b5a0d0c076838d128e24b445e87c70f9e1f343e889c70f1620843ac897d16f62b7c10f862b0ea6159c02c8a9d0f62254449d841f048a1e4c4af475392ae14841a180ed071a251c49688bd043e18ac1af87c70f9e1f343e889c70f1620844be8567176e2a745d08bb912a210a4216893b1012203c2978b9d0ef2257c0e9843f16ba04fa2b3cbb70e1e135c37e8a930b0613b43d1872707b20f5c2b1865113a112ee3d3825282df060c37988d1122e244437b8901071a0d0c2b3896302de25a425d80ed07520d743e3898f104a22ec4a283ed0e721cdc2bf867f0d361a5c34f875312ba255451585930b36253c4b98a5b014a145c3808675111e293c30d8107070a08f45b544bb8e360fb420686c90e6d05be2b3890111a205bc25d830d082105be2b38963120223440b788d109770e34076834307520d744b18b73079623e44718217097625543e6897d0f9e20843e389c70fa21c3c4b1834301da24a45d08939099217642ee857f0a2214a44a784d70dfa2a3427687a30e561c9c24285610bbe17841eb880689770f2c471838d01da0ea41ae87cf108e20843ad878b0a421d4c5bd8a01154a075c2b285830b0e136c09f818b097617220b7c70f12020d0c076838d117625144a188b912521c6c32e86770cde19d451f88f912e60d7c1d585470f8e1f343b787df0f7e238c1688079033e056c0b78397079e296c20647538a4203b41d483cb06ba238c3e781d71715159e46885670ea624041a180ed071a20541d483c907960d7447c88e30f9a085c3ac8b790f55205e34286fb0e4d1eae1ae87cd106625f43df82170c56199c2fc85f10d8a2d9c3d5481592020d0c076838d0e36197451f862b06be1f343ac897d10662b7c5bc85f90be21b1402987ab8852177c2f18817097220543d445678ace1d4e186831511f20f24208456791a21484480834301da0e344a188b912521d4c1d483c907960d7447c88e30ace1f3a3a9c8d10a4224041a180ed071a250c494871b0cba) (ReplayFast.packedGroup 6 0x2d641b0402d805a10ca53ac5230c5a29d24e6c63904ba2cbc37a8a5d0c220e041be80470612071c0528293139a0484094806b08820a5429d89f9164e0562149c28f017a0a4a4e6c63904ba1bd452e837d0c220c2459780470702071c052870911b7011c1c0850111b627341498295000e0044196823891b7117422047ed91b61fb261bcc5d0b7d289e21b86fd0a32160c61b86e50dd6289a536c1b914d9331e4a286750cde25ca30bc63b087e185a662c301060a082a5adc3af072d19c63388b5a992b32541b94cc3843e0d1c06d835e998313bc65fc6eb0bdd17b62f68bdf09b213ba65ec55f0b02170a65dc4b30b7d2ff62f08bfc99731a143004cb7866e0c9458e80a5070704941c14cb58abe16042df4cb39936283452d83ef14b132c635183ef0e6d32be09281568f4f1e9c3ab4cad85d60b9c3004cab842a1d2a654c21f0bf1328e0f78ca2994f1a545b24ca58d2a1842651c1e10149296659c8c9b14b1328605680af0d89327e0f68410993b0fb4205840918f2201264dc69b0e6a072c39b4c99815e02ac2e34a6798e2245a365c33d14b61b2c5334c97866e0c9450d840b09aa1ce24dbc51702220d0407689b716bd2616121823f130932561358140992707240984c918c6220a2647c14101ba03ac3a34b638dfe1854307823d0cfe2d8c4334c8d8a661c225cac4250bde2e542264c8b8c7e1c22644c8910339321e4bc84ea990b1c0c1238a770892180a641c6310e113206406881e983315fc60c4c7f87da2814304837c98fb2d641ad4c7b8d96281263cc1bb06fd31a60f781e1163a31a263bc63914b929d621285068b9f0fb439c85cf14e931d61f68c738e7213fc1bf4c718de624625ebc67f17ad31be315821f04f531b6344868313a11fae1b187eb06b931ae014803305250afe118808d05c60b6c32b82be9827304c22941199002114a065c0cb02312ace30e86fb0d0a2aca5b6c61d16d92ad637e8685156930ae1c58c2a88bf117c0fa8156981b30341f681e118d30c6c2044c678966171a4e9c9d310d93196249843298871f6c3eb882d1136310a631c2170501272e4e585c2937b0df41c083cf020e26f43964c61888a14bc221475d8eba1da40404c5f81a204d262ec9cb09d5314e3858c5298b71a243964c5989ae13da62bc44d0bfe263c3fc41838cbe060a62ac4b30bbe19942118a3313d617ba629c70d13a131462c18b7d116e108c2264c4f9132227c44e884d100220cc2fa84530d860834024830d0519313638687269897216c44d8726961312dc5844c49936217d2623c1110a362af437784f8988b1bac2fb4b97843e2e5a621c4f90dce0e42535c55d0ac629aa61cc61f0bbe30e2620c34101da08745af485790ae1b0a61fc4b30c5e1b0a61ec6670d7926661a08998987725e4276485790ae17fa61cc827105621343ff880d0bea113c1358602986f17fc42f885b105a226c27b8c0b8dce305a519c73d146504164d98a9881ff03fc003810493df30d46058b1d03c227bc2044c3583de30ce19b841098631594617c4d709da13dc616c979104d30ae076821d158530a60768888984f2144275450781da141a612c4f9171204fa611c1d7027d306660c873498430e9c1cf83b702f12eb64d9835c95ff0c141838736959f12fc24e46af884a18b454c88510bf10aee17f82ba8a97089c1af401f803a007c357440382e20e8215dc20905750c9e19d83268427186c45f8947125a22f40748213159e259420188f50c8618e449d895f0886148c2ef842515a225442958aff172225ac5d6857f0b32142c4938c2112f2213427784f3153a17bc2a58215044e2f7a610c1070df604dc4a3892d117a21643c388990c0208f46108913026225b412580c9071204fc0a080ab039e013c4c24c2186fa0f3c1f087310e1e24625a7cb4f081d2eb62958504972314ac58d4aff8d0a2c6c4b54ad1884a177c2918701086e2b444f38819103e263c3ff85ff0d5a1132525c7c312f2292a201c0e90c36100c4af86371276148c21289270a0f0e3410f85070dda1bac357ca1506bd100e1348acf12ca084c074861b0bf6177c32387070806244c381824717221804493821f15fe2b0c357898097231c1c43087d11586249a57fc21f06821ec2201c70701d214d4493821f0bbe252445f8aff0f8e1f344c789c712fa17c433388fb080624641a18b91079e0fb41f48b1d12d6267426586850df61c3c398857f0bb52e464a488bf06fa08f43d8830d0d5e103c300899d0df60c1c502896a88070f841da840295ff252445f835f06c60d0c1d483b1123223ec1f08403974e10243cb840295ab10e43f98808959f186c318863f0c7a257c47a893b0bbe109429180e90e0e249c283c21f1759084e109850712ca18fc56745078426141c48989570aca075c29080e90d6a24ec3218acf91ea1c1e1c689268d7318042ff8245134d1ad635584b3153220744228c208427141c48989570aca075c29080e90c36084c47a863f0c8618e44b2893b12be12cc54c85df103a1ad456a42138c36255c383850712262e4449d863d12ca18dc4af85df0d6a075c290856501d2084c552881d108a170c2bf88230ebe04fc08385c9028a207c4be8819131e22fc56787010d712b3e2578049159e107c234850908892b3e2ef85f50bde09ac35686008427177c2908947125a22f437084d909b6)) (q (ReplayFast.packedGroup 6 0x2b5c284845b052d2d2e2c1894f0b0e160449c89451176250c494873d0cba199c332865f12ce23e43c1880f079222cc4ae8ab310b62b4c12c82551696226c42486fb128a22ec4a188b9025a04ac50c80a7122e2de43bc4b4b84b20cac11882e301122d4256ac45b0a112b4e1958945117626d4569884900d22d2a569c80b1a3228ea4f9cb2f051e08a442449e588822402459c25d0c7627923c1c5830b022b52383c667061e1af2280c38d120111063838d331a0a35143c183811a3634c422388b30c72185422086390a021c223c1cd451a7234c46828d3d007a289c31186850df612cc29283690e7a03b45698bc10bbe315421289f31532313c2778c5714661b0c37384db0942197c173872713122df42c385b10f06015408e84530f1204f2569c6230d0a12cc292873d103e1ffc4be88330d860c342ef842508a62b4c2fa49f390ee21e44bc884d0ffa27cc1ab4d3d9a7a34c26a3c85b11362a026a2cd451a6208f469ecd3d1a713516682825d1a871bcc4af4d3d8c5212cc29286fb0d0a336442c885f131e25e4426880110ea28cc4f9c5df0c5203b42128bc118ae114c54e803f0942013c2f6c2150bd9250657f8b50805727cc12c83251a7a00ac14748b3928222cc25985250e7a278c4af8d2b11bd35063338d2d13d628ca69fc047088134f6050807513e52d4658e8b5101490fce12c83f306f934ee1e585770e3534c66988d351a731bcc4814d378e1e31c269ac38d1a671bcc47a4d31826e2564697c6f3127534b6111866719d134ae1e589ee95cf0f245734061866e018414b4d059a0a340e48083891221313e2ef889d1a06313a694c40908160c9465148e99a5223f41c588e89a530e241c688ea944f188c342873d144d278e0eb856513c633fe0748a9e99eb21445514cf384ae1842490c61f12412afe0088abe99bf0a843cd4c61825a143a55dc61f0bbe2aea5d2c423084e25da5a7c381038e0df2586cc7704ba011c5d284408d6b33d446945cf92f22a7a16bc959095633cc31f833919fe2c3438482d70a562d3c2208b1d18ee1ad42678cdf07010b5e31f833919fe2c34384853f05ae173c28086b5025e31dc207837d19be096406180a48d6b0ce467f8b0d07d22c741bc82950c2a02fc36d8cdd0db1173e1c08c610a1d0b5e379863f067233fc586870909fe13f44fa837f070231dc1f58b1d19be10c405f84c7018611fc14b84110d521b5416b867c8957256467286b50c7e1c243798927095622fc1c4891307da173c39c837f09fe14fa35ac6b51a4f1bcc4b24d2587ea1cda378c82d0de11a0634082a10ca5348e208840907de328a609c4250966304c54c4d21905a214a68fc66704462ac46744d0d81d22b4235acce512b21bcc2558927117e24ec1c480ed0a46244c68683ed0e720dfc0e480a5066e103c5a78cf1039a255c47285650d693476303873486af18a4212881d109e0d5c660448790521a6c24384409a1f343c052435786ae2a8a68dc043008a0e02686c25907f20df2597c28f00560a5257fc32d00c22b26118829692b31bcc6798b2f0c86346c4ac8ac90e120fb42978afe92b334344ac4d1b8c861c24597896b0a5e16b467983ed15ff190c39c84ab168e0df41bf873715fe09740e480a5088a04cc2d2806f000e11dc23f84330b4e13342354cf399e63392682c6f3120633d61c48912965f33945978cf3924e0e24669c6f31225333e20f84af009211aa63cc0d5199d2cbe32186f30e1214bc2888d150e3a339437a8cf318f233d412e8a5d06fa011c5978cd3066e2c7267ac96512a226f44af4cd38e3a190c6828cf5041a334a67accf519c9341667f8d049a3301bc58e4c798c860ce467f8b0d18f20df457a8b1c98f30ce422e8643161a33fc12c8cdf099a31e2679c6430de61c24297871d0e7a240c45f894912ca254419c8cf319ea27bc11183c711f5338e29a8d1299a7334c6714d179592344a68acd0d1a2534261f083b706fe0df412c8d09066e02940e0823a9a271bcc4ab4d1184ba236a22ec6430e12097463b845d0529343e58989cf939e0dfa686c6431591342e1ea8a929a0f125421949bd89ae1c042c18d070d0a08f44de4d09876e328c2034d078d0a1bf466c8c0b10b6041c44d837f079e295a682c29500de2cb2681c23d101a3362680c9050712245267fc041008a0a5267ec84119f720945274c6184ba318267cc3e1081133de5078aa499eb190c384852f0a6a14443798927117e25ac4a888bd128e25244968957071203b437e84d70b06244c67989ef07520edc638870f06860d843e387cf104a0cd44108a4f0bc22a345db8485021a10b44374cf38de625ac2c184d70dfa1c2428889cd11ca075c2b28aa5103220744128845149e170c2e081070e7a12bc1c08cdf12c933c61f6837d081e09646514cef87de1a7c39b4ced8dfe2f443b88ceb8b0e1caa674c5df0c3a17c2673c6fb16d9339637988d299c7011412c8c79963a029463c840e82572c7409580a4895b338c255c4ad09561cd2671c0a51436103c0df873899c31bcc4b54cdf8db61b641838cdd8caa1aa2605c5830d0a336442f885b105a226c60584f899b70d241ea837699b3177c30e8600825704ac1bf4cd78c863356038829699a7190c668c06f052d333e0e08132999b164c39c4ccb8d2a1862664c25f0701317603b81568053054c014815696b3) (ReplayFast.packedGroup 6 0x2a8c314884f10f212cc35d4d4b836204fa643cc8719d1276612387b086eb276453c436d86ea1b8c1b64d19886634621ddc25f06f90e761c38910801f352c00782af07760e742084d4b8776003c65183e30f2135263e4813e9a8b1bf447f4d3d81da234252aca7913b22ca2065c0f501c629540654d3986822442698c4570c22111268cc47108d218dc2224d0d86822af2682c62b0c5a24da66dc5330a7634fa455c3d51155330e3e48362966f0f1c0cf808b166d17b6076854b0bda0d7a653c0ed09d9037606e8b708d5b1c342c087270d5a16fa64ac7a504a5321e3428b868c5f10943174c858db2123c36a4c838cde1c6a640c72b05ea1c9a438c09d10e10ade1f182b7073d31b6208840b067a286a634c5390e1127c64bc89f098ab0ce42084c51867223aa627c41b1225312e0b983a0964b195c1cf441b8de6244217dc237083600da020c0410822102c17d80bd16491dd63ba87810239117622e8b0d961a1c22623c5970a5a175a458c62d1161304e49387090c62257c31f88f50c7a24ec30d8c13020e2ef4489812914ea234a5dec387043e177c1a08703048e0dcc3ea87d9109a1d644068bbd0be930863108c2098831f7442a4c13982630a631e87089843177c381824715862e643014c138a16320c2214c0d8aca03cc26b851315c5302e035815096bb1bfc5ae49bd8a2626f2317c21b0c5d2e9628f8ba498130e246144783882a1e0a5f4c389188126661c389988dbb037436e4ba1808a011c309486f882621ba5aecba116b920de39e88368edf0ec43b749bd8e7a26f25e4c38b19292f0e1c58be8977b189c64249ed8c562f22317c62f13d913ee38084fa974b18a46094b85878e31a2584c4a518d9127e24f8b0893a70e244e94985807a26125bec705188d007e07a801e967f128c59f4b618e262f0a5a5c4a316f9245e1c489168f07128c3c149e38c3a3432095c52313c50036006812a857f002415f4b2d878e303226ec41709b92b463118ad093ef346c4fb4b0b871a330a55fc00f157d2ad630e8ab4936f0e244db4ac3870e2b0a570c71318110e4e1a683928dbb0d2c36e445b865a116a554c61f15512b5e37f8cda95271c345de49a9878e26a245bc03f116d140628088f293cb18cc6534973928a25ca254c0470951111602384448887011c221479389b2136c3a887929283082413247938fee203c21c8792922f0d040768b8506e521fe3ee87a285570aac1cf47fd8aa616aa397c5df09ae10dc28a84250c0617ce64084ee89f7145421b84d70bbe187c21285f51096214c4128801104213ec22784ef020e012406c815488a303cc2b28ae106c1110664387fa88470acc1d243a78222146c61142b1813e01ac09a81568273109c11385f4825b0e9c0e08c2081ab3414220850111e603544f240db866e334206ac943117224a409b812d088e12cc31481390afe160c4a7872f0bf609744d3891701b623e419580d481b7199c11185870b0218a425985250e7a0d0c1d5845101b61aec3628689062e31445be87fb0562108c42685e30be5036e43f88770fa221341b085f10bf2036c2f18ba488a31c3c33386830bc22ee4150879b10950ac633382230c52200c3fd87d1109a0d845dc85f901b62e9206ac583129e04dc22384b30c5215fc397825d136a14944a288bb0d561c741c080d5122e0d0c3fe8849101608a451d83cf163a0fa4105804901760a6415886a70c3210d422887f90fbe291c1d484108ffb09744a288bb08b62cb2397c94511761aac4ae84430c8a3504630802b11f20cac4f982551282212209cc12d0e7a04e4292889f108e319c0eb88e3128a22ec6848917068627bc292889f108e319c0eb88e307520f1c3978707844623e209cc707025a18a42598525088e251445d873d0d5604e447c832b01aa245c3878343102e257412e8ad7079e2c743968a930cfe253c4da845b109208a451d86190416012405980bb086a0a6422887f90ffa1f7c4228a47073616fc56983ad02b6156c0cf88e295af1cf4355844701aa245c3878817155e257256ac42509dd0356195894511760f841da8407037608ec1cf879701aa0abc052884915fe0df412e8644827304b431484b31a82257412e8139122e269e1f0837c8273199c11186290966149439e870f06860eac56a8c670272269c1b083cf0f9a1cac4be8b0a95ab199c1ab8844934f0d0c0e681d70272238c1b089670f9a0f2c4198407061a1b12397c5251142227c3e8884706c204e463347078e7a286448b870f070208f412e895d0df61a146258cd888b708c45b0412d8e7a24e4096845b12ba1a1430e8707109634b447c89a7129e1cbc1c081370e7a116c4ae86850c3a1bec383884b1a5a23e44d38c79129e2b4c2ef823b122e1c3c1a18c171132135c3ce4ad38792259a397c51b0e7a1bec342861d047a1cbc605885b020e226c393870f1432245a4d3cad30e5e216c44d872d12ce0f3c5734707931e271c3978a950e59116e4a288bb04ba18ec1be8b1d00de0cdc14a412d9272250c45c85830b0e253c5a5812d15a623e422d88b312b9116e39e86850c3a34b46a0884b109e12dc4c7887915661c1c4d3412d8b06253c2bf873d047a097412a895d0df61a1430e8cd910b2263c426887519d234b435e820d11f20c344b383c9025a2124034829708b60de4204445b95aa143a096c12d18c2)))) (q (q (ReplayFast.packedGroup 6 0x230663a87088f570c8c3d5852f0de611723d5c6f30e1218dc22e45359722165c68e445d970223d2191c005026e0c8c29a84ab08b914d669a83238de6001409b8351064618e422e8b030a69117631c88c115d2273412e845d13de0ffc1be45358c721c2445f82931966344463b43238de623d46b786f3064614d43d58b808a6b1bcc29a89650de61b8c45f895712a20a4c6068b5f11ca1f34596897d157223ea29ac3a91a850c8e318869b1052326c38487351a7e115429a85a516721b4c23b847f0cfa2e841914d6f8de600144b54b85970a2c726b3caa910a225226b2ca051a3632726a1c8bf0526258664e8a048edb25843808952897712ec3b64d2b8d361842687c95f0e06244a4a4c523129124d66878d2a91e324d4476861f11e124d6316862112691dde12087769a1f1c0c6874d2b921a1c144a54d23921e1c144a64c9399262542687c7011215324e380895e986b324c2824945928a30d2007c945001d01064a28040962f251458b4d09928a348a59bc945166d31b64a28c6c94db25145364cb7928a32da678c9451a55334e4a28d08801b25140064b51928a2d42659c9451a1d27be4a289ee994725146784b85928a2e1264bc945192d29664a28a588d9725143654b2d928a2cb25d3c94519452c7e4a28cb2963b25145d34a5f928a297a193c945064d08664a2821882df25140b7400b928a002a009c94500250c6e4a2831a802b251400a488d928a2232589c945163927e64a289f894b725145894a1b928a286a50bc945163d27ee4a28a168647251419149f7928a27da4d7c94514b5267e4a289ae933b25144cf4981928a27ea432c94510c902964a280a483c725140f148db93020d6a2a6c199034215540bd429392261c144a8400586a2153437c89450a9a0a4c37f89111a361bec4ae800511e609741be83e9133a2d3c58b86fd129e22cc49c86e10dc610440b780ed0a4625241d488f91046088c51647958a46236c5af42938a9a25544a2854d000a23cc37d895d0dfa253c37f8911116624e4292825d169e0df468d89b506a21b8437180ed1292208c3e889a70f2a2c7458b8a6701aa258c31a89f3052623e410683ab06c12d5e217846691b726cc4a44795928a03b437f854d12221bec4ae800511e6097437e894f0dc21b8c68d8381169e22cc0838b17127210944a48795104601243e88a8f051922161e584108a9b1bfc66986fb1a862514442813706a2153431c825d14ba184468d837d169e236c5ab454d8de61532442c6fb110a350a5c1c6391619256e05f80c505292216379854d0c721c222a6c8f5000b1bec0028d43000a1bf42a688850de6255c6b38950910b001453a8d2e8a9b03b41c686e30a9a256c39e85210b5a03b43558005071a1bf437f871d0dc21f3c3e6878b104225f45528ca70ab62e0c379888512a12e0e6828b8114ea1b7c46c821f0be20f2c5c148858de614bc489888511c9256e00286fd0df635944a5895b14ea24d46b6c52f1851359600286f31aca25926b5c1071431359600286fd0c621c242e68b8194ea24ea4f6ca75126517362978950800b0e3437e86fb0dc21b8c4ae894f01da259c00285cd12aa27b447c821706be1f3c3e6882112fa2a9447183cb14ea24e455c8963128a18cc21f8b650c2a1a740228ca308212ae636f8b8093db0d4451f8967079217344aa852101da0e3437086e306be1f3c3e6882112fa329c2ad8b73143e258a2dbc521176e2dec0e985b713da2fb2442c43f026e2ae45058885020e01640e6813e943f1b7c38d865d0f7f18ac2f845cd928a259c07686ff12221bf44a786fb12ba0e34134813706a21b7c37187bf11f20f2451f835f14ea1f3449c897d087e14a450f8a0b0a0a258c021862b0be2197438d85cd02dd1efe076838d0dc63592002c0ed0dfe244437e894f0df625741c686e3000a25543df88f91acb085c1af86fd129e1bec4ae87cd12fa09a409b86df14ea24e450f89631703199c3158b8e8f7f251453a89390a52282c021812f0635001607686ff12220e34134813706a21b843718521000a299c3df88f90666258c39e8d651702329a6b2c9450642156c2b28a0111c6346c65147bf8a420c344b380ed071a1b8410b83ab15062c043e787cd0ab6158c2b2855d0f1620843df8b7b151a238c1e58929128610b45c18ba8800b14844b380ed0dfe24441c686e10dc60ee41f0800516862c9447c821706be1f3c4108ca70ab61c6a002c6ff1222259c076838d06a21b84371800511c62e04552400587c20ee41cf823b080605b400282bb134d00164a2800f00092e0641187d11701001642480050635298653a8938943f10fc294863313ca13245308d6512e611bc2178493143e35a605d80729acf18dc295870895572aac2fa4d658c6613242334d6392ce255c29589509ac3304c4b24949884a2a324a2c9491289310e2c18c4293d72aa44f586ba979b12dc5e64d5f8fd20eca3a8c7510fed35760f6888a981304446044d5b80ea0a32084c43709ed033e08480ce96db091c5b647a78f4e094a3e4c1410f922b0a6acc20904c5252637989489aaf085c1b14d5580ba1d943ab4367845e0d9a455c3491155354e1f0840a95bb0e1c56e4d51843e0e1c13f49918bbe10dc4c88aa89a9f0e1c59449a5870e2692694c21f14822e5a5c3c6671a5a18745c34c35876e30d44fd8d289a9b) (q (ReplayFast.packedGroup 6 0xd8429ac97f1571117e2078739017a0b0e2d180a480ff19a403f82d0829b001402288d111761b8437189690dfe1bf4488894f02522984533845f02de23e41d58223058614442988939084a05345898323142a0d82161c223000a011446886ff12221bf44a78a6114ce0eac094845f11761b7c371837f02ae054c1e78b13009201ac06c806d11e60e041b08939047a1f1c3e6862d0fbe1d644be85f1148e0b0c13e445f917607d4589837e88af0cf436d432381b203cc0a888e3017a2212145cb1b12ba1bec38189690516244217dc25d196e0a52145c3ed152d097e1dd8848829b011400288d10dfe244437e8147952e253a023c1f503ca0292022c005008a011c58681470a7231a40fc814d126a165c5c885db08ae110a0a6c53903f231a41f6889316d2346c1bf8a0506fa0a2c36582fd024a191c2d38265014a132c23c800900da34620a3cb0d008a051c29985b8828f2c340028045008e1bcc3848d0f07da346c1bf8a0506fa1ce40948125060e1694052847f03ea169c63d840e808f011c0f187e10a6604a43848d1b06fe2a9c589845f088501164cf8b0d008a14cc3848535161a011429987090c6e18e430d899f15d61bcc36f8d6112ae24ec47a89130a3e12cc212821f0bea215442987d11002208456184531542036402488e503da0562022cb0d028e14e428880450c6e18c431c861b0de6267c37086e3125a251c6a189571276259447a83a90966109410f860b0646215442987d10f822004410836108a613ac55080f500ae09dc2ae856311ca0edc1e38c7111f6199c5d441478de6267c5758292808b1bcc586899f06a20a4c3848cdb0c2a01146588a1118d20fb44668cb304be1ce41bf809f03ea04840a3814d0b4a103c23b847b063602dc17d4b0d800a3392575cc7f0e11267e002899f15d614cc6724aeb933e1c243798aeb098a1bcc580c96b0dfe244a575c00511a5267e379899e94c304a450c499f92d61bf44a847ab8b2e22ec39a86a10d46267c3d58c4694b72cb44714a4382a60564093806b014928ae37086e3142a0d72514c1eb02a2287e07d80f7109117be37086df0bde214427849a988b60cb451488489297031436a490d84be185246acd1b14b627ea466c63914462c32449c52b0b2e04a428448818a26147c49947e195d61bec37f890c8edb18e432184428c171b7c3168a1c898b29fc3058aa686471b7c371893b043e10943168a4283c71db437d86fd1295011e46a86fb119900161a880050646011c681896907da078c58d8a2b0646259c191804701da25541a88d030a0200144b48b8107da22ec37086e312c22b9c1e588f911c6088c67b4495910221220f1c0050646011c4b483511a060fb45578500808f1254191800512d2011c58d895d0b2e1c0c4cd8910808f1254002832312d2011c09b86e10dc6298426289391292208c3e88b5f12ce0ea44b4859711760d4439a8a2b19621a8434d83e71436299c0f183ad11c513162948a1e895318642548610895719cc4b941e38aea078c38d85d9098a031405c867b0342067c15f8100892b12ac023832312aa22ec0768521092a2574381891117022c042b2896719e2238a24ac323095603b44aa85211176011c37086e313522d7c58087c70f9e15944c6882112ce238c4a483cb127232c44f7863b12221c144a7843f1126185424a823d0e72143c1e787e093530c8c4b38323008e12ac07689550a422e044888705129e0ea445d81370dc21b7c3718b37127225242128823103e20743e8897d108a0d7c106822311f20cac5d083e71436299c1d688e31352197433b85ef0c52258a5d0ccb11176283439c840d12c615fc0e68ba70966238c2b285c0966f32c41d488bb06a218ec21f8893092a1ce41f883e714362c5c53383ad0756238c47c8ba7165a0afc0458b370202068224ac8bb0b461674052897300de1304235849509261c6a5c0c3a91176258257bc10715ed2cb62b7857712e52c7e6698045134d2c6e4a7870112b929864a78705122209745f04829877e0e82023c32311e6011c255832306a2259c51f8829129e28ac1f68a75122224e4381852912ba287e21f8b1a90530c8c37187010e0a257448883ed140a2ba466686a112c625cc2b880ed06be1f344be8ab911f20f2450f404786462554530852101da0014191896906a21b8436f86e3147e0d7c3e787cd104225f45528ca712ce238c2ad83cb0e3619742f88b970c3618ac4b1895d1052011c58f4b038796238a574c69b14091eae2b8856b12e51e5634d86330da516de33a84bf0da512ae191800512d10c8e00281370de60c8c2db84ab12d516de69a83239ade0c8c37987950b6e31d468745b78f2a0c8c57484430b6e142c28287ab0e12072458b85b71ade0c8c3798d0f0426328c4724ae98b6e190c384852f0f2b0c8c2dcc6f3192516de6b783230de61b843718947117e23d46498d0f12be1e5410f862107da2814076896506be28ac1bf8c9d0f9e1f344ab810707521e2c410875912fa20cc290813f16022a342428bb90b7216da3d5c043008e142a3cac3230de6324c22ec45d0a5e304a191c005026e0d4419187ab0c721c242978b0d0f2a12ac68047958de600144b587ab0c722c0c19187090a5e2c3437986e1117e244c49d879501da25241d48823192e1f4420884ad158202ec4d847958de61b8437187951275) (ReplayFast.packedGroup 6 0xe4e315821b04f5083e1078241072515ce472857312ad31d62b2818698d308f43974c598352352a623cbe1185a0422622c0ed17e2145c61cc1111a9130c6193863f0db5309e3e38c1d904a218a11ac0490469304e32c82ba97fb31142784bad8afe218a0c2c18512512e6e20c85f497270d3414e8a4696fb0dbc1b8824d04962b124e0c51b1381246e088851b0b06310c55e891b16f92ce61a48abc9573039c55bcab706c5270e28789c30ab12226073888894d71a1431185fe80a3014459c4a459332221c6a7487f8bbe21fc53e4991807e00f4301493592a204a446941a7834e1e7c374837092470d243878b9311551b864e3898d0d12090c53541ad938e26340d781ad148a0dc2143c4290cca2eb2112c4d70dc103961438224804b039401248cd862a248a01cc61f1199006601c8018900f001449a46818e022642330c6610d011e4e3818ab88dbf144c36f46cb8a261b2a247c48d091e1c6a370c6e10f25182e0028b9a8947128c40344278c5a182a112c25d04490096213802494870e1c52146ad8e7a1ab2491c621124517ce28a85f293d7188c4f54b6f87b62dba00cc0a90031106620c8bfc926b144c49a44c58a6613124c8c61f13211a063888680967b18746a049d3800a274a444c00511110d1e1a38b3c9573188455c46cb8dfa1b2a515c705145530263828c0895bb087c56e4b6d8df62db25dec62717791cbe380872e922f001448b4c0b9a6234fa5d0c3bd174104263808108894300fc2504abb8e022aea603c1f5181521b6002886c90cf0014433436787820d9a54dc2ff1ab104be37584f08087010c09780a4936714544bd89b315352fc61a08b5e97c3145454d4b93872a0804128428389da1bac300422584b20a0c027c6d90db619bc354402580fa0894027802517252f56320832719a2029224ac80b09292eb665f84f09713049c0ab4235895e11a2116c235045a2122537c415083217fa084c4d70a2a0422397c61f0e5d248e10d8667190d113e22788f2923b177c3108b8e8eeb00ec3ba491b9376291224bc2990595081e24b849916820c0c103475d960a2e240a0412b896604aa0c2c91d123629bc491401980321d72041c08303090f7e4e883df175a2eda5e5c4db06692eb641187d115812e8633982b305b92e4621484f29703158c25885c896e318e412e828e93e31f0c4f84ae98e8e1d8c02f4a8d868e2ba2463c70d0b021caa20bc41708262a344634b3d81c62eb43d34aeb8c722baa59cc05713090dd61ba8a7c852308a412b829091bf237c46e4ad7847a2b5a59bc90f1216289c4844b3182aa041c56b41ff83fe094250ac0f5085a28542a54b2981ea10b42a589b309e52ba60718ae88a9703d42a547a781c6301a251c4a509461cb21dfc3bf0f4d2c363428b8695d7095c30a45b98b0614642dc4179873e05e41d2471f8e3e1e72220c629084a110422648079612314c39441c381c62dc20bcc1c302f103f607e88068c17147c3054ae989b62b8a55cc24716d529ae60e836e949b122c01a846c933f1c3c53342218442267a521c6211652177c3ea87c3109a2b0c27385f49457091c55d4a0d81e625ea3a8c75108751e9e0b987a6933f10b42fa48e184460d8a46dc6e90dca236a46fc8df11c2289c46c496190462a823d5c3130f551c1e1de8706928316045e545f389ae10942f98ab4926b03cc6184017944e005a482c22b046620f20f5c06b03d6054244bc58309ae10dc44b84f6919b177c2128c270be9225e2128c3891270bfc4a047ab99320a02383c7ab0e0d221621b88d88f570e14104839e8f4f15bc0ce4707870a0e7c17f82648dc7160c4a846df8aca03cc59846cb8b063162250c4a1112d19a6218850e8c1710944268979043e17d430587d30bc2178c535460b884a21344bc8b3d153117be07c80fd109116e639e8cba8a9b03dc07d885c8a6b041c67d445f81ee03ec41e444f845608cc42440cd97e203321b6c0051a8a2412161c04902a1016e2278a4d00b50a2e161873880c323ec1e388e4808b00f43d34005800a0114468806105150c8e2668b38829b097465b4061808a259c002804511a222ec0a68cb1008e16e44888705129e018428889df127210941b683f107ce286c22f80d901e60c8c471812307962f542a6445f808a22ec37086e309de208c3e88ac311e62c5c20883a907921c1c1b0436d808a22ec00288d1029a32c402385b912221c1403089df127210944a787ab12aa102c506873907920f2c4b185a309fe23e447186670c52029419185650bdd01861a88045000a23440a688bb1962011c2dc89110e0a253c3d589550dc6117c1f88a1b0a6a048c1b688f3162e290c20880d907520f241e588f911c6040c111803306c201843e7863b10422a8449c436d808a22ec00288d1029a32c402385b912221c144a787ab12aa0d4422f8a1b0a6a041c371839d147e0db41ad835f07520364020815886db0f3c382894f0f8e1f344c6897d06da182c11e8939087e186439985048a6b001402288d102ae0c8c05e806b00da1044479893907520e7428f84251455117e02285b912221c144a788bb000a23440a68cb1008e102c2078a0d0e72117c1e489630b46056447c8b1701b223cc29a8ac28b73011445d800511a20534658804702de23e411189610796238c1d48ae912c60fb420786e306fe049458b80f311e6))) (q (q (ReplayFast.packedGroup 6 0x343a6c1c3ad06c136061c38c1a85f310dc3808b051a422aa2060c40b05f206ec06080a48fdf1fbc3364d559a4e258a1b9c247070e0d0400283731a9e06c453c8d5105d202b46aa4917848e177c1c38341000a03b448b8ac118421ec4088810f0f8e1f3421c898f0eb21fdc6568d5100a61de26bfc517160935f66a28c5d03ca0c6a157c337161d05e600882af001e05e268ec047161e260444548bb917634726bac8bb1ae935c645d8d709adf22ec6b7414b9176052a6a2c8bb1a892e1645d8b849a6322ec6984d4191763502414c8bb10510a2e45d828a98bb22ec62e4c31917630c25eac8bb17a9053645d814c808f22ec02342fb91760bea4a2c8bb12892c5e45d8b169a1322ec6844c6d917631b2536c8bb14d933c645d8cf0890f22ec2434b5191762d42256c8bb095927be45d89ee992f22ec64b4a59917629625d3c8bb174d2c7645d8b1c94bf22ec52f432791760c9a10cc8bb043105be45d816e863722ec18d447b917611ea501c8bb140511f645d847c88eb22ec23a488d91762232589c8bb162527e645d89f8943722ec50d49fb917627ea402c8bb100926be45d89ae89ab22ec26a499d917626724c0c8bb1301219645d8864814b22ec0524d7b85f2098a498c3af1261355e1d88d569847095c3094bbb80762eea3cfc5870f3e170a553c0e7184519a655381290a5a19a253ec641099a29f26b9c63514b930d661a850a9ab31a7c1f7873a8bf717ec6b94cdd8bf635624aec5fb19b9255e2fd895683ff07fc4ae4d2b9a562572531ca6312b9013e2fd804e99e733cc4ae4b7196e22572148c29112b92bae575895c91bf17ec46f47078bf61c1a664ccc912b905360a6895c963717ec58d4aaf955e2572478c5fb11e10c8e191895c8fc317ec3f041e38bf6078a3cac79512b9097e12f895c898b13144ae490d921a257217dc2fb12b912a6254895c87770eec4ae48938bf6224a286c50d12b90b26164895c97072e0c4ae48b391662572518ca3112b92be657c895c8c2f185c4ae4ccb99962572243c48712b927364e6895c96c72d8c4ae4a5994b225725b2cb6512b927964f2895c994b32944ae4c9b99362572648cc9112b9206e40d895c94bf297c4ae4bfb97f625724d0c9a112b9297652e895c95e32bc44ae4a0b94162572130c26112b9096e12d895c8c1b18344ae425784ae257221fc43f12b91a7634e895c8c1318244ae46a38d462572350c6a112b91a5634a895c84bb09744ae46478bf6191a303c60712b921962fd88648c6b18d44ae46398c72257231dc63b12b919262fd86488c6f18dc4ae46338c662572240c5fb090109962fd82648b4f17ec2d342678bf6099a30cc61912b9184e309895c8c2318444ae46158c2a2572307c60f12b91a6e34d895c888b17ec22246a98bf61aa2322c5fb0c89110e2fd844292df25bc4ae46318c62257245fc3e70e6d1f261c587c8917722ec37988be9af30ec46bbc9a312fe34b2506c3ad1419124624884a6838b034c0e24d75877231742058337130135ce18486a89ae301c40948b1113ea011a6b7c3c9111a1e5c0234d59934e0f841da8893073d052e023814b13e9352e5cd88089a932c2465386bc962314c45884d458822102c19889809a870f841cf4d31876e35040f78ba7130234c26a0c40b1a821042414c981014a05b44144d41867a26024afc0f306c125764af86f312b90a2e50d828a993f0f2c64f4cdd899a028432086d919ba324a46aca7111a933e61dc8cf8809b0c5402646e187b61b824eac70f13a91b760af86dc9a6b043c0e7813e90a321445a4491b8e7a246a67accf519fd34c619484088f1b15943c64d1d8822102c1f58b16938320744e04ab989f213dc086875085e3075c55c41ff8c661a5436a41c58aae071200ec11101da0d0400288191046263441287d10ebe34341b98b0506be050409f8c5905e22f2400e80ab1356027421b87a903fd346e00283430e1e0cd23e5c217062a0d843e582d098f7048c2854c5d882210240fa898092631c3c1cb8a4702ba057c4984029805231725a3c3ed168e346463d8b6919de011a68ccb470e120dfc0a58125135e103a688c437130d33de31e8a1091130e1c67b46879a0604444444489847a219a135c66b05a212242fc41ff84d607fa302c687048a18125fcc70f17f1343e10b827a95571cdc180865a94ef177c212862d155629da1d3c0e7074d340627e8d3e99f7083411188f7052d270642289c099ef2b0c3e6897d0eb218b410f85df184229dc22485f493ff27fc1b04cd38a661c24318863d08862a9a668c31906222742666c4cd0db10aae1f182aa8e570f641cb81af0e5532fe1a1822307560d6a65dc0e9074d0bbe1eb839505de1ca265bc361109e1bb43df4cb388ee11fc33d467d88ee11fc33e485190a22f82658c4f909ee045c2504393862a0e4a655c98f138e339c108823d1529329e393872d05d2314a438c135180d1a460d9886c8503087c14044a5894a21c434844ab8cf212aa490cd4912f50dae1b58920987330e44bd4b9b844e32aa274c5630aba13a45cd4ca38cfe1e4a64ecc9d124e289264ec9271201324e2668a88990f088c5514b918ac62e42483c3410686241a60fc5210b8529f6037846a930f29f460f898698ff17dc216874895c70d0c5714c778e5e24da517cbf10f8e20944c68341145d255e32c83030b4d) (ReplayFast.packedGroup 6 0x176a6fac4cb0bb937ce12b8db69be336dc2868def847a041c56c4d5f837a02920e5c477098617640e585aa901f357c4074b45815626aa391c5371689137e26f811509f1194605881dd0b8517f64e385fd0876305c3f8870b106917f639183350bfa194421d87f3101137b643188d2864b0c940234deb833a00bc0cf40b18162170a2fec9c7104a160c37584f70dca17f460b40b1816216fa6f4c1f9081d376e45d8ddb03d22c5c2044de78672376c20441df827e077c0a0444189ae10dc220469384ba269a0bac6930d7d04be6c68175014903c6078842d025e088256cc00515b1323e5628c8f0ee137965898b2b16a136ae37a896892ab2c44094895513ed284e12d8a1282d325e4426816881f303e40908daa8d4b03ec07b86a49a4b14ac2824bd79a4a2f5c4d34de3820e282a6dfc5291b7d37864c0839e9b7f13242cb8dbf1ab237042ed4ddf86762572566c64106722b32572c0a70e052aee13d8ae51575137626e84f89bbb2c5c2074ddb962607ec45d4dd98fbe2df26ebc15f02c225da6eacd3f0c1d2a261978a889ba70b8c16e80b51b9b06f46e64dd1887e192a6e7c43f1645175629485d4905307a40fd80a4856f0ee4641857b056e20a22e9c4cf0ba636125c2c3c717091d4e3ee8a3884cb1d4c1324dcd860202926a4c6411a91372e29c87089b930ed46a2840903f626026e3c12903f2055c6e2c06d16262a5a6dec4c90c6614a421f8cb11b7a17742378b21005932c60fd81e91961370e0e98bec90771fd441d4b37800a0d0c1ae87c7131a2f8c10e8abd188a26dc1e881df8156077a54ac343000a0eb407983610f8e1f3c4c789c710421b7c276894d0dd61a1439e860117f2084411e8a95166d352e39e8c3e9287250c6a54b7d92862df25e2c94317890dce4a18372922f250c48b40459286011200ec9430039060e4a1818299a3250c6684ca79286329a498c943126120464a1881089d3250c2744977928625da381c9430e0501464a1805087bf250c1ef477592861dd200cc9430031314e4a18c528833250c20c41dd92860772112c943044917b64a185ec83e3250c0f8498992862622676c94319d926164a18984819b250c06644dd9286137235cc9430d712f7e4a18bde906f250c41b41df9286077a5e1c94317852f464a18bd08edf250c3b749d192862742437c94310dd2b2e4a18aca9753250c5d44bed92862fb2239c94308e51d164a187448e9b250c3a64835928620d2407c943101d1de64a187788ee3250c3b8409d92860272497c943125d24ae4a1892a9013250c404475792861d5a5bac94316e929464a18a509523250c5484ac592862b124d5c943135534062ec8d010bb92f0626185dc967f2f0426b8485167d0cfe0fd8b128147028c19f4d8b9b1608626e0c1e9014936fe26581fb0bb536f621f852908cd36ee2678a1a9b2b15c438d4d4989921b6a658c0a5135e1a7436c4c398a6e07e42ee4bef97de35225bec3af1b29245e3108916945f0e2451747038e062df2491c3d512451c163828cb0803b0e2400e468786a21a1a43fc70310fd0bbe38782ee8e571c3c3954921871230e20d4c3891241069e0d481a6884f250c21346e18dfe1b8248dc6ff123506b637f81ac9487087c5214c438dfa310a1d3c389074d18163128604990f199c6434c4587123112535c6fb14d533ae3208cea99f314c467c42af83ea0aba5fcc6ff17f1275637f89d49a1b0e246864bf187122fc24aac0a1008d16b637d89688a7b16b429e45458b5a15122a0c5ad0a8107f62d681fc8af716b42bd45798b5a15e229fc5ad0a7d134e2d684d289a316b426844318b5a10c22d2c5ad0b4916a62d685a88bb7176c4aa45d98bb225522ebc5d712a917562ea89548bbb17744aa41f783ee25520fdc1fb12a9079e0f3895483d307a44aa45918b2225522b6c56d12a915ae2b5895483f307e44aa452d8a5a2552294c52912a914de29b89548ba317444aa45d38ba62552267c4cf12a9132e2658954899313244aa45998b3225522cdc59b12a916562ca89548b27164c4aa45978b2e2552261c4c312a915c62b88954897b12f44aa45758aea25522e5c5cb12a914e629c89548a5714ac4aa41f383e62552532c69514c936e61dc833918b936de21f8614865b18dc297832c9b6b18c46488cdb0e11284631b8a10973326645cc8792928f2514533494392861bcc4a34d7d8762268a675c33915d930d662c8cea90370ed46be432d887e206c0088c34863f0cb418f80a48293011c12c814913e925be6c3896e9b6733bc14542ab876a0aaa6d8c64119a936be132837c98db31b420481f5143529664d78a589b5b07d452f4dab980e2c4c1bf4da98c7601c417d4da78c6e1c226d2c25d15ea368e5898aae9b4307b42074d9f892612342384d9d847a18526cdccef014936663848cdb0c292d2610d8b489b17362c689c1e5135d33e621f8c7a92ab344c4aa4a6d877233e41f0823b08160c94536465b8d2a196a6cbc635067219bc34a86d49b2b2e4c4984aef87b61a245778866978b05140a081d5158909464558a3904a2042c5e24d9386860eb41ad4d919a7e1852098c1311b1f071c0dd840c9b1b26041d04d8b843210241f480469b130ee462e4d87955e01ac5894d859626103a46ac3ed11a923861d888e093270c3453c439b868603d407980e30006264c1cd4d0f862a)) (q (ReplayFast.packedGroup 6 0x28435581a50c762e341b384a90cfe1a9c32c865512ce0cac35583c905c2376c0458dfd13b90696195825d13e60a544da837d162601bc6c8407591e609744b1863500ea0cbc6d289f3136a069203ac8f312c618d412e8075169e0c9c147844f136a18d46d281a59a7e297203ac8f911e60a0c03a413d957e08e203ac901000a258c31a825d11a222e469e86931b4a0ce45338939052a0a3c5978aaf07560d0c29183810092083403a83cf07da041c1b080a712d21f1c3e7870f0fbe271c3c58821072e0e5409e81a505360a843bc883f10e61a3c3948731167e2efc2da858c87071b7c0798a0e85f711fc2d242d596fe259a141c01711e508ae2c9856b0bb108160ac80bf0bb9078e53e803517a9066e0b0815d13a1064e26986d6829b0194564414987d60e0a07cc3430335005e07c86f301f2052400b893a829305240a680711ae2190c29d8445149903e60c98269029203e42278901029a177c00b89391ae2253c26b81e3143e08141148ceb11f2258c696884b04560fb41f089691a36299a115c19303c6202c50f41e3832607b40a68017127235c44a7807105061c8c0928b171b422c4c1f6837915ea25a44de8962832709a40a480f9089e24040a685df002e24e46b8894f00e2083447181e314ce135c079814b0f8e1f3c68d882112d21b7c1f6819283c7052407c83e111c609a42278017127201c459382830456078a141c9f5008e0542115c017127235c44a784d704d2052407c844f1202053458d81070456144c2c186df185a13e2115c071032707e429b896e81f3005c49c8d71129e01c40a4820d01f2048448089f5008e25740a880d901ee238c36f88230fa217440a5c3431b05005e0a4820d029a111c2218017025229844fa8283140e299c023815702a21444299852d01b200cc49488b90bde287c42484951202238c5f98de518c20f3c1f5800506860eb42b28969014e19a42bf83610e1e151c3e387cf0fbe271c41083970e6213cc0ae868b0d1a10844e84017829208340a68017020e064c288814b129e2c6c16a41e391aa25a20a5c017024a064c0a5814d162e2da40f18511020e0524106822b05ab10dc5828d21045f177c30f8a1c8457064c00b853902420524106814d120a10942ef861f11fe17d44298821154223746788950832721f40c981f50df1064e0c98b1312dd064e16a82fb0292056406c8017024a2c5c106814d026e2da41158cf1032613ec4a941938b5a064c2c1894c8457005c0928b17029200cc09084470b9e08bc115847508bd173e0a48033002e048408145ad944e254222fc4d1012e2c3a17dc159002e049458b8b691916053406c894f12d2160c62342d582b2005c0928b17024225bc1bc829505aa379c31f84cf135217740cb8b5485ab052401980d9002e0484223814d026e191445d86f502061bcc0cb85d70afe064e6238934802f27d4023828302ae27d4023828302a203640a68017129e064c634837a8327005c4a782fb13ea011c141815117e625a406c814d032617cc4b1419396260cdc0a489f5008e0a0c0a880331bce174c58782d5032631da17dc017088e14f200bc5110506005c29c428382920a140358b1306f5005e4fa8047029a054406c8017067218fc3798295047a1cbc4a8401797e60e0411e80d91432299c503814d002e1cbc4a94017829a111c0a48033002e0bec2b281e301b21c3c14184370883160c61740178d4a117c07b801685f7237c47342838aca05240198447041a053441e894d12a603e43118a9511fd05260a688d5029227ec11e8255127a301c0ab815101b2110464f89970506117c4a788dd0a720bec2e78858850724f40a48c0702ae11044cb8c9f02a2036428889fb04aa08f446a814d14c23794299852d152e299c2d6896912c628a46fe83cf15021a1431188e3113222742b28979101a0a0a4cbc9df132e24e264fc149127a301c0a889fb04aa22ec0a68339081e36c414b83e10c3618fc06c83a9127217bc53389010bbe10941a189ff04462b4c47c4441829224f4603815101b2055c4fd823d029a11044ae85390e5e24e263bc0970932072a498cb931261301e4fd814900d60a246c2495d80e214dc0ab4441829a052445d88d50882301c511895d081e0ce44b1495d96260ffc4ae8962980f110427a893d13f608f40a488bb029a327c58983ff00d6301c0ab829701b214f431f8c76993f0dfc49ec9fb04b224f24fdc149117637ec58b83ff070524f6092837914e20292220c4f511aa05344fd8a23110226f449e84b3088225ac2b28cf111cd0526192814892df25bc20749fb829a23544de896892df32bc58b487d80d61be658989fa8ba3286453342fb929a339c4a94233954223920cdc3ab1a3d053612e814d0336361c146419b9b0e05344b7825d14be02840cd8aaf01f208ac1198a7f07da38020cdc2fb0c72083412e8a7f033608a40a6896f1b521be44b18c9f1c0d066e12e8a7f155e0fb41c0812114be07d405082fb0c7208340a6896f0d2636a47008033006208c443e81591c061a9c23c847f09a22a142e8819b12c6381e4808939129e23e44718e0581e62142701c25d0951380623e86a7095137fe4818c8711f527761b6888112d2238c49c8a67129e1c3c2c18565096627726fec9630e7a25a26fdc28d029201ac6c241f783ee079c0524df9899602926fbc1f70996) (ReplayFast.packedGroup 6 0x1e9c07a88e50ac610644a28d370f39159e31c863f144e25921ffc58307fe24ec064891309ea04dc431853f1056322c384880d12ca2ad431c43ff89ea032414989130c86288c38488d312b2144408883ff0b06293c417875f0fba32ec51c894711c90ffe32187090a22288c46980c9122622f44b58c9d145e00741d486df12622392064c3ff002e234c064821311c90ffe06489cd0e02239400b88d3124e039c1ff8d270e120ce416b85110bbe135c4de896b1362160c67185d312761b6c30f85669363005c46980c9139a1c04472892701ce0ffc693833905ae1c2428884d7137a311c49d8ddf1a2a2c4c0eb89b106fd26f61f68b690e722fcc0e6857f1363041c61243ff8192239400b88d3124e039c4e687010bbe1874568893b12b2345448d86df137a299c40c896b131e2f5a09ec9cb0dbd03264f7813d163e31c40be801711a6018464e83ff067203244b243ff993a05f4030813d163e31c400b88d307fe103c5958ba687ff0d0c1d4870107da25ac38782230bbe135c0768a2d0f4504f600b84f50c7209744f783c3078e0ffc5b88b2f02790ffe1ff8aae8f43177c3d0881692370d0c1d68c0c8bd703b42c184d70dfa148439e891b0222218c1a0801d043a0f74612882b13720d7c27784850bda2edc0ed8833113617ac5f749418fa21d7c56089410289256e53a8c9c8fdb1b6464284d312b6028405f826793ae099a234c4931b3e181c23445738fda15c42b947ed97ba15d43f649558b36176a330c5e50cc11fd622789b10e711e06094837f12aa01b458945fd8b06271c4128c1711761cb437486e70bfa13da2f3c34907aa291a08ec11d17761e042f382410fea2f9a4f9c5e7048232e20b7c16f050527764ac88e88b4f1c0421b8825131e306408442fb8b4e072417d404f809e1692243c63119de326c52c8486936b0ccc14143b5876a0a0a4d8c59b162d26a604f81e5039200a24b7c74717a1254e39e8c16929733bc4328a710959250602489b0927b24044718a67129e0eb41c1493595fa0ae417f86109263325c68449058de6239247fc3c9050523ee2ef84250852089247cc7f3030523de6b28dab04d21bcc01148e781ce238246fc3b50792246202dc7ff101a016a46ac6630cd620d22a4c5490b9122ee2c08c4c8a9315242e3487d8aba13aa439c4eb049f136c26c897680b7093c02d87670f5101d603a8910907f0ebc3878b5b1726375a41ec94b09a5202e3e8884d16b11ff618b8a528e5f0d4428088d08df30d44352cd0311a1149629288d08d1f0694488468d976e25da334c9ab07b61c0a192c3251ae9196612d8aec836f074c1ee81b68c470f540668a388c070d241ea870f072e2ec44ea45ff8a6e07e40ac45ef9052175c2ee859b1bf109fe35588f70c821b520dbc10f035a161c0db401b8036008413f434b86962f2a2e8c40b0ba210221f5c1f90a6e371c205841107da0fac58980c51bee1ff42ee40c1818210222e8c1e9135d0b5612e863b05a9173e3258dd48b6b356441485d88a1308f45b5825c849f17fc30182f3049d13e631d8df2895316043868941190202c43cf81dc85070a0c47d4495848e2b6222ac56501d22e92210c01d12910a0e37988f884ab0d2449841a5944a008a072c1c917e502ce0a58a66804723cc14180b3034a12a40118966819303b407c404f88fe169a011c90104b2234401180c911f2013c22783ed01c9013e0768a6d14ce032447c825519e2238c1d6834304b2013c5b4899b095a030c05d86db052e331c106859d057f0e0c4a7404f81da29b453380c911f2095467888e304b20394027840f018602940dd81bf0aca0eb41a1822302960e0c3e7894f10422a64287850908aa24e212ac3430c36190449c85df084a117a072c96914da299c67888e3075a22e449483cf1626029c6ef8421127103261e48ae70cee05bc6b28b131ba6030c0724023804629b4533402392c6234448080ed00460fb457380f911f1008e480834312c62344076800504aa096411e88b912d21a1438784f9079e113c2908dfd01aa0afc42484950192253c26b8c17114222643e889790f3a0d7c5db848513ce008c54842bf871e03b407c8ce711f221841e482bf0fa2238c1d68bd289f3240446880ed09f1113e2278dc1081d12a60d280b3050623444798a25120234f41be83cf07da0f845338967095213e64b189690e1e24041a18005117224a42ef861d01f223e41e48ddb0a4237f406a8a811142226444e87d112f221343ce880d0a960d7c5c885ed042a2aa411244a987c2299c1a18b1315ea33c449c85df0c3e1094471845f075a23e44ff816f079219dc1068dd288bf0eac22dc22313fd113e0fd840e8843039c1a185df0446187c1b080251bb21f1a1b3c6d90db619542fd41a581660a0c46888f306720cac4b188f912ce0d9c11e86f7120200140d28d2d12d2212c4c78a050cfe33620e0c1c10ab10d9e4798b4f162d06961a88d2d0446215453687d1034a299a197c5950bb102ce4798327016624e2193c25d0c762abc16ac3eb16262c5c57941a592020eac1a18cbf06c203540738b031bb502ce14188f300ea02cc47c869314ce069416a42d38f9e1f34410897d198106961a18223075634f45588c868167368c195825d08b60e040d289b5109226a411480bb0166082c19382d300810c9e56982e2834b1a4c12e837d07da))))) (q (q (q (ReplayFast.packedGroup 6 0x121c072837d19de09920f1c09f192629f40f18d0686cf0d9c20749cd85ae0692070c4db01c213b24e0c9c1182123ee21688fa939718f4266832319461b62439cbb90bf22a742fa866509d2178c43940eb885a03ac54e493599c630a2141cc41123900be017828286670ccc141420b84160a0a0a6c14d05050b061608934938b0b0465948df91be0a0a103c207050526f66e4828293772a2414149b1970a0a0a4cecdd30505028e16080a29037206c141417982f20a0a18fc31f0505266e68e828285230a44141497f95f20a0a4a6cd6f0505251e66e82829287351414142ab85560a0a33ec2c10cf912ae25582828847108c141493d8582304a498cba105051c1e3838282801f003c14147918f220a0a338c6710505248657f828291f32b9c14142bb85820aea46bcb1d0505222e445828286370c6c141488d96e60a0a431c88d05051f6e57d82828faf2d0c14147d3933a0a0a3cbc79705051f2651d82828d0f0b044f4408b81160a0a044c08905050ab6156828286430c8414140978582025a159c2b305050b6616c82828ce719cc141467b858219ea046c08d05050cae195828281230b0404840958582025215cc2c105710b7e16f828285c30b84141408f811e0a0a33cc679050508de160823684730b0411c42bd85820af216ec2dd05050b8e1718282879b0b041e646778cee0a0a1dec3bd050508c61188282845308a4141433186620a0a1e3c3c70505014e0298bda87a30f3c572898083ab14b42eb401f89ae03a41a48369075a248434389b703aa073c1e8801f1355129e29c85db0bae1234253479390aa208c07987d2864b351c67342b587720ad46f0413d8aca160c09e42db864a3622017c2db10ce2b641e781071aba222c0fa89fd00ca00bc0aa475d851a0a3c03886448d230bcc17a8866836b06d4348475185b60a0a378c70b17e90c4e18a8313094903460ab80d102b1006e1238793043e21843e887dd0f6a006c56146bb87720e8200dc01b06e518160ee8b808bcb011c20743c991f210f2199c67907920ccc1038b7289ef1bc427b45d395961dc22d3c3151879153e333854e8ae72c4c204456d887e186226fc3490669117e2c885d688b7165c4cd43e58dd6138426d84d9128627fa1acc5df06b10f06643897f197d0efe1d58d76874f13243198cb086b32aa42d3884a85531bcc46842758686117a139c5df084a116a124c3d10492219a136c6c505d61aea116c6250d0a12cc25b84b10b06161c35c85e516961e0c302414392721e044a741418cde195430c8dd10c2103f62b68572810b32740a180ed01fa09cc1368ac10f9a25f43e788210f16050c09b8275048600f42908bb7028a05045c8841717ee2dec0eb810b17da1dc44c285e10ed610b42fb874f0cc6021207ec14304da09cc0768ac10f9e1e2c0a180fd04ea09cc316822d0a22338c29589c5028108b607e861b0e11050e11e82470c3603f46cc8ce481fb09b430d82470c5618b44b18939074e0a0c07e89010682050c468896706662dcc1e486770ba607fc36a86db165a1a7425f84cd008e25cc052840d0aa60f940e38a311279050e19981370286259c5b983c90cee10240ff86db037a2cb426480c303f9082e1e783d511be10220a1c33315a6104207ec62b12c60d641d382830c5a24e413a82730c36091c11e8269028603f411688d104160efa116cc15008e1a74308420b800e25a4533870f07aa0d241e083330dfe0da409b8abd0fae226c10586130cfe1cc42bf8583099232c420685d916763194039846a84171bfc21a84de81fb0d64123861b04e609d431589630c5a24e41d38143050608f4116896914ce0f541a486ff01fa21241058db70552253c30a843509be23440238c1489bf135c0888abd0a2e235a07eca6706920f0407e88d1077e044455e87db105a185421a8d7e82870a0c19981430992137a0a1c28312d2206c46883c1066608f43a8840d1b6e07344a785830a3604440a18c1d0f091d4614183331302133426fc6db0cee259a24dc4c91871100e4dd8730874f327431689390c36091c11e83a7077f36dc4a743a786b225a43158963048e186c139862d1272259c1a0892904ea08fc11e803d09ae100c3ae8a150ba60e9c47181ed0b06137c41787d1197e2b0c53380d9077e126c652897289bf1bfc36584df0ea1174e26481f90a6e174a3aec5110a2613240fc85d394ca17742b3c56b0a9b15c44b9440391a234f408885170f910f0e00a800b002610721d3c3b118190d661ac8247047a186c3158d2b12c50d66316862b048e09d4139861b047a0da41ac8af10c2a36dc64e8435129a348c1d38a11119d0e9e08880ed0a2e1d721accd2b126d0b0e297843f0c6e282c6f7861485270e9c0738cc283d724ec2b3896509661cf427a8d3f15d6160c28c80c90526244c26b8629084a30dc2ad856511ca0b0c4bc884d17c203641e1835903da32240f5435991a603b41ac43c387860f1c6ff41eb83da14640f5815100920194229885d0ff2271c6858a6713020edc20142c38aca239428c88270ff6293c6f68453020e07b42a682c28acf24ec2b3858309ea34fc064829312260ce464589a1193a183c1a0853f0cfe011c208840f07520f3c2e988990e621c3c53388df128a0a0c472870184460e0a2e9c42509ae032448983410a3213d414988bd12f22f8455084eb10fa) (q (ReplayFast.packedGroup 6 0x3420e2c1c50bb1081626b851510a213ac06c855b040901fe18a821700fd0ffe0f982e88777234c4a88b3912310db6533821f1b250ba648288e285cf1a4435e82e705d2219a0f8caef03e21b12014c0290ba10d9e4c28c6e86bb1c4443d43598cda11cc434432391fe05bc02383e906421022184c73d0c5d0b5e5cd875685670acc170428b8c5223b2132cdad10c508ce1f083ba829f309c5f840e58682313a030c0ed07122cda014c98103f63502010c029126a34bc010806119161bcc469895b11e9018601480210a560184379807791a622f44a8891308423272030c077005214ac03040c98552234a03bc6f30042256c46940618de6254406488f480530394014807700421bcc47a863f05ae0ce41ff89511ada24ec49380ed029e0ea40308c4f17063794119885510a61f44410835d0dde2522119c6ab155208bc32e898b19f5018621283a914961f54076892d0a420d045f887c70f9e1f343ef882112fa252467f8bb717221b9c37588e500c225141118a670c4617da0a7c0e500521bcc47a863f00ee0ffc4a8892701da35b449d833900420b5c2908c5508120734119814f170626846278ba712822584472423381da148442a8853128220846278cff13de23920a7caa9045e19741068223133903960108ce480530084672802901ca35b469740e5805201dc07286f5193a0db41c686f3117a24b44a8851b0b0630ac26b80ed189e053c47281d7123630946b58c70829f135c1c68d311362299c54183430e1e1f1c3e88a150f4620942ef85e3157100a653a8926804300a431f802106d20394355807719ee322c19c8539029e179411986f303d60992119c0470672099c1b3806b09a611e42fd8c84829f00a46458539067233dc31f802106d208cc207814f142628f43f642338052322c29c833919ee18fc0108369060a0c243f68d9880ef0394670402999ee00841b480e50d5600a4379807714ce2c0449d826511ea25ac45e892d051618c46cc8927047a0e1c21381938faa22aa03bc6f300520084698807702670c8c62e833d130101de1d48c9d11ea26643e78821046624ea02dc3d50e1e21fa014c53900420da407281f90e1218c402d8de9082200a42678b3b0bb6177469883b90aa625d42be85fb168100a635585390e12016c6f481f9021200841b4802900ee273c09a4077800e01dc0684021804214e467b8c8b0e12016c6f48133004214e467b81f919161c2402d8de90212039426785db0bba154c2d58cd3189d04ce5898c4e8213027c0e3802880b707e44d786d11352176a010c0210c62039467b87090de614cc66d86f506da183c64e867f189e005c68c83cf07c2299c084805b12d5042637986ab04c9016e387858312761cc469988bd125a109c44c4021826e0394099819314ce33dc1ac89150fc22424475870f0bbe187c64585110a66242c21284d70b0610dc27d8109188e13dc010882b069a016a1acccf7002e362c66988ed11de23c447a84fb11fe088c64e419382660d641dc8913002e064a1accd8b18a23172099c6f3026631c4134891303270f8440d8cf7134e28644498125024226bc2f280a1060e04b423b867d03250c8e2058d1318b90a2e28c889682673274355828b02661bcc13241338c4e04ca145c34319ee242410f8cd31266362c49d83a907960e0c46c426592a214cc6b0401b8c42006a099c21f09f503960998cef04ca19fc34d80e5067a26bc19c8a1b1b661ce426a859b03920dfc1458cf7193a1bcc20583a912260d641c3832286b323bc5f488c281cb04cc69780e504ca1a6c6778d6d095a1bcc22281e311e903961458c9d19de09a4072863d04ca1a6c25684cd0db619745cb884b131e272c62743238c42245c454801a851704cc4ca426599de04cc45f8a050e6e299c1e783f1143626bc1ac890904ca133c36c863f0c6204cc476834906463272132c73714360fc44d78359140a04cc13288ed0c7e1fb424342658e6e286c1f889af06b209a4145845d04c90d6631e8ccc85171cdc64e8a050266242414588c9115e2192191cd4f0faa1f0c1c38269026611744cc8cbf130e24cc1d687d311090a2e1f889af079e04cc67b8db5064631b448488ed07522912099cc9d088e0a2c69f8359043e18b4648851d026613ec5a3890a89f708bc429880110962094212843709f6145426b81090a7211342d78038826714fc28e828b06b209a409988c48a7f0a2c53a83588a3b111c1458d3f06b2324428e853f13da232a29fc28b06b2111c69f8c910a3a222406c8bbd020e0e1c10f8a7701e6012451088dc8a3b091c1c383410c5a087c5158d11157621841e7830d0fa210241d489988517117419c8c8b0c7e1bcc2438cef0516144429988c10c3e027c16b842511a603b413380bf017630c462a840f0cba0ea41f382d3120e2d7a133c26705290d662238d330672322c31f848719de12b430f84250a3a252c04f861f088e14fc46584cf06b21974618451d99de0ce4256809f1916144409b80ed05ae14fc3fa8829099e0f9c62a8c3114ce0ea432e82d317a5108628e84d708411176355845d139f14cc3798d60922f03b4610803f10cb087c48b44878c62121c384445d99ca3274379845c864736d431f886484cb32441918d3e826703941f68d3f140a324434f826517e6273c0994265802236ba072c3ed19ee30a41bf873918e6) (ReplayFast.packedGroup 6 0xeac0ea43a78cc6337a197c8ab110e2832185c4cd08ad08be468872f0a422a9a0f9cc9d0a02239a0eac3871332221c455410d9a0a0084316893881fb15bc17440b381fa0ba204bcc0512ed02561ca8397054a05842be40298b220752011c0210d56025c27580230a8e15ac44686f7012a0aa44948c9d0446057c0148a6707562f4c3e387cd0fbe271c4be810d127202cc53a822f11aa01d445187410c05043604b84eb012a0aa401080230ad61bdc64e815f111a00a453383ab17a61f3c41087c70e1e34f42a384c9021a0e9c2ef8d1b09ae07cc4a7410d904a0d0c00288b90bba176428885290afe253c26b89e7149e04342428a1506ba21ba059c0230ad61bdc04a82a9193a057c0108d3d111a088c059893905d2109429188e105df0b4c3e787cd104225f427785f6857b0af418541f38b221752059c3cb03e60bba04ac1f9012a0f2c1774095812a14b4011856b0936008444682e9193a253c49c822301e62f8441180290fa202ca177c0230ad61c6c20889af0d9e0cba04ac0230ad6126c0fc8021111a11dc22f85dd0bae133c2ca8557135e025417481cb993a253c49c822301e62f8441184110fa20ee405940958796067c6f5809482bf0084397838d0a85012e63c855880470084011861b198e012c19c84650db624e426189730c3e365a025c021198e008c30d809711e61884316893909920e9c1f28dbd0db625cc4a789af0ae2365424d85d903960ea41e282a90afe0724480814f06fe2442011c02302be012c17442738cde196c54d8cca830314b42cc8a6882bf15d41e58c828097008c3378c9d004203cc177804b034a23cc48883391b2e11941a089390a460aa40fc8db914ce10441d6827311fd012e3378c9d004203cc00288b91252193404b84eb043e00a4533870f06860eb40a587c70f9e1f343ef882112fa120c37585df0bc6196c14c839507320f5c1ec816102be138427885690302375c4e8804b0e9d1386214842d10dd120e68d84e10be90bbe1778a6700530ee401443e5899218cc53242ef804619bc64e80210c9a025c27583ad07ca0aa4177820d043e088c0d288ff136a1be448882dd17a60a643e387df0bcd0bbe04b84eb05520eb41a180f3000a008445c89290d560d842e887c70f9e1f3449c87df138e1e2c410897d16c22a74214874d106a229c3a0872b05de1dc423288f30e5e2f62232c3391a910f9601181f90c9a0f9447f89b508210f9664e8343004203cc45c892904460d842e887c70f9e1f3449c882112fa132429b849b16c22a742ad8acd085210b407084ed11e620243a5841909ae0a74101894f048236f2011c021198e25cc2b88d951a7622341d483b905d2299c64e82230686008c0fc849b178224e428880f30ba1008e01085711b2a0f1464e83b914ce0d0c44682231a760ba41d48483117224a404b84eb0552039c1b087c70f9e1f343ef878b104225f423283e501d62d8441f883507aa0f5c1ec89110ee2008c1c68bd887cb15c4446802104460d0c1b087cd12fa11943e38483117224a404b84eb0a22148c1f28bc11272346c2ef83a68a87273468144658bc2198c2f8422b81d22d820cdc39516b60a6c0cd40978042025c1158593198d08ae11585b51b761ce2115c097004215ac66340978a86025c0fc80210c7a08ac2a6866d012e00842da849b0b3626bc05286d70db61a6c3998a710c91025e01080970a8619b441485cb0b6a11942cd89af1a9223ca2e5c5430cda20a4115863d0042153204bc0970a87133c50d87390b36366a04bc097004218f4336882904561534232c0210b6a17742cb8542812f1324336882904561e540108dbf16360aa437b82690a0218f438e86ab0bde144433e833d0db61194063864f0b96223438d83a907720f2c50082e90e7e03a445288a7012e120c49488b9193a253c53387eb09ae0d0c3e38ae306ba15843a640978016025a327c63d0042193a33ec829045618f401080a50b36193e2a685b48bdf132433685ef0c9d19b61948b4c8c9f029441489548bdf132431e8021014207ec2f7822b0a9918fe2ef861f172918f634b87350d2e19bc31e86d70b3626ba31ec59b0cde133c55580a48c631f0441740ab8156077207ec17d01f918be4818c6311e9189e00286ff11f9188e4898add11e917ee47985e980423552277c6eb0bd213ba2e8c42506c227fc3e786eb10422b522d7c0f311c116b63e8814a8afb11cc3dd445d80e22bb4148825b08ba280a09cc13912ed14fe342801a84df109c3fd862b0a3e1094259845300ae113444c88430faa0e1c13786890d0614fc3bc88b7131216e229fc73d000a06d40d38c6684df0e1c21387fb0c56147c21284b308a6226443b87d5043e1cf40028d4d187e22ec32f866504de33441ee8866898b18dc49d8425043e0d0c30d892d000a03cc1d689ff02961bac2f185e10f8e1f3c4c687df10422f8427889510ad21584262847312261eec1c385e7150e0a92001c64f000507b60f682e8840b297c262820512a10106561899901b20ea40ac804102a514762c185130d0a1cf436f813d03b2206440e81d1138e21144a98a57178e0f6c62942b180d60344158451b8b5a24ea1d2c8910749006e1c3801a8a330cac27bc8ff082113ae6708968878f0f1c17444ad9a6a0b9c5e28ca11355121e0ed8ca10289117e2b5845e801f003c174445d808e))) (q (q (ReplayFast.packedGroup 6 0x4ec1de83d79a7232721dec43f193a253c1d88700841318cc104860d0afa16dc00a42b980a218cc30780510c6624340108695002a12fc33a830b0d4e1b6c4da8615047a08246f0827b91e6299c1eb891080eb19fc0288023004210d421f83bc80cf0144319807504f60ae4652806700150ef61de8b13099d0ef64a78a6712221bf42c186cb07aa100a033c051097e18cc33a86db136a1c6c24c855b0da61a9c185842f0aee008c37b82370c2a10d409d862705fe019c23480370a22036422089de85ff00843558c9d11e613c44a78c2b122104ee02880210c66008c6c58b1305520e142a081d70a0203a40838471009204ec3c387c303e50ae631983bd099a12fc00586950cde15f415b86d505fe0ae44da43bd8c66008c0108a65001619d421786a70db61b4c6bd860d1b161504233427b80a20084319802313ca10fc00584bf0cea15dc21786d308d6119c35386db0d3a01240338511136a36dc13186f7034a0aa428080e9193a28fc0eb83b1156d01d6010884880a301441de827b193a11dc01080230d5623cc03a8339068217bc35386a909a60b4c06184f68bdf0d0419c80230042147c212867705a60f2c17783331a790bbe33b82230cba0bbc1a8c34115820d841d5815e85a7088c0798a9f0762283a13dc3bd00a2043464e802100460d4416986a90d72147c51f8a75154210942f7827b11a11ae616980f30d530f2c07e871a85a7197433b82d308f303640108d3d084a03cc0f68ca9079603f442a8d8b033a1f441ce81731506299a169c677044619740118021084a147c53a82d30d5e23445618565122211961e58d8a88a305cc11d433383da1042028c6ab0ad20ccc337802308f21a54232861b0dee365c0108c9d125222e44798a75084a1a8c28f8a3f084e23443d787fb00a22a64411827b903e1f444be8ac30bea24442288d8a80a3008c28f84250cde1a546cb802101e6038c1e58d8b073a313c1398435160e113425786d7061a26bc13d81a300a11a9e31a8a8a877b1aac2b443338d5615a464e802112e6109401180210cea15dc55080f31046207c3e8897d0d4e0ccc1de888d136a123c24c86db05c6186c31a820d0bea1bb41af881b0e5d1a9e01186750aee2a8441187d101e6088c0a585af02bf1aac53383b90266057c2784577879615dc38d46a38ab61594350c3cb0e351a7e3198ccc8d37022c0cf46818f8625e4524835e8c7f15fc0838a308a2b087c5208ca887eb19fc34283f50cd910c628581c9086113ee33f866c884705c421144b580ce03ec0ac4437931e346c17cc48d04490b5e333822305a62b0208ac51509f610dc17c86810c7e045408b824d096a0b5a295c52b09361c243b6850489ff0dfc27f867c811f023c171457b893634920efc3db03bd0fee1fd867c895b18f433641fd81ce12b20bec17d03f90f360be857a85d305f41e6410382fa040a049c17d012502460be809081ff05f407f419983320ba20cfc19f05d106760ce82e88aeb15d417441e183c20ba2045c08b05d106460c882e8832b0654174408d811a0ba2043c08705d103ee07d82e8832f065c17441ef83de0ba21dbc3b705d10f2e1e582e881ef03dc174408f811e0ba22bbc57705d105ce0b982e8831b0634174418f831e0ba20b6c16d05d105c60b882e887fb1c741fe44318e3a10c22d4c71d0b511a5e38e86a88d231c7435345ab8e3a16aa275c73509d519f639c84ea8cdb1cdc275465b8e7613aa2cdc59b09d5193e35084ea8b43168427543f787ee13aa1f8c3f109d50fbe1f784ea87f30fe427543fb87f613aa2cec59d09d5168e2d184ea8c931a8c27543e787ce13aa1f6c3ed09d518f634f84ea8c5b1a5c27546258d3613aa1fac3f509d5066e1d7819a803f145c00f4373843e0dca112c6eb044917ae1c485ea84ab0ebc12a41df973e077a15bc2b700450cee4c886b883c70cec0f1422d8df608b2301c6fb0f41016e1a4805a89f7187c27d420788f2081a065c32b133500ee01d80ca85270e24149413d8a2604f2253c021094d0c4e00b894685d70bac18945ef843e1e4a00ec5170039069e37f81a6877f0d0c1df431f8aca0c7a1d3c711074d04260de810880ff0ec403f45d594ea245a2a7c62b0a9d169e31585a6891b1bec4f94469891a11a22e5c4d910f90be628a82f88b6b14843c641ad87ba06b2242c38d090912561c38494866711e4199459793ba340a2c9c635142516461da8942856b0cec649402b802e00aa0afc35102bd028605082b48afb19bc32d456f8042331a248c6f5144902e605c8490899318944888c9d01e613222b4c939004224da2a6c8b9004222d22a1c59309d513c64688021119d13864948021124913464888a5511e5114637586ed075223fc1e5822308a20ba20c3c187031601f46eb44cf86fa03041bf431d863a1fbc3e2445b927204342128aad04f5085e07981a5042e13ac4b3845b0046253c428896289930d041ce8217062a276218fc0e903ae062a0f2c4f5088e01c44cb8cd5162e07945c4403d807600f456c88ac8113027c18f808904620b8a261c48d09a1126e2cb84ea890b039c6ab434d993a2444681897a84e31b7c55089968407086c2f1829d069a2f3c101827105950d3e3ab89d10e960a841a78baa89071dac0404465907a1b4a22fcc4b05d1115e40d8a668343068417443e5873a23ca1ebcc9d03ab) (ReplayFast.packedGroup 6 0x155c18d869b005a10320cac02d0cf9064615581730d3604d200ec01d1821063e4da867105ba0b8c1568191032a063c045808d014a103459a847c837b15d435041b989320b8a0bbc5430025054e46b833f023d03f60f681a102a2066407e8a84827702940f7840c826b36340b680a48267235c0f081ef063615ca098c1ef0149047e204840b064220a207fc1fb1865035e19b802c81270fe41be403185c20b740188092818f103c58b859b0cf9030e1f6866c8183126c33e40bf92c618a449c406380c6130406340bb867a103a048c3ed081d01d632c804680e70f1c045808d13021e4442e81711b19019e1a1834112321a4c489406587aa0954215819a80a325c44278c7c8087126c275402d87e20fbc0524027800e0194146803302b205442968134802b01ac068401387da19f2006c00d0016189433683f1135e0fbc052869f07da0f9c27580230042004c2a9859d111a1c6c69f88810cba183c30d8635002224e464e88f307ae088c23c85d08027002c312866d07e226bc1f780a500260fb401383c3002a183c30c863504c5009e00586250cda0fc44d783ef014a003433786d701861042008ca6707563272006c00b0c4a19b41f889af07de02941f684eb00461004006863500221694009869f00421aac4b9866f04e61b5c27e8503017e055c49c8c9d11e629d427840138cea131c36b4011801618943368401079623fc1f889af07de029434f84eb0b3a26bc01081ca801b002c312866d07e226bc38b86d4801701443198009077223fc1e5800b0b6e0034009856f13c20042009c63317f6004c1e1860e80270b042be4011804600844b989e5017500360058009079623fc1dc80510c6611fc00689af0d3e1b6405280110c66004c12d861308b2164a009c6330046008405d843f0c2608f413d401184c22fec1f482bc801b012c009804b16ee002c02886330c1e0024028843f001a008401183b907960dfc05d400d80120f141e583b900a2008c0108da5135a1a9403a400b809600241e583b900a218cc01180210d2a1a7400684cd097e1b34052800b087e0f0c22c860d16ee004c1c282950175002e025800d0d3a014426680a50d9a12fc34a801100162ddc01381bf081d009e025869d00a2003426680a5097e1a54008800b16ee1b342ac81b9081d004e0e481c08023012c006869d00a2133405286cd097e1a5400483c5079623fc1dc8633004600840088027002605dc2ac81c901ad009e010802300a218cc00483b907960f140258695001a133425f869d014a23fc3668011004e010c23d802d0c2a122c12b8072808700844b94027808625cc52f847b0c2a095c01380bb024e167c2864043802605dc08f401181fe040c52f801119f208e466a80ba801b002438b800c805b02942a0859f0086270a006c69d00120f2c47f83b900a218cc011802106161a9c052800d00ce00b430a823d004e15045a8827a804f297c29880ba801b0144319800911fe0f2c025830b0d4e1b6c202869d014a0f141dc802300421aac033800d16a2009c0488acf083e030423785110a62299c64e88f3122213c4283808503a90306230807318f6049c0818152804f10bc24e802708d5003605d8a5f001a24342a08b5708e9019e21f860d0261012e38c8008806b2ebc235400980a2002421f80670c66008c010803506161aa438d85551b1a012c19c89af017608644fb81ff169d012e36a841108121a740de8b1307f900d6004805100960ce401a404b8e2a19dc0288009087e019c23f86330096184415d80c10822102434f81bd060a2c4c4c083fc8183008c010833d135e37845bb80c108160dfc05d81e080971c540288009087e019c011869d0c1a1b242088409008e06f42d480a5009607bc1c08132806b104420481bd0c6604ec36c84590b2600d209dc69d0c1a2bd4052413380a2002421f8021004602ec62e82fe82632d3c05dc07500d323cc1ce8c9c806b13343678a090149002602886330c1e1a7400480470176185411e8021026610444da833904f5002605d80510c66183c34e861500ce002419c8035050a28245ea403580a218cc033860f00d21b1c30a80bb00120ce42358d07006a0a5a034c0510c66185403386f70c1e02ec004825706721a7401080230d521c6c07f85550aa604ec06b850f08f615040348a4d052d002634e84770c66008c01082630022002421981e306161c6c039855308da11ac2a086cd026228c20f1c6c90d8e10446b4846a81770144319860f0d3a185437b80670a8e11fc23b80210046362c6b982a90a02078c446871b057619743638d43005a14442a081ff0432143c0e681bf014a02ec0f7846b01d2107c64e8929117223cc53383b104462adc28382790edd07fe1bc80c0805b119c016846e83c71bdc6b980211b160aa428080510c66183c34e8067004603f42aa87150aa608ec18580750087010c518413b8672078c6c780a480eb253c533891b1939019e02886330276019c003807514c6004c25f86750b6e0c2c38d86a70d3a124c23580731b16098c30a40758276014431980750c1a16dc1e1866f0afa0c2c0ff82b7058226d203ac13b00ce01443198ca50026014425f86330cea1b4c36d8329136a0c2c2bb8023004204bc03a86e9077904ee02886330046008415c843f0412329400a84bf0cea15dc185871b0d4e1b6c37b8493136a)) (q (ReplayFast.packedGroup 6 0x336435f823d048216ec4d3837b14ce041c094866109ba253a15fc41b0c4502ee64e83b1088e04dc2a685fb057e01840278963017618f406140bb87da011c05d8b1501490afe111834113320e1c00d8a450f8e1f34694898d0eb2198c24a8a7903620baa15cc12500860ae40f682bf07da013c15e8966857f327433382bf11ea0c5431142bf883607b415e826710290ae609282b8857b0f2c20542b9888e15346aa802111e6259c0108c9d026e0f2c6c58911003619fc3368267993a0f3c1f38011148904960928d55193a005c51189110572088c1d88d2d068221543e8895e824b0ae40388017067219041588267067210246d88365002e288c488863d0cb60ce432086d5081236c41068043193a0d0415e812505d10af61d4856f0b3a0afa15cc0d71446259a06bc1ed0796102c06b833282ff0b3c0bf8398815f1d8c41c805f0b1e02bc2e042b1946a099a136c9ab191d098e2ce85a30ade0ad4052422b8b3a28c20f3c0fb01ee21220cbc8b70fe6060c13641699806161452740c7885205a2059c4250a3e208c42a85cb03062e6c2e880f510e5027e0468848812309a43478cd7121101a617182dd011602342408d5a8073147c01c406192220084487404380c2008c0348d5501220f2c04f88ff0772299c02188290802030407480f91939010e0308069057a027c0638091079e0f141e580e90772299c47f80231aaa327437982b11a06126c02183c104c624e429485d6813f01a403082a905b602441e58a6703f21464379801716fe088c37980231aaa03cc0a580f90f9a25f4643893903ce2574391859b0936317a048c0ff005a0b02034c061013e030c059806907720f2c53388ff00463274111834301220aa4073837d047a0c1c227830d0de623cc39781cb0f610246009859b018607e404882fd014a031401186f312c632740618a67032e03cc1318c3881831924336409f80c201a41e2809f055202cc06083b90796299c47f80230de608aa04fc06100d20f1464e80b30de60f9404f40b3805a029c1f683cf00c201a41dc83cb11fe008c64e80b311e60e7415c42c991f613ca034c069058309cc336406987da02cc034806107ce00b40fd8411018a02dc0e283310166029c1f683cf00460ae653383af11e624a445c8963193a072c4838176838b15d40d081c5033d007e45c894f193a2444210801e8563253c64e891100223022131c567193a03e432741018d3604040d042599172253c64e801d122108ae47989291172258c4a78c9d03e60c5433385170f8e1f3c3b788210455085e1648a4e832f327410b893881671bcc030409f83f20184379809f004623cc4b18911193a28fc18a866715ba0bfc33e864b093634fc6ce845a813f018447f826280ef008c2ba81bd0bb2123c33d40618166259c2f48d150a5624ec4a880610582005c5c189e311a5018612c89670a56254468a893b0bd2244c03b819712ce14ac4a88d15117a0ffc15c8ddd0816299c04f859b0752129c64e806111a501de68a893b0656103c0fc807684b3259c2958d1512760fb4016825900ed09ce205840903d2201212cc1fb0a720ac20cdc3ff076e10320cbc28b193905de333821b00a2236c3f187bd072a01fc150819a825b193c33640bd899630e2059c9670dea02cc64e819711ea02f4064821314ea345c49d40bd91ea00844b283150cce03cc1d881f9017a244c1f6837f02ee030c205837d024224f409682e8817b23d405e8add1421082650888c2832f327405988f5043e03cc0cb891307da09cc08f895111be052c3e7882117c224ec671870905c2084c1be80c30636234c18385e4832f02cc07988bd11ea0da45618209026e175453a81971276299c196895109ae145c497420991ea02cc0798ac30f9a25f43ac87c7131a00840e588bd11a6206c53383ad017a111c50885df04420dca05ec8f5070e24ec10489b312a102ce4b388f5193a02cc1c6802104b229d44b2893b19c60ae43848a67077e18da059c0b304b2008406489130a7202f46e542798dea259a059c967193a0d0412c822307fe008413c838911ea072c4b28a7501da0c5449d8ac30f62338c3e6823d12fa20cc05942798042327412c88f5019225941c38c1b0572284453383c1127509661ff83c704f107de099891283cf1bcc17f84eb03ee079c12c42ff8cfa19b42cd81f685c3166c1fd42c9905e202c413428b8446381212cc1c712b9024e12c809283ef14dc324864f03ee02942b38df482eb1d9c02e409b8ec621ac02e809b015e05d20e5c62b1aa902ce333862b172e02cc2ee85d7095e126c35f867f039502ce2ba80b312ce193c164410d821a0a2c6aa412587ee12b2027c3ed004228443c0837f06fa030c0098125060e013a139c49b002508260108dcb0c8e010c303857a832f0ed40ff820904e502f60f6809107da030c051840b06fa0bf40528609018a02f432385dd032e17fa160c3ff057b0fb406342b987fe0f9c1db840a856f0f9c1db839e82670f1c09942ad887e373c5908578850b0f1c0f682798822102c1f8831a84e70f9c131c67d081a166c18d42618e26274212dc3cf15020b5212ac3cf1626029c30284a2847319545b2408f8cf2023a0c8c173032207bc6c6421989aa1022104c649105107fe1f3866c803b03b400e41e38d7e075633f80c28397302c30c40298ad607e401441c18b42) (ReplayFast.packedGroup 6 0xa12012c007078e0134379802511e501361e388f5004b0cac0d440198a4218742ef8ac10f9e1f3410e882112fa2e445db8bb901d6182c4044007800e09e437b8007808632740038019009a0204012812701360e34469409b8c560c5433383b1044601443de88bd125a234c03f82d111ce01f43e787cd104225f45e78c050a4202ea012c223004a010c50885e90cce159407986af12750206379804d92ce327400c800704d2088c0128043001a258c333804d11a207cc3e787cd104225f43df86eb154901360128019000e32740218137009a0e741f680c1008e102c1dc8a6706860204169893881030ec41118043088e0e0c0a1404d800e009400689630c560c5433388b91252327400c83b10446010c02888790f7a2d9c16882cb00fa0a640408a6706da0d0c14e829b02ee01343e683cf0eb219b41c98adf0cfe094c35f87a9096605d2040c3e707720e7a026c66704460ec44d287cd12fa1efc37587590726090c3158c05062a2fac3e3834100a21ef4168807d00fe2d9c3f188db02ee375c1e783d30cfa0d3c2bf855f0aa100660c38025193a001c051809b12ce049c31583150cce0eac1348223000a234c1c68cbf00a21f1c3e687bd131a1d644be820305a20b2c135862f07260134029829b003202045f184ba8137028c0038269193a009402180a900422844087810d14ce049c18a8667068604dc49d809b0a3e0d5c259838710f21afc0ea89128153259c051c6f3004a00340038269193a088c021892912c6199c18a862b021e299c0088343014623443978d3d0a4229cc02885150f9e1ef4214842d0f1620845bd8bb71751028e1a1813703da026c15e83ed0739026e31583150cce088c1d58cbf0782014428a87cd10f21ef4214842d0eb225f41688281180a02a4241809a800f028c47a800701463274012804301ae18e4384806b8762088c033806b07061732035c2d31275001e05188f50146327401280d70bd2043c5338011000e0d0c31c87090cce088c46980ed06c21f1c3e6898d12fa01ac551867d155e24ec2bf86b512260b0c0a7895080d70f3c1f686b512260f0449f83ba800f009431c81ed1b32323412b8007081e19f46ee82890392054407d80f710b9001e00b83f1005a2c5c0358687000e03ec43840d792ce028e37980d7014632740218929117223440d2868f0d4a239c3e7884710421d6c3c587c7131a0ec411182930682039c0eb85650a420b4c18f8c7515b62a345948d35176e01ec05789ab0f1e1d1c124816a81af20541e581a9066e2c5c01681e10579028e012800d01ae299c1f382db077231740ff840b0146201206bc0d7111e32741a186f30762088c012804305a60e0c49c894f132e01c431d843f149a0792012c02502ae09e20d4c409082207bc01641578dee009205dc56501d20384346402581763274012815712ce049c6968d8110aa1ed4469838d077e0e4c533823d134e244a0c3c10f14cd055e0128c9d0176010c0ab86f3076218841348223000a177c45c88d10e5e12140eb80e70f8e1f3c3e6898d131e1d6c3ac897d00a630145c78d2d0cba19ac0d4806107da030c33f86010482061c53386bb02b631d20c3c8d1090a1f3c3ad80e703ae22e449483b10d46061a0d4ca451732125417a81b10949055e0128c9d01761bcc13488d10e5e04ec3558d81077e244453380c312ae0ada09dc3cb12c604542ea806107da030c009862d14b61c6c2b786c90b4204ea012c02511ea2054012cc9d0446001405d802502ae0ec44b385e90c3a34b44258855131e1f4446980e701f20d8c53386b5134e0fd42844157993a259c2f4810f14ce03e407688d2821f0f9c1db81ff0cfa102c20481bf1009009605d8043021e055c37980251aaa199c64e8223127233d44684025993a0ec411180050bbe1aac010856909c213c434781a50d4a149430f802501da075c1a08d7d05e227fc0d487c700aa11244c6898f06d61c0a0abc0430176043c64e8223079623dc0828d550de6055a082cc9d0d5600842b480610bde049469e86a30209043e64e810f1aaa1bcc347834102ae06943528d7882af327469688550fa2088c1e588f7024b327434786a51a7a2b02087cc9d00421a3c0d286a506821aac278854d09c2008411180050bbe34f41a885210f8e1f3c10e898d1042253c5c88bb7022a098c275867d0cfe0f3c1f3802d06de0dc453380a7049a043c1d389d0822b0fbc25640bb8176010c64e811504d2188409281290cce34b418a884f10f224ec25986bf03aa188a094c967024f00844b24125822a188464e80bb00861bcc09289390cce34b418a8d810966213c488887903c5049664e8569024a00e6111856505a61bbc01c4125879607b42a684e1193a088c4b18d8b00c20e7421382670f5e264c2064115993a02ec02181251a5a214c4108115024e2a8449d4127902a3274092811505b6299c07980f8822b02ec02180d711ea005c489834103da187400285df1a5a212c4c7899110a6200433382231276259c49684b3084a147c08a845312a20124299815902ae036409389ff162e0ea419940d781ae2052092c0bb0ad217ec2f4868f193a010c1a082d301ae259a05dc12500860ae42ef8c9d000a088c1d880bb0cce1874696884b10aa213c412898f0f8221e44c8888f062a360403f82d100fa0afc1f6804f0186004c33f857f170e)))) (q (q (q (ReplayFast.packedGroup 6 0x1f0442085bf0d6e0b4205ac513193a088c002866713460d7c00880d902a2041c44883a5149e06740cc8299105e20942ad80790f8221042df86b7059902a62898583125207b439e87c70f9e209442386cb149e2f1c21a81070bfa054433f8c2303cd025e21f80c909ea277c0f280711499024e38784de8103271c4c689d50c7e28e203dc411081207bc4c0406580ca001a019c491006501862b1866b018d013e11e81488073088c5cb80390b5a215201cc0df01de0d0c003870f0762088c5cb884b10aa1f7c10787c102fe1d2c5b3829b16fa0f643ab403382521bcc64e804f0762088c2a684e112c6008c00685650bbe00cc310803914ce057c2d787cf0f9a1d6c410897d0dbe24740788c05129e19ac03084f10a420c7c55280bb058a1bbc3bb4061826e29840678060807318842ef80f30446001c0a582750f8e1f34214842d041e346c570897d09b6025a019c963004632740278007001a00e449c856501e60ec411184e10bf61a3c0d2834106a20e0c3e387cf129e26343c5875b006613c42cb85211a6a0c7c59482f100f619a2019c6410672001c16d899700e233ac0f28a670d0e08f40198b3080bf01b452f404f825217a44b180230126018409483cb00be09a42a684e1193a258c0068d8b0c4213c439785210a0e10a421680a907c20e84040804e8153177c64e800714ce004454183431a521f1c331820f049e346a049c1290de6017c64e838706d2001c1e582690446258c00680a3048e07b413d8093079e29146a784d1058e0a0a049c40d074202060b689ae80bf04a464e85e90d1e0d046aa85fb06720694111854d09c2008c1e5800d0666177c27886a5020a34f409285210f8e1f3c3e6898d104225f45c88bb7008e013c4c083d1056a10b4177404f879610341d0818d02e615bc38d40478fbe263464e8341044600140038a6700221c3c1ea8a39072e03341a58b9317c631fa021c3c706620c6c190816d025e027c0cc402d81160aba003c491000d00965bd8b91176e2fb45628bc91771004e09f810b158a1d2c24384b70a92060a003c007008600940168903008e010c46985210aca03cc0038967002623d410f838d14ea27c449d8787154e041c00e83ed06fd007647a88d3117a244c2ea801d0101004e4698967042600841958709009e0fb40618013155e024c1bf84ff05f5013e4698967042604a42b280f3117a1ad44898341003a2544297893b1542115441180490fa22a3c14b4047920604dc2b280f312ce04a440d8a67008e23d410f814b0f9e2084550893b1422013c0678912808f0eb41a1856501e624b445e832b002e288c49d86291542147c5d285d11046207c024820d044e08543cc897d052e0a3431c848115521974332865f05be375c03c8188805b011c003802500863274016800711fe02a402f80a9001a03cc02186f3015d02161d6821f000a0e1c4338a87010a08fc28a85f111b610a42f08094815f159410f8269125222e4468872f12c62444290862b06822b0c4f8850716521f3c3e687870f5e10a4410897d1a6a2f6406e8bb7177233441b340a98086159410f826901e600142ef86210de6234439780a303ae14841f680c313e219fc42c87870c022e8c09f40a392221754468402d814600b447f805f87da235c00980c1043100b640a86f30d4a24441958565193a03cc47f89291172234412c80a9041a0854016812d0cfa1674255897303721c6a016c3410aca148459481d7079e0f9c01689d314ce029c08583ad141a1d0c56d87cf0ec22084550805e81530d042b28521165222e400e81d712522b044f887cf0f0e210c4108145027e34d455084f317222edc02480af020e24e420f88350c7610fc115864d08d6123c4b940a391fe205447b8815189e159405480a30de61a92051c6ab0656327407988ff01ae083411380a3081a19b433e8957037e1d4405a817c81470d041f38a67141a1f1c3e7898d10420aa429084170145035e30e83410bbe2b043e387cf0f9a2634410897d007a2a842fa8413085a1bcc4688019014613ea054c32b11fe17a46aa84f10cee223412c80a9020a1514221820d16460b8c24c83cc8153045415a82630329011e00380250086327405480d70646313c0068d550c561594079821f064623fc1c38ac30f8e1f3c3e6898d0fbe1d6c410897d007a2a8436f80f1050e2ee407580c1008e102a075c341070e159407983cf07ce00b4433886d14ce029c11f8243020e0eb40c28983012a074413040d7815204dc02180d701cf159406740d7800e0c8c62740cf81e61884561888918421f1c3e787cd007e2634410875912fa03c41b940a9800e205428c88f903ea00b2051c3cf15ca00b204dc3c706560cca026c4190be100960038043193a0094134804d12ce07dc142813311a629d42ea8c2b127602061968950809b3274003804301020134379800d193a0f1c69e8963013624441f68013025a030452d871b095607042d08130813718ac4688521193a09a439788b91252087c0028ac30f8e1f3c3e6810f131a1e2c410897d14ce2a1c5f18b7b176e174a040c21f04d2001400383c70086188402686f3125222e44688d3d0e5e175453a85210276244428386ab018610b4214867f12ae350c533834306be1f1c3e787cd131e1e2c410897d19b22dec5db8bb9048a09044e88977044a058c067404d800e) (ReplayFast.packedGroup 6 0xb6c391895d01a2299c081810715ae31aa01ec00711e618ec01b83b10d1e111c02888d1007a253c294804d14ce0ee407f8b65130209ca028c1f905b6257458c8a66806b23cc0198c9d006e0ec43478341044603cc1b087cd12fa34b431d80070706253c04b80d5006901366f18a38807b0d0400384d7029e30244db8c450a2e28542c583db168900d664e8035007900de01b83ff009a1bcc64e8ce31a2a369c002803311ea18ac18a80070cce1a145cb86231096213c4c789c710f2339c35f823d095e269c1be85db14ce0f3c2bf870f0e61013601b8967009a00cc3158315043609a435581bd138a15d41e5892907fe199c64e807b0142234469e872f0186244403b8a6700220d0c54180510f961ec43e687bd00f21d644be82cb0342067c0298bcf0536034c0bd81a3008901de1e580330d5606f44e283ff000e0f8411d8d4303362c940b682f700ee0aec348856d0b55030e134872f04360d0456087b10f8e1f34205898d0eb20f3c436805317ca24aa050c0330d56001c1f580bd187212f433d86570caa378413d823d0c320504605407b806618ac18a821b04d222e449480070cce1a145cb8d81109621544278911131e1f443da887907d6123467386bf11a21cbc12284af1616014c5f285dd0bb21d1c29485ab03461dc2026c00712ce00dc0de857507960ffc01986ab11e6124434781a5193a088c02688d11a7a049435287c70f9e1f344c6878b12fa34b431d807b129e145c686811118b2077a03dcb65047236dc036c3070d21013605e8a1712b900de2488036808f02646764037808e00cc003803701aa327411180050e7a199c29080ed007a01344668507082610a4061835f0dd21bb43df884b10aa214c42789c70ebe208443c8c3516f62e7c5db8b090b4d013664e80370066001c06a8047007a03b4290844700da088c03d804c807b03b42908223000e00cc39e866706d22b0416b87c70f9e1f34209898d138e1e2c410897d106600f4050406d8066001c06a8137193a088c39e8667125222e44b38d3d0796148403680a9062a141c2168429004a24440618a7306be2c2c00886ed068a0f841d087bf02b6212c4278a9310f22ed44bb40c38446199c3e787cd10421d644be8833176e343c5e785a715960bcc64a40258a42141c216800506822b0c3d887c70f9e1f34121823f131a1e2c410897d004a074c5ba40a98a4204dc64e8d3d117224a4019800701aa088c39e86670d1e069409287c70f9e1f344c689c70f1620844be883301432edc2f8848705ce2b2c3728cec80db22e44948223000e00cc39e8685119a00643474047800e327401b80330c3a00d4290862b01aa088c0768047009b013469986f30dc600143798067122625441af825d05aa1f1c29a837a809b1bcc48988b311e9011e64e803701da001c019861d006a148430d80d5026e088c333836915821f1c3e787cd043a26344e3878b1042211c4be8833007a2e442778bb7082e011c1c7804d0afe01b4043c6f312a101b62978df0806b00cc30e862b0c36001c06a8137193a088c39e84470cce24a445c8d3d0d1e069409288f30bd614843e387cf0f9a25c44a7898d138e1e2c410884712fa20cc21f8b9109de02042fb841f085a013403680870d8212bc2d98034809b1484002873d009a028435884b70e4e1cb438583db07ba0f7a050c521176e1cf436085c70d121a0c0ed8dc2810f19fc39284890c2d01b62c38521061e0c5c3598b4b04da314c14f8652809b1cf418b86b70d66171c0e98ca6806f03240198007009a111c054807b00c20c5411b8c9d044600143338a1103da24a445c896700da253c2c1851301422444061805f02a2041c0908a4f104e213406385f90022107c1f0825f14be021c01b40c783da05440838a4f105e1f041e580c7092e350a063c3cb03da054407e810700f2293c31882d081873274111800501b2079c1198cc90022041c10b40a189ae001c2c18033062a088c39e83870682285405080e301862b7c5f587470fe21d8c21d805d0d961d543d540c389ae001c2c1873d0f5a1ebc3d988250dc22134423870509d202c2050c341070e088c56187b10f8e1f3c3e68243104a211c3ac87ab0e0901b600383cb03da28440198315193a088c39e844709ea10fc2988cf902860e744888341016a004425a8849014204d4036815901b22b0c3d887cd047a20cc30c867f0b4d02d61a083150446199c4d2851500a21f3420f88790eb2153c11a8ade815318ac30e8061841223ca026c0c9193a111c1348007016a01ec31d8097044600140198017142207b403888b912ce1a3c4a785130796135c1a08583015201341b080c300210136003858304460014019873d0cce036407180f502a2041c4488a4f033a209c41289b90ab621340308841113612a4026407b993a088c002800700661cf43338b3d0d0a177c6748b0d096e12c4425830d061e263c4e38ab3132229bc45d80c10872254c3878a67076e01ea060c73d0fe21fdc41a87790e16161c40b40b58066186c30e8097019200cc30e861b04d232741118005000e1cf42238667002e28440f6807112ce1a3c4a783cb0682160c28984d7015202d4060801106aa030e0618151020e2244527819d104e156c61d40c383da28dc07d8687066e04d2060c513000a0d8406c8151020e2244527819d033220bc412855b00f2)) (q (ReplayFast.packedGroup 6 0x23fc30181ed0e1e101c53382b11302118c016403580e200441958c9d008203cc01a864319ae0534245820d008a111201ac007008215940088c9d01e60cac019873d0d5600bc49488b90d1e14744a78045041a089c10a875d047a339c42c885f10b625e4423889b158e03845e6896f042100be28f8995026e144c447802f0c76284404b894e805f144c4ca8c9d008203cc2b28511008200d40088033005e0114043894e805f005c008832b0d56144464e8007041a335c048875d12ce08f424088ff19ce0b743a88861131e197403c87dd0f3221d40178a3306a616f40c54045800e010400880330d0a1cf464e80450c861a3c22b814b112a2fe2022c071000e005c008832b193a05341588aed0916275c11e8481083a339c091886102aa1f44069814b14ce237c1d140418022026a01ac01100661aac09b861b0c3a00d4195814d08ba00de01c8938806b018408640338bd235542fd81290ad206944da864111fe003403882b10811004664e80410022011401b821b04d200d401986ab00ba019453a89130192321c21281f91b9614e4429864710420812020cc9d0022011401b803300ba29d40648b4903f214e442a87d10081011601b800700660c2402e4037806600d40088c9d0072088c333807b008a019447a893b1226321c00b8b83109603246b3898f01da148c37780370762174203dcc9d0446004401a803306820114697806511ea321c4258855131e1f440358639006e0ec44af406b917a372c38480c90842358a01bc00707fe088c00280350066110c55a8d6312a214142bf8599162e377420883cf076e267c01b4045993a01740328033000e12cc59e873d006a004401c82230cce24b447a81eb084a321c6a6851f10a6213c3448683100220844238879089a172c3fe804480cb1bcc008405d802200d469740398c5234ba01bc0330cce001c3428ce913921cc2008cc9d006a24e40198011169221543e8821b006e259c53a80c9007203cc2d7828b02960e744a78a6114cd00e601a89390066001c18481f9079600e44888d530816104458980c5016e071201cc035127200cc00383090aea0f2c5a488550fa21aac134864b062a086c3338ac3070e036422d81a1047a02e468086148023259c01c8491000e069434788f3006a24e40198c9d0446321c1a0884b10aa1f7c3e8812503f20b6c53380110e1e0f541b0839701b203cc0ad83cb0aea067201cc491006a24e428f80330966001c39e868f006e109435580bf1252199c64e80a90446321c1a088d11a9a214c42782d303da19fc3448683100220844238879089a114c2e587fd086a012401c853d09ea011621e88b70fe2161c5e38834807323cc0ac81e704ae186201bc037006a24e40198667155221543da8315000e177c425898f14d61aac05f884f10f21a1435f844b1162247c4888269156a253c673823d193a29fc397403792ce124401980070cce00d449c8aa91096263c673868f0496069447988550fa2271c3ef86fb0bbe1a1445c8929193a088c1a0812505b6299c008870f01f20f5468d8397069603cc07a873109b206bc3a44035806a01146718da7008a001c01980390c560c5410d8037088e199c34285df0df624744258855109e263c3e887c110f2264453786bf193a0c541d880f300fe2d9c1688361097201f44418812808b327401b8565006a001c019873d00722334508862b062a086c33383b101e6028442288790f7a1af43fe8bb500fe1a2437988bd125a234c5a581d7183d00e601a80391a2a34ca01cc035006e001c019873d0072284402286f311ea234c489856501d2075c45989c112a1011601a8007007200cc39e8037193a088c1d8834101e60d843e780f31a66208436f856514222564379806b11a625440eb852113b500e601b8c9d000e1bec019861d0bbe1a1439e84471a5a2cf4586884b10a612dc258830f131e271c4108991156629bc45d80c10dbe10e201ac037193a0ec40198035062a086c4b388b91252111c33380f301421ef4165829900f600e402e89110126111c01b8929117203cc02e80330cce086c1d8831501421ef4168807d05962d9c03f87e3000e1c3c1a1814b05360a8414e8b7d0f8e1f3c3e687d11bae0f644108759008a27443bc8c6f09b215845b0877d10620e342c4852680bb00cc333821b07620c5405087bd05a201f41658b6700fe1f8c3158007070e26941a087b111b614543e387cd048608fc4c6875912fa2b7c6028065054e1ee43dd87b70eca1d2c04e847317a201740898165039e06d43b9403980660c5410d8667193a0ec407980a10f7a0b2c14c88b91252132401c809394ce0ee46a1407b806600d418a821b0cce00dc1d880f301421ef416582990c56259c45c8929000e1cf40498b0d14ce01ec1dc8d43122102864b88cb681271cf407980050686052c3e387cd0fbe271c57088330e562de441b407b81e60ec431586ab06d20e1c1a080af181a277c4a7843f016900d64b386f7006901de2ef80070d0a0d2438786ff0fbe263c4e38093072e2acc39884d902ba10e441d858c80a7001c342870f0dfe26344c789c714722acc57b873080a310fc040803d8a42075c2b280e90f0a2064420814509e6333c2da4035834a1a3c4798967006e001c0198c9d04460ec41a080f306c21f1c3e6898d12fa34b431d8035007a1a940fc853700e2) (ReplayFast.packedGroup 6 0x379442f806f0a120a5200ac0110dea327446980ed000e0354290892d117a1a1430e873d06560f1c00a8447084a12cc4f5851b0cca197c00c8913005a00bc53383e107e6222c0f78b50805f148400280070e7a0d0c02e8b8b16f200d2016c05503b6018200cc4b3000e1a1439e89eb0cba111c076852100220da41a0803f008201a41068074802b00441e38c9d002a244c00c8a6707c20fcc50c888b037604c200cc93b01da001c37a80d50a4224b445e86850c3a177c002870f0686006444c889d00ba1e74406842909c6187459489f1042a089200cc0070e1e00441e3873d12a6096c4a8888b03de379200ac93b0c86004437a8c9d01da001c06a8521125a22f4342832b06d20d0400c820d044e085414780db005a12046f08a66801b001c008832b000224a445c868f034a259c4688521002a00346aa873d00661094314812b0922327435280ed068201142ad855d0ac601740328a67005e08342e8807507661a0c038402f91fe023c498802e80eb18a4003873d002217446a683b30cbe01c63f4898880cb12cc39e86ff17162fe44ea8b090b620154030c1450f12114a02ec0ed11422264028c7d112f221342f68cc0808b001c2f580ed096618a4212873d0a421bfc0088a99174a2064411881f103a01544c689c7036e1ffc419884503e2113435683c88067327449c863b000e00346aa873d00022344290868f117224a41c480ed068217ac4a7843f00661594028803d1652011410a80611722017434180ba80c3075c1c48823103a1d7c4228aa7028a2f340858ae880bb001c37f89c70e7a22ec10a8389068214842b28b2901da00445528b9101c22b1c5ef86eb01762e6c394879b0f720f6c15140458aca075c07683890a4227c43c38843154e18fc2e140338d1e00044688007001a355445c89290bd6253c27c863b002223fc0198a67008a08c442481710846363452d81ef0d35011647f832b011e036c49889731302117a019c68f0002234445c8007125217ac4a7843f07121cf438783d516c5005600088d10a42259c0d2868f117224a40038011002a355439e861d0d0a00cc21284b3025627ac248865f193a1a940768341007e26243f4804107660d341a387d10165010600383d5008100fe00386850e7a12cc4f5865f0cca109430e85df0a421bfc2798ba51032208c02a898f138e06dc4b6803591762742019c00712ce00546aa86850e7a004400088d10d1e22e4494832b00663274009c56501d2075c30e852107120d0400c8b29042a004a019c0070d0a2344290801112ce23fc0d2868f117224a42488c9d0d4a03b41a08019041a089c10a808f005a00cc53340138aca004c55284f3176e2f7c47d8861131e1d7c3ee887503f9004e30e85df1032208c40f881d131e1d7c419884512da004a016c0070d0a187439e85df0dfe1c3c5fc802d113222742b1879d101a0892019c93114b600be0c88972805b001c342861d0bbe1bfc3878bf9113222744bc879d101a0b2200ac01111fe000446881a5065619dc44686a30dee096400a84430a8a0414591820d05c612641e6818f12e50056008888d0cee23fc195827f056a26ec25f801514b61a6447c8d5f0a3100560088007079a00c423f83030d2d00064478033000e005c008832b005a111c0178c9d084a00042f480390c721cf425986f3029a244c0f589510a660054079856515422e9440e8049108a00fc2e4885d039a034200ac53300220cac31c814d0de6005c00383c703da101c01a8435089a1fe44e3804514ce25fc4c0801510b901165fc89d50cfe15fc6798b3310b9000601684250066111c0178c9d000e24a43478967001a355405f873d096600042b28aa1103e20743ff8833108a11345e685b9196a17242df843d0356065a000c4b3000e1cf4223800d017e004447f8425065607b420383cf00ba299c000870f129e14f41c88045113e012408c405d83da25fc4c083e303ce022c06584c303410006008832b11fe07b420383cf0966001c39e8447001a02fc45c8929084a32740028a6700ba012422987f90ff61f7c4e38979109a2e2c4ea88c70de22de43d380610002085443940618f4e001c387801107362e4454e822712ed01760f688ff007e079c0a880fd0246027a022c1ed02b2079c01fc2570f9100ce01684470886187c2ef8007002e00bc64e8005084a00cc2f4873d09661a144f58c570cca197c01f84150de6244c28d853318f601142b28aa1103220744c7884512da2f345a585be808b001c342873d096627ac32e8011065632741e381ed080e0f3c0208a671302022c04487db10b901062ef8425000a187c00386850966315c20a803f0e7a27ac32f86650e1e0c945fc824b113225e44268bff0b9604e201ac53318f60044003814d10ba08a40078cc50a16071c1fe4033805a109430f85df00220cac2238c9d0d1e259c0198d550c8a026c079856515422e9440f804912fa3122019c01111fe0cac64e85ef111a36e4103809b11f214640fa8dcd006100b64478995002232740168007065600cc39e802f000a04dc038863b142205345768097052201d43478967047a253c424834111fe160c20383cf006a041c08b815101ee04f436f880703b2206425089c718b500d66218376805b2654003801700220cac019873d193a01c401a853b13be24a445c868f12ce135c2c1851d0682))) (q (q (ReplayFast.packedGroup 6 0x2b418e400d8022124464e834111a2001c0f68003000228fc4b388ff117224a43158019001a156c00a8a67137e005c3e1884d1586038c2a584e8802f001c44c801713a9005600781e7002900360018001125222e40088491193a00643158341147e259c003800d0a26253c00e87c3109a152c561835b01c613942738ca90bea199437285e308321d2c3a385810ef61f9c3bf83b313aa059c450811b0ea5007649c88d103da004447f800710b222645b68cf9002e2754533800f03ce212400a8043011a296c33982b28033000c003842704de21645b6400d892232741a08b29000600043158a3f1172001c006835b0f8e1f3c3e6898d138e1b84423875906e6005c2e181a70ca100362488c9d06822ca400180010c56001451f88b91252001c00c8979109a27c40e1887309ca10a400e870d00190076003800300222dbc3ce85e308321d2c2c087e70ef60ecc4ea8167113e211c3284019993a0d045948003000218ac00288b91252001c3ea87af108622641b984a9002e2f1c2e180b1001a069c5b781dc802f24e44688003000e15fc2c1894f132e0072001c0110006006464e801701920e3407685e9003e008c68a802702a62e0c47f821312761c245688d62804f32740648389189d008e37a8c9d071a23d447488ff02a5007e37a83c707fe04cc00f88e91185005e0088019193a001c0fc8dcb0a72206c30d86f314ce0d0c094802311ea005c1958d15003e026c3b68639081e24ec1d480f30bbe10942f989ff12a208340c08c7b07fa0c14662802710b9008e00c80030de624b445e812900223274003881b14ce0d0c6e5861b004209a41c3821f03ee03cc26283ad0296177c32387c713fe111c214842d086d00660018011003232744b3872f005e1be200cc003002207e464e896702de14641f24003800e00440018c9d0032372c29c881b14ce1bcc094802311ea005c1958d150c72026c016820b127603cc50685f30f8e014c4a840238032000c00386f3125a22f40948011193a206c53383431b96186c010826900460eb41b684c50f8e1f342ef86471a52263c4be8d1b0442111c33282f88047004464e821f04d2001c40d8a6706861bcc29c81f9078e07dc208811f07aa0c3418d83751422042200cc011000600640fc85908033004401880190266244200cc9670022001c01883c714ce00ac134800303f2008c2ba81bd095619cc014894f09ae016c00c8537017a175c2ab8595033a067c18d80a503ce0b64662840c8033001c32585cf1a7e0062018c0110006299c0158c9d03f20db43e387cd131a1f7c4be8031122205bc4b340318056004464e83431252001c1ea808512ce00dc0118d548057004400181f911e614644b3401d887e141200ac1a1033a02340b8817302f22122001c011000600540998c4e802b03240088c9d01da000c1ff83c706d2005400f8d3314ea2b0c2ea87c7104a1bcc49d801d19c60cb42ad85d7175a254200fc32b08210056008800307fe0f1c4b38575037a102c2558b7706361042001c01100060ed44de811f13f21642001ca67003e001c387801101923274002821f06da0eb41a187c70f9e1f343ef8b9d104225f4001802b11fe008c0e585150be210a42f08015006100ae64e8a750055000e0088c9d14ea197401588ff00461c6c0e5855b01e2000c018c6f30022054c4884003800a0d0c003870f173a1f7c4c683ad00220cbc53d86dd150e179c11f80028057259c49d82131a2d007e003870f002203240748c9d000a0eb41a18bd30f8e1f3c3e6898d0fbe2e74410897d003e00ac0118d550062156c6088035065e179c53d82ed040200dc0198251044e10b45fe40378cca197c00a403591fe235c28c88ea802b0d0c1d680070e1e00441ea832f0bce0bb400a403180463554008800711fe0eb45e987cd12fa00141a1870f0f8e2e743ef898d0e3600e432e83d5065e179c6048a7b00660bb4100892304a21e94113842d0f6e17dc2f082a4805703a447a896704263454384893b17c2358a00fc011193a07a441481fb063600ac47f801f0ae200d438a8030806b004447f8301023d007e0038011193a00ac0118d5511fe0b941d68bd30f9a25f43e3898d0e36197401c836907aa302401a80330c5200dc379801f0a52013201cc6f30d1d00d61d68bd30f9a25f40028343000e1c3c3e38b9d0fbe26341ea832f0bce302453d839704020584019892304a21e941138aca8067001c1ea8aa900ed00ae47a89671a2a084c49d806b0056244a017c8ff1bb5005e0fc801702de23d2016c1f911d61464489401980da185200ac2010129004e2188504801b0044003870b0e1e203a000c88f0002001c008832b001a1bd42f48c9d0e7a004c31c86f3117a24b446980670a4203540768015127600e40f58425096604ac00c8453089a012421e8297052a1fc4106823d04ba1f942e886811226064c1d9401981da200c02887fa802b00342f4800700221bd40008c9d00261bcc46980d5125a22f431c873d003217ac00a895114ce10fc29782ad05560b0c4c6803d078e04d403981ef1242040200cc6f3064e244a00ac0070e1e1bd406a86f3125a22f431c873d0bd60f544a8843f16c5004e008800d0dea327400280070bd21cf419580010c3a1a1437988bd125a234c29080d501da00540eb8565027a04ac10989511276004c297891313b6) (ReplayFast.packedGroup 6 0x2400586f3001b000c29080010c563274283842d0852104c53a838d01da001c39e821f000a22f4489893b185617541a080251586254418883190019002e00486f3001232740018001000e22f4496891311a6006449d853f14210026001800104d2001c00889671252002c09b852100121594074800f0e7a258c446804b0dee1bec3108c9d147e140453a80a30baa141c4f8842d10b21e1c11781070026299c1b683ad12361f3c546875b181e0472009c3e10e0d003e005800901d2000c0eb85650a4204dc4948967000209a400380111382003c4b1888d00961bdc2ef86fb0c42327451f850114ea141c4f8842910b21e1c421822f16f616d465e85c303662044345833a801f3274001800b001204ac49c800103ae03a42b280071382253c2908137117224a4134821f071a27c442c8787108608bc2da85c3020e15fc1168a308013000c0058521026e004400389671252000413480090e7a258c446804b0dee296c2ef86fb0c42327451f85010c9a141c69e8a75014610a449c800f14ce1c3c1a1835f0f8e1f3419a897d09b20d645cb40098006002c29081370022001c4b388ff1252000413480130dee327451f85011a7a29d449c800f14ce0d0c1af87cf0f9a20844be801517222edc4b1888d0012296c5cb864d06b100560058003000209a4008800712ce004c37b85010a4204dc64e8d3d147e29d449c800f14ce0d0c1af87cf0f162dec00287c7138e2ecc410862b0a0e005421484e30ab6157402c81e103de0294172835d17d9005600180010c56004c0058521026e259c0038011000a087c69e8a750a0e27c449c84290f0e22645bd800f14ce0d0c5d98b7906be1f3c3e6882112fa2edc5dc8bec801f23fc3cb800f04760f84228817102da04d43eb88490636022c0f7806312e5004e00581370022001c4b380030002004c4b1888d0096028c64e4013993a000c000862b001624441c580070dfe148409b88b91252087c69e8a75014630ac1a080250a0e2b0c49c894f06220c64214842d001b1f1c3e787cd131a1e2c4be808117862ee462c83de8017259c0018001000e00444688c9d001a002c39e832312c6244444680e70095002e00888d112ce0c8c0088491193a003407980030aca000451f88b91252259c0038911073a039c561800b0f8e1f3c3e689630dc21d6c410884712fa20cc31580f117720a1c009870d0e8a1da400a809903a206b40414015800e1c34315800318a6334424f81d90d861c842e2401392ce124464e800300020e74006892901e6244456187c70f9e208400380e70016258c31585650f9a25f41438a3f177222e400c89390dbe253c21f88d104e2211c37089c700262b2c0238003000e2d7424f81d916a61712009c003000e151c009400d8022124464e80050006000451f88d1000e259c47f88b9125207b4006873d0266258c0728911073a26d4446804b081a156c2ef8621079e353c52187d513e2213421384e50e3e006a006c8d1000e00442488c9d000a000c0008a3f12ce22e4494800d073a25342328a6712c61c3c1a1862b002a21342138bb91272007400b855d0ac6262456587f10046227c44e882d101a009c2ef801f0be9009e46880070006050c21d86ca804718ac003870f11a2327400288b91252000c5bc8b8b0ef2334424f80a714be177c34288170f06215a00ec1ed0a26253c6e28b10802f004464e8003000222e44948015084e23444b3800d073a25345338387000a005c44f882d108e050c0b4801c803f18ac00385df091a23ec3ce401d92f2001c38780050006135c2c18a4f180200ec2764017802232740018001117224a400a8427000e259c468800d073a2534533846512c60e1c0028b791716050c4bc80070e1e001400184d70b0630042768651007633f200ac00300022344003896700223274006839d08ca258c315894d14ce001445c89290ff621dc44c8b8b002a15742b180170a3e1094259845304ee015c5848d4a802f234464e8003000200341ce8017000600542b1855d12ce2344008800709223274000800d073a2534533800511322e2c232896316f221dc42187af0c5607b451f88ff117224a412a8407061a0c6c5da814913a208f413e81430b06326200ac96711a200440038c9d00060004006839d129a299c0028899171611944b18b7910861fec31588b9002a147c21284b30b9202ac229400d91a207b400180010022124451f8c9d12ce23fc45c8929001a24444a6846514ce258c1a1862b003a15742b1801f0f8621342a5835f01c613a200fc0050006001c3d7889916f22e2c00f8407079e2c4c05384a2803f0044186831b009e31ba00ec003000223440038967001a244423289630c5600444a68a670e1e327400288b91252007428f84250966109c3fd88431132114c3cf85c916f2015c0ee401d80060004468800712ce0034488846512c618ac0088491193a253453383430e1e001451f88ff127200543e1884d06be0364272879d0bbe017c07e808b14bd00564688003002a005e2898142802b259c4688011000e25345338c9d000a000c44c8b8b08ca258c5bc8843117224a4254865104aa160c0a3400d91a2001c0f68011092232740028003000228fc4b388ff068200344b189b5111a012c52d85df0c42091c206864d079e0dd46a787d50fb221343ac880d172e17d46a88cad0852)) (q (ReplayFast.packedGroup 2 0x1f543c3884311322dec553810718060014533801114320032002c38d000a0eb45bc8a51151a1dd2008c6f30011002e008800b00260c8c1544013801600440048c9d001e03cc0018001043e234c0098a6702961f1c3e788211542001c008801314ce1c3c001873d127632ac508401386260992007c0110266) (ReplayFast.packedGroup 1 0x90042349c0018001193a087c003873d0c56003c2b280f3001614841c6850703ae27c4209842d1382))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2267080 : (runProg 6 (evenMask 217) (s2267080,get4 s2267080 0) p2267080).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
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
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h42 h50 h60 h62 h92 h96 h122 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2267080 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3658,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u1 Z823 1),(R u96 Z1635 96),Z2616⟩,⟨⟨(R Z269 u5 5),Z3833,(R Z269 u5 5),(R Z269 u5 5)⟩,Z996,(R u101 (R Z1904 u69 69) 101),Z2807⟩,⟨⟨(R Z490 u106 106),(R Z4031 u60 60),(R Z490 u106 106),(R Z490 u106 106)⟩,(R u71 Z1169 71),Z2205,(R u57 Z3013 57)⟩,⟨Z661,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2385,Z3427⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3713,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u50 Z880 50),(R u42 Z1723 42),(R u50 Z2651 50)⟩,⟨⟨(R u71 Z321 71),Z3886,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1032,(R u37 (R u7 Z1971 7) 37),Z2843⟩,⟨⟨Z522,Z4089,Z522,Z522⟩,(R u96 Z1210 96),(R u42 Z2236 42),Z3225⟩,⟨Z704,(R (R Z1496 u89 89) u125 125),Z2424,Z3477⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3758,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z921,Z1813,Z2692⟩,⟨⟨(R u71 Z368 71),Z3938,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1076,Z2050,Z2883⟩,⟨⟨Z570,Z4123,Z570,Z570⟩,(R u57 Z1239 57),(R Z2272 u106 106),(R (R (R Z3290 u32 32) u60 60) u62 62)⟩,⟨(R u71 Z742 71),(R u96 Z1537 96),Z2457,Z3534⟩⟩,⟨⟨⟨Z179,Z3792,Z179,Z179⟩,Z961,Z1859,Z2757⟩,⟨⟨(R u42 Z447 42),Z3976,(R u42 Z447 42),(R u42 Z447 42)⟩,Z1126,(R u42 Z2119 42),(R u57 Z2921 57)⟩,⟨⟨Z609,Z4161,Z609,Z609⟩,(R Z1313 u58 58),(R u42 Z2336 42),Z3351⟩,⟨(R u96 Z787 96),(R u96 Z1580 96),(R u57 (R u50 Z2493 50) 57),Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3665,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u65 Z849 65),(R (R u96 (R Z1654 u92 92) 96) u128 128),Z2627⟩,⟨⟨Z285,Z3841,Z285,Z285⟩,Z1002,(R u37 Z1912 37),Z2815⟩,⟨⟨Z494,Z4038,Z494,Z494⟩,(R u71 Z1175 71),(R (R Z2219 u105 105) u123 123),(R (R (R Z3103 u92 92) u123 123) u128 128)⟩,⟨Z677,Z1397,Z2394,Z3436⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3719,(R u65 Z63 65),(R u65 Z63 65)⟩,Z891,(R u50 (R u42 Z1729 42) 50),(R u50 Z2659 50)⟩,⟨⟨(R u7 Z335 7),Z3895,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1050,(R u101 (R u71 Z1997 71) 101),Z2858⟩,⟨⟨Z529,(R Z4097 u60 60),Z529,Z529⟩,(R u96 Z1217 96),Z2254,Z3233⟩,⟨(R u7 Z713 7),Z1500,Z2433,Z3505⟩⟩,⟨⟨⟨Z141,Z3763,Z141,Z141⟩,Z928,Z1822,(R Z2697 u114 114)⟩,⟨⟨Z387,Z3948,Z387,Z387⟩,Z1097,Z2054,Z2889⟩,⟨⟨Z577,(R Z4129 u62 62),Z577,Z577⟩,(R u57 Z1248 57),(R u37 Z2278 37),Z3321⟩,⟨(R u71 Z749 71),(R u96 Z1541 96),Z2461,Z3564⟩⟩,⟨⟨⟨Z183,Z3816,Z183,Z183⟩,Z970,Z1866,Z2769⟩,⟨⟨(R u42 Z453 42),Z3981,(R u42 Z453 42),(R u42 Z453 42)⟩,(R u7 Z1137 7),(R u42 Z2135 42),(R u57 Z2925 57)⟩,⟨⟨(R Z621 u5 5),(R Z4166 u60 60),(R Z621 u5 5),(R Z621 u5 5)⟩,Z1341,(R u42 Z2347 42),Z3372⟩,⟨(R u96 Z794 96),(R u96 Z1584 96),(R u50 Z2544 50),Z3604⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3689,(R u65 Z31 65),(R u65 Z31 65)⟩,Z866,(R (R u96 (R Z1658 u92 92) 96) u128 128),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R Z294 u69 69),Z3868,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1019,(R u101 Z1935 101),Z2830⟩,⟨⟨Z503,(R Z4047 u60 60),Z503,Z503⟩,Z1189,Z2223,(R u57 Z3123 57)⟩,⟨Z693,Z1461,Z2409,Z3445⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3732,(R u65 Z67 65),(R u65 Z67 65)⟩,Z902,(R (R Z1759 u106 106) u114 114),Z2678⟩,⟨⟨(R u7 Z343 7),Z3924,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1056,Z2025,Z2865⟩,⟨⟨Z540,Z4102,Z540,Z540⟩,(R u96 Z1222 96),Z2258,Z3237⟩,⟨(R u7 Z722 7),Z1517,Z2439,Z3512⟩⟩,⟨⟨⟨Z157,Z3780,Z157,Z157⟩,Z940,Z1843,(R u37 Z2712 37)⟩,⟨⟨(R u65 Z415 65),(R Z3957 u60 60),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1102,Z2058,Z2904⟩,⟨⟨(R Z593 u92 92),(R Z4145 u62 62),(R Z593 u92 92),(R Z593 u92 92)⟩,Z1288,Z2299,Z3327⟩,⟨Z762,Z1564,Z2472,Z3570⟩⟩,⟨⟨⟨Z187,Z3824,Z187,Z187⟩,Z977,Z1870,Z2783⟩,⟨⟨(R u42 Z458 42),Z3994,(R u42 Z458 42),(R u42 Z458 42)⟩,(R u7 Z1146 7),(R (R u42 Z2142 42) u58 58),(R (R u57 Z2929 57) u58 58)⟩,⟨Z631,Z1364,Z2369,Z3384⟩,⟨Z799,(R u96 Z1589 96),(R (R u50 Z2563 50) u58 58),Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3707,(R u1 Z36 1),(R u1 Z36 1)⟩,Z876,(R u37 (R u1 Z1678 1) 37),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u7 Z304 7),Z3882,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1023,(R u101 Z1940 101),Z2836⟩,⟨⟨Z514,(R Z4063 u62 62),Z514,Z514⟩,Z1201,Z2228,(R u122 Z3203 122)⟩,⟨Z699,Z1472,Z2415,Z3458⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3752,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z915 u114 114),Z1787,Z2682⟩,⟨⟨(R u71 Z364 71),(R Z3933 u60 60),(R u71 Z364 71),(R u71 Z364 71)⟩,(R Z1070 u69 69),Z2033,Z2879⟩,⟨⟨Z558,(R Z4111 u60 60),Z558,Z558⟩,(R u96 Z1226 96),Z2268,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨(R u71 Z733 71),(R u96 Z1530 96),Z2451,Z3521⟩⟩,⟨⟨⟨Z161,Z3786,Z161,Z161⟩,Z948,Z1851,(R u101 Z2742 101)⟩,⟨⟨Z440,Z3968,Z440,Z440⟩,Z1121,(R u57 (R u42 Z2070 42) 57),(R Z2910 u128 128)⟩,⟨⟨(R Z598 u92 92),Z4152,(R Z598 u92 92),(R Z598 u92 92)⟩,Z1309,(R (R Z2325 u105 105) u125 125),Z3335⟩,⟨Z773,Z1569,(R Z2485 u128 128),Z3577⟩⟩,⟨⟨⟨Z247,Z3828,Z247,Z247⟩,Z989,(R u101 Z1892 101),Z2799⟩,⟨⟨Z469,(R Z4014 u60 60),Z469,Z469⟩,(R u71 Z1161 71),Z2193,(R u122 (R (R Z2998 u106 106) u114 114) 122)⟩,⟨(R Z647 u69 69),Z1384,(R Z2376 u106 106),Z3390⟩,⟨(R u96 Z803 96),Z1597,(R (R u50 Z2567 50) u58 58),Z3652⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3660,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z833,(R u96 Z1640 96),Z2618⟩,⟨⟨(R Z270 u5 5),Z3835,(R Z270 u5 5),(R Z270 u5 5)⟩,Z997,Z1905,Z2808⟩,⟨⟨(R Z491 u106 106),(R Z4032 u62 62),(R Z491 u106 106),(R Z491 u106 106)⟩,(R u71 Z1171 71),Z2214,(R u57 Z3014 57)⟩,⟨Z667,(R (R Z1392 u92 92) u123 123),Z2388,Z3430⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3715,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u50 Z882 50),(R u50 Z1724 50),Z2653⟩,⟨⟨(R u71 Z330 71),Z3888,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1044 u5 5),(R u37 (R u7 Z1973 7) 37),Z2850⟩,⟨⟨Z523,Z4093,Z523,Z523⟩,Z1212,(R u42 Z2238 42),Z3226⟩,⟨Z705,(R Z1497 u125 125),Z2427,Z3483⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3759,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z922,Z1814,Z2693⟩,⟨⟨(R u71 Z369 71),Z3940,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1080,Z2051,Z2884⟩,⟨⟨Z571,(R Z4126 u60 60),Z571,Z571⟩,(R u57 Z1242 57),(R Z2273 u106 106),Z3317⟩,⟨(R u71 Z745 71),(R u96 Z1538 96),Z2458,Z3545⟩⟩,⟨⟨⟨Z180,Z3801,Z180,Z180⟩,Z964,Z1861,(R u50 Z2760 50)⟩,⟨⟨(R u42 Z450 42),(R Z3977 u60 60),(R u42 Z450 42),(R u42 Z450 42)⟩,Z1128,(R u42 Z2122 42),(R u57 Z2922 57)⟩,⟨⟨Z611,(R Z4162 u60 60),Z611,Z611⟩,(R Z1314 u58 58),(R u42 Z2340 42),Z3352⟩,⟨Z788,(R u96 Z1581 96),(R u57 (R u50 Z2497 50) 57),Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3666,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z859 u89 89) u113 113),(R (R u96 (R Z1655 u92 92) 96) u128 128),Z2630⟩,⟨⟨Z287,Z3854,Z287,Z287⟩,Z1003,(R u101 Z1932 101),Z2817⟩,⟨⟨Z496,Z4042,Z496,Z496⟩,Z1177,(R (R Z2220 u105 105) u123 123),(R u57 Z3116 57)⟩,⟨Z678,Z1402,Z2401,Z3437⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3721,(R u65 Z64 65),(R u65 Z64 65)⟩,Z892,(R u50 Z1731 50),(R u50 Z2660 50)⟩,⟨⟨(R u7 Z339 7),Z3898,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1051,(R u101 (R u71 Z1999 71) 101),Z2859⟩,⟨⟨Z531,(R Z4098 u60 60),Z531,Z531⟩,(R u96 Z1219 96),Z2255,Z3234⟩,⟨(R u7 Z714 7),Z1505,Z2434,Z3506⟩⟩,⟨⟨⟨Z153,Z3775,Z153,Z153⟩,Z932,Z1825,(R Z2699 u114 114)⟩,⟨⟨(R u1 Z389 1),Z3952,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1098,Z2055,Z2892⟩,⟨⟨Z579,Z4142,Z579,Z579⟩,(R u57 Z1251 57),(R u37 Z2281 37),Z3322⟩,⟨(R u71 Z751 71),(R u96 Z1542 96),Z2462,Z3566⟩⟩,⟨⟨⟨Z184,Z3820,Z184,Z184⟩,Z973,Z1867,(R u50 Z2772 50)⟩,⟨⟨(R u42 Z455 42),Z3982,(R u42 Z455 42),(R u42 Z455 42)⟩,(R u7 Z1139 7),(R (R u42 Z2138 42) u58 58),(R u57 Z2926 57)⟩,⟨⟨(R Z625 u5 5),(R Z4167 u62 62),(R Z625 u5 5),(R Z625 u5 5)⟩,Z1358,Z2358,Z3373⟩,⟨Z795,(R u96 Z1585 96),(R u50 Z2557 50),Z3610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3691,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u50 Z868 50),(R u37 (R u1 Z1666 1) 37),(R Z2643 u113 113)⟩,⟨⟨(R Z295 u69 69),Z3875,(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z1020 u92 92),(R u101 Z1936 101),Z2832⟩,⟨⟨Z505,(R Z4048 u62 62),Z505,Z505⟩,Z1194,(R u42 Z2224 42),(R u57 Z3124 57)⟩,⟨Z695,Z1468,Z2411,Z3446⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3733,(R u65 Z69 65),(R u65 Z69 65)⟩,Z904,(R (R Z1763 u106 106) u114 114),Z2679⟩,⟨⟨(R u71 Z361 71),Z3930,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1058,Z2028,Z2866⟩,⟨⟨Z541,Z4106,Z541,Z541⟩,(R u96 Z1223 96),Z2259,Z3257⟩,⟨(R u7 Z723 7),(R (R Z1524 u32 32) u62 62),Z2444,Z3514⟩⟩,⟨⟨⟨Z158,Z3782,Z158,Z158⟩,Z943,Z1844,Z2722⟩,⟨⟨(R u65 Z418 65),(R Z3958 u62 62),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1111,Z2059,(R Z2906 u128 128)⟩,⟨⟨(R Z595 u92 92),Z4146,(R Z595 u92 92),(R Z595 u92 92)⟩,Z1299,(R u101 Z2304 101),Z3328⟩,⟨Z765,Z1565,Z2479,Z3572⟩⟩,⟨⟨⟨Z188,Z3825,Z188,Z188⟩,Z979,(R u37 (R Z1888 u5 5) 37),Z2788⟩,⟨⟨(R u42 Z459 42),(R Z3996 u60 60),(R u42 Z459 42),(R u42 Z459 42)⟩,(R u7 Z1148 7),(R (R u42 Z2143 42) u58 58),(R u122 (R u121 Z2973 121) 122)⟩,⟨Z635,Z1365,Z2370,Z3385⟩,⟨(R u96 Z800 96),Z1590,(R u50 Z2564 50),Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3708,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u50 Z877 50),(R u101 (R u65 Z1692 65) 101),Z2647⟩,⟨⟨(R u7 Z305 7),Z3883,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1025,(R u101 Z1941 101),Z2837⟩,⟨⟨Z515,Z4079,Z515,Z515⟩,(R Z1203 u32 32),Z2230,(R (R Z3208 u125 125) u128 128)⟩,⟨Z700,Z1473,Z2418,Z3463⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3754,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z916 u114 114),Z1788,Z2683⟩,⟨⟨(R u71 Z365 71),(R Z3934 u60 60),(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1072 u69 69),Z2034,Z2880⟩,⟨⟨Z567,(R Z4112 u62 62),Z567,Z567⟩,Z1227,Z2269,(R (R Z3262 u123 123) u128 128)⟩,⟨(R u71 Z736 71),Z1534,Z2452,Z3524⟩⟩,⟨⟨⟨Z162,Z3787,Z162,Z162⟩,Z950,Z1852,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z443,Z3970,Z443,Z443⟩,Z1123,(R u57 (R u42 Z2074 42) 57),(R Z2911 u128 128)⟩,⟨⟨Z599,Z4158,Z599,Z599⟩,(R Z1310 u58 58),Z2329,Z3337⟩,⟨Z776,Z1571,(R Z2486 u128 128),Z3578⟩⟩,⟨⟨⟨Z261,Z3829,Z261,Z261⟩,Z992,(R u101 Z1898 101),(R Z2802 u114 114)⟩,⟨⟨Z477,(R Z4015 u62 62),Z477,Z477⟩,(R u71 Z1163 71),Z2194,(R u57 Z3010 57)⟩,⟨(R Z651 u69 69),(R (R Z1388 u89 89) u92 92),(R Z2377 u106 106),Z3401⟩,⟨(R u96 Z804 96),Z1598,Z2594,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3661,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u65 Z840 65),(R u96 Z1646 96),Z2619⟩,⟨⟨(R Z271 u5 5),Z3837,(R Z271 u5 5),(R Z271 u5 5)⟩,Z999,(R u37 Z1910 37),Z2811⟩,⟨⟨(R Z492 u106 106),Z4033,(R Z492 u106 106),(R Z492 u106 106)⟩,(R u71 Z1172 71),(R (R Z2217 u105 105) u123 123),(R u57 Z3015 57)⟩,⟨Z674,(R (R Z1393 u89 89) u123 123),Z2389,Z3432⟩⟩,⟨⟨⟨Z61,Z3716,Z61,Z61⟩,(R u50 Z883 50),(R u50 (R u42 Z1726 42) 50),Z2654⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3889,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1046 u5 5),(R u37 (R u7 Z1974 7) 37),Z2855⟩,⟨⟨Z525,Z4095,Z525,Z525⟩,(R u96 Z1213 96),Z2241,Z3231⟩,⟨(R u7 Z707 7),(R (R Z1498 u89 89) u125 125),Z2430,Z3500⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3760,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z924,Z1817,(R Z2694 u114 114)⟩,⟨⟨(R u71 Z370 71),Z3943,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1086,Z2052,Z2885⟩,⟨⟨Z572,(R Z4127 u60 60),Z572,Z572⟩,(R u57 Z1244 57),(R Z2275 u106 106),Z3318⟩,⟨(R u71 Z746 71),(R u96 Z1539 96),Z2459,Z3546⟩⟩,⟨⟨⟨Z181,Z3805,Z181,Z181⟩,Z966,Z1864,(R u50 Z2765 50)⟩,⟨⟨Z451,(R Z3978 u62 62),Z451,Z451⟩,Z1129,(R u42 Z2126 42),(R u57 Z2923 57)⟩,⟨⟨Z612,(R Z4163 u62 62),Z612,Z612⟩,(R u122 Z1332 122),(R u42 Z2342 42),Z3353⟩,⟨(R u96 Z790 96),(R u96 Z1582 96),(R u57 Z2499 57),Z3599⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3668,(R u65 Z25 65),(R u65 Z25 65)⟩,Z864,(R (R u96 Z1656 96) u128 128),Z2639⟩,⟨⟨Z290,Z3861,Z290,Z290⟩,(R Z1017 u92 92),(R u101 Z1933 101),Z2824⟩,⟨⟨Z497,Z4045,Z497,Z497⟩,Z1182,(R Z2221 u123 123),(R u57 Z3117 57)⟩,⟨Z682,Z1408,Z2404,Z3439⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3722,(R u65 Z65 65),(R u65 Z65 65)⟩,Z895,(R u50 (R u42 Z1732 42) 50),(R u50 Z2663 50)⟩,⟨⟨(R u7 Z340 7),Z3905,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1053,(R u101 (R u71 Z2000 71) 101),Z2862⟩,⟨⟨Z535,(R Z4099 u62 62),Z535,Z535⟩,Z1220,Z2256,Z3235⟩,⟨(R u7 Z716 7),Z1506,Z2435,Z3508⟩⟩,⟨⟨⟨Z155,Z3776,Z155,Z155⟩,Z935,Z1839,Z2700⟩,⟨⟨(R u1 Z398 1),Z3955,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1099,Z2056,Z2895⟩,⟨⟨Z581,Z4143,Z581,Z581⟩,(R u57 Z1253 57),(R u37 Z2291 37),Z3324⟩,⟨Z758,Z1551,Z2465,Z3568⟩⟩,⟨⟨⟨Z185,Z3822,Z185,Z185⟩,Z974,Z1868,(R Z2777 u62 62)⟩,⟨⟨(R u42 Z456 42),Z3987,(R u42 Z456 42),(R u42 Z456 42)⟩,(R u7 Z1141 7),(R (R u42 Z2140 42) u58 58),(R u57 Z2927 57)⟩,⟨Z628,Z1362,Z2359,Z3375⟩,⟨(R u96 Z796 96),(R u96 Z1586 96),(R u50 Z2560 50),Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3694,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u50 Z873 50),(R u37 (R u1 Z1672 1) 37),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R Z296 u69 69),Z3880,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1021 u92 92),(R u101 Z1937 101),Z2833⟩,⟨⟨Z509,Z4049,Z509,Z509⟩,Z1195,(R u42 Z2225 42),(R u122 Z3201 122)⟩,⟨Z696,Z1469,Z2412,Z3449⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3735,(R u65 Z71 65),(R u65 Z71 65)⟩,Z907,Z1765,Z2680⟩,⟨⟨(R u71 Z362 71),Z3931,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1060,Z2030,Z2873⟩,⟨⟨Z545,Z4109,Z545,Z545⟩,Z1224,Z2266,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨(R u7 Z725 7),(R u96 Z1528 96),Z2445,Z3515⟩⟩,⟨⟨⟨Z159,Z3783,Z159,Z159⟩,Z945,Z1849,(R u101 Z2729 101)⟩,⟨⟨(R u65 Z424 65),Z3959,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1119,Z2060,(R Z2907 u128 128)⟩,⟨⟨(R Z596 u92 92),(R Z4150 u60 60),(R Z596 u92 92),(R Z596 u92 92)⟩,Z1300,(R u101 Z2311 101),Z3333⟩,⟨Z769,Z1566,(R Z2482 u128 128),Z3574⟩⟩,⟨⟨⟨Z189,Z3826,Z189,Z189⟩,Z980,(R u101 Z1890 101),Z2793⟩,⟨⟨(R u42 Z460 42),(R Z3997 u62 62),(R u42 Z460 42),(R u42 Z460 42)⟩,(R u7 Z1149 7),Z2170,(R u122 (R u121 Z2976 121) 122)⟩,⟨Z637,Z1366,Z2371,Z3386⟩,⟨(R u96 Z801 96),Z1592,(R (R u50 Z2565 50) u58 58),Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3710,(R u1 Z38 1),(R u1 Z38 1)⟩,Z878,(R u101 (R u65 Z1698 65) 101),(R u50 Z2648 50)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3884,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1028,Z1957,Z2839⟩,⟨⟨Z519,Z4087,Z519,Z519⟩,(R Z1206 u32 32),Z2232,Z3211⟩,⟨Z701,(R Z1494 u89 89),Z2420,Z3467⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3756,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z917,Z1791,Z2690⟩,⟨⟨(R u71 Z366 71),(R Z3935 u62 62),(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1074 u69 69),Z2048,Z2881⟩,⟨⟨Z568,Z4113,Z568,Z568⟩,(R u96 Z1228 96),(R Z2270 u106 106),Z3272⟩,⟨(R u71 Z739 71),Z1535,Z2453,Z3530⟩⟩,⟨⟨⟨Z163,Z3789,Z163,Z163⟩,Z952,Z1853,Z2753⟩,⟨⟨(R u42 Z444 42),Z3972,(R u42 Z444 42),(R u42 Z444 42)⟩,Z1124,(R u57 Z2076 57),(R u57 Z2919 57)⟩,⟨⟨Z602,(R Z4159 u60 60),Z602,Z602⟩,(R Z1311 u58 58),(R u42 Z2330 42),Z3338⟩,⟨(R Z779 u32 32),Z1572,(R Z2487 u128 128),Z3579⟩⟩,⟨⟨⟨Z264,Z3830,Z264,Z264⟩,Z993,(R u101 Z1899 101),(R Z2804 u114 114)⟩,⟨⟨Z480,Z4017,Z480,Z480⟩,(R u71 Z1165 71),Z2201,(R u57 Z3011 57)⟩,⟨Z652,(R (R (R Z1389 u89 89) u92 92) u123 123),(R Z2380 u106 106),Z3408⟩,⟨Z806,Z1605,Z2606,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3663,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u65 Z843 65),(R u96 (R Z1653 u92 92) 96),Z2626⟩,⟨⟨Z284,Z3840,Z284,Z284⟩,Z1000,(R u37 Z1911 37),Z2813⟩,⟨⟨Z493,Z4034,Z493,Z493⟩,(R u71 Z1174 71),(R Z2218 u105 105),(R u122 Z3092 122)⟩,⟨Z675,Z1396,Z2392,Z3433⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3718,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u50 Z884 50),(R u50 Z1728 50),Z2657⟩,⟨⟨Z334,Z3890,Z334,Z334⟩,(R Z1049 u5 5),(R u101 (R u71 Z1988 71) 101),Z2856⟩,⟨⟨Z526,Z4096,Z526,Z526⟩,Z1215,(R Z2248 u60 60),Z3232⟩,⟨(R u7 Z710 7),(R (R Z1499 u89 89) u125 125),Z2432,Z3501⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3762,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z926,Z1818,(R Z2696 u114 114)⟩,⟨⟨Z386,Z3946,Z386,Z386⟩,Z1091,Z2053,Z2888⟩,⟨⟨Z576,(R Z4128 u62 62),Z576,Z576⟩,(R u57 Z1245 57),Z2276,Z3319⟩,⟨(R u71 Z748 71),(R u96 Z1540 96),Z2460,Z3563⟩⟩,⟨⟨⟨Z182,Z3811,Z182,Z182⟩,Z969,Z1865,(R u50 Z2766 50)⟩,⟨⟨Z452,Z3979,Z452,Z452⟩,(R u7 Z1135 7),(R u42 Z2132 42),(R u57 Z2924 57)⟩,⟨⟨Z615,(R (R Z4165 u60 60) u62 62),Z615,Z615⟩,(R (R Z1335 u89 89) u92 92),Z2344,Z3357⟩,⟨Z791,(R u96 Z1583 96),(R u57 Z2503 57),Z3601⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3670,(R u65 Z26 65),(R u65 Z26 65)⟩,Z865,(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z293,Z3866,Z293,Z293⟩,(R Z1018 u92 92),(R u101 Z1934 101),Z2829⟩,⟨⟨Z499,Z4046,Z499,Z499⟩,Z1186,(R (R Z2222 u105 105) u123 123),(R u57 Z3118 57)⟩,⟨Z687,Z1447,Z2408,Z3443⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3724,(R u65 Z66 65),(R u65 Z66 65)⟩,Z901,Z1751,Z2666⟩,⟨⟨(R u7 Z341 7),Z3915,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1054,Z2011,Z2863⟩,⟨⟨Z538,(R Z4100 u62 62),Z538,Z538⟩,Z1221,Z2257,Z3236⟩,⟨(R u7 Z720 7),Z1508,Z2437,Z3509⟩⟩,⟨⟨⟨Z156,Z3778,Z156,Z156⟩,Z938,Z1842,(R u37 Z2710 37)⟩,⟨⟨Z410,Z3956,Z410,Z410⟩,Z1101,Z2057,Z2901⟩,⟨⟨Z590,(R Z4144 u60 60),Z590,Z590⟩,(R u57 Z1254 57),(R u37 Z2296 37),Z3325⟩,⟨Z759,Z1553,Z2468,Z3569⟩⟩,⟨⟨⟨Z186,Z3823,Z186,Z186⟩,Z976,Z1869,Z2781⟩,⟨⟨Z457,Z3991,Z457,Z457⟩,(R u7 Z1145 7),(R (R u42 Z2141 42) u58 58),(R u57 Z2928 57)⟩,⟨Z629,Z1363,Z2365,Z3382⟩,⟨(R u96 Z798 96),(R u96 Z1588 96),(R (R u50 Z2562 50) u58 58),Z3620⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3696,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z875,(R u37 (R u1 Z1677 1) 37),(R Z2645 u123 123)⟩,⟨⟨(R Z298 u69 69),Z3881,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1022 u92 92),(R u101 Z1939 101),Z2834⟩,⟨⟨Z512,(R Z4062 u60 60),Z512,Z512⟩,Z1198,(R u42 Z2227 42),(R u122 Z3202 122)⟩,⟨Z697,Z1470,Z2414,Z3456⟩⟩,⟨⟨⟨Z87,Z3741,Z87,Z87⟩,(R Z912 u114 114),Z1773,Z2681⟩,⟨⟨(R u71 Z363 71),Z3932,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1064,Z2031,Z2878⟩,⟨⟨Z546,Z4110,Z546,Z546⟩,(R u96 Z1225 96),Z2267,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨Z728,(R u96 Z1529 96),Z2450,Z3519⟩⟩,⟨⟨⟨Z160,Z3784,Z160,Z160⟩,Z947,Z1850,(R u101 Z2736 101)⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z3967,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1120,(R u57 (R u42 Z2067 42) 57),(R Z2909 u128 128)⟩,⟨⟨(R Z597 u92 92),(R Z4151 u62 62),(R Z597 u92 92),(R Z597 u92 92)⟩,Z1302,(R u101 Z2317 101),Z3334⟩,⟨Z771,Z1568,(R Z2484 u128 128),Z3575⟩⟩,⟨⟨⟨Z190,Z3827,Z190,Z190⟩,Z987,(R u101 Z1891 101),Z2794⟩,⟨⟨Z467,Z4013,Z467,Z467⟩,(R u71 Z1158 71),Z2191,(R u122 (R u121 Z2979 121) 122)⟩,⟨Z638,Z1367,Z2375,Z3388⟩,⟨Z802,Z1594,(R (R u50 Z2566 50) u58 58),Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3712,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u50 Z879 50),Z1712,(R u50 Z2650 50)⟩,⟨⟨(R u71 Z320 71),Z3885,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1030,(R u37 (R u7 Z1962 7) 37),Z2841⟩,⟨⟨Z520,Z4088,Z520,Z520⟩,Z1209,(R u42 Z2234 42),Z3213⟩,⟨Z702,(R (R Z1495 u89 89) u125 125),Z2421,Z3469⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3757,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z919,Z1799,Z2691⟩,⟨⟨(R u71 Z367 71),(R Z3936 u62 62),(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1075 u69 69),Z2049,Z2882⟩,⟨⟨Z569,Z4118,Z569,Z569⟩,Z1231,(R Z2271 u106 106),(R (R Z3288 u32 32) u62 62)⟩,⟨(R u71 Z740 71),Z1536,Z2456,Z3531⟩⟩,⟨⟨⟨Z164,Z3791,Z164,Z164⟩,Z958,Z1854,(R u50 Z2754 50)⟩,⟨⟨Z446,Z3975,Z446,Z446⟩,Z1125,(R u57 Z2080 57),(R u57 Z2920 57)⟩,⟨⟨Z605,(R Z4160 u62 62),Z605,Z605⟩,(R Z1312 u58 58),Z2333,Z3339⟩,⟨(R Z782 u32 32),(R Z1574 u32 32),(R u57 (R u50 Z2490 50) 57),Z3589⟩⟩,⟨⟨⟨Z267,Z3832,Z267,Z267⟩,Z994,(R u101 Z1901 101),Z2806⟩,⟨⟨(R Z489 u106 106),Z4026,(R Z489 u106 106),(R Z489 u106 106)⟩,(R u71 Z1167 71),Z2203,(R u57 Z3012 57)⟩,⟨Z657,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2382,Z3424⟩,⟨(R u1 Z814 1),(R u96 Z1634 96),Z2615,Z3656⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2267080 ok2267080)
