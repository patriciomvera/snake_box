import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2446918 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 138548935098396) (lf 155653) (lf 155653)) (lf 95119098552483) (lf 8560262138234951729288) (lf 16846266603)) (node (node (lf 112711552868493) (lf 12482797626) (lf 112711552868493) (lf 112711552868493)) (lf 129204227498147) (lf 46734814781461) (lf 974899)) (node (node (lf 46732801187861) (lf 138552693194836) (lf 46732801187861) (lf 46732801187861)) (lf 6863008549520194945170) (lf 16980386011) (lf 8523751521)) (node (lf 981871590655615122) (lf 1499311) (lf 128108474179749) (lf 1409031))) (node (node (node (lf 4630683653) (lf 131952670539816) (lf 4630683653) (lf 4630683653)) (lf 6641602578041397330052) (lf 1925339) (lf 132507057873069)) (node (node (lf 1433759) (lf 1597519) (lf 1433759) (lf 1433759)) (lf 7449468967) (lf 122610110881991) (lf 1859763)) (node (node (lf 117108525670533) (lf 139653278580836) (lf 117108525670533) (lf 117108525670533)) (lf 101167217803412) (lf 1008926177527169180) (lf 3178765)) (node (lf 10805829783) (lf 581699) (lf 131407143526599) (lf 14362402902))) (node (node (node (lf 581639) (lf 16107536496) (lf 581639) (lf 581639)) (lf 127005338443943) (lf 909391) (lf 9298226494919463764140)) (node (node (lf 10805715081) (lf 17046683715) (lf 10805715081) (lf 10805715081)) (lf 132503030849709) (lf 5973401625) (lf 16577781943)) (node (lf 100615985504407) (lf 3825655833) (lf 140202699612375) (lf 3227943)) (node (lf 15100813471) (lf 97926681079912863791333380) (lf 7047274569) (lf 98966247473176))) (node (node (node (lf 92918464454789) (lf 138550545711156) (lf 92918464454789) (lf 92918464454789)) (lf 128104447402149) (lf 8265082710607389065360) (lf 9372026984762365821102)) (node (node (lf 7748434236364146507923) (lf 15034081376) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3691421747) (lf 119311441666201) (lf 16846119099)) (node (lf 88520954929301) (lf 549472143847866410) (lf 7181492323) (lf 3293515)) (node (lf 15235063971) (lf 98531217785703672605851654) (lf 128108608430249) (lf 92369446043676)))) (node (node (node (node (lf 1335429) (lf 100066832859176) (lf 1335429) (lf 1335429)) (lf 125905692565667) (lf 745549) (lf 16846250155)) (node (node (lf 918828891648401540) (lf 13893058618) (lf 918828891648401540) (lf 918828891648401540)) (lf 1053944579064422562) (lf 396363501956268052) (lf 811091)) (node (node (lf 99516071190675) (lf 126458199326806) (lf 99516071190675) (lf 99516071190675)) (lf 270246767524986916) (lf 16980336797) (lf 925793)) (node (lf 270233571774644244) (lf 2089119) (lf 8707908163813707907236) (lf 12214919222))) (node (node (node (lf 11074084997) (lf 12215222326) (lf 11074084997) (lf 11074084997)) (lf 30239321546787) (lf 1712333) (lf 139104396091621)) (node (node (lf 1187857) (lf 14362001475) (lf 1187857) (lf 1187857)) (lf 11745452199) (lf 9076798002144061571222) (lf 1040503)) (node (node (lf 7822122132367603810436) (lf 138554572243056) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 531455546046693414) (lf 1135030265628426396) (lf 3244303)) (node (lf 14966579351) (lf 1630403) (lf 9076870068535266394278) (lf 15301927012))) (node (node (node (lf 1630343) (lf 102266661453876) (lf 1630343) (lf 1630343)) (lf 8486285992611741450374) (lf 1958095) (lf 62129856897071)) (node (node (lf 14027071633) (lf 117661166649416) (lf 14027071633) (lf 14027071633)) (lf 11879686313) (lf 5973385289) (lf 8389615723)) (node (lf 118209782210711) (lf 3825541145) (lf 1843297) (lf 3211569)) (node (lf 15100813469) (lf 112713432342661) (lf 62129454227497) (lf 13087473688))) (node (node (node (lf 92919001391241) (lf 13087719478) (lf 92919001391241) (lf 92919001391241)) (lf 128105521160357) (lf 5839167571) (lf 4169459615997977296944)) (node (node (lf 46730922074131) (lf 15436734566) (lf 46730922074131) (lf 46730922074131)) (lf 3959873587) (lf 123709622395033) (lf 68727664902204)) (node (lf 7969714099905612644488) (lf 1126002723126591642) (lf 15369789603) (lf 3244383)) (node (lf 15235113123) (lf 8486430125394151096454) (lf 132506789159081) (lf 102265050841116)))) (node (node (node (node (lf 1335443) (lf 109962437656616) (lf 1335443) (lf 1335443)) (lf 125905692598437) (lf 1695949) (lf 68727060930667)) (node (node (lf 647215) (lf 125356808634426) (lf 647215) (lf 647215)) (lf 1062946280693907620) (lf 14564368533) (lf 2056439)) (node (node (lf 117110136283283) (lf 125359358771296) (lf 117110136283283) (lf 117110136283283)) (lf 270246767524872212) (lf 16980385997) (lf 3219847)) (node (lf 88521223348365) (lf 17114259631) (lf 1892455) (lf 1597575))) (node (node (node (lf 13221601413) (lf 13423181896) (lf 13221601413) (lf 13221601413)) (lf 56628540153895) (lf 15906480325) (lf 139104396091565)) (node (node (lf 5435957257) (lf 15301640259) (lf 5435957257) (lf 5435957257)) (lf 16040452263) (lf 1777753) (lf 8523800631)) (node (lf 47830433718291) (lf 12416639143) (lf 69825364418591) (lf 3178773)) (node (lf 53328528793625) (lf 46734412161093) (lf 9076870067985174806694) (lf 16107233392))) (node (node (node (lf 40133852209157) (lf 12080242740) (lf 40133852209157) (lf 40133852209157)) (lf 26940786663433) (lf 101553901350691461298487312) (lf 140203907735787)) (node (node (lf 1543675923) (lf 131954818023496) (lf 1543675923) (lf 1543675923)) (lf 16174686381) (lf 53332287234073) (lf 17114833147)) (node (lf 1253401) (lf 12416639129) (lf 15101321377) (lf 3178821)) (node (lf 15100813457) (lf 125908377247941) (lf 7584161865) (lf 116558433779736))) (node (node (node (lf 6198790635083801870468) (lf 116560447045686) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 8560081976655523119240) (lf 5839151123) (lf 132507057856689)) (node (node (lf 15944596496389) (lf 16913129596) (lf 15944596496389) (lf 15944596496389)) (lf 12550840499) (lf 1794139) (lf 17114783983)) (node (lf 7969822190145161560200) (lf 68723570810909) (lf 1876069) (lf 3285391)) (node (lf 55528088969251) (lf 3837319124235667931144) (lf 1080992018976014504) (lf 10469629980)))) (node (node (node (node (lf 1089541) (lf 117659019165736) (lf 1089541) (lf 1089541)) (lf 99517413499013) (lf 1794255) (lf 68726792429645)) (node (node (lf 1433745) (lf 139650460008506) (lf 1433745) (lf 1433745)) (lf 1062946280693858444) (lf 4353854988144777773126) (lf 2056419)) (node (node (lf 99516071190661) (lf 139653010145376) (lf 99516071190661) (lf 99516071190661)) (lf 101167217918116) (lf 14295867549) (lf 3326211)) (node (lf 1302559) (lf 1515681) (lf 4353927054535982366758) (lf 1695879))) (node (node (node (lf 1105927) (lf 14362706006) (lf 1105927) (lf 1105927)) (lf 96218610196643) (lf 15906480269) (lf 130307497500845)) (node (node (lf 9731940489) (lf 16107044931) (lf 9731940489) (lf 9731940489)) (lf 62125695639569) (lf 6510288983) (lf 17114783975)) (node (lf 47832447049751) (lf 31339772813337) (lf 140202833862875) (lf 3277089)) (node (lf 10625756950164884652048) (lf 55530236715013) (lf 57731273498697) (lf 17046757502))) (node (node (node (lf 40134926016521) (lf 123157382692916) (lf 40134926016521) (lf 40134926016521)) (lf 3837174991453258285064) (lf 132506252353737) (lf 140203907735727)) (node (node (lf 10403094675) (lf 14228774996) (lf 10403094675) (lf 10403094675)) (lf 132503030800529) (lf 119311441764553) (lf 17114816747)) (node (lf 3246879176145877778452) (lf 101716973658265) (lf 1859683) (lf 3342663)) (node (lf 2886000675) (lf 8412670172895966150788) (lf 128108608659657) (lf 126454038577176))) (node (node (node (lf 1155085) (lf 126456051843126) (lf 1155085) (lf 1155085)) (lf 1400875) (lf 14698602707) (lf 1085498367650955440)) (node (node (lf 46730922074117) (lf 123159530176596) (lf 46730922074117) (lf 46730922074117)) (lf 12282388643) (lf 1794203) (lf 1040509)) (node (lf 102815008792731) (lf 1532087) (lf 486445941139456068) (lf 10201653272)) (node (lf 55528088969221) (lf 128107668906121) (lf 7315742763) (lf 123155772080156))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 139648446742556) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 99517145063587) (lf 8560262142083443769480) (lf 15906726059)) (node (node (lf 95118293049477) (lf 13087752250) (lf 95118293049477) (lf 95118293049477)) (lf 129205167038635) (lf 48933972254741) (lf 1007715)) (node (node (lf 46732801122309) (lf 139652204838996) (lf 46732801122309) (lf 46732801122309)) (lf 1482805) (lf 15101288605) (lf 1024113)) (node (lf 981886983952621714) (lf 1499295) (lf 130307497435301) (lf 1409159))) (node (node (node (lf 4630814725) (lf 138549740404776) (lf 4630814725) (lf 4630814725)) (lf 8412490009117514285188) (lf 1053962173398220994) (lf 139104127639781)) (node (node (lf 1695903) (lf 1695939) (lf 1695903) (lf 1695903)) (lf 11879702695) (lf 119311441649815) (lf 1728691)) (node (node (lf 117110136348821) (lf 131956831289446) (lf 117110136348821) (lf 117110136348821)) (lf 1499191) (lf 1135030266031145116) (lf 3244301)) (node (lf 1319071) (lf 680003) (lf 131407143526567) (lf 15033171975))) (node (node (node (lf 1122439) (lf 16912842876) (lf 1122439) (lf 1122439)) (lf 127005875314855) (lf 1712335) (lf 1957999)) (node (node (lf 11879456905) (lf 17047249022) (lf 11879456905) (lf 11879456905)) (lf 11879702697) (lf 53332287332425) (lf 16577650871)) (node (lf 118208171548823) (lf 31339638497305) (lf 8265145767599913156766) (lf 3244331)) (node (lf 88521223381137) (lf 97926681115943859833552900) (lf 7047274537) (lf 100065759117336))) (node (node (node (lf 92919001325701) (lf 139650057355316) (lf 92919001325701) (lf 92919001325701)) (lf 101716705222823) (lf 8855378520966094717072) (lf 9372022478413690945710)) (node (node (lf 1220629) (lf 15301640271) (lf 1220629) (lf 1220629)) (lf 3959857203) (lf 123709622493385) (lf 2072701)) (node (lf 88520954912905) (lf 549472143847866394) (lf 6913024035) (lf 3342667)) (node (lf 11476983971) (lf 98531217821735768159698950) (lf 132506789388489) (lf 11544002588)))) (node (node (node (node (lf 1597573) (lf 102265856147496) (lf 1597573) (lf 1597573)) (lf 125906229436579) (lf 745551) (lf 9224444023324234498218)) (node (node (lf 918828892453707908) (lf 116560715481146) (lf 918828892453707908) (lf 918828892453707908)) (lf 130303739125925) (lf 48384216432660) (lf 811059)) (node (node (lf 117108257235091) (lf 131955757547606) (lf 117108257235091) (lf 117108257235091)) (lf 270246767524986900) (lf 15101239501) (lf 3162371)) (node (lf 270233571774595084) (lf 17114292407) (lf 1044961022799544484) (lf 12482723847))) (node (node (node (lf 13221568645) (lf 12483657786) (lf 13221568645) (lf 13221568645)) (lf 56627600613411) (lf 15906513101) (lf 132507057823949)) (node (node (lf 1140957193) (lf 14362894422) (lf 1140957193) (lf 1140957193)) (lf 1433771) (lf 9076770979996205891734) (lf 974951)) (node (node (lf 7822230220957683957892) (lf 139654083887216) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 531455546046693398) (lf 1826911) (lf 3260687)) (node (lf 1826975) (lf 1728707) (lf 8781695141208057757862) (lf 15435874311))) (node (node (node (lf 1122313) (lf 12080144436) (lf 1122313) (lf 1122313)) (lf 8486322024707295297670) (lf 1712209) (lf 69826438291503)) (node (node (lf 14027202705) (lf 123158724870216) (lf 14027202705) (lf 14027202705)) (lf 97318390276241) (lf 48933972287513) (lf 8389615707)) (node (lf 6715326495144419672198) (lf 12416639157) (lf 436900846807679008) (lf 3244337)) (node (lf 10805780625) (lf 125908377215173) (lf 7047258185) (lf 109961363914776))) (node (node (node (lf 110511187435657) (lf 109963377180726) (lf 110511187435657) (lf 110511187435657)) (lf 128105521160329) (lf 6107603027) (lf 132507192107241)) (node (node (lf 29139004465171) (lf 16107044943) (lf 29139004465171) (lf 29139004465171)) (lf 3691405347) (lf 977398781112287384) (lf 16980590828)) (node (lf 7969822190145161576596) (lf 33539064504349) (lf 15772475619) (lf 3318163)) (node (lf 8338730055520019054755) (lf 8486466157489704943750) (lf 1080992019110461608) (lf 10469531676)))) (node (node (node (node (lf 1597587) (lf 11274936360) (lf 1597587) (lf 1597587)) (lf 99517145063557) (lf 1679555) (lf 68726792478821)) (node (node (lf 9961593105864873607174) (lf 126456320278586) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 8707655931444491223180) (lf 14295802005) (lf 2023651)) (node (node (lf 86321931657349) (lf 126458870415456) (lf 86321931657349) (lf 86321931657349)) (lf 101716973740181) (lf 15101173917) (lf 3227907)) (node (lf 10805813397) (lf 17114259615) (lf 4353927054535982596166) (lf 13422878792))) (node (node (node (lf 11074183301) (lf 1409103) (lf 11074183301) (lf 11074183301)) (lf 56628540137507) (lf 13758931085) (lf 132507057627309)) (node (node (lf 3288604689) (lf 15302418532) (lf 3288604689) (lf 3288604689)) (lf 1958063) (lf 48934106603593) (lf 7986798679)) (node (lf 30238650343447) (lf 9076626847213796245654) (lf 105785658228184424664121374) (lf 3277079)) (node (lf 18143888220177) (lf 55530505183301) (lf 1908841) (lf 16912449543))) (node (node (node (lf 40134925950981) (lf 13893009460) (lf 40134925950981) (lf 40134925950981)) (lf 31339370061861) (lf 132505178579145) (lf 132507192090799)) (node (node (lf 1812127763) (lf 138551887888456) (lf 1812127763) (lf 1812127763)) (lf 132503030833297) (lf 6510288921) (lf 16980599019)) (node (lf 18143619768341) (lf 101717107875993) (lf 15101272273) (lf 3342661)) (node (lf 8264866511433774596240) (lf 125908377182341) (lf 7584161833) (lf 117657945423896))) (node (node (node (lf 7379382255801213173892) (lf 117659958689846) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 8560118005452542083208) (lf 14430150867) (lf 1085498367919587536)) (node (node (lf 29139004497941) (lf 17046683727) (lf 29139004497941) (lf 29139004497941)) (lf 12148170915) (lf 1827035) (lf 17114783967)) (node (lf 32437539397651) (lf 1423171021246464028) (lf 59930162520133) (lf 3252619)) (node (lf 55528894275619) (lf 3837319128084159971336) (lf 1925227) (lf 13892812828)))) (node (node (node (node (lf 1409359877) (lf 123156577386536) (lf 1409359877) (lf 1409359877)) (lf 125906229502117) (lf 1925327) (lf 13429734148749317144652)) (node (node (lf 1695889) (lf 13422362691) (lf 1695889) (lf 1695889)) (lf 3288719399) (lf 4353854988144777773078) (lf 2056403)) (node (node (lf 117108257235077) (lf 126459138850916) (lf 117108257235077) (lf 117108257235077)) (lf 101167217918100) (lf 16980287645) (lf 3350935)) (node (lf 6375612447) (lf 12349472928) (lf 131407277777123) (lf 14227767303))) (node (node (node (lf 73735) (lf 15033794656) (lf 73735) (lf 73735)) (lf 100616656707747) (lf 663631) (lf 139104127393965)) (node (node (lf 10805715085) (lf 16107724912) (lf 10805715085) (lf 10805715085)) (lf 1369155862660497424) (lf 53332287348761) (lf 17114783959)) (node (lf 84023517546408279781031942) (lf 3825655861) (lf 140202833862871) (lf 3178789)) (node (lf 10805829789) (lf 55531042086981) (lf 57731273498665) (lf 85772107743256))) (node (node (node (lf 40134926082057) (lf 125356405981236) (lf 40134926082057) (lf 40134926082057)) (lf 3837174995301750325256) (lf 123709085524113) (lf 140203773485287)) (node (node (lf 12013707411) (lf 14362001487) (lf 12013707411) (lf 12013707411)) (lf 16174686353) (lf 119311441764505) (lf 17114816731)) (node (lf 3246879172297385738248) (lf 12416524441) (lf 6913040483) (lf 3162443)) (node (lf 11208532131) (lf 1630279) (lf 128108608659625) (lf 131951596797976))) (node (node (node (lf 1207006482650996740) (lf 131953610063926) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 1342130966160039970) (lf 14430134419) (lf 1085497268139327664)) (node (node (lf 46732801155093) (lf 125358553464916) (lf 46732801155093) (lf 46732801155093)) (lf 12282388627) (lf 14698569883) (lf 8523849825)) (node (lf 102814874558611) (lf 1532079) (lf 486445941139456036) (lf 10469212167)) (node (lf 55528894275589) (lf 8560262142083443769540) (lf 4501501009324950700074) (lf 125354795368476))))) (node (node (node (node (node (lf 1106053) (lf 11544100904) (lf 1106053) (lf 1106053)) (lf 125905424130211) (lf 8560262142083443753096) (lf 16846282987)) (node (node (lf 112711552966797) (lf 109963645616186) (lf 112711552966797) (lf 112711552966797)) (lf 1053937981860438178) (lf 48384216547396) (lf 1007699)) (node (node (lf 83418980732527781374738436) (lf 123159664394326) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 33538661720085) (lf 16980336853) (lf 1024097)) (node (lf 1286173) (lf 2089143) (lf 1062977070778040516) (lf 12080701492))) (node (node (node (lf 9463472261) (lf 139649252048936) (lf 9463472261) (lf 9463472261)) (lf 8412526037914533249156) (lf 7315497029) (lf 130307900350637)) (node (node (lf 1695919) (lf 14227767363) (lf 1695919) (lf 1695919)) (lf 1450159) (lf 9076798002144061571270) (lf 1126035161941164210)) (node (node (lf 117110136283269) (lf 138553901154406) (lf 117110136283269) (lf 117110136283269)) (lf 30239992635415) (lf 1135030266031079580) (lf 3162383)) (node (lf 1302683) (lf 811075) (lf 127008828350631) (lf 15033491552))) (node (node (node (lf 1237127) (lf 17047060606) (lf 1237127) (lf 1237127)) (lf 127005875298467) (lf 1695943) (lf 62129856929895)) (node (node (lf 14026940553) (lf 13422420040) (lf 14026940553) (lf 14026940553)) (lf 132503030849705) (lf 6510288981) (lf 2056315)) (node (lf 118209782161559) (lf 3825639465) (lf 9371954918371161129118) (lf 3309867)) (node (lf 10805813401) (lf 117111747322053) (lf 57731273269289) (lf 102264782405656))) (node (node (node (lf 110511187370117) (lf 102266795671606) (lf 110511187370117) (lf 110511187370117)) (lf 128105521160359) (lf 8855446076609906966672) (lf 1974385)) (node (node (lf 15944596496403) (lf 15302516836) (lf 15944596496403) (lf 15944596496403)) (lf 3557187619) (lf 123709622493337) (lf 8389615677)) (node (lf 119307817394325) (lf 549471593488007194) (lf 15504023779) (lf 3178833)) (node (lf 12013854883) (lf 127008023060679) (lf 132506789388457) (lf 98966515908636)))) (node (node (node (node (lf 1204359) (lf 11274838056) (lf 1204359) (lf 1204359)) (lf 99517413531813) (lf 876623) (lf 1941613)) (node (node (lf 647185) (lf 117660227125306) (lf 647185) (lf 647185)) (lf 130303739076749) (lf 14295916693) (lf 679987)) (node (node (lf 99516339626131) (lf 138552827412566) (lf 99516339626131) (lf 99516339626131)) (lf 252230719546621972) (lf 16980386005) (lf 3187075)) (node (lf 10537361557) (lf 17114292399) (lf 1062975421309026468) (lf 12483354682))) (node (node (node (lf 10000375941) (lf 1409091) (lf 10000375941) (lf 10000375941)) (lf 30239724216359) (lf 14027432077) (lf 132507057823917)) (node (node (lf 2214731785) (lf 15033172035) (lf 2214731785) (lf 2214731785)) (lf 16040452267) (lf 9076798002144061472918) (lf 974935)) (node (node (lf 1237015) (lf 139654889193596) (lf 1237015) (lf 1237015)) (lf 4353683833214512447510) (lf 53332690034775) (lf 3293455)) (node (lf 1318945) (lf 1859779) (lf 9076843046387410583718) (lf 15436144742))) (node (node (node (lf 22541129293829) (lf 13087703092) (lf 22541129293829) (lf 22541129293829)) (lf 1384489) (lf 53331750363153) (lf 110621361578709332567638062)) (node (node (lf 7674638256168252833928) (lf 125357748158536) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132503030833321) (lf 5973385241) (lf 8389615675)) (node (lf 7895918115861830975622) (lf 101717107974313) (lf 15101321433) (lf 3244349)) (node (lf 123705863905425) (lf 117111478853765) (lf 7047258153) (lf 10201194520))) (node (node (node (lf 110512261177481) (lf 12214460470) (lf 110512261177481) (lf 110512261177481)) (lf 6789194545579406164104) (lf 5704933395) (lf 132507192107217)) (node (node (lf 46731190509587) (lf 16107823216) (lf 46731190509587) (lf 46731190509587)) (lf 3691405331) (lf 1008925627905540248) (lf 2089087)) (node (lf 7969822186296669536392) (lf 68723570860085) (lf 15504007331) (lf 3309933)) (node (lf 1351717) (lf 1646665) (lf 1049465172316979368) (lf 13087506460)))) (node (node (node (node (lf 1597603) (lf 13892911144) (lf 1597603) (lf 1597603)) (lf 125906229469349) (lf 1794253) (lf 68727060930661)) (node (node (lf 1187975) (lf 131953878499386) (lf 1187975) (lf 1187975)) (lf 1062946280693907596) (lf 972894631594852500) (lf 2023635)) (node (node (lf 99516339658901) (lf 131956428636256) (lf 99516339658901) (lf 99516339658901)) (lf 99517816152213) (lf 16980385949) (lf 3252619)) (node (lf 10537312397) (lf 1144016572148727966) (lf 4353927054535982596134) (lf 647175))) (node (node (node (lf 13221666949) (lf 1695916) (lf 13221666949) (lf 13221666949)) (lf 56628540203047) (lf 1941709) (lf 139104127590605)) (node (node (lf 5436088337) (lf 15435874371) (lf 5436088337) (lf 5436088337)) (lf 1450033) (lf 5973401685) (lf 7986798647)) (node (lf 47832447000599) (lf 1515577) (lf 105785658223678075989245982) (lf 3244315)) (node (lf 53328528777241) (lf 55531042054213) (lf 62129454243941) (lf 16912539772))) (node (node (node (lf 22541666230281) (lf 116560312827956) (lf 22541666230281) (lf 22541666230281)) (lf 26940786647049) (lf 132506252353741) (lf 140203907735783)) (node (node (lf 3025491222364862709779) (lf 139651399532616) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 11879653521) (lf 5973286937) (lf 16980599003)) (node (lf 13745439023113) (lf 12416622761) (lf 15101206689) (lf 3211591)) (node (lf 1335331) (lf 7822338331541218279556) (lf 7047028777) (lf 123155503644696))) (node (node (node (lf 7379454313395251101828) (lf 123157516910646) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 8560118009301034123400) (lf 14698586323) (lf 1085498367919587504)) (node (node (lf 46731190542357) (lf 17047347326) (lf 46731190542357) (lf 46731190542357)) (lf 12148170899) (lf 1794259) (lf 17114718431)) (node (lf 50031738724379) (lf 1423205656064114740) (lf 55531981545509) (lf 3187075)) (node (lf 29139809902597) (lf 3837319128084159954952) (lf 7449976939) (lf 116558702215196)))) (node (node (node (node (lf 2483101701) (lf 125355600674856) (lf 2483101701) (lf 2483101701)) (lf 125905692565637) (lf 1794243) (lf 132507057873125)) (node (node (lf 1302663) (lf 13423370312) (lf 1302663) (lf 1302663)) (lf 7449485359) (lf 4353827965996922093590) (lf 2056371)) (node (node (lf 117110136316053) (lf 131956697071716) (lf 117110136316053) (lf 117110136316053)) (lf 828761849185206420) (lf 16980222109) (lf 3211529)) (node (lf 2080595991) (lf 1597507) (lf 128108608643239) (lf 14228185172))) (node (node (node (lf 188423) (lf 15302230116) (lf 188423) (lf 188423)) (lf 127004935774371) (lf 647239) (lf 9298240007368016167116)) (node (node (lf 11879456909) (lf 16912449603) (lf 11879456909) (lf 11879456909)) (lf 97318524526761) (lf 5973401673) (lf 17114783927)) (node (lf 100615582834835) (lf 31339772715033) (lf 123710025162911) (lf 3309861)) (node (lf 10805829785) (lf 55531042021381) (lf 7584161895) (lf 92369177608216))) (node (node (node (lf 79790579942186610048679940) (lf 126455917625396) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 3837174995301750308872) (lf 132505178546321) (lf 140203773452463)) (node (node (lf 14161191059) (lf 14362992726) (lf 14161191059) (lf 14161191059)) (lf 8855234388183685070992) (lf 123709622509769) (lf 17114816699)) (node (lf 3246879176145877778440) (lf 833265998702641304) (lf 7181475939) (lf 3195211)) (node (lf 11476967587) (lf 56630687899719) (lf 132506789404873) (lf 138548666662936))) (node (node (node (lf 95117487743109) (lf 138550679928886) (lf 95117487743109) (lf 95117487743109)) (lf 102816082665643) (lf 14698569875) (lf 974947)) (node (node (lf 29139004465157) (lf 126458065109076) (lf 29139004465157) (lf 29139004465157)) (lf 12550824099) (lf 16846119067) (lf 1040497)) (node (lf 120409073885339) (lf 1532063) (lf 468429893160960036) (lf 10470088732)) (node (lf 10773132748219717271556) (lf 7969930299079227113608) (lf 16040960235) (lf 126454307012636))))) (node (node (node (node (node (lf 1204357) (lf 98967321215016) (lf 1204357) (lf 1204357)) (lf 99517413499043) (lf 647245) (lf 16040943787)) (node (node (lf 918820095555379332) (lf 12482895930) (lf 918820095555379332) (lf 918820095555379332)) (lf 1053944579064430763) (lf 48384216547348) (lf 1007667)) (node (node (lf 86321931657363) (lf 125358687682646) (lf 86321931657363) (lf 86321931657363)) (lf 2213861519564692815892) (lf 14698586269) (lf 8389533793)) (node (lf 33537319477269) (lf 2089135) (lf 1062977070778040484) (lf 12214255623))) (node (node (node (lf 10000343173) (lf 12081004596) (lf 10000343173) (lf 10000343173)) (lf 1368103) (lf 14027432133) (lf 139104127639725)) (node (node (lf 927837191354318982) (lf 14228676692) (lf 927837191354318982) (lf 927837191354318982)) (lf 16040468655) (lf 8191327264458147414166) (lf 2023543)) (node (node (lf 6641530511650192507012) (lf 139653412798566) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 252231819058266134) (lf 1135026967093543068) (lf 3211535)) (node (lf 1302679) (lf 1614019) (lf 9076870068535266394310) (lf 15301640199))) (node (node (node (lf 1368199) (lf 100067638165556) (lf 1368199) (lf 1368199)) (lf 6715398561535624495238) (lf 1827023) (lf 69826572574823)) (node (node (lf 11879587985) (lf 116561655005256) (lf 11879587985) (lf 11879587985)) (lf 16174686383) (lf 53332287332377) (lf 8523849851)) (node (lf 118209782145171) (lf 3825639449) (lf 9371950412022486253726) (lf 3178801)) (node (lf 10805813393) (lf 125907840344261) (lf 7584161893) (lf 10201096216))) (node (node (node (lf 110512261111941) (lf 12214362166) (lf 110512261111941) (lf 110512261111941)) (lf 101716168319113) (lf 1728595) (lf 62129856946225)) (node (node (lf 29138736029715) (lf 15435874383) (lf 29138736029715) (lf 29138736029715)) (lf 3557187603) (lf 119311307448473) (lf 8389500989)) (node (lf 6789122479188201341064) (lf 12550758555) (lf 15772459235) (lf 3211615)) (node (lf 12013887651) (lf 7896134315035445444742) (lf 128108474212521) (lf 100066027552796)))) (node (node (node (node (lf 1335431) (lf 13087604776) (lf 1335431) (lf 1335431)) (lf 95119098552453) (lf 12175328519692063703106) (lf 62129722712165)) (node (node (lf 647199) (lf 123157785346106) (lf 647199) (lf 647199)) (lf 792728653582860428) (lf 117112149942421) (lf 549504032302579762)) (node (node (lf 117108525670547) (lf 139652339056726) (lf 117108525670547) (lf 117108525670547)) (lf 270245118056103956) (lf 15101239453) (lf 3195139)) (node (lf 10537361549) (lf 17114292383) (lf 1062977070777794724) (lf 1105987))) (node (node (node (lf 11074117765) (lf 1597612) (lf 11074117765) (lf 11074117765)) (lf 56628003282983) (lf 1679557) (lf 139104396091597)) (node (node (lf 3288473609) (lf 15033983072) (lf 3288473609) (lf 3288473609)) (lf 1433767) (lf 9076798001593970114710) (lf 974903)) (node (lf 30238247673875) (lf 531455546046595094) (lf 69825364451415) (lf 3326223)) (node (lf 18144022470681) (lf 1613893) (lf 9076870068535266164902) (lf 16107044871))) (node (node (node (lf 22541666164741) (lf 109963242962996) (lf 22541666164741) (lf 22541666164741)) (lf 22542605918217) (lf 62127843385361) (lf 132507192090855)) (node (node (lf 1204243) (lf 126457259802696) (lf 1204243) (lf 1204243)) (lf 11879686289) (lf 6510288969) (lf 8523833403)) (node (lf 7896026205551422750854) (lf 12416639145) (lf 15101321425) (lf 3350935)) (node (lf 15100813465) (lf 125907571875973) (lf 57731139051561) (lf 13892780056))) (node (node (node (lf 110512261243017) (lf 13893025846) (lf 110512261243017) (lf 110512261243017)) (lf 8560118009301034123428) (lf 6107619411) (lf 132507192107185)) (node (node (lf 46732801122323) (lf 16912449615) (lf 46732801122323) (lf 46732801122323)) (lf 12282405043) (lf 1008925627771322520) (lf 572024230805094494)) (node (lf 7969822190145161576584) (lf 68723570860061) (lf 8634112179769926238370) (lf 3244399)) (node (lf 29139809902627) (lf 3837319128084159971396) (lf 1080992019110232232) (lf 109961632350236)))) (node (node (node (node (lf 873787397950718084) (lf 116559507521576) (lf 873787397950718084) (lf 873787397950718084)) (lf 125905424130181) (lf 1925325) (lf 62129722662989)) (node (node (lf 1302673) (lf 138550948364346) (lf 1302673) (lf 1302673)) (lf 1062944631225090188) (lf 1761367) (lf 2023603)) (node (node (lf 117108525703317) (lf 138553498501216) (lf 117108525703317) (lf 117108525703317)) (lf 101716973625493) (lf 16980287693) (lf 3293443)) (node (lf 720662262378037388) (lf 1515697) (lf 4353900032388126785574) (lf 1105999))) (node (node (node (lf 13221798021) (lf 14228488276) (lf 13221798021) (lf 13221798021)) (lf 88859811084653856798556166) (lf 1679501) (lf 139104127590573)) (node (node (lf 5436219409) (lf 15436636262) (lf 5436219409) (lf 5436219409)) (lf 62125695688745) (lf 48934106603545) (lf 7986667575)) (node (lf 47832446984211) (lf 31339772813353) (lf 123710025195735) (lf 3178785)) (node (lf 53328528744465) (lf 46734143692805) (lf 7047274597) (lf 17046683655))) (node (node (node (lf 40133852274697) (lf 117659824472116) (lf 40133852274697) (lf 40133852274697)) (lf 3837174995301750325284) (lf 132505178579089) (lf 132507192058031)) (node (node (lf 10134659219) (lf 14227767375) (lf 10134659219) (lf 10134659219)) (lf 16174686377) (lf 123709622509781) (lf 16980598971)) (node (lf 48929945346057) (lf 12416622745) (lf 1013431976446263456) (lf 3227975)) (node (lf 2617548835) (lf 8412634141899923931268) (lf 132506789404901) (lf 125354526933016))) (node (node (node (lf 7379454317793297612932) (lf 125356540198966) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 8560118009301034107016) (lf 14295916691) (lf 1085498367919390896)) (node (node (lf 29138736029701) (lf 117661971955796) (lf 29138736029701) (lf 29138736029701)) (lf 12550856883) (lf 2056411) (lf 1148555360443678942)) (node (lf 10404368998033204142098) (lf 1423205656064114716) (lf 59930162274341) (lf 3219847)) (node (lf 55528894308389) (lf 114912455614661) (lf 7315742819) (lf 117658213859356)))) (node (node (node (node (lf 2483200005) (lf 126455112319016) (lf 2483200005) (lf 2483200005)) (lf 125906229436549) (lf 1925315) (lf 139104396091627)) (node (node (lf 1433735) (lf 647235) (lf 1433735) (lf 1433735)) (lf 3154468903) (lf 4353854988144777674774) (lf 1859795)) (node (node (lf 99516339626117) (lf 138553766936676) (lf 99516339626117) (lf 99516339626117)) (lf 99517749035156) (lf 1135030266031145164) (lf 3227913)) (node (lf 6375596055) (lf 565315) (lf 128108608413863) (lf 14362001415))) (node (node (node (lf 319495) (lf 15436447846) (lf 319495) (lf 319495)) (lf 100617059377319) (lf 778319) (lf 8855504637150434525356)) (node (node (lf 14026940557) (lf 16913031292) (lf 14026940557) (lf 14026940557)) (lf 11879702701) (lf 48934106505241) (lf 16577781975)) (node (lf 118207768879251) (lf 3825655849) (lf 140202833862815) (lf 3211559)) (node (lf 123705863954585) (lf 97926090784102505085681668) (lf 62129454243881) (lf 11543969816))) (node (node (node (lf 79791760605864921497911300) (lf 131953475846196) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 97318121824421) (lf 132506252353681) (lf 8855513644349823500462)) (node (node (lf 12013756563) (lf 15033172047) (lf 12013756563) (lf 12013756563)) (lf 1466419) (lf 123709622509721) (lf 16846250171)) (node (lf 3246879176145877762056) (lf 1531963) (lf 6778806307) (lf 3244363)) (node (lf 12013838499) (lf 98530627489893313900199942) (lf 132506789404841) (lf 139648178307096))) (node (node (node (lf 95118293082253) (lf 139650191573046) (lf 95118293082253) (lf 95118293082253)) (lf 102815948431523) (lf 1744981) (lf 974931)) (node (node (lf 46731190509573) (lf 131955623329876) (lf 46731190509573) (lf 46731190509573)) (lf 12550824083) (lf 15101288661) (lf 1040481)) (node (lf 120409073868947) (lf 2089147) (lf 486445941139210276) (lf 11275395112)) (node (lf 10773348921001831055364) (lf 8560226109437932765320) (lf 15906726115) (lf 131951865233436))))))
set_option maxRecDepth 524288 in
private def p2446918 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b440f68a490dae226412e8257054e128e46087b711e60d2c1ab887f0fbe0ba4357822900aa013c388832a854f1b4446188f513e2292421481ed14f2248412b822704ba012c53b88d50f721b4c34e86990d220c6c01985eb146e18bc21883ff080a128c54483eb02ca16a41cd82a70cc1128e34e869107ca128c4938333145621fa51bc0e30da2230c47a89f1149210a453b88d508fe1b4c49b8a35085e24641ff8405098a2a1448784e107ca2a0a2f5ca490d3a0c6c07186d103da29e412b822714ee235446188f50da62a2c4a78919098a2a1c3688921049a23d434e86910bd617744938a2b146e21fa545ca490d3a0c6c01986d1044e29e41268a7711aa11fc46188f50da62a242f585dd126e2a0e4938a83025117ae36986d10d321a442f583e50b620acc3304a898da21f7c2668a490d3a0c6c0718a87921e2a16234848694f329243688a7711aa230c47a89f10d3218d41e38a7895071a743488227046221fc540c34b0666035c18d4a7f842a0d5418c4a7d84360c7a53dc5d70b0d29de36888c311ea27c453b89210c6a292434c842f14f3163410d884494ef172c26483b5149229dc34e831f01c6122a53bc4c9076a07b45374a75841a2112539c147066529c6357887e94df15f4536c68909091d7e3af840e94d709e41b04a6988d21212533c55b0af129960a284aa94c704042614a618afa1a2424444c38986297e1da848a94bb06d452c4a5b8996296602d815e949b1aac4934a498da229245264a578bb6161a526c6d110c629344878a570dae2264171880306d6250252bc6d111ea1ee446186d50d3a1a6c3488335068a0cec1a3882510fe1f7c0a283810666090c1c180a7039601a40b784df09c215141f484ae94ab0d1c527c0fb0619293636888c311ea1b4c5268101149d293636888c311ea27c45268a518c762112526c469096a122436886d711320b8c3698a5108d21ab45264a538bd219ea528c8f511860dac527c937100529361d786c50d321a3c18781ed0aea16344904a4b87a21632524c8c30da623d449b471185d204bc09986af00061c3c38887270126291e1168328948b0aa40f182889487016c26a815a9483159c4a74a3f879e162a51ec6e90d0615ea51dca1d042e09cc2c3858b086200ac1ea4a39866a0cfc1a2834910fe218c3ef82ef146f05141994a358dd61b4c4a74a338aca1afc1f285d90b5925be35a896e94630b84517c33b061528b624783d4945716ec1188256945308c42e28258944f1bac21789f0944b03ec1884a23886a180c2114a2181b213e40c04731842e09ca082c003020a1c2c3ba8730943f15941e585d90b15287610b83d30b15286e0a184a89433195450bc679142b0e241634a138c3e19ca508c64f0ad6169a507c47909490b1616280a6941b18742b385849417046c24a4a0980ca0f3420042c785b60b1c053475b88ba029a386c70d0eb6103a503c55b0af528161958329026e08d4119895c94070f944ec869f0b59126e234849a940303ec265830b0d1a12224ffc6cf06c127f6358832a93f7073c1cd49d586aa27524fcc3cb0b0927de1f284ae8ebb15a42c3438f8eba103a1c6c38d071e029a4fac27f06d127261bd89c893e70af405349f18da61b5421149ef870e0e2405349ed84ea076c13b49eb84fe0a424f4c2cd042209da4f3c2ff05fa005a4f2c5650b09278e103831e93c3081c18c49df8c52161a4eec20d0631276e10682cd04ed27661f286bf0955275e23b849493ab0b24106827693a70f2c2c549d184760be419949cf8ab616dc2be49cd802e272e1d383a9080110e614782910872021a4e4c37d014d271e15281a3014d0b0e16180a6938b080c18c49c385e60c624e0c6310dd526fe2018401084e0f624abc6eb0da6255a4dec1cf02d1269634f8569134a12524ddc62d05a226e622c867a936f1aec25449b585ea26ce084831a93630b24106835504d926be16482d7108126b631b86ea9357139c085816c9353131424549a7841a20f2453c8a7002d2696085801681c311dc07049a391061e3400b49a189d2073c0b7499f85ae19d24cec6bb0ded266e16b867893331a842c549978126103c39387770eb9053619981a7029926561d7849493271b44375499188e612aa4c7c2f502220c6a4c6c5650bb616a24c5c4730951262630686ea930f08c42ca49858c5a0b4c14c80bf0cf5260e28985030845260626088c892ff11cc252497d85e20c624bdc5c3119d251e1c2894692f3072c1cd472f818a09c238dc75901261c6c397497780fe03324bac1e3049525ce0e081d1014d25c630686e892df08c4194494786b60e2416b80a700d2251a4b6c62d0436161a4b5c1f7061125a6171830a92cf0a6414a81dd0511259603f829892c711f43524961802e092406b833292bf001c00882228adf07842b7495d8006024c38787770e4d1c5600187138e2a1c4a4adc479095d2566170830a92af141428b842292ab12bc4a9c12d06552546170833b0619253e280851108452536071831e92970eec4a4c003081e1c4c3b9875e928f09d413b81db0495251622f82d90cf1250e1ad839a92830404185493f8e0a234a49ec5df048609d249dc8851122222c49cc3b50909107e20f8016926f142428e8422926b126c346832a926724cc25c84cf119124ce48284bd119524c625c84d30fa524be47b84b911f1) (ReplayFast.packedGroup 6 0x2c4e0fb883c96230b844b74b0f898a12d44824b0d8822106428f4b0b8d5a1abc439497788ba25da584c2e106512c0e168839a95bb18cc33b497b92f62b7257bc33b068e1f0a1ecc3a707b12a5e1b88a969107220c4c187e895e31774567c6550cf11b9638287030df21b94414887b10fe21a43c4886f10ea0b44579845916022b444c188730fce2b2623484b50202121a372c6f90e061c14371833b05c21b94422883b10822b2441f8acf15cb2b943f14acf88b220d43c1882f0a06260c3288a15106a20bc56e86770b6617a42f1860d100a20f40fb8a068dcb1be43828af10dca1e944708919159e2b8622e89ee959f1c1456789110e0a0b4437c891915c21abc58185e90bba206c57b891296070b4457088e10f4a19ec33c860d0c861954489855b140e164c2bc81f707b60ebc40d83ff00da27ba570c5b30b6e19e432a89128dcb0cec37c847f0dc60c0c57086e516061be42818b0795fe200a581c8c308b20b441708add0bd21774412896f124d2aee1b883088dcb0c0c371847f15c2116419d86e5096212d455d8b0295c3104420c8ae1160b06142934b0388b22bcc58185570a7622aa55dc4cd08fe025404f877915b62aea581c2d108b22c044c182e115e62b4457287f68dcb0b4422c8b01159e0b8419d86e5116623944c18ae50ff51b96168845916020c0c57f8ae10dca1e444c1877c95c311641688447156e1fcc2f481c90736155c274835c8dcb2bfc168845916022b3c1818af30dca002c00a87ed06fe0e1c4f7828900fe0334147806d04491b965798aff08b22b445708469150a03ec37284f30a06155c27487ba8dcb116417086af15ba108c2f485dd0a262afc3fe8aef0ab61b943474b018ca22bee310867695c3116457d8ae10fed2bfe1b88afd820228c257dc5b30bd2177440c890915ef07dc57786e7140d2b4626e8ad095e707444f74af1959e1be438187050dc624ac48a891d15e22bdc5428af312152bde3818705122a1be4495810101f61ffc3ed81c906fe22541b68aef104226bc4a14aef85c20cec4b54acf8df21c0c3828aef125624545678af695f303ec2434af78dc611fc38286f915de1c0c579890b1256245457887b111da2bd43ed8adb150a04043ff89ef00d601fc16780cc95eb03ec5424af38e061ec44768705122a1be449582e10676137456881cf03921f6c3ff80fb15d52bc63d888ed08fe12c425a84cd12161f6c56d8ad0959f1ec44768ace95df0b4431685e30cf62adc4dd845d0f4a27bc48c4aed88d212d42424aeb86e20c2a4f3c1f70619063e041818f13ce0da2574c689090215f2573c13f09512b961b889408b1308442b2858895c7038c0b54ae18a062b7256fc5e50b1d2b7633c867b086a17f42114adb838a073c2914ad9834e029a56bc4f509e61292526c6a914992b56217842907f52b4e1c18381014d2b4629d8557159f116c4f74acd86760d144044acb90de20544b788e895931ae432a85dd15962b345648565088a2a72566c6550d722b2c56484110886106c32086729597011c02485ae95932b0c50c4ac78d9a0d82562c54f0a7e0b1c33b4ac388be27ba560c69b0ded2afe40789830fc10e4e1c985d50b82207a4bdc3a707520fea1c9c97b10210b0e16a82c287230e441c980a6957b05140b74abb896212d42ab84470a7614fc3d080a6957301a40664ab78892110c33c452988d21272291c529082a148a398c0670e612ad609684a89567159454e4ab18f1a029a557c62d05312ab62b285670cc52aae36186a4955313245304aa7840209fc1474aa584fe07aa551c2d900da09d2385c7750e16000a550c13502b52a7e097815a8e3f1dcc38f4a9d8d7219542d34a9b8d7215b43524a238d360eac37584f51445058e060802702c601ca54cc437010d2a5e0808a9592c20c2a549c35506411d8e3b1840e952303cc1854a8f85e20c7a546c2e106592a2e0798a8986d60c2a543c44d07e52a0e24a86a3063d29e634f85b094ef189414c4a75863a1a8c24a4a6781e6057a52ec06f080129463428486949304cc097895c94730b84186496986da25a251ac3b514cd27c618689618d1a121a4abc1350d6e0caa4a7c3dd0b2d0afe16782bf014d24de2688a5c8e4f1c9c049430785c607dc1a183068e231b4447a88c302ca240c4f88a5112ad17ae08e831a8947114c33d41658da2292434e8165104a0d5453a8318854f1a74348801101ae2584157833282cb292434e8165066a0c6418d803301c61b4446187b90d220d243ef8109002e076c51c890f04a312d4542416594921b4453c89210b9a230c47a89f10dae226446087b711e61b4c34e8165063e0c64071834b06ae21fc3ef84cd04a20a9c0fc88450c7624dc0f88803094606d451a89188947057c0ac80550e210a9e12e84a304ad094652486d10d3a059418c83570fbe0d2c43f88c311ea27c436b88990da60a9c48c8251146e200a153c8f5118617aa0b2ca490da229e449085cd118623d44f886d711321b4c153816506960d5c43f87df146e200c12889190bd7294451a425181ea133435782e9036a057c128832882cb1b445248a7912421734153869d0636038c15a824d08fe230c47a89f10dae1b54369869b0d220e6c0d18a370bd6253c0b081651232151425484c5150d28de47a88c3126d17ae01981290022088c31d8a35086e074c04c8966854f)) (q (ReplayFast.packedGroup 6 0x22ae009879c914f00c404348a3852a0a3c310862d002a002c11248a1870e251a44ec88915a10a9e00682a6802f1ec400b48698f4a2272426c7b510d11f263bc87c8905f1e24426480f8f0a20ba3cec79d114d1fb63d0880e8efb1eb43f647778efa1dda3bac7a90ee91dce3dc87728ed71dfc3b547618f061d823abc7930ead1e6601a8a2c88471e6421147418f2e1d021d4c04907510e763c7839c8f23011c4ba43eb888a0faa1f3c44507cd0fa622283e88e9f1e643a743e3887a0f8a1f0c43d07c10f7e21e83de87c70e841f143e187420f821efc3a107bd108e3c88422802b0054211400b8016108a009c0130845005e45d8016913b22bc00b4869917e005a3e4c7c9002d21364348016905f213400b480f9156005a3f6c8b7002d1dde3f680168eeb22cc00b47739186005a3b5c80f002d1d8641780168eaf227400b474f9146005a3a0c8a1002d107620e801687530ea400b439d873a005a1d5c3ab002d104e2098016874f0e9c00b43ad875a005a38cc74f0e31103e3b5840e81271dac04940038ed6000a396c7730e811ca63b98756871f1ddc1c7470f8eee1c3a392c7750e49103e3b0840e81271cb404947258e4a024a38bc7290125000e38b80028e331c640014a058d662812524c447158925ee55b897a854f004c1534a43807a292251dc00b1475289e1d38a2693970d2452149a5875a26924dfc9cb137d29061d68a4094071afc5014aa38bd22a8a2c4c5db0b11220e4448882945b0e9c5164a0989ce2822556c5b7140d278e17989e293fb0ba44fe49e98bca27a24ddc5e3137508de01f82368c9b110432643c1873e0f0229ac43f0a6914ce21f853287870e7c1e143bf873e0efa02fc03b00bd017601d805c87c701041f143e180820f821efc04107bd114621d8450827700f409d4a2188922ab2232c44308c9278617989e087ab0e9c1ea4075808601d2038c04300e101ce021807288c7110c2314461888611820a7c045029d052e022814a92eb0aa44ba4249808e092232fc4490cbd091e02382468497011c125492f961e24ba2a2c4470a890f5e1d383d68cc31124330456f875a15ba2a3c4470a8d150e223854287d70ea41f543e787520f9a331c4490cc50fa61d483e880ef010c03b41638086058a0c6c18d14412d4e2ad859496a3224c2e08884969f1afc1f285a694bb0f9452e472b8e56024a4a0c2e112812d36236868e8e1f1c3c0014b4b80c209b25a4c3b507e12d1e1188258968b0e943474b438c8e261a5a0c5cd0ba6247259fc28105212cf6321859496770ed41f749c7898a27c2063c0c7138d2cd61b88a9496531a642d44ab98d1615ea4bbc57b0e6b1a2c18642c185a60b04053471380d625da0bbc17700061c4c39a418f831e2ca459a408b80d22ae40b88437005a022a59ac3850a4d2ca6594818e965f12d426687d296532ca45978b3496730b8c5834b37886a10dc14a46e5899a1b9259ac379070a1be43ef889901f60d1c4b44b33801a011400280430256059a597c6e308fe2b6c5974b318e062c9a597c35107352ca616882cf16512cb61a383450f792cae0a284a696530e145958b2915a52cae37c87b8956322245584b298e0623b2593c6f912552c1e07d830a95cb0e1448c4983885224ee21a86768dcb03ec4f845238c5a163a0c7c18f10520cec1708ae50e06148c0c78835105e260c372883109921e0c23f8841160e20ac1b686f9108a194449d89ef164b0b6c22f86769277183430e893a960f063c4b8c37f0a4f1be4422418f8a461b9423f86e30e061be40c7852712e21e2443d887f0fce2bcc168837102020dfc43282e306160cd41cd4abf83ca1a924b8c33b05c225c453b8abf12821ffa55fc97114ee0b8419d8abf12821fba55fca7705c20cec55f82d114ee0c240f6829104f20c2c0808ac70fd12afe264847f0c1a18b449dc6e90d0a1b3449d4a7786e20db43f4497186fe2c1a0c7c18f14ee1124221888911da1b341b682d112e219da53bca7710d21e2443d887f13060b445964a7794ee0b4416787b113de24aa53bc2e1031e29dc3c8878d0f621ee44c186cd06da1b645924a7783920e6c0c78a7706b62c9c44a8abf0fb52c9e5938b2916562cb64f7845f16012cae170833b0fbe226407d836d06152ca64c188c313de0e1c03f8966964f0614310898311061f2455fc36d146303ec5184a7785c20cec0c78abf112a22ec495882106da260c4f7830915de01fc0f68a7712392afe55f8b2713de0e1c22f807f1602259a593c2e106762264366836d061207b45358290957f0614310862d1306220c55f88b306da2bba0c7c18f06fe23d20c7c18f05a20dfc495418f86fe1ee449588c3130618840c74b258ca21884580854f0dee1a4c535860a96470d741cd418f93060a0c36f818f05292c3657484848a47148c382883a8a4711fc38287030df221d448a89190676148c3ea80fb06fe2abe4b4888e8a470b44170833b0f4a1b8c2918b0d15b60e6c1ad837f13de206c447807f06da0c2457781ed155e2442590c6550ce91cde39b8092963f132426288ca8e6f1c943ba8736963b18b4108858e9637190c33a4b198132025c1ca4b17888e110c2ab4ad18f1a2b4444644ad8462191c2cc44a7894e1a542564527882210642934771844e08c4519883e8e571dc4395446588521192538c6a914e12c5626284cd0fa9) (ReplayFast.packedGroup 6 0x223c3818895184e1f144fd833506a20d5c1ad88651092202c57782e11122175c4b78892984f32ac6568cab0e0622541a5835510ca202c65788910bae224c3748687184d32be2648c20995b0cd44248cad112228061da8a00995b054437c88990e0622542f2838506b932ae37c88990e062254382888f11121e341c38973160620aa654c2e10611329e1668674994b1d9c29941b7836e05724aec22d04522572651c24f02b532860d4814a993f0b4431685850b0e19ec10e842707a9325e35a8135097e0f7464b4c9d8a761294253847b034e052a64dc2f305ea268a631c33d18c532666188726992f0cb464ac68d0939324e27985449923184c0f88948991f1ad409a83dd0a513236071815e991703a407c870e991318cc5b54c8798620cb2642c5650ad2092a34ac6950929320e0e38ad299030ed439a4c7f83ee15fa63ec5f3129131ee013803304e531e61478603051131de113859898eb07b418f4c73895612940d48c7181ae052a637c3dd0b313186630858498db21240fb8890976311a424c460f8c1e2ec261ec57d009630f2635c56b0d4931a608d8495005605b2633c3cd14153196079893698c71a3433f8be498c300dc1ea4c5f85c22c1a62ec7190ea5316e1c3865e98b3071c62bc2d50735315636986ea8e6b03ec39a4c4d98aa189c6264c558dd61b4c626c8890a0a3132629c6290dd6289c34c858498a3082410e841e988f0c7453a82f505e6311a627c5650b59313628b8b6a989708545494c4989b212524efc5e513bd311e1e983a6988b19fc234846d0b2e310e387875507bd31060fd830c858b0b641624c3f806604a261ec3af07f91cd61a181f70e6a07dc2be41a18342052a619c459080926861a88145186626820f2c1e5048d30ee02780f102bd30e62378471129130de3618145132130d617c82fb074d30ce0358ad298630bac176870e985f04d41974add85a6115c56e4c2d879630a42c54c2b8a7625fa614c69f092930261cd8c091055309e19e896e984b0ac41234c238436148a610c3b50b9e29b65368578983f086c4cc8b92983b0c6c19082f505e6086c60dc21f0ec1303e3fe811f181d30663f3811f105d305e086831e982b12dc5424c13898e121a608c47d05ea1a92607c7fd021a1df24b6c56512d9303648e88d11246086c5f44965859e2592605c39b18130b3c4f74c0785420a7412b4a4785d2291a602c2e902660caa601c6510db21bda600c3ef11892ffe3af855f0e292ff63bd87eb132d0dce38a874d06e52fee1de81f914c11db6174896e8c37186c207876c97f30c7c17a82f3002d2fde235848497eb016c1f84bf389aa231a5f8c7f9021a047c4344bef80b60fca5f6c2f5105d2fae1d1839f09092f362af8bcc97d315942ec85868f4f238c45887a7132d27de35f89f697cf19142c94bad86962eb41cd47478e8e0aea5f2c32916ce0caa5f1c5690b192f8602781f904b92f7e12e81d704b52ed60da81588c2f2eac5da8617071d2f7630b860f0aee1d8c38c846d01d212225edc8f1002a002c009884c8e4323643904b6d8daa1b4c3e7800b16d92e065ea8b8097b301540d9815e97072e0c5ebc6310c762f4a5eac6290c6a2f4e47680150016004c00b4b81923a2394317801500162e025e8cbd1178718c45e1449b8d5a126a5e8c8410c5220f25e7c1f712ed2f360f8857a97970bbc1a58318979307dc4a84b6d8f9e1b4c36a8b6c803b095c00e825a978f016c12c4b45968a0ba44334bc585de0d2c18d4bc38c6e24725e0c04f02bd2efe1d583ad0d492ef6212848a9777244410d883a97730e8c1cf8488976f1c9c5bf870e8e6f1cdc0dc4b4587462d125dacbab0afe0eec1c74baf902a2eba5d9c21906412ec630b875e975f002c00a80130ed52eb61c182c69757183c2ae857a975311ac24348ab8af6095c2ac82270b511c8600588aa8e1b1c343904ba787360e0c15f4ba58b6223a25d1c46917312da60058b689743115433d4b9f807a00ec0ad4149829212aa5bec85316f92e76177825d04b607b4113831d0666038c096815a973721bc00a800b002620ba0a4c1490a8a12925ccc4c701ea121a5cbc21f147d2e5617783189727086c18c4b91876a15f25c7c7170e520f825c6c6b5046216ec2ad85969717173c1da8a6096d7002c5b54b8980aa06dc0af4a7994f212ba5c3c33d02be056402a8a42970b013c12c40d588da04bc06a4b83906a21043178b7380162dca5c0c0130ee92dfe236848696fb0054009800b101d2dee179884c96f30bd4086831a96ef129c254804908f211ec00a83aa9693173c5a44b7580061d1413d4b73802600543b04b7183da0c625b7c6b105d20cf44fe8b6706512db600a80130f912dae00a801313452da600a80130eed22ae00a88aa96cf08b41148a4296cb0edc245471b887a1c6c1f144318b16161c21883d496c71ac41944b618d72196c2d34b5f9222173440d4b5d88be19ea5adc65b0ad6182a5acc8e109a61f3a568cad111c12d5e3e484c10fd92d563ef84d312312c3e43484d30f9124c6498890509821f52568c4b911b92b163ef84d511a9260656289810f952b1625e84d50fa528b625384a90d7e0fa24bac5670d49251e17f82fd0839230e035845d019922fe17282e70e2922ee16789c8916f0bf41b448b38d361252457c7e103ee1fea2d7c2e1065516ae2d586930b5d))) (q (q (ReplayFast.packedGroup 6 0x342e06280709a130f2c24a4bb58c4e1baa25dc13509762ed2683c223063d34161188c969a07053c0b74d0189fe142c00a4cff91ea00540098772999f156c2dc857a850b0dec1b481dd050905fe0bf82ff00221084667836899fb1a4c2c34c4f84861b046274cc585aa33125a5c2d5169533366268ccc8e63179c3984ccd848617846664cfb98b22b4a627c5db189d33e61a3880699ef1b4c31186ea99530ebc1f7468783e61a1a0a6cce102990f9e02483e684e732a4039827299eb1a8c252406185aa018413b4cf3868e0d044234cf18012009c63d803504ee162c1518565049533be07a84c2929f16e42ad894e99db11341fa4ceb87660ee44a44ce987360e1c0dd4cd3882e334a673c6f70356150a672c20304260eaa671c495085e0f5a670c045008e0cca66fc6cd0dd13376121833299b7210c1b68826999b333413a806d15a533660338cd7842e09da66ac20304261dca4e2c2f31389334e210852099a30f942004ccf85560a12666c043008e09d2665c6150ab616d42bd4cc98892111c37b4cc78bfa198a662c06d04ed289e3148a270dd61a642c6405181ee01440af4cc385f209141994cc180ea05ba65fc16b004e05ba2cfc59f07d10f6601583d89903173c6404cbd800e00441124ca984de030c1394a73820203cc3e842fb85f629ca651c565042e08141d485ac96d31fcc5b44c7d8e121bf448c4bdd80b613440af4b3f814602941ca4ac1888a111c22486bb158212ba531c20b138526ce17a83571365292620e87ed0752011435d895a8603005418041278026002c09343018026002c2118301177d285e3108b3e938f0f34541489d99460cb2073c1f705ce039c186448989121a242bc46878aee2f7423584888ca7194c44e88970d0e223c384889505ae271c2f48a17105618c452449c78d0e223c44e8897110a298c4e34bff8aba2ffa626c2d515a5302609e89aa95c3051436184db132122763438c088f1b0cec654478b95c22bc2343c687068e1f140e7833b10ca0cd4444878d11391a1e3c58687112d1e2e62687c50f16133465f4c4d8ca620ac4d0c35b059227ea3c5c0f3134207cc0fd882b189a222c444878b1102221c2888501090e122c5b5846d08d60eec63e49a1861a268434684871115194e32987c501e6202c0fb834506220dc444b834513421b9444546539016194c4428cbd11163304343c3710d0d33064d08896997b07dc2e6810115530ed4554465383ee0d14329888f0e0a225c3a889c68eb71b4437882c7070e1d6a4e3c88b1343313441547518202271a1dfc70b0ea20efa44ecba71055194e65e83711056225c626888b0202313444584e9039e22243c685110a0209445b5888d113a189c44c86fd112a11641688557035619dc4d08653072932f63438897197a32fe286888a997b07dc1a28101062132ee1a9814102dd32e614e829b0b2932de0f98714996b175c4f2496d8bae25b2659c299051e188414441bb838e06ea658c64f0ad62d3a656c2d706aa09ba655c64f0ce906ee0dd80a6991315945198c25169d30de2b2862d0422161a3adcaf10de21d6a524cc370cf5285e444878d1912292444b86f91132194450b4a498c3e292433d4c8988b2223c37f87051132225c637c6d118b7187c3754c379112114c5b58b1b8daa1baa2fdc5fb0bd22c6a613c1c512853026382888e96bb13cc62d86f69567175c5594b5187ca30da561c53b0ded1bc632a86b903561bda343c705111e1c0c44a86f911321bc43434a4985a220aa50cc2310b31220e1708a908de31834444878d070a0e241c389ef10ca0b1c4b9845f16ba1abc33b85b30c86194432a88930de2222c0c788491432220c405835518112866444878d066a3022441c96f04621a2c2ca46f19112142c27f8b6a8d0f1be444c8703112a1c1444788890f1a1bc44458687112619541c489ef058e117c27f8cac8d0f1bc444586f911321c144478687066a22243c68385070e27bc4328973067e0d0419d880b0f8a21242728069023a05c2343c78d11121c144478703112a1be444c86f111161644441888d143222141ee84bd0d561a1c29584990d0a1ba2343c6f111161be444c8703112a1c1444788890f1a0e141c389ef10ca25cc22f855709ca1ba43e2868712ad286638188950e0a223c22c86f11116138c3c688890df2226428584ff15e62dac2ab86510a7e29241638c8891071aec29d84d712fe0fa422c8af30aad1bc637c88990e062254444878d142a309c37c88990e062254382888f0de214e44418459191219ea441c53b111a11a425a86ad0a5622243c688851106286444988a187ba1262441c8890f1a2b0a378cc270df2226438188950e0a223c444878d19562b0c44286f911321c0c44a8705111e22243c68a190cf219ec4498b5107d2190c32886590d5625cc2ab843511062dac27a83850de2219465888a109be202c446823118dd32c63558885099211fc3e284eb01ea0d04257812d12c20caa655cc270df2226438188950e0a223c444878d08b232ac33c4caf81ea3052613c6f911321c0c44a8705111e22243c68a15184e22142f4845915e2202c44986ab070a0e1c4328973067e08c46578557113a13a461787c4995f1be444c8703112a1c1444785390dea32b633b8c89905622245808c889957194432c89730aae227444184e904a203d43e24c278e0a) (ReplayFast.packedGroup 6 0x3d4128848711ba1a340f4409b804a1994052809b06ae26cc18c89fb08860b72474c6ed1a720d7c59f444991e234e4437833f0dae11244748164940f143447844458962111450388e0888b1524262844516b2236434b85eb86ae17aa565c101179122de01288b71a7221bc170833f11e209345654d3991e2009469c86d1116d34e60128d390d7a22da69cc025199222da64ec34505c62a2261fc0ef06152b2e3688aca9773082c10f8ad188ee0eaa533c1190641078e0f18246888f06d4533444591c2111422384b115a213144bf88d8974b1c443754acb850e2b2a5cac21b151d2c5e1188326958f083c69c4ac1841e00b414c48ed841a2a4a224c6910d321114224822704622e92474cb63111107a62228447089225bc194832b11d2089c09681e88887081c10c874e84cb2f2c61f8bc4804b009447684430892099433b40258832106c5c18024940f098c2868ac091cb04b425748358d763272012c02511e22e5443786af067e111422488350df223d41bf86b91112332417483290d32089c2d8483590de0cfc1268a07087321bc1bf8acb05d2222219bc33f0ed90996168883484c7073c58b40a3866e2c42012c8ed106a18b4472841917ae345c40a80a30c1a098c5dc88e904ca20545638853059a0a3c20c809b0836104437c88f506fe222469f8b6908720094136835b15161f3a69fc70511c2063c28788d884cb07b4556426391da20d420c8bd71a2e2054131885304ca2e5637c838511e90996132822710de0cec5844263859a112422186790bbe098413180a5172a271412542658d561abc1324ab781a20cb2132c8e9048621ba131c26504c62ada69ec5e5042a32b2051c41908362e0c0514bb98bbe2ee2560c8d9099a1f3a051c8f111da028c1bf8a0694f30bb4097832c850f1ae466441e98d7e29e2051c8f104f21114052841b0892222414482870022079c0ee81e303d2028c47485b10d72281e37c88f48147281c4298ac701460cd418c40a3902a028c18c835706961f3c0a5886f04622d8c47a881510de08c45608c2f11b92d8e1748b62958f32b41aa8a93136217a40b18b02940f23c41b682e3158d27ce28e85090029251e1aa89c4916f1bf447a417982f2003c13f88bb166d16d667f88d082f3003c13f8d3d1a82352c0078009128e0054310860d1a7a09fc45b817913e634fc48e88bb1a920a3c2da892303da281a197c11506410c9e1978681064d352e3818d4a9a9309fc69e800f0012251c6a58aa511760a3c1038d489ab3205c2e688fa9aaf0ed44354d55896e35426a9c3b511a535462348d4f826a12726a6c68b0cfa0ca25f5cbeb01de1c3a6a5cd3d04fe003c00489471a9a353c6a58d3b1a81353e4948bd71a81353669e827f001e00244a38d411a76345a6a5c6fd06fe24b2552c23d154935264518d4786fe2cc24f9c00f154e0b2c4f94d45852a0a3c3068d4383da15ea6a0c8bb052934fe10485c9052d292e10486391495172631285c89a7b003c03f89c89a7718ec313801491470a5431988a28b9318e400a45b58b6a172448d85bf123917262dd85c9124516d640e88210b6a207a69ac4350dd52a1e02c8a869a670bc418d49f58a0a145c5cd494782fa1b844a389f48d0f03ec6208687061934c607c8bfa983303a45bf482f830a2de460c8d310636047c41788289a6306145bc8c191a6a2fb260cc32106320bcc60c4d259a4a21f2215c679085619d2697c33512d12b3e2eb8ace9a5b172c1da84c90911348e6918d331a5e34b43c4886f0ca227bc6988b249a73020c14c4bed85e62fb269bc05502b934d610c88289a671be443f4a15942a0e6a698c621105134be43a87051a47348c43e4d2d8a06144c5cd4d2b85ae0e6a691c5090a3a348c3698b9a916f1b7c45b4d298c3a161a417c10d040e20ba693c27d051d349638288749a471bac28e850915cf187c5cd4ad980860e6c15280c315b11cce23d8ae682771cac399813a9a4307d40f787149a3f1ae42d585a70ada0e141c382469a3b04d41f14d1b840e08644264aa585fa15b41008aa49a330cdc17086b504620cb268bc6330c422f6a68ac2830c42193c3054c2998521612689c35b00d2059a682c11506ae0c6a0dbc055036d31161d18c4489a3015c2684b5d8db62d72617c341185d2a2e1a38a8a81ab03a406a4c99808e01242d54bb9888a11242d54bb797722eda44ec33d113931163448c4497cb0cf45f2403b80763262268c4d1150d33ae1cf8cea96bb10845ae49358d6e24d24aec03f12b9318e1d18c62985f1adc6174ccd869e333267dc00d15a530e61a78cfa986f175c61b43bf873e0efa5fec3a3187128ee3f88bfc82931b0c0a447318e6228ea073c34301cd328e2ed8ca2991f12cc6474c898bb23222545c2e31515035617680d4854f001c1534cff867a34120bfc6e102fd28d62dc8a3499b3179c66c4ac38d762b0a532c6c314c929ee2b28a7a982f0bd460b449b896a126a38dc0410e350bee36182fa99f30d2467c4cb18bba32c265ac62919692f5e3138bd697ab188c5ea4b5b8db22d6a5b0c56b16c12dce41a8b7296d722245b5459f808e167a64dc2f11935229e21988a687d701241f543e980920fa25f3c8f5001633fa3b1c46b08da1c643ac876307be2f9a64cc055009e3262688c6910dd6183451a4b918ab616e45c84d0f818201d2686c28306d1)) (q (ReplayFast.packedGroup 6 0x29a015c02b19c5329e2ef8ca69adf1b6c2a086f69adb004c3e44d6b8016004c00a8774927b20ec3138c128e270b1449e41c385a6070c38943f7956618a465a83e707ee30e26b4c6370b19091612285ac92eb25d41e84a9180d6029a340c063197e05b4063803304d9111e33e83b50b9e15f20a4c347088e05243578681070a35ac6b486af0292111c1c28d6b0d02143c54887e69ad70e146b5887d06da0dfc4324d6b870a0dfc432851506d61f9a6b4cb0710e1359e36886f6965319545944bf3899a2fca594c5df16513586381890a93df13fc4f745ab8bbe19542d54b2996522b0a666c65b0ad616c2223c6af029233346b086af0292134c1c2844710e13596284851d173535860a486af199a1c1435781491ac221f43688d638dd620a431389f49ac30e140a44d5f8c6220fa6aec51718250a1e23f81fd050d356e1e8858a82931aa43dc8a7102920de444c8a8b11ea200a575c517151314145f341498d52052441286af070a20220a4c6a702922a2457586ab0d5e063c1c28b0b10f221c429d8d4989fe27bc36c865b0ded34fe38188fe93df142c26b89ef0016004c1d4897e824f049c24a4d1f8e0621ea575ca8902921aa464086a915d6143c4014aeb8d0203cc5754c81831e240a544c1491a3e34fc3578a890d5e352429d850d070a0e241c3887710e21e2464087f3014e21ac22d8d4b89ba155a6a4c6ad0d02241c0fb850d149e23da69fc1491a3e1aa4340892d124207dc2868a4f1205347e3578d1f1a7e1b445444d4186d6200269fc6af15121abc35586a70a222f7429d86f7070a21e432d85011735348e0058013002a1fb268fc6a91a0324b438889ad1089304e009800b002a21a2223c67f15f105260a4844701f61abc666867f1825111e07d86a90cfe304c48c41e58c4614245b9414982920794368844711f22abe3828900888f05240f286dd0da21aac3408d1f1a02111c6918a771a7e1c140798aae9a7f22bc18444478292079436c86db07a2347c36e86d1088e1c143fc8cd19516223a223c6ad122e243440084d3088e012c02d88d30bb213646684d3b8baa17344664d3986da0c22691c14903ca1b443578a889a0334044924d1f8292079436c86d10d5e347c3828ccc8443002c1104d1f830a0a1a0f2c14903ca1abc1c288709a2b1c2447f4d018e0a244a67dcd2310f52f761c28b0a83cb052435781e519992b66381891487a30f4c1e88423060f004c00a83a683cb1c140a486af03ca0c1c544c38510f90c1e28d86af19d203cc1c2837f10ee21941b5830685ef004c00a800b0ef907960a486af0d5a1aac34086a703ca2b6443e8925121a20042b2847301e60bdc544889695b31abc6668bdd15b133361c2887495b31abc35686ab0d4e33342398cfb0ffa06d456c4cfb8aca33a40798937151621ac17b888499d30e143f34ccd8fee31944644bdd8d5e1ab4355815106062f743848ccd070a21e2666c5650bb227e42828bd497bb244c482850517b9079635686ab0d4e146c48b8925121a11cc0f28b558e1224a20a4c6a912061aa448c81490e0a24b20a4c6a90d5a243c0a88b5512322934538814911aa016c223851b1005052623984d907ca14140a44cc98ad21a920f2c3870aca19542eb86a50b520e140f24ca387a218e42c74ca187ca19542ee8d1e990719545614c538da218a43754c4d8bc623820a6c245029930e632a85dd0ce50bde36e82f68eaf00543ab42f785ee1a92605c5d50ba623425eec3e509b211cc1e585d9092a145c28d8b61024d2eb647c85150fe92e9e48c851510052dde27986f692b715044ad4b5983b6091a59fc6550b512bce36889ac95b3233c3fe80f317b92b4e589880494830bfc43449f399421292012c02513e505e60128178944f009456c4a23804a3332161c025058528560128d3a8b9300942e448a3804a228a503c02519d127ee0128a1493df009468049e7804a31324e4c025144d049e012812686030094180478b804a1e2a4b9c02519f523d60128c3891e3009464141bb804a06ea3adc0250eb523a60128c0a91c3009462942c5804a0b1246ec025175923660128ba6801700940054013804a004a15fc025057d22ee0128b76916f009445d4015804a0052444c02515a5031e01280c6872300941c8438d804a0e32437c02515e50b0601282c090a7009451142c7804a0b1a40ac02514811fce01289728f9f00944f7474f804a2722053c025014d0f262b2862d13f1019e03383c919a11cf60cb84f903051cc62ed856519461cc41394449818a032c13a44458ad61b7c68a44438d02279a038c0c100e110e62108505050d106e5e888430c5a24a220cc6df124a210c494856b1a291046483863710710a1e48088010a32141c5ed41fd8a36141428b8b6881370bbc53f4025850e23d41c2886f03fa23c41bf888905d21b4466486bb11ba098c3e7809b11c21c2401242638682255a04dc1fd11e214543f9809b04c6214c2728ac911b10b7638c87588137026c1ad894713661d3c1098a66850f1bf4012414b829612ba0fec703004907a645382988007000c39e81fc813720540128703013502964ae832c8137009404d870911c1026e69c886f067e093450388d90892029447a809b11d22222052c2870871026e47888b710a6281c46c84451a7221bc19f84110832106c28a8b690d5e0934178809b0f9e) (ReplayFast.packedGroup 6 0xd6410689e1136a36bc1904e2388322f6a6f2cde50dd5388642083191c3f08644da8e169c3b1be448f4e1b801a00143e449db80de276a70cc329065608d41198a429c2f005c10388409c2b180c1b44e138c4e341a708c6d31ab91d96174895688a31c943b284509c1f18ac2c24e0d824a04444344e0b8dc20f4264ac13519290486319867a821f043c09088689a37346c4214e09931e04944264c95992a255a703c1250222005a6ddc3b907e134a62b38d28985b0f2c2f389d31b7630b2122c5650bae29ec2c28245006f00dc1d3405980a60162702c11b002d380e28c850704bd380609281110f9136fe2e085b71199368e30c857899bb0674069813a869b0d343608cdc9a23002c00a8bbe97bb2f74218476388d21d8a130c5b91a2108fe130823e97d7040c5f548bb8d7e22ea6c1c3470dc916ee35a85ba829b1b040a64a5d8bc229723b1c67f0ec528166d08a04847f090c11f4a0989ce282245dc4df117535d61a78d7497ff0e945ff4075834e01d2340c0050d0131a62398c6899e3085c6784b53800a360a2ddc5bb16a52b4635b8da28597003c16542f986b22b420a6c2f9029929762708a5c80cf178403344b38d6612ca594c0411651319e2738c66929f1acc4a74b5189b22d421e4c5d70791344e0e58d12949715a452545af829216ba584c1491611041e08a81069adf15246df4d5d8a1a357268bc6bb1add333635c8ccc848b1b04122441b8ae2106a21cc47f08710cbe1ab832e87af18c468b42a988660f5a0f1c2a903c52fb61778bec9bff30c41954dfd825a05a26fdc6390c4a2df26fcc587086218e4312800a9bef18c45074df58c1a19ca683c63f0c060bc41b48181000e004406c8d069be718d45b947578026002c3ab4df18a2237be36986d516d137b615a86749bd708645474dd9900204346ec423783b208da6f4c39f074a15e26d6c05b04b5097e6d686df002508fe11f825f0cf219ec30f866284e731ec1394de780d205c2407c5e50c5220542c24107820e203a6f2c60d1559378e105821f002d12ce23484b3114137863f082130eed377e6ef820d0406084c3b04ddf900a0864103876a9bbb1884609475d84161d72140c023091500960ca8509004a285414082969bb33764400403180620f5209dc03d02752f0607c8bc09b0708746c14ddb8c5a19ea6ecc11f1099375e02d85d504b9375659b843713060ab615689669b6327846d84dd38426080c00b4dd1821a047c00b4dcf85ea1d826e6c2ef069a2772526c5cf1499372e15686629b931d341bb494b83e6252a6e3c04b04e1286e50d8cb49b8b0eec2454dc38a3a14246b64dc18ace161a61fc6f90fb90b9e1738c3e9b7f134c58a87d09b7b0d644e289b519aa299c3b94bb98796287c5dc84949b77046c4d24db99b7214a202cc05912b936e63aa83e08403080411e82709b6f26d44344db5898a172c5264db383ae08da693c103188133f61088cfc857b0af46934db18ff22fc45bc8d259a4a0c820c0c18106d12dfe0778b7e9b5f046400b4181834a06025d9c1191765258e0a184a685ff0bfc4b14dad85fe05ec686801296a708c45a949eb840e27aa6d5c9bf006e10026cbc1f91b2d306e1058c1a9b53086418f4da78416087c3be4cf58d2e33d26aec5051ab936963698bb49b4708c44a74da1807a00fc19343d780620f5a6cfc2dd07c136761dd8aec9b3716b42d381db1849366631b8a0e9b2f0ef42be4d95907a0ed44184d8f99c600dc24a4ad180de018c021811d063a080c10a8ad119c526ae4d5811b0751282603785e9058a28246c74d938c1a283a6c8c06f0796179c2004d8f93da27320f2cd3503ca1baa0f5c27903d536361e585e307f531fe3068c7e877f10941df42cb840209b415e82cb014d362e101821310d1362637c87b49b0f1be44114d858a12304a6c1c62d05820a626bec6f912012a460218a909acb1cf40d281969a93081c692c21910d1330e3b9821910892e3e3298890901f044c4074b29887a2e3a586c6f910c12c2e37c8800943710bc50d4ae78d82330a526c3b5161a130a50dccb50c520f5401b8a7a80eb025c0d18167005201d2507c6d70dd5118e3698c6a848b15b4122414d80220532221c111024a2efa0a4c1490d561abc43c83851499052635781490d4e35f42218ae71aca2c2c3e188090f1214ec26f8a0f14360d6c0e785570852315c2314a1b89be14ec32a85df19062ca44a2869b055e286c0534ae78d5e359469284431afa1abc3538d651616202443a8ae70e1221ea573c7890da219542ef86f1058a10ac6b78ae70ce9283e27083e500de178452e8b610806109c5cd8541141d31a60a284db15c231a41d444439afa0e142218d7d1b061abc3538b0b10fa14ec0c78d4910e1360e35784431a4a35961c28d7c9ac71c143ee4bdd806a162a223c7090fb5110e5ee8d7d0da20e1c1a2824d0d5e19f435383851b0621dc2e681f71ac621c422181010fce111c2bd886b0c1a0f946b28b5b03c633326c1c9ad105135b600580151ad92f765ee8d7c917714ec6b3865b117526de36c86db002922ee29d89b708f2144400588ba9b0318942c64d7d94e21aa40a487df0f7235f46bfc3811ae135f635481490fbe29c41a887b911b221126bdcb311259282e1e98a0a9af311745784d77944e05c26bac24313ce09d26b9c3d3043a16326b8c1cb037a)))) (q (q (q (ReplayFast.packedGroup 6 0x19e46638e3c8df70e14722423b92361bec39c8e81066a06e442e87ad06760d141a38879103e1f6416b85e50f5608ec3be806319ad08ee11d8e4c8f570b5c31485e50cea04f41c083850cc6288444484171a2638f40858c608df706e442e86fb124a18a43d58a0f0ffa0dac44946fb837221741b6889306fe1bec49347ab8c52147464886ea8e73246c0dc885d0e720c240f689c91d011ce60dc885d05c61c1444989250c52283a395c5e313f10a1610a858e837306e448982851d0114c604c80a103a50a1614286eb1abe06e448983938e12248a142cc910a2e23f4142883e837306e44928e7f107d035652387170e2a05cc06a41b98fe621e4607835506ae1f6469b839303722422228c45909c636320dcc549103e0cd409a88e7116a1eb43d58c9504c60c9c49a82ed05d208b4449837f0e9e249c054853116521cac4ae803b13961ce40ae80f103710e4e1c9837f1ced0e4e3f9887911260ba424b8d370e06248c60785490d5e0d5440f83570fb20cd447387ad0f561be4493886f07d2233c1c98c0d00b623f46028a4706560ca409787cf015204ec2284d37981e1c0c49183570fb2130448484d5119e1eb44378e76833704cc0ac819b1269321e0d98d36814b04d43578bd91b4e272c0ad804f190e127434684710149321e1f08b290eaa08b46434da7826606bc0ac4c0d89ae20d2437c86f1819303e720891b1b4e23f46078e7d1d061a5c53f8e8c9d07390448d8e8b1b4f298c4c78da71d053a2e7208c0f123639f447e8e8b1d1b207c3f98879067a03d453188e7116a1abc2668bd91d1a0c6416f82f517ca00643be4e8d843620fa5eec32106321a845ee4e8b9c82246c5318e7d0fe621e43d68a7f042a312c16f86a305ea1df467880270bce0fa4357834104c60cac1948909025a089c257826d03560b0a73dc29b0e3539067208925107e39ec47e8285850a3a264898e7f8a22324437585010c4e0bda648c6d50da60bda142c7090dfe248c0b289c0831b0bc4699897d06fa063464882849c83390473f88fc9cf7263c73d89e11d073a0c1904e419c821ff473b87ad070e06ec4fd87031245390673e84cd0fe621e447380f51d16207c2e68e8901523902745ce7d01ea13343f9887906821abc744848709161a341da8329119e089c03689b1107d3a263d687cf1ced39f63ec8e7d107d340e04b80c31a053a1e1788a7e9cfb26cc4f08e7b1cf93a0638289249cff3a044c7877d024a39fa742c1250641303e48d87fd181e2de46d347f38f5a0e1449386ff0dfa244c49188dd07021fca4f3c9e707353a0e092877c9d03278441f4e458dfe249a247c475091e391273fc3211cf620fa73ec32102321df2607c32106320bcc6074c79857e029c03f8c7912c939ee10c82070ef939e61b889589cef1be44934e7585c634e2682c69d1a0939ce30e862b001517262e48be29c8b1a7c23b8e450755049e27f81269c4f0d041ee8c9481f303e45304cab8bba32aa09dc71b046204ea70fc23119d7353472c4c6b8d7231aa52bc4b51c4d26ae2b28a5686a701bc26d83530d86051457089d1135605b209fc47b027e12aa660c39b03961d3a65fccbf19812ff6214846088df210470f8320834311c42378bfd19d6368a0b0c16101ae0682738ce3306110f163518d10860f0f341e283069a8339c453b8d409ce321841b787e49b67093c6d94e6f8d9a1a3a25dc0f30975128625083e68afb14ec60143bf877e15f2705c2e9180a02926d6c0c307fd2d9607c8b64958f17146d64997935e2b1a36fc6df1c150ade15c82b7132d39b622e867883d70ba41948361044e07aa735c283116e0a526cfc0f509752cfe35c8b3e9a1b18e431280128ccf199c51540d981b2036c6864641882a108431f452f882a10843204137896a11a424d852f0ebe2524394813707c2127224dc4b508d2126c24c81371b3d39a60888a8e859708ec1654ddb8bca376a733ce53179539962ef8a9c9cc71ae46cd4e61843e082c1d547758efa16dc3ba4e5f943e082c10f83a898d71b646354e5d88ee11d40c14e5b842a179413b4e598d5a0f742e085969caf07dc12e4e558c5619ea729c98f1bbd37063128dc09ca3185447d4e4f825a14ac24f4e0f87a2383a2d5c2430b553936102826e9c9714642838c129857135c6154cb783f632da08fc11f021a1dca724c2e904c5391e5c186ea9c8b17242c64e438a26140c2114e419a623396631848697af08345eb8ce4858b0b141668bd7801a0014007876097072f5c5c1861f1081122607d86870911000e11980029c7f0ef42bc4e3d88ba294a71dc0c7018209d271cc91f146a234a71bc61f16b538d62fe86ea9aaf355c43b4e3385c20b8c4324e3192b221ea6a5cc130c3e24525c0cbd51702187c48e4c958d6e3252228c3f107e60ec42284c0d88b214ec6a547658eca225a5e1c5d50b8617345e18c0c9c5f2e643ff4d118846004c6884e2d9002144c48b42d39a360c82090c45705a60482715c43f1c511e7e46d879e9c5310f45d888da9c2b0b1470a4e278d5a2ec26d4c11f1b513896071811f04a21fb2454c6cb0d1d1e7e454879f132d37c64e085151be1385603680cc9b5f187c5b44c918dbe38525fbcbf717fe15f464885789a1b1b7c6864d8383da360a219c3b707e100c6219803097432e84630cc610b0d276e6d7884086b30d642f489da9b5f) (ReplayFast.packedGroup 6 0x1b063ad81b88d7f2acc0dc46b997d206e2331cb210371197e45581b88cbb2d6c0dc465b96c206e22c4c5890371195e57881b88cab2a6c0dc42a78b220a9a327ca9d037117be50f81b88bdb280c0dc45e1946606e22efc9d90371090612081b8847b08f40dc43e587ca06e22eec6570371176e32e81b88bb3196c0dc45d78c9e06e22d0c5a1037115b62b681b88487090c0dc45b18d7206e22d6c6bf037116a62ef81b88b4f176c0dc45a58bc206e22d1c5910bd9167636081b88b3717640dc456f8bba06e22b5c5910f2109262c882488acb164432f424b8b22092a211c5b103710fae2d481b887d316b40dc41738b4e06e2083c655037103fe2d281b8813f166c0dc409d8b4606e204ac59d037102262c8856e809315ac0dc40478aca06e2022c59107d5010e2c88662807316441f4400f8bae06e2006c5910bdd00160078005001a00e43da86f90e0a1dcc3d28045008e108c285879d031e010c3c282510f421ee429d80490f1e121a023c08900721ed438187b10e0a1e940078005001a1be43b980470eee027c36c8651012a19dc2a78c0306fe1a4c4d1860b05d21b341b78a6a812b00e43da87030f6218843c14045801a00e43da87050f4a003c00286f90ee613fc279879d14920944021c0390f6a063c3c287050f4a0014006800f008e1ddc021804501c603d43bc81cf0f59022601c87b50e0605cc3d8404980721ed438287a5001e001400686f90ee6027c1918049096220d45ab403980721b4c5da87828073003c002800d011221a438480390f610226280883e8073003c0068005012a1e7404e842309e2140427988690dfe13143b98a490f1e2c6c30686290f52041c01c800f000a00342d9808880730014006800f008e1ddc3cb803904a2038c07680f501fe1de4242835707760c845ff8d42820f0014006800f008e1ddc5648784813b003c00680050a2221a437f87111a690256282885c808f003c002800d008e21a437f87730e0a1ed438487b118de142428e842281131dd432a8c98808f144c04a80051c8614543da800f001a1be43b987030f62143c3ce818f0f0a041c70d804701121b643288ac303920274712837f0e79011e36c865115861e840248047199a06e404f804305a22c044d884590f2633fc3bf48fd86d625023dcc043008a137c0e7835702dd1e3e024804508ce11a43c787a0820f0714021800f008a1e1408387ad86ae059a057c257015e09623c7c6bb095d1e2602d8b46861f016c1a08dd7145239ec12c426d8436159c6c041b181ee31020bac341026606c40ac417385a21e0a04fc7890f5a1af43dc8d89013e1e243d686bd0f721bfc28a87a4813f1e243d68697013e003c002800d0eee23f40b9836f06d61d843da878517962e4c0f6826d0f5105ce002800d001e1ddc023804302e61e140ba877f13621e0a136c7890f5a1b040dc86911bc905d63c487ad0d7a1ee40ba86fd0f6105d6002800d001e1ddc0ba88fd02e61e143d6869717261e0a0bac24d000a0034007877702e61e143c487ad0d7a1ee40ba82231b121a444e0417597961e220b9c789013e1eb435e87b905c61bf43d881730efe0d1418486f903da07dc3da89c90f5105ce04f8789008e23f43d686bd0f721b3c171836302ea05cc4ff86c103721b0c3d086fd0f62010c3c7879700720b5c13a826d0bca17a40f687a90f260c3c4e7894f199e03f41d981d90bf2252247ec789013e003c1a5835111fa1e12449c2e312d5217628b84228f5b224c0078005001a1eb4434885d0e121ec44e087609127003c002800d0f5a21a442e86ff0e2120fe28884228f5b20fc42e87890f5a224c3bc8351039e1454599489390ba1eb404f8785001e0014006851515161dda41fc789001e0014006889310d21bfc41f48fd9516386a449c50d10bb1e240078005001a1ed437c883f870a1dca3d6c789000a2fb41a58ce0813f1e2404e8095013e0de455845b5802a0a2217bc7db1042242c2da887a838708c461741b9907e06e44498924837320fc0e18913037221743d686f90e06249c491818f11fa13fc28582f70ca2188459287ce919f0d6c66082d50e9d22d64f8848b17522dfc0fd894a9127070c74448158c5220544dc8ba0903f01bc6bf83928ffb02b41f947d9842235a237dc4e71b21181e037835b04ed0e4e2708abc847722dc1cd41c3872606e442e8607103e0d1437d889303861ff40dc885d06d60b8c11d860712d6207a0e1c1b910ba1bec44982e30476181c40f81f7068a070c69c89248387181c40f823b037221741a286fb11260b8c0fb87ad0a3623f46da88cf107e0c3407d87d903861f3c722477d87360b6c3a746078c0e224c37dc705124a37dc41f46078efa233c2f486fb05ae06e442e836b06da1ff4492883f184e18c43ec851b0a12147433a88fd05ee181c6c182908efb1bec16b823b037221743be889306d60db43fe8925184e1f6428d89088efb06e442e87ad04760b5c47387d9116a1ff43be890991fa03ec261477d8efa20fa45ac7ad05ae239c3ec823b0cca1c146778925116a23f2473c35b198122d636b88798dd61fce2828b828df71fcc3ec8705124a1bec43c81b910ba0cec45a87fd0a3628c447e48b58fb206e4441885c8fe71bfc49382d70f5a0d6c1cd81cb0f9d1df60bc87f31c061df23f9c665132e18cc310850705ed1ce622e80990bd2)) (q (ReplayFast.packedGroup 6 0x237c4f08db110d2061407a80190432099418c887505be1abc5ec8be489df080442c8357136620ec4f089771a490be617c8e11122d0be648b86eb1a6a141449e413f87ca04fa130c1070ded08fe25882f900de2c7c47c417f89b2177a064c917040221641aa8947153623e45588bf1030a25dc277891505ae279429881a3014e03040648e5b12222b0417a80d713ba0c640f6817f070a1c4c2c8823f11960984199417f814e245416b8ae10b5219ec4cd862f1a96041c0bf839495c3092c5c88aa311952b06100885906aa251c558897717e2061454d82650252362c0308b4b049616a24bbc20110b204646db44ef92ee21d4100885906aa251c54d88f915622fc40c287d51582244453f86970d460bd40948cf10b4e179c46584ef007227cc64789049583080442c894715622fc40c2835515362b84306883b0592277456082f502512b861008859122e0d544a385c7153623e458a8ab117e206140718ae112fa0c6417a8129004e00b441d89b105920a643138a45051d2b860f6857b0d12121a558c20110b20d5418d832105ea362a54dc98f10d2362c7424977840221646e6883a8403080441d492f8b520b5c30f85d70ce922d6034816e8403080448b8da51ab917ee0af815b0366290a1a9c35300722b822aec6311c221baa244c2e306d60c22241ca8b0fa9043e0bc810e840323e448b848301f60d1c100881b091221d42ae891516a228e22aec48910ea120c1a388f901f6157451c44898402120c1a388f9099a03ec48b8489122a27c42aec20110362d3c48b448990360d1c47c80fb16a225dc1864201890623e448b8201091221d447a87f906f23342244c34701f6133416b87a3115a237c4a881ed1392244441d8631052222d42458a5104f215741da85770bf6232a100c483068e23e448b8915168e21d463e83890f9e0e1c1bf8c5f111e02a416182e1068e133407d81490f4622b446f836b165220ec3fc89110b8e12244a88d27076a07b470c88cb15621694036820089071f54241881b167e0d6c47c8c270ff22a6c4978afd10e924be4978b47922a0e1463e492f968e21d42bfcab30afd207e1ad892f103e2c7a5a3c35b05ae309c3fc8a9b15fa23e254dc36b1536223a241c917168e120c48a457f86a20e6c16d8888890709345ab8b5f12222d441a288f90afe24bc5ae810109061fe25aeca39061a21d44bbc2e306f2223a241cb51122209345af8b5d090614744e787751b0915fe1a28b510f4622b446f8ba10ff22d84306861f0c5e2f342bf857b12ee304c01083bb0aba03bc278894897432d4408089f096c314742848c5518252d764658b1f16b70ed45374b5796a20d143148a0f111e0b8c594830896a307b40fb89c912212d1e48b8b47169f07dc488883b15e631f25a3c7d511f2245c37e8919068a0c0c1bf888f05c60c34184883b01c6040459487f9038a14746c2824d0c4e1f3c03f8965197a3592478c8f111b12cfe164883a966704b42d74a4185fa2902594c36b10761fe44d6851d0a121b4c60941318262056a592c9af140d2c860518820961f0f6c1f28d5512152c0611d8a9b037a0afa578c1191366005a573c01104fe05e40c04acf88e616b43524ac38a2e14145e94abd966224a24f3c37f1129001600289e6919f0014467481f800a207a559c0051afd08ee002823a8efb00143be48e7800a239a3d5c0050f5521be002886e891f00142474ab1800a31e2552c0051cd52a760028e60860f00141834037800a00da54dc005198129ee0028e3a94d7001470a4a5d800a30b2122c0050489248e0028922941300145044a49800a35c2389c0050e251e9600287a48887001422147a1800a1e82161c0050585281e0028a0693f700144fd478b800a1e2a47ac00511e923c600288f0837700140dd46c1800a1b02519c005186928b60028c5091d300144744a29800a311a511c005177d237600288dc91b3001446c42bf800a0afa1d3c005074d0eb600283ac883b001420e49cd800a273220fc005083d0eae00283aa916f001445b4413800a104a50fc005145922260028888818f00140634391800a0e421c6c00507190b0600282c0858f001416347cf800a1f3a3a7c0050e9d269600289a4814f00140534a1b8e0a24a2508cd31175230644a44a039ca223fa4ffccfb0fcd27de26c84a493e727cc25549e586aa0e6a4ecc0050d9e0ba41d583ad07522d8c4fe896f12ae089c09684230fda12bc377c6430a561bba4e5c7c9099a2c3c286879c8e73294437445918b221ce23d5c5910f5526ae2c88dca837332ac0dc49a39cca06e24cbce63037126364d581b892db31ac0dc496b9cbe06e24a7cb3f0371252e71b81b88b5716ac0dc4927942206e2122c24503710d361a681b8924b313c0dc4923977206e2100c2010371246e50d81b89227366c0dc490996a206e245dcae70371118e23181b8829b05340dc48ab931a06e242ec8bb037120fe6bc81b8906b329c0dc47138e2606e23dcc9e503711ed661c81b887ef0fdc0dc47b1994206e23d6cc8303711ea652e81b88f4b35d40dc406780ce06e21e4c3c903711cc639881b88f43288c0dc4445888a06e23cbc9f703711e4e55281b88f232b3c0dc478b8f1606e23c7c96d03711e162c88b5c8f0730dc0dc477f969e06e23bccc8903711dd665881b88eb729ec0dc473d996a06e2378c6f10371) (ReplayFast.packedGroup 6 0x43c42c811d024a38340918c9b056e1f542b689eb0ff221d43c686e1159e241449880a4821f018c34080e3021e24420f5c1eb084a24620f5c02500f221a442c81230ff20dbc41d8e0d040e08ac2b6812504021b340de86a9056e07ac43a442580f221a442c883b1c1a081c115856d024a08040848915020e16c456086a5136e18cc3da87a508491ed622987b490d3038c01281bd12d11e360848915107618843198c128d031e3441d8109122a08ac316875b004a1e3c42c821d03da06f452086808f1b01e441d8109122a08ac316875b001e1ee4012878f10b207b40de88690ff20dc43c686df0d011e3603c883b02122454115862d0eb6082400787b9006e11dc0f6878f10b2011c352859d0f1a21d2434c83b00f2042448a822b0c5a1d6c10e8b471076042448a822b0c5a1d6c012878f10b207b40de86808e9702cc3a582ba903f086c5e544258cee109414c47a582122454168883a8e1b0f2c27389a4821f206c0de810e856f01e441d834b056d043e0fb831100f220ec012837106da1fe4087888e8d0339d44474483826a2c5a232c83b06420c6c10c820086b304946f5435387b60fa2124c357176508e645b828e80f301e4084891480f308e403c88f9004a09240c7885884931fe40e2883b06ae2c0a11cc8f9162a2d44447822b107601e43ea82d10ff2018c40d88df115a253c48c8a07070a1f3c43a835d01521abc174878f12222d7c124422b804a2d5c0de806310360e141154079804a01e41b78b5c80f323e411c885900f21f5401286f9123207a61ab8a9a80f300940c2883b01ea1be4168891903d20d4c0f6837f111e1b34374860d00f20a621a9c353122200940de80f5030a07a42d98251120a133437c891900c6206c46f88ad14c20eec1de83b511961ec41ac8a3d17b22ea4309870d00f501e601286f9123220ec168807906b215bc0838677084b02fc5dc4359837a009437c891900c6206c0c581ad11ba08aa1a9c025037a1be448c883b00c6206c10d878f179608ae4bb887483d3133441d82d10456086c3168c23130a07a2115c0250df2246441d82d100c6206c46f88ad0f4624445af8251120a08ac08386631a2e10ac6ee422b8d56156c2458739084a18343098a110cea08ac59e4239847223e2165c4cd152908e60128371037a08e44a088748473253c57241bd866a018c40d883b06920cfc3ea8875037a0e0c15f41bd95660e6a031c02516ae0e1403141098e060092031c10900c6120c19a883b004a21d419d885911da038c08e811911f208045c9891114be232c1ac8ad88213120c3ea8109068221d2084c83b09061f541a38dcd10b1018e2418335049a06f442c80630faa2c541a088f91cce21d2031c48310760cd403182c911da26c408c810910d208e4524839a837b12c4241881f11f20d1c19d87d510ea1a041a98933008a01bc16581bd19750b2e241833500de302441d82cb141221a408d83cd154611941fe468189621a043d289328d03090c2ce8483066a051417d89d10d0221a240fc47f09060cec58a881f10e9120e0128ad9004a2d44447883b16862d444478b4b0ff22e841aa835b090621625d0cbbb01322e845a8888f16961fe441d82c915361f54545885911d2270c5dfc0bb19652eee3e78ba0977310b42304ba1929e24625b0c5ad07ca31ca441c875004a0dc444187d496972d2c5aec88f16a300945a7c37f16ad2d2e5a88025169e2d2c42c4b51804a2d4441d82c9051e01fc3e78b578df224625a8c83b11ea21d417480250d9a0b2413c82ab03760e6c1aa885906da0d825a7c83b06aa23b40c289e117e12d2e0f68e748227001c08980831ac92d1e41d81791c0621a25a1c1ed041a39d442c42978506189414b4b3f808e1caa594c22719592c7e177834b06392b862f189d295831a6c239847519cd080e179820306aa0c724e1c35513852ac62f38a3e847f0ba47374063847e018c1004aa38396379a54dc9fb14bb072c3e7497786fe25bc174888e92d7345c1f345318a62011c331858705462d624a7c6f900491e962d2806f0f4924f6121834f1546222237dc3cb00de297437d8205042e01144e68473122f042c24a47138ad20eb2298c00f008e253a277c0470d4905060a08cbe85f30cf43b642b793c23832100c2f305ea21a20a3c96b0222248a012c917004a051c28e85091826352c62a4147922e009448a82f91076334c31882d113261bac50786d50a4210dc59b898312ce26ac2ee40c9801e2382012c0c9103613bc3ea82f911f22c542e989170402216441d802505ea051c5e58c17063e21d43fc80e30d5e122c24383af0d120adc4888af30c6e163448c8b43008d0ade1a485d30d5e121c3468bd9115a237c124cd3117c9051e01280cf0022032440d84ef0faa0be447c8b150ba6080442c87a3115a237c0f68bbb0a621fe407a825114c224141da847b11960adc43a834b070a051c17d8381070609246498796856f174c1a480f514c20eec1de8bd91b4e2ea45d5895d056e095a298c83b122e14742848da51825009641d820110b2352441d853109de0be448b820110b21c4c43489e3004a04a2389c83b122e080442c87130a3a14246d48c130d3a2ed2389c0190192206c27787d506920be447c820110b20d2c43a8b1511be1fe407a8bd919c914c6064881b09de1f541a482f911f22c541008859115a))) (q (q (ReplayFast.packedGroup 6 0x1bdc3e7854d0a76154446d84b5150a03d43e683571366340c1cd47a39a6a14042ae47958a761bda3c6c0a7058e177433c478b867a255a35bc33d1c15126e35b849a8d631ac44ec46b58d6a3862298c00f0a611e2625f8e26827710f409d40df8d66037a2e2c5c50f11105620a8e0e8df7139c37d46818d66228225dc34318c90ce619c84ba8cd3025c53546098696399a2dcc35b154504fe270813e800b0d3c002459386be35022abc5e5163915262868bac83a715240e945258a921492290c5490a41147e2a4851e88c3152423045458a9215122a1c5490a8500962ab8024839b073401241d183a200920dfc1bf004907060e080248a6f14dc01245038a060092280c501004913fe27f8024839f073c01244d789ae009226fc4df0049137626e802489d313a401245558aaa00922a9c5530049117e22f802488b7116c012445988b200922a8c5510049153e2a780248a7b14f4012453f8a7e009229cc539004914ee29d802488ab1154012450b8a160092289c5130049144628880248a1f143c01245158a2a00922a6c54d0049139627280248393072401244e389c600922b1c563021e231402e8451004a164c2b788eb0dfa23cc2d885110a0214542ae87f10bb22b246b3853b11b5164e02e810f118a114401285630b2623ac37e88f30a2214543f88ac911b614042ae83e50cb5164e02e810f118a11442c1c02508b2160c28085110ab9160e2eb8a128ac7043c462805d11ae1144286c50d0049157600a801300161d02232c2d711cd114638488eb0d821bfc4794425868e25620f3c5ad07ca0fa2087c1e71026043c01284250f9a2684419442588ca235c1a380fb08a223bc0938969084a23ca228c05d08ca235c264843b087a11442e883ef076a238c02383af03ce204c3ec883288cb11440878465004913b6108898c88a3043c01281e71026017447585a908a223cc08389450f9d1146087802508a213242ae88d688a323ac02e81e71026043c01281270b5210f421d892f08a2238c2e5811387de0ed408988d688a30b5c40a880f0a020f42087c6ff021e23cc0f3881300ba16a438288ef05ae198c318883287ef238c1e1c5cb1675079e1f6805d087a10ec0a485d502121f342b183f307de012c02983af03ce235c1da8e2b11c60f0c01281bd0e7a043a1e1c34500ba0f0c39e88eb0dfa0174479885d025a05142d7886c87870d14477812711e60f0c73a8424878714ec26f834500ba05240f68255049e0f0c50f812d028a2a3443643c3808e110421d869b0b1a1eb4306866911d5079e0a48345075e227c2038795087e10f423f858311e6079c01284e509da126424f868d08e204b41fb81f703de0f0a1fbc30d01c626f20f3c3450b0623cc02e81e70e0a23bc38488eb07ee146c471837f0fe207dc22841e7837a11cc26d88f30e22125428b85050216046c3a087090caa005447581e71295160e093857d8a1a1bfc0124563899e12f4264802511ae13b4479855d8a1a049a276c05d11b616b429d846511d615f44f744658e06143447741098baa04221e1cc5d078511462448886856f10f421d85b91675089624c82018d12029202ec05d004a1c144778451106506f638288ee821f1c24475405d821e156c47182b711d601744dd883280bb043c2ad88e3037a23cc11282010ac61a24345889f011a1e5421f8441087a10ec0a48039118a170406f88db0d7630ac46b84c9061216641858b0705ce0fcc00f870f049e1c7402e4451837a23cc087855b15e6238a112c83308a21fc41b8822488a31454477836d084b0dfc44342b7837a23cc087855b1066238c579822b8e0623ba112caf311dd08060de88f306760e1443641bd83ba043c2ad88e3037a049c3148a0f110e1bfc4198025139237c40f6848883d7179447041bd824e0cec43683470f9a0d14409810f0ab6238c2ac81bd03bb1bf447541bd93be17943d58629040a00dc2c2410f8292043c47185b70149044e2ae8832821f052408788eb0b7a0292087c10f102617940a480a50b82231408988e1024f1be447741138bca052418188f3037a049c3e6811311ae13344378e2a837b23cc012870518a623ba0d2c2cd1065049e2f284e900de30cc16b89b90b06181a089c50b079611442718a0d008a11cc2878126821f05242e180a4821313545f740df897a2282052c43d0882164a031cd350c4e2a22012c0631076042448a82d1004a08ac3c58b5680f302a43e7406380f2029406f810f111e018c42c839908c9043e06f80790ff220ec05281bd07320de42328b011106216206fc079004a037c5a7888e81bf20ec084891505a20294031885911ba11941ab88750faa0ba4012822b021224540de86e30df22464083898312ae149468b890480c71fe4012836f00c61a0448881bd1126206a03cc83b021224541688681045601e403181eb0736037c1ab81a51c96043c310844512ca01fc14a811303ba08920d2c109122a08ac012810716ad037e1158109122a01e406f85d71c95037e41d8109122a0b4406f807f021d037e0848915107607ac16880a50d0208ac03c81971c96141c08781a50c421114024818312ca0a5472e80df1b1e182456784ec83d720ec084891505a208ac0dd81c70bba043e084891500f220ec7258bfd15f502960f5888f01c608ac084891500f206f4031881b1076237c45687a305a2) (ReplayFast.packedGroup 6 0xdbc39c400190720004116813b0ee210cc418408f89f613f43524067842a269a02ec1a500ce1aac05288d7087e10f402e87a511b502360e080a680bb032402e853b0f5501760338201118a00e402e88130ac6044c3e6886d09be2caa02ec40d011a0244203840b011e029446b80670d56132415b87a70b8201744288441087a08ac4758c771a79080626e80c9021e1f3c3d5411380ce1aac220843d0b862862087c45b03a20092033c0c911de100403380a511ae103420584070122023c0468113096212d426284c90f3e23141f2856f08b2043c0eec403085e0f62089c06711c6029446b843d0876044c1e188c48227044c064822511dd044e139820102260774462411380ce238c052811311ad08061c8827300ce238c05288d70cfa1aa410088f3118a041c2e583b51bea15e21c8c06711c6029446b843d087616cc2b78b3b118909ce21e843b075e09cc2d9856f180109ce139867905a220ca139c0c911de041c2a842258e0a1162100c56f081a102c2038091011e023435486ad0d5e23cc3cf886d020e0f943ba8d170aba0e442298dad0855043e2b780a511ae103420584070122023c04684b5098a043c3cf41dd834a11642b780a511ae10fc71481bd87ca13741fd410f87ca137422c83fa80cf011c03388c5021e2144100886d0b3a0bbc11588eb001e08940ee81bd141a1614315855d08fa1a9436d87a311e506f603388c5037a204c2ea80a511ae132421e843b19510896462810f10a202942c58431006a2c7a100c067118a06f440985d5021e214405288d70992011c21e843b0d5e1e8c2b181a511e61f342d88e2b07de137c29d83af0e6607742c5822b001e23aa0eec21f0d4d06f603388c5021e214405280470b4e085421885870f4608ac47988eb020e1afc4b58e7280cf0774409859b081a102c2038091011e02340de879f0b5a0f942f0823d034a13743d188f30cb614ec252847908f60eac033855c83bb03243d5840d011a02440478407081606f43cf824d019223bc3d88400837b1534052c0a5034b03240de40a5844a238c05285b3045617342e585b711d6204c462845903ba175c0d2867883bb09cc100412788b2138c29b83e50eea0c1c1fd40a58402166411588eb04020fdc11288e3019210fc21e88db014a12c427284e309421f3446286810ac6204c24f8127026a23cc2d5886c814b236c10083f7044a238c05288c50d660772142c1cf02d5029611588eb04020fdc11288e308b21e8c479853f014a195c1608832814b156c0524225844a0a122ccc7a30a7623ca112c2010b32089446245998796178c506827389e6142c2ae4225840209cc40985d507da1e8c479853b11b60f9c25e82250d7d158e21e843b02110fde206840b080e0244047808d0d521ab41fb88f284e708042b185e50b3209ca2b1c3ed0962135c250856311b51666087835510a109ce0878851042a0fb4220843d1452049408e811104e61d04113823d0d5617042cc47ad86922962353c20b0e81080635388c5050a142c3d188f309fe157460185b10d760802353c6a7050a142c1e585e3141a13fc2ae47a38192049a353c8e30d4e1ace2db855b0d560292353c2850d661a9c2b78459004a13fc063897a8d4f0a14285840d0816101c048808f011a1e8c35386a90d5a23cc3cf8c03020e345c2ae47a3918a238c14280c90a16103420584070122023c04687a30f3e16b427f855d18061eae09388f28f471acc2e581dc8933117c3e741dd897a043c42880c9087e10f421d8499024e0fbc23381dd11e51ace14280c9087e10f421d84b109ae139427188db0f9a23141f386ad0ac6238c2e58681093e049c1f9813511e6016c43685ab10251a062e582248ac7158c06488ef0d7e154637c88f283bb0ebc0ee41478b36051a200c70311d5051e2718147079617bc491840107f6085410f811d1a1512e62cd804713f10a16475822b819208aa0eec495024a044428584ff0e821574179896c81971aec29d8c02819303240ee828501961b4c2a840c9850a03244798711132614ec3d185fd1339114608c8a92850b1c2447586ff0e22032e4e088328193032402e8851081a102c2038091011e023422888d7019616cc2e185c10b7a16dc40988c511d61e9c1e586290509032e06588db09720894064445191b6032c25c80c90d6610fc21e8bb08197032446d86b3087e10f422880cb0f9a13042868bb111ad032e06480cb096213a434040cb819201744288357039e0e6c15280250a1a032c46b80a7096a069c5718a848f4b11a425a84988d0323142b1c5c1044915362a688d688a3114428081ab0a8d114629c853f0192236c22888c50d02158c112c6b3087e10f41124563896a158a340c0c90b66170c2de85b7102623ac5c082c50b07116433d44518192080646d85c1097a1acc21f82010d010fde29d879e822710f421d83c28193032447986d108a2231421e843b1a6a1bac08988d709920fdc22880c911e61b4469a86eb0226246c31188eb0e121e8a089c50d0a0a1c242ae861f11d5032622888c5087a10ec06485cb0dfa1bfc47581130992158e28688d6819310340468091080e102c04787a7019207722a6c43f087a295a228c56310a2114428688d70a9a1bf4475856f0b05154636a85110ab91536206840b080e0244047808d11e605944c985b10f4614542fe83851476)) (q (ReplayFast.packedGroup 6 0xb6616c859085bb30f412e42ad8152127a13dc429004908de29081ce809b013441b41d987121f3c161819183a20e6a069c88903a2001205ec357038a04541978a0707121f3c16180bd12be3592064c63f01271084290404d855a183402680c912010136026834b11b21d04444408584361ae202cc2cd14a501364388d3f05a20164042804d0e72222c17482ad0c1a1f54581835512de205a042c04d0e72222c174820d102e0cfc4b7404d809a0166156860d066a0cfc38b404d8e72222c15681910d5e0ba430684a3009a0dbc3fa80590cca280c10d898d008e1ae419788170b1a231c3e88a47075e098c602805b07ea113c3d140598e72222c026836f0fea0ba435788a5055a0ca4366860d11fe1e3c16888fb078e186430985a9102e291c114805906ca09e413d82950e8a021420584f10e421be432e890280b31ce444582e90d5e22943cd82ad0322128c19488ff0c1a0b441e385a9102e08a42b788c70f1e23ec195819d01a6016437c8903020e07a433b87d10896098c08483f507c60ee416e404d8e72222c17486af114a1e6c156819109460ca419586cd0c1a0d841b1819d01a6076414f85f916ea09ec3a187450e5a024c11b804d0e0623fc3c782d111f60f1c0fc856f04ba231c05b83b907e9128e156860d0946280c10d86b917e61f441ab879c89470ab430682d1078e15bc5f987d106ae1c9c58143c78cc61d7a0c8c2ad0c1a16cc25188ff0f1e0f1c0c88d588f9b07443e747b58a76129238bc817041a0b243ea839a855b0ab43da89010e2e1ce444587cd11fe0b440c888170e0a1be448181e90fa20d241c2887105d21f663e7896f08be041c33b47d585320a4405d86b483230b44106835511da0a64581802d0176064404347cd8f6a1c0c48042ad8f6a240438182ac8d6b068c35a44a38ba6171c2de881711f608344c642ad91fe1ed4480871709460ab433b870508a90ab620b87390e2e0ab404087d505221f343e789aa8f9b1ed43e689008fab1ed448081ed043623ec55687cd820e1d7a156c2ad0529128e16888fe878f128c47d821b0eb6308c2e083c7118d128e2b885cb1ab2231c16684a28f6b1c5c064c6eb0e221b4c36a80c90e411c5e38b89010c76189c39085010c6234522b1c57b155a15642b1479d94c609244d9879c8be30f942f847178e2e34fa3d5c2cd041a23744e1888907022efa3d3c34b11e11c5e38287170d6d1e962d683e515ad1d8e0b1839a8e731d8c39c47a3808e1ae438d858d118e0ebc5fa473986fe240c48087391bee140438088fe8f3f0b0433b478d83820744053476386fe1d7a39cc9010dae1ce23afc6f912051d0638281d08e7324043758d350c4e1c8239bc71113591cce22f80248e4f1c140e7472588be19da19ec33d0b891c5e28187f50a02240430686f912060dfc445836f19bd1ade31986210e411ad615580a68b0717a42c146b380da09c2162c2c50cf110961b88424847708ec0e8874e8283130447b4097812e0502353c14506a2073c0b7868780d62222340c2e103ee2aea015c11d06ae363c0b8802b14e919f60e488dc83bb11642b784dd07ca07740de465b83a207043c646579a52356a31ac3cb141a186e28584ff17cd185e4ca89ce8c1f2b14487892b024f11cc2d683e513ee15bc09345fb925a17863888599120624ac2d5cc5b15d516664958165138221122b1c2ef0b3a1a92130c5b104c114c60238531132e041c30e862b07ce345c009455d823a278a2a8c50b09fe2e6a02ec05d0bf5035602e80d4834301740d0413780ba04da2a6c05d0c1d13f602e86b689f701745fb44a180ba252224fc05d0d6911f602e8cdc80b3017402c445380ba2ffa220c05d0ec510fe02e86868077017401d443d80ba257221dc05d18c510ce02e8736886301745f2442f80ba2eda207c05d0c35103602e861688170174207438f80ba0e3a203c05d0e4d024e02e80928803017439243f780ba2d9a1ecc05d0ebd0ae602e8716845701745c3422180ba2dba0d2c05d148500de02e8a04800308840f682730daa1b4c36b80010456093401b82b90e422dac5be81a505c60d145278b6d091237bc0e2876d17360d4446c4391917e372201bc2210e221b5436982b90026005401b873d072108ae15c822a85f7249412182fb07cd08ae11582210e221b543698699002600545d780370b0a17941c8c6fd17a500060008221042a1b543698baf0573032438840018442086c36b882b00ba0f641fb84c90e221aa41c885b30442086c105821f03da20b43b080cf13661efc1a4805b1bae0964113840110520ba419b832b180a255c0078841057200044ae440383a22222089c6d30afe370c08944018d221a7454043f78722088410a871107ee20442f186fd10410fde11086d70436082c10f83f713661d821fbc21b0416087c10a84010f8a1f243e5859b066e0fdc3e1440186921004418859b10561db44144401978a10042cd883088030d2c153876087ef0d2c1538bc487b30884139821b106d0e46110820b04561b5436986990b0a00dc217801284431b5436986990722004c00a800b074e08842c643c38fea2c1c3dd43918d3218d4217858c856f082c088841284e715f4388422b8daa1b4c31a82218c6e2dca100cacd0611069600a8220827703d41a4893682272f1418b82a704c9032637f8510814b1a2c1928e588123) (ReplayFast.packedGroup 6 0x103c23f883b105234b441e85e512b2209c1aa806717b9239e1bf89fb10560d5466d48e1881e1be442288e10fc6024445348e585b61f3a470c6f9108a1c143818841100a06140e4837f1056238441389fb06ae1efc41d882905d20cfc357878111ca20c45238c050f5a01e421948e5907620a404688e392ae20e2470c6f9108a0dfc415883b1052201419f896891bf04d40dd48db8d5e170c4c348d788b213a401248cb85da2d3245bc1cf0735229e1bf882a8bef0cbc3f1440f8bee2ea420745f78bee21d61d7848a881f1be45de882d108a1c0c420840f0ae21c14128848b107202346ca46118e0621022fbc613107a184442085f50bee20ec414860d0d5e21d441388a7116e20144c3800f0f7122de0338ade914f20f42d9858f0f72019c2e1880490eb184c41e8611108217d42fb860d107620a4357895103da163c2d985e5001e261c402483b870a211437e86f9108620ec20d853c9077229c41d834b104e0d443df80fb069e201419a8875162627c241dc8b70dfe20ea456c5d5115923161718a4e917f1c1442144ef800213ba45bc385108a0e043c683830dfa22dc4204875914e12c426684c510e922de163839a915b0d245e348a7906e0e1442288a58afa16fa450c5e30796145c2828a0d16e5151623984d90a89227e163867691271994445488f8e06210a445c6d110f1221e2b781e68ebf16943af48838ad2022243ac4b509921efc41c86a7106121be38488408a8b0f942ef854512fd21b637f886986fe21122dfc6f9108512b62df84ac8a8b06a42a2466985d220aa311c98f024a1d820f2c00103c914be3118df2850b1394142422589c608921fdc45d0cd108962f484590b0619e41fd852f0bfa0c1a0cac2251089022e0e68069019a05c40ca808a90bb0e3c65248598a22140400948518dfa23fa41dc385108920ce37f8844905f073c2728170903701bc274816e800b2acc002454389e6150a08dc9010236213240ac6fd1089204e37e8d7a901f1c2437f892a8ff30cec2d747b589ae11cc35d87b4837f07340df80a68fe311dc1d547ab97a21baa3d1c5110a022f4a3cfc1cd08b600923cecbd50dd51d7e2b6823d03cd15262a484948e8b04b40dd45498216381209bc0750f760d0409a81370b5e1f9209bcb0b00ea1eec09a834113fa1fa437f86d71a6a1bac2a4850104a22da4071861f0c4e188c69983551a0d01d609b87e50dfe1bb41918357039e26d41cd82a508a2093403a81190eee27843f140759a660c841ca81a700ea13a40b5445186ae26d43f089470eee37842284137826e1f8437f86fd0ffe1cf60e7835b1a5504de09b86fd0ffd04de19d8b090452028c37c88010e8a11a425a877b0fd61bfc35785110a0209442428b6902060ebc2f9873d0ff60ed41dd81368e8b1bfc3a287f48e8f0ed457647458a1a2c2a3a1c70310011d060f689c91bee2b4a39cc35706aa1ef210bc21715611cb60238586880310043a347278b4e003c41044138222049420946b993c21ae238bc38510061b0e37f80d28d73263c3bb82191d091976423882f0fcd16461b683710a33211444c809310050f1e316883481ef07d407b8a3886fb02fc05c83fe86f708a402e83f701ca05740d7843c869b30c46ff8329025e08a4387429786f221fa12fc2830c4a159c14b82910b1a0b3c453423983ee27c20bccbd91a6210ec243409382f2024c20b84210506097c3b98083154a08e43138621043224b4495886319021c1c28740638e22018c37542cb83f22e12112c9b5176627843b941bb82922a320bec6a305ea27ca08fca370c3e2e9204dc0f306e20b2a049c74f00fe0dec0dd837d057e024c1b3817d166e2f9a049c179032e047c431809b17ce146428e8092813714242838093990224b2044c5e713a5009e01388f5011224b41e38379004d0226401802705de36f43ef822501362f2c4818265178a059406e80d7069a034c5d1890f0d861a94044841701250f1e013870312561eac4224027804e240c112c35504490a8e10a8d28844b263c4e28cd51d0a1dca013cdbd0fbe13340138dbd0fbe248432e880301ea08541aa897d113208942f288e11a7a0b5c49685910c1a0242112c92b1af6248400086eb1a6a188c5f387090a01036e2808be6804f1ae41da8027125a2354381892b01b615c46de87df08fe19744018caf121e1c140ee40db8d720ed446a8027125a036c112860d0c2a26bc49587050b050896381892b05ae0f1c32182250cf1036e2f48b30804f36f43ef865d100603d40b286eb0c1a1ae41da88d5077a0eec43f88c10f6e30645d4848708a61a3433f8341004e16cc2f485a50af624ac22081d70651009e6de87df02ca1ae41da88d50cba200c07a8c15121e21fc1a0848708ce1bac3068d35128e0ebc1aa847f0e2e2ab40f68a930632036c3b9802718f609dc151824a8e2f16b41f2871709ba06f42a784a48e2f14840da84f311ca0562378c1a3031a2c640e946b99b7a1f7c35c865d10051ae607a848a8cbb0d545bc89c519aa047c19046198992172c1da8a6c8bf31944601853f0f3d16564a6815a884f16142138672811b137404645918b0e19d41588a208a7b000437544a38a72098224cc2610de2150a214c107093219e2205c5010a221c820e0c1c10a7a0092046c4590a76043c1c3808d00490f1e2db855b0d56165455681ed1651))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3b460d883d03da2ab40d0870910821b0441942bb86ae0c6c112c69d0dd506864d980ed183620f46ef81ed106213242ea8d9514dd03b61ab832106320464192402b932620ca00fc01f0056210c384888b106500ae382801f803e2104286888e803f007c22f850d0449007e00f882701da00ac3df850d10861be442282bb034220e2112c8430df206a63e78844805720ec1ab811d09ca073c142850b09fe00945b981a9058e089424a802b145218742c0867a844b11dc239814e81db007c413822503fe0fbc1e680ed1072143442186f903422112076c0ed10820f3415d88450a1a16fa298c1b509a60d0461d8428890b1ec41f284850b5a2b5a214c3410d5e2e341ef834d0ea90fbe2f587be879b03b437f8845111622fa112c0ed09c61bfc42282251116210a112c70509c508064a38355131e1d82076c0ed102907fe35180cb0649068641d882906820dfc334895681db007c41380af111d032e1e68125092902be4c986d11a6a14145b985ff015e1aec23986a5064a0f340928c48815f0e2441d8829132614143688d3516e60dfc41582e90bfa143441c85430dee1a5c2f582630f7d007e00f80af114a2114449801f914a211400f88430e0a1c0c42080cb0ade239421440cb803e210c38287031082229442282bb019620f441d8829008a2bbc40289af0449032e1e580cb10861c1438184e309fe21042f18a0d057611645b98d8d0c56011459f40cb914202be42087090a19022e2db85c70d82210200fc8a5108a133c421801f0116210441d882905c21c1428584ff07121f3c5b982c708be032c024879107ce268c56982008117133c447401f899e210c38188a5108a210441d882905c20cec41881d70b820c243578959003e038c267884309f6022c057850b09fe1f8c5b980f301d617cc06586510f7e20e40e783dd03421b641d7869501d906861f783f10896012c0128e4f02d103b641d88290b8220b43c080ed0dee1c2c295873b01be028c0ff8689034113ee45f84cf914a21142868709111512162d685448577032c15d444f898a006a1c6c79f07191026280852e85032dfc3878beb05022542046c5011c8d00be0468827003613343df8115005d0cbe382850e83bf146c45f850e82cf0cec5998166805f0714413832f06ae34cc4da831b1aca077c017876087b304544138117106e038c40283c1107a0f6400d81e510850f660718117022a209c1e0883d107620a419d8837096a132441c88310ee22c221e0c83b179220a21d8c35b0dfe21141c7cc590f9d0dee08a81c506ae26cc1978167063600a40ef876086e705740ad82e9180a291c196843301e20dea17ec56905fa1a92192c2f31b9d075e267850d1086149c09c8837097a20e426784b107da14ec35d897f0072075c2ec82bb8a1613fc5b941d78d7614ec68b86f70db2142c5b941398992006a076c83b10520cec0eb8b08815f006c046c50f106d022e41d882909ae139441c87890f7d006e00d818f104d019e3e785af025a344a00dc139011a20f403380e3063e0bcc17a876105e220ac60e83570f7e1be4422801b01da20ec414808b100a0cfc35780af079e20c42ea805b148e301424283f107ea11a41ed871b0d7e113c42041398a4e023441e8c1b00ce26cc3df80f50fc604e436c86db16e61c142894139811a20f400d85b105ea03b402386a508ce1212076c3af011a20f400d80af1836033c41d88290116006c046883d075e019c05780ed0416008441687810e2a1c6415d87690eb210241d883e10df21c14418877910721abc294849b027214ca076c83b1052022c402833f011a20f460d82eb03aa006c07689b30ef2238c3df42bb80ce00841d7808d107a006c045882d0f021c643a983c107da02bc60d80ed90761be442287031082003c29840af808e162c0078610811b20ec414808b100a0c0c03380e30d5e20b43c080af03da007c0f882bb09020eec2ba857701da1c5419083570f7e03d4192868f011a1ba2192c6c90d960f62076c0e901da17dc3df42bb80ce02bc00f808b100a1734416878104af1214344846d09f502be04588050b9a019c5748485107620a40458805067e17342b8801b1b2a02bc37c88450e0a1c0c2d888410ade041c21482b50cbd02be2b88d95076a0eec0338021011620142e6883b10521abc57486150c2615cc42080af04ae03a407688cb0f7e1f8c3638357038a27ec42242578116201441d88290452210400d86af105a1e0438c84a10eb21b2c1f0868f064a1be429488450f6220e2057c01b0ae2365430a88410ade183404588050b9a20ec414833f04ae0ad43318526803720ec414808b100a0cfc03386af105a1e0411885c3081e006c1b9855b0b7613ec24083bb11c2332c5158aad015e301c30982bb0e920e3c61888a889f7368c27d48e1907620a4033808b100a0cfc0f680e312de0b7c18f401b8036007c12c440f85da2ada1b9c83d107620a4357808b100a0cfc118806701c630741ab87bf06e60cb4174897110550dce2e1883b105208c419f80e302aa09640f6831f05e20cdc415408d907620a4416878105d20bac1b9408b86aa019c37c8703108a21044d7808d01ea022c3df408d940e1f8a045ca9b1089019e38286110a4e019c128883880cf2384371883b10520b5c04683870f1a239c033833506821efc3e784df08be022a033c83111c2) (ReplayFast.packedGroup 6 0x8e01180e3003620e41f6883b105220b43c0880500ca1efc09a84c1067e120c1f0815b0eaa013c618826280cb038c08e80ed1366046441b81ed18361d840b7883c8047038c00d8839107620a44168023100a01943df811d015b094441b4065867e1abc2608135033612740ac815b0d1a11c4056804f00bb10f41964023803620e441d88290d5e09344a383550c4620dc25a84690156353c3df401b804612c426c84e1106e1efc00d884300ba209c116802309ba20cc01184d9106e13843df87e301ea12c400d8843107620a41a084dd105a1b444c9814f1a6a1f3c1bf85710a4202a441589a90c820ba41de849f0d81017601184dd003e01743f1836b10da20aa02ec185004612c426c88370036210c27087bf09ba079441e80fb107620a4170801b0682007c357882d0f02293c0fd81f3175230645288cb70e9a0ddc60281770dfe211417087cf16120cac1b280a9053e0692015cd2701f6293c0f98ba91832371425040238056210c0118526805f007c1b7836d005e1f8a011c023106e00ac421844f00f500ae011883702d21f8c01587bf099a03d402e8467090d017602e86eb0e221bfc16e405d8c1a017438886d503150176011883702d21f8c01587bf029e05f42ad85b70af607b42bc83bd0776019440280f5099a063441381f3090e20ec414834101ea13341f6882d0f0231142208227046a21044d7805d0bd2371a0c6c8370fc603d4266883b10520d041aa80031a6a0c640da85210d2e05642798ab482fb0194402802302d21f8c015814f0ae2007c41d85ad07ca16940be882706d620ac0c089f3000e1d3c03689be83031b5c351847908f6214c0c0417d87ca16b41aa817d06320c6c6ef847b16c10196011883702d21f8c01587bf029e03d4266883b10520d041f68bc9034e209c00181b5173205642338064829f20f40ea8c4d10dd00ae0b487e3003e20ec414802b10560ba41b5882701da26cc6ef8c1b049a0cfc0a7896f004620ec2d683e50ade244c6d581e100521d820a7c84102d21f8c00f802b10560dac41380230e12053a015c18d119e210436b81690dc6008c24b83ed003e20ec414880503521bac29787a50056211435d87848353201436b87e3107a06a441386eb1a6a1904683418d8dae05a43f18023189a119441e88050352209c1ab818d0dd506a641b8101078105a641d8829004607fc413833b05c21abc4a981690f7e145441d882903ca20f401181ff104e20dc07d8bc9100a0cec17086af105a1bfc4228a4f03f60ca411381a900f2127a0d4c5a50bd905a60e2820102d20d6c1d8881a82d307141ec816900d6145437f81a88403008c0ff8827025a20ec3fc882883ff08b43df8357038a0dec08a8d7683171bf45c1402383be007c3f1818b03fe209c1b8836b108620ac2868023141d062e3f18473092e0fb400f883b105220b43c0818b10560dbc1b58843104e17ac28680cb0f7e0804402837510823134242853110790dd605788148317062c36b86dd0b7e21120c5c37f108a16fc37588150fe5008e2828022815726cc6ef80ec80570cdc05183750e9a1ca41ef802a80cb04b42ef402b8d5e12b200fc0650b7e062c0158827107620a400f8aef015620120c5c6fd00c9007e41d88290056209c19d801f071e20da032c84500ca210c1f7818b10090fbe00f8837107620a4015882706762bbc1c7c83d03ca25043f1418b803e20dc41d88290056209c19d82e10616040407d87e30f7e0d6c1c740ab8676007c41b89af128228c43f18c270f7d01ee26e807a80cb00ac413801f031e20da015c01f106e00ac42181390036113c41884b1096a20e4032884500f714ec08787ce80cb16fc015c01f00ca000c015807b0e122f42015c01f00ca00ac001407b803e20dc41d882900ca0d04001822d0fc603d41e683ed02a220b43c0860d00f6171c2e685b710822e0c40286c105ae1b541aa86f113c901ee0da80f5099a26a41dd83bd02be062c60c8b99015601ec34487230af61c7c38a81f100bd0f362b88d95135108b600185090a3a2dcc36986eb00471c245c14003906e075441e82dd0c1a000c30c883080070b7430681d5107a20ec414883707da000c011812d026a20e426e81dd07ca129c420853b1029008e0ea883d05ba183401188050b9a20ec41484cd1a620fb4001882d0f0217341a086af069a0cac193873f05be2ae411681ed1b661652011c1d5107a0b7430683ed000620ec41483550b4a008c1e685c7108226bc22c865b13c90f361a086af06560b7c5b88ab880470d540a8883b105204b409a883909ba16b41f285df02fa11ec5eb8318800720ec414834106061abc41687810b6e156c0d3880506aa2ab42bc81ed00460c6416f832b065204bc00142dd8a221bac28086d316e50756204853c834f20ec41483410b86133441687811a62120c2144065803e20dc3df89b301da07b46ef8c1b107a068403280e302321d840b7c1d503c2076c1e6814f906e20ec41486af136603b46ef8c1b107a173419f835703da06840e7839b056a0a94274825d1456012c0b7812d034e0cac053814f0d16116c1f282dc879b173441d8829105a1e0426289a907760ef412888391752121c344846d0af61c54250854d0bea21042dd888680cb1efc00f883703420d5c18d832500ca0f340b8c4e9039e05c21e6c01f106e1efc15d860d1366)) (q (ReplayFast.packedGroup 6 0x11642f1867a8413000c24b820889331a7c633870c841316346b982090fe2152224bc6250c722f4a248c1cf06ae1216581800288e333dc3d1446d8e22114615d86ea8893013442a44478b92000a220c357023a29d454e8494815702ac29e41578e0a247a020c2cb14f201041ef875518621c3c19681f102ae09621f7cac7003a310a141c8db067e1a2c4b7421985ea044404fca7d000501f61418002803f0fbc22885050fa213d4279842108821bac223860d0fae007c22487df04c21bdc1c387db0c821f3c2e382cf0c321f2c04f82f505e61f24144821900fa0a3a04fc6a50caa156404f85a1051215e46a283af06f911461bf84490fbd0fbe2208d3507e635b200fc4410dd60fbc1e486650f0a007a223c3c908821bac3148446889f34d429044498dfe0f22220c0030dae1b443ef8b6d0da60f2416887010fb50b4631d82d11ba9044e556860d08821f045e581130dd511061e48d6f0fa22cb44f881010f76370c21fc6d318b510ae1e48385003d0b6616c893c884f000c20188d8883f189c001440995ee034c59643c9879214445b683f3976a000a1f7c2bb0fb50f2628083c887b318cc00143cd8c56109a1e4c5111ad90f0656e800287632774001438f91d2000a1bdc21f0b3628fa1bbc70909b90dd610c8002864b18ec00143159bee000a182c9e1000509b6136800285f7366400142dd89d2043a164c62d00050b0611386b2837b11640de42bb8c62000a14fc5e519f908462f382110c0d095e02485ad0c3e17f421185f107d508b610d8002842b0f240014213826a322c6dc42058a060752100c135096e056a0ffc2d10c621f52042c085000507f6104800283cb00540058013075107862b683ac83bf084400140c58cf210ac2308449013203140ebc9ed049507560ea85111c5907565ed851516d102d605a87fc837b06fc01241a989a6133442a850d09aa213c260885709a62c3403d8862834f148c00141a191b2000a0cdc2fb04861cc20c9c43d064d062e2e784cb076a34c412b416f85a2000a0b0c6210bf1048616088a2813b048400140619326251c0c58435070a063404e85b100c22a4c18d82130d420bd41d4841f0c9e18fa04ec16f070a251c3e78387049629ea030c0610632084c0b781930da20e144c98435128e110c51187cf070e03740e88a7b04961a94290809d16ed01860b7838502c2064c0c6818b062a066c03087ce83370c5417a869702d2264c21a89470da2107409483a9083e143424889910c7e12641c3824b195906364a3821514fe312c35082f519e20e9c2c5418b82de23b44ea816300da1f3a0c3c4590ade06f20bec55b076a0eec220416d82da1d0a0b8c34706761eec00287e682db09343fd87170fce053c17486af0cca1bf440186d102da1f944a38355132634d40b8898f1bc23a143bb417186aa05bc3e7832903a203041138521136219020b7c39b07120b0a0b6c24d0e2e1f9c0a786fd100605a43dd86d105d21abc3f5877b0362000c164816d0fea293c0f6808b0fde1f3c19480a9044e127c2d286b282db2ed40fe416986b6000c1648a5d0735053e1a0833b0f7611443f2413987360466164800281db2a2c5c740c9935a000a02bc05707e602d40ae40bd89ae25fa056ca2d000502ae31b8002805305ac687816c80470814441401f8dfe1f7a00dcaf719e61f02001c023000600a428a801f0052008c001801b104e13ec116401b8052008c001801b0a3620da00dc01f01f600a40118003003620c40f284c31079022e26a843f005d007e3df801b0052008c00181df106e06844138831003e079441e851509860c146da402f81f634b2014c8430046000c00d883102720cbc41b4023907620a419d8341067e209c05587be80071f8c00d8831004620dc09c88430052209c0d087bf01ea000c1e6883d0e1200043d54029804620dc3f1801b106204e4421801f06d620ac36b810100520f3438487aa8053006c4188139108613240ea8a5f1079008e3f18023099e210a011c01f06e2209c011880506aa271431180288047007c1b8882706de20ac17885eb0f7e006c41881d7107620a4382802317b2321c071812d026a0c7c41c81ed08e6135c50f85c5092a363c29b85ad0dbe25d2011c82d107620a400f801b1062075c1b8882706de20ac17885eb0f7e1c1402d802302b604b409a883908e6135c50f853b0a4d008e02d80e301e2061c18f815d03da0fdc456401b8036210c3828022805309341aa8e531525008e00d8843005e20ac43485bf0037006c41c8023104e02b441b80290dfe022a014c029003620e405688370046209c045c51515921f8a014c845015a20dc00d8839107620a4011882706760b841f6801f105a1e044c9860d0052079441e8d2701160944576830501de0eec2bd8aad08a6157c057c52d093500a6014801e815b008c413801f0a1a1bfc422851b00531f8c1b588a68047006c41c883b1052008c0328805067e00a41ab87bf015a02bc2be8844815f006c41c883b1052008c0328805067e00a41ab87bf015e02b641d8829106e000c1168d9f0fc500a60118d330642307418d81ed107a1a743518325005202b43df8c6702e21bfc15d88450c1a02f45568d350d820322056c02300ca0c6c40282df107620a400d878b10710196126835515260c6c17a8dde8047006c41c80e30046251c1aa86230159) (ReplayFast.packedGroup 6 0x6361488002829b0a6400140ff8c42000a06bc2070005033e10e800281930b3400140b7859e000a00bc00306ae26cc12489e1002d02063218282803b007403cc7db06ae01e41798af108dd01e63ed83571c4100d635d8794803b23fc00e8929006a01e404080c912390206015882106921aac2e184cd11721ebc2ad8d31016e21ec118808114f207b40f88715019e24ac4f3852f148e30143ff82b901ea2f62067c02b10420d24355823114f21ebc45c8715171a0a0c2e183370c96225454780e3090608ac3a583ee816f156c01588210b862f2c0f6808080f300ac4108035003a24a436b889505f221ec1a58bcb178a0a9c0198e16806b0074494802b10420d2447f84cd11721ebc03c887b0d5e00d448e8b411a6202dc34c869b0d221b1436b8165112a0ba41108b6313fa0154113834d04c604b43aa890b07c62d244688b0f0f2e1bbc21140b7803a24a4375802b104223fc00e892900f221ec357803516822474266860d016e119c346868908d215ec2bc890b076a12045c185ad11a22274587812d12b612ac40784dc816f23fc00e8929170614bc7178500810326242bd4035803a24a40238001019e00d46f18c110f3900d647f801d1252033c0008047006a020407183130d4a119c26684868103011c03c887b0d5e00ac4108349063e2fe4178801906f622544688c0b148e3014040822916c602d639b8002810313340158821069201e443d805b01d222e43d787150e320ae43ac808101ea1ffc28a81b71a3a1342040c349099a016c10087ad07c602d201ac01d1252054405b8571008e298c067808106420c646e882f5025200d45e8858c8103298c10d8de305ea020418d40cf8b6224ac37f8470816f02dc190831b05ea0bcc1ba8016816f00ac4108b4111fe24742668349003a24a403c887b0d5e34c445c80e3060a37443ff8bd9016e0c6416f8430816f00ac41080e306921abc5a084cd17b2247469888b90f5e07b40198b8b002e234402780d701ba242c2ef84dd016710ec5cc4079899a05441a582ef17962f141c2859d03da038c03c80810ada082c0ed814d123a0e040158821171623441f284230cc2181471a4081806600ac00b822301ba13ba03cc34b178a038c5e5803303da1674177802b104213343d78bc3103e0de470b891d019e035c06e8bfb14c20ccc23183af076a0eec5d48889148a234422982cf1a8a02045e986d51822025407f837c803b007443d8385164d01863d38002803b23fc01588210692133445c87af00c2170c1188283000600741f685c5158e00340f6829d0316247403c840102662c5a03cc05b016602dc3d683f501c60ebc4cc8a7c803b1ebc45c802b10420d2435782310b8629e414184cd12de353419382eb0b2e04d409983df07de1d5414e870f17820074059840080c31b8c55e88ff099a01844688b6500f103a60748a9e80f3063401588210d5e22e403c8430831b0ba44f340618d5e00ac4108349099a22e43d783ed009e242c382807a809f04d43c5852905d60bb41f082130eaa0804027870e805700ac3ed835b0a4e0182015c18d12521be4030854510be00ac3ff818d125214f41b8892b07160cba2a2c0610a670d54299453d80c20cd41a3885f0a6708344be432f80561ffc0798e30850b27ac001418d831a24ac1bf806083b30ab43a7418d8dfe15242808b8280c301840ec802b0ffe22542a2818d0dfe05a4495418d831a21ec030824d050a182442f4285912a00143ed802b15161ffa0c6c061031a076642f8355065d0636030818d01c600ac3ff80f30fb6073c1ad882f144e0a120c6c33b112a00ac3ff836b05d20c2a030c89500561ffc47f853d05d20184299408d8b12000a030c08d0a7a0c8c126835500c21c9c0c6406193b61f6c47f806106aa24742a688d103b202342d289db0fb600ac3ff88ff01ea01842a487a3009217f43bf8c15121515262a486ea8a9b00ac3ff80f5089f133452f41d983b22af2030c08d11fe131437f8a1b12560d5401587ff13b601843ed85a70b4a03d448e8a5f11a10236227892b0dfe113c495808d0df224a42a4c6d30f450236227892b0df20234494454595161f6a299c54910bd113e22788950a7a23fc01587ff0a8a153442f444f8a661a7434b802b0e0a113c494455985661592227c785089d14ce47f802b0a66156442f8a1b06aa1bb40b28a7f13262774320844e8ab323fc01587ff112a14f42a6c2e90a930dac0808a2e8a67225401587ff02d21f6c299854586aa076229ec87b070a1b0c49545339516217a106c20d00050cbe4e2898f1c0e14ca015c02b065e072429e432f865e203a29ec9af07350cbe592802b8a8a24a41aa885f0a7a1f6c19788ff069e21ec1708335005501fe03f80028057133445c87af0a3a14245e985f319ee00ac48e45458a8a22541aa885f0a7a1f6c19788ff01f634ba2a2cd4712520dfc2a1c80f0a290cbe197852f8a122e0c297432f865e24a229ec9af184d14ce6e983208a5f147437586d30daa2f4a13ec27d00050a861508b088a5b179c37d428f851e000a107c20f0005149e58080028a47191c141451b972a000a0d4c1a90f8113ee001835717661574267c9b3109906561ab819480c7018c00144cb925a018c48144c388e6135c35d853b095112de3dd81350fed036e69a80da895b1db444b4411921a241c208853c894f))) (q (q (ReplayFast.packedGroup 6 0xdfc37c859080c3105c14387050a15007e030815305761bac36986d50d220b4400f83571a0a08dc242406182620aec37581530da61b54388869102a20b445b580150016004c1a486b117360184132413185761bac36986d50d3a0b440984153857609cc3754131975e024e1aa83b0809f003c3314041852e24b43828297125a024c4908153104a0d2402088630b2207dc1888e7501e61462020c041052e24b40498153104a24842e681ad11821edc0988903099a34c40c588d5009e200c46e8caf10fe243c21481dc826301040498153104a24840d6861b11ba05bc24280ff026223541eb80d7054d04c643f850f1006186c1a483ed09aa016c098890f09ae0aac0a6818d055201f45418b19024a2a62098c131036606bc460813502b603c40c94153852e24b4013886301a621fc1708591068e0524020832b02a61572098c0e50261049e0fe84468127097c4318027104a049c481825d07da08bc40185130a0619f45f3887f0c3a159c049800f18c108be01388250baa016c2668b6518320d2402087b70cca06bc0d980f5045e121c33f8689070232e4200425d84ba235416484a684bb049c481825f10c60b1c12e88d508b2013c4018caf121e13740e0404f804e209433e8a71009e21fa12ec041058e066415a81271206133412f8863004e209460c834916ca016c2ea8dd703da08bc0d988030a26140c33e8be710fe1874049875a845f1edc4608027104a2f7c38a825b087a0ae443f822f069616745ce412784be218c01388250692153430d88d50c3a159c02d85d5024e11f415a8ac704ba08c40f6887f0b1a124c58f447d84be218c01388250c36153446a8151158a049c2ea805b0ace1874116858d075e124c1fa8b1f089621fc0408676824f187400781270bae37b212fc297125a063c481850f04be186a236c5d7133d097e40180f3052e24b42c8834715160c4444c81ed04bd101609284630d42027a14bc6650bc1010633280410bf50626031890280831c1402041878b9a0d2421482310595049e1a4875b097207b46eb88d480830a5c4318187008221fc5e28bcb024a044406b8772808305bc14b8863004e20940c383490d5e049c44c82e900821534164838111aa0a0c1188cff0c860cb44878677025a135c239854f143d010614b8863004e20940c38041031205bc1a4892107ae235402d87ad02ba038c09a848f121e135c23982ab092a186c15480ff02990f5e22c84e309a21fc43b982f5022213fc18f849512f607b41d789cf0add010635783491182054433284c109aa2b14307854d0081062614b886302de061c06b82a70c3501062e18231124201045c6412782de0a5c4318187024e0a1407f861a824f0a5c431818706b20bc401388250312200c1a486650fe21dcc0888e69013e07b449084051876049c09a815d00b6235427184950c360ebc4e783d6824f248446087b7121e135c67183ed0852049a202c1510962130430b860e8313143c0c3c29710c6009c4128903030e200c2668349178206242a4404f812613341a488c10f6e2354027890f0a26140c3ba8be68313009c41289030cfa21fc0498a71099a0d2446087b705d20e04490834d04c610c43aa890f07c601540ee8b4911a9024e1a480930eda22620c3c29710c6009c41286650b3224b4266834901ea094452d8bd902be0564243848b121e2354025867f0d120ebc26e8459030e10141fe85c30bc60f6c4908597171a08bc127847d155a1b9c0c44297852e1644236892c852f0a5c1a38705125a047c40180f306160c541718898852f15141a38665052e240c07d8599125a2cd459c85188a93024c44c453d88aa395214bc53d12420d1c055892d0a1e200c079896912b20a5c44c453d8ae214f407985488abb0d1c4ac80d310fd155e1a388de8a8b054426984cd158a240c2a2854d8bc618d22a2c54509a61334481850f10061526490834712b20c44076887f03ee08ec1a788248a8b134c266890301e614f628788028a5f0b844ff42758e9e07443be40338592069c2c28c29006626920ebc1d704e9109607984248a5300ac41044ef8fbe001441244ed8bca34a20bec3bd02f903e61de80f889a304941ba89c688771a6c1ac843b0fe112ae43e84ab0fb9132e08e8e008957243467f88d285570c5c1ba80d70fe2363a152c2ab054a0a3a24bc6d307e5123e182831b06420bd466140038996000a241c49700050b461688002853f0a7c00142118422000a0ffc1ff000504860908002890337ec00144719baa000a049c09300050f1e1e3800288df1adc001416182c2000a11dc23b0005119e35c800284bf097c001405980b2000a231cd730005114e3ea8002888b2ecc00142498492000a1acc359000510ee573800287df13b400143e1891e000a1efc79300050f5e222800287031e3c001437d906a000a06cc0d900050cce6868002865f376c00142bd857a000a193cdc100050c662ab8002862737e400142f996a6000a176cca300050bae3c1800285bf0f5c00142cf942a000a166cd4500050afe5258002854f285c001429d9966000a14ccc9f00050a5660f800285272e4c0014291857e000a146caa700050a2e4f1800284ff27a4001422b9362000a111c28d00050876312800284370a2c00140838106000a109c27f0005082e4b38002840f0a4c0014201852a000a0edc6390005) (ReplayFast.packedGroup 6 0x9c0b283f301b5018e48180630007000c05a404183be17ba013c0030fbe010440740038006240c0bc892d01ba209406c802710c6064c4908189082e108408f8acb174d047e290811f101d064e0bc8d008313000c481802710c60624027810101ba20945e480d8831305e451b892c800705e423f800282f3037441280d9004e218c19d82e10b222bbc184892103da2cc4051813081bb05e449680dd166106061e787a881bb037439e4179830205e4481418181ba1432033c4e10b5a019a0b3c06902cd037606e880e82f3036401388630676233c44c8119184e23f402740dd81ba240c382892d01b2009c431833b023e013c46788fd11310376382892d101e1c442d540d981ba009c43180ab01b2209443f837909de03b447a804e82ef143c02740dd81b2209443f80050fbe0104409852881b321fc013886301b20de444c82e30302009c4318345045e02ac28687df1242240c0fb8a4e81b305dc40740d5898a04045d44027804e072205ac193125902ce28a804e804f02d449081c9032a1f7c013804f0082150a013c1c9004e20942e680b306962f2c5e2830506ea1c443b980dd179607b44c48562816702cc44c81950fbe01044958027104a0d242e688c10f6e21fc53880d91206133407a8d31148e30145ec8ba901aa101c0f8840c81b3018c0e440b383920624059834b10fe06543ef8027104a0d242e684cd01ea05e2059c027104a06543ef85cd1a6625f418283750ee6044406c837912061d3c43f84cd015234c40598858839324b40c983570e0a073c2428b308367072402741938fbe0104598401f862a007a0c0c92d166205de020857f0fbd05c63ee8765121903be329880b06aa212205cc653015f07dc244404f815e1ffc05c88010e12013c28687f4817306cc057c0af1002013c3fa80b90dd6187c14340b99002013c3fa86d3050d02be05c80af0e0a013c3fa8801050e1b441f940af81de013c3fa83850fce1abc05787e106fe0e1c3e787e90f1a0ba4195812d02e2130c25b417189ca0d6c45a40af82de013c3fa837f0fd202bc36d86d90a162da2057c3850fce0ba41c287e701de1f644b783d901fe02ba0a7c2f3199104761e584e7023a275c22040ef82e21f9419a80ee827f11d421d41138226127209bc21f056d04c6164875a81df013c23387f4815f07fc130407588e605fa037c1190421019e2d2806f0ebe04fc4e6404f80ea200438180670ffe013c3f085a900ea200416b80af1006041c33c87cf0e0a117a057c0751615013e02787e50ffe03bc05787fa81df1ffc03a88010e0a1be44018067020e0e243e782c7107e117c3f786770992183461040af80ce0e02027c0af0ffe01d440082c900ce05bc02780b98df2200a057c345049a01d440088af1cea1fa4098830905c20de43f3407580ea07a43f340758326019c057807502ed02be2d885ad100604dc3fb407583a61f940a780b904022f2407d87bb0b9a07dc5d580ef05c2349c0c980670fd61dec0c087f700ea200c1078d9d0e8e1fbc24d80af09d214ac1c6420f84522c22057c0af094106060e987e5029e02e41008bc901f61eec0fb85cd15d215c4126819300ce1c240c087ef099224e20c0c4df03021b5c37183e50bbe129409685370376089c375825703a9074e10080b9049a1abc0a781930dae1b8c033847f05e21bac6c98d3503a614842628c2109ea13cc27c87ef06d2086c54780e304a2121c3fb868d0b5a0f944aa42018ff60bec0c940b98fc2064c10087e505c2064c0a7806706fe1d3c58485af10060b54113812d041e0c340f686fd0ffe16a413880b905760532107c0e301f6344c3dd42018a661f820a7c1e90fce0cfc0a741e986f2064e0c987ff092e05bc15d84711bde1baa0c9c19300ce1b440f489930ffe1c243718501083e07520f4c2610dd634d42798dae83a720043758d350a02075430f8cf71c25044e0cf885c80cf044c40086f91006019c08987051001019e03387e50226200438187ff03d21eec0e9837f0f9e0e143f481d10fce0ba4242896f06aa1f820ffc53916d1074e1a08ce880cf019c3f4811310021be411b41b38e061ffa033c17102262004181847f0b260b8c4b483c301c61be440183850fce019c05187e082e30d140b887e0822702ac089416d9b262ab2089c11302da05de18a87fe822705b43ff87e902261f840d987bb02ee0d3c0ff81d30fc907fe1a382e3149e07b40ff81a083a7044c3f0817702da1ffc3fd8bcb01a60e140f688891b6a0b643f7417782da1ffc15d89930ff605b43ff811303661eec26687e7029e30643f486ab180a0ba43f082d70ab61b8c3f5877b10061b3c5b1868f046611ac0bb87e513ca1bac58c81a30daa1b4c0e981d482ef1b3c17481b1149e05dc0f6836504f206320d9c7e105ae00141ad82bb02d20e6c58c86b508a608041078a9882271fa40898803070a0cdc3f34113849a1fa40b687ff0ff611fc19b87e703661bfc00f822f0fca044c20488c4836707b40fb8bcb0fc905b60d987e102da064c1bf87e8846f0dfc40141b38ff6156c2db86ab0fd61dec0d987e704620cfc2918283100619146cb823703e2264c3068325083e28d42bc8b69188a0eec2788501094213142078486846f0a0c19f8667155908be1a88ab3034106ce1c281938dfa200a0c5c1ef0349054e22688ad1bae0a6c200413194ee)) (q (ReplayFast.packedGroup 6 0x2c00983ad03ca0244095824706c610ec21185a90129024621a812b0c8617f4137834b06aa024427f8551175e0a0c123810681230abc1378355069617f4321843501222e6c23e8bae812301341e182af04de0d5c1aa834b0cda190c306840b0906133407a86f906ea1e34048825110e6086c24582c91aad024626686f901ea0a0c1bf80911015120e39c82830f850abe137835706aa0d2c33685fd0cd6190c21a860d02561f745ed822b09fe0f0c083865b009a113407a821b11a634b4164891e84df0844337866b04de0abc22b447d8506102a157c643025617741ba86f90457208c141887c82c70cd411581630cd619bc157826f841a09bc15884578f1a1212157c1630cde17f4335845704560cd4095801b03ae041c37c846683af0acc02181d700d301a4053416388ae058c00d873d0455058e115833505ae12143c685550cf20abc0b1447183660e6a053c389070e029a235c5e908b2266a162c5a906c6000c2a781ab0589119e43e833b10c110ee220806306c610ea22bc0d30455114e1a683431ad50c961928002837f06fc39980a6845708ac2bf8491087d08ae22984570455114e59687c108ae08443e1422b99f20d241088808834704ac23f81a3058e0e6c56d845282c717a403281630455068e0d1848488cb11340d9848488af0cfc1a087bc889b01341ab812b089a114e37c840f01ea1f72226c43502560f0c223c0ff048d103e37c82f384a22432123c6f917b502560f08363020e025420789830cf21104001838709e6153c5ac824705e6147a220c3630d320d341a1843b83ca05ca207c389058d0256083809502de260a04ac095069a0d0c00a8387048d025604a810706c6078c001838709e6091c00a80ff0c150bce179843b091a0c7a0f0c40f06c61c44083800307120e1c1bd82c7014e110437584f30c3e002c0f28013002a07840b984230b52091a220c62f08ae19da15cc86b108e21c443b82b90f8510fe5668807067e211a21dc56d157d10ce0b786748853001443b441f86b607141cd4415809e053465e8182881f1bfc09540bf817e1182206c56f1cd9094e23984d7065e06741298a1e88171be4083440987ba12fc1f84235846a10ca201c4bf15410fce024838d0006108c0ce83e680db01b422d807f01990f962ac8002832f03fc44f4185830a1492094c1850251021e0c28086809f065c02743d78a26013a1e1c503009d01fe03f804e8107020c02741c7838e013a0e2c1c5009d0436086804e822b045402743bb8a3a013a0bdc17b009d0e56376839480871bb402143b18dda151a001c6f700050e3e29f8002871b176400143898712000a1c3c38700050e2e2a08002870b176c001437f86fe000a1bdc38500050dd632c800286db19440014107820e000a1b4c6f500050d961c5800286c716c4001434d8db6000a1a1c6d900050cbe35d8002864b1af400143158dba000a129c4d9131508de1298236861f175418743099b420d3217fc41708e10bee1a28bce85ef131c52640299b4237fa003c0070051066e002819a85cf11943a0417589a605d20dec4e9037903de1a180f681370d1c04d42d989aa1eb216ac02b16410b4601582f685730d1c50042b78692375a155c6e105fd08961068224855304ac00e42a7808e0dea151c4e90d4d0a7e2f282a2852f031c22940c981920cba107c567041d04fe178813e84e70b2414f42658592120a01ac4d500690986095825f803a217a0c4c50d0dd634d420f81888053042c014425d8fe2245a12bc5390005095627f8bda81fb03f407584a0807f105c20a403d807a00fc0dd8786846f07b412a8c8d063d08ce27f84e3079611642f18d8d141a142c0f2419d8a76000a0b4c1690005040e384891c80f70cec381870500f62474095891f05c222c41bf88910f9e0db43668969161216bc1b180a905ce040c0ce843c844b0464147421f8dc61c1c40987cd071d086e26e85370049084620188dc841f087423142058f72175c27f83d08403078c30541ff8a12013a0b2c165009d07ae09588d282c3141c027414184560464522828e80f71be40014035806a000c03d86f911a501ee5f984d30a1900d626a84d3028201ec5f987b5007200d427f850b0ead00d636c85d9006901ee269807b0283130426981410a1a243426081511302050426984b10f9e116c08786f30a72142c69181611ac107a64388873195e1f0a0a0c4cd028104ae280812a83ab16dc2e1881c825710fc09541d38aa613a433b867b0b46175a0c9c2d70b0504ae0958511032504ae095833503a61b8c055851103aa05ac6b5810103ee1b941e4835117922e6a0b5c50d081504ae28882bb044a07a400f81cf0a1a1454005801500260ea41d581d316fa04ac1a2818909be29940b58b33173507a6286840b0dc6075428a8013001600540e983c9139604a407a834906362df44f88a8b04ea02ac63641d38a222ebc16b82bb0026002c00a81c90792272c16b85830eae1b8c0f581d50a1a102c6b580f514bd07260e7894283131b8c28081d50312102a0caccaf02f106260c481788327007c5be418995922df20bcc5010a22348a091c01d024505960c282048247217c494818f11fd047e381885e822f048c02740dd8e0a208a06dce49101500a609e802881b311cc26c8d08816b0f2c27f812680c7128c0014027822e013a001c0630006) (ReplayFast.packedGroup 6 0x17340db8055025a04d40978075037a096203ac135025a22f411883090eaa01d20dec8230b9a22f43d981ed03e22a3c38c88970eb20cdc03ac90d00ea0f8c54388d283770d8c1c683430402108a0d1c17301b60f9a0c0c1c5030106865648900833f0d1405c418186a206820b1c0050fba019e5458379112d010641188d3123e019c03780471046234c2f381e7121a1ab43ee84c1008224043d0816310f9019e48f882311a6089c121887d00ce243403787dd026a1f741a086af0301019e48f8377048621f403387dd0682011c11e81a30d5e089c2ef812d03030cb40dd82e910c23a1c44b41438b8e16f42e985d1123e011c41188d30e1206043ee8143044e08f4121887d0682067c4308557121a13740d187450bbd068e23d82170755067e2de85d3104606040a1823d0ba2234c2e3891f054e21341aa82f5052506062e888d30b8e247c2e9806f1045019e0c08066828716f42e3891f008e16cc2e888d303ce24342e988230fba1e8443e814309821ab402381639aa20f6c1f486fd06c5050e020890081ff271470440fd80fe1d3a06fc037004a19dc27983b106d1031e16388b6818713942b885a30256234c411803710fa08ac5688643121a19cc33a84730a9e0b1c0a18a1e812319d401bc037014a0b7a01bc03709e602440e788d6814b1be400a4091802a1be427f860d0256024201bc4ff002a183409580370df2024616480de806f13fc00a812b1afa00540958c3f08b20f0c00a81630c1a03d401b846b0876133437c812b10461ecc22c83ed0b6615bc2f1891f081e2ab410d8d3103e206b40af8487049e311201bc2b3002a1be409583c301ea11643c6821b05e5005600a8375006e030c27981bd078613fc095809108b202941bd821b004a12c40638449120221c421287d0818f031c486886115ea1f72063c18f10ae32bc3e040c3802a024433785fd0cd600dc22c843502562f6c4bd8b7d09c601c60c78720802b00dc00a84f709e60c9423580a500e20e2405382c705ba2c8a00ac0ff002902961c3878c802b005401b84350c1a35ac052856f0bd22ebc55681f700e22df2052c4590875005601b8459086a18742f18e7303ca00540098679074e0ffc06180a6806f0b240b184350c1a04ac06380df01fa233447d84c9006e17f40488d6b10b62a5c1e14037886a03f422980c711f6233426488b102c6036c48386ad04a211a45348021034612cc1ee852b093a0c940cf8877014a00dc05480a6834710d403180ff1ad503f621a80fd0b6636fc2e58d3b020e1104162881081fb03fc09580c701fa10d40d181d501b6232435688c704a2038c234860d01be1d5c27983c300c60c94564855b155a21ac42781ed047e2a3c44241d5818e03f4463812b0c1a037c048818f109d068e1a683430ead060e0e7818281fb04ac30680c701be03f42588035097a13243e888f7039e06740c1c0250227117c05340fd82c618346f48183076a0ecc224879b022615ec0f9846f09e20f0c1bd837110e21ba473c86c901f9044e30681128307183453685790892044e34186e908de0dc41e140df91a6247c30c8900818f13fc06382de81b706741978002818f036c69d817709fe10d407f8d6b03ca002c00a80130eae02543f680c706e22df4108826f15a22e6a063c43509fe002c00a81e5012a004c3f6839d0c1a28f437481f70d061a1436486cb16fa15e4063826e81b705dc27f84350c1a03fc16f8d6b03ca002c00a80130eae2ebc04a839d0fda172c06d86e90d8a1a0c34286c90d9615e406381070589036e1b8836f16fa2dac1aa8274818f1ab425e83dd0766044c06f4095833a0cbc05e407180e2013422c8091012a178c33c82db058e0e5c06380a70356009426e81a308c90256048846b012a08440ea809108d6036c0c18275012a04ac22b83870df2088e43e8191866e225a0c1c12b1b0e0e2405382c70321036e038804d012211ac04a81630c1a0d2c1ab83970732036c1c4837f014e0e1c05481830f7a2034404880b103a0ba42ad8e3f093d060e06d809108b219e41ab834b00e2013404a8163086a04ac07f818309e613dc1e1821b004a000c59783f90d2e0334111831f01c60abe35581e9046225841944183960a0054009807f053a060c18b804e81b701c422c844d04360c1a038c091086a13fc27182af06ae036c23980cb00e20674183c6f905bd01c6271846b08b2009403880ff060e07941fe40db855e0e640488095055e0d5c1a584e309fe11ac22c8435004a0cc41d8837f088e1ef440480db1031111e27f843501fe35b42a881c31a450cc60958447071d0abe24284e309fe02442358459086a073c07f83070016079403883fc848f0bbc55541098df20c0c084844909fe0b7a084c2c9012a183409586f91c71025607f8095086a04ac123826f009a0abc084800f0256124404a860d07861be43ee891f11a603d46964095855e04242d48091086a0d8c1988211012a102c27b80628817002c0f2801500260eb4211433186c60abc08485a90ce209bc21a812b084218041f98b05012a0cc423842af812211642b7843a82130abc1ab840b04de024421a812b02de19e4225845f0aa603fc053844d0b5a1be43ee882311a604245ed83db15ad11f65f984c90f950abe04882af087705bc33c440b81220d5416b8679055f1554242426f81fe084421a84ff002a)))) (q (q (q (ReplayFast.packedGroup 6 0xd1c45e8a4f03f6079e15680a683a309bc41181f7030236d443e88d30146071e38489290207041c0b78102832f0c1c058418981be024421580a30f8505e61bf8389014e0a4403f8414804b009442f401580161c2400a414b83c21c24294409d813a168a090c37b13fd03e6083882311a60b5c08140df868e10ac00d40b785d2127a058c39b038e029a014c029080d02be1c4825b014d02761c480a7058e079a02fc71d0ece017c29a80b10a9500563888014812303ec162408b8e12002a012c2d510f5005637581ff1705002e00580a703a202dc1cd400b802a002c388808b06fe0cbc1a783550a020092045c71106aa0622012c5110115002e1bd80150e220e24286802507920d7428086eb009a34d405980f504a2125c16781e502f2002c009832f033a0eac0a5402586ae0054388839906fe009419d8501065e137c13d808b892e0c02012c711033a062200ac37b004a0054035c243014d0096012887d004a00541ad87dd06aa21841bf80ed072e0e640538025002a0d5443082e106b61f7403f806b08be098c066890d04d60c8404e83c317b501ae1cb8399014e009400a835510c20b841ad87dd066a01ec35788bd0f6600ac131890d00d6116c469832b01160242012c025014e00541c482c3070e0dec1bf80af08be02941b680370cf6037c12140ef8ca6212206fc037032601ec126835506b603bc13482ff0d9a0dbc0c682790b6a0d8427f82e905710096053801507120b0c1c3837f00fe00940578321006e082a057c331002901ae03f80cd07ae099c0a6828f0c0618f2012c2c3039201fc0e8833108be0fec06f817709d500561bd806b002a208c03d887d004a1abc1a485cd117a0dfc0538897015202bc1748263121a10c419581f901f2024609682531201009643e8823069214ac0ce80911219005603580150e0614a40b7812106fe0dec053880b1012074422f82e9004a029401b81070cf6168c13184dd10310486381852904ae0e3c053836908be0f040cb8bae802b01ac381837b069201ec0a88389014e0a440e883b3002a048443d845f04b202bc0528025020e00dc127867b0892168c07a84dd055d096622f825706d20f040cb8b9a8243029c054838905220dfc1a485cd0d5e368412c889505d23014523840117c222e42184015852205dc4ff8121003a017422f8015113d0ece05381d107120a440a88303164502be258810f006902462608135126901ae03580af01220ec61bd887c815f0dec404409180d602441bd87c2812301ec18780af0121093e43d836d0aa102be1bf837b10ca10fc057884681230dec38189fe80d701ec04888230306093c0354377869a0d0c5ed424f83060c3c0abc861067e0dfc05c406b80f6208c187886103ee05dc48081cf0712029c148807f02ca01ac16e88d3076a13245c8838d02ad01ae0ce854f121a033425a806b1aa629a2048c091061e1ef438187db00ba05bc12780a6861f073c1ab830e81230ddc04887bd0e061394294837d82de07360e78389039a029a1bbc37701230c8c21f809100f60e2405382910e061a0409041cd88be07340ce80de8243096442f409182ee02440908739060e11c2179c703003904861c480a705221c0c12c801c812305dc090837706461c0c141864302ee06cc1c480a7052201fc1cd835d02460bcc048412182420dde40b818f100d078e381852882431c0c1b183230712029c03f83c307ae048c090805d08be078c0cb840a86cb05bc59141cd839a1cca19dc71103110cc6381802a865b041c1be4325862a036c321810706ca08aa190c34306da036a18bc69b01b50b16266823883070f243ee415782ca29a41a180db121905561b1834307e5040e20680a680f7055c03d81551c3901ee0c1807b000a1f5c162810310b60d3c11d80ec830721dc081885b0676055448f82c506e2256403d82c50206216c07180f302021f5c47d84e50b72029a03dc37b103a055448f887700f61c0c48e805d08b2055448f816f014901ee43b8155123e040c42d82c5084a1f5c43b881d02aa247c081885b00f623ec2728703123a01740b7831706c6168c33c854f03050c5e4c1803708a619dc2a7800282cf059c05342c5858a055e0aa8156861f0e6c183c38905210bce46185a2858b0b140bb88fa858b055448f8103031e216a10fc0fb1829055610f8bd10e120552137c119083d087e24b8b1b1ad6087c28b88fa843f2c6c6b583bb0206216c28884c50e12247410f87d7068e1b940b781ed086e053210fc10310b6040410f89f1152a0dac1738890843f040c42d8345067610a440e4103843e247c08181558a02125c2888d6a8207087c48f801f020500ee0aa803a84b70b1c4bc421f8df21c1410f839706aa20741a58877014e1c0c48e825980ba093e22f80a5814a19da040c67b0cee02042b7405d8c860a0c083403b80aa00ec02e421f8e0a093c242821f1239093e3c686f9070d090e0e88c56847b115449d4237839e009210bc6fd0055079e22e867683ab1a845cb817e837b137c1c78962836f0454190417f85ea2dea099c823117a0d04357817f00b604bc0f681f703f207c40db886107ee069412d8a4719360c7c11b81b5022d04be02d812f026604d41a08259061e36ec21e417f826a2434239812d117a1ecc469818702fd06de00c88bd03ee07c44308359034a291c44b40759046) (ReplayFast.packedGroup 6 0x22f444b8929018602bc46e89ff044605c418482211c9207743aa805507c62d2406940c380f607dc2e684cd1a6203ec52a8a25173e03e204bc86101fa0d5c08a804f02f60b4a02cc00b0df201240d98059009a01ec0588529015e04ac0b788230392060c07d812b043e113c48680d109ba11642f4821b12f5016600586f9009202cc411811906aa11c2024c00b009201346be804d0092002c09588508093012402c824d012e013406180b1003a0aa40b7821108b200dc33d86770ade190c11540d391a6140428884970ead01660248058818f089c5b18896812f012404b804d00f6060c26680f500b20d240588239015d016606180b10a5204ac22c8823006e0162061c097030603d4266807b0162297c06840978016025c026849101731bf400e409780161be403d80970b9a013400586fd015e04040fb8aa901a22b2405c80c310fa0a8c48640c3825608bc43d40b982022f2403d40af84c2218204bc00b01031be437e8529025605bc0e48822809b05dc00586f901620204026824d017204ac0b7850b012e116427f803717b619dc0dc86430afe08aa04bc0b1017202040e784e5009a09340578351012e031a057c0b1009a0204057807b033e02e4040850b02560134126807b09fe030c71140af815e143427d40b98a1a24a2040c00b0df2020205bc349067e1f0a040c0b7009a02bc05c80b10a1a21f449480d302de116401b808081a7060c05b80af0162034c005804d069202e443e8929112e392419b89fd121a16b409684d708e612a4084808281a700d4026834901a2016c0bb80b9027e0bc41ac850d0f6622f443e892901a6038c07280f1063e338c0f684d7056e22b4486829b045204d438a874b02b9034e0b780b90a1a21f445e8359001600d403d804d0692016c0bb85cd17b2056c09781ed1cd20424142884c81730d2c21340b780161be40bb807b009a093459680b706f202e205bc18301620134126830306ba02da068c1eb11a103064868e49112d02de03d80f301da2f2413a887a809b0134058c6fd001502be28688608107002c0d5854f072a0acc44f404d80161be4294812b10461cf4095804d01a6020c2d4850b09fe02bc16f846c815f04ac12a4083825621843ee887d117a05dc170807b068e06c40ec80ec80eb00dc0c9404d80ca0d5407f40498df2002a01dc6ff001500861aa80dc802b05bc058400b802a1c140054015801601ec00a8021007601241d88075009a06d40578901131e02dc07182d2809b0c8c02640758692134c1a5887d010606d461d80af120202dc07180e500ea02ee1bf8896816f0d2426985cd049a2e240998158815f22f43d9813b1746234c29881c681070d2c02640758d5e0d2426985cd049a22f403a813309f901365aa837f112e21f4357834909a6173412688bd015e013408b808304620b2c03a80b6810721f41bf8897015e013408b828b02de19941a486af180a291c26985cd049a1ecc08188d300b6020c17a831f03da0adc0a9840107ea0ee403a40839a36213404182a5053902be17486af0692134c2e688bd0f6602bc469878b030e040a057cd31148e0ed417b805b03e203a467681a509f9012600580150042012204ec24906ae0c1426740498fba0d5c0578b54807700540108823004b083408c835507360dfc053829701760304112860302810086005801f092e0084384801c80431c245614015801601ec00a847f004a21843d98021007617341a281f70092134c0da80f3013901263ee886102ae21f41a88527033d00ee00a80250042218401d837f01d900ee00a80250016208c3ee87090a520d6c057402180f60054012802100920ec443087dd01ce1734126834706462f2407b835d029222f4058837f056a0a4444b8e570332291c01d4049802a00944118021001601ec0248b5510460cb421c82de8093218408c87dd068e02c41a7887d05c222f40d881e6805f0d8c024838d07d5008603d8015004a2184013802f104607dc1a285cd038a054445e87b308fe060443e8951161216bc11480d1020a10e40108c7f02f1022e1c483870b5e2a446fe405f814621f2017c1c5000a0d6c0b3887c804b141438886eb01162e0a00ac00b00f600540128861120200bc3ee834701be002c03d882300be058c43e405f917a1ecc263834705c2349c10f81b5020226a452783b503e60a040af8da701aa017a017c861005e0d1406fc1f70ea100be430810110460014233887d05c20c2c1b5837f01dd009600a800b00f600bc6b7814b0b9a009442a87d10f3629cc06f81f7036a027607382fb061a30ec25d868b05ca0efa012c015005e0dec005807b029635bc00d802503c202745398238804b01ec1268189004a211a0a5c00b0e221c242288528827313cc1f2402f802a002c1178169027200bc423802503c20276384885e804b0a0c0458643004a0aec0b7809d0ce900be03d8139005e002c0fb87510296078468a414b80f607dc0b6819e827305a4017822f001601ec40388170272052a017c22f066a00bc21f4139898a04042db89a9152a0e7c4f8836b007a121c0f980ef02fa0b9c294402f8272072c0534015801601ec00a890110c222f43d981d10fba0d1c01785cd03ee1cd45128a4f077a03e61718390805f21843ee890110460464058834f0e1214a40fc80f9065a183401741f990c221f417089010fba)) (q (ReplayFast.packedGroup 6 0x1060208047020e05e4220404186c6011c08381a2807f041c0b8402f80ea010403d837f005e04640e2803f014e037c074807f051e0f0c2da40758dfa055c015406d823201b4053404180f6010403a802a80830fb41268703008103560c9844517d9030e1aa809300ca0c1417a8105074d01ee05586ff0e0a01ec5aa408d8e0a218203dc107001e023c219402f86c60e140174069860a26cc3b58ddf14cd00fe00181c5023200fc046405981e200fe018814c800702ac0778002805f09040ae400782aa056c017400380b200fc0238003000e1394034813109fe01e40d5807b0186066c06a825d109901e606f80e917b5001e03c8003800e0164001413388ea0aac0ee8133083901a6023815f038a13fc0f04003800601a4382817706fe13fc38181a5112a04c456684ff091207b403d4151808e0fa4612817282630d8c01f804709ce056c0ac80c31226066c067847507520246085818880d301a401f400780b20d8c01f8151008e001c0988867117a024435788810d9a2d12098c84b000d03be02c837a807f01641bd803e80c70e7c1d0889b006a018a01fc03f01de02ac45e40ef8156016400380ef007e1f740bb812f951602ea077c03f00f301645aa8003820e05c400140598afa0162031c5d517e900fe37c8363007e219c3e3807903da06d40e28063109501e635783a5073e0e8c1d0804702b204c444d80351172174411f888107e2016c406815f07be078407782ab073900fe371803e809b01e4015403f809a07b4382800700b2071401f8d1f00c70c0c1ae8af705c204ba01fc047001e00fc08380c30882018a097cabb032d01363828007026205dc381804c8187033c0cd81c506c6011c48983a902a6030c0978343071a080401741eb8162125445980e9078907860738147025d016602c81df8df201520eec6e102f5076e2128808809b21ec21287da800f013400381d985de0d2c0c9400b990a002a0eac7130015013e0ea800a8083013c020403f807e002a0e9c23300150746276800a8397101400541c98432002a019c0330015071e29e800a81b3036400540b5816a002a0a7c14f0015033e067800a838b077c005406f80de002a0ddc04f082106e624c800a813f027c005411d823a002a056c0ad001506d6116800a815702ac005408d811a002a0d8c273001506be253800a8357118c00541a785da002a0d2c2650015067e104800a833707f4005419984da002a0c9c29300150626684800a830f066c005417f854e002a0bec481001505ee17e800a8047008c00541318262002a000c001001505e61e6800a82e30f1c00540898112002a0b6c29f00150216042800a82d314b400541678e56002a0b1cae1001504de09b800a82bf169c005415d9156002a023c0470015056e2cd800a82b317bc005400f801e002a093c1270015055e175800a82a70ccc005414b9cb6002a064c0c9001505265f1800a828f0c9c00541458632002a0a0cc61001504fe189800a827b0be400541358eba002a099ca0b001504be1e8800a825b106c00541179a7a002a08ac9d30015042666c800a820b33c400540ff8532002a07cc295001503c60d3800a81df287400540ed84fe002a074c21d0015039e2c5800a81cb178c00540e1879e002a06fc1db001503562c0800a81a70f4c00540c38b0a002a05fc587001502c62c6800a815f163c00540998ace002a047c2c9001501e62f2800a80a70f2c00540138bce002a003c861009a014c0038861023e002c2ce8047001e00fc10a82c90b0a0f9c23182451466249c085813d01c2023c0094053823e014c403859d0016003c0d487c1008e08541648131109e1ee40f6805b0baa0ebc45683f1044e0d4a029c00b0b3a1e841a7819a809b014c03c804d0fb9020e1c0800a80f3020c0298078812f3074005407980160e0438180788123002c178851b027e1a9426586df0dc2049a041c0530f821be40348003023d01ee00580470b1a1cb41e881bb0b3e0552034c00b0b4e077c08c835b00d209da02bc34d06862df2029c053001621840238381045a24a410c805706c61c2403d812507c221340bf86a5057e0dda03dc00b04320a2c426820f080a076c12a4057801621841c080558dfa24a2029c05300aa01ec381800b0e0a051c01a8151016e093437c800306fe21ec3d78c0b11a22254357805b148e00a4485809504a60f6c096805706e501ee38281768053016c09a8403190e057407881af0051016637f800b001e0b240b782050ce90156126811f0df2000e0058047001e00fc1b18107014e11041f581730006026416d840d16b20f9c1c5865680a71c0c294800b05920fbc1c08806809f15c40054007800a0d4426d8909028a001c45d8c68809b13ec4304049885a02fa01dc05307e1002e01d800b009201340418d7c80930164027834500920cd419f84270cb9013e00586f9009206cc02c807b0162013c041892900aa05bc04b80fd0e9e07dc46188d3172210640b24083809202ca02ac04f016201ec02c85cd049a0124494816f0922060443081f702ca00dc04181d3046e116446984c916b5013e0588049036601ec02c85cd00161aa40268183099a34c404888bd12520154061816f06f203f4057874f13fe02a4218868b059a084c1b38dd9009d0246048826080ab01ec02c85cd03061334026800b0d5234c405880490366) (ReplayFast.packedGroup 6 0x9e002893e8027001401582d70025008e29487db09762342009c1c50056013402c401180060b5c002808f028a07140a680d3031a01fc2b5807304e1003e0018421027100160558004800f1f4c545888c800b003c011809d0026008c0078007000a2184013890100222b244864027837213fc27480b500f206ac3f880911099008e00780070fba009c011882306f60212011c0330045009e011800f0fba001c013882303b20212013c023000e00bc10b4023801e004c3ee8861025e0012009c00f004e0152007c0070026003c1878013001e000c011835700de01a429180d48047000c08e801d0046011401b400f80261be401d8703001d004600381cf09d200140ce827b00222c12007c003000a003c022803711fe217c564890a8077001c274805309fe074c0dc8703033d00de00384e9000a11640728ad5046e13cc5824023800e13a400282a3006e1164011403791fe097c57f887a806706d45e580468047070401b8022805f000c0b6811708d60ac402140138e06004c002802f004e097c04d87da805f001c03d88fe801f001c26e800e804f001c03d4023858e06ba009c00709fe074c009850b0e06014c0cc8bd28027001c0e984ff00a60014009850b023e0dc4381824d165a1f6c5e980f301320c440d281ed0161004e00381d303c5003e0ce810f014d001e0038705013a1c14009890d000a21840d08705000e2d542738053001d004e0038705013a004c55980608027000c43083ed0f66001443e846700262404262810100de208c2e182310ea207d40f78c45090d004e43e84e1000a11fc02981b901b2038c085811b00260cbc4ac836b112e04cc0934013800605a441180530a4624a4007c0e50065001e01380070e0a1f7400781d91046243443e81c30005003e38287dd004e24340038013041a0d54027831d001e038c60a8900801f0834011800f0d261a6435084430639001e01380050e0a1f74486886101e6001c033803e800f218400281a110c2001419c800710f9009e0028705007601b441180270082000c1158709005e0072013c00300a611cc06c8027024a044443e884d03aa035c0a48163086a24a40c2852309ee0cbc0a7406d802608341aa8cc50dfe029a01dc041000a1f7443080f3068e21f401f86ff0e12071401d403f800621f41a384d3117a208c1158d19054228e407b8b890315009e029847301b21364065811103aa091c27b8185082610d409b8148801f08340444005800a00fc01388610006003c0028177120213a40d9806f10460d14036818110fa08ac32181650686036c0dd825101c6022a036c00f00f60152013c00f00f60014013870302450016007806d000a020c3ee8071010b000c1a4887d00f624a4291837f0959001600280470106208a002c34b179600146ef408382ee01ec179406d8106003c03d892900da021437e837a810b000c411887d06ba0212036c1b300f601540364083801e020c1f6807b023e027c37c870306f6000c2e187af10f61f6c2978231099a29540fa81ef188a2be204fc07b02ee34fa042c523032d020e00781e300f70394077406186a21a1c1c9400f8006003c03780410e0a08ac5aa802f8c86023c0b780e50ce9009e02984e7004e06e40c488b30d2a01840b086a308ee344405681ea801f00bc0074075869a053a017c705005d01c61a58bc5060a3762017c08316aa06d404780e5026a02bc01783a6808f004c061835501f1003e00780418dfe0dea01dc02b05ae004c05382c11611003e001803b001e0104382887d0322208a020c7050fba218407d84c5008221d40a240418e1200aa01dc3790006003c262801b0e0a1ecc3ee886110fa03f407d82e100760d74411822b0dfe0054527892903ea07bc3248175171210ba01dc003002604640e2828d057a092c359874e801f2abc3828287013203a40b38b54800f0d3c0118013023207140848115198a25cc1d6400585ea043418d40038156001c0ec800706f600ec0078007000a000c58686f91202208c0808379193a225a01dc00f0302001a007c00706f61bfc0018007020a00ec1bc8b0d0df224040c1889705c6003c527403b800e167419a8187005100be07080cf015d00a667c8b2d0f81004612b82dd014d001e055807510fa01ec0178071004a208c19f86af0006010400e8143117a1ecc480809d06fe060c44b84cd05d230145238007002203d45ec88d300521c6c01d8430800f01d403d802f00e2009400381648023000c0bf8047002204a4145408385ea043404f4047810a037c0ad8047036a039c0a3817f06c605441d381e5069a304203ac07b005e01c4001804105e501c60178003010602e201fc1b506ae06da017c07b005e01c403a803f087e03c405d887c81e3010468f83711282000c0208d3e807f01d4038802f007e21f423380bb8006240447e80ba807f00fc198407580e200bc001807b00ea10fc37c890110fa040417080f1061a003e0f680550006003c0b78059811e0162078c15b01e101c603d8861161a000c3818102805f041c07f802f00f6000c00383c307ae01c40b24007808e0e341a180e9000d041e07f802f020d040e12f8041801e040c020410780f6011c1e183d702fa015c5be838d000f080400340ff820a000c02386f90dfa24a400780fe80770edc01d410582b601ec078c1df01df11640b7808f0cf5))) (q (q (ReplayFast.packedGroup 5 0x842948003000e06d4047816f060a064c04b818d029a0bd42b5802d022e1daa003c01106f6000c0098007039e00440028039002a006c3328029087e0034017802b012a067419784df094a33d413d869f0d3611e468881410bfa036a017c015015621f2015c0050156000c46988231c3e2432014c0130022001c1ad806a8037000c002803901a2006c21f8023005221f4095887a8053000c11882830c860024013819d065e137c18b84a4804f2434095890a804714a40958822802b004c00380110e06005400180050072008c1c480a7052200a443d825908be009c052402980060e24148802306e2028c00d8529039a2bf42728816804f21ec1ba802710e62b241278870804f137c0de81be8047006c4ff818f02ee008c40b401b806a00aa00ac7030006211c002884f10be00d4403843f0462002442b84df06f900266758002800f001c008837a800f0024009800703060044055812f10c1002600180130d5600440028015000e060c00d80b310c21ecc45e88d310fa0dfc7198897180a000c05381e7065202a411a8050800f1c0c008837b000a004c0088009049a00a41ae802f0006001401e80330072065c1b8823b1c6639c418580f301d629cc3e587c3004e025411885611cb2001a017c003109e1f0442f8847046233fc02e8ac710ae036c15a823d00ad0056001803913020254017400980220dec00980110a5200d43de800903b6005201ac113019100260018529002200144278807035217041bd801300120052008c013002200d437c86fd006e02ac494857f000602ac02f403580221be437e8013006900de430812b10bd00d600280d1049a02ac494816f006a06cc1b283831112117c03f80cd027a01da01ac0ab10c2060c12680f315160b6444b81ad06f20d92019c0630f8d004600980810dfa0042017c03508fa1f42008c0030a5205bc00980050072004401a89810f961ef4264804d036207143e881c7017a074429b8d6c8023004400986f9000614a4095800511a6208c2e08009800605bc047804d028a03240e28675038e0ebc225845f07ea012c0768271069e15ac158824b040e002404340118a52004c0958d870192117c026826f11120042009c7090156004a011c0a30005004e37f837b1436000c37f8013011a008c21f870510fa2c44411402780063484141876f05421932011c003000a0d6c02682d7018a0db40eb40138dfe0dec011847f000a00bc38288d30fba04ec00980dc80471bfc1bd80050dfe009c0178aaf011a008c0b7803301ba12ec6b14033811e01340e280c9034e19d405f846106ea002c397402f8dfe286c00ac01506ba0134008c0110025) (ReplayFast.packedGroup 4 0x1c002803901b61a7434d8389063a31c4257401d800e14cc0604015804a001a008c529002a008a005c00900161c240088017800e24a400e800110f1004600182830c86001c00281b5025a05bc0a680490ced002e38480030012004c0038005003614a400f87dd104600841a0820d009a045c16b8227018a325c1ba890d0016092c19780bf01ce080c16f83d90f3201d2004c70300060044002800910d61f0c02d85c1002621ec0908705002e000c3e1800510d6004c00381b5011e00a443981e9081207240e583af03aa02c200bc01306fd00460048013000e009440440098e06000c0098011016e08c4382802d00121db400980170056000c19e81ed06fe00a4446402d800600141bf876d110900ae1bf87c4802f000c0098007000a0b4400e87db112a0cbc239833d05e20c540bd844318e9004600980070a52004400a87bd002e392440c81b506be00a6047816f031a0534001800500720254190803102920e1c144401786fe202a00ac2d7000e0d540a5800706aa00143b1806480271bf437c8013000e027400f801680271be4009800710f6007c43e401380061be400a86ff015624a400981908037001405588d2802b001c294801f10461f7429981170682031a009c003000e023c0da816f031a09f403e874f00861c92008c0070dc6)) (q (ReplayFast.packedGroup 3 0x400f84971a6a27d45cd88710a0207fc007813b0d2e024c404400380060024009800b030600441418643001a000424b80b301b606540b5400d80060014008824d002600240058183002a199400682830c86001c01c84ab012a036c34c834d036a04fa00ac003049a001c00d801719fe007c0138325036a00a2008c0130016004400084971a6a140400a8bae8023000c0098009001600443328183068200140038039117a208c106853306aa225c174801d012a0674197802100460f940f38099082e17f400c83d50161008e0018013065e001c00280390d3a1a6c1a1831d095e15940508c708043000c009832f033a) (ReplayFast.packedGroup 1 0xe0764009800301561c14000809d000d000e003830f0003004c00380050012000c43587c310fa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2446918 : (runProg 6 (evenMask 217) (s2446918,get4 s2446918 0) p2446918).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H4 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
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
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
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
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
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
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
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
  intro h22 h58 h60 h64 h94 h95 h96 h110 h122 h188
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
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
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2446918 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3978,(R u1 Z5 1),(R u1 Z5 1)⟩,Z891,Z1868,(R u101 Z2734 101)⟩,⟨⟨Z289,Z4051,Z289,Z289⟩,Z1056,Z2126,(R u57 Z2922 57)⟩,⟨⟨Z459,Z4138,Z459,Z459⟩,Z1282,(R u110 Z2358 110),(R u64 Z3272 64)⟩,⟨(R Z647 u69 69),(R u96 (R u95 Z1584 95) 96),Z2583,(R Z3901 u22 22)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3995,(R u1 Z44 1),(R u1 Z44 1)⟩,Z911,(R u101 Z1901 101),Z2783⟩,⟨⟨(R u71 Z330 71),Z4083,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u7 Z1148 7),Z2201,(R u121 Z2943 121)⟩,⟨⟨Z484,Z4157,Z484,Z484⟩,(R (R Z1340 u94 94) u122 122),(R u110 Z2377 110),Z3372⟩,⟨(R u71 Z736 71),(R u37 (R u1 Z1672 1) 37),Z2632,Z3924⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4013 u22 22),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z950,(R u37 (R u7 Z1974 7) 37),Z2804⟩,⟨⟨(R u71 Z365 71),Z4101,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1212,(R u60 Z2233 60),(R u121 Z3040 121)⟩,⟨Z525,(R u60 Z1404 60),Z2420,Z3501⟩,⟨(R u96 Z794 96),Z1735,(R u60 Z2655 60),Z3942⟩⟩,⟨⟨⟨Z179,Z4032,Z179,Z179⟩,Z1000,Z2059,Z2856⟩,⟨⟨Z436,Z4119,Z436,Z436⟩,(R u57 Z1239 57),Z2258,(R u121 Z3150 121)⟩,⟨Z573,(R (R Z1469 u31 31) u157 157),(R u57 Z2499 57),Z3668⟩,⟨(R u65 Z847 65),Z1788,Z2683,Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3982,(R u65 Z22 65),(R u65 Z22 65)⟩,Z897,(R u37 Z1875 37),(R u101 Z2746 101)⟩,⟨⟨(R Z296 u69 69),Z4055,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1075 u69 69),(R (R Z2141 u58 58) u170 170),(R u57 Z2926 57)⟩,⟨⟨Z469,Z4142,Z469,Z469⟩,(R (R Z1310 u58 58) u154 154),(R u110 Z2365 110),(R u64 (R u60 Z3281 60) 64)⟩,⟨(R (R Z675 u46 46) u142 142),(R u96 (R u95 Z1589 95) 96),Z2590,Z3906⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4000 u22 22),(R u65 Z64 65),(R u65 Z64 65)⟩,Z919,(R u110 (R u101 Z1933 101) 110),Z2790⟩,⟨⟨Z334,Z4087,Z334,Z334⟩,(R u71 Z1167 71),Z2219,(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z488,Z4163,Z488,Z488⟩,(R (R Z1363 u31 31) u155 155),(R u110 Z2381 110),Z3385⟩,⟨(R u71 Z749 71),(R u101 (R u65 Z1698 65) 101),Z2642,Z3928⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4018,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z966,(R u101 (R u71 Z2000 71) 101),Z2813⟩,⟨⟨(R u71 Z369 71),Z4106,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u96 Z1219 96),(R u60 Z2237 60),(R u57 Z3110 57)⟩,⟨Z538,(R u60 Z1414 60),Z2435,Z3546⟩,⟨(R u96 Z800 96),Z1751,Z2660,Z3947⟩⟩,⟨⟨⟨Z184,Z4037,Z184,Z184⟩,Z1011,(R u57 Z2067 57),(R Z2882 u184 184)⟩,⟨⟨Z444,Z4123,Z444,Z444⟩,(R u57 Z1248 57),Z2267,(R (R (R Z3183 u46 46) u58 58) u190 190)⟩,⟨Z594,(R Z1498 u94 94),(R u121 Z2523 121),Z3753⟩,⟨(R u65 Z856 65),Z1814,Z2692,Z3964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3987,(R u65 Z31 65),(R u65 Z31 65)⟩,Z903,(R u101 Z1889 101),Z2755⟩,⟨⟨(R u7 Z316 7),Z4059,(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z1124 u94 94),(R u110 Z2156 110),(R u121 Z2935 121)⟩,⟨⟨Z476,Z4147,Z476,Z476⟩,(R (R Z1314 u58 58) u154 154),(R u110 Z2369 110),Z3320⟩,⟨Z689,(R u95 Z1597 95),Z2594,Z3914⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4005 u22 22),(R u65 Z68 65),(R u65 Z68 65)⟩,Z926,(R u101 Z1937 101),Z2794⟩,⟨⟨(R u7 Z341 7),Z4091,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1174 71),Z2223,(R u57 Z3012 57)⟩,⟨Z497,(R u95 Z1372 95),Z2401,Z3412⟩,⟨Z765,Z1723,Z2646,Z3932⟩⟩,⟨⟨⟨Z156,Z4023,Z156,Z156⟩,Z976,Z2035,Z2834⟩,⟨⟨(R u1 Z389 1),Z4110,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u96 Z1223 96),Z2241,(R u121 Z3132 121)⟩,⟨Z546,(R u96 Z1426 96),(R u110 Z2465 110),Z3632⟩,⟨(R u96 Z804 96),Z1755,(R u60 Z2664 60),Z3951⟩⟩,⟨⟨⟨Z188,Z4041,Z188,Z188⟩,Z1019,(R u57 Z2080 57),Z2898⟩,⟨⟨Z451,Z4129,Z451,Z451⟩,(R u121 Z1268 121),Z2276,(R u95 Z3255 95)⟩,⟨Z598,Z1519,Z2541,Z3823⟩,⟨Z868,(R Z1842 u164 164),(R Z2699 u124 124),Z3969⟩⟩⟩,⟨⟨⟨⟨Z35,Z3991,Z35,Z35⟩,Z907,(R u101 Z1895 101),Z2770⟩,⟨⟨(R u71 Z321 71),Z4064,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1128 u94 94),(R Z2191 u171 171),(R u121 Z2939 121)⟩,⟨⟨Z480,Z4152,Z480,Z480⟩,(R (R Z1336 u94 94) u122 122),(R u110 Z2373 110),Z3327⟩,⟨Z705,(R u96 (R u95 Z1638 95) 96),(R Z2619 u179 179),Z3920⟩⟩,⟨⟨⟨Z88,(R Z4009 u22 22),Z88,Z88⟩,Z944,(R u101 Z1941 101),Z2798⟩,⟨⟨(R u71 Z361 71),Z4095,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1201,(R u60 Z2229 60),(R u121 Z3036 121)⟩,⟨Z512,Z1397,Z2411,Z3472⟩,⟨(R Z782 u32 32),Z1728,Z2650,Z3938⟩⟩,⟨⟨⟨Z160,Z4027,Z160,Z160⟩,(R Z994 u148 148),Z2054,Z2841⟩,⟨⟨(R u65 Z418 65),Z4115,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1227,Z2251,(R u121 Z3142 121)⟩,⟨(R Z569 u140 140),Z1434,Z2488,Z3651⟩,⟨(R u1 Z823 1),Z1763,Z2676,Z3955⟩⟩,⟨⟨⟨Z247,Z4045,Z247,Z247⟩,Z1023,(R u121 Z2102 121),(R Z2910 u128 128)⟩,⟨⟨Z455,Z4133,Z455,Z455⟩,(R u121 Z1276 121),(R u110 (R u101 Z2311 101) 110),(R u64 (R u60 Z3265 60) 64)⟩,⟨Z628,(R u96 (R u95 Z1580 95) 96),(R (R Z2562 u58 58) u178 178),Z3896⟩,⟨Z880,Z1864,(R u37 Z2710 37),Z3973⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3979,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z892,Z1869,(R u101 Z2736 101)⟩,⟨⟨Z290,Z4052,Z290,Z290⟩,Z1058,Z2132,(R u57 Z2923 57)⟩,⟨⟨Z460,Z4139,Z460,Z460⟩,Z1288,(R u110 Z2359 110),(R u64 (R u60 Z3275 60) 64)⟩,⟨(R Z651 u69 69),(R u96 (R u95 Z1585 95) 96),Z2586,(R Z3902 u22 22)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3997,(R u1 Z45 1),(R u1 Z45 1)⟩,Z913,(R u101 (R Z1904 u69 69) 101),Z2784⟩,⟨⟨(R u71 Z331 71),Z4084,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u71 Z1161 71),Z2205,(R u121 Z2944 121)⟩,⟨⟨Z485,Z4158,Z485,Z485⟩,Z1341,(R u110 Z2378 110),Z3375⟩,⟨(R u95 (R u71 Z739 71) 95),(R u37 (R u1 Z1677 1) 37),Z2633,Z3925⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4015 u22 22),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z952,(R u101 (R u71 Z1988 71) 101),Z2806⟩,⟨⟨(R u71 Z366 71),Z4102,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u96 Z1213 96),Z2234,(R u121 Z3041 121)⟩,⟨Z526,Z1408,Z2430,Z3521⟩,⟨Z795,Z1737,(R u60 Z2656 60),Z3943⟩⟩,⟨⟨⟨Z181,Z4033,Z181,Z181⟩,Z1001,Z2060,Z2858⟩,⟨⟨Z440,Z4120,Z440,Z440⟩,(R u57 Z1242 57),Z2260,Z3158⟩,⟨Z583,(R (R Z1470 u31 31) u157 157),(R u57 Z2503 57),Z3670⟩,⟨(R u65 Z849 65),Z1791,Z2685,(R Z3961 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3983,(R u65 Z23 65),(R u65 Z23 65)⟩,Z899,(R u37 Z1879 37),Z2748⟩,⟨⟨(R Z298 u69 69),Z4056,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1109,(R (R (R Z2143 u46 46) u58 58) u170 170),(R u57 Z2927 57)⟩,⟨⟨Z470,Z4143,Z470,Z470⟩,(R (R Z1311 u58 58) u154 154),(R u110 Z2366 110),Z3317⟩,⟨(R (R Z678 u46 46) u142 142),(R u95 Z1592 95),(R Z2591 u122 122),Z3907⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4001 u22 22),(R u65 Z65 65),(R u65 Z65 65)⟩,Z921,(R u101 Z1934 101),Z2791⟩,⟨⟨(R u7 Z335 7),Z4088,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u95 (R u71 Z1169 71) 95),Z2220,(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z491,Z4164,Z491,Z491⟩,(R (R Z1364 u31 31) u155 155),Z2382,Z3386⟩,⟨(R u95 (R u71 Z751 71) 95),(R u101 (R u65 Z1703 65) 101),Z2643,Z3929⟩⟩,⟨⟨⟨Z141,Z4020,Z141,Z141⟩,Z969,Z2011,Z2824⟩,⟨⟨(R u71 Z370 71),Z4107,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1220,Z2238,(R u57 Z3111 57)⟩,⟨Z540,(R u96 Z1421 96),(R (R Z2457 u46 46) u176 176),Z3547⟩,⟨(R u96 Z801 96),Z1752,(R u60 Z2661 60),Z3948⟩⟩,⟨⟨⟨Z185,Z4038,Z185,Z185⟩,Z1016,(R u57 Z2070 57),Z2886⟩,⟨⟨Z446,Z4124,Z446,Z446⟩,(R u57 Z1250 57),(R Z2273 u124 124),(R (R (R Z3206 u94 94) u122 122) u128 128)⟩,⟨Z595,Z1506,(R u121 Z2525 121),Z3756⟩,⟨Z859,Z1817,(R Z2695 u124 124),Z3966⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3988,(R u65 Z32 65),(R u65 Z32 65)⟩,Z904,(R u101 Z1890 101),Z2758⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4060,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1125,(R u110 Z2161 110),(R u121 Z2936 121)⟩,⟨⟨Z477,Z4148,Z477,Z477⟩,Z1317,(R u110 Z2370 110),Z3321⟩,⟨(R u110 Z691 110),(R u95 Z1598 95),(R Z2615 u179 179),Z3916⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4006 u22 22),(R u65 Z69 65),(R u65 Z69 65)⟩,Z932,(R u101 Z1938 101),Z2795⟩,⟨⟨(R u7 Z342 7),Z4092,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u95 (R u71 Z1175 71) 95),Z2225,(R u57 Z3013 57)⟩,⟨Z499,Z1391,Z2406,Z3427⟩,⟨Z769,Z1724,Z2647,Z3935⟩⟩,⟨⟨⟨Z157,Z4024,Z157,Z157⟩,Z981,Z2049,Z2836⟩,⟨⟨(R u1 Z398 1),Z4112,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1224,(R u60 Z2242 60),(R u121 Z3136 121)⟩,⟨Z547,Z1428,(R u110 Z2472 110),Z3641⟩,⟨Z806,Z1758,(R u60 Z2665 60),Z3952⟩⟩,⟨⟨⟨Z189,Z4042,Z189,Z189⟩,Z1020,(R u121 Z2093 121),(R Z2906 u128 128)⟩,⟨⟨Z452,Z4130,Z452,Z452⟩,(R u121 Z1270 121),(R u110 (R u101 Z2304 101) 110),(R u95 Z3256 95)⟩,⟨Z605,(R (R Z1521 u22 22) u32 32),Z2547,Z3854⟩,⟨Z873,(R Z1843 u164 164),Z2700,Z3970⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3992,(R u1 Z37 1),(R u1 Z37 1)⟩,Z908,(R u101 Z1896 101),(R Z2776 u22 22)⟩,⟨⟨(R u71 Z322 71),Z4079,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u7 Z1135 7),(R Z2193 u171 171),(R u121 Z2940 121)⟩,⟨⟨Z481,Z4153,Z481,Z481⟩,(R (R Z1337 u94 94) u122 122),(R u110 Z2374 110),Z3328⟩,⟨(R u7 Z714 7),(R (R u96 (R Z1658 u94 94) 96) u128 128),Z2621,Z3921⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4010 u22 22),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z945,(R u37 (R u7 Z1962 7) 37),Z2799⟩,⟨⟨(R u71 Z362 71),Z4096,(R u71 Z362 71),(R u71 Z362 71)⟩,(R (R Z1206 u22 22) u32 32),Z2230,(R u121 Z3037 121)⟩,⟨Z519,(R u60 Z1398 60),Z2414,Z3488⟩,⟨(R u96 Z787 96),Z1729,Z2651,Z3939⟩⟩,⟨⟨⟨Z161,Z4028,Z161,Z161⟩,(R Z995 u148 148),Z2055,Z2843⟩,⟨⟨(R u65 Z421 65),Z4116,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u96 Z1228 96),Z2253,(R u121 Z3143 121)⟩,⟨(R Z570 u140 140),(R u96 Z1437 96),(R u57 Z2490 57),Z3661⟩,⟨(R u65 Z840 65),Z1765,Z2677,Z3956⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u22 22),Z4046,(R (R Z270 u5 5) u22 22),(R (R Z270 u5 5) u22 22)⟩,(R (R Z1046 u5 5) u22 22),(R u121 Z2106 121),(R Z2911 u128 128)⟩,⟨⟨Z456,Z4134,Z456,Z456⟩,(R u121 Z1277 121),(R u101 Z2320 101),(R u64 Z3267 64)⟩,⟨Z631,(R u96 (R u95 Z1581 95) 96),(R (R Z2563 u58 58) u178 178),Z3897⟩,⟨Z884,Z1865,(R Z2722 u181 181),Z3974⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z3980 u22 22),(R u65 Z19 65),(R u65 Z19 65)⟩,Z894,Z1870,(R u101 Z2740 101)⟩,⟨⟨Z293,Z4053,Z293,Z293⟩,(R Z1072 u69 69),(R (R (R Z2138 u46 46) u58 58) u170 170),(R u57 Z2924 57)⟩,⟨⟨Z462,Z4140,Z462,Z462⟩,Z1305,(R u110 Z2361 110),(R u64 (R u60 Z3276 60) 64)⟩,⟨Z652,(R u96 (R u95 Z1586 95) 96),(R Z2588 u122 122),Z3904⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3998,(R u65 Z62 65),(R u65 Z62 65)⟩,Z914,(R u37 Z1911 37),Z2786⟩,⟨⟨(R u71 Z332 71),Z4085,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u95 (R u71 Z1163 71) 95),Z2217,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z486,Z4160,Z486,Z486⟩,Z1355,(R u110 Z2379 110),Z3382⟩,⟨(R u95 (R u71 Z745 71) 95),(R u37 (R u1 Z1678 1) 37),Z2636,Z3926⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4016 u22 22),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z958,(R u101 (R u71 Z1997 71) 101),Z2807⟩,⟨⟨(R u71 Z367 71),Z4103,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1215,(R u60 Z2235 60),Z3105⟩,⟨Z529,(R u60 Z1409 60),Z2432,Z3524⟩,⟨(R u96 Z796 96),Z1749,Z2657,Z3944⟩⟩,⟨⟨⟨Z182,Z4034,Z182,Z182⟩,Z1005,Z2061,Z2859⟩,⟨⟨Z441,Z4121,Z441,Z441⟩,(R u57 Z1244 57),Z2262,(R u64 Z3162 64)⟩,⟨Z585,(R (R Z1473 u31 31) u157 157),(R u121 Z2516 121),Z3689⟩,⟨(R u65 Z851 65),Z1799,Z2686,Z3962⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3985,(R u65 Z25 65),(R u65 Z25 65)⟩,Z901,(R u37 Z1880 37),Z2753⟩,⟨⟨(R u7 Z306 7),Z4057,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1121,(R u110 Z2150 110),(R u57 Z2928 57)⟩,⟨⟨Z472,Z4145,Z472,Z472⟩,(R (R Z1312 u58 58) u154 154),(R u110 Z2367 110),Z3318⟩,⟨(R u110 Z685 110),(R u95 Z1594 95),(R Z2592 u122 122),Z3908⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4003 u22 22),(R u65 Z66 65),(R u65 Z66 65)⟩,Z922,(R u101 Z1935 101),Z2792⟩,⟨⟨(R u7 Z339 7),Z4089,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u71 Z1171 71),Z2221,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z493,Z4167,Z493,Z493⟩,(R Z1365 u155 155),Z2383,Z3388⟩,⟨Z758,(R u101 (R u65 Z1704 65) 101),Z2644,Z3930⟩⟩,⟨⟨⟨Z153,Z4021,Z153,Z153⟩,Z970,Z2029,Z2830⟩,⟨⟨Z386,Z4108,Z386,Z386⟩,Z1221,(R u60 Z2239 60),(R u57 Z3112 57)⟩,⟨Z541,Z1422,(R u110 Z2462 110),Z3601⟩,⟨Z802,Z1753,(R u60 Z2662 60),Z3949⟩⟩,⟨⟨⟨Z186,Z4039,Z186,Z186⟩,Z1017,(R u57 Z2074 57),Z2888⟩,⟨⟨Z447,Z4125,Z447,Z447⟩,(R u57 Z1251 57),(R Z2274 u124 124),Z3211⟩,⟨Z596,Z1507,(R u121 Z2529 121),Z3816⟩,⟨Z864,Z1818,(R Z2697 u124 124),Z3967⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3989,(R u65 Z33 65),(R u65 Z33 65)⟩,Z905,(R u101 Z1891 101),Z2764⟩,⟨⟨(R u71 Z319 71),Z4061,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1126 u94 94),(R Z2167 u122 122),(R u121 Z2937 121)⟩,⟨⟨Z478,Z4149,Z478,Z478⟩,Z1322,(R u110 Z2371 110),Z3322⟩,⟨(R u110 Z696 110),(R u95 Z1605 95),(R Z2616 u179 179),Z3917⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4007 u22 22),(R u65 Z70 65),(R u65 Z70 65)⟩,Z935,(R u110 (R u101 Z1939 101) 110),Z2796⟩,⟨⟨(R u7 Z343 7),Z4093,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1182,(R u60 Z2226 60),(R u57 Z3014 57)⟩,⟨Z503,Z1394,Z2408,Z3445⟩,⟨Z771,Z1726,Z2648,Z3936⟩⟩,⟨⟨⟨Z158,Z4025,Z158,Z158⟩,Z982,Z2051,Z2837⟩,⟨⟨(R Z410 u137 137),Z4113,(R Z410 u137 137),(R Z410 u137 137)⟩,(R u96 Z1225 96),(R u60 Z2243 60),(R u121 Z3137 121)⟩,⟨Z548,(R u96 Z1431 96),(R u110 Z2476 110),Z3644⟩,⟨Z811,Z1760,(R u60 Z2667 60),Z3953⟩⟩,⟨⟨⟨Z190,Z4043,Z190,Z190⟩,Z1021,(R u121 Z2096 121),(R Z2907 u128 128)⟩,⟨⟨Z453,Z4131,Z453,Z453⟩,(R u121 Z1271 121),(R u110 (R u101 Z2307 101) 110),(R u95 Z3257 95)⟩,⟨Z609,(R (R Z1522 u22 22) u32 32),Z2551,Z3866⟩,⟨Z878,(R Z1844 u164 164),(R u37 Z2703 37),Z3971⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3993,(R u1 Z38 1),(R u1 Z38 1)⟩,Z909,(R u101 Z1898 101),Z2780⟩,⟨⟨(R u71 Z327 71),Z4080,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u7 Z1139 7),(R Z2194 u171 171),(R u121 Z2941 121)⟩,⟨⟨Z482,Z4154,Z482,Z482⟩,(R Z1338 u122 122),(R u110 Z2375 110),Z3352⟩,⟨(R u7 Z716 7),Z1659,Z2624,Z3922⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4011 u22 22),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z947,(R u37 (R u7 Z1971 7) 37),Z2800⟩,⟨⟨(R u71 Z363 71),Z4099,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1209,(R u60 Z2231 60),(R u121 Z3038 121)⟩,⟨Z522,Z1402,Z2415,Z3495⟩,⟨(R u96 Z790 96),Z1732,(R u60 Z2652 60),Z3940⟩⟩,⟨⟨⟨Z162,Z4029,Z162,Z162⟩,(R Z996 u148 148),Z2056,Z2850⟩,⟨⟨(R u65 Z422 65),Z4117,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1231,Z2254,(R u121 Z3144 121)⟩,⟨(R Z571 u140 140),(R Z1444 u124 124),(R u57 Z2493 57),Z3663⟩,⟨(R u65 Z843 65),Z1773,Z2679,Z3958⟩⟩,⟨⟨⟨Z285,Z4048,Z285,Z285⟩,Z1051,(R u121 Z2109 121),(R u57 Z2920 57)⟩,⟨⟨Z457,Z4135,Z457,Z457⟩,(R u121 Z1279 121),(R u101 Z2322 101),(R u64 (R u60 Z3269 60) 64)⟩,⟨Z635,(R u96 (R u95 Z1582 95) 96),(R (R Z2565 u58 58) u178 178),Z3898⟩,⟨(R Z885 u22 22),Z1866,(R u101 Z2729 101),Z3975⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3981,(R u65 Z21 65),(R u65 Z21 65)⟩,Z895,(R u37 Z1873 37),(R u101 Z2742 101)⟩,⟨⟨(R Z295 u69 69),Z4054,(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z1073 u69 69),(R (R (R Z2140 u46 46) u58 58) u170 170),(R u57 Z2925 57)⟩,⟨⟨Z467,Z4141,Z467,Z467⟩,(R Z1309 u154 154),(R u110 Z2362 110),(R u64 Z3278 64)⟩,⟨Z664,(R u96 (R u95 Z1588 95) 96),(R Z2589 u122 122),Z3905⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3999 u22 22),(R u65 Z63 65),(R u65 Z63 65)⟩,Z917,(R u101 Z1932 101),Z2788⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4086,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1165 71),Z2218,Z2999⟩,⟨⟨Z487,Z4161,Z487,Z487⟩,(R (R Z1362 u31 31) u155 155),(R u110 Z2380 110),Z3384⟩,⟨(R u95 (R u71 Z748 71) 95),(R u101 (R u65 Z1692 65) 101),Z2641,Z3927⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4017,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z964,(R u101 (R u71 Z1999 71) 101),Z2811⟩,⟨⟨(R u71 Z368 71),Z4105,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u96 Z1217 96),Z2236,(R u57 Z3106 57)⟩,⟨Z535,(R u60 Z1410 60),Z2434,Z3545⟩,⟨(R u96 Z798 96),Z1750,(R u60 Z2658 60),Z3946⟩⟩,⟨⟨⟨Z183,Z4036,Z183,Z183⟩,Z1010,Z2064,Z2863⟩,⟨⟨Z443,Z4122,Z443,Z443⟩,(R u57 Z1245 57),Z2264,(R u64 Z3173 64)⟩,⟨Z593,(R u95 Z1487 95),(R u121 Z2519 121),Z3752⟩,⟨(R u65 Z854 65),Z1813,Z2689,Z3963⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3986,(R u65 Z26 65),(R u65 Z26 65)⟩,Z902,(R u37 (R Z1888 u5 5) 37),Z2754⟩,⟨⟨(R u7 Z315 7),Z4058,(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z1123 u94 94),Z2152,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨Z473,Z4146,Z473,Z473⟩,(R (R Z1313 u58 58) u154 154),(R u110 Z2368 110),Z3319⟩,⟨(R u110 Z687 110),(R u95 Z1595 95),(R Z2593 u122 122),Z3913⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4004 u22 22),(R u65 Z67 65),(R u65 Z67 65)⟩,Z924,(R u110 (R u101 Z1936 101) 110),Z2793⟩,⟨⟨(R u7 Z340 7),Z4090,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u95 (R u71 Z1172 71) 95),Z2222,(R u60 (R u57 Z3003 57) 60)⟩,⟨Z496,(R (R Z1366 u31 31) u155 155),Z2394,Z3390⟩,⟨Z759,Z1712,Z2645,Z3931⟩⟩,⟨⟨⟨Z155,Z4022,Z155,Z155⟩,Z973,Z2030,Z2833⟩,⟨⟨Z387,Z4109,Z387,Z387⟩,(R u96 Z1222 96),(R u60 Z2240 60),(R u57 Z3118 57)⟩,⟨Z545,(R u96 Z1425 96),(R u110 Z2463 110),Z3613⟩,⟨(R u96 Z803 96),Z1754,Z2663,Z3950⟩⟩,⟨⟨⟨Z187,Z4040,Z187,Z187⟩,Z1018,(R u57 Z2076 57),Z2889⟩,⟨⟨Z450,Z4128,Z450,Z450⟩,(R u121 Z1265 121),(R Z2275 u124 124),(R (R Z3237 u31 31) u191 191)⟩,⟨Z597,Z1510,Z2537,Z3821⟩,⟨Z866,(R Z1839 u164 164),(R Z2698 u124 124),Z3968⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3990,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z906,(R u101 Z1892 101),Z2765⟩,⟨⟨(R u71 Z320 71),Z4063,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1127 u94 94),Z2170,(R u121 Z2938 121)⟩,⟨⟨Z479,Z4151,Z479,Z479⟩,Z1328,(R u110 Z2372 110),Z3325⟩,⟨(R Z699 u94 94),(R u96 (R u95 Z1637 95) 96),(R Z2618 u179 179),Z3919⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4008 u22 22),(R u65 Z71 65),(R u65 Z71 65)⟩,Z940,(R u110 (R u101 Z1940 101) 110),Z2797⟩,⟨⟨(R u7 Z344 7),Z4094,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1189,Z2227,(R u57 Z3015 57)⟩,⟨Z509,Z1396,Z2409,Z3469⟩,⟨Z776,Z1727,(R u60 Z2649 60),Z3937⟩⟩,⟨⟨⟨Z159,Z4026,Z159,Z159⟩,(R Z992 u148 148),Z2053,Z2839⟩,⟨⟨(R u65 Z415 65),Z4114,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u96 Z1226 96),Z2250,(R u121 Z3138 121)⟩,⟨Z555,(R u96 Z1432 96),(R Z2486 u128 128),Z3645⟩,⟨(R u1 Z814 1),Z1761,Z2674,Z3954⟩⟩,⟨⟨⟨Z191,Z4044,Z191,Z191⟩,Z1022,(R u121 Z2100 121),(R Z2909 u128 128)⟩,⟨⟨Z454,Z4132,Z454,Z454⟩,(R u121 Z1274 121),(R u110 (R u101 Z2310 101) 110),(R Z3258 u128 128)⟩,⟨(R Z621 u5 5),(R (R Z1524 u22 22) u32 32),Z2560,Z3868⟩,⟨Z879,Z1845,(R u37 Z2706 37),Z3972⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3994,(R u1 Z43 1),(R u1 Z43 1)⟩,Z910,(R u101 Z1899 101),Z2781⟩,⟨⟨(R u71 Z328 71),Z4081,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u7 Z1141 7),(R Z2195 u171 171),(R u121 Z2942 121)⟩,⟨⟨Z483,Z4156,Z483,Z483⟩,(R (R Z1339 u94 94) u122 122),(R u110 Z2376 110),Z3353⟩,⟨(R u7 Z723 7),(R u37 (R u1 Z1666 1) 37),Z2630,Z3923⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4012 u22 22),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z948,(R u37 (R u7 Z1973 7) 37),Z2802⟩,⟨⟨(R u71 Z364 71),Z4100,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u96 Z1210 96),Z2232,(R u121 Z3039 121)⟩,⟨Z523,(R u60 Z1403 60),Z2418,Z3500⟩,⟨Z791,Z1734,Z2654,(R Z3941 u22 22)⟩⟩,⟨⟨⟨Z164,Z4030,Z164,Z164⟩,Z997,Z2057,Z2855⟩,⟨⟨(R u65 Z430 65),Z4118,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1235,Z2256,(R u121 Z3149 121)⟩,⟨(R Z572 u140 140),Z1447,(R u57 Z2497 57),Z3665⟩,⟨(R u65 Z845 65),Z1787,Z2680,Z3959⟩⟩,⟨⟨⟨Z287,Z4049,Z287,Z287⟩,Z1054,Z2117,(R u57 Z2921 57)⟩,⟨⟨Z458,Z4136,Z458,Z458⟩,(R u121 Z1280 121),(R u110 Z2356 110),(R u64 (R u60 Z3270 60) 64)⟩,⟨Z644,(R u96 (R u95 Z1583 95) 96),(R (R Z2567 u58 58) u178 178),Z3900⟩,⟨(R Z887 u22 22),Z1867,(R u101 Z2732 101),Z3976⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2446918 ok2446918)
