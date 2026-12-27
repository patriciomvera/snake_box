import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s1723844 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 1053937981860438178) (lf 15101272217) (lf 12483354682)) (node (lf 927837191354318982) (lf 106115288703145) (lf 13208364209916567142438) (lf 98967589650476)) (node (lf 7969822190145161576596) (lf 4228341807) (lf 16980345020) (lf 125357748158536)) (node (lf 11476983971) (lf 1794243) (lf 3506487) (lf 11476983971))) (node (node (lf 11074183301) (lf 11879702699) (lf 123709890928845) (lf 1106046)) (node (lf 15944596496403) (lf 1548349) (lf 7315742763) (lf 109963242962996)) (node (lf 85837127663781805736280076) (lf 11806492703664571285536) (lf 3227907) (lf 14227914836)) (node (lf 125906229436579) (lf 663631) (lf 3539273) (lf 125906229436579))) (node (node (lf 40134926082057) (lf 35737416572945) (lf 1826911) (lf 10201579544)) (node (lf 117108525703317) (lf 68723570810909) (lf 15906480301) (lf 123157785346106)) (node (lf 12819095703) (lf 125908377182341) (lf 3326223) (lf 12819095703)) (node (lf 3154452519) (lf 1744981) (lf 3490145) (lf 3154452519))) (node (node (lf 112711552966797) (lf 1482805) (lf 1013431976714764496) (lf 10470015004)) (node (lf 253975) (lf 139101174472861) (lf 129757943038128) (lf 13422362691)) (node (lf 106113677910173) (lf 119311039013001) (lf 3424553) (lf 106113677910173)) (node (lf 101716705222821) (lf 6510288981) (lf 3359103) (lf 101716705222821)))) (node (node (node (lf 1597573) (lf 59926672416781) (lf 14832853147) (lf 13422362631)) (node (lf 10805715085) (lf 12416622745) (lf 57731273269289) (lf 13087637548)) (node (lf 1269787) (lf 8523341855) (lf 70927023726655) (lf 14227767375)) (node (lf 29139809902627) (lf 5436448837) (lf 3522875) (lf 29139809902627))) (node (node (lf 188423) (lf 11745452199) (lf 123709890863261) (lf 98966247473176)) (node (lf 46731190542357) (lf 68723839311931) (lf 130857723322538) (lf 123157382692916)) (node (lf 121506840682645) (lf 869298094524989600) (lf 3449251) (lf 15033221216)) (node (lf 125906229469349) (lf 1712335) (lf 3211601) (lf 125906229469349))) (node (node (lf 110512261111941) (lf 11879702697) (lf 69825498701855) (lf 102265050841116)) (node (lf 99516339626117) (lf 106115557187741) (lf 9298226494919463764140) (lf 12483280954)) (node (lf 35736342749213) (lf 6912811079) (lf 3473689) (lf 35736342749213)) (node (lf 1384489) (lf 119311307415701) (lf 3424615) (lf 1384489))) (node (node (lf 647199) (lf 101716973625493) (lf 1876069) (lf 105564391079976)) (node (lf 1253401) (lf 139100905906333) (lf 827477) (lf 15033983072)) (node (lf 106113677893777) (lf 8560262142083443769480) (lf 3244331) (lf 106113677893777)) (node (lf 8560118009301034123428) (lf 6510288921) (lf 3473791) (lf 8560118009301034123428)))) (node (node (node (lf 1597587) (lf 103915728511141) (lf 53332555767837) (lf 14228185172)) (node (lf 11879587985) (lf 864792845361676440) (lf 15638241449) (lf 123156845821996)) (node (lf 102815008792731) (lf 105015844126878) (lf 1720445434923302974) (lf 15302516836)) (node (lf 29139809902597) (lf 14832771277) (lf 3440961) (lf 29139809902597))) (node (node (lf 1630343) (lf 16040452263) (lf 139103053717661) (lf 109961363914776)) (node (lf 29139004465157) (lf 35738221977645) (lf 139104127639781) (lf 12080627764)) (node (lf 2214846491) (lf 1613893) (lf 3383707) (lf 138553766936676)) (node (lf 125906229436549) (lf 1712209) (lf 3424599) (lf 125906229436549))) (node (node (lf 6198790635083801870468) (lf 106114751766673) (lf 106389051217826615441096736) (lf 109961632350236)) (node (lf 6641530511650192507012) (lf 139100906021045) (lf 131407344681134) (lf 12885549120)) (node (lf 35736342732817) (lf 99135754527527676485877828) (lf 3244315) (lf 35736342732817)) (node (lf 10920688686960707141640) (lf 118761551593620) (lf 3285391) (lf 10920688686960707141640))) (node (node (lf 1302673) (lf 101167217803412) (lf 130307497435301) (lf 11274936360)) (node (lf 10330573015638421454856) (lf 4362592315) (lf 1908921) (lf 16912449603)) (node (lf 123708011454617) (lf 876635) (lf 3391797) (lf 123708011454617)) (node (lf 32438747504683) (lf 53332287234073) (lf 10469212167) (lf 32438747504683)))) (node (node (node (lf 4630618117) (lf 8707709976289488486540) (lf 123709890977949) (lf 1106022)) (node (lf 10134659219) (lf 104466222637210) (lf 1908937) (lf 11543756844)) (node (lf 981871590655615122) (lf 11806492703664705601584) (lf 70927023841345) (lf 1032271)) (node (lf 99517145063587) (lf 13758931085) (lf 3227973) (lf 99517145063587))) (node (node (lf 40134925950981) (lf 35737416622121) (lf 9298167940976811344028) (lf 123155503644696)) (node (lf 99516339626131) (lf 68723839311917) (lf 15906676941) (lf 109963645616186)) (node (lf 10805829783) (lf 125907840344261) (lf 3211535) (lf 16912466044)) (node (lf 8412526037914533249156) (lf 15101206729) (lf 3318163) (lf 8412526037914533249156))) (node (node (lf 24740957888517) (lf 12953460905) (lf 123710025212065) (lf 123155772080156)) (node (lf 2080579607) (lf 106115557138605) (lf 130857723298000) (lf 125357211287616)) (node (lf 53330676293657) (lf 99135754527527676485861384) (lf 3490077) (lf 53330676293657)) (node (lf 10920940892388331913224) (lf 188022797303830) (lf 3187075) (lf 10920940892388331913224))) (node (node (lf 1433735) (lf 20804255766) (lf 129757741613220) (lf 125355600674856)) (node (lf 101715094446217) (lf 4362592287) (lf 14020102025498287898684) (lf 13422420040)) (node (lf 8265006124671624741008) (lf 1794253) (lf 3359031) (lf 8265006124671624741008)) (node (lf 10994736881380318601250) (lf 14564368585) (lf 11543830572) (lf 10994736881380318601250))))) (node (node (node (node (lf 1106053) (lf 1053944579064430763) (lf 14564270233) (lf 12885426183)) (node (lf 2214731785) (lf 12953526453) (lf 1908841) (lf 102266124582956)) (node (lf 7969822186296669536392) (lf 8523341883) (lf 139104060407996) (lf 13422608456)) (node (lf 93469629776035) (lf 1925315) (lf 3522871) (lf 93469629776035))) (node (node (lf 13221666949) (lf 11879702695) (lf 139103322218709) (lf 85772107743256)) (node (lf 29138736029715) (lf 35738222026805) (lf 16040960235) (lf 12080242740)) (node (lf 85837127663781805736230924) (lf 869299194305118384) (lf 3252619) (lf 138552693194836)) (node (lf 99517413531813) (lf 647239) (lf 3195211) (lf 99517413531813))) (node (node (lf 79791760605864921497911300) (lf 106114751783085) (lf 6510338139) (lf 92369446043676)) (node (lf 99516071190661) (lf 68723570745373) (lf 139104127590605) (lf 125356808634426)) (node (lf 14966579351) (lf 7822338331541218279556) (lf 3375385) (lf 14966579351)) (node (lf 6912548903) (lf 12544200349672429617172) (lf 3514795) (lf 6912548903))) (node (node (lf 918820095555379332) (lf 1387141674136010772) (lf 1013431976714764448) (lf 94569274638376)) (node (lf 87421443301523) (lf 103915996946589) (lf 1024101) (lf 13423370312)) (node (lf 106113677910169) (lf 8560262142083443769540) (lf 3457321) (lf 106113677910169)) (node (lf 101716168319113) (lf 5973385289) (lf 3383707) (lf 101716168319113)))) (node (node (node (lf 1204359) (lf 90671650296583557193433100) (lf 1810525) (lf 13422878792)) (node (lf 10805715081) (lf 12953526441) (lf 57731139051561) (lf 109962706092076)) (node (lf 32437673631771) (lf 106115691405487) (lf 70927023595583) (lf 14228774996)) (node (lf 29140078370853) (lf 6241787981) (lf 3350935) (lf 29140078370853))) (node (node (lf 1122439) (lf 12819226795) (lf 139103322218653) (lf 102264782405656)) (node (lf 29138736029701) (lf 33539064504349) (lf 15906726117) (lf 125356405981236)) (node (lf 8117288054694580748428) (lf 565315) (lf 3482023) (lf 138553498501216)) (node (lf 125905424130181) (lf 1695943) (lf 3342673) (lf 125905424130181))) (node (node (lf 92919001391241) (lf 12953460911) (lf 122610177917086) (lf 105563585773596)) (node (lf 117108525670533) (lf 139101174472891) (lf 1957999) (lf 12885450816)) (node (lf 53330676293663) (lf 113263053914246) (lf 3490073) (lf 53330676293663)) (node (lf 26940786663461) (lf 121510330671253) (lf 3457383) (lf 26940786663461))) (node (node (lf 647215) (lf 103915996881045) (lf 130307766132933) (lf 11274838056)) (node (lf 18143619751945) (lf 7084401006900703232156) (lf 827445) (lf 15301640259)) (node (lf 123708011454621) (lf 647245) (lf 3309867) (lf 123708011454621)) (node (lf 8560118005452542083208) (lf 5973286937) (lf 3506559) (lf 8560118005452542083208)))) (node (node (node (lf 1597603) (lf 130303739076749) (lf 68725987057693) (lf 15033491552)) (node (lf 14027071633) (lf 1414164371881812010) (lf 15638241481) (lf 125355869110316)) (node (lf 102814874558611) (lf 1581121) (lf 14093889002892771967038) (lf 1695846)) (node (lf 55528894308389) (lf 15906513101) (lf 3506497) (lf 55528894308389))) (node (node (lf 1122313) (lf 16040583343) (lf 139103053652125) (lf 10201194520)) (node (lf 46732801187861) (lf 35738221977629) (lf 130307900350637) (lf 105565599039546)) (node (lf 4228112411) (lf 55531042054213) (lf 3326217) (lf 15301853284)) (node (lf 6641602578041397330052) (lf 53331750363153) (lf 3473751) (lf 6641602578041397330052))) (node (node (lf 7379382255801213173892) (lf 12953460909) (lf 106390194929471084095537184) (lf 10469629980)) (node (lf 7822122132367603810436) (lf 103916399599773) (lf 16040960209) (lf 13893107776)) (node (lf 53330676293661) (lf 99135754491495030974873608) (lf 3277083) (lf 53330676293661)) (node (lf 10920940892388331929636) (lf 120960574849172) (lf 3482023) (lf 10920940892388331929636))) (node (node (lf 1433745) (lf 103366241058964) (lf 129757943210180) (lf 13892911144)) (node (lf 10330573015638421438472) (lf 35738356244527) (lf 1777849) (lf 16913031292)) (node (lf 123708011454609) (lf 12175328519692063703106) (lf 3473717) (lf 123708011454609)) (node (lf 32438613270563) (lf 123709622493385) (lf 10470088732) (lf 32438613270563)))) (node (node (node (lf 10000343173) (lf 8707709974640019669132) (lf 139103053766869) (lf 16912449543)) (node (lf 10403094675) (lf 855787295844155546) (lf 1908905) (lf 102266661453876)) (node (lf 1286173) (lf 11806492703664705601568) (lf 70927023611969) (lf 1695870)) (node (lf 125905424130211) (lf 15906611405) (lf 3375433) (lf 125905424130211))) (node (node (lf 22541666230281) (lf 35737416605737) (lf 9298167940976811278492) (lf 125354526933016)) (node (lf 117108525670547) (lf 68723839311901) (lf 15906676909) (lf 12482895930)) (node (lf 12819112095) (lf 125908377215173) (lf 3244303) (lf 12819112095)) (node (lf 8412526040113757855876) (lf 14027399313) (lf 3375457) (lf 8412526040113757855876))) (node (node (lf 9887797121270329483268) (lf 11879653521) (lf 123709890961569) (lf 125354795368476)) (node (lf 2080579607) (lf 106115557138589) (lf 130857723297968) (lf 12885737536)) (node (lf 53330676293649) (lf 119311039013061) (lf 3522845) (lf 53330676293649)) (node (lf 97318121824421) (lf 188022394503190) (lf 3219847) (lf 97318121824421))) (node (node (lf 1433759) (lf 20804059158) (lf 1062977070777794724) (lf 11275124776)) (node (lf 101715631349897) (lf 8523358271) (lf 139104127525053) (lf 13893173320)) (node (lf 1335331) (lf 1925325) (lf 3408183) (lf 1335331)) (node (lf 102815948431523) (lf 14564368537) (lf 12080021511) (lf 102815948431523))))) (node (node (node (node (lf 1204357) (lf 1417261) (lf 1008925627771322520) (lf 12886007872)) (node (lf 5435957257) (lf 101716973658265) (lf 57731273498697) (lf 105564659515436)) (node (lf 7969822190145161576584) (lf 69823216705567) (lf 139104060407996) (lf 138551887888456)) (node (lf 1351717) (lf 1925339) (lf 3359035) (lf 1351717))) (node (node (lf 13221798021) (lf 12819243183) (lf 123709890928797) (lf 92369177608216)) (node (lf 15944596496389) (lf 35738222026797) (lf 15906726059) (lf 13893009460)) (node (lf 121506572230805) (lf 869299194305118368) (lf 3350935) (lf 14228111444)) (node (lf 125905692598437) (lf 778319) (lf 3342667) (lf 125905692598437))) (node (node (lf 92918464454789) (lf 11879702701) (lf 69825498701915) (lf 94568469331996)) (node (lf 117108257235077) (lf 106115557187765) (lf 139104127590573) (lf 12483084346)) (node (lf 14966841503) (lf 8412634141899923931268) (lf 3408153) (lf 14966841503)) (node (lf 6912532515) (lf 121510599237829) (lf 3539297) (lf 6912532515))) (node (node (lf 918828891648401540) (lf 103916265447589) (lf 1013431976446263456) (lf 98967321215016)) (node (lf 86871620378758) (lf 139100905971885) (lf 1024085) (lf 14227767363)) (node (lf 123708011454623) (lf 7969930299079227113608) (lf 3522857) (lf 123708011454623)) (node (lf 101716705222793) (lf 5973385241) (lf 3408255) (lf 101716705222793)))) (node (node (node (lf 1335431) (lf 90673421238059478307602444) (lf 53332555817045) (lf 1695879)) (node (lf 11879456905) (lf 12953526425) (lf 1908965) (lf 13892943916)) (node (lf 32437539397651) (lf 106115691405471) (lf 1720445434923434078) (lf 15034081376)) (node (lf 24741763391493) (lf 5167947789) (lf 3375425) (lf 24741763391493))) (node (node (lf 1237127) (lf 16040452267) (lf 139103053717709) (lf 105563317338136)) (node (lf 46730922074117) (lf 68723570860085) (lf 16980484331) (lf 12080431156)) (node (lf 8117414157133615939732) (lf 1614019) (lf 3514795) (lf 15033417824)) (node (lf 99517413499013) (lf 1827023) (lf 3391829) (lf 99517413499013))) (node (node (lf 110511187435657) (lf 106114751766697) (lf 1843297) (lf 10469531676)) (node (lf 117110136348821) (lf 103916399665325) (lf 69826438324327) (lf 13087801408)) (node (lf 35736342732825) (lf 1646665) (lf 3522841) (lf 35736342732825)) (node (lf 57727112241189) (lf 120960776315076) (lf 3506535) (lf 57727112241189))) (node (node (lf 9961593105864873607174) (lf 103366442524836) (lf 130307766132901) (lf 13087604776)) (node (lf 10330573015638421454868) (lf 9298023808194401632412) (lf 696373) (lf 15302418532)) (node (lf 106113677861009) (lf 745551) (lf 3457325) (lf 106113677861009)) (node (lf 8560118009301034123400) (lf 53332287332377) (lf 3539327) (lf 8560118009301034123400)))) (node (node (node (lf 873787397950718084) (lf 6936768500368374268044) (lf 123709890978005) (lf 15301640199)) (node (lf 14027202705) (lf 1414164371881811994) (lf 15638241449) (lf 11543560236)) (node (lf 120409073885339) (lf 70922862469153) (lf 1720444884026638398) (lf 16912449615)) (node (lf 55528088969221) (lf 14832738501) (lf 3522881) (lf 55528088969221))) (node (node (lf 22541666164741) (lf 1450033) (lf 9298167940976811344076) (lf 13892780056)) (node (lf 99516071190675) (lf 68723839311925) (lf 139104127639725) (lf 12482797626)) (node (lf 4228112407) (lf 97926681079912863791333380) (lf 3195149) (lf 16912449638)) (node (lf 8412526040113757855906) (lf 12396576851988690042896) (lf 3490135) (lf 8412526040113757855906))) (node (node (lf 7379454313395251101828) (lf 11879686289) (lf 106390194929471083827036192) (lf 13892812828)) (node (lf 1237015) (lf 139100906021037) (lf 15906709681) (lf 116561118134336)) (node (lf 35736342700049) (lf 99135754527523827993837576) (lf 3391773) (lf 35736342700049)) (node (lf 10920940888539839889416) (lf 990910679573102740) (lf 3252619) (lf 10920940888539839889416))) (node (node (lf 1695889) (lf 846777897163456660) (lf 129757943210148) (lf 116559507521576)) (node (lf 88520954912905) (lf 69823350956091) (lf 15571026104) (lf 1032259)) (node (lf 7084274890716363292816) (lf 1695949) (lf 3506485) (lf 7084274890716363292816)) (node (lf 58827831877675) (lf 15101272277) (lf 11274616839) (lf 58827831877675)))) (node (node (node (lf 11074084997) (lf 4228259887) (lf 121510733455517) (lf 16912539772)) (node (lf 84672462880915) (lf 103366643761306) (lf 15638012073) (lf 105565196386356)) (node (lf 18143888236565) (lf 96718788228421268288176160) (lf 70926889394241) (lf 123159530176596)) (node (lf 99517413499043) (lf 14832738445) (lf 3457353) (lf 99517413499043))) (node (node (lf 40133852274697) (lf 26941055115281) (lf 9298154428528259072156) (lf 10201382936)) (node (lf 117110136283283) (lf 33538661785629) (lf 16980484301) (lf 13893058618)) (node (lf 14966595743) (lf 117111478853765) (lf 3260687) (lf 14966595743)) (node (lf 1368103) (lf 15101206673) (lf 3408225) (lf 1368103))) (node (node (lf 95118293082253) (lf 12953460881) (lf 123709890896033) (lf 10469818396)) (node (lf 204823) (lf 139101174472885) (lf 130857723101360) (lf 138551351017536)) (node (lf 87045020344130017658339344) (lf 114912455598217) (lf 3178785) (lf 87045020344130017658339344)) (node (lf 101716705222823) (lf 1540282755513368598) (lf 3391869) (lf 101716705222823))) (node (node (lf 1695903) (lf 170428463366166) (lf 1612349146718330950) (lf 138549740404776)) (node (lf 119307817394313) (lf 69823350956079) (lf 16980476124) (lf 116561655005256)) (node (lf 11208532131) (lf 1794255) (lf 3424567) (lf 11208532131)) (node (lf 129205167038635) (lf 15101272265) (lf 12080701492) (lf 129205167038635))))) (node (node (node (node (lf 1335429) (lf 33538393350181) (lf 14967087323) (lf 1597575)) (node (lf 9731940489) (lf 12416622761) (lf 57731273498665) (lf 11543273516)) (node (lf 7969822190145161560200) (lf 8523341871) (lf 70927023726687) (lf 13422805064)) (node (lf 24741763391523) (lf 1053962173398220994) (lf 3391803) (lf 24741763391523))) (node (node (lf 73735) (lf 16040468655) (lf 139103322218701) (lf 94568200896536)) (node (lf 29139004497941) (lf 35738222026781) (lf 16040943787) (lf 116560312827956)) (node (lf 103914654638229) (lf 869299194036617376) (lf 3416479) (lf 125359358771296)) (node (lf 99517145063557) (lf 909391) (lf 3178833) (lf 99517145063557))) (node (node (lf 92919001325701) (lf 106114751783081) (lf 8523620447) (lf 98966515908636)) (node (lf 117110136316053) (lf 106115557187757) (lf 139104127393965) (lf 138550948364346)) (node (lf 1318945) (lf 8412670172895966150788) (lf 3424537) (lf 1318945)) (node (lf 95668720124038) (lf 121510599237781) (lf 3359079) (lf 95668720124038))) (node (node (lf 647185) (lf 103916265447573) (lf 1013430876934635680) (lf 102265856147496)) (node (lf 86871553228934) (lf 139100905971869) (lf 1024053) (lf 14228676692)) (node (lf 106113677893785) (lf 8560262138234951729288) (lf 3195179) (lf 106113677893785)) (node (lf 6789194545579406164104) (lf 6510288969) (lf 3441023) (lf 6789194545579406164104)))) (node (node (node (lf 1335443) (lf 97318390292645) (lf 53332555816989) (lf 14227767303)) (node (lf 14026940553) (lf 12416524441) (lf 15638241481) (lf 116559775957036)) (node (lf 10404368998033204142098) (lf 105565935485086) (lf 1720445434923434046) (lf 15301640271)) (node (lf 55528357437477) (lf 14027432133) (lf 3408193) (lf 55528357437477))) (node (node (lf 1368199) (lf 12819226791) (lf 121510330736797) (lf 13087473688)) (node (lf 46732801155093) (lf 33539064438813) (lf 15906726061) (lf 138550545711156)) (node (lf 8117414155484147122316) (lf 1630403) (lf 3547567) (lf 15301656676)) (node (lf 125906229502117) (lf 1958095) (lf 3359063) (lf 125906229502117))) (node (node (lf 110512261177481) (lf 11879686313) (lf 106390194929471084095537232) (lf 13087506460)) (node (lf 117110136283269) (lf 103916399665309) (lf 69826438324271) (lf 109964048269376)) (node (lf 53328528777241) (lf 44535120437257) (lf 3195163) (lf 53328528777241)) (node (lf 26940786663433) (lf 120960776315028) (lf 3539303) (lf 26940786663433))) (node (node (lf 1187975) (lf 103366442524820) (lf 128108474179749) (lf 109962437656616)) (node (lf 10330573011789929414664) (lf 1564735) (lf 1908953) (lf 1597542)) (node (lf 123705863905425) (lf 876623) (lf 3375413) (lf 123705863905425)) (node (lf 8560118009301034107016) (lf 48933972287513) (lf 10201653272) (lf 8560118009301034107016)))) (node (node (node (lf 1089541) (lf 8707709976289488486564) (lf 139103322218715) (lf 15301927012)) (node (lf 1543675923) (lf 104466222637226) (lf 128108474212521) (lf 138550008840236)) (node (lf 120409073868947) (lf 11806208975238779502624) (lf 70927023841377) (lf 16913129596)) (node (lf 95119098552483) (lf 15906480325) (lf 3547567) (lf 95119098552483))) (node (node (lf 40133852209157) (lf 35737416622125) (lf 8265136760400524181660) (lf 116558433779736)) (node (lf 117108257235091) (lf 35738221912093) (lf 16980484325) (lf 13087752250)) (node (lf 10805829787) (lf 117111747322053) (lf 3162383) (lf 1032294)) (node (lf 8412490009117514285188) (lf 15101206733) (lf 3539287) (lf 8412490009117514285188))) (node (node (lf 24740957921293) (lf 106114751733905) (lf 106390194929469984315408416) (lf 116558702215196)) (node (lf 1677910035) (lf 139100906021021) (lf 15638077617) (lf 123158187999296)) (node (lf 53328528744465) (lf 99135754527527676485877768) (lf 3473693) (lf 53328528744465)) (node (lf 10920940892388331929608) (lf 188022797303878) (lf 3449251) (lf 10920940892388331929608))) (node (node (lf 1302663) (lf 20804255782) (lf 127558718357668) (lf 123156577386536)) (node (lf 101715631349909) (lf 4362592303) (lf 2072701) (lf 1597566)) (node (lf 8264866511433774596240) (lf 1679555) (lf 3522869) (lf 8264866511433774596240)) (node (lf 10994736874783114616866) (lf 123709622493337) (lf 11275395112) (lf 10994736874783114616866)))) (node (node (node (lf 13221568645) (lf 7449468967) (lf 139103053766813) (lf 1032199)) (node (lf 1220629) (lf 104466155389082) (lf 15638012073) (lf 13087703092)) (node (lf 85837127663781805736280084) (lf 11806492703664705503264) (lf 3195139) (lf 125358553464916)) (node (lf 125905692565667) (lf 15906480269) (lf 3490121) (lf 125905692565667))) (node (node (lf 40134926016521) (lf 35737416605713) (lf 9298167940976408625308) (lf 138548666662936)) (node (lf 99516339658901) (lf 68723570810925) (lf 16980484269) (lf 116560715481146)) (node (lf 12819095707) (lf 125908377247941) (lf 3293455) (lf 12819095707)) (node (lf 2751782947) (lf 8265082710607389065360) (lf 3440993) (lf 2751782947))) (node (node (lf 95118293049477) (lf 7084346957107568115856) (lf 123709622460577) (lf 138548935098396)) (node (lf 188435) (lf 139101174472877) (lf 130857454665904) (lf 12885934144)) (node (lf 87046200935750735069642768) (lf 119310502109321) (lf 3375401) (lf 87046200935750735069642768)) (node (lf 101716168335497) (lf 1777753) (lf 3416479) (lf 101716168335497))) (node (node (lf 1695919) (lf 170428463366166) (lf 1612345848116068390) (lf 11275321384)) (node (lf 7969714099905612644488) (lf 69823350956063) (lf 16980476092) (lf 123158724870216)) (node (lf 11476967587) (lf 1925327) (lf 3473719) (lf 11476967587)) (node (lf 129205167022243) (lf 123709622395033) (lf 12482723847) (lf 129205167022243))))))
set_option maxRecDepth 524288 in
private def p1723844 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1402105c28f093e1ed20fcc20b041a12840fc47cf88620b8428043ff87720ffc233417d83da05f40f747cd87f6030408147cb89da1f2627387228f8f0ac415a86968f731ee435387c589d21aaa3e1c22b01011f06172819d04e515562ef855482eb12dc23a413d88c2119c09e81748f7f0e5c1ca84fc8f7b0b9413647bb880213d23dcc4eb09da1c7a1cfc33b08ed085e196832f06cd018e10a8217073e018a3dbc30d01010896112813b01011ed620184f48ab714bc2ad47b3848e02023d8c19904d91ebe25f84fe8f5b0da41b3838f068d1eae29485be8adb0f2c23345578ada174c2ab454f8bb6153a3d4c0b504dd1e9e13187450b1d159e2ed85668f4b0a1c1fc87a3893e13d2373c6e700291e861dc83688f23184438580808f070ee423346b78d6e180400a475184b207b22bec25909bd09fe13f86fd09d21c043a8870309ca1c142be82e50d160b74367876b0cde0b4435c82e70ca20a843a1814d0c620a243bbc48d09e91dae143849509e91d4613f86fd09ca1c142be82d10d720b9c32882dd0d9e0b9434582a109d21c04371875109e613bc38187430cde06a423a827108ee130c01183428ea7178418e4751829a054c31884010dfd1d0e178875e8e7f12dc27f473b8ef616ea2bec57d04fe1bf4274870109ca1c1430586fb0dc613cc28084ff04de09b425887770ea202d4202457d84fe1bf4274870109ca1c1427f857d0d9e0a0c27a846d04d915f613f86fd09d21c0437186fb09ca1c1427f850109621c0c383873f0ca21d4437f84c50d16182c2be82b702a61dac17d86310ebe0a2439d866e8af31d642af427f8ea60a2431882830d9e1d0c13f84f109e61c1c17d80dd04f215e429885430b1a1e8404f8269019a19440a680ed07d21bfc3c885010e0a1e0c28c831a8f230f2c21184770f211e8630586e304e60f3c1e88777072a00941a2479b818e09ba3a9c74304fe182c37d86e304da1ddc38084e30e0a1d4c2804799878e14023a9c4ff095a1d4a3c0c23b0d151d0e3a1809f04ce031c06686310ca21c1c38180dd0f321bfc1fa84f50f021b3c0a6879a8f030b743c0479b85420bec13c85790a62163418d85190e0a0b9424d868b0ebe19ba3ccc0dd029e111c1f4879787b216bc298854301d91e5607687938af2178c2a1478d80da0dcc29c85db0b451d0e13f860b0dc61d0c367828305ba1c1427187010eee09c23b0c38508751d0e3a1876104e20a243d086308ec309fc30586e30eee1c04271870505ce1e3432847438ec21a2c150827f0c161b8c3c987430eee19bc38084e30e0a0b4435c82f10f291e4e3b0868b054209c4143866f0f361e523b0c2a105ca0b8c16687930e0a194435c827105e20a24318814d0ec20fd437f851d0f13037418d875b04f11d8638287610dfe14743cb476189c61c0437d86e3079e1d843c3c4b30f0b123423a427f817a09fc1418289050e1b3c318866f0f0a09cc15087890e0a1e843cc868b059a1ae417887870a62163418d85190e0d1e860a681590ca21bfc3cfc3f50f3b10941e747998f321e6e17d87068f330a843cac75f0e051e1e2c2857905e21e1a3c4c0bd0f0a09cc150827f050e19bc14186cf05ca0b9c168868b0ca21ae411d878d05e20c5c2c685310af216143c3c2790f2a0a523c2c27f050e003c00286fb0dc609943c28701036e138c38284ff0a0212d43a9478584fe0994143866f05061b3c05e81af0d1608ec3c287890f0e1c123cbc76b0e0d1e2e1fa878a8f1313cc27f847107a11e1615c82b70e0a19442f2c4310a0115f628d870684ff02f43bf827105421e4c34587890d9e0b74162870509c61c040d4866f0a4e0fd413f86fe8a4f1e1427a427f8d721c14293827f06061c1a293c5170e0d09fe3818707088e070c28885e50bce149c29485870afa0a5413f87958212035404e479385ca06bc3c8c70509c61c023c4c77f054202f413880050dc61e2438282e705a2194435c878d0f22108c21686ff0e0e1c0c17a851b0ebe1dac337863103520fec1a283d08f2302f43c4870504e2001437183d30f1e0d141cb84fc8f1f0f4c23884fc8f1b05340a986310dfe0fec3c5c423079d1e263bf82a1017a09c42718701035219bc11d87878e061c1c28c81c305f61d7418c45c18b8617023c2c46f07a11e0e15082bb04e6033432847818e0a138c24687008eff02f4137476b888e1dd22f0c76b0bc1160e29785828efb10440a984528ef7178c2f045c98b92175c2f34779888e114a3bbc1a1036200523bac2fb01ba144413c87738bce1dc62eb857c8edf179c3b6c5d70b611dae2f1858c8aef14bc2bb45718ae2177c2a24541819a09ca292c06d0a4a15023b4c41308a51d9e0c081c68ec712343b14765897606bc23a4763897611d20b7c16f080211923b0c41508420e1a2eec5df0bb91d2e045874a8b8f178c2e3475f8476070c18b875d84ee1d6e2c687598bc615e23abc005001e06da3aac5d70b210166091811f00b204340858523800201b428f85db0a71148600085230a41165629785948ea7106c21683868b5b177c2d64751882e109c1c3474f884613f23a6c38508791d2e0f681ef02fa071a3a4c3bd04b6137a3a3c57904f11d162ef85708e8706640d3801487070e0c00a474181ba0fa41ed473f883e10cc1c3440f881e110c229473d86760f3239dc26d04de02d406181990029) (ReplayFast.packedGroup 6 0x6fc0e941c184ee070413c48998e2e004c00480110be5225e0ac831a8c0f1c2c3034861896e218244ac4bd0b41218638884bd002600244304893896e1aaa448c4b70d25223e25b865a911b0c241838538911702e406486b691130a9c443c1530635221605c80c90bdd220e17a86f69103103422940298052009c078487f85ba0b9c325438987160e241e1487d87420e9422a42f384720bcc18c4525874e0e94286430588920c121b9c6730012004c0088596860b0c1428840db86e6036c29246078012181a43dc2f51029168636985a08dd3002437448578316215a43cc4b709f921de26284fc90eb0bf417f853a90cb12fc4324873898612c442fc6a510bd21c60ac814d0cb121be0dd854290db1434435c76f07ad21a624684da8ddf0024377403b8076055c0794867806a0752432c68d097a1ffa431c2a10a011ffe00487fe90c300442e1485f8026004400485da90bb20943b885e70fa1168600980110012177a2b2c5650b41216e16f8500909b0674136484985e21f4241fc015103f02e4137480585ce14023ffc0110026162a3d6c7590ff91bde11d88048de71ff42bc81d28ddf004c00886b68ddb0b9428046e9802600442e546cd8ffa1c82303c0130c0d07060e086cc8dcf111c36f45518aa2043a371c1f10a451b360df80d88d3f0a0c302468981de1e4c3ed466d8b0216d41ed46138c26191415286488c9f0374076462f88ee11d430bc3970685184e15382b70d0518463ac87fd0c7918360c781d88c170b74141826e842b0b4c02e82148537044c14c42518c160a62121c2c704860944185808102220a6a305c1170701181e00885d88373086410a84af0976004c00481b88c0b126427a45f9854a207a2fbc0770f59005630980148be7187432745ef8bde18ba2efc6050bbd176e2fe85da8bb3184437345d38c3217622e5c5f30ba5170e30b85ca8b7318842e145978bee16e22c5c5f90b2d0eb6305858a870f18341c343ab805e0eb2197c3ab065d0e1e30383868027004c1c3400980120e1a008c011070d005637480148c9f1bcc00a462f8c5e00522efc6cd0029176e34f80148bb31bbc00a45d38c9e00522e5c6ed0029170e37b80148b7319b400a45978d1200522c5c6e300290e061c0801486ef0ddc00a432d865a0052299c58b0a6501b62dc806c8ab3176c2ac40018bb6000229ac5db0a6914de2ec85368acb165c2b245878bbe161a2dac5c30b69167e2e1859e8b3b174c2e5453f8ba61672036c53f00d914de29b806c8a7714ec0364059855e01623fac43f1099036601480d88f8700243ff47ad80fa1f0a3a1c2a50e85085e10b87ac8ecf0f9429e45e3851a1ed2225c49d10910ed61d083b4866b0cac19a4043804e010a1a1c32d06850156015805480a300ac02840538056014a1dfc3a9077d039e01680e681cb00b407243ad84521d9a0e3c02f038d0d16196834486970eb4225432f865e0d2a268c3af09a1129e11684a68b1300ac41f40f5805603d2092c1250fe914f606e83d88a3f14f403640018a3e00022c2c1c303a909562cb8588844b178c2c2409181220892122c255048a020242cc1fb052d0e761cd839d043113761c8839b09b915762ae806c82bb01b40ae855d8a6e17642ae45d180e601c4188453d8ba214f242bc1930d252156204829890a31b0422386c8909b21344284347865a0d1a429c33108f5214626f84e10736128c1c3416782ce05c421c484f872a0e441b1484d865a0cbc1b147b384ae1eca3a6c37b0e9910fe1d783a909bd10e621f837908711fbe02487ee894f129c100484b835611d2424c25b009e07b2221c44307ad175628b85108b3317542cc48478376166a422c0dd029e0f643d5c4530b631eac2d84843897a13f207ac08b003603d40284841850e09d241fc08b003603d4029483d88fe171c2af45a5893613d21b9c5a506e520ee1668272907303c44008320906f12643da483588161402419c28b09e920c621883ce905f0ecc1ab482d85e20c5c415c75b104920a624c882787fa13d206cc0d901ae148a412c0dd04f1208e2448821869211fa403c251048602022ebc2d904d915361f888068a8f175c2a3452f8a5e153229cc53900d915c62b880f28e8f0b743cd456385de0c9a2b0c0cd04dd14c629880dd0e8d14ae29585628a5314a42b087fa903f1d0c39b481d850609b23aac75503b1206e2eb8560903306a4140826c902f0bc40e187fd0af2075a3aac7550ac12056153814d0635204e07988118ac6174c2a4480f891a1cca406c3ed02b203b2405c3b708cd20261708504900f053c40343ef87de201e02080f2898f131c282418d831a0762402c2a50631152e2e1854a90070c5c400c7550a8d1ffe3f581ab03d611d423b8397003e0d0a3fec1c304ed1fee24381c303a51fe60e1848903a91fde20d83d28b5f108c1fa83d48377178c2d741b5836a001c0dd47f58136046620481188fe70b1413647f1892a1fbe0d581ea8fdb0b7428047eb83560d0423b47e9895a13623f3c17108cd1f9617d83188fc7092404047e1818a0f423efc25d049602021aac355010a0d423eec231044e07b23edc30304f11f661dc84648b470cec23945598b460dca296c52d0ab11f5e39582b90d211f5625b86d88fa707ec14e47b785f61b22185c30b0f6d1f4622385108f8704dc250c299053a04ec3e1420d85ae)) (q (ReplayFast.packedGroup 6 0x13fc150853d0d6e02ec32486ef030a06cc13182df0aea1acc2a5814d07d603ca377c3970d3613ac23a86c28a7b0d04010847a872f076400b80bd019e1ada0ecc39703b21b1c27186ee83b30e5c24181a50cce005c04f848d09321b0c35c84eb09d21a6c35f80cd018e192431580410a7a0b9416e86830d66063c0a6823b03b20fac409453d89fe12b43a08500872f005c29e862b0fb20e5c06380c10d36139c27586c70d861cfc25b82eb033e11d21cbc53d0c56001c35f84ed09d21a6c3618289034211dc23a83970f6a0d0a3ecc53d0c560a3430086bf09ca13b427486c70d361b0c16e87b7834209b2300c28d0adb0fec27a453d8ada069433386010d8a03740e188cb04f61ae42c083fd0b6a14f2360c4b708e518062b681a50cce005c04f86c50386037413d88cb0b021ae42a585b501da0f6429e814708821f622b6c1a5002e18041ef83eb0d720f9435f832f07d21b041dc836906c603d42b642f983420e7a176c2dd1031069624d81a50d8613ac34d828709ea069436184e90d7e13ac34d8287002e031c05e82ed09c61b1c13682dd0d6618ac1fa86c10d92214417c47418d7a106c46341a58e820a1c34d84ed0d7e139c363828b002e1fac3db81a503361adc05d82eb0e7d1ede3a082870d36139c46186c68e831d0435f84e509da1b1c34d81a911851d0627a83df002e027c1fa83c907f61fac36084770c56066c06e853d0d6e16dc05d852f0c920de60a780ec802f005c35f84ed09d21a6c36183790bfe199a1bcc0170d7e139436384ed0d36182c359874106f20a243da86b90d8a232436447a3869222b21bcc0170d7e139436384ed0d3613a4361860b0d660de4360862b02b21edc39f82a105ca1a0c3af86c48f0f1ff43ad831e8f0b16d42e64741802e1afc27486ef891a1b0a1bcc0170d7e13a436184ed0d360de431586b5851210043bb4379802e1afc276869b09ca1b1c27486c306f20b9c32482dd0d66053405483e501ba03b42a187590f6e20922ffc287096706a413844218b220c5a1bcc50109fe105c210435588461402176c1a703321ada00bc01707a20fec31582ed0d86138c363878b0d8213ac34d860b0d92214435982f98a361dd200bc2ed0d86138c363878b09d61a6c35e801707f20cdc1e7841b08621bbc32483550cce0be430586b285f31b040a987b705f10d5614387a285f312b436284ff05420b943af8682843f12b427e40178d8a005c35c82ed0d861214275869b09c61b1c35e83490f7e1bbc25684fd09fe0f1416e82e50d661a0c0508667031e070c11d883d0ff5028614385a4802f1ae417686c3090a0cc427186c70f161b04275869b0bfe1ad435d837908360d141e7801707be0fec315834901ba1d042db85b30a021fb429785830a7e167417386b306aa11fc23e864902b2087c0e280ed104a028417c852285db0bb434d84e70d8e12cc20d887889670bb434d84e70d8e10843c282ed0d36139c363878b096610843c3843109f91e1e237869b09ce1b1c210833b0d7219243c383c509f91e1e0c286c109ce1b1c27a84ff0d8a0a84364885107ce0d241eb85b70aee098c053862b051a0a3c35988c50ccd12ce176869b09ce1b1c3fb8421091a11ca210c6bd0962130c37742ed8d7a211445f83f504e20a0c13987870b5e0f542128415084211e417684b30ddd1e1e42288bf04e209cc14187869197070c460c34911391e1e19f83f50d7a0f3c3c5879d082a0bb43c386ee917f21143608271051218ac1438667117e0cec35c804107e20a0c359815901ba03c42a187590f6e09e245fc3d1108a13cc1384845835206bc333868311821b1c422826f05060a24359862b057208ec46586c10a3a0564190858d0ef622fa465c18507ea0f443ce833b0c921ae40a688cb103616443db8316919701043fc86c4908b230436382a104ca211416d86b30f3e06bc34181a90cce08ec0c286c10a3a1b1429383fb07f218ac35c8159008212243aac755064123261a488c585f622b2422c8c10d8e192413288c511920f441ef83fb0c561b0420986c910a2145c42248c98d82104c19d846f0d7213d41f386c910a20fec28b88450c5523161fa8526918306bc305878b0d661b0446282e70c92054c46048c58d7a231420d842d0dde12c427f48c7885a1bba29ec8510a7923161e984710a05230e2488174918306a4333868305421acc36486c505f61d7a45fc6c910a20bec288414b82960c6a45ec2b505521a6a445c2a9111508a61438132830308a40c048bb904a22e644d87668303060410047e384b61f8a44bc51b112d14d617d82788267068c166826c80b7047c091813300b614d429c48b7884a03041e748b583861ff4240859d0afd22ce01183449017108440540a5806a029407948b1831e22be3fd87ad0abd22b624481c3115711fc2e788a98b061ff2423c3d7108e0d5a445c2a1056a0ae415d869b0d061924136819d111609ba453c28311451436223850c914b101427a48a384a60b6419448a187720ff423343ef815205341f7489f8926209a44ec66d04f5226e2da858090bb191440f858a8c9b1974064864c8dd70c0c42e464d8cba02e42e945f1819202e42ec42fd8be219343c6423984720bf418c45d7835e175a30ac2a9055a1a72267c4cf0a1d055612081550641063638786eb0c2a1e320c3c1870a4200d40c64187830e) (ReplayFast.packedGroup 6 0x63c29440e38e360a8409a86b101c616e43bf80bd050613cc1e883cf0dbe0e5415d82b70e721a6427f841b096a004209ac2a105820af439c86990a0213fc25a841b085a2452071c2a101c60a0c36f82bb054e0adc39c80170d3214040fd829d052e1f0409f812481c70a84137826d033a05fc34c82c3056e0abc39c86df002e140414e8297061a049201cc0e300721ac439b81350662068413880c70c82249c33f80d10e0e124c17c4331866219fc1fa81350b490cc609a83f506621904063892c86631cdc09a80d110521c1a09ac621065e1cdc2788287051219fc32080d111b61c1a07cc2d10a0103460e188c08073038c0078621065e098443b80f90e0e00e4068893280731984499817b07ea1cdc38c861f0dea027c49b83cd066224e4278828f051a03dc33f86df08ce0acc1d8803904c606140c584e708ea1a642628738807312240e183490ade15d43ac859f0ffa09ec1a9813505ee037c01f80390a4524e61fa8776926f108c49840f987ea0cec24983d106ce034407c889e90ef13ac39940e381c621da497c4eb0d6124b6414891c90ef1ccc1fa862109d61ac448b842302df138c39c40e38b721984496816f0542038c36f82b705661a6435881af017a09ca071c2a101c602f435882c106aa1ce20b7c5b9125e1b7c39b867f0386038c04f80bd016e1ac432080dd04f615ec3a2887681c71cdc33f81c307ea0f441e7833b082a1c1c4608641051a05c4083810100aa038c047834b02dd24be33f85b907ea24bc49a89370d6202f41e8846f84e211bc27a49378e6e070c13d857b0e8a24cc04f887784c6139c0c587390d32108c43b493581aa037432080b702020f44081808b06760152497c3f5125e190414480b70d6224ce3c5893189ce1ce2497c67f06261cdc0e180e9052202f41e8833b11821c1a496c3f50cc218841978737092a20cc36f8927050e0a3c358864101ba029c0a689290e0e0cec495c39f03c60d9a494c34907d603b42a181bb07b5249e24a83f509e9249646081bd11f1245638d8013002216e245dc591063d1dbe143881f0f6224142dc4385888e22ea08bc117001e00141c28251122a0a72286c76f0a191fbe24b87ee92470b2c19248f991f2014c0f5450585c210cc2824909883e21ca123c323064a091c0b04617892a1dac0d485ff121211dc23a83c90c2d2426011847691cb0b4c089812e90431214410435987660d620f4c1e909b6137c1c983bf09a701cc47241e989a613844848073046207a2484c4d106f60efc472c08f121d134e25184d309a2242403981e98fba23940f4492189b6137c1c98093077d1d2612c892103d207b400e805300e61d241de84d109461382490c2591212117c1de8327045e071c003805302f9241e270890709bd10de1bd8436923f0d2406e885108f924761e883cf072a0d1248dc1e9003a07b2485c6570e3a053c485490581922102480c3030fa110de1c2843691db0b3c137475385420b4400b884905ea1d4a420c1a7108105d60d481748897127c27a83fd0dbe09644768199120a07b4225836109be138425184d100f608cc48049059212071c1dd807b045e2406193832305b605da476c259093e13d41fe83f911da24040f780491209246627384e30d55245e1e783cd017a0cb248ac22b0401244e015802f03d9244616d881e921f07b4486c17d038d242e38e87230cae111c209873a9213138426f8231120f128c268490584da09c416d80d3001e071c03d822f02ee0c9a481c90307ca0fa438e49038c6e0f8431c4901893e013c0f740ab8a361f4201bc0ab006e03ca47fc055020923f6080801b020923ee00f834691f307a404681ea816702cc05386368dd30b0415986dc8cab195437446b986920f9c22386b891ef01041f880f291eb08ac1178182862301f403f83108f070fcc3c148f385c61502478c1070272040a477c433097a140a0b0c16902c123b612c828103d105860b0808091d70d0c1bd881291d315bc3ac80dd04f5239e0ac851d06411f9628c87e491cb007402948bd91160a1c45e48e3893620ca470c5e1112d237e1a483dc918303741f588c091bb16dc2c1827a91b70ff41dc836306d2007c028808b011a228423284070fe923662f685831049235e0ac87d101e214bc2f6473b8a221cec22948d581ba0d241ed48d3819a1e721eac0c107a9234614785a4919f10042d248cd884a118a2eac77b0ba9232e18d880101e11da60a78768918f172424048c58a221dbc1ee48bf891a11da456c2b9063121463c283dc8f2b1e5413c47bd8b0216d41ec46ef83461ef22cdc6ef08e50d461a8847d0b8e166a422c0d5020920f605f826e9033106c1e74813891a11cc1c787f789c2136411384d08a9b029c2a647eb87d2225c2c681bb07b11d6e3ad827c8fb312343a0c4b708e611d43df86ef804a0d0a361c159063d1ae623e86b78b9a16d41eb425782d2095c194453d84f61e4c077439785ba1cfa0d2c2650521005e0d286b90932005c34d84e709da13ac36386bf0d86076619d86c0802f069435c8499002e0e5c35f84e509d21b1c29e86c2834b07643158017034a1afc27284ed09d21b1c34d86c3091a14f625b873f04d611d20ecc1d9002e14f434d84ed0d7e031405b86b68a7b076400b80c3016a1ada0d2c1a50cce01040ec8017013e0e5c34d84e709d61b1c361848d096e))) (q (q (ReplayFast.packedGroup 6 0xcbc39b80e30392070c068870709d209ec39985810926152c07588db101a1cb2075c621065e038c0e480b101d21cdc068870711b6037401c872507ca04d40e1827b02f603ac01980a90cc2027c27686b10e361d9434c85f9002e0b3c139826f034206c427985b906ce0da439f811702260ce41dd8435094204b20bdc5810a9615fc29581c901d203c40ea8159090607e2071c0390e4a19fc0cf80390e4a038c0d4819a81c70a1c05880390e4a0f9413680e3013e07fc06e82e705ba0b4433086df0d9205341788794826b05ec0c281350e6611d40f4803909ca1c920ffc4e50e7107e646d872c83df0b943d741e9896e1ce20ecc56506ad06d614788ce816300e439280b1033f13b4358419b89d21cca058c0b102f704d4407416f8066211209ac03909d21c92058c0b10c820a2427a411f81aa051c08040b18c82100c27780390e4a13a427287330e821ce2048c1b111d611ca02cc0470fe207bc11181c680af23c4073403980ae1ccc497805900721cdc067827101c613cc144867f07a2190419e80b080b300e439b802500420f4402c81a705f219fa02cc11f00af00e439b834100ae06ac010867f05f20f4202bc03906821cdc05b84770e0e1254277867f07a2031410440398e6e00e402b867f03860164048873305f202dc383834901a2190406088b707a20f3c3968395083a0f9c48a889d01aa12ac23a84f10f9a04040458054816f124c1cf40b181a21c1a048c0b1125d016639b80570cfe00e431080b700b21ccc17c811f033a024448b412183fa0a7208fc92f0e65016605b8039033e06bc2dc86b10176016449840b780ae19fc310832f0e6e02dc08f864101a20be4383849306760d8c1b3808f00a1047e05b80390182016439c813507f600e445b872d01820f4419d870707ce015c33f87370692070c0d082890b7224d444e40b780ae1ccc0da80b18072033402b867f0e6e0be405840578072015c39980b7125e0b3c3b740e582260a6c04e814101c902de01c80570e661b240b7811f0072015c05b834d0242190439b891d09de13cc492416f8072015c05b834d02421904399816f0b7202ec48e84f307ea1cb4497876f03460a8416d86990dbe0564161416f80ae1ccc0cc892e82430fec060891c816f015c3998039016e047e066892e81c70a1c13840b780ae1ccc01c870707f202c61e78091886205ba02cc4310f1d015e01c8057019a02ec35885b90336230c498405780721e7c24a80390c421c6c396805709e60fe41fd8617023e02dc32086b10dbe08d412d824f04921f8c0ac80530d320ac44168017022201640cd88bf03d60f1419f83ab00ca0a7c048812a80b316e404e8141053e129c100837b09560efc26c4057892a00e41e883cf072a10c420e8739122a12ac23a81a9026900e633080390e5a016402b80b10936038c1fd828f09e9038e35887370c8203740a780a712521c1c1fc83d109d60cec39940b180ae0164358866101c600e4396809f0162048414782630c8215d42a580e08243126c39682630aea152c070856d0c81047e12c80b68163061402b805901621ac2070c0dd07d20de205bc49b09ea0fe41fd81e88163139c275873911861cca02bc0590d62198407187370cfe070c180873900ae15ec2bf87450b3a02dc04f8263030a064c0c580b10e661a642628478816f015c2bf859d0e6e0164358867f05f2070c1e880b189d61ccc19d88230e0d015e18087390e6e0164358867f05f2070c33080e300721cb438c861f0dea09dc13d82ef01c2037c06e864106a6054c17b82f1002e11c434c818b04760cc405b811f013e02c41e78251081613ec02b81b308ea21da02bc17b000214840ff85390ad20a7c02b810903f2155c090411f8386098c2b9852b03a61fec244873303b21c1a05bc7370cc2038c02c86b10cfe0be41808739038609dc177827b01ba19041a982f1002e11c434c818b00721cb40a98299052e042405b81ff04a2027c13185750a0214b4205811e84a30f441e783950836245205bc2970e6e19fc17c86210b72094405b83d1079e0e5448a84a509fd11c631082d5052e07ec0fe85b904a2245405b842d079d0d4e0e1827b01ba190436f828d09ea0cc6275880e8603016409ac4e70d61016633080390e5a1cdc09a805909e20a0c143828904ca1b7c33f864102a60344383839f0e6605bc17282d10d321d0c3644059826a198407180390e5a016439c82e505ba0b4434c86df0d92054c2fc867f01420b0e2fc867f09de0fe41fd8641105a08d40f440598cc200e439680e3026a0b0c34c805904e21cdc2718733035219fc29382f987f20fec383820981a2190202cc09f017a031c2dc864102f603741f4814f08261c6430f86f501da150c2a285470eb215542ee85910246015c10486df058a1b2402c830104f1082628e88e7041213e2161c2d9059a1b7c364851d02a60bc41618271013e031c32080dd07d2205440080ec858706bc17c413585861ce409a869906621dfc136819d0b710cc639b84f1050e0a2433f864101a21c1c17c81af073d04d616187390cc2038c01c872d0c420cbc39b833109e20a0c14384f305121b7c33f86410a3a054c11d80dd07d2034441c81350e0e00cc399839f0b4611c41b3433185861ce43bf826d0b72068417cc4e30e650b0e28084ff0736106c2568914826b0a1c190867f0b22) (ReplayFast.packedGroup 6 0x168a222c4451101129e24d84a703d9183628d86a10d4e191c223860c8c6b06640d380148c3f06640d385de8c2b06640d385d88c1b0d240a984110f5617c20afc3fb0cad020e041815e8bf319741a486508bef12dc247847486ff054c444831b06fe1a6a206c40d0bee1a0415b86468bef14ec15986448a770ac411d831888a70a84166840d86320c6c11d81530c8905461208874829305240a8853a85ff114c188840d0ab1052e17f814a8be3111c1eb45e18ef602aa2eec19f0c9117560cf86c68b3f1f1c35782b90d0114b629686648afb0c043914575911217840cf4573885a15b600480130ad90d061a087e08adf05b40b180808adb00442f745698012004400985c28acb0b5427f43d588620f522aec4150fe90ebe13083ae86ff0dfc15982a30c9105e600580030ba504e62088450825f10b42ae4089825a04bc09c808902f115760088009002600522abc011002600242e9452d8546199a294c4ad1129149e38285238f5e1a2a290c2e90f5d147621685a089f7108c1b244f987d61c0a260c4c10cde121433d44c18916121c381421388d613f203ac0750425018603a8060895f01d43d941b980ea06e20b0c07502c1129e03a87e2801301d4004401180ea0042250c075100d090e03a8242802701d4009447980ea1f7a21fc07509410c2e03a830a810301d404043af802e0a8c30a86dc87531ba432f82b50c950e2e280839b09fe085420b8655096a19121bfc64b0556005a1bec2d70bc90dd61e68023079d0d961e683cf0f7e22ca1afc08f012a07b2188c45307161152187c7af0d1d0bf6218841b085a1952163c2f505460c6a14cc4470f79095e16584fe849f0d241eb4245818609d210dc82b0d85080e173883c80fb1784055407580ea086c36982030e22091438b807d09fd09161018244843701d41d483af0436126c26c421b8ce60ebc1d4807509b2126437d8713119200e2101c07507520ebc24684d883d7007c02841db8316098a0e2c2b3110d0606168826e824b070c13e407f888e237a000c1c5000101f616e835e80eb076c1be837f00ea1c4443084bb05fa1a3438d807d09ce1a9203ec48d0e26070c03e86d3050613d410183fb07f212ba03ec23b05720bec3ae87e480eb076c0c0837f06ea11a40f584c900ea1354389807d06be1a3410d823b0da60b74141832280fb01fc03e830f06220d7c16e8501053a0494305421b8d1a086c36988b105f61c6a10dc68d04360b7419182ef116101d6234837f06ea13240e4807f00ea0ea41d784df04be086c27a84eb0d4a1fb41b2860a84370a0c1af41eb86fa12fc0f5420185121e6a0f5c4e30531076e33981db049e086a0eec2c70645076e33981eb0d1a06041be837f07520ebc24d84790e2e21842be843f0da6076c0ee82010d7a13ac15286a504ae09b223cc49b07520ebc23c81dd09bd11e61bf837509ee132427386a5035222fc138876b0792080e272870a83d71a34101871706fe0dd4264849109ce1a940d481eb08ed080e0c0837d06fe218410082030a020d7c050828704de0d961e3847884071af410186d3054a13ac352825786ea0df41bf82e70caa00e424d843f046a091c31a81b50e1a054c1284247829a20b2101c3a9075e080a100c07d06ca13ac352829d04021fb4140812504dd080610082968407126c2be420180fe01f4187418186fa01fc1bf8181097e21944308203040205fc12386730e2600e41b282570da608ec17d88b086cb0b441af4247848e0d7e27586a4848f0b440fd418186fe0dd438b8365048e13241bf807f040206040bf84a700ea0ea41d788bf091a139c35281eb04be137a0f5c48d050e07ac30b835f0ed512be37d80d10c69129e27386a5058a0a0c3db447989d21c2a12bc4eb04ad0d9603f837f0406091e25d824684af207435242478e2e0916271871084370ea41d7849b09bd0856215850084270b2412b830b048d07ee14387b0827f1394088c4e30e3d018608882d303f6018409f84c10435045606886ce82230b4c00681fb00c20a740888479022a12bc009413f833a04fa030c2d300c221620cbc0b106c904fe0fd82d3052e0a7409f8061001a0454122819683730b4c42c800d0372084c09f8244842707ec169829c8373018425381fb022a0b4c0cbc197037101860fd800d022a0b4c030805d00260c2c14e813f061e23d411982130951065e0fd800d05a6065c10a829d11ea04fc04041b9843213040dc44b98cee19bc33e867b0c4a111c1a4851701ba2312253c19d11e511e61228218867b0cf406583d0873713fc1cd8500807f00fc4174471860609da225c37b0ec1108602a80fe822b0b4c08a87d28727137c1c984da87ef0fe439e435785160d5a1d5c28d0f750d5e12c832886a70f2c239433f883e140219cc4ad09fd0cc617d8732865f225c2ea858c8603104c0a9844707ce1cea17ec4b9095622620afc55d02bd0be640d842085ef06740d685f285e3070c24388aa8587122c3064299898212bc44c425b8972204a128c51b0ea5092622387ea8447082c225420987d6247a0ffc65305f907e63f787c283d30f8c46a41d58932236a0cfc51b1091066e03885f682f70fdc45b4135819a17c208bc0bf110903ae25f889081c71a343ff40b180620cba01cc0390e4a02c436f84ed0d6213a42728733072e1ce2058c0b101ba03a401c87250c42)) (q (ReplayFast.packedGroup 6 0x13b4354828909ea1234383400f80ca003c36e80bf0cd200fc084869d01aa138c36c40d5818e1b6c1e883cf072a0a241a0833b04e2068436785df07ce0d2406a411f8bd601b62da806c81ab111c06381c30dba043c18186b30e1a10ec204809d01aa23741ee410f8a2e1f4445485ec82130194007810189ce1b72007c0bf00ca00fc007869d018e037e1e8828908de13d424c8025804a09c2007c065017e003c27586d90faa123404bc35310f1003e032803f017e025c18186b305de098400780c189d61b62007c3cf083610b42d083d10cd21b6c0e186c706820cec25886cf07ce0d24246889d0aca11d406a81b302fe003c14f811900e204dc21040978cd2111c36d87fd0b0216d403686cf09d619ca036c3e7049d019603682fb00ca19f428d80970c86021c3b7409780da0bec032867d0a3600fc3e885ed0b2a160c04b82890e1a005c44587db063603540a38100812f19f4273866480db019428d80bf007e01b404b82fb010e0bec28d80df0ede191c06382890fa203042f680171116160c3ed811f0635037e28d86af0cbe15d40638289002e0306229826e812f146c17d80870a36019403680bf05f6025c08d815d0182005c15482f30632052c120810f01be0a24171856081bf0bec28d85fb0d46054422385390bda1c442a785670b0609540df87db05260a5406f8108821f0bec3be869481831c343e885ed0b061ff435640978d5e1cd4223870d03861c4400b406d85f6019403680970a360714273865e80db0bec05f8065007e01b404bc5e10b1901b608d851b0a76139c30d87150182111c00b83af0baa1c4417982c70632052c2f681bf0396056c2bb858304aa098c28f806d0a6a0a4c14a80970aa615ac084c10f06e207da060c10903720b4c060861d079e0f44217841d02420cb419e85210e09042628d853b00fb139c34b4065881a0bec05f803f00ca199403e80170aea1b1c321406585f6146c032864301ff0714043c6c90b19019613082fb0a3603041ea843106fa005c296819f0bda16542c18255058e14d414a814701aa042407f812d0256007c04382e907320192206c0bf007e10343b9801705f61b1c3c285750c8e031c14482e50f8209d43bf81ad0b951e1628d819f0aea17b4322859511051df628d81c3088e1c423b9c51b00fa0bec3b9837f0b1a1eb4356477380fa0b5c38d407d818e01f2206c51b017e00fc17d840d002e1b1c2f0858d038a111c38881c30cb9103617d82610a360df42f0858d0819178617d85e08d931dec3e8437f8c8e0dfc206c40d05aa1b223b7c15305760c6a2bac51b0ae91bee276869c817f02fc01f86fb0d3a0a2436a84f5091a1dae27486d88df702fc0af46cd853209e205fc03f017e19d427686650cea0a2427a848d0d9713a433c40bf8a3602fc0a982fb0d961b3439182bb0ed60c6a366c4e50e6a146c17d87ad0d991b2e22382fb0a361bec365876b8b1a1eb439046fb85f6146c37d877b0a211bee28d86cd8b761b0a05fc0bf007e1b3432382890cba0bec3d186050ca11b362768656817f0bec28d86cd0ed61f4439182fb0a3617b42ca815d0d1e1f2c35380bf05121bea3b5c4470d9a13b43b5876d89ca1cd23b5c2fb0a36070c38880170e1a1422388c4710ee61442366c7110ed6005c36685ed033d1b3617d85830d991dae388876185ae1d76280839b09fe107c25686068e23111c38847538e821c5e3d786808e230bec28d8717002e14442f685950b06220c3fe84ed0e821c44356474185ce0ba43404101817e0a24080471785ae13b438b871b91de140427f841f095a217a38bc0bf00f91c4e25688648243044c09080108e2302fc144826e8e1b02fc14488ec8d87111c36141b1834206c42e9470b810a115a01fc3fb007d04be20d812e860f070c410403f807e0c1a383c4e90e4d180e276871c807f0f7c01f866908061b3c36d81c3069212242f8857d8f0a11fa0afc4ed0da901f61448180807f00fc1ef851b00fa19d432182fb0822054c369407d807e0f7c201807d02be0bec28d86e90afa1bf20afc15f09ca197a03ec3df0c060bec28d86e900fa1b2a374c1530a361044369c4470e751b2e0a9831f063608ec150830e8d931ebc20646038806194417d87a30cb900fe1fd803f060f1b5c20186ff0cee0bec3d18728807f100c1ef803f0cd219d427286c90cf9080e27286dc807f100c279820301d21b3c36a86030d961b4408d83df0db600fc369420388060f7c28d82fb04060c1c05f86e90e461f442f6859502ba1a3c37dc2e304dd1ba637484e50e091bd6150826e8dd30bec27285218f461cd2183c3070f961a9a284c4e50d5d0c1e17d84e50e0a1b4c39a42038806080c17d83070dfa1e8c390430989da1a02183c2fb09da1a843d186ac85ff1484348415d847622b201fc3070612111c0e18349091217c42d981bb0a7e16742dd803f090205744468509099a0bfa369c3490ffa226c2f846c98cde19ec1a485f10eda179c0cf801705ae14041cd84ff083e12b41b944c5898a1592012c91d004a0f4224bc33b092e0d9a363c0c110611a3624e868c8d870f843be45f98bf217c235ec82107ce0d2442846a585aa1a02346c3bb06d1147620d851c82a3067c34d41498472052418d8151064119ce36c87d50c91103e188840f0f19199e19d848f06c51986168826c8a070ba42814649891e) (q (ReplayFast.packedGroup 6 0x5462c685c708fd052e05881d48293198c05c883a825b01040eb41238b1a1d6406e8124822701840bc864d107606b42e9811302462394096805d087d048e20c84290241035e17d87ad0b19035626f84e1095a134205fc50708f902b624884b7013a1efc0a5409d89221b02044c49d0f41010e1f1824e807f020411984de806b00d40d18199034e162a01ac663035a06742cb401987820c4c00c80350cee13943958043030a230c383403b8cb221c401f403580320c4c007863907820214354803500761a4411d82a109ca1cac16882e7002e091c32c403b85ca02fa01ac019006a00ec0c7872709ca1cfc395403b80321a4427287af0e5500d618983c10032010c05f40298226022404e40198626003c1e08085005218a427286af05f600d400c823e806b0c4c00783c1010a035401484e50d5e0bec314803b0c8e02b43a082d702a200d2056c02906260f0404284e50d5e003c31482fb025600ee1f6851b0626046c054841106fe00ec091403582b2146c44b8207063d00a601482fb070900a6014828705f6139428d8313001e18fc3128035022e18442c640358626003c01482870c4a139431f80d50f5e1cfc0df402989ca0bec0e0801700520c4c00783850c7e189404385750c4500a60e0801705f6139406a851b03ee05641f6814904820a8444b85910b26151c2e08029006a111411c851b0542225c2c6877b060a164440d82250eb21bc432f80ad05c61f6c2388697052a035c0e681870aa1090606a818504d907de17d84e501aa061428d8313001e18fc13682e505ce189c311823b02a61e1c31e41c185f6139406a81850626003c330826d0c7e0b3416786970382197a0dfc63b031e189a06ac31307820bec06a413385420ae415d86f5111609b405c802102661ec442e4175891a1d9206ac38502e902b628d824101a900d6056803482eb010c007815589ca18fa021c00f03ee010c0aa81bf05f6094424d81750e0d094633b80a9029a07bc34882b704760c5c2c885471206193a0dfc1550086196417382fb037e09160fd8287120a20fa0dfc1550cee010c32c82e7037e08ec39f8727115e1ca2077c3db10de03ba0aac04303ee055416880170472052620880a905ea05641f6851b0292205211cc2e705a2005c17a82a102b2146c18d858d0ef617720e0c411015205641f6851b00ca052611c81238b2617040ac83ed0a36052409140d581aa07020aac2fb02a900ee0ac803b048203262a388ba8173190c3318061017203242cb415583ee20d40aa42398b22164c2a385c10e1603ca0aac3ed02b2146c369412387da115c222858d0b1e16443bd85ad0a8e048a0a4c51b08921cea091c3ed0052035407983c307120cac1a783b50b52169c2ac84cf0a6d016e11d82c2808707dc04286a900b608fc17d80198542146c0218647082202a40ac83ed0636163c2c885930aaa16b42a385c1024600641e1404385420b5c0ac851b02a20c6a00cc0190085029611684d080b707dc04286a9047e0a840ac83ed0a361a8c2fd82450c8e02a4208805b07de029436185c50b7a13a42ca855b0b5a052409183c30b320e3419a405b815215142a385550b5a164409183c306420c6c11c815500320e3411d805a848b146c16b8741002e0bd437b81518b1a1dec0a8423f8e7e1ee20fbc00f010a18a431c82fb0366188c48186e883eb13a431d41b385ce06ca0e9c199034e17ba08bc2a105ca0c6411d8626810f0b9c04382e703f6045a043c28704dd0216043815e80870fb41e1845701e602141c4834f076a010c29985aa81ff10cc20f85a0810f021c3e54035806a03ca043c00f09da18dc38e81590a3603fc00b82f5010e0b1a07fc71d0a361d8407f86568397037436641c585660ac40dfc2ff0cb106ce477850109fe107c256856c82b71ebc313413786760f42007c00f00710166003805881bf0fec2d2400f826e003c46880df001e100c0ad81b30d5106e605a827083671c7430b870682b7037c301414b90960d0a02cc495051e016206fc0df026f003c1fd88d08213146c07fc2fb01fd037e007820b026e037c391800f02121a9c27186170e3d04de007820b01be0424272800f0d5e13a430b873082131f2c06fc00f051e04dc06f86d5001e0a3c08485a505420bec28d87090dca183c20186fd088e052c35382e705a20b9432b80170d1e054c0cf82510bda17ac11f823704aa1704149829503ea042c207414b85f6146c0a5844705ae005c0cf85eb0b6a093c390410981be003c36a81090d4e0bec28d875d029703fc32b40df801e0a3c2d280df001e100c276869d0c2e1daa06fc00f051e04dc06f82fb0dd1037e06f800f051e169420184ed02960b9c16885dd0bd616d42fc414b8c8e1a8416b81510bd616d42f883490d59037e007828f01be04de1ef85a481bf0bec007828f026e07ec3d4814b01be1ba42e5414b8186210209bc00f051e04dc27685a50236100c30686ac826f13b4095c71b0c8d042614287b10f52176430a824481bf0a1441e40d5874e0e94289406582a600fe15b831a801f019400780d50d52031c01f80de81ab003c06a84e70e55035600780650dae19dc17d87290ffa15fc29580d50d2212fc27587270e7e123423a82110b46136c37f84cb09120d2445a40d5838608ec0c587fb03a61c9c24484b70c921bfa05fc4e50e550196007871d007e) (ReplayFast.packedGroup 6 0x1dfc06785f28173138c355802701d206cc33c815b017222f20adc02700ca06cc33c815b0e4e07462238331065d073e1fa85a483671c04013814981a21cba099c2991049039603085fd07ea02ea05cc2bb05720a8409982870c8602e40a480e5006906ae1ba8916812b025414c821b039e09f2014c2a10a82033418987d700c206b4014801482f7194432c8175808202520aec8d30ca102ee212879d079a0dd405d832c82b70fd405041318d52048617d811181ba092207bc2cf0ac1025617d80dd053d021e06886fc80cb00640888722809b006437e867501a21c82013c313010e0b4c013804d00ca021c07b8313012a003c27381170e6903de043804d004e0c4c007811700ca021c0268027012a0c4c007810901ee19f417d81c30ffa15ec2bf87450b3a05ec10383a904c6027c1e8833b10461c1207bc065010e013401384e7012b1ab4189800f012a045c35740958626003c33281090a321ddc24682fb0386073407b841510be12ac23a85a30d4212241a481210996136c25484d9012a0884107825e8243231c28740f783860fdc1e786a101ee12241a48463088214442f480918b3a11fa013c04d0626021c084800f0242056c39880270cf20a3c07d402782b61cbc0328087009a02440ad8313001e04843988331047e113408487fd0af61d142c3815d002e0a541498027023b12fc3a740278ffa15fc295857b0e8a070c387869310ae08ec3af81f104c60744098811d004d05760fa874f05aa12b442b886104c6027c40c40fb884603ea0adc065010e0134275809082430194043804d09ce024618981090d56003c27186af0846024414780fb842a0d92048c4e30d5e1ab4189800f0cca0bec2118109038602c4048869b08e215fc2ce83070d4220a424c83ff077203ec1b4409184820892026c313010e0484007801902b6139c391804d092a0242026c3130099056e00c815189d61c7a090c065021f006435341098802003a043c0650c52021c31f810f003218dc090863910f210c408486228243006431b8117884621e2087c0650c52035e275863a810f139c31440658032021c14486370512048431c851b021e18fc17d82870c4a035c0d98623022e01940ad41218512043c31f84230a02099c3c5410f85120a1c312810f09c618ec31c812102ea189a090c51905f605742c6877b03c100a6014842f083a0482087c51905120bec1438625021e052c24686310c7a0d240e184890eca189c0a8815c821f0a24271863a81af035c31e4087810e043c1898179801e0fec06386b510520092087c019010e0c4c007810f036a19d2087c313001e0bec08787230e421ad438f824103de1a3a087c313001e1ad409f4087803218dc043810f0b4a1892043c10f0c4a0bec1fa863902f218fc04386230356094431541ab8cc2060405e81d282f30fd431c83f90c6206ac31180cd09c612cc31d410f8c7a043c31f82fb02f213d4246863b048207bc313410f8c7a0b8c31c82fb021d05e617d83f902f10b8e31e83f505f620a43bb86310c760b5e1a482f085a706d400742cd819e02f42f742b185ae0b54322429f8a360a7a0d5c517060101660d58058853f0fa446b425b86061c4212ac37d0ec1094617a8574848f0a9c1234223850e088a027c04f0d190486169812083c3145c3e8412f884604ba041c2d10d49009e0138082835f06bc0a441d589da1ab204ec1e109c10066276801881230a3c3dd40198122075424a846900320f04058824f04a2224c461809d109607341a183fd1052078c0444251812200640ea8509049f0a1c10a861683f3125414381a903f223e20eac09100320f040ea84e90e5e06d431d83310162037411c870103d216dc2c182788473126c1fe83b901120d8c3df88fa844b1a941124215893e209a0eac4e909ca1cc2048c01907820c4c0ea8091009a052c3ec404d891a12dc23a873f080202c43ec83b9009906fe173821481231b2c0ea801901220ff418981bf092602c41dc814b0e7e12dc2fb804d86d21364270804d0422089e113825e837f006404883c1037e052a048c4ed03aa0f043ec8090841b130c0714091812203a400c81d5078208e4350820d002e093c15082a50a45093e1e080e9041a005c128824f042a1942127c52301d20834127801684a30b9c17286510d16093e11d8246847300640ea83c10f7203a41e0820d002e093c15382a1042a08e2127c3c101d2083400b82f509d207d417382e50cb61a4c0a683ef0476200a106c2d1041a1ebc28084ff0736105c25680110012004c0db80d304e508e61508613049e140411c84fe849f109c263409189da02420b7c4eb0e0102460ea83c101221f640ea816f09d21cba0b7c4f705f605bc35087010482149c172868a848308ec458416f803213a424484010d560a241f1834903ea0b44172801702de1a4a0fac4ff0a020e6c25684170ad105be11d81c30e86205c0a3816f113902460ea83c10c5207d424684b7012211d211fc2a105660ac41c54239896a105c32a42258d021594280839b096a0892106c42b0419089620b885e840f06140c587630d2d075600c84e503aa18fc33e814b03ef1c140ebc0d10e690756272801909da1abc35a84e90e6107361bd825a838303a40a541bf81620ee41fe849910520d8c1b480fb11f6213c450418781a21a82089c65d02261a520bcc7a30c61))))) (q (q (q (ReplayFast.packedGroup 6 0x9c074805b0075026e01d802701d20196087805b90520a1c0a5404d85ea036a01dc03b00b60bec032802701560324091804d002e1cfc15081310e7e0a8406d80dd10f2026c2188658809b048c1e0873f04aa0a84056804d10e21e22064c0ab00b6045c03240ab8076016c17d8065004e02ac0648017019603941518111017d039637586a88193048c1e08255019202b2026c51b009a1962064c0dd0396026c32c40ad8c8e04c415b815c8157016c0728064809b037404d403b809a185c0138065009a016c0558123050e0bec05086ef015a005c0f7803b0a361c9c39480dd090a0d24412857f0b0216742da847d0a0e0f7201dc6eb0d2214c42c6803b05ce0912056c2d10f320602055c287049e0fd407d405b80b6013403280ad0f71026e0a680a70f29016e026861700b6013401380e9080a028202dc04d050e0bec0328027038a006438f872107d612141a4805b002e037441285310afe16042c6859d0b6a06fc23e83d90cae141c40a405b85a219840c08501073613fc30a841701360044252829c809b0bec0328027009a016c00b80ab01921cfc15080db022503ce32c86910476091a064c1170fb1016e02d80ab8cde0fac05581cb0ced02ae00c81170ce9016e02d87d90782045c06486a10dfe146c39f8255098a0a8432880ab0d15032608b81230782010439f887904aa1314150840b10e203cc28d86a90cb2032434840f390e20c6c2c885930a8e1704079811d014e1de432c411d8ef21aa2064c0a7031605d2055c18b02b5016e168873e809b0bec0328027009a005c064805b02de1a8202dc0c90032013402d86750a5a02ac33b80db91c2067a055c44d035d016e064805b0156032e28d80ca815702ac0ac80cb8d5202fe2758726815702ac163858d0ef613ac0cf872681571aa4128817b054a02aa02dc0410192006402680db02a20fd421183eb00b6051c0a683151016119c1d880bf09d6047432d80cb068a0f3205fc6ab0d5a05ec245834903b20b0a02dc01902a20fac020805b09d61cbc2448349023a027c07985430376171c05f83d6823b0fd42d788190f7e1d3c256856880b7108c18986ab10c6140402d8741023a0baa0a8c1510d4d036e02080c90f720fd421183eb01b6051c0a68463088214442f68595110605ec10784eb0d2603ac281420f89d6196a0bdc7530c8d036e211820f10c60c6a064c0c901b619bc0bd81ef8dfe146c375417b884605ec376878082f706fc123865081b70324112812302f619e433885f50cd619dc0ac851b088e067c39d85ed0bd6102c2ca85b50b821bb422a83110cc60ecc152831d046e19ec26083490d72110c1ee84cd01b505ee020822910e205ec28d87270cb20a9c02d81ef0d2108a617385e482f70104091887102f60a9c06e88ca844b03242268423037e1bb40d78221029a0a9c068882d04761a52110c0d10cb9083e21183f50b1a16443bd85470a2203cc220809f08c216bc40c83b7068a1d3c256800883ef1d643ed40c9838a03240fb851b040f006438e41f780321bac38e41c580321bf2064c0190cea1c7c02081ef0d1e0a9402d814d037e195a02dc23b05f20b0a026c04d07820324072825500b619bc35087010dfe19440c9851b03ed016e02680c901ca0f0412a88710246016c28d86770d521c9c32c81c50082064c041c0a702e9016e02680c901ca0f0412a88710106016c0fcc4eb0cf1016e1e0825500b613fc28087af095a215c0fb82fc80b7010415082d50636215c2c8815b1036196c02d82b08107020c1cd84ff0a0212b420d885e83ef0acc0ad4083854202ac04140c9809a0f041688355024609541cd84ff0a0221c4256841b025e004400483730026219428d83ad0082037411d80c8836712dc43c84f5078a11ca0d7c0e50ced05d62b8826282bb0a8438b40e587ea13ea055c6650d56122c020818f0365019603280270e6a037438283eb05f60d24336827880cb0194013817501ca02ac0ae80170246074c17a851909ce2094354875903520a1c2c6887b0cb20334138415d8246074c28c80e905f6037427386a903f205740de875a82bb06a4143822904da1a44167803a81570394013812301d20bec25c811311b202aa091c3eb07d21bfa089c6ff01a21ca2072c4e702ea0194013811301ca005c45e82fb049e0fd428c88250eb21dc42c685e710f60c6c2888647028e110446640e5849e048c15d80e50b3d048e1fa82fb0a3214c42c6831b028e0534323842508c611043ba40e581ca191a089c17507ea019401380e90626044c00b820705ea146409183f5104a234c3ac86430b1a2052091c2a907ea12343b288d30245044e0ba83f500ca009c074831303ee0ae415d820705420fd40ae811301a206ba0fbc3f501d20c4c0fb820785221dda0fbc3f50a3212343b288d30246190c17d814d0f11048e091869503eb034434541238a3208ec091870309f2197406e8041029a20e2091c2fb0476048c3f241af835e198a0bac31303ea021403281750032185c353417583ea009c00c86fd0e3a05d433a41f580ca009c3e5804d049e043a0e7c0190ce901960e7806503e313ac39841d385f6072a0e7c4e700c9056e0a680a70f4e0c6a05cc2f70d2d019605c86af00ca009c0e9867d050e0bec06e81cf0e56092415086f503f6056a0e9c0b903ee009a064c0c901e106ce11d875482b7) (ReplayFast.packedGroup 6 0x168423a83b90fea0da43f48211011a089a028c13500390126007801d89ea008c316801d0d9e012436b83f100721b6c06e834901a2049c33485b7050e14bc34e8085079e139c36e8431015e056a024c4f5004603cc143869d02be1e2c080401d89ea008c00e83b9009202c40a58369079e07942ae4049803a016c0af869c803b18b427a86d7003a012434e8287007219a436d80b1088e070c06e83690762014436a88dd0ecd01461f480dd088e008c07283cf0db2047420584311032192c294814f09fe114416885bb03ee1aca024c023010a0f4419d80c0803b032402486d7003a1a7427a802300a2079404283d1079e0d743fa88190201012636b801d09ea0124148401d8c5a13d401182870072111c06e83e90192014400f801d07a209cc36a83d909ca01fe2db86dd0a5e02f443f4023804601fc367849901b613d404b869d0262016c1438267007218b436b80b1016e0144064c08d00e60eec48340b781ba111c04f8367016e03341e5864b0a02053c07086dd0a8e145c20985bf004d02de1f486d5022e085a04bc07f0d9e03240428097016e0302064c07f0d9e13b436a80c90181036e03f86cf07f20ff40a6807f0d9e0fe436a83fd0dae100c31683df013e037406d86d90dce045e3cb814f09ca1b7443f873e81b701fc36783f902e901fe08b807f0db21234099800f0c5a04f427a86db02421b740688669050e036a09ec097027a1b62099c117001e045c03f86d9069a04cc24688a48267045c03f86d9010a1a74246834d004609a4317407f822e1b5c04f84eb0d3a04c431683f109d2037436a80cd0c9603842a181bb007201fc36d4117822e1b64099813582620442099c1330daa045c3b54133822e0fd4099834d01e60a1c34e84fb0201045e09a86d5022e040434e8131049e03ca0a8c1bb07d60374298850b07b904d609a824f0df504d633486fb026204d43164023804600840a886dd02b20574067817589d21b520aec1510dba0084011811102b1056e070864a82b31b643ea848d08f5054627286d5019e036a0a6c69d010b021436f413d879222fa072c5ff0cd204c4316809b01c904d606886da826716940794131851204c40bc86d480af007c02b4131801e1ad43b54127888e0f72091c41b0ae5043e0fe8243043102f605480e0815f02bc05386d50862192a04bc0bd0db2123408780970db904862468097896e025a05ec0bd022313ac34e410f817a036e273869c817b008413580bd01b6177c0d086d9019a031c079810f0221047627186dc8223138c28086dc821f043c271851d0db9043e19c844a81e719a4316814b01cb045436d40db817a187a065c4230799015e02b810281930fcc06440bb88360dca056c4e703e102ae1678287103e09b42b08614813b08bc0e3409581ba1e52044c4ad10c1013e00c8038809b07cc149403b8b3611d2014c41710f1009e1f487788033009c04e804d003200a419c812f0a0100a600c8027007600a404e804e80cb037406d404f8e56139c3544029804e00a40e4804d050e07ec3bf826d034e18d401a85f30572048201dc03b00320fe40588029093e013c24b80b703c613d2027c01900760fe40588029093e01341dc88290112013c1b1802b0092077c0f281e3066e138426f84a309a2132411681830176018a00cc02701d20bec06e80650032081c48181328033006401d8029009a08541438501073613fc20b860709621ee2032c01905f6009c0748029009a02b428c8065040e043c4818121050e07ec48581350de9019601d802701d2139c0324029812a00a402680ab0a0213fc20d84ad05fa0adc432408f87f2124c04740ab804e0254014804d09fe14042568121025d02560138029039e032c02682070a36006417d821b04760c3a014c029019603940134029804e00a40658095056a1aa404ec3e903a5026e1fc84930162023e19d836706c6023c028801d073d025601480cb0246009a014c03b012a0fe4055802701d202c4072802901360272072c72b0cfa1cd41f481c305f6037414c827c8053009c07482a90576005c17d80dd0052036e1f48132805300a432c409d804e036c088409b89260cec1b38363011e04dc0678050812b009c07480ad0a32006433a82fb01ba02ac4818095040d013604d82a10076009c079804d021e04c404e8121017d02761fc849f0139013601380e505420b4400b804d0136006401d80f30f4a1c72079c03b004e03a4189811d07f203cc24984f5034a02da079c09b0542009c07981310242026c05f40f381ca026c150802705a20b941738017009a03cc33b410f86260214087412389ce04c2072c09b054203943958121004d0396273803b023a039404d82a1004e04c41fc849309ea099405b411d81360a84013801902421c72072c02701360a84072811182421caa072c09b0542036e01380db09c6074206dc4e30e4d02b600c8722813b0cec27a80b11255026e01d802701d2026c0568493113e0ee40a584b7013a230a056c03b07fa026c06580b1015a108c3c580db024e228206dc03b004e03a418983b9009e04f2056c0b10471026e01d83fd015a032404d81f109ce026a065c027038200ea056c09b00321f2204dc03b07fa009c0748313013602b421183b9029602c43c1804f027a049c3c540ad813600ec1fe80ab015a03261dc80b10ccd02b648c86ae8157)) (q (ReplayFast.packedGroup 6 0xdda017c00308f100b6001830a8057000c0404025855e015a006c2bd03b5002e053837880070094001800d001601bc00c85df005e00ac1d683f9005a1a7c2ed402d80060034005806f0032177c01583ad00ba000c006800b005e00ac1d68031011e13ac2e1402b801a002c00185b9001a002c001802b0be600bc00c85df005a17bc300828d091a1d1c2e184eb0bb500b6006800b0006025a015c00b001a000c017859700de00ac02985ee8057003400580030032177c015802d07f60a3408180c709ce176a037c00b001a000c2dc402f805e0034001800b00de01e403b87910156170c052800d0006002c1cb809c815701bc03c807709d21e42052c4ed0bb5027627285f2812f165c029c0d1003500be00680030016177c00c85b8804b0034001800b004a177c00c8620804b126c017802b05161d4200fc0410b09006e01286ad003613ac397401b803e1b6c029801b0e5212341d5408b84661342029c0250d5a025c029801b0e5218f401286ad01161c841fa842300c2218c36280cb00721e2c1aa874f01ba1f6c04f82df0af61a5427587450e5e098c235818b106619ea045c02503a90186165850080a30b2402f816902c20c2c028405f864a0ca412e830a80bb0a3441b403f893a09641918329007e05f404e81ec807f04ec0458361007d008e12c849b051613d41ab832300ba04ec1858081045e08cc25384df06c2008a00dc0250d5a13ac00d405d80e61d2a00dc72f0036013c36d80250d5a017439a84b70182095c32e82ab0d890176150804f0db60094356861905820afc156865d0d2a1b1403080a500ba017c185829b0ba5029630c86db0976094c0878219014a21a200dc72f003619740558721009e1b6c3b680c1896e0b8427f40ab80361974397804f0db600943568083012f139c39a4083886212dc404401b8e5e006c381848f009e1b6c01286ad09da1c8430083f91066026a00dc04f0db60d34041867b09220a2c00d84f481070094356808309da1c82041c04f0db61234300863d029e013c36d80250d5a016c0c584e70d2a1cd416f873e80b70fc40208082804b0094029c04f0db500961418024808f0c0c022c4e500210096012863d008a0b7439a804707f6014a023c4f5091a138c397402581d2011416286c505ba1cd416d865d008e19ec04b872900b6037438184f9008202ac272872107ea00e4344809f004902ae3bb803907ea1a240548720812f00e4048c5170dd5011e24d84f500360fe40294045808e1cbc022872109ca1cfc39a405389ca1c82022c7b70efe06c40228274808f011c274872080a3092c191404784de1dfc06785d30f6e1cbc02384e30e69011e3f684ff0736106c2568556808b033c2e9401f80321cda00dc6190072006400e825901221ca400f801b008a0fec02580fd0e420c9c18584e500461cd411980d509a20dec1df40458032014c00e401f84b205f40f681c70fba08bc49083268037001c00d801f008a011c48d8405038e0f4c118805109bd02461d5874880a7096431e805300ca022c2b1408d86520c8c0b6830a80af0a54149810b021a1b8a008c28d0022012441b86fd00ae1c7c2468721075600e438e81cd088e00ec08f84b703c21c8a042c8fd11fd01b616e84e30e45015e33a828d106e1bf416b872080a30e441df4049851a0fec27a848d093200f4063828d07f613d42468049051a0fec01c84f5091a126401e8051079a120c02b84eb0d4219941a483070b9a16d403684e30d5d01b621186a907ce17c202bc6790e02070c3fe8349012215fa028c0c5068a0f2c3df838f0fce012402889190e61014602884eb0d5d014627586a90d42199418385c903c1012639784eb0d5900f648e83d1000a015a009c44700da1602008c01300220a341058259093606d401e839309be0efc039835f0096243201ec28d041606d438e84cb0e461c942238517093613d41ef86fd0e420d244364013851a082c00886fd0e42169412c849b036a1c941ef89130e3a111c1a480130596008c265886b0a29008e1c9892109be0c9c2e883be80270c8c194856f04662482008c28d01bd00261c380130012004419683cc803b008c00e86690db613c4024401d80460a3c24d84f3003900a601e815701e1008e01480230c5900a6014849b021213d2011c0230d3a057c06e80230d3a01443678029093613d41ef83f50dae1b7c36d844706920f742db852f0b061f6c35984e70dba0df4325807f814e0382011c0510d9e00a424d84f507be008c09886170c5a00e436c86db01ba0d2427486d507ea1b5c22381270b6e06ec2c185bb0fb61acc05581810c961b7428b876880a300a424d84f5004620a43da83f90dae18b436a80850d3a088c223808d09ca01fc3b34029812e1b6c33486cf018200a424686d9022204c402840c189de1b6c0248668812f1b6c33484990093012434e81310c5a045404b80490d3a070c098862d00520fe41fe86d50dae033432580c10405033606e80bd0a861d6413d40c181fe201205bc4890259025e024869d026218b40148097095a13fc27e82e7022a02be1fc83fd086d025e024869d026218b401486dd01a21b3c1fc84e50da90236279826e8093012401481090d9e0146068862c809300a41fc83fd010900a600e81310d3a040402886d9039a012405884f5003a0a3c011878b005221e43ea873f0fb2) (ReplayFast.packedGroup 6 0x37406284f50e4a036433a825909be1f6c3b885e702060d5c01f81330219040e16e872303c2038430b813e81b70314353828309ea0f7c39280df0d7e0c0c008863701ba036433a8259064e137c3ed82990219036635382830e4a0c0c008863701ba13d41ef801b01820a6409240c58d4e0a0c27a801b0e4a031406d867501be1afc181801101b218da06fc2c500be0c8c0cd802e8183030407080870c6d036e14184f507be1c9412c8323064e0b7416281470e461afc18180110c6e03743ed85810ee2152c2f380f103c200cc08e81210fba00aa062c4cb0d4e0a0c27a872500360bbc0458011094618dc06e80d90cea096427080c50dfa185c09983490e3e042c242802d08fa1afc2e785830fb5031600882590c6e1c9403280c481b303741ef80d1024a1bf42c080e10b6a111c1ec40cb845600aa062c49d0295030607d84f4817f18dc1f4807f01ba150c0dd83d9088e1c92012c1150e79002e0058024814b002c44640a18016036204bc30303861bca035c47104f603743154069809e1a12011c1a90371002e00580230df1002e24c800b074a0e9c1d180c500720f7c436400b80d6002c38a80390a2e008c37c806781c21812011c01b00ce1c241d283a707460f8c02180690b6619c42ce8489004501ae06f80970d4501a61a680df0d46019c384801b0c2e032a033c0df0d4602841b7836d06d601ac0348067074a0e9c1d180a50df200e400d83e70d6e1ae40608489029900f606383fb051200f2052c00b0e2a037c35180a50c6602fc271870e817f031c1fc8136814b006c05083e907f20e941d180dd07ba16cc2ce80c5090602fa050c0a501e6031406f86a300360284338849901b60a24063803c81b71be40688632818b037c35184f5012f025c01c40a581e6037c01c848d0d4613d404bc01905061b42005c01b00161a8c052809701b6126437c83e70189036e04b801b00161a8c06283df07d213d41448632818b006c04b80c5017e17342da80db0e12002c35183a507460f7406e863305120fec06386050079036e1d283a307c20f5a062c0c50e12036c274870e81b7006c1d283a3012e031438483e107ae06ec2dd800b0d460dbc1b6836b00d601a403383a10e7e0e5c17386d103fe054c09c40c58036002c35180c50e1e121424386f90f4a19c2062c01b00161a8c052c039072e036a04bc0a5009e1b4400d800b0d460b7414180970c6603ec08884f5000e135c19440978036002c351836f06da0dac035806900ce040c1ef80e101e61be438480c5012e053633886170319040e00d800b0d461b4414182dd09ea207427f87ed08da03fc38784e90e11029638c801b00161a8c00c86d105ba0a0c2808117020602941a5414b82121382012c2af0049007e244801e80530fc40144145889a05da09ec44d087504d62268434826711342024131889a0efa097c44d0871001e2328006825b119c003412182e6001a08ec165000d045e20b8006822b1054003411388b6001a088c171000d043e22e8006821b117c003410b877a001a084c3b9000d040e22c80068203109c00340ff8846001a07dc401000d03ce1fa800681cb05ac00340e187fa001a06fc00b0035032e04b870e8017139c00540c380ea005a005c00b01861be406583eb0c65032e06f80cb00720eac06d40cb81be030c37c800b07be1c5406583e30e11032e21180cb04260d9206fc0c30df2002c1f380068187030c24c80390bc6036e00c86d08187002c1ef8633093213d401c80190da20f941458709013613ac3874097874e0e8c1d0848506660d42005c00b012d030624280be812f13b4384402383861202005c7190e2a025c06080070746003c06183fb07f218cc37c80c50ce2008c17080dd02a2194c2a1800a818b0e941d183a10082122442340c391c619c40e184eb0e1e12dc12b86bb0c9211c400986f881830e941d383f508461c6400c86d100c21aec18185150bda160c3fe80c0812f1c5404b80070e32108c1fa83a500321b4403086bb04b6070c060c67110660a2c24a80fa812f025c06085ba812f025c38a40c18ef6149401c4097874a0e84227840b10fa13ac38780c10ca6054c0a786d1012e18ca060c7cf001d02fe1d183a708f9003e027801c800f003c00386a8813b0664140827080a30b6c2b04015858a0232007c4e700a1001e04e8639001e0a243d480bf000e005205fc09d0c72003c14480c304dd001e04e8639051220dc05f80070512031c1fd827103422472007c09d0c72014401c800f058a011c00b409d813a02fe38e84e500a1027604e872709c60142055c3c904e1027604e83f90c2e02741fc81130ced027639680190dae0a0c3bb405180a21b5c00c872c80a30144354872b05ba1cfc04e87070e3902960a28324813b027402886a90e560b7419c812e813b014435487ed0e5501360b1802e804b013401240518c061cac3968051025e21e405f409787f6180410983cc80a3025c028821e812f02fc258864880a3006436b86ff00360d24028863907f6180414684830b4a19dc0e184eb08fe1c9c2e784b10b06095c238801680a3006436b81130cee02fc258849508e60f1441940038006014202fc00300bd00fe001803e8047000c011408d80060232047c00303550206001856e80eb000c03a4079800612ba03bc003094101be001838080af000c1c140318006))) (q (q (ReplayFast.packedGroup 6 0x17e26f8393006b134c098400985060b6445380090166059c01a812f023a00ac087811300ee0c8c00d82ef045620742eb826f073a06140d181ad01ea0d1c0cb81550d96017c13f403585b221340728911025209d40d680608013229c14182d9109a08043bf800901ca03dc1368017035a0bdc2dc80910bdd002614182d9114e094c19182ef0efe0804426820500da033c16683c7001213d4090801b0182018c0c2803500be12641d6406d85060b641374009819e0f1c0044061806201bc09a403d803600f4314806d00c2126c0688664807b00f4355807d07f6038a030c03d0d561ac400c869d00c218a430080e280c31ac400c869d00da00f4355806101a2199447180f301c5018635880190d3a00f4355806d090a0d3422380d101ba082433286bd09960a2c12c81bd09be0e4c1af8130807b01b435880190d3a123403080c707be03ac145801b04b20d2401e862901ba049c2db852f0b061f6c00b80750c8e053c078803303da06f413d403d8d62006434e848d0c021a9c01e850881d71ac400c869d091a01b41a680eb0c5218043ec85090d4d03ae332805300d9031e35880190d3a1234063806c80c31ac400c869d091a01b403080c791c613d4332828d00a618a2030c6b100da03ec07986290d4e037400d81e90b6e01842c187db0d35018606385090d62006434e825700c2045c43987c4818f1ac400c869d088e13943b386af0b6e0b2c29780bd025501b635880190d3a1a8403680c707f2038431486a7088e03ac35584e501ba1d9c35785b70a5e160c05e87db0c8e005c030890904ad03ae03686a107f2038e27486a6818f1a84201806c817f094c01140b7885a210a049c07102c6050c042407d8d62006434e828d09ea2464357807d0606005c165825709aa023203ec6ab00321a74274801080db01b4027869c80db1a84471866500ba18a424c801b007202c40368093021101a62db85830141019606e80a08083199431484e512321a9c04d8186804b009400686d4804b1f3c00e4023816e010434b8025004601f434080690cc6046414386850072145c3758065002e027617780de80d31a3c034807d0d020a0c04e80450d1501f6020807c813b027400d40b78082139434b40a1838609ea020c04100d101161fc86048083011434082dd00821a4c27f85010e26106c0634045824601060128023008a19140a78041092a00e441983df05da1a0406e80a70f2a0bbc181801700c20b2c12b88550229010602083970d01010601180450c8a00940748041013613b405f40418cc6123401180a7004a1a1c345854d0a8615243ac852b0a7e006c1f8804108d212240e187fd0ff214f405b821d030a06240c880a106b203ac429404585c213fc280841f0229009600d802501e61a3c070868b0046034427486630d26185c1844025804a1a4c02280c789d21a3a022c0450d2e01a407f87ed02461a02012c069008a1a5c0928115022e1fb434084ed0d1e0094063868b01c613d2092c0450d2e01a406484ff0d1e0b74184411589620832063c4c3018d038e034828b0cc602760688022808b0114331849b00d20a2c27a80f3013901160118053008a1a2c07081090d16072401180e9016201b2022c023003612640fa403d851a20dc3ec40238c4e038c01e868f0046198c34c80190d0a011427480ea81c71a5c01e809d89ca1a3a01ec627013a12642468693007a13ac3404045851a095c0228682818f12c423580e308360f3204ec60100d1008e24d802280b303fc1b24023851e008c10584f507f6045434740238d2e138c34b8693024a01a401180590b16027427280c70d1d049634b84e70d01048e27586928233006434c4045906e072434c801906061a140088049008a1a5c08ac7d909d21a4a022c30300320114342410d89be1384251808a8013015c0378031027a002205dc4ad0175040e165863704ae140406dc4ad02450366088832681a70a5c14e830d0231032e0ca886680470a1401140c981fe13f2062c49f01c213d203cc28106460c9408e8078818304ec06540b3801a02cc36a402b823a048401540b380321c9201fc35b0fed003601f800d051a0a2c00d86370cea1c94049c44701ba0fa40e187bd04f500fe00d800d051619d41468637007e02c427880d10dfa021e084806d86c60da406481ea807f0384043400d80360054392800d00220bbc18186bf007e0c8c16587c8807f0034008872506061afc1778015005e139c0b189230e45003601f82ef0c6e0054392806d0cea0c0c35f80030cae02cc006868f04a60772006c1c311d20032036c2ef002a1c9412c832306061afc16587ca807f18dc392803f0cea126c27a806d0dfa00fc33a849b09ea0f7c31b8349104a0374336403f8c6e1c9401f849909ea01b603280e0807f18dc00a86fd007e1c7c0c9805e807f123427a813301810056353803f091a1c7c036803f09321bf424d86750d4e0a0c00d801506460bbc00880d10c6d017e0e1801f0af209da00ac0150d7e00fc246871f093619d4241801b0e4a08d4129868f031e025a00ac03f09321bf424d8675091a1a9c141801b058a2074001805f04de0614010809f002a094c017875702c6034a00ac147058a0c8c00a802d0c6e048447b8811003d00fe3538283018a036c01f86bf058a00b402f825d0126137a01fc6a70506036c17780110c6e) (ReplayFast.packedGroup 6 0x13c00e811f03c22404177801701be139c020400d809e00740068001000600e403188e301e60062006c00109c6006c01c80010012145c002834d009e0074001800d00f613d4099802300a2007c0a7841307e20d2406e80270b62049a011c0210001007e1f8834d0c860d2406e825900be049c265850c801b0014001806f001200141a68003009e007424684f5026600e400084e7007a007c0c2800c803f02ac23b400d8386007c2af87590ffa02740354009800a013c00e800300120034079801b09ea1234011806f00f5008e27180008043139c01e400989ca0002002c001009e0074002860507f20062002c06d00030004033804f003a000c00488e300360014003c02b0cf90016027801d0012001c234800100ce016400240158056006a004c001009e0074079800d09d2001e0008067009e0074001801b000e123427a80f3001a1f6401580770cf9001e00080670e02013c00e801b0e62008432d8007000601ba003c04f003a006c001863b0cf201ec4718259018a0f7c0798701001a03740f48349015216dc077852f006603b40f6890f028e08bc1934001809e00740018039001200040068007002a18ec1f680210cb6053c054805680430b8419f808909fd0056027801d091a1f6443c873f096e13d41708473015e00fa003c04f003a000400680390036000c31f83ed01ba111c03e83d900d219f2000c04f003a002400d80390006001c31f87310c361bc424683e909ea0fe40e680dd0e0a00ac1a4867d024e185c12c80350b6e00f4011852f0b0609e40a3802901da09ec052803701460002003c0090036000c0168015000e13d4302848d011d001e004802d002a013c00e87cf00060fe401080eb09fa12dc447863b0e021fb4003402187f2002401680150036000c20d83c501120082003c03d0316001a010c4ef08e6023a00ac67900f606ca004c039009e0074004801509d200340108045009e0074006802d003619bc1a483e901ba049c2db852f005e10b425e85050fda190c03f803c805f1f3c321807f007a0b743f680bb09fd00b6027801d0006126c471825907f21f3c05b8035004601cc06a4021809e007400d8015001200e433e849b04b201d42238705090a01841044015809e007400180148013013c00e80030012005631f84e90c6e0304005c4eb00790026004803d009e0074005860507f20046276800c8017002401e805308d205ba004c05308d200e4027801d0006002400d80210236005401684990c121b840088017090e063c0e180650606025c2bd857f047a161c29580cb001500b627a83f90e0a182c1e387ec802b0084027801d0036098400a81c301990086027801d003609840298039004200540328447117100860e48039009e0f0405e8025008a1942008c1c9058a1fcc137802b020a008407c80e502fe034a003c14f057a016a001c00f0006123402e828d0c02003400d84f50fb203ec01c81cd002200b433e80070e0900b6001848d0c020066272800c8023096401a802309be020407e87dc8007000c24d828f0072006400e805d11c6096407d80110062020412c890f0046012c098837b01160e4a008c00311c603ec12c805d09360a3c008832701fa1f7402f40118006238c07d825900ba126c147823300bd000e001805d001d000e01680170006003c0088733008e1cc2008c02d002e000c00784e30e7213a41818010805b000c007828d005e0134046825d005900be16280908007003c1468003009200e41778303002e0b2c0264003801e006c001800d019e1ccc3808679000f12240e18447069215f4021400589d20032001c00f01f60a3408884f5005e036419482ef0092001408585d1000e04b400182cb080e1d3421e808b09b9001614680fb09ea00bc06c811100e20214073800500aa0262038c07102820212017c111005e135c0498006809b0c94026808c811f01bc380407b891a126c33c406f81a218ea018c28d0185008e08683268013002405984e90046003c14180c9020e00c407480f101b618ec05a85c28047003c14180390046002405983ed0062027c07b814700af111c06e87968063003c14180c904dd0026004807b01fd002601180f501b6038c007828301920024100877f011e02e42dc806f0062015c2f7856107be145c32a814f0826111c39d82ef017e0c8a07ac04f003a03a6064881c805700ac31f40798ca20884311402b81a21c12011c023001e0324015810701fe002403c80cf89d202ca03cc0f3011d00ae027801d00460324137802300ce008c01580790cf21c0406781490c75033e08880f480f3008c078402b8192033c03c80e9065200ac2c4822f03cd008e0278283003900260048022820f21340114105840a1d5a07fc7af004503de451802281eb229c01140f18bae008a075c85b004503a6126802281cb08140db40e3833a008a06dc1ad0045033e0d1802281930b640114099820a026408340c7896e0322061c081064d030616e87ed01b613fa03dc2e5004501ce039807b028902f633e80190dba075c38283f901d2026c3028283012302b401e407d80ea13a439880778c2e13b401e40758516127c10584f50c7e0f7c1fc80dd0e4600e422383d90b6e14bc2c180bd0fb6030c32f406d89ce09fc01e406389ca18dc145849b04b2006c47183f90c62139c31486170c76121435c80618996)) (q (ReplayFast.packedGroup 3 0x196c0008283001500360008283002200f2003c001050600f41458005000619fc312800d0cde0fc400380090cfa12dc39f825705c2005c3218303029e029c04a400980120002006c00700020a2c0018283007a026c008400780020a2c14181f900790016007800d000e12640588004800f00340038001050600f40fc80010036001c141803d02de0004141803d000613ac037400d80020a2c00740078002000c246804f003a0a2c00d80b1000a00341418021000d0036246804f003a000414580b1000a12dc43c80c7020200ea002c003000900261418020800b03840434001803600e400180010012145c002800d088e) (q (ReplayFast.packedGroup 2 0xc04d80050106001c0048014800b003400380010516000c005809b00f2002c0008007050600f400280130022006a009c00d00020a2c001809b0782001c141803d000a190400d86310386004c035810309ce00aa005c001050600f4001800b01ae001c00d8001050600f4002801181ba01fc3c980a08017) (ReplayFast.packedGroup 0 0x78001050600f4006800500060f0418980250159000e00680010516))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1723844 : (runProg 6 (evenMask 217) (s1723844,get4 s1723844 0) p1723844).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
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
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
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
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h27 h28 h43 h58 h120 h122 h123 h124 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u127 := (R u124 (R u123 (R u121 Z3026 121) 123) 124)
  have u115 := (R u124 (R u123 (R u121 Z3027 121) 123) 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1723844 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z1072 u69 69),(R u124 Z2268 124),Z3908⟩,⟨(R u71 (R Z333 u69 69) 71),Z1431,(R Z2619 u59 59),Z3999⟩,⟨Z595,(R u27 Z1564 27),(R (R (R Z3207 u122 122) u125 125) u128 128),Z4108⟩,⟨(R u65 Z849 65),(R u101 Z1898 101),Z3578,(R u65 Z849 65)⟩⟩,⟨⟨(R u65 Z69 65),(R u71 Z1158 71),Z2366,(R Z3938 u127 127)⟩,⟨Z441,Z1500,(R u37 Z2710 37),Z4022⟩,⟨Z676,(R Z1632 u28 28),Z3321,(R Z4135 u115 115)⟩,⟨Z899,(R u37 (R u7 Z1962 7) 37),Z3660,Z899⟩⟩,⟨⟨Z161,Z1199,Z2382,(R Z3959 u127 127)⟩,⟨Z479,Z1519,(R u120 Z2795 120),Z4058⟩,⟨(R u71 Z748 71),Z1758,Z3390,(R u71 Z748 71)⟩,⟨(R u27 Z922 27),Z2117,Z3762,(R u27 Z922 27)⟩⟩,⟨⟨Z293,Z1288,(R Z2482 u128 128),(R Z3979 u127 127)⟩,⟨(R u43 (R u27 Z512 27) 43),Z1542,(R (R u120 Z2911 120) u128 128),Z4079⟩,⟨Z787,Z1862,Z3510,Z787⟩,⟨Z1007,(R u43 Z2224 43),Z3880,Z1007⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1092,(R u101 Z2311 101),Z3915⟩,⟨(R u71 Z362 71),(R u124 Z1436 124),Z2657,Z4004⟩,⟨Z599,(R u27 Z1572 27),Z3220,Z4114⟩,⟨Z866,(R u37 Z1906 37),Z3596,Z866⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u71 Z1167 71),Z2370,Z3942⟩,⟨Z453,Z1504,(R (R Z2748 u113 113) u125 125),Z4027⟩,⟨Z691,(R Z1658 u128 128),Z3333,(R Z4148 u115 115)⟩,⟨Z905,(R u101 (R u71 Z1988 71) 101),Z3690,Z905⟩⟩,⟨⟨Z183,(R u120 Z1215 120),Z2392,Z3964⟩,⟨Z483,Z1529,Z2804,(R Z4064 u127 127)⟩,⟨Z761,(R u43 Z1773 43),Z3436,Z761⟩,⟨Z970,Z2158,Z3787,Z970⟩⟩,⟨⟨(R u7 Z315 7),Z1328,Z2541,Z3984⟩,⟨Z546,Z1546,(R u58 (R u57 Z2954 57) 58),Z4090⟩,⟨Z798,Z1869,Z3521,Z798⟩,⟨Z1018,(R u43 Z2230 43),Z3884,Z1018⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1113,Z2342,Z3922⟩,⟨(R u71 Z368 71),(R Z1441 u91 91),(R u120 Z2686 120),Z4010⟩,⟨Z628,(R (R Z1605 u91 91) u127 127),(R (R Z3234 u59 59) u61 61),Z4121⟩,⟨Z878,(R u101 Z1933 101),Z3616,Z878⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u71 Z1174 71),Z2374,Z3948⟩,⟨Z457,Z1511,Z2784,(R Z4033 u127 127)⟩,⟨(R u7 Z707 7),Z1712,Z3341,Z4156⟩,⟨Z910,Z2011,Z3719,Z910⟩⟩,⟨⟨Z188,Z1222,Z2457,Z3968⟩,⟨Z487,Z1533,(R (R Z2858 u115 115) u127 127),Z4068⟩,⟨Z772,Z1839,Z3445,Z772⟩,⟨(R Z991 u28 28),(R (R Z2167 u105 105) u122 122),Z3823,(R Z991 u28 28)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z1338 u89 89) u122 122),Z2586,Z3988⟩,⟨(R Z571 u28 28),(R u27 Z1554 27),(R u124 (R u123 Z3087 123) 124),Z4099⟩,⟨Z803,(R u37 Z1885 37),Z3564,Z803⟩,⟨Z1025,Z2241,Z3897,Z1025⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1126,Z2359,(R Z3930 u115 115)⟩,⟨(R u65 Z415 65),(R (R Z1496 u89 89) u125 125),(R u124 (R u120 Z2690 120) 124),(R Z4016 u127 127)⟩,⟨(R Z647 u69 69),(R Z1628 u28 28),Z3268,(R Z4130 u127 127)⟩,⟨Z892,(R u101 Z1938 101),Z3635,Z892⟩⟩,⟨⟨Z157,Z1187,Z2378,Z3953⟩,⟨Z472,Z1515,(R u120 Z2791 120),Z4053⟩,⟨(R u71 Z736 71),Z1750,Z3384,(R Z4167 u127 127)⟩,⟨Z914,(R u120 Z2054 120),Z3756,Z914⟩⟩,⟨⟨Z264,(R u120 Z1226 120),Z2465,Z3973⟩,⟨(R u27 Z499 27),Z1537,(R (R u120 Z2906 120) u128 128),Z4073⟩,⟨Z777,Z1844,Z3456,Z777⟩,⟨(R Z996 u28 28),(R (R u43 (R Z2193 u41 41) 43) u59 59),Z3866,(R Z996 u28 28)⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59),(R (R Z2592 u113 113) u122 122),Z3993⟩,⟨Z586,(R u27 Z1559 27),(R Z3182 u61 61),Z4103⟩,⟨Z809,(R u101 Z1891 101),Z3572,Z809⟩,⟨(R Z1049 u5 5),(R u124 Z2263 124),Z3902,(R Z1049 u5 5)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1073 u69 69),(R u124 Z2269 124),Z3909⟩,⟨(R u7 Z339 7),(R u124 Z1433 124),Z2647,Z4001⟩,⟨Z596,(R u27 Z1566 27),(R (R Z3209 u122 122) u125 125),(R Z4109 u115 115)⟩,⟨(R (R Z859 u89 89) u113 113),(R u101 Z1899 101),Z3579,(R (R Z859 u89 89) u113 113)⟩⟩,⟨⟨(R u65 Z70 65),(R u71 Z1161 71),Z2367,Z3939⟩,⟨Z443,Z1501,(R u101 Z2729 101),Z4023⟩,⟨Z678,(R Z1654 u128 128),Z3322,Z4138⟩,⟨Z901,(R u37 (R u7 Z1971 7) 37),Z3663,Z901⟩⟩,⟨⟨Z164,Z1210,(R u43 Z2383 43),Z3960⟩,⟨Z480,Z1520,Z2796,Z4059⟩,⟨(R u71 Z749 71),Z1760,Z3432,(R u71 Z749 71)⟩,⟨(R u27 Z926 27),(R Z2139 u41 41),Z3763,(R u27 Z926 27)⟩⟩,⟨⟨(R Z295 u69 69),(R (R Z1309 u25 25) u28 28),(R Z2484 u128 128),Z3980⟩,⟨Z520,Z1543,(R u58 (R u57 Z2951 57) 58),Z4080⟩,⟨Z790,Z1865,Z3512,Z790⟩,⟨Z1010,(R u43 Z2225 43),Z3881,Z1010⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1097,Z2329,Z3916⟩,⟨(R u71 Z365 71),(R u124 Z1438 124),Z2663,Z4005⟩,⟨Z602,Z1581,Z3221,Z4115⟩,⟨Z875,(R u37 Z1907 37),Z3613,Z875⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u71 Z1169 71),Z2371,Z3944⟩,⟨Z454,Z1506,(R u120 Z2780 120),Z4028⟩,⟨Z700,(R u37 (R u1 Z1666 1) 37),Z3335,Z4151⟩,⟨Z906,(R u101 (R u71 Z1997 71) 101),Z3696,Z906⟩⟩,⟨⟨Z184,(R u120 Z1217 120),(R (R Z2434 u107 107) u127 127),Z3965⟩,⟨Z484,Z1530,Z2806,Z4065⟩,⟨Z768,(R (R Z1817 u107 107) u115 115),Z3437,Z768⟩,⟨Z971,Z2161,Z3789,Z971⟩⟩,⟨⟨(R u7 Z316 7),Z1331,Z2579,Z3985⟩,⟨Z557,Z1547,(R u58 (R u57 Z2955 57) 58),Z4091⟩,⟨Z800,(R u37 Z1873 37),Z3524,Z800⟩,⟨Z1020,(R u43 Z2232 43),Z3885,Z1020⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1121,Z2345,Z3926⟩,⟨(R u71 Z369 71),(R (R Z1469 u25 25) u61 61),(R u124 Z2687 124),Z4011⟩,⟨Z631,Z1606,(R Z3236 u59 59),(R Z4123 u115 115)⟩,⟨Z879,(R u101 Z1934 101),Z3618,Z879⟩⟩,⟨⟨Z141,(R u71 Z1175 71),Z2375,Z3949⟩,⟨Z459,Z1512,Z2786,Z4050⟩,⟨(R u7 Z719 7),Z1726,Z3359,(R Z4157 u127 127)⟩,⟨Z911,Z2029,Z3721,Z911⟩⟩,⟨⟨Z189,(R u120 Z1223 120),Z2458,Z3969⟩,⟨Z488,Z1534,(R u120 Z2888 120),Z4069⟩,⟨Z774,Z1841,Z3446,Z774⟩,⟨(R Z992 u28 28),(R (R Z2168 u105 105) u122 122),Z3830,(R Z992 u28 28)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z1339 u89 89) u122 122),(R (R Z2588 u113 113) u122 122),Z3989⟩,⟨(R Z572 u28 28),Z1555,(R u124 (R u123 Z3088 123) 124),Z4100⟩,⟨Z804,(R u37 (R Z1888 u5 5) 37),Z3568,Z804⟩,⟨Z1028,Z2260,Z3898,Z1028⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1127,Z2361,Z3935⟩,⟨(R u65 Z418 65),(R Z1497 u125 125),(R u124 (R u120 Z2691 120) 124),Z4018⟩,⟨Z652,(R Z1629 u28 28),Z3274,(R Z4131 u127 127)⟩,⟨Z894,(R u101 Z1939 101),Z3652,Z894⟩⟩,⟨⟨Z158,Z1193,Z2379,Z3954⟩,⟨Z473,Z1516,(R u120 Z2792 120),Z4054⟩,⟨(R u71 Z739 71),Z1752,Z3385,(R u71 Z739 71)⟩,⟨Z916,(R u120 Z2056 120),Z3758,Z916⟩⟩,⟨⟨(R Z270 u5 5),(R u120 Z1227 120),Z2474,Z3974⟩,⟨(R u43 Z500 43),Z1538,(R (R u120 Z2907 120) u128 128),(R Z4074 u115 115)⟩,⟨Z778,Z1855,Z3458,Z778⟩,⟨Z997,(R (R u43 (R Z2194 u41 41) 43) u59 59),Z3868,Z997⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R u27 (R Z1365 u25 25) 27) u28 28) u59 59),(R Z2593 u122 122),(R Z3994 u115 115)⟩,⟨Z589,(R u27 Z1560 27),Z3204,Z4104⟩,⟨Z811,(R u101 Z1892 101),Z3574,Z811⟩,⟨Z1054,(R u124 Z2265 124),Z3903,Z1054⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1076,(R Z2271 u107 107),Z3910⟩,⟨(R u7 Z341 7),Z1434,Z2650,Z4002⟩,⟨Z597,Z1569,(R (R Z3210 u122 122) u128 128),Z4112⟩,⟨Z864,(R u101 Z1901 101),Z3589,Z864⟩⟩,⟨⟨(R u65 Z71 65),(R u71 Z1163 71),Z2368,Z3940⟩,⟨Z451,Z1502,(R u101 Z2736 101),Z4024⟩,⟨Z685,(R Z1655 u128 128),Z3328,(R Z4139 u127 127)⟩,⟨Z903,(R u37 (R u7 Z1973 7) 37),Z3670,Z903⟩⟩,⟨⟨Z179,(R u120 Z1212 120),Z2385,Z3961⟩,⟨Z481,Z1527,Z2797,(R Z4060 u115 115)⟩,⟨(R u71 Z751 71),Z1761,Z3433,(R u71 Z751 71)⟩,⟨(R u27 Z932 27),Z2154,Z3764,(R u27 Z932 27)⟩⟩,⟨⟨(R Z296 u69 69),Z1325,(R Z2486 u128 128),Z3981⟩,⟨(R (R Z544 u91 91) u107 107),Z1544,(R u58 (R u57 Z2952 57) 58),Z4085⟩,⟨Z794,Z1866,Z3515,Z794⟩,⟨Z1013,(R u43 Z2227 43),Z3882,Z1013⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1102,Z2330,Z3920⟩,⟨(R u71 Z366 71),(R u124 Z1439 124),(R u124 (R u120 Z2684 120) 124),Z4007⟩,⟨Z605,Z1582,(R (R Z3232 u59 59) u61 61),Z4119⟩,⟨Z876,(R u37 Z1912 37),Z3614,Z876⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u71 Z1171 71),Z2372,Z3945⟩,⟨Z455,Z1507,(R u120 Z2781 120),(R Z4029 u115 115)⟩,⟨Z701,(R u101 (R u65 Z1692 65) 101),Z3337,(R Z4152 u127 127)⟩,⟨Z907,(R u101 (R u71 Z1999 71) 101),Z3708,Z907⟩⟩,⟨⟨Z185,Z1219,Z2435,Z3966⟩,⟨Z485,Z1531,Z2817,Z4066⟩,⟨Z770,Z1818,Z3439,Z770⟩,⟨Z974,(R (R Z2164 u105 105) u122 122),Z3791,Z974⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R (R Z1336 u89 89) u122 122),Z2580,Z3986⟩,⟨(R Z569 u28 28),Z1550,(R u58 (R u57 Z2956 57) 58),Z4092⟩,⟨Z801,(R u37 Z1879 37),Z3531,Z801⟩,⟨Z1021,Z2236,Z3886,Z1021⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1123,Z2356,Z3927⟩,⟨(R u71 Z370 71),(R (R Z1470 u25 25) u61 61),(R u124 Z2688 124),(R Z4012 u115 115)⟩,⟨Z635,Z1626,(R (R Z3237 u59 59) u61 61),Z4128⟩,⟨Z880,(R u101 Z1936 101),Z3619,Z880⟩⟩,⟨⟨Z155,Z1182,Z2376,Z3950⟩,⟨Z469,Z1513,Z2788,Z4051⟩,⟨(R u7 Z722 7),Z1735,Z3373,(R Z4160 u115 115)⟩,⟨Z912,(R Z2034 u56 56),Z3722,Z912⟩⟩,⟨⟨Z190,(R u120 Z1224 120),Z2460,Z3970⟩,⟨Z493,Z1535,(R u120 Z2898 120),Z4070⟩,⟨Z775,Z1842,Z3452,Z775⟩,⟨(R Z994 u28 28),(R Z2169 u122 122),Z3854,(R Z994 u28 28)⟩⟩,⟨⟨(R u71 Z322 71),(R Z1340 u122 122),(R (R Z2589 u113 113) u122 122),Z3990⟩,⟨Z583,Z1557,(R (R u124 (R Z3104 u122 122) 124) u128 128),(R Z4101 u127 127)⟩,⟨Z805,(R u101 Z1889 101),Z3569,Z805⟩,⟨Z1032,(R u124 Z2261 124),Z3899,Z1032⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u7 Z1137 7),Z2362,Z3936⟩,⟨(R (R Z436 u89 89) u105 105),(R (R Z1498 u89 89) u125 125),(R u120 Z2692 120),Z4019⟩,⟨Z653,Z1630,Z3280,Z4133⟩,⟨Z895,(R u101 Z1940 101),Z3656,Z895⟩⟩,⟨⟨Z159,Z1194,Z2380,(R Z3955 u115 115)⟩,⟨Z476,Z1517,(R u120 Z2793 120),Z4055⟩,⟨(R u71 Z740 71),Z1753,Z3386,(R u71 Z740 71)⟩,⟨Z917,(R u120 Z2057 120),Z3759,Z917⟩⟩,⟨⟨Z287,(R u120 Z1228 120),Z2476,(R Z3975 u115 115)⟩,⟨(R u43 (R u27 Z503 27) 43),Z1539,(R (R u120 Z2909 120) u128 128),Z4077⟩,⟨Z779,Z1857,Z3469,Z779⟩,⟨Z1001,(R (R u43 Z2195 43) u59 59),Z3874,Z1001⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R u27 Z1366 27) u28 28) u59 59),(R (R Z2615 u49 49) u59 59),Z3997⟩,⟨Z590,Z1562,(R (R (R Z3205 u122 122) u125 125) u128 128),Z4105⟩,⟨(R u65 Z840 65),(R u101 Z1895 101),Z3575,(R u65 Z840 65)⟩,⟨Z1058,(R u124 Z2266 124),Z3904,Z1058⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1087,(R u101 Z2304 101),Z3914⟩,⟨(R u71 Z361 71),(R u124 Z1435 124),Z2651,Z4003⟩,⟨Z598,(R u27 Z1571 27),Z3219,(R Z4113 u127 127)⟩,⟨Z865,(R u101 (R Z1904 u69 69) 101),Z3591,Z865⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u71 Z1165 71),Z2369,Z3941⟩,⟨Z452,Z1503,(R u101 Z2742 101),Z4025⟩,⟨Z690,(R Z1657 u128 128),Z3331,Z4147⟩,⟨Z904,(R u37 (R u7 Z1974 7) 37),Z3689,Z904⟩⟩,⟨⟨Z181,Z1213,(R u43 Z2388 43),Z3962⟩,⟨Z482,Z1528,Z2799,Z4063⟩,⟨Z758,Z1763,Z3434,Z758⟩,⟨(R (R Z969 u91 91) u115 115),Z2156,Z3784,(R (R Z969 u91 91) u115 115)⟩⟩,⟨⟨(R u7 Z306 7),Z1326,(R Z2487 u128 128),Z3983⟩,⟨(R (R Z545 u91 91) u107 107),Z1545,(R u58 (R u57 Z2953 57) 58),Z4086⟩,⟨Z796,Z1868,Z3519,Z796⟩,⟨Z1017,(R u43 Z2228 43),Z3883,Z1017⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1103,Z2333,Z3921⟩,⟨(R u71 Z367 71),(R u124 Z1440 124),(R u120 Z2685 120),Z4008⟩,⟨(R Z621 u5 5),(R (R Z1604 u91 91) u127 127),(R (R Z3233 u59 59) u61 61),Z4120⟩,⟨Z877,(R u101 Z1932 101),Z3615,Z877⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u71 Z1172 71),Z2373,Z3947⟩,⟨Z456,Z1508,(R u120 Z2783 120),Z4032⟩,⟨Z703,(R u101 (R u65 Z1698 65) 101),Z3339,(R Z4153 u115 115)⟩,⟨Z908,(R u101 (R u71 Z2000 71) 101),Z3716,Z908⟩⟩,⟨⟨Z186,(R u120 Z1221 120),Z2456,Z3967⟩,⟨Z486,Z1532,Z2821,Z4067⟩,⟨Z771,Z1831,Z3443,Z771⟩,⟨Z976,(R (R Z2166 u105 105) u122 122),Z3792,Z976⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z1337 u89 89) u122 122),Z2583,Z3987⟩,⟨(R Z570 u28 28),Z1553,(R u124 (R u123 Z3086 123) 124),(R Z4094 u115 115)⟩,⟨Z802,(R u37 Z1880 37),Z3563,Z802⟩,⟨Z1022,Z2238,Z3896,Z1022⟩⟩⟩,⟨⟨⟨Z35,Z1124,Z2358,Z3928⟩,⟨(R u1 Z389 1),(R (R Z1495 u89 89) u125 125),Z2689,Z4015⟩,⟨Z644,(R Z1627 u28 28),Z3267,Z4129⟩,⟨Z891,(R u101 Z1937 101),Z3620,Z891⟩⟩,⟨⟨Z156,Z1184,Z2377,Z3951⟩,⟨Z470,Z1514,(R u120 Z2790 120),Z4052⟩,⟨(R u71 Z733 71),Z1749,Z3382,(R (R Z4161 u115 115) u127 127)⟩,⟨Z913,(R u120 Z2051 120),Z3724,Z913⟩⟩,⟨⟨Z261,Z1225,Z2461,Z3971⟩,⟨(R u27 Z496 27),Z1536,(R u120 Z2904 120),Z4072⟩,⟨Z776,Z1843,Z3455,Z776⟩,⟨(R Z995 u28 28),(R (R u43 (R Z2191 u41 41) 43) u59 59),Z3861,(R Z995 u28 28)⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59),(R (R Z2591 u113 113) u122 122),Z3992⟩,⟨Z584,(R u27 Z1558 27),Z3158,(R Z4102 u127 127)⟩,⟨Z806,(R u101 Z1890 101),Z3570,Z806⟩,⟨(R Z1046 u5 5),Z2262,Z3900,(R Z1046 u5 5)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u7 Z1148 7),Z2365,(R Z3937 u127 127)⟩,⟨Z440,(R (R Z1499 u89 89) u125 125),(R u124 Z2693 124),Z4021⟩,⟨Z675,(R Z1631 u28 28),Z3319,Z4134⟩,⟨Z897,(R u101 Z1941 101),Z3658,Z897⟩⟩,⟨⟨Z160,Z1196,Z2381,Z3958⟩,⟨Z478,Z1518,(R u120 Z2794 120),Z4056⟩,⟨(R u71 Z745 71),Z1755,Z3388,(R u71 Z745 71)⟩,⟨(R u27 Z919 27),Z2059,Z3760,(R u27 Z919 27)⟩⟩,⟨⟨Z290,Z1229,Z2479,Z3978⟩,⟨(R u43 (R u27 Z509 27) 43),Z1541,(R (R u120 Z2910 120) u128 128),(R Z4078 u127 127)⟩,⟨Z780,Z1859,Z3508,Z780⟩,⟨Z1004,Z2223,Z3875,Z1004⟩⟩,⟨⟨(R u71 Z332 71),(R (R u27 (R Z1367 u25 25) 27) u59 59),(R (R Z2618 u49 49) u59 59),(R Z3998 u127 127)⟩,⟨Z594,Z1563,(R (R (R Z3206 u122 122) u125 125) u128 128),Z4107⟩,⟨(R u65 Z843 65),(R u101 Z1896 101),Z3577,(R u65 Z843 65)⟩,⟨Z1067,Z2267,Z3907,Z1067⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1723844 ok1723844)
