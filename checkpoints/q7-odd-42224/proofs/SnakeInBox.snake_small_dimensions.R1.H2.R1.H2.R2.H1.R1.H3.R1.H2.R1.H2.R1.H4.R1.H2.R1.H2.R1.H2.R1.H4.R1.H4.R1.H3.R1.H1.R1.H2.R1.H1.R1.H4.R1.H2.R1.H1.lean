import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s2283206 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3490135) (lf 286725) (lf 286725)) (lf 8265006124671624741008) (lf 98531217785703672605851654) (lf 132506789404873)) (node (node (lf 9887797112474236461060) (lf 15033491552) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 8560081976655523119240) (lf 62128917192781) (lf 13577312605488510795824)) (node (node (lf 954848893111279762) (lf 126456722931776) (lf 954848893111279762) (lf 954848893111279762)) (lf 91882494649641645491191824) (lf 123709622509781) (lf 141304224686273)) (node (lf 121506572230805) (lf 483357) (lf 1843297) (lf 3244331))) (node (node (node (lf 2483101701) (lf 3457381) (lf 2483101701) (lf 2483101701)) (lf 2751766533) (lf 119310502125705) (lf 109412288176133265261609002)) (node (node (lf 1695903) (lf 102265050841116) (lf 1695903) (lf 1695903)) (lf 837765199746654370) (lf 132505178546321) (lf 9445818463007429755056)) (node (node (lf 100615582834835) (lf 117661166649416) (lf 100615582834835) (lf 100615582834835)) (lf 132504104607889) (lf 136904298930329) (lf 3293443)) (node (lf 4228112407) (lf 4228309023) (lf 123709622460577) (lf 3408183))) (node (node (node (lf 73735) (lf 3285391) (lf 73735) (lf 73735)) (lf 56628540137507) (lf 1053962173398220994) (lf 139104396091565)) (node (node (lf 14026940553) (lf 102266124582956) (lf 14026940553) (lf 14026940553)) (lf 1433647) (lf 12544200349672429731908) (lf 974951)) (node (node (lf 84628054252200188107210772) (lf 126458065109076) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1387139474911428628) (lf 53332555817045) (lf 3244303)) (node (lf 53328528793629) (lf 4362477601) (lf 1603340847951921220) (lf 3506497))) (node (node (node (lf 79791760533807327459983364) (lf 3416479) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1384489) (lf 13758931085) (lf 132507192090799)) (node (node (lf 1946329107) (lf 131953610063926) (lf 1946329107) (lf 1946329107)) (lf 16040583343) (lf 999917878962077846) (lf 16980484317)) (node (node (lf 1269787) (lf 16644964464) (lf 1269787) (lf 1269787)) (lf 3825655833) (lf 139103053652125) (lf 3244315)) (node (lf 106113677910173) (lf 1614019) (lf 1071984270166769830) (lf 3260747)))) (node (node (node (node (lf 1106053) (lf 3178845) (lf 1106053) (lf 1106053)) (lf 11476967587) (lf 8486430125394151096454) (lf 128108608430249)) (node (node (lf 95118293082253) (lf 2031751) (lf 95118293082253) (lf 95118293082253)) (lf 1400875) (lf 62127843385361) (lf 132507192107217)) (node (node (lf 1237015) (lf 14227767363) (lf 1237015) (lf 1237015)) (lf 106114751783081) (lf 136904298930391) (lf 141303956119745)) (node (lf 720662262378037388) (lf 368669) (lf 53332690018337) (lf 3178801))) (node (node (node (lf 2483200005) (lf 3408231) (lf 2483200005) (lf 2483200005)) (lf 95119098552453) (lf 7969930299079227113608) (lf 130857723322538)) (node (node (lf 3288473609) (lf 116558702215196) (lf 3288473609) (lf 3288473609)) (lf 7315267629) (lf 8855378520966094717072) (lf 974899)) (node (node (lf 118209782161559) (lf 16644636744) (lf 118209782161559) (lf 118209782161559)) (lf 417827) (lf 9150593986187843240088) (lf 3449251)) (node (lf 10805829787) (lf 106115691405471) (lf 9445746397716005126304) (lf 3522871))) (node (node (node (lf 1122439) (lf 3441009) (lf 1122439) (lf 1122439)) (lf 88859811120685952352403462) (lf 7315529805) (lf 1080994218401956012)) (node (node (lf 7674638256168252833928) (lf 117659287601196) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 4228243495) (lf 12544200349672429617172) (lf 7986798647)) (node (node (lf 84122774184073) (lf 123159664394326) (lf 84122774184073) (lf 84122774184073)) (lf 93696104703966975552176150) (lf 53332555767837) (lf 3457297)) (node (lf 18143888220177) (lf 141300197744801) (lf 1603340847951675428) (lf 3227975))) (node (node (node (lf 110510650499205) (lf 3441023) (lf 110510650499205) (lf 110510650499205)) (lf 31339370061833) (lf 8707854109071898083468) (lf 1076488969238724782)) (node (node (lf 46731190542357) (lf 13087752250) (lf 46731190542357) (lf 46731190542357)) (lf 62125695688745) (lf 122060220711062) (lf 7986733119)) (node (lf 87421711769747) (lf 4362543129) (lf 6510338139) (lf 3178785)) (node (lf 123708011454623) (lf 5167980613) (lf 1908841) (lf 3244369)))) (node (node (node (node (lf 1204359) (lf 3408225) (lf 1204359) (lf 1204359)) (lf 24741763391523) (lf 44535120453641) (lf 136904835670185)) (node (node (lf 253969) (lf 100065759117336) (lf 253969) (lf 253969)) (lf 102816082665643) (lf 123709085556937) (lf 132507057660081)) (node (node (lf 30238650343447) (lf 15033983072) (lf 30238650343447) (lf 30238650343447)) (lf 97318390276241) (lf 136903762043033) (lf 1157561459784024256)) (node (lf 990878240020267148) (lf 35738356211743) (lf 12986944728738600517712) (lf 3326257))) (node (node (node (lf 13221568645) (lf 3539303) (lf 13221568645) (lf 13221568645)) (lf 94569275629700) (lf 8560262142083443753096) (lf 7584194637)) (node (node (lf 5436219409) (lf 131951865233436) (lf 5436219409) (lf 5436219409)) (lf 130303739125925) (lf 5704933395) (lf 811091)) (node (node (lf 6715326495144419672198) (lf 15033172047) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 3691405331) (lf 6241869907) (lf 3178761)) (node (lf 10671579287) (lf 105015911309471) (lf 876643) (lf 3244349))) (node (node (node (lf 1122313) (lf 3359091) (lf 1122313) (lf 1122313)) (lf 100617059377319) (lf 7315628109) (lf 7584211047)) (node (node (lf 82814444134824463330082835) (lf 16644407340) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11879702695) (lf 103367511432038939215151126) (lf 141303956185305)) (node (node (lf 119307280507017) (lf 16913186902) (lf 119307280507017) (lf 119307280507017)) (lf 104465886920854) (lf 123709890977949) (lf 3277079)) (node (lf 35736342700049) (lf 140750441922720) (lf 108203214782563847118798918) (lf 3408201))) (node (node (node (lf 92919001391241) (lf 10470088732) (lf 92919001391241) (lf 92919001391241)) (lf 89464347790445215167578120) (lf 909391) (lf 62129856913489)) (node (node (lf 5704491029) (lf 12885450816) (lf 5704491029) (lf 5704491029)) (lf 62126769446957) (lf 48934106603545) (lf 1720442135784439870)) (node (lf 102815008776339) (lf 94905178124557991190806554) (lf 6376087639) (lf 3309863)) (node (lf 106113677893777) (lf 5704818693) (lf 62129454243913) (lf 3424597)))) (node (node (node (node (lf 1597603) (lf 3539297) (lf 1597603) (lf 1597603)) (lf 3020234789) (lf 99135754527527676485877768) (lf 1117024664621220008)) (node (node (lf 1302673) (lf 131951596797976) (lf 1302673) (lf 1302673)) (lf 129205167038635) (lf 123709085556881) (lf 9445818464107210014896)) (node (node (lf 84022336846697872777953286) (lf 2031811) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 132503030833297) (lf 119311307448473) (lf 3227907)) (node (lf 4228128799) (lf 4228341815) (lf 12986944727638820388896) (lf 3473717))) (node (node (node (lf 11074183301) (lf 3195245) (lf 11074183301) (lf 11074183301)) (lf 30239724216359) (lf 1925325) (lf 139104396091627)) (node (node (lf 11879456909) (lf 105564391079976) (lf 11879456909) (lf 11879456909)) (lf 1062946280693907620) (lf 51132995625029) (lf 2072825)) (node (node (lf 18143619768329) (lf 2064463) (lf 18143619768329) (lf 18143619768329)) (lf 466981) (lf 14832853147) (lf 3178765)) (node (lf 14966579351) (lf 1581121) (lf 7047241797) (lf 3375425))) (node (node (node (lf 22541666230281) (lf 3252619) (lf 22541666230281) (lf 22541666230281)) (lf 127005875364007) (lf 15906513101) (lf 7449960495)) (node (node (lf 84672462880915) (lf 116560447045686) (lf 84672462880915) (lf 84672462880915)) (lf 12819226795) (lf 122610110881943) (lf 1007675)) (node (node (lf 972865490711134356) (lf 16913268832) (lf 972865490711134356) (lf 972865490711134356)) (lf 104465886920854) (lf 139103322218701) (lf 3424537)) (node (lf 87045020344130017658339344) (lf 565315) (lf 128108608413863) (lf 3539273))) (node (node (node (lf 6198790635083801870468) (lf 12886007872) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 92919941079177) (lf 1958095) (lf 62129454063665)) (node (node (lf 86321931657349) (lf 13893107776) (lf 86321931657349) (lf 86321931657349)) (lf 62125695639569) (lf 53332287332425) (lf 141304224751857)) (node (lf 981886983952621714) (lf 12752216218) (lf 123710025162911) (lf 3424553)) (node (lf 123705863905425) (lf 954875284410613892) (lf 7584161833) (lf 3359063))))) (node (node (node (node (node (lf 286739) (lf 3539287) (lf 286739) (lf 286739)) (lf 1335331) (lf 98531217821735768159698950) (lf 132506789404841)) (node (node (lf 9887797121270329483268) (lf 15436144742) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1044928033423917192) (lf 53331750395921) (lf 13577312605488242360368)) (node (node (lf 954846693886673028) (lf 131954281152576) (lf 954846693886673028) (lf 954846693886673028)) (lf 97318524526761) (lf 136903762043093) (lf 141304224555201)) (node (lf 121506572230797) (lf 3959791645) (lf 53332690051153) (lf 3309867))) (node (node (node (lf 4630585349) (lf 3506533) (lf 4630585349) (lf 4630585349)) (lf 368677) (lf 128106595147913) (lf 16040960235)) (node (node (lf 927837191354318982) (lf 105563585773596) (lf 927837191354318982) (lf 927837191354318982)) (lf 1053937981860438178) (lf 132506252353681) (lf 1007735)) (node (node (lf 118207768879251) (lf 123158724870216) (lf 118207768879251) (lf 118207768879251)) (lf 8855301943827497287824) (lf 136903761928345) (lf 3326211)) (node (lf 6375596055) (lf 96111964126363120197550110) (lf 141302345375905) (lf 3424567))) (node (node (node (lf 188423) (lf 3342703) (lf 188423) (lf 188423)) (lf 56628540203047) (lf 1679437) (lf 132507057627309)) (node (node (lf 11879587985) (lf 105564659515436) (lf 11879587985) (lf 11879587985)) (lf 3288719399) (lf 12544200349672429731860) (lf 974935)) (node (node (lf 84628054252196339615170568) (lf 131955623329876) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 1499191) (lf 53332555816989) (lf 3260687)) (node (lf 35736342749209) (lf 11806208975238511067168) (lf 1603340847951921188) (lf 3522881))) (node (node (node (lf 79791760605864921497911300) (lf 3359103) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 22542605918217) (lf 15906611405) (lf 132507192058031)) (node (node (lf 46731190509587) (lf 16644489270) (lf 46731190509587) (lf 46731190509587)) (lf 1450033) (lf 122060287959190) (lf 140754468831452)) (node (node (lf 32437539397651) (lf 16913399920) (lf 32437539397651) (lf 32437539397651)) (lf 35737953558569) (lf 9298167940976811344076) (lf 3277083)) (node (lf 123705863954589) (lf 1630403) (lf 127558852591782) (lf 3293515)))) (node (node (node (node (lf 1204357) (lf 3277149) (lf 1204357) (lf 1204357)) (lf 11476983971) (lf 8486466157489704943750) (lf 136905372803273)) (node (node (lf 95118293049477) (lf 2064391) (lf 95118293049477) (lf 95118293049477)) (lf 58826892337187) (lf 62128917192721) (lf 132507192107185)) (node (node (lf 17044108140563) (lf 14228676692) (lf 17044108140563) (lf 17044108140563)) (lf 132503030849705) (lf 123709622509721) (lf 141303419248833)) (node (lf 8117288054694580748428) (lf 1423172670513840156) (lf 53332689952801) (lf 3211569))) (node (node (node (lf 4630814725) (lf 3424615) (lf 4630814725) (lf 4630814725)) (lf 94569275629730) (lf 8560226109437932765320) (lf 1941613)) (node (node (lf 5435957257) (lf 117658213859356) (lf 5435957257) (lf 5435957257)) (lf 90673421184014633310388236) (lf 8855446076609906966672) (lf 1007715)) (node (node (lf 100615985488019) (lf 16913072200) (lf 100615985488019) (lf 100615985488019)) (lf 417811) (lf 9150593986187708924056) (lf 3482023)) (node (lf 10805829783) (lf 106115691372719) (lf 9445746397715736690848) (lf 3359035))) (node (node (node (lf 1237127) (lf 3457393) (lf 1237127) (lf 1237127)) (lf 96218610196643) (lf 6241755205) (lf 1957999)) (node (node (lf 1204243) (lf 123156845821996) (lf 1204243) (lf 1204243)) (lf 7449468967) (lf 14564368533) (lf 7986667575)) (node (node (lf 119307280507029) (lf 126458199326806) (lf 119307280507029) (lf 119307280507029)) (lf 93696104730989123407757334) (lf 53332555702301) (lf 3391763)) (node (lf 53328528777241) (lf 141300197630113) (lf 1892455) (lf 3260743))) (node (node (node (lf 92919001325701) (lf 3473791) (lf 92919001325701) (lf 92919001325701)) (lf 57727649128457) (lf 663631) (lf 1974385)) (node (node (lf 46730922074117) (lf 123157785346106) (lf 46730922074117) (lf 46730922074117)) (lf 62126769446959) (lf 1777753) (lf 7449862207)) (node (lf 102815008792731) (lf 3825541145) (lf 6510338135) (lf 3211559)) (node (lf 88521223381137) (lf 5704851525) (lf 7584161895) (lf 3293521)))) (node (node (node (node (lf 1335431) (lf 3440993) (lf 1335431) (lf 1335431)) (lf 2751766563) (lf 99135754527527676485877828) (lf 1117024664621465800)) (node (node (lf 385041) (lf 105563317338136) (lf 385041) (lf 385041)) (lf 129204361732267) (lf 132505178579145) (lf 132506789224625)) (node (node (lf 47832447000599) (lf 16107044931) (lf 47832447000599) (lf 47832447000599)) (lf 132503030833321) (lf 136904298930389) (lf 3162371)) (node (lf 990879889489035404) (lf 4362592311) (lf 12986944728738600517664) (lf 3375413))) (node (node (node (lf 10000375941) (lf 3359083) (lf 10000375941) (lf 10000375941)) (lf 1368103) (lf 12175328519692063703106) (lf 7584194605)) (node (node (lf 82209907429036952849055752) (lf 16644276252) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 130304007577765) (lf 6107619411) (lf 811059)) (node (node (lf 7895918115861830975622) (lf 15436734566) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 3959840803) (lf 6376087579) (lf 3211529)) (node (lf 12819095707) (lf 864796144299262110) (lf 811043) (lf 3326269))) (node (node (node (lf 22541666164741) (lf 3391859) (lf 22541666164741) (lf 22541666164741)) (lf 127005338443943) (lf 7315496973) (lf 62129856897071)) (node (node (lf 10134659219) (lf 16912842796) (lf 10134659219) (lf 10134659219)) (lf 12819243183) (lf 103367511405016791359471638) (lf 140754200363224)) (node (node (lf 119307817394313) (lf 126458870415456) (lf 119307817394313) (lf 119307817394313)) (lf 12752183462) (lf 121510733455517) (lf 3326231)) (node (lf 53328528744465) (lf 1153027620231053472) (lf 108203214782563847118798886) (lf 3424585))) (node (node (node (lf 110511187435657) (lf 12214255623) (lf 110511187435657) (lf 110511187435657)) (lf 89464347826474012186542088) (lf 1712335) (lf 62129856913457)) (node (node (lf 5704425477) (lf 13087801408) (lf 5704425477) (lf 5704425477)) (lf 62125695672337) (lf 53332287348809) (lf 1720442135247568958)) (node (lf 120409073901723) (lf 105015911211163) (lf 6376054815) (lf 3326247)) (node (lf 123705863938193) (lf 112713432342661) (lf 62129454243881) (lf 3473749)))) (node (node (node (node (lf 873787397950718084) (lf 3375461) (lf 873787397950718084) (lf 873787397950718084)) (lf 3020234789) (lf 99135754527527676485861384) (lf 1925227)) (node (node (lf 1433745) (lf 16644243480) (lf 1433745) (lf 1433745)) (lf 102816082649251) (lf 132505178579089) (lf 8892402629997261095088)) (node (node (lf 84023517438318590189256710) (lf 2064451) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 106114751733905) (lf 136903762026649) (lf 3252619)) (node (lf 6375612447) (lf 4228341807) (lf 123710025212065) (lf 3506485))) (node (node (node (lf 13221666949) (lf 3309933) (lf 13221666949) (lf 13221666949)) (lf 56628003282983) (lf 1794243) (lf 132507057873069)) (node (node (lf 14026940557) (lf 117659019165736) (lf 14026940557) (lf 14026940557)) (lf 1062946280693907596) (lf 46734814781461) (lf 2040021)) (node (node (lf 31338296188937) (lf 2064591) (lf 31338296188937) (lf 31338296188937)) (lf 466965) (lf 14967070875) (lf 3326221)) (node (lf 14966841503) (lf 4362592313) (lf 6644342821) (lf 3408193))) (node (node (node (lf 40133852274697) (lf 3449251) (lf 40133852274697) (lf 40133852274697)) (lf 6715398561535624495238) (lf 14027432077) (lf 7449927727)) (node (node (lf 1220629) (lf 117659958689846) (lf 1220629) (lf 1220629)) (lf 16040452267) (lf 119311441649815) (lf 8255266875)) (node (node (lf 972861642219094152) (lf 131956831289446) (lf 972861642219094152) (lf 972861642219094152)) (lf 104465886920854) (lf 123709890863261) (lf 3473689)) (node (lf 87046200935750735069642768) (lf 581699) (lf 131407143297191) (lf 3162443))) (node (node (node (lf 7379382255801213173892) (lf 14228185172) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 128104447402149) (lf 1712209) (lf 13577312605488510992464)) (node (node (lf 117108525703317) (lf 116561118134336) (lf 117108525703317) (lf 117108525703317)) (lf 62126769446929) (lf 53332287332377) (lf 141304224751841)) (node (lf 1286173) (lf 12550750362) (lf 1008928926708908190) (lf 3457321)) (node (lf 123708011454617) (lf 1630279) (lf 7047028777) (lf 3408215))))) (node (node (node (node (node (lf 548883) (lf 3359067) (lf 548883) (lf 548883)) (lf 2617548835) (lf 127008023060679) (lf 136904835915977)) (node (node (lf 86321394720901) (lf 16107233392) (lf 86321394720901) (lf 86321394720901)) (lf 1044931881915957384) (lf 62128917192777) (lf 13577312604388730732592)) (node (node (lf 954848892909928580) (lf 16644571200) (lf 954848892909928580) (lf 954848892909928580)) (lf 106114751783085) (lf 119311441764505) (lf 141303956250849)) (node (lf 121506840682637) (lf 532525) (lf 53332690051105) (lf 3457325))) (node (node (node (lf 2483134469) (lf 3539301) (lf 2483134469) (lf 2483134469)) (lf 303109) (lf 128107668971721) (lf 15906726059)) (node (node (lf 1187857) (lf 13087506460) (lf 1187857) (lf 1187857)) (lf 1053944579064422562) (lf 8855446076609906966728) (lf 974947)) (node (node (lf 100615985504407) (lf 126457259802696) (lf 100615985504407) (lf 100615985504407)) (lf 450611) (lf 9150593986187843240136) (lf 3350935)) (node (lf 6375858207) (lf 106115691405495) (lf 8302034753247350751392) (lf 3473719))) (node (node (node (lf 319495) (lf 3375473) (lf 319495) (lf 319495)) (lf 88858040197222780681601030) (lf 5436448837) (lf 139104127393965)) (node (node (lf 14027071633) (lf 109962706092076) (lf 14027071633) (lf 14027071633)) (lf 4228259887) (lf 12544182333624451366932) (lf 974903)) (node (node (lf 84628054252200188107210760) (lf 16644735060) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 93696104730989123407855654) (lf 51133398294557) (lf 3293455)) (node (lf 53328528793625) (lf 106115691323553) (lf 1603338648525766692) (lf 3547567))) (node (node (node (lf 84122371432581) (lf 3383707) (lf 84122371432581) (lf 84122371432581)) (lf 57727112241189) (lf 14832738445) (lf 1080995317913600174)) (node (node (lf 5704425491) (lf 16912924726) (lf 5704425491) (lf 5704425491)) (lf 62125695688749) (lf 118761685827734) (lf 8255299679)) (node (node (lf 50031738740763) (lf 2064632) (lf 50031738740763) (lf 50031738740763)) (lf 31339772715033) (lf 8265136760400524181660) (lf 3490077)) (node (lf 106113677910169) (lf 1613893) (lf 1071984270166769830) (lf 3342667)))) (node (node (node (node (lf 1335429) (lf 3318163) (lf 1335429) (lf 1335429)) (lf 93469629776035) (lf 1646665) (lf 136905372803241)) (node (node (lf 112711552966797) (lf 2064519) (lf 112711552966797) (lf 112711552966797)) (lf 10994520702001000833058) (lf 101553310987325458780586000) (lf 141303419363505)) (node (node (lf 30238247673875) (lf 14362894422) (lf 30238247673875) (lf 30238247673875)) (lf 132504104607919) (lf 136903762043081) (lf 1157563659344281824)) (node (lf 990879889489084564) (lf 1564735) (lf 53332555735073) (lf 3244337))) (node (node (node (lf 10000343173) (lf 3457383) (lf 10000343173) (lf 10000343173)) (lf 92370051022980) (lf 8560262138234951729288) (lf 7584194667)) (node (node (lf 3288604689) (lf 123155772080156) (lf 3288604689) (lf 3288604689)) (lf 97318390292645) (lf 5839167571) (lf 1007699)) (node (node (lf 118209782145171) (lf 14228774996) (lf 118209782145171) (lf 118209782145171)) (lf 3959873587) (lf 1794139) (lf 3514795)) (node (lf 12819112095) (lf 106115691372703) (lf 9445746396616225063072) (lf 3391803))) (node (node (node (lf 1368199) (lf 3482023) (lf 1368199) (lf 1368199)) (lf 100616656707747) (lf 7315497029) (lf 62129856929895)) (node (node (lf 1543675923) (lf 126455380754476) (lf 1543675923) (lf 1543675923)) (lf 7449600047) (lf 1761367) (lf 17249018089)) (node (node (lf 88520954929289) (lf 131955757547606) (lf 88520954929289) (lf 88520954929289)) (lf 93696104730988573316399126) (lf 12839366271999406604316) (lf 3211543)) (node (lf 53328528777233) (lf 106115624206496) (lf 61029808365639) (lf 3342663))) (node (node (node (lf 110511187370117) (lf 3506559) (lf 110511187370117) (lf 110511187370117)) (lf 89462576903014139050622984) (lf 647239) (lf 62129856946257)) (node (node (lf 5704458261) (lf 16644522042) (lf 5704458261) (lf 5704458261)) (lf 26941055115281) (lf 53332287348821) (lf 1720442135784570974)) (node (lf 102814874558611) (lf 35737953443865) (lf 53332690001951) (lf 3227943)) (node (lf 106113677893785) (lf 4899512325) (lf 7047274569) (lf 3375445)))) (node (node (node (node (lf 1335443) (lf 3490145) (lf 1335443) (lf 1335443)) (lf 2751766563) (lf 99135164195684672269221896) (lf 1117024664621465768)) (node (node (lf 385055) (lf 10201096216) (lf 385055) (lf 385055)) (lf 102815948431523) (lf 114912724066449) (lf 141303419117745)) (node (node (lf 47832446984211) (lf 16107724912) (lf 47832446984211) (lf 47832446984211)) (lf 106114751766673) (lf 123709622493337) (lf 3187075)) (node (lf 1302559) (lf 4362592303) (lf 12986944728738600452128) (lf 3391797))) (node (node (node (lf 11074117765) (lf 3441003) (lf 11074117765) (lf 11074117765)) (lf 30239321546787) (lf 1679555) (lf 7315497005)) (node (node (lf 9731940489) (lf 16912711708) (lf 9731940489) (lf 9731940489)) (lf 130303739076749) (lf 5839151123) (lf 679987)) (node (node (lf 7896026205551422750854) (lf 2031695) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 3959840787) (lf 104576584825608357357961242) (lf 3227913)) (node (lf 14966579355) (lf 864796144030826654) (lf 7181492323) (lf 3277119))) (node (node (node (lf 40133852209157) (lf 3424627) (lf 40133852209157) (lf 40133852209157)) (lf 127005875314855) (lf 14027432133) (lf 7584210991)) (node (node (lf 10403094675) (lf 105565330604086) (lf 10403094675) (lf 10403094675)) (lf 16040468655) (lf 103367511432038939215052822) (lf 1007723)) (node (node (lf 720660063086346376) (lf 131956428636256) (lf 720660063086346376) (lf 720660063086346376)) (lf 12752183446) (lf 139103053766813) (lf 3375385)) (node (lf 53330676293657) (lf 1153027620231053472) (lf 108203214755541699262988326) (lf 3457353))) (node (node (node (lf 110512261177481) (lf 12483354682) (lf 110512261177481) (lf 110512261177481)) (lf 89464347826477860678582280) (lf 1695943) (lf 62129856716849)) (node (node (lf 86321931657363) (lf 109964048269376) (lf 86321931657363) (lf 86321931657363)) (lf 35737416572945) (lf 53332287348761) (lf 1720439936224313406)) (node (lf 120409073868947) (lf 104466155389082) (lf 123710025195735) (lf 3375401)) (node (lf 123708011454621) (lf 954875284611965122) (lf 57731273269289) (lf 3490133)))) (node (node (node (node (lf 1089541) (lf 3391845) (lf 1089541) (lf 1089541)) (lf 2751766533) (lf 119311039013063) (lf 7449976939)) (node (node (lf 1302663) (lf 16912678936) (lf 1302663) (lf 1302663)) (lf 129205167055019) (lf 132506252353737) (lf 9445818464107209818288)) (node (node (lf 84023517546408279781031942) (lf 2064579) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 132504104607913) (lf 136904298930377) (lf 3260675)) (node (lf 2080595991) (lf 4228341791) (lf 141302345490641) (lf 3522869))) (node (node (node (lf 13221798021) (lf 3162479) (lf 13221798021) (lf 13221798021)) (lf 56628540153895) (lf 1925315) (lf 139104127639725)) (node (node (lf 10805715081) (lf 16644374568) (lf 10805715081) (lf 10805715081)) (lf 1062944631225090188) (lf 48933972254741) (lf 2072789)) (node (node (lf 48930482233353) (lf 117661971955796) (lf 48930482233353) (lf 48930482233353)) (lf 3825508373) (lf 122060556427418) (lf 3162383)) (node (lf 1318945) (lf 4362592305) (lf 7046996005) (lf 3440961))) (node (node (node (lf 40134926016521) (lf 3187075) (lf 40134926016521) (lf 40134926016521)) (lf 8486285992611741450374) (lf 14832738501) (lf 110620845065368920025317422)) (node (node (lf 1677893651) (lf 123157516910646) (lf 1677893651) (lf 1677893651)) (lf 12819226791) (lf 122609976533143) (lf 17249050861)) (node (node (lf 972865490711134344) (lf 16644882534) (lf 972865490711134344) (lf 972865490711134344)) (lf 4362543159) (lf 139103322218653) (lf 3490073)) (node (lf 87046201075363972919820304) (lf 680003) (lf 130857454854342) (lf 3195211))) (node (node (node (lf 7379454313395251101828) (lf 14362402902) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 792726454291169416) (lf 53331750395977) (lf 13577312605488510992432)) (node (node (lf 117108257235077) (lf 117660629778496) (lf 117108257235077) (lf 117108257235077)) (lf 91880723694654925561987088) (lf 48933972287513) (lf 141304224751809)) (node (lf 85837127537679366701088780) (lf 532539) (lf 1008928926440472734) (lf 3506473)) (node (lf 123708011454609) (lf 56630687899719) (lf 62129453998121) (lf 3424599))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3391835) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11208532131) (lf 7896134315035445444742) (lf 136904835915945)) (node (node (lf 95117487743109) (lf 2031623) (lf 95117487743109) (lf 95117487743109)) (lf 1044931881915941000) (lf 53331750363153) (lf 141303419363565)) (node (node (lf 954848893111279748) (lf 16913006656) (lf 954848893111279748) (lf 954848893111279748)) (lf 132503030849709) (lf 123709622509769) (lf 141303956250817)) (node (lf 121506572181645) (lf 532509) (lf 53332690018385) (lf 3522861))) (node (node (node (lf 4630618117) (lf 3359079) (lf 4630618117) (lf 4630618117)) (lf 95119098552483) (lf 8560262142083443769540) (lf 16040943787)) (node (node (lf 2214731785) (lf 109961632350236) (lf 2214731785) (lf 2214731785)) (lf 1417261) (lf 8265082710607389065360) (lf 974931)) (node (node (lf 118208171548823) (lf 131954818023496) (lf 118208171548823) (lf 118208171548823)) (lf 483379) (lf 8265118743802991411352) (lf 3416479)) (node (lf 86441664369572614550798358) (lf 106115691405487) (lf 9445746397716005191840) (lf 3506487))) (node (node (node (lf 581639) (lf 3408241) (lf 581639) (lf 581639)) (lf 88859811084653856798556166) (lf 6241787981) (lf 1135039063399416012)) (node (node (lf 14027202705) (lf 116559775957036) (lf 14027202705) (lf 14027202705)) (lf 7449485359) (lf 12544200348022960848916) (lf 7986798679)) (node (node (lf 84628054252200188107194376) (lf 16913170516) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 93696104730989123407855638) (lf 53332555767885) (lf 3326223)) (node (lf 53330676293663) (lf 141300197744817) (lf 1603340847549022244) (lf 3211591))) (node (node (node (lf 92918464454789) (lf 3408255) (lf 92918464454789) (lf 92918464454789)) (lf 26940786663433) (lf 15906480269) (lf 1080995317645164718)) (node (node (lf 1946361877) (lf 105565599039546) (lf 1946361877) (lf 1946361877)) (lf 35737416622121) (lf 999917878962077846) (lf 8255299647)) (node (lf 10404368998033204142098) (lf 4362543145) (lf 1826911) (lf 3522847)) (node (lf 123705863954585) (lf 46734412161093) (lf 130857387475110) (lf 3178833)))) (node (node (node (node (lf 1597573) (lf 3375457) (lf 1597573) (lf 1597573)) (lf 1351717) (lf 40136939708425) (lf 132506789159081)) (node (node (lf 918820095555379332) (lf 92369177608216) (lf 918820095555379332) (lf 918820095555379332)) (lf 10994736874783114616866) (lf 101553901283135817486237712) (lf 132507191877809)) (node (node (lf 47830433718291) (lf 15033172035) (lf 47830433718291) (lf 47830433718291)) (lf 106114751766697) (lf 119311441666201) (lf 1157563658807279808)) (node (lf 990879889489084556) (lf 4362592315) (lf 53332287299617) (lf 3309873))) (node (node (node (lf 11074084997) (lf 3506535) (lf 11074084997) (lf 11074084997)) (lf 94569074278532) (lf 8560262142083443769480) (lf 7315742765)) (node (node (lf 5436088337) (lf 126454307012636) (lf 5436088337) (lf 5436088337)) (lf 130304007577771) (lf 6107603027) (lf 1007667)) (node (node (lf 118209782210711) (lf 14362992726) (lf 118209782210711) (lf 118209782210711)) (lf 3691405347) (lf 6376104027) (lf 3547567)) (node (lf 14966595743) (lf 105015911309487) (lf 843875) (lf 3195197))) (node (node (node (lf 1630343) (lf 3506545) (lf 1630343) (lf 1630343)) (lf 127004935774371) (lf 5167947789) (lf 7584211051)) (node (node (lf 1812127763) (lf 131952938975276) (lf 1812127763) (lf 1812127763)) (lf 11879702699) (lf 103367511432038939215151174) (lf 16712016089)) (node (node (lf 119307817394327) (lf 16644751446) (lf 119307817394327) (lf 119307817394327)) (lf 105015642742935) (lf 139103322218715) (lf 3227927)) (node (lf 53330676293661) (lf 140750441922736) (lf 61029808136231) (lf 3375433))) (node (node (node (lf 110512261111941) (lf 3539327) (lf 110512261111941) (lf 110512261111941)) (lf 89464347826477860678582308) (lf 778319) (lf 62129856946225)) (node (node (lf 46731190509573) (lf 16912957498) (lf 46731190509573) (lf 46731190509573)) (lf 62125695672361) (lf 48934106603593) (lf 1720442135784570942)) (node (lf 120409073885339) (lf 1531963) (lf 6510338079) (lf 3260711)) (node (lf 123705863938201) (lf 5704884293) (lf 7047274537) (lf 3391829)))) (node (node (node (node (lf 1597587) (lf 3514795) (lf 1597587) (lf 1597587)) (lf 303139) (lf 99135754527523827993837576) (lf 1080992019110232232)) (node (node (lf 9961593105864873607174) (lf 126454038577176) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 129204227498147) (lf 132506252353741) (lf 9445818464107210014928)) (node (node (lf 47832447049751) (lf 2031683) (lf 47832447049751) (lf 47832447049751)) (lf 132504104607917) (lf 136903762026697) (lf 3195139)) (node (lf 2214846487) (lf 4362592287) (lf 12986944728738332016672) (lf 3424565))) (node (node (node (lf 13221601413) (lf 3506539) (lf 13221601413) (lf 13221601413)) (lf 56627600613411) (lf 1794253) (lf 13429734148749316948012)) (node (node (lf 10805715085) (lf 100066832859176) (lf 10805715085) (lf 10805715085)) (lf 792728653582860428) (lf 1744981) (lf 13651140118577370775602)) (node (node (lf 1253401) (lf 2031823) (lf 1253401) (lf 1253401)) (lf 417829) (lf 14967087323) (lf 3326217)) (node (lf 12819095703) (lf 860289795624386718) (lf 6913024035) (lf 3350935))) (node (node (node (lf 40134925950981) (lf 3539315) (lf 40134925950981) (lf 40134925950981)) (lf 127005875298467) (lf 14832771277) (lf 7449960551)) (node (node (lf 10403111059) (lf 109963377180726) (lf 10403111059) (lf 10403111059)) (lf 11745452199) (lf 122610110881991) (lf 1007707)) (node (node (lf 7969714099905612644488) (lf 16644833376) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12282282134) (lf 123709890928797) (lf 3408153)) (node (lf 53330676293649) (lf 140750441808032) (lf 108203214782563847118569510) (lf 3490121))) (node (node (node (lf 110512261243017) (lf 12885426183) (lf 110512261243017) (lf 110512261243017)) (lf 89464347826477860678565896) (lf 1827023) (lf 62129722499121)) (node (node (lf 117108257235091) (lf 12885549120) (lf 117108257235091) (lf 117108257235091)) (lf 62126769446953) (lf 48934106505241) (lf 14093861976347205419070)) (node (lf 981871590655615122) (lf 12752216234) (lf 123710025195679) (lf 3408169)) (node (lf 106113677861009) (lf 954873085387358340) (lf 7584161865) (lf 3539285)))) (node (node (node (node (lf 1409359877) (lf 3424613) (lf 1409359877) (lf 1409359877)) (lf 335909) (lf 128107668906183) (lf 7449960547)) (node (node (lf 1433759) (lf 94568469331996) (lf 1433759) (lf 1433759)) (lf 129205167022243) (lf 123709085524113) (lf 9445818464106941382832)) (node (node (lf 87421443301523) (lf 116561655005256) (lf 87421443301523) (lf 87421443301523)) (lf 132503030800529) (lf 123709622395033) (lf 3285391)) (node (lf 6375596059) (lf 4228309039) (lf 123709890961617) (lf 3359031))) (node (node (node (lf 7231862348606289805445) (lf 3211631) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 30239724199971) (lf 1925339) (lf 139104396091597)) (node (node (lf 11879456905) (lf 16912810024) (lf 11879456905) (lf 11879456905)) (lf 1062946280693858444) (lf 51132995510293) (lf 16913465556)) (node (node (lf 84628054144109948558278664) (lf 123159530176596) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 303125) (lf 1810525) (lf 3211535)) (node (lf 18144022470681) (lf 4362592289) (lf 7315431461) (lf 3473729))) (node (node (node (lf 40134926082057) (lf 3219847) (lf 40134926082057) (lf 40134926082057)) (lf 8486322024707295297670) (lf 15906480325) (lf 132507192090855)) (node (node (lf 46730922074131) (lf 126456051843126) (lf 46730922074131) (lf 46730922074131)) (lf 16040452263) (lf 122060287959238) (lf 141304224653533)) (node (node (lf 972865490711117960) (lf 16913317990) (lf 972865490711117960) (lf 972865490711117960)) (lf 3825655849) (lf 121510330736797) (lf 3522841)) (node (lf 88521357631641) (lf 811075) (lf 130857454854310) (lf 3244363))) (node (node (node (lf 1155085) (lf 15033171975) (lf 1155085) (lf 1155085)) (lf 1044931881915957412) (lf 62127843418185) (lf 111225344864161882050265136)) (node (node (lf 117108525670533) (lf 123158187999296) (lf 117108525670533) (lf 117108525670533)) (lf 91882494582086001678942224) (lf 53332287234073) (lf 141304224686305)) (node (lf 121506840682651) (lf 483373) (lf 1004422578034032798) (lf 3522857)) (node (lf 8265006124671624773776) (lf 98530627489893313900199942) (lf 136905372803303) (lf 3473751))))))
set_option maxRecDepth 524288 in
private def p2283206 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2c3e0db80a2961b14dc26f4b0b80ee0572584c45d08ae109a583c3d107ae06dc4ee4b05875a0eac0514b0387ca109a580c3e107c6109a57fc31b13b92bf6094815c95f701c40644af988f211cc34f4af78d4e130a57ac4ad09a52bce21f856295e304242b384e295df189c1514aed844e0a5415b4aeb844e093c14a820c95d3094c33185de95cf0c7c572c07505092b860448ae095c728bc51c8ae183d6064a389c85d0e26001a56fc2c306892b76161867c95b701dc1424ad98212134a39ac8590e692b5e291861100ee10c23fec3fb099d1ca639487fc95ab0c3c1e74ad393021dd2568c60d0df21b4a3f2c7e508652b3e10f85f904ed2a662d785ef14c22a642e14acd864a0d224f2c35706aa0b744f24acb80a2083c13e4ac9895a13bc1f584c510421702563c5230c222b1603b842c958719344b94ac18b6a16dc4b94abf8c1614743694abd8d5a130a55dc111021a25ea55cc21f156f0c941a04ab584660d5a54bc3eb152d2ace1a086b50985277e2b384e88ef7277c3bd4ab1846609d2557c24d13692ab608986cb068d0ea61d4837582d60dd2555c3fd0ba92aa618a830501450bf617e897192e2025a3afc1cb0b311d6642d87588e5f1cbc3af473f8e7e025a553c7950fa12a961fe81b58b5e17420bcc1b502f11cae395877a954719145374aa184aa0d4a3bcc85b0ef129ee0748a7a953f12142cc4a9d825a0d5a3efc7df086526760a3877b109a1d6a3f7c99d0fdd2a6e2e48a99903a1dda54bc5af0b812a5609484e4952716140a04a9187d617dc2e44a8f80a209da546c4fb03aa0502536c0d714d92a2e0788a898a922a02543c5db08552a162e286b109892a0627c8a8095070fac4e94a8187d6132253fc12906a929f61c6835294f7072c02f814694f3083c1a04a7781da131253ac31d0d4129ce0a6827c94e3183c35047e1849a0d4a38fc4330e3e1f82537c08d057d29b60d8817894d718cc155475d902e1d724bec97d0eb129a632583fb0bcd265e14c82bc83cf079c4cb4a6782520d5a532c6c9047a0d12531c043008a0d22530c5ef047a09ba52fc23d0bea09ca3fcc8650ff108c61d28378845708ac00682308f6b1d0c42087b494bb030c0514a5b8c721a5a52cc65f0bb9295e2ba84de94ab0494051430b8616028a529c4dd08511f6e190830d01451c5638a87db0865294609489f6949f19442b586a2949b217c38b4a4b89161a12524c40b0c12101a523c6230cca0b8416d837692d71b141c986510be625aa522c0a9014e0f0a521c61d0c3e1702520c1b50a7615ea51fc4ad09a128f635a84c48deb08cc12a895d0b5e1bce36085d28d471bd435186f294771aa435786f0947302245174a3785be0b5414247f190b61fc20ffc1ab03fd28d61878a1e94671b141cc834694630c0c13e4a2f8eca028c516c16b07620de23b2c2910ec928ae18483cd14530b741424a278ca219ea512c40509d1288e0b680d894431f742194765875e0dda396c72d0ec91c9e39387ef0989287e113827c943b0a541bd4a1b87620d524f4c3a713d128662b586f0942f06a44ffc37906f606b44ff4a158606028a509c25114230ebc1a84a0f8c222802506c4910b5923061c2837d118126ee1428207050d209e4dd882694170e941aa4a0984a2028a503c99b09892816185828494070e144694a018a461b4a4ffc2d9014527f632885d293f70c4c14349f984aa0a0a3e5c8410f9527de20284e48b471b4c35c870e83ff168c0ff49f587ae06b41e749f3849a0d5a4f8c79d068127be35c890693db006c4f5c3e107c610b2233c2b70572119c04749e98752028a410c821109a1fca4f1c25113c5279e16989e5835a028a4f1c3ab06a1278618482510509277e39587988f0b21343c249dd8612028a4edc6850b922766423881d90c220724ebc287050a081c11749d5885e10b422a83f88e531ca440949d3895a13124e8c4050bc5273e2cc89b393661fba4e6c9cd061e0c4c48149cd91860c7446749cb8f2a1eea485c90b0035272624e842e938f148c28f895691d3148c28c8944903f216c40f487591d221d400d49c58a46143c4a7476f90821dba4e1c6ed1383218c40749bf869226f64bf87749377219442249b987321bc23cfc1410f3e21943aa49b7812e10cc39f885f0fb926d61a98357036e04ca40ac817102926ce43088109057216c41547a98e5e1ea24d8c81b10c7219443149af86da0f0a4d6c82b10b621a24d5c6510cf926a62b58592934f21a43d1c85b0f45269612a85e2934713444d0c869133f216c3fe479d8e5e1e724cec8610ead266e3fa879a9333083c143499783f2028a428c8510d6d265604b80630e7a2174398499382d60de24c8c089057d1d1e3e68725812e1c943a3498f811203224c6c20b04bd262e0f481fd014525de4bb84c29313144449047f58e5a1fd24c3c1f90a4216aa4c2c2bf0576082415249838d9216bc10d823d0b86174c40d898190ca209a4bfc8650f3d25f642d87bc92f7001c04b871710be1cfa38dc0070e331c6c38c4979909a20823e1c72f0f8525de3dd897590c21fba4b9c00708661c6442c87de8f2f1ca43cb479590c21e524b8c73d10ba1e224b7c3730575078e0f981e3014525b63018255050910f621e801a92d708f41b185d30d660d124b4c2430ca6174a1c8c1170ada0e4426886b5068d259e240854b0b31) (q (ReplayFast.packedGroup 6 0x122c5b987570eb61e54402834104ca1a120b3c0970e861e0c3b1828f02ce0dc25b7c0ed06ca24d4196862b043e0d043cc872b12f22dba5bcc0ed06ca0cb43c98b77843e0d025bac5690ade26da5b9c05903a6051a4b3c05f0bfa09da498c54903960d945b484fb0d8a1d543f6880f1262259c2c985990f4615a443486ef0c9e15bc24589b696e30d940a3814100b229ea498c4fb0b020d940e5893096df0d942fc85c907b20fc4573805905f209da5b6c4b109852a9e10f83eb06822a9c20d4b6b8032005c007882c96d31b1411c8655068a2d9e4d386ee96cb2d841be88ec96c700d44194b618d720df44774b598c662a425a8c7d50eb52ce624089b6960f17ec5a84af7800e1e0c1474ae787321b141968365131a2b041a2493181d2051c0a0805300b224c42a48599099211ac1ec8ac115ee0d12498c90f12622434560c23915cd1c6602f8ac08a6714cc38c4b018032005c41946fb8dfa1bec47f4ae7846a29ea4c1c63313052b060a1875512fe2632529c2ef0d0928ce34287791091288623687470805247649489198d7224aa48ac1091491244610d8276921b1b141a2490b8362035c09a48f381120ada452c3a5079a2aa40928354910b0c3c1e64871893e0322432c0d506f121863ca87a090bf05d42ba853c90bb294c2d2485b80e61284064485982de08c242bc32906561c6a42ac173046110ee21d837890a7019c0644375860a0c541ba484d8b6221421bac9e906ea028a425c325068d21061928344887705d421d483d85760adc31d8019001e08b21e2c8f90532003c47c82950532005c41640a1878a2b0204ec09d014120e63658ae68037221400d4837910220da41ac88d106920ce4448832905b21e4416480d90f6242a3dbc87d10191a1e43887b688eb11d451943e3809e0f8a23bc2e10d0d11060268476881711d4205440788ea101a204c4750811100e2368402880311b420043ff88da0ffa201c3db080510061ed840087ff0f6c1ff401980321102007c00f0881005e00b84408037245400d48379222006a41ac91d003520ce48c801a905b23cc00d480d921a006a3dbc8a5003510ee21d801a87c70f8c00d4435886a006a391c7b70e451ece3db87b28f231edc3c847738f6e1dca3a9c7b70ea51cee3db873a8e6f1edc39b4433901a10ca04bc80d012d001e40680068fd720343f5471d90821c723b6c8590ed91d3e42c874e8f9321643e4481790be288238bc85f0e2d201e42f88388f5f217c3d7473d90ba1cf23e2c85d1079069e3e281a68eff1f143bf47878f8a1e1a3b3c85b0ecd1f4e42d87d28e9721843a5474190c21d02068c86101a11eb643087ac9003205c40047d7902e1f5a059c84d01652016426884a8fc7213441647d5909a1f523a2c8650e8914d643285348d6f215c35b476790aa1ada3a5c8530d6d188641a86208e9320dc31047459066188229ac8050a691d06403853488671f8c21941a78ece069a068c74b01a102ce3a480b2812f1d1404b473d8e7a025a390c741012d001e39080068e3b1c7400347238e46001a343c6230d0e1992547c33b151d2ba60258b06958307f459c4abb95f22c0253dc04315750e4636583908fbb11c43ee4a4787be2b0250bc4f914f527ae23c8a468143028450b49d593d627524c1c5ef13052656020899495cf13c45ac49698d9225a255fc60f15cd292628689f6932f18f44cb4a3387c629220ffc0c503fd26361968a32849301141244245808a091208cc0430231091e0228246891f11ac247465d88e21972031c04100c5018602080608807011c2014401808e10021ffc04707fd1236235848c823b010c08e411b8086046a2bdc60315d112a63828abe80fb012403e4079809201e203dc04900f511ce23984a8894f11cc25344ab88e612aa252c473094904ce0258132826b012c09a4131809604c223bc2d713190976026825c84b7013412d425f809a097a1fac4770af50f861f083f487ef0f841fb466588f21992333c4790ccd15fe23b857e8afb11dc2be440b87c6102a203c3e3080d19a623c866888130f8c2044aef85b62bba520c47714812d7e3288b5d8b5e174a5adc4050bb92d66256811309a12b162028ac496af1d443a1c743012d29360038a4d0e991ed6377867d05d21bb433e81a505f20e8e3da83a28e2f1c5c0034b5580ce09f25a9c4eb0b492d461f58416969f0a5c15c47ab90ca1eaa4f3c0c313cd2d3609683549697170c5a4c6b3068121464328850860f0c6418380a2968f03944bd498f852a0dda41fc073131d1d8614b820c8e33059c00387190ec11f76219865d0fba217c41f4b4585c2028a5a1c56709bd2ce60f48b38968304bc1aa4b3f86a609444c54b3d88c6119415d4b3b845209f2547c0db067e2a3c0af4b398146012c0268350966f01dc0af4b3585320dda599c45708c61a72598c17706f12cbe2b98571136d2cb625d84c08ed31da404b4b2b8c96179a0ecc09703b21da639e885d0ed1139e20284e69653042402881568f6b1ed404b474390821d0a593c32514c9263e250898e962702240c44b0196022c4a1fcc3e107f12c9658083f908612c8e20284de96430d043bd826e963f06dc06c44bb8d6212ec2e24b1d8246138a58dc4ad09852c6623c84750bc928261aa8353024a282258bcb0506a52c56128835296271a7c35084630c461102588c0390209) (ReplayFast.packedGroup 6 0x269e1cc832d170a269c5564c17960a0f4260ac32d073229944d38b82982712c42624c11832e068c2c94333866616cc3a54335866a12c43a54c0f85960b1c1374c0d8fbe16cc38d4bd1902e2fb45e889b69817095c2ef4c0987321bba603c64f0ddd3016235846f0b21300e3f3848c980311ac238867a97d716cc5f54bff81022f744db464d8c9a1742108c211046a09ba5fec34515820d1a0e8c1d10e412fee029822104ed2fe60468468979f2f045e78631102d2026318862d0b7e1f9439184b101be13122a6c8090a992fde49d8019001e005c41a4bf58ace1bc25f9c2ed04ed2fc61398ab582122ad25f7c0590392051a5f6c3a1073e1cfa5f5c2150b852fa638d8ba097b707342cc4a198d0a2864245873e8e3f2f6c261844b0e3d2f9e2a08592828b010c020814497cb11ac238868297c7123c40a859697c30ba43418685059616fc1374bdf88d611bc2cb480b8902151c2c8444b8986112c262471f8e3e202c2a64bdd87ba0f642624bb78db22f5c5db814097b712bc29784c297b315ac08e4535895e15042b48534976f1b640d18bb697af06640cd86f083bb1da40ee4bd588e211bc3764bd38db215bc5db4a198d0a19f42408a1887371b641cd8bd18caa1bba5e7cbc10b920fbc40b4bcd804a2f2e45f8bbd8d7222f23b3c76710d12cae1198b2a975318ac56447eb8c621f7a3b9c38f17050e7636c8850804b00943f588e511de25941ce8963089e1c1c3b9439d91ca23bc1ce844f0ee7223449d837f1756234a1cec8ef073a113e1be8906873b23bc44e89470e121dcc17482f912b213ec19380ed06d624e448d888b043e17e41a087930f361e643ce88630eba1fd44bc839d177e2a142278bc112a20fbc1f8892b0fbe1f942868ba90e4a257c0e2840502820424272477391de22744a3870912b213ec472832701da0dac49c891b1116087c3b983410c621e6c3fa8bbf17790e765df86d9095a1b0c5c2856b09861adc376839d0736151c30f89b68fd7009435c87eb11d92f16360895c8fd71fac4b08bc50dc619045e4c37f11a11fae5e48bc5113625145e58bcd0fd52ed632886c10dd91fae19380ed06d61b8c315821f0bf20d043cc872b12f2201456789670b92170c342805907de16bc2d98bb5091a1fac3b84bcb978a2f2c5e6c2e307ad2f2e4a2889b09f62f1419380ed06d624d448b86e30c561dce10f85f906821e6c3cc87f512f22a145df8bc10b860fbc3f285af0b661dcc5da4bc5978a25843808bc986fa24125e2c94511362f144714bc781aa040a5e2c0ed06fa2414381895709f60c9c1b58935110e245c10f85f906821e4c3cd879910c61d743fa881512f22dcc54283ef177e2ef41748bc10fca2dd439281c5073a2f0e2cb86750d452f0631685b10b852ef61b583410f361d745b98799100a1e4c43185f916422ee411987e506ae2ef40848140977f12bc2a084c2977b071439282c90caa2eee341858b0d452ee6327862d0cf92ede1ce86f0976b0d043cc88050cfa2c8416582489767027c04c8322976301440a34baf8b8a2094411879d0fea0d0435a8a76975b07140a04bab87ae0f441d68aa896d7136c1ab48f991f22daa227c4fd15cd020602180410285009e53b8027089e02025c5cb8b09c92ea62d78651174f1b045d2c7c910ae0ffc1a085d117471f8c3cc4ba1872a0e5c390499d86d626745674b9f8b5e17bc2e14b99891e1c543f34a1781d215245cc8a16973b17145cdc81d0fa12e663ab897515012e5e36c838f0f592e5610d85c297270d4c1ab81b71723034c0994b8f8ff21d525c6c9d90cf92e2e09783f509bd2e2627d80e90a92130a5c3c2dd04b92e1636c87ac97071b640b34b818bba178c5bfc2df0cc92df607280f312e52dee37689a1099d276e1778633090a276a5bcc3eb0b892dbe2a085470fc92a9e40e88471355286632788168f5b1b0c50c41678d821944377402596ca00944a3889d11de25943d6816695271c843e48400843b044c25684fb0f261e6c3fc875d0fea087238cc5af0ba9087641c8a930985059e076832d06ca24e448d86c50db20e6438c895909f6059c4b18aa714ca0d144af82330bfe087443786ef1603192c2ef4ae78bf60fac542421d865a0d94397879d16e60d0410e8ae6954f1e843ca8b768e330e6436c86c5065a0d9438c85a70ace1bc443789318f3a2dda38cc36509d6142428e89511256044c38c47ad92ca241c384870712b2258c0b3c9391236222c3d6837f02cd1eb607684fb07320cb41b28aad14ca26344a8895f02122924495805f0bfa121455342138fa621a20b3c0ed065a0d941cc86d916d213ec36287a10f4e25fc3d187950f5a25d43ae893110d20d045b986f10dde084c10e856f0ad2193c5b881670b0a2db23c1c0350325009601286b911d90a3e30285de804b2d9435c8399120a00941478961111224dc37186390c7e114c1eb83d10fb61d8e0d981bb0a791d0e32086e2851f226c147894488a7003c580428f86ca0cb4371821f01da2dbc132c861068102ce31586e2804b226c4a289050e061c044ab896106fe03b419683650db22da427d86c5126a221c48b8b7912fe1eac431898d10821bc4377810d046a15a4327828f00b20be40e9848b16e609943ab875b0f2a02cc1a08453004a25ca147c56906ca1b144208235131a044408686d9065a0e040b3426585f2))) (q (q (ReplayFast.packedGroup 6 0xb6416e820c99c7035429e4b4f8c762d3a65accb50691037610f832b01ba0d02670c4c519bf1ac42e04cdd8b7e202425784c48a87150c2b4859299b712142c84c0d8b62303266cc31b06122c140518359824a0d6266bc5430ad216425a4cb490b893356092815c99a7057c0d5815a99a30b1c16185d2999f085c38d4ccd843e1722661c1f11985332e32f8b5a9993197c2ef4cc7993a23b2662c31314dd330e0f080a2998302a40558684997f07b41eb4cbd8156029c2cb4cbb94ca08f435985d299731c240fa83d6996f1c24369497b847208d44bd4cb584c6050a659c1b9026132c61f28051085932be0848c3387f61392611c6c9022613dc1fe8c2309a61ad4358834918661752611c6c910061ffc3d487e306921acc2ea4abb8f86200a4e0c51d0e0a1274213842f006201e405e80bf184616ac29b8aba86971bc44e0859284eb09d44de834a995b050c06f80eb0e2d2d9e36285e30bba08cc3258b67108132ae0db83b697372e6c2094ca98c1a1c1c3694ca792160632652c6c9047a297c20785d499471f8c3f94c8783e207845828c869943181c4d24c9f87d62b0a64ec6b911dd326e2fc821f04dd32661ca8397136d325e32a864f136d325601680390505324e24285f1144d0a96114808b057e0adc31282a499230b841d94c1d983a106a647c7d70835323662c88109917033408c41b58bd61b0432881b496bf17ac5af4aa58d8619445524c4986ca3122211c42303ee0572644c25706b5311662284d4990f2aa41e74c85890a165a3cfc79f1095320e0b386ab0ba119d633a8b390daa1bba50cc7bd1026212443483c30d461eb40e381d70caa193c36b89b714322ce4228859098bf1e9c3d1880110d2317a4d9c9b30b25268e1a98357071a04244d186a29903102c286840898ff0f0c620868098fb136c2f143e78a8e0f9c4058c7b93661302636c6d518d931e632a86a298ef12b42674c75882617444c087ce98e70e5417583c28fd718b43f54c7182120572637c65102ce1a8c36a8b7498a312142d7863107d23142636c6d7136d31ae08484e098d3219c436886b103a1f5c40285c508361a0c107805105c609f2633c6d70dd9319641588690dd92ce62458b3898c726642e24c61822613d455686b509a12e7e10f8b9e98bf134435687ac96fb15042a38b7c98af17b42d78c56904f209c3414c5d890a17f43414c5b8c6619f262cc975098526be0ea89ae904f209c2e84c578ff61ffc40e87d50fc6171420b82630ba931562e8882f1056200443484cf18a71ab46154c518b82305e40f8849144d041e4cd8a8082030404005810693bb313c60b8b0503c227741e74c4f83e20c6c1eb4c4d8a9212b426184cf189725d43fd4c4981da087455c4ac381da2b0a5c7c4d1171e0502623c1cb028130b61fe8c2c988b2004417496786da0bdc4b34c4383d60412620c8050f7d30fe28184de86170b5c18546f3844a0d02011c02100461bca61ecbaf131e20d25d7c16d06f114c65568c2110710c2e10582a2842b0c7c18540a18bd2223449c891b111603a410a8baf12c6028445f86110c0e24ac4af840909fa16bc1f58c3912a214243288c3d0ace15e42728387120e30fc4ba881d098a132454285c10a62085c1128808987f042436081371272246c44588290eae219c2e98233187e239409889690482032c1b081410286029c0df805512f530fe1a9838d074a1bdc36c88ee967f2cfc1ea4c3d8a12137a61dc32507260d1a61cc3eb0b5e13f436383fd1592274c3f687f313021f542e8866d0825028636680e90bd202844af8605125613f41f58ac386d6087c56186b30d621bce5038340814309845d78963042a03a42f485cb0b5e185c05088e50d9208f44fe836b10621e7455c40a186d603a4050866f870e241a050c51d043e16bc49d888d18721e4c3cc898110c625e42e1863311a6028447783270cde0e341d58b051316127c32886c10db21bdc2b385aa8cdf0d4c1198b210cde1bca61cc93b111a0d04193838911de234c050c3a517560f3c3b280a0986f0ffc3e487de975f17a42ff860d0c16257c45f892b0b5e0fac27e80e906d62b0e10f8bae842b085461b89630c1a2b0a61bc21512b215240e584fb01d230dc495861115870dac45f4a178ba6174411d8746842b25642a481cb09f603a410a88bf0c1a18444b18c37125508562f489590d9e285c495860b12c618144af81cb09f61524074821517121fc440985930ace1fdc3978141021216640a387f312f21fb44c0888d0d8211ec0288ac307ca10a4271840a958716bc2e285c104c619b42e942158b5e13ec49c891b11161a9c25784b1095a2544578882f10462b0c2e285c104420854318862d12e52b0e2d783f107de2b0c1ff87c70e2e08545e74ac38baa174411b8ac295e31d7440a814115e2164a3a3c74707fd30de24289cf150130d624e843098671f8c3d24c318d5e1bba52acb0506a60d5412c8a54896712cc25a8972853f0a7c1064c2f84360bbc3198a98985b1b242fa8c2d0d661ac45328c21099d30b6364823d06c61754418882f0f52200453286b5099d30ae361856b0dd930a62f185dd05be096a613c4c50fde050a612c5c10d621302611c705093a14742d64c2190021e9a4e1c9c30b21307e09689f693a713c44e94c1d8faa1fca60dc4f11635306620285dd0bc62e2c16f843f0cc9) (ReplayFast.packedGroup 6 0x181c1d583a5153a341c3328439087e158c5368103031904fe441894080ab35ec6ba8d0d19ba344c35d85f110fa172c1b4848509fe103402a887b1a5a24b42048c170396231c61f8ad5101e0e341d288631a7101560228d6b0be21944360848509fe0d0c0768acb17ba16bc62883eb00aa2a0463484c518ea289c34186ad096211b431682c30dda2dbc5ba856f0b0a1d4c02d811d08362d4409f4acb8be2194424284ff0fe61f544bc88050d060b8c2d783eb08362b2c2e24055908e21244ba881d0fa601546b14cdd9aea35ec686836919ba1944360804b10f20d445058d09071a32746bfc82b10d22e0a66ec5cb081a102466e4d7b9af6343412a8d75081a0134204823319bb33746894d7b9a1a09546abc6b912bd33762fb848509fe1b04328887d1a1220a4417898112ea20743eb8815108a289c02a8c3f03961aec496c947125a35c44544c3f990a159c61f8d5a80ab16bc2fb80ed07d62f7463a841b150a011c236805513c3085c66e493380ce2d02497c9e104a20c246bd802f04fd220e4998883090a13fc4e7895f1ae222ba43ec1371ad624bc43e89511ae222ac6ab83811939305e3198c171ae526d66b089b49afb013c2034d7b813601ec4f04b41960a2d040514d7984a20ebc1a94d759aea35e260cc50d183135e61b58d778d7222fa6bac1370df624626b9c2230c6634626b8c6fd13b934366868d6f86c2238a69ccb83193931a62d7886b1a7231a26b6c3cf07a20c246614d6b8be2194452e49cf839615244e78a8981d22a226b4c24f0bbd1c662f68718955f00545574d27825a13a2688c5ed0b5e2de2683c2550bbd121e24381d70b3132062438596955717b42d78aaa87d30fa41f6897296d70d5c0db8352967f06ec2744af9994209540278b6b080d2246683889111250b7e35c82df1a22227216fc6fb05be343468a42df8c1a0c74693870715f21b4c6408509167e101c5828ca11ad6128c16f835699031aec306831d1a4e1c1c57c86d30a4e35a464084db1ad604bc65083d506a60b7c12880c5014535ae18e8d2715f20eac582834f050a178c06086a11a161a7a640c357190213a26b4c60d063a349c3838af90da6136426b835506ae328458282df1acf03141eb4c1d87d6121460e8a809acb20044114d638bee0fac3f8881f19c20cf45484d61809601341ab4d5f84fe00bc14240678622019c6aec229050d352e6a58d509ab71ae44a34d1f92ea29da37dcd150df634361b08d018d72239237dcd151a26347c68a8d011ab61ae43838d5d0e0e184435c8d0d0df609fa6aec61100de0a1c37dc6fb12c5356e35c8d4f861e34de1bf88d29a0332741d28d1f0e0e1ae435d8d4f1a2a355c5a08947074a0d4c1288255009a1ae449d896312be028c69b831b1a0135661f2847b00a210aa686c7070d72258c68686fb1a01355e1d28355046233fe06b8cfe9aab01d45824c9184aa177c1a98357036e32426a7cd151a9e35426a9c3a506aa0d4c1288d3d0636028c0d882309aa31ae44ac4d4f8c22147465b8d129a9b1b041ca865b0ddd32360e785491919352e308851d196d35261cc8b849a8f27642e14d4588be0fe26a1c64b0bc11be64a386f91285350647e82f1119134ee25686c70ad634ec3288233134534fe1198ae49a7b330c1e646fb86d21bec6894d3b8ca21b0c6848c53105604244348355071a293a37dc6bb1a5a184469386fd0e1224ec37d8d3b12be09541428075162d34ee49d86111a4e1b043288d37071a0e945828c9d00ea2e0c142886b1a7308cc3f18d089a6f1944360820f06a60d5411982071a6e20d411488d31a1218cc414881d1a3134de08484fb025a035c4a8856b147e267c4348c2b0db208c464e4d359a661c1c37e89629a67240c37c89069a63256c38389009a5f26040da4d2d91f61bf44a34d2b87322e0a37dc6fb12b134a616c82a29a4f012402682849a4b203c691c7f9147d320612a8c809a430e941e74d1f9a2a1844369850d0a3a145c35c8d13111a254449d894712b20d8447289dd0d7215ac25686d309d622d40e5854913662e2268ec6c517da1cfc68dc56f0de134662d785eb0b853236646859291230d744484d178d822d7a68ac6b91139344e35c8d1186d2241a687c1ab06a93436026893b06c223941268251106a04ae582812a9a0f0da468388d4825704ac05142df8d421a7c16f8d0b8c4619a2629c56b0ca23424417882b100221a462984d09a1316bc2f585d29a0f0d84449412b82560d52682c6111a0701dc1434d018c22339e03a828686db07541b68ce699ff06c4099441f8bbe107c2f34cfd8cbe179a67dc25706ad33e603e815c99ef0564016815c99eb33d445c835d116d33d61b3835f11a9167601883f888f310144fb8b5b09be178c5c0804b08f20b7c2bc859d0872028c217842700d20fe2679c6b919e319bc45a4c9f89fa17ec64f4cef8afe1692676c27f017e0a0a44fc60704aa26941a985df05c22c640278357036e028c35c8ced193a0e9444f831115d609fc142802f00ea0f8c0968406913f19bc4518385113d1086027835709b610844da8283050a002c00a8311045d33b635c8381116933ae12a86070bbd1086210840698ab31ec2c84a5d87fa1b0c279856b18aa1aac3588b7a835306a452e4ce9926e18fc31c84528bcb182420285e499cf017c27f814697eb1ab45fa853c99cb)) (q (ReplayFast.packedGroup 6 0x18f400c483d8576190c41e4d9f85a6367a6d0c32519ba29926cfc375076936762fc85fb124d366e28885231af936661cc890c95e710e45794a1d82de28724f0c0ed0de627841a04d9781da130a06fc0df16d919b636b85690dda19b42c84d958ed609226c9c8490cf9276e1f589da9b231a7c22c86989b1f05bc0c74d8d8c721b8a6c5c08b057d0b3637882cd0dd936261d3829d06ed361e46c8d85993e235a6c1c9751565360618e83d69a7734ec4724d7b85220ada6bac16f06f1355631283769a771ae44714b0f80920f5c1e882d3017e2c3a14bca6f09360a5a37cc66b0df134e620080610e6e1f323b4c1970472076e3b481da998b28ec53249118bf62442634c6d30bfe257c30688bf0c1624ac2f48cc5021231a44728129113a34a664f8d278d76251a634c35f043e16bc19286c9047a0d243d087a5103a1cac3f18c690b89341e2028c28974717bc5d14cdd8f52209261dc6c5187533166628ccb8c161b4a5d1c5af0d9208f455c8ba30ba933162728409197717fc3694b0184662c0265ac16f032132961bc81bb07e9328e14c863b0cbe18a2616c521087519d60b7853c88d711ac33a4bd18d8a2f425eec4ed1a751c7e5ee871e983b0d8c61649db8436276a5eac4f91839101e1ed840680df00440374a198ad628623dacbd50f692f465ea8bd088f3141c23c49a38d86268a38fc46f0e3d325e1b28cb497fb0d945fe4c538d8e314a634c5f519492f862fc8be093b717f44ed49338d8e24ca1f4c3d907d12fd63538bf4983b17dc60e4c6588e2325a59cc46b16711e7e1b0879e92f701144bd4c618d963182628c6c919750f9e27c83e6804703cc0114b2f88de2cba5bdc6c316f52dd62378b7490bb141c42e426586c20992203c46f080d273e27e89ce854b003415244b387ba12ca61cc5f1187127966b089e494a3143c52840dd86d60372557c013155d2a962f58aa4987f190c66249c18c16270255cc35f15710ac61b282b082570c440954a978bda2a5a448c137112114d636b85349443011c510409d8132027261bc36b1179308e3008cca8e871c043a14453926e114a23ac04f08e9102e027840a8813013c2044871811221c2326c4af09621c8c3264b5584160972326c7cd0fca0ffc3264265864a03b4132834896332ab435bc7a90d6d2c0e09b89d500a201e461380c116052c5e1488376959714dc2bf4a7d99461312499c4ef07fa12b42d785ed07d6171440d88230ff21f5c3fa84d3082e1314496c10900a2036c0ad48ed867a17123a3c60d0da504d666981348dbf0a641bd41ff80ee057c21781ff02b5136608984f5188d10ee30687050da50ac611e82b087db0fb411285c4856317d461142ad8f7a0f0a14bc087001600f401782ad05620de4064846902fe05da0bac4dd09b210a209dc56b0a6101be0ba8015001610fc21d8d2906f50156686805506d601bc45e412d8636339a037c369120a04dc037840d090a17dc09685670ad6253c09d8255027e23b41bf88d1061e15ac4a78137081a12142fb85670276095454e84ff126e22243358357125a23b436c83270e8e20cc3f08227146a0e3458283ab041a014405a80bd05120a5c33285e707f610643e787ab06e205841c082bf07ae259445986df031d1d1e12a8937111204ac58b413b926e2224335895d0812184c60b8d27125e2344187887d049a24cc419412d80de04b427f85f710da1f5c2428815190a04ec20d83eb128a072c459893711120da448285810cd6277435e870c825b04b403785f7090a13fc206893711120da4482866b0e8e2344187892d11da1b641938bb512ba095453e838d160a1a8c5c2864b129e2a740958833044e28d42f3820d00a202d405e83fb051210643e787d30f56204c1b885910702058429f818f116529f6335840d125a23b436c8bb515422572496c30f126e22241d283cd035608c41bb876501ae0a54051883300ce0d4c12a86128e8f01bc2fb848506d2241460b895d04aa0dfc476813f874a0d4a096c369120a282c47686d906ae08cc12a895d0d8219446328d08825708a45aa406f86d22414494812b025a257432885eb027e206c6b988d100de253c3a38357026e04b44ae86510bd61b0409f881b1ae623440378cff129e16bc11888ed0db20c9c61588670e9612b4463c94511071af44b2474789ea1b0432885eb04661bd4629882b021221a437686d9141623b2037c95d0d8224dc444806f049a1bd441588690dda1a8c36c8965071a23b456a82311416035c41986dd110504fe4c088630dea29f4351412d926e222412a860906a62c1403a831b050904ae4948935110e15ac2b7894f025604b403788d1027e21ec4ae413f8ca217ac6b98c171036207c2458981109206d409f8746825b08cc12a895d0d8219446848829103a0ce468c412b8ad6253c2b78569125224dc4448935122e18ac31986310c5a234420387e510f625740da882b00de0944126888310d220cc3608937111224d4443812d0256282c05288ed07361c92441c251061e08a415f8087168101be187893711122a74441883300de2cea441c7e11aaa28d243ecd5f04fe089c419487b84aa18244e844078ad615a461b413f8c660b9433e405586d635dc6898d0d1af601545b5835706a6358435c86bb1aea10342c0866b026e0eac09f8607113e2c642f18cc301460c6c6af8407113e) (ReplayFast.packedGroup 6 0x310662086829a5f1c8c31887e498af0fac256856b07fa315c2674cef8212135265cc55d0dc5313e2b587ad14761aac1a084bf0b891cd603087350e412e3642b87209693075c3924abb8452362a553c22900660afa54cc32d1b312a3e1d283d094a32aec2674a498eae207454b4a1d86be2a6250ac21f06be09ca4f5c35f164d24ee35c893a921b0d741928393121926f62b08555003126c632889b111960bc44d549b18ca226f44d589b1119126f61dc82f11a8226c66b588c4935718cc6b985eb171921c662789e91ad920f66b9881f109217ac31982f113551ff65b58d790145185628e85091af9163e30385a289a72a442fb881f1092121433d4477834205021d4caa71a310dd64de8a60864725d440e8ce085ab147430284308567095c1a9418186be238a009c83d1b66287414a8da9002a02fc6d1894712ca258c1598aed056e22fc107820700260ea409f88e50d8a23941af85f90c5606040f68cb9079a0f5c4ac838d08ee0b544af8da1173d0b562ef85e70c0a0fec49583eb152213e42428b9a8303239444e813101da327c55c892b0f261e643fc8979173e257c3028a490bc625441fd84f105a9004e50e80bf1b4636a41598aed117e258c315890705ee004c169895e80270a540098377143a02fc6d18da905660adc103820f15da36cc4b289470c5627ac0de838d117e241c1b3896305ee177c302892b1522209403ec7c30785004e14a837b06ee06cc0068a1d017e368c6d482b315da0adc103820f12ca36cc4a3862b00262cf40c080190c4622fc483836712c60bdc169895f06ea177c2f388e5076a0c8c302809b01da24ac03e8d7d113a2a44288881b02ae0fa64bf810918750dd62ef85e70c0a24ac6be8c9f14ce2272169c5f9154e2e7a009c29506f60ddc0d98da905660adc103820f15da004c0068a1d017e368c4b28db3128e18ac00a819301b6040c169852113d60c8c5178a6706ae25442bf81490b4e21c4366892b0bbe24cc4af4323917e241c1b3832312c50b4e1bb838d056e083c45f890706ce258c31589eb05a62544533832391ca36bc55c85df0f3218144bc8a9112550b4e4ac836712c60bdc2fc891b1272222c25686c3136213b42b58a19133e1ff42f342b38026287414a8da9017e368c315837505660b4c45f8a1502d60dea169c90705c60b4c4b142d5895a044c26942d38bf20a5410f8367064636e410f87750eee25fc40e8b9f0b86257c352820d0466095c42088e4817f0a546d482bb07d2258c05f895f05a60b54191c38d131d0b560098a1d052a36a415e858f041e0aec1718227117e0dd448386510b5e17e44b28db3128e0b543ba87930f721fb440d88450b8a1a0c1f283eb064624aa2c7c62900310c8e23d8367078606f4234853f0ab625646d5858f0a462a3c55942d59b520a5415e820f05760b8c0098a1d044e22fc1ba890705aa2394360865112ca246c445898110c634240b386a304761b542b38377145e18a44f380a5018e00642218b2f16ea25444ac85090ab6169216ac367072636ea169c2d50ccd02fe6d48295057a089c1f4896500260aec1ba820705a618142ef85e305aa10141918099017e031c30a4987898a266c55c4615852a0ddc6d98013001a00546cf873108720fe4218852313690b4e6d48295057a089c00982bb06ea1854063832305a6263a30ac3e91b520a5415e8227117e004c0068a1d1b66251c4958c9f113a0fdc15d82070c2a11a400c898f06f618a44f381b30c96367c0c98a6706ae15fc4a8814b095a13bc2d28db71345185630a898e8e630b54332461587d236a414a82bd044e22fc0098a1d1b66251c4958c9f113a0aec1ba8965040e0b4c19180991b3e0264533857f1afa179c2f1866515e61b344c343e9852a004c6d482bb06ea18541f487138d72241230ac6b912c10fa614a80131b520aec1ba82bd044e0ddc1698323018e02fc1bd81b313ce0e346d9800d143a081c107801507d2064c37186b901b6040c4a288bd06ce17e41da87110e261854333895d0c5216bc00c846907ca0fdc2e2851f085e206c1fd8d2e8e271c4c30c89291816178c1f5864b1afa04a428584e30ace1a8c43788670f3a20745a447138a3e294467743e9852a004c6d482bb06ea0af4113837705a60c8c052837b03660584171820f1b662874101853f0aba158400c86290c96186c1c686b9128a245c44388bd12ae0d9c2fc83b50cce0fa43ba87930f721fb44228277078626bc62e86830b1e2acc07980e500c2161e389873087d317e41b388630a6a1a8c2b5894f17761e5c3f8881f07d21efc4028c5d0d0624a42c38a5115661626076889a87d30d9c4438935078626bc2c4889b1566294407284bb12520fa42604bbb8f7a21245dd83c29b7729844de8b269b7309bc119820c991703cc0728a4d949a322a6dbc56b12b1300e38a8c029b6b03943914db38d7a1aec4b24da99b52263a50ac01315da0c4450a49b192b2258c4af8a4f13622e7a6d7c90712c60bdc6d74db1886210a4302840a9b5f22fc4728a9912bd369e0d989e705a6028c05f815e907b0a541bb837b036636a40098a1d060e369c41e4dab9b560f0a6d6c325155936ae0ea889c9b530a540098a1d011a022400c89e906f606cc51783b519ca0b8415a86289b4f0a54009822711e60dec67281b30145369647f890311ea35ac4804da38c8a)))) (q (q (ReplayFast.packedGroup 6 0xd4c1ab8b6b05c204240518ced12c6083c12a84050c0e33ac09b86a905be1a3414280510df203b41a0879b0eba050c27d84fd124504be0018d76816724dc09b86c30006017c35d866b0166140435c88bf194233ac3038255113e32dc6b0835306ae324417084dd0ffa078c676820f045e169429f892b1a26251c35480ed025e1a9c27e8d96845f03040638284816724dc33581370d86000c02f86bb0d7202cc675860704aa227c00286d31ac2168c1a98a9d16d62bfc49783c9160a0a146af8665016a040c57981928167000c45f405f926e22ec650860704aa2abc0278d7d136a0a3c1a98b6b00160b840518ced00ea08bc18882848007000c44186bb0005009e1e4835480071b040138d57004e356c01382610d8604dc001805f0d7225643bd895080bf009c64f8918800703b41b586a900062dda002c6051831000e00284fb0b0203b4001866b004e0dac36186c50d4e1e6c3cc875d0fea25e45c48d970a7e02cc35c805f12a102ce6ce87850dfa1a9410f80b30b85017e35c850d11ca166c45a4003804e000c4f74005804e000c4f7802700061b0c36080051a62252c4a0895b193e24942868cca800b1b1436180270d721a9c002805f12c519de0848a0a80bf24dc01386c30e0e17fc36984eb1ac219dc37488d904b22d0419089371ac2087c3c2891f00be17ec42c80e70e7622a246ccc7d06ad21661b586a906821e6c3cc875d0e562fc40a14785993e24aa374c921193e24f233bc50d12a104be4cd8340800b0dac130813711b6238446c85ff01da361c2868405000a27dc61488dd0212003427d8b02804f000c1b586c30d821a9c354890512ba253c4a280ed12ca009c09789570cee234410c83410f361e643fa8979171222cc64f89290dd2258438089370c0210145ad85e30cc6013439dccc307ad1ba635286e88cef087c0018905128a2594097895709f603b41b586a70d520d043cd87f51b2e14fc3a18961128a04bc4ab84fb0d4e1aa4076836b06821e6c3fa8d97089629dc3cc880512f21cac40a875d0d8a238c361894f0d82257449a86a5193e17e449485c317821cec0a08109144a0d5c2b382330b2e19dc64d473b89f62efc5b981c50b1a2f845ff459b880a04dc5c589f710b2042401281bd028112762fc85c2825f24dc4b280ed0d8a238c361894f0d822574001890506d6098409b86a50d521c0c09788d1043e0d0464f8799125225e42028507093a27dc26f8961009617e42e1862b0dc6166c5d5412f81da0dac354873a804f251407686c511c61b0c4a786c112ba000c482836b0d52009c4ab812f11a21cee10c834112ca000c48287030d86253c360895d0f3225e413081370d4a327c494849d12c21ba631985f9172904be49b8c9f1252141c4fb804b025e2aa2013c94501da1b144718003120a0dac13081370d4e1aa427d8027198e0dfc46886e91262365a374c937060a251429f8549179a22cc6b08cc2804f251427d82e312ca03b436288e30006241448b893506d61a9c35483a506ee0a24374861b166a3554468821906821e6c3cc875d0fea1e145b98d97171214fc5b786e30e761c040138a6b12c11ba636288e3000624144a280ed06d61a9c35486e9116624c45c446e9874a0ddc1188baf02d61ba4185813e8dd324dc00986e8926324c43fb46e990660024554449d880a141c3008c23093a295c3748453085e0fcc22e8a0d0fcf02f403c477b800a140630285090da6181435d8478800b10144e0400380060dac36186c10d4a1aa4002896512b225444af855717be258c17b821f0ef60d04280879912561cac4bc84050c0a17e45678cb10b891dee0768d26800b1ae4002450186d61aa41a0877b12cd00166de89370a021b1447186c3129e1b044ae800312ae00141c3837d070a22cc66388d10eca004c64f8d6103c624a45178c1f080a127c0448833032601a4214c03b08511ba6300849d084d1406361894f0006255c2808507128a327c494400580061b0c00285570d72255c2ae876c8aaf25944ac850912a1001636186c10dd21f9c4b2895112be2f7c4b182f7070e22d42ab894701da0dac354821f0bf2327c590892b046600125efc70518d1274663489628fcf15743e2c6b90edb0e1c45946e98006123e6a889568007000c27d88c71ab6000c27d86bb118d000e10f800284931b8c35c87108007370c0014145887e290465240058c0a2742001c1d5000a0dac36186c50d821aa41a0879b0f321e5c3ae88150e561ef40a2836d02822dcc5ef83c3072a0e5c3748ba10e7a111c2cb874f0eda1f9c247811d0006092464d4005800a0dac35386a91b860d043cd87f508963702223c593088e165a002c2f505ee0b9c0ea836b0d861b1436086a9077a370c1a087930f361e64431875d102a25e40a2836d0282051c084826b000a1f142b38dc512ca25444af892b0a1a139a6e2c6b912ba253c51289288f8b1a94351861d0b8500165ef87c50ade2dd439080050e9e04723e2c5970d46123c32e87c50fcd370e0768dc1918e36fe35c8d269b7b1af44a24af995f21b4a49dc3eb14ed24de49d893698bf15ac62f49d9952e276433d4c4198820f0a6dcc81d1ae536de3188b7497b7122c5ed4daf8f660e2a6d4c7230f99368e0f6888480f701ec13e4da187fa133a6cfc08b0321366611e8b5e9b1707b41e64d6d8d5a2ed26a0c20b04b5) (q (ReplayFast.packedGroup 6 0x28a66cc065010a32360c9803f0ac20f82508c259142124de49b818c979307ac3bd4897870e0df444b88b2805f00bc01e842a93f301440aa49e581e2323241fc83f0d191a9612a83508833288420c400584aa2792001c6a50006001444d888913f21b1436188e3129e04a46988cc719b224945e44cd9911207dc46c8354978b0c8435046a5800a1a945e24b9b84aa27941424aff856620ca571c45d0ac5225e0098cc68d4b00144fc86a50e062592352c00512ca0014001889b0d86253c44b850f125214144a284eb12ae00144fc870112c21214001889b0d8a238c361894f02521a941f585f715c60f2457f88230b8a087c45e825506ad2bfe35387d70fea106c262805101b60552571c0050006226c36288e30d86237e53f894e912f00144fc800311361b1447186c3129e34c4663812906aa0f240ac8cf706ae095c41980f508470e04459402783ee0794051400593f2000c0028027112e2ba446f851102521b4c6b08355152a23642118408804f000c0138ae30a223452571c0270da61ae457f85d915c52d0636288e4804f1ae466c400593f2000c002889715d2237c288812909ca013c2048355004e2364039815c800b000c4fc86fd000a3364288889c800b27e437e870712c633ac37e87070e121aec001889d12b2356c36288e51716001454a88bf12560fec10f85f9090a13e41f58b9b168134c60948a0a9a2701cc0af4ceb8dfa3366361895099872aa44594cbb87e6114a5bbc12302b52c060ac815f024e01c405145fd85ee17f4395880504de2c045bb4cb78c0a14443694cb383d632c60aa8ca581f2321e07a88329593036c3198ac898fb08544b64a1f82560c4450f8832907f0c640f5883e98d3031c34c4c19870a0df45f888d1198e03e407a801310652fc6444838506fa234439d8cc697c3095c2f14bcd979a13b427c8920979b24f4279891e973b01cc5ce4bab80e6028a5cec1eb02bd2dde17b8c5c93f327e457186c511c52b8e3628d0091bf1b0436288de93f3000c57189f911361b04361895d1716253a579c06b19ee056c45d803904f927e65798b770a4227e40948b8b1ac22c2e5338a9504a210240f38b0a9717095453349f98a4230b4574860704aa227c65086bb03de013c6be847506a62dac03b82e1014627e40af8665045e00e45bcc43907f22b5a5bbc0031a292d16303861108112c1612a86071942168c2bd804f1afa2dac55f80a295c72c144828ae312ca000c5a2889a969b27dc4944b418d4a2d025a2c889070e0e141be88b311a2331c37481ef0aba004c0c7819302da03e44194ae3960a259458289050006226c11689570d86253c360895d117a0d9c001889b0d4a258417b821f0bf22b8c27589c50a0a24a430c8945090a0fac2e288251046207c3bf87d71092326c2098c5d04660fec6a14ae392c217e410f89570006226c361894f02521b044ae86a51106251427283fb080a24a42428ae2968317ec5bc422d91120e1c1c2837d1166234466380130c821a3418c808913220aec14c8aa915c203e411645d994ce176454a4b0595e61ae45828afe961f102454a4b058a42017c67880b30d8607bc00989510252056467b80f510692c0e3828cba95ff000c44e4af38d72000c02f8cf101661b0c6b0889d12a214440948a1b0dd21a3427181eb14820fd429b818e95d31b04361894a912f1b0444b4ae389f20fac5ce8412955f2d3441944758bce11d42ef48e78c7a114a24cc49917ed2286473838706fa228243ac37d10e9239e473838111452aa62aa856108a527063228452809b2704026813e94f3253c363895c94d706340c881ab016e080252bc63f09261a5a23cc4790e1d295664f894692b7256c4924a398c562642517c233071a0d42506c4fd127526f665984de926f24dc4de4871926e21c23fec9370ff9282649b8b0e93ff24dc57f49e9926e369a05fc937017d004e49b801293cf24dc69e41a9926e06a24f2c93719b1277649b8d70938324dc6a9498b926e2d024b3c93713b9256e49b8c86926324dc661492f926e295210ac9370429249649b8baa801f24dc0074017926e005a46ec9371551006649b8018914b24dc45248d9926e2c1245dc93713cd216649b8ae88fb724dc5044307926e0c1a3bdc93713c91cee49b8ae28df324dc3ed46e9926e28e20f3c93703cd1aa649b89fe8d1b24dc51744ff926e27a2051c9370145078e49b81e2889f239436589508167280c483405f889e331a001c05f12ca24dc02f84ff120a02cc36288e31ac21b044ae8003117a09541a983ab13162dac57f870307ad13fe362805f11c63584361894f0d82257400188bd04aa2a7449b8255070a0e1c1be88d11166331c5758a2f025620ca059c05f12ae259449b805f000622f4360895d0d86253c36288e310f624a427f825506ae04245b58d61153a1a9c35e894512761fdc397859b120a04fc0598aff198e01544b0860310fa2f222cdc0ed06d22a32097c5670d4502ce49b80ed0d8a017c47186c112ba000c45e82550d86253c35386a91ac20d5c5b5887b02122bfc49483eb1276309c3fb80510f3a29e413e405f8d8a34043608d57126e017c09b812f0c0e09544d285df1ac20d4c5b584211689017e3628d010d82355c059805f025e10ec280c6b912c5017e49b80b3026e1b0c001805f0d761ae40978ca119d6181c12a86d31ac2) (ReplayFast.packedGroup 6 0xa74004814512a623fc23f89f30296268c6a9414b853a0024116814512a623fc23f814b1aa5122625683eb14fa2a920b4c4ad02d220a41f5872688ff14444a4852312460ff428d893f110221fc48784eb021204940a88af50ffe267c3f1880510d205a43e282e3042a25542f886510ba21a0c35585b5091211fc6a68b2f17691f165b1828482d31834552895482970024440822d0f06052c1ab825102d1052e11689f3001220dc035887480130a7428d85230a2208b40a284eb0012052c4f987c5120223f447a88fb0ad6012c1fe801111451f163e2804b8d7233aa004c29d0a36148c288822d028a13ac0048109009604940a88943120223f447a8da511f615ac1fe860d042a28fc14287ff04661f8c38c49b18c1a26c42b584ad1a7a27946b588b092870a740a28d5700120544092804b02120a7428d8523045a13ac517856b16c2247c6b583fd1286135430682150ffe0a143f18b6384662aaa5b0c56b0212148c2758a3f0ffe1f8c5b0835304662aac48c4b61824a012c27581090ad628fc4cf8869172e331c6bc80a302a20e341a78a4f0d9e0a1410a8311070a233a517c5111911002614e851b0a4614440a284eb0012240447e88f511f60ff454987ff0fc6284e1ab82330e3100460788c4c801308b400480110f8926c648f88c19ad6250a406c549153e2a2a3e2c7c519e100461ab825100221e0c0b4c0a302d20362004c22d053a27cc28d851109d60024343806b11811a1e3db880d16c21a1a460c22d02aa002414e89f31ac20d543bd88bb016e23041c386869183146c29188c1007e0a1c30683e108ba117c15f82491405230611486b91405002611689f31426002243acd2302a9006e6b5801a90b726c44a6400990ea2304004806b10b60c0c114825104f9284e3c18a1306aa0ec46b080a2853b0a744ab49a381f2268a0efc78303bd277e38b876b048924de4318936934703d441b429d853a241249bc7f91302133c35686b10de228bc2ea485b80d603e43c1815503bf077c051429d853a231a3c1c07103d6055214ec965096e08b40a284eb134601dc4ef810900960484092814b029e25744e2856b126e28fc45987f9133e203c4348b97198e216c0518251075e0ddc14d82cf053a20cc13e8aa90f05216e2b58887122e24d4052885b12c2293c5da880b1931216e03b860f042a216c4dd8b63050d326636a86d71931277e11689a300ee12dc27589c50ad624dc45983571a46093465849a3828a08b44d184b70a4a04a420484eb06aa0e3445989df167d2ef63778d4d0cae2dd25c3c6ab0dca174a59fc549039e0d2c35689e4934712dc2928129134603d407c8357049a20ca4d1c4b70a4a10240948d6106aa0d5c69182dd02aa01c459f80a2845b0514275822d120a23dc4788877117223fc48085110a46146c47e88f511f615ac25683fd0bea133c59687fa845b123c0a2822d134529761ab8b8706a9268e4d189650a36251a4d1c8bf12ca148c4af805f125614444a885f514ba11c46788a031236222c4d1422d977a08b43e24dc99166146c4544dc7929e146c49e4dc586ee0d4c5aac2d716a91c4638b856f0e7d08b60a2822d0ccf1ae44ae422d828a1ae41be8cc7070a08b446889610e221d9417b866705a618ac3718aa9053218a24d1c4ad0ad6358427580130eca1a3412e80a506a60d5c4d1838d0212052c32d8a3f15c21fec3fc899f0a7e25d440788690b22164c26087ad088a071c6364dc3877e164a13bccbd04ed3706021804709a92eae1e184470b2e0bd45cc404980922eaa589c01102da2c4c0514c818ad6254258dc54901e22c6a63bc1cd190109b6030826c952715ac63b446d88da2a4a6dec64504910466195811896fb1c845d082e707852cb61f5881d12ea087c2e28b2d15ce16c42d98b7c965b0fac40e8975165a2a026d3c1c70b25361e2b58b851ae3268451f420d8ad62e5c4368801147e251a0a2c1451b6608326afc2550c06178a54fc7f110262a7a106c25514ce08344a28957041a253c256856b04aa13ac679c9a3053f192c23a420d9b3632820a2c145041a0a7c6794d53870e22b26a1c951128e2d8445a4d3d9242229c5b0c56b0e750a7e6a889ef16c232241c2856b0d72348c6b0851b0a4613ac495894711a6004c675829f106a022c0c981890a7e05ac0b7856308ae34e40328155019204241838a3f12c61fe4242880f0b2134e66b0868c9a47053c5e44ceb81ea03e441a4ca38212348a644c6b912a1306607a80f90f6d1db607a80f910190836482820d0ed924de4a2873b895a2792106c73b0296083239dc9650d7a24140a28b650a4a10344a78945095a255c48288bd12ca15ac1b38889110e245c49a85cb09d604dc282801d045a0e1460c896111a22aa417b868d166a02941c685f914321de44cf8acf1a72133a282c5050bfb0e1446845059112004c346883303d602240b68188853f048451141458252144448281450eda083607a80f919f620ca0a2c1450a2225920a2c511120a143c28284eb0eda251449483eb117a087c1b38129041a08ac5b28929117a17ec4ab888902521cec3708aa9028a328c59a829909d2258430c838d0c520fec17b84850bfa192c209886b0fa62eea106cd3d16ca222467581eb041a288c419420d84ae0834644829f06e624da69ec88919b233ac5b24cd983d63362675ca11145a))) (q (q (ReplayFast.packedGroup 6 0x71c222447f838e2d22228c00911c50336066851b110503360668d51019a255a1f3c4510a5e3032066c00919ea03346bb80cd00120f9c48386b901990f9e6cd85230a2213ac68086b912a2251c0b4c4ad0ad60e4c1928169123624e4495847f12be17ec1988b2d0bfe1e843fd877710ce258c42083910f5a0bdc1f38acf0472017463641698086317c53140cd8012033445e890506c6238a066c8bd120a00240668168883f048c5114169920a05a42c68945081a172c2758009122e221c4e288e30ad6087c20f87a10f4a1e9c3d18c5f0f2a20743958801102a21a408b8a930d460fec32585dd0bd21a962b586a3189e303c2c981d708d9107e2b5840d0b9613ac4258841022a08cc11a841f0c961a8c437886d0f3a200455c8a9301e61a566d484008b1b2514292816909d604be494800911c6221c48b8935099a172c2fd83eb165a1eec3d087d11022219c4258841021208cc11c847d082e0fec2f384e90c9604ba20bc4170826099c2c683c288fb121c6088a21082e104c133847d078631b42c586f08d0f1b543ee45a3835a0ed20b4c4eb0012168c20681690beb25142b588e3095a24d448b888712ba2c9c0e787a318be1ee43f6880f10d2045c3d68a4f0d461b5436b865b175611160eb872518da2dbc2c884450981168e00480fd843e257407e892888ff0ff45938c2115250cc62fd8b2d0f42219c42083310d4508b6056822c87630d141a3811512f50cc632582330bc10cbe0458c8c84270fc42e241ff8116064c0c4803f0a722b8a0e7c97f10c633120b4c9c5125103f62fa8935122e221c4a288e307d616bc2e2881b104a25fc4c088630efe29946288a5f065e0cc451d865b00ae017438840cd8726238a027c47b1b61012e2768944805f2f744b04009809e00241a1847f03fe00bc48088f110ee1aec47d804b00a201dc20488f5152a033447e404b83fe012c20581cf03fe012c47e88fb1202225c47a8933041e088c10688c2805f0024027847f03fe0d0c017890f10fe254c07e894902d2014403b8923019a1aec49f40cd87fa17b409b84ad09de0fac4998417042e08943e787d10ff225d457a84cf098a068c0668a4c82d30024027847f03fe00bc35d81ff01fa102c49f8169039e248a0b4c1ff01fa25244a984ef1266083c11188cb041a168c0b480db106e03c4456420d8c1a27ea07eca9501fa012c03b840883ff35843528b04839f283c3088ac70b462754217803d0d2a3412017c47f0d76002423f804f03fe01dc2048a9500e201ac0178d61179a084c0848121024a1a1c05187e11af208341c68c9d0b46073c4d88d871281084e038835706aa094405183b1114107fe017804f08fe002410986bb0096102c0ff8bcc842711fc35d802f009e11fc004804b0816084c0ffca0f0c222b1c0ff803b13a9084e027847f001200bc02587270b46084c0e7c8ab127a24844a681cf10191c9e5688cf0842715ac4d889410e7622ba025c129152a05745a284090ef6138c04c80c3018a0fd41438ad7086e00f41fc402f88fe013c00488a7005e014403880770d762f34004804f114e11fc6b0804b021204940518d79193a0e3c10685a30bd2216c4a5893d124225341f584850ee6084c20d420d9af23274568820d12a1012e4f9804b0ef60562017c009009e229c205847f005e1aec6b08bcd0c2223242d1402f88fe1aec004804f114e102c23f8d6111021c9c308802f0b451c9e004804f08fe35844538881024a042443a87b7014607ac0af804b049a051446283850e4d1ede1288d79193a0e3c46287b710b715ac5cb8d8710da250440088b08f6f252c42d814506062cec3db48c58c1a2312458ca3f116122060ad89f3009520de4408cd302be07ac1be80a31af223aa07ec129053a27cc07b80fd106d233e2f48286919b35b426846a584aa04a454a8a9d0d4a27cc57983e291932324017c02f13a923265e4815c914f0a7407a88a6918b085414248b189aa0ff448f48a981fa20ca453c129053a2a544f980f907c521d609080f502b51c9e39388cc809f013c43a895891471fe46778936809f013c43a8906912f10246d28a9511f9013e23f86bb009d20fe55584f307fa31123b6c8af116235ac453404f90ea22fc43a89470eda002423f804f10ea225c30285a31ac20df44a88c9d09da350c1c2883f11a5225e5e6888d1272246c445837d12a224ac6a18c9d0ad612b42fd8b2d0ff60e1426888d30212004c5088a1b19d6028c0f581588edb0024027887502522a5467d8405053a0d54271838d0ace225c3b683871151225e4958ceb09f22cfc45a404f90ea22fc004847f10ea013c45185a3128e225c6b0840b12a213b402f8d43145a37141d780490146128421748a3801211fc43a804f1146182c4a3895112be2f744b148a3801221d40278897928e25444af892b04bb087c499404f82520a7454a804f0812299c1aa84e305ba06ec024825d0146057400a800d188521d635c847e8f8b1fdc5454727919223146b588ce88ff11fc48245058342134223fc965070e22cc23f80f901ea20cc1c2889711a111fe5b280090a0a22245f883851552234459a82990c7a022c1bd89e912dd0bb6052868c84ef0bb413b429d8252056c0ac80bd0ef508b60588596829715a45f34145844e09f41818311014500be0928077042a0a14143834f005e12843ed4009845a) (ReplayFast.packedGroup 6 0x331c1f58471125102c64438917126a0d7409b811b0e9a1d443a787170f9608fc120872106fa100c0eb8a45198e0f0c23880b112520fac20a407d92fe24341ae8c3b10c60c94067813700fa11fa067c0f307e21aa44cd84c880fb0d744bf8c3b1822243443188d107260e1c4598887122e24d413080cb01ca033c0bb85350fee0df43ce8cc7156e11c4009820f106601ac07c832f037a166403e8487858611aa23fcc11021213344438917126a168c23f8241090e2d344ae447f8b46046c11f8b56845b1a8c2378b6f0e4e1e4423f8651078608b417f47278a8e1a8c2378b6f0fba11fc0d9471183ae0f0c05885988d5303cc379433f928a0cfc48246a581ca304a2d1c7230e3a1c5c3a8811b012a02446088d1d0daa2dba19fc5a30046002419f8525070e22cc32ecb6508e301dc0098391106608a4045899715521c440b780f9197600fa19fc4510726168c01180090a1e11c41c388b30d4a197419f890c8d4b0e4c1ae83871166212c19fc7a310d21e8440e8975044a085c49483eb041e22244438917126a13ac1be833f198e2efc54084c500260e4429f85470d5a12c441987110dde1c6c03580f919b205ac3ef80a314860c0c46744718a1e24a4444845106ba168c192802300121a94084865d121a1e843ca897506820df454580db198e22cc0098391106601ac114808b065e11c401f465d821208cc444838706fa22cc6638013072220cc035822901f21972352c88906ba0e4c1928387109622cc3d0879506820df406d8cc700260e44419806b0452022c197803f029e11c60ef83e106062a8a237c47108de1a8a32ec32f1462077a2d1c8d1070a2412241c0cb1065114635c845088fb19444d54419849e178a1b1c3031af5008e011841912b103361b183930199106635c8418819b03342d144198046255a1e0c56b09e6336a07ec37701fa0dea011c0230d760f0220bcb390cba1f7442184830e490f064b286bd0047008c3c7890687631e84425810909c50cc662f884a8047008c3c788be84db319463686ee839f245461d41b397860f0a0bbc0e516d905a643787a9109504be1a585930d5a31ea011c387004503f60d98176819b1dcc06686af14c9008e01180fd00831ae445a40238f1e251c3c787270082008a066c6510be6059c3b989ad18a101062b589511116246c2b380cd0082257c0978b23125504be2b5856f08de0d8c1c984f907d617ec3db87bb0f421f4440888671876210411c841880830d8c1c9873a80471e3c39380fd00460d8c1c981371236222c49c89630082254427684ad025e257c2ff821f02d2103419881cf0f4a1e9c4bf87a30e56200440a87b910d22a4c37886a307f6100436a86d70c961f345d585e10e6e075c1e0823304d9073e1928363072630ec4208115022e08d40e7433181e60fc44c341cf86c60ec438b82f503ae1f1c1e1840114a105a627683631afa05a2097c4ed06c60e4c60e8b27039e1e8c3dc87ed101e21a42224041870a234c07e89391116246c1be8c9d0026008c4b18009099a01044af85ff025e341c495412f80820d8c1c984f907d617ec19887b707f61eec3d087d11022219c61d88410472105c23e4041843e0d8c1c98b270bde1aa43d087b7025d008e335870f0082087c48d888b1272254427680228083168c266895f196e0bdc335836307263674020866b1b3a0bdc35287bb0f7e20145f2891b12561ede27c8b2c8d4b0bdc1b183930786246c49c892b038e1a923c7c6b901f91dce3d188690f4a1f8c11e85f3170e059a39dc21f064a08f459385ef0b5e1e843d28795103a1f8c55c8b8709761d2a20cc41908f911a632284688d4b13e439d45a387261944351886f10d61ea43f1896a872303d40b68baf06f60a6414885a3031206340468555002d008e256832506c60e4c17b85f90d4a28643bc87970f46267c64d8acf15720e4411c8235004632f45a3427582da1b7c00b40418086010402282748e4f1c9c07e473b8bf22cb41f584850fa2211c20d86830826017432a865114411c9e0048d008d4b203c40c881110c61f0c40e86f10d460f0c36b865503ae2f3c0e3873e81fb03f4482461d87f631aa2fac23d16b91636618834488d702c404b846b0f1e0bfa07ec38701fa22ca110c9d5007a10b2109c221042510662c2858307860bd4133841881fb22f407e845106ba00241c980cd126a245c4438945129e15ac27685f50b96087c30e840d0b1a1dd43c987b9101e206c55c80db01e61c9c3d387a318be20044348109022e2a4c3d681590d4a1b5436b81bd0bf22eaa393c325072630ec084811702b20ec40de82f507851636276856b12fe1fe4431884115261634351461d929e13b42b58887122e24d46be89290bf62cb43d0886710822cac35145f5928a253c276856b06ba0e4c4ae8c1d0be903f645e845106ba0e4c06680fd111225142fe84f91252087c30e86a98bde2c9c2d787a10f2a207455c84bd0b8903f6228835d019a24d448b88871112251410f838511a203f4206812f0c3b2574202837d198e107c009883301f201b426f8b9d02be2904354412f872608f42f78b270b5e1e843d287a712fe1e8c4ba881d0fc620543dc8869173e17142ea85d3088a18741f7840681fb25141ae8393001204bc07e471181f2367a2c6c23314d1107e07a841e888b1bc435186ad0daa1b5c32d86511756)) (q (ReplayFast.packedGroup 6 0x37c107821f066e22f4188841d1322159c52083f50c8225840d980630fda1fdc3f888630f86042a0d9c7550eb2218c3de810b902606ca031c22509f603b40ea8369028e018c3dc886317ea105a031c1d509f60da40768147151a089410b83c318e609ac4368815190a2654031810b0b0d09ae11284fb17ea2f0c20b880e81bf002444d894512ae07541be8cc7015614fc2a488b3070a23444718249071a222434680a501da0da44438917126a037c3f687f710c61f0c3ce872f07860d04546832b147615bc20f424991121a345168013175e2cd41bc8377106605bc007864504920c1c14b40df92ae25140558549116622241c288d10012226c0ea837d198e238c34680a509f603b41b48887122e24d406f87550eae1d6443187950f7a0d041e186af0d6a28ec3778a770ade0b1c1f88b8c81bf255c4a280ab0a9222cc444838511a2002444d81d506fa331c471868d014a13ec0768369110e245c0a380df067e0d0435a826b07e229da19fc8bd12ae002444d8a8d0a9222cc44488d111c61a34052801303aa221c48b89350f261e5c43187bd078608b42b3856f083a107c1148482845b07543cb87bd07861e6c40a879310c615042a384fb0de21a8c36a82c7045a2ffa135c6b506520cac49d81c78e2e1ccc03140df92ae25140558549116622241c288d10012226c1be8cc70d1a02942a0854701da0da44438917126a09ac02987b90f76218c3ca834101ba1abc194885714761c5c37787df0ade196439f40ab8012226c4a2895703aa0df466384fb06d222244438917070e0e1445988d10156083c10f88bd01be1fb43fb87f112fe218c3e18813067e164c2b3841d0d1a238c1c981c7121910760448311132e264455486450cea114a06fc225042e083c004889b12ae07541be8cc709f603b41b48887122e24d45df80df1b2e306c2648a810e361c5c35686b1129e0f941f785bf12521ccc3ef861b1552117c47183930f3e0d2c08485670cea13a42718453083a0234234445f925222f4444868d10f60294188895d00c623cc32b814705121d743a440ab870e22cc1c280091136255c4a284fb01da07541b48887122e24d422f87ed0fee1fc443187c30f3a1cbc409833f156e0d04546814703ae16642c988e30d5e0cac055856b04d604743a78ba1025f04bc377445f89f603b40ea8369110e245c49a8d97183613245408ab30d5a253c1f883ef12521e4c3cd879710c61d7440a87bd151a051c0eb85990b2604240558567144a25746a68bbd132a0e4c1ba44518d5a1b5438f441f88321eb4377811d058e2d5a20cc5470daa31b45b782c70ea62f643514417927629dc03185bb0e66214436a8816882b1ad4194832b127629dc1f887170e661d34031809117b232f20e3c1d7180a071a135c00906fa0e1444d8935122e221c4a2888911a2331c0ea80ed09f6004c10f868d014a09ac3aa875710c61e544ba83410d6a29dc1f8885716fa2e842b78a3a84d7327c49484fb01da0754130859b028e0424028835506ae29741c689af05c60bdc13589611586190430084a107ca2a1c34d43e18dae15a437843dd87ba0f644848a7711290dd627d80ed03aa075c2c98b7d0ad61d3c1ba87f701be2acc08e879b0eba166a1bac79d0e5e037408e859a867f1b5c2b48dc30de10cc63038418865f01744bd407d86ea2992004c00900fa25620f5c6511302218c64141df844e093c140407d8d72255c004c0090d76220c00440238eda22aa004c00900fa251a004c07d120e008c197807d00120cfc0ef84f909da008c1c388b512a224ac50780770e1e02cc1068229044e33ac5bb883483bf0e1c03e832f0012008c19f841506ba0e4c45a81eb06fa254464e83310212280c446801319d6056c0ac806b03be20d40ffc29102da0dea0f5c07d116a2234197800900460cfc0f58a0f00ee18443878a03041a08a41138ceb16ee27b20f5c8b51406017c446841f002633ac41a806b011608a40ff8cd3007e07ac05183e10606117c53744158012239219fc387116a23941c985230a2213ac446895112560d741be833101663274084801319d6105419f8155041a077c4b183031ad60a1c303895e867f33ac035833e882b004c114833f944620d2197c96500fb1ae44a2807d120908fe1028246845b150404a856f0459071e1e184870b3101f6228835d07260cfc0118009070e22cc03e894f0ad613b42568331022e04241c288d1038e1fb4407823f098613042c980db07d606f4494807702ad071e01184ad09da15ac4438917126a11441c9800912fe1fe4431890d15261bc43518b850b9e1b5436b82cb198e105c23881c7125214fc1f58c5480fb0e1c03e85fd09f224a445980230012197203ec451070e22cc19f802300120e14468807d047f14fc5b281c788e2004c1c8883300d608a407c808b007e0f8461f8dbc816303cc1f88a070d5101f646884cd06ba0e1c4598325019e01f43dc87cf0fda203c0bb81d7016219740e340b186ba0e4c61d80b11219075e2b78da6838f1e8c434835d11a20e4c1c388b3110e245c49a826112520fac54084c101b61ab425786f10dde159c2718123025e06f40e3883300262d920e3c06b04520cba097c3c30b320b1c235407d86ba0c9406788d1099a0e4c1c388b312fe218c61d890d00fa206440888130f8625d43e98177016215bc0e38bd3025e) (ReplayFast.packedGroup 6 0x3682116c4ef12660cf4244420d83ce075c28f807719aa057c0ae80a301a6127c2148832840b227435c889a83af0d9c45e41d5887e2cc20bec21b0c660ea209dc5af0bde2e5206cc16d14d6036208ec3b9096e001a085c9a11475037e5168306812b2cf42328b3305b62612049c485139d020e041817c80a70b6c3344007800e014c4834063936e0e8c2388bbe80a71c4c003c47f128e11fc4ac800708fe04ec123837d193a258c4468cf10166014c1c68393077a239403188bf0c1a1a340338c3c80c7087c1c988e506fa32741768369072623941ca8397071a075449c888b123613ec0768ba10e9e024c1a089cb00c5024e445891b0491018e39284fb01da0da41a087930f361e643fc875d102a1cac2cd836d02120d6c119826f0bde0dd4236854716de2a4c63685b1052e0472029c47f19e2001c09d824703aa0df464e80b3070a0da44b189391116246c44684fb01da002402988bf0c1a0c4c04a820f066e037c472879f083e04340eb8dab0126117c08582c310821e843d387a312ea1d7440a8869028e018c0108b6f042e1c8a049c36901da13ec0ea89630c1a0c4c10781d70f3e043449c888b123629140a3875512fe0d1410282250e2e1c8c3b5809283af1ee43de897f0eb20d140a3823300a20a0206fccf101660c4c076868d067e08344c8895f00a201d43158147149224aa04ac36912c618340ea837d193a004c49c888b123613ec07680df11ca1a3403380a5106a032c0eb80950f761ef43e0879512ea1d6440a826b0681025604a83691236222c49c80df09f603b46d582c7045a0d043c9879b10c61d743fa88150dde166c20c8062845b075427d80ed06d21abc377886f10ce21b43978975102a09aa0ebc3691236222c49c84fb01da0b9c2b784171b560bfc3c682eb06821e6c3ae87f5102a08b40eb42eb89f61ad451d885710ce0fc468f40df81da0da455b879310c6037a173c3691272222c07687210e7a1d3c3c482ff1b561eec3de84170f2a1d642b58ab70682166c195811c80a70da449c888b1236075427d80ed05d60b9c6d587b90f761ef44318759028e014c10f8975177e1e5405583410a8e1abc42b86ef0cb21f7a175c36901da13ec17a82eb0ade087c0768369082e0d2a20fc1110f3d105e3dc87bb10c61e5451d834086970da449c888b1236075427d80ed14aa0d2c1a087930f36218c3fa88150de21a8c5df8445088e1a1a1a5c4fb0d5e092451d834b0fd221b42a38be285d7087c1b480ed09f60bd449c891b03aa0bac1928ab70f261e6c4bf875d17fa014c0a342f585ea2dcc4be8daa85d70da449c888b1236075427d80ed0e420bac3dd879504920d02175c369111624e439287211236075427d80ed1b5609241a087930f36218c3ae88150b360dd42a38b6f083e31b42d8829789622142124c0ed0d6a215c02983f1028e1fbc53b413b88fe017c23f895902760e4c23f8007071a0e5c1ca824711ca22343358009077a092420b835506a6257c08482330ca2166c68487e30eb5092645f821f06d224e4445891b03aa13ec07685f9133a014c02c873f0e42215c1a0879b0f321fd44bc8bbf179d091e004889c827711fc4ac8cf10012001c23f889d01da0da427d81d5123624e41c28249052e2394192879f027621bc3e1879d0e5e1ea455b8469040a0d1209dc369064a04ec4a880ed03aa13ec3cf8111021a24e4445891b01be2adc37982170e2e1c6c39187c70ed60bac4af84210f721eec4bf8975068a073c123892b02162dbc54044218ed6075463980930e7d0bae2f5816705d61b5436b83ff0fbe2dbc0f58481101e1662175c4850ca217c40b38c410d5a1b5436b82eb05f626dc2a38a9f0895037e07681d509f61e7c088832506d21e6c3cb87f5102a1ef45df80630a8e037a14bc0090cd6227412488bf01660da444680ed082e257c32885eb0b5e0a5c437886b0e5e1f8c5468ab50ba5105e12a86071942163c21087fc852f0da449c888b1236075427d80ed0cd6059c35684170d1a0c44241820f11e6264414c862b0c8e110c637829712ee31ca241c1670d5e17ac32883410f2e120c1758bba890f181c57c424986d2222c48d84fb01da0bdc6d587b90f761ef4431879512ea1d645b9821f0491120e32885eb02ce31bc24086d50d561a8c6db8d470cf511fe35c800688e31fdc3ce8ab688d718f414c82b888d331cc1e1814705f6008453d41b38aaa363a049c09303aa13ec52281470eaa1d640d9881316de1c4222fc97105fd10761f784c8882f029469c44158a8e12042cc433f8c0e095413f42978ca231bc35182eb0b0631fa135ca8d082a051a124cbbf06822acc3578a3b0a8e1bbc2b78c64825f0bdc2fc83c30f761e5440e8b4a81571e546c14007800e2592031c0ed177e07541b48d9703ae1ab409740078012226c4a2895703aa02ac2a0854709f603b41b48887122e24d41c2806307260c943cf8111021a037c55b8ab90d52085c39180070e362dbc3b8810b0e4206cc3aa87b9148a051a0d9c6d512fe218c1a286ef0cae091a085c6d507261964377886f0f861ea456f83c281bf0e4c3c9879b0f2e25fc431875d0f7a0d140a383c305862914133873d18da1e243778c6505fd018e004889b128a255c0ea837d198e02ac29f854911660e1446885410a8e13ec1b48889110e245c49a88e3145a1a340528249071a))))) (q (q (q (ReplayFast.packedGroup 6 0x22741be8521107a327446981c319e1074619280ed09fa0fac2fb8a0d01621fb43fb87f312fe1e744bc83470682170408682171a5d073e19280310c0e046408e81d112560a0c43787a9155a073c4a84283864a03b408c811d0b021bbc378864b0c9e2d6c4a884ad09e22ab41c387a104bb25d438f41d1864a03b449c891b1116103427e83eb0bee076c37786f10c96159c12e81d105061e841d88aad12a10a0e3ca897513c109762ee86151afa0c8c1d842598dae1b5435683250b5e17ac32885cb01da24e448d8119023a16042b382570aae254412c840d04ba1e4c3f6881b108a0d0414083870c6216fc38a854d098d0a062e0867d0cf60fbc17d8c0284bb25fc0f5861d068d09664958409141a13841f487ec84af0c9407684f1155a0e1c3d0897508a1079e19285eb1272246c445816710de21ac0ed87a90fc624ac1a38aad036a14740848c3312a1076e1f584fd01da21bc433879d12ea20745068ce10d6a27820e8c6150bb9070e0098ceb03de057c0358175106901962778a8280631ae408e80310952019444e8785117d055e2c0855717be2542032c11d006212a408e8031117e24ac2908bdf12a21c1402485ff04ba257a024c5210da500c602488bf12c6019401880ed070a234c17b888d1272246c4458119023a12dc1dc8a550bf224ac1be8c9d19e205a45678bfb00a201640ab80cd11ca0c9455c886117f905a610f85f901da0bdc08c87750eee1de44318795103a03741a086af0d660ca437782130e36195415681c303a1033624f868c806301944b188bf00920e3c64e839311ca0e3407682f7111a047425b83b914aa17e449586050a3a280c67883bf00262cd4066849102ae01444ce84f112a2307c20284350062109a0abc51d0c0a10bc16a840507ca25442788ac280cb258c45f89391236222c024811d0772227429081e7070e280c678805f03de004c675806511ca0c9417b8119023a160412b81db0c6218b40b486d70fca096464d8acf046a01440ab810910961e843ca8ab90d5236d212cc3250eea1ddc4bf879510822ae435482351b6905a608e85810232076c31882f70786087c2fc832502d202445228acf0eea1ddc4bf88630f2a2074420884b0de22ae435484bb046a0394428871d181a1d442b8811a84af1ee43de897f0ef2212c5948ace83b7087c2fc82f70786095c0b486ab0b86206c4bf88410ed2212a0b4c32516d2076c5eb819702d1095e17b83c30bf229140578a33159d01960098ceb03de1484446829702be02fc41a80650d19079e290888d071a0e4c472835306aa096412b81250242079c41a80a300ca057c1c380f9116909ae0f1818e82eb05b405f818c819b35d45fb40bf8aa2156c13a4049809222fc4b1895f019a2392024c8bf12be258c0248119023a12dc07689391236222c17b837d193a19442f98137077235842c08a55107a16bc169821f1256234c315863119e202fc0ba826b046608ec5b58353071a0ebc0f180a31626029441a89b5003a13345d287e90e4212340e18c4082eb02fc52e851d01a620d401d802d006600e415e82bf05222ecc0f180a31722127c0ba84310d9a16aa122c55b0325012645f8d610232047444e896312be148410f82f70ca20df464e8245053a2544499892b00920ebc1a9823304d734245698c9a848b20f446983b919e2004c675411986d2046210ac60f042a339c051420d8fc22aba08cc119048a083208fc1e702be0564038811f0145091608c835d1a0108b666f84c6841b0d7447141d7824e05720a2c07102bd04660eb82050776047425b83b9023209546b08145041a24a428f860900ee21ec1ab8285024a08541168a370cca01240518439192a127c592422d84aa11d2106c4b7077204740a28d6104aa1034122835702520484092894f1afa13bc13589610bee08b410686ab0db2331c6bc87fd03ce01c450f815f15922342135c60318fa2f840358832848b103425b83b9023a05146b0825509d6142c4a78d7d1abe25842fb822d0ff2083436c8cc706ae1ff4084812102a228fc50f86e511a20bc43198d631b2508b62fb83eb095a24d4443891704aa1fb440d8a8309821a9419e80f3152217141f38cf2841b218c14f86ee828b358412a8521185a2e2c650889f0c0e35f40f78077051e057c64882850e6232543fe80c716f104660eb82050776047425b8119045a24a403b811d0a3e2574444824502520484092894f081612b4135896105021b646638d79041a09340a2883d11a10a062f586510b5e22240b3886710d620743a587e31ae60c9c37a88d1198e287c3fe424591120d5c0ae825103cd08b635c8d61045a102c49585210c2201dc563822113aa3414141803b05a20122116c52102522c2a08cc205081a1024116895d05da0b9c54a894f09de0ff414084ef03ae098417585af07fa12b41a1898110c6214408c87191a9a0ca43a8876f04890a0617586ab13020a0445142ed8bda2572173c11d040a142c4a784eb05ce0bae3f6881b0b5e0fac4768a8285cf0ff43fc8af502120b6e4c08a128587321c4594119895a0d0c3fc88a310a22bd42b98118845b103420481d7040a04742908c2d0d720b0c4af8963045a2542161c5211529075e0eb86b906ce22fa14bcae11a71012628f81e702b2057c092804885031b942e8426b8c1e2722124c3db07be1742123c4ad09de) (q (ReplayFast.packedGroup 6 0x25fc3978dad069205040f182c903b9040e69986d28203204c085402d9a66240c01688f50c161b4c01688f501ff145c024c51d036500b600380db120600b461685211172012446a8cf5017e2c0c48040bf95721e644bc872b0bf6087c2d78ba314be103c2e240498a421aec02488fa805b103401686bb07ee23ec44980db1206040c0808c9f01aa22e435c805f016602fc0b4827510be35d433a837b11fa06ec2b3829103b60ed40e1890081671ae4059402d920600b401d836d11fe0dd447a86b9006600e443c80b300be33c407c80ff112623ec64f88b906e630fc1b1863b001e05bc13543758a3a0dd2024cd33120610ec45c821f193e224c02480cd0bfe23f4499890086eb182c61a436d86da12dc2c081b2819b144436985ff01990dce15389cd1575037e43c88f9078a18ec06f82ba86db1aec47d436985f20ba44db43678ad613521aec3a7162d0d2e16e827c84d71544135434781d213621a2c437087e192219fc82100c90cf626884cf022e097219bc6ed0d460b146364135826a056a197c3a5003a241a191c1a3048900260fc802700110c662a98cb4860f1914473415799da055c13f42f7844a333a09ec5470a8212fc09e42479326028a121c4a114e107ce1118a9083df151c20e417589360c640ba41e3833211da0edc0651896091a0e8c567107104f616a85c4825f0d141a38243048229ea085c4f5135100c608984f50ad6042a003c0030d76001a00ec13d0d7a00c4001813d07722514003801d025e2582085cc5f155a042c63041b38006001a0bac6430d4105a624b864317f103de07b88a8827b00c44b241398ca217c42e8412f8dfe0e141c388d11166190465c40318d7600c202bc057065d00c600180311ab5047e2908003001104762d786b714c9036606c855f0aa609d208cc047008a1752066c60b161d00765b28003070e074408c8137096e0ee408e8031116600742fe855d1112004c066812f1066022c08f83110606028c0f1816b031d04be444816d175e0dec16c829903c60ed40c78175037602346718452823f2224114808b08d60adc15f82910c8a078c0d98452819b1574444868d023e07cc0448311031e064c0b68373020600e4479401d83a204741c380311166157408c80ed1112160400e81db117a0bdc1c288d1043e327c4948139078604bc3dd84170c5a1e544ba8567156e0d0447186b50d1a033438f81f316a504e60ed8031117a0bdc08c80ed003a221c48b893502d22b3c09c813d11c609144308ab8827b00c40e8811d070e22cc2ae8119003a22f41c288d10bf2076c17b8887122e24d40b48acf027a2b0c1f281bd193608cc0288c9f125204dc444868d019a02240c9835710ba2e4a00ec00307260e340ed838703a2046408e80311166238c0768a2d175e0ddc00e85fd023f35d45d788890d1a004c08f8b35062220cc4e08aa6803b0e4c4718935122e2224443838d117a0bdc10f85f906a608cc5aa82d716422bfc0518329065600740528be883b70da408c41d18006074208cc00316ca0e1c0ed81d10062046408e4197832e2f5c357834682330ee444d88b303de15742fe83910026329408c419f90c625fc32a82390b190676431897f033e067451d8346845b0fbc318822c83b7076c5b242f5895a0bd20bec2ef02f900460018010853f1b2414f42ff89da2c6a14ec4ed05390a5e304829685f7115c22c86e285eb1a9c326426d88de09b2178c5fb0f6d0bb62f583a882fb17bc0be42eb89de1222173c5f113b10b6e1cf8b6885ab0f7c606401189da0042169c6c7107d0af628885d8855b17ac60b429f8bde17d214ec6c315250a5e2878ac48507087c50e42818d823662132c00304c9091e363824684bb011c23642598d8e2aaa12bc7071b010916001884a83ff000c42041eb85ae35020edc38703a200c408e81db116615742fe888900261a346528ae083cf1ac426341db8062226a0e8c03112c9055e18180a2823f004c4448d7506ee2ebc14882991066078c229808b048904660c9808b106500c635c811d0062047c61681190b0222740ab84ad09e203b40e8895f038623941c9832503ce2ab42988b19070e1e842d8825c83a304740188157095a30b444e81190b0216bc0e888e507260c940f38b1883a330b444e80ed02ae13c4254892b039f12b454187ed07fa1fe456c82da8387183438284a915f1047e4b18031023204742c084b70772047c0e1888b123624e44af860703b623941c981cf0d561ab436a86d703a224ac28e81e712a211e436941e7864a0e4c12b853083b7181c44683b9113e09541a98b6b0bbe0b8405186650766188c3138a030dd20c4415d41c3823e046408e865101da070c0ed88e507260c940f382590d4614c4437886b12a21ea43f1884b195e06d20edc11d023e03b40e1883d11a6223449c891b0b5e17ac3288137006204642c083b919e2017c3b28a2d0d1a078c18881ff071a076c0b386a30d5e1ab436a86d70ace07ac3c987ed103621141a08a0d041e28e414041eb8bd626040f58b5f07f608cc26f8b93162626d20edc9391236222c2f5886b03b61f8c4958b5f0c2234fa0ffc88d0d1a0c443b281e30dd230f459a8d750932214a0e1c58109d614742ab84891255047e018811d0772070c446889d12be14845018cf100be2bac0f78ceb02be01ac41a81ff023d070e018811d0772) (ReplayFast.packedGroup 6 0x123a248c491091d15762ae848e8bc31c2c24745158a2a123a290c521091d177e37f848e8bbb1c2424745098a12123a289c513091d07d60fa848e8bb71c0c24745d987ce296a003c6ff000d175e380831d02d117561fb83a88ba7174c49a437d877a14341be451d8a3a123a273c4e7198d174e35c89388b9f0c7456d4007803a001a2e5c1e31a350df61fb841d002a0df2188c51115290c0e188830301451706013825114e6278a1c8c551072105160fb81448b7f07dc20c45bb877e01dc23045a384aa2afc2cdc49708dd163e3698d9b0751163610d8b5887570eac2c3c1e5090d160e1fb8174835334841d2823107a20c240d4457b87ce18a22b9c3c50e020c7431c83e70d3115c6038815c8abf0e7c32a8add03fd07260a38143039229ea2adcd7d075104c609881b703560f4a2a9c48306f10eae29983cf0756009a2a8c46f00e2125a2a6c49707a914ce1e883d70642125a1b8c32701e603c40728af70a660dc2024c2ef0091152e1e3835909c514c609280a286930d7c61742d19b7220a2061c3d105a206ac06180a2858b201c31b41a1847a0d7c1928003069227ac0d08a61142a0b14054873484cb08f42d7835f064a000c0768265156e2e8c590811302221e4c3cc83ff13021cac3e68cd1142a0164392451f861a05a40f284a8852b0c6c57d40fd802a0a5400980fc870f009c57d84831109027624180a3013a0f320e1c38703850e161c3838486eb0e1c1ba4373870e0dca0a7c387029d0c361c3830c8a070e1c4ad4247870e091a100c38704010a461c3829085630e1c1584009870e00220b4c38702d1055e1c38156842b0e1c10a44ff870e2312002c3870009009e1c3802689fb0e1c5804461870e1182273c38710e1138e1c389fe89c30e1c4f341a9870e06a226cc38713b9135e1c3898a89ab0e1c4b344c7870e24c220cc387083112fe1c3892489530e1c46e449b870e27b221ec387087912661c388a4892f0e1c46c448d870e22ea244c3870fb5121e1c386f889070e1c27f40a3870e028a23fc2d104b50ec612783b088f315bc5eb859288ef039c623437d937a13921b6c5cb06f909d62e5836c84d7172c13540538b96014a0bcc17904e903fe07f827488eb296413a44739ad209d20efc1df04e90cc619882748047172c0114005800a09d2238c5cb14f111be550827488db172c574446995fe09d215ec2bd04e90a5e14b827488c32e6c13a445f88ea09d2159c2b304e9116e2738274851f0a3c13a4459890e09d2228c87b04e9111e5128274888b2bac13a44438bca09d2220ccfd04e910ee44f8274886b2d9c13a443196b609d2214cb8104e910866118274883f332413a441d985209d220cc92f04e9105e6058274881f15ec13a440b934a09d2204c9f704e9094e1298274880b176c13a424f849e09d21fbc40504e90fa6331827487cf197c13a425584aa09d21efc5cb0c2d0f1630182748787181c13a43bf8c1209d21dec60504e90eee3008274876b172c220425f8b96097a1d9c5e704e90ec62f08274875f177c13a43a98bc609d21cec5dd04e90e5e2e5840a872b172c30943938b9610221c8c96d04e90e3e2ff8274870f222435c888c81ab116c239409781aa025a027c3e500a2013a1c2c16907a20c6c27f437d85c219a21bac07702520c644f1802686e722943b2802686db04fc1d28b5506ed0d8e2428cd7078215ac2a5859718ee070463283370d05053e013814f13c50cfe63283370cf90c662878afc861b0f5c1e8831509fd0b261d28376848f13fc1ae824684030a440f8893109fe0802148c3d105220f5a158c4ff048d0a4619084fe84eb199c4af426b8942026c307869f1a16090a131c51b0da5067e1cf819e847f1b644dc41bf822206fc0a04219867e2d62100c30d079d073e2a4875e83870f5c1e883ad13fd04063f88100800f001c48241bb89a2133c087869482f3180432f869881bf00b448240978a7605e201bc03708c20fe2010c11301da0c9400187ed0fee25fc3fc879d0e5e36b41a48af50682050c0a081e30592325c01080a7132a025c1fe877101bd06ce0018327073905d609184e482d30f5c1e781f709fd047e67b8cf88217182c50040bf86be02fa081c23303fd03fe115820708e9037e131823e819b1b0c3fc8863119902ce329823b0bad017e36c8c0880930864137402d9a66240c016860d0da6017c481802d0c1a1b4c27588fd009223d46be8003019a224c05986bb194223ec48080ed039d0336481802d0c1a047c36940b391fa235402488f5120600b430686d3026e224435d88fb0a4e160435c866f02150126481802d0c1a1b4c2548517036500b60668049120222e448188f5005a02cc10f88fd0d7623ec64f8933112500b63678049120200b445c40cd8092240445c89030c1600b2024c8b9120617fc36986bb11f6012447a8c9f023e224a059c5af0d7623ec1f588b90bf6000c64f821f112617140668511104a235467a823d0165036626b8d7c81670c943ce87a90efe2adc1a4892d04e500b607f8103005a23f402fc5090a0606ca016c8f5020600b429085131126327c47d402d9a661ae402f80b319e2040c0168903023e133400988f51126149c15880d911aa20b4045831901be157c0ba8193032205ac10040ff81fe040a085c32500060fac27e80ed10ee23dc25680650226309c3f687f700b6))) (q (q (ReplayFast.packedGroup 6 0x34420eec4e30e0e13fc1a783d48387006c29080cd041e00146e383eb0b5e17b42e288230fea2a2c45584d912a1006e244801b03ee118200dc0cd02be00e4011812509c6048420680050386077400d8833072a26ea00dc1c303ba03340af8039004604942718121000a0e4413d813f198e132c26c801b044e34da265c0cd0072008c09086bb02090e464dd86bb003604120eec15f19520014066803901b6008c090894f1066089c2b588d103b6251407d83891165070e011812509c60bac1a7828503ba103400283950bba070a175c12509c60f32011c9e3004e062c0ae8023129e0e4428a894513c6009c0c5815501b600140ee82eb12c10e4601189e3004e062c0aa840d09961492011c18b004614820c5c0cd04f201c424b83508047278c013815500461c1c1d540239416331c4f98005081a033401c801b0702008a00dcc1901ea006a07fc9c5131224a207bc077138e0572066c0cd03860c242e040cd819a17741c840cd8316152c12682510a62009c2a88571000a15ac2cf87010dfa03dc07f8ca512c2012c4598d6b05fe24a43f6807718e203322cfc18b0a96094401385510ae200141dc89651a6a2f746934571929e1bf44a84551825215c43844531804e051429881588a97152c13e848980e2118624b84888317062c03b84610a9609f2230c18b11d22714002852306ea11c44e38077029e13ac119825108c20424092821518a62582230c24d095a00140aa8ca511660bfc3f685cd036609665058cc68317062c24b83a5078e01c4663827d050e09341a786d11966108a0c5c461000a29fc0c5823306aa0424092815109c60a1c368892909d6138c14386d1129e0ff412c882f10020d9a12cc4e3050e1b4412c894e88c314841c8c5db12c9062e2a5835102a209f207fc0f71289001612a800501fe154413e40ff8aa211841e1820f04aa299c0c5822701fe192c1c886bd08c20f0c4b24391800a0e442dd86bf12c224a44a288d10e4218cc65f84d30bb5062e12a8a6706ae048420c81f7013611841e1820f000a0e4410985bb0e3200e401a822910a6057c38e8665087210fc2528a6d0a2a167c0c589610e4324a44a7894511a222cc07882188e3b095422f4719887a199422f444d80062f344598929198e25144a786d90ad6152424289c288931134224841283f307e424f848e8e2b093c2ea445b8baa116c389c23302121c320d6c1ad014518766d7861c896b271c59b4115896a045426846e7815e07642c9461f90c6187c2008c2b0f8e1b54314461f8dce21442e6861f08021f24305471190722272184c309004d02be057859286c70d8c0ec8c848b9b218c3fc856b0d62133c35585cd18551c3e03b851902bd02be05785908deb176c0e186f503d2138c1e741dd863a07742f083ce83bb178437a4143828207740a1421384aa04fa0f3c5dd0d9505c62a98171014503be07783f103ce084a386c00315991c2e3028cad0c291c2624b8b1509ad128e2f084a280130c6409480090ef51c161298a048e0725d440e8c2488ab10bc22a842c8dff120c1bb426b863e09aa097c0a5025d1be6308851d0da51bd624b81fd03851bce6be839c8de30c4c53846e9857e0ae405b82d9835a0b62367c3f7161916860f481fd01450ac66c685651b120ac22a6c325000626fc50a44a3894616842a646cd8f52263216cc2d901451b2e18683cf03fa120a364c12903f6057435bc073092e29fa353c1c50c85077605381dc8ba7007448241c98ba607220d0c5d3034109962e9826486c7174c1b140218ba6008234dc5d30fd50da62e98368866f174c19b468d8ba62e6209ec5d302791a1e2e98972825f174c09740578ba6015a031c5d300c519f62e98c6c85ab174c16a43a38ba60e8a0ecc5d303b10bd62e982f48ceb174c4f042fd8ba60bf2337c5d316dd19a62e98d1c8ccf174c63744b38ba612ca331c5d3142d197e2e9880883bb174c0ee465d8ba62ff232cc5d317d9194e2e989b68c9b174c5e746438ba62ffa219c5d3086518ee2e987148c53174c40b461d8ba61f9230bc5d30e4918562e9873e8c27174c560460b8ba61f7a304c5d316e1181e2e98a468c0b174c53d46038ba626522c4c589128903662d480d90b5917c62ed85f08c03192c02f45ff83fa125a2fec39b17a61214209841b00ba28821d5c3ab0a6502b63bf872f00b2050c0a38109015a2ac41ab45f583d2028a2f8c5590dc50cfe4e381fb0b590cf6600833e84cb17bc132412f8d9204ba0ccc6cb067900861b08020823b1b2408e41978332065a178c5d305e1067e362819e8bcf01144ef40318d9600c20cec6c5033917963618c5e816717cc05943678d860d9a0f9c63303e504e636081388b9f183c2e745e3835a343a2c1c50f0b050a560fb829480bf1b1402f423f8d8a08fa2d5c3611b59042e383810a8013026c00440078e02001a2c0c5810e1914962c085248a57160429545298b0214a22b2c5810ac9158e2c085628a4f160429344a78b02129a255c581095512962c084a487eb16041fa457d8b0215f2247c5ab091d16962d2848e8b5316a424745a78b4e123a2d6c5ad091d07e60fc848e83fb07f424741e983d2123a2bac575091d153e2a7848e83f707ec247450b8a16123a283c507091d167e2cf848e8b43168424744a38946123a24fc49f091d15e62bc848e8aef15dc24745598ab2) (ReplayFast.packedGroup 6 0x12dc2b5810f125600ac47284cd026e20e429387ff0e8e1b4c3f18963154a0f0a087c4cd0056113c4728611141e1b4c44e86fb09d6145c08989470ad628fc401872f0f520d1c4c684e7116902d6266839707721c1c2ee8d351ad624ac30886bb128e02d42918077018a10bc22a84aa816b00ac472889d0df60c4c4d38c9c805702d4002889d005622d40508d26816b00ac21d88b5000a22741dc80e7016a34d428086d3063a1aec4a385af021e15ac28e84a312561a842f68ba8821f001444e802b08761b1c45a80e7077202d469a850105be1b4c27586bb128e12b40ed892b04d61be424b81cb06aa04245c740b5805622d4002889d01ce10ec05a86bb128e30e44958bdd0df102d62ee84f5039615ac35d89470a9201364d982fe8057001444e83b91116013464e80b50d8e13542ee8d3509ea1b642b58d6b176a24ac437886710da1bec35d879d100220544a38a3f101612b40878975064e03b453b874b06822efc01540b5809a32742668d4f01690cf62d78767176902d626a8005078609541a98b93050a0d5c1e4849719fe02d40c443139236222c189803111c90c4e5ee8212806303b42b584ad0d8613ec018811310720c94010821d07422e3c3ff899f068213142258675177e074c40288690b7a0cf2117c79d0e5e2adc189814681831a7c6c884a7045e026c060825f9376097a094c56d0a0900260948355001201cc24b43858ad6218c3fc8c2b054a1a8c35786ad0c3e133a065c5b701950e0e25f80bc83730c5c05e40e1813207940dc811e818b10bc4ea842d018a03821bbc7170cb10dd6414828086cf10fc1fa43598e0e332a189c051133107762ee81dc86132bbc15082d7075d0bae2d783eb07de0bd2169c7c90d350a8e1518598854b15a463342a38a5e165a13dc541098109ce26084b1095e1a1a0a7c14f11c5096663484a684a30bcc525424d986e226a11bcd6f1135083600388e28413088c2e44207977e1a1a0fcc309070907a61298ada822307141d08110834f19ac4e6860f0d310446088819d0ade069a014c5db0dc5007e00f802904e507760fa83d6838717841e881c3079d07560fd89c70d920f441eb83ad092e031c0fc8acb0b59030e06183ce838707a4243412584aa0efc09241a98c321bca0c5c23316ba09520a5c3bf0e29035e2b486d702960b34057847903b103360dc83f4819708dc4fe40bd91a21ae446940b78042283204ec3bd0da5001e45e80cd017a062c2e98207118e259404e800703520774663409d913603b41268251046625840658cc7074a06a427081c3079a027416488b309f6178c05b854900aa035c15181d50dba0afa0eac20f015620a468b40d7874a0de40ea80d71415032e1938961113603b4001824d04a2221c32886d904120e340e184fb00aa0964419820d0196253c2568c2b10de219c3ce89750e960d045df844b13a600ae015860684b30dbc1bf88d1054a108a104c89b01da08220e1c5db038617d41ea42078ba602f4066889b117a220c4a2858906a60e341d28cc712ca081c104c9610db20c9c0018887122e16bc2f586f509f601545c1886f10ce21ac3ce8975103a1d2c3f186a9068207bc33a8217152e0bd2103c3a5198e001c0eec4d50845070e0fe85db07a906ce34f86a10c460db20c5c5d305c602f445e831d061e258423e88d082c715dc2d440bd817a174a0a8c255077e11bc092c3ad092e138c57240bd917a053c05e812511a104ae3cd87990fea25e467040bd8b3619ac1878255013604ac1ab8151153a20cc50f82270ec202f405a80c10cca0ecc26e84db057e282436e86470b02118c2d241518426095404d866b02a20efc22f864b0cca189c3118965061e1af415d86f5011211320a8c30f04aa21f41428a9d06a6125c03a855a829f22f412a8961078a053c189801d120a168c43e8a9d1afa102a0a7c8d1117a00744828125842603ee1bf8cc681c300ec0af40cd917a00142e9402f82be03042d6402380d6357200dc3ad06b1001601186b90046001400d892a800b0334002807706ea184435d8523072e0882011c01b1252008c0f6802f01f61c3a017c023019a00142d7801b12520dd44a78945095a00bc6528207044e173c46889611ae6206c07083a50366331a070c023128a00bc3f08ca4805f008c0f68005003624a41ba894f00ee053c25a812509c6362c24b834f157e00ba011c8b3004603461c08cc68047008c00d8929019a034441980e1007214646bc853081c3033401183a51166006c4948077162203840a7c9e3004e0552070c01b12520dd44a78945095a0014238810901c2012c2b582ff18961342070c1fb05d503461d280cd04120dda011c01b125201dc09089e3004e055407a88b30702096200dc01b025234c44f1818b13e6331c013815d02aa1444652842280371034066820f000a0d0c13080230212048409284e3003613ac0a8814f122e221c4a7847107fa16bc2f6827b128a14540e188330406089c4dd88d1072a15ac1b382d30ff61ffc40e87d50fc6170c1f684490ba218bc4b2865b09661c0426a85d70bce3724663832b01c2058c06841c3829e033411488d1003600141078023021213ac238894f04f6251428a8d6b12c2259438084d50bae37241c18cc6829f008c092801b029e05440ee800508da148428d84eb0212033410781c3118209ee1fe8af51aca)) (q (ReplayFast.packedGroup 6 0x239400484ad0ad60cf2004c00912a107762fc891b1116000c00e83bd12560bc427c848507d61f44408884710ce106c2fe839b17a6017408fc56b06c500be00e802b0a4200bc48381fb0bba1b4c2598cc705320af41de8381008207741e8811f08dd0af645f81fb111604dc32883df081a007c1c188e485330074483802f0bba07ec0e4402f9b7e088c290801d120e07ec2ee86d305320ef41e1892b117e0fac0f9882510461e743fa82cd1a76106415e802f12a10b3655c80db02be28240ac4299803a241c29085dd0da607ec6df8223005635cc40d8981036a0fec14c892b07be24cc159c95109be15e427183d68533148400e89070bba1b4c6b9881b1302184445f828103aa34ea148c56b09da194417f804d039a1fb43f881c110c6204c6158a4f10160e7c33e4263925635ac4a8425792160dea00fc35f003d072618783d6837f06fc2af81c91982180a117c1d31982051a10cc54f06a9004e00980408403009c0694097812e16a2017c4ad09de086426080db0a7e00ba0fec1f50083010445941c38abe0bf4342402d8bc200b40e141e78db621320d9c637086620ea0a9c30f03cd04ee14c82ba821f16fc233410b8a4610640fb8d1281c30e9415940c187c215a416683a2805b120c0fe82908057038408589190cd600740168707018200ac3a386b9113a34a445f402b81c2030428985091ab600ac35c889d1116254405b88e48057043c07085090cd60074015802c821f1ae407085130182295444e402b8d72254401588be821719ac00e813b005903866df810b0cd60074016870701c21ae445f860d021e2544076835912560c7406082df09f6095c1e781bd0366054c22c840f1a76131c11787c5116906ce07684fb104a208c11787f51a762a2426a88b482a72a5c688862b041e088c25a410b81823452070c0c11a2a19ac00e802d01c2042c1ac8918821719ac00e802d00060dac35c86bb12a2251c27a856b189212b40768d3b021622d40e58381171e19dc64e410b8cd60074016870704021052070cc9f1b7d0306070860d09e60d0c335801d005a1c1c0858747063a098c6ad852101820f8c0a986b900ca13420a9c027063a097c0d98071094e10e41b68d908183038438387470a420c74085860d09e60d0c16e83d502a61c1451b80c085bb038438387470a420c74085860d09e60d0c16e82e10182163a070c66b09b219ac26e84f3068619ac07086b90642331c5a0892b09a222fc445891b1b7e136c1c7858f04660d7c17883318f422a62190c4e702d313840b48321090504761cc86d90239038633583310a4207ec36980e107ad047e04c81b7023d03860fd84870d26038424744f38cd60cc438383ab1a01139e335833089c30f442c3816889bb1c1c19844db89e6315a26cc10b066113464a8851113a1007e2f7801e84bf097c14240b789ee12b405b426581da2e8c023821f04c90d662868358836706cc1ea44b185be001a071c4b101c6130a267cc2b00be236a080c10118350c5e47a86fd12550bae1f882ea84e72f042e48a850b8a18c409e85b304e503ae1f880eb150904ee28e8358817b337409d4033806602f2184c3170179008e01180bc854f0a9c1844345854e0d1204ac0950179079e0f380bc89971b2c05e44bf8de202f225ac6e9017912ce28f80bc81fb03f405e4303860602f21c3c3870179077e0ef80bc888b111405e4247848e02f21b9c37301790c3618680bc86bb0d7405e4307860e02f20abc157017912ae36f80bc88d711ac05e4013802602f2254caa70179128e4c780bc80df0a9c0374499969e02f2033c0670179122656a80bc86170a9c1854471910a02f2237c4a9017911b63a180bc88cf126405e446395da02f2230cb350179117e3b280bc88ab28d405e444f854e275a044c0890179021e04380bc85270a4c05e42af855e02f2182c30501790a6614c80bc856b0ad405e444d8c7a02f2225c2a70c91022e04580bc861f0c3c05e42a1854e0a8215dc2bb0179023604680bc8893191405e422b854e08aa15cc2b901790afe15f80bc8877190405e4229845202f2113c22701790c5618a80bc80b301645f9412f871a04bc24144238a16169a20accc70a060dfc05e440b83da03d4288812302b10ff6280896085a320943fb80f115cd0ade1688d16853735fc68b409f813e079427e41f985361bfa026c5490ad601320adc1f902d100ce15b81ff0e1a0e340848da3110a07dc233806b0066056a191c27d04fe01dc1ca41a5834a0c8a14fc6d5180d034e0ae80d302bd007e11e829f043e20c43ce87a90efe2ae400f81a087eb076420a43e3804e0f52169c2d308050c5e3228701062e02543a143af85de316a1d6c63314a50e4624b83ce86af0fdc1d943558aea169a163c685058e19ea059c5f30ca2121424584810ad615bc33185b516ea101c0594347925200244a74331803a00b208ac6c5053a045434a43138a9e1564229426b8032003c00b83e283b714341fb83bd08121c4c1d440659256076c4b18485099a35f4198856b09e600ac22788e5095a17dc1f58c550a7e152445a826b12ea019406d834703da329c189434781da2272189c1ed09e61e0c0aa805100d6106c41a87cf10c635246638483175d09ae2a488b509e61fec3e88a3f0e22106c08481ed19d627e20edc4cd0e0e0c743a3840f0d76149c01383d6821f) (ReplayFast.packedGroup 6 0x25141f584f9193e04ac093889a848705bc118419383da0f5a02bc66b04061c041218639005a10e41f381930bd215cc0158917110e251445e8c9f058a087c178889b0eee1f4402b8a810fee09be3ce812795720eac4714057805a13e41f5863907ce15cc380802b01ca0eac0c08d3b024e0fec583841308f61a74171848704de065402b42d1878a29d2166c66b0405090e335820300562514015845307d600b4380802b0c7e0a5c54580f10fee1fcc3ce8979059a090c23681b905f6119435082bf0bd20f1410785c50d660d04259824c859b1c0431f8389052d042e380866b198e05a40858200852f0a5c37142c58a7e1b8a15ec089031d0ade3ca8975147a0d02158c5670212111a066c0cd09c906fe0b684aa80db01b407c815e831318cc111812b156d023604682be82870e7c0a140e781ce06fa0bdc17b0ac904160bd8104811f05ec0474041831201020c7c18f008106460c88040831b063402042998aba01020f0c1e1008102260448040830b06140204187830e0102045c08b00810216042804081f303e402041f183e201020f6c1ed008103d607a8040811b023402042978ac201020b7c16f008105fe0bf80408307060c020416b82d601020b6c16d0081068610f81a0837737040dd428f8d620bd2018c3610061050e040814285070ac4016427d8232198a059c6c1016509ee360833c823b0cb408e40958872025213ac30f070d010e0218c8a809b13b40264267843e0b42010c4f10041065e362819684cb327c13242598bf20eba065c6c10195094e257827a839f13ec0e7424b878e0d2a0cec3a10339090e21c830883f30c7c121409b813607e2123c6390af5082600e8d2c81ab00ac67440bb81760352101c9290056249a100c89b005622620ffc9170056244a0fac8e31b7622f20f5c301058a1e2a0f2c929026a0fac54d826e83af1334206807701fe340c27181e503ad011602180450e1a21ca043c0990606021c11482be83bb115c25241b185fe2a2c07f419384b21a5a0b1cd75008105660c9804082af060445e414d89422f120a4c89b049a13ec23b41359b3a00ac2fd8928822b155402040c581e22512017c575084500b6016854f018a11b408a802e823f04ac3cd87990fea25e401c85c6822b03140fa80c5005a153c2ef86e307ae121c3488162821700ac126836b021500b601585d3022a047c0168040824f18e42bd81eb0881047e2ef855d1b1900b61c0802d198d04560158ce90be2114a085c4b11add029e05381d8816b02d447240c58056174a05ac283117d01ae45e804f80560ff201ec009111d00e635885b9098900be1c48040801300ac28086b90011007e03b8adb03be094c100849a801300bc6df80030056246c00486330446007c01c88bf13b60bbc2fc892b0a460ef401e895100d6192c147839d04660fec14e88030ff61ffc3bf881d100a09c4104804f075901ae276856b0bf2276c1d78845109e0e1440a880a807b0fdc204842909be049c1b34039803e088c31983c3007224ac27c848507d617dc0f984d31046192c3eb841307f60e7201cc01d120e001447280030a46283c03b8039078e0f2c271815d03620424093837912a2331c2b584ed1ae2352201cc0770a460f0c2278d05001600e401e82970269007e11186330ca20adc0be89ab09a608cc45f82e31256184456d4009803a241c48d888b005e36fc0018009003e16bc2f58651018a02d43088b451256098c27c848507d60b9c0ba862b0c5a18c4085805100d6106c41a87cf0fa2080c4318975103a0a94352810f87da1a1a085c30f000a043c114810b04f9043e1878005106a089c22a810b876a0ae2062c5230a22098a05ac01d120e0c3c011800511ca1b4c05a8951018a0a1412f823306ba331c1cc829a818b01dc1c984e502ea05340a48127106a13f4113824b02ad007e00e8907000a239418783c300460314495806509f212141f585f712a2144400f805100e2106c3e787d110c625d454580410816091c41a8cc70c0211ca00fc30f0046077c00f8284818b0c3c1e180230a4601dc56d81df003f094c100883480130074483802f1b7e000c25b81dd023e148c00f8009095a15ac2768bdd0832043c0858073198e031436c83fb00222dec020864b082e33aa00fc40d117e222c09b88e5022a194400f4115917e23941af801d120e148c2fc81150f2a2ae406d80f1008207b45ce815f02b2091c0288109198e153436c898d04661e8c2ea828f10d2192c2674115917e23941af8325081a246c44587a10ff6076c4a884ad0ad613b414e80b107f60454101841c823f22fc48d888b005e36fc49582f11052047c47282810349047e0178dbf1116246c45f892b05e21f442fc83eb09f2121420983fb10ce211c408801d120e000c08f831104c5047e242841b00ba007409b810f198e17f41cd8bd3023d077645f801d120e246c445802f1b7e07746638275077a24ac0d2810f11c9069617887d10bf213e41f5848508360174209886710221e841af81ff0caa193c0d28617144219bc1e041a5800606940cb8c8483ff0d7c17887d10bf213e41f584850836219c42387a1043e000c2698c5d054a18b4318826706d20e840ff4275917e0074483888b005604dc32883df04ea103400f88e483bb36fc01788bf003a241c4458003005604dc36c832703ba19441ef840d003e)))) (q (q (q (ReplayFast.packedGroup 6 0x36c07280f302aa04244858a3f031a1fec3fc899f0a7e20740c9880f10d2035c14b41298446000c05e801d029a18cc15686510b5e346423e848b0902206c17182e50ff2260443181b502320924152866701f20ffc2b58c2b066e1ab436c83a10252331c10684ed041207a207cc7c70f9a18a430b86d50ade2ed2020c0bd0bd217ac0eb8205017a17ac2f482610006103400e814d000a00240f68077128a08344a783250ad613b425681ff008203ec19d807f80fe0554084890b147e06343fd853f18b101fe00e814d03da28ac07c844f063601e2020c4ed0446000c319834101f6036c0aa81091216095c51f818d00820a2440187f90a7e01fc3c3880f0b2219e415541ff89da15ac48b801d029a07b43c9879b0ff2205414e8a3f10160fec084838502aa192c1d8826683af0fdc10284cd003a05344e281d700ee08820fac86312fe08fc158898c83d30f5c1e781f10905064e2a38635042905fe119801a825f1c041d540bd871202f206fc073083103562ee85210da502f602780bd03d2007406f828312c203ec1d28379025e035205ecdb3017a042e6ad8944817b0a0c35c810b06be0d0c00e80df04c2088c4b0870100160a9c0f680fb02fe0e344f581f5055202f20bfc3d306f204be0b5848682170a0c027820d064a007406f83fd00d60c74003822303fe00b4380800b03261af41008237020e25142c4827909f61e4c4bf80fb01aa120c09781f907e2042a06ac70107a60de40bf816f01aa1b8a0b8c31508de0c140b581710426010214ac08905290a4e5b981ef177e190c3028c97178105060a0810d0c0a1c6c117848b05461a6a010c8bf113a222c472826500420a4a153c8e304ca226a05fc54901e217bc55c80bf17461e4c3cd8799008e25fc3fa872b12f203bc0d042a1861e064a14bc2d50b850a4e1be895081d713ec2f585af156e1e6c3cc821d0fea25e40f78bbf178203ac5d3860a850725940158962840f152407480e3040d041e335802b0d7a080c0f4811f04f216244a282c5020d09e610682370b122ada137c0090419097e514825e84d7180c385426781f20b0a12dca210f921a6c1634247982215b451f421587de1c0a109c08b1065082e130820d1a0a235a03dc2bf0572022404583b500f507a6471802b11c106ee17584c8812f0a640ac8097031d06be15e8bc702b10646443894f11c600844a24187805a0a6406185a905f6112a0c2c30f0995060e0fe83d282f3127c19f417380de361445b416997d606ea0a7c5f907f905364f78904826b0d74051413387ee1b3c584856282630e345c1812482570ee41c68497014a0fd413641278c4610c2046c449011904560b7811503e2154a010c0ed004100be2a781fb005d04561ae816f057a01e2010c021183503260dc849905720afc1498185030e060c044808b01460f4c58f843c81870a643714099870617fc02b408f83da05640aa8041022a29b203cc55302d6028a037c38303c207c4237839080d307c40514057879e0f4418285a0806b0aec15c8035011d00ee4b085f7125100de03484950191009e0f48026803302240458483094620d40b68552802f0c9c19288ef0426239200ac07101a5003e5d8842a8017002c00a80fb0875002e007800b013205cc2a9400b805a015c00583f70afa005421d800f0dc214f41c4816e801b005421d805700160fdc007843f0e020eac07d82c910aa01bc1858133074a0d6a005c05707760e741f4800b004e1c040b483d701f606e2005c01700ae0eec1ce83e90752003c35e8701001a0c74005827913ea0852005c6bd005600b402b83bb0e02003c21b839d002a1a2400c8529075210fc21d830b0dc2005c006831d0856351401b803b001604c4274853b06f603440c8401580ae0eec0078701029a04ac37185390aa60342006c3e9086e1c041dd802d0056096c00a800d07f2030c0a686e300f214dc216842b0a521a3c098844681871a2c34483d70fce10aa00bc05707760e741f483a9001e10dc380802b0d7a00b41d5801708da1b8c34480190a52030c29984e9035e028c1c481f081870d3c0614019884e16742174017801e045429c823101a1003e02b83bb0e020064007800b024e11d400b84930c7e295c0a686e305a20fa422e842b00f20eac12d83a8824f006435e805707761c04093840514ae09ac31c8247029a05e414182a70371049e00c800f00ae0eec20f8127002d006602b87010776053c105841f026a0062105c3bb041610141238a570031053e02b83bb073a015c1dd870107ce0064249863f029a1a840dc83a90416031637f80fa801f1af402b83bb018a053c133841f001e049e02b849307761c04093426787761c0413384a10926003c1f38639048e0a0c34c82d7054206e2133c3bb005a1c0401585d9001e18fc1f982d10d421a5c23f8405075614a4213414f80ae1c041dd8421001e04d624981278c7e0a5c350838903710316015883280af1af402b82cd018a10dc0158701005a19ac45e814f063a047c1688d67094d047e18e802d0056251427c83eb0e0210ec1c4810b03261622085c43b044618ac08f8ab706fe042a062c2cd00ae04d4015802d0e02049c09580c5128a13e464f826704de226a062c701024e04ac01580c48257045437141278876049c06d802b128a162407881ed022a06340b780fa824f18ac01687010056) (ReplayFast.packedGroup 6 0x1fc2ee806d128e22fc49588e503e6116440d89810109025e024800f003a053405e807f123201b44a388bf03e6206c4c08097078602161c48084812f222c2ee80d50da6081405b8556810b00740a681fd0092177400780bd07262a942ab82b281030024102407f80c201b405e8485055a00740a6800f0092016411186331236251c45f806507d607cc26984f91046207c32a864f0fae1fd440a88490826094c128807e80db1ae402440618092003c48c40598bee2462024cdb3001e24a44a2804900b2259464f82050712003c49480bd13b600740a681fb0bb601844718a8f07a20f5c24b80c70172025a030c00f125202f44ed8299003a05342c688250f3a176c33582610c320bbc10d863315720d7c06d81e502b208cc05d80d9075101264b28061003a05342ed8007117a25140078929017a088c0f988250f3a0122030c945001e24a427c80bd090a01641f5866b0076245c00e814d0c6601b411181f31136134c411881f071207b432586550c9e1f5c3fa88151092104c20d825304a20fec02880610a4a133403fc40314421f1c2b7880b0c51018645e815f04ce093c1d9405980b2003c4948945017a18cc54b88250efe0bbc2d7881b130204e4335803b103e2124328867f082224444c188e304c22a944a78d170466299c126405992ca02f44a28633001e24a454b8007117a00740a6881f1092324c2ed88250f3a088c024c27902b603ea007c389001d01061fb81f5007f13ec0e5854901d21d543f6880f028e13246ac81ce801f36cc00e814d001e07f401f86b90a3a00740a68d4b0bba027400180bd117e17e4177801d029a17743198651173e02d440d881f1302218c4248d170cfe08cc23d813f06a6123c663838d0ace1b6437b403f801e259401f80bd0bf20bbc335801d029a176c06183450532245c0fe80410092226c2c4805911c603ec05e866b0bb6030c1a281fd074a08c416481831aaa05ac1678187061619941ab857e80b30984126821b064a2adc59087930f320f444bf872b071a091402c8bfb0c25012605e866b003a05342ed8179067e124422586250189010605e85f905de086c1308887122e00740a686330ca22e7c1a4881b104a207c47189810f3a1dfc42481d50196345c33f889b049a08ec23d80dd00b22fec2d685a90e2e141c2bf81950c2900fe00e814d12ca003c2ed80c3053225140fe80bd0cd622f41068007044600fc44d858904f208dc3c9879b0f3225fc3ae89791ae60efc020894f09e216ac08981e302850106218812716fe175201fc14d02f2216407b400f9b66003a01cc0910cd1003e206803f001e00e46df800f017a00fc02a8223000618cc27d80ed008201840be8ac307b20fbc02483410d5e1acc24e881b104a208c40f88630e5e1fd442485cb16e602045df8c6504b1018601f80bd00aa003c02080ed09f6103401c8223003a05340948060808303b427d8223017a18cc1a18ab703121e4c3cd879907b225fc431875d0fea25e44028045008100e605e8055026e088c00e814d0c66245c44389450b1213ec01c806d05de2b0c1f883ef00e6238c024834101ba03ec3598329074a0de424e81611036207c29a884917721a1a024c2230c661e6c3cc87f50e5625e44028bbf00922fac12c864d05963652039c4fb15860fc4001832515722c843c9879b0f3208e411a897f0eba1fd44bc8293038a1822036c94509f604dc2c48887122e02f402a82230c66083400382790f261e6c3cc897f10c61d743fa8979100a01065df85c3045e157c32686ab0cd100e64438917044602f4328817d01d60832007c03f001e356c00e803f017a17ac00780390bf20154111814d01da0104030c0611aee1ae464080030d72005c472895106820954092879319460d42030c6b911ca114445f4041807e03b400e80bd0bd6003c01c85e900aa04dc111863306862adc3c9879b0f3208744bf88630eba1fd440a8805008a07bc1ee80fb06de01042b38c890a1a116a01cc4fb1ab5003e05e85eb0bf217a402a81370446103400e8633122e221c4a28589041a001c13c88bd006213ec3c9879b0f321e5c4a7897f10c61d743fa881512f220141fb81ef007207d42e383e507e20104030806d0d0211ec2c5800e808313ec001804100e619c424586ed0d461b541cf83a100c501ce27d8bbf0d02165c32a864f03a61a9a036c64b0dd6040c22140618ade13ec17282f30ce62dd4135867d05161882020c2f30cf219cc2cb81c5066d00fe10280bd003a0534020840d00fe03cc01e822b0446000c319800903da245c443894500da253c2b5804b00c2238c03980df02aa04240908a3f0ff620742e480fb07ca0e942348419010a00fa039c26701c203ea030c4ad0ad602f4177822306be0c94058807301ca026c56782110e2e1f1c399840100c20a743948276813712b42b587750eee1df43fc819f103a20540cc813d015d01ce192835f04462ae459087930f361e6411c87f9102a1cac13b819880db00740a681ed001202f417782230006103426683f70a1e160c1a3818111c60c9407d806d1066026c03c807302be036c55c8b210f3208cc40283b30c960962079c0bd02fa04a203fc5f9007b00f445e4041840a1034130801d029a010409483bf03ae000c002800903da01dc4438945129e012c256856b01e601fc07d40f38ad6088c00180bd0c66)) (q (ReplayFast.packedGroup 6 0x193c0294015811a11ac00a405f801e134c1c5862d00a71ecc3374049890a1b145e9805f047e31942c2805b008f051c5a8841a808303b44378867007b1e744ba881d0cea338201dc03101da12142fb83eb09f61b140078a8117aa1fb43fb87f30fe2016c4bf886302221f5440288130386104c33682d2803f24a41df801d029a002c1fe89450002226c27d820d110e245c1b080ed064a00c44a783f7003e1524020803f019e00ec10b804703de00f43278206808f072c1b087f70fe21cbc4098477028e2f6c08681c6807b1b1443182a5042e0d8419284fb0a92033c076800f171207bc0718abd0cbe1ac410382f70dde1d143c0839f051900ee2a481cb01da0d8427d80ab0eae204423b82b10b25007e10680011136251400e814d00160ff444389170062253c0a583bf001e007c663803b045220cc0b681bf0aa6330c0f882bc80770c3c046812d08d6114c2418162803f0834000889b128a221c48b8031129e0fdc1b086d9073210d2002c9450002226c27d8965000e08344438917003a003c00283fd0ca2007c242809305ce18b411b80ed006619bc3d9838b006b0e6401e40338ca21214173862d0c620fac2f585af09f61b142648bd50fda1fdc02d898110c604444b48027854a194a00fc965000a0ff4328800f003a0534000889b041a25144438917061e007c011c54901d2072c2f584fb06c20c9407580cf042e008a00fc651113613ec0078965000e08344438917046e03b419280eb041e089410b808d0022007c66340238a92008c5c484c9177e197c175883113021cbc3d4884501cd008e2f585af0fda1fdc3f987f113021cbc402881312d20502008c6510bd616bc36286d900be0044433886b0a8e1d2c3f1828e803f11ac6618015822a114a008c6510bd616bc36286d900be219c43589750e961f8c0dd4005801e00740a680011136001c187843b08da1c041628191000a0e4c2958107161a083c15f846502f603242294005803a0534380800f08da10ec18781a703f212fc24980051986198424481ad03910016007817b006a10fc02940019796042c00f801d029a003c1878011081a00cc1f58001009e01641e184850d72008c137806512a2144400280f10a922a2c5ea87f100a2204c0238599106a06f406940058a22003c18783c300461ae400281ed079a009c1fd84130f9e218c01d8cc7088a120c00a88348077017c11f864b0ace11cc58e8834800300441f5801f081a00cc00e814d122e08344b2800b07fa00ec24280010a922a2c3f987f10faa2014409841317b60f0466b85990b22100c0cd825a80031214206801d029a002c01d800f07d60c3c0f683cd071a018466380010db2253c29287ad009221b40288c8e80c307b42228483074e099c044827503ba0562000c00f061e07b41e6838d090a1034005803b110e245c1f58003198e0184028841b0f9e1f443d5886312ea20745e9823f07c20a7c1cd86a500d6000410b827280d71a9436c800f06e207bc54282250d0d01860f6804704ce05540478123042501260f6815f04ce011e1278454803f042c008840d072617b42d7801d029a00cc00183eb003e013c242865105ce31d4318862d008e0f6c35c826f04c614440ba80490a922a2c3f687f11302204c4b48bdb16ea1642024c651090a0b9c315800f061e07b41e6838d007a331c2418089010e118c41a403d8b5e0fac00185ed0ca2121463a83db008e0b9c31686310db20a6c02f824110ce25d440e833504a6043a013c51102ea003c0118835044e004c6728cab09c9007e00883eb0bda16bc00e814d001e0c3c2068033041a259400f83fd072a121401380f10a922a2c5ea87f300a225e46314027800a0c3c0f683cd04be0144038841b09061f3c66388631a55007e007801d029a0c3c08f846d0e02175c04a82a1091207240fb82d90069004600880091179004648e800f0216007c00e814d061e01240198003026e01dc1df800900462b6c0eb81df004e0834119894f10660c942b583cd071a00f4084811702aa03d402682ff002207343f6825d10c631e201ec5e50699007e48e801d029a0014007830f009201dc00f8523138a245c443820d095a15ac148832504f607b436c83cd198e097c24184250529007e03b801d029a0014007830f009200f403086b90c223414445891b11ca008c4ea820f0522007c1cb4061803a053401e8549001e03c418780490cd600cc48b8887041a0a444a7801f041e089410b83230466345c414882f105625d440a8869157a038c5ed837702cd00ce01984f9021500ce085891d026e13b45e58033077e00240eb894e806713b448e801d029a13ac00780490066007c644894e80670014007830f0cd613ac1078d0504160c8c11983b51a2e20c43d483390065007e03b801d029a00f40078049003e000c030862b0702331c035809f028a04d2035c4b3061e12a408288650792034a030c5af0ca23464176881b103e26044318849036a092408c8cd1054a289c1ff8481091603e201ec14d000a003c18781ed054211c4030807702be057412f81b70c22099c113824b00260eda00fc00f009204dc2f485eb007a0c3c011801f00b224a2030c3171251012602783fd00d60a0c10180070372183c380800b00ee097c1e7400f80921aec024800f00c201b452a8080801f012435d80bd003a05340078049012e) (ReplayFast.packedGroup 6 0x32f200ac9651136003c25b801d029a001c000800503020dcc663800310ce2f4c0978961073620443e885f9110e005427c83eb090a1664053841a800b226c25b801d029a07b40038001001e087c4b28887122e00144718373025e331c4b083270bf2007c2a0854700421e5440e86a90682039409e40218006001c3bb886707362f4c01083cd071a125c052826c8043003c171846f02fe326a00fc007096e000444d801d029a259400288e3025e25842fc800f06e6331c36c8003110e245c00f84f907d6121417887d11022219c20d84790b320e6c02e81d8803f001c25b8001113600740a68965000a238c09789610bf2003c1b98cc7064e1b64001821f125200543ca881d0682036c25d874b0b5e037c04780890831005644d84b7003a05340018007002a00660258346802b259444d800f003a05341b98cc70006001c4338bd3025e25841cd8811110e245c06b86e7025615ac46f4005913612dc00e814d03da003c00180070002087c4b28325000a25840dc846d00161c0466185af0bde08f41e9861b071a01f44f587a10f4a207439587e3173e171450a8cd107de02a40f54005801e0c9444d84b7003a05340f680070002087c44389170bf2005c002853f0032331c60a80150f2a207455c80e50d5204f200ac867002a08fa00cc01304ce0082002c007096e000448b8887001e005c2fc8325043e259400e814d000a012c4a780190f2a20743548ab901ca12ec25e8ccd0b8a18c435585b305aa1c6c38b85690e821ec43a6838b047e0594437811b0d990066494889b03da003c41488670502160c00a823f198e004c1338833004205c40458cc3089a04ea00bc00705e20dd40d24005864a033c00384b7000217e4001821f110e245c00e801712ea2074055817704e612ec1f780190dae001200cc01d000e003c16d874b0b660b5438d85690f621d041c5823f02ca21b440a86e6802f0c940678007096e00042fc8003110e245c00e87a10eee204443381a101ae00544058593015e00140cb82db03b10056494889b000e159c2b5894f01fe008a003cdb3021600740a6800f002e001c00a80271a1a081200ac009000f006400a8017000e08da00cc0151136005c1308c36802b005c00e814d001e07ec4b285db070600540ab4017802e002400f4017801e007c00e814d002e25942ed84b2802f003c00f801d029a07ec00b88e30032259200bc965001e00740a680d1198e00c4130801f03f600b42ed829901860c1c226802f129e12b408e8017138e05e42d3853b0aee06340c7846f0146099c15a8ce507a5005e30c81a91afa005a018c00f003e00740a681fb117a00544b240298bf2170c40f88491036000c431885106520cac343864f0f69008e1fb84de804305640c6808b02da05bc07e8832803f003c00e814d003e081401080230bba01bc69d4023801e00740a680ed000607f448b820d12ca008c130821f193e00b42ed80c3198e05cc0a7862b060e0c9c0148341129e1e4c3cd8799095a13c43fc87f512f202c40f3871f173e05a2010c205001e00740a680ed003e07f41a180310bba07246bb8c9f157209943c987f90d7224ac010851d06fa14fc2d381d112a100c6007801d029a007c0fe89650bb60a6406183d1060e1d8c23783d68053141c10c401f803a053400780d1003e008c69d80278bba0262011c96511c6176c22f83a5059216841e98461055e0c4c014401f840a003c00e814d01a2007c011802b029e1ae41a180e915721e4c4bf80450f3225e43cd875d04ca087c64f82610506246c495802106fa15144a8864d09e216ac5f78658804725942ed84cb00ae1234186401f803a0534007801f02a635da00fc00f003a053445e89650bb6061200cc5db0705005e5bf83a8802b176c0e44011819a137a002c00f0daa1b6430e40019796000400e814d001e0c3c002804f00220f0c35c888b1236251c44e801709f6015407680151256016403283eb090a024c00c841b082601442018287050a1f1c107823304aa1ebc15b88e506620e2a00cc0ed0fb200f43e84015800a013c0078001003a053400886b9113a01544a3891b11160f0c00f8031002a254466383f70a1a04cc1ae81db12fe00fc03c801903e2019c0d7401f8d72054447240158db2015435c891b11160f0c018839912a20fdc21a4011801e0014001804f003a053418780010bd6194435c888b1236251c44e84fb00aa03b400881cb0a92013404980a112a224ac011850d11ca2bc4384882f00ea062c1424011801e2274076805509f6246c44586510bd605341878011081a0fac24282e704c618c4316801511ca007c0138cc7065e35e423881f109ad009e27d8003064e01045e9839b004d007e02d81d3008d0056242865105ce18ac20680ed09f6003c1a18033006a01ec107805e8023003c00888e5002a331c1978d79141611c40d58068802b24ac076805509f6246c44586510bd616bc00186d9064e0054433886b00821d2c3f183ef097217ac06780ab042e0a3a00ac6d9001e30ac098895108e207c438440119256184400780ed00aa13ec48d888b0ca20c3c1a1832501d6083c112821704fe04b400883b50dfe331a002c01d029a003c1878001122e221c4a2820d000e259444d84fb000a002c1fe801f07d617dc049823701da0c9401d853f0a82151c0208049198e0054107805f0716))) (q (q (ReplayFast.packedGroup 5 0x7bc5df896108da00346618b9f0c3606ca00bc005000e12dc0008261001e00740a68015186e13ec09b8589043e327c4948013198e0c9c1a0879b0eba2dcc001879310c62edc3fa85f91586005c1f784b90a7e150401281e103e2028c16081e70c85005e00384b7000217e400a800509f604dc00e814d001e000c10f8589193e2b0c055892907de1d5c4338b730026331c1938bb707360d043cd87990fea25e45df8bc10c85004e22f801304620e94121816d02d601e4230883308de02240f8803708a500560028137096e00740a68965000e000400a8961054e002a00ac007096e00042fc800511c60d9436284fb026e221c48b801d043e162464f82a718920c940398ac3157224a44a782e905f20fbc1f880118f261e6c3cc897f0eba25e40fa865d1782078c0314005801e001444d801d029a00441b980d08023003c00280f1000e152425b8001043e221c48b8965003a05344718181017e2ae400587930f361e644b0819f0e5a1fd440a8979100a17e40778bc1045a004436b863b0e72005404881c1033a020a00ac6d70bf2001c33e83691672073434186e50b2900464b28007096e00040c08005122e03c44718ab90f261e6c3fa801d029a02fc00589610bf215243cc8979045a087c5e08887002e24a417f894f07ee226c0d88815033e218c008864d0072001c5e88b39039a2d0c2ca4011800e14b40084005913612dc00e814d001e000c0038001043e25944438917000a06041b9812f198e258436c83270bf2005440e82f1178224a400d80190a82151c337864d0f8e0084436886b10021f8c01185af003e1712011c003113600740a68007068e100414e40218bf21b6444d8003110e245c003839b17a6185c1b48b39014a10642d78651176a101c413401b83da012c4a786b7063100660078007096e00044438917002a0bc444d801d029a00140c08373198e0d7c001801910da200440a8347048e006a00fc5f90b5e032c175874a803725d436c8003000e12b42b58a3f0666010c2614019801e001c25b8001110e245c00a82f112ca226c00e814d000a06041b98cc7025e25841af800307362f4c1a389750db2000c00e8007095a15ac19984c30dce010c6924015800e12dc000889b003a05344b2800f000a060409789610bf20dcc6638003110e245c3e8884710ce2f4c00a85410a8e006427c83eb090a106c134805d18ca317200cc89b096e00740a68007000200140c080030032001c00a85470a82259444d800f096e00740a68001000a06041b98cc70006219c5e9812f12c20e6c42388110eee17e40f6821f110e245c09583cd05c611bc5dc801b0ca608cc13883470ad6) (ReplayFast.packedGroup 4 0x4c03786fd1116246c00484fb01da0dac56183ef002a0c9c1a087930f361e64431875d0fea25e40084015800e002427d84b7000217e4007800515860fc41f7836b01da00740a6801300de1bf448d888b0686087c663813f141608cc0848015002e16c436a862d178200a441286b513e1005e1b5860b10ae0d04590879b06d21d745d640158026001c25b8001001e0014004836b01da13ec00e814d00de1bf444583430bf2087c00186d70a822efc05587f70eae219c05685cb01810026007801d029a0014009806f0dfa0022009c00500161ae4006401187362f4c5b98bbf1782194a006c00709f612dc00085f915860fc41f783d9193e0dac076821f0006007444588e512563124132832500e62ae44a882e905f20042005c0050d720026002800911390016002800d01d2001c0e5854909f604dc48b8965096e0004130801d029a04040098961001616bc36085ef043e30dc64f8ac301560fbc4148757102205245b981cf0a86164c0d1868d0cae09f2009c007000a00340498929096e00040e580e90a9204044a784fb026e221c48b8261043e0dac05588290eae20440a481cf0b2604242b380b3088d0036003800509f604dc00784b7003a05344b289170002098400a821f186e162464f89290026331c19383410f361e643fa8979002e)) (q (ReplayFast.packedGroup 1 0x87c00e814d00061524078800b09f60dac055875708ee04241c08cc70012282c00640098d720012001c007096e00042fc800f000a087c001801d029a) (ReplayFast.packedGroup 0 0x3000236cc4a340038d7a042c000c0050056140400384b70002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2283206 : (runProg 6 (evenMask 217) (s2283206,get4 s2283206 0) p2283206).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h26 h30 h50 h60 h62 h63 h64 h92 h122
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2283206 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3722,(R u1 Z6 1),(R u1 Z6 1)⟩,Z809,Z1788,Z2679⟩,⟨⟨(R Z269 u5 5),Z3926,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1019,Z2025,(R Z2883 u64 64)⟩,⟨⟨(R Z489 u90 90),Z4074,(R Z489 u90 90),(R Z489 u90 90)⟩,Z1206,Z2250,Z3305⟩,⟨Z685,(R u30 (R u26 Z1506 26) 30),Z2435,Z3521⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3780,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u50 Z880 50),Z1853,Z2722⟩,⟨⟨(R u71 Z331 71),Z3964,(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1070 u69 69),Z2056,Z2911⟩,⟨⟨Z522,Z4106,Z522,Z522⟩,Z1228,Z2268,Z3325⟩,⟨(R u7 Z722 7),(R u63 Z1572 63),Z2479,Z3574⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3823,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z932,(R u101 (R Z1904 u69 69) 101),Z2794⟩,⟨⟨(R u71 Z367 71),Z4001,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1129,(R Z2138 u58 58),(R u63 (R u57 Z3010 57) 63)⟩,⟨⟨Z569,Z4135,Z569,Z569⟩,(R (R u26 Z1312 26) u58 58),Z2330,Z3385⟩,⟨Z762,(R u30 Z1620 30),(R (R u50 Z2562 50) u58 58),Z3618⟩⟩,⟨⟨⟨Z163,Z3875,Z163,Z163⟩,Z970,(R u101 Z1938 101),Z2836⟩,⟨⟨(R u26 Z446 26),Z4046,(R u26 Z446 26),(R u26 Z446 26)⟩,(R u71 Z1175 71),(R Z2218 u105 105),(R u122 Z3201 122)⟩,⟨⟨Z599,(R Z4162 u60 60),Z599,Z599⟩,(R u26 Z1397 26),Z2375,Z3445⟩,⟨Z787,(R u101 (R u65 Z1692 65) 101),(R Z2643 u113 113),Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3742,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u65 Z843 65),Z1814,Z2683⟩,⟨⟨Z287,(R Z3934 u60 60),Z287,Z287⟩,Z1023,Z2030,Z2888⟩,⟨⟨Z493,Z4085,Z493,Z493⟩,Z1213,Z2255,Z3309⟩,⟨(R Z699 u94 94),(R u30 (R u26 Z1517 26) 30),Z2442,Z3545⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3786,(R u1 Z43 1),(R u1 Z43 1)⟩,Z902,Z1866,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u7 Z340 7),Z3971,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u30 Z1091 30),Z2060,(R u57 Z2922 57)⟩,⟨⟨Z529,(R Z4111 u60 60),Z529,Z529⟩,(R u57 (R u26 Z1244 26) 57),Z2272,Z3333⟩,⟨(R u71 Z733 71),Z1582,Z2485,Z3579⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3828,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z943,(R u37 Z1908 37),(R Z2802 u114 114)⟩,⟨⟨Z386,Z4009,Z386,Z386⟩,(R u7 Z1146 7),(R Z2143 u58 58),(R u57 Z3014 57)⟩,⟨⟨Z574,Z4140,Z574,Z574⟩,Z1365,Z2342,Z3395⟩,⟨Z769,Z1642,(R (R u50 Z2567 50) u58 58),Z3645⟩⟩,⟨⟨⟨Z180,Z3883,Z180,Z180⟩,Z987,Z1957,(R Z2858 u127 127)⟩,⟨⟨Z453,Z4052,Z453,Z453⟩,Z1189,(R (R Z2222 u105 105) u123 123),(R u63 Z3230 63)⟩,⟨Z626,(R u26 Z1406 26),(R u63 Z2385 63),Z3469⟩,⟨Z794,(R u50 Z1724 50),Z2647,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3759,(R u65 Z25 65),(R u65 Z25 65)⟩,Z865,Z1825,Z2693⟩,⟨⟨(R u7 Z304 7),Z3943,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1051,Z2048,Z2901⟩,⟨⟨Z499,Z4090,Z499,Z499⟩,Z1220,Z2259,(R Z3315 u127 127)⟩,⟨(R Z703 u94 94),Z1559,(R Z2456 u64 64),Z3551⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3792,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R Z916 u90 90) u114 114),Z1870,(R u50 Z2765 50)⟩,⟨⟨(R u7 Z344 7),Z3976,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1109,(R u57 Z2074 57),(R u57 Z2926 57)⟩,⟨⟨Z540,Z4118,Z540,Z540⟩,(R u57 Z1251 57),(R u37 Z2281 37),Z3351⟩,⟨(R u71 Z742 71),Z1591,(R u57 (R u50 Z2493 50) 57),Z3601⟩⟩,⟨⟨⟨Z141,Z3833,Z141,Z141⟩,Z948,(R u37 Z1913 37),(R u63 Z2811 63)⟩,⟨⟨Z410,(R Z4014 u60 60),Z410,Z410⟩,(R u71 Z1161 71),Z2193,Z3095⟩,⟨⟨Z581,(R Z4145 u62 62),Z581,Z581⟩,(R (R Z1388 u89 89) u92 92),Z2359,Z3427⟩,⟨Z775,(R (R Z1655 u92 92) u94 94),Z2615,Z3653⟩⟩,⟨⟨⟨Z184,Z3898,Z184,Z184⟩,Z993,(R u37 (R u7 Z1974 7) 37),Z2865⟩,⟨⟨(R u26 Z459 26),Z4065,(R u26 Z459 26),(R u26 Z459 26)⟩,Z1197,Z2227,(R (R u63 Z3234 63) u64 64)⟩,⟨Z637,Z1473,(R u63 Z2394 63),Z3505⟩,⟨Z798,(R u50 Z1732 50),Z2653,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3764,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u26 Z875 26),Z1843,(R Z2699 u114 114)⟩,⟨⟨(R u71 Z320 71),Z3956,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1058,Z2052,Z2907⟩,⟨⟨Z514,(R Z4098 u60 60),Z514,Z514⟩,Z1224,Z2264,Z3321⟩,⟨(R u7 Z713 7),(R u63 Z1566 63),(R Z2461 u64 64),Z3568⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3811,(R u65 Z69 65),(R u65 Z69 65)⟩,Z922,(R u101 Z1892 101),Z2781⟩,⟨⟨(R u71 Z363 71),Z3984,(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z1124 u94 94),Z2122,(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z551,(R Z4128 u62 62),Z551,Z551⟩,(R u30 (R u26 Z1299 26) 30),(R u101 Z2311 101),Z3372⟩,⟨(R u71 Z749 71),Z1606,(R u50 Z2544 50),Z3614⟩⟩,⟨⟨⟨Z158,Z3854,Z158,Z158⟩,Z961,(R u101 Z1934 101),(R u63 Z2821 63)⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4041,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R u71 Z1169 71),Z2203,(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R Z595 u92 92),(R Z4151 u62 62),(R Z595 u92 92),(R Z595 u92 92)⟩,(R (R Z1392 u92 92) u123 123),Z2369,Z3434⟩,⟨Z779,(R u37 (R u1 Z1666 1) 37),Z2630,Z3660⟩⟩,⟨⟨⟨Z188,Z3910,Z188,Z188⟩,Z999,(R u101 (R u71 Z2000 71) 101),Z2878⟩,⟨⟨Z477,Z4069,Z477,Z477⟩,Z1201,Z2234,Z3301⟩,⟨(R Z651 u69 69),(R (R (R Z1496 u89 89) u94 94) u125 125),Z2415,Z3510⟩,⟨Z802,(R Z1763 u114 114),(R u50 Z2660 50),Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3724,(R u1 Z15 1),(R u1 Z15 1)⟩,Z811,Z1791,Z2680⟩,⟨⟨(R Z270 u5 5),Z3930,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1020 u92 92),Z2026,(R Z2884 u64 64)⟩,⟨⟨(R Z490 u90 90),Z4075,(R Z490 u90 90),(R Z490 u90 90)⟩,Z1209,Z2252,Z3306⟩,⟨Z687,(R u30 Z1508 30),Z2437,Z3524⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3782,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u50 (R u26 Z882 26) 50),Z1854,(R u101 Z2729 101)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3965,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1072 u69 69),Z2057,(R u57 Z2919 57)⟩,⟨⟨Z523,Z4107,Z523,Z523⟩,Z1233,Z2269,Z3327⟩,⟨(R u7 Z723 7),Z1574,Z2481,Z3575⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3825,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z935,Z1905,Z2795⟩,⟨⟨(R u71 Z368 71),Z4002,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u7 Z1135 7),(R Z2140 u58 58),(R u63 (R u57 Z3011 57) 63)⟩,⟨⟨Z570,Z4136,Z570,Z570⟩,Z1341,Z2333,Z3386⟩,⟨Z764,(R Z1631 u64 64),(R (R u50 Z2563 50) u58 58),Z3619⟩⟩,⟨⟨⟨Z164,Z3880,Z164,Z164⟩,Z973,(R u101 Z1939 101),Z2839⟩,⟨⟨Z447,(R Z4047 u60 60),Z447,Z447⟩,Z1182,(R (R Z2219 u105 105) u123 123),(R (R Z3208 u94 94) u125 125)⟩,⟨⟨Z605,(R Z4163 u62 62),Z605,Z605⟩,Z1399,Z2376,Z3446⟩,⟨Z788,(R u101 (R u65 Z1698 65) 101),(R (R Z2644 u113 113) u123 123),Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3746,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u65 Z849 65),Z1817,Z2690⟩,⟨⟨Z290,(R Z3935 u62 62),Z290,Z290⟩,Z1030,Z2031,Z2889⟩,⟨⟨Z494,Z4086,Z494,Z494⟩,Z1215,Z2256,Z3310⟩,⟨Z700,(R (R u30 Z1524 30) u62 62),Z2444,Z3546⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3787,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z912 u90 90) u114 114),Z1867,Z2753⟩,⟨⟨(R u7 Z341 7),Z3972,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1099,Z2061,(R u57 Z2923 57)⟩,⟨⟨Z531,(R Z4112 u62 62),Z531,Z531⟩,(R u57 (R u26 Z1245 26) 57),Z2275,Z3335⟩,⟨(R u71 Z736 71),Z1584,Z2486,Z3589⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3829,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z944,(R u37 Z1910 37),Z2806⟩,⟨⟨Z387,Z4010,Z387,Z387⟩,(R u7 Z1148 7),(R u122 Z2159 122),(R u57 Z3015 57)⟩,⟨⟨Z576,Z4142,Z576,Z576⟩,Z1366,Z2344,Z3403⟩,⟨Z771,Z1652,Z2594,Z3647⟩⟩,⟨⟨⟨Z181,Z3884,Z181,Z181⟩,Z989,(R u37 (R u7 Z1962 7) 37),Z2859⟩,⟨⟨Z455,Z4058,Z455,Z455⟩,Z1191,Z2223,(R u63 Z3231 63)⟩,⟨Z628,(R u26 Z1408 26),(R u63 Z2388 63),Z3500⟩,⟨Z795,(R u50 Z1726 50),(R u50 Z2648 50),Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3760,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u26 Z866 26),Z1839,(R Z2694 u114 114)⟩,⟨⟨(R u7 Z305 7),Z3945,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1053,Z2049,Z2904⟩,⟨⟨Z503,Z4095,Z503,Z503⟩,Z1221,Z2261,Z3317⟩,⟨(R Z704 u94 94),(R u63 Z1560 63),(R Z2458 u64 64),Z3563⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3801,(R u65 Z66 65),(R u65 Z66 65)⟩,Z917,(R u37 (R Z1888 u5 5) 37),(R u50 Z2766 50)⟩,⟨⟨Z360,(R Z3977 u60 60),Z360,Z360⟩,Z1115,(R u57 Z2076 57),(R u57 Z2927 57)⟩,⟨⟨Z541,Z4123,Z541,Z541⟩,(R u57 Z1253 57),(R u37 Z2291 37),Z3352⟩,⟨(R u71 Z745 71),(R Z1603 u127 127),(R u57 (R u50 Z2497 50) 57),Z3604⟩⟩,⟨⟨⟨Z155,Z3835,Z155,Z155⟩,Z950,(R u37 Z1915 37),Z2813⟩,⟨⟨(R u65 Z415 65),(R Z4015 u62 62),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u71 Z1163 71),Z2194,(R (R Z3103 u92 92) u123 123)⟩,⟨⟨Z590,Z4148,Z590,Z590⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2362,Z3430⟩,⟨Z776,(R Z1656 u94 94),Z2616,Z3654⟩⟩,⟨⟨⟨Z185,Z3905,Z185,Z185⟩,Z994,(R u101 (R u71 Z1988 71) 101),Z2866⟩,⟨⟨(R u26 Z460 26),Z4066,(R u26 Z460 26),(R u26 Z460 26)⟩,Z1198,Z2228,(R (R u63 Z3235 63) u64 64)⟩,⟨Z641,Z1487,(R u63 Z2401 63),Z3506⟩,⟨Z799,Z1751,Z2654,Z3712⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3775,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u50 Z877 50),Z1844,Z2700⟩,⟨⟨(R u71 Z321 71),(R Z3957 u60 60),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1060,Z2053,Z2908⟩,⟨⟨Z515,(R Z4099 u62 62),Z515,Z515⟩,Z1225,Z2265,Z3322⟩,⟨(R u7 Z714 7),(R u63 Z1568 63),Z2465,Z3569⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3816,(R u65 Z70 65),(R u65 Z70 65)⟩,Z924,(R u101 Z1898 101),Z2783⟩,⟨⟨(R u71 Z364 71),Z3991,(R u71 Z364 71),(R u71 Z364 71)⟩,(R Z1126 u94 94),Z2126,(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨Z563,(R Z4129 u62 62),Z563,Z563⟩,(R u30 (R u26 Z1300 26) 30),(R u101 Z2317 101),Z3380⟩,⟨(R u71 Z751 71),(R u30 Z1607 30),(R u50 Z2551 50),Z3615⟩⟩,⟨⟨⟨Z159,Z3861,Z159,Z159⟩,Z964,(R u101 Z1935 101),(R u63 Z2824 63)⟩,⟨⟨Z440,Z4042,Z440,Z440⟩,(R u71 Z1171 71),Z2205,(R u57 Z3123 57)⟩,⟨⟨(R Z596 u92 92),Z4158,(R Z596 u92 92),(R Z596 u92 92)⟩,(R (R Z1393 u89 89) u123 123),Z2370,Z3436⟩,⟨Z780,(R u37 (R u1 Z1672 1) 37),Z2639,Z3661⟩⟩,⟨⟨⟨Z189,Z3922,Z189,Z189⟩,Z1000,Z2011,(R Z2880 u64 64)⟩,⟨⟨Z479,Z4070,Z479,Z479⟩,Z1202,Z2236,Z3302⟩,⟨Z652,(R (R (R Z1498 u89 89) u94 94) u125 125),(R Z2432 u127 127),Z3512⟩,⟨Z803,Z1765,(R u50 Z2663 50),Z3718⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3733,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u1 Z814 1),Z1799,Z2681⟩,⟨⟨Z284,Z3932,Z284,Z284⟩,(R Z1021 u92 92),Z2028,(R Z2885 u64 64)⟩,⟨⟨(R Z491 u90 90),(R Z4076 u60 60),(R Z491 u90 90),(R Z491 u90 90)⟩,Z1210,Z2253,Z3307⟩,⟨Z693,(R u30 (R u26 Z1511 26) 30),Z2439,Z3531⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3783,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u50 (R u26 Z884 26) 50),Z1861,(R u101 Z2736 101)⟩,⟨⟨Z334,Z3967,Z334,Z334⟩,(R Z1075 u69 69),Z2058,(R u57 Z2920 57)⟩,⟨⟨Z525,Z4109,Z525,Z525⟩,(R u57 (R u26 Z1239 26) 57),Z2270,Z3328⟩,⟨(R u7 Z725 7),Z1580,Z2483,Z3577⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3826,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z938,(R u37 Z1906 37),Z2799⟩,⟨⟨(R u71 Z369 71),Z4005,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u7 Z1137 7),(R Z2141 u58 58),(R u63 (R u57 Z3012 57) 63)⟩,⟨⟨Z571,(R Z4137 u60 60),Z571,Z571⟩,Z1363,Z2336,Z3388⟩,⟨Z765,Z1640,(R (R u50 Z2565 50) u58 58),Z3620⟩⟩,⟨⟨⟨Z178,Z3881,Z178,Z178⟩,Z974,(R u101 Z1940 101),(R Z2856 u127 127)⟩,⟨⟨(R u26 Z450 26),(R Z4048 u62 62),(R u26 Z450 26),(R u26 Z450 26)⟩,Z1186,(R (R Z2220 u105 105) u123 123),(R u63 Z3225 63)⟩,⟨⟨Z615,(R (R Z4165 u60 60) u62 62),Z615,Z615⟩,Z1402,Z2377,Z3456⟩,⟨Z790,Z1712,(R Z2645 u123 123),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3756,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z859 u89 89) u113 113),Z1818,Z2691⟩,⟨⟨Z293,(R Z3936 u62 62),Z293,Z293⟩,(R Z1044 u5 5),Z2033,Z2894⟩,⟨⟨Z496,Z4088,Z496,Z496⟩,Z1217,Z2257,(R Z3311 u127 127)⟩,⟨(R Z701 u94 94),Z1553,Z2450,Z3547⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3789,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R Z914 u90 90) u114 114),Z1868,(R u50 Z2754 50)⟩,⟨⟨(R u7 Z342 7),Z3973,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1103,(R u57 Z2067 57),(R u57 Z2924 57)⟩,⟨⟨Z535,Z4115,Z535,Z535⟩,(R u57 Z1248 57),Z2276,Z3337⟩,⟨(R u71 Z739 71),Z1585,Z2487,Z3591⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3830,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z945,(R u37 Z1911 37),Z2807⟩,⟨⟨(R u1 Z389 1),Z4012,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u7 Z1149 7),Z2170,(R u122 Z3089 122)⟩,⟨⟨Z577,Z4143,Z577,Z577⟩,Z1367,(R Z2353 u62 62),Z3424⟩,⟨Z773,(R (R Z1653 u92 92) u94 94),Z2606,Z3651⟩⟩,⟨⟨⟨Z182,Z3885,Z182,Z182⟩,Z991,(R u37 (R u7 Z1971 7) 37),Z2862⟩,⟨⟨(R u26 Z456 26),(R Z4062 u60 60),(R u26 Z456 26),(R u26 Z456 26)⟩,Z1194,Z2224,(R (R u63 Z3232 63) u64 64)⟩,⟨Z631,Z1411,Z2389,Z3501⟩,⟨Z796,(R u50 Z1728 50),(R u50 Z2650 50),Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3762,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u50 Z868 50),Z1840,(R Z2695 u114 114)⟩,⟨⟨(R u7 Z314 7),Z3946,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1054,Z2050,Z2905⟩,⟨⟨Z509,Z4096,Z509,Z509⟩,Z1222,Z2262,Z3318⟩,⟨Z705,(R u63 Z1562 63),(R Z2459 u64 64),Z3564⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3805,(R u65 Z67 65),(R u65 Z67 65)⟩,Z919,(R u101 Z1890 101),(R u50 Z2772 50)⟩,⟨⟨(R u71 Z361 71),(R Z3978 u62 62),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1121,(R u57 Z2080 57),(R u57 Z2928 57)⟩,⟨⟨Z545,(R Z4126 u60 60),Z545,Z545⟩,(R u57 Z1254 57),Z2299,Z3353⟩,⟨(R u71 Z746 71),(R Z1604 u127 127),(R u57 Z2499 57),Z3610⟩⟩,⟨⟨⟨Z156,Z3837,Z156,Z156⟩,Z952,(R u101 Z1932 101),(R u63 Z2815 63)⟩,⟨⟨(R u65 Z418 65),Z4035,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u71 Z1165 71),Z2195,(R u63 (R u57 Z3116 57) 63)⟩,⟨⟨(R Z593 u92 92),Z4149,(R Z593 u92 92),(R Z593 u92 92)⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2365,Z3432⟩,⟨Z777,(R Z1657 u92 92),Z2618,Z3656⟩⟩,⟨⟨⟨Z186,Z3908,Z186,Z186⟩,Z995,(R u101 (R u71 Z1997 71) 101),Z2869⟩,⟨⟨Z467,Z4067,Z467,Z467⟩,Z1199,Z2230,(R (R u63 Z3236 63) u64 64)⟩,⟨Z644,(R (R Z1494 u89 89) u94 94),Z2409,Z3508⟩,⟨Z800,(R Z1759 u114 114),Z2657,Z3713⟩⟩⟩,⟨⟨⟨⟨Z35,Z3776,Z35,Z35⟩,(R u26 Z878 26),Z1849,(R u37 Z2703 37)⟩,⟨⟨(R u71 Z327 71),(R Z3958 u62 62),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1064,Z2054,Z2909⟩,⟨⟨Z519,(R Z4100 u62 62),Z519,Z519⟩,Z1226,Z2266,Z3323⟩,⟨(R u7 Z716 7),(R u63 Z1569 63),Z2469,Z3570⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3818,(R u65 Z71 65),(R u65 Z71 65)⟩,Z926,(R u101 Z1899 101),Z2788⟩,⟨⟨(R u71 Z365 71),(R Z3996 u60 60),(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1127 u94 94),Z2132,(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨Z564,Z4132,Z564,Z564⟩,(R u26 Z1302 26),(R (R Z2325 u105 105) u125 125),Z3382⟩,⟨Z758,(R u30 Z1608 30),(R u50 Z2557 50),Z3616⟩⟩,⟨⟨⟨Z160,Z3866,Z160,Z160⟩,Z966,(R u101 Z1936 101),Z2829⟩,⟨⟨(R u26 Z443 26),Z4043,(R u26 Z443 26),(R u26 Z443 26)⟩,(R u71 Z1172 71),Z2214,(R u122 Z3195 122)⟩,⟨⟨(R Z597 u92 92),(R Z4159 u60 60),(R Z597 u92 92),(R Z597 u92 92)⟩,(R u26 Z1395 26),Z2371,Z3437⟩,⟨Z782,(R u37 (R u1 Z1677 1) 37),(R (R Z2641 u113 113) u123 123),Z3663⟩⟩,⟨⟨⟨Z190,Z3924,Z190,Z190⟩,(R Z1017 u92 92),Z2022,(R Z2881 u64 64)⟩,⟨⟨Z481,Z4071,Z481,Z481⟩,Z1203,Z2238,Z3303⟩,⟨Z674,(R u30 (R u26 Z1501 26) 30),(R Z2433 u127 127),Z3514⟩,⟨Z804,Z1773,Z2666,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3735,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u65 Z840 65),Z1813,Z2682⟩,⟨⟨Z285,(R Z3933 u60 60),Z285,Z285⟩,(R Z1022 u92 92),Z2029,Z2887⟩,⟨⟨(R Z492 u90 90),(R Z4077 u62 62),(R Z492 u90 90),(R Z492 u90 90)⟩,Z1212,Z2254,Z3308⟩,⟨Z696,(R u30 (R u26 Z1512 26) 30),Z2440,Z3534⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3784,(R u1 Z42 1),(R u1 Z42 1)⟩,Z891,Z1865,(R u101 Z2742 101)⟩,⟨⟨(R u7 Z339 7),Z3968,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1076,Z2059,(R u57 Z2921 57)⟩,⟨⟨Z526,Z4110,Z526,Z526⟩,(R u57 (R u26 Z1242 26) 57),Z2271,Z3331⟩,⟨Z728,Z1581,Z2484,Z3578⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3827,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z940,(R u37 Z1907 37),(R Z2800 u114 114)⟩,⟨⟨(R u71 Z370 71),Z4008,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u7 Z1139 7),(R Z2142 u58 58),(R u57 Z3013 57)⟩,⟨⟨Z572,(R Z4138 u62 62),Z572,Z572⟩,Z1364,Z2340,Z3390⟩,⟨Z768,Z1641,(R (R u50 Z2566 50) u58 58),Z3644⟩⟩,⟨⟨⟨Z179,Z3882,Z179,Z179⟩,Z976,(R u101 Z1941 101),(R Z2857 u127 127)⟩,⟨⟨(R u26 Z452 26),Z4050,(R u26 Z452 26),(R u26 Z452 26)⟩,Z1187,(R Z2221 u123 123),(R u63 Z3226 63)⟩,⟨(R Z621 u5 5),(R u26 Z1405 26),Z2382,Z3467⟩,⟨Z791,Z1723,(R (R Z2646 u113 113) u123 123),Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3758,(R u65 Z23 65),(R u65 Z23 65)⟩,Z864,Z1822,Z2692⟩,⟨⟨(R Z295 u69 69),Z3940,(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z1046 u5 5),Z2034,Z2895⟩,⟨⟨Z497,Z4089,Z497,Z497⟩,Z1219,Z2258,(R Z3314 u127 127)⟩,⟨(R Z702 u94 94),(R u63 Z1557 63),Z2453,Z3550⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3791,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R Z915 u90 90) u114 114),Z1869,(R u50 Z2760 50)⟩,⟨⟨(R u7 Z343 7),Z3975,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1106,(R u57 Z2070 57),(R u57 Z2925 57)⟩,⟨⟨Z538,Z4117,Z538,Z538⟩,(R u57 Z1250 57),(R u37 Z2278 37),Z3339⟩,⟨(R u71 Z740 71),Z1590,(R u57 (R u50 Z2490 50) 57),Z3599⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3831,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z947,(R u37 Z1912 37),(R u63 Z2808 63)⟩,⟨⟨(R u1 Z398 1),Z4013,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u71 Z1158 71),Z2191,(R u122 Z3092 122)⟩,⟨⟨Z579,(R Z4144 u60 60),Z579,Z579⟩,Z1384,Z2358,Z3425⟩,⟨Z774,(R (R Z1654 u92 92) u94 94),Z2613,Z3652⟩⟩,⟨⟨⟨Z183,Z3886,Z183,Z183⟩,Z992,(R u37 (R u7 Z1973 7) 37),Z2863⟩,⟨⟨Z458,(R Z4063 u62 62),Z458,Z458⟩,Z1195,Z2225,(R (R u63 Z3233 63) u64 64)⟩,⟨Z635,Z1447,(R u63 Z2392 63),Z3503⟩,⟨Z797,(R u50 Z1729 50),(R u50 Z2651 50),Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3763,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u50 (R u26 Z873 26) 50),Z1842,(R Z2696 u114 114)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3955,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1056,Z2051,Z2906⟩,⟨⟨Z512,(R Z4097 u60 60),Z512,Z512⟩,Z1223,Z2263,Z3319⟩,⟨(R u7 Z710 7),(R u63 Z1563 63),(R Z2460 u64 64),Z3566⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3808,(R u65 Z68 65),(R u65 Z68 65)⟩,Z921,(R u101 Z1891 101),(R Z2777 u62 62)⟩,⟨⟨(R u71 Z362 71),Z3982,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1123 u94 94),Z2117,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z546,(R Z4127 u60 60),Z546,Z546⟩,(R u30 (R u26 Z1293 26) 30),(R u101 Z2304 101),Z3359⟩,⟨(R u71 Z748 71),(R Z1605 u127 127),(R u57 Z2503 57),Z3613⟩⟩,⟨⟨⟨Z157,Z3841,Z157,Z157⟩,Z958,(R u101 Z1933 101),(R u63 Z2817 63)⟩,⟨⟨(R u65 Z424 65),Z4038,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u71 Z1167 71),Z2201,(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z594,(R Z4150 u60 60),Z594,Z594⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2368,Z3433⟩,⟨Z778,(R (R Z1658 u92 92) u94 94),Z2619,Z3658⟩⟩,⟨⟨⟨Z187,Z3909,Z187,Z187⟩,Z996,(R u101 (R u71 Z1999 71) 101),Z2875⟩,⟨⟨Z470,Z4068,Z470,Z470⟩,Z1200,Z2232,(R u63 Z3237 63)⟩,⟨(R Z647 u69 69),(R (R (R Z1495 u89 89) u94 94) u125 125),Z2412,Z3509⟩,⟨Z801,(R Z1762 u114 114),(R u50 Z2659 50),Z3715⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3778,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u50 (R u26 Z879 26) 50),Z1852,(R u37 Z2712 37)⟩,⟨⟨(R u71 Z330 71),Z3961,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1067,Z2055,Z2910⟩,⟨⟨Z520,Z4105,Z520,Z520⟩,Z1227,Z2267,Z3324⟩,⟨(R u7 Z720 7),(R u63 Z1571 63),Z2472,Z3572⟩⟩,⟨⟨⟨Z87,Z3820,Z87,Z87⟩,Z928,(R u101 Z1901 101),Z2793⟩,⟨⟨(R u71 Z366 71),(R Z3997 u62 62),(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1128 u94 94),Z2135,(R u122 (R (R Z2998 u90 90) u114 114) 122)⟩,⟨⟨Z568,Z4133,Z568,Z568⟩,(R u30 (R u26 Z1305 26) 30),Z2329,Z3384⟩,⟨Z759,(R u30 Z1609 30),(R u50 Z2560 50),Z3617⟩⟩,⟨⟨⟨Z161,Z3868,Z161,Z161⟩,Z969,(R u101 Z1937 101),Z2833⟩,⟨⟨Z444,Z4045,Z444,Z444⟩,(R u71 Z1174 71),(R (R Z2217 u105 105) u123 123),Z3198⟩,⟨⟨(R Z598 u92 92),(R Z4160 u62 62),(R Z598 u92 92),(R Z598 u92 92)⟩,(R u26 Z1396 26),Z2373,Z3439⟩,⟨Z785,(R u37 (R u1 Z1678 1) 37),(R (R Z2642 u113 113) u123 123),Z3665⟩⟩,⟨⟨⟨Z247,Z3925,Z247,Z247⟩,(R Z1018 u92 92),Z2023,Z2882⟩,⟨⟨Z484,Z4072,Z484,Z484⟩,Z1205,Z2241,Z3304⟩,⟨Z682,(R u30 (R u26 Z1505 26) 30),(R Z2434 u127 127),Z3515⟩,⟨Z808,Z1787,Z2678,Z3721⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2283206 ok2283206)
