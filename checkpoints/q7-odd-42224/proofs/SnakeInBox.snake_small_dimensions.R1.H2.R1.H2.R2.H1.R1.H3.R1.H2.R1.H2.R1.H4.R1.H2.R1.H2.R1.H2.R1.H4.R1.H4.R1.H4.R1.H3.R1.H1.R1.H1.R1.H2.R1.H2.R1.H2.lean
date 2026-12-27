import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2486810 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3375425) (lf 155653) (lf 155653)) (node (lf 6644129827) (lf 14362894422) (lf 6644129827) (lf 6644129827)) (lf 1630279) (lf 66527500755017)) (node (node (lf 95118293049477) (lf 3211631) (lf 95118293049477) (lf 95118293049477)) (node (lf 1053944579064422562) (lf 139653010145376) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 778319) (lf 69826572574767)) (node (node (lf 99516071190661) (lf 16107044871) (lf 99516071190661) (lf 99516071190661)) (lf 3691405331) (lf 119311441666201) (lf 1745077)) (node (node (lf 51129237069845) (lf 109963242962996) (lf 51129237069845) (lf 51129237069845)) (lf 139100906021021) (lf 105785658228184424664121374) (lf 3260675))) (node (node (node (lf 2483134469) (lf 3490121) (lf 2483134469) (lf 2483134469)) (node (lf 11611185285) (lf 13893173320) (lf 11611185285) (lf 11611185285)) (lf 12101532530700077006856) (lf 15638241481)) (node (node (lf 1187857) (lf 3408249) (lf 1187857) (lf 1187857)) (lf 8707655931444491223180) (lf 132506252353741) (lf 62129856946281)) (node (node (lf 87421443301523) (lf 10201194520) (lf 87421443301523) (lf 87421443301523)) (lf 12282290327) (lf 8255152219) (lf 8255135803)) (node (node (lf 8117414157133615939724) (lf 109963377180726) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 17114341563) (lf 1585320401457250336) (lf 3244303))) (node (node (node (lf 73735) (lf 3539285) (lf 73735) (lf 73735)) (node (lf 12282355879) (lf 1867855) (lf 12282355879) (lf 12282355879)) (lf 876623) (lf 1941613)) (node (node (lf 7674638256168252833928) (lf 3383707) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1958063) (lf 1744981) (lf 132507192107185)) (node (node (lf 84122774184073) (lf 13087506460) (lf 84122774184073) (lf 84122774184073)) (lf 11585104750433446215706) (lf 68725987057749) (lf 1720444884832075870)) (node (node (lf 14966579351) (lf 13893058618) (lf 14966579351) (lf 14966579351)) (lf 4362575921) (lf 9445746396616225063072) (lf 3277083))) (node (node (node (lf 110511187370117) (lf 3440993) (lf 110511187370117) (lf 110511187370117)) (node (lf 127555161342088) (lf 131955623329876) (lf 127555161342088) (lf 127555161342088)) (lf 7315497029) (lf 132507057823949)) (node (node (lf 29139004497941) (lf 12885426183) (lf 29139004497941) (lf 29139004497941)) (lf 132504104607919) (lf 122610110881991) (lf 1007715)) (node (node (lf 50031738724379) (lf 105564659515436) (lf 50031738724379) (lf 50031738724379)) (lf 35738221977629) (lf 123709890863261) (lf 141304224686273)) (node (node (lf 106113677910169) (lf 117660629778496) (lf 106113677910169) (lf 106113677910169)) (lf 1613893) (lf 13208364209916567371846) (lf 3326251)))) (node (node (node (node (lf 1204357) (lf 3522881) (lf 1204357) (lf 1204357)) (node (lf 11476983971) (lf 1867971) (lf 11476983971) (lf 11476983971)) (lf 127008023060679) (lf 128108608659657)) (node (node (lf 918828892453707908) (lf 3342703) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 90673421238059478307651620) (lf 16913301628) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1827023) (lf 132507192090855)) (node (node (lf 117108525670533) (lf 16912449543) (lf 117108525670533) (lf 117108525670533)) (lf 3557187605) (lf 136903762026649) (lf 17249018089)) (node (node (lf 86322065875085) (lf 117659824472116) (lf 86322065875085) (lf 86322065875085)) (lf 106115557073053) (lf 123710025195679) (lf 3416479))) (node (node (node (lf 78582687194285503361908741) (lf 3260747) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 15369281669) (lf 15302459464) (lf 15369281669) (lf 15369281669)) (lf 128107132035269) (lf 16712016073)) (node (node (lf 5436088337) (lf 3506553) (lf 5436088337) (lf 5436088337)) (lf 3288719403) (lf 123709085524113) (lf 62129722695761)) (node (node (lf 118208171548823) (lf 123155503644696) (lf 118208171548823) (lf 118208171548823)) (lf 8120623157) (lf 104576584825608357357961242) (lf 1711436586065559612)) (node (node (lf 6375612447) (lf 117659958689846) (lf 6375612447) (lf 6375612447)) (lf 17114341551) (lf 123710025212065) (lf 3391763))) (node (node (node (lf 1122439) (lf 3473751) (lf 1122439) (lf 1122439)) (node (lf 8486322024707295297670) (lf 16107044943) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1794253) (lf 68727060930637)) (node (node (lf 1812127763) (lf 3506559) (lf 1812127763) (lf 1812127763)) (lf 62126769446959) (lf 1531274456545771540) (lf 132507057856721)) (node (node (lf 88520954912905) (lf 116558702215196) (lf 88520954912905) (lf 88520954912905)) (lf 1548349) (lf 68725987057693) (lf 140754603065566)) (node (node (lf 53330676293663) (lf 15302344762) (lf 53330676293663) (lf 53330676293663)) (lf 12953559201) (lf 15638241477) (lf 3522847))) (node (node (node (lf 13490069641) (lf 3195235) (lf 13490069641) (lf 13490069641)) (node (lf 32438613270563) (lf 123159664394326) (lf 32438613270563) (lf 32438613270563)) (lf 14027432133) (lf 132507057627309)) (node (node (lf 46731190509573) (lf 1105999) (lf 46731190509573) (lf 46731190509573)) (lf 106114751766673) (lf 122060287959238) (lf 811059)) (node (node (lf 87421711769747) (lf 123156845821996) (lf 87421711769747) (lf 87421711769747)) (lf 68723839311901) (lf 9298167940976811344028) (lf 141303956119745)) (node (node (lf 106113677893785) (lf 131954281152576) (lf 106113677893785) (lf 106113677893785)) (lf 11953832472922519257092) (lf 13208364209366475784230) (lf 3375413)))) (node (node (node (node (lf 1335431) (lf 3227973) (lf 1335431) (lf 1335431)) (node (lf 29140078338053) (lf 16107724912) (lf 29140078338053) (lf 29140078338053)) (lf 1646665) (lf 16175145191)) (node (node (lf 647215) (lf 3457393) (lf 647215) (lf 647215)) (node (lf 95119232770189) (lf 138553901154406) (lf 95119232770189) (lf 95119232770189)) (lf 62127843418185) (lf 132507192058031)) (node (node (lf 7822230220957683957892) (lf 85772107743256) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11363464594523139899412) (lf 136903761928345) (lf 8523849851)) (node (node (lf 121506840682645) (lf 131953475846196) (lf 121506840682645) (lf 121506840682645)) (lf 9298023808194401697964) (lf 140202699612375) (lf 3547567))) (node (node (node (lf 13221568645) (lf 3342673) (lf 13221568645) (lf 13221568645)) (node (lf 1368103) (lf 138551887888456) (lf 1368103) (lf 1368103)) (lf 8560262142083443769540) (lf 7315742763)) (node (node (lf 11879456909) (lf 3375485) (lf 11879456909) (lf 11879456909)) (lf 7449468971) (lf 8265082710607389065360) (lf 13577312605488510992432)) (node (node (lf 118209782210711) (lf 136349643374616) (lf 118209782210711) (lf 118209782210711)) (lf 4362510361) (lf 122060556427418) (lf 139104127525053)) (node (node (lf 10551960966121102983190) (lf 131953610063926) (lf 10551960966121102983190) (lf 10551960966121102983190)) (lf 17114292407) (lf 123709890896033) (lf 3227927))) (node (node (node (lf 1122313) (lf 3211615) (lf 1122313) (lf 1122313)) (node (lf 11879637129) (lf 16912449615) (lf 11879637129) (lf 11879637129)) (lf 1794243) (lf 13429734148749316948012)) (node (node (lf 10134659219) (lf 10470088732) (lf 10134659219) (lf 10134659219)) (lf 62126769446929) (lf 14564368533) (lf 132507057660081)) (node (node (lf 972865490711134356) (lf 126454307012636) (lf 972865490711134356) (lf 972865490711134356)) (lf 68723839311931) (lf 123709890978005) (lf 141304358969585)) (node (node (lf 53328528744465) (lf 138550948364346) (lf 53328528744465) (lf 53328528744465)) (lf 106115557105825) (lf 1062977070777794724) (lf 3522851))) (node (node (node (lf 24740152582149) (lf 3408231) (lf 24740152582149) (lf 24740152582149)) (node (lf 96218878664867) (lf 136353804124246) (lf 96218878664867) (lf 96218878664867)) (lf 14832738501) (lf 9298240007368016167116)) (node (node (lf 86321931657363) (lf 14362001415) (lf 86321931657363) (lf 86321931657363)) (lf 16174686353) (lf 999917878962077846) (lf 2040037)) (node (node (lf 120407060603027) (lf 136350985551916) (lf 120407060603027) (lf 120407060603027)) (lf 68723570745373) (lf 53332690034775) (lf 9482770506747171569856)) (node (node (lf 106113677861009) (lf 13422362691) (lf 106113677861009) (lf 106113677861009)) (lf 117111478853765) (lf 130857454854310) (lf 3522869)))) (node (node (node (node (lf 873787397950718084) (lf 3342663) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 15369281699) (lf 16913031292) (lf 15369281699) (lf 15369281699)) (lf 12101532530700077023300) (lf 132506789388489)) (node (node (lf 1433745) (lf 3424627) (lf 1433745) (lf 1433745)) (node (lf 130303739076749) (lf 139654083887216) (lf 130303739076749) (lf 130303739076749)) (lf 62127843385361) (lf 140203773452463)) (node (node (lf 47832447049751) (lf 102264782405656) (lf 47832447049751) (lf 47832447049751)) (lf 103366241058964) (lf 9150562459341049888920) (lf 8523833451)) (node (node (lf 121508719730829) (lf 102266795671606) (lf 121508719730829) (lf 121508719730829)) (lf 9298023808193998979228) (lf 53332690051105) (lf 3260681))) (node (node (node (lf 11074183301) (lf 3391829) (lf 11074183301) (lf 11074183301)) (node (lf 10847144907794593103878) (lf 14362001487) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 8560262142083443769480) (lf 16040960235)) (node (node (lf 14026940553) (lf 3473789) (lf 14026940553) (lf 14026940553)) (lf 11745452199) (lf 6107603027) (lf 13577312604388730732592)) (node (node (lf 1677910037) (lf 98966515908636) (lf 1677910037) (lf 1677910037)) (lf 1531963) (lf 53332555816989) (lf 1720444884832075870)) (node (node (lf 10671579287) (lf 105565599039546) (lf 10671579287) (lf 10671579287)) (lf 17114259615) (lf 8302034753247350751392) (lf 3490073))) (node (node (node (lf 9740205138888510980100) (lf 3318163) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 96768164659336) (lf 117661971955796) (lf 96768164659336) (lf 96768164659336)) (lf 5436448837) (lf 139104127639781)) (node (node (lf 1220629) (lf 12080701492) (lf 1220629) (lf 1220629)) (lf 11879702701) (lf 1540282755446358086) (lf 8892402629997261095088)) (node (node (lf 1269787) (lf 139648446742556) (lf 1269787) (lf 1269787)) (lf 33539064438813) (lf 139103053766813) (lf 141304358904001)) (node (node (lf 87046201075363972919787536) (lf 109964048269376) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 680003) (lf 61029942616135) (lf 3211559))) (node (node (node (lf 95117487743109) (lf 3539303) (lf 95117487743109) (lf 95117487743109)) (node (lf 129205167038635) (lf 126458870415456) (lf 129205167038635) (lf 129205167038635)) (lf 14832738445) (lf 62129856929895)) (node (node (lf 117108525670547) (lf 1867783) (lf 117108525670547) (lf 117108525670547)) (lf 3959857203) (lf 119311441764505) (lf 2072789)) (node (node (lf 981871590655615122) (lf 102266661453876) (lf 981871590655615122) (lf 981871590655615122)) (lf 139101174472891) (lf 69825498701855) (lf 3187075)) (node (node (lf 8265006124671624773776) (lf 1695939) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 8412670172896167502018) (lf 130857387475110) (lf 3391803))))) (node (node (node (node (node (lf 286739) (lf 3408193) (lf 286739) (lf 286739)) (node (lf 87650737709102135901454371) (lf 15033172035) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 56630687899719) (lf 66528037642313)) (node (node (lf 112711552966797) (lf 3244399) (lf 112711552966797) (lf 112711552966797)) (node (lf 1417261) (lf 15436906598) (lf 1417261) (lf 1417261)) (lf 909391) (lf 69826438324327)) (node (node (lf 117108257235077) (lf 16107233392) (lf 117108257235077) (lf 117108257235077)) (lf 3959840803) (lf 136903762043033) (lf 1135043460841767092)) (node (node (lf 85837127663781805736280084) (lf 12080242740) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 106115557138605) (lf 105785658223678075989245982) (lf 3285391))) (node (node (node (lf 4630618117) (lf 3162443) (lf 4630618117) (lf 4630618117)) (node (lf 15369347237) (lf 116561655005256) (lf 15369347237) (lf 15369347237)) (lf 119311039013063) (lf 136905372803273)) (node (node (lf 2214731785) (lf 3424633) (lf 2214731785) (lf 2214731785)) (lf 8707709976289488486540) (lf 123709085556881) (lf 62129856946257)) (node (node (lf 100615582834835) (lf 13892780056) (lf 100615582834835) (lf 100615582834835)) (lf 12282282134) (lf 6241869851) (lf 2072701)) (node (node (lf 8117414157133615890572) (lf 12214460470) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 12953510063) (lf 1585320401323032608) (lf 3260687))) (node (node (node (lf 188423) (lf 3359063) (lf 188423) (lf 188423)) (node (lf 15503581351) (lf 1867983) (lf 15503581351) (lf 15503581351)) (lf 12175328519692063703106) (lf 68727060930667)) (node (node (lf 1204243) (lf 3408255) (lf 1204243) (lf 1204243)) (lf 1450033) (lf 51132995624981) (lf 141303419363561)) (node (node (lf 119307280507029) (lf 109961632350236) (lf 119307280507029) (lf 119307280507029)) (lf 94905178115550791936065562) (lf 53332555767837) (lf 17249067247)) (node (node (lf 1826975) (lf 116560715481146) (lf 1826975) (lf 1826975)) (lf 4362575905) (lf 7181492323) (lf 3326235))) (node (node (node (lf 13490004101) (lf 3490145) (lf 13490004101) (lf 13490004101)) (node (lf 127555161325704) (lf 136353669906516) (lf 127555161325704) (lf 127555161325704)) (lf 5167947789) (lf 132507057823917)) (node (node (lf 46731190542357) (lf 12886007872) (lf 46731190542357) (lf 46731190542357)) (lf 12953460909) (lf 122610110881943) (lf 1007699)) (node (node (lf 32437673615379) (lf 13087637548) (lf 32437673615379) (lf 32437673615379)) (lf 68723839311925) (lf 121510330736797) (lf 141304224555201)) (node (node (lf 123705863954585) (lf 123158187999296) (lf 123705863954585) (lf 123705863954585)) (lf 46734412161093) (lf 13208364209916567371814) (lf 3522861)))) (node (node (node (node (lf 1335429) (lf 3547567) (lf 1335429) (lf 1335429)) (node (lf 93469629776035) (lf 15435874371) (lf 93469629776035) (lf 93469629776035)) (lf 7896134315035445444742) (lf 15638257893)) (node (node (lf 647185) (lf 3375473) (lf 647185) (lf 647185)) (node (lf 90673421238057828838834188) (lf 17047519358) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 1958095) (lf 140203907735787)) (node (node (lf 117110136348821) (lf 16912539772) (lf 117110136348821) (lf 117110136348821)) (lf 4094074917) (lf 136904298930377) (lf 16712016089)) (node (node (lf 121506572230797) (lf 123157382692916) (lf 121506572230797) (lf 121506572230797)) (lf 139101174472877) (lf 140202833862871) (lf 3449251))) (node (node (node (lf 9463472261) (lf 3293515) (lf 9463472261) (lf 9463472261)) (node (lf 99517413499013) (lf 126457259802696) (lf 99517413499013) (lf 99517413499013)) (lf 114912455598217) (lf 9150666052579048063176)) (node (node (lf 5436219409) (lf 3539321) (lf 5436219409) (lf 5436219409)) (lf 3288719399) (lf 132505178546321) (lf 62129722499121)) (node (node (lf 118209782161559) (lf 15302066200) (lf 118209782161559) (lf 118209782161559)) (lf 4362526745) (lf 14967087323) (lf 14020088513050138345532)) (node (node (lf 2080595991) (lf 123157516910646) (lf 2080595991) (lf 2080595991)) (lf 17114341535) (lf 123709890961617) (lf 3522835))) (node (node (node (lf 1237127) (lf 3490135) (lf 1237127) (lf 1237127)) (node (lf 11879637157) (lf 16107823216) (lf 11879637157) (lf 11879637157)) (lf 1925325) (lf 68727060930605)) (node (node (lf 3422740499) (lf 3539327) (lf 3422740499) (lf 3422740499)) (lf 35737416605713) (lf 1531270608053633044) (lf 132507057856689)) (node (node (lf 119307817394325) (lf 117658213859356) (lf 119307817394325) (lf 119307817394325)) (lf 35738222026805) (lf 68725718556749) (lf 141304359002361)) (node (node (lf 53328528777241) (lf 126456320278586) (lf 53328528777241) (lf 53328528777241)) (lf 17248559293) (lf 15906676901) (lf 3178785))) (node (node (node (lf 13490135177) (lf 3228003) (lf 13490135177) (lf 13490135177)) (node (lf 58827831877675) (lf 15302574166) (lf 58827831877675) (lf 58827831877675)) (lf 14832771277) (lf 139104127590605)) (node (node (lf 46732801187861) (lf 1695879) (lf 46732801187861) (lf 46732801187861)) (lf 132504104607917) (lf 999917878962077846) (lf 679987)) (node (node (lf 102815008792731) (lf 15302230060) (lf 102815008792731) (lf 102815008792731)) (lf 33538661785629) (lf 9298154428528259072156) (lf 141303419248833)) (node (node (lf 123705863938201) (lf 136352327729216) (lf 123705863938201) (lf 123705863938201)) (lf 11953868503918561476612) (lf 128108608413863) (lf 3391797)))) (node (node (node (node (lf 1335443) (lf 3162439) (lf 1335443) (lf 1335443)) (node (lf 1315075282931302404) (lf 16643981379) (lf 1315075282931302404) (lf 1315075282931302404)) (lf 44535120453701) (lf 136904835915977)) (node (node (lf 9961593105864873607174) (lf 3482023) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 103915728511117) (lf 139653412798566) (lf 103915728511117) (lf 103915728511117)) (lf 62128917192781) (lf 140203907735727)) (node (node (lf 7822230220957885309060) (lf 94568200896536) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 103915996881045) (lf 9150593986187843240136) (lf 8389615723)) (node (node (lf 103914386137229) (lf 136351522422836) (lf 103914386137229) (lf 103914386137229)) (lf 9298023808194401697948) (lf 9371954918371161129118) (lf 3383707))) (node (node (node (lf 10000375941) (lf 3195219) (lf 10000375941) (lf 10000375941)) (node (lf 56628540137507) (lf 139651399532616) (lf 56628540137507) (lf 56628540137507)) (lf 7969930299079227113608) (lf 7449960491)) (node (node (lf 14026940557) (lf 3391869) (lf 14026940557) (lf 14026940557)) (lf 11879702695) (lf 8855378520966094717072) (lf 111225344864161882050265136)) (node (node (lf 7895918115861830975622) (lf 138548666662936) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 8120705077) (lf 1810525) (lf 1153060608667254972)) (node (node (lf 10805829783) (lf 136351656640566) (lf 10805829783) (lf 10805829783)) (lf 17114292399) (lf 141302345474209) (lf 3277079))) (node (node (node (lf 40133315338245) (lf 3244383) (lf 40133315338245) (lf 40133315338245)) (node (lf 15637815463) (lf 16913129596) (lf 15637815463) (lf 15637815463)) (lf 1925315) (lf 132507057873125)) (node (node (lf 10403094675) (lf 11543085063) (lf 10403094675) (lf 10403094675)) (lf 11215908654132681342992) (lf 121510330671253) (lf 141303419314385)) (node (node (lf 972861642219094152) (lf 131951865233436) (lf 972861642219094152) (lf 972861642219094152)) (lf 33539064504365) (lf 139103322218715) (lf 141304358969569)) (node (node (lf 53330676293649) (lf 139650460008506) (lf 53330676293649) (lf 53330676293649)) (lf 1153027620096835744) (lf 1892455) (lf 3178789))) (node (node (node (lf 24740957888517) (lf 3424615) (lf 24740957888517) (lf 24740957888517)) (node (lf 129204361732267) (lf 138552827412566) (lf 129204361732267) (lf 129204361732267)) (lf 15906480325) (lf 9298240007368015970476)) (node (node (lf 99516071190675) (lf 14362402902) (lf 99516071190675) (lf 99516071190675)) (lf 132504104607889) (lf 122060220711062) (lf 2040021)) (node (node (lf 120409073885339) (lf 138550008840236) (lf 120409073885339) (lf 120409073885339)) (lf 106115557187765) (lf 69825498701915) (lf 9482770506746634698944)) (node (node (lf 123705863905425) (lf 13423370312) (lf 123705863905425) (lf 123705863905425)) (lf 125907571875973) (lf 1071984270166769830) (lf 3359031)))) (node (node (node (node (lf 1089541) (lf 3375433) (lf 1089541) (lf 1089541)) (node (lf 99517413499043) (lf 17046683715) (lf 99517413499043) (lf 99517413499043)) (lf 12101424440460528091144) (lf 16175145189)) (node (node (lf 1433735) (lf 3506547) (lf 1433735) (lf 1433735)) (node (lf 130304812884109) (lf 138555109113976) (lf 130304812884109) (lf 130304812884109)) (lf 62128917192721) (lf 9372026984762365821102)) (node (node (lf 84022336846697872777953286) (lf 105563317338136) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1499191) (lf 9150593986187708924056) (lf 8523833435)) (node (node (lf 6936696433977169445004) (lf 105565330604086) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 12953542839) (lf 53332689952801) (lf 3326217))) (node (node (node (lf 13221666949) (lf 3424597) (lf 13221666949) (lf 13221666949)) (node (lf 11745419427) (lf 14362992726) (lf 11745419427) (lf 11745419427)) (lf 8560262142083443753096) (lf 15906726059)) (node (node (lf 11879587985) (lf 3506557) (lf 11879587985) (lf 11879587985)) (lf 1433771) (lf 5704933395) (lf 132507192107241)) (node (node (lf 2214797335) (lf 100066027552796) (lf 2214797335) (lf 2214797335)) (lf 11584825526706189451290) (lf 68725718605909) (lf 210015244730478)) (node (node (lf 1302683) (lf 13087752250) (lf 1302683) (lf 1302683)) (lf 1144019870952046750) (lf 9445746397716005191840) (lf 3522841))) (node (node (node (lf 84122371432581) (lf 3342687) (lf 84122371432581) (lf 84122371432581)) (node (lf 127555161342116) (lf 123159530176596) (lf 127555161342116) (lf 127555161342116)) (lf 6241787981) (lf 130307900350637)) (node (node (lf 46730922074131) (lf 12214255623) (lf 46730922074131) (lf 46730922074131)) (lf 106114751783085) (lf 1540282755446358038) (lf 9445818464107209818288)) (node (node (lf 17044376608787) (lf 98967589650476) (lf 17044376608787) (lf 17044376608787)) (lf 68723570860077) (lf 123709890928845) (lf 141304358772929)) (node (node (lf 88521357631641) (lf 12885549120) (lf 88521357631641) (lf 88521357631641)) (lf 811075) (lf 61029942616103) (lf 3326247))) (node (node (node (lf 95118293082253) (lf 3178857) (lf 95118293082253) (lf 95118293082253)) (node (lf 129205167022243) (lf 131956428636256) (lf 129205167022243) (lf 129205167022243)) (lf 15906480269) (lf 69826572574827)) (node (node (lf 86321931657349) (lf 1867911) (lf 86321931657349) (lf 86321931657349)) (lf 3557187619) (lf 136904298930391) (lf 2072757)) (node (node (lf 981886983952629915) (lf 105565196386356) (lf 981886983952629915) (lf 981886983952629915)) (lf 103916399665325) (lf 69825364451415) (lf 3195139)) (node (node (lf 1335331) (lf 14227767363) (lf 1335331) (lf 1335331)) (lf 7822338331541218279556) (lf 1908841) (lf 3440955))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3440961) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11208532131) (lf 15033983072) (lf 11208532131) (lf 11208532131)) (lf 98531217785703672605851654) (lf 1621361843598311496)) (node (node (lf 918820095555379332) (lf 3285391) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 24741897609229) (lf 16107995248) (lf 24741897609229) (lf 24741897609229)) (lf 1712335) (lf 69826438291503)) (node (node (lf 117110136316053) (lf 16643981319) (lf 117110136316053) (lf 117110136316053)) (lf 3959840787) (lf 123709622493337) (lf 2039929)) (node (node (lf 85837127663781805736230924) (lf 13893009460) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 106115557138589) (lf 123710025195735) (lf 3326211))) (node (node (node (lf 4630683653) (lf 3195211) (lf 4630683653) (lf 4630683653)) (node (lf 12148056197) (lf 117661166649416) (lf 12148056197) (lf 12148056197)) (lf 128107668906183) (lf 16712081641)) (node (node (lf 5435957257) (lf 3449251) (lf 5435957257) (lf 5435957257)) (lf 8707709976289488437388) (lf 132505178579089) (lf 62129856913489)) (node (node (lf 118207768879251) (lf 116558433779736) (lf 118207768879251) (lf 118207768879251)) (lf 4362526773) (lf 8255168603) (lf 1711436586065690716)) (node (node (lf 1302559) (lf 13893025846) (lf 1302559) (lf 1302559)) (lf 12953510047) (lf 123710025212121) (lf 3293455))) (node (node (node (lf 319495) (lf 3408215) (lf 319495) (lf 319495)) (node (lf 15503646887) (lf 15435874383) (lf 15503646887) (lf 15503646887)) (lf 1695949) (lf 62129722712109)) (node (node (lf 1543675923) (lf 3441023) (lf 1543675923) (lf 1543675923)) (lf 35737416622125) (lf 51132995510293) (lf 141303419363505)) (node (node (lf 119307817394327) (lf 10469629980) (lf 119307817394327) (lf 119307817394327)) (lf 12550758555) (lf 68725987057741) (lf 17249067231)) (node (node (lf 1318945) (lf 117660227125306) (lf 1318945) (lf 1318945)) (lf 1441187618913386528) (lf 6913024035) (lf 3440925))) (node (node (node (lf 10268844169) (lf 3514795) (lf 10268844169) (lf 10268844169)) (node (lf 1400875) (lf 138552693194836) (lf 1400875) (lf 1400875)) (lf 7315628109) (lf 139104396091597)) (node (node (lf 46730922074117) (lf 13422878792) (lf 46730922074117) (lf 46730922074117)) (lf 11879686289) (lf 119311441649815) (lf 1007667)) (node (node (lf 10404368998033204142098) (lf 11543371820) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 35738221912093) (lf 139103053652125) (lf 141303956250849)) (node (node (lf 123708011454623) (lf 15302393920) (lf 123708011454623) (lf 123708011454623)) (lf 46734143692805) (lf 13208337187768711561254) (lf 3178801)))) (node (node (node (node (lf 1597573) (lf 3178821) (lf 1597573) (lf 1597573)) (node (lf 1351717) (lf 15436636262) (lf 1351717) (lf 1351717)) (lf 8486430125394151096454) (lf 136905372803303)) (node (node (lf 385055) (lf 3408241) (lf 385055) (lf 385055)) (node (lf 90673421238059478307602444) (lf 131956831289446) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 1712209) (lf 132507192090799)) (node (node (lf 7822230220957885309074) (lf 17046683655) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 4094074901) (lf 123709622395033) (lf 141303956185305)) (node (node (lf 121508719730843) (lf 15302295604) (lf 121508719730843) (lf 121508719730843)) (lf 139101174472861) (lf 123710025162911) (lf 3490053))) (node (node (node (lf 10000343173) (lf 3342667) (lf 10000343173) (lf 10000343173)) (node (lf 125905692565637) (lf 131954818023496) (lf 125905692565637) (lf 125905692565637)) (lf 128107668906181) (lf 1925227)) (node (node (lf 9731940489) (lf 3187075) (lf 9731940489) (lf 9731940489)) (lf 7449485359) (lf 132506252353681) (lf 62129454063665)) (node (node (lf 100615985488019) (lf 126454038577176) (lf 100615985488019) (lf 100615985488019)) (lf 8120705079) (lf 14832853147) (lf 1711436585126035516)) (node (node (lf 6375596059) (lf 15302311990) (lf 6375596059) (lf 6375596059)) (lf 12550856879) (lf 141302345474265) (lf 3195157))) (node (node (node (lf 1368199) (lf 3539287) (lf 1368199) (lf 1368199)) (node (lf 11208532105) (lf 16643981391) (lf 11208532105) (lf 11208532105)) (lf 1794255) (lf 62129722466349)) (node (node (lf 5570256915) (lf 10200743943) (lf 5570256915) (lf 5570256915)) (lf 62126769446957) (lf 12544200348022960848916) (lf 141303419347153)) (node (node (lf 119307280490633) (lf 123155772080156) (lf 119307280490633) (lf 119307280490633)) (lf 35738222026797) (lf 51132995575837) (lf 141304359002353)) (node (node (lf 53328528777233) (lf 131953878499386) (lf 53328528777233) (lf 53328528777233)) (lf 17248559281) (lf 130307497435301) (lf 3211553))) (node (node (node (lf 7379382255801213173892) (lf 3342691) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 32438747488291) (lf 126458199326806) (lf 32438747488291) (lf 32438747488291)) (lf 15906513101) (lf 139104127590573)) (node (node (lf 46732801122309) (lf 14227767303) (lf 46732801122309) (lf 46732801122309)) (lf 12953460881) (lf 122060287959190) (lf 1666398938913718322)) (node (node (lf 120407194837147) (lf 126455380754476) (lf 120407194837147) (lf 120407194837147)) (lf 68723570810925) (lf 9298167940976408625308) (lf 9482770506747171700960)) (node (node (lf 106113677893777) (lf 138551351017536) (lf 106113677893777) (lf 106113677893777)) (lf 125907840344261) (lf 131407143297191) (lf 3424565)))) (node (node (node (node (lf 1597587) (lf 3211591) (lf 1597587) (lf 1597587)) (node (lf 11611185315) (lf 16644595832) (lf 11611185315) (lf 11611185315)) (lf 57729259987013) (lf 16712016103)) (node (node (lf 1187975) (lf 3359091) (lf 1187975) (lf 1187975)) (node (lf 103915460010125) (lf 136355548954736) (lf 103915460010125) (lf 103915460010125)) (lf 62128917192777) (lf 140203773485287)) (node (node (lf 1237015) (lf 98966247473176) (lf 1237015) (lf 1237015)) (lf 12685058213) (lf 8265118743802991411352) (lf 8389615707)) (node (node (lf 121506572181645) (lf 138550545711156) (lf 121506572181645) (lf 121506572181645)) (lf 9298023808194401632412) (lf 9371950412022486253726) (lf 3178761))) (node (node (node (lf 11074117765) (lf 3227987) (lf 11074117765) (lf 11074117765)) (node (lf 56628540203047) (lf 14227767375) (lf 56628540203047) (lf 56628540203047)) (lf 8560226109437932765320) (lf 7181459499)) (node (node (lf 10805715081) (lf 3416479) (lf 10805715081) (lf 10805715081)) (lf 1450159) (lf 8855446076609906966672) (lf 13577312605488510795824)) (node (node (lf 7896026205551422750854) (lf 139648178307096) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 8120606745) (lf 53332555817045) (lf 2089087)) (node (node (lf 1319071) (lf 138550679928886) (lf 1319071) (lf 1319071)) (lf 17114292383) (lf 141302345441489) (lf 3326231))) (node (node (node (lf 40133852209157) (lf 3277151) (lf 40133852209157) (lf 40133852209157)) (node (lf 15637815461) (lf 17046683727) (lf 15637815461) (lf 15637815461)) (lf 1925339) (lf 139104396091627)) (node (node (lf 10403111059) (lf 11543830572) (lf 10403111059) (lf 10403111059)) (lf 11216124826914795126800) (lf 990910679573102740) (lf 9445818464107210014928)) (node (node (lf 972865490711134344) (lf 136349911810076) (lf 972865490711134344) (lf 972865490711134344)) (lf 33539064504349) (lf 123709890977949) (lf 141304358969537)) (node (node (lf 87045020344130017658339344) (lf 12885450816) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 565315) (lf 61029942616163) (lf 3227941))) (node (node (node (lf 42334217805837) (lf 3457383) (lf 42334217805837) (lf 42334217805837)) (node (lf 102815948431523) (lf 139652339056726) (lf 102815948431523) (lf 102815948431523)) (lf 13758931085) (lf 9298226494919463764140)) (node (node (lf 117108257235091) (lf 15033171975) (lf 117108257235091) (lf 117108257235091)) (lf 8855301943827497320592) (lf 123709622509781) (lf 2039989)) (node (node (lf 102815008776339) (lf 139649520484396) (lf 102815008776339) (lf 102815008776339)) (lf 106115557187757) (lf 69825498701911) (lf 9482761497348356702400)) (node (node (lf 123708011454617) (lf 1695811) (lf 123708011454617) (lf 123708011454617)) (lf 125907840311429) (lf 127558852591782) (lf 3522871)))) (node (node (node (node (lf 1409359877) (lf 3424585) (lf 1409359877) (lf 1409359877)) (node (lf 125905692565667) (lf 17047249022) (lf 125905692565667) (lf 125905692565667)) (lf 12101532526851584983048) (lf 136904835899593)) (node (node (lf 1433759) (lf 3252619) (lf 1433759) (lf 1433759)) (node (lf 6936768500368374268044) (lf 139654620758136) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 101553901350691461298487312) (lf 9372022478413690945710)) (node (node (lf 84023517438318590189256710) (lf 13087473688) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 3691405335) (lf 1794139) (lf 8523833403)) (node (node (lf 8117288054694580748428) (lf 12214362166) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 12953542831) (lf 1585320401457348688) (lf 3162383))) (node (node (node (lf 13221798021) (lf 3473749) (lf 13221798021) (lf 13221798021)) (node (lf 12282290339) (lf 15033172047) (lf 12282290339) (lf 12282290339)) (lf 647245) (lf 16040943787)) (node (node (lf 14027071633) (lf 3539325) (lf 14027071633) (lf 14027071633)) (lf 1433767) (lf 6107619411) (lf 141303419363565)) (node (node (lf 2214797333) (lf 102265050841116) (lf 2214797333) (lf 2214797333)) (lf 11585104750433446281258) (lf 51133398294557) (lf 210015244730462)) (node (node (lf 14966579355) (lf 109963645616186) (lf 14966579355) (lf 14966579355)) (lf 1144016572148727966) (lf 9445746397716005126304) (lf 3195163))) (node (node (node (lf 9731907717) (lf 3375457) (lf 9731907717) (lf 9731907717)) (node (lf 1044931881714614408) (lf 15302557780) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 5436448781) (lf 139104127639725)) (node (node (lf 46731190509587) (lf 12214919222) (lf 46731190509587) (lf 46731190509587)) (lf 12953460911) (lf 1540278906820018198) (lf 9445818464106941382832)) (node (node (lf 32437673631771) (lf 100067101294636) (lf 32437673631771) (lf 32437673631771)) (lf 68723570860061) (lf 123709890928797) (lf 141304224751809)) (node (node (lf 106113677910173) (lf 13893107776) (lf 106113677910173) (lf 106113677910173)) (lf 1614019) (lf 61029808365639) (lf 3195179))) (node (node (node (lf 112710479126669) (lf 3441003) (lf 112710479126669) (lf 112710479126669)) (node (lf 1053937981860438178) (lf 136354475212896) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 663631) (lf 69826572574823)) (node (node (lf 99516339658901) (lf 15435874311) (lf 99516339658901) (lf 99516339658901)) (lf 3557187603) (lf 123709622509721) (lf 1876181)) (node (node (lf 981886983952621714) (lf 12080144436) (lf 981886983952621714) (lf 981886983952621714)) (lf 103916399665309) (lf 69825364418591) (lf 3227907)) (node (node (lf 2885984291) (lf 14228676692) (lf 2885984291) (lf 2885984291)) (lf 8412634141899923931268) (lf 66528037642343) (lf 3522875))))) (node (node (node (node (node (lf 1106053) (lf 3506497) (lf 1106053) (lf 1106053)) (node (lf 11476967587) (lf 1867843) (lf 11476967587) (lf 11476967587)) (lf 98531217821735768159698950) (lf 132506789404901)) (node (node (lf 918828891648401540) (lf 3309935) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 59926403964965) (lf 16644866168) (lf 59926403964965) (lf 59926403964965)) (lf 1695943) (lf 110620845065368920025317422)) (node (node (lf 99516339626117) (lf 16644104312) (lf 99516339626117) (lf 99516339626117)) (lf 1482805) (lf 119311307448473) (lf 25233924200)) (node (node (lf 121506840682651) (lf 116560312827956) (lf 121506840682651) (lf 121506840682651)) (lf 139101174472885) (lf 140202833862875) (lf 3350935))) (node (node (node (lf 4630814725) (lf 3244363) (lf 4630814725) (lf 4630814725)) (node (lf 15369412773) (lf 123158724870216) (lf 15369412773) (lf 15369412773)) (lf 119310502125705) (lf 16175145161)) (node (node (lf 3288604689) (lf 3473785) (lf 3288604689) (lf 3288604689)) (lf 1433647) (lf 132506252353737) (lf 62129856716849)) (node (node (lf 100615985504407) (lf 117657945423896) (lf 100615985504407) (lf 100615985504407)) (lf 3691421721) (lf 6376087579) (lf 1711436586065690684)) (node (node (lf 2214846487) (lf 116560447045686) (lf 2214846487) (lf 2214846487)) (lf 17114341559) (lf 123710025212113) (lf 3326223))) (node (node (node (lf 581639) (lf 3424599) (lf 581639) (lf 581639)) (node (lf 127005875298467) (lf 15436734566) (lf 127005875298467) (lf 127005875298467)) (lf 1679555) (lf 68726792478765)) (node (node (lf 1812111379) (lf 3473791) (lf 1812111379) (lf 1812111379)) (lf 62125695688749) (lf 1531274456545771588) (lf 141303419347177)) (node (node (lf 119307280507017) (lf 13892812828) (lf 119307280507017) (lf 119307280507017)) (lf 103366643761306) (lf 53332555702301) (lf 17114718431)) (node (node (lf 53328528793629) (lf 123157785346106) (lf 53328528793629) (lf 53328528793629)) (lf 12953559217) (lf 13060772241828601151522) (lf 3522845))) (node (node (node (lf 110511187435657) (lf 3539297) (lf 110511187435657) (lf 110511187435657)) (node (lf 32438747504683) (lf 139652204838996) (lf 32438747504683) (lf 32438747504683)) (lf 100344827939109294114897932) (lf 139104396091565)) (node (node (lf 46732801155093) (lf 1695751) (lf 46732801155093) (lf 46732801155093)) (lf 16174686381) (lf 122609976533143) (lf 811091)) (node (node (lf 10404369013426501148690) (lf 13892943916) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 68723839311917) (lf 9298167940976811344076) (lf 141303956250817)) (node (node (lf 88521223381137) (lf 126456722931776) (lf 88521223381137) (lf 88521223381137)) (lf 46734412128261) (lf 13208364209916567142438) (lf 3309873)))) (node (node (node (node (lf 1204359) (lf 3195205) (lf 1204359) (lf 1204359)) (node (lf 29140078338083) (lf 16107044931) (lf 29140078338083) (lf 29140078338083)) (lf 8486466157489704943750) (lf 132506789404873)) (node (node (lf 647199) (lf 3441009) (lf 647199) (lf 647199)) (node (lf 103915728511147) (lf 136354877866086) (lf 103915728511147) (lf 103915728511147)) (lf 53331750395977) (lf 140203907735783)) (node (node (lf 7822230218758660702340) (lf 17046757502) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 3557072917) (lf 136904298930329) (lf 140754200363224)) (node (node (lf 88521223348365) (lf 126455917625396) (lf 88521223348365) (lf 88521223348365)) (lf 103915996946589) (lf 140202833862815) (lf 3514795))) (node (node (node (lf 11074084997) (lf 3440973) (lf 11074084997) (lf 11074084997)) (node (lf 8412526040113556504708) (lf 136352864600136) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 128107668971721) (lf 7449976939)) (node (node (lf 10805715085) (lf 3219847) (lf 10805715085) (lf 10805715085)) (lf 3154468903) (lf 8855446076609906966728) (lf 13577312605488510992464)) (node (node (lf 118209782145171) (lf 131951596797976) (lf 118209782145171) (lf 118209782145171)) (lf 8120623129) (lf 14967070875) (lf 17249050861)) (node (node (lf 6375596055) (lf 126456051843126) (lf 6375596055) (lf 6375596055)) (lf 12550856863) (lf 141302345474257) (lf 3211543))) (node (node (node (lf 1630343) (lf 3359067) (lf 1630343) (lf 1630343)) (node (lf 15637733541) (lf 16644694136) (lf 15637733541) (lf 15637733541)) (lf 1925327) (lf 68726792233005)) (node (node (lf 82814444134824463330082835) (lf 10201653272) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 62125695672337) (lf 1531274456545656852) (lf 141303419347121)) (node (node (lf 720660063086346376) (lf 15302098972) (lf 720660063086346376) (lf 720660063086346376)) (lf 35738222026781) (lf 68725718556701) (lf 141304359002305)) (node (node (lf 53330676293661) (lf 136351925076026) (lf 53330676293661) (lf 53330676293661)) (lf 17248559265) (lf 15369543845) (lf 3326241))) (node (node (node (lf 1155085) (lf 3359079) (lf 1155085) (lf 1155085)) (node (lf 10994736874783114616866) (lf 131955757547606) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 14027432077) (lf 130307497500845)) (node (node (lf 83417800140907063963435012) (lf 14228185172) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 16174817457) (lf 118761685827734) (lf 2072825)) (node (node (lf 102814874558611) (lf 131952938975276) (lf 102814874558611) (lf 102814874558611)) (lf 68723570810909) (lf 1826911) (lf 9482770506747171700928)) (node (node (lf 123708011454621) (lf 139650862661696) (lf 123708011454621) (lf 123708011454621)) (lf 125908377215173) (lf 130857454854342) (lf 3506485)))) (node (node (node (node (lf 1597603) (lf 3227975) (lf 1597603) (lf 1597603)) (node (lf 12148056227) (lf 16912449603) (lf 12148056227) (lf 12148056227)) (lf 57729796874309) (lf 15638257865)) (node (node (lf 1302673) (lf 3391859) (lf 1302673) (lf 1302673)) (node (lf 130304812884133) (lf 138554572243056) (lf 130304812884133) (lf 130304812884133)) (lf 53331750363153) (lf 131407411994799)) (node (node (lf 47832446984211) (lf 100065759117336) (lf 47832446984211) (lf 47832446984211)) (lf 12148056213) (lf 9150593986187843240088) (lf 8389615675)) (node (node (lf 121508719730837) (lf 139650057355316) (lf 121508719730837) (lf 121508719730837)) (lf 9298010295745849426076) (lf 1843297) (lf 3211529))) (node (node (node (lf 13221601413) (lf 3375445) (lf 13221601413) (lf 13221601413)) (node (lf 10846928735012479320070) (lf 14228774996) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 8560262138234951729288) (lf 109412288176133265261609002)) (node (node (lf 11879456905) (lf 3441021) (lf 11879456905) (lf 11879456905)) (lf 16040468655) (lf 5839167571) (lf 13577312605488242360368)) (node (node (lf 1253401) (lf 94568469331996) (lf 1253401) (lf 1253401)) (lf 8120705049) (lf 68725987057755) (lf 69827243663455)) (node (node (lf 14966595743) (lf 139650191573046) (lf 14966595743) (lf 14966595743)) (lf 17114259631) (lf 9445746397716005191888) (lf 3408153))) (node (node (node (lf 9739988966106397196292) (lf 3293535) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15637717129) (lf 17047347326) (lf 15637717129) (lf 15637717129)) (lf 1053962173398220994) (lf 132507057873069)) (node (node (lf 84672462880915) (lf 12080021511) (lf 84672462880915) (lf 84672462880915)) (lf 11216124835161333678096) (lf 1761367) (lf 9445818464107210014896)) (node (node (lf 972865490711117960) (lf 138548935098396) (lf 972865490711117960) (lf 972865490711117960)) (lf 68723570860085) (lf 121510733455517) (lf 141304358904033)) (node (node (lf 87046200935750735069642768) (lf 13087801408) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 581699) (lf 57731273482311) (lf 3162407))) (node (node (node (lf 86321394720901) (lf 3506535) (lf 86321394720901) (lf 86321394720901)) (node (lf 129204227498147) (lf 15302656096) (lf 129204227498147) (lf 129204227498147)) (lf 15906611405) (lf 1957999)) (node (node (lf 99516339626131) (lf 15033491552) (lf 99516339626131) (lf 99516339626131)) (lf 3691421747) (lf 119311441764553) (lf 2072805)) (node (node (lf 120409073868947) (lf 100067638165556) (lf 120409073868947) (lf 120409073868947)) (lf 106115557187741) (lf 53332690001951) (lf 3162371)) (node (node (lf 123708011454609) (lf 1597519) (lf 123708011454609) (lf 123708011454609)) (lf 125908377182341) (lf 1071984270166769830) (lf 3359035)))) (node (node (node (node (lf 4630585349) (lf 3457353) (lf 4630585349) (lf 4630585349)) (node (lf 12148121765) (lf 13422420040) (lf 12148121765) (lf 12148121765)) (lf 12101532530700077023240) (lf 16712016101)) (node (node (lf 927837191354318982) (lf 3375481) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8707709976289488486564) (lf 139654889193596) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 132505178579145) (lf 1974385)) (node (node (lf 84023517546408279781031942) (lf 109961363914776) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1396146124410372118) (lf 6376104027) (lf 8255266875)) (node (node (lf 8117414157133615939732) (lf 13087719478) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12953542815) (lf 1585320401457348640) (lf 3211535))) (node (node (node (lf 7231862348606289805445) (lf 3490133) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15503515811) (lf 15034081376) (lf 15503515811) (lf 15503515811)) (lf 745551) (lf 130857723322538)) (node (node (lf 14027202705) (lf 3359103) (lf 14027202705) (lf 14027202705)) (lf 16040452263) (lf 102157552558725185994768402) (lf 132507192107217)) (node (node (lf 10330320810210796666888) (lf 105563585773596) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 11585104750433446281242) (lf 53332555767885) (lf 210015244632158)) (node (node (lf 1302679) (lf 12482895930) (lf 1302679) (lf 1302679)) (lf 1581121) (lf 9445746397715736690848) (lf 3244315))) (node (node (node (lf 10268778629) (lf 3408225) (lf 10268778629) (lf 10268778629)) (node (lf 127554490237064) (lf 126458065109076) (lf 127554490237064) (lf 127554490237064)) (lf 6241755205) (lf 139104396091621)) (node (node (lf 46732801122323) (lf 12483354682) (lf 46732801122323) (lf 46732801122323)) (lf 16174686383) (lf 1540282755446259734) (lf 9445818463007429755056)) (node (node (lf 32437539397651) (lf 102266124582956) (lf 32437539397651) (lf 32437539397651)) (lf 35738221977645) (lf 139103322218701) (lf 141304224686305)) (node (node (lf 123705863954589) (lf 116561118134336) (lf 123705863954589) (lf 123705863954589)) (lf 1630403) (lf 61029808365607) (lf 3244331))) (node (node (node (lf 112711552868493) (lf 3309933) (lf 112711552868493) (lf 112711552868493)) (node (lf 1053944579064430763) (lf 138553498501216) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 647239) (lf 62129856897071)) (node (node (lf 117108525703317) (lf 15436144742) (lf 117108525703317) (lf 117108525703317)) (lf 3959873587) (lf 136903762043081) (lf 1876149)) (node (node (lf 1286173) (lf 13087703092) (lf 1286173) (lf 1286173)) (lf 103916399599773) (lf 105784551419033653416149022) (lf 3252619)) (node (node (lf 2886000675) (lf 14362001475) (lf 2886000675) (lf 2886000675)) (lf 8412670172895966150788) (lf 62129454243913) (lf 3350935))))))
set_option maxRecDepth 524288 in
private def p2486810 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10cc5ff843a98ff14443148c7d80d610ea63dc68f0bdd2de62cf884796f2211a63cc0b5005a05240364c77864a26da63ac6f1151531ce38786ef0ee531c638b8c6f8a921ca2636c82d088531ae37f8a8a98d31bd44cb4b85970a09041914c678a8212dc38b8c65989e1fb43944c6386ae2e72630c3351269317e30d8a8a98bb0e1418c4c5b80d607a40ab820518b303ec62bc0f100313156288862918a701ac21b42338bfe0f9462885e50bc208cc33c8acc98a3170c2e28acc989f15042644c4d881217ba625c6e3099131262b784f2988f1cac622c7ed0991310e3938b330d71310611e813285b70ba416d809e956f0b4c55b8092987f072c2d147bb90c230e23dccb890f711e463c887ba987b0cc44f74c3b8f3e024a0dec1bd02f930e624a85a2986f10042fa4c35825e0c8a619c827088530c625b84c6985f04ac2774c2981aa30a2616c0e709951fae3c487ea9053048c00c478388861e0c4144c2b857208241404c29837205f257ec1e315f9309e09583228c13102430485f4984b1c5c5e487269847182c12d4c218e2215d42a0873d178e1ca260fc8c11085307630f822904bd06de0db80bb013d0876116821d0031306e09484ec9833070c04f4c178b0a13a260ac76b03ea1702584cb090fed304e45f88c10fd1304616f809e87e301841f88436981f09142f84c0d8c4e1b7a605c2f305c2027a604c4ad0b7d301e05d82b7013d208e41c88b30e4a1b8c38a87130992131c22180ed07d2208c456880c8ef31de44118442980b04ac5cf4c038cfa15d439f4c01915e1dea5ffc40f0c2e102a5fec7110e4d2fee17c835706222b8c3934bf9837a14bc2c94bf7896e136a052c41d014a10625fac71d06792fce372873c8f1715043c54bf183d207ac4f14b9b857e0adc130478b8f160c4437286eb0e5213343f6c8b70f1f229441d478b8fda1fbc3c5878f116e20fc5cd4bef85c62f4a5f6c6e50e512fae1d683af013d2fa616e8be7857a09825f2c67d0d5d2f8e0b780d697c320942214bdf869a27425d0c9f917412f762fd870697b726641a9895c97b30ca44d44bd787660ed404f4bd5961a0c425e9c21504b11e4e3c987f7067d2e865c0862117411e1e3da84430f0e20b25c5c39d17152f462ba873c97670d1c0da8bb2979f1bec54d4bcd8c522ee25e5c35f0696257a5e4c73d178f2cac4584bc587520eac04f4bc383d20552102c261040a098a59fc5410b4521be59f886e978309d414f4bbf85be09825dec35f06c625ca5ddc2e70446098a5dcc5110e1d2ede28681eb02a92ed6583831097670aec04f4bb18432097a5d7c6410db12eb610f82e704c52eae35b8ba9911e2e9e3c588a30e0d2e96122825e97472e0421b843907da12d25d0c445090a121c1ff8432973f10242774b9d8e2e1ca25cdc4cd0dc61ca25ccc2e3043e098a5cbc23d06452e5600c8b9387ba0f7c21b4b91888a27e4242848707fe10d25c7c3d3074e1db25c6c29d053e11ec0424b8b873e027a5c4c86511751e263c488a10e0d2e1e15a8b85836a027a5c1c2dd048209825c0c485090e10e23e3c7910f8d2dfe16e809e96fb098c1308205045d2dee21c843708d20ffa59ac54316692de63c5886096ef198c17584a70ed61b7a5bac36f0a9e1caa5b9c4090be92dc6283815496df1ebc5b6c8af0f792cd62d18b3510712dae171821f04b12da65b482e305ce27a25b4c96105de25ba5b3c50701ea054a5b2c543099d2d8e45787dc96c32b3c4504b5f843e25aa4fec9fd00312d76253843896b714442838a6296b326ec46f801896af27940fa8a7696ab14340fa815496a71e2c41d84ce96a30bbc36b4b4f85de09825a6c6fb0e0229925a5c97b132a1d744c94b498a2214045384b478c42089c12f4b4585de1b725a1c73916832cac42e4b3f9182222a59ec09308861e7c457882482670c8c0df8132900f201c59dc86510c52ce62cf8b3791662cd645a885e96672b744464b319656222a439c8a510e51fd63c887f4965f250c596c543039e167a595c8c1117d2ca64398b27914a2312592c8a511452c8e30585f09643178c58fcad9113d2c762ba87931086136a58dc5750b3d2c6612285f4962f136c58ac8c5162722944234b1182de0d1a587c5610aaa115a586c7910fe12c2e3768729112a2c2646088b0960f2b843f74b058dfe2c0e19989809603153c3944aff841a098a57ec1f3013d2bee1d38ac895f322543764af7896e153c2644059812601643ce88ad0f292bd603d82a48f4f024c3c387a695e715242cf4af180f60302577c065123d2bb6104824895930eac177809f00ca2b22575c3e109952ba6178806504c12b9e3788a2895cb140c5124ae3958e22da570c78f107d2b7e15282a3040e0a0256ec8b511652b6e3808a2295b3230443747f391821fca56bc61b05e2098c05c86de95ab06140c1807302be0574569c00501261dec457879e95a300143bfc77f0ef920263c88808959f22d441c4acd800a110c3be889d104d2b2e22a856a95930984131820504912b1e3c587ec958b1c5c3934ac3895a0bc436e4ac191662afe45a88a0957b228455dc8b50fd52ae617386d6956f1e7445687e4956b0dfc1a282a29567184412282609563114c00c4aaf846a19fc2f14aad935e17f44d84aab94f217f453d4aa995062a9e2fe8a84954b0c94551c32d13252a86192832b1229) (ReplayFast.packedGroup 6 0x1cec33b867d135e185c6264cd1874a33061d1809e95930ddc49d46ad87ba0f7c218439187220cd41b686ad159233041d3891a999f0bb45bf4cc1874e3302662c12b09d9330647189dd050614cc6608cc503e6329a662c9d713ba238c6668533198a16ac2d28ca705e232fc23c87490d16115c2aa8089006600d40a7832104b133360328ca7876e329a662c8e313ba055c0aa80d9022a04ac09389e1096e132441b88c11086136c2b785bf095a0edc04f4cc191c6277414189e90c961cb445988b511421c1c2fd85fd0c06279c4ec824500d6143465585f104c22bf43a382f5197312a42df4ac98a661d5c3ad89e90c961cb445988b511422b243834c0782560552564c5fb0bfa1dd44f346ad87221ab43ad86aa8d5b301c1c88335198232e435585ab0b620a0c391830715921aac6628ccd012e01943564ccd890a2f12564c5ab0b622b24176806507a6055c1d08197072d2b2623585b1090a2b2425982dd00d62d540258cc38252027a660c33519720e4414186ab19860bb46638cc11789332e20184b70e0e1374664cc1f113d331e19488dc998b012c024815499871c8c18381f507a60e841cb8199197e2b24660c3291349301e1c8833505061c8c18387570d560bbc6038cb903ea0f4c1d083970ac2066465f8ac90916113c4fc86db084619d265fc0650181301e17787570e460c1c24284ad0b622b244678bc495930f4c1d083a907560e5c04f819715912b2e2258aca8adb18044f34391866a13043918569196e0e442b68c0712361aac649c8e313ba32a46494cbd843208a44144c938c36238c4ee83b70772324c04f80fb01e20194102801899530bc416f8ca78772027a603c723098232dc2b48c07194e108e3ac82ef07a6065c0cc84231593012c024814e88471d64177861b19760eac1d383a9013e2b24654806518f6055c0608423081532ee24584850db932e61948916980f15a40f681dd03d2233c49183a9013d15b665c89e487231c8c2608569066a14cc2b6891b13d20db4325872d116622d445088b111821fdc47189dd05061c8c18387070bf617f430189e713b201ac6558329133609141d883b904be17c413089b90722027c1068c0705f21c5c5fd833f016203640ac819a996b32944f3456d866a15b4653c329074e245a5c4c5fd0e0d172625b8707124e17f4301892d194e247a2b6c72309820a0c65785330ada0e9c1b685c9065232d22e4c5c9041a17441f0836d06520c3c4d884cf0c9620fc5c4872c8b9308341b688630e5a1e242e48a850bf62aa43018245145201ac12f456d8ada32e61d385c8974712dc26e48638c962a122e4c329135915b6299836d0ada0ca439184c10ad207a465b83a711b626744d189a511ba26c465a864b0e5a22c445988b7118222d4452884310be228441d8cb90ba632ac2e48219045200640788ba307c21c1c30189a100d6053c08a8121024a027c4d480a1096e2fdc26e8c4f0aee100420284351026123445688630b4532e6556870690c71f2c4314cb7888e11442b345c98a660db4194872309820a0c65785c908e232da65ac5fb19691726299836d06521c8c260856903d20a0c657856708a232dc1f0878b01b20f842e483a7174723744d8864b0e5a22cc45b88b5114a228441d84c7096e1c1c4d48603155a32a44d0806b0a0210245d14cb78ba217ec1d38cb5936232ce3258cb18e5a1e263c488b2995f11dc33984550acd32b624a86b89957090c34c85f099530bb4032814f04c608140928229003115b665489e28ad315b4224856899530ca41d389aa994f09143044ca5848a0c8a651c56f09d930b625b8c2c99431bac18484ca993f01ec64e801900ba0884060829d094609e422b4c9d842a09d414e4c9b842a08fc13a820a9933090c34885f0992f0bc464ac06904c1324e1dc83b7013e0bc40f38065029e32461908260991f0be41ab8310991b0cd4131806b1235322e25e857109b13226388873c990b01ec0f381a2975722b43bb800490232274408486381ce03ac0ea4775848a1d0c2f846ad82aa055c06881348d531dd44f189e913ca1bc437e86ff13d6277c4bd86a90d5a1c1c19483350bf6180c2fe899b123627644f3883d848a208e03582608d5b150445188a5116e2184631859d137215d44f783b10d570ca44cd46a993ca1bf44ef85410dfe25ec4ed89d5092a124c35688a1116a208c35586a30d511ab624a89e50de227ac38386a50d5a1aa23bac9e313d21c8c4ed89d50586279437886fd0dfe27ac3ba89df12f612dc2a0883d190a218c2ce849509261aa435286a30e0e2afc411486390ba218c4608865108622a426c8707080217ec2fe85ef13cd20f64f286f113d60b0c33b883d0c0612545d5488f91462294447483d856e19dc16189e50dfa277c2a084b70dfe25ec47189dd13b21884354883d0c82192c4b0822305ca174404f83e1098e20e441f88b510ca217c45d859d18c615d44dc83b513dd20f62a086b51122224c45c883d0e5a321e1868c4e8d5327944ec86210dfa277c2a084b70de227ac37f897b13b6275424986a9104622d4422888d0d6217f419489e71336091419185f5022a100426e46a98dfa277c37889eb0c82192c35489610e0e088c45085d1116a0f8441c84c6901f2fdc2ce859f034e125424d83e903aa203c45787cc990b15bc2ba874913dd320e19a891a9903)) (q (ReplayFast.packedGroup 6 0x339466989d90c4e22c446088bf112a1c44660871113b2246c39e873b0ade175437684b713c214046624cd386da1c4439488b3116a228445888c1117e1c1c2fd86011983336c4f3480f901e334c6604cdf896e132266ac0d902a1334e1b68cbd85de14cc3888729116e229441d88bd10161fc445988b5114213043918707065233946698a21123e23944d08aab197a330e4f988e50bf60814131820d198628a2669c5330e221ca445b88a51076339445988b511421c1c2fd832905de22f440587f10e0a1304391860119aa267c46e89a5122e26b44d78aab19a609841028263048608341148311003203640758157029e24ec0908125013e144c256876b0aaa20fa669c05f00ca13044d288dd133e14cc38887291162230445f8cd3049a090c11f809f0032048467483fb19ce17442968cdf0c82035c4d480d9096e311a674c47108ee1742673c45707f6194c2e84cdf8a5a14ac06b814d09d933561778cd5123a233c491892d12560914559825b0bea00bc10c840b186a006266ac2ef09821c8c5558cdf19a9339637583090991337e024806519be09146688ce38916121c2fb4cdf80ca01245238cd099ab2acc102826311fe2834541820d198708a4188801901b232ba660c80f126a28cc19489b70a660bbc6608ab31526180438388a3114a22dc631839b13a533064878a57197b0194668480f8982203c1b685330e46228c45588a5101622dc3f88bed0e521c4450e890f126a2a2c555861900d60bbc1028263041a08a41888019065203644db8caf8246053a407c36d101e24d465784a70ed614cc38887291162230445f862705de320436e4caf901e248c467891d09821c8c1948707122e17ec49583a507460bbc2b4809f03da325c03484ab047a098c0608321045206540c580d700312fc60348cd0978707b40ee8cc0901f0db4407483f8dba1b7c23b863908ad203e260880f107e1c1a58ec39b072d20fe1948723155617ec41f8569196e01ac1778261040a098c0268c5b0a0226a4535822900322ab609180f1029d20fe286876b094e16fc244852b05de1b7436f81c308ee18e42ca8cd508ad203e383806b096e0ca439184c1155614cc407814f01b2132441f886511761ca4631871113a60e6c4db4aab83d207d42b4480f8bf614cc2608723060e0bbc40782630ad214340ab80d1108700e4088480f809604542fd84b706520bbc1028263101e2acc4cf89b718b61c44286872913562c74458480f822a12dc1948aab0e221ca445888c110862fdc40784dc9557012c50e89b7024600641148a8a901f12dc38885750e5222c445b88c1114a225441d84c901b20c240ab86ed0a1a175c53c446387220cd41b6853309821c8c23189e9125e2a643888729116222cc45b88c1116a22944218895117e228441d84f1145a203c546870700d62aac53784b70992036418480eb0dda254c2eb81e909ba04540a74aab80d60ca44d88501155604ac5e1856895570ca44d8812b00d62d52407c90314961c1c19485fb136209140358cde89e31c1c19485fb0c0226c466d8a8c88c70e441b685330c961cb445988b51142118c27887070d4b17f43018a2a89e30db4325872d116622d445087070bf60db4325872d116622d445088b1118222fc38383290c0628cc4d0871119b5118e299836d0c961cb445b88a5107622f440587e3116622d4450885f1162230445f884307220cd414184c10e4613c42b48cb7195e2aac55684b70e0e132426383290bf60364076830f07c22fc435289b7126a01ac23146a58e2215d439c86a50b39118e1ea817f048a0984161828d08c6203c2ba89ef14ae243c0f48b8305da053c0df809e97e324a447b8bf114ee26ac03585d1197a053a556c533066a1c8c26084f1072215a45558aad00d6185c66189e1147623cc5ec824519bf2e0c13082ed013e33760df8322998714042048cdf0ace305e29584e8955b0ca44938917048a18244954aab86da192c39688b3116a22845558707155a17f44964aad86da192c39688b3116a2284556870703d217f44f34aad86da192c39688b3116a228438383290bfa2ab4536812b0a022dfe035815495570db4325872d116e229441d88b3116a228445888c1108612dc38384c9155617f406c89e7125a2a4c0f4857500d6053c34bc11509b513c6299836d0c961cb445988b511420e4419a8cdd16fe13c45c489e689e30cd41c88cdd16fe14cc1b6864b0e5a01ac47189dd13ae143445b88a51076185c27889e1096e1aac264824501b209840ab82b515f913c62868409182e337c21c8c4d08ae169c2548697198613c266ec53319ba24d2670c67d0e75337e238846b086133761b6864b0e5a22cc45a88a10e2222c446088bf0e0e0ca42fd85fd122e24b466dc24519a717c4640c6770e752dfe299836d0c961cb445b88a5107613040fa850d19a62dfc25b84c901b22e86035815696ff14cc1b6864b0e5a07d42868ba119ae22f440587f105061c8c1838a0100d6055c0aa80d119b6044401d8c810b5e12a45bf8b8b072d2dfe1e981bf16fd336e035850d03ea05540ab80d101b2280407d8019065226a411e839b138a323c106825f0c4229aa5d0c723088a11342b5806b1742336607d815699af012c0248b5499ab01ac5aa812b0652267a669c53306da192c39688b1118222fc1c8832900d62d5409589b70e22) (ReplayFast.packedGroup 6 0x180c27849bd939a33ec4de4b91953228cc5c6c6030f112c4603283a3074e1dac2568ab307a632fc34e829b0db51a4e34986da961f12dc414cc450e510e4e58883928fbf1cec33e8cb487270cd448d882913721c5c17c8723031a0c1c1c9893f01d60dbc47189d511c213042b5818b072214cc5878ca713de318c45888bd1182202c3fb88bf0fe20cf419f873b191e09940fe86330562057c106826f171a1f7c00d8ad0961f20a44dc853300ca318c46fc9e51166088c45a826311422f72414c18d127e0dbc4718723098215ac2b4818b0a660ec41d683af13de027c3888729116222cc46088b5117e228439d833512362bf433b88e313ae019446f89e90cfa279c122825906460854110882891bf12b45ee80c1161e0a64131418d83162e440c682e311bd13ae09584ea91bf0e240f78533066a0f4c3b585af0b5a203c17c871706ae318c45888b3118222d43fb88a1067e0cf40ac826511be01ec0ca8c5702ae0124668806b149633ec51048df8e2e066c151829d01b219041068bfa901f0e6c4e088df1232203c6684c579246233c668418d831a2c464ee88e303160e44299833512362da41728ca717d627bc4dc871116222f1c631418d9722062c19a818d12352c3e36b85af0db106360f589dd11c614cc0c689e9161e0dfc0cc819713721c5c63188b1118222fc58889ef194e333465f85ab02ad2c4647189dd13ae1cec33b867d13ce09142fc85f1184e2ffa587c1eb13ba275c58788e30aaa14cc58889b905f21c5c1ab8c63116223043fb833d04ca315c4f78ca700f632fc15185af0b4e18e43a44c5793ae27745878cbd0cb62792588c1eb04f22fac5888c9e831b27744eb8b0f11c614cc32b8c5713de1c4465e834906fe06640c681970e5226e445882f911821fdc19e8265054208541108cb6997b1c444ee89d711c614cc68589b905f20d5c63188b111821fdc19f833d02b20994151829f032a020410a8cb78032048c06b4c578eae315c6534c938f121c925c8cc9305c6324c0c5839b0a662e44024804d11be098463185fb0f112e4639184c1066a0e6c1c48b910e0a0e9c1d18cd103da01ec1e9876d196e030467c8919126a0d5c0348cbc99f31c8c2608b9119a207b465f4cb788d61b342b3845515bd324e39184c11722062c29988e3192632dc4dc8c63116622d4450833512362e244f3824519f20b64172809f024e0c8a67cc24513ca088c6114cb791c61c8c2608b9103160cd448d8beb05ca32da663c2750031324e1c8853313d2324c67c89b918c622c445988c1116a22fc4508b690e0e17ec4f787110e0a1c8c663866313c933e6471872309822e440c58391066a246c5b48beb196f0dfc65b807b03ce327465f846b0ace14b467c4c9393d21c8c2608cb703160cd448d8c9313c933b633185d083170e440c58cec9a2b01940a74d1386de0d5c49e4cdb84460a9262bc4ad19b520fe30d86de8317062c67844238c36254a0c5c423107e14cc26087230d562aac19489a10316266417c835718c622cc45e88b7116a202c45288a10fe220ec689893b01d60c44267820d0f120f842fd860318ae26b2689c9a11a220e2417183d29a231dac4d88cfb8c061c1a0c5c9a511ba1c8c2608aab060e0dd40c582e307a62e2c2d785ad00ca32fc0ab815500f233ea0c5c375134a23744cf8b0f04f2062c68783d3171616bc65f4d0f85d22e2a686c57d0af62cf2685cb0f04f20a8c0c5c37f0315108e1c8842319d9315e2e886631361108e355883f0e4613045c88cb70ad214cc3828329066a33c44d088dd1556315c4cc835718c622cc45a88a10e0e180c4d889ad084632f44db4c5787120b8c1e983a117161db403d8065197e327436986cd04c62ad41108c57033534262ce841309b1341e04981d50f3a22b43e54cd78cc6118a663c9ef0ee22dde39d86770dad20fe1c886ab198e20fc6784b558132025c1de483f99da1c8c260883f0a1a2aac183832919ae267c171806b02ae2d540688b771596044400582210066098c12c86210c2e092415c82a108ee19c25bbc06b05c60e240ca80fb00322ddc15e8bee9a0b122424285be9a072b0439449bb8a66318c4dd89d306de3406388872898b7188462d456b888a11342b54cff822a054267ec50d155612a403380c100f601e45aa815719f703440884cc799e20e446638cec99f331640cd4cc787221aac41f8cc68f4722143d14cc785c633e439184c10ad20e24663872309822aac5c88705178a1db41e94cf98e4613042b48389155632dc04a809905d2019c03d80c108d6159c296819b01e203ec00c8b77842a08145f7829d0c2e2bb241fccf100d6130441f8b7699ef15d46444cf587c21234200843497231114226856695e312ac5784b778e462aac65b856905de189c1308263040a01345bb8be919da189c5dd822117220064078814f037e035404f8cf380f6066a5bbc38919d920fe5bb8cec8d5b1ab441f4b77860e1c8c26087050c4e2ddc3814cf186520cd448b43ff87ba0ffa677c6ad07fe10ea676c32912b926ee4dd8b0f127933ae0bf856a99cf01a40604cdb8d16195c36d4cd3824205420c5c18b068d330609284ec901f01ec65f4463844617421c8c3350722118c40786ab066a0e44231880f0a6627bc1b687110e5222cc45a88a10e0e14cc1c8833508c6203c4f7836d0e221ca445b88a51076))) (q (q (ReplayFast.packedGroup 6 0xfe21fec3dd07f91a6e245869a8b2b12242ca440f87be103a205c3df08151a76245869c881b0f7c20645c9809231e2129c48917f106361298003031a1f7c19a8d130fee153c075880f105a1c1c2fd87d31232318c45e88b7101622943f8883b191e1324267820d07c224ac2e48ced125d1f4e689880f074e344c416880f104a1c4439488b7114a20ec38388bd10161fc46728311041a132425b85fb0fa6096c0328cd10642122424384f3147520b645188a1114a22d445b8839104f312c39448259a26274c63188b3117a22dc45a880b114a22843f8883b191e133c106878907c217ec54587d30ba201ac3318b90901f0ca4678899918c622cc45e88b7116a202c45288a10fe220ec64784cf041a1e241f085fb135a1f4c2e8806b0cc6268430189b08fef0cd41948d13127a244449d880f18c622cc45a88a1074e256441380d90fee254c4128223129d1fde4a387f7129a251c6688c2100ca2aac4a5482798c622cc45a88a10e0e17ec45b88a5107622f440587f1191e133c10683e1104a253c2e8866312a5203e38b89470a8225341d389590fee254c4a78223101d20963838b890bf62544122825a901f251c668806504b2098c12285fb12a21ff438347f7874e1dac1d28cd1162212b422a88d28fbf0634129832907360e741cf83a119e2269449d809f136e0dbc2a780eb00ca1c4439488b3117a22dc45a880b114a22843f8883b0fa71c1c67285fb15fe0c423d1c40918a5114e3d180928413001460087ae831b094c00184c1060e063419a8cf1124608241c483a3074a114c668477b948e182c2f745238ef60012229c07b0342068c069817d021e1154005822105020a7210ec05d04b108261c485231715063612983890506000c09b832907a60634244848511ce27d44d2880f043a0be438b8357147e1dac2dc8a4b0a1a2884521860304461f4c383418d87120f4c391818d08a633441d183a500f632140d080f101f605f4224845508a22b7c00c820900f60e9c3ef44538e4606341c483d306520a0c46d899d13320be41ab821d13561c5c4cf8389135a088c22989a11a221f4e44f88a3118222943fb88b7067a1c9c1328641053d114e2868c5a843b0d5c38b82f90a82318c45888bd116e230440588a50fee1fc441d833f067a05643e980d9033d06361c4832907362e2c4cf807b190a20940c680f101f6114a104c76b0ce2087414e82090fc11ff633e88a3164e1cea3f0c06517dd1f7e38287230eda1b3465f477d835e322213bc277053d15b640587fc898723043fb4453997e327411183d30d9a11b400c84530ce1094e26188e313ba094c149c0bb170d0a3e4598abf1711094e26186ab11c6277414182b504a624fc2a78335123615b44dc871718c622c44608b6905ca22fc653809f13de049c3ef425389860ad435588e313ba275c00187050e460a4c4f1833512360b9c1728ca7013e27943b781c30376088c2dd85bd0a1a12cc236846908de17440d0819d04a60a3c07880fb04160062149c56d13720d5c38b82f909860ad447189dd13aa238414180030a82318c45888bd116e230440588a505ca1fdc3f8883b013e0cf40dd87d301b20674149819e8adb130c15a86ab11c627741d787be8987130c641452380f606340d181a1007205bc08744c391be26e435584c3127e153c0758c63117a202c3f88c8f041a15b43c444c391be26e4355882d0e0e1c5c1ab88a3114a22dc394854b0e4e227c46088950fee0be44ed89d511c20cfc19e85230c62110c3f0882701da037c261889d0dda1df41008004905b15b411189e48adb17ec12d8c8d048a15b44ec47e186ae1c5c17c88e313ba276c4ea8283113e228c45588c1114a202c3fb88bf116e1fc419e8727191e09943208631041a07f4150844300f620b465387ff13de1f8439d82b104dd2aae095814e8fa715046478c4f099e07f425d80270eef00141098777115a1f4a46fc6ab155624fc1b7854f11c627741d883ad075e27bc04f871100ca237c3944aab8d56238c4ee89d700060dfc5f5807b190a327462c49bd8c021c1a4ddc8c115f1234e2e085bd09fa16523c2c0050b8e1e143ff886c904b0dfc03d8c85054603c407d8cc68fbb019c57847bf85ca027a3dec0ed0eff0594002877f0f7d1e7e2218687104a22bc44043919656227a0c6c37f03420d1414e418b80be0552001c391031606344b0800312ce23541c9c2ed19a1000e001893706de1c8c260856912ce235429983930eb61dac2d785b30b5a25d43888729116622dc45a88a5114220ec6228cd10ad7019465f815708f200cc044439380061304391830707262aac58e83d289e315bc2744393866a244a001c53302fe259c46a896511a60e9c1cd8cd112ea257c050871105f20d5c63188b111821fdc45f8bf5067e1cec6448633056206b429380930f3e22bc3de87dd02ca000c137418d831606341c982e309e20e6c1d38723098215ac56585690a6626ec45888b3116e230445a88a5117e228441d8c610e221cec33b8ac3137a311619a8911125e03ac26485c9125526f63b589bc9587334419a88ce937b2f7456144f1860e13043918aab137a15ac2788cd0937b003c0258007009204440a744f18736344c1d3872309822aac2b58acb0ad20c1c0328cfd162226ec45888b3117a230445a880b117e22843f88b910e2226f417c87071986) (ReplayFast.packedGroup 6 0x21bc2f041138bc221dc439882f118a13643718cf8821b043400481129a5f3344696c1ed05da0f4a695c5431a5312dc26484d91a4f2b3c4224d25905e21da691c225156133f667e87489a43089c18c4d1f93321c5c4da4d1d8f9222da68dc36306a225e268cc1c502ad345e4dc86f510fd30461788c1084f709ec1054d118e722cc43574d0b97fa2ccc3584cfd8cee178267cc5750e7133963938b330d5d33362678a0507c62cf25a9c0e30a9e2d4c64c47c385d60e0c1e94631867e032419e833f0c6205943e18c6c96872d0c2ce4cc792d20e244a64cc392720e244ad4cbd9276041c43e4cb599322cdc65a4cb78936074459f4cb5892a072c59f4c9f95ba1ca25a9cb53116d314645b878f098d2bd651e8c5085d30ba457a4c9d8976132a0d3c1a7035e167a64cc71706ba2c0264bc6830bc1323637385e499071a2c3a44c7985d6063262dca1d167921fe1a8835712f51946328844310fd31665b6816498af243450d8b3c98a724045078b3c98a323d45018b3c988b19ec39d4c01870a0e0c49b4bff83560cfa5fdc94d01ee041c44a4bf98a9619243924bef88fa12042ce4be187b20f542634bbb88fa120c3574aeb81b22baa5c9ca41140e23e459e4b9195ea3342508ca1107a52e1e37f8a8896f7294c00b800d002a224a5b7c56f0e79226e51b889a91df23bc335c65f0cd62da65258017001a005400c48ef950a290c3328017001a23ba5a3c9910cbe2632593c2310bc52c460e685a292c71ae44b1849b18752bfe23e84830d6d2bee249853f0b39117e264845f09952be622c85a28a5312e40b0853d0a3e14a2578c51f0afd2bb61ec83d509952b7e4cb874f12f5147e25c851f09912b560d4873c95a7120c240873895870f641ed89ba957f1c74555c5790e79258e35c86b10926258a50ec6810e7528661158318942b0e2c4fc4a11874a302a506c56f141319f439c4a05897214d42644a0182b215bc29849fd96621ac244dc00d113527e61e983a505b527de272832291cf277447348e9930a23a24fac9a5002e003400a887c93e71c745e849d78e3a33824cfc739162a13624bfc497091e23ca4b1c67b1025205e3c088170809234e00688d29283184c2f8491d8dee2a1a485c1bb038614c2481c38b0cce1cca468c00d11a123ce2b98579167923be00a885691d712ec264474b8eba1d2c4f748e9802e0054006886c91cf005c00a800d10e9239601a888491bf124c59e411d819205945b7811c91ab2cac39d48d3802e00545ac489b802e226a468c017002a2212467c26715a5230626785a307c2123421d48bf8dde1bd44ca41b98372035409a48b586fe01ec14e48b38592190c59e48af84ea085411e820a82eb03d40918175029e0eb4456c065013d229603384ab0181228e17d82fd15a1227602e80c082eb04840ba80d691370054435489987522bea44bc71717f500664818018912b23dc44a48939216224a448c8cf11212216483888490fb237443e487591c621d2436c8d910d921ae47789fc90d323cc435486591fe21a242cc8d110c9215e47d8858909f243c42b484b91aa213a41dc8e510951fde24387f68fff23a43ff43df809e0f7a41ac2c110750ae602682b8881f121c207440b890e102a206c4870819115e4758834880f11fc203440588fe1012203c3d7080d10161eb8404802f005c22b400d801a115a00ac01508ad00665088018912b281400c489394320062448c91d0031221650a801890fb267c00c487593ae0062436c97f003121ae500801890d3283400c48659282006242cca090031215e50e8018909f258c00c484b93e6006241ac9f900311ffe4fb801888a3114400c43df87be0062223c44700310f761ee80188fb71ffc3ed47cf8ffe1f3a3e1c7ff0f851ed63ff87b48f371ffc3cd444390b2110a049c859012520ce42c8856800b22140024799910a1e622e3c89d0b8d12fe44e84be8fab22743ea47b1913a1ec240bc89d102d1e9645787a48f4322bc3d04813915e2f82291c8af0a451eb645787ac8f1b22b43c647d7915a1f5a405c8ad1025080e40582028363202c0d840cf9016033a3f1c80b0fc51f2645287c8903b229440e47ab916a1eaa3cec8b50f391fe645a87f880532194014482f90ca212a410c865104120ae4498890903f224c43a47d19126207a294c8c10a511bb644d86ec8f93226437647ab912e1bb231bc87d0c6d171e43585c68f5321b42e347a590d2171a294c84f0a5112fe41a84be8f4320cc25f4467905e119a221c82b0885080e3e8820283631f240d840cf8f56033a3cec7a9019d024e3d280928f1b1e7404947818f42024a014c78d005100163c0800490771d0c31c86bd0d3508ce1f1823290730d6456a46ad99761ab23cfc4830f3d20961ed8c5080b32e4c5bd404180820162407c627192d118e305846287e3141c1f847f787be2ffa3f8c61b17751f7e0358b46846f011411b411b8086046a11cc045047112fe1ec84be8b8f0f6c2e343e987aa0fa2343c4830d0d160e24085828aff12042bf4581890216021f5c3d507d5015e0208056880f011c2034405808e101224ec47d0939047e021811e823b010c08e47d38c2232620dbc489036d0fee1ee83fa80db012403644b3890a12ca258c485096112d624284b4895f12142574135809604d215cc2b915d9092602682488b2712242c943f987ba)) (q (ReplayFast.packedGroup 6 0x8f41178b4b9696376a722c62900c638b4131820d04421d2c720898d1c670be4719474b932a1d2c54b4e439c8226541a989729c830d5c1ad895a9c7f192c5fe4e3b8de6385a6f2c7670dde265454b8de50e962d2a71cc6f31afa371c37a86290e1e13fc71d8e391c7b0e6c6a54e3b9bda379c09c863d8c7a261a71cc6290dde1c3c27f86f10de635f46e386f514ba2a2471bc98d06ae039c6328a6a9c6b0be41ab8e3381ce15047044bf19bee2fc26aac2450be20c8c0df8d549c6336d412f4d7d9b8e1bd470986290a1635f46f54e2f8d0a1cea186c7110a820c32716c0631c5708a41314e2988da12d2185c54106160c3c39687ed189d34c60e785431a61389e3208dce9c4b15042ba8711116e218446287250b3a1a8c67c4e238c52388a09cc5750271388e2858d7c9c4319dc35a4e1f81c638762a788289c0f215c07b894e827312dc09c813d0276381c62741398a82167c42e885f183e2b3c5fb813919bd386e4f282cd12d5386637889e49c2f1bc452e4e158de2253a709c6f114ed38463788a829c1f1bac7044e0d991e0d5c3544dff8eaa31d23a5c3311bfe1d2c4f68755153d37fe1988ded0de637fc3148df70eba294c7068a91048a2fc65f882609c1b039c106839b1a960be44eb88cb161a0c441a98a89044625ca705c6f113ca1d9c5424e098d520c42703cd2717ed38166e38e038dea377a700cadd0e4937fe4ef875d14c937f615d827c9bf7262c19389aa9bf31aa46474df7809201341304d41848a350259cc7110aea072c2a48371167137d63778df38de22a22555caab187534c6698859e9be32cac5e8430d989e0c343944aa19542245a353c6a70bc537be4f48331132130f661e89969bdb1bbc45f833113d937ae3788de9931a0cc44f24de793c20cc44c44de5809a294c4ca832719a226d26f1c9ad064e26326efcddf1bc31bc44c64ddf864e377637889ac9bb701346688dd98de2290a6e6c38f0631372e6e58dcd1335372e1988dca9baf122c24487488f731ee409f4dd58dbe1b7415f8dd38c721a726e8c2ff063d373e1a48bfc9b9b25ec193891a9b972a844bb4dc98de61bd44c34dc78de224aa6e2c629099b01ac13143d987b20f542664b4b8c52235603482628f6f091c19145eb8bd610323bac7110cfa2ff446a88b08d531fbc5638ae1116e209a31ec33113bd109e4f086a913d90e6630a824519c61bcc37a8b190be20c8c02782c1037e027c05b820d0732048c09580650816098428882931086055a05bc25b016e097a1ccc615048a1bd43788b190be20b04671804f064606fc04f84270e1e1dd43778b4b1a960e6c1cc82e51936096c130802f00d20f7c097840a873304541cc863d0d361d94362826100a21edc4888939066224fa3dbc98d1b8a1edc4954dc5925232d619889e28c7b115431e834701aa05e2213c04f06461394213813304be0984004801305ca08ba5a5c339048a18542f882c119c62c640278323037e027c37886f50de61bbc3828775106a35541df87690ece0f2c1e6869b04c218f403480ad0546371453b8b4b05f2371a5a5c987169624544c08cb51321371e1aa8dc106222b1c45b8c711511371648889491272254c49b895701ce370e32588969b8303ac07089249b7f073c2ba83691b7536f60e78dbb8e2236de2a48b388f6f36e40e580e1027e1edc56e8db69b730dbc1b089ec9b6f0cc44f789ed18df1c446374db5845208641ef85f4884f109c2054113880615d408986e10dce267a6d9ca4f0cca19544684db185760af41054daf86b20cfa069c0d30a6109de32b82769b5b312c3924dab8a7215cc2cf4da9846209626d3c1230645369624a859c9b47048c5b34da1825613e42774d9f81b20c426cec12702a9366e34785f08367055c0d981529b330ab415585e29b2f09146134d959a960ccc4e74d8f83da363a6c9c2ef04b5364634485f09b1f077404f4d8d833e066c23c80869b170db437f89789b13198c1118463054a00dc37e847507f5361e0f483d29b0b323426c4d8380d210d26c0c7130c8e1c9a6bfc76903de0f4a6bec7690e1d35ee42885809af30f942654d778dd217925a0c73d1682167a6bac0db01ca148a4fecce10cfa27f26b9cbc719c135c65e38c889acb1c546458d650e5135be31287670e1d35b60f480ff02a135ae29b87150e5135a62a28be58c921cb2599c7110e4a2ccc5f24b298cfa2ca26b3c0d900a2055a6b2cadd1089211e423859c99fb15bc67e4d638c2a2c626b0c6250e1d357e06c8156897b12f42bd867d0806267a459c6431abd0b2616488b3167a357e38987268cf71a0433d8b3c98cb12dc2a08c649abb1c4459ccb390e5100b6016803904bd356e018803d04bd356630f822304b5355e24a85ff17c917de30a85f69aab1d0c16083ba9aa708c42f34d319a62217a594cce11652179a437c5ff080619fc4374d51818a046a6a7c5ff0806107a684cb3b1a12131a59bc725166e1672423c84709b135363d8811a9a971bc44e44d498a821cb26a3c2e704b5351609784ef06460914206447188e20ffa6a1cce10dc2178246fc6a711be1c6439d4b178646045458b873e9a83103c27f840c9a7f055469ec15701a204d269dc4950b4134d638c8d349a7312dc26c4d378cfa338439f871911e534d638d8b3c9a671b9c2f048df8936237a437c86f0d6d34c656784c890df) (q (ReplayFast.packedGroup 6 0x9f227bc177002611546fe834688170d1c1ce827c814f02a405386b482770e245c8410f983e2b6469984dc805f377c087813b06620cd44f5802f0736273a034c6f7153500be087813b066a377c5438907066227ac2cb81370e3a13dc0178a71081618845998a8f081e28244618acf185a356c03484370dfa145a6adc3350662356c4f54c2d87c20fbc6168a629ab7241c5278cd09a7718841f980631c521742205ca71120e28bc20581130bd72a3c09ec245061900be27b871d021e04ec19a8ddf150e0cc44f5869f0e6a04dc0178a8f1ab619f45048231047a232c46188c9118e2c342b68acf1676207c2f58d9f145e17fc69d85e3027a1b9c37e86f714c6313c54d4d9f949e241c3108cd117ab0bb446a45eb85f208341148223110a25c40978353067e05646cf80d689ef04ec17c810f066a377c5438907066227ac34f8735026e15bc2ba8a71005e2a3c6ad823d0bd608341148223110a25c40978de706a613b420684f713ae298c46580e717a917ae0878ddf02760cd419889eb149e241c668810f02760cd454386fd021e377c2cb813b066a0cc44f58a870aea29c409b87350d3e00bc6ad823d0ade0bb471182630c42241c2f5851b09d1388e483806900ba10346f388849ab72a3c17c8a4f120e356c10c8cd10416275c1768265119609642b680ad17ea0d241ab8353153625c4336c66d0549356e61a8a4f120e22141148cd1043b0bb410e402f949e241c1228b730c1638c461a802f0be222146da869b1ab618e42e84e078df22a6a5f8c22104392cce5278907048a185c668806905da0982212c4f3084a13b209dc10f1bbe264c19b897b02762cca5b9c2450c2e2dca599c9811c0e264c4c68e23131e17f45c4889f15b22cac5f8823116652fc64c288d917e138c610c80b719a1388e4c288d9048a2fc61c98621130a2fc2703c6770cfa263c12286170be1351608480f910d904ee09d8c29930e303e37e898c85bb1be44ca413b821e264c30187071bbe0cdc4bd8597082204dc260851b1152208409d898905ba227c595839b13ae25e209dc6030e0e22a459d889f183e15d45fb813b1a750b764c78245092a104446c8d4505ba1004272c98d061b182c2fa42dd883e01444c6860b1c61043e3788de91bbe0b741868cdd064632a437886ef0de6381c20885970d3e1cd409b83a3150618541cc8ce30bea363c04f82ed18ce102c1cc861507460e6c61a8c0f0d36139422584550e1e159c61483cb021e067a186ce071bc21bc450388f914821bcc3778a5d061a2a22599c5e30dc21cea16ec6f105ba1bbc54442dd8de237a437887111bbe09147038411009a103411e84950de629742a08a830cfa17fc5a18b330ade192c4b582dd027229aa16eca431bce13a442b870b17023342017cb8304820b74711802f04b538de0898a6a826732a40994e33809e102a711c09900da2e0a707c38d0aca1cca3aec75d071a34ba703c137084e2b9a702c2ed00ba098a6efcddf196f32dc1938335136532de4c9832f12ed0c362a08711092a19f42ff8ce116662d0c46188c9118e190c3248acf15ba2cec40f882b061a32dc35b86e71b3223ca089c5ff0cfa044a5e3cbc713ad380e11f85f09883004c62046c5848a17cc362825a9bef0da46db4ded96de13ca6f5c7110e75379e09784f2892f125c0e985a29bcb125c2d04aa18dea2a826f1c57517a21b8c26c4dcb838613ca4fbcd63048a013c4fb840a9543372c550891a9bab1bc437a84e11bd224aa6a0c7110e71138668b84270dea1bc42708de31b8d145636b86dd08da02f425844e18c4a0bbc6fb876719761c3c27084fb081633446b18de5095a375419144e18de618941778df70ece1c3c28a84e11a8213946f2c2ef1bee32ec1d18cd1064209842fa80b90dbe374c36e4d418646350427944e18de21bbc31282ef1bee1d9c65d870f09c613841d183231ac60e946688dd50b2602e425280bd08aa098c1e9869d0dae0a5c33a4ddb929e041c7034dd789ba20bc37646378cf209ac31b4d178dea371c3788de9131a0c9c1d389ac996b31ec347840b09c21d22654c04b009a0c8a646c25b016e0bd2633c25b005e09825c0c2e500ba2d2e110826289ff323426e4457996a262a213c6ef1c0a115c6e386f50c5228ec198842709fe2d2c31ec3a713c513fe61e8e231501109e6e384570dea18a4213870f0de231d43aa8de8884f115c63a84ff1b8e28ec1988e050de61bd4213875513da2e046f3442789fe165c6e38a3b0662381437986f50c52375c1d383b107720edc31e88e3084e379c6a5809f01ce12dc65484ab0dbe19046f68d170a821c5c6234b8186620e9c1d8863d1a96345c0738c669697142c3a9870e88af115c38888bf1b8e0c9c5c08b4a9afb1bbc53f4b4b88ae1c445a54b819b8e115c388871d1a960e6c6f644579b8e115c7014b4b8dde26d251dc6f51bc1018e03183f30869115e37a8dc708ae37aa3a5ce0f1051115e71c8d7d1b8e1bd431486ef0ece38f471d83cd1bee39143a581391bb62d2c10a8b8117e20c8c51d812f08ad2e0611182151c761bcc2cb87350c52093471b84ff17022e540978cd109da025c1e783cb04a6164c06b852b021a01ec0d04b4b8c522d2a6edc74b1c82376a3a5c7670c521bbc6f2874b04b5376e31486ef0ece39146ed8e33041a2d2e5a5825a9bb718a44c28bf10de2) (ReplayFast.packedGroup 6 0x27723c9c61b0f26291c32082ef19761d9c3ac8a4f14ae347c4c2836d17fa22dc5928ab49a3f186c1138d92956b121c242825b1832089c2e6843500d62ad44c24ce3889a113c4774cbd86662d5265dc61b05de32ea646c1ef0b7930664de8a2096ab1bfc4c24ab5866a248a481c333130922d6035833712451efe38089848f27184467147338cc6290a361c6f71485138e54184e314ed1a8e10c861f191919a61bb8d2d1715194666e83ad013d18be00189de8aaf0d8c61044e191861cea15bc2b70d3511b60738930841303b406f82091aa10a665958cf68523004414882b5053206ec3df4345953233dc54b429984ea0dfc1a3429184ea00441bf8215116a0d1c6d881bb013d09de4f189e913b227bc08989e684e7140c2888e3284e327bc3a989e283232a7453e87571529062607384c881b7036c475410b8e3615cc39c86a30b3900ae015810b0dea26ca015c02b03d2245c65b802b03d213820c3c2710539042e01581e919e2199a041c6dd08da1b5a015c08300560bac0c888dd134a2e2c03d81a1156a05cc334865713e9020e0c8810b033e05640158999120626d4041897706ae0be468f82eb05061a7c46e89a5134626746b683d3136e1dac4d5833f09861fe445888c30e4e155c39d84650a6e18bc328410b832200ac48189b5010625dc17583bf11ba0f4c3b389b3031a269c07f8cf0810700ac175819111ba2694041810b030e35b45aa81bb04e6027c0c4873305760a72085c08302b2042a041c02b03220bac46e89a50342067c019808300f603dc399887d04ee27d46d88c190a61042e0c8802b120626d468f899911ba26946b687c3136e2d543b589ab04e6036408589a70a82340441488b10dd61e4a139c8dd134a068c0cf8c5d010602040dd829104360a6404f887d058205c431f89f4805700ac4d288dd1b1501f6133834080571cd40158191197a068c056807d033e09cc17983d316aa05cc0b7834513ea21f410286c70d8618fa6c4c541192532f601582f311ba269465e89b51ada0f4c4db876b0ece26cc6c489ab12ba25dc1b68e0e997b00ac1798cbc9c5305cc0d04e238a82133a015c8dd134a388c4d288dd1ada26dc015895d05de0f4c3b0876b0ece26d44d589b306b6383e4d6861b0dfe25dc67880f101f603fc43e89a704320814610825b00d605040a689a9047e1034277402b8322068c0cf802b08f611bc0dd88dd134a302c04f82c10db2186c4d6402b8322068c0438e0f134a237404f8c0b0322068c0158035057a0962707c1910376067a6fec26915a1362e4db8d6d8eb237f2456cd21135906460c886679b1225da2b1c22510f9155e6318d0103bb362c4cc419183ba199c70783bf11ba26943b389b30006269c2ab819106ae0db44cc895d05d6195c13c82a300f62e2a0c8c5631c1e0efc3b389b30006269c3ac89b70e221dac4d581dd032214cc39488b1165623744d28cf117a226a427c8d6d02ae06fc45645639c1e0efc3b389b30006269c2ab85630eb226dc388876b135607740c8853301320b8471487291162130c5958cf1073a2f444cc89a905f213e419f8d6d02ae0564092805f033621f4043821504ed38a604c88dd134a0d5c711cb8b1331077618381e9122e07743b38cb683bb383c0f781e9122e0c1c39181dd089611542b386f3196d077670788dd134a363c0ee8c0b03de26ac0f48917038a14cc1df8557134e000c07389b31c4619046d6885f0b46123431282c10db936b65678add1b59388e70783bf0aae269c00189b303de23744d28d8f03ba302c0f68e2305821b6c36b86230961388e46e89a51b1e0774605846b05821b6a707c9b50dde26cc37d89770ec233c40f486669bfb0ea46c786669bbf1d6433341918322362637f89ac8ccf0bbc1e9419185de25dc0c889a70dfa26b20c8c191077e36243334d8b874226da6c4c191197b1d841e945578ac6155c4fa4bdb8e2e323c571872a8e6703dc10d887c8ccf26d400189b30ece0f4a139c1ed00ee068a0c3c187136a0d24005800902fe26641ad835712ba25dc1158cbd0631061e1a4818704e6199c5ed840b8df625da139c349030e1d8400488dd134a1ccc707855913ea1bec4bb8bdb05d6020415182a504e600e46c7819b037605f20c3c761001623744d28d8908161ccc0c38d8b07a5061e0f681868817199432a89f502e6102a6dac65513e9362e1cf8c0a9b131d8433382eb120602047078559054609e44fa411f88a61ecc08f49f793ee1c3a686c54f161d3336330865316f51d96287876491bf11f446f4175801e05d2168c2e71b110b2616882c898b72b4c62d43d987b23332119c3d5046525fe240897e8cf7120c33d472189023432294c7210a5123ce24088f29a7708a469d4cc3801e334225ec71b0979315e52a8c5698a729246294b8599522e12602c501180931ee3058db4988300446204c7186ba31c2600c35b1b152fc61728bf080c718840314bb38c4238b2550c137154127063068c7a85d30e24174466b9802330a32cc6590cd5240e3b0890291a7270446948d1949e23423fbc04f0fed103e027840e881b013c20649cf9a96273a0c3c1871765356e13c83469a6712542ff8418985b100c51947658c4a1d943874b918c3e1c3a599c09700ca04d40aa4517896e153c62344e790b61602271ce37145109f627384e30865081e1ce8347040e))))) (q (q (q (ReplayFast.packedGroup 6 0x91474e8d9709ca365c382851300d6185c74f8ba49d4303ec4364e9f848a0c8c0918c7b131913962838e3309c91a5e60f8b2b17a21b8c34b83228ef70c8c7408ca90ca2050c3bd4e9d866638c26f2c1cd1bc93a6e2ba8d38902f11fc40b4e998086011c5d188f09d2f164c2794e95866621b25decbbd132a0d9c4ad4bcb979625e41a6895a994f329c4364e938392167a748cd1b10fe2652747cba50c2e3a3638085129ceb03cc080888484571bec54d80fd06920d9c1a8831912e2273c1158e749d1715d44f98b1517ed395e2ba89f3119220bc5fb8a5c9c63091472b8e3109f2141c719830d150d3a2612286110be91eee3c787ba9c6309146138e5714c629f472b8a71096e2a742ba82451c622c5a743c7111a193a165398a651cee255a741ca6b129e39de2ba8e769a1312dc46188c9159e20bc6844e81828a39ca73fc0f101f6224a73ec0f101f621a273dc0f101f621aa73cc99314c639de25b8e6a9ceb241c1488a37110a079c03d816f033539ce0f38a4684a704bc06b82531bcd2ffe10b8225110918c65ff86308267004c0994e718dee2a42737c12b09f23684206806b16ce054c0818b9710c939b620e80a500ad39ae0758d309cd3123420c4e6786ee273a732c6f914c5398e0f88afc9cc309141c982609cbf017c0ab4e5d80ca2bf272dc0d9029d39660f881e1013d395e1398d629573184455c4e558cc2194c4684e538c222a3a728c12502a5393e1148219110939363058501081201ac3048b9f086e08fc09287329c9719bc32d88d09c93140c3874e4782a2055c0948065013d39160f3809e9c83079c71ec14f1c7303ec07888849c6f2d545594bd397e20b945e988849c6319dc68747dd83ce1f72716c5410dfa298a52bcca914ad2ec611e8bb09c1f08a403b803e9c0f1034617405b80b6055a6d8c0671b613766033809e9b63079c0ab480d880a202c4064d8f80be062c0a98293007209625bfcc27185e09042068a3f16fd362e22583ff18fd203e30a86290819013e12286151ac631cc3e9804f1c663374407809e9adb2b746804d2f81e221d2696cc511a01343e2fc87f70be132f634a85f890ff0c1c65e887f06c626e265eccbd13d932366468cd186c20d2c49e4ccf8736272a661ca7306ae271265ec34b13a1329e1a58b58991b26e41aa893e98231bdc4f24247848a091a605ca850c0628a25f5c6fd150d091e3088d9a8267091c0994b8b8a4621442c14669971627e2138c2710ed21d545404445888a19a2328c4450ca12f5e2228cce8277111409d4291888a0a421c9c44507251d76222875c978b11146614bc3888a34ba5c5c44517852e162228d8e93f311144fc4b55888a3042508c445142128562228a14801b11140064015888a00520bac44502e90b6e22282da962311146874017888a005a57ec44519a10a4e222829294af11146534a53888a2f5a527c4451789291e2228b84948711146054a3f888a2bf251bc44517d527762228b8a9133111444c409f888a027a4d2ca9106c6279a4c2c97506da2a7a0bec19b034614b40be43f5977a27b41b68960845b19bc11683f50ba1259e6dc895706c624fa4a3cc7b1845248e1cd89ce8f7f02e405f82608ef702c40d1473387e60f72362c04f1729116e2cf845b0b411b0e1b18e0689170f8c2634489880634ca243c49b1621121625b844d81d61322222c4450d86294a222ca470912228456e889f0986121451b86c5089a277422287170e66122c49187290e4e03fc0f4853314861904325896705c6088c1c4829f033e09940ac8340888b121c52b844d088a2772399cdd9149e290c37f83351309122e2428a3706ae1efa244c8a115ba122451f848714ae11344ee894718e21112244c485146e121c52b844d13ba1d6c24489230a0a1cca244c48714ae11344ee83a7134a37641978a4e890b121c52b844d13ba111424288b7164a291a242cc99128e12146318b54890b121c52b844d13ba121424485330a8228fc3ad8c8c890f121c2458a43197a1dea685c7891a0134163c48c98948f37645278a470e0d338e171818c98b7190c62d4cbd8d8a37645278cbb8e221ff63fe8b88948f1b14243848b0bf617f45234ab58cfa342a469cba71189113655a844c889f100c26c444d930a0ccc6ec8a4e888b113c22684450742234a60cc64b0e4d292e2ba8bf687cf0f9c4794a2181fa3172362c6c51485240e1e18b408d8b1bc424584850d8a292c48186d914422d564c28ab58dfe290a523c5ef148d288652782ef1569240e525861b148522d610f83188f2713e4274473383ea3412397c36317f91b16525873314961e4c6718a4f19762d544ee890314961e4c6718a4f19762d54362872f14a51b164ee86c70d9e293c4b38641089a113c222872306ce19d436288a115ba2ff43938a570e2e234c1d8832d13491b1611389dd149e22d45108227090e1c1c300832d0d8922d645a826296ab259c22784450ec219d45aa875914ae1d8452986c70d9e1904243848506da2ff445b8b25066a248c60c806b086a173465e4c1998320ca45238245134932f619a8923090e098c0358c1906521b1652386c5134932ee5258cbd13ba32ec5214cbd99c6293c65e8a4299c7338c3778a5299c7113c22287230de219d23c9ca4b19c6113c222867516aa259c22784450cea1e4c3788a4e8f27294c3c98ab58666) (ReplayFast.packedGroup 6 0x240e38886968fbb2e1c388854112063082361c6ff14d518c607e8e72891706c47468443853213e4280840d055631242218a5f14462524300870713f623b451a8d350a921bec5324443888625440e7854316821c4437d8a908887110c46488c516762c943838601165d110e37d873f0906322450b89091462255c30085431a6a1c1a155c0fd1b9506c614c82ab036215bc2ba89e10256140420684f283630aac4f5829913ce06c408a812b0246049c0a389e10886277c2838cc913b1110e4f088e313d613045fb8513183e227c3838b890bf627a44f28b5517622ecc43a41b1855627ac4bd829913ce06c449f844313c2122c4ef850713b2151e30084031d9a1c1c44f8539983e1364371873c891727844f5854301d612dc69484c9106e2b3c59588a11d9111961068310888713e422189de83630aac47189eb0532279c23289df09f2141c0d889e113b238f44dc4465855627ac4bd829913ce130422189e10a26116e0358465113e2cac22d44658e0e2e242fd89e913ca2ec42328241177d1196471844d10ea03c473c445b80d6238c4f9873f180632244dc867713d227b41d68627089a0ebc5aa809f0fba2df4255865f0db1110e14c89e70a0227643008707113e22845958acf0885113602f80fb1cf1110e14c8501081a1cf46f6871d1372110c49f85430899110e65483ad075e027c5cb88a5160634ba155c29909163ae44c98a8f14c62d6c27c8a2f1d56100c2ba82ab022a137c58988c51d5a322454d415b880615d426f8b13118a056a155ca6309f23aac2ba8299151e2d6c5178403120e284c5268e6515361b0c3888dbd12aa33dc46588c3119215b456e882f17fa340426f8c8b09b2119437581b10c62273a0d8c0ff114a28da0c0c361039e15d4201871d13e60be45a088cb1192231c2a38539101215b44178b3b103e0f1419f84df09b237940ae80c90dce046c3d787b31026114c34182ab0bd1056e0e785750226100c26f884d183e21746d58de50b3e116c586880906c21cf45f9873f078a1c643428443167a30cc3f381b102b60b540c08311041e08445684eb989163b3c75c4cc98c02100c3838cc909bd3ae624582991d863ae2766c60111a53ae676283331d993ade75b83331d713b3e2838ebe9b0b100c3008d849d9b26044c48de3880618044698707113e307c6f14ec389f23afe19989869d7326044bc89891c7b1804472c8d313e5229603281e7029d122e14c88a511ca264c5098905151e2a6c1b187110a8230846808a71169222c445b88bb025610345178b2b0f1e2cec24b8c891bda122c47948e585323b1445288e50a0201ac75c8e8f0aea38f408a804b0246049c5fb8cc91d7d3ae67478ec106662654740c369184138f60358e3d01e239ce739814e9c7b01ac71e4e79829e39160ed8e449c7b2e5c7408e95029d23962608299081a144c0958c4911c92c0e07d8dca91cb2294472889f16563224199899491cb1c1c3008b02914b0a6475c8e3d022a012c0918127028a39e45478b490aea2fdc58988c513e6273c45283ad013d22964528c0315292296035862716aa229410288e504c539e675c8e3d0096048c09382990a020454762814500d63afc73c85751d1d39e644f8b2b183e39e404f8bf7075a3ad44e24ebf8e0e2e242fd8333131a26445d88b55176621b273cc89f183e2cac5fb8e7914de19f439f4e7980d6189c5aa88a5040a098c01a88689c7b3ae403584c11d7e2d242ba8e7912aa0c8c740823d1c793afe14c850100d60c8c11e8ebf1d1e3b142ba84b71d86053c06c8d311d813b0e2ba84b71d960714761859e9d9721744308c1f16562c9426c8ec98e7e17643834ebf9d02053c0788e9581f63a5275cc4c105323ae475f80d90a2604ac2068ec9081a3b1458186010e0e227c4508b2b159e37b426485430dee253a6f6c6e31bd93afe14c8eb90982144c095840d1d7e3b264c9895518923b1a479c73b1c5e1a0c4794ec78a86073c5a086e31cd53afe260851302560c8c11e8299081a094c75c8e9500be053c0e28ec51d7e2c0a762c333131d3afe300870711522cec75f8ec38a863b0619989389d7f31242cf4eb98982144c0958eb91d7b03c407d8323047a3aee74a88849d731304289840d1b953ade4c78333151d3ad638e873c9d67272c432805f0e3a053c0e28b409b9704ac65483231d020af40a780651b96027a6dbc1cf1b6d2de620181cf0a862de474d44e18b861a0c3d584e09b7b0d8c6de4eb1952226946104eaf86c21bbc4aa4ead8df2144a755ca710a12296269ac8a91676125c44f8b2b0b3e167439e873f0392123c3428d349d531ecc08d4ea783b6066a752c40312853a3e19989889bb301246ec4cf3801e05bc679809e9c6319944744d23991a25e249bc361126d05f60be81bb03350a667188705053232a4122832319ba04ac09181471c6e343c160869b1d1e085c6914e8f848a0c8c0a3812b1d1d37de1608d0e986f03cc08088748d2f073c6fb44858a861212272c9e10aea091434b42999c6213944f189ef048a365c4f0829913721c745e888c9118a20bc59287070bf63a8c28389df186e3a6a14cc4e513de38c46cb8245064632a466e86510246051c71b89e90532185c05b8c7b13c93a8e719830d13c90a664f089e30e0a276428986030df21c1c4f68299113d3a7e199898a9d3b227c38344e59c62)) (q (ReplayFast.packedGroup 6 0x291a653ce8f14e129960958413185e2e5c07d83de8d8b01ac64b862117622e5436280fb081e06cc5324c97824603c40a946c5882630bc07d80f10d8931265178a631aba273a60ec1131075304e61789e096f325444a98113128527fe255843893f704ac20984ef0f6e25fe079890f82020f7a115c90f14e215d4531822b12aa073c2a1859f10ba2cac37d8cf71535243e09584130f6e39d2115c0fd0456104c53848f78dee2632478c97913e62622423c16b1d4d1a8e1a78d2288630fbc30c8430882704ac15ac15302a202d4523429992ce31ba0c0c6d9091a168a0b3cad91aa5056e14c815b150227bc549818114ea1a8c63489ef0a2228cc201850914ce0c6c09b816712b2104c15a8147108e2a2c0918bb1109e0c8460e48478c3e2a2a0b3c4b7039e0d8407585431cd613242b88577106e21043c78c1f0f8e22dc5d181830192046c37787af153e2db46318166856b2e5c48788a51ce6017c15a884e8d47056c351877b98d6265a385c7890e511a8e0ad853593de0ccc54e4413828603ec0788b97109d0aae10a825905b20b9404f41b1824e01ac5aa8c9083032a4c540812b0a0613e42808a9d14ce103451986010e0e22a459d8181055625646248b2c83032a74199899682b706c437a81b102b60a6453c89e308262e5c2818a690a12296c4c5818101b228dc4a683610a6906060d8850902b6296c14c8a7913c6104c2818a69030225341b080eb0a6b3a1c6be44138a0629a42888a270806142452d88f711ea280c08a8123024e051c5d188491626207c41588c5082614d41618b5514f617fc33e85e10d6e1b842e18499092238bc3908a088a6b08141318895045229da209c61f14ed06060ad88f7114a060415ac323048237920c0cb9702b6225402f8e7282b706c437a81b10a121444281829902b6050c5cb818112f6279c4f089d913be15d413b840308ba24fa0c0c5090a0606044c78a5f14da12dc2ba8e6b12a203ec07888648303142428885030e0a06042ba827716f2304c73c89491b7a329a13bc57501b239ec07d80f11076100c69486ef0a8239fa0c0c0d90a12144428187051d56262447889ff144a39f4609894b194e150c0e787111b7a340441488b1116e22ec3738ad916561e3c59d8e2f099e168c4bf84170826325a0adc1b10a22140c14c81810096048c093814702b6278413b862516aa08141318875045227920adc1810362142428182990a6a399408a85090a22140c3828b7918260ad473c8a23146a23b44fd815b12910ad60a381270246140c15a85030a123a0229ac1b10a12140c14c8535131e297c53686ef1d6114d60c08147024e048c02581b10a12144429a86a31446044c530862516aa0814131886b04522972351c12700961c1408a857517ee2c4c46289f3139e0eb404f80a1109a202425b81470a220c845e88c030e7e1c6438d86850e1609841618b5505ca26441a28a2d12de0e04201835f0ef60f1429981c9108e123c6294535828e049c09185030e160ad6025832104c20ad45aa809f05ca29ac3518c1d10d106060d881811c3111760758d2a830306c42848503053214d473b8e651cee0c8c00785090a22140c3828b7918263a0c0c0814f038a11720c0c241063604dc032809f1cf20ebc5118a3511da27ec4a481811a953a0e28185110a1239dc5bc800f1296073c741814f08bb291c14980a108b93a0e1918241001e019404f81bb01ad2de64c48981130e24e42ba8b7888bb14242818705182611741318e818c3e36aa6ddc11314c1117628485110a061c14106845d0aea39e44a48dbb194d39e66108ca78dde3a12609ceaf12cd117675588f113fe28944a58ca71d8e03ac2a1845d099e13241f186eb0dc60c4460988f288bb20dc420878f16562c343e38861062206142d186e508ba23ca73bc3230482003c4528de5813e372e0b480d68a6b06c45cb85090a0614d46f2805f1b9539964c78a5f14da39dc4a84e3d869e0d2c49c4dcb829e14d40d88b970a12140c65482931b963796436886910d639dc42c4dcb9b961c2c1314dcb8a12140c1148dab931a3a0c52e4ca793120d844a5453583622e5c28485030532322c6a5871d194e36ac4c788fd1416291452f8a6d10ca0be425b8e8b0aea27cc00d8eb31196230c29f85350ada1eac19f833d0c6a08040648acc9b5706c46458d4b172e142428885031ce6017c434886b107635764f98403119220bc74d4d3b82260062271c4e31509329e6538bcb1a6b001c02f844d05b20884664c24104b1322e45283ad075e32a404f4bf382022e5c44a4b2f8e3a1cea0d8c1b1165e2efe37f8a76965f06c4581c9e31d3e29f2532c3f31c1e34ec5aa8bb2946f03ec51b47d98a461f6411b4539965614e251bc0f11129110e10b822510e906c622181b10fbb1bfc4f244438362110c08a812b0246050c74685070c621b0c2ba8a370fba252418c81cf169a0d246dd4a378aea2fdc58988c51912285e37d8b868c631bec36186310fba0c6437f837d1cae270a3eec217044a21aa318c57517ee2c4c4628c89170d122e59d88a8888706c414c844309162d6c5a4822b12aa1bec7408a9a84571bec1158c211535122e2068e8d09f20aac5cb8a6312aa39d40e7854304a62ffc18c83490df613cc54d856f1ab9110e0d8848b088618c42ba86c28c6301ac28386310d861bec3ee8a651292) (q (ReplayFast.packedGroup 6 0x2c9459d85630e0e168c18c85fb091a036426783e1082e31f44d04347936626d419989770a8203f418c821f0ac625741b38c2113520d1c1e148ad915a299458a8b19954a0cb458bc6ff150d29962a1899b136a26cc0e7853506660da4280897718de268445b88bb0f1e2c9459d87070b46105c4d68b65044e036418c48ad915a299458ac9eb06522c0e3ee897a94cb22b4532832d12a9299655280fd0632089c50cc32d150d27ee1998884915b266c4d9893b066625dc07e88ac88171bbc205495f85860b3413186271529250e5ff83131ca1240e2bc8e928817240c20586fb12f5102e4818943065a102a403c2cd1872201c1e249438df6264a487c0df1939240e2058325065227aa205c6ef081523ae11488ea8817013c205804f13660ccc4cd4563842e158a475c21910f9238e2ba8da4868f15bc660417982f20d1a46fc97306a2257a3d6c3f30ba11b8e33e86e28ef71cfc39e871b0cf51b1606f88ea8d87040400c4179837605e2318c1011431155e0b78d5b00290f0e3888c891682230c1e18c9e85ab02ac04988df0fce0b5210dc21b178110de02c803d086d14d64da8dbf1351138e01b83fc89b71bdc4f6443181f634ba115c71117f219ea077c12b1b42104c5cb8e64809f013c63a80ee8363036467f40ef809e06c43bd40c5896e18042018707113e228460f8acf09ba136426484c7035e03140128d5101de1eb43d741b1809e14d20adc33313dd013e02787010dea08ac4f1804f02b6277c0d889fb13c215d425b8e7313c906c611589eb13c6056c4f381b100d627642068de3182508ae027815b045601240328701086227ec1228cdd1bee027a218c22b00ca013c0ad84db01e6048c21844db82b608ac035840d185e013c37f8a7700d6019402f80490d86136c5478c49110a08f432844db8aea136c52f85471445136e26d8865047a2e5c32881151d16272a26dc4b70aea3b2c2a38b2d1076138c4a18b97022a18c2115c04f02b6139438081b10456185c58c8ba5042e08941ef422b89ca39dc53b824513f638cc58c85fb064604542728e770e0208ac53584db1d3906c60d8815b009e13946548557081e348c3628a77081e13945358d7d0aea2a1c52e8a85155212dc33e8b89162e227c11886e395b22cac2f186e114111b1669186270532016411282628aaf04ac2098c2f172e243a271c0d901fa34c44a141b1881a056c02784e5185e06c453e8a7914b6289c534860108061c1c44f8c1f174604545f981528363056c2068c2f1952013c0d886ff09c506c627281b10532098c1028225044e215a272c0f30246054a14ccb5505e2049c5238d9c8363186c541861b150e29ac6f18a28809f0a6437889e502b60a6402786f1036229da13bc6f314b5013e6548e6b009d06c60d88de1053106c614c86f302b60a6413b806b081a30bc0d886f11b5509de14c86f304ed137e01d805884ef0a640ad86f1036236ac378812b185e0554407840d148e13b404b80bb017a164c1318c7f089200f41ff41b1853206c402f806500d61bcc0ad8a65053232a413b8115024e027c1d68d4b0de2395c5354277972e09dc218ca4702a109de0788e7d04ee21920d8c2990de6056c5328299195210c426f8629036231ca26fc15b053232a45328431024e045437884df013e079c0ab8a6b09ca297c2ab8df489cb09dc11e845b09c5137e1d68d4b14d615d44f98e8b1192297c4178d5c88b718946de4431992e103c0a98b9701f639f443283dd18aa09da14cc29916050fbe37b8a768533056c60884df13d6238c4bd89ed07de091473584e511623a8c03586e3053224fa1f7c9ed0e2225ec0ad89e707de24fc4b38c6f0a9222c445d8b2b1676116c20789e10aea3084504859d0a8e277c4f4848d13b210c44f2445b825630bc206806b02aa0714651859e87df279c388897b11c6056c532840f13c215d422d8547022a048c09389d900d61b144ef83ef1a562aa44f4870707222822362c575096e30845fb8845159e321a26fcc1102b6137c4c98a9b06c61b145388a9b0aae23c65f58a628d8b04ac532895518de22c45958ca31911137e608815b0d8a32a473588f11206346c08a8e8f0aea136c44f8707066617ec4ca871117a2232441784df08022c62481ce8f0aea329408a8333130e26545fb8b1519111b166088db70d8a23c67478575066624e448189948d8b30446db815b19522ef468d81270d8a0194035809f075a3ada362cd1b024e048c07f840f02ae079c04f83ad1d6e1b146958aa90e0e227c595833311e1346e07f8151114a291a5dece8f0aea0ccc4c78987132a151c61089811a362ef403583ad0522325c73c8e95024e36c404f4e79972e325c74a81529b6f056c0958a651b6d39965b3810307bd36de1998939132a0da43888ca31b6d30467328c108dc7325c73b89e488b715d42a3845b13b1122e2cf848b0e0d136e2ba8c1f1656136c3718bd09cef09143058c7b174939ce1228b230cee2c5a735c245025630bc61a8b971b1e0f7a732c6f7150e1bdc199898c94cb104c0788a649a5701ac3138b5507e234aa6f2c06b07df0fbc31084369b7b2d541304733920e2a1c310843717621cca6beca830c4210dc5d883f310c935765fb84df0806288a4ffc62713fd354e08188849a5708145ca4b1f963e1c1a691c06b0c422ec421c843707e62e540918155017a) (ReplayFast.packedGroup 6 0x307c5958be117461cec2bd857d0d06175425e89bb07820bf45f6811b0a961e1a00ec1d7151e2a1c5098905149a0a644c983630786230427e8ca701522a5430d8403096e1c442cb876f0eea1cbc39489550c82152c29d81eb05921f342e883e11116206c41b8419014a1074265849d003a1c6c02b488b8532230418d8c1f165614e45d1873b0afa04543418b97029e204c02f87af1d76030c08d47cd96f2086475d8123029e0934191476f85320f0c46084fd194e100c25b8711120a284c45888b70986307c5958539103a1e3c5d18e2f0e7615ec2be8683097a0294263854b0e4112f608a899306c629344828a1306360f941f1881318661ebc4518d5102362d740648955067e0b2464589ce8153100c25b87110786165c05443c1916222dc4dd878f19410b260a18ebc83af104420688c107861bc437782c903ae2a22164c50f185d075e708871105320f0c46086f10eca165c4c688f9140e29045358a8506c612dc20180a98cfa17fc1e084bd1782031c4cf86490f9a200444588b10afa1dd416483c50d6e02a40eb45eb81e23a8214cc8c107861cd41df82990bd625fc5ff870514560914654832319ba048c68782c1147e027c0328e371cee1a6c22a85950df61dbc514850d197128ae1e1897f1456103c286806b09ca35f25ffc97f18260914654832319ba048c68782c1013e1bd45178bff0c2e02da609c6f5151d30463788a8e91a7143451f815102ae049c6ec45eb8dfe27f420883c312fe38cc2f587111506091468785f50cee17ec469873a8bd710441e1897f1c66304c37885ea976f153c628877496bb0da4686497f89fa04ac2098b5d172e25fa14cc299142d2d7627e8c2e8e6f1cdc2f049fd8df62a2214cc6f511820f0c4fe8c1105321bfc38885d3078631243ba8a290a1a01ac2728a8516ba103c0958413172e2edc08088589893174c45888b716562c94644856f0e0e17ec5548a29094e14340358439198a103a5aec62716b90a664838a2f152a1434035862709ca2ffc14c826298231bfc2e98411081a1c4418388c106360f0c60986010e0e227c45588a11152307c595880915ba2084644873b1c5e1dd42b7868318223a644a781eb01fa29ac25b840309ba031408a854b029e014420e841f07aa1c8458082cb01520d9c1e24c138dea2a1a608c4fd09d527f63888ce111862b743ba89fd0dfe2c064a7896b0817087c20549fd86ce38fa3bac36916010f063888775078227f25f9c3d707b617825f0c4b7089d23066e389310666230448a4bc18e2233843ba88c30c92190c56e8813177b14ec3944baf8dde24c25bcc229168326341998a86962b1bc442b4aab9b2a25e2551c403174634942f349f78dfe253a4afc37b0a690f0e2b98735077e0f0c53e804f066e24a21e1c735077e0d1c2b983c2820f041c4ab4943806e0fea2b9c735077e15cc1a386f51285047e021811e9287013c48a802f1baa2642481c6630dbd23ce33b8bae8ae70d1c027857311e60cdc58b48f3809e230637f892a915b186c54348318dfe2a12083c107112515ce2b989148ee333745aa82588ae70cdc4c94347809e0d1c2b989e28e371e6c418457392360c1c19a802f1bde37544f544bf897e26ea2b1c4bb13750d1e1a38331009e371a2acc61513ed14fe25c84bb02c9125e2ac8e28892714fc24985a2868f013c1998331126102ae38d85730e79013e055804f153a0d1c634440b81fa3732027c0ab13de013c19689b687b303cc080884e868f02ac4f7804f18ed02ae05589e3009e26ac1968a7d068e0f0e37a898a86fb153c4a643478156013c4d5832513c5031e33e8ad91656350a055c0ab0e02013c063899b015625ec19486f313d5031e0558701018d0b566b688c2818f02ac379804f018e013c1ec41f987b2031e551897681772de44a540ab809e02ac4d389df065a298c6e480ab13be013c19289a6815702ac70c80ab147622b4055c3470816013c3b880ab162a266a055c3d906922aac610837d015602ec063832d14e1031e1a485411a0222c45958c890ae61c4439d806b11762cec48188b70f1e2f8456988bd1012031c0e783c50b460cb455282ad120a250c4af82d4818f01ac1a485411a0222f440480c7065a2a944a1897112aa257c07e8d19078902ee03585411a0222ec59d88b7164a1e3c61088dd136626a44bb8707078617ec2b78cc10ac6098c12f82b3092e24ec0e788c101b2055c0d980bb03f1125e07e8db10366027a1bec34915563084055850116920cb44d440ab955615041a48d0111762cec48188b70f1e2f8438888b116562b4c45e88091682322439d857301560a0c06381cf078a168c19682ad120a0b52063c32d154a0e3c4aa40ab8692150468088b116561c4439d8677191222dc3c78be111762cec45e8809154a031c0e7832d078a168c4828a2f12e20b0c05582cd091a123c54a88f31ca61b72063c3490a8234044588b2b191215cc45d8b3b12061c4456988b70f1e130c1968905145e25c44aa849706fa273c17f8bf5067e099c13580c696830f643334aab9536299619689b487b30ccc19289b2868f0d1c70c8a6514760d1a063c3d91556031c62c4a65868e22b6192804f1bb90d1e205804f115a0d1c58a88ad16320d1a29ac6ff12d50d1e4cd89b513661c442a0833312ee0d1c49d81cf06d21a5c29a8c6f0ade22dc45d8cc10f1e)))) (q (q (ReplayFast.packedGroup 6 0x240a645c009006604d43d7436786ce27b44b0835b1371321e3948c7d8e2e272263bc2270c36098a639cd03171131b60f98e59009d316620186010bc91dde33086de83fb07f43bb4765816e1d9412d49f18432096a1ebc3d707aa27c46998a0a926f316449b895a98b30d941af8938979f0f8402ec05d044200fa5c3c76f170e265245fcc59117e2f3a634cc69123b1bbc48e4c699be62a6a62cc8bf132530362558c0c98930f842fd8434884b13cc212840c91df0bdc17c89988cb319644778655150916060d785808c33198430c86d4987b126c2d14c13897213225f6c54303052f065e083bf17da30f41988bed026e0cdc68b899297ff392c4b84bed866e2f8a5f2c47f1a7228e25f1c6f5162d2f7e5aa8ce696e7152c5ef432b866e0cac5b989b297bf193c3964bdb8a962f925dec71517792f0619b8816976f1bfc5c94bad95a61c4452848df860609a45fa436791be0d9c5ef494388ea250a5d2c29110c92e6e37b801c91e71c4445e88cb17fa23cc39d401d803a2972598c62716612dfe0628a5c966301ac5d648d58522273a323c64f0c8e31b2451c53b097220a240bc8d51662228c40b4b798b8617825b9c3bf15412d7608481a296631bcc46a83310dea234a57fc0f51aa525fe0f18d9c91ab25fc37e88d4947f2a944d948d591aa2a1a515c12b194a103201ec03d07b900160028ea892ff235400e8a6291ab1bcc46a49418cca36d202dc10300b523560628e1691a703144c348c18a1e013a451c0c511461c0453148a3860e03146e4488b8e02249241ec6011451188e3118e06902f0cc44c9411f8356032408f47bb8a861eea397c12f17c51c6e71c871a8c8b0d9c39746378c8a18da3d1c6170f451a8e1df86a28a6f14dc6b2477199521dc2397c3690e5d1f361bf8cf28e3f001c6c746378e3e18da270c37f09c11136003844c8557004415547b780ba383a3d1c5010f45125e1ab8bda87030e0424b4047808e205a351c17f0d45086e1bd821a8aaf0dfc2ab47af83e234522f5c0fd0bd51e1e1c188b48efb197c66644e388ea138a3bac5fb155220f4605476f8df623da098c06504b1012e0258131013d1d9616c809e8e6f04545d1472f877e0d4474888df081624f238dc1a30102221211cc66f0cb623a2083c95701ee041a0ffc1ff047113860b784e1033d194626486e70bc514e65698b3115fd13862aa85610aad12f60308cd8893b189c5aa83c30482096a096c12d1b950f0e3138b5511aa027a0fcc23d04b5031600e80c5066e0cc44c986ff003a031419b8a86818b007437a83311bc1007600e80c503f21bfc15b43c18252055215bca1913590a6638e87fc818b007437a86f1131a02a619289ac803b0f0c39a84c111820a6400e833311b202a412280c507822602062c2450666236415b80c5025630d43db8d8f10d90316208833301890b260328156856f104419983c309fa0316719813d131902a614c801d066623041e180a91302143403580c5025605540f98a46818b0f0c286833311b2103c691898c815300741998299131e1c1446084110c021034383889f11422b7406280a9185e329a054cc1f0786100c0548ba3022a2e5c4c682b712721dd40eb42b783d617ac0a840c5803a0ccc14c898d018a075e37b8994818b0a6400e87050786230427e8ca70a8e15ec3008707113e100c05488a115ba0ccc4c1897d06361dd449c80c503d60b242a5888a803b23041e1873509820efc00e82451952075c15b8a2f0783143430b806b16e60c8c5d282610246049c63d8b5507822e6c34d88d3013e112c01684a919dd0f061228d0e856f13041df87350786075c1228411064604ac719813d150d075e65482450a1e1d943788d971ac60e6430a8e3303d62ee4035894102ae355413082b7005a194405f8d8a803b23041e184c1003a075c517806b078614341e0812b0246103c39943c1920e0c8c0aa8241147d075e3788ca903ae103c51486f10a1e18a40358c55086e01646e2825f00760acc46941d78a1e04ac5bf401d83ae007417ec069150d02a63708ad90e6e14e200ec1d7142624145268a8f0532264c1b183c311821044206801d185e329c0548a950e222a1c30d8403096e0bf41e0883711621dd4397872912aa19042a5853b03d612742e883e11942132c48780d901da20940a881151bad12760f5849c8783100c25b8711120e264c1e18c1f16562e8c39d81150baa0c8c5cb89bb04820c2451f8b5d031605441e0895485fb075c547829907862304208840d003a30bc6538403096e1c4425e8bb712aa07ac17e881b106e10746b384ca85fb12dc14c899306c61c444608c1f05fa2e8c2a5811519aa20a225ec1d7142624145268a8f0532264c1b183c311821044206801d185e329c0548a950e222a1c30d840307c20f8c17e88b10eea1cbc4aa864103d6174424ecb7904321f341e0c0f11d750bf65268a13120e0a64460831b0786307c595853917461cec2bd857d022a1a0c1918b97102609043d78a3f0236062c0618eba803b075c5478a8714262414526829913260d8c1e188c109fa329c0548a950c36100c25b87110636007417e883711621dd4397872912aa19042a5853b03d60b243e685d107c2132c650890f01da138441288130f92375c3d788c50efa354217ec2990786230427e8ca7080612dc4c983630e222934509831b0986) (ReplayFast.packedGroup 6 0x263c47f8d3115220c3c47986e506120be468688fd13962544546876b08890c3e584898f1a5e279c0868a790cf6143c547850514be23fc0fa8d311522338c19489af061e2a0c47e8a8d0ed6291458e8cae91fb2c244c78d2f13ce043453c867b0a1e2a3c2828a5f11fe07d46988a9119c625b419489af09fa29b4286864b0d4a1c1c4508acf15ba2bdc67f88fd12a123ce4798b09131e34bc4f3810d14f219ec2878a8f0a0a297c47f81f51a622a44671896d065226bc18880eb12a2282c4508add15062914546864b19fe23f647e8a930eb62f0a522c10d14f219ec69789e703ea23fc177861b199d282e0868a790cf6143c5478b09131e0ca44d7850d1a5e279c0fa88ff0e0e17ec3528a83151a0bbc66748f39a622a440868a790cf6143c5478b09131e0ca44d7850d1a5e279c47f8abb161a228438385fb0d4a2a3417783a715262bf425688f292c7043453c867b1a5e279c0fa8ba50b32068a496c1f3181123f61bb83891a56272a3bdc71718311cfe160869c8d030db471f467b925a2c244c783351a6516860358e63180d166647f8d4284a72c244c788ff06920dbc1ab836d04a625422b9c5411739126e0328a56821b0434699446187120b8c5c7443183d201ac280815684a7272c4b68c8513b904360868a8283a30fac0128027062104360868430836f141c6f2410d83a22544260810d0e0a165c584898f11fe0cd41998329125a279c4d78e5d036e07a447f814f02ae049c2898bd70c422ab20e8c253151a2c244c7810d11fe150c19980eb13ce0cd4194892d135e06dc5368cdf159e228438385fb0d4a01ac5c18bb11cb2053c093812317ae2ecc43241b791fe04ac3d78b97074639645e2814f00be2192086c253151a2c244c78d671c222a3c6be81d10bf6340c55486a504460b8c0db84cd021906de7088a8f04a607446be8aa91ace297c584898f1a060efc06c88ff0dee2a4467181b71942272a0dbcb09131e0d5c0db41d183a22a4c584898f1c222a3c199846113cd124e6c589ca88c32c244c783a71ac507466b38e11151e1c1c68c81d11b4a297c1298a8d11522cec24980d911422b3c502889f1656282c47e85411b5a316c59f41d19612263c7088a8f066a38445478b09131e1c1c45081d10b322b746be892d08c225445d289cb18c63692230cd6714be384454780d90e0e228456781d10b32133c6258d19140a229c415889f165635f40e685970ae60a0c1298a8d148a282c47e873b0d0219ec55b846112c5074668c8d6714be384454780d904a62a3438388a1159e28144548b3b113e2cac6be8a0b11fa2bec24d85a103a224b439f81cd12a11cfe5d28eb51395168633d873e8937094c5468e11151e359c52f870711522cec57d8d19113e2cac50588fd0b42126c3bd4d199ace2c244c78a5f1c222a3c38388a91676227c5958d7d157e15e44e58d1912a22e946aa4d198a8634626bece11151e35f44e58d971b1d36966988a909afb359c52f8e11151e2c2406c898f1afa25b26cbcb091b16263a6c7cb091a06263a6c5c329073626ba6bec353150606dc7384c078a02301a0dbcb09131e094c5468329135e0ccc4f38335125a23fc2a086a90e2e31943858a6d0bf61a94280812b00d62b5c0aa83a3036e13b2588cb1107a535b6584898f06ae0db41b789cb12da25445d2c0f101f62e92451c7151145359e37e8a829acb0f4c17989dc9ac70ca44d74d5d871a361a608cb090652263a606c4ab0132189c36e8dd31819094e69789e71612263c47f8a8305de186c60889af0de22a3c1298335125a07a4667ce5d155b27c41318229155a2192129cd2f13ce2a0c60889af199e2a0c584898f0de22a3c1298d55866a24b2129cd2f13ce2a0c60889af11fe397469789e71506186c60889af0dee2a4417789511612263c63888bd161a2b5c20688ff0b2e0ce428a8759152622c459589f10e2e098c106822917a2323c4328a6d01b2094a56bc9f11612263c47f806b1766098c5c18865041a39640918e5b191d145630d82ef0a2a01ac3f88b83072e39641e945158c360bbc28a83970cc6335c481822308d22b5c2584c119612263c1948c109aa7017c71549f1847a27c26a1c07b13b934be6978d339c222a3a698c6f7150534be5848ec49a571c5c4b68c1986b6306262dc7110936316a692c0d915ed346e3798a8e9a33071c2cf4caf87260f4a58dc78f16352d760798cae96131bfc5414131847a04c452b49a58246229452b44e1867e2c2439340f995220d241b6836f06ae26944b68951139607bc2ae829116ba219407c84e096bb02045ae4d038666279a67fcbfd06b6333a218c6fd14bd0fa601283e886ff21fc1fa829108620dfc14881a3033e02040b7887496e701ac30b825e8f5b38644f540ef80d613e407744759b022dcc5de8c3287ff18843d641bd8a5e06f201bc03708ea0ffa679c2f90e3a26ea677c12509dd339e2a48ccc99b30f4c0f889dc919f1c7419f8bf502ba057c467463b83e20f4a28ac3d31cb20b0428a420b8c76082a66ac6251772375258dc86116350d1e1a389ee8c47140c387860d0c4533363258cc586e21cb2413cacf15ba209a65cc4ab0db909fe13f820a994f0cfc0d6873c9947057c5684b798cf22de2650c39d1709327e40b8bc112690ac619e82b10e75327622484550ce9325e2a4870a855708f415549038c36)) (q (ReplayFast.packedGroup 6 0x22ac450857b0afa130c60f8b0d15ba2ff432387b5021e2e8c6a8811b019603241cd8311138e0a1c1a1410f8af60db4300870711422b746c08bfd0c9e30cc40886470f6a1e6c454882111562c342be889f0806043c08d800107d639b2087cc1f0806043c26e86850dd607443904bd787de0db451e8a0311ea04540918127025629a45eb8a771822289c30084030a8e1c1c2bd889f115622844548c1f021e2c3456e882109ba2e8c341868517fa1bac3278c330e4220440e8c1d1014930463108c0d93ce27c45d9889497af04ac5eb8c098c262c725ebce33027a29da31ece1314fa2f7c4d583330c7929fe53f8bd6980b135c2074bdf86522f5e7098a7c938302544e04bc58dfa296a5e1c35715892e963788a7c973f10246774b9b8c0e1d2239fc8df0e7d2e56547815481df03bc1298da094232b5c5084b8f80ca293a53fc33512510fbe1f78a7e970b028404f4b73848a03e25aac44d169f049c04f4b2386aa0c4258eca4f00ce24b2588c243013d2c261b78c6e89ff307c56c84fe95fb2b5455681e105b509d61768cbe82f3004c13a829102f1001e0038c7895f7001c65745a1800e168256bc0071cc52b560038b108cd3001c3344ab9800e359228ac0070a292ade0038c6c9567001c6504ab1800e391201ec00700792ab60038cd89553001c6714765800e1d92549c00717bd0f0e00383c2893b001c24e4a91800e348a22dc00708b525b6003896c951f001c72c4a8d800e391a496c007125904ee003813a8727001c1c9475d800e1d7244cc00711312a0e0038bc294f3001c5c249f9800e27e2536c00716a928460038a10942b001c50a42db800e0b6a1eec00707b91146003845094bf001c5ca4a53800e2ac2223c007088d0636003818c949f001c57e4293800e0a4a522c00714a5290e0038a4e9417001c52149dd800e277230bc0070c2d027e003809e93cf001c5eb4907865226c2467c6f115291cfe1ac88ce8057266c49d802b1361167e2bc8ad50b3d043637c810c8dab30bc09584fd1d2d1a9631384ab1b050c3e2018601018d01262a780eb06de003c18887ef158e2b8445b801198961caa007c6e50dd6311a003c011000e003c18780490c3e215a024c6d50d4a0122187c30f120d174e2e9873e9397174c60640f996e603e2123c24701f127066cd80f8884b174c21243d78ba60f5a4d7ce0301f104f609e80f88177174c05d498f9d1203e24bfce7701f104ce09980f892db393407c4963964603e24a8cab901f1251e65e80f88f471e8c07c492d9cc203e247fcca501f123f668780f891f7251c07c45598ab203e2479cc9b01f1237660280f8861b0c3407c48d998f603e244cccb501f10e661cc80f885a30b4407c4865989a03e2423cd9101f117de2fb80f8907f270407c47d38fa603e234eccab01f1118e23180f88d33308c07c46098c1203e234acb9f01f1090e12180f88bdb17b407c423f847e03e2204c40901f11a4634880f88d1f1a6407c46898d2a03e2315c68901f1091612280f88c2f174c44c46118c2203e2305c60b01f1185630a80f88c27185c07c460f8c2603e2306c60f01f10ae62e982b88493174c12445f98bf203e22f9c5f301f117c62f880f88beb17d407c45ef8bde03e2303c68f01f1103e2e9840e881b174c34e42f58ba618aa129c5d30819026e55980f8812b181c07c404d8c1a03e2024c011001e001c43a825301360254026804904c2097c17a821f064a236236ac04d00920c3c483826105c6097c00880070de21bd411746a5861e241c1298011000e003c37a88d90d4a0c9443a46a5861e241c312804d00922d3a33dc6530da91666177883e892714ec609444588de12ca187c2530652236437f88fa861331c442c425399522372086cbc1173503e669880f914be346c1848a8d0cf6043453c8d2f13ce0c3c1298444861f043453c80f914be15441848a8d1612263c1298d631a5e279c0868a790cf61dac47f83a7074a39bc57e859512590c2607c8a5f152219ec584898f061e0c2419489af0926036407a810310ca08f469789e70cf62c244c788ff07362bf44e580650fc209644b6820d1b85124e0868a791a5e279c33d81f51612263c19489af04a623fc72e8156861f34bc4f388ff012e304457e89ae81f32a4469789e71612263c7088a8f092634bc584898f151e000c129810d14f219ec4f380f9061e111660a84ad1a5e279c584898f11fe2bf46b1430f9612263c6b1867b1a5e279c0868a7903ea2c244c788ff031a25b45468717183222f458688b7164a1c1c2fd86a515ae1dd207ccb09131e34bc547800304a6043453c867b13ce07d4187896d088a2a3407c848d079a1702222cd2f05de279a07cc2c30e2e2c244c780f904a6043453c867b1a5e279c47f864b18861a945eb806b12fe358a187cb09131e043453c867b1a5e279c0fa88ff19c50c2669789e711fe2f5a07ccd2f13ce19ec0868a791612263c47f834906122a4407c8d6d06da0dbc1ab8a5f12da25444e584450b322a3c42382db1afd0c260868a791a5e279c3b1830e84a7094c1844445869234bc584898f00060db41b7835712da25444b189ca84a734bc4f3867b021a29e418787630b5a2a446b68252861f19ec69789e70692043453c81f51612263c47f83d317ae0b8c1cf896d06a6272a184c67b021a29e42828a5f09fa29b469789e71612) (q (ReplayFast.packedGroup 6 0x2e2444f81670645026e04d876d8dfe260a128c6dd04a217ca3b5c4ad148516de2dd80bd0b6d1da6112810106311d8e25386de8ebf08fc205475b8a1a07d42e0473f86b21cfa003c3bf000d138638b84e085631c7415847578e3a329a3a9c3bf1551011602287d88e9b025c54942778c4e09da30cc501173d09d60f88274893f127c30c46458e4619122fac099156d178630d8cd6809f1d8402745978b2e1dca2dfc5970ed9144e2cb85128a37165c28d45678b2e159a258c597096112d62cb84b4895f165c25745938b2e164a2b4c5970ad102762df809c8b7316e404e45bd8b7a02722ddc5bb013916de2db809c8b83170404e41f383e602720fbc1f70139077e0ef809c83c7078c04e41e583ca02722c2c585013915562aa809c8aa7154c04e45b38b6602722a8c551013907d60fa809c89eb13d404e44fd89fa0272286c50d013916be2d7809c8b6316c404e45ab8b560272251c4a3013912b6256809c8b6b16d404e44a989520272253c4a7013916a62d4809c8b4f169c04e458d8b1a02722c7c58f013916262c4809c8b0f161c04e458b8b160272250c4a10139156e2ad809c8ac3158404e455f8abe02722d6c757013915762ae809c83d707ac04e45a58b4a02722a2c76b013914e62d6809c8a0b141404e450f8a1e027228ac75f0139142e3b4809c89f71d6c04e448f89f602720f7c1ef013911f63a9809c88c31d8c04e4457812e2772027c74d0ebe013a1bcc3790ec20742123c2d3149a091c098809b143e184c1698a4d163a0ca44d1440b881217d2123c3351241061e06c8d288137026c1a38a508137102c4ed8187013a115c49081f5046e28d404d82d3149a091c554864b12c9115e16983351499091e1698a4d0136180c123440b85a60ccc526409b94920b4c5268131066a0ca419989211346276c1c9809a830f0b4c52681310b2e061c39a804f08162924177833512420ca404d89a28817180c383889f16560d1c5d6418794aa061c11b8a34848f2ea45dd41879482061c1698a4d0262102c4308b2519f60ca452482471345102e2a08bee84e7142c04e404d809a1d4441f82730e1d04c652081310de22932169c6f1148108de37e8a40830f1bdc52841318666276c0988a5506520e9c4d14131830e2904370823715a62314592833506520ccc49089a313b604c45c48a4882632b4c4618add0ec2186c177876b14a2354c4f8809d0ffe0e6c1d289bf026231c44a24237830e29042e286e1060e0cd419483331242268c4ed834714a22eb446188c715ba207c11b8a490c360bbc6a989f114221ffc1a487270c821b7c1cd83a5149e12b40988514846f02440458481090611fc23e85fd1a2214e42f3864b046e0b4c3eb87e4868f1bdc520418794820d1c52485fd030e2b641f7c89f17110d1e241847f0c360cd419483331242268c4ed82ef074e295437b8bad118e207c0c385e90c0208c44118a1e84ef0bbc411418788fe120c2f0404f809e061c64f8346831f123c2a285a2830f013c0bec3350666246a09dc37515f9032e02688990e1d027606583ef0e4609dc4a6809d125205f47098a7d066a0cbc19b898b1356278c10f838f18ba063c1718a8304b6061c23086c7027505f604e89290196102c53e86f502fa0b8c22b440b813a24a413b8335065e0cdc4c589ab13c608f40c7417d813a24a413b894d01960a0c1f786f51baa345c4c58dfb08ae29ec5408245198e0e6c4e38a4f06ae275c03d88c315ba29e204ec0cb04ee2534205898b013a2f7c4d5409d84ee2534065817d009e027409883b714ae01941558895089a1ed61908bf082fb09dc4a680cb013a04c41418cc703d20e6c0be8a4f112a08f43f04131824603c445289a5013e0e8c027409d8f6a09dc4a680cb013a049c2268131112a28dc4d288f48263085409888f5874a013a3dac277129a032c205898b05ca0b8c4f1804f064a295c4d5436985ca0b6404f427794ee2e9413b87b506d2032c53b8ad7077e0fbc37f898b15522f121b4c27707de1ed406589e3009e0ccc1b4898b043e295c172806504c61c042fd8a5b0e0e153c450870b104e1c5c06c89c706f60c6204dcb8f01351ed64d58e1314fa0ca447a4277925209dc4d587b51bf509de494817f14fe29f42138dd51a2e0e645138a7b150209dc1f787110cfa17fc06586f508ae0b8c4c580e106de153c70f882714ee1b9c4388b271ab129fe494833511e929e606583ef17fa29dc3208cda94d3088c14f418f81962fec3c34187871229e40c7818682fb002407d808102f928f615f82489407189c266496998560a82008cadd159e0dc42a7801091eb2efc4c547b58dea0cbc53e479b842e08fc3088d928e4308fc07c40cb94ee032c37f898a8c7b1c5c5c68c18859307c4164457b9bbe0df60f88a42850f0dcc55641d185de2ab2087c7af149d032e53b8bdf135629fc31e804f074a25a47098a7d17be29fc31e80cb0c4226ac0278c0d12d22f7c53f8e1314fa18f406589ab1502013c5eb83ef0e220db4009806b074616845b3809f14d2296c3d784b701b228dc1be8828819726ac540804f17ae23fc1d28a2713562a0402783ef0e220db4129860101960e6c6d089c714b61c1c38582f90a9614ec44f88a109862cac56e8ca70562360457a83a31709032e513860113560fbc388813706da28f450188f514d2100c3838547113e) (ReplayFast.packedGroup 6 0x2aa43698a2314c20c3c5334aa9938e03c438887fd00311b4e57b86d312b2031c4a949c594de29d44eb89c48da72bdc7524309879a0c221a2c10315250c2618488fd068a1c1452783a700ca16fc131857b8dee0bd2184c345079623f43828ad705de15ec3b08a4f0736019412c8263047a0c842fd861b0da6053c65f87070066228456e8a930e061194510830911252a4e1298da115250d161a282ef14050d161e685070b4201ac47e8705077e04dc2668259149e0e9c1cd83210bf61884118823d0f5e16fc37d8707113e22845958acf14d62adc5548c0313e605fc1a24ab795be299c4e38ab3890a2562554c5750dc629844a9848513212a4e07a8a8390d220ec6f1884e95032bfc5314a7b94f62a5a53fc54f104d29ee54f8a31061e29ca184c30916b123f65c788fc925b263454489c912d6218c44b48fd848a309c1d3892d0c2a17ec4bf839b11fa19dc5438707113e2cac5458b2f139123f612288fc947b263454489c912d6218c5e14469841a036401c831110d910ce5c78258809704f44bf843311fe38cc03282c100950ff626a84690dfa0ff249ec1f303c6027a3e6c40f12fd17c62a78952859712a42e042c585960b1424043b581e229141d983b503ce1f322edc2310bf619dc2ed85f0919303f41e9819f0376282a44cc4ad13b9222e22484a10b7a070c2ca485d93ee24e242dc50d1741023e380808e8edf1bdc37c801c8bbb0b84308824304b51366194897887d308fc22843799656307c2ba86e709b21b842ee8cf8868b24644dc89cd127a0bbc3b08d5c863b0ca43b741b7863a0ca40db8711068a0de44ca43458e222d320dbc31d09ae0fa4207832f06520cb45e887fd118a3b345928707068a103c4458adb0bf606dc406c70114b906de0358227036e098c42d89de868b261c48a8981036e263218ec80d07d20cbc19685750e6a0c6c18e8707113e307c5958be119ee300c1a289ed126628c42ebc2ef0c4e09dc0358459840a0af4124431d8652116425b83e90aea2f4446188c9105e2fdc74d831d0bae1eaa406c6fb06f30fa41978329065a24544bd880d113e2cac4f98c0312f20de44c8480d86361c1c5c485fb0c0226445a3898105de09dc3b086d700d6081451e43e986520fa4197891511322e1c25b85750e2232242a08df11192342441b885d105e2604263859d1d3601ac3098cf487d30ca41f484598e222e1a1f4c899065a0ca4197857517a237c4464883710ba20bc74d83e90df611621f4c4b71a1220341f444598a82150c53d895687d31324263859d08b20fa244cca7f0e02226253fc329185129f6035850702ad29ee4998a89132a27b407e83851a4129e613582670f0129de230892894b715144944a558ee62152528c26104c6090c1068a8f1abe0c42526c2710a1e1c3a3bcc7790f2929262a28b50948312841fd41e583ee079404f86910486258a51cc0b3015a10d251bc601192d0ace1598248946b15143e14a278a86331250fc627094e10ea502cc07025617d452349e38bea027a4edc54f099d24d63088245108d1196079810f8246043a003c61b153e15040038335065224d44db8d5313e2213c0918464930b048c07888a5025a027a232c39b149e274c3d7806505f2036413186a908c9001e54f898506de0d5c00389591566274a4e3c0fb01e2213a4e0c48f09d125fe47f812312fd26fe093814e9357226475f448b8c02122a4d1c7110e0e1c2c64b889f0a6612b45958b6f0b79262e2c38b9a93070bc44e546ad8c4e0bbc356496586b62b124a6c5bb08d60272245c56f0b16073c24546b3963e3162139c62904e61c3a236c4990d6507660ec846c928b0eac52189e703ee0f4a494ca4f03ee2bea490c15f02c21e9a47ac3ab13cd237610f82450c22351a44cc6ff14b9225622484550ce11ce60f281f7013d0e461c8873890b70bbc530483f894e10e241cc4ad013920b62568a4e904b12b436d4669871219a23b1c6270ec5204e36f87430db1204653686dc8fff0dd456a81f713b91f8604f868d0dad1f7e29785928cf718ac33d47d9815a0962241c8110905156e2ad855113e91f5e33b85ee8e7f0be41aa80eb06221fa43f78b2b15c212146708a6e8117022c39f4475811611d2323c08b0c8d1e9e0458acc823f022c08f478d8116341a3c1c08b1a6d1e060458b3c8ef3022c3bc477381161e0a3b6c08b1025182604587a688a7022c229459b811630ea049c08b01251496045878c8907022c619448181161e0223fc08b104908ce04582328083022c020446d811620e2220c46d14c510fe1d286d4887b04f41228c351c6510ce1228962868f010c0d58004868712a421942d389fa13a2123c2ed17aa2bbc1314237844e2d7a098c08b039a071c2cd809b0f4e1e0442d85830a4a2814293834301d203746fe409b8cfe0b1c35b40918a8220b4383408f8dfe0072045c09b0262260c220843f087a0244047808b176d059e09489e6813729040b3809b143d059e0b389211782091c4ed416782ce0b4c4d14167868e120c51c847f090208dc51a8d39162623145d68a55048a270452481671812276a169c2d3149a0ca43b644838c12186411f87a307e61ffa123c2470ed9059e11b8a3517822484220808b012210f421f808f05a629345c9848102ce2f9460f8333113e260c5c482450fbd059e1698a4d090611fc09588dd0bfa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ee1d18a8f171e055405d8a710866141453184b7021e0e8c5478b8f029e0e9c54e8905142603641068a4f073602844e78a87044e088c10c899312e2390417c835312aa0c443f487ef09862b846bc808a8327293c176810f07462a3c5c7814f0072296c2a2882d197e0a540c98ad2886702ec1d18a8f171e053c20884d10a2502ee5c785090a1e043c1d18a8f074e0e6c4e78b97041a053c06c803901761d9c50886f10dea38ec3778349045e19a454581311296262453985431bf104c66108a8881770e9c47e80bb14b236ec53340bb8736273c5cb8c7511fa10440878039084602ec2a180d90e3a04c420185751a51108e4e38e7d01e234ea05dc0bb12b104c60878039041a23f44348a7508ca1cfc4c4410f821e04c42da8a8315ae2e3c0aa810f026209bc211814f01b210cc11e8231074e23f41cd8a4f0a0613f44e78a9d15022a5472089d70cfa17fc4aa88c3118e150c567881f0ca109be5a48ae5145d04c62118433046223f4098826f0a5216841848a2c8a5304c447e8423021e10cc1188a6f061317f4386426f826223f4211810f086608c4300826f0e1a29ba137c8fd0c0204c42118ad715062e3c0a780d902aa10cc11e823106122bec1a480ef09fa14a40488ab304dd14a63868a6084df104412986010e0e1c3444f88a104de254a098c8fd0846043c56b8a83171e053c06c8155086608f41848afb06920e9c53a8c6b121a286c4cb8a99138e25642d080ef073613f42fe8a3314ce274c24a8b890122150c17c889f114222a44538a9f09862b3c59d882b142a16742d1813112e9108e5c783a705de098c30d8a8b11fa0e9c1848ad715f610cc11e8a83171e05540a782ef1406098c2fd861b0c4a2a1c1a283a706122b5c57d8433047a2a0c5c78155029e043c1778a4f04c617ec30d8625150e0d2427e882d1cfa32fc4a580331116268c044838b14e50d1612980d906920d142898a5d01221c1c559889f1142253c137cb2b159e150c0eccded0991043e56b8a83171e05541848afb074e043c28783c704c614a413781d9115a2a52137cc5f15310766137852915ae10cc5418b8f029e043c123839b047a108c4e68a2d03b211943614423971e0c2456b8afb078e098c30d826f15aa253a137c52906122b5c57d843315062e3c0a7810f149e08f4120844d032603c413a882d0031076656b8b8f0a520c2457d83c704c60764211894e83b31c7447e843304622a0c56b8b8f06122bec0a7810f078e098c2fd8879174e23143e287fb01b214a452780a106920efc09b8ac50dd20f6c2e285c315aa2fd419f816102ba0ac4480859b0a4a314c5b187cb0a9a07641374ad5971e0c2456b8afb074e2a0c0a7810f078e098c2fd8a4f09ae0d24416861b134632fc5448033142a2b4e044888b88f2222a566c9910c362632562c4b718b221c456787ab15ee0be4472c8f7132921e62948b8f06122b5c57d8a8302aa043c28283c704c6298430d8a5c8a532e3c1848ad715f623f41d3843315060554087850f0a0a0f1c13185fb046214a4531870d14cd14a65c7830915ae2bec47e83a708662a0c0a78155021e091c28783c704c617ec1cd8a4f01b208f41188349096e14a45098905153a28bc73a8e41139e19f4201899312aa1c742f382f910f221c4586856d159e1eac188833f0996117c2e285c3004e2482294cad71506043c1238b8f06122bec47e83a70866053c1e382630bf6293c050839b01b208f4118870d1466271c4e9852912b1139e20184c3183e2b6427f844f18b2179c0d786e10cfe0cfc304816109cd14a620184b70e0e0f3444f88a1183e2b64567844f16f2179c294845f035e19fc62b470d8cfa1ff438386e11641091e035850d02a9043e47e830915ae2bec1d38247021e2f34527839b078e272c5ea8a99152a27342fd88e4821f091c26b8a8306122b5c57d810f0e1a293c1e3806502aa098c289862515091c365418ad70de2144c386410f821e10ca541c32108670c2456b8afb078e10ca087c6f315ae0e9c47e823d068a043c02f8321029d043e541810f11092a0e26b83a711fa043c5414345868a2bfa123c3a7061223f412386f1179a2a2c0898a2895670e3473f46e3983a213a123cad7074e23f45598433046208f4527832100ca091c3d786e302a92ace1848ad7078e2bea371c3d90a0e0d121ecc5fd0e0e227c4508acf0dc60f644e38a671566265a371c5750dc5091e47e83a7153a044c5178137048e2ade3108a8694f731d454e45b594e21bc453543cd8806180427f8e9c86130c241e68241151e16d4386cb8f02a916d619083cc8af72a3c1648b4f02a10f361e6843286f3151454a43098af601ac18483cd04b10c26184857b16b62d24288850d00d62b5c11e83790246049c44289e717662a1a1bcc23d096e23f41d3814f153a39d471c899312aa121441b837919e6248a2bdc30911fa094c2da8a4f074e0e6c1e68065139e0964131823d06421c3472087af153a255406c8e7515fe2a0438e85431326144c1aa857b153629fc41489c5918637b22bdc7610af51b4e37e82f48b6b0c2447e850f09fa13ec2a28461145e29c454e8a951536100c38885ff11fa293c1e68b2900ca36a2184cad711fa0c2427e84fb0a8a143428284610b6a0f34527839b00ca32fc12c8263047a0c842fd814f01b200cc383889f11422cac53d8acf138a) (ReplayFast.packedGroup 6 0x2c342344019800e075c6d3801883af2b5c00383a513ce095426080bb0e0a043c00582150432085c0c98277074e144c4168545149e32fc44580891aba1c0a0c9c10f04320a6200ccad7000e0e944f382610176095426088fd0e0a043c00c8a4f045200d42178513007b12b417a401990d2001c1d289e704c217ec05d825511fa1c1c44f8c1f1656006408a8ba3080620ec3108856803321a447e83a70736213c5ac89f313ae064c00c40078642001a01ac0351139001e1208a8f047a08c405d825509821c1408788fd0866055406c8039149e0e9c0eb8afb049e001c07889c7007a0f7c5298451088e0c2421f8b690b6a1a942894007949e02841cd83a7021e092c11880bb041a23f41898223000e0c240ec876108c2254c4e6835507cd076647e80bb0462043c12583a707360c4c0038309041a076454b8d130e220fc43fe85f083b3043c12583a707360c4c003820d0b6a0764689854107e10766087831304460c1c1208a8f049608f405d820d11fa25cc4ab89d106d6051c2a1845d0fd21fbc2d08b2b15c2094c0ec400787360e9c05d810f041a23f425785b50ec2001a189c30704822a3c087824b047a08c405d820d11fa0efc117818d15121d8425788fd01761d84553870d086d093e087824f062e2632127c23d0bd60e6c1d382310176043c47e82270446265c4bc893912b61c741ac87fd132216d43b083d9132a262451b85a11301075e1cd83a7149e09045478155021e10cc125823d01761c1447e834907960c4c12789970bd625e449c871d0ffa26442da89cb1302180451b81d70689093e1e58241151e05542198255021e11941278223142a2a22127c433021e0c4c12a823d04822a3c0aa846515660e6c01c824b049e2df437b8396895f2a644ac89d309a22e221f3c3e7061227321f3c2f90e3a0c443fe87e90fde2404507895312de130c5958ae101162fd4158873d16ca09ac1f34465821e0c4c1a4839b074e00e406c8241151e08f405d820d11fa1c8c3a98397138e2aa41f885410b690f664cb84c118420f644ca876113211176106876108ba001c54f8753045d11762a183f114e615d4242845d106e21045678b2b161a228418887070dca176467c43f18e221d2a12ac25517062a3c29483f1095e21ac06184650246261c2198155074e0364078894914ce23b447e80bb021e0834527839b0142270c17c81470e3a0d543f48abb0ffa130c59588a114c20cfc0b0815d0b6a27cc39d82b10e0e175425f84808b6b13f40c944af84aa043c01c8433024e279c64843f18a5202ec08788fd01de0fc42578229007210cc08a812713ce09841188a6b079a28a2294c393040912be294850507e212bc47e80ef10d216d41778019074e1b8a2dac3f10a5214141308231095e23f40778869107602ec1e6811508660e9c549452987e212bc47e80ef17062a3c05d84231b3a04544f3820504c220ec434823107990fc647e80ef081e12bc5c18a8f0a0e0fc46ce8a5f13ce081212ac2550c4e188414cc3a7017623f41cd8298886f02ec087820d1322273421b895289a32af40a3429995162a1414c89c884ab043c127825501761c1447e84d10a5216d43288229007200d417a8433074e04ac5338a591bc607d4527882d197d1946087886b043229722dac0bb11fa048c61a83a714b20e6c53389c31bc61c740c987fd14c114a625785b50a521944361c3a7109d19460878219074e2a2a294c5b5095e23f41298da109a2043c2948869043229aa294c735095e23f41298da1017619440fa85050a52367407f86c308a2165436a801907df0c3c1f746d583ea151441c8a4e8d8707d4087825501761c1447e821504320bd42a28a4f095a19a62b585c08ca302ec6f188fc8b6b134408780390a52043c11483a7151623f405d810f0452094c6d08de314d514a60fa850502ad13460878a23095e134441d8229145113460878219145112be09180f5086510de3f5814688470e8c5ca40bb884610dc05d8ae688b720dc2424437821e23f403585a10c521bcc3788511081e10da211c10f08460a52219c3a3151e053a211c0bb145e1684538806b021e08342328da30246264c53183a3151e091c0a780d901e225542428841161a248c0a3c2f9164502ee087820d11fa104412980bb01de04ac1cd83a3171e2e5c4e78a8f02aa053c28184fd01b200e4509890514c639d471c8885132625541d38a4f1bce0e9417c83550a862a7405086d50ade0c4438e851d0fd21fbc2618b2b15c20cfc3a084cf02ba1a0c34283e30f0102ee08780bb0246051c14ace4f150d051e05d8295028e049c0918411021e23f428783a7084610cc114821900321b8c43444338176049c14a8147084623f41d3850f022629aa211c32108b5044e545811315090a565c78ad7149e043c0ab80390176049c4f38123082223f414a8423110a10cc102442389a20a5408781570072036410688fd0de20e9c1cd84af01fa1d742118215125912be05d812713ce043c01c8123082214a410f8217088e12ba294c10f007202ec09186f3022112be2578089197d0a560ab8d6f021e00e405d8123052913460ab80bb024e279c091839b064209842688a5b0a8a18942568bd30b82065c2b544d1821e00e406c80bb0246104410688fd0866142c37986f10dea04443778669125910ce442821905e90a564428219150d)) (q (ReplayFast.packedGroup 6 0x8c446b897d003a04dc18d814910da006c081814f02a602bc28385091302264c20181d7079a2e9c40283c502ea05740af8347023617143d987b118b21e64162887700ae256c4108bcf083905d65d387fb0d66052e37486e1067d0526191823d020e295c1aa81cf00ca02841d88979003a091411888d7026e0c6c06180f501ae368c0a98159130214244c981d7079a05242bb811b0f66114c5d388050ff60f14154833b0dca0d020a4c9931b4626040a4886115e60b720a4cb1310e63612083c3230482001c1ec81070067265c40b8323048a08f4120886d0066017c08183af13c6053a083c0f501ae06ec04f83bb0bea05d2019c01d132e001c4bc83bb13e606d4766824f00d62dc2010ce3d127225e41d888af075e21b404f85f502ea0f9a00ec30901de1404515830901de13e4281817b0066007409584f30ade052c61a82cb0482041c06c80f303fa205c5318a9d12aa264c1d881cf0a86273c596886710be2c343e38acf028e0614010814883fb052c1848c350482041c07982cb01de13e40198333135607f449c414b861204ac27981c301de13e4281817b00662e5c0a5886b08a222140fe859310b2295c45280fd1d75052e184812b052611340a5429386120904613414b861204ac279814b01de13e401989ab00660c2409584f3029607f4142c9f71d8107f618480ef0a02064c0bd854300660ccc18480c5025613cc0fe89970e8e122c12285f883fb23fc2458c6a8297017c00d856f061203bc27c850302f600cc00e812b172e205c5318a9d0762295c4e78e4112aa073c596885f159e219c0a48307117e1c5c34b414994c6150c4828a13132603ac62580eb05f2150c586856d0f8e051c0c28bed02be0cf414281fc81df0c2461783ad0612309c12280ef029604ac52380bd03ce104c0a4829302f600cc5cb825307be139466083f906ce28142fd87450e8e0d4436e8aa687f30c241d6812b172e0f7c660814b082605242728c27048a094c0778a47017a0364149817b0066007440b83f9179a371463f86ef0e8a08341f08a9f132e1e2c53343f984a60d4454343ad8612309c122814b0256104c0a482930072098c2128309185e052c14983090826052401c82630bf60404613824501de04ac52381e702f600cc129880f17662a1c1b3c56f0e0e22a44d58b3b165a3b020a5c309025605540358065184e0904122814b013d05ee184812b09fa309c1208245021a291c04f82470297070c12984ea821b01940f9815480670c2409588ff000e0c240bd812b172e043443a80fb127e040c4ef83ad09fa150c28189eb02960d9c4ec803300be036412981d709e615bc383889f114222a45958acf1676312c39e859d13de123424a8a5713d20bc406043ad800e0c240958b97021a21d41b3871f048a094c617436780be001c60389e505262eca086c309000e04ac086806b180e14045238293017a27941a8c62104c6173c21d410d800e0c240bd80f513be30d412280d9003a094c617850309fa27ac0eb8091021905ee0958b97000e05ec43a8c3508260904122850104a6041a0bdc12b00be053c0bd8099148d05ee003812b089a24fc003812b00be054c27c89df02f625ec075850313d613f40a78c27148e091414980af13ca08a46a9803f0c360f844f48b6516c22e2219cc07f07f105ee00387dc820f104c27e812b130a035c6f381bb0a5e1f7c1d8817a803b04ac5cb80070692007408386fb13da30dc45a831912c20d9c22183710e5e24fa083c01d0256001c4bd810713720ec41d68323075e27bc122809f01de01942fa89df140a053c0aa825301b2230427e89eb03ae1c1c44f88a116562b3c6f68c4f021b136c4f24107803a04ac5cb800706720d4c6468961059634d443a401d869204ac5cb801d06720d2c1a78351069a041c71e8bcb059634d443641078df625cc08388b4803b04dc08686ff0e02007463583b10df619144e8410d82562e5c0868979179633441658d3516b104360958b9707620eb419183af013e091407783e706aa0d8c08643e786c20f664698996821b04ac1d783ad013e01941d885f5029e0f644ab810d12b10f660958b971cfe04344e34355927217ac452407f889611cc03f8968868b040403c805c86130c2453543178b9a204a189cbb3017e018a184c3090de229c2184c6ff1312001c19989e08597309c120898485330b64664424f800e27640628a23049e1c044c04255847a085c12f424f800e0ccc4ec424b80be2d2a0ebc601032728a40038b0513b1043e120809e803308f44f88cdd14d9001e5c78007184e001c1d289e704c217ec05d8255021e006421181150246075c0c9824b007221a4383889f183e292c361424b80320e8c2bd4193800e0e944f382610496189c0c9424b821e086405d825503ae00642118115000e0e944f382610bf623f41d38707113e307c5358ba3149630b20eccd270909075e00c8007074a279c13080bb0e0a043c47e81f503ae08640ec82f5074e1b542a285950a56293c25685c083b3001c1d289e7021e00640fa81570846048c12a84c103ae085c421839b0432085406c8261041a189c0ec8461125907660fa815715f6293c0cb82ca83af043c00c81f502ae00e4211812310d2215c12a810f0072048c08a8007074a279c13088fd044e088c310886d109620ec1cd840316b22e8c17c8353109a) (ReplayFast.packedGroup 6 0x153c034403f8bfe007420180a10036002c05d89eb102e2a744828a1301b2040471c8a8112aa24dc01f814307620c8c4e78231020612dc2648d29106e130c56c84ff0bca179c0d785c5029619fc6518480807f100c086811517462114567810319bd009605d89eb102e2a7452b801d09ae2dcc2078313150d000602d801d09ae00fc442822100022dcc207805f150e1ccc310831300c61fc4286822d09690006012805f04420a645588955038a02ec4f5801d145e2a1c37f87f1000a000454a86fd14c61eec242405b80b62fac00e84d7017627ac40b8a9d004a295c0f98a2f02460edc558895500ca07145318513096e150c0a980d909922a1c3c787f110c230e454a405b804a048c05d89eb102e2a741db8ab112aa295c0f980650762273c00e8b6714c6016c106821f000a12140758b07028d016e05d89eb102e2a7452b806505ca2adc1314025807e02ec4f58817153a007426b802502460ec452b89cf00ca0b94720814f02aa255406c80f301ea2a041a780050002144c24281cf0a86210458687c7028e0614106806f04c610bc65f403f817627ac40b8a9d0936041a012c88500be088414c803f004a255471c808116aa055c02e842d170100fe442822100be02ec4f58817153a295c5e982e50462091401f86310dfe0d141bd8701067100fe517801d0806135c05d89eb102e2a7452b8b810bf6017c0028001007e298c289815502ae045471c84ff08b6255201fc01d08062e042fd805f00b62bfc0a78115007e13fc40d4025817627ac40b8a9d14ae007426b822116e6103c02f80bb13d60b9403c8b81062632fc012848d0852073c1a2805d000a2a0459a8484820f004c11e8bd314ad033e2c385530b7900f604f8dd903e60d0c0aa84010e6d0006002800103e6078c199809f0532088412082ab102e295c6d3884e8003000401e8817019e05542878a571539033e0918127013e0aac14c822114ae213a01ec33300090006002803d0666143c00082451b4e2f4a000c50f150e14342878a2f003a100c40b8a9d0a0a298c482809705560b940508283026e0c6c3f88223152a09642ff8231019e04540a783b11c8203644e78955020634a466f81af106e210456c8b0d0bca179c0a385c50cfe114c24087b30faa046c00082128207153c63440cf85ca088c12c82310fe22a542ff801d080612dc4828a13012e0aac5d18aa309fe21344248679103620dc40f85e50dd2171401f814f0762390406c89cf12aa132c66f845f07ca14f423f8921019d00fe04b82ab05ca048c0a1888500f2017406083e11cd100f604b82ab05ca028400e8137021a055c08a812301b200f43f8822312fe096413182310bf6188430f803f14262bfc53188851c7228bc54a84b71546006c03c8955080619e406084ff091a206c41b841f19be117c02b853d0ef100fe00e83cd032500961728024807b0434091809705561ed442b4005800a2632012cb8100f20094060403383e6019406081570cd206542e04025895200f2002c149000a1bc40198992800b06d402f8005004a14140818152804b00fc083861f132618844c0801d036a017c4bf84030bf600144be8987096e03140128707132e227c4508c1f15b22b3c5f08b79035e0b1406c814f03e6295a162c45f0a3e0a4e3b68d7a820f00fc00e81b500be25fc26b840f04520024002810704be09041628369013e256c08683130526143c4c0899713260ec44bc863d170d0b160da805f000a025c0f1814f0206261c0628a57132d00fe0da8009000a2644566803f024e078c0c5850507720f620dac1b50dfa234a154c06b0a1a20fa149c005021a141446941b5800a235c00e89970de2264c0da8231047a0914436812307620ee452b8979014201940f9810d06aa091c282817f0d4626040eb8987096e0aa44c884ad14da1fc4149808901810aa62018b89113e2b646bb84e6852726445668a6d0cc2204a0dac6f11326369c4368b970066052637e8986800b303c002412d80be040c114802104b202c452b410f843202dc52b41079aa627c4436403f94da00646a9886c800b26343788005130e264c4c68033824e048c08a801d09ae0094035862112fe2ec4207886d04520c4c087825e804b135c7198981027a1804665402187ee08a401f40058646090411e8005004a041c0bf86a3126e0ec401080090065041e49c8355089a351404f812d10d900960028323047a090400e84d7000e009449c8355156217ac52b8151029e23040358512804b1a8c1d883e6800b0c8c122823d003a041c1d88a5712f20d540a48987000a25f446b86e10b8a170c0128b8682eb05840ae8780804b150c25b81cf0ae6093c63286971176009406e857116762be43d34005864608f40838a5706aa05244c38543003a12dc0e78065076225e412284d7081e090411888d712fa04dc18d8175132606d44c084030dde265438b8573049e2c2c6328697116200941818c1f17460c142bb8004849f31442b941b58a223154378862909be054a0bac01d130e12dc52b80650772135c2078175032606d412788ab114222a44048acf16760f1426385a307c212343528435132217ec353424f8e0e2e242fd8991131a07f635283c3095629b418b41b590e22b64567889f098e2e241f086a5132105d662c8601163d0526191823d020e295c1aa81cf00ca02841d88979048a))) (q (q (ReplayFast.packedGroup 6 0x33ec4478cac814b3784552897a814712543b68781102a101c052841f003e028c59f81f285db124c52a8af085d70bfc5fa42e999da017216ec5410e490b362018c1f15b233f45f042cb8ea23352162cbc112290aa6175805c85331954718427f86ea0172116c6150e1d07f61be81fc843f0e2c02e4213866a0ca44888007127507f647a83d283e70f5424183ea83c70d6438e8daf11be24820ecc4a71481074e00389a08313062465b8914836b29640db89a6832b269c194898683130c1c65b8cf11261052e4bb81b7131105260db8998828f00044d9414389321ae209ec2ed13b904b64f382628237090c411410f85fe1c7419f8a011d69041e28681f502ad040e2a48c3e81cf074c61e40bb820a29f2022c06b008901e603289dc80e70ff42e0406783d6151446440638602158a02ec05d12ba018c1948072807b12dc286809900ce00f4575815680bb14d44ad805d00f102362a2876281171d641d487390b7901e64b08063066601ca03bc6130ebd01ce29a895a80bb018c19a805c80c725c4378896a80bb001c489400197c60002022c62104c500fe52783cb1305006e52783cf09561d32000c0010036018c02e803f008a23c2027c4f509d101164c982311262247454d804f152a0e9c54e804500e601dc03c8955071225c40578e6680f31c4433e80e70a9e29fc70f83f110e21b9c543820d0bc617fc6cf8a2e80ef01cc494839b139e0be4057807712e101ce1ab8922808b011454a405589d215bc59b404f874e247454d89311326039c54e8711009e15142a083a506420e6c4e783571c6a30844148827041a29c4461849d04a637b2027c91d153624c44c980e7009e2a742a087110642293c1cd8983139e094c1ab8c211052209c4e28a70809f293c03c8a86808b00bc54e403f80ba2a1c0228a2f0c4200fa022c06300ba000400d8be317d6298c4c98441149e24c405d83a70736273c0278a8700e625c4050804500a901ce11187d90205015654a899305f22a744828a1306a600bc1888a770fd21fbc1c684c312aa022c03983e500aa00a2022c01b00c601745f1899317d6298c0008441126202ec0278a950bfe0e9c1cd89cf150e2a7433e871d05f2293c050831b120a284c1068259016a02b405c810312e20844107802f14ee11841c6895501161fec3fc878f11861d042b785bd008a14cc3738188808b21cc3e485e3096e12e425d8ad1008a214c046857e82070e2c336404f949e013c54340bb93260e6c4e783a7149e2a6c1ab80bb150e186c03c825b041a38d205dca9b153a1c7454a80af13ae25c44618a8715ba29fc111872712aa1904174404f809e186c32f87bf0dbd01de1d38a9d0e220e6c4e783cb0a8a2a5403b88cb118615b456e833d0e4e09943208a69150d01e62a28078815f2f1c3bd40798c3612b436e86df0c72174a03bc3a713ae2a72034c1cb0f7231ba031c39300bb000402e893080370004498801b00bb2f044f5401b8036016e1228613007f0e9452789e71929006e54382450c1610f45278e4f016d000600d8a9500020914308805a804312140758bb48003000400d8a95007e007426b840f00422a1a02dc0bb13d6205c54e8ae914ad009631382a88043009402d8021004a090449e861b003202ec4f58817153a295c03282f1095a0c846a9881301823904330808880b70094120861b017627ac40b8a9d14ae025c0fe40258c3600646d38e4f110a017c3b840218c3600644e780bb13d6205c54e801d09ae295c03282f1064231dc1318005041a008437e8512804339044aa815502a602f406c8a811026150c320865f092e2a6a00dc0bb13d6205c54e83b1000225c405d89eb139e0d3440b8a9d003a295c032801b0026048c7208955150e00840f9810d0a0a053c53180d900c500864aa89cf069a0b340e783c510062b74673806880370a5400080bb13d6205c54e801d09ae006c1db803f0042091407c8da71c660094442402192e202ec4f5803f139e0d340108817153a295c032801d00ba221402d8123000a39044aa80eb00c731a425b87171c390176543801d007e273c0108971017627ac40b8a9d047a2e5c08781150c4228bc2018ba3108a1bfc6348add000a192c5e1405b807e02ec4f58817153a221473a89a506321bec1ca403f817627ac40b83b11539008605d89eb102e2a7452b8065003a135c531802104be369c3fb8885007e2d6c399403f817627ac40b8a9d076e0ec400e84d714ae019412f87f7004a1a7c3694025928e09fa010ca63017627ac40b8a9d14ae01944b8823d110a2a040918da3134a1c040a9814f145e255449b8505038a201c2a48c68803702ec4f58817153a295c00e84d7004a38cc00d813d150d006e00e84d7000200945178971017627ac201801b00421304289803f038a079c4aa8a870a861bfc61c800510be2b3c242403f80be002c05d89eb003a055c0aa81011c720454002895503b22e8a010c0bb13d617fc00e840300be002c1668817153a298c5408701000a0d7c543812d004208c40578077029e255408a81cf09fe20041e2401b83e600040128a2f0bfe0074201805f017627ac09b803f02ae053c282811514c62e8c4228849105e2b3c3e8881f16f22c5c00284b70bfe100c00d890514262a1c02d89550f6e0f84263890f083239b424887970eda148c29082fb0b8a1bb202dc0eb19be) (ReplayFast.packedGroup 6 0x56c25b8575015238941b7878f1626084c6278bf703d206c2089c705102e0134542861d1c162ee2051c04d07261c1408581130146142c116411382b637d405187111c761c1440b82530cfa1bc44f28b570a1604ac382881713ca0134285800716ae28a453584b70806267c2b78112828301940688b3282571c44274856f0b1a28244f388c307a62b741a487271a02192c2a7838882270eb404e8097017234fa051c7050146042e378833a814738ec6fa8541009a056c38884eb0dea1bc46f08709150a28a424a84f10226028c3928b37117a22dc45c88bb0ade15e42ba8b0d103a1e3c4158b3b14d61b1459f84ed198213a4200812b135a0bdc0948a0711f2279c085836d14a201440a0805f08362a3442b83e5054e07ec4d78ad10cee029c240410b8496215c11f821508b5028e3788a29009a2a1437a8de1092a13c450388f90e12150438887050c960b8c125810b11622cac05186a10e75042e63189cf13ba122c03280d110ad028e32187111162028c5958a1c8147192438888b1116e22ec595881d1676238c2cf810b014513c60e281e9167e084c42f8add161113ae5c8870f1c7637d42a0804d02b61c4430a8113950a28a424a815b04a6044c33e8a6b09e22d0a10fc2e3043e0f4a273c04d072503fe07f821282b7056c53d43898712084a0adcc6b132e0ca40ad44e58522084a259c5010965137e286806b1b3a00f20adcc6b132e31d454e8c6118ea2a746358997136e001c0ad44a197462f6c5de84a089b71574109417b82f6135c286806b0f9a2a42269c93d02ae05440328b4e89a32cdc2d181a90f1907be0f78212897f0d745ce41318a8a04c20c7c2e3031d12ce309806b00ee186452f44af8202397a142c711190100f64508acf113e307c01e809e8427084c49f8e15050a2552250c1af052511fe2a283228427217470a821312a90b36132829e859718ac524424f89421dda0e8c16516da166a015cac9005504c64ee81f7157101366ea86f10099032e1b981d0809b28ec3128705009a205c70c87671ac20bbc71d8e490a1e37d4065834906ae2ab46a540cb984229aa026c04d151502a60988a8a809b28ec378804d1c32032c1d880a8819738ec6ea82cd0a0629ac25b804d1c321c144e7834b05f212bc1658a2911f21d440658c6908061c5c2a085371616319412780ed01be0f8c23f42cd809a386438289cf069638ec25782cb1452281c47c8dd5026e1d440658c690e2e15cc4588c1f064a26b4311870f14d617ec25b840317c20b3463284dd0aee171410444b1978224ca257c7511ac2143c68b4305860a0982026cdd5009a189430b428180160a041504471919a236c00388e0802f0cd46ea8000801b005c006438b89a600ec23840dd8976037426443139636337a006c015001a2f0444842838626279202ec38b00b9063e0c7805c8497092c02e423984720172019c283006501fe03f805c89570a0c51e449b8506390a1dac3b500b912663ff805c892f237402e413b82760172249c63100b905e60bc805c86d30da402e446388c60172245c8f300b9120e4a8805c85a30b4402e447385063272155c2ab00b911a61418d8c88cb240c02e445d916a017222dc76500b9115e2f0805c88a3356c02e444d96620172223c71b00b9110e2ab805c87eb0a0c1fa429185220172220c78700b9081e1418206887f0a0c27b44378506386a219c9f900b910be3e1805c85b70b6c02e418d831a0172216c2830ad510a6642805c884b1fc402e44239732017220fcb6b00b901ee03d805c85b30b6402e40898506022213cc27900b91076141867285370a6c02e44198cba0172209c65b00b9101e14186748103020402e42e385c60172043c283010d0a86150805c85470a8c02e43fd8cde0172117c283045d0a7e14f805c854b0a9402e439585060e521cbc283072d0e3e32b805c852f0a5c02e42218442017210ac21500b90b96172805c85cf0b9c02e4389871201721c1c38f00b90a1e1c1805c827b04f414343f98e22324a10dc21b00b90fae54783d102350f9e27e85ba870f0e1c1a743d998162a9c02d43d58e022dfa1c9c393106226421e1c05b18150e4e1e1892f07260cd454a43cd90c62ff21e1ca8507861bfc4c843c387260f0c54a43c58ea601721e1c33313d2001c48343bb91aa01721d7c0df0f790eb6287809d0b7611ac25943938de22a121c8c1e901e2140c0928150871b233c542438b81e61e1a1bec74f03f90bd612c825b00d60bd214ec29d00b90dee00e899a86eb1c64622436788ae04d2068c15501a2055a1aac1f506a728d402e43518aa2239a1a7c4fb12890d36047891a82870b3c0a14347891a388201fc03f00b50aee32a868b0c7e320c15d858f013e29b441243458dee24aa047c817077e05f404789148687198c02e42ad8d720ab435740059bc2264c19b89151bc2264c196800512ed088e1c88706839b0cb44bd418f8c42088c26640678a66153c4a7838500cd03360db82ff06b61c5c680870b116222ec300860309862cac59d88df067a0cfc3ab80ab0e760ac4135879f0d0e063c44188811112171c5b686091376073429f80cd0f410d06295809c86772a2c19cc81713c90c8e253875a862f005c006801507bd0c4e5e0892a8613088c02e40838dba020c25887bf013202e4182c20504910c0632586b085f7170c31b42f18c06)) (q (ReplayFast.packedGroup 6 0x2634075854900b21cb445e88b7161a1e3c2428a6b003a140c4d682f7064a0c444f2820d03a20b8c3aa8dc504fe392451489c9101e125438b805481532a140e88723000e26b44c682f7026e23e41df886306fa2a1c02c87550de62f3452e8a290a82125439688b11176130c59d8b3f0b3a06a41d089c9072e1c5c0bf8a43067a0284133878c812302b454283070ed202442208319042e215c38086fb17c62e1c52e88630a82047c39688b1116e307c5928cfb17121c1c51486190bf601ac53580a903fa1a74547814f022a1d0c0858ba2823f0c1c0488b870dea1bec22080ad06b6272409e83a10b7d02463b480ad01b203cc07e810510ae084c52e86f50df6085c5438a89023e02441b88182823f302c5538720815b2a140e8834f0e02056c02c8a5d150e285c38880ad0ed2078c06c80f301fa215c10982170a9e1ca445b878f164a2bdc67d8a6b1452140408f829900d604b20f1c3bf16ae2a14220885b10c628a45c68bfc815b07440c1837106b6084c4e48a21042e089405641838e46124c02e8b0110ae0d740c141d1800e26b44c681e303a10856177854502e9078e39a80590309074600389ad131a056c0fe8755030b0ca4543411f8c522a1c30985fb150a01ac2808007077e047c06c80f3020203f408288570426297437d8217030a2d5c0aa812913ce096411d82b9013e12a4060803704fa16e4565842d08f219c4143829e830b2a240488d0506920dc40c1c4ff1391047e0358107086227f41098629150e11042fd878919cd03de5ee806b0a02001c4d68329131a089408084af06320f4413140e580d6001c4d682ef0c4e280c10281e300d61404112885701e6394200dc4c105c229ac09b83490e0a0cbc4d680e513920d6c1ae83570426263457d807b0882125c00d81a101ee094c28d81bd09d10396260839b05c101f6170892b08b2296c18d87230e6a297447c8a070152293c03e80e38736272203ec0a10a821c4439488b70f1e036c45d8b3b11622cac2cf84c3004602ac02086eb060613246ba80d901ca166c220877f00f9010615881d1067d008e38885410e5222ec59d88b11656167c45b878f117a1f1c2618b531c3e038c0e586eb042a060c0c282b1023e008c020445985c229743888b7f0d3e23e45038349070a0a1c1b982131392153c64c8e1f0e1622c445e86eb097217ec2618b2b0fc61d5c1588a4f0142025c29286090fca191c16b828d041a127405b883d048909de13b837d05c109de1838017125507ae4d682e10a8a297425b82ef0a1224ac2838a2904ee01ac313845903d5142619789ac8a0f0b84177854514ba05d407481e386522632074c34900a62a2438888f9140e0dcc1aa838500ce27241098c871a5a20a417f80e911620f8c2618b2b067a078c319873a89ff05e417184f9912a086a0d1c1a3042513de17f87c889eb1a4422d44f3949e0f1c25686de89e302742e0856f0a6634a2146c28d051201d453c44eb8cb21df454b44cf94e606dc4da44c786e604c20e9c32903a512f652789a0890718ac241448b809a0c1c240caa513d50646026869f0a8a0e440c843e78b0a0f9a234c0170161116e12185f2870f038c070898686fb0ca41a2c0071359005e026801684d31aac4bd4261866a261a0f5c611094e009403586dd0bda0982045c26904d61e9a029c6f7009a014c0f580530116056c26082e0863b24f427e8a8c85c32dfc4f24053923a0b841a286f7066a1bec4c6402980a600a2170c91d000e0c7437b89ac857713f414cc58d183505d60fa83d2802f005c65b40cf867a36bc13381748117013422d80cf0df6022c2c38db305320e9c194894081170aec22d876b01150aee067866508b60aec02685531b660b841a28553066a0e1c47442e1819e1cc41be845a819f120422d82e103ea0aec28a80cf08d2157c37d88e9009a2344003832913e911a628a845b0116163c50587470db50b8622d86f90a2a120417087390916022c234858f14160232245c3450902145422d82e10e72033c37d82bb009a157c468833511d112063b5845a88d3013404585c10b161462170c2e10d25116e37b872318d227941998b868837065453144178652269a0f5c6f903d50aee28a82ba83d7298c4d589de816337844c940ad882e05bc07881eb06ee11a40cd819f015a02c429c80d081630ddc20b816f01e207ac0cd84690162361a20bc41b10ea105c442839b10fa116c194886c8837106c436845b8dfe215a20dcb1513f5105e1d08058877725ec31789ec84430da4110829c814b02944bb4391902e27aa034c35b0ae5010602080688677220c4438ad1106603a466f857e854f036407e8cdf0a86084a116c78f164a131c6248706842b150c53f885f1142168c3838417099d06c64c5815a821710042f740a383d6084a02cce3b00b2140c287851102b61bc45148a6b0aea1bbc54487110a8234245e840598e0a042c05180590227142c13940599476056c71d80a302261bc43778a89036229ac02c8213161222c445e8b2b161a08542b7806b1982084c3778a89014638ec15381e1140a0dbc07589ad05ee0c44106822c854f0c1c260815702aa210c094822d93ce371202cc1130de21bbc544871109821c141c881e9097a215c11688b1165601ac670860f08120162116c54105ba318c32583ba842b1c445048d410c1e10243eb41b19512) (q (ReplayFast.packedGroup 6 0x11f40028350807f172c029803f032615140c886ff0dfa11f20c9c61104b6090c36e85a7095a16ac253809f037e17bc2768e32830f04b40d88316807f194c006847705de29b4367803f0762056a01fc04d072200fc4fa812f865a239a01fc04d0722014c0c9400d809a014c0c3803f000211dc0978653001a064e2a886ff08f904be0268001030e00fc495833713c9023e36e8263095a01b201fc08f030e11dc29980530a8a0bbc52d834906c6293c1d2839b079200fc2568473047a094c105852b0b4a0ecc0c9812f09dd12766b88d00847b1844122825a8417296c0c3808f0792293c2568545013a014c1cd8473007e0d8c1a484770a66013412981931bce14642a884db002a1c041cb838e832701340008193047a082a239c2ef08ee381444e861b03320a6c1cb8473043b1c04675420b9076224c3008d0a83270bbc0268001043a096c2fd861b1a1624cc4498335132a10bc1058406811f023c1b1808f14b60a5c177847700a6064c203849d00b6091421e88fa893b186c52d85450745064e0478a5b009a000423b805308aa194c0c98ceb070a09da0c9c04d0002061c329892b066a1c044c6408f830e01340008477032615440068653093a279419b808e801b0034473449d825a061c3298639071e056c1cc83810b4e16a4077809f14da310401a8701045d064e0c3804d0002014c23e82270505061e026800108ee014c003849d032611f40c38237042e0894113840708e6294c67580f30246028c0a84193800e013400084770aa21c0400288e70ca627920c3c49d000e013400084770a66014c0b5847d030e125c5b989350096101a0c3c01d009a000426b80070c82014c207802503ae064c20184b1025a0e6425784d30ade061a24ec04d0002007426b800708ee190429980530b4a14e4282850d02d611f4719898f03ae127425784b1818a1c1c4f688a10e223802257c3990702027c536806504c61aec0ad449d846e089c20382e10c72056a249c21710ad11f600283ba8747293c1d183c7095a0edc36e446b894e183421d44658c4e347c20384410b92107a228c32f12550c5e18b85ee84ef09dc4c6444785de10e2222c33512550d1619a8329068a24aa221c335123d10e60f483d28863183465c442d8a02103a214c07b03410f0607f84db09a90d3e0268559048a0f041a785f6877313bc0e083b880c3018407d815684e3123c07782710e1e203c274441981de2702206c0fb01e221d21cac399013d077e2dd85b703be027a0bfc17f07290e5e0bf8396822305fc088421382fe15a2044c17f011102160bf80848337066c10941a18342084a0cec19d0425067e0cf821287070e0c10941df83be084a1ffc56104250f6e2aa821283b7076c109407b80f6084a0ccc199042503ee07d8212821304241094197832e084a0f6c1ed0425079e0f3821283d307a4109437786ee084a1c2c385042503c6078821281fb03f4109417382e6084a0b6c16d042505a60b4821282e305c4109416f82de084a1e5c7350b7d0f0639a8596877b1cd41de43b98e6a164a1dbc73508190ed639a869a87671cd42ca415b8e92056a1d8c58f02b50ebe27d815a875b11f40ad43ab8d12056a1d4c3b302b50e9e1d5815a87430ea40ad4399876e056a1c0c3b902b50dfe2c8815a86fb1a3c0ad437b8742056a1b1c3a702b50d86345815a86bf181c0ad434f8e86056a1a5c74702b50cce1d8815a86571d640ad428d86b20a32067c359019d00f649e803c85db2bb417640678a82019a104c0eb075d010e021820886470f2c279430787b61e12181c04d07590946308825085cb001c64542af86fe259a01fc3a7007d047e002811e8033186c00c4045844e0112046c2ef0119025604a867a85470b9c2324017860e005a148c04d1ca909b61438492844308a41ff41ff855e07fa0b2c32b02c907f605984448393031409e416b827a277a0b2c99b15420cbc4f5411f92f60ca41bd40e7809a2a1a060c0590ae622ec59d88b70f1e22c408f84c30a821c5c17c84951872167407386c503920cfc19e852702ca1f045b6845310a209b42c183af18c902062c3815a80b301641838081178200145d7408180b20d84109834b06be0d241838081012e01ec55580c104f210641b482a28183016409b81fd060e0d7c1a58361042601640408aab03ce01ec1c080c10aca001437788d081830c1c1af834b06c2084c02c808115560ed40f3829106921bbc002844681030d2c6ca8059026e29140fe405986c2084c1b1835f06920c1c1df887f0606020406080051536291402c40c1852239fc03d80650852079c172819b018205cc2358b7a81030efc43f836104260d8c1af82910692112c22a827908a2110c0b5889301020882181c36309610a660c8832284c3135c208806b04de13340f0c9e703c20f020fec76f02b50016199800483c70ae415041ab84c224920c1c335124904f670b89ab14c504760d5811c825b16b40ad411f8e2e0be4561410b9a3a1c9a077c58b02b502b64f281cf050629742a4882710be2cfc24680ad131a0b840ad828313ca297437a8a87065a26b400e8c65076231f2056c17f06660c9454389ad0a2218a4077839900d6301421c405580aa1924321898d01d6152402c8735140e07443aa827f179a2724514871718e2125468688bb11462cec3b98b3f0b3a21540d4858280ab) (ReplayFast.packedGroup 6 0x279205ac6f5150e00f44f280b502ff0d8c28440b58dea2a1c052803d13ca1c4405e89ad08660e6c4e4814506ba325c2fd8a4f016a108a0a2c43303da293a093c3190e02036452e8bf905d9029605289ad017b04dc37a8451150d029601e892913c902660dc819a807b2f8c149803d06ca0efc380813d05060b8437d8a890a9e02940bf8c87116e1e3c19689ad017a2bdc06c8319044a0a6c6d382410702026404f40bd865a26b41df801d0505029605283bf0e020b84199409980ca007425b84d7164a1c1c2fd825510ae048c5ae88ff127a02f420781d70a8608b201ec3bf05061c045f183bf04fa285c170813d05260cb44d68145024e048c1ca809900ca0a6c093801d06660c844e4871704be1dc42fd8a8510c61c1c31e8d89007a28a214dc2250925051615a8381028a34541ca42938e02285c1df813d05060a6c54282b705260e0c4af854f139212fc45b8b250dea2a1c2268497137a28a2149c3bf05060adc170813d142e0a4c11b831901b20b5445b8c9905eb0ccc4e442d58f1e2bdc00e42b78dea0ada14dc6f5150e02941df8283142e0a6c4e486f5150e2c041df82e107020a0c09e869f06d21dd4682429b877e0b8414d82b3866626b214dc6f514310a4e1df8b01050509f607e828284ef047c0be4275865e245203bc0b111ee1ff41c9899500ee26043008707113e22845958add19ee37ac33b898d0162186c11d800512f508ee5248e27042901de26b840f01621ff41c98025036e00144bb800712f500de27e81f50e0a01ac123807702521bfc4f382f50476027c2548275011200dc23c827d0b7105160a281e7148d095e0ab81b303ce0e5208cc5ef023238ca11ec995052e08a400289ec8453001c10ec3351265002e005802d0566354a10bc32f1369046e08d8a8e8417205c1ea800483f3001440b41d98782138c0d141c1842e07e20d8c23f04f506460fa8545001a014c1778215000e06442cc861b095a16ac5248d53045e277416083bd037e05440cb86fd03b2174422b8227072d06460298a888317003436b85af0db104be1cb808913ba12b413a411981de056a04ec0ef009d00d608c8292801b11dc029804d001a00d435d86bd0c721b0435f81910316096c13182bf04161bfc20381b101ea04bc49e809d01fa05341a08cea813b00d435d86c100a611dc31c81910316096c15f804d001a1af435f86ff080e06c407a893d1406082c09781c10c8214cc18c8349070633ac295809d047a0d7c41e8cb084172f8c0c841b18e720d4a0c8c0350d7e1b0431c86bb0cee003423b853300a601340c48191042a0d24047835f02ca0f6c0d8820b04ea019414d8263080e08a4044420b809a014c4ee839706862a1a0d8c29705aa37aa0b2c25111a1023e16083b7060a00fe032822e806b003423b8053009a00fc047819102ca0134006808f0312014c23b803f032208541a483bf006a14cc10e8297066e09441ed81b11a022b041054251862e27d2105c20b049326f44c0421d806a094c026800d011e06240298477007e0644320853315362344058855107b6298c07581b10e222dd445b878f19be29c427e8c1683630854029837b045e0e5c256829b04e906460c88199890226ca047c05308ee00fc047819906aa1bfc2034199801a1bfc0d88be28317089c2038236811f00fc01a800d08ee014c02680f50a8a0bbc04787390b621b7415e8464811f0594177854500a60d4c203861b044e347c04782bd0016092201fc00d08ee014c0268455007e062407a854505de0874073c1ef070a0f4a01fc65308ee0e3c22a805301ce17ec36386cb0d9200fc0c5821d0145062e23b84550ca600341c780e70bf61b1c36586c9007e0664029825103161c0467580fd02ae095c18c425188ee1154329800d071e039c2fd86c70d961b2401f819900a6013454383490c8214cc65881c194ca27b20ccc05304a2085201fc00d08ee19042998053009a00fc10a81f5069207042828ceb033232fc1178a8707f20a5a117c3a70742027a0e0c1f5013a00cc2b781c3013e0e84543849d052d039e329838f08aa11dc029804d01ce1514177821503ea1b7425685ab13ba09441cb84db032e05440df809f074209dc54340e7801a194c07381b193ca029619689ac807f0134052803f03270014355418b8b4a08f40ad41658c4e129c2a28b4481eb059448d8917065a24c201fc48b136500d60068053009a184401f81930316151436686cf025a14e42d98165069a070407a81b100ca00d413141c180d6216c1c5846a836305941a689af01ea294c03280d08317064c1c78455007e1844006847700a601340d881c10da216c425685ab094e26bc07a83d313ba062c5298251031208bc1cb85dd01e2334c04f418b98ce090c04f81bf03160624128c21d070903d64d7816507220d3407a8a5300be055c01c826281eb03d40a88121024a027c719845a81eb03cc07a847c8383184436e82ef05be29b40b2834d127a08f404e81c10b1a091c0aa8e3304a108f60b2834d0a0a0b820d8c61102b6169c0e188108327184423b8187007e014c23b840705ce1844006804d0326096c12181b1077e1ce41a98a8708ee0a5c11e83378aa2156c18bc32911d10a5e4da8329132908f64c6820b8652000c4d341b187220b84097c551025e156a0c9c00d08ee014c0268297046e062410a83910323))))) (q (q (q (ReplayFast.packedGroup 6 0x242060c01b131a00dc544836d0799024e04989ad0036263401b8a8900b20c9419489e5150e074428584e70a1e0ddc38789c9015e1852049c9ad0036263401b8a8900b20db41928329064e2794543892b03d20134054850f149a203c20c809301e22ccc1174093859208ba03ac2ef0c220ebc1164059803601d40028a870de601d400d8005150e2634273833112560c944d6801d102e01640498037151223e409e80cb13921c5c0608c6514520364288806b04ad032e03a801b000a205c4c68325056501d64f28075007a1bcc54340bd8712051203ac9e5003626341a28075150d02ee078825480eb013454280930176279400d80bd071201d205ec02f125502ee52e89e50036263405d8a87017a07a422240bb8712006c4c68dff017624ac1938145135902ee6ff838903d20f4c1d382da8127038c0728a5d09b627940f783890126006c4c680bb088a136c28280ff0782032c0ab8151033e10ac06a81bd0b7102ee1c480bb13b903964f281ef017a024a071c093019f006c00240cb89b6141407f81d8817b00dc544801b078a263205dc07b0852068c0b9816f021205e442b4093950e024c1d6850b0671024e543809313ca205c00d898d066224ac19289ad07020e6404f850f09a6019407d80f105562c52049c38903de10cc4d6801b131a01d4048c327125501d600d81d0806f006c01b89e5000a2472033c06702e610a44ee406783da277202ec54d00ea0f8c22f84910f1e119a01ec01b068a263201bc723003626341a28c688067282c31d401b93fa00f44f28033150a00dc00d88a115ba019c1438ce70709006e02e8a5d0dea2a1c01e89e5003624ac0198a8519f628a43838b890bf602441f580ba80bb1bd4543803d13ca006c4958033150a33ec5148707171217ec093805d01ee12ca02ec033150a00dc2a0803d13ca006c4958091070a0a1c66688b70f1e22c43f98373139228a44d68a6b054e0c5417f806b099a03e41e88231029e045418f403780ba228401b405d80ba006c4958093020a29742a7810101e6215c06c8033150a00f44f28723159e2b7466f8c99199a29ac4e48287057605e416d84f8806f006c4958033150a1bd4543803d13ca33ec5148091050e017400d892b0126041452e854f01b21bd45438033150a333445b878f19be29ac08080f310ae00f44f2829b006d024e01e89e5003624ac0fa86f5150e00cc5428067050e0dcc4e4877b116e2c9442d8cfb1451019e01e89e5003624ac019809080bb00f44f2801b125600cc1c28090806700f44f2805d0a8a00cc17780e6806700f44f2801b1256017401986f5150e001c0338a6b0e0207aa033c03d13ca006c495805d098e272400389ad05fe0bbc2a2817506aa0d6c37a8a8700661c4434f8a0711f20394514870114ba019c64c80e90e1622c445b84b9097620f42618b2b0f1e0bac46f82b10e7a37ac3ab826b06761a1a02ec033007a279400d892b0dea2a1c50388f9000e26b40db8a6b00ba0e1407e8b010632039414d8a29024a1c0406b8a5d02de150406689c880bb00f44f282ef00661c4437a8a87003624ac2a4809304da017422688570f3620f464b83f906ba190410d89c88127152401986f5150e00f44f2801b1256001c4d681b714d61c4450388f906e2039451480cd192e272441e837313ba1e6c3b4885701e604943d740338dea2a1c00d892b006600f44f2832b0196272405e8c71116e2c9445e87e31162130c1ae87170d3e281c47c8363045e26b405081f105e60bfc217833d067e0194135826702c2057438380cf012617ec32787e704c60b5c106828c817b0cac1c281e907a60e9c5054033807a2794195822f00660bcc0734033807a27940fa8355065608bc1d382f3095a32fc01984fd05ca022423d84790db602961a585bc80fb1c44115873a80371bd4543803d13ca029405e89ad0036151403e870114ba049c68280e2824f1bd4543803d07b2279203ec03d13ca029400d83af0e22151454280bd135a1bd454387fd07861bd454380a5017a26b400d807d007a27941d78545150a1c443fe813309ae0e14383889f115622845958791159e2b746448375046e110412288ff024e036420f81150352014409f4133807a27941c281370266376c22e407d807a279400d80a50a8a2a141d780bd00fa26b205ac5fd0cfa2e24447830080fb1bd45438711007a27941cd87fd139218f402d8a28803702f44d680a5026e1c8c37a8a87007a279400d817f079602d418c870100fa04e46ed81c106b6038a0e0c2a903820a9403d8a4e83831b1c0e0413982fe1c0405e89ad014a1bd439183cb026e2a1c03e803d13ca0d74071401b8dea2a1c05e89ad014a04dc3918237053608941e5870114ba01f409c837106b6272437a87230796297401e89e506e62a1c21f816f13ba081c1e7844b0ace006a12ac16f0335029605e80a4845b0d7c36e84ad045d02964d68225014a08b437a8a87007a27941ec86f5150e1c0422c422d8dea2a1c4d6803d13ca0dcc4e48385050e0d2438388a115ba1dec54283c91346293a112c03d06c6279205ac6f5150e00f44f2838506e6272419789ad06920a1c59c8a4f01420892052c6f5150e00f44f280a513920e6c28440a58dea2a1c197803d13ca26b452780a1016a0d6c37a8a8702fe029457d81ed16720896011880c82ff1bd4543803d02fe) (ReplayFast.packedGroup 6 0x84c12180651216027a06ac189043e0afc06a8337829606d4267836d040f30845ec40d588aa112410f80f3040e0a5c16d80cd0652074c4d389990c7a15044d882ef0fa60ba41968a8f07f60494139820d1c1a036407580d501ad03364c3897712fa235c4bc89810a820332103c45501e6112410f829705b605dc109852d06ee0cc410389dd1c0a0fea0bbc7111216279c1968177003614c41b88c6f0ade2f22198c455040e09ca196c2db05d20fa415542bf83121124094c18f043e0b6c171832c81e714043098865081203cc34a82bf02520ed46ec89ff013d0cb617982e907f50c961a4838918de087214cc2990643250c152431984860b5a18bc27d050e2dea137c26f07250c56498833113d50bc61bf815a849b180c1e58cfb05e20fe445082c30a922b746e7843881d31fd407440d58566184406a8171029e27d41268846861b05c40ce41a186ee05cc0d0401b86ee10fa005c00b00350c264b6801a860713ac00d404b8096006a180c5990035093e127801a82f705ec00d42fb8612006a0c7c18f00350a46148801a85eb2ffc00d42f388c6006a11cc2390035006600c801a808b011400d41e583ca006a04ac09500350bb64bf801a85d3354c00d42e5887a006a170cce900350b6e305801a85af258c00d42d5861a006a168c69900350b26168801a8443088400d42a38546006a15bc49f00350ad622b801a856723ac00d42af9c5a006a155c8fb00350a9e46c801a8543300400d429b9a42006a14cc2e900350a4e212801a851b194c00d42878826006a10cc21900350a161f9801a8507198400d427d87fa006a13dc3f7003509ce2e8801a84e30d0c00d426f8c36006a113c227003509b637f801a84cf1bdc00d425f87da006a12bc62100350956378801a846f192c3018cb0845b006c305830905c608ae01f8262844b27644dc863d13d1087e37e801a838326240e0898084370ca4238409983ea0e2400084e5073a2774072831d00f602643d7420b864e24c20fcc54f12f6047c075836f161d07de3428dea83e3142c1bc41ed8272118410f41eb81460aba0efc38f0905076e4ca821d153507661dc84e883a32f545274017802e24c205ac2c30169073e221898083831e8c28084b30076046a0deccf704dd06ce13d83b4809b24c40f4804c835f0a64006808c834f0d6404582ea830b0e5c14288990db904c65fe8965069204c44bc417f83f225ea019c32b00650556117806504b203a40aa4161843a26520abc38905c610e209ac3a70742376409a814e823701ac309811b02ad057638388a115ba1dec084413f86560dec1cb8033027b0d8c0c44139800e0a5a048c35f05de0242099c007134d046e0d989e7023504ae17d887316f1049e000818882130dec4bc4033874e00cc11740e9822a03a2082c00703e20502080c36d1a9103e624683e1087610b421a40f797ce0c12079c613081503a6118831e81cf076c0b6819e81cb03ec078888481c7069c2bb8bf681c30d2c2f740cf89fa0c740cb81de819707dc282814081830f1420b40ad8c7a2602054c1d30c7a266202cc06b0a1a34f41234055927a137c00e404d81fe29f2021cc2b054100f605180fd10b500de15e809e8037006c4c680371512010c1b78059015202b401e8a87009a139c0178055125502b600d80cb0153006c4c680ad015224ac1938363135902a6056803d150e139c0268059006e2a2400d898d00860dbc02ac6f30152015452e40ad803627945a0801b131a016401b8a8900860dbc06086f314ba03ac05640c1803626344f284e7008601640e78037151215245148325135a30e442f8add066612fc4e44091865610c41174059812200f400d89e503f20162048c09100b22a1c40b811313c9024606789e50182010c00d898d0122033c4f280071256038401b8a8900b21c441b784e70a161bcc2ac8a5d04a634345358a7f091e13a44618a0c819f082c02c4091935a006c4c6832900b2033c00d898d150e024401b8a8900b2139c28583bf0e22006c4c6804306de1bcc5ab850f14ba1c3c0758d0d0c2a203c0958a6a819f006c065c1f913c9030601e8a8680b3016454380c1007a2792060c059019e2a1a02cc0590de60d8c021801b131a2974075803715120dbc141801d01823432049c3b10b7901664d6801b131a0614021801b131a00dc54483ad00b21bcc52e82730a9e03ac514827114d60c9c66f892b106e2d5c2878a4d183e18545f084030ade2e8c18181150219016600d83251319010e00d8093008601640fc89e5007a001c543892b005e139a02cc09306c6010c049801b131a00dc544805906da27946f4800512562a1c00e804d10c6032c28886f300d6297412b8541096e0364007830b1c11032e02c801b13ca001454384e7086e00dc544804d10c6024c6f4892b003a135c021898d06da28a47198495069e17fc62180c18e2e0bd2021c093003600dc544805900861c440fc89e5007a001c5438427009a139c28585591ae60302021c0930636006c4c68037151201641b68a0706c627946f4800512562a1c00e80a30a1e1bcc02684e7075a2974431843704e61c3c25b8a290ab217ec2018333139212ac17c87171162310c0858c1f091a171426e844f09e206bc02140938036263401b8a8900b20db44d68093064a0ca419389e5150e24ac02680a8812726b400d898d0126)) (q (ReplayFast.packedGroup 6 0x87c5318189045a03140668a8f0c9622c460f88b70f1e22e4415807101220f1c05380f101ae0392053c2db05d203345478015043e029c719851305aa05040a8823f013e048444240a7814e0b6c1154091802a2a6c058802700522a540c480cd151e08b4325821f14c603144588c1f116e1e3c45c882b00e226cc17b82db0122144c0a0822e81232a6c54a8a63018a22ec59d8a2f0a8212542ce8b3f035222dc3c786c506da284c48284d701223824059c8a30422083c5c5409195360dec4e78717152a298c06288b109860db406c80b30122029e14a81250f5e08ba048c091014d02ce0cf8159067d029e17085668123112422a841d04e6250c0cd852d034501c616d821f14c61504208830900d629c425b8c31189e0f8406c814f022a2e8c20084050bde10d44058677091a21ec30286ae80530b6c1af832b05de024436b82910bde0bc47194027802a26cc05882f705b6087c5318a9b0a82284c4828711196e06240148213161203ac1b788b1117a22dc63284c316562c343c78a7106220c241068a2f0d8a228c71183e1004e0f8c1398071041e069c3d389cf02ee02cc1ba8a9480e30ad417a83cb021e04ec4e7402995361c4417b821f14c615045098905014e0db46108d0114e222c445b88bb0612130c595878f167628bc36280ab0b3e02ec1bb89cf0082237c19f877f04120f941088071005102ee54d821f14c61504053836d1a0222c45958c2114e20c2451780ab117220ac26187f30e220bdc05d8a950796192c24a84390586279c65686b5073e176c4e7831f023a0cfa05dca7105ee0b6c17782e90e7619dc16b89af04620394442831f024a04743d7833f13ba273a053c389031e055c16483ca802b09b400a8047800a09a200ac26d04ce087c00a82db019a011c4d389b512ee15040c48a8f078a0db405d89a901ba268471980a681bb12dc0668a8f078a0efc001854105b601ac0488393018a192c45888b70616307c3c780491862337c1f080d9029e04540dc8ba3033a100451c843508de12d205dc977043e269c0668189151e0f141b6830901ea2682023c2db043e005414b8cb703120ca44c385410176262406e8349045a011c7198981014f17bc1af80fc808f08b410f89870a82033454782db082201ac053813f0726333432588b1116e22e445d8c1f0f1e20ac59d8c3119be038c2438046814f01ac2088349043e261c25b8541019a2a3c16d83bf06ee25e438b8069105222c445b88b91176036460f878f10562cec0a78c3101c604541f08ba3080210142f78435103219dc1af848d0f9e0e4c59f81d50c96029a06ec0bb002a06241948297043e03742898105045d0376019839305b6033454780dd0c96262410f89870a8210440358149108a217c44680e30202289c24388b70f1e30c466f804787c203640a781151746100402385ef086a0b1c1a3410185b60334547821f130e05244228101001203ec09a410180d600cc1c98a8f01ba192c4c4854102ca1e3c45b810082cb30c466f83e101b2053c08a81b91746067c0cd840108f228e4043414980660e4c06e864b0a822b74080c72d06f60a8205dc297043e0ca44c385410312005426b81c101760d2411680f581ea03f611b839281eb0b6c1af832b05de1b5c17880b28177135c0e0821f130e0b6c019839319f6228456e80bb01bb0b8c17d822a819b0df418c40c58c96040205dc99500d20422015c9e706590056133821f002a05ac07a80c5133606dc136811e802b09b400a401b81fa0a6a00ac21f002a0cdc00d84d7005619040c4829706121c440598393017609340e940bb843e261c0e086031b1102ce141828d02c900ae00a821f03120c2414b82db005603340e98329134e2664034863d117a22dc4d88b0d0f1e0bbc3e982e901ba02cc07580bb191d02ce09280f10f5e02cc04f40dd90fa035e11f82aa816705a406b402b85b60a5c0c48309002a087c05981d306520db44d385411a02342c45b86030f1e00ac07583f101772d9410683e104e500ae1df802a81670a5c38882db003606241848015043e261c4c0854101660dc46378c97116222f445b860316561e3c1c980dd05de0ba43888c970a82235c4be89dd1bd602ac03286770bb6081413186d910da0834252812502ca1ebc316863f01b209944148b650dd61b9c1f283e304061e9a059c97d043e261c16d80b3118a2c9467d839305de0ba44ee8065040a21b409280f10f5d02ce1bb81e905b603cc67d839305de0ba44ee8deb00ca19dc10285ef0db20f7c05980ba81e7150438888a111522b7459d82dd0156192c32383930f9e1c442cf8137077e0bbc4ee8deb014219dc0ea8180802b006c10f80f3002a052c0da84cf031205bc10384cf06ae0524661416f84fe063c04540f384fa0a1c0b240158312006c00a80f30087087c16d82fb05c60bcc094825b1286112c02140f38a0210240ec40d582de294a00ac01b04fe0054045c21f05f60b8c19082f2802b09fc0bc82fb05c60bcc110829f04be0f7413c80148037087c22484550312035432082bf083a0cdc28e8455043e03cc14b83390186049400d82a1019a2ff419481d311de22c445b89a711b626744cc84c30f1e0cec07580491c4608441f1808b17e90cee078817101ad006e10f801b042605da19cc2ef06590afe06a818904e20f2c10f82db05f60b8c0ab825b04c6) (q (ReplayFast.packedGroup 6 0x561338027002a27ac58c89b2802b09b401580150312010c1d3837b075e08b44f3839702e9010e0158015075e009c033804300920ffc46883ab00c6056a024c04300ce062400a81f500560124031c2db01de38cc0704049805600541d7802702b601242de404380ce00540c481f500560ebc021808107b616f40fe801503ea00ac1d7808107b616f411780b9017e009c16d8205065a03941864049875608bc25188d08057099c136802701622a6c38883911366087c5318a13120a005404a802b009201bc4e783570312018c64c8ae3012d018e1ab82f70e2202ec325877b184a138445888bd0a4e06b43f984c316562c3417588df06ea082418882110efe03240318dd10f521f6c0ff406f804e1a7c16d89b301620bdc388821f14c60e444828015031207d4045864b06da1c9c45e88b7161a1f8c3c7809706ee01f41ce853307fe234431680ad063a29c425b8cdf02161b14076830703f6083c100828b051201bc161819b05d20352056c0f101ca0a540d84097804e26cc17b821f14c600540758d0d062229c410682bb05b6279c13182d100ca2c4203ec015004e0e4416d839d00fa03c40728295047e06cc4d7407d83ea0e7418e807c811709fc17a808a8093009c54d8095136602c417b8711043e298c1c88905002a025c4e783570312063c02483090c961dec0758a71112e138445888b7096e13dc108820f02be130c183863505d5025e00a818903ea1434184806b048e03441b3402b804e2a6c04a89b301620bdc3888391012e02b401589cf06ae0624059864b184a280427040b3804e0e444e7835708921c4410f8a63002a0bec171812901760b4432080eb1a1a090c612832d14e20c742b780d2815b009c058821f14c600541ed852b01d60dbc686818914e213f466084ed02ce0cb2015c02708aa112434f82db0162087c5318a9b13660054056836d083a0c9c49881f5016603ac6868a7109fa16144858cc1005502ce10f8377034205cc4a18330815b0b6c17d82e3031201e41314097804e0e4406684550892025434f80270162087c1c889b3002a10741108327126207d4024850d00d601d4083409585b6009c0588391002a2a540f882ef03ca093c04a80d701c602b40c483d3019e0ba405983db1c6613d41de80970b1205b404385bb033a03940a6820481c70b6c013801503e22a54177824f11a20a4416540ad804e26cc0588015152a025406b82db041602a60678377042902560138a95002a26cc0d7820a804f099c013407581a20442013c26d004d010e1af8611025a02a425382b7012a061a013c0ad0086009c14b821f002a06240c9832900ea269c116839301d6153c66688b70f1e2c9457b8cfb13520c244d040dd84e20a62056c0ad052d035e17182fb05b6087c2a2824f04e20ad40ef82c90fa6250c1fd827f050102b610f804303921aac021802706de0b6c10f8015015a062419481f503a6269c2a783c51a16033c3018392819f1514177824f042a0ba409740ad8e22010c013836f043e0054056839303120ca40c783090a1a269c32589a90a2e087c06c811b1b8102b600a854505de1d8c006847f0311010e0218027043e261c4ca8977002a033c4c080ad0726180c682897906f60732067c043132a25dc01381cd043e261c2a78015077e01d41c98189031e033c3f68ccc8087009c4ca821f039225ec4c3854f12ee005416d804306e2340445888b716561e3c592832f122a033c4c08cfb0726151410a82ef0309033e4bd81f5043e261c208885b1a4a0702021c2db043e07244bd801505c60bec066818904c60b440328243013e0aec71985ef00860ed422582870251010e2a282710932010a066c18f031102b630880a8804f009c02340a986be04b408c4091858a25ea013c015004e02441d7837b00ea0e4c0c4815700520a5c038c329015100a64ca80ad0211009e0388091002a009c0c48029052e02ec06680a7072503361df80cd000602ec0f782db0a8a0854177824f05d202cc71984f5077a025c0e181bb010e16ec0ce80f1029a098c19482b2819b087c20b40bb85b6010c17182fb02ae20d416882430bde0ef415d8e3280530b6c10f898712ee26544c089790e2200a4150863d0726151410a82ef049e02cc719898909ea12dc1de80bb1162340411d85330c56242c12840bb85fe130c59589bb067a0ac446f8b2f04d61a1c3d2888081671f4c1de81c3019d00a6335804305c60bec11c82d1057a0ef41ed80e701e20cb2013c01501220ddc0138189042a0e4c0148297014f1c441b6864b0e4e22dc5928cfb03a500a61bb82150726009c0f7821f130e26544c0864b0c0633ec1fc88a70a6614ec4158143005238cc03e80f101f621b411f82d480fb0ddc0cf81b90f5e2772014c21f130e260467d88a115ba227c595871111ae25f416d84fd00fa06944f3873d1bd60ba42b78677198226bc436402786ee07bc1df821f05c6022c13e8287004e08e401483168123019c0234071832605fa033c015031201260f782db0a1a01ac068806114be08643904029831a226a013c37707b6019a00ac26704da00540cc826d043e00545318a9b0a82284c48280b1004e03340148a9503122a3c116836d018a192c45888b7117222ec60f878f10562cec0388a2f092a1b1459f859d035202440758049090a02ca048c01501622a6c0138029152a) (ReplayFast.packedGroup 6 0x12542fe823d06de15246b488b31ad6325c24385a30b3a1db437081c710a21e042c18d9910dd010600181d2804f00cc00b89950312000c4c08cfb11422b74013863d0211009e0138039802a0b8c17d8389045e019403d825905720a72019c031000e00c400b8393002a0cac001826f05de020c1b0808e80630624017c01706c500ae19489b4804f31c4084400f801e00ca00bc267002a000c0188a9b016228bc38880170d3e19f42ff84950796006c01380150e22055c6b98b08804f00c400b802f1261005e01c8031153602c40158001002a15041b68d01117a2c340018a2f152a005c45b878f0d8a22ec59d88b116562b642618711142624144d9826f05de01040758027114620a4711820d0422083c37383e304b61e9c11886830bd210542f1404185ee167c055803d139e237c19f82090efe0844188403d802a0e7403c8304805700e4026802b0063005401c8003008219f42fe8b89113e229c56c8b2b10562fcc0188045121200f45184045802a17f4388864b1b1100c600a80411712227c4508add16561a7c1e5803100b201140ab4059802a19f46f58994808300c401c805b000e010414b801500060164030c60103a5016e01c8031009b001c2608049802a000c1c9826f05de0bec15a827104b6250c0f14041802a000c4be89951302150430087071a160fe4450864115ba0104034837112f2227c595826f01e5010602480148063005401c818900621a7c5c483cb114222a44538add167620ac020804d018a0872026c015031200c434f83cb1712228456e88a91676229c4158041064a01140a24031802a00e4001804d0062073c300821d00b315041b68d0a806300e42608003072609bc17782fb056a00cc149825b006209fc036807f07f5013600a81890072000c4ca89810c021c1c4508add009a01a41cd8978809b005401c8049800626044ca85410c02342c1a484c10067000c1c982ef006500e601c80070002087c0d54045961208f2020c015000626544c08915092a355c081864b017900f600a867d092a355c35b809b0c9a0b3c3c14039843e106a019c2fb072609bc06e401b8c960db4672400f802a0bbc001838904e20ad417d82a504f60a7c03d82b900da0972005c0390221000e133800f022609b4001826d03b609b400d8003843e001c00a800f03ea1434001825700d6216c0058074803709b400d40219976005200dc13d024e000c00d837100b6033200dc0150e220084639801a805724c42348a9480370e4c007801b0311008610f80030a9e00aa007c25504da008454d8139001d008601e800f000600cc538826d01620dbc0a3821f04ae063c17b8a6300421214106878f099a22dc1778ce7072500f6136800f000e087c00185490066003c12b818f06e200f44bb89a9134e03ac63280230d521b941c9831105de0834266403d8006003c0c7837100d6095c2a4803300820ca40a54033801e00cc54d8045027100ce0078045007a000c007821f14c602c4075836f04ae01ac0c78261028e083417b8311158e22dc5848ce700660e3201ec00f007a0116280806b03c2011201ec0030a92095c035818f06e200f4020c03300460e4a019c015000e00cc177839707520c1201ec015031e0dc40358257000e152428087111a0222dc45d878f16760124639839305de0ba41028a5f024a03440a981c501b2168c07c8b64801f09b40078a9b1266265419382291369003e001800f024e087c0d58189007a2454493836f18420d8a01ec54903960cd41c3898906260d8a011c0150bfa32ca007c00f153624cc0b0821704ae089c0e8400f84da087c0c480030a92095c00081ab001e3704527836317aa0834013400f8636135c48a805b06e2293c1cd83630142008c4bc400384aa003c020803d001e010400181ef0002013412384d7037e0162001c00302720102001c00f0082001c00a80630726063c32585fd0a1a07bc1df804900c2199c1b6800304ae01ac06882b3099a0b0c4f38ab507620ebc2dd40618a1a07bc0338061007e095c0688a5f04322f541174067802a063c0318393015e136400a818f00c60e4c12b806b073a02d418240638a1a11fc253854507b61ab2020c26d0081012e4eb80148083049c0b08015001e06241b1871100361ff41c9401b802a095c0468a5b0a8a0a341d1400f801e01041c2801a8083003c0258a9b0162018c0008040809b01ac12b8a711692019a020c1e9009a095c035836d00822a5406288b1165601bc5f48015060a0e9c4f3406f80d6095c2088c21037a29c4033c0d1052a0982026c137009a298a025c00f000e003c0258063052e001c00a854100820e4c2fe864b19620fe41b6815c80c7063c007404b80920c6c10f81328093087c0ca40418bae0052007c26d031200040b0804900c606240258541001e0db419a891905f201a445888b709862cac3c786c506c61c5c4668abf0156293c0508040801f01242a080630312012c48a8979093601a445b878f01b60d8c00a871700d222c459584c311ae25f42a081f7157e293c05086090b3602ac46f80410c8e35d400740638312016e12b82fb03a1012e1cd8188809309b410f802b8356298a00ac2550029009e1b783f0802b0054000826d002a00ac01340438b022e8a015c04b00d60bb2013c02702fa0242013c015004e091416d8a4f05ca0a9c05b402780b6)))) (q (q (ReplayFast.packedGroup 6 0xe4c137801700320fd42068875003e153c005803b005a0ba40eb8d0b04e60904536812d0da224f4049402184ce001400883930036000c003826f003221d402f82e905be29b449e89be8037003c0018007003625ec1fa89ed00220e4c137801d0032308443a82e9070229b200fc0070a1a01ac52f800700be14341428a1e80370e4c0088017800e09bc17382b50032092c1ee40118006011a007c21f000605aa006c137000f09b400380050006095418a80b0800f000c70c89eb02fa2c0a001c26d04aa001c000801b001a001c0588003145e284c00b89b3001e0084014836b004e298c075801f14e20bf400a84b70806192c2a7801100ba311c69488450e261c5401a8ba2803f005400d8017001a007a014c015001e07d41d7800304a6099c54d802714c603ac2a7802914e2337c3c788b7027632644e7402981de13f42dd894d182e33aa013c0150006094c04e80cb045d003e00a89b305ee07d41d78003145e284c4828267153600842ff803906da192c0078a63004e29c420184b7007e0dec4e78717025600a4623853b0a961dcc42a802b109a21144248b0d0fea2b3c3d5881f1056323c265820d0466045c3ce8163063e08c411a85df04b21e04161846c8057010c69c4029802a12dc201813701b203b406f814f022a2e8c6eb88451092171456e87d117561cac3ca84c51cd9009e00a801f8006094c014400f83ea000c015400d800e000400b8007003602c4007800d05fa005402480b0801b00344d9826715360dbc38882f7043e298c2a780eb1a1a340453888b109fa2cac00f804b139d007e00a82fb05c627746708065021a232c0748258801f005c00380b10036003454a8041001d003600a826715361c44006801f1ae61a0200fc01504ce2a6c006871113660e2417182fb0132273c67083571196230c2b68add05d6007c5fe400d802a087c0fa800303e22a54007826f088e0bbc174824f01ee0fec0328087001a03940cb814d043216ec12d81c3006d003600a82ef01ee0194127803d03ea009c14a802f033a00341ed818b0602234434685ab077a06fc0a8402f837605c404f829105822922013c27304b6003414882bd033a05b41de400f801e2a5200dc127000f009c003801a805714141e080ff09b609ec039402981de0b4a00dc01b0052099c0154029970e006e00b8027003600a40108003005e0dec038402f802a07d40018253078a08bc1948033026500860fa826f00420e4a014c02f0e4600c40018028806300544bb83af000600e417182fb093225e4018824880670274065403185fe07d444f88a10fe62b740aa8c990a0a261a017c99103ea09bc0104027803604f2010c2ef075e08bc25683010dba0034052401b802e006c0178021004e239400a80070bfa000c5c4889f00620ca44d040318806031a010c017003600bc01380210006029c0188014804f0e4c0298139072600cc1378027002a000c0308706804f227c4508b2b15ba009c6f54033802a014c4ca80318e2201da010c1f5006200840f640318726003e00a82a904e2151413782a3001e001c17d824b049e12b412d808503c500be00a801b005e17f4383889f0062005400183ef088500c600a8003061e2602017c0450725006e00b801b005e00c4019804d000e099c14b404d802a012633e868111622cac6f5403383ea07b410f81f5000e0302018c02f003600c413380150bfa1c1c4508add0d020872018c03104ce00bc00d821f043a1c4400a836f18e6153c0c14031802e006c133821f043a0b8c0f783bf031a060a017c0150036005c001839300a61514017803300620122020c05304de033a018c39304de0bbc01880150a8a07d4177826f000e03dc032824f09fa014c0c883e70b760c0c5bd858d0fc100c600a8545008218040184049944a29cc300826f05de00c2022c01704de06242a2804514b500ce0178017072600cc00d4045802a0e8c14683228067000c0e780150c020bbc137854500a60874018c70711422b7444f8b2b0e220db45fe864116ed00be00d8015002e0e4c01786010e0e22a44108545056a0a8c1f0848d08420144149402f8a8a000c1518329095a12f200dc0170035007e32082cc8037262400d82670042265200dc01500062604300839304de014c4ca87110036007c1b8870b0a9e30a200fc01500a62654001801f049202a444f88a112f22cac56e8b2f004f19dc11d401f802a15140f78053132a000c4c086010e0e228456e827512ee2bec09886410645006e00a839300a609bc00189810c02094c13882b514920f8433b800f0036001c10f80488037265438889150e0e088c450856f159e013c4c3838713b5003e2a282a3095a09bc0ab8389149e003a00bc267006200cc01380b1002e005400d8a9b000628bc129837b139e31c445888b7117222ec56c881d0f1e20ac59d8015028e152409b84950bfe24142d1859d090e071c01784850806353c244857116f2007c0f980570c921e541568524805f00542b7836f120a29c43c98a6301d6228c62785830dce215455784528037005454d802f0c960db40018a2f092a17fc1df837b139e1dec38b88bb0036310c59d867f059e04dc48282af09a100be0008038804f00bc1338033002e009c0c4813700060efc020821b008a00e414b83290c7a0772022c01519f622a441083d71676228456e889f15b2) (ReplayFast.packedGroup 3 0x26e419980468017003c00a8007000600244f68b89164a389408f400984ce001410f80150006001c4f6897b0776002c0618009072609bc00980170022048c00e84d7081e00940eb89d9003200340968399127a0e04536809f049e01942568cbf029e0224078400d80060054007800d08060c6c4f689d50a8e1c1c2be889f1142307c56e8ba31a9a11d2009c00f0006001c4f6897b0016004c1c980110246007400c83f518420ccc1cc89b907021c5c04f81f900ca079c206814e8033003c00382e7052606340328a468017099c002800a802f000c0038db903d5002e001800f043e00540038011003627b44bd83bb0042)) (q (ReplayFast.packedGroup 2 0x3c2a080228017087c0038003002a003c00489ed077625ec4ea800b002e003413b8047171205ec44f88a113b2307c56e840317c222cc250400d802a000c003800f001600244f6897b0e2209dc02381f907de028c5c489d9031a0b6402a400b800627b40058003002a003c4bd80090a822e244508add18c6) (q (ReplayFast.packedGroup 1 0x28fa001c003000b09b400280068007000c3d6400784ce001c001897b00121a7c4f6800b07ea0034007804702f60ccc112400f802a00241478680801b) (ReplayFast.packedGroup 0 0x136800504aa0004001800504aa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2486810 : (runProg 6 (evenMask 217) (s2486810,get4 s2486810 0) p2486810).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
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
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  intro h28 h44 h50 h58 h59 h64 h84 h95 h122
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u31 := (R u95 Z1553 95)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2486810 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3614,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z830 1),Z4088,(R u1 Z830 1),(R u1 Z830 1)⟩,Z1765,Z2655⟩,⟨⟨Z290,Z3820,Z290,Z290⟩,⟨(R Z1075 u69 69),Z4152,(R Z1075 u69 69),(R Z1075 u69 69)⟩,(R u37 (R u7 Z1973 7) 37),Z2815⟩,⟨⟨Z480,Z3931,Z480,Z480⟩,(R u57 Z1251 57),Z2258,(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨Z659,Z4022,Z659,Z659⟩,Z1536,Z2406,Z3323⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3658,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z902 84),Z4104,(R u84 Z902 84),(R u84 Z902 84)⟩,(R Z1844 u44 44),(R u84 Z2689 84)⟩,⟨⟨Z334,Z3859,Z334,Z334⟩,Z1125,Z2051,Z2860⟩,⟨⟨Z520,Z3949,Z520,Z520⟩,(R u95 Z1384 95),(R u37 Z2284 37),(R u57 Z3124 57)⟩,⟨⟨Z702,Z4038,Z702,Z702⟩,(R u95 Z1583 95),(R (R Z2460 u44 44) u64 64),Z3385⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3715,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z948 84),(R Z4120 u50 50),(R u84 Z948 84),(R u84 Z948 84)⟩,(R u37 Z1880 37),Z2753⟩,⟨⟨Z386,Z3881,Z386,Z386⟩,(R u95 (R u71 Z1175 71) 95),Z2117,Z2889⟩,⟨⟨Z574,Z3967,Z574,Z574⟩,(R Z1471 u31 31),Z2341,(R (R Z3237 u31 31) u59 59)⟩,⟨⟨(R u71 Z749 71),Z4055,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u28 Z1617 28),Z2487,Z3446⟩⟩,⟨⟨⟨Z182,Z3760,Z182,Z182⟩,⟨(R (R u84 Z1021 84) u92 92),Z4136,(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,(R u37 Z1911 37),Z2791⟩,⟨⟨Z452,Z3909,Z452,Z452⟩,Z1217,Z2201,(R u57 Z2923 57)⟩,⟨⟨Z609,Z4002,Z609,Z609⟩,Z1512,Z2370,Z3305⟩,⟨⟨Z790,Z4071,Z790,Z790⟩,Z1712,(R Z2615 u59 59),Z3525⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3619,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z849 65),(R Z4092 u50 50),(R u65 Z849 65),(R u65 Z849 65)⟩,Z1799,Z2676⟩,⟨⟨(R Z298 u69 69),Z3825,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1098,(R Z4156 u50 50),Z1098,Z1098⟩,(R u101 (R u71 Z1999 71) 101),Z2833⟩,⟨⟨Z484,Z3935,Z484,Z484⟩,(R u28 Z1291 28),Z2265,(R u122 Z3089 122)⟩,⟨⟨Z683,Z4026,Z683,Z683⟩,Z1540,Z2412,Z3331⟩⟩,⟨⟨⟨Z61,Z3666,Z61,Z61⟩,⟨(R u84 Z906 84),(R Z4108 u50 50),(R u84 Z906 84),(R u84 Z906 84)⟩,Z1856,(R u84 Z2693 84)⟩,⟨⟨(R u7 Z343 7),Z3863,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u7 Z1132 7),Z2055,Z2871⟩,⟨⟨Z526,Z3953,Z526,Z526⟩,(R u28 Z1398 28),Z2299,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u7 Z714 7),Z4042,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u95 Z1588 95),Z2465,Z3403⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3721,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z969,Z4124,Z969,Z969⟩,(R u101 Z1891 101),Z2767⟩,⟨⟨(R u1 Z398 1),Z3885,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1191,(R (R Z2140 u44 44) u58 58),Z2897⟩,⟨⟨Z583,Z3971,Z583,Z583⟩,Z1500,Z2345,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z768,(R Z4059 u50 50),Z768,Z768⟩,(R u95 Z1635 95),(R u122 Z2581 122),Z3467⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3767,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1028,Z4140,Z1028,Z1028⟩,(R u101 Z1932 101),Z2795⟩,⟨⟨Z458,Z3919,Z458,Z458⟩,Z1222,(R (R Z2217 u105 105) u123 123),(R u57 Z2927 57)⟩,⟨⟨Z626,Z4010,Z626,Z626⟩,Z1516,Z2378,Z3309⟩,⟨⟨Z796,Z4075,Z796,Z796⟩,(R Z1735 u50 50),(R Z2620 u59 59),Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3635,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z881,Z4096,Z881,Z881⟩,Z1818,(R u84 Z2680 84)⟩,⟨⟨(R u7 Z316 7),Z3829,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1108,Z4160,Z1108,Z1108⟩,Z2023,Z2839⟩,⟨⟨Z491,Z3939,Z491,Z491⟩,(R Z1313 u58 58),Z2269,(R u57 Z3106 57)⟩,⟨⟨Z691,Z4030,Z691,Z691⟩,Z1548,Z2420,Z3339⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3696,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z917,Z4112,Z917,Z917⟩,Z1865,(R u37 Z2710 37)⟩,⟨⟨(R u71 Z363 71),Z3873,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u7 Z1145 7),Z2059,(R Z2881 u64 64)⟩,⟨⟨Z538,Z3957,Z538,Z538⟩,(R u28 Z1406 28),(R (R Z2325 u105 105) u125 125),Z3204⟩,⟨⟨(R Z728 u31 31),Z4046,(R Z728 u31 31),(R Z728 u31 31)⟩,(R u95 Z1592 95),Z2476,Z3425⟩⟩,⟨⟨⟨Z141,Z3752,Z141,Z141⟩,⟨(R u84 Z1002 84),Z4128,(R u84 Z1002 84),(R u84 Z1002 84)⟩,(R u101 Z1898 101),(R Z2776 u50 50)⟩,⟨⟨(R u65 Z415 65),Z3898,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1202,(R u122 Z2159 122),Z2901⟩,⟨⟨(R Z595 u92 92),Z3975,(R Z595 u92 92),(R Z595 u92 92)⟩,Z1504,Z2356,Z3295⟩,⟨⟨Z776,Z4063,Z776,Z776⟩,Z1646,(R Z2590 u113 113),Z3486⟩⟩,⟨⟨⟨Z259,Z3786,Z259,Z259⟩,⟨Z1050,Z4144,Z1050,Z1050⟩,(R u101 Z1936 101),Z2800⟩,⟨⟨Z467,Z3923,Z467,Z467⟩,(R u84 Z1227 84),(R Z2221 u123 123),(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨Z632,Z4014,Z632,Z632⟩,Z1520,Z2383,Z3313⟩,⟨⟨Z801,Z4079,Z801,Z801⟩,Z1753,(R (R Z2642 u113 113) u123 123),Z3570⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3651,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z894 84),Z4100,(R u84 Z894 84),(R u84 Z894 84)⟩,(R Z1839 u44 44),Z2685⟩,⟨⟨(R u71 Z321 71),Z3837,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1121,Z4164,Z1121,Z1121⟩,Z2030,Z2850⟩,⟨⟨Z512,Z3944,Z512,Z512⟩,(R (R Z1335 u89 89) u92 92),Z2273,(R u57 Z3116 57)⟩,⟨⟨Z698,Z4034,Z698,Z698⟩,Z1552,Z2439,Z3355⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3708,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z940 u20 20),Z4116,(R Z940 u20 20),(R Z940 u20 20)⟩,Z1869,(R u101 Z2729 101)⟩,⟨⟨(R u71 Z367 71),Z3877,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u71 Z1167 71),(R u57 Z2070 57),(R Z2885 u64 64)⟩,⟨⟨(R u28 Z549 28),Z3962,(R u28 Z549 28),(R u28 Z549 28)⟩,Z1447,Z2333,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u71 Z742 71),Z4050,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u95 Z1598 95),Z2483,Z3437⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3756,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R u84 Z1017 84) u92 92),Z4132,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,(R u37 Z1906 37),Z2784⟩,⟨⟨Z440,Z3904,Z440,Z440⟩,(R u84 Z1209 84),(R (R Z2191 u44 44) u59 59),Z2908⟩,⟨⟨Z599,Z3979,Z599,Z599⟩,Z1508,Z2365,Z3299⟩,⟨⟨Z783,Z4067,Z783,Z783⟩,(R u37 (R u1 Z1677 1) 37),Z2600,Z3500⟩⟩,⟨⟨⟨Z285,Z3792,Z285,Z285⟩,⟨Z1058,Z4148,Z1058,Z1058⟩,(R u101 Z1940 101),Z2807⟩,⟨⟨Z473,(R Z3927 u50 50),Z473,Z473⟩,(R u57 Z1242 57),Z2253,(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨(R Z647 u69 69),Z4018,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1530,Z2392,Z3318⟩,⟨⟨Z808,Z4084,Z808,Z808⟩,Z1759,(R (R Z2646 u113 113) u123 123),Z3591⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3615,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z833,Z4089,Z833,Z833⟩,Z1773,Z2664⟩,⟨⟨Z293,Z3821,Z293,Z293⟩,⟨Z1076,(R Z4153 u50 50),Z1076,Z1076⟩,(R u37 (R u7 Z1974 7) 37),Z2817⟩,⟨⟨Z481,Z3932,Z481,Z481⟩,(R u57 Z1253 57),Z2259,(R u122 Z2998 122)⟩,⟨⟨Z675,Z4023,Z675,Z675⟩,Z1537,Z2408,Z3324⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3661,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z903 84),Z4105,(R u84 Z903 84),(R u84 Z903 84)⟩,Z1849,Z2690⟩,⟨⟨(R u7 Z339 7),Z3860,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1126,Z2052,Z2862⟩,⟨⟨Z522,Z3950,Z522,Z522⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),(R u37 Z2285 37),Z3158⟩,⟨⟨Z704,Z4039,Z704,Z704⟩,(R u95 Z1584 95),(R (R Z2461 u44 44) u64 64),Z3386⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3716,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z950 84),(R Z4121 u50 50),(R u84 Z950 84),(R u84 Z950 84)⟩,(R u37 (R Z1888 u5 5) 37),Z2755⟩,⟨⟨Z387,Z3882,Z387,Z387⟩,Z1182,Z2124,Z2890⟩,⟨⟨Z576,Z3968,Z576,Z576⟩,Z1472,Z2342,(R u95 Z3246 95)⟩,⟨⟨(R u95 (R u71 Z751 71) 95),Z4056,(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,(R u28 Z1618 28),(R u57 Z2499 57),Z3449⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3762,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R u84 Z1022 84) u92 92),Z4137,(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,(R u37 Z1912 37),Z2792⟩,⟨⟨Z453,Z3910,Z453,Z453⟩,(R u84 Z1219 84),Z2203,(R u57 Z2924 57)⟩,⟨⟨Z611,Z4004,Z611,Z611⟩,Z1513,Z2373,Z3306⟩,⟨⟨Z791,Z4072,Z791,Z791⟩,Z1723,(R Z2616 u59 59),Z3534⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3620,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z859 u89 89) u113 113),Z4093,(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,Z1813,(R u84 Z2677 84)⟩,⟨⟨(R u7 Z306 7),Z3826,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1101,(R Z4157 u50 50),Z1101,Z1101⟩,(R u101 (R u71 Z2000 71) 101),Z2834⟩,⟨⟨Z485,Z3936,Z485,Z485⟩,(R u28 Z1299 28),Z2266,(R u122 Z3092 122)⟩,⟨⟨Z687,Z4027,Z687,Z687⟩,Z1541,Z2414,Z3333⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3668,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z907,Z4109,Z907,Z907⟩,Z1857,Z2694⟩,⟨⟨(R u7 Z344 7),Z3864,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u7 Z1135 7),Z2056,Z2875⟩,⟨⟨Z529,(R Z3954 u50 50),Z529,Z529⟩,(R u28 Z1400 28),(R u101 Z2304 101),(R Z3183 u58 58)⟩,⟨⟨(R u7 Z716 7),Z4043,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u95 Z1589 95),Z2472,Z3410⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3722,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z997 84),Z4125,(R u84 Z997 84),(R u84 Z997 84)⟩,(R u101 Z1892 101),Z2768⟩,⟨⟨(R u1 Z401 1),Z3886,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1196,(R (R Z2141 u44 44) u58 58),Z2898⟩,⟨⟨Z585,Z3972,Z585,Z585⟩,Z1501,Z2346,Z3291⟩,⟨⟨Z771,Z4060,Z771,Z771⟩,(R u95 Z1636 95),(R u122 Z2585 122),Z3469⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3769,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1032,(R Z4141 u50 50),Z1032,Z1032⟩,(R u101 Z1933 101),Z2796⟩,⟨⟨Z459,Z3920,Z459,Z459⟩,Z1223,(R Z2218 u105 105),(R u57 Z2928 57)⟩,⟨⟨Z628,(R Z4011 u50 50),Z628,Z628⟩,Z1517,Z2380,Z3310⟩,⟨⟨Z797,Z4076,Z797,Z797⟩,(R Z1737 u50 50),Z2630,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3642,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z887 u20 20) u50 50),Z4097,(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,Z1819,Z2681⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3830,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨Z1116,Z4161,Z1116,Z1116⟩,Z2025,Z2841⟩,⟨⟨Z492,Z3941,Z492,Z492⟩,Z1331,Z2270,(R u57 Z3110 57)⟩,⟨⟨Z695,Z4031,Z695,Z695⟩,Z1549,Z2432,Z3341⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3699,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z932,Z4113,Z932,Z932⟩,Z1866,(R u37 Z2716 37)⟩,⟨⟨(R u71 Z364 71),Z3874,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u71 Z1161 71),Z2060,Z2882⟩,⟨⟨Z541,Z3958,Z541,Z541⟩,(R u28 Z1407 28),Z2329,(R Z3208 u125 125)⟩,⟨⟨(R u71 Z736 71),Z4047,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u95 Z1594 95),Z2477,Z3427⟩⟩,⟨⟨⟨Z154,Z3753,Z154,Z154⟩,⟨(R u84 Z1003 84),Z4129,(R u84 Z1003 84),(R u84 Z1003 84)⟩,(R u101 Z1899 101),Z2780⟩,⟨⟨(R u65 Z418 65),Z3901,(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1203 u20 20),Z2161,Z2902⟩,⟨⟨(R Z596 u92 92),Z3976,(R Z596 u92 92),(R Z596 u92 92)⟩,Z1505,Z2358,Z3296⟩,⟨⟨Z778,Z4064,Z778,Z778⟩,(R Z1658 u92 92),Z2594,Z3488⟩⟩,⟨⟨⟨Z264,Z3787,Z264,Z264⟩,⟨Z1053,Z4145,Z1053,Z1053⟩,(R u101 Z1937 101),Z2803⟩,⟨⟨Z469,Z3924,Z469,Z469⟩,Z1228,(R (R Z2222 u105 105) u123 123),(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨Z635,Z4015,Z635,Z635⟩,Z1527,Z2385,Z3314⟩,⟨⟨Z802,Z4080,Z802,Z802⟩,Z1754,(R Z2643 u113 113),Z3572⟩⟩⟩,⟨⟨⟨⟨Z35,Z3652,Z35,Z35⟩,⟨Z895,Z4101,Z895,Z895⟩,(R Z1840 u44 44),(R u84 Z2686 84)⟩,⟨⟨(R u71 Z328 71),Z3840,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1122,Z4165,Z1122,Z1122⟩,Z2031,Z2856⟩,⟨⟨Z514,Z3945,Z514,Z514⟩,Z1341,Z2275,(R u57 Z3117 57)⟩,⟨⟨Z699,Z4035,Z699,Z699⟩,(R u95 Z1580 95),Z2444,Z3359⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3710,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z944 84),Z4117,(R u84 Z944 84),(R u84 Z944 84)⟩,Z1870,(R u101 Z2736 101)⟩,⟨⟨(R u71 Z368 71),Z3878,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u95 (R u71 Z1169 71) 95),(R u57 Z2074 57),Z2886⟩,⟨⟨(R u28 Z552 28),Z3963,(R u28 Z552 28),(R u28 Z552 28)⟩,(R Z1468 u31 31),Z2335,(R (R (R Z3233 u31 31) u59 59) u64 64)⟩,⟨⟨(R u95 (R u71 Z745 71) 95),Z4052,(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,(R u95 Z1603 95),Z2484,Z3439⟩⟩,⟨⟨⟨Z178,Z3757,Z178,Z178⟩,⟨(R (R u84 Z1018 84) u92 92),Z4133,(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,(R u37 Z1907 37),Z2786⟩,⟨⟨Z444,Z3905,Z444,Z444⟩,Z1210,(R (R Z2193 u44 44) u59 59),Z2909⟩,⟨⟨Z600,Z3999,Z600,Z600⟩,Z1509,Z2366,Z3300⟩,⟨⟨Z785,Z4068,Z785,Z785⟩,(R u37 (R u1 Z1678 1) 37),Z2601,Z3506⟩⟩,⟨⟨⟨Z287,Z3793,Z287,Z287⟩,⟨Z1067,Z4149,Z1067,Z1067⟩,(R u101 Z1941 101),Z2808⟩,⟨⟨Z477,(R Z3928 u50 50),Z477,Z477⟩,(R u57 Z1244 57),Z2255,(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨(R Z649 u69 69),Z4019,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1531,Z2394,Z3319⟩,⟨⟨Z811,Z4085,Z811,Z811⟩,Z1760,Z2647,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3616,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z840 65),Z4090,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1788,(R (R Z2671 u20 20) u50 50)⟩,⟨⟨(R Z295 u69 69),Z3823,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1082,(R Z4154 u50 50),Z1082,Z1082⟩,(R u101 (R u71 Z1988 71) 101),Z2824⟩,⟨⟨Z482,Z3933,Z482,Z482⟩,(R u57 Z1254 57),Z2262,Z3052⟩,⟨⟨Z678,Z4024,Z678,Z678⟩,Z1538,Z2409,Z3327⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3663,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z904 84),Z4106,(R u84 Z904 84),(R u84 Z904 84)⟩,Z1852,(R u84 Z2691 84)⟩,⟨⟨(R u7 Z341 7),Z3861,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1128,Z2053,Z2865⟩,⟨⟨Z523,Z3951,Z523,Z523⟩,(R u28 Z1395 28),(R u37 Z2290 37),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z705,Z4040,Z705,Z705⟩,(R u95 Z1585 95),Z2462,Z3388⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3718,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z952 84),Z4122,(R u84 Z952 84),(R u84 Z952 84)⟩,(R u101 Z1889 101),Z2757⟩,⟨⟨(R u1 Z389 1),Z3883,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1184,Z2135,Z2894⟩,⟨⟨Z579,Z3969,Z579,Z579⟩,(R u95 Z1487 95),Z2343,(R u95 Z3247 95)⟩,⟨⟨Z758,Z4057,Z758,Z758⟩,(R (R Z1630 u31 31) u64 64),(R u57 Z2503 57),Z3454⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3763,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1023,Z4138,Z1023,Z1023⟩,(R u37 Z1913 37),Z2793⟩,⟨⟨Z455,Z3916,Z455,Z455⟩,(R u84 Z1220 84),Z2205,(R u57 Z2925 57)⟩,⟨⟨(R Z621 u5 5),Z4006,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1514,Z2375,Z3307⟩,⟨⟨Z794,(R Z4073 u50 50),Z794,Z794⟩,Z1727,(R Z2618 u59 59),Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3632,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z864,Z4094,Z864,Z864⟩,Z1814,Z2678⟩,⟨⟨(R u7 Z314 7),Z3827,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1102,Z4158,Z1102,Z1102⟩,Z2011,Z2836⟩,⟨⟨Z489,Z3937,Z489,Z489⟩,(R u28 Z1300 28),Z2267,Z3095⟩,⟨⟨Z688,(R Z4028 u50 50),Z688,Z688⟩,Z1542,Z2415,Z3336⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3670,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z909,Z4110,Z909,Z909⟩,Z1858,Z2700⟩,⟨⟨(R u71 Z361 71),Z3866,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u7 Z1139 7),Z2057,Z2878⟩,⟨⟨Z531,Z3955,Z531,Z531⟩,(R u28 Z1401 28),(R u101 Z2311 101),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u7 Z720 7),(R Z4044 u50 50),(R u7 Z720 7),(R u7 Z720 7)⟩,(R u95 Z1590 95),Z2473,Z3413⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3724,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z999 84),Z4126,(R u84 Z999 84),(R u84 Z999 84)⟩,(R u101 Z1895 101),Z2769⟩,⟨⟨(R u1 Z405 1),Z3895,(R u1 Z405 1),(R u1 Z405 1)⟩,Z1197,(R Z2142 u58 58),Z2899⟩,⟨⟨Z587,Z3973,Z587,Z587⟩,Z1502,Z2347,Z3292⟩,⟨⟨Z773,Z4061,Z773,Z773⟩,(R u95 Z1641 95),Z2586,Z3470⟩⟩,⟨⟨⟨Z189,Z3774,Z189,Z189⟩,⟨Z1034,Z4142,Z1034,Z1034⟩,(R u101 Z1934 101),Z2797⟩,⟨⟨Z460,Z3921,Z460,Z460⟩,(R u84 Z1225 84),(R (R Z2219 u105 105) u123 123),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z629,Z4012,Z629,Z629⟩,Z1518,Z2381,Z3311⟩,⟨⟨Z798,Z4077,Z798,Z798⟩,Z1750,Z2639,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3644,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z891 84),Z4098,(R u84 Z891 84),(R u84 Z891 84)⟩,Z1821,(R u84 Z2682 84)⟩,⟨⟨(R u71 Z319 71),Z3833,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1119,Z4162,Z1119,Z1119⟩,Z2028,Z2843⟩,⟨⟨Z493,Z3942,Z493,Z493⟩,(R u122 Z1332 122),Z2271,(R u57 Z3111 57)⟩,⟨⟨Z696,Z4032,Z696,Z696⟩,Z1550,Z2434,Z3351⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3701,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z935,Z4114,Z935,Z935⟩,Z1867,(R u37 Z2719 37)⟩,⟨⟨(R u71 Z365 71),Z3875,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u95 (R u71 Z1163 71) 95),Z2061,(R Z2883 u64 64)⟩,⟨⟨Z545,Z3959,Z545,Z545⟩,(R u28 Z1410 28),Z2330,Z3211⟩,⟨⟨(R u95 (R u71 Z739 71) 95),Z4048,(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,(R u95 Z1595 95),Z2478,Z3430⟩⟩,⟨⟨⟨Z156,Z3754,Z156,Z156⟩,⟨(R u84 Z1009 84),Z4130,(R u84 Z1009 84),(R u84 Z1009 84)⟩,(R u101 Z1901 101),Z2781⟩,⟨⟨(R u65 Z424 65),Z3902,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1205 u20 20),(R Z2165 u105 105),Z2906⟩,⟨⟨(R Z597 u92 92),Z3977,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1506,Z2359,Z3297⟩,⟨⟨Z779,Z4065,Z779,Z779⟩,(R u37 (R u1 Z1666 1) 37),Z2595,Z3491⟩⟩,⟨⟨⟨Z267,Z3789,Z267,Z267⟩,⟨Z1054,Z4146,Z1054,Z1054⟩,(R u101 Z1938 101),Z2804⟩,⟨⟨Z470,Z3925,Z470,Z470⟩,Z1232,Z2250,(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z637,Z4016,Z637,Z637⟩,Z1528,Z2388,Z3316⟩,⟨⟨Z803,Z4082,Z803,Z803⟩,Z1757,(R (R Z2644 u113 113) u123 123),Z3579⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3654,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z897,Z4102,Z897,Z897⟩,(R Z1842 u44 44),Z2687⟩,⟨⟨(R u71 Z330 71),Z3854,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1123,Z4166,Z1123,Z1123⟩,Z2035,Z2858⟩,⟨⟨Z515,Z3947,Z515,Z515⟩,(R u28 Z1344 28),Z2276,(R u57 Z3118 57)⟩,⟨⟨Z700,Z4036,Z700,Z700⟩,(R u95 Z1581 95),(R (R Z2456 u44 44) u64 64),Z3382⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3712,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z945 84),Z4118,(R u84 Z945 84),(R u84 Z945 84)⟩,(R u37 Z1873 37),(R u101 Z2742 101)⟩,⟨⟨(R u71 Z369 71),Z3879,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u95 (R u71 Z1172 71) 95),(R u57 Z2076 57),Z2887⟩,⟨⟨(R u28 Z558 28),Z3964,(R u28 Z558 28),(R u28 Z558 28)⟩,(R Z1469 u31 31),Z2336,(R (R (R Z3234 u31 31) u59 59) u64 64)⟩,⟨⟨(R u71 Z746 71),Z4053,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u95 Z1605 95),Z2485,Z3443⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3758,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z1019 84),(R Z4134 u50 50),(R u84 Z1019 84),(R u84 Z1019 84)⟩,(R u37 Z1909 37),Z2788⟩,⟨⟨Z447,Z3906,Z447,Z447⟩,(R u84 Z1213 84),(R (R Z2194 u44 44) u59 59),Z2910⟩,⟨⟨Z602,Z4000,Z602,Z602⟩,Z1510,Z2368,Z3303⟩,⟨⟨Z787,Z4069,Z787,Z787⟩,(R u101 (R u65 Z1692 65) 101),Z2606,Z3519⟩⟩,⟨⟨⟨Z288,Z3805,Z288,Z288⟩,⟨(R Z1072 u69 69),Z4150,(R Z1072 u69 69),(R Z1072 u69 69)⟩,(R u37 (R u7 Z1962 7) 37),Z2811⟩,⟨⟨Z478,Z3929,Z478,Z478⟩,(R u57 Z1245 57),Z2256,(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨(R Z651 u69 69),Z4020,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1532,Z2401,Z3321⟩,⟨⟨(R u1 Z817 1),Z4086,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1761,Z2652,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3618,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z843 65),(R Z4091 u50 50),(R u65 Z843 65),(R u65 Z843 65)⟩,Z1791,Z2674⟩,⟨⟨(R Z296 u69 69),Z3824,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1083,(R Z4155 u50 50),Z1083,Z1083⟩,(R u101 (R u71 Z1997 71) 101),Z2829⟩,⟨⟨Z483,Z3934,Z483,Z483⟩,Z1288,Z2264,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z682,Z4025,Z682,Z682⟩,Z1539,Z2411,Z3328⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3665,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z905 84),Z4107,(R u84 Z905 84),(R u84 Z905 84)⟩,Z1853,(R u84 Z2692 84)⟩,⟨⟨(R u7 Z342 7),Z3862,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1129,Z2054,Z2869⟩,⟨⟨Z525,Z3952,Z525,Z525⟩,(R u28 Z1397 28),(R u37 Z2291 37),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u7 Z710 7),Z4041,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u95 Z1586 95),Z2463,Z3390⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3719,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z958,Z4123,Z958,Z958⟩,(R u101 Z1890 101),Z2762⟩,⟨⟨(R u1 Z392 1),Z3884,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1186,(R (R Z2138 u44 44) u58 58),Z2896⟩,⟨⟨Z581,Z3970,Z581,Z581⟩,(R (R Z1498 u89 89) u125 125),Z2344,(R u95 Z3257 95)⟩,⟨⟨Z762,Z4058,Z762,Z762⟩,(R u95 Z1634 95),(R Z2511 u50 50),Z3458⟩⟩,⟨⟨⟨Z185,Z3764,Z185,Z185⟩,⟨Z1025,Z4139,Z1025,Z1025⟩,Z1931,Z2794⟩,⟨⟨Z456,Z3918,Z456,Z456⟩,(R u84 Z1221 84),Z2214,(R u57 Z2926 57)⟩,⟨⟨(R Z625 u5 5),Z4007,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1515,Z2376,Z3308⟩,⟨⟨Z795,Z4074,Z795,Z795⟩,Z1730,(R Z2619 u59 59),Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3633,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z869,Z4095,Z869,Z869⟩,Z1817,Z2679⟩,⟨⟨(R u7 Z315 7),Z3828,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1104,Z4159,Z1104,Z1104⟩,Z2022,Z2837⟩,⟨⟨Z490,Z3938,Z490,Z490⟩,(R u28 Z1302 28),Z2268,(R (R Z3103 u92 92) u123 123)⟩,⟨⟨Z689,Z4029,Z689,Z689⟩,Z1543,Z2418,Z3337⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3674,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z915,Z4111,Z915,Z915⟩,Z1861,(R u37 Z2703 37)⟩,⟨⟨(R u71 Z362 71),Z3868,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u7 Z1141 7),Z2058,(R Z2880 u64 64)⟩,⟨⟨Z535,Z3956,Z535,Z535⟩,(R u28 Z1404 28),(R u101 Z2317 101),(R u122 Z3195 122)⟩,⟨⟨(R u7 Z723 7),Z4045,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u95 Z1591 95),Z2475,Z3424⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3733,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1000 84),Z4127,(R u84 Z1000 84),(R u84 Z1000 84)⟩,(R u101 Z1896 101),Z2773⟩,⟨⟨Z410,Z3896,Z410,Z410⟩,Z1198,(R (R Z2143 u44 44) u58 58),Z2900⟩,⟨⟨(R Z593 u92 92),(R Z3974 u50 50),(R Z593 u92 92),(R Z593 u92 92)⟩,Z1503,Z2348,Z3294⟩,⟨⟨Z774,Z4062,Z774,Z774⟩,(R u95 Z1642 95),(R u122 Z2587 122),Z3475⟩⟩,⟨⟨⟨Z247,Z3784,Z247,Z247⟩,⟨(R Z1046 u5 5),Z4143,(R Z1046 u5 5),(R Z1046 u5 5)⟩,(R u101 Z1935 101),Z2798⟩,⟨⟨Z461,Z3922,Z461,Z461⟩,(R u84 Z1226 84),(R (R Z2220 u105 105) u123 123),(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z631,Z4013,Z631,Z631⟩,Z1519,Z2382,Z3312⟩,⟨⟨Z800,Z4078,Z800,Z800⟩,Z1752,(R (R Z2641 u113 113) u123 123),Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3645,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z892 84),Z4099,(R u84 Z892 84),(R u84 Z892 84)⟩,Z1830,(R u84 Z2683 84)⟩,⟨⟨(R u71 Z320 71),Z3835,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1120,Z4163,Z1120,Z1120⟩,Z2029,Z2845⟩,⟨⟨Z509,Z3943,Z509,Z509⟩,(R u122 Z1334 122),Z2272,(R u57 Z3112 57)⟩,⟨⟨Z697,Z4033,Z697,Z697⟩,Z1551,Z2435,Z3352⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3707,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z938 u20 20),Z4115,(R Z938 u20 20),(R Z938 u20 20)⟩,Z1868,Z2722⟩,⟨⟨(R u71 Z366 71),Z3876,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u71 Z1165 71),(R u57 Z2067 57),(R Z2884 u64 64)⟩,⟨⟨Z546,Z3961,Z546,Z546⟩,(R u28 Z1413 28),Z2332,Z3225⟩,⟨⟨(R u71 Z740 71),Z4049,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u95 Z1597 95),Z2482,Z3433⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3755,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1012 84),Z4131,(R u84 Z1012 84),(R u84 Z1012 84)⟩,(R u101 (R Z1904 u69 69) 101),Z2783⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z3903,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R Z1207 u20 20),Z2170,Z2907⟩,⟨⟨(R Z598 u92 92),Z3978,(R Z598 u92 92),(R Z598 u92 92)⟩,Z1507,Z2362,Z3298⟩,⟨⟨Z780,Z4066,Z780,Z780⟩,(R u37 (R u1 Z1672 1) 37),Z2597,Z3498⟩⟩,⟨⟨⟨Z284,Z3791,Z284,Z284⟩,⟨Z1056,(R Z4147 u50 50),Z1056,Z1056⟩,(R u101 Z1939 101),Z2806⟩,⟨⟨Z472,Z3926,Z472,Z472⟩,(R u57 Z1239 57),Z2251,(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨Z644,Z4017,Z644,Z644⟩,Z1529,Z2389,Z3317⟩,⟨⟨Z804,Z4083,Z804,Z804⟩,Z1758,(R Z2645 u123 123),Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3656,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z901 84),Z4103,(R u84 Z901 84),(R u84 Z901 84)⟩,(R Z1843 u44 44),(R u84 Z2688 84)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3858,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1124,Z4167,Z1124,Z1124⟩,Z2049,Z2859⟩,⟨⟨Z519,Z3948,Z519,Z519⟩,(R (R Z1367 u31 31) u59 59),(R u37 Z2278 37),(R u57 Z3123 57)⟩,⟨⟨Z701,Z4037,Z701,Z701⟩,(R u95 Z1582 95),(R (R Z2458 u44 44) u64 64),Z3384⟩⟩,⟨⟨⟨Z87,Z3713,Z87,Z87⟩,⟨(R u84 Z947 84),Z4119,(R u84 Z947 84),(R u84 Z947 84)⟩,(R u37 Z1879 37),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u71 Z370 71),Z3880,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u71 Z1174 71),Z2086,Z2888⟩,⟨⟨(R Z568 u44 44),Z3965,(R Z568 u44 44),(R Z568 u44 44)⟩,(R Z1470 u31 31),Z2340,(R (R (R Z3236 u31 31) u59 59) u64 64)⟩,⟨⟨(R u95 (R u71 Z748 71) 95),Z4054,(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,Z1606,Z2486,Z3445⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3759,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R (R u84 Z1020 84) u92 92),Z4135,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,(R u37 Z1910 37),Z2790⟩,⟨⟨Z450,Z3908,Z450,Z450⟩,(R u84 Z1215 84),(R (R Z2195 u44 44) u59 59),Z2911⟩,⟨⟨Z605,Z4001,Z605,Z605⟩,Z1511,Z2369,Z3304⟩,⟨⟨Z788,Z4070,Z788,Z788⟩,(R u101 (R u65 Z1698 65) 101),Z2607,Z3521⟩⟩,⟨⟨⟨Z289,Z3816,Z289,Z289⟩,⟨(R Z1073 u69 69),Z4151,(R Z1073 u69 69),(R Z1073 u69 69)⟩,(R u37 (R u7 Z1971 7) 37),Z2813⟩,⟨⟨Z479,Z3930,Z479,Z479⟩,(R u57 Z1248 57),Z2257,(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨Z652,Z4021,Z652,Z652⟩,Z1534,Z2404,Z3322⟩,⟨⟨(R u1 Z823 1),Z4087,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1763,Z2653,Z3613⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2486810 ok2486810)
