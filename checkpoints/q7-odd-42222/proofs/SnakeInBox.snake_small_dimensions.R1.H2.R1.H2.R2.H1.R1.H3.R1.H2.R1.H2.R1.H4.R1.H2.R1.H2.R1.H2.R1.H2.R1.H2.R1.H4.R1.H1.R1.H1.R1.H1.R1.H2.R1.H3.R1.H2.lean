import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2442044 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 12482797626) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 29140078370853) (lf 125908377182341) (lf 3211535)) (node (node (lf 1433759) (lf 136354743648356) (lf 1433759) (lf 1433759)) (lf 1417261) (lf 48934106603593) (lf 3440961)) (node (lf 47832447000599) (lf 169328347856932) (lf 1013431976714764448) (lf 3441021)) (node (lf 8117414157133615939732) (lf 106115557073053) (lf 892977) (lf 117658213859356))) (node (node (node (lf 4630814725) (lf 125357211287616) (lf 4630814725) (lf 4630814725)) (lf 125906229436579) (lf 972891882211819716) (lf 3244315)) (node (lf 11879456905) (lf 1433647) (lf 119311441666201) (lf 3211601)) (node (lf 48929945346069) (lf 101167352037526) (lf 13134568224772871192612) (lf 12214919222)) (node (lf 14966595743) (lf 106115691405495) (lf 1876181) (lf 117659019165736))) (node (node (node (lf 1368199) (lf 15034024008) (lf 1368199) (lf 1368199)) (lf 127004935774371) (lf 7315496973) (lf 3424553)) (node (lf 46730922074131) (lf 16040452263) (lf 68725718556749) (lf 3162463)) (node (lf 7969822190145161576596) (lf 101716973658265) (lf 827465) (lf 16644104312)) (node (lf 88521357631641) (lf 7084410014100092207262) (lf 1711436586065690716) (lf 125355869110316))) (node (node (node (lf 24740957888517) (lf 126458065109076) (lf 24740957888517) (lf 24740957888517)) (lf 828759099802173604) (lf 12544182333624451366932) (lf 3522869)) (node (lf 117108525670547) (lf 106114751766697) (lf 15101321431) (lf 3482023)) (node (lf 12550660251) (lf 104466222637210) (lf 68726792478821) (lf 117657945423896)) (node (lf 8264866511433774596240) (lf 869299194305052832) (lf 3293443) (lf 138550545711156)))) (node (node (node (node (lf 1204359) (lf 117660227125306) (lf 1204359) (lf 1204359)) (lf 55528894308389) (lf 56630687899719) (lf 3326223)) (node (node (lf 2214731789) (lf 138553901154406) (lf 2214731789) (lf 2214731789)) (lf 11068532859376786292748) (lf 66526426882073) (lf 3178821)) (node (lf 87421443301523) (lf 169328347742228) (lf 6913040483) (lf 3383707)) (node (lf 2214846491) (lf 9298023808194401697964) (lf 1007667) (lf 136349911810076))) (node (node (node (lf 13221601413) (lf 17047224384) (lf 13221601413) (lf 13221601413)) (lf 99517145063557) (lf 972891882211819656) (lf 3440925)) (node (lf 14027202705) (lf 3154468903) (lf 119311307448473) (lf 3424597)) (node (lf 48929945329673) (lf 101717107974313) (lf 15973802182) (lf 12886007872)) (node (lf 14966579351) (lf 106115691372719) (lf 2039929) (lf 136350717116456))) (node (node (node (lf 79791760605864921497911300) (lf 138551887888456) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 127005338427555) (lf 909391) (lf 3309867)) (node (lf 46731190542357) (lf 35737416622121) (lf 1567320846287601692) (lf 3342687)) (node (lf 1269787) (lf 136902151184553) (lf 6778593321) (lf 2080903)) (node (lf 123705863954585) (lf 175926223028272) (lf 140203773386943) (lf 100067638165556))) (node (node (node (lf 95118293082253) (lf 15034138710) (lf 95118293082253) (lf 95118293082253)) (lf 828759099802157192) (lf 1761367) (lf 3473719)) (node (lf 99516071190661) (lf 864788446912544936) (lf 123710025162911) (lf 3252619)) (node (lf 51129505521691) (lf 106115557187765) (lf 8389501005) (lf 138548666662936)) (node (lf 3422855203) (lf 581699) (lf 3490053) (lf 12214362166)))) (node (node (node (node (lf 1089541) (lf 138550948364346) (lf 1089541) (lf 1089541)) (lf 55528894275589) (lf 126457260597382) (lf 3227927)) (node (node (lf 3288473609) (lf 17047715964) (lf 3288473609) (lf 3288473609)) (lf 130304007577771) (lf 66526426767385) (lf 3227975)) (node (lf 118208171548823) (lf 1396149973036711958) (lf 6913024035) (lf 10470088732)) (node (lf 2080595991) (lf 35738356244535) (lf 1666398938913718322) (lf 98967321215016))) (node (node (node (lf 7231862348606289805445) (lf 1835075) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 125905692565637) (lf 1486246156383649858) (lf 3277089)) (node (lf 1812127763) (lf 11879702699) (lf 136903761928345) (lf 3359063)) (node (lf 10330573011789929414664) (lf 106115288719513) (lf 8121016421) (lf 14228185172)) (node (lf 18144022470681) (lf 140200686117023) (lf 8389615723) (lf 100067101294636))) (node (node (node (lf 110512261111941) (lf 1835087) (lf 110512261111941) (lf 110512261111941)) (lf 1384489) (lf 5839167571) (lf 3440941)) (node (lf 29139004465157) (lf 35737416605713) (lf 14832803997) (lf 3359083)) (node (lf 1270046982769180699) (lf 1531963) (lf 8120770601) (lf 98966247473176)) (node (lf 123705863938201) (lf 175926222913568) (lf 140203706269886) (lf 109963242962996))) (node (node (node (lf 385041) (lf 138552827412566) (lf 385041) (lf 385041)) (lf 58827831877675) (lf 12617969311018801217558) (lf 3391803)) (node (lf 117108525670533) (lf 3691421747) (lf 140202699579551) (lf 3449251)) (node (lf 10478164982626875768844) (lf 103916399665325) (lf 68726792233005) (lf 98966515908636)) (node (lf 11208532131) (lf 55531042054213) (lf 3211529) (lf 117659958689846)))) (node (node (node (node (lf 4630585349) (lf 12885549120) (lf 4630585349) (lf 4630585349)) (lf 99517145063587) (lf 5436416071) (lf 3424537)) (node (lf 10805715085) (lf 8707709976289488486564) (lf 123709622509769) (lf 3260747)) (node (lf 7895918115861830975622) (lf 105015642742935) (lf 6778806341) (lf 11543830572)) (node (lf 6375596055) (lf 35738356211743) (lf 2039989) (lf 11274838056))) (node (node (node (lf 319495) (lf 2080835) (lf 319495) (lf 319495)) (lf 56628540153895) (lf 7315497029) (lf 3162407)) (node (lf 10403111059) (lf 11745452199) (lf 1810587) (lf 3178845)) (node (lf 119307817394327) (lf 136901614297241) (lf 843817) (lf 1835143)) (node (lf 35736342732817) (lf 140200551866543) (lf 68727732019293) (lf 109962706092076))) (node (node (node (lf 110512261243017) (lf 2080847) (lf 110512261243017) (lf 110512261243017)) (lf 92919941079177) (lf 51133264076869) (lf 3391797)) (node (lf 86321931657363) (lf 4362477585) (lf 1135030266232471708) (lf 3309935)) (node (lf 10671595675) (lf 11585104751532957843482) (lf 7181459499) (lf 10201096216)) (node (lf 106113677861009) (lf 106115691389105) (lf 3195139) (lf 15033860148))) (node (node (node (lf 9961593105864873607174) (lf 16644833400) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 102815948431523) (lf 118761685827734) (lf 3326271)) (node (lf 1237015) (lf 3959873587) (lf 123710025179345) (lf 3219847)) (node (lf 121508719730837) (lf 139100906021021) (lf 13503516619794991923246) (lf 10469531676)) (node (lf 24741763391523) (lf 97926681079912863791333380) (lf 3195149) (lf 136351656640566))))) (node (node (node (node (node (lf 1106053) (lf 109963645616186) (lf 1106053) (lf 1106053)) (lf 24741763391493) (lf 125357748953220) (lf 3244303)) (node (node (lf 95668115996806) (lf 138553766936676) (lf 95668115996806) (lf 95668115996806)) (lf 59926672416811) (lf 66526426882133) (lf 3473729)) (node (lf 47832446984211) (lf 169328347856916) (lf 1013431976714698912) (lf 3473789)) (node (lf 8117414157133615939724) (lf 139101174472877) (lf 1657385143260282928) (lf 15033663516))) (node (node (node (lf 78582687194285503361908741) (lf 126456722931776) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 99517413531813) (lf 7969930299079227113608) (lf 3277083)) (node (lf 14026940553) (lf 3288719403) (lf 123709622493385) (lf 3244369)) (node (lf 18143619768329) (lf 855785096552431766) (lf 129757741613220) (lf 12482723847)) (node (lf 10671579287) (lf 106115691405487) (lf 1876149) (lf 15033761832))) (node (node (node (lf 1630343) (lf 125357748158536) (lf 1630343) (lf 1630343)) (lf 100617059377319) (lf 663631) (lf 3195179)) (node (lf 29139004465171) (lf 16040583343) (lf 68725718556701) (lf 3211615)) (node (lf 7969822186296669536392) (lf 136901614280873) (lf 827433) (lf 16912449543)) (node (lf 106113677910173) (lf 1581121) (lf 208915598770268) (lf 136350985551916))) (node (node (node (lf 9887797112474236461060) (lf 136353669906516) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 792726454291169416) (lf 12544200348022960848916) (lf 3359031)) (node (lf 86321931657349) (lf 97318390276241) (lf 17114603743) (lf 3359091)) (node (lf 837756402579759250) (lf 855787295844155546) (lf 68726792478765) (lf 15033630744)) (node (lf 1335331) (lf 869299194036617376) (lf 3326211) (lf 17047126068)))) (node (node (node (node (lf 1335431) (lf 15033909306) (lf 1335431) (lf 1335431)) (lf 29140078338053) (lf 98531217785703672605851654) (lf 3457297)) (node (node (lf 3288473613) (lf 17047535718) (lf 3288473613) (lf 3288473613)) (lf 11068532859376786243596) (lf 66526426865737) (lf 3195205)) (node (lf 100615582834835) (lf 846777897163456660) (lf 7181475939) (lf 10200743943)) (node (lf 2214846487) (lf 9298023808194401632412) (lf 811091) (lf 138548935098396))) (node (node (node (lf 11074183301) (lf 13422362691) (lf 11074183301) (lf 11074183301)) (lf 125905424130181) (lf 972891882211803272) (lf 3522845)) (node (lf 7674638256168252833928) (lf 4228243499) (lf 136904298930377) (lf 3473749)) (node (lf 48930482233353) (lf 101717107974297) (lf 15973802150) (lf 13422362631)) (node (lf 14966841503) (lf 106115691372703) (lf 25233924184) (lf 138549740404776))) (node (node (node (lf 92918464454789) (lf 17047289928) (lf 92918464454789) (lf 92918464454789)) (lf 127005875298467) (lf 12396576851988690042896) (lf 3326251)) (node (lf 29138736029701) (lf 4362477615) (lf 15101305045) (lf 3514795)) (node (lf 32437673631771) (lf 136902151184537) (lf 991305) (lf 85772107743256)) (node (lf 123708011454623) (lf 175926223028256) (lf 17114710238) (lf 102266661453876))) (node (node (node (lf 95118293049477) (lf 125358687682646) (lf 95118293049477) (lf 95118293049477)) (lf 1400875) (lf 12617996333166656897094) (lf 3506487)) (node (lf 117108257235077) (lf 797232803100295312) (lf 140202833862815) (lf 3375481)) (node (lf 15944730714125) (lf 106115557187757) (lf 8389500973) (lf 17046896664)) (node (lf 6644080675) (lf 680003) (lf 3514795) (lf 109963377180726)))) (node (node (node (node (lf 872488965) (lf 17047175226) (lf 872488965) (lf 872488965)) (lf 88255274378863047984037892) (lf 126458200121478) (lf 3326231)) (node (lf 3288604689) (lf 95119232770189) (lf 123709622509781) (lf 3162443)) (node (lf 118209782161559) (lf 1396146124410372118) (lf 7181459491) (lf 11274616839)) (node (lf 4228112411) (lf 35738356244527) (lf 2072825) (lf 100066832859176))) (node (node (node (lf 1105927) (lf 15301640259) (lf 1105927) (lf 1105927)) (lf 125906229436549) (lf 6241787981) (lf 3178789)) (node (lf 82814444134824463330082835) (lf 11879702695) (lf 9150593986187843240136) (lf 3408215)) (node (lf 10330573015638421454856) (lf 136902151184567) (lf 6913040457) (lf 14362001415)) (node (lf 35736342749213) (lf 105015911309487) (lf 8389615675) (lf 102266124582956))) (node (node (node (lf 92919001391241) (lf 15301640271) (lf 92919001391241) (lf 92919001391241)) (lf 22542605918217) (lf 5704933395) (lf 3457325)) (node (lf 46732801187861) (lf 4362477613) (lf 16980353181) (lf 3211631)) (node (lf 1270046982769172498) (lf 11584834533905444192282) (lf 7315742819) (lf 100065759117336)) (node (lf 106113677893777) (lf 106115691421881) (lf 140203706269886) (lf 12080242740))) (node (node (node (lf 647185) (lf 17047404630) (lf 647185) (lf 647185)) (lf 10994736874783114616866) (lf 119311441649815) (lf 3440955)) (node (lf 117110136348821) (lf 3959857203) (lf 123710025212121) (lf 3473785)) (node (lf 88521223397517) (lf 103916399665309) (lf 16913375460) (lf 100066027552796)) (node (lf 11476983971) (lf 46734143692805) (lf 3227913) (lf 15033876534)))) (node (node (node (node (lf 2483134469) (lf 116561118134336) (lf 2483134469) (lf 2483134469)) (lf 125905424130211) (lf 5436416069) (lf 3490073)) (node (lf 11879456909) (lf 8707709976289488486540) (lf 136904298930391) (lf 3293515)) (node (lf 7896026205551422750854) (lf 855785096552431766) (lf 7315693637) (lf 12080021511)) (node (lf 6375858207) (lf 34638576148527) (lf 2072805) (lf 109962437656616))) (node (node (node (lf 581639) (lf 13422420040) (lf 581639) (lf 581639)) (lf 88859811084653856798556166) (lf 5167947789) (lf 3211559)) (node (lf 84672462880915) (lf 12819226795) (lf 1826971) (lf 3244381)) (node (lf 119309428007061) (lf 106115288703145) (lf 8121016393) (lf 15301640199)) (node (lf 35736342700049) (lf 140200551866527) (lf 1711436586065690716) (lf 116559775957036))) (node (node (node (lf 1155085) (lf 117661971955796) (lf 1155085) (lf 1155085)) (lf 97318121824393) (lf 51133264076821) (lf 3424565)) (node (lf 99516071190675) (lf 97318524526761) (lf 1826911) (lf 3408241)) (node (lf 102814874558611) (lf 11585104749883086422042) (lf 109412288176133265261609002) (lf 109961363914776)) (node (lf 123705863905425) (lf 106115691389089) (lf 3227907) (lf 125356405981236))) (node (node (node (lf 1187975) (lf 16913268860) (lf 1187975) (lf 1187975)) (lf 95669055742114) (lf 999917878962077846) (lf 3350935)) (node (lf 30238247673875) (lf 3691405347) (lf 123709890961617) (lf 3375485)) (node (lf 121508719730829) (lf 106115557138605) (lf 140203773452463) (lf 109961632350236)) (node (lf 29139809902627) (lf 125908377215173) (lf 3244301) (lf 138550679928886))))) (node (node (node (node (node (lf 1204357) (lf 12482895930) (lf 1204357) (lf 1204357)) (lf 55528357437477) (lf 125358554259588) (lf 3260687)) (node (node (lf 1187857) (lf 17047519332) (lf 1187857) (lf 1187857)) (lf 59926403964965) (lf 48934106603545) (lf 3522881)) (node (lf 47832447049751) (lf 1387137825643986964) (lf 1013431976446263456) (lf 3506557)) (node (lf 8117414155484147122316) (lf 139101174472861) (lf 1007715) (lf 125354795368476))) (node (node (node (lf 13221568645) (lf 136352327729216) (lf 13221568645) (lf 13221568645)) (lf 95119098552453) (lf 936859236700815496) (lf 3326235)) (node (lf 11879587985) (lf 3288719399) (lf 136904298930389) (lf 3375445)) (node (lf 48930482233367) (lf 104465886920854) (lf 1892455) (lf 12483354682)) (node (lf 12819095707) (lf 106115691405471) (lf 1745077) (lf 125355600674856))) (node (node (node (lf 1122313) (lf 126457259802696) (lf 1122313) (lf 1122313)) (lf 127005338443943) (lf 647239) (lf 3244331)) (node (lf 46732801122323) (lf 1450033) (lf 68725718491165) (lf 3277151)) (node (lf 7969822190145161576584) (lf 136901614280857) (lf 8121000009) (lf 16912539772)) (node (lf 123705863954589) (lf 35738356162593) (lf 16980484285) (lf 138550008840236))) (node (node (node (lf 9887797121270329483268) (lf 138552693194836) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 828755251310133384) (lf 12544200349672429617172) (lf 3408183)) (node (lf 99516339658901) (lf 106114751766673) (lf 15101321375) (lf 3391859)) (node (lf 1286173) (lf 103366643761306) (lf 8389501029) (lf 125354526933016)) (node (lf 2617548835) (lf 869298094524989600) (lf 3350935) (lf 102266795671606)))) (node (node (node (node (lf 1335443) (lf 125356808634426) (lf 1335443) (lf 1335443)) (lf 55528894341157) (lf 127008023060679) (lf 3358995)) (node (node (lf 5435957261) (lf 138555109113976) (lf 5435957261) (lf 5435957261)) (lf 103915728511147) (lf 48933972287513) (lf 3227973)) (node (lf 118207768879251) (lf 1499191) (lf 6778806307) (lf 10201653272)) (node (lf 4228128799) (lf 9298010295745849426076) (lf 811059) (lf 17046929436))) (node (node (node (lf 13221666949) (lf 14227767363) (lf 13221666949) (lf 13221666949)) (lf 99517413499013) (lf 647245) (lf 3178785)) (node (lf 1543675923) (lf 4228243495) (lf 123709622395033) (lf 3490133)) (node (lf 10330320810210796666888) (lf 136901614297269) (lf 15503769766) (lf 13422878792)) (node (lf 8191210140627843104918) (lf 140200686117047) (lf 16711884985) (lf 17047027752))) (node (node (node (lf 92919001325701) (lf 14227767375) (lf 92919001325701) (lf 92919001325701)) (lf 127005875364007) (lf 123709085524113) (lf 3375405)) (node (lf 46730922074117) (lf 35737416605737) (lf 16980386013) (lf 3342691)) (node (lf 32437539397651) (lf 136901614182553) (lf 991273) (lf 92369177608216)) (node (lf 88521223381137) (lf 1441187619047604256) (lf 17114710206) (lf 105565196386356))) (node (node (node (lf 94568470126724) (lf 126458199326806) (lf 94568470126724) (lf 94568470126724)) (lf 32438747504683) (lf 103366625961301253300994070) (lf 3522871)) (node (lf 117110136316053) (lf 864788446912544912) (lf 17114587351) (lf 3408249)) (node (lf 51129237069845) (lf 106115557187741) (lf 68726792429645) (lf 92369446043676)) (node (lf 2886000675) (lf 811075) (lf 3547567) (lf 12214460470)))) (node (node (node (node (lf 1409359877) (lf 12885450816) (lf 1409359877) (lf 1409359877)) (lf 88255274414891845003001860) (lf 1646665) (lf 3375385)) (node (lf 5436088337) (lf 130303739125901) (lf 119311441764553) (lf 3195211)) (node (lf 118209782145171) (lf 1396149973036613654) (lf 106993846205060452603936802) (lf 11275395112)) (node (lf 6375596059) (lf 35738356244511) (lf 2040037) (lf 102265856147496))) (node (node (node (lf 73735) (lf 16643981379) (lf 73735) (lf 73735)) (lf 8412526040113556504708) (lf 5436448781) (lf 3227941)) (node (lf 10134659219) (lf 12819243183) (lf 9150562459341049888920) (lf 3490135)) (node (lf 10330573015638421438472) (lf 101717107875993) (lf 991335) (lf 14362402902)) (node (lf 35736342749209) (lf 105015911309471) (lf 8255266875) (lf 105564659515436))) (node (node (node (lf 110511187435657) (lf 16643981391) (lf 110511187435657) (lf 110511187435657)) (lf 3288670247) (lf 1744981) (lf 3522861)) (node (lf 46732801122309) (lf 35737416572945) (lf 123709890928797) (lf 3244399)) (node (lf 87421711769747) (lf 11585104751532957909034) (lf 7315742763) (lf 102264782405656)) (node (lf 123705863938193) (lf 106115691421873) (lf 3162371) (lf 116560312827956))) (node (node (node (lf 647199) (lf 15302656100) (lf 647199) (lf 647199)) (lf 10994736881380318601250) (lf 122060287959238) (lf 3522875)) (node (lf 7822230218758660702340) (lf 3557187619) (lf 123710025212113) (lf 3539321)) (node (lf 121508719730843) (lf 103916399599773) (lf 15906668716) (lf 102265050841116)) (node (lf 93469629776035) (lf 55531042086981) (lf 3326217) (lf 125356540198966)))) (node (node (node (node (lf 2483200005) (lf 117660629778496) (lf 2483200005) (lf 2483200005)) (lf 99517413499043) (lf 114912455614601) (lf 3522841)) (node (lf 14026940557) (lf 8707709974640019669132) (lf 123709622509721) (lf 3342667)) (node (lf 1253401) (lf 104465954168998) (lf 6778560549) (lf 12080701492)) (node (lf 10805829783) (lf 34638576148511) (lf 2072789) (lf 11274936360))) (node (node (node (lf 1122439) (lf 116561655005256) (lf 1122439) (lf 1122439)) (lf 96218610196643) (lf 7315628109) (lf 3227943)) (node (lf 1220629) (lf 16040452267) (lf 14899970202) (lf 3277149)) (node (lf 6789122479188201341064) (lf 106115288703129) (lf 8121016361) (lf 15301927012)) (node (lf 10625473221738958618640) (lf 140200551833775) (lf 208915598884972) (lf 117659287601196))) (node (node (node (lf 24740957921293) (lf 15034122324) (lf 24740957921293) (lf 24740957921293)) (lf 101716168335497) (lf 12544200349672429731908) (lf 3473717)) (node (lf 117108257235091) (lf 106114751783085) (lf 192420910841886) (lf 3441009)) (node (lf 10537361555) (lf 105015911211163) (lf 1941613) (lf 10201194520)) (node (lf 123708011454617) (lf 869299194305118384) (lf 3252619) (lf 126455917625396))) (node (node (node (lf 1302673) (lf 2080992) (lf 1302673) (lf 1302673)) (lf 102266259734699) (lf 122060220711062) (lf 3375425)) (node (lf 47830433718291) (lf 3691405331) (lf 123709890896033) (lf 3391869)) (node (lf 6936696433977169445004) (lf 106115557138589) (lf 16040902830) (lf 10469629980)) (node (lf 29140078338083) (lf 117111478853765) (lf 3326221) (lf 17047142454))))) (node (node (node (node (node (lf 1335429) (lf 116560715481146) (lf 1335429) (lf 1335429)) (lf 29139809902597) (lf 1630279) (lf 3293455)) (node (node (lf 1140957193) (lf 136354877866086) (lf 1140957193) (lf 1140957193)) (lf 11068532859376786292772) (lf 66526426882121) (lf 3547567)) (node (lf 84023517438318590189256710) (lf 1387137825643986964) (lf 1013430876934635680) (lf 3539325)) (node (lf 8117414157133615890572) (lf 103915996946589) (lf 1007699) (lf 126454307012636))) (node (node (node (lf 10000375941) (lf 138551351017536) (lf 10000375941) (lf 10000375941)) (lf 125905692598437) (lf 972888033719779464) (lf 3391773)) (node (lf 14027071633) (lf 4228259887) (lf 123709622493337) (lf 3391829)) (node (lf 48930482233365) (lf 106115288719541) (lf 7449927751) (lf 12885426183)) (node (lf 12819095703) (lf 140200686117051) (lf 1135043460841767092) (lf 126455112319016))) (node (node (node (lf 40134926082057) (lf 136352864600136) (lf 40134926082057) (lf 40134926082057)) (lf 127005875314855) (lf 778319) (lf 3260715)) (node (lf 29139004497941) (lf 35737416622125) (lf 1567303803253391388) (lf 3318163)) (node (lf 7969822190145161560200) (lf 106115288604825) (lf 8120999977) (lf 2080775)) (node (lf 106113677910169) (lf 1441187619047604256) (lf 139104060407996) (lf 17047060524))) (node (node (node (lf 95117487743109) (lf 17047388244) (lf 95117487743109) (lf 95117487743109)) (lf 828759099802173576) (lf 990910679573102740) (lf 3424567)) (node (lf 117108525703317) (lf 106114751733905) (lf 140202833862871) (lf 3539315)) (node (lf 18143888236557) (lf 104466155389082) (lf 7315693613) (lf 136349643374616)) (node (lf 2885984291) (lf 565315) (lf 3449251) (lf 105565330604086)))) (node (node (node (node (lf 89070240841860) (lf 136351925076026) (lf 89070240841860) (lf 89070240841860)) (lf 55528357404677) (lf 117661167575174) (lf 3178773)) (node (node (lf 2214731785) (lf 17047683192) (lf 2214731785) (lf 2214731785)) (lf 97318390292621) (lf 66526426865689) (lf 3342661)) (node (lf 100615985504407) (lf 1396149973036711974) (lf 7181492323) (lf 10469212167)) (node (lf 6375612447) (lf 1564735) (lf 679987) (lf 94569274638376))) (node (node (node (lf 13221798021) (lf 14362001475) (lf 13221798021) (lf 13221798021)) (lf 125906229502117) (lf 876623) (lf 3244321)) (node (lf 1812111379) (lf 7449600047) (lf 136904298930329) (lf 3539285)) (node (lf 10330573015638421454868) (lf 106115288719529) (lf 843877) (lf 14227767303)) (node (lf 1318945) (lf 140200686117039) (lf 16711876792) (lf 98967589650476))) (node (node (node (lf 110511187370117) (lf 14362001487) (lf 110511187370117) (lf 110511187370117)) (lf 6715398561535624495238) (lf 14027391120) (lf 3391789)) (node (lf 46732801155093) (lf 3288703017) (lf 15101304989) (lf 3457381)) (node (lf 1270031589472165906) (lf 9150418326558640242840) (lf 598057) (lf 94568200896536)) (node (lf 106113677893785) (lf 1441187619047604256) (lf 17114579134) (lf 12080144436))) (node (node (node (lf 253969) (lf 136353804124246) (lf 253969) (lf 253969)) (lf 32438613270563) (lf 12617996333166656897046) (lf 3359035)) (node (lf 99516339626117) (lf 864788446778294416) (lf 17114587295) (lf 3424633)) (node (lf 10478164982626875818004) (lf 139101174472891) (lf 68726792429613) (lf 94568469331996)) (node (lf 6644129827) (lf 1613893) (lf 3178761) (lf 116560447045686)))) (node (node (node (node (lf 2483101701) (lf 109964048269376) (lf 2483101701) (lf 2483101701)) (lf 95119098552483) (lf 4899528773) (lf 3408153)) (node (lf 82209907429036952849055752) (lf 6936768500368374268044) (lf 119311441764505) (lf 3244363)) (node (lf 6715326495144419672198) (lf 105015777091735) (lf 1876069) (lf 11543085063)) (node (lf 4228112407) (lf 35738356211759) (lf 2040021) (lf 105564391079976))) (node (node (node (lf 188423) (lf 16912449603) (lf 188423) (lf 188423)) (lf 1368103) (lf 6241755205) (lf 3309861)) (node (lf 10403094675) (lf 16040468655) (lf 1827037) (lf 3539287)) (node (lf 88520954929289) (lf 136901614297257) (lf 843849) (lf 1835015)) (node (lf 35736342732825) (lf 140200551866551) (lf 2072701) (lf 11543273516))) (node (node (node (lf 110512261177481) (lf 16912449615) (lf 110512261177481) (lf 110512261177481)) (lf 10920688686960707141640) (lf 51132995624981) (lf 3375413)) (node (lf 83418980732527781374738436) (lf 4362477609) (lf 139103322218653) (lf 3285391)) (node (lf 102815008792731) (lf 11585104751532957909018) (lf 7449960491) (lf 105563317338136)) (node (lf 123708011454621) (lf 106115691421857) (lf 3187075) (lf 117659824472116))) (node (node (node (lf 647215) (lf 15436873830) (lf 647215) (lf 647215)) (lf 102816082665643) (lf 122060287959190) (lf 3277119)) (node (lf 7822230220957683957892) (lf 3557187603) (lf 123710025212065) (lf 3187075)) (node (lf 121506572181645) (lf 139100906021037) (lf 1957999) (lf 105563585773596)) (node (lf 1351717) (lf 55531042021381) (lf 3178765) (lf 126456051843126)))) (node (node (node (node (lf 4630683653) (lf 15033958464) (lf 4630683653) (lf 4630683653)) (lf 125905692565667) (lf 114912455598217) (lf 3195163)) (node (lf 10805715081) (lf 8707709976289488437388) (lf 136903762043081) (lf 3178833)) (node (lf 18143619768341) (lf 104465954168982) (lf 59930162274341) (lf 12214255623)) (node (lf 12819112095) (lf 11732412989545260630046) (lf 2072757) (lf 116559507521576))) (node (node (node (lf 1237127) (lf 117661166649416) (lf 1237127) (lf 1237127)) (lf 100616656707747) (lf 6241755149) (lf 3309863)) (node (lf 29138736029715) (lf 12819226791) (lf 1810525) (lf 3342685)) (node (lf 7969714099905612644488) (lf 136902151184565) (lf 991333) (lf 16643981319)) (node (lf 10625612834976808796176) (lf 140200551833759) (lf 208915598884956) (lf 15033794604))) (node (node (node (lf 42334217707533) (lf 125358553464916) (lf 42334217707533) (lf 42334217707533)) (lf 6789194545579406164104) (lf 12544200349672429731860) (lf 3506485)) (node (lf 99516339626131) (lf 106114751783081) (lf 1576312102153994270) (lf 3457393)) (node (lf 12550643867) (lf 104466222637226) (lf 8389501035) (lf 116558433779736)) (node (lf 123708011454609) (lf 869299194305118368) (lf 3285391) (lf 136351522422836))) (node (node (node (lf 1433745) (lf 126459138850916) (lf 1433745) (lf 1433745)) (lf 102266259726498) (lf 1777753) (lf 3408193)) (node (lf 30238650343447) (lf 1482805) (lf 1013431976714764496) (lf 3416479)) (node (lf 8117288054694580748428) (lf 139101174472885) (lf 17047609518) (lf 116558702215196)) (node (lf 55528894275619) (lf 125907571875973) (lf 3162383) (lf 105565599039546))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21fa449c2d30791 0x21da44ac53f0a6a 0x163c18848978a6a 0x75c1f0489988de) (w 0x714041489b8702 0x1bfc32c489d83aa 0x1bb2450c6ed113f 0x229637e88a38dfe)) (q (w 0x196a453c5b30b79 0x1ba434b48a98bce 0x22ae00084310bb6 0x22b603e807f0781) (w 0x1a12457c6ff0d4d 0xbc418146858bda 0x1b3e37086ce9163 0x17742ed48b38cba))) (q (q (w 0x180245ac0010bbb 0x403c85d90df2 0x1840a6814b116f 0x1a0245cc17102de) (w 0x22f637788bb8de2 0x1c2433148bf8796 0x1bf2461c67d1183 0x231e33f88c58dfe)) (q (w 0xbcc18148c98796 0x23362f586ac9197 0xc0c467c8a90e01 0xc02468c2f30b82) (w 0x80418048d3841a 0x71c0ec808291ab 0x1e42f2860891af 0x17fc37b85ee8c13)))) (q (q (q (w 0x16422f7c0790092 0x76c04148d98dc6 0x237626185be91b7 0x1bea46fc8cd0cbd) (w 0x1bfc30b48e18e12 0x4c4472c65911c7 0x23a62f6866091cf 0x1bba475c6f10ccd)) (q (w 0x17b433648ed8de2 0x23be085831e8cdb 0xf42478c67f07a1 0x69c08c48f3918e) (w 0x1a5247ac31d0642 0x1e421886010df2 0x198c384861491ef 0x12c4250886e91f3))) (q (q (w 0xd141a087a891f7 0x1e5c0ee87a2868b 0x12b40ee814491fb 0x188c36b864691ff) (w 0x20840ee88748c8f 0x240e39880829203 0x1f7a482c4830b55 0x1f32483c34d0682)) (q (w 0x1bb2484c341068e 0x1be4321490b915e 0x12a406e81428c87 0x243e44f867e921b) (w 0x1942488c22704c5 0x193a489c65b0de2 0x1be430f464f8dfe 0x2456206852c8c3f))))) (q (q (q (q (w 0x11da48bc4c30b81 0x1034214491989ce 0x247626185c29237 0x120c48fc45108c1) (w 0x248e20284269243 0x194a492c2df0105 0x249e38186538dc2 0xc82315c5ed0c55)) (q (w 0x67c0414929847e 0x1c12496c2b51257 0xea4191492f8d96 0xe9404149318486) (w 0x24ce1d685cc874b 0x16f249ac2f10609 0x16ba493c28b124e 0x161c2df49378962))) (q (q (w 0x16cc2df493988c6 0x202a49ec4c31277 0x22f41e8493f8722 0x250e20684789283) (w 0x9924a2c391078d 0x243c1844947848e 0x1bfc313494987a2 0x252e48783d08c4f)) (q (w 0x20a4a6c21b04c9 0x7440a2494f8576 0x9e414c4951895a 0x255646f846092a7) (w 0x9a24abc2430105 0x20a0f8c26703e2 0xf7c4acc3af0762 0x25760e8881e92b7)))) (q (q (q (w 0xc7a4afc34d126d 0x167c4464961876e 0x1426284884492c7 0xd841b2819f129d) (w 0xe961d183a4908b 0x4fa2f2c5e50d39 0x9e41b2494f83a2 0x259e273850092cb)) (q (w 0x20a4b4c21704bd 0x139c2e7496b82ae 0x25be273882892db 0x25c61dc83bb0105) (w 0x6b24b9c2f3060d 0x173c43e497582ae 0x6860e481a1033e 0x25724a0c9410b55))) (q (q (w 0x13ac2e7495d839e 0x25e61d9835e92ef 0xd5a4bdc37106c1 0x10c24bec2f90722) (w 0x9dc4b546958d2a 0x25e613b897892d7 0x25fe0ab83b506c1 0x16fa4c0c9790106)) (q (w 0x9e41af49838b12 0x179c37785aa930b 0x12b44a749878d02 0x1c043568938929f) (w 0x196c32f85e70bd6 0x17ae37886a88bcf 0xadc13346a98e02 0x163c23049398582)))))) (q (q (q (q (q (w 0x2626067848d0606 0x7344c5c1c10105 0x263e228846e931b 0x16f24c8c6f10e01) (w 0xbcc1838993919e 0x265e1798300932b 0x10c24ccc1131285 0x20a2ebc5d70d26)) (q (w 0x11d2349c0a5056e 0xeb42e7499b881a 0x13c1fe8426933b 0x267e123852c87fb) (w 0x19ba3c3c5350f0d 0x43c04148e191c2 0x14fc2d087849343 0x11d24d1c4830efe))) (q (q (w 0x10a4226808309d2 0x1dfc247874b00b2 0x1db429682450b42 0x1c4429f854d0f0a) (w 0x11d24d2c40d08fe 0x26943c049a789c2 0x16ac3c187871346 0x268e08884768f0f)) (q (w 0x1e1e3c3854b0ef5 0x87e118821f001d 0x35c2ea86f70c1d 0x22942de40d78002) (w 0x181436b86768c1f 0xf8a4d2c079073e 0x76417389a9868e 0x1ac638486b09357)))) (q (q (q (w 0x16f24d6c0cf0611 0xe418945858b0a 0x231c1e449af806e 0x16cc1c889b18b7a) (w 0x228645083029367 0x26d6169856b1365 0xc8211cc239061d 0x72446d49b78226)) (q (w 0x22ee45d86188393 0x1a6246dc6cb0c35 0x1af42efc4310bbe 0x26e611f831c8d33) (w 0x16aa09bc13704bd 0x33c23048a19142 0x44c19a831e9377 0x26fe089831e937b))) (q (q (w 0x11e24e0c3f1123d 0x238c35349c38226 0x27160db83ca91c7 0x190234bc6970861) (w 0x91c18e46418de2 0xac6158827c938f 0x1e24e4c8e50269 0x17b430e46018c02)) (q (w 0x186637886188bdb 0x186a30ec5650b79 0xb74041461b925e 0x40418849cb85ca) (w 0x23d611f88f4939b 0x1704354c6a908bd 0x27462c7845e939f 0x274e32c86a7060a))))) (q (q (q (q (w 0x22de07f80fb116d 0x117a4eac2f10601 0x10344d349d78b0e 0x276e25585ae93b3) (w 0x143e28785111155 0x4d2288c059084d 0x22fc2d549dd819e 0x278645185aa93bf)) (q (w 0xafc49549e38dfa 0xc4a15fc321063e 0x22ec1e8492b85e2 0xcb418f49e58266) (w 0xc0c472812c93cf 0x27ae34e843093d3 0x22824f6c33b0615 0x1bfc35380d313a2))) (q (q (w 0x117a4f7c5ab0dda 0x27ce18189f191be 0xc2a4fac49b08ed 0xcbc49843438686) (w 0x242e485845c9263 0x99a2f9c6e90be5 0x27e612389f780b2 0x2346c6e90d19)) (q (w 0x61a4fdc6f70baa 0x22824fec069039a 0x15c13349ff9306 0x280e0ad81809403) (w 0xa5a502c27903e9 0x282610b8a0784f2 0x282e32d89910b7d 0x196c378870113fd)))) (q (q (q (w 0x283625f848f019e 0x16242c7856b139d 0x123c0678a0d0606 0x1c940414a0d897e) (w 0x28464f185be941f 0x27fe2d588a513fd 0x173a505ca0b0605 0x28561d68a13896e)) (q (w 0x4f427880590965 0x21a2259c1ad0282 0x1bfc08886ed120a 0x202c49d86fd0966) (w 0xdb40ba81790106 0x26ac1f183df05be 0x73c39c84bf0b52 0xd1c2db845509b2))) (q (q (w 0x170414289d482eb 0x19cc380865706aa 0x199c33186f10e12 0x5e409e80f90622) (w 0x16cc173805307ca 0xebc1d8880b0106 0xbc40ba838f074e 0x12fc1a38a150fe6)) (q (w 0x115426c81cf0e72 0x15343d141758b6e 0x207c3b18175050b 0x15ec2954175941a) (w 0x114423844b3848a 0x16fc2c3845c89e3 0x1bfc38086a70ccf 0x285637786ed0de2))))))) (q (q (q (q (q (q (w 0x24be356892f0b85 0x5e401f803d0279 0xebc1d8838d0106 0xd1c1f183e5074e) (w 0x286602980aa942f 0x22962d588a51275 0xe340bd8a19142d 0xd1c1f183e5074e)) (q (w 0x5ee2db82ff03ba 0x207441180591235 0x122c2418535102e 0x1bfc37685ab08fe) (w 0x246e2b585c30dfa 0x139c27587350105 0x286e23f84830a0a 0x20c01f803d0289))) (q (q (w 0x1cb250ec50509d6 0x278c2e14a1f8a96 0x1ac43754a218ad6 0x28964ac85ce9447) (w 0x287425684f3143e 0xd1c0bd82e705be 0xa0425f891b03ba 0x75c3c3417b82ea)) (q (w 0x139c181850501a6 0x1a1c3b086ed0cc2 0x1c1c23f84830dfe 0xbc42e18a210dfa) (w 0x5ec3ab87530ad6 0x5ee0ba8a0d097e 0x1d6c48dc44d1449 0x20a50fc7570e1a)))) (q (q (q (w 0x16447f803f0222 0x13f450b844f05be 0x5e41c64a17868e 0x26ac1f28147074e) (w 0xd1c50b82e700a6 0xc0a50bc4fb09fa 0x444330813f017a 0xb0c38380830d0e)) (q (w 0x11342e785cb0b86 0x205c2b582f100b2 0xbfc50b87290fce 0x13f414084bf0b6e) (w 0x20fa27ec4f509f6 0x13f440e87351236 0x28342458483143e 0x28840bd817509ea))) (q (q (w 0x1134282417b897e 0x7242e482ed09fb 0x12b4259852b04ce 0x205c12389c700b2) (w 0xa0429a854b1046 0x20a39ac729066a 0x287250bc3bd077e 0xb7c2e784f509e6)) (q (w 0x7741d689ab07c6 0x249239ac3350e6a 0x13ac1f1892585ce 0xeb419785cf09ee) (w 0x5ec39a87570e1a 0x9ea0bdc175141a 0x12e407b8367000e 0x5140bc80b5071a))))) (q (q (q (q (w 0xadc50e80a1028e 0x173c2e684f509e6 0xcc40ee83df07c6 0x15343cb4179875a) (w 0x2352279c17b056f 0x8043d244f785e2 0x15343c9470d841a 0x13d627a85ce8e6b)) (q (w 0x246e273891b0a09 0x122c241879b0f42 0x1c5447e8a2108fe 0x5ec279854d0e9a) (w 0x5d650684bf02ea 0x20a0bdc54d0f59 0x1ff2279c3ab0752 0xd1c02c88ff0226))) (q (q (w 0xd1c0a380bd1162 0x19840ba817b00b2 0x15ac2e187070d0e 0x1c5625681dd097e) (w 0x1c5443984831441 0x276238ac4bf02ea 0x1c5441448fd895a 0x1c560ba8a0d0ed6)) (q (w 0x11d2506c0f908dd 0x2876250840d096e 0x1c560ba871510f9 0x212a50fc1a70105) (w 0x5d438a8a218a96 0x1c5601580f682eb 0x28960e781dd09b1 0xc7c18e810f12ad)))) (q (q (q (w 0x28a6228845e944f 0x23f4515c5351045 0x123c40f881d0eae 0x89c29148fd8906) (w 0x1ddc267881e945b 0x2074228845f01a6 0x1a9c51584bf143a 0x23f42d586ed0dfe)) (q (w 0x28be2ae85229457 0x161c1f788210b76 0x117c23281f70a3a 0x28ac3ab80cf126a) (w 0x1bfc38086610d4e 0x1bd437686f10d0e 0x23f425f85ab0dde 0x43423b48fd8fce))) (q (q (w 0x28c626787769457 0x1144241890b0b55 0x1b2c32f83029217 0xb741f046ad8d5a) (w 0xf92519c9590106 0x126448d4a35868e 0x28de26787749237 0x28e61b583a707c1)) (q (w 0x27fc51dc48f0ed5 0x28fe034817c947b 0xa6a520c4b906c1 0x264449d4a4392d6) (w 0x291624188689323 0x1d8a11cc2f10471 0x15742dd4a47891e 0x117c0fb8587053e)))))) (q (q (q (q (q (w 0x12fc05e817713a6 0x1a9c37786f10e02 0x29020bbc6ed0dfe 0x202c524c4d90702) (w 0x1bbc37887011276 0x115452384bf0b56 0xd1c0f84a4b8b6e 0x5de0bb85aa949b)) (q (w 0x38c0078a4d0509 0x1a425c817d01b2 0x289403d82e500aa 0x16dc22a84d90702) (w 0x293e49d880a949b 0x294637786f10e02 0x16ac5228a1d112d 0x1ce425f83a514a2))) (q (q (w 0x1b5c3024897949a 0x1b5e51283e08c0b 0x115444b84d90702 0xa1244bc8fd0b6e) (w 0x1efc47e889705c2 0x12e40be489782ea 0x74c172806902ee 0x16dc22a84d90702)) (q (w 0x293c39c83a482ef 0x1bc438084bf02ee 0x292c52385ab0dde 0xb841a783de943b) (w 0x225c50e87be9497 0x141244bc17511fa 0x12b4512844d096e 0x2876206847a896f)))) (q (q (q (w 0x293625f893b1025 0xc0c46582f10fc9 0x1bb4330878701a6 0x1bf438386ff0d0e) (w 0x29364ac83a5149a 0xc01e80f7027d 0x133c5268009007e 0x115451282ff096e)) (q (w 0x226c527c4ad0b6e 0x16dc22a86d69137 0x1bbc4c887748daf 0x26a24c8c5ab13de) (w 0x20224d4c5b7144a 0x34c4654a519236 0x1a1c37686610f0e 0x24ec37e87070dfe))) (q (q (w 0x294c3928a5094a7 0x264424189a902f6 0x293c44d86d706d6 0x16dc22a8a25097e) (w 0xfc01e88fe8daf 0x1c0449d8a369137 0x26a625f86ef0de2 0x16ac241854d0f41)) (q (w 0x23fc20e89a908f6 0x20c0d581a70a0a 0x28941ec889b074a 0x107625685b708aa) (w 0x1074041897702f5 0xb9416e89ef0e22 0x133c25f86d705c2 0xf6444d8a4c883b))))) (q (q (q (q (w 0x226e0698a0a87b3 0x10740bd84f51435 0x115451282e105ba 0xb9426783d90b6e) (w 0x246c3e343d98dae 0x1dbc4f784830f7a 0x28941ec8719099e 0xf6625f84550b6e)) (q (w 0x1e1220ec34f07c9 0x16ec2ae85650a46 0x11940fb858707de 0x1c0435389d308be) (w 0x1d2c37886ff019e 0x16ac4f786ef0dda 0x1b5e1d3896c89eb 0x1d843a580d3147a))) (q (q (w 0x1d5447fc483091e 0x133c52984f5091e 0x23f444b83d9097e 0x1bdc31643d982ea) (w 0x5dc1d244f58bfe 0x18b6245884082ef 0x16dc22a81771491 0xf64316881f0e72)) (q (w 0x13d627a807882ef 0x1c0449d81771015 0x12fc2d586ef0de2 0x5d43df83d90c5a) (w 0x122c4f78a3082ef 0x5dc1ec84bf102e 0xdac4bb8a328c5b 0xe9c1f082e5074e)))) (q (q (q (w 0x115451284cf0f1a 0xdac25f89ef0b6e 0x225c2678710912f 0x5dc51b84bf13de) (w 0x1c0449d89ef0c5a 0x12fc2d586ef0de2 0x20fc36b884a8e23 0x294a36bc48b0906)) (q (w 0x122c36b8803099e 0x5dc1ec84bf0e22 0x28bc3c246d78c5a 0x1a9c23283ef07e2) (w 0x12fc06789d303ee 0x1a9c22f85870b76 0x1bc437f80cf0e02 0x1bbc376874b0ef6))) (q (q (w 0x133c47f85ab13de 0x1b5c1ec81770c5a 0x122c401462d897e 0x133c529862d1322) (w 0x5de0bb83d9097e 0x1ee2316c0cf13fd 0xf640bb86d78a96 0x9e4007417782ea)) (q (w 0x1c461ba898087b3 0xa1244bc3ad10f9 0x225c1ee88fd865e 0x225e40f838102ee) (w 0x70c1c088fd07bd 0xb9416e808309e6 0x5dc40f88970e72 0x1640898950912f)))))))) (q (q (q (q (q (q (q (w 0x122c2418817103a 0x246e02c814691fb 0x225a4a8ca171051 0xcc41f24897899e) (w 0xeb43a484f29303 0xfc020831a9323 0x26a6089847a8637 0x5dc4e9c3b71051)) (q (w 0xbcc2d9889a9417 0x1ddc25f8a0b0ffe 0x1aa42df4a0b912e 0x286e24789fe8d53) (w 0xc9420682c10af9 0x139c08985d308f6 0x122c2418817103a 0x136441489ff08fe))) (q (q (w 0x34c50585b708aa 0x12fc0bb88970eee 0x282c50d87569417 0x225c3bb80d3097e) (w 0x28be27385d29417 0x115426c84b71441 0x4f225bc3ad0b6e 0xfc001803d01ee)) (q (w 0x12dc2794a318012 0x16dc51283311462 0x204a25bc2ff08aa 0x12dc1f14a3394a6) (w 0x16dc22a8a250662 0xeb41d08a32896f 0x1041924a37897e 0xdac5204a3d807e)))) (q (q (q (w 0x34c50d4a37946e 0x28dc52987750eaa 0x12de25b84bf1437 0x1a9c4e8c9d10605) (w 0x1bb434386ff0cc2 0xdac1ef46a78dea 0x12fc5194a378662 0x28c40418a3712ee)) (q (w 0x289417289910662 0x16dc26c84b705ba 0x1d8225bc2ff08aa 0x286a26cc483091e) (w 0x12fc44b8a0b096e 0x5e43e344b782ee 0x16dc22a82ff0f7e 0x1d3c247862c82f3))) (q (q (w 0x12dc3da84bf02f2 0x20a20bac17502ee 0x57c0c0417792e2 0x10c42f2864a82f3) (w 0x79c154855504e6 0x16cc1aa83010b7a 0x60c1ae8296896f 0xb0c04145e586ea)) (q (w 0x2f40fb89348c5b 0xdd403489fd0bca 0x1bd4343866102ee 0x1ca40ba864b8b56) (w 0x25bc40e489792ba 0x25be23f84830a02 0x1c0433084b7061d 0x1bc434386630cde))))) (q (q (q (q (w 0x1bbc37a87ff0e12 0x25bc2d588970dd6 0x5d4260881f12ba 0xbc440c88150502) (w 0x25bc32544b7871e 0x25743948175103e 0x207c4ae896e8c97 0x12dc32587ff114a)) (q (w 0x188225bc7e702ea 0x17760a780010bba 0x79c058819101aa 0xd541ab88cb0602) (w 0x198c33786610622 0x1bac37a87090d0e 0xd92325c5b305e2 0x67c0d28183051e))) (q (q (w 0x57c0c141a586ea 0x20c03480a5112f 0x1ca41ba81a5834a 0x192c2d5496f856a) (w 0x25dc23f850092ef 0xf040cf81ab103e 0x1c9c0ba896f0ffe 0xe3c0b287e7102a)) (q (w 0x2ea25bc4b7056a 0x3c0ab80d90212 0x1ac13b82790106 0x25be1ba829f0532) (w 0x25ba0bcc0bd02f1 0x25be1ba829f00d2 0x24d400781f7140d 0x27f405e80d901c6)))) (q (q (q (w 0xa5a4bbc37500d2 0x25ae1ba818312d6 0x25ac14ac29506bd 0x11344b5c37512de) (w 0x141c40b8821044e 0x11fc245853f0f2e 0x281e39485ab0a9a 0x5d44bb86591146)) (q (w 0xc1232cc81f0e52 0x1bd4343866102f2 0x19644b581f7140e 0xbc43948175103e) (w 0x38c1ec417986ea 0x1a44fe829b01b2 0x290c0c1429b86ea 0xa4c1af43d986ea))) (q (q (w 0xdd44b7829b07b2 0x38c4c2800e8537 0x5e21ecc37501b2 0x113440b417992ba) (w 0x196623f848b0a0e 0x208e29a89d91045 0x14542f1867b0d99 0x7ac287855f0002)) (q (w 0x19842c885bd0602 0x1bc434386e30e02 0x35406284570e12 0x1bac37786f50982) (w 0x16ac45288a10a7e 0x207a28ac5b305e2 0x122c40b847f1046 0x206428a8483103a)))))) (q (q (q (q (q (w 0x14563ff8727102a 0x53c1ad417982f2 0x192c218839d0ab2 0x1bac384866f0982) (w 0x178c33d869d0b66 0x42ed86e90c42 0x354178830103d6 0x1a1c33088cb018a)) (q (w 0xf640c345db8dea 0xf66394837502ea 0xa3e1ba828f06bd 0x5e4147895d07b1) (w 0xf6638488d882f3 0x229437584570bb6 0x16cc17885ab1142 0x12dc0bc85148bb7))) (q (q (w 0x1a40bb41798fce 0x198449a81f70bca 0x5d42d586f50d0e 0x1d5c067848f0e52) (w 0x22741dc882882ef 0x5de3948177103e 0x5d40bb82b50349 0xd820bbc3750e52)) (q (w 0x1ac00781a582b6 0xdd414c829f04f2 0x14561ba8896896f 0x207a14ac3750529) (w 0x1454310c277113a 0x7dc25b8295052e 0x1bd43438661126a 0x123c39481750b56)))) (q (q (q (w 0x192e1ba8757019e 0xa4434ec15f06c5 0x188414e429186ea 0x198449a81f70522) (w 0x123c2d586f50d0e 0x1ca41478375019e 0x5dc325828f0a2a 0x1ffa0bbc75702ea)) (q (w 0x1d5c24781770bb6 0x2054393816502f2 0xada0bbc7e71032 0xfbc4108523044e) (w 0x170c2f3855d0a36 0x196c37887010986 0x1ddc06982f10606 0x274c0bbc7e702ee))) (q (q (w 0xa6c14a889682f3 0xdd4394817502f2 0x44c48c88288523 0x11fc241881f103a) (w 0x1ddc26180d313fe 0xa460bb82910537 0xc941608a2f1051 0x20740e481130766)) (q (w 0x34c4ff8483103e 0x1ca44ae87770986 0x19c2148c29102ee 0x146e0a4835713c2) (w 0xbcc45080bd02fe 0xe3c3ff80690cb2 0x1e5c19a88fc8c43 0x7ac2a988aa8c97))))) (q (q (q (q (w 0x19842c885bd0602 0x1bc434386e30e02 0x1bac37786f50e12 0x115c2d982f30b56) (w 0xbcc45080d5018a 0x153432545538982 0x206440a87270aa6 0x50419a82b68aa7)) (q (w 0x44c33088cb017a 0x120c383881d0d0e 0x154c452893b08fe 0xa443ff881f02ee) (w 0x1ddc2618a528c97 0xa443ff864b0cb3 0x175437b86328c97 0x19622eac0010426))) (q (q (w 0xa443ff864b12ba 0xac0ad80f48523 0x1794325c1870306 0xdd4041865980d2) (w 0x22821dac3b3076a 0x1b363ff865b85e6 0x5d422a82ff076a 0x33c24781770e52)) (q (w 0x27fa1dac2910eae 0x1b8e067848f0986 0xa5625b82950a29 0xa5432582930d39) (w 0x1ddc1da86cd06ea 0x5d422a82ff0dc6 0x1d5c067848f0e52 0x7544a842938522)))) (q (q (q (w 0xa4c0bb8729103e 0xa443ab86e30eee 0xa560af83608527 0x1ddc14983b586ea) (w 0x1b3414887570dc6 0xa443ab80cf091e 0x1ca43108a168523 0x16cc0bb81751052)) (q (w 0x5e640f81790ffe 0x1b8c3ab829b02ed 0x225a0bcc1790eee 0x5d41ba8291051e) (w 0x16415b417982f2 0x198446580bd129e 0x205c40e86870226 0x16fc24584830e0e))) (q (q (w 0xa3e2d98553114a 0x123c149c0cf1141 0x207c1478757096f 0x5e43ff82f302ee) (w 0x1b8c14d875682f3 0x5e60bb81790eee 0xada147c0a51259 0x1ca440f889d05b6)) (q (w 0xc9214dc1790522 0x20740e481130566 0xa3c4ff8483103e 0x1d5c06984c30e52) (w 0x5e414d87770dc6 0x1e920bbc29102ee 0x5e62a6821f0a7e 0x36451a80690bca))))))) (q (q (q (q (q (q (w 0x7261c083a513fa 0x195c10fc7090cdd 0x16cc148c8cb06ae 0xa6e3f9880b05e2) (w 0xa6c1f2813b0a01 0x60c05e81490976 0xe3c1c0806913fa 0xe0451a429b8392)) (q (w 0x14563438674856f 0x24ec0a4870706ae 0x2f422d81810aa7 0x19842d588cb0bcb) (w 0x1c1c37f86870dda 0xbcc2d985bd0dfa 0xe3c1c0855d1026 0x188614d89590392))) (q (q (w 0x2f42f2851b0301 0xa6c4ac88128a37 0x3640bc41c98392 0x52413581810532) (w 0x1c24337835706aa 0x16cc17988cb0cae 0x72417985b30a36 0x5d41c782b70c42)) (q (w 0x204a0bcc1770702 0x72642c88390bb6 0x5dc1c0817907c1 0x5e60bb83811302) (w 0xa661c086590749 0xa5a14dc04b04bd 0xa641f042b784fe 0xe040ba845505fe)))) (q (q (q (w 0x72214cc17902ee 0x1bac3848663135e 0x59451d82f10b56 0x1c11282b68393) (w 0x60c0c380b701ea 0x7244ac83af00d2 0x7261c0845505fe 0xf8228dc5d90001)) (q (w 0x5dc1c081750392 0xbfc20e829902f2 0x5e40bb83810b52 0x1a40a481828393) (w 0x19bc1c7895906ae 0x1ff432b870907c2 0x33c17985b31196 0xa640e487530fca))) (q (q (w 0x5e40bb838102ea 0x1c01582b68393 0x60c0c380b701ea 0xe041d484f300d2) (w 0xbd410388b4856f 0xadc1f043a985ee 0x5d422a82ff0532 0x7240bc81770702)) (q (w 0x72626189ee82f3 0xdac51a8a3902f5 0x130c44d429982ee 0x10763028078856f) (w 0x11ba288c40d0a21 0x14a22ecc4510202 0x5e43c645e5881a 0x18160bb8a390392))))) (q (q (q (q (w 0x291c3a584c311fd 0x5e40bb8605091e 0xcc43a542998532 0xeb446583e3019e) (w 0x1a1c3b9878d0cc2 0x1e1c3ba86f50bb6 0x72438787790efa 0x116c33088ca8bb7)) (q (w 0x1dd437a8a530d0e 0x259c40946058f0e 0x130c529880b1012 0x176c23f84830c0a) (w 0x18164eb85be8bb7 0x176a310c44d0105 0x5dc0ba81790532 0x5e615e827a82ef))) (q (q (w 0x93a14cca4510b9 0xfc08b424f8082 0x46e01f811a822f 0x41a08cc03f0231) (w 0x111c26f4107806e 0x112e221844a89bf 0x122205c03b0815 0x111c26e4049806a)) (q (w 0x1126224857889bb 0x8ea1fcc3e707f1 0x12a41fe423b8072 0x15e624789dc87fb) (w 0x17ba2ecc4850bb1 0xfb428745db806a 0x17be01b88b68a1f 0x2325c335144d)))) (q (q (q (w 0x178400045e38bc6 0x8e2f480228003 0x1e22f0c60300f1 0x181c03c45e98bfe) (w 0x25e305809680f3 0x10c2059c60d0165 0x1b442ad44318d36 0x17fe37285908ab7)) (q (w 0x2ca2c8c6e70b21 0x1c242ad40b38e12 0x180e37086de8ab7 0x1ad204bc6e1012d) (w 0x1b2c01146078d96 0x182e37f86708047 0x19522ffc6ff0bfd 0x1bdc360460d8d0e))) (q (q (w 0x18e637b86388cab 0x17e22f4c6f70bd1 0x1be434545f98df2 0x146e37c851a8cb3) (w 0x1a42330c6f90d29 0x1ba430846638dd2 0x18d637486348c23 0x231ec6e90c79)) (q (w 0x1b1c03c40018d8e 0x10c6363843080f3 0x17f22fac67b0be9 0x19ec30945fd8cf6) (w 0x189633d86248c27 0x178a337c67b0cf1 0xfa420545e38cf6 0x10c007440b888a)))))) (q (q (q (q (q (w 0x19d6396800e8ce3 0x3a33cc719001d 0x1cf4007467b8e92 0x1a2e398800e8d0f) (w 0x3a348c71d001d 0x1d1400746958e82 0x1a7639c800e8d37 0x84a35ac5b31329)) (q (w 0x22d431986970ada 0xbc4187463393f6 0x1b1e17883108d83 0x16f426285b10d2d) (w 0x15943d246cb8b86 0xbd417b88b48d9b 0x1b7e1db83668da3 0x1b863b184911081))) (q (q (w 0x1b8e3b584911095 0xc0c372c89f0cc9 0x1d8a373c2f10d8e 0xa7a374c8690912) (w 0xa7e200802f0ae6 0x1b22200c0530105 0x9740a046ef8c12 0xc4c07c825d827e)) (q (w 0x157c47b46f1846e 0x1a414b46f78596 0x2e408d46f986ea 0x1f417546fd8346) (w 0x1bfe45d813485d7 0x1c262c985990fc1 0x1c66335860708e1 0x173a1f9c3f308c9)))) (q (q (q (w 0x17641c7872989b6 0xb341e4472d939a 0x1d1616b83c88e63 0x191e0a7864704e5) (w 0xc0a3a4c0cf0605 0x37c34a4823818e 0x126c4b3489781de 0x1ef44b687be9137)) (q (w 0x114c07d80b29147 0xf94172895a914b 0x22ee2cd8880916f 0x1e0a30ac6b10c29) (w 0x138c2e748d9836e 0x23fe24d880a91fb 0x24b640184ab1015 0x4c24a7c2011291))) (q (q (w 0xc824a8c037006a 0xeac4e5447388e6 0x256e19983e507be 0x3d24aec90f0601) (w 0xbcc3a440f5816e 0x25ae2ca888292cf 0x1ea24b7c22d0615 0xf624bbc7ab0b26)) (q (w 0x6fa4c0c3eb07da 0xe4c1e441bf89ea 0xe541e542c98592 0xf9c2304995836a) (w 0x10dc26449d387d6 0x137c228892108be 0x17a420e86b90d8a 0x177c35e84c889bf))))) (q (q (q (q (w 0x117c21b84608d73 0x4ca4ecc6610d7b 0x1fa201ac037006a 0x1ae2099c98105f2) (w 0x277622f86b98d7a 0x140a4f0c6d10d2d 0x25b442749fb89c6 0x282e1d6831e940f)) (q (w 0x220a1cec39d0621 0x1ac0184a1b8b46 0x16d435e89ea944b 0x6ec2f04a278b0e) (w 0x20cc39d88f69463 0x274c47b4a3390a6 0x26bc38f4a3592a2 0xfac1f3845c946f))) (q (q (w 0x37c077869c9477 0x6441ab4a418f06 0x1a6634c84c68323 0xf42521c4911079) (w 0xb5616a8a458376 0x292639b883111ed 0x23da023c04707f1 0x22d2526c70f0ef2)) (q (w 0x1f02527c6970a1a 0x3fc1ce4a518b46 0x6241ab439d85f2 0x2956219869894a7) (w 0xf2a52bc38f12d9 0x1182529c39514a6 0x10344344a5988a6 0x21445244a5b9082)))) (q (q (q (w 0x183e30785aa9493 0x29762b8856313d5 0x6c60a581b102dd 0x247a514c4851451) (w 0x8cc33c491f890a 0x297e303866a8467 0x27aa45bc37b116d 0x15540a78a618c4a)) (q (w 0xd5c058835506ae 0x93e160824e94c7 0xc7a160c52d0a52 0x233c18045298666) (w 0x23cc2e14a658b7a 0x29a6273847494cf 0xc7418f824d1341 0x18824d0c33109e6))) (q (q (w 0x1886280850709d6 0x64c03285f90c01 0xc12032c16f02e2 0x22bc4c44a6b92aa) (w 0x126c5344a6d913e 0x29c60f9827a94df 0x297e4e68a5f0bb1 0x29ae00b801914d5)) (q (w 0x29c2539c2110609 0x5c37f42b98572 0x1bfe065894907a2 0x29c63f285b30ff5) (w 0x4ba47ac32911e9 0x195a53ac46f0c2a 0x238c0974a7787b2 0x1b9a471c1b708be))))))))) (q (q (q (q (q (q (q (q (w 0xb0c2be4a79819e 0x29ee27185cf0b96 0x11ac53ec8af0d65 0x4c253fc45108be) (w 0xf9247cc31311f2 0x2a0e0e98a8185ce 0x2692542c3bd0af9 0x11442354a878556)) (q (w 0x51c05a811a9513 0x17a42fb80629517 0x92e12583248bd3 0x992546c5990f95) (w 0xc0a547c025005e 0x16f21d4c3090752 0x1bdc47b8a918b62 0x157c5484a938596))) (q (q (w 0x2a562ca880c9523 0x2a5e2ca85431019 0x16bc19b8a998f2a 0x247c47f88089537) (w 0x202424f880291ff 0x161c4f84a9d87e2 0x33c4c185bf0e92 0x23a42f589d093e3)) (q (w 0x33c4f887070e02 0x2a6c2a0892c93a3 0x165c403492d952a 0x1b4405f830293e3) (w 0x2a5630085e10a36 0x1b4254dc4d50a01 0x2a7e18483010196 0x31c0db89c90611)))) (q (q (q (w 0x2a860d4811a9393 0xd3440584af0b5d 0x2a960d78a669547 0x2a6654c8aa30ea9) (w 0x146a551c5890b79 0x11c2553c0c1019a 0x6a408b4aa98b1e 0x6a61298130822f)) (q (w 0x16ba555c6c309b9 0x15a437b4aad8692 0x239c3a446f785b2 0x121408082f1019e) (w 0x1ecc2b7880c91cf 0x22b40d3862c955f 0x139c2e785cb08ee 0x1ac439688090936))) (q (q (w 0xbc43a486571182 0x1f9439285990f96 0x27c41e18a99125a 0x158c2de462d9016) (w 0x2a7440647258b62 0x16bc47f85950e5a 0x197c46086b1119a 0x2a6406787490cae)) (q (w 0x1ffc54b87950692 0x24b43f282f10c5a 0x18b64098a8d13e2 0x93e48a824f0bc9) (w 0x203a2f2c1c30105 0x1792456c62d0a7e 0x7fc45a45e583a6 0x24b6061830291ff))))) (q (q (q (q (w 0x7fc10886d10a36 0x2a3631e85e093e3 0x2a5e0a3819d0285 0x2a6619a810f0289) (w 0xf4254ec0911349 0x2ace0dc8ab185b2 0x251a534c40d14d1 0x2a8c1804947866a)) (q (w 0x11e255ac20d0ade 0x243255bc113092e 0x43c1914ab98216 0xb7c27980831577) (w 0x293a55ec34705ce 0x15842de4a4f8a16 0x275c2dd4abf8b62 0x6a60d483129583))) (q (q (w 0x8ac10d86710a59 0x34c063875e9587 0x9840508264958b 0x2b262618a28958f) (w 0x462012c0250809 0x16d41ab41a38346 0x107431188f7029e 0x2b2e02c8268880b)) (q (w 0x2b362cb85990fa9 0x2832567c3870615 0xeb42e7852909b6 0x28361d083dc8a53) (w 0x2b4640d82d30f75 0xd0a36fc1790dbd 0x37c3c243438452 0x24bc22f4ad38d0e)))) (q (q (q (w 0x2ab2497c0c90986 0x3bc1a14aad8956 0x2b5611582688687 0x2e40d14ad780a2) (w 0x68e12383208173 0x14602883ff0849 0x12c212c22504d1 0xef418e404b85c6)) (q (w 0x1041904ad98486 0x2314333403f807e 0x8341834667915e 0x2b6e1c785ce860f) (w 0x172a56ec57d0b99 0x3244e74a85950a 0x179256fc4510986 0x2b861f283dd075e))) (q (q (w 0x2b4e3c280ef15a5 0x91c0218473081d 0x69c18e4473933e 0x23142e14ae38642) (w 0xf7c16f85e495cb 0xecc18e4ae787ba 0x10c20743b38486 0x2b9c54184f2881f)) (q (w 0x2a0e123891489e7 0xc7214dc2250535 0x3c434a43a18742 0x254049858295d3) (w 0x182436484dc95d7 0x14c08d814495db 0x233c2e14aef80fa 0x2bce053842895e3)))))) (q (q (q (q (q (w 0xd7a57ac3910dcd 0x130c4714af784ee 0x2734336859091c7 0x1ac0ad867a8b23) (w 0x2be61ba81870302 0x1042407c62d101d 0x10c20944118086 0x2bee241898e8827)) (q (w 0x229214dc2e30535 0xbcc41142fd85fa 0x229625089989047 0x293215fc03f057d) (w 0x3447a49998efa 0x13ce19784f291eb 0xa7a526c0d514d5 0x111c4ee429f8052))) (q (q (w 0x137e22384de93bb 0xbba535c2d91525 0xbf2174c2e900fe 0x2c47a42ef8182) (w 0x238e06488e285fb 0x15f247ac9d313b9 0x14c09e49dd80fe 0x12f257ec3471527)) (q (w 0x57c0c24aff82be 0x2c0e10b8a049603 0x22d227ac4f50379 0x16ba582c20703f6) (w 0x28450f447388e6 0xf41f283df056a 0xad613b82968143 0x16cc4b988cf0b81)))) (q (q (q (w 0x27ea4b9c56f041a 0xe8c1b149fb899e 0x256405489fa86c7 0x1c840eb8ae107be) (w 0x25921d1c7f30ffa 0x1b424b2c37502be 0x260c18149fb81a2 0x210a50fc89f118a)) (q (w 0x1e9a583c5430a9e 0x21fa3d3c7a50a5e 0x14e63d385430a72 0x1e923d3c2f11399) (w 0x1e42584cb070a82 0x15944464b0b85ae 0x9045814b0d9102 0x2c3e06787669607))) (q (q (w 0x22c2472c8e5025d 0x33c3b24b11921e 0x65c0974b1390be 0x2b8c1d98082962b) (w 0x2c5e19b826095c7 0x2c661668201050d 0x2c6e0db84891281 0x23da565c3411595)) (q (w 0x88c4f64b1d85a2 0x135c1bc85c693db 0xc860858320963f 0x137a590cb050d2d) (w 0x27ec18444df954e 0x2c8e2b585bc93f7 0x15a4592c4c50b85 0x2ca62b485c2964f))))) (q (q (q (q (w 0x29e2595c6f70791 0xb840bb4b2d8202 0x2cc61c883c8965f 0x11ca599c3f11375) (w 0x24544234473866e 0xf4259ac88710de 0x133c57f495d92ba 0x28c0548266966f)) (q (w 0x2cee56182609673 0x2cf626684d30f05 0x61a59fc4ed0b9d 0x11d225cc17d0972) (w 0xe3c47e4117822e 0x2d0e27684749683 0x25b25a2c59b10c9 0x2cca542c4e7150a))) (q (q (w 0x2d1e46f8b33891a 0x23f25a4c5491105 0x22743104b4b942e 0x2d362c9887a8c43) (w 0x22025a7c5a110c5 0x12645344b518b42 0x132635d84c894d3 0x1e6a35dc4991335)) (q (w 0x259434a499b8a96 0x15442a3884296a7 0x2d5e26189f296ab 0x152c5acc53f1085) (w 0x22ce459852096b7 0xc725aec53f10e9 0x3845744b5f865e 0x290e2478a4295d3)))) (q (q (q (w 0x68a388c9fd0e21 0x7340a341a3866a 0x2d8e02a808296c3 0x25325b0c05516c1) (w 0x285c325494d847e 0xdd43884b65807e 0xb8c4b486948e23 0xcd45b249698536)) (q (w 0x38c06c869496cb 0x2da60e6813d16cf 0xf225b5c5970f3d 0x10025b6c3970596) (w 0x10060a081470222 0x2dbe115821b0d29 0x21d2512c0e31449 0x165c42e4b718b2a))) (q (q (w 0x2dd6276847696e7 0x2af25bbcb3f10dd 0x23f443c4b79848e 0x2df62d0886696f7) (w 0x2dd25bfc5a110b9 0x6445314b818226 0x86411486948323 0x253e166894e94c7)) (q (w 0x2e0e06c80e30d15 0x2e1606d80e90d29 0x1a2a5c1c0e71705 0x27ec1804b8780d6) (w 0xec278873293f7 0x2c144fd403b806e 0x2ce0a880b29713 0x1f6a06bc0ad01ad))))))) (q (q (q (q (q (q (w 0xb341e841518a7e 0xc940f9835e9717 0x56c51f808283e7 0xf45b14a3f8012) (w 0x7060e0817c807b 0xc8a5b1ca77132d 0xf2218dc31b12ae 0x288c2d54957930e)) (q (w 0x4f257dcafb1447 0x4f25c6c053039a 0x1340718b8d1316 0x38c06c869c9317) (w 0x24c16384f4971f 0x97a5c8c3cb0792 0xb8c0414b938486 0x2e5610b825f05b6))) (q (q (w 0x2b96376856515c9 0x50c0a0809f057d 0x2e2417b892c972f 0x7060ab81c0925b) (w 0xafa5b1c2f316c5 0x3c0858145014e 0x2534214842707fe 0x1a525c4c059066a)) (q (w 0xfec2134b9981d6 0x2b0c4a343fb80b2 0x3ac3384b9b848e 0x231449d4671921a) (w 0xffc1188a24921b 0x2e761698940944b 0x13d25cfc06b0971 0xa42014095812a)))) (q (q (q (w 0xdc01c83148053 0x100e06988b08073 0xf2a512c04f1449 0x8744a94ba19622) (w 0x25be074896e92a7 0x114e2288453020d 0x41a5d1c3ff0a45 0xb6c15a4ba58c22)) (q (w 0x29660628a58856b 0xfdc4aa80d514e5 0x79411d43f781aa 0x29ce111830a92ab) (w 0x27ea5d3c2f1056d 0x27c630085e113e2 0x22fe3c488bf0f0d 0x29624fdc1b313e1))) (q (q (w 0x2bc2356c0c50d5a 0x2b3a52cc8d30ade 0x26ec3ac4acf81ca 0x2bc61f583e7105a) (w 0xc0232cc65907f1 0x91c58b4ba98da2 0x227c4f08302962f 0x2c763928b1c93c3)) (q (w 0x4c235cc6b913ad 0x1a6a5d5c4f10c2a 0x259444b40ef81de 0x2eb608a84768d37) (w 0x1eaa44bc8970f11 0x1e2a5d7c7fb0652 0x7ac2ff40ef81de 0x2ece17c880e9763))))) (q (q (q (q (w 0x117a5dac1bb0c01 0x1ea222fc4510906 0x13043304bb794c6 0x2eee1118ace9773) (w 0x1a525dec7850f82 0x51a116c22d043a 0x231c46e4bbf80a6 0x231454889e0918f)) (q (w 0x186e30d812e93c3 0x160a5e0c0210da1 0x133c0c04bc38896 0x7b411d4bc582b6) (w 0x1e2c06f80ee978f 0x1d1448789ac81df 0x28c60da8a309793 0x23720c7c18f09e9))) (q (q (w 0x186e0db80c90c36 0x27021aec35d02f9 0xb2c4fd4bcb8902 0x23a41e483cb05b2) (w 0x28c455849fb8d0a 0x1d22558c6d1152a 0x6d45da4bcd85e2 0x22c446f89c0976b)) (q (w 0x15b42dd44818902 0x1ac34a456d8982 0xa524e0c1870b77 0x123c2d54bcf86e6) (w 0x1ae62c386b897a3 0xdc45818b850615 0x2eea5e9c2230682 0x6ec4a04bbb8682)))) (q (q (q (w 0x168c4dc8ad297ab 0xdc411183290616 0x2f5e07c84f095a7 0xf3e0dd82d9079d) (w 0x2cd2558c2f51561 0x2ac40108989123e 0x23a42f58749135a 0x20d438387010d0a)) (q (w 0x262606788550e7e 0x2cd60db80c9025d 0x163c558802108c1 0x23a434288a1135a) (w 0x16ac37688af0dea 0x277a558c0cf091e 0x6e41e849df836e 0x2f6e17b830297b3))) (q (q (w 0x14c12f4bdd818a 0x22544fc8b5a97bf 0x105458449f9866a 0x27b61bd89ec9613) (w 0xe8a57ec1d915f9 0xdc44a943a386fa 0x23be19588ee92a7 0x2e52288c4a10a21)) (q (w 0xc4c54b958016 0x1ab617b86ac9317 0x2f4a5dec3411779 0xdd45e24bd38b32) (w 0x2be64b28af8978b 0x28fa01fc03f15c5 0xfb45274a3f86ea 0x2562218094949f)))))) (q (q (q (q (q (w 0x63a221c2c71639 0x63e1e583c90126 0x1f6a4e0cb671381 0x1042571c59b0b3e) (w 0x126450e4b1d8932 0x2f8e19489c697c3 0x8b25f2c53f1065 0xe3c398422d978a)) (q (w 0x224c48789d48e63 0x37606e8b98921f 0x1a72554caa91399 0x271a5ccc0e101e2) (w 0x2f9e3d18877066e 0x2e825f4c0f1030d 0x1b9a5d0c1b7018e 0x1ac45544beb818e))) (q (q (w 0x1be2554c1011182 0x1be6034835d86ba 0xdd40c38bc50b75 0x10f434c45bb92ca) (w 0x16ee57485ba978b 0x2ba62288b4712cd 0x2d1e1b983710edd 0x2d1c3b883750f5d)) (q (w 0x4664bf811897db 0x29ca104c2090611 0x8448f497f870e 0x8fc34a4a73935a) (w 0x2fc62c6852097df 0x26fa487c20d121d 0xdcc3c049bf8656 0x163c4504bf39012)))) (q (q (q (w 0x10343eb4bf588c2 0x7f41804bf78fba 0xc225fcc8b50da2 0x2fe45fdc0d50416) (w 0xbcc53b88ca97fb 0x2ffe14a876c94ef 0x25025e0cbc11359 0x168c5f24c0185b2)) (q (w 0x16ac37688c514d6 0x2ca62608b2897cb 0x16ac37688c517ca 0x1bd42f68035091e) (w 0x2f9624789410b56 0x29442d18ad30fe9 0x2d1c5ff4a518a7e 0x2f941cc8a510a9a))) (q (q (w 0x16643d44a51871e 0x16c421c85de95a7 0x16fc2e186671476 0x220251dc8c5115e) (w 0x1e225f2c5a30b32 0x2ffe5a38599052a 0x1cca601c96d105d 0x30163a3873712da)) (q (w 0x28ce2d185651465 0x29461c78a5117fd 0x29aa519cb291465 0xd44e98c079652) (w 0x1bb42f688af118a 0x123c4a085ab0dea 0x302e35e88f69813 0x1f1a606c14912f5))))) (q (q (q (q (w 0xe646044c0f9146 0x24420e4c098192 0x28ec30b8035026a 0x130c064839f0cee) (w 0x186c2c388e2806b 0xf4451d867e883b 0x30241cf80350cee 0x123c20e81970986)) (q (w 0xd41538940806b 0x11040324035891e 0x4d40b880910026 0x275c35785ed0c56) (w 0x130c06488dd0b86 0x192220c41d006e 0x119404880130876 0x18ac2f5813502e2))) (q (q (w 0x110438387010bda 0x107401b84c30192 0x23144eb88dc8027 0x4c1e8867f115e) (w 0x28ca009c4c30192 0x130c2e1839905b2 0xde52888dd0b62 0x5ba032c5990f85)) (q (w 0xdc383862b181a 0x130c064838f00ca 0xde5288351006a 0x5bc0a4897b181d) (w 0x122048c4c30c4e 0x1bc0cb812d0032 0x1a5c33b85f3073e 0x17ac23183e70bbe)))) (q (q (q (w 0x2ca40a4816f0c52 0xd441c7806512f6 0x16c416b84c30192 0x185c24688dd0b0e) (w 0x24433f83d1006e 0xd4401a8013090a 0x661c78a510192 0x5c40c9808b1349)) (q (w 0x64383862b02de 0x24433f83d1006e 0xe3c0098485180a 0xd4452884c30192) (w 0x22bc51480908027 0xf4200cc4c30192 0x6433f8013054e 0xb4c009c38f14a2))) (q (q (w 0xd624789410033 0x21e201bc5710b85 0x166444740658b32 0x19842608a3a8117) (w 0x13c436186c507d2 0x25b43f8409189ba 0x5c64b6886e825b 0x64e41a89e70fd1)) (q (w 0x1be038806f073d 0xe7e260857114cd 0x107643c8a2f10dd 0x160c2cc8577111e) (w 0xa1c00d85e9011a 0x30141af826b0512 0x1e344b68782811b 0x11061a8837317e6)))))))) (q (q (q (q (q (q (q (w 0x22c20ec5990839 0xe5c1cc808c8be7 0xe3c22086830c06 0x2361e8867f0c9e) (w 0x18a30bc5991069 0x1be2fe866f00de 0xd44046861713d6 0x9ac14482870036)) (q (w 0x193c1c7844106be 0x20e2046c3d10cfe 0x198230bc8311806 0x137427886c307d2) (w 0x12141cc85d90202 0x27ac00d806e8c37 0x9ac0c98289050e 0xe3c1b0835f0172))) (q (q (w 0x136c4c7406f86a2 0x1e244f380f90b9e 0x1bc1b9878d0ee6 0x23423484850c36) (w 0x2314392839f0ad6 0x19f433f86b10c9e 0x47401a801907a2 0x299a01ac013071e)) (q (w 0x130c00980190ad6 0x106c2254013806a 0x6603882af0b06 0xd603882af1785) (w 0xa1a046c2b90639 0x183445a82890036 0xe7e37d870705de 0xe7c3928bb90b85)))) (q (q (q (w 0x78c0bc85f2873f 0xd7c0a4826b073e 0xa04220861706c2 0x28c45da8c050ad6) (w 0x2bb21cfc1b7180a 0x1ac420dc5d90076 0xe5c0dd81b50df6 0x17a2225c48508d2)) (q (w 0x28d44d78289019a 0x19b430688af04d6 0x1adc359835f0bda 0x266430d858906e6) (w 0x112c3928b290b7a 0xe5c1cf84850ad6 0xf140dd81b5071e 0x156a1cfc013036e))) (q (q (w 0x175c10a85b10a26 0x18d435080350a82 0x18c2fd85f70bf2 0xa1c2c1801b086a) (w 0x1c0c30686030512 0xabc2b586fb0e0e 0x6c03142158556 0x1072225c289050e)) (q (w 0x33445581e302f2 0x123423041798182 0x1b6c00c803502f2 0x112c328864f0bd6) (w 0x175c2c386a10bee 0x1c9459485bd0cc2 0xd7c155808b042a 0x30142208617134a))))) (q (q (q (q (w 0xa042b5835105fe 0xd0c0074179871e 0xdcc0d2832d1372 0x1cfc387871f0e26) (w 0x47c23640338066 0xd448f841909ba 0x17e432a86a10032 0x6c21a80630bee)) (q (w 0x180c14482870b06 0x1c0c358860d0bd6 0x15ac37d87070e02 0xaac157848508a2) (w 0x160c20c80348037 0x193c35886db08d6 0x1b1422584dd0c9a 0x175c2ef85fd0d3e))) (q (q (w 0xd615582af13d6 0x64c1b981a50231 0x2ca401a87790fd2 0xcc4d2801b0e4a) (w 0x5e42348451090a 0xe3c08e839f0ad6 0x6ec0da81b706a2 0x1c3a019c013078a)) (q (w 0xcb40464119979e 0x194045812d02e2 0xa041c7844106be 0x247c0238130811b) (w 0x1a3445a80c101fa 0x11e24280630bf6 0x18e260843b08b9 0x81410181f9008e)))) (q (q (q (w 0x18342f58289050e 0x114438387010bda 0x80c1fc4047890a 0x247c12b851d082e) (w 0x11bc235811f0246 0x137435886410bd6 0x1b0c346864d0ca2 0x1304330869700de)) (q (w 0x114402387250b86 0x269415582ad090a 0x2e40c983510232 0xe3c08e846906c2) (w 0xd9a023c08d0ad6 0x279c18e80b90572 0xdcc3b98789065a 0xe7c0468469008e))) (q (q (w 0xe3c08e82810066 0xf140dd81b5036e 0xa543c640338026 0x6dc0198bfe808f) (w 0xda019c38f0026 0x1ccc47b406f8982 0x2f3c4cc408d905e 0x1bb4462872500de)) (q (w 0x6dc1c783970b56 0x123c00981bb036a 0xe3c14a40c18066 0x27ac2fe844a8233) (w 0x23644b687808247 0x4c0db8119025b 0x6dc1c78047071e 0x1bc09141198026)))))) (q (q (q (q (q (w 0xaac30688c50e4a 0x15ac4d286f50dda 0xdcc3bc870f0f0e 0x6dc1a880c10232) (w 0x4c1e281bb036a 0x15ac22540c18066 0x1fa408cc9eb0bfa 0x1bc39286f50c1a)) (q (w 0x123c2d586ed118a 0x48c0f9827a8247 0x11a405c835f0502 0x6ec0db8361023a) (w 0xdcc3bc81188247 0x269415082ab0246 0xec392806f0c36 0x1bb4358860d118a))) (q (q (w 0x11a42d586eb0dea 0x6dc1a8838f0182 0x4c1e281bb036a 0xa52060c033091e) (w 0x6dc0968119968e 0x48c234841a8247 0xe5c2d586eb0d62 0x4c0dd81b5071e)) (q (w 0x4b60608033091e 0xca40bcc54d0ed9 0x2e408c877312c2 0x474096812308d2) (w 0x3045a383610066 0x11c1c78013036e 0x4c0db80c1168e 0x288c5444013871e)))) (q (q (q (w 0x3242618a7e8067 0x213c2428bcf0efa 0x2164223844512da 0x4e1c7801310a2) (w 0xbf419488970615 0x302a023c7a9176e 0x306138826f154e 0x30414480630895)) (q (w 0x18340dd8bb50bf2 0x16f438085eb0e0e 0xb4c2de88f30b66 0x21bc22884850ad6) (w 0x20d42d987c312da 0x18e0b288550e7e 0x88c19480df0615 0xe1c0b287a9008e))) (q (q (w 0x11c2a18be4808f 0x203c08e806312da 0x2dda031c8790ff2 0x130c38085eb1452) (w 0x18c3c480c9127a 0x23f43f94063901e 0x166403140c18722 0xe441ca8393071e)) (q (w 0x18e0458013101e 0x2a445358bd511ed 0x123c2d586ed118a 0x16ac37688c51652) (w 0x1f941cb8399091e 0x4c39188051002 0x23dc5358a448117 0x4665488b2901bf))))) (q (q (q (q (w 0x1bd43768685118a 0x22e04580628247 0xe4409987ed0245 0x22c2d98393072a) (w 0x16ac37586b10076 0x22e031848f14ae 0x4b604580131015 0x22c09683910fe5)) (q (w 0x1114544884e8117 0x2f8c2d18894825b 0x64c2d187a48327 0xe3c045853f0a9a) (w 0x1d1c091408b80c6 0xe542d5883910b2 0x123c04588130726 0x1f5a009c01300c6))) (q (q (w 0x1bec35885d9179a 0x1762031c70711d2 0x2392045c6570d62 0x33c5e684850202) (w 0x236427808c8327 0x1bdc5e681bb1295 0x185c3eb884f011a 0x2ed41e841f3980a)) (q (w 0x1f3c33086f703f3 0x23a45e687d30e36 0x7cc2ec86b70d0a 0x18c5488b290b7a) (w 0xe644b685cf09b6 0x7ce009838f072e 0x1bfc1e889e10cfd 0x33c0dd82d90407)))) (q (q (q (w 0x29d2102c9d10982 0x80a10ac18d032e 0x80e4e884c1019e 0x156c474858d0e91) (w 0x2a442af86fb0e0e 0x1d245e0891e84af 0x1c1c38088e90bd6 0x16543fa427b819e)) (q (w 0x95c34b827b0c3a 0x81410a89a50556 0x114424289d10982 0x17343f884db0aee) (w 0x1c7c067896d0b9e 0x1f243fc87ed0fd2 0x7ce009838f03e6 0x29ac342866103f1))) (q (q (w 0x263c03186b71652 0x173c242810109b6 0x1c6c3e7896d0fae 0x81451a41f98fa6) (w 0x115457880cf0b62 0x25b40964257823a 0x37a12bc257088e 0x185c50380df8b62)) (q (w 0x28dc5948257090a 0x236c46686810e02 0x197c45488c10d62 0xe640fc8bcd0cae) (w 0x1624009838f072e 0x1a7c00c41f98b62 0x16e412b85d714d6 0x247c5148b29042a))))))) (q (q (q (q (q (q (w 0x23343018701090a 0x1fc426d86b111b6 0x195c32f865d1152 0x33c3a4896d0b9e) (w 0x1f243f687e90e3e 0x1624009838f03f2 0x7ce0f985b10b0e 0x29220fcc0130fb2)) (q (w 0x2a445948a6b148a 0x1cdc45486810e02 0x7e45e688511062 0x7cc3f98399072e) (w 0x48a060c38f0182 0x2f343e9871b0f9e 0xe642d586f511d2 0x3042478013072e))) (q (q (w 0x2fd401089e08247 0x1bb447488af135a 0x27fc2d584c10dea 0x1fa438f80cf03e7) (w 0x4c09187c90fda 0x1f6a060c0c1091e 0x267a091c5430b2a 0x1f743c887d117ee)) (q (w 0x7e629a854d0a96 0x95e0cb819b15f5 0x2c520fcc90503f1 0x1c0408c42af831a) (w 0xae645481198d02 0x150441f432d92ce 0xcdc2ca89db10d6 0xcdc4ed84728687)))) (q (q (q (w 0x105e19689a4873f 0xd210ac19b0429 0x6e2b5801b1522 0x254201ac205082d) (w 0x1214234803b0c2a 0x4b6223812c882f 0x106639f88550231 0x4c20dcb410fb1)) (q (w 0x7ce24781f2883b 0x1cdc4188851019e 0x2c6448989ac886b 0x6ec54344418402) (w 0x253c220844b836a 0x21d2220c56b019e 0x2f9c2ca845d8a5e 0x231459489e088c3))) (q (q (w 0x2524235c67f040e 0x2362236c2d707a2 0x11043df846d076a 0xc341c7880f08c2) (w 0x1cdc4188851019e 0x30420e843510f2 0xe5419640c19682 0x1cdc060832d8726)) (q (w 0x2d0420e88511062 0x21643a381f28183 0x2f320f9c0cf1072 0x1ff41cb83990572) (w 0x1f8c41c88590e8e 0x222a15cc0c10026 0x271c20ec8850a5e 0x10d61c783370b2a))))) (q (q (q (q (w 0x1104230c3b50f8d 0x130c3c684350f5a 0x1d1c15c830d13a2 0x204c0f9888f10b2) (w 0x30400987e3071e 0x1654541841c886b 0x6dc1da878c883b 0x1eb4220846d0f8e)) (q (w 0x212c15c830d083a 0x1d1c4398435091a 0x223c067883910b2 0x4c3f1881303e6) (w 0x1bba0f9c0c1071e 0x176409784dd0376 0x195c32f86b111b6 0x1d1c1cb8bcd0202))) (q (q (w 0x1144242821510b2 0x4c06087e3019e 0x1214228801a8573 0x1e341018461054e) (w 0xd426084c3054e 0x85415c820513a2 0x1d1c0f98451090a 0x204c067883910b2)) (q (w 0x3041c780130fc6 0x21643f18839065a 0x4e00980c10e8e 0x1eaa00dc59f10e1) (w 0xaf42be8be30a9a 0x25b400d403586be 0x2cfa060c013071e 0x3060608869071e)))) (q (q (q (w 0x3043eb896d0fb1 0x1943ec40c1871e 0x4c2cc888c80cb 0x2bea0f9c0130fc2) (w 0xe3c3fd81010e52 0x2eba101c013090a 0xc3407c831f0a9a 0x20441b98034840b)) (q (w 0x8560dd8c00806b 0x174a15cc39315d9 0x1d0c1c782b9006a 0x136c009878b10ae) (w 0x81459a8afb042a 0x241437a82570bda 0xe3c3f081f30406 0xd606084850026))) (q (q (w 0x106a060c93f0fe5 0x15e201ac0350b3e 0xa9c2f682af153a 0x13220f9c6f505e6) (w 0x80e5fa86bd1782 0x2122102c2f10e59 0xcdc4ed88890a6e 0x11342834257873e)) (q (w 0x23f443d42b98956 0xa4a196c38f0026 0x25b43f9803505e2 0x7cc1e84293871e) (w 0x33c2d588a1130e 0x214439b803503e7 0xc341c7896d10f2 0xe3c4b688790526)))))) (q (q (q (q (q (w 0xe4e17888a08527 0xa4c1c788fd10d1 0x106e2478b768527 0x6428f859b10e9) (w 0x26944d68bc10d46 0x22bc30189bb0d7a 0x163c17882f311d2 0x228437a86ed0de6)) (q (w 0x20c439b88510b56 0x6d401a80cf10f2 0x106c14983c50376 0xe3c47e838f065a) (w 0x106e1c78b7a8527 0x7cc22284470065 0x64c0678417090a 0x107614980350836))) (q (q (w 0x23a44578af10405 0x16ac37a86ed0d4e 0x10740db841b1142 0xa4c2288485082e) (w 0x33c0098455023a 0x164c1964035806a 0xbc425b4035806a 0x164c2cf888f0fc6)) (q (w 0xd400988910ffa 0x7ce0db81f28407 0x224458f865b1025 0x33c2478013006a) (w 0x7ce0f9878c8527 0xc3442c87470526 0xd43f1888f091e 0x204a149c03510fa)))) (q (q (q (w 0xe3c45082f3052a 0x7cc01a80cf091e 0x21643a382930b8a 0x164c447848f061a) (w 0x4c448859f0fc6 0x5ba009c203006a 0x27ca01ac1b70192 0x1bc221416f85e6)) (q (w 0x139c59b41f38792 0xa4e16989568407 0xf2c1e481b5180d 0x1bd43768685118a) (w 0x10762478878865b 0xd5a141c2830c8d 0x182430f8a27029e 0x47c15281bb176a))) (q (q (w 0xe741e583c901f6 0x1a144578311061e 0x1bd437688c1043e 0x123c00985ab0dd6) (w 0x10bc141443585f2 0x16f407d82a903da 0xd5c1aa84350792 0xe4188830f073a)) (q (w 0x87c0998685118a 0x1bac37a86ed1182 0x16cc00982f90b56 0xa945764133891e) (w 0x2aa42ec8315088a 0x1ac401d88c10202 0x2762141c469090a 0x7bc26e86c3154e))))) (q (q (w 0x2ed20cac1950ab2 0xa940da81bb09be 0xc541e583c905f6 0x230434288af139a) (w 0x2bec37586f50dda 0x40424280130b56 0x203c4da87f883df 0x1e241b983870f86)) (w 0xc5646485bc85f7 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14942159955973048942596),(9,46733606772761),(12,911225422667726542606753464367),(13,117659891892310),(17,129659803073003585993244677),(18,125358554259593),(20,125357748953229),(25,4464535452587035107398),(26,85837127776389938362400793),(27,1711436584052170797),(28,170428463505415),(29,1540348726211158023),(30,905319193217540233),(31,6899911046515465175184),(35,5030567475357463155829600143999016),(36,9740205152083120300036),(37,828757450534559877),(40,8449545644995675234437),(49,115158080335456592256753689),(50,15033368628),(55,1711436583582408749),(60,14942214005766452543494),(69,11400511223751936237593),(70,64681442446477639754694672),(72,567647815056508834670498021224019227033622),(74,24482445096286304323436550),(75,128451320029296518781566984),(80,7121289990347640987785),(89,68627115124944209421714900572740681747),(92,117658147291287),(96,1008908583326720063),(107,1703885825068828578299368362262532),(110,9150544416351278243960),(111,4237577169922159561787197415239810013039108102),(119,9297974253752610160668),(122,7822230220408129495172),(131,10256777031044749778962),(139,65289927250954462520598674),(140,69787005290381922953512973069107535878),(141,963870386419851410),(145,136901277679657),(150,1540348726211158095),(153,3691708069447567644828602737066009),(155,455615133428830169469295992983),(168,125356406153268),(183,27808540860944496162414612),(184,9408956494007268999254),(186,8154023897059201384501),(187,3570132465858263811203232050970677),(188,92369446707228),(189,17047027833),(199,6490606305352450596378669937262598),(200,427414925790610218493246707676404628291607),(201,3210116305033915269145),(202,3791261451353874138158193476230863981511909382),(208,10805829785),(209,1040432130579177622),(210,855787295844049043),(212,51513264129248584031846933647941877780),(216,85837127659277656353087508),(223,193137990638882247014594248710),(224,56826413320329801267052684),(228,4612231002366516043805),(247,168800160331001833631274062365300281778182),(248,828759099802149000),(249,517282369375169534938871618689900384337926),(252,13872775801125558984756),(257,1148541614467539101),(258,846844688030451579284428857369),(260,1387164214124421140),(266,544983937785733137),(271,3383611),(278,41210631874537498655249823196146466936),(281,69217681669002059599462444),(284,11437445230550093045801),(285,10847144907794660253730),(293,1040435979809480854),(295,8523364146486831284386),(299,9298280533164169699452),(302,65288230010875998232559764),(317,983039544587026542780024561670),(321,8376850593566936852058976729374736),(322,15033761913),(327,105015240040582),(328,36874525160252848241590292),(329,544983937786036269),(330,104466222637213),(332,1008923978503233625),(333,6789181034780523896965),(335,76170185836009530773053573),(343,10330573032681254363156),(344,102266461061291),(346,56826413392396192471875724),(347,4612235504314728464413),(348,9187491979583284314257),(351,828762947555868816),(352,1040440377788924066),(356,1441187618846269481),(362,1441187617638129681),(372,105564995944616),(373,797232803100295327),(375,15237393441090730926099),(381,614075387945955470668831662108),(382,7896030721796641939608),(387,11363649242107862163476),(394,4612235516959917588512),(397,57430765657765662059315344),(400,828762947891437715),(406,7646777931279052751056520863752198),(417,9187491976283541545046),(418,833265447134494760),(430,260006968978744334677815213729838498193548),(433,7121289991997915218074),(457,544983937114873876),(462,1396148323769114649),(463,1121523315909255337),(464,869297544769233062),(465,7121271974851029213238),(466,869299743993495686),(468,119997251088368065889599494),(473,842274297670394025),(474,104466155413661),(487,1441187619047415825),(492,1860053722890649650),(505,102762089264516543759417349),(507,30528623955077411402825733),(508,11953940561512800755716),(509,69218973125754597615673497),(510,959377234837315717),(512,4381532844222661455497714086346886),(513,1387155418165714973),(514,28682839465138519396635840648196246532548089479174),(517,179227241021511),(519,14362935495),(520,15436677319),(521,15436792007),(523,391859898503299079),(524,69789500125811069673892283026304647193),(525,140204376522815),(526,1117015858863579161),(530,6789194547778630516869),(536,1824016128436437058),(538,20106297634201758772541553767451140102),(545,63140865294125578576088808254804836358),(548,1648378493627318318),(549,1582188900332659116964603888869382),(553,10256772556582583205911),(558,15302656103),(559,12544330956260780974100),(565,53337808842543589026274314754300477446),(569,1121523314231533737),(576,30528587061584316315639828),(601,140203236122793),(603,544982287713189913),(604,846764701413179532),(620,963853891261898837),(622,23488880670),(632,12617969311019002544150),(633,7121289989798489202822),(634,193132549993065123368197554182),(635,1387138925357015081),(638,8302034751047320469649),(644,1035937872236798024),(647,31133492661725849324666884),(648,8523364146487770816665),(650,3547451),(653,14499438098204019703812),(660,846828065079548384687547932754),(668,15436906664),(681,46850487745575044143079474),(694,14020088513049668526157),(706,208915598770275),(712,302086991478316143573624832025),(733,41210631956251213171186702333485752440),(746,2028404381750012634529708617285636),(747,1751958534398509122),(749,193140408490553001469529890820),(750,163418362162067680691423854596),(751,1806001729926955074),(752,14610172612439680614406),(753,15089733908562725355524),(754,869290396399935622),(755,11400650838089163898900),(757,3449173),(758,3547417),(759,1582191373794443236556237485244420),(762,3350793),(767,1878068121400131634),(768,14462598659850004201478),(769,3481969),(770,114860497212360430954651668),(771,3514711),(772,15089787958356128956422),(773,3416379),(774,3547437),(775,563017031751663704),(776,3252503),(777,3350807),(780,3449113),(782,208915598884965),(784,631417430230437543553942134918),(786,3350811),(787,3416349),(789,3547421),(790,16711630906),(793,1393944955633994611036657415230009262867529732),(794,3252517),(796,3186983),(798,3252519),(801,3219755),(805,7010586999660439797894),(807,3416365),(809,3481901),(812,14499591243684718878724),(813,544983937383309332),(816,1769972932907991106),(817,3252551),(819,15385147558010628513860),(822,3547447),(824,4320650957624447180485462869581960),(826,900808995714924616),(828,774708206148550700),(829,139648849559684),(834,3547457),(835,1026909785281298532),(837,954852191243370580),(838,3252549),(840,810737003167514676),(841,1076457628526428294),(842,1116981777828708472),(843,1783483731790102594),(844,32039965692530637859733532),(845,74960300713637227051262072),(846,123156175143044),(852,37783433282890696774795284),(854,396363501016621075),(856,3383639),(858,4612172439626294001684),(860,56494705144215066850977510645978857492),(861,1040455223880638665),(862,12544182333624451440660),(864,1396149973036736550),(867,1396149973036736534),(869,119697676230353639839383581),(870,1026913082406707240),(871,3481957),(872,14647012061241271173124),(875,109962706493484),(879,77077839386373590229467290),(880,1008916277895307353),(881,1144024266716422233),(882,2548021),(883,279253417023684628),(884,1008923974476701785),(888,6288081818312266927601168893272114),(891,309517955927918916181304786950),(892,31739131955413126791725489957255676049),(894,117659959255191),(900,16711122996),(902,1026913077574344741),(904,544750141319921844904694808710),(906,7822230225905956069522),(908,11474271178448809017366),(914,208915598762029),(920,1441256888481456169),(922,100066833408054),(930,175926223028265),(932,1387155418031472665),(963,206718655995932),(979,11437373172956055117849),(1031,12483231802),(1041,1387141124380139545),(1058,6936818033366131671174),(1097,175926223028269),(1098,15436906617),(1100,846844682090604492249562013718),(1101,9408960997608910413984),(1102,1013405584475791494),(1103,3416373),(1104,544983936980631572),(1105,1148522370127544364),(1106,1040449724912951449),(1107,208915598770235),(1108,3449141),(1109,262466865186185459019685085188),(1110,12483076154),(1111,3416405),(1112,169328482099220),(1113,11400574281844173340708),(1114,14647012050793696116740),(1115,77076142272406910624071814),(1116,25942680003081725013854013281011702741382419578886),(1117,139104864895076),(1118,3088705),(1119,9150287657840096313372),(1120,3383607),(1121,2629943),(1122,3416445),(1123,1445724208050642973),(1125,169328750534676),(1126,3514709),(1127,3121461),(1128,37783433354950488090910740),(1129,1387164214124494893),(1130,1387137825644060713),(1131,869290396399902854),(1133,3514649),(1135,2793781),(1136,3121467),(1139,3210116305033915211784),(1140,3547445),(1141,3449143),(1142,3449209),(1143,855784546662293651),(1144,228702781046816),(1146,6896326306411350215975420320514068),(1147,262466865186185465617560240134),(1148,217894071489092187435565219848),(1149,977391630326628438),(1150,17114603710),(1151,982954919004746136508650536964),(1152,1026909235994984512),(1153,954858789118541908),(1154,206716306907221),(1155,833258850064728116),(1156,833258850064269364),(1157,544986138285875268),(1158,229256563753019),(1159,3726535070953660391469),(1160,8449401514412490408072),(1162,127008023060646),(1163,14020088513050138288157),(1164,1148541614534877334),(1165,65289410679062857581273236),(1166,1711436585125978141),(1168,12544330953511867547668),(1169,68916741666347340694356100),(1170,869292046204256390),(1171,37783433354926297895436300),(1172,828762948092846230),(1173,1396146124611698710),(1174,119997251088368065889673222),(1175,37782916756040584928665625),(1176,869295345141883030),(1177,140203706032311),(1178,1387138925356941332),(1179,136902688047257),(1180,1076461477756739720),(1181,208915598639163),(1182,1711436583582261277),(1184,544983937785921568),(1185,1040450275608436886),(1186,11806208973589176516640),(1187,8523220013705361301640),(1190,8449437548707067486344),(1192,1261056275853246471),(1193,8707705475438841536675),(1194,10847144907794660253733),(1195,544983937786036272),(1196,1148524020670529670),(1197,75262753561000464883122310),(1198,2398315447853504561184),(1199,136902687924377),(1200,1148520721666203798),(1201,136351589564536),(1202,102815948365981),(1203,1387155418434150425),(1204,5030493195932348730587519055364216),(1205,138555176222820),(1206,140202833797310),(1207,6936804533563640979589),(1208,1148522920890466438),(1209,37782658519623655907237908),(1210,67102393593621030745907350),(1211,92367299215400),(1212,846779546565206189),(1214,11585104753182225391642),(1215,6789217065776767541396),(1216,227057338966066),(1217,208915598639155),(1218,855787295844180131),(1219,21542936664),(1220,518631536622556681356593340814793451487257),(1221,55617007930405251917725829),(1222,783714856385847430),(1223,12617996333166656921622),(1224,106115691372688),(1225,169882936098924),(1226,1441187618846138393),(1227,169328750534692),(1229,109962438058024),(1230,140202632290487),(1231,127006882062505),(1232,8523265057397478129798),(1233,999917878961758361),(1234,193137688850243785514731831302),(1235,123709555400902),(1236,8191327264457341984921),(1237,869299193029795985),(1238,1387155418031357977),(1240,4612235516959917588528),(1241,4612172442925231693872),(1242,562985691509088301),(1243,968375087236694169),(1244,855785096552456355),(1245,102761941677051505598177305),(1246,968378385771602073),(1247,968378385771700377),(1248,41210530464962942217978345482055991416),(1249,972895730301067417),(1250,1441187619047448601),(1251,1040435979876753577),(1252,26598766346961997491544072),(1253,869292046472691846),(1254,11437373172956055093273),(1255,309521886043754414385807376404),(1256,4612100397977322299417),(1257,1531272257522393108),(1258,169328482099236),(1261,136904298799288),(1262,16040902801),(1263,4464508418343208984601),(1264,8458074313309425596705915132755972),(1265,25569468504),(1266,26598766324441800062976008),(1268,16020111928430140967780360),(1269,1837526927318548546),(1270,869294245496037524),(1271,4464526445387645886493),(1272,51177326554227825285614408649511403526),(1273,27808540860944495759736852),(1274,1121520017173307542),(1275,7416419876731041923225),(1276,8412539553111730233465),(1277,8782533445845597685855752194072582),(1278,66497856833785376866992273),(1280,7416419876731041923217),(1281,66497856896837421186056339),(1282,842268249215500451),(1284,56826413396899792099238028),(1285,1148524020201087126),(1286,7121289991998519304368),(1287,837765198806908986),(1288,563017031751532632),(1289,17114570942),(1290,13909408032113864384580),(1291,1148522920622030982),(1292,62870636635070971071570060),(1293,138550612820068),(1294,8523395679932774949014),(1295,1878069770264682516),(1296,17047289977),(1298,8449514104402369257605),(1299,8276064954694311554513083642109972),(1300,12544200349122673451028),(1301,999917878961709203),(1302,1062975419295572137),(1304,119686534126683053747281926),(1308,9408708775136103604384),(1310,12752183431),(1311,463042169349179571497212215443),(1312,1008905833206161436),(1313,954873080286224409),(1315,1008889887535603797),(1317,41209982844859937989801820802660958360),(1318,26599504347338682325344261),(1319,30529029751918534737313796),(1321,96725650673923516201844767),(1322,32039965692532287261392924),(1323,140202833797183),(1324,4612140932570844381229),(1325,1040454672580264008),(1326,15053106174029034176557),(1327,28412966877252667945926681),(1328,1274576973897236546),(1329,9150400305012298367096),(1330,4612235516959112183844),(1332,1148544913673740489),(1333,7707625157974313791026465851293702),(1334,15384967403578830790681),(1335,1148554809278390470),(1336,1135009372893569078),(1337,841892317212285217310381342725),(1339,4501446951832549498900),(1340,3136225745947647483926),(1341,17114644705),(1342,2810197),(1344,7121289990348245041297),(1345,1040449724912951465),(1346,1148544363917926583),(1348,12617996333166656921670),(1349,4381530368342877992108847482986632),(1350,10883930309550351187974),(1351,887310293004501125),(1352,25502392427),(1353,55616823422429918951276689),(1354,419240837358325359305714266051415610802180),(1355,7969822189595405746312),(1356,65288746528717261757423752),(1357,8302034751048125776029),(1359,119997251088368065554096134),(1360,1004420376862843026),(1361,208915598770227),(1362,5940414601067699380272),(1365,26307452958),(1366,1121520015763841193),(1367,8412553061708635938874),(1368,20106297634201758772514527222018809862),(1369,175926222757905),(1370,14020912673430744506413),(1371,968391031162069145),(1372,64382716314359581811826824),(1373,7010591510957521100953),(1374,58337423101966889293914246),(1375,208915598762085),(1376,940937193163728710173769506836),(1377,8523427179288354660498),(1378,954846687443263509),(1379,828755251310133393),(1380,102763306745121806009704468),(1381,7416406365932159795353),(1382,16710795316),(1383,6789217065776431997081),(1384,954868685662224433),(1385,99517077585960),(1386,8449437544858776567941),(1387,8449514110450958409861),(1388,1148519072331587753),(1389,17114579007),(1390,140203169136814),(1391,309521886043736399437541646361),(1392,77076142290422958602297478),(1393,16979361844),(1394,207266331271260),(1395,58337681405931763667280006),(1396,30528587061584316584075289),(1397,1657385143259897873),(1399,4381530368342878032642343640907921),(1400,12544740816812287483957),(1401,7969898772230084632712),(1402,2398342472200383283220),(1403,855787295844196525),(1404,76774906955189633609343124),(1405,4464535452587035107350),(1406,7121204404911619604625),(1407,122060556165277),(1408,8117414171977022865548),(1409,1040434329870999715),(1410,119988322805682997972582406),(1411,15302459433),(1412,15302197321),(1413,810740296265924657),(1414,1135043460841013357),(1415,9150269673679700271125),(1416,176475307679764),(1417,8412670144302153113621),(1419,9187518980838405775524),(1421,4464503914742642090009),(1422,1035951623917723847),(1424,2150128559605231365870299602108422),(1425,208915598884909),(1426,1711436585125912605),(1427,208915598516253),(1428,208915598581837),(1429,6490680591124462454579302588727302),(1430,3210116308882340356121),(1431,32071134673644622428321234520367431733),(1432,1441187618846335024),(1433,102762421292397422382063641),(1436,941353488532947089),(1437,69823915520289693616095378),(1438,16980353052),(1439,17114521790),(1440,17114603583),(1441,140202229817542),(1442,125908309475412),(1444,1135032458745028649),(1445,1148541612319703174),(1446,16711942268),(1447,136354810757204),(1448,136353737015396),(1449,74960300677599633200939128),(1450,125357748330537),(1451,309511609325692407407106564116),(1452,125357748330568),(1453,15302459513),(1454,15302656121),(1455,869299193969451174),(1456,65289410679056260041703569),(1457,4501446951832549498916),(1458,1148518521636069520),(1459,9150314730021503279224),(1460,5030493192607359946244923663122552),(1461,136900472635432),(1462,175926222970927),(1463,9150616477794412150904),(1464,16711942244),(1465,16711942228),(1466,140202229817494),(1468,69822587350213336656715910),(1469,140204377096312),(1470,17047527508),(1471,15369764948),(1472,1148536666665181337),(1473,729669461565677652),(1474,9150400301163202388088),(1475,64079451742694310860136532),(1476,567041827403446286853348728966),(1477,1441187617906696224),(1478,55616823408919120069165201),(1479,1008895387510186133),(1480,6490564211461995222667346533613574),(1481,55617340003333672759754888),(1482,55616971036922052972101768),(1483,7969822202789545296020),(1484,1008923425392271509),(1485,69823915515782244624121992),(1486,544983937785896992),(1487,6936754982421794029701),(1488,2398355982999265452057),(1489,1062975419631042693),(1490,14647102120587623063570),(1491,4612235504314862706717),(1492,119997251088368065553940484),(1493,217903744187065304816707338248),(1494,999917878961954963),(1495,9297992278594801811496),(1496,15385134041711637733411),(1497,102262634897459),(1498,118477608307068424572575750),(1499,9150400302811999830056),(1501,815246651652546713),(1502,68915450200581002192322588),(1503,65288783422205408773832849),(1506,32947139713123221504540700),(1507,10847144907794861588519),(1508,25692072022792768911081497),(1509,12544240881519320178708),(1510,1387155418165714969),(1512,206716306890777),(1513,69822365980275053864099960),(1515,12618253038345417039942),(1516,1441187618107924497),(1517,169328347611155),(1518,169330495365139),(1519,55617081717386495296479377),(1520,8523409194030191943830),(1521,1040435979809628329),(1522,12147687524),(1524,66498779238544706290942085),(1525,2287643992258494275606),(1526,851283137400242204),(1527,74960153085638142573183096),(1528,13134568224770857787428),(1530,102763159175672818578137108),(1531,7416487432919978786868),(1532,983017480915911197966488092676),(1533,1387155418031431685),(1534,983017481616946023962465419270),(1539,7707625160090007762328361745235974)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2442044,get4 s2442044 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2442044 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ec2220c2930f65 0x4c22081330526 0x11061b98387091e 0x1a1446281f317d9) (w 0x1bd437681b50eea 0x1df43c388bf0266 0x11043b987790e1e 0x4ce17d82ff0026)) (q (w 0x1fec1b984351021 0x215c41b878b111a 0x2732099c1330e86 0x19fc46088c51546) (w 0xb4c2b583c90cfa 0xd5c01d819483e7 0x182c457860706aa 0x1994335844707da))) (q (q (w 0xbe41888a5f0b22 0x121422884690202 0xedc18e41958b66 0x6660cc84dc85f7) (w 0x10d63ee8b2d0fed 0x11063ef8b2d0ff1 0x2f345b688a90831 0x11863ef88350ff2)) (q (w 0x2f343e987cf180d 0x230447488c50072 0x16ac37586f50dda 0xb2c55840398026) (w 0x1f243f4871f0fda 0x4c1e484610072 0x1f7c5e687f88073 0x3fc340846088db)))) (q (q (q (w 0x1fe42368a791152 0xe2230c0130fbe 0x1bd434283cb036a 0x4c230848f0b56) (w 0x4665b681188073 0x301c36484dd00c5 0x4c5b683c90c12 0x22a4340811880c7)) (q (w 0x118653c8bcd01fe 0x1f6441888510e6e 0x84a236c0130fe6 0x9ec51844c98aa2) (w 0x6d442a82cb180e 0x278213dc0cf082e 0x261c4a8802110aa 0x1a0430c848d14da))) (q (q (w 0x287c260889f135a 0x2d4a26fc0cf0cfe 0x7a445a880f0022 0x2a7c5ee874912ce) (w 0x1f0c20c8a311152 0xf2444981b50596 0x20d442a80130796 0x2d4c45141e98e7e)) (q (w 0x27841db80110416 0x26b44b38b29101e 0x7a433f889f118a 0x21bc2738499175a) (w 0x1cfc41a8855019e 0xf2c13d83c88023 0x278213dc8350026 0x19fc44f88af14e6))))) (q (q (q (q (w 0x12144e884c104f6 0x20d439f87890022 0xcb2008c0cf10aa 0x1f7c0fc832d8026) (w 0x7e63e9871b0f9e 0x1ea453582471311 0x1d1426081b50596 0x137c4e883cb0792)) (q (w 0x1cfc0088847091a 0x14940098855106a 0x13be27785ce8833 0x2ac2289c5b314ed) (w 0x261c16583cb036a 0x4c247851f92ae 0x156641b88570e86 0x21ba0cfc19f0781))) (q (q (w 0xbcc3f244418882 0x150443a455b85e2 0x2cb4434455f9082 0x16362da86b88af3) (w 0x16463f9839310f1 0x214439b851f10f1 0x16d620e80131062 0x2f422e2c8c70795)) (q (w 0x176600983cb117a 0x54a2f4cb1d08ed 0x2ca407f80fb14c2 0x189c4628311006a) (w 0x16242d885b31182 0xf2c2e2867d0cfe 0x215441a888d0986 0x17640db80130ff2)))) (q (q (q (w 0x17a423e4035836e 0x285c2bd85cc81f7 0x27c13341538106 0xedc0b8409f851e) (w 0x16cc457880f1452 0x130c1e585c50cfe 0x3240db8013111a 0x2b2223ec1b70bb2)) (q (w 0x15e43ec45c58192 0x10d621a886c8af3 0x18722bcc5790fe5 0x230446283110b12) (w 0x221a2f4c67d0cfe 0x16642d188810a5e 0x17de2d188950be7 0x22042fcc541108d))) (q (q (w 0x1aec2fecb5b0bf7 0x139c2d185990bee 0x21ec19685aa8bef 0x21e441888510e6e) (w 0x16642cf85f7083a 0x225435d8b5a883b 0x137e26f88468bef 0x20d43c4801103d2)) (q (w 0x7a408a80fa83d3 0x1f7c01c847d0832 0x45627385b7083a 0x1f6c0f4c5410fa1) (w 0x181e2a087ea8833 0x106406786e70fea 0x277435d85af062e 0x172c07c82c30106)))))) (q (q (q (q (q (w 0x126c4fa81a70086 0x4542ca896d14de 0x45620e801309ce 0x11ca0d3c52f10ed) (w 0x150c3d181a71506 0x21e42ca887508da 0xfe208ac41d022a 0x434786370992)) (q (w 0x2fd457880210bc6 0x22bc16989ad12a2 0x1bd437688e90bda 0x16ac17a82f70982) (w 0x33c25b895713a2 0x169c01c851703f2 0x16dc08a85a9091e 0x10740098455023a))) (q (q (w 0x45638487de8003 0xbde3fc85930ff5 0x211c2cd85411101 0x27d407d8be1111a) (w 0x45417b8a7901f2 0x25ac44640fb89ce 0x10662c988ba862f 0x2d243d54317862e)) (q (w 0x11b64468849073e 0x1aec23685930bf1 0x4c27380fb150a 0x418b8517083a) (w 0x21ec2c9887881f7 0x3ee00080fb08db 0x13263f0859b02a1 0x1cec41988530a3d)))) (q (q (q (w 0x17da2d3c48f0026 0x13242ac859b09ce 0x16d407d841d0002 0x407d85a90992) (w 0x8b41ae4001883a 0xf240ea8069058a 0x17a434d83b512e2 0x65408087c3101e)) (q (w 0x4c3fc813303e6 0x443787410b6e 0x16643c485a31102 0x4ce2a187a881f7) (w 0x16642d1888117c6 0xb4c02387c2845b 0x1c1c34283c90e8a 0xedc40785b30c3a))) (q (q (w 0x1e242f980fb045a 0x2c342288485125e 0x16642d1886f1102 0x16dc0008013023a) (w 0xf3c0da8062808f 0x4c08085e90796 0x165429787da80c7 0x1e4207dc0470fbe)) (q (w 0x1f741cf81238246 0x1f6c03187c901f6 0x1c6c3e987cf0b2a 0x402387d70fbe) (w 0x1c244b1404780ca 0x11e0238063822a 0x1964358b2d0fe9 0x11f413d801109bd))))) (q (q (q (q (w 0x441a803910de 0x462db804705fe 0x1ccc427882f08c1 0x10d201cc0130fe2) (w 0xbfc2ca80650a5e 0x188425980130002 0x12fc2a087eb0956 0x274439087930ee6)) (q (w 0x11442428b2d125e 0x1942b285430072 0x165402380010026 0xd0c3d040398022) (w 0x1962ca886b0a86 0x227415c85371085 0x1cf447e83bd142e 0x27442618785097e))) (q (q (w 0x278207dc595090a 0x1d145e4867f040e 0x3ec43f839f0f4a 0x20cc42989d10982) (w 0x105c24285950026 0x3ee067800100ca 0x45619b8ad915b9 0x18b457485090a25)) (q (w 0xcdc4ed8115076e 0x1e6a08ac451019e 0x1b34551422d8a86 0x195c37d82090e92) (w 0x45429c4209819e 0x3ec00080650b2a 0x10840128428822b 0xc7c2d6822d089a)))) (q (q (q (w 0x2a240a980f9080e 0x173c26d84eb08de 0x11442ca8455147a 0x13c2012c39f090a) (w 0x1a5c07e86630816 0xfdc28584c1149e 0xbcc289816f1302 0x941db862d0b66)) (q (w 0x824358812d0a82 0x3ec08a8525073e 0x1942288485082e 0x400885950072) (w 0x21d2008c047019e 0x7dc35a4025834e 0xedc50b8ac70c5a 0xcdc01289c7048e))) (q (q (w 0x21d42b285430f46 0x15e443c87390b2a 0xbfc00080130022 0x21c2008c047019e) (w 0xbdc2208b2d0b26 0xb5c024402585fe 0x17d40db8135078e 0xe60098a270b1a)) (q (w 0x3f40a688f5131d 0xd5c286850b1156 0x1a0435e803907b2 0x87c35888db119a) (w 0x195c32f88a907ee 0x2144b382f315d2 0x23f41db8a17101e 0x11c0128317019e))))))) (q (q (q (q (q (q (w 0x21543a0873f0026 0x12142288011106a 0x44236800110de 0x95c2a187aa8073) (w 0x4c0238025062e 0x4400080390b26 0xcb2008c01108da 0xcb2012c001105e)) (q (w 0xf2401282830fd2 0x1ac4342812d0076 0x1bac37a81b50376 0x123c00985ab0bb2) (w 0x1f5a012c0110002 0x286c3f0401b8036 0xd40f7403995c6 0x1d0c42b88370ff6))) (q (q (w 0x6dc2ec40358b52 0x1f4c3e787c903de 0x6c01a859f0e36 0x6e0088001004a) (w 0x33c24783930fe1 0x9600080110036 0x105c3f487ed0a3d 0x6c0678025165a)) (q (w 0x6e008848f0026 0x168c012c53f10d5 0xd600880010fae 0x11e444859f0fb9) (w 0x1cec41988530659 0xe40fc85ab0b46 0xca032c48f0b52 0x198c361840b09ba)))) (q (q (q (w 0x2f2c4e986970cc2 0x1bb445784510d7a 0x24457d40fb8b56 0x4b455f80fb023e) (w 0x1bb40da86b1118a 0x14c42d585d90dd6 0x25fc3e24091891e 0x153416987ab175e)) (q (w 0x3ee2cf878b0792 0x4400d853100c9 0x3ec17e80ee81fb 0x1bd40db87ab0d0a) (w 0x167c2d585d90a9a 0xc342478013023a 0x140422684b481df 0x135c2e48a170a06))) (q (q (w 0x11c123852b11fa 0x16a422a811d01fa 0x15343c887e10e3a 0x17640db8771035e) (w 0xd4032809101de 0x1f6400080110036 0xd4032809101de 0xd600d80110002)) (q (w 0x1ccc427882f0a3d 0x4424780010026 0x1244e44047806a 0x2d8c513858d0bea) (w 0x248428c85470a3a 0x1ac4466812d15e2 0x19632b865f07ee 0x23140968af1180d))))) (q (q (q (q (w 0x1bb40da86b1115e 0x255c2d585d90dd6 0x4c22a811d0ab2 0x196c5074091891e) (w 0x3be1db83bd077e 0x22b44b382f300c9 0x2d6c20a80ef010a 0x115408e88fd076e)) (q (w 0x169c2db8451091e 0x11c20b80910b36 0xd4000801b019e 0x16a401a85b50022) (w 0x168c44040018022 0x6e292857c8023 0x20e442c87470231 0x4c53c80ff0002))) (q (q (w 0xd65e688a90d02 0x4c3a2846b1791 0x441c88590e8e 0x276c4254047819e) (w 0x1ff43d683370a82 0x221443e8035008e 0x16642ca88910fc6 0xd6000888f0b26)) (q (w 0x1d1c448832d17a1 0xd4000883910b2 0x167c28f87e2808f 0x4c01a848f008e) (w 0x441c88590e8e 0xd7c15e85d28003 0x2640c040138772 0xb8c37c4035830a)))) (q (q (q (w 0x23fa023c083113a 0xe3c0b840658422 0x1a0409783cb0202 0x22c432f88a911b6) (w 0x443185a50fbe 0x124c48c409190f2 0x218c07c810110de 0x3be46186c68133)) (q (w 0x21c14440fb8796 0x7f432285e104ea 0x2fe454883970732 0x1f7c05f80fb13aa) (w 0x193c44f88c50b4a 0xf444f2867f002a 0xd4404882d30ad6 0x218c41a88550e7e))) (q (q (w 0x21e404c87c3111a 0x25a00ac0010ff2 0x2a54455843300be 0x7f41058129017e) (w 0x22c454883970732 0x170c3ef80fb13aa 0x1a0c44f88c50b4a 0xb4c2b583d10cfe)) (q (w 0x223443c8099002a 0x20d443187c30ff2 0x56000873f10aa 0x227c469859510bd) (w 0x2b4417883d10cfe 0x41e187bb0faa 0x165c3f7405f8b2e 0x42cc805f010f)))))) (q (q (q (q (q (w 0x16943ef4015802a 0x21e41c8809901f6 0x17e00088630ff2 0x1eec3f789b510c9) (w 0x203c02f85970002 0xb1c5184015802a 0x17e33e8bf90792 0x2a52048c0ef1125)) (q (w 0x24204bc9d50416 0x218c2d287df0836 0x21e43e180010132 0x227c02f40ef8ff2) (w 0x199446080bf0196 0x17e08087a70dce 0x12fc2ca8a5910bd 0xbc402f885b1136))) (q (q (w 0x2134397882d0faa 0x2d042cb81af0002 0x27540fe809680bf 0xa2c0f38274812f) (w 0x16f406f843f0512 0x37e392856b0b86 0x22a432986810e02 0x180432180970cba)) (q (w 0x6ec0da8397078a 0x25e39b88511062 0x244449811f1621 0x17c3ec80970123) (w 0x1eea02fc59906a2 0x402f80978b2e 0x219202fc001010e 0x402f80fd8b2e)))) (q (q (q (w 0x44da80fc80bf 0x203c0438001012e 0x54077800100be 0x17e0f285d4802b) (w 0x21e18180bf17f1 0x3f6000859d10c5 0x3ba08ac20d13a9 0x218a00ac0150b26)) (q (w 0x46600080ef8b4a 0x21a094c001169d 0xb4c3e140878da2 0xa1c1558a30826b) (w 0x1a1430683d10792 0x15bc55a8a9f0e0e 0x112c1e44153841a 0x194c340828707a2))) (q (q (w 0x4d40a9865d1152 0x20d442a873f061a 0x4643ef820d0ade 0x4d644683510f86) (w 0x203c2d98993132d 0x1f7c106856f026a 0x22043e1888d0232 0x3f607e80150252)) (q (w 0x217c1cf852f10c1 0x3f42ca800110ba 0x5607e8597002a 0x3f400a800116d5) (w 0x3f62c987aa802b 0x4a649d88cf1195 0x1e2205cc0b90dbd 0x3ec5d081af1536))))) (q (q (q (q (w 0x26424984e715b6 0x22c204cc00110c6 0x26443c4135818e 0x2663fc81190fbe) (w 0x54e26a89650b75 0xad443c8741113a 0x69434a806b044a 0x1ea400a837512ca)) (q (w 0xe44407800110c6 0x2c94535416f871e 0x1a0438083d10dee 0x1e2406388b11152) (w 0x1cfc07d839902de 0x5c6446883510aa 0x19f40c2cb2b0b79 0x199446085b3118a))) (q (q (w 0x5bc0a987a7101e 0x6dc0da878910f2 0x1cfc00a8171035e 0x4431883510aa) (w 0x4643ef888d0202 0x16743fc809910de 0x18ca04cc00110c6 0x79c2aa80af0196)) (q (w 0xd5c46589970b7a 0x87c44f88c506aa 0x16cc1e5867d0cfe 0xedc5bd40af85e6) (w 0x1cfc14080af101e 0x4643ef883510aa 0x5404c841b111a 0x1a04380818482df)))) (q (q (q (w 0x5c62d988cb1152 0x87c33e86fb0309 0x1a45a541858b66 0x6141ab814902fe) (w 0x16cc1798171017a 0x21e426a8153101e 0x6bc0db81b50f12 0x4643ef841b02de)) (q (w 0x1d0439f8015111a 0x4431883510aa 0x4431859d0132 0x4660008acc8133) (w 0x2b6c37380f913e9 0x4643f7885d09ce 0x21720a9c0990002 0x23043d3838f11fa))) (q (q (w 0x54c42d88b10cae 0x26400081190fde 0x20f4299885e82a7 0xe7c4ed859510c2) (w 0x2643cf833710ba 0x54e0a9816f8002 0x2b143bf820310b9 0x5c6000811d0232)) (q (w 0x226c33284bf1219 0x6bc08f885d0622 0x5c44078391015e 0x54140811905e2) (w 0x20b4397884d0132 0x43f7815310ca 0x1ac5098b00823f 0x25941c781a50d16)))))))) (q (q (q (q (q (q (q (w 0x1ec481417186ea 0x23f41dc83bb008e 0x227c42e89d503ee 0x216c0b887a70cca) (w 0x11e08c83750002 0x177203dc391015d 0xd5c0f3807b036a 0x227c30589d506aa)) (q (w 0x16cc1c887a70cca 0xbc43bf8047101e 0x46456280cb017e 0x4743f7811f10b6) (w 0x213404c80150502 0x21943cf882d0e5e 0x5bc0a980bd0002 0xc200ac0990b2e))) (q (q (w 0x11e1ba806b053e 0xedc1d989c715b9 0x2642c9801480f7 0x29a429a88608133) (w 0x2e742448a4310b6 0x13f452140af8002 0xeec149890308fe 0x139c4b68013071e)) (q (w 0x190c06f40138002 0x2ed4342860d118a 0x16ac1cb86f50dda 0x4c42d848903e6) (w 0x6dc0da877f06e6 0x26d440380af035e 0xf0c3f7885d15a2 0x1eec416872f109a)))) (q (q (q (w 0x4e04c800110ca 0x24206fc3b7167d 0x1fbc3dd80af14ae 0x28c45ce40918002) (w 0x23a404387a7072e 0x1bac37a80cb1182 0x216c24485ab1142 0x1f5442e82f10122)) (q (w 0x1cbc42687ef0026 0x26400087bb105a 0x15ac1c789b08027 0xf0c27385cf15a2) (w 0x37c40385b30f76 0x442e800110ca 0x2e440340918026 0xe3c2d9831f0b9a))) (q (q (w 0xbf42b582930b7a 0x4c3dd811d0652 0x12242d586ed118a 0x4432809110b6) (w 0x15c434c40af8132 0x16cc49d88230b7a 0x231439286f511d2 0x29542e140b98dda)) (q (w 0x2b442b585831636 0x201c1db85cd0aee 0x20b442683c30172 0x231439286f30c06) (w 0x1eec24485ab0dda 0x216c05787d50002 0x443280130122 0x15ac2e140138132))))) (q (q (q (q (w 0xe5c16383c88123 0x2e62d08024815f 0x37e1f483eb08e1 0x21e043820b153d) (w 0x2c4208cc5a110e9 0x3ee07d83cb0242 0x3ec09281270dcd 0x47e5fb87d081f7)) (q (w 0xc72090c43f0511 0x16cc5574125864e 0x7d2093c5bf0b86 0x46c57e415384fa) (w 0x2e52013c005004e 0x14fc412411b847e 0x219c000876a82df 0x61604c876682e3))) (q (q (w 0xdd42f2827706c5 0x7be17988d28377 0xf241e581b314d5 0xb6416584f483e7) (w 0x22bc462860483f3 0x82605b83608407 0x8b61b0828d06cd 0xf62066c0cd07e5)) (q (w 0x94c4aa42578b66 0x9ee2cb888e84a7 0x2202141c10117d5 0x7e41e5428d8266) (w 0x87c34289fb14a6 0x26cc30e86fb0e0e 0xc02149c2f10b66 0x29ac5ec429f8ab6)))) (q (q (q (w 0xae65488b2711ee 0x2c9c15c839903e5 0x65c08342bd96da 0xe92083c313061e) (w 0xbde1f283dd03b2 0x94a17ec10d08f1 0x176c03c84090c7e 0xab40d48017011e)) (q (w 0xc14098812f055e 0x17b43d3831309e2 0x1abc46086b111d2 0x40406782f10d4a) (w 0x269c276887c80f3 0x1bc34b413188ea 0x19c40a141a98e4a 0xcd40898ab71252))) (q (q (w 0x16f2182c059092e 0x16cc49d8abf178a 0xbcc3a486ed118a 0x992194c6f511d2) (w 0x120c019432d80b2 0xd465ee88aa8687 0x2a5a05fc0bf17b5 0xd76258834d00b2)) (q (w 0x16f21b1c06b17d1 0x2f1a1cfc35711c2 0xa940498255151a 0xf2c187835514a6) (w 0x1a1433685151662 0x2cc2049c39105f2 0x9562d985bd0b02 0x198431d854d0475)))))) (q (q (q (q (q (w 0xd5415481ed0aaa 0xc3c12a867d043e 0x16fc21e839105f2 0x16cc04987070b7a) (w 0x15540b4869884ab 0x19f41ab83550796 0x95433288c10c16 0x1c1c2df85bd087a)) (q (w 0x16cc1c882f90126 0x16cc04986f482d3 0x42c5c68b64854b 0x2f7c5b243b5866a) (w 0x21da1e2c335047e 0x117a1e3c88b14f6 0xeac49243cf8986 0x183a1f4c3e507be))) (q (q (w 0x2f41e743eb8912 0xbbe0a682ee879f 0x231437a86850579 0x13456a42bd8dda) (w 0xfde268818087e7 0xe92204c34705ed 0x106e1f283df05ca 0x107602c834704d1)) (q (w 0xc22210cbf90351 0x8606a8bf50042 0xad21fdc4a907f5 0x16244504433844a) (w 0x11062d98b22886b 0x112e261848313dd 0x1082230c3990129 0x35406288e9118a)))) (q (q (q (w 0x16ac45086f50dda 0x10865ee842088d7 0xbdc1ef82e70749 0xf821d2c34706de) (w 0x104296446d9496 0x149420840418086 0x104629284128087 0xf1a209c5251129)) (q (w 0x14ac1e3446f8a5a 0x91e12383c688e3 0xf1a23ec57b078d 0x9041e3440d881a) (w 0x91612283c68483 0xf1a126c24d078d 0x250c1e342498492 0x132648a83c6892f))) (q (q (w 0xf1a26bc99f078d 0x296c1e344b38966 0x13b64d083c689bf 0xf1a160c2c1078d) (w 0x93c1e344fd928e 0x92e12583c6849f 0xf1a284cac3078d 0x2c0c1e3450b914a)) (q (w 0x144e54183c68a1b 0xf1a28ac5250a71 0x2cec1e3447388e6 0x147e50e83c68a3b) (w 0xf1a0d1c1a3078d 0x271c1e345118a22 0x14b65bc83c68a57 0xf1a29ccb9b078d))))) (q (q (q (q (w 0x2f4c1e34555962e 0x69e29281a68ab3 0xf1a292c52514f5 0x149433d40418082) (w 0x10400580030012 0x24001800b0d3a 0x16242c789ce8007 0x2e001800e8013)) (q (w 0x11d2007c11708f1 0x11444f94041892a 0x45e06984c30906 0x2112041c0030105) (w 0xc34943c78006 0x1256001864a88f3 0x25c22bcc00312b1 0xc50b457b8006))) (q (q (w 0xa3e001828e8afb 0x272a0bbc00302ed 0xc27645818006 0x163600188b689db) (w 0x17922d3c00312b5 0xc27945ad8006 0x16d60018ae689e7 0x2b822ddc0031579)) (q (w 0xc49245d98006 0x100600184008bb7 0x1c422eec00311ad 0xc29645e38006) (w 0x17960018b888a5b 0x2cba04fc003013d 0xc17b45e98006 0x17ce001898c85ef)))) (q (q (q (w 0x10220ddc0030375 0xc20d44098006 0xe9600183a48837 0x2862001c00307d1) (w 0x71c2c042e785ce 0x20a0e3c41b05ee 0xf7c159819d014a 0xace1228082814b)) (q (w 0x1fca17bc9ad0ec5 0x21a42288529040a 0x21f42d7847f093e 0x1e8a102c001103e) (w 0x1ac410283490a86 0xbdc40f86571182 0x83428b855f0002 0x43c04142058ec6))) (q (q (w 0xcd4123832c85ef 0x106e19a852a87d3 0xbf41ff82410d39 0xa6426f85110992) (w 0x210442e847f0906 0x137e4c883e28533 0x24ca1b7c36f0811 0x166c5ae45298036)) (q (w 0x157e5a6887910f6 0xa622fac3b71379 0x14d42d588750916 0x217400087630a7e) (w 0xe540d983ca8bef 0x46629f8118872b 0x26217ec40d05f9 0x16a443e85f984a2))))))) (q (q (q (q (q (q (w 0x1cdc2108b7e8c0b 0x183e2af88511062 0x27da30ac59510f1 0x15044204617868e) (w 0x21d430cc5af0962 0x21d230dc34d0b2a 0x187e3d185950a86 0x4642fb461b8c36)) (q (w 0x152c2d082988c43 0x1c0447682998b56 0x183a313c54d0f46 0x183e3df89d50416) (w 0x183c44f86ed0531 0x14d42a687a30c4e 0x21e45ae861b10f2 0x2f445bf42998c36))) (q (q (w 0x183e3b1889f0dda 0x1d2408cc11910b9 0xbc429f88750c1e 0x2dca30dc2990ec6) (w 0x1654102c875040a 0x1efc14c861b10f2 0x186e0698b568533 0x21c46281a90231)) (q (w 0x21d42d5860f0dda 0x214441887370a7e 0x183e3b1855f0f7e 0x4663078a470231) (w 0x46443c82050c2a 0xce430c41198f7e 0x2dc408c82990fe6 0x21e429d8840840b)))) (q (q (q (w 0x84210460f840a 0x1bb447488af118a 0x12a42d5885d0dea 0x2144418873708fe) (w 0x179414244218abe 0x1044210853110ea 0x81443c81190f7e 0x108630782990fe6)) (q (w 0x183c21084a11701 0x108608c82990fe6 0x44c307c1a30509 0xa6430787f28c2b) (w 0x108410288790232 0x14e402c840e8c1f 0x185429f887509ae 0x1084307810b050a))) (q (q (w 0x21e408c82990fe6 0x2d7208cc87d040a 0x1f642cc88790b46 0x131401b41198232) (w 0x8160ec8bbe806f 0xcb212bc2f904ad 0x45bf42998482 0xcb6302887916ba)) (q (w 0x186a210c61d0abd 0x1082262c86908a2 0x21d44cb88a90e02 0x7dc11182270fb2) (w 0x157c40585b30232 0xc0406180648843 0x13f43f946058606 0x188442082a500b2))))) (q (q (q (q (w 0x214439b85350a96 0x1084405832d0ec6 0x17da27ec55f10f2 0x116c465460f8b42) (w 0x1c1c33285bf113e 0x16cc049825502d2 0xb8c0d385548127 0x4642ca8b6510ea)) (q (w 0x13f443e87630842 0x15941494169865a 0xc540c481f8834f 0x6262d989b3073e) (w 0x20c439b81a716e1 0x1f642af832d10a2 0x1fcc40584fd0b32 0x2582060c1690182))) (q (q (w 0x2b942fb41698216 0x1e0c2d184c310ea 0x16945dd887910ba 0xcb43b181190b32) (w 0xad42f941a78abe 0x69434e806b173e 0xdd45c789fd0af6 0x247425f878312ca)) (q (w 0x217408c855f0b86 0x115c5d882128527 0xbc445889d501aa 0x12fc2dc85e30fe6) (w 0x25945c7855f0502 0xfbc51643158232 0x17d43f944219216 0x7942108869020e)))) (q (q (q (w 0x260c06a83011156 0x21f40608119143e 0x21d4308832d0ec6 0x2a4459486970a7e) (w 0x1f645ee8851118a 0x1cdc418855f034e 0x130c18a87828843 0x89c149855d0842)) (q (w 0x1a5c31a853f10ea 0x23a44628a911652 0x1bac37a86ed1182 0x46442888310bee) (w 0x21f42af80c104a2 0x69c3ec832d0ec6 0x15945b8429390ba 0xc5614988790abe))) (q (q (w 0xa4c43c854116e1 0x20c2bd8af68843 0xd34258835d16c2 0x1084420435d86ea) (w 0x4644b28b8f06ba 0xcb43b1887d0182 0x91a1aec29310f2 0x1fcc2ca82fb08ba)) (q (w 0x247438388e90806 0xd3418a835d0f06 0x30442e829310f2 0xcb43b1887d0abe) (w 0x165c0d3c1a70fb2 0x1fcc19a807a8527 0x14fc43a860f057a 0x1cdc3c1829310f2)))))) (q (q (q (q (q (w 0x157c06088511062 0x1ee196876310fa 0xd601a83c70301 0x259434e815b09a2) (w 0x20a149c11906ea 0x11c0e082b505c6 0xa4c112804d00d6 0x69c03d80e706ea)) (q (w 0x16dc19687630182 0x154a023c1190abe 0x16cc0c3817d097e 0x15e443e407b85e6) (w 0xe0403d80c180d2 0x1ee2af838f0232 0xa5a0d3c6e10b55 0x2f403d40c18182))) (q (q (w 0xd5433988a91196 0x16b41f2833b0fb2 0x16cc170826b0576 0x13cc3f982f90abe) (w 0x11c40f81190702 0xb84060407b871e 0x11c40f81190702 0x89c5ae407b80f6)) (q (w 0x21f203dc11900f6 0x1ec43c83490bb2 0x207c08c838105c2 0x14d4259407b808e) (w 0xd242d6887910fa 0xb8403d85b507c2 0x464023881f0702 0x3060ad83f680f7)))) (q (q (q (w 0x30434e84d106c5 0xb840bb885d1732 0x4644b2881f0702 0x10cc34e40c18abe) (w 0x16b40dd815b02e6 0x5ce08c89650702 0x6ee08c8a4113d9 0x30443c834907c9)) (q (w 0x25940b981bb0fb2 0x5941c0807b1016 0x464023881f05c2 0xb8451c887c80f7) (w 0x306023881f0232 0x27a40f0804515e5 0x125c20680f9033a 0x69c23f86e90a6a))) (q (q (w 0x16a417881af0b22 0x31c458889f0dda 0x1fcc03d87830ec6 0xdac17084090182) (w 0x116023881f0232 0x3061ee83a710f9 0xb8402288790692 0x11c40f811906d6)) (q (w 0xcbc1708a0c808b 0x11c40f811906d6 0xcec0604045808a 0xb841b580450fb2) (w 0x116023881f0232 0x2dfa060c8e91045 0x168c3ec82f3056e 0x1e0c022880b0b66))))) (q (q (q (q (w 0x4665ae855f00f6 0x217423f849f0989 0x1e0c2af85970b5e 0x11c40f834900f6) (w 0x21e42cc87d905e6 0x5ce022880b0232 0xfc423288df1195 0x165c42e84c301a6)) (q (w 0x202c03d87830abe 0x21d42cc87d9008a 0x210408c88790b2a 0x11fc2d7404582e6) (w 0x46443c8349008a 0x24c2022c047103e 0x11e2ee8243026e 0x20a03dc05309bd))) (q (q (w 0xf7208cc2e305b6 0x3400741379322 0x16aa007c40d0582 0xa12049c2a50126) (w 0x11430f4173808a 0x2ea2022c17310f2 0x5ce1d48b0501aa 0x27545948a911641)) (q (w 0x67644f88c517ba 0x71a0d3c40708dd 0x150c44241bb86d6 0xc0400e82128383) (w 0x149442c41c79162 0x2ab402241e1808a 0xa161a589368427 0x16bc149c4af0089)))) (q (q (q (w 0x4b453e8bca856b 0x12ac24d883b109e 0x165c42680cf008a 0x165442985af08fe) (w 0x2162096c2b50eba 0xd243ae8819002a 0x16a42db812d069a 0x164c42b412d84a2)) (q (w 0x150c3ce412d825a 0x1654429412d825a 0x12ac022412d825a 0x3e24f800e856f) (w 0xaee096854b10a9 0x4c2160c53f10a9 0x13340224131881a 0xcb62518044862b))) (q (q (w 0x1120ebc1d70089 0x126c022435d894a 0xea6253804486c7 0x1120eac1d50089) (w 0x135402241d183a2 0xfde2738044878f 0x112204c4e30089 0x13ac022442189ca)) (q (w 0x116e27480448867 0x112226c44d0089 0x13e4022445d89f6 0x128e25680448937) (w 0x11224cc4990089 0x124c022449d893a 0x7760ee80448927 0x112252c4cb0089))))))))) (q (q (q (q (q (q (q (q (w 0x138402244a7899e 0x72e0e580448957 0x1120e2c1c50089 0x76c02241df83be) (w 0x12b6283804483b7 0x112257c4ff0089 0x140c02244b18a02 0x1162828044898b)) (q (w 0xb9a001c32f0005 0x128417e41d983b2 0x8161a3820485cf 0x17a2023c347008d) (w 0x16cc1cf42fd8786 0x661538018873f 0x132e25181dd0959 0x111622384450685))) (q (q (w 0x1f4a223c40d1685 0xb0c00d44cd8b32 0x12c405384ae899f 0x165c1608852895f) (w 0x4b426642c18b42 0x4b42228854825b 0x2d0a160c2c1109a 0xb04046840d0932)) (q (w 0x1cc03b8075085a 0x1f4a039c859085e 0x1cc41d82bb0b46 0x1cc29f885280e7) (w 0x1ce0f0812d10aa 0x1d622681df0089 0x5141f181110bb5 0x1de24c805903ba)))) (q (q (q (w 0x20a046c4a30bc9 0x43da412d8396 0xeac2c041e18e9e 0x108a15dc3df07ca) (w 0x20417542c1889a 0x201c069877485d7 0xc26180830905e6 0x22e2211cb0f10c5)) (q (w 0x1cc4d2442d80e6 0x111603985ee885f 0x1b2a266c0730a1d 0x1cc2f044d580e6) (w 0x1386039869689bf 0x1822271c0730c01 0x1cc4f544e580e6 0x13a6039866089cf))) (q (q (w 0x175a275c0730bbd 0x1cc21844f380e6 0x13e603986988863 0x6fa27dc07311ed) (w 0x1cc51341bf80e6 0x646039819089fb 0x29aa27fc0731529 0x1cc202450180e6)) (q (w 0x13d603984f4880b 0x2e42281c073149d 0x1cc221450580e6 0x141e03989f08887) (w 0x28c20c7c073031d 0x1cc4fd450f80e6 0x154e03988aa8a4b 0x7ca2aac07314b9))))) (q (q (q (q (w 0x1cc15c41f380e6 0xca603983288573 0x7e20d4c0730351 0x1cc03c41f980e6) (w 0xd46039835080f3 0x952152c0730549 0x1cc15e425580e6 0x11ae039846a857b)) (q (w 0x24a0c4c0730311 0x1cc0ce409380e6 0xe6c04781be80e7 0xe744e6819311ce) (w 0xbcc18186571182 0x67645a84de8327 0x13820dfc59910c5 0x12ac020439d8d1a))) (q (q (w 0x120c5be4041881a 0x57c01a455f90e6 0x1646244885a806b 0x6040c3815b170d) (w 0xd8c20745ad92ca 0x161429045b5856e 0x197445486cf0e02 0x15c131452193aa)) (q (w 0x16fe2d988d08b0b 0x175e0e581df0105 0x168c2ecc53f10bd 0x72c2ed41bf837e) (w 0x177e19d83dd07be 0x17864c881df0005 0x4a2f1c2b70b5d 0x754041401384a2)))) (q (q (q (w 0x17961ff868a83ab 0x68e0d1810b0a71 0x79c287801d1169 0x265c46580bf0546) (w 0x23a41aa83c90796 0x1bac37a821f0d0a 0x132442d42a385e6 0x14e62d58a430912)) (q (w 0xb2c287806510bd 0x16cc1e483cb168a 0x1a14397882d0546 0x1bd447480bf132e) (w 0x13e2151c1bf0faa 0x143e453893b0ad2 0x14fc42f8b451522 0x1bb447488c51046))) (q (q (w 0x20b412385390dea 0x16aa29cc1bf0faa 0x1fbc1c880fb0546 0x3ee0df87d50a72) (w 0x68c3f780931689 0x14fc41e885f00b2 0x1d7c397882d0a96 0x3ee0df87d501f6)) (q (w 0x3ec151c54d0f3d 0x2ff207dc8070a6a 0x7740a3453997ba 0x17be29f888e8bd3) (w 0x17d62d188850b32 0x170a2fbc9e3114d 0x91c1d046018ade 0xe8c3b943a1865e)))))) (q (q (q (q (q (w 0x176c1ee43a38f92 0xcbc00185e10396 0x1826120800a8bc3 0x2bea307c2df0bb9) (w 0x128c48d46158202 0x186e24c84968c33 0x187611b80f91255 0xd230fc2410991)) (q (w 0x73451f403589a2 0x6942bd83b90776 0x137a268c37501b2 0x12b2163c2d1058e) (w 0x11340224621889a 0xb0c0cf404583b6 0x172c2e7857d0af6 0x189e2268b5a833f))) (q (q (w 0x6a646285390351 0x14e637a86ed11d2 0xc141fd84110345 0x684041430580b2) (w 0x124c5a143fb83b6 0x15d614085748c53 0x11da316c2af085d 0x11c03d46338956)) (q (w 0xf8a03dc33504be 0x14b6296833503ba 0x220c40684410f81 0x14b64c8852c8c6f) (w 0x1fc2bf824708e1 0x14b620d83ad0a5a 0x264419a804707c5 0x96c2dd457f80a6)))) (q (q (q (w 0x130c101425b8afe 0x37606e88628aff 0xcd41f18a990bb5 0x11e30780468b77) (w 0x43c18c89ab0105 0x176c1ea8aba8c7f 0x11c001833500f6 0x1ec121863e80f7)) (q (w 0x164251814480f7 0xc7c1ea82688c7f 0x11c03d825b0006 0x26441914003866a) (w 0xc19a825900a6 0xa4c505888e808f 0x17740238145066a 0x99a023c3351262))) (q (q (w 0x43c2ed85bb0632 0x125203dc335008e 0x1ea12dc0531322 0x1ee149825b03ba) (w 0x1ec5b785331101 0xc29680470216 0x77425185ba8007 0x211c02c888f075a)) (q (w 0xeb444740038006 0xe03d8002808f 0x1ee00185350a59 0x4f212dc2430105) (w 0x134212452d83b6 0xb6e16d8b92884b 0x50a158c2b103e9 0x842ea41438752))))) (q (q (q (q (w 0x165443742f585ea 0x2a402845bb8a6a 0x16ec26b405195ae 0x104404645bb881e) (w 0x16ec046c0590346 0x190625184268b77 0x11ca321c1db0289 0x21ac29f886f12be)) (q (w 0x16ec435852f0b76 0x190a323c9bd0b77 0x10c4d4464380a6 0xafc041863f0356) (w 0x26dc12182470c86 0x16ec0898335093a 0x16241ac40438c8e 0x52c27d411386a6))) (q (q (w 0x1f4429d84d68357 0x9921a9c469081e 0x1a44115805104b6 0x1640d1894d0822) (w 0x10c234833506a6 0x1a4212dc10f0216 0xcd4029829b0236 0x174a1a9c10f0216)) (q (w 0xd4c13e43598afa 0x2b645b282fb03ea 0xc8434889290436 0x91a13ec3350fc6) (w 0x16543ef827d0a6a 0x1f8c219835884fb 0x90c0d1807d0036 0x134115833504ca)))) (q (q (q (w 0x152c3ef435384fa 0x190c02882930fa2 0x99412183530106 0x11a4208822b066a) (w 0x10c13e804d0346 0x8ae2748aaa80a3 0x1442ca825b0fbd 0x96e29f87de80a3)) (q (w 0x7a213ec44d0855 0x1f6c19a825b0bc6 0x12c005405180a2 0x190c085807d0236) (w 0x14dc423404b866a 0x96e251829303d3 0x96c123832112d1 0x2d6a12dc293066a))) (q (q (w 0x96c1a9c5350346 0xd4a025c04b0946 0x894005425b8946 0x42c041811b05b6) (w 0xcd412d81451532 0x2d9433d425b8096 0x20c08d82db044a 0xd4e19a810b021e)) (q (w 0x223c2be84ef0635 0x96c1a981450526 0x19ea025c3350096 0xd4c18d857d0642) (w 0xb6c11282430236 0x76c0d083350106 0xcac5cb404b8096 0xc6e2038bd684b7))))))) (q (q (q (q (q (q (w 0x223c5b280530095 0x223c0ed8b648097 0x12e02587a886a7 0xb041acc02d028d) (w 0x10442518b6503b6 0x10c234833507d2 0x7a4160c04d111e 0xb0420784d70f52)) (q (w 0x7a63d4804308d2 0x1a5406e810b0285 0x2d940298335047e 0x1a5206ec863111e) (w 0xc8417d814382a6 0x223c19a8ad901ba 0x5a45f782fa81bb 0xe2a0a9c88f066a))) (q (q (w 0x2e141da830b0b3e 0xc44783350d2a 0xac41e242c182a6 0xac60a9888f047e) (w 0x130c354847f0c85 0xe2e18b84510b66 0x1445b4878901a6 0xac434a82c10216)) (q (w 0x14c19a80430a5e 0x203c06e888f16ca 0xc840a140dd82a6 0x2b640a980dd048e) (w 0x1ea4447833503d2 0x1c5430c40dd8096 0x134c26241438b3a 0x17ec04f8b390286)))) (q (q (q (w 0x11c419a89b90b92 0x223c11f8b6516de 0x5ac25c87888287 0x1ad41cf8927017a) (w 0x50c44683890b66 0xb4c133809f0136 0xbcc5b2805303ee 0x22042b3880f00a2)) (q (w 0xe3c11f87c316de 0x209444783351372 0x76c0a340038006 0x2204297800280a3) (w 0x18642fd400396de 0xc34a802b06a6 0x37419a8bb716de 0x14b2001c7a90096))) (q (q (w 0x1428b8235170a 0xe2a002c00d0216 0xea409e8863017a 0x1e2400281db0c86) (w 0xc006810b16d2 0xcd40218b6500a6 0x1ea440780dd111e 0x190442340038096)) (q (w 0xbc44084110a66 0x54c5b7824704b2 0x374001816905f6 0x223c0218469066a) (w 0x26444740038f52 0x91c023831c800b 0x2802015c7a9065e 0xcbc1d589910bb6))))) (q (q (q (q (w 0xcbc017c2470a56 0xac00288248097 0x1d9a015c0030ece 0x164128003000a) (w 0x1416f8529111d 0x2b7a015c02b0f52 0xf8a04fc4850ade 0x11c5af40dd83be)) (q (w 0xf8a023c7a9000a 0x223c1d680dd025a 0x140238243065e 0xad2002c7a90056) (w 0x11e3e1802b869a 0x1e3a06ec5950f85 0x3743e080470a86 0x78404b40478e9e))) (q (q (w 0x25e3e18047023a 0xd243c785430f81 0x1f0c2ca87c3012e 0xadc2a487b8812f) (w 0x135a06ec7c10f86 0xadc3dc85b50a66 0x1e4599412d8f86 0x4b43d885990f5e)) (q (w 0x1c5c3e080dd0f1e 0xadc3dc847f008e 0x1ef41ae87bb08a2 0x1f0c2ca87c306c6) (w 0x11e3e180970b5e 0x3763e080978a7e 0x4f63d7812d8b46 0x8ca0a1c2fb0f8d)))) (q (q (q (w 0x16843e041538442 0x5ae023854502d3 0x14c424485130f79 0xca20edc0470b56) (w 0x1f040ed86f50182 0x1ecc09e87b70b42 0x1e3c3e2816b0f72 0x4f620485ce8183)) (q (w 0x135a060c59d0181 0xc140b5c40f0a6a 0x10c23480970f82 0x1e3c02380c10e9e) (w 0x10c234816a8183 0x3043dd878f03c2 0x11a43e0808d008e 0x1eec3c781e10086))) (q (q (w 0x50a060c0970182 0x14c40234143848e 0x1e3c19a80c10286 0xfc2848ac68287) (w 0xfe19a82470642 0xfc0b5c535008d 0x1e3c06081430f82 0x50e2d087ba8183)) (q (w 0x30606e80c103c2 0x3020edc2d509fd 0x1382060c0470a9a 0x7a6593892d1522) (w 0x304110c4091339 0x2941ee40c18f8e 0x8ce1c987ae814b 0x1f0211ac57f0dd9)))))) (q (q (q (q (q (w 0x4b411942598a7e 0x8ce02380c10f62 0x1382133c43312e9 0x149c22442b18b62) (w 0x2db44a084fb15d6 0xcc1b687b50a02 0x16cc2dc84dd0f66 0x24ac08385ff032e)) (q (w 0x184436c86c30d82 0x10c427481e503d6 0xc04548855309c2 0x1a1447488c50c06) (w 0x1bd437686f31182 0x1edc38b85ab0dd6 0x3043d8804705e2 0x1dbc06280d5019e))) (q (q (w 0x115c09687af01a6 0x11a019c4c10466 0x148c3e042c18b56 0x170c1f7855d0aca) (w 0x231418081f7142a 0xb0437a86ed11d2 0x3043d882f10066 0xfe2019c12d0f5e)) (q (w 0x99c04142c1873a 0x1ed45b684fb010a 0x69433c898b068e 0x17fc2f985b30f66) (w 0x65c07c84530966 0x1844360892b071e 0x13840f181e503d6 0x1c5c5948a910aa6)))) (q (q (q (w 0x3043d882f10f6e 0x33c3a780c501aa 0xc0446280d30ede 0xcc11982f102d6) (w 0x1a1437588c10dda 0x1ebc2d586f511d2 0x11c06087b1025a 0x30403987b08067)) (q (w 0x16ac37687b70e2e 0x1ebc019878f008e 0x2a441a84033825a 0xcc3e3412d9652) (w 0x5ae22b83d88067 0x65e023848b0065 0x1ec20f1c63d09bd 0x962119c0c11662))) (q (q (w 0xb5602382678b36 0x1edc38b85350125 0x1ec402382d50f8a 0xb5c3c742fb8182) (w 0x8cc16281531596 0x65c3dc82fb0f5e 0x7843e383f71456 0x120c3de847f0786)) (q (w 0xb543e287bb0066 0x5a206ec0dd008e 0x37606e8097812e 0x19f4460853504a9) (w 0x1ef4241814282a7 0x11c2d5847f16ea 0x19f4460831101f2 0x14fc3e0839105f2))))) (q (q (q (q (w 0x11c06e868111da 0x3763e380c10f62 0x2acc5b683990a0d 0x50e47486850a4a) (w 0x2bfa0b4c3990621 0x1dbc3e384a70812 0x1ec43db8717057a 0x1f1406e87b30182)) (q (w 0x4c43de40c185aa 0x1ee42d087bb120a 0x16ac29a847f0a96 0x15ea060c0470182) (w 0x30412c40dd808a 0x128c2f440c1808e 0x2cfc03a8578832f 0x3043da849907ee))) (q (q (w 0x3063e380470dae 0x120c01982670f89 0x25c3dd80c10f7a 0x91430b4033808e) (w 0x25e30783a4808f 0x1fe2060c4930c65 0x7140ea41e1800a 0x75629c8bd0838b)) (q (w 0xf7c1f283b10bb5 0x15042f1877a8467 0x9661c1803284ab 0x17741d782df07b9) (w 0x48a119c3470466 0x173a091c5af0692 0x26cc407840901ba 0x18c3f18b0b0aca)))) (q (q (q (w 0x257c2ca87db0b52 0x16bc19c87c90fa2 0x1f3456680010ea2 0xee41af40dd8246) (w 0x109c05383588247 0x16ba053c4291246 0xdac01942678672 0xb7e000875085ab)) (q (w 0xbee2ca85410fb5 0x372194c2b70fa2 0x54206ec32905f6 0x1f5406e87df0b42) (w 0x3743ef848f02a3 0x1b4c29a844885f7 0x1bc04a84e90b06 0x180c0c580af0e4a))) (q (q (w 0x250457d8685118a 0x1bd437686f3057a 0xfdc3eb89050906 0x15ac16981510002) (w 0x3743ef87cf0e36 0x152c08f432989b6 0x47e06e87df0a6a 0x13ec19cc57715d5)) (q (w 0x2ca41c783990ba6 0x2bc1e483d10e4a 0x1bcc34288c50c06 0xb4c2b586f50dda) (w 0x11fc23a87d686a7 0xd4c2d58905023e 0x1c6c0a887e30652 0x3743ef87cd0f9e)))))))) (q (q (q (q (q (q (q (w 0x5465d282c6823f 0x13942aa8b2509cd 0xf2416887250a0a 0xb4604c874c858f) (w 0x11ba194c2270065 0xd4e20684970c3a 0x442d4359893e 0x1324425436b8ec2)) (q (w 0x43b2438390e6 0x33c2428baa8713 0x15ac532438b8202 0xe965028694873b) (w 0x4044e684850e31 0x16540e043ab88a2 0x2d54206886a876b 0x38434343c58a8e))) (q (q (w 0x89c20e40e181e2 0x10e400f82c081e3 0x170c33382030b62 0x44a00fc8c51422) (w 0x230410f86c10552 0x1c0415c41138736 0x6941dd8a3e8407 0x89e1178032834b)) (q (w 0x67e25884af033d 0x1d9c2cd853f0ec9 0x113425a422f8b26 0xe6e25584b08583) (w 0x7a2208c22f0ed1 0x18a444241e9918a 0x167442f441d90be 0x10a62d08864884f)))) (q (q (q (w 0x16320dfc1bf0fa9 0x2d40a3442b867a 0x184c27340b5828a 0xbec3a8414588a6) (w 0x187c1fe800a85f7 0xca1fec2e7081a 0x25c1b74297852e 0x9de13b8032812f)) (q (w 0xca1b7c5590065 0x66c11542fd85fa 0x1274258418f831e 0x10ce4a980328337) (w 0xca0ddc1bb0065 0xe1c019437b86f6 0xdd61ba8032870f 0xca1c0c3810065))) (q (q (w 0x88c01942e585ca 0xb8e17180328447 0xca118c2310065 0x85c019421d843a) (w 0x8961128032842f 0xca1b8c3710065 0xa041c6437786ee 0xa7614e8032871b)) (q (w 0xca176c28105d9 0x9e401942e185c2 0x1ae035803284f3 0xca036c28100d9) (w 0x19c01942dd85ba 0x1a6034803280cf 0xca21cc9110065 0x2824019445392f2))))) (q (q (q (q (w 0x5de0bb803288af 0xca24bc5810065 0xa04174449f8b4e 0xa6e14d803285d3) (w 0xca25ac9850065 0x27b401944b995f2 0x13764b2803289a7 0xca273cb950065)) (q (w 0x2b3c01944e9944a 0x13fe4e0803289df 0xca282cbbb0065 0xa04093411b8236) (w 0x11b62368032824f 0xca283c50d0065 0xaec0194509945a 0x46608c80328577))) (q (q (w 0xca286c28115a1 0x25bc019422d845a 0xbae14082ea8a47 0xca009c2810025) (w 0x134401945278b5a 0xa06140863689a3 0xca16dc2db0065 0xe940194425884a)) (q (w 0x3c60788032874b 0xca0d2c1a50065 0xe2441040338856 0x10cc04d829c8713) (w 0x89c11187a48137 0xa761c4885e844f 0x1f9c3f780010ea5 0x1d6c000883c8713)))) (q (q (q (w 0x1da400088648857 0x41608281688867 0x64a0b4c59901b9 0x2fc41834529819e) (w 0x1abc35588e90d9e 0xc1a296c20d0ade 0x2ccc2c7858b1166 0xfc4067820d0a5a)) (q (w 0x13942aa43078ade 0x119446f8bcc8a5b 0x2f32298c0cf0986 0x280c27f408b8116) (w 0x175227fc4dd16ce 0x1e120f5c1eb0a06 0x1e3212ac59504aa 0xd243a587770bf2))) (q (q (w 0x9562d48255069a 0x1db2281c5950f09 0xfea12ac2550a86 0x95428145338586) (w 0x95429a878884ab 0x354266816a8a07 0x16ac45086eb018a 0x16aa266c4c105e6)) (q (w 0x166c3c245478a72 0x95429f87888a93 0x5aa2a4c5490aab 0xbcc49d801d03d6) (w 0x1dd418485b31196 0x1de429c86eb08aa 0x1bd44748bdd0e1e 0x1e1c37688c51652)))))) (q (q (q (q (q (w 0x15243c582550f12 0x16e42a5801e82d7 0x13ec1ec83d115d6 0xe640a284830a02) (w 0x794360892b020e 0x71c06a81eb0892 0xbc445889d516da 0x1db40b5803f0ee6)) (q (w 0x230429c811d0a06 0x1bcc30186850dd6 0x10c436c86350c22 0x2ca4270853f0f0a) (w 0x1c3c37688c51522 0x1e1c37a88e917ba 0x1e2c12a87890ef2 0x9543c4854d0a92))) (q (q (w 0x2a440b984e0828b 0x1e220b5cbdd1652 0xbf20b9c2550a9a 0x5cc3b681dd0a72) (w 0x1c3c0a287770f0e 0x1e2c12a87890ef2 0xe840bc41458a92 0x136c3c086150ee6)) (q (w 0x123c28185cf167e 0x1dd40008777074e 0x1e1c37a88e91196 0x1e240a2874b019e) (w 0x2a0a2c78d04aa 0x2baa0b9c61f05ce 0x1b640de80710892 0x13ac218818d0c62)))) (q (q (q (w 0x2ca454883c907a2 0xca0bcc56b05a6 0x15543c2403383ba 0x5143b885a3038f) (w 0x3c617080f0828b 0x5143bf85a1038d 0x13d404384de828b 0xb244ca81da838f)) (q (w 0x76e4cb820703f6 0x1bb446284f91275 0x75e0eb814483f7 0x128c0cb80a10281) (w 0x20a40008b7c8143 0x7a644f81e8840f 0x70412ac595111d 0x23140b541c18a9a))) (q (q (w 0xbcc2d9839c82d7 0x10fe21f84f88613 0x178c44285411095 0x1eb43fe83370b2a) (w 0x264c18145018382 0xbda281c58f0b0e 0xfec0a3814100a6 0x10c234808c8283)) (q (w 0x28442668b7c811b 0x212c207848709ae 0x1f8c02184690e8e 0x14fc44285b30bea) (w 0x2244280888f0ffa 0x51217bc1c10f5a 0x186443381d1022e 0x14fc44282f7060a))))) (q (q (q (q (w 0x10c19a889105e6 0x223c3fe81c10f5a 0xbde2fa87e30a02 0xcd425183b30281) (w 0x204c3fe81c10f5a 0x512182c0bd05ee 0x14ec01f43b3878e 0x212c05e82f71026)) (q (w 0x1ff40e087ad060a 0x221217bc501111e 0x223c17b83058a7e 0x14d401f42f78a02) (w 0xbcc4098545110a 0x10c42584871142 0x223c3fe81c10f5a 0xbdc2fa87e30a02))) (q (q (w 0xbdc04687fc85ef 0x151a046c1c10f5a 0x23418242f78906 0xba046c501111e) (w 0x1eb43fe832f0a6a 0x81c280888f0382 0x2343b5853f110a 0x26b2017c501111e)) (q (w 0x219c0ea874905ea 0x20e43a385170b42 0x2fc37688af0382 0x1b8c2d586f511d2) (w 0x1dac280888f005e 0x17d43f18891011a 0xbe280888f060a 0x23644285010bdd)))) (q (q (q (w 0x2c6c15782a7085d 0x706063882313be 0xbe017859b0119 0x962046c4dd0289) (w 0x166c18242078aea 0xe0c4828b7c854f 0xaf429a82450a96 0x7741fd81451052)) (q (w 0xbc41c874703a2 0x7a157c2a71122 0x1bb405e84b9097e 0x24144508547028a) (w 0x20e43a384830896 0x17d43f1802f05e2 0x5cc1ff8510803f 0x219c00f887305eb))) (q (q (w 0x14d404988130b42 0x1f8c01788390e8e 0x145c15388910bea 0x157a00fc84b055e) (w 0x2284373838f00ee 0x65c31f80bd01f2 0x212c00f8829068e 0x17d43f1802f05e2)) (q (w 0x288200fc54b055e 0x5ec182801f00b2 0x12dc5be8884803f 0xbc2fa87e305e2) (w 0xd4a00fc01f0ed6 0x14fc00f402f8932 0x5120bdc255003f 0x7c13d41978702))))))) (q (q (q (w 0xe5c340820284ab 0x4d45d088a90732 0xae41cc81f28407 0x1a043808b6d164e) (w 0x9ee150823a83e7 0x7c44783b50f59 0x1504425895f0543 0x7c447817b110a)) (q (w 0x5c41098828854f 0x22142a0884b054e 0x223c150825502f6 0x39c0a2401f803e) (w 0xb8412c83e481cf 0x14c05a8aee82e3 0x9560e8814482f7 0x19220ddc34b0375))) (q (q (w 0x6cc16342598862 0x231405783cb138a 0xa8637a86ed0d0a 0x14b2153c961003d) (w 0xd5c2e0826d0296 0x16cc339870106aa 0xabe26180908297 0xe641e880370885)) (q (w 0x1bb41508685118a 0x16a456940378dea 0x3ce07981448543 0x47e3e4811f0fc1) (w 0x23c215cc52f0f49 0x220c42f82d700e6 0xb1e3fa873b1066 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,5704785945),(1,1116993323170463784),(2,136351723749416),(4,37782916774056632907096084),(5,10872832132),(7,75263565276285953167786086),(8,136351589531748),(9,77078319114301793599070233),(10,9408974450673028759577),(12,111233572102993962720550959),(13,16040444007),(15,254),(16,102770058406576824061960197),(17,129659803073003585993244677),(18,125358687854678),(19,4340913555048982131126227610738821),(20,125357748953229),(21,16711491737),(23,11437949710127570804789),(25,1148524019999514668),(26,959370087273570452),(27,7646777925536175442990522804969478),(28,8322318388),(29,1540348726211158023),(30,905319193217540233),(31,8449451059505949515878),(32,118211795820646),(33,100616656592982),(34,999917878022185105),(35,60755643671577320943198310),(36,9740205152083120300036),(37,905329640255856742),(40,7969822186296535294088),(47,2028404381750012643538557139468292),(49,8322482228),(50,119989614136321549866778630),(51,79724056453164),(52,86321394720812),(53,86321126219820),(54,85771370397741),(55,1711436583582408749),(57,1032479774832113866773736267782),(58,999917878022512785),(59,64987179264703143416766617),(60,844301706370777174356961468422),(61,106115154387097),(65,11678236816),(67,119997251088368066158075910),(69,3468379745757912539161),(70,102815276302364),(72,208915598639149),(73,2535600812776009528177120678158342),(74,24482445096286304323436550),(75,1139516821147558041),(76,1148483880039546905),(77,4787114188440526077075617695801388),(79,309521885785477477703784570905),(80,60755643725625463669989524),(82,7121298999747529728151),(83,4624924243810037063445598772011144),(87,1441187618577834029),(89,68627115124944209421714900572740681747),(90,7969822190145161552008),(92,117662039351382),(95,169328347652115),(96,14430150806),(102,102762089264516543759458309),(107,1703885825068828578299368362262532),(110,16711581748),(111,1540279456911351830),(112,8412674653403164614756),(115,117108257234972),(119,136351589531732),(120,8449514115398290841644),(121,117110136283164),(122,7822230220408129495172),(125,954865383704789057),(126,136900472963112),(130,11437373174605322534943),(131,767606847874486693312988381202),(137,15237276347502231412762),(138,1387164214258737197),(139,37783396366882899803652125),(140,97318121750572),(141,55617339971801877559967788),(143,9298023804345707298861),(144,90673421386694209130831914),(145,1148521271623278762),(146,869299193969549478),(147,14020552418997270446125),(148,563000534916046868),(150,7708078258233902662065700428890116),(152,118761685852262),(153,136350717116517),(154,1387138925356883993),(155,7121289990349184696464),(158,2089150),(160,65288783485263501212197012),(161,1072086601833347569394869575686),(162,1277980),(165,571695147480755868290649956702293539815430),(168,1744448172930152388262226250842118),(169,794795288617486432798153039878),(180,2039860),(181,1032535084664186336395477196806),(183,136352327573568),(184,9334921797191528087596),(185,7933005268139209949286),(186,8154023897059201384501),(187,435803255473469442647319289900),(188,517290348698313159603583503091792903110680),(189,534854781291855228594036088977),(194,9408956453870396514344),(196,20771378095327450528794760276015775750),(199,53171270002046201483275128001089699846),(200,52174673558423494105301199908495392791),(201,14457078617451429223563482547464863750),(202,37782141979266044318375961),(203,106115556016156),(204,23488880663),(205,999920077985022105),(206,163421989087109479419942584324),(207,1148539965535879360),(208,10805829785),(209,8449433037409784758374),(210,5172479970909649515673737965494316),(211,11140907079),(212,1032535084664186336395477229574),(213,2150123604822501389363800002658310),(216,85837127659277656353087508),(221,1121502422637944876),(223,14227767348),(224,3434695896931025918588767390927532639186452486),(226,11678261405),(227,51176616607988650588576031630310899718),(228,4612231002366516043805),(229,12953329823),(232,10805813401),(234,309521582963632170503424385030),(235,12953329692),(236,7674714822310257369228),(237,6491133664182408696024939721072646),(238,12953329817),(239,12953329809),(240,136347495350312),(241,1328587180855132166),(244,126035128678110234067312646),(245,2008146737596386267056757635334148),(247,1387164214527172653),(248,828759099802149000),(249,126941823042827803957633030),(252,19646852498292229881921542),(253,933444572464127772216644821020),(257,309504959495693166806915293190),(258,7969862727489610219665),(259,1139541013155029181),(260,855787295843983507),(265,136902688121001),(266,544983937785733137),(267,92919806844972),(270,99516876611628),(271,3383611),(272,17114341559),(273,99517145063468),(274,92919806599212),(275,815242248974598184),(277,477433792404406302),(278,855786745417121836),(279,16979787800),(280,125905155432492),(281,1148524020469407897),(282,13909408029914639343636),(284,11437445230550093045801),(285,10847144907794660253730),(288,92919941062758),(290,96218610196582),(291,100616656707686),(292,96218475946086),(293,855784545454309478),(294,100617059360870),(295,7933005275287042408550),(297,10847144907794593128457),(298,10805780508),(299,15237573608719084118071),(300,164384102514754),(301,7969817698090406297748),(302,65288230010875998232559764),(307,136903694672025),(315,102816082649132),(316,102815814148140),(317,10847473701353783877666),(318,972888033585143944),(320,14020660528482165227565),(321,3210012722242485723161),(322,136902688120985),(326,136354744041592),(327,12819243169),(328,36874525160252848241590292),(329,16711884953),(330,104466222637213),(331,6936768498718703976492),(332,60755311598652749063069798),(333,6789163018731337588780),(334,1026937276159164516),(335,1387210952025743396),(336,136901345738792),(337,116559507824724),(338,113945870644100127183527942),(339,102816686727318),(343,1711436583582146589),(344,1783494180170465346),(345,761200156850913382),(346,16711614617),(347,16711885001),(348,125355600699432),(349,7121289990349184565292),(350,113945870481970540329541638),(351,828762947555868816),(352,74961407666921881294012561),(355,5111731784857918585053938282995744),(356,1441187618846269481),(360,9408596165900206874664),(362,106115557187628),(365,55617339998826774261727276),(366,106114751782956),(367,810731501515186228),(368,106114751733804),(369,97318121644076),(370,106114751537196),(371,968384431072108646),(372,105564995911725),(373,97318054649901),(374,864788446912315437),(375,124824727087445609443172371),(378,8449577170191120539750),(379,309521583037504722338545246214),(381,98966247776308),(382,477895938183556624260329283628),(387,37782658488106155097038873),(388,562982392571469860),(394,2072797),(395,8322482276),(397,12618469245762214223957),(400,828762947891437715),(404,125905424130092),(406,14564368585),(412,1657456061759889425),(417,544987237797503046),(418,833265447134494760),(424,6247244626905520860370820571119620),(425,93699720981958031214829621),(428,93700938467066896045236277),(430,16711885013),(433,16711885015),(437,963886878691082305),(439,56523960549531054494236716),(440,103916399665196),(442,103916399468588),(443,139100906020908),(445,106115557138476),(448,106115556941868),(451,103915996815404),(452,954868686333870134),(453,26297272838392929216307208),(454,9298010295745849294893),(457,544983937114873876),(458,1441187618846138397),(461,120960776331424),(462,4612235486722341052452),(463,4612172441275964211226),(464,869297544702009446),(465,7121271974842505527324),(466,614074782892673303347551207468),(468,14564368537),(469,26297272838396777641426969),(473,14832803868),(482,8412611580464701554729),(487,102764192359993925010366493),(492,1860053722890649650),(500,7416415369282788204646),(501,4612235524109629055001),(505,8449437544858776707205),(507,17114587351),(508,11953940561512800755716),(509,11678261401),(510,7933059328927998353510),(512,534855083523274103454310801556),(513,1387155418165714973),(514,3501320452976240419227020895364778458119012358),(516,2089183),(517,179227241021511),(518,118210990497894),(519,14362935495),(520,10201563160),(521,15301812327),(523,391859898503299079),(524,16979525732),(525,855784545856987238),(526,1026938925828833364),(528,1826975),(529,9150539907251877355541),(530,6789194545578533494828),(531,139103522553940),(532,138553834045524),(533,954873082366459969),(534,3166831053069703132748883200831401373210902534),(535,19042721724462630468452358),(536,222658218786882),(537,1135023664531472449),(538,554009280526065684),(540,8449401512213265580076),(543,3911128624575688179725),(544,208915598368813),(546,163424709612943488351884935172),(547,1148536666665328742),(548,1648378493627318318),(549,4612231001816760229917),(550,14027399313),(553,846779546565206060),(555,56826413396897592673140780),(557,14967038111),(558,14832836817),(559,12544330956260780974100),(560,1643036129143503411737708472762374),(565,2535600808545470140301020286525446),(566,5030515483991691649145728937426988),(567,13288915046),(568,15973269606),(569,1121506270660337766),(572,131403519107230),(574,140203772993638),(576,30528587061584316315639828),(585,14564384981),(586,855784545856987280),(587,106114751643692),(588,14564384969),(589,14967054545),(590,14564384921),(591,9187347846801814454316),(593,14564270233),(594,1810645),(595,1810589),(597,1827031),(598,120960776274080),(599,122060556402833),(600,122060556402848),(601,140199477977190),(602,855787295844098092),(603,544982287713189913),(610,122060556337312),(612,118210990227558),(613,990906280721260697),(615,16040583271),(616,9408681737044121247788),(617,869294245227429932),(618,14611532742963090702365),(619,108863933456486),(620,963853891261898837),(622,102815277228076),(623,1783450743219552262),(624,217710416461890),(625,1765436344710070278),(626,1841997538375368710),(627,55616823449457014810411052),(628,8449514095606007636012),(629,220459195531330),(630,869295343665283174),(631,6789217060828159877164),(632,12617969311019002544150),(633,213862125764674),(634,13903864545800483934175238),(635,1387138925357015081),(636,3911128624576359579676),(637,32039338422149743168847878),(638,1010261835289832953430967541780),(639,5030582332149313157293274827784236),(641,563009332619681812),(642,815244451823951916),(643,842266049990410284),(644,1062975419295539244),(645,968384433085423718),(646,954868679756357677),(647,114852565026835943404298268),(648,7933005282983690838118),(649,968384433085554790),(650,15302197351),(653,14499438098204019703812),(654,69217792367483099657945190),(655,8191327264457543041126),(656,37782916814578032423903268),(657,6936804533562298638380),(658,1072086601833347573243160272902),(659,4462655056206437819338353069948972),(660,1764780104669363918892026678157318),(661,855785096552456294),(664,309511609325629358112036331545),(665,131404458631321),(668,113945870567539482871308294),(675,309521583074398210485964349446),(681,32039338422143145293692932),(685,102266795630643),(694,14020088513049668526157),(698,15906668589),(706,7416383844085530919057),(712,7896161293195117494297),(735,4612172457768638652436),(738,12544348967910376710169),(746,2028404381750012634529708617285636),(747,12953436321),(748,125358553636948),(749,106114751733918),(750,106114550341785),(751,869299194305093801),(752,106115490046121),(753,16711753912),(754,69218825497756610971451476),(755,11400650838089163898900),(757,3449173),(758,3547417),(763,563016481123270715),(764,1148510821765619737),(765,136354744303736),(766,16644866248),(768,1711436584656273453),(769,3481969),(770,983017482207241834321506705414),(771,109963377418294),(772,761200156045508710),(773,3416379),(774,3547437),(776,3252503),(779,7416460409127688257689),(780,7416419872882147139732),(781,118210990096486),(783,968384432145981542),(784,990910678767501457),(786,3350811),(787,125358352507001),(789,3547421),(790,46524764860515153265428420516976394246),(796,3186983),(799,7416419872882147139734),(807,3416365),(809,3481901),(812,14499591243684718878724),(817,3252551),(822,3547447),(826,900808995714924616),(834,3547457),(835,1026909785281298532),(837,954852191243370580),(842,1116981777828708472),(854,396363501016621075),(856,3383639),(862,12544182333624451440660),(864,1396149973036736550),(867,1396149973036736534),(870,1026913082406707240),(882,2548021),(883,279253417023684628),(888,6288081818312266927601168893272114),(894,117659959255191),(902,1026913077574344741),(914,208915598762029),(920,1441256888481456169),(922,100066833408054),(930,175926223028265),(932,1387155418031472665),(979,11437373172956055117849),(1031,12483231802),(1097,175926223028269),(1100,846844682090604492249562013718),(1103,3416373),(1104,544983936980631572),(1107,208915598770235),(1108,3449141),(1111,3416405),(1112,169328482099220),(1114,14647012050793696116740),(1120,3383607),(1121,2629943),(1122,3416445),(1125,169328750534676),(1126,3514709),(1129,1387164214124494893),(1130,1387137825644060713),(1133,3514649),(1140,3547445),(1141,3449143),(1142,3449209),(1143,855784546662293651),(1148,217894071489092187435565219848),(1149,977391630326628438),(1152,1026909235994984512),(1154,206716306907221),(1155,833258850064728116),(1156,833258850064269364),(1157,544986138285875268),(1159,3726535070953660391469),(1163,14020088513050138288157),(1166,1711436585125978141),(1168,12544330953511867547668),(1171,37783433354926297895436300),(1173,1396146124611698710),(1178,1387138925356941332),(1180,1076461477756739720),(1181,208915598639163),(1182,1711436583582261277),(1184,544983937785921568),(1186,11806208973589176516640),(1198,2398315447853504561184),(1199,136902687924377),(1203,1387155418434150425),(1209,37782658519623655907237908),(1211,92367299215400),(1214,11585104753182225391642),(1217,208915598639155),(1219,21542936664),(1226,1441187618846138393),(1227,169328750534692),(1229,109962438058024),(1233,999917878961758361),(1242,562985691509088301),(1244,855785096552456355),(1245,102761941677051505598177305),(1247,968378385771700377),(1249,972895730301067417),(1254,11437373172956055093273),(1258,169328482099236),(1263,4464508418343208984601),(1273,27808540860944495759736852),(1276,8412539553111730233465),(1288,563017031751532632),(1292,62870636635070971071570060),(1293,138550612820068),(1295,1878069770264682516),(1300,12544200349122673451028),(1301,999917878961709203),(1313,954873080286224409),(1318,26599504347338682325344261),(1321,96725650673923516201844767),(1324,4612140932570844381229),(1329,9150400305012298367096),(1334,15384967403578830790681),(1336,1135009372893569078),(1340,3136225745947647483926),(1344,7121289990348245041297),(1348,12617996333166656921670),(1349,4381530368342877992108847482986632),(1351,887310293004501125),(1352,25502392427),(1353,55616823422429918951276689),(1355,7969822189595405746312),(1356,65288746528717261757423752),(1360,1004420376862843026),(1362,5940414601067699380272),(1369,175926222757905),(1372,64382716314359581811826824),(1376,940937193163728710173769506836),(1378,954846687443263509),(1381,7416406365932159795353),(1391,309521886043736399437541646361),(1397,1657385143259897873),(1399,4381530368342878032642343640907921),(1400,12544740816812287483957),(1402,2398342472200383283220),(1406,7121204404911619604625),(1411,15302459433),(1412,15302197321),(1414,1135043460841013357),(1417,8412670144302153113621),(1428,208915598581837),(1430,3210116308882340356121),(1432,1441187618846335024),(1438,16980353052),(1448,136353737015396),(1452,125357748330568),(1453,15302459513),(1458,1148518521636069520),(1462,175926222970927),(1473,729669461565677652),(1474,9150400301163202388088),(1477,1441187617906696224),(1486,544983937785896992),(1489,1062975419631042693),(1491,4612235504314862706717),(1497,102262634897459),(1502,68915450200581002192322588),(1503,65288783422205408773832849),(1510,1387155418165714969),(1512,206716306890777),(1515,12618253038345417039942),(1518,169330495365139),(1522,12147687524),(1525,2287643992258494275606),(1532,983017480915911197966488092676),(1533,1387155418031431685)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2442044 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa5e08c8225052d 0x7a09ec13d003d 0x173c00f43058812 0x207417b881a8707) (w 0xed63e688150e4e 0x27ca1e3c0dd0fbd 0x33c24284510012 0x6a644f81a88013)) (q (w 0x14bc3b385950539 0x1c457584490a6a 0x10c431886d9037a 0x2a44594891d09d6) (w 0x63436d856b08aa 0x6a433f83c907a2 0x10c6169870b0eb2 0x232c29a85950845))) (q (q (w 0x155c14e82750892 0xa2c144820d03fa 0x11540388aeb0112 0x19fc1e886db0ad6) (w 0x191430682d30352 0x1c2c5ee8bf90daa 0x1c1c4748bfb0eb2 0x10ec00c40718862)) (q (w 0xaac28184630512 0x6f426f84c3158a 0x1b6c2b5845500e2 0x19fc1e483d1031a) (w 0x17ac30682d30352 0x2fe4351862f0e02 0x2fec3ac870b17ba 0x1da4218870711d2)))) (q (q (q (w 0x1c61b5881c8033 0x3ee43180fb1035 0x1e7a0dec42b102d 0x6aa13ac7970002) (w 0x6ae1aa835704da 0x108e24e845b1345 0x10061fd849d0801 0x10c606480c70fa9)) (q (w 0x66a21dc48f0b21 0x10240cf419b8956 0x964139419f894a 0x129c27f425986aa) (w 0x50c0a2837503a2 0x13fa139c73f106a 0x18120e8c37503a2 0x5140f984d51152))) (q (q (w 0x1c1c2e184bf03a2 0xbc439f883504e6 0x6142db8517161a 0x616412801f0a86) (w 0x229c0c485250e0d 0xa2a0e8c2f10722 0x10dc32984fb0112 0xe641cb895d0b62)) (q (w 0x29641ce85210cba 0x8344ea890f05a6 0x540e8880f030a 0x209400f8b0d0a86) (w 0x16dc39f88350a2e 0x150c3b2401585e2 0x14fc2d08882830b 0xe76219882684e7))))) (q (q (q (q (w 0x962d584890049 0xfdc23a85350819 0x10ea204c47f07ef 0x11c205cc4890172) (w 0x16845ac424d849a 0x129c0a244339486 0x5141c08180886f 0x14602a80508703)) (q (w 0x1420c3c1870289 0xedc00f40518946 0x442a18002876f 0x203c1b884b48007) (w 0x20a221c38f0722 0xd940b085730136 0x168c13c83a50492 0x167c003800d06e2))) (q (q (w 0xcc412400d843a 0x9ac1aa801f0722 0x87c00187f905f2 0x168c58685c10df6) (w 0x16cc2d288630986 0x167c446800d101e 0x26e10e84ef028a 0x7a124c4430e89)) (q (w 0x1ea412488250066 0x1fe404d81f50482 0x170438386850006 0x218c26185a3161a) (w 0x3440785b30b4a 0x223410e84ef028a 0x128c54b400d8b3e 0xce02684250232)))) (q (q (q (w 0xcc42385410021 0x1c1c34287450f52 0xe440068b85127a 0x9a2008c0030ff2) (w 0x12cc08c808300a6 0x1a540a480bb0212 0xbe41c88011073e 0x88c1b78145101e)) (q (w 0x2c342a187a90a0a 0x16942d18be510c6 0xc3fc8825003e 0xe2db800d170a) (w 0xc26985a30519 0x2f92001c00d170a 0x167c44680030a5e 0xc2a183448007))) (q (q (w 0x512001c5a31102 0xacc547400d852a 0x144454b80a702e6 0x2e1402c834111f6) (w 0x46437861f081a 0xf22019c233003d 0x13633e83cb03f2 0x1e7c42d85130fdd)) (q (w 0x29e1ba85268137 0xb4206fc0df105d 0x4742ec85f90a86 0x1e7a084c85f003e) (w 0x15042a1883d12be 0x4243af885f10c6 0xa6c08d868a8213 0x2d94190807d00a6)))))) (q (q (q (q (q (w 0x42208dc335048e 0x9dc09141098bb2 0x7d62a1879e8247 0x13a426884dd0d15) (w 0x88e2ca810883f3 0x512119c50f100d 0x1534431424986e6 0x230c36042798446)) (q (w 0x22a40f942959126 0x2f45c188b1028a 0x170c21f82888537 0x23140f9826b1522) (w 0x199447583670c9e 0xa6c12e86f10dfa 0x8dc1208295071e 0x118212ec56b05e2))) (q (q (w 0x160c44983d1015e 0x23ac301867d03e6 0xa262b586691182 0xf4405780950b05) (w 0x15ac34086dd03e6 0xe5c0f1823a852b 0xbb4363892b010a 0x7f409f826301f2)) (q (w 0x22c44ea80bd03ee 0xa2408282951152 0x143412e84710aee 0xf0c42d83fb0946) (w 0x12cc432882d0e5e 0xfc3f782f100b2 0x166c00f80130ebe 0x168c3ea82790f3e)))) (q (q (q (w 0x187c2f2403f8212 0x1d7c01f851105ce 0x7c13c879f0026 0xf0c07d81090b36) (w 0x152c41e40138446 0x88c4318013007f 0x88c2a588628027 0xe3c11641e3907a)) (q (w 0x3e437e84390d8e 0xa6c475813f0de2 0xfec3f782f103e6 0x10ec3af811b00b2) (w 0x11fc2598507088e 0x1cbc2a685ab0f3e 0x166c432801f105a 0x78c00985a30faa))) (q (q (w 0x8b611188630212 0x46c3af84890381 0x1fbc04d8ab30f3e 0x1a1447485ed03d2) (w 0x1cbc37a86ed057a 0x168c3ea801f105a 0x4c084859b10ca 0x26e111886303c6)) (q (w 0x10ec3f7811b0ebd 0x11fc40384470126 0x15342d5822d0f3e 0x7c416872f0136) (w 0x88c431859b10ca 0x4c08485a30faa 0x111c05c409383c6 0x3ea04dc47f0ebe))))) (q (q (q (q (w 0x7c1e1809b03f2 0x78c009822310c6 0x26e04981450212 0x15740d28ba30d15) (w 0x231450f85c3017a 0x2e6194837509ba 0x15a405e84350b79 0x2e425f84f9014e)) (q (w 0x48c0e2854d0f3e 0x4c00f882d06ea 0x2a44049814503c6 0x26c2d586ed118a) (w 0x88c43185a30faa 0x8cc084859b10ca 0x16ac37688c51522 0x166c43280930136))) (q (q (w 0x88c4318109105a 0x24e1ba81448027 0x88c43185350025 0x26e1c8830e8027) (w 0xc7a053c221003d 0x2961938125014a 0x10cc29f840910d5 0x2e62d084910912)) (q (w 0x1bd417985ed0c59 0x16ac4ef88a10596 0x6dc0638941042a 0x167400940fb8406) (w 0xfdc00f41098002 0x220c05c80fa8237 0x1cec00080130212 0x3ee00f853f1066)))) (q (q (q (w 0xdd426e80e10069 0x1afa01ac0010026 0xd6c263814f0c4a 0x32c2ea843d03ce) (w 0x76c4cb893b114e 0x16cc17989951196 0x231405f8035101a 0x1bb410f868511d2)) (q (w 0x2e42d586eb0dea 0x14fc39d88331106 0x4009801f0212 0x2d6a01ac0fb028a) (w 0xac205cc86b0236 0x16f42e182ab0242 0x6d42b581c7010e 0x21c2ce8882810f))) (q (q (w 0x23a430688c51126 0x85437a86ed0d0a 0x11a42448025173a 0x1cec01a82d30172) (w 0x3ec00080131066 0x4c1968b5a806b 0x168429f80350002 0x67a01ac0010026)) (q (w 0x4c1e1801f06ba 0x4c2a18b510002 0xd400f80990002 0x21e0e28144806b) (w 0x7ca04cc89f02d5 0x100c45485e707ce 0x17a05cc4c301a6 0x103a02fc09b136a))))))) (q (q (q (q (q (q (w 0x2fe02184d708d2 0x229c18885690321 0x230417883910b66 0x22a43808657043e) (w 0x22427a40cb93aa 0xa2c4ae83990113 0xbc401a82d31126 0x1a045b6865d0ca6)) (q (w 0x25f2070c9d51152 0x87c02f83110162 0x16cc1c882f11182 0x19cc475831080bf) (w 0x1341e58a530316 0xe442d9805f0cfa 0x22c2026c2f1006a 0x227c0d4831101ae))) (q (q (w 0x224c33e867f1182 0x17e178803503fa 0x113a058c0131035 0x1244219409d813a) (w 0xe2cc800281af 0x112066c48d0199 0x14f41e240458946 0x42619a814081f7)) (q (w 0x9a04dc2f90135 0x121403c402780f6 0x46e2428ade80f3 0x14a203bc34700ed) (w 0xfb40f541218002 0x49600081928247 0x7a0a0c3ad003d 0x11f400f414f874e)))) (q (q (q (w 0x62e1df801e82d7 0x7a0c9c3bd003d 0xec400f419f875e 0x6d61dd801e834b) (w 0x7a0dbc3b9003d 0x173400f41c18ba2 0x7e2e5801e838b 0x5120adc15b0289)) (q (w 0x5540a2415d82ba 0x55e0ab814482ab 0x5120acc1590289 0x3940a2415f82be) (w 0x36606c814481cb 0x5120e3c37d0289 0xdb40a241db870a 0x79e1bc814483c7))) (q (q (w 0x5120e7c1cf0289 0x74c0a241cd839a 0x38e071814483a7 0x512035c06b0289) (w 0x70c0a2406980d2 0x7a61c381448387 0x5120c0c1810289 0x60c0a2417f82fe)) (q (w 0x5160be81448307 0x1b20b1c16502c5 0x59407b406d82ca 0x5960b2838c81ef) (w 0x20a0bec09d030d 0x20a0f5c4950326 0x133c1c141f98842 0x4642c24203803e))))) (q (q (q (q (w 0x136c1c142158106 0xc1425e4221871e 0xd62111c15f086e 0x2304004881d0a5e) (w 0x130c4af86570eae 0x16643e680d31162 0x20842c988270aca 0x12ac101422d8b2a)) (q (w 0x195c40e88c106b2 0x1d5c0678bcd024a 0x88c3ff872712be 0x4962cc87cd045a) (w 0x15c22680690155 0x1f9c19b85e280af 0xd8c2d74125824a 0x4942a088168447))) (q (q (w 0x1e5a092c5951042 0x51a092c1250a86 0x2082116c04f01c6 0x712092c1250b2a) (w 0x1ac01842338aee 0x39c1d984668063 0x9761db81c48477 0x2c2131c3050405)) (q (w 0x49609282798b2e 0x60a144c15f0979 0x4940b7418380d2 0xa3c191416f9042) (w 0x139c12f810f1532 0x8fe11f84a900b2 0x97e1a381cf07c9 0x103a147c1410705)))) (q (q (q (w 0x67c041429b88ee 0x71c1f242b3834a 0x14c15942cb83ae 0xb9e255801e85a3) (w 0xa611d8029030d 0xbc440883a10ff5 0x11c2ee432185e6 0xab431c8252808f)) (q (w 0xfe449a83130d12 0x1adc52688e90cda 0x4041d584f10716 0x24840d380cf08a2) (w 0x114406780790d7a 0xc843fd84290912 0x1f8401a88270096 0x1eac3a187690b46))) (q (q (w 0x212426488710a9a 0x14d429f88830a96 0x2f446086f08097 0x120c48288a10dd6) (w 0xc6c23741a785e2 0x1ac412a81a7027e 0x228437580bd01a6 0x128c3f082f1120a)) (q (w 0x120c02c81a30ff6 0x219429a82f510e2 0x220c2a687ab0b42 0x168c2a588490a7e) (w 0x286a129c53f1106 0x1af432c42ad8a7e 0x21942f884511376 0x5c04785a10092)))))) (q (q (q (q (q (w 0x220c47c8935025e 0x1994457889f05e2 0x404495866b11b6 0x33c1398864802f) (w 0xab43f082530ed2 0x5e24480168093 0x21c4047c4990261 0xab43f08049002e)) (q (w 0x12c11b82470ff6 0x1eac42482530ed2 0x14fc29a854d0a96 0x101c5eb813e802f) (w 0x12e13b835e8093 0x4be03580e3030d 0x4f211bc14107c5 0x12ac1c14253871e))) (q (q (w 0x9de21085da84e7 0x4e609c81cd057d 0x20c226806d03b1 0x4442ed8261047a) (w 0x4460ee83410c7e 0x55e049815706c1 0x3ce07280f30539 0x51201cc2ff0071)) (q (w 0x5161b8806902be 0x55a025c1b70095 0xe3c1194157836a 0x20c0e681448467) (w 0xdc402580f302ae 0x21aa0a2c3c3053a 0x210c23f81318262 0x152c29a85ab120a)))) (q (q (q (w 0xaf40a2423d8026 0xe4419873b047a 0x1a1a0a2c5991102 0xedc29184b511de) (w 0xdc40a287f50656 0x28420a2c3c3053a 0x1a1c29181e90986 0xc7c435810b0906)) (q (w 0x4c2cc8881137e 0xe40a2880d0b66 0x9861e1829d0656 0x1e92156c11913f1) (w 0x1c1c34282ad0e8a 0xa7400984c31276 0xab61e1818b071e 0x2ef415fc54d0f49))) (q (q (w 0x16644408261055a 0xa7401c8145101a 0x3cc18542618786 0x241443541e983d2) (w 0xab438089bf11da 0x8740f484c31276 0x220401c832b04c2 0xf0c14e80130b32)) (q (w 0x2b2a0f4c145101a 0xf243d28227058a 0xe440a98b5b0a9a 0x51440681e90fea) (w 0x166444088330e76 0x16941e1829d0072 0x54e2a68880828b 0x21aa0f4c7a50b32))))) (q (q (q (q (w 0xe3c07c810d1132 0x1a1c0ad83610176 0xc2c0c782290432 0x924057806f0e4a) (w 0x23043588685118a 0x1bac37a86ed101a 0x210c24585ab136a 0x20cc39d82550c32)) (q (w 0xd0408e80f3028a 0x2ee00983c303d2 0x62c09c8a9303d5 0x4361a0831f04b6) (w 0x4e611482190d0d 0x210a10cc31904c9 0x864295853b0c32 0x7ac0e680530272))) (q (q (w 0x1fd4086810f0216 0x7a41a080390176 0x16945f283c301e6 0xe42d2829c8073) (w 0xe3c1c140398786 0x14ec02888428177 0x26e4085868701d2 0xedc153841b092a)) (q (w 0xa742a687a50682 0x13ea028c3c30b4a 0x23140dc81b300de 0x1bb401b80af0b62) (w 0x120c48289871422 0xaf411e40378986 0x167c44180510fea 0x169439d88330072)))) (q (q (q (w 0xc440a6815080a3 0xdc4be8b31072a 0x16cc000839105f2 0x26fc39887a4806f) (w 0xf0c14e886b0086 0x1c1c34280370fea 0x49c37d88c1043e 0x220c028880d0986)) (q (w 0xe42d280130b3e 0x241439d8833028a 0x144093870111da 0x4c2cf88830986) (w 0x2f940a280390b4a 0xe60ef8a80806f 0xafc01b88210566 0x712028c5991102))) (q (q (w 0xf741ef82eb08f2 0xdc41080510bbe 0xf7c16e85d680a3 0x67c2eb406f87ba) (w 0xaca079c0371042 0x4361f2810b85ca 0x2084028806f01e6 0x125c09b4051806e)) (q (w 0x3ce15d81c303a6 0x1072052c1410149 0x35c2478127881a 0x14d41f585f710d6) (w 0x22042d9837b0ad6 0x1441b4880d0b32 0x1a1a028c0371042 0x10841c1413780d6)))))))) (q (q (q (q (q (q (q (w 0x5361f08497028b 0x2084028833b057d 0x1462cc8881006e 0x2202050c1dd0141) (w 0x28442185990a96 0xdc410833d038e 0x286028876501ca 0x18640a8c54b1085)) (q (w 0xcf42a687a5033f 0x1d940ee85991102 0x6ce01b882100a2 0xdc41081390221) (w 0x21ac07480db0d0e 0x24438085eb08be 0x130c05e85991102 0x1d940d980ed10be))) (q (q (w 0xcc1bd80a100a2 0x152c421854d0f4a 0x166444080371042 0x220a01bc0510eca) (w 0x131201bc0370b3e 0xe0c1eb82b30c4e 0xc542e38317060a 0x1e451440518b6e)) (q (w 0x2860a7838280f3 0x128c06dc3050961 0x3b6159838281d3 0x44618a81dd0335) (w 0x1e9409cc54d0831 0x1e606780788367 0x1e003827f052d 0x3fc27284fd06ad)))) (q (q (q (w 0x214089821f119a 0x195c32f86e7101a 0xe3c0a782b30292 0xc141c184bd1162) (w 0xc5442f8b13091e 0x1d94419873b0b3a 0x1fd417884190066 0xdc3ed81b30bc2)) (q (w 0x44c10380508227 0x12c42518b5a80a3 0x95459e8113860a 0xdc3ed80350eca) (w 0x6ce20c80511042 0x14d423f84830261 0xbc4098c8a116b6 0xdc3ed80d30832))) (q (q (w 0x6c20d41b98366 0x1fd41db825d08a6 0xd43b283770372 0x14441080370fb6) (w 0x4c200dc1390f4a 0x34c00d880d05e6 0xdc20c81b30fb6 0x15d42e3401b884e)) (q (w 0x6c098cb3d03ce 0x21ac0d7819a8273 0x2284340848307a2 0x1d9420180d31152) (w 0xdc3ed82f1006a 0x6c1698315084e 0x4e402888210832 0x1fd41db813c8273))))) (q (q (q (q (w 0x18ec13d41398272 0x2b409f851b07f6 0x79407c80bd003a 0x26c36388b113aa) (w 0x128c02c88c1113e 0x2d6c29a867d0cfe 0x153459883910f4a 0xd43b288330e76)) (q (w 0x106400d82d30fb6 0x20340288821006e 0xe3c20d409b8272 0xc0445486811126) (w 0x14d43d283e903ee 0x26c3fa854d16b6 0x106409c880d05e6 0x14441080350eca))) (q (q (w 0x6e00d80370fb6 0x75c028c14f0299 0x19fa04dc0931042 0x2a039c74500e6) (w 0x115c0a380b501c6 0x1e941a6811900a6 0x6dc041806900e6 0x20cc39d838f036a)) (q (w 0x954049801b1106 0x1f6c01a87650526 0xd342d740ad806e 0x66e14987a50273) (w 0x214041851502d5 0x1cc1cc839709ea 0x10840cd8251058e 0x4c05681c50706)))) (q (q (q (w 0x6c44188330e76 0x1f6c18680350eca 0x1fd2056c09b006e 0x165c056819b84ce) (w 0x26c01a87650526 0x2b644080370fb6 0x8e428f829b08f5 0x3e446083630956)) (q (w 0x48453c865710d6 0xd243b287a512ce 0x69424b83e50696 0x1fd401b87db0e76) (w 0xe3c0cb81d7093e 0x116c1c141b390be 0x125c3b2812110d6 0x6cc03783e10696))) (q (q (w 0x1fd401b87db0e76 0x217c0cb81d7093e 0x642037c80d0b2e 0x232c57a8657043e) (w 0x624026856901aa 0x16cc17980730196 0x26433f404d806a 0xe4402640738e8a)) (q (w 0x1cec009819b009b 0xa4c00d88831066 0xdc3ed80350eca 0x203403788210b2e) (w 0xa42037c881015a 0x60c0c38149017a 0xbcc0cb82b300d2 0x220c01b87db0b66)))))) (q (q (q (q (q (w 0xafa056c38f0036 0x220c01b87db05fa 0xa2065c8210036 0xa61d983a901ce) (w 0x32c42f83b30159 0x20840eb809b101a 0xb8415f409b80de 0x65c0eb809b07c2)) (q (w 0x286204dc06f1042 0x15343d282e30c4e 0x6d40db808300d2 0xd43b2825500de) (w 0x132056c0370fb6 0x6c44188330e76 0x32e00980370fb6 0x15343d282e313f1))) (q (q (w 0xdc3ed80350eca 0x1fd40c581930106 0x1bc056880d0196 0x61c0ad8136815b) (w 0x1a1a09bc0930302 0x4da0c4c20901c6 0x24c25a8189086e 0x48c180413784aa)) (q (w 0x23a406a80c50982 0x1bd41ec88a11422 0x241422884830dd6 0x220c39d87a50086) (w 0x1f6c01a87650036 0x32c3fa854d006e 0x4dc40682f30b66 0x6c4418013015a)))) (q (q (q (w 0x26c01a876500de 0x36a009c0370fb6 0x95400983b30752 0x1f6c04d80350eca) (w 0x2efc24a4013806e 0x42c1ef406f866a 0x65c0e7834b07ca 0x65c19980f28137)) (q (w 0x32e1a582b4815b 0xd1c0cf40f39042 0x3cc440854d0f4a 0xca085c821039e) (w 0x15343d2828103c6 0x1c0441080f31102 0x4c05e88b11152 0x42c01b87db0036))) (q (q (w 0x4e438640f38fea 0x1cec149856b01c2 0x1f6c00d88830026 0x2ec363410b806e) (w 0x12ac02c813f01f2 0x122c332886b1086 0x14e40d4890508fe 0x22042a685470f4a)) (q (w 0x20cc39d82550216 0x1fd400d88830026 0x3cc42f80370fb6 0x7142bb82948177) (w 0xb4c449838f0732 0x6c44188330e76 0x2f445888a90d02 0x1f6c00980f30176))))) (q (q (q (q (w 0x2ee08e87f5006e 0x22041d982550225 0x2d6a05dc0bb0b2e 0xd7a079c53507fa) (w 0x21aa085c14f03c6 0x16fc09084bf0736 0x9ac15b810b101a 0xb3c2a782871086)) (q (w 0x75c39d87a50e1a 0x194c58980351042 0xbc442f87490cba 0x15ac3b280370fb6) (w 0x42e00d88830026 0x75c0a781e307bd 0x21ac1b1839a8227 0x12fc089880d0242))) (q (q (w 0x178c421848d1582 0x1cec2b5810b0692 0x2c4c01a882103ae 0x22a4380865f119a) (w 0x4c178885f0e92 0xdc3ed801b1106 0x2f44440410b8eca 0x1d2444f86ed0216)) (q (w 0x1f6c3b282f110be 0x165c0a9410b806e 0x203209bc7a50227 0xf8424481e30bee) (w 0x12ac15985db10d6 0x12b4258844d0842 0x220c2b58151065a 0xecc0eb80130036)))) (q (q (q (w 0xd441085971102 0x7ea09cc0370fb6 0x16ac2fb85710ac6 0x42c09c813682a3) (w 0x2ee3fa80bb0eca 0x42e05d829304cd 0xdc3ed80350eca 0x21ac07d89c2826f)) (q (w 0x22042a3847f0906 0x220c419873b026e 0x1e9405d80130036 0xdc3ed80350eca) (w 0x3ec089885e81f7 0x210a07dc7a51042 0x1e94199854f0bc6 0x1e940a980bb01f6))) (q (q (w 0x42c17b888081f7 0x20cc39d829d0086 0x6c44180370fb6 0x217c07d80bb0026) (w 0xf8c0a285da8027 0x75c0a0832f0217 0x4240c9806e8227 0x1d9412a80e70752)) (q (w 0x44c4108013006a 0x2ec01b87db01f6 0x217c12980728027 0x220c419873b0b2e) (w 0x54c01b87db0036 0x2e9a037c7a51042 0x6ec42f880d0b66 0x220c01b87db0b2e))))))) (q (q (q (q (q (q (w 0x217a039c0130036 0x12ac05040bb8b2e 0x24f4435880d0143 0x1c0432f88cd0b8a) (w 0x4c44181351152 0x2ec01b87db0036 0x1fd403780730eca 0x1c0448e80ba80e7)) (q (w 0x1cc27b856b1152 0x1e94009801b1106 0x1ce01b87db0fea 0x54a03ac07501d9) (w 0x1bc05387a500e6 0x1cec05c80ba80df 0x6c44180370fb6 0xad43b240738026))) (q (q (w 0x130c111886b00f2 0x20842cb834910be 0x6c441873b00e6 0x1bc00980370fb6) (w 0x4c39d80b880e7 0xdc3ed801b1106 0x7140b583fa80f3 0x1b0407c838f027e)) (q (w 0x1642ea81e50626 0x2d6c05e80c301a2 0x22a447588b113aa 0x20cc39d81f30a6a) (w 0xbc403782510026 0x1cc440801b1106 0x1d9403c885f0752 0x2ee01b87db006a)))) (q (q (q (w 0x1a145598b6d09c5 0x22d428d84d50e0e 0x41406180d103fa 0x23ac43588b113aa) (w 0x15ac0f980f31152 0xbc400988330e76 0xd43b2801b1106 0x217c05d80370fb6)) (q (w 0x1cc440806f00f2 0xf8c10282b280f3 0x217c1a389010752 0x2f406380d30eca) (w 0x1bc00980370fb6 0x90434340bb9042 0x185c02c8425016a 0x208417083471202))) (q (q (w 0x12dc09380248187 0x104c23f80c30eca 0x1bb417888a116b6 0xb8405d88b1113e) (w 0x220403c882100de 0x9601b87db00e6 0xe0a05dc0730bf9 0x2d40a780771542)) (q (w 0x164251863f02ca 0x4c1a380331202 0x2084037801b006e 0x1fd405d802500f2) (w 0x1224020886a8067 0x31c0ea88a110be 0x1cec20980330eca 0x6c44180131066))))) (q (q (q (q (w 0x1f6c039888105e2 0x1fd405d8025006e 0x210c29b8472804b 0x9403783370bc6) (w 0x1a1a020c5fd0067 0x422039c217044a 0x8fc16d868701d6 0x217c55c84a300e6)) (q (w 0x220c00980430896 0x16401988810036 0x1f6c01a8765066a 0x104012806f006e) (w 0x20341db831c8027 0x91c1f481f70612 0xd43b283350a6a 0x6c44180370fb6))) (q (q (w 0x2204012806f0026 0xc72009c0410066 0x50419785d70486 0xce210828e8037) (w 0x6c01bc2370bb6 0x940098821065e 0x10dc258401380de 0x150c584879a8037)) (q (w 0x102c54440258026 0x170c115866308b2 0x1c0408285b10562 0x146446086b107b2) (w 0x195c454852f07ea 0x159417889d50a42 0x8cc575404188a2 0x137c16c83d10792)))) (q (q (q (w 0x1a14301810516da 0x1bec38387031182 0xbc45ee8065025a 0x19610881ff0aca) (w 0x188c06281030165 0x2ca454884eb0aa6 0x22a44608701020a 0x7fc10880650cae)) (q (w 0x10617884510082 0x19616181b50105 0x12ac1738383008a 0x7443ca80410f42) (w 0x150c2b287990e26 0x4c0128415023a 0x1ce2a1879280df 0x2c4133801300de))) (q (q (w 0x4cc09282930b2e 0x1664099406f8026 0x4c03783c700ef 0x1e629f801280df) (w 0x12ac37e406f80de 0x4a059c4b1027e 0x1bc4bb80bb8a86 0x16943c8406f80f2)) (q (w 0x1e5c3a6803504ea 0xe0a037c06f0176 0x12ac17384b10a66 0x12c2061c49d062a) (w 0xc5431040d1862a 0x128c0b583fb0106 0x50c133879281d7 0x1e64366891d0e0e)))))) (q (q (q (q (q (w 0x1d3414980130e26 0x3f415080dd006a 0x9e405d879700de 0x1bc29f87a880df) (w 0xe0a037c0130176 0x19625582e700ca 0x5644680150ff1 0xc1e380dd8056)) (q (w 0x1a42268a1881db 0x55c02581190106 0x3b2025c09304aa 0xac00240ed8a7e) (w 0x3b429f80f384a2 0x2e42a0804081f7 0x16642b283c703a2 0x1c2c3ac84110ece))) (q (q (w 0x2c429f80010ea6 0x1504215404186d6 0x94400283370bc6 0x10607d80410a7e) (w 0x104234804301d9 0x3b6009806f02de 0x203c0328437095d 0x12ac3a981d10172)) (q (w 0x1d9c1b1870b0eb2 0x2c400084110aca 0xcdc2d74065878e 0x1d9c2cc836300ca) (w 0x10429f80b10002 0x3b40b7801300de 0x39430c85fc8083 0x18fa032c59904aa)))) (q (q (q (w 0x39602c84a31516 0x9a2076c421154a 0x2bbc531808105da 0x128c2cc80b501ca) (w 0x24e40e0408180b2 0x6bc1fd83cd071e 0x1a1402c80ed0102 0x18042a08707108e)) (q (w 0x241c2cc80650986 0x1bc16980dd078e 0x1960b780130ade 0x19444680dd02d1) (w 0x11ca032c06f0026 0x194002895f0a5e 0x19603782510026 0x20fc395882b05ed))) (q (q (w 0x4c29f80648103 0x44297801280cb 0x541e38541108e 0x11a4021802b0026) (w 0x2c4020806500de 0x1d9a008c0130a7e 0x6429f800102d2 0x4c05880410002)) (q (w 0xf02008c16f0022 0x7c1c1820302d6 0xc1425e815f02b2 0x6840684041967a) (w 0x128c182801f01d6 0x21bc240884704c6 0xf1c2c987f901a6 0x8bc07980410006))))) (q (q (q (q (w 0x411780c30002 0x5bc05880130a7e 0x222001c06f0022 0x4c4407894504da) (w 0x4c08a88a90d02 0x71421080ea803f 0x40c0ce40418706 0xc3c18882a903da)) (q (w 0x18402e8041071e 0xa2c2a08847003e 0x23043298105050e 0x45417886570cba) (w 0x4117820d0a5e 0x20d416980130ace 0x16dc031401f8e7e 0x143fc886f003e))) (q (q (w 0x2c42c982510006 0x30c008806f02de 0x5bc0588001045e 0xe009853f0022) (w 0x1400a85a5078d 0x1bc12880130b2e 0x1e4001859d0006 0xc04d828c8007)) (q (w 0x442a1874c8023 0x105c09040118026 0x150c3d04015819e 0x14440781f5002a) (w 0xf1c00181d7032e 0x126403a40158026 0xc00a84ab004a 0x166414640118022)))) (q (q (q (w 0x126400d40118022 0x1ca00ac4ab03ae 0xcc24b401b815a 0x1fe400fc14107c2) (w 0x440cb81d70036 0x2ca008c0130006 0x8ec2568181083e 0x75c1d480e70052)) (q (w 0x11b200dc3b30006 0x165c00d834f021a 0xc0eb81970b4a 0x75c0cb8011003e) (w 0xa1400140118006 0x6c0c2874c8037 0x1504424401b804a 0x22c11089cc803f))) (q (q (w 0x150c15c800f0f42 0x195c460811d061a 0x4c00882f111a6 0x6c009802503ea) (w 0x2ec3d5400f878e 0x4c00781328037 0xad2007c01300ee 0xc3a687930662)) (q (w 0x9600780130a86 0xc1c19985e30f35 0x2ec3d5879f0f26 0x440018013004a) (w 0x4c09983c7001e 0xe8c19f87f88023 0x4417f81c7014a 0x36a007c003001e))))))))) (q (q (q (q (q (q (q (w 0x3c0eb83b306ba 0x3e00981330006 0x16fc3d080a1101d 0x34c065874d0012) (w 0x2ec3cf86cd0986 0x3c00d83c70006 0xa342cb828d0b32 0x3e21081ac8013)) (q (w 0x3e408080c110dd 0x53c5d989cc8023 0x1e4004401b871e 0x9622684ca8013) (w 0xf82014c1dd01d1 0xe02019c1d7032e 0x2f40a4816d097e 0x231446583570b82))) (q (q (w 0x1062d9889f0c16 0x20fa021c34702f5 0x165c109885b091a 0x14c40cb405190de) (w 0xe441f83c707e2 0xd24109859910b6 0x17643787f10b2e 0x46c33289cd0fdd)) (q (w 0xf1c0cb855b0082 0xd242cc85650072 0xacc0ef838f0b2e 0x1060a7880f0b66) (w 0x2752030c1950c0d 0x6fc00d820d0dca 0x165c10980610fde 0x1860a7880f071e)))) (q (q (q (w 0x18e0eb81e307c1 0x84c01585410eb5 0x216c183883e8057 0x65c1658061078e) (w 0x176c11182130b2e 0xd241598039034a 0x14402e40618056 0xacc1a482230082)) (q (w 0x16640b2402b8056 0xacc01c80610056 0xa3c1c1814f0692 0x1d9c02285fa8057) (w 0x2400983050056 0x1012020c0030566 0xc3c1aa856d0552 0x3fc332821f0e02))) (q (q (w 0x29b435686571152 0x12341f8896714f2 0x16cc39f883510c6 0xecc257405185f2) (w 0x5442380510926 0x158412c4015810a 0x25cc028c1ed0552 0xc3c1aa89170ada)) (q (w 0x230410f87010986 0x4432b88a910c6 0x540638beb026a 0x16cc41a833b078e) (w 0x17612881e105f2 0x561658015078d 0xd5448b856d00a1 0x230410f8701061e))))) (q (q (q (q (w 0x4432b88a910c6 0xf1c0b28beb026a 0x203c17c85b3106a 0x83c09580228023) (w 0x59c1fa851b08ca 0x9b421681ab09c6 0xd5c0d8826f04e2 0x87c177862b06aa)) (q (w 0x17ac37d87070e0a 0x324261814b0b82 0x3bc2b782f90b66 0xe400a801106f6) (w 0x78439f883500ba 0x21440782510056 0xecc0a48180802b 0x182c43180bd06ae))) (q (q (w 0x19941418b2d0dce 0xcec1e9801b078e 0x16cc15981df071e 0x4040a7880f05f2) (w 0x7ba00dc25103c2 0xb2c1e387a70dca 0x27c0774023832e 0xe4011801106f6)) (q (w 0x10400a886f0036 0xacc40785db0b66 0x7841c7814f034a 0x4c00183050056) (w 0x4609e800904a2 0xf7c1ee81cb08f1 0x6e25d8182802b 0x7a008c0790021)))) (q (q (q (w 0x4c29f888d0426 0x2600180110012 0x1b2008c2e10065 0x8e0ec801f804e) (w 0x1ea41828045160d 0xc00482b30b26 0x167c2c9834e804f 0x4f403c8009004e)) (q (w 0x1312013c003014e 0xc1418a84af0582 0xd1c1a482b307b6 0x61a015c13d0b3a) (w 0x17f2020c18301ea 0xacc18a84af0932 0xd2401584ab04e6 0x9e0048003004e))) (q (q (w 0xf1c3fc8b2d10c5 0x18a015c53f10de 0x22022c38304ee 0x1e414640518b26) (w 0x540e2405180a2 0x8a00ac0390566 0x1ec0ee804308ba 0x126c00f80aa8047)) (q (w 0x1ec0ee804300a6 0x1bf405b8afc803f 0x8c00f84bd02c6 0x25c0ed81dd02e2) (w 0xacc0d2822f00f6 0x9c028801507aa 0x8bc08880030012 0x77408580090006)))))) (q (q (q (q (q (w 0x144004822f004e 0x1264258401f8006 0x12ac2a08315108e 0xe3c1bf85930056) (w 0x4c085853f002a 0x9c0288037003e 0x242ce80030012 0x241eb813c8013)) (q (w 0xc0138051002a 0x20c01e80aa8007 0x361db800c8013 0x4e07180d90d29) (w 0xf741f281d30565 0xacc0e183de802b 0x2a5c2ed8046803f 0x97a011c059028e))) (q (q (w 0x125a013c19705c2 0x65c00a82e5003e 0x7e02a84ec802b 0x12840b9802d0045) (w 0x2a011c9090a22 0x6040c3815b00d6 0x1f5c01187d08057 0x145c00140238f22)) (q (w 0xde0a78044805b 0xf8a01cc5a10005 0xb841a3826905a2 0xa021c0030652) (w 0x166c00140458b2a 0x1462d18002808f 0xa029c02d07f1 0x86c001405587fe)))) (q (q (q (w 0x18628e800280bb 0xa031c3f30005 0x142400140658346 0x1b6078800280d7) (w 0xa037c3290005 0xb402640738462 0xe17a8002805b 0x13604184210381)) (q (w 0x5fa03ac54d1335 0xd4412407782ba 0x53201ac0a70ece 0x200a03cc14f05aa) (w 0x22a438084410a96 0x226122847080f7 0x186031860900c1 0x93a031c16b0111))) (q (q (w 0x17414c4089811a 0x16405a822d0016 0x2e0eb83470946 0xb8400880570565) (w 0x1f2c17d85f68023 0x1bec460802e80af 0x1d7c0a884410876 0x17601c882d100e)) (q (w 0x11ac23f839b09b1 0x5d425b87590e16 0x22c02e87ee8117 0x442b580570ab6) (w 0xf0c0058017006e 0x2e03180870072 0x2414152804b0f95 0x43a880030fae))))) (q (q (q (q (w 0x47c3e4871b0fc2 0x601c80b10f9a 0x4617884b70161 0x13cc485868900a5) (w 0xac5948a91097e 0x1d844508021017a 0x22bc4628af10022 0x16ac37a86ed11d2)) (q (w 0xe740318087082a 0x24c000838905e2 0x2c4046808f09b2 0x643ab40118072) (w 0xe241788011096e 0x4600080390162 0x4fc0bc80f901bd 0x1ac434288c50c06))) (q (q (w 0x1bd437686f3017a 0x4742d588a10dd6 0x2142bb804c8033 0xe6404a84f50b06) (w 0x17c05783d1071e 0x6a4105867f0db6 0x120c399882f01c2 0x47404382f10032)) (q (w 0x1fc2010c2d30ad6 0x8438f87e905ee 0x5c01c80b1076a 0x128c02c80030096) (w 0x4600080630022 0x1d64385802d0ea9 0xe405884b70eae 0x156c01c8389073a)))) (q (q (q (w 0x23a409189968043 0x130406a80c504ae 0x284445086eb0dea 0x16cc2288483120a) (w 0xae39387ff103a 0x1ccc417802d1011 0x2f435880488097 0x69c45086eb08de)) (q (w 0xac0258483120a 0x12601c80b104a2 0xf644748123053d 0x1bd406a80c50982) (w 0x24144508a110dd6 0x29c43f884510906 0x2c412880490e3e 0x1fc2024c55b0072))) (q (q (w 0xed400c84830096 0x16400180170092 0x442ad80210946 0x21c00580b10002) (w 0x542000c03900c6 0x20b4403875f01ae 0x46245846a8017 0x1a400384370081)) (q (w 0x65c23681a50566 0xdc03180870072 0x662a587d0800f 0xdc1e1808b0015) (w 0x1c00c855b002e 0x18c04380010072 0x120c2354007806e 0x152c395882b107e))))))) (q (q (q (q (q (q (w 0x1ec18180bd0802 0x5c2ad8347007e 0xdc00380270032 0x1e03180010072) (w 0x6f2005c2df0f99 0x401c80218a96 0xd0c0834027800e 0x198c30881e50816)) (q (w 0x63c00e84e106a2 0x2f744588b291522 0x23a44628b6d13aa 0x1bd437688c10d0a) (w 0x4ba00ec2f10dd6 0x12ac5158675086e 0x16ac482847f107e 0x205c395882b003a))) (q (q (w 0x47401c80b10fd6 0x18c043854b0126 0x46201bc0190a0e 0x1f9c0bb802b0846) (w 0xb2015c55b04a2 0x1fac39588031056 0x21c01b802b0a96 0xe400c80b100c6)) (q (w 0xbc4008402b802e 0x1f9c40a8727102e 0x13d419c81c0806f 0x2bc1e8838f0732) (w 0x19fc36d820b00be 0x2040d480e10956 0xb4c2b5872b1056 0x122c2a3403f8a96)))) (q (q (q (w 0xfc38f87e90fd6 0x5c01c80b1006e 0x9c08e80190056 0x1e6a000c001000e) (w 0x1e3cc87130022 0x6c24b82b30065 0x460cb81d70842 0x12c4262813b02f9)) (q (w 0xd3c21b80e90022 0x460eb8197002a 0x400ac54d0f21 0x199401787a08037) (w 0xbc423581a90906 0xa8c3cc87130f26 0xa2013c54d0072 0x9c00b4029886e))) (q (q (w 0x1e4c1788006804f 0x1eaa003c2a30a9a 0x9c00388490aa2 0x6c00080390022) (w 0x241404487a0800f 0x1e4c016801d0f2a 0x9d43cb87990e26 0x153401c84150162)) (q (w 0x1d2008c075002e 0x6c0038011004e 0xf3c01140018002 0xe43ea84150c32) (w 0x1f340ee834704a2 0x16ac2188234800f 0x1f5403682fb0ea2 0x1c17d85aa8023))))) (q (q (q (q (w 0x24438085eb11da 0xe43ea84c30022 0xaf448240078786 0x1f3400580030fae) (w 0xe43ea8001000e 0x1f8438d87cf0f92 0x1e2eb80788007 0xe00a80030031)) (q (w 0x12fc23f839b0875 0x2b143af81290726 0x175c0038043100e 0x1e01c80b100c6) (w 0x2f456283470c31 0x940fc84b08023 0x24421d84bf0ebe 0x11fc4608701005e))) (q (q (w 0x22c41c986571152 0x1c2a5883d0022 0x18c01c80b10bae 0xfbc2ae806a800f) (w 0x130c06985e7123a 0xaba008c8a90e02 0x4420188a90e02 0x1faa003c0070806)) (q (w 0x112c24587f1011e 0x1c01c87ef0392 0x1e0018001002e 0x1e6a008c0390545) (w 0x152c3d0847f06a6 0xbc408b854d0392 0x4420186571182 0xc00380170e6a)))) (q (q (q (w 0x602380510002 0x111425e84bf0199 0x211c15481ed0292 0x186c360835506ae) (w 0x3e4460821f119a 0x29e443786570cbe 0x2142d9819512ce 0xe3c0a782b3101e)) (q (w 0x218c41a83050706 0x43fc82f10072 0xe00083c70ece 0x4c03b40078052) (w 0x41a381f100c2 0xe0c15980a30152 0x7741828437098a 0x442a787a88023))) (q (q (w 0xc1421b84c5013a 0x1c423800303ba 0x4a440740038002 0x130c1828383029e) (w 0xc01c886301a6 0x144000888d078e 0xb4144880e8007 0x1fe441a873f078e)) (q (w 0x20941828437111a 0x401c88630006 0x1cfc02883c70172 0xc412888d0ff2) (w 0x11c01c800110c6 0x932001c0a70003 0x62c10a400782d6 0x14e407c806f064a)))))) (q (q (q (q (w 0x22bc01d84f115e2 0x241437586ed0d62 0x23c203807109b2 0x1c058824709ae) (w 0x9d43a640118072 0xe7400080110a9a 0xe400180b10016 0x2e01c80030042)) (q (w 0x13c07180730061 0x164032401180aa 0x6642784013817e 0x1b14331840b0686) (w 0x2a4459484eb09c2 0x1bac37686b1118a 0x1e643d08483120a 0x4c20a850b0a9a))) (q (q (w 0x36049800c802b 0x5c009801500e9 0x2c01c80030162 0x2e02380510002) (w 0x2c1e380350001 0x3dc03480088027 0x1fc03e82e5089a 0x13b40ee8147016a)) (q (w 0x128c01c8331003e 0x43c00740158002 0x17ac3808982801f 0x5e2f384630606) (w 0xb9422680670011 0x77400a807f00fa 0x1a5200ac00109da 0x43c007824b02aa)))) (q (q (q (w 0xb2427a80850106 0x1439f800d101e 0xfec08e80010016 0xb5c1e880070022) (w 0x36000800b000a 0x128c01e827d0105 0x3e0b0800e8023 0x203c00b83ef0022)) (q (w 0x3406984c30252 0x1d141e8838f031a 0xfec16b80990cfe 0x114400a8825000e) (w 0x20d439f850b10de 0xf1c000800510c6 0x4c005888d0072 0x162445488d4801b))) (q (q (w 0x16c14389270ca2 0x113421780090556 0xb341008083010a 0xedc0c6800f07f6) (w 0x19fc40783c91716 0xfec0d483090ad6 0x209400382cd05d2 0x4c00682010006)) (q (w 0x218c41a873f061a 0xf1c000800504a2 0xe005888d0072 0x211c000854f0009) (w 0x144023800b0006 0x263008a 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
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
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h48 h52 h56 h58 h59 h63 h64 h109 h120 h122 h123 h125 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u109 (R u101 Z1891 101) 109)
  have u103 := (R u109 (R u101 Z1895 101) 109)
  have u97 := (R u109 (R u101 Z1898 101) 109)
  have u117 := (R u109 (R u101 Z1901 101) 109)
  have u45 := (R u109 Z2276 109)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2442044 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4051,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z875,Z1758,Z3384⟩,⟨⟨(R u71 Z330 71),Z4155,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1076,Z2225,Z3616⟩,⟨Z503,(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z2484 u128 128),Z3876⟩,⟨Z701,Z1540,(R u56 (R u52 Z2872 52) 56),Z3972⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4073,(R u1 Z45 1),(R u1 Z45 1)⟩,Z899,(R Z1865 u116 116),Z3445⟩,⟨(R u71 Z366 71),Z1129,Z2258,Z3690⟩,⟨Z550,(R (R Z1391 u89 89) u123 123),(R Z2566 u58 58),Z3906⟩,⟨(R u71 Z740 71),Z1580,(R u122 (R u121 Z2980 121) 122),Z3991⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4107 u48 48),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z947,(R u37 Z1915 37),Z3510⟩,⟨Z444,(R u71 Z1174 71),Z2346,Z3750⟩,⟨Z595,Z1434,(R u56 (R u52 Z2659 52) 56),Z3934⟩,⟨Z785,Z1600,(R (R Z3183 u30 30) u58 58),Z4011⟩⟩,⟨⟨⟨Z264,Z4135,Z264,Z264⟩,(R Z1018 u116 116),(R Z2141 u58 58),Z3570⟩,⟨Z473,Z1219,(R u109 Z2409 109),Z3830⟩,⟨(R u109 Z641 109),(R (R Z1496 u89 89) u125 125),Z2758,Z3952⟩,⟨Z806,(R Z1656 u128 128),Z3325,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4057,(R u65 Z25 65),(R u65 Z25 65)⟩,Z879,Z1773,Z3390⟩,⟨⟨(R u7 Z336 7),Z4160,(R u7 Z336 7),(R u7 Z336 7)⟩,(R Z1100 u30 30),Z2233,Z3632⟩,⟨Z520,(R (R (R Z1314 u28 28) u30 30) u58 58),(R u57 Z2490 57),Z3881⟩,⟨(R u7 Z707 7),Z1548,(R u57 Z2925 57),Z3977⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4078 u63 63),(R u65 Z68 65),(R u65 Z68 65)⟩,Z904,(R Z1869 u116 116),Z3454⟩,⟨(R u71 Z370 71),(R u7 Z1141 7),Z2264,Z3710⟩,⟨Z561,Z1422,(R (R (R Z2641 u113 113) u116 116) u123 123),Z3910⟩,⟨(R u71 Z749 71),Z1584,Z3052,Z3996⟩⟩,⟨⟨⟨Z164,Z4112,Z164,Z164⟩,Z956,(R u37 (R u7 Z1974 7) 37),Z3524⟩,⟨Z453,Z1187,(R (R Z2353 u45 45) u48 48),Z3757⟩,⟨Z599,Z1438,(R u52 Z2663 52),(R Z3938 u63 63)⟩,⟨Z791,(R (R (R Z1628 u28 28) u30 30) u64 64),Z3257,Z4017⟩⟩,⟨⟨⟨Z287,(R Z4140 u48 48),Z287,Z287⟩,(R Z1022 u116 116),Z2170,Z3577⟩,⟨Z480,(R Z1230 u120 120),Z2415,Z3854⟩,⟨Z656,Z1527,(R u56 Z2767 56),Z3958⟩,⟨(R u1 Z819 1),(R u37 (R u1 Z1672 1) 37),Z3336,Z4036⟩⟩⟩,⟨⟨⟨⟨Z35,Z4063,Z35,Z35⟩,Z884,(R (R Z1814 u97 97) u103 103),Z3425⟩,⟨⟨(R u7 Z340 7),(R Z4167 u63 63),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1106,Z2243,Z3645⟩,⟨Z526,(R (R Z1364 u28 28) u59 59),(R u57 Z2503 57),Z3898⟩,⟨(R u7 Z716 7),Z1554,(R (R (R u57 Z2929 57) u58 58) u59 59),Z3981⟩⟩,⟨⟨⟨Z87,(R Z4089 u48 48),Z87,Z87⟩,Z909,(R (R u37 (R Z1888 u5 5) 37) u45 45),Z3472⟩,⟨(R u1 Z398 1),(R u71 Z1158 71),Z2269,Z3716⟩,⟨(R Z570 u28 28),Z1426,(R u52 Z2649 52),Z3922⟩,⟨Z759,Z1589,(R u57 Z3110 57),Z4000⟩⟩,⟨⟨⟨Z183,(R Z4118 u48 48),Z183,Z183⟩,Z970,(R u57 Z2067 57),Z3530⟩,⟨Z457,Z1196,(R u109 Z2362 109),Z3801⟩,⟨(R (R Z623 u5 5) u45 45),Z1447,(R u52 Z2667 52),Z3942⟩,⟨Z797,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z3262 u123 123) u128 128),Z4022⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4145,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1032,(R Z2194 u59 59),Z3591⟩,⟨Z484,(R u57 Z1239 57),Z2427,Z3861⟩,⟨(R Z678 u30 30),Z1531,Z2773,Z3962⟩,⟨(R u65 Z840 65),Z1726,Z3352,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4068,(R u1 Z39 1),(R u1 Z39 1)⟩,Z892,(R u52 Z1824 52),Z3434⟩,⟨(R u71 Z362 71),Z1124,Z2254,Z3666⟩,⟨Z541,Z1384,(R u52 Z2544 52),Z3902⟩,⟨(R u7 Z723 7),Z1559,(R u122 (R u121 Z2976 121) 122),Z3985⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4101 u63 63),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z926,(R u37 Z1911 37),Z3498⟩,⟨(R u65 Z424 65),(R u71 Z1167 71),(R u109 (R u101 Z2311 101) 109),Z3742⟩,⟨Z579,Z1430,(R u56 (R u52 Z2654 52) 56),(R Z3926 u48 48)⟩,⟨Z772,Z1594,Z3166,Z4005⟩⟩,⟨⟨⟨Z187,(R Z4130 u63 63),Z187,Z187⟩,Z999,Z2128,Z3564⟩,⟨Z467,(R u56 Z1202 56),(R Z2381 u102 102),Z3824⟩,⟨(R u109 Z629 109),(R Z1471 u30 30),(R u37 Z2719 37),Z3946⟩,⟨Z801,Z1637,Z3319,(R Z4027 u48 48)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4150 u48 48),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1054,(R (R Z2220 u105 105) u123 123),Z3612⟩,⟨Z493,(R u57 Z1248 57),Z2466,Z3868⟩,⟨Z697,Z1536,(R Z2832 u63 63),Z3966⟩,⟨Z865,Z1735,Z3373,Z4047⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4053,(R u65 Z19 65),(R u65 Z19 65)⟩,Z876,(R (R Z1761 u97 97) u102 102),Z3385⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u103 103),Z4156,(R (R u71 (R Z333 u69 69) 71) u103 103),(R (R u71 (R Z333 u69 69) 71) u103 103)⟩,Z1080,Z2226,Z3617⟩,⟨Z509,(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z2485 u128 128),Z3877⟩,⟨Z702,Z1541,(R (R u56 Z2883 56) u64 64),(R Z3973 u48 48)⟩⟩,⟨⟨⟨Z61,Z4074,Z61,Z61⟩,Z901,Z1866,Z3446⟩,⟨(R u71 Z367 71),(R u7 Z1132 7),Z2260,Z3691⟩,⟨Z551,(R Z1392 u123 123),(R (R Z2590 u113 113) u116 116),Z3907⟩,⟨(R u71 Z742 71),Z1581,(R u122 (R u121 Z2981 121) 122),(R Z3992 u48 48)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4108,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z948,(R u37 (R u7 Z1962 7) 37),Z3519⟩,⟨Z446,(R u71 Z1175 71),Z2348,Z3752⟩,⟨Z596,Z1435,(R u56 (R u52 Z2660 52) 56),Z3935⟩,⟨Z787,Z1606,(R (R (R Z3184 u30 30) u58 58) u64 64),Z4014⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4137,(R Z269 u5 5),(R Z269 u5 5)⟩,(R Z1019 u116 116),(R Z2142 u58 58),Z3572⟩,⟨Z477,Z1220,(R u109 Z2411 109),Z3833⟩,⟨(R Z646 u69 69),(R Z1497 u125 125),Z2762,(R Z3953 u48 48)⟩,⟨Z811,(R Z1657 u128 128),Z3327,(R Z4033 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4058 u48 48),(R u65 Z26 65),(R u65 Z26 65)⟩,Z881,Z1788,Z3395⟩,⟨⟨(R u7 Z337 7),(R Z4161 u63 63),(R u7 Z337 7),(R u7 Z337 7)⟩,(R Z1102 u30 30),Z2237,Z3633⟩,⟨Z522,(R Z1335 u89 89),(R u57 Z2493 57),Z3895⟩,⟨(R u7 Z710 7),Z1550,(R u57 Z2926 57),Z3978⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4079,(R u65 Z69 65),(R u65 Z69 65)⟩,Z906,(R Z1870 u116 116),Z3458⟩,⟨Z386,(R u7 Z1143 7),Z2266,Z3712⟩,⟨Z564,Z1423,(R (R (R Z2642 u113 113) u116 116) u123 123),Z3915⟩,⟨(R u71 Z751 71),Z1585,(R (R (R (R Z3075 u28 28) u58 58) u59 59) u64 64),Z3997⟩⟩,⟨⟨⟨Z179,(R Z4113 u63 63),Z179,Z179⟩,Z958,(R Z2033 u48 48),Z3525⟩,⟨Z454,(R u56 Z1191 56),(R u109 Z2356 109),Z3763⟩,⟨Z602,Z1439,(R u56 (R u52 Z2664 52) 56),Z3939⟩,⟨Z794,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z3258 u123 123) u125 125) u128 128),Z4018⟩⟩,⟨⟨⟨Z290,Z4141,Z290,Z290⟩,Z1023,(R Z2191 u59 59),Z3578⟩,⟨Z481,(R Z1231 u120 120),Z2418,Z3858⟩,⟨Z657,Z1528,(R u56 Z2768 56),(R Z3959 u63 63)⟩,⟨(R u1 Z821 1),(R u37 (R u1 Z1677 1) 37),Z3337,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4064 u63 63),(R u1 Z36 1),(R u1 Z36 1)⟩,Z887,(R (R Z1817 u97 97) u103 103),Z3430⟩,⟨(R u7 Z342 7),Z1108,Z2250,Z3661⟩,⟨Z529,(R (R Z1365 u28 28) u59 59),(R u57 Z2506 57),Z3899⟩,⟨(R u7 Z719 7),Z1555,(R u122 (R u121 Z2973 121) 122),Z3982⟩⟩,⟨⟨⟨Z88,Z4091,Z88,Z88⟩,Z910,(R u37 Z1907 37),Z3488⟩,⟨Z410,(R u71 Z1161 71),Z2270,Z3718⟩,⟨(R Z571 u28 28),Z1427,(R u52 Z2650 52),Z3923⟩,⟨Z761,Z1590,(R u57 Z3112 57),Z4001⟩⟩,⟨⟨⟨Z184,Z4120,Z184,Z184⟩,Z973,(R u57 Z2074 57),Z3531⟩,⟨Z459,(R u56 Z1197 56),(R u109 Z2365 109),Z3820⟩,⟨(R (R Z625 u5 5) u45 45),(R Z1468 u30 30),(R u37 Z2706 37),Z3943⟩,⟨Z798,Z1633,(R (R Z3263 u123 123) u125 125),Z4023⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z4146 u63 63),(R u7 Z306 7),(R u7 Z306 7)⟩,(R Z1046 u5 5),Z2205,Z3593⟩,⟨Z485,(R u57 Z1242 57),Z2462,Z3862⟩,⟨Z680,Z1532,(R (R (R Z2800 u102 102) u117 117) u120 120),Z3963⟩,⟨(R u65 Z849 65),Z1727,Z3353,(R Z4043 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4070,(R u1 Z41 1),(R u1 Z41 1)⟩,Z894,(R u52 Z1830 52),Z3437⟩,⟨(R u71 Z363 71),Z1126,Z2255,Z3668⟩,⟨Z545,(R Z1388 u89 89),(R u52 Z2553 52),Z3903⟩,⟨(R u7 Z725 7),Z1564,(R u122 (R u121 Z2977 121) 122),Z3987⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4103,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z940,(R u37 Z1912 37),Z3500⟩,⟨(R (R Z436 u89 89) u105 105),(R u71 Z1169 71),(R u109 (R u101 Z2317 101) 109),Z3745⟩,⟨Z588,Z1431,(R u52 Z2655 52),Z3927⟩,⟨Z775,Z1595,(R (R Z3179 u58 58) u64 64),Z4008⟩⟩,⟨⟨⟨Z247,Z4132,Z247,Z247⟩,Z1002,Z2130,Z3566⟩,⟨Z469,Z1209,Z2382,Z3827⟩,⟨Z631,(R Z1472 u30 30),Z2722,Z3948⟩,⟨Z802,Z1638,Z3321,Z4028⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z4151 u48 48),(R u71 Z319 71),(R u71 Z319 71)⟩,(R (R Z1072 u69 69) u117 117),(R Z2221 u123 123),Z3613⟩,⟨Z496,(R u57 Z1250 57),Z2472,Z3873⟩,⟨Z698,Z1537,Z2850,Z3968⟩,⟨Z866,Z1752,Z3375,Z4048⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4054,(R u65 Z21 65),(R u65 Z21 65)⟩,Z877,(R (R Z1763 u97 97) u102 102),Z3386⟩,⟨⟨Z334,(R Z4157 u63 63),Z334,Z334⟩,Z1083,Z2227,Z3619⟩,⟨Z512,(R (R Z1312 u28 28) u58 58),(R Z2486 u128 128),Z3878⟩,⟨Z703,Z1542,(R u57 Z2923 57),Z3974⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4076,(R u65 Z65 65),(R u65 Z65 65)⟩,Z902,(R Z1867 u116 116),Z3449⟩,⟨(R u71 Z368 71),(R u7 Z1135 7),Z2261,Z3707⟩,⟨Z553,(R (R Z1393 u89 89) u123 123),Z2594,Z3908⟩,⟨(R u71 Z745 71),Z1582,(R u122 (R u121 Z2982 121) 122),Z3993⟩⟩,⟨⟨⟨Z141,Z4109,Z141,Z141⟩,Z950,(R u37 (R u7 Z1971 7) 37),Z3521⟩,⟨Z450,Z1182,Z2349,Z3754⟩,⟨Z597,Z1436,(R u52 Z2661 52),Z3936⟩,⟨Z788,Z1614,(R u122 Z3202 122),Z4015⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4138,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1020 u116 116),(R Z2143 u58 58),Z3574⟩,⟨Z478,Z1222,(R u109 Z2412 109),Z3835⟩,⟨Z652,(R (R Z1498 u89 89) u125 125),(R u56 Z2764 56),Z3954⟩,⟨(R u1 Z814 1),(R Z1658 u128 128),Z3328,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4059,(R u65 Z31 65),(R u65 Z31 65)⟩,Z882,Z1799,Z3401⟩,⟨⟨(R u7 Z338 7),Z4165,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1104,Z2238,Z3635⟩,⟨Z523,Z1341,(R u57 Z2497 57),Z3896⟩,⟨(R u7 Z713 7),Z1551,(R u57 Z2927 57),(R Z3979 u63 63)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4085,(R u65 Z70 65),(R u65 Z70 65)⟩,Z907,(R u37 Z1873 37),Z3469⟩,⟨(R u1 Z389 1),(R u7 Z1146 7),Z2267,Z3713⟩,⟨(R Z567 u28 28),Z1424,(R (R (R Z2644 u113 113) u116 116) u123 123),Z3916⟩,⟨Z754,Z1586,(R u122 Z3094 122),(R Z3998 u63 63)⟩⟩,⟨⟨⟨Z181,Z4114,Z181,Z181⟩,Z961,Z2055,Z3527⟩,⟨Z455,Z1193,(R u109 Z2358 109),Z3774⟩,⟨Z605,Z1440,(R u56 (R u52 Z2665 52) 56),Z3940⟩,⟨Z795,(R (R Z1630 u30 30) u64 64),(R (R (R Z3259 u123 123) u125 125) u128 128),Z4019⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),Z4142,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,Z1025,Z2192,Z3579⟩,⟨Z482,(R Z1232 u120 120),(R u109 Z2420 109),Z3859⟩,⟨Z659,Z1529,Z2770,Z3960⟩,⟨(R u1 Z823 1),(R u37 (R u1 Z1678 1) 37),Z3339,Z4039⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4065,(R u1 Z37 1),(R u1 Z37 1)⟩,Z888,Z1818,Z3432⟩,⟨(R u7 Z343 7),Z1112,Z2251,Z3663⟩,⟨Z535,(R (R Z1366 u28 28) u59 59),Z2511,Z3900⟩,⟨(R u7 Z720 7),Z1556,(R u122 (R u121 Z2974 121) 122),Z3983⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4097,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z915,(R u37 Z1909 37),Z3491⟩,⟨(R u65 Z415 65),(R u71 Z1163 71),Z2273,Z3722⟩,⟨(R Z572 u28 28),Z1428,(R u56 (R u52 Z2652 52) 56),Z3924⟩,⟨Z764,Z1591,(R u57 Z3123 57),Z4002⟩⟩,⟨⟨⟨Z185,Z4126,Z185,Z185⟩,(R u52 Z977 52),Z2117,Z3534⟩,⟨Z460,Z1199,Z2368,Z3821⟩,⟨Z626,(R Z1469 u30 30),(R u37 Z2710 37),Z3944⟩,⟨Z799,Z1634,Z3317,Z4025⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z4147 u48 48),(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z1049 u5 5),(R (R Z2217 u105 105) u123 123),Z3596⟩,⟨Z490,(R u57 Z1244 57),Z2463,Z3864⟩,⟨Z688,Z1534,(R (R (R Z2802 u102 102) u117 117) u120 120),Z3964⟩,⟨(R (R Z859 u89 89) u113 113),Z1729,Z3359,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4071,(R u1 Z43 1),(R u1 Z43 1)⟩,Z895,Z1851,Z3439⟩,⟨(R u71 Z364 71),Z1127,Z2256,Z3670⟩,⟨Z546,(R (R Z1389 u89 89) u123 123),(R u52 Z2557 52),Z3904⟩,⟨(R u71 Z736 71),Z1565,(R u122 (R u121 Z2978 121) 122),Z3988⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4105,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z944,(R u37 Z1913 37),Z3501⟩,⟨Z440,(R u71 Z1171 71),(R (R u109 (R Z2325 u105 105) 109) u125 125),Z3746⟩,⟨Z593,Z1432,(R u52 Z2656 52),Z3928⟩,⟨(R Z780 u48 48),Z1597,(R (R (R Z3180 u30 30) u58 58) u64 64),Z4009⟩⟩,⟨⟨⟨Z261,(R Z4133 u48 48),Z261,Z261⟩,Z1004,(R Z2138 u58 58),Z3568⟩,⟨Z470,Z1210,(R (R (R Z2406 u45 45) u48 48) u63 63),Z3828⟩,⟨(R u109 Z632 109),Z1487,Z2753,Z3949⟩,⟨Z803,(R Z1654 u128 128),Z3322,Z4029⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z4152 u48 48) u63 63),(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R Z1073 u69 69) u117 117),(R (R Z2222 u105 105) u123 123),Z3614⟩,⟨Z497,(R u57 Z1251 57),Z2476,Z3874⟩,⟨Z699,Z1538,(R (R (R Z2855 u103 103) u117 117) u120 120),Z3969⟩,⟨Z869,Z1753,Z3380,(R Z4049 u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4056,(R u65 Z22 65),(R u65 Z22 65)⟩,Z878,Z1765,Z3388⟩,⟨⟨(R u7 Z335 7),Z4159,(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z1098 u30 30),Z2231,Z3620⟩,⟨Z515,(R (R Z1313 u30 30) u58 58),(R Z2487 u128 128),Z3879⟩,⟨Z704,Z1543,(R u57 Z2924 57),Z3975⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4077,(R u65 Z66 65),(R u65 Z66 65)⟩,Z903,(R Z1868 u116 116),Z3452⟩,⟨(R u71 Z369 71),(R u7 Z1137 7),Z2262,Z3708⟩,⟨Z559,Z1421,(R u52 Z2600 52),Z3909⟩,⟨(R u71 Z748 71),Z1583,(R u122 Z2998 122),Z3994⟩⟩,⟨⟨⟨Z161,Z4111,Z161,Z161⟩,Z952,(R u37 (R u7 Z1973 7) 37),Z3522⟩,⟨Z452,Z1184,(R (R Z2351 u45 45) u48 48),Z3756⟩,⟨Z598,Z1437,(R u52 Z2662 52),(R Z3937 u63 63)⟩,⟨Z790,(R (R Z1627 u28 28) u30 30),(R (R Z3208 u125 125) u128 128),(R Z4016 u63 63)⟩⟩,⟨⟨⟨Z285,(R Z4139 u63 63),Z285,Z285⟩,(R Z1021 u116 116),(R Z2165 u105 105),Z3575⟩,⟨Z479,Z1225,Z2414,Z3841⟩,⟨Z654,(R (R Z1499 u89 89) u125 125),(R u56 Z2766 56),Z3957⟩,⟨(R u1 Z817 1),(R u37 (R u1 Z1666 1) 37),Z3333,Z4035⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z4062,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,Z883,(R (R Z1813 u97 97) u103 103),Z3412⟩,⟨⟨(R u7 Z339 7),(R Z4166 u63 63),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1105,Z2239,Z3641⟩,⟨Z525,(R (R Z1363 u28 28) u59 59),(R u57 Z2499 57),Z3897⟩,⟨(R u7 Z714 7),Z1553,(R u57 Z2928 57),Z3980⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4087,(R u65 Z71 65),(R u65 Z71 65)⟩,Z908,(R u37 Z1880 37),Z3471⟩,⟨(R u1 Z392 1),(R u7 Z1149 7),Z2268,Z3715⟩,⟨(R Z569 u28 28),Z1425,(R u56 (R u52 Z2648 52) 56),Z3921⟩,⟨Z758,Z1588,(R (R (R Z3103 u116 116) u123 123) u128 128),Z3999⟩⟩,⟨⟨⟨Z182,Z4116,Z182,Z182⟩,Z964,(R (R (R Z2060 u102 102) u103 103) u120 120),Z3528⟩,⟨Z456,(R u56 Z1195 56),(R u109 Z2359 109),Z3780⟩,⟨(R (R Z621 u5 5) u45 45),Z1444,(R u56 (R u52 Z2666 52) 56),Z3941⟩,⟨Z796,(R (R Z1631 u28 28) u64 64),(R (R (R Z3260 u123 123) u125 125) u128 128),Z4020⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4144,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1028,(R Z2193 u59 59),Z3589⟩,⟨Z483,(R Z1234 u120 120),(R u109 Z2424 109),Z3860⟩,⟨(R Z675 u30 30),Z1530,Z2771,Z3961⟩,⟨(R u1 Z830 1),Z1712,Z3351,Z4041⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4067,(R u1 Z38 1),(R u1 Z38 1)⟩,Z891,(R u52 Z1821 52),Z3433⟩,⟨Z360,Z1123,Z2253,Z3665⟩,⟨Z540,Z1373,Z2541,Z3901⟩,⟨(R u7 Z722 7),Z1558,(R u122 (R u121 Z2975 121) 122),Z3984⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4099,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z917,(R u37 Z1910 37),Z3495⟩,⟨(R u65 Z418 65),(R u71 Z1165 71),(R u109 (R u101 Z2304 101) 109),Z3724⟩,⟨Z577,Z1429,(R u56 (R u52 Z2653 52) 56),(R Z3925 u48 48)⟩,⟨Z770,Z1592,Z3158,Z4003⟩⟩,⟨⟨⟨Z186,Z4128,Z186,Z186⟩,(R Z991 u28 28),Z2124,Z3563⟩,⟨Z462,(R u56 Z1200 56),Z2371,Z3823⟩,⟨Z628,(R Z1470 u30 30),(R u37 Z2716 37),Z3945⟩,⟨Z800,Z1635,Z3318,Z4026⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z4148 u48 48),(R u7 Z316 7),(R u7 Z316 7)⟩,Z1051,(R (R Z2219 u105 105) u123 123),Z3610⟩,⟨Z491,(R u57 Z1245 57),Z2465,Z3866⟩,⟨Z696,Z1535,Z2806,Z3965⟩,⟨Z864,Z1732,Z3372,Z4045⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z4072 u48 48),(R u1 Z44 1),(R u1 Z44 1)⟩,Z897,Z1857,Z3443⟩,⟨(R u71 Z365 71),Z1128,Z2257,Z3689⟩,⟨Z547,(R (R Z1390 u89 89) u123 123),Z2560,Z3905⟩,⟨(R u71 Z739 71),(R Z1579 u63 63),(R u122 (R u121 Z2979 121) 122),Z3990⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4106,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z945,(R u37 Z1914 37),Z3505⟩,⟨Z443,(R u71 Z1172 71),Z2329,Z3749⟩,⟨Z594,Z1433,(R u56 (R u52 Z2658 52) 56),Z3933⟩,⟨(R Z782 u48 48),Z1598,(R (R (R Z3181 u30 30) u58 58) u64 64),(R Z4010 u48 48)⟩⟩,⟨⟨⟨Z263,Z4134,Z263,Z263⟩,Z1017,(R Z2140 u58 58),Z3569⟩,⟨Z472,Z1213,(R (R Z2407 u48 48) u63 63),Z3829⟩,⟨(R u109 Z635 109),(R (R Z1495 u89 89) u125 125),(R u56 Z2755 56),Z3951⟩,⟨Z804,(R Z1655 u128 128),Z3324,Z4031⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4153,(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R Z1075 u69 69) u117 117),Z2223,Z3615⟩,⟨Z499,Z1288,(R Z2482 u128 128),Z3875⟩,⟨Z700,Z1539,(R (R (R Z2856 u103 103) u117 117) u120 120),Z3971⟩,⟨Z873,Z1754,Z3382,Z4050⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
