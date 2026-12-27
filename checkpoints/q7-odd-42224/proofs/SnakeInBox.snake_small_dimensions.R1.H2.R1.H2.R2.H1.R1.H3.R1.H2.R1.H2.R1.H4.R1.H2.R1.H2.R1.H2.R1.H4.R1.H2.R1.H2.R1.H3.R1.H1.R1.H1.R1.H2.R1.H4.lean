import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s2456813 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 12416622761) (lf 62129454227529) (lf 3260747)) (node (lf 14027202705) (lf 1153027620231053472) (lf 69826572574823) (lf 196615)) (node (lf 55528357437477) (lf 663631) (lf 16712016057) (lf 139649252048936)) (node (lf 1062946280693907596) (lf 139103322218701) (lf 3482023) (lf 16643981379))) (node (node (lf 11074183301) (lf 12550750362) (lf 128108608430249) (lf 3375461)) (node (lf 98966516703364) (lf 125907840344261) (lf 9372026984762097385646) (lf 12482723864)) (node (lf 1368103) (lf 132506252353741) (lf 14093884496544902529118) (lf 12080144436)) (node (lf 12819226791) (lf 1843297) (lf 3522841) (lf 15033172047))) (node (node (lf 92368641532036) (lf 8388976669) (lf 68727060930667) (lf 3211631)) (node (lf 121506840682651) (lf 1044949476249747652) (lf 9445818464107210014896) (lf 94568469331996)) (node (lf 10920940892388331929608) (lf 1818822) (lf 141304359002305) (lf 13893058618)) (node (lf 132503030849709) (lf 1153045214430625952) (lf 3522861) (lf 139652204838996))) (node (node (lf 1187857) (lf 140200686117039) (lf 132507057823917) (lf 3506553)) (node (lf 53330676293657) (lf 1679437) (lf 2040021) (lf 94569274638376)) (node (lf 129205167022243) (lf 122060556427418) (lf 9482770506747171700960) (lf 125357211287616)) (node (lf 3959857203) (lf 131407277777063) (lf 3408193) (lf 136355548954736)))) (node (node (node (lf 13020446852) (lf 16711622825) (lf 57731139051561) (lf 3211601)) (node (lf 29138736029715) (lf 811075) (lf 132507192090855) (lf 12080021511)) (node (lf 55528894341157) (lf 1712335) (lf 8389615707) (lf 13087637548)) (node (lf 4228259887) (lf 139103053652125) (lf 3211529) (lf 17047249022))) (node (node (lf 73735) (lf 3959857181) (lf 136905372803241) (lf 3506533)) (node (lf 18143619751945) (lf 117111747289221) (lf 13577312605488510992464) (lf 13422362648)) (node (lf 11342766243) (lf 123709085524113) (lf 14093884494345342271550) (lf 13893009460)) (node (lf 1450033) (lf 6510321745) (lf 3227943) (lf 16643981391))) (node (node (lf 86321394720901) (lf 1564735) (lf 62129722662957) (lf 3441009)) (node (lf 720662262378037388) (lf 1044949476249731208) (lf 1007735) (lf 10469531676)) (node (lf 8560081976655523119240) (lf 8120868937) (lf 141304358904033) (lf 126456320278586)) (node (lf 106114751766697) (lf 7181492323) (lf 3424565) (lf 136354475212896))) (node (node (lf 5436088337) (lf 17114325167) (lf 139104127590573) (lf 3375485)) (node (lf 123708011454621) (lf 6241755205) (lf 2072757) (lf 11274838056)) (node (lf 3288703013) (lf 68725987057749) (lf 9482770504547611443392) (lf 138551351017536)) (node (lf 3959840787) (lf 1071984270166769830) (lf 3547567) (lf 139654620758136)))) (node (node (node (lf 4630683653) (lf 1531963) (lf 66527500509225) (lf 3391829)) (node (lf 29138736029701) (lf 55530505183301) (lf 132507192058031) (lf 15301640199)) (node (lf 99517413499043) (lf 1712209) (lf 8523833403) (lf 125355869110316)) (node (lf 7449600047) (lf 69825498701915) (lf 3211535) (lf 125357748158536))) (node (node (lf 22541129293829) (lf 4362510381) (lf 1925227) (lf 3457383)) (node (lf 32437673615379) (lf 8412670172895966150788) (lf 13577312604388730732592) (lf 15033171992)) (node (lf 15503515811) (lf 5704933395) (lf 140754603065566) (lf 126455917625396)) (node (lf 62126769446957) (lf 123710025212065) (lf 3408169) (lf 17046683727))) (node (node (lf 95118293049477) (lf 69823216705583) (lf 68726792429613) (lf 3359091)) (node (lf 990879889489035404) (lf 876623) (lf 1007699) (lf 116558702215196)) (node (lf 1400875) (lf 6510157849) (lf 141304224751809) (lf 139650460008506)) (node (lf 132504104607917) (lf 13134550210374361710628) (lf 3359035) (lf 131956697071716))) (node (node (lf 10805715085) (lf 4362592289) (lf 9298240007368016167084) (lf 3473789)) (node (lf 11476983971) (lf 14832771277) (lf 1135043460841767092) (lf 13892911144)) (node (lf 97318390292645) (lf 123709890978005) (lf 3195139) (lf 14228676692)) (node (lf 1387137825643986964) (lf 66527500755045) (lf 3293509) (lf 1387137825643986964)))) (node (node (node (lf 13221568645) (lf 104466155389082) (lf 132506789404873) (lf 3211615)) (node (lf 46732801122309) (lf 55531042021381) (lf 140203773452463) (lf 10469212184)) (node (lf 125905692598437) (lf 62128917192721) (lf 17249050861) (lf 138550008840236)) (node (lf 16040468655) (lf 140202833862875) (lf 3326223) (lf 138551887888456))) (node (node (lf 79791760533807327459983364) (lf 8389140509) (lf 16040943787) (lf 3441003)) (node (lf 14631256219) (lf 1035941177416278210) (lf 132507192074449) (lf 16643981336)) (node (lf 26940786663461) (lf 6241820741) (lf 140203706269886) (lf 139650057355316)) (node (lf 62126769446929) (lf 1013431976714698912) (lf 3195179) (lf 126458065109076))) (node (node (lf 647215) (lf 106115691405487) (lf 132507057873069) (lf 3408249)) (node (lf 1318945) (lf 1925325) (lf 679987) (lf 131951865233436)) (node (lf 102815948431523) (lf 6376104027) (lf 141303956250849) (lf 12885549120)) (node (lf 132503030800529) (lf 108203214782563847118798918) (lf 3326269) (lf 131956831289446))) (node (node (lf 11879456905) (lf 141300197744801) (lf 1957999) (lf 3408255)) (node (lf 55528088969251) (lf 13758931085) (lf 2039929) (lf 126455112319016)) (node (lf 130303739125901) (lf 139103053766813) (lf 3293443) (lf 15302418532)) (node (lf 1515687) (lf 62129454243881) (lf 3342663) (lf 1515687))))) (node (node (node (node (lf 1335429) (lf 16711622837) (lf 62129454227497) (lf 3293515)) (node (lf 7674638256168252833928) (lf 1153027619828400288) (lf 69826572574767) (lf 10469212167)) (node (lf 29139809902597) (lf 647239) (lf 140754200363192) (lf 98967589650476)) (node (lf 1062944631225090188) (lf 123709890863261) (lf 3514795) (lf 16644595832))) (node (node (lf 13221666949) (lf 4362559541) (lf 136904835899593) (lf 3391845)) (node (lf 116558702747780) (lf 112713432342661) (lf 9372022478413690945710) (lf 12885426200)) (node (lf 56628003282983) (lf 123709085556881) (lf 14093884496544902529086) (lf 13087703092)) (node (lf 16040452263) (lf 6510338141) (lf 3195163) (lf 15301640271))) (node (node (lf 109960827576452) (lf 11658630516849915559964) (lf 68726792478821) (lf 3285391)) (node (lf 86322065875085) (lf 936859236700815496) (lf 9445818464107209818288) (lf 98966515908636)) (node (lf 10920940892388331913224) (lf 6510256201) (lf 141304358969585) (lf 116560715481146)) (node (lf 106114751783081) (lf 6913040483) (lf 3178801) (lf 125359358771296))) (node (node (lf 2214731785) (lf 12819325103) (lf 139104396091597) (lf 3539321)) (node (lf 87046200935750735069642768) (lf 5436448837) (lf 2039989) (lf 98967321215016)) (node (lf 1053937981860438178) (lf 1810525) (lf 9482770506747171700928) (lf 126456722931776)) (node (lf 3557187619) (lf 130857454854342) (lf 3440961) (lf 138554572243056)))) (node (node (node (lf 1089541) (lf 106115288703145) (lf 66528037642313) (lf 3244369)) (node (lf 46730922074131) (lf 1614019) (lf 140203907735787) (lf 12885426183)) (node (lf 55528894275589) (lf 1695943) (lf 8389615675) (lf 109962706092076)) (node (lf 7449485359) (lf 9298167940976811344076) (lf 3326217) (lf 13422420040))) (node (node (lf 319495) (lf 8389091381) (lf 132506789159081) (lf 3539301)) (node (lf 2214797321) (lf 125908377182341) (lf 13577312605488510992432) (lf 647192)) (node (lf 127004935774371) (lf 132505178546321) (lf 115457101795695841518534718) (lf 116560312827956)) (node (lf 62125695688745) (lf 53332555735073) (lf 3309863) (lf 16644694136))) (node (node (lf 95117487743109) (lf 69823350956091) (lf 68727060930637) (lf 3457393)) (node (lf 990879889489084564) (lf 647245) (lf 974947) (lf 13087506460)) (node (lf 8560118005452542083208) (lf 5704851481) (lf 141304358904001) (lf 131953878499386)) (node (lf 97318390276241) (lf 1876069) (lf 3473717) (lf 138553498501216))) (node (node (lf 5436219409) (lf 1144019871287689390) (lf 130307497500845) (lf 3391869)) (node (lf 123708011454609) (lf 7315497029) (lf 1876181) (lf 13087604776)) (node (lf 7315267629) (lf 68725718556749) (lf 9482761497348356702400) (lf 139650862661696)) (node (lf 1482805) (lf 130857387475110) (lf 3178821) (lf 139654889193596)))) (node (node (node (lf 4630814725) (lf 4228341803) (lf 128108608659657) (lf 3424597)) (node (lf 46730922074117) (lf 55531042054213) (lf 140203907735727) (lf 16107044871)) (node (lf 125905692565667) (lf 62128917192781) (lf 2072701) (lf 126455380754476)) (node (lf 11879702699) (lf 69825498701855) (lf 3244303) (lf 126457259802696))) (node (node (lf 22541666164741) (lf 4362510365) (lf 109412288176133265261609002) (lf 3539303)) (node (lf 10404369013426501156891) (lf 1630279) (lf 132507192107241) (lf 15301640216)) (node (lf 15503581351) (lf 1744981) (lf 140754603065534) (lf 131953475846196)) (node (lf 62125695672337) (lf 141302345490641) (lf 3424553) (lf 17047347326))) (node (node (lf 112711552966797) (lf 69823216705567) (lf 110016824868412175078228012) (lf 3391859)) (node (lf 4228128799) (lf 12175328519692063703106) (lf 1007667) (lf 123155772080156)) (node (lf 10994520702001000833058) (lf 8120967193) (lf 141304224686305) (lf 12885450816)) (node (lf 132503030833297) (lf 13134568226422339960868) (lf 3195197) (lf 136354743648356))) (node (node (lf 11879456909) (lf 1441187619047604256) (lf 8855504637150434525356) (lf 3539325)) (node (lf 93469629776035) (lf 15906513101) (lf 8523817079) (lf 116559507521576)) (node (lf 130304007577771) (lf 139103322218715) (lf 3227907) (lf 15033172035)) (node (lf 101167217803412) (lf 57731273498665) (lf 3211591) (lf 101167217803412)))) (node (node (node (lf 10000375941) (lf 12752216234) (lf 132506789404841) (lf 3318163)) (node (lf 99516339626117) (lf 97926090784102505085681668) (lf 9372026984762366017742) (lf 11274616856)) (node (lf 99517145063557) (lf 101553310987325458780586000) (lf 16980484317) (lf 139649520484396)) (node (lf 11745452199) (lf 17114603743) (lf 3490065) (lf 139651399532616))) (node (node (lf 92918464454789) (lf 3557138461) (lf 130857723322538) (lf 3178861)) (node (lf 1286173) (lf 1646665) (lf 141303419363505) (lf 16912449560)) (node (lf 10920940892388331929636) (lf 12544200348022960848916) (lf 141304359002361) (lf 105565599039546)) (node (lf 91880723694654925561987088) (lf 1153045214564941984) (lf 3260715) (lf 131955623329876))) (node (node (lf 9961593105864873607174) (lf 140200686117051) (lf 130307900350637) (lf 3424633)) (node (lf 35736342749209) (lf 1794243) (lf 13651140118577370775602) (lf 136349911810076)) (node (lf 129204227498147) (lf 14967087323) (lf 141303956250817) (lf 13893107776)) (node (lf 132504104607889) (lf 108203214782563847118798886) (lf 3277119) (lf 136354877866086))) (node (node (lf 14026940553) (lf 869299194036617376) (lf 62129856929895) (lf 3441023)) (node (lf 55528894275619) (lf 15906611405) (lf 206716307161192) (lf 131952670539816)) (node (lf 130304007577765) (lf 123709890928845) (lf 3326211) (lf 15436636262)) (node (lf 1564839) (lf 66527500755017) (lf 3162443) (lf 1564839))))) (node (node (node (node (lf 1597573) (lf 12953526441) (lf 66527500738633) (lf 3342667)) (node (lf 10109185075051814354963) (lf 565315) (lf 69826438324327) (lf 11274616839)) (node (lf 55528894308389) (lf 778319) (lf 8523849851) (lf 102266124582956)) (node (lf 1062946280693858444) (lf 139103322218653) (lf 3547567) (lf 16912449603))) (node (node (lf 13221798021) (lf 8389140539) (lf 128108474212521) (lf 3424613)) (node (lf 116560313417877) (lf 117111478853765) (lf 1974385) (lf 548888)) (node (lf 10846892702916925472774) (lf 132505178579089) (lf 14093884496544902398014) (lf 109963242962996)) (node (lf 16040583343) (lf 6510338129) (lf 3178785) (lf 16107044943))) (node (node (lf 1155085) (lf 11658900736126495326236) (lf 68727060930661) (lf 3375473)) (node (lf 121506572230805) (lf 1044945627757707400) (lf 9445818464106941382832) (lf 102265050841116)) (node (lf 6789194545579406164104) (lf 8120967253) (lf 141304358969569) (lf 123157785346106)) (node (lf 132503030849705) (lf 7181475939) (lf 3375413) (lf 126458870415456))) (node (node (lf 3288473609) (lf 17114325179) (lf 139104396091565) (lf 3187075)) (node (lf 106113677893777) (lf 6241787981) (lf 2072805) (lf 102265856147496)) (node (lf 1053944579064422562) (lf 68725987057755) (lf 9482770506747171569856) (lf 131954281152576)) (node (lf 3557187603) (lf 130857454854310) (lf 3473729) (lf 139654083887216)))) (node (node (node (lf 2483101701) (lf 136902151184553) (lf 66528037642281) (lf 3293521)) (node (lf 46732801122323) (lf 1630403) (lf 132507192090799) (lf 14227767303)) (node (lf 95119098552483) (lf 1827023) (lf 8523833451) (lf 116559775957036)) (node (lf 4228243495) (lf 9298154428528259072156) (lf 3326221) (lf 116561655005256))) (node (node (lf 581639) (lf 8389091373) (lf 136904835670185) (lf 3359079)) (node (lf 1261025489527668744) (lf 8412634141899923931268) (lf 111225344864161882050265136) (lf 1695768)) (node (lf 11745435815) (lf 132506252353681) (lf 141304358887615) (lf 123157382692916)) (node (lf 62126769446959) (lf 6510223393) (lf 3326247) (lf 16912449615))) (node (node (lf 95118293082253) (lf 69823350956079) (lf 68727060930605) (lf 3482023)) (node (lf 990879889489084556) (lf 745549) (lf 974899) (lf 109961632350236)) (node (lf 8560118009301034123400) (lf 8120868889) (lf 141304358772929) (lf 136351925076026)) (node (lf 132503030833321) (lf 13134568226422340206660) (lf 3506485) (lf 139653010145376))) (node (node (lf 82209907429036952849055752) (lf 1581121) (lf 139104127393965) (lf 3416479)) (node (lf 1335331) (lf 7315628109) (lf 1876149) (lf 109962437656616)) (node (lf 7315234853) (lf 68725718556701) (lf 3162371) (lf 13423370312)) (node (lf 3557187621) (lf 1908841) (lf 3195205) (lf 3557187621)))) (node (node (node (lf 10000343173) (lf 94905178124557991190806554) (lf 128108608659625) (lf 3490133)) (node (lf 46732801155093) (lf 55530236715013) (lf 140203773485287) (lf 16643981319)) (node (lf 99517413531813) (lf 62128917192777) (lf 8389615709) (lf 131952938975276)) (node (lf 11879702695) (lf 12913153249393756454942) (lf 3260687) (lf 131954818023496))) (node (node (lf 22541666230281) (lf 8389140533) (lf 16040960235) (lf 3359083)) (node (lf 120409073885339) (lf 12027628456416746422278) (lf 141303419363565) (lf 15435874328)) (node (lf 1035923583082487970) (lf 6241820755) (lf 140754602934462) (lf 136351522422836)) (node (lf 62126769446953) (lf 123709890896033) (lf 3457321) (lf 123159530176596))) (node (node (lf 647185) (lf 11732417495893935505438) (lf 132507057873125) (lf 3252619)) (node (lf 6375612447) (lf 1679555) (lf 811091) (lf 125354795368476)) (node (lf 10994736874783114616866) (lf 8120770585) (lf 141304224686273) (lf 13087801408)) (node (lf 106114751733905) (lf 1892455) (lf 3277117) (lf 138553766936676))) (node (node (lf 14026940557) (lf 141300197744825) (lf 9298226494919463764140) (lf 3359103)) (node (lf 1351717) (lf 14832738501) (lf 8121147495) (lf 123156577386536)) (node (lf 95119232770189) (lf 123709890977949) (lf 3252619) (lf 15033983072)) (node (lf 12819308711) (lf 66528037642343) (lf 3227975) (lf 12819308711)))) (node (node (node (lf 11074117765) (lf 12752216218) (lf 136904835915977) (lf 3342687)) (node (lf 117108525670533) (lf 97926681079912863791333380) (lf 8855513644349823500462) (lf 11543085080)) (node (lf 99517413499013) (lf 123709085556937) (lf 140754468831452) (lf 102266661453876)) (node (lf 12819226795) (lf 17114587355) (lf 3522835) (lf 14227767375))) (node (node (lf 110510650499205) (lf 8389042221) (lf 1941613) (lf 3195245)) (node (lf 88521223397525) (lf 44535120437257) (lf 141303419347177) (lf 17046683672)) (node (lf 89464347790445215167578120) (lf 120960574849172) (lf 141304359002353) (lf 13087752250)) (node (lf 97318524526761) (lf 9445746397716005126304) (lf 3309867) (lf 136353669906516))) (node (node (lf 1433745) (lf 12953575599) (lf 139104127639725) (lf 3449251)) (node (lf 35736342700049) (lf 1925339) (lf 2072825) (lf 138548935098396)) (node (lf 129205167038635) (lf 14832853147) (lf 141303956119745) (lf 116561118134336)) (node (lf 8855234388183685070992) (lf 108203214755541699262988326) (lf 3350935) (lf 138553901154406))) (node (node (lf 11879587985) (lf 1153027620231119024) (lf 69826572574827) (lf 3473791)) (node (lf 29140078370853) (lf 14832738445) (lf 17249018089) (lf 136350717116456)) (node (lf 792728653582860428) (lf 139103322218709) (lf 3350935) (lf 16107044931)) (node (lf 12752191654) (lf 66527500754985) (lf 3195211) (lf 12752191654))))) (node (node (node (node (lf 1597603) (lf 16711688377) (lf 66527500738601) (lf 3178833)) (node (lf 1220629) (lf 581699) (lf 110620845065368920025317422) (lf 11543085063)) (node (lf 55528088969221) (lf 909391) (lf 8389615723) (lf 105564659515436)) (node (lf 3288719399) (lf 121510330736797) (lf 3383707) (lf 16913031292))) (node (node (lf 7231862348606289805445) (lf 3959857197) (lf 136905372803273) (lf 3457381)) (node (lf 116560313360516) (lf 125907571875973) (lf 62129856946225) (lf 1597464)) (node (lf 10847144907794593103878) (lf 132506252353737) (lf 14093884496544365527102) (lf 12080242740)) (node (lf 8781505959783715651750) (lf 53332689952801) (lf 3211559) (lf 16107823216))) (node (node (lf 9887797112474236461060) (lf 11658900732827557789724) (lf 62129722662989) (lf 3408241)) (node (lf 121506572230797) (lf 1044949476249747592) (lf 9445818463007429755056) (lf 105563585773596)) (node (lf 8560118009301034123428) (lf 6510256153) (lf 141304358969537) (lf 125356808634426)) (node (lf 132504104607919) (lf 6778806307) (lf 3391797) (lf 131956428636256))) (node (node (lf 5435957257) (lf 140200551866543) (lf 132507057627309) (lf 3219847)) (node (lf 123705863938193) (lf 7315529805) (lf 2072789) (lf 105564391079976)) (node (lf 1417261) (lf 68725718605909) (lf 9482770506746634698944) (lf 136352327729216)) (node (lf 3959840803) (lf 127558852591782) (lf 3522881) (lf 138555109113976)))) (node (node (node (lf 4630585349) (lf 1116998273120764072) (lf 62129453998121) (lf 3342673)) (node (lf 29139004497941) (lf 1613893) (lf 140203907735783) (lf 15033171975)) (node (lf 99517145063587) (lf 1958095) (lf 8523833435) (lf 123156845821996)) (node (lf 7449468967) (lf 1826911) (lf 3162383) (lf 123158724870216))) (node (node (lf 1122313) (lf 8389091357) (lf 9150666052578913616040) (lf 3424615)) (node (lf 1269787) (lf 8412670170696942895236) (lf 13577312605488242360368) (lf 14227767320)) (node (lf 15503532199) (lf 6107603027) (lf 140203773386943) (lf 125356405981236)) (node (lf 62125695672361) (lf 141302345490653) (lf 3375401) (lf 16913129596))) (node (node (lf 112711552868493) (lf 69823350956063) (lf 68726792429645) (lf 3539313)) (node (lf 990878240020267148) (lf 745551) (lf 1007715) (lf 13892812828)) (node (lf 8560118009301034107016) (lf 8120967241) (lf 141304224751841) (lf 138550948364346)) (node (lf 106114751766673) (lf 13134568226422340206628) (lf 3522869) (lf 126459138850916))) (node (node (lf 9731940489) (lf 4362592305) (lf 9298240007368016167116) (lf 3441021)) (node (lf 11208532131) (lf 14027432133) (lf 1745077) (lf 11274936360)) (node (lf 90673421184014633310388236) (lf 105180088500219139439820828) (lf 3187075) (lf 14227767363)) (node (lf 3557072917) (lf 62129454243941) (lf 3227973) (lf 3557072917)))) (node (node (node (lf 11074084997) (lf 105015911211163) (lf 136905372803303) (lf 3277149)) (node (lf 46732801187861) (lf 55531042086981) (lf 131407411994799) (lf 16912449543)) (node (lf 95119098552453) (lf 62127843385361) (lf 1711436586065690716) (lf 136350985551916)) (node (lf 12819243183) (lf 15101321435) (lf 3293455) (lf 136352864600136))) (node (node (lf 40134926082057) (lf 8389140525) (lf 15906726059) (lf 3391851)) (node (lf 14631010459) (lf 15503794375) (lf 132507192107185) (lf 16107044888)) (node (lf 1384489) (lf 46734814781461) (lf 1153061708313116862) (lf 138550545711156)) (node (lf 62125695639569) (lf 1153045214564942032) (lf 3522857) (lf 125358553464916))) (node (node (lf 647199) (lf 12953575611) (lf 139104396091627) (lf 3375481)) (node (lf 6375858207) (lf 1794253) (lf 811059) (lf 126454307012636)) (node (lf 102816082665643) (lf 1794139) (lf 141304224555201) (lf 109964048269376)) (node (lf 132504104607913) (lf 65428391780391) (lf 3309885) (lf 139653278580836))) (node (node (lf 10805715081) (lf 141300197744817) (lf 9298240007367613317292) (lf 3383707)) (node (lf 29139809902627) (lf 15906480325) (lf 8523800679) (lf 125355600674856)) (node (lf 130303739125925) (lf 121510733455517) (lf 3285391) (lf 15301640259)) (node (lf 1564857) (lf 62129454243913) (lf 3293511) (lf 1564857)))) (node (node (node (lf 13221601413) (lf 104466155389082) (lf 136904835915945) (lf 3514795)) (node (lf 117110136348821) (lf 117111747322053) (lf 9372026984762365821102) (lf 12080021528)) (node (lf 8412526037914533249156) (lf 114912724066449) (lf 2089087) (lf 105565196386356)) (node (lf 16040452267) (lf 1144037465621479630) (lf 3490073) (lf 14228774996))) (node (node (lf 110512261177481) (lf 8389042205) (lf 62129722712165) (lf 3309933)) (node (lf 88521223397517) (lf 4899512329) (lf 9445818464107210014928) (lf 92369446043676)) (node (lf 10920940888539839889416) (lf 1827015) (lf 141304359002337) (lf 109963645616186)) (node (lf 106114751783085) (lf 1153045214564843680) (lf 3326251) (lf 138552693194836))) (node (node (lf 13825851536) (lf 17114341567) (lf 132507057823949) (lf 3473785)) (node (lf 53328528744465) (lf 1053962173398220994) (lf 2040037) (lf 139648446742556)) (node (lf 129205167055019) (lf 14967070875) (lf 141303419248833) (lf 123158187999296)) (node (lf 8855301943827497287824) (lf 131407277777095) (lf 3375425) (lf 139653412798566))) (node (node (lf 14027071633) (lf 1153027620231119008) (lf 62129856929839) (lf 3539327)) (node (lf 24741763391493) (lf 8707854109071898083468) (lf 17249018041) (lf 138549740404776)) (node (lf 1062946280693907620) (lf 123709890928797) (lf 3449251) (lf 16107724912)) (node (lf 12953526453) (lf 66528037642341) (lf 3244363) (lf 12953526453))))))
set_option maxRecDepth 524288 in
private def p2456813 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17ea2edc30d10f91276187849c873f0c341cf42ad85160ab2157c28b055d126e187849a893f0c3c24f44a1861e1282251c30f09450ae614682b8818b03142ed49298652017a493c481121f0f0c1ed490d8a9a241e1cd83ba8433243c48382191219165629184ab0356148425580d7036e09562ca8254924b0d7c05c421991d6201c19981eb04ae086400280a710de03422b8c5710001248e01d81449237101c20687d0906f12a4258847d036e204a2e8c6770ba1190603e88368bfb083c0fe421991fe17f4491805302ea0b7c05a82188bfb246c32085fc92470344490c021014d161e1c78586923f135c0f845fd8bfa0344066817d016a10dc05382df002a24761798082923705fc0c2815900a20022328c6770ca1219e0ac821a8c8305e410d45fd90ce05f20adc15b01e5121e16984870bfa199c3204919901e195a48bc21702f9201e11e8807122524561c7834092270d3434e4807900e243a488c2fb05fa0602487c34d047e1a62486c22b1205242e1158750920b124c2614807918e23ac48289070456201a484c40d10f1241e1a686ac900f0d3435086a711fe201a482c22b04ae240e1a686a092030d3435b48ff82ba086a3f9c50510f21fcc28b48fd8d36041435948fb820a1f420dec1bd11f3072c02f48f780f2009a47ac1d30382017a332c23f04561b122d2c0b70439163e02d858f0cca1692184c30d06120efa2cac59500b523ce21e851691e3041438848ef85f60e2a472c35d0439235e46b88e485630a2c15848ed81760e3226ac1f10b6a04ea19bc4d5066e0f42475c34d0d4523a6187830b07d1239e09681fc91cb131426382fb086a0b7a471c3490d51238643f86b2912f13cc44b488d8842223246fc2f505e20b02405c4791015237612e805e91b7042407e86f691b30e6c1a048d785160a3416048d58a9a097c42d48d383aa20ca468c26900bd172616c85c8919f0c3c18484c4919b132c1e748c7868a231a465c1d500bd232616e838a918f0d3435848c5881a13ea461c2650a692306086815902f904ae086812b02b203ca45fc1d9117b00fc0a648bb8a0a14922b6c6650ada00022f7c6550bdd22e609783e50a5a07f232ec4af0cb7196c32e8648916f1fec2d745678a0613742b348b5841607ca459c2350ed5181630282d2916304142018142915f095c0fe489f884e140a3f8c293113d16d63f885b4907f09ec2e1c1cf037e017a0ddc1bb0b86016a313c5170b4320fc31345858b0a16822c8c59100b522b61e183d88b0316042da48ab80b6181c332858e915311b444948a78402229609781fc8b6719742d9454f8a9e1f322ffc5ff05a5228e1e988a1905a16c244fc3c307992276149840107a5226e0908899849207f244bc4f50fbd225604380d08c2f04a40fe40ff81fe050a300c6170aef0b4c2bb86009127014c0c2459f8c3e167a447c19700f2017a442c15d030521fe15b841307cd190e12b821c8bb70d7405b45958b2a190c2ed487d80fa017a205c40b110a1b32205c87d10ee102a30ac6150781102e36983ed0d9e1b2c44782b708161b6419382c1112221fc16f848907c521fe14f887e91230e5c1a0488f8dae0fc436a84eb10fd07160e2805e88170fb420683f508161afc36b86cd111b0adc404488b856e0f8a444c12f07c9221e247883a90fb21f443b86d290fb21f427d488586aa1a62441c1db038e017a440c32d00bd21fe34c834d0da121f643c86df09ea1b5c1cd869906aa1b3443dc2b7068121e627984fa8bf701f40cc805e8adf15bc2fd82d290ef0d4c34c487587860f3a439c319096114a621a849f034a067c10d406380ca018c13945278a5213242934871899a134c292486f809a21a2436c735020a1f4a309c65d0c2521ae0e4885690d3017c430c15710c1219e0ab805e90cb120425448638bfa0b4a430c2630435217e133805e90bb14fc42dc39b0a69216615b873090af04340a2485582b20882429c25900bd211e10e8847044119d627487e68b0f161c33a852490a30c741e0484f89ce1b72426c80f0cd12056130805e8c5b2054316484b846a1aea424c231046a1c62423c19d00bd211627a82b70d69210e24785329083189c27d85810cbd20fe3268670907b0f0c1f883d09077097c299483985160a341624837832e017a41ac1c3025a05323f8c5810b95188e3f886229067070c02f483189620f4c417c647105b19b4311482b858e0b1417782b090530adc163457587fe13ec2ba8272904f0adc1f345a38cce168a412c825039207343b248258e0e075c38a45b98cce16e2411c3f109f51dc63b8800890430fd427d481f8f3e017a40ec3270781189632e86248e7b1cf400445bb8c8616ea40dc4e9103313bc3df481783ae131240ac6770c89204e02d82d30b22199c2fe4811901e1912317c65d0c5d203e33b8674901b197432d480b871e1482404c12f07cd201e1c1837505bd173e2c285ce900b097c29a46518ca2136a401c04d030916662fc857d80b615f42cc480181ca017a30ac0eb00bd160e2c186148cd719b433547ff841609f23fec6210ff719dc31645758cb619742f14573800215d42b947f9879e172c3fbc64d0c4d179e2c285e68c2319b430847f580020b4c2b986550bfd172616e838c8aff15fc2e447f38cd61fc633686588b8f19b42e345c38b1e19942e147ef842e06023f6c0e700bd) (ReplayFast.packedGroup 6 0x12aa4c0c43f1302111c3014993895612c40c788ab91560c6a1abc4ab01ab11e421d406d8f5e001c0028654808b097406a87430d5e0114036835688d31eec1aa83530f1a20743da43578a3a1e7c1ab896d0eba206c39581e110f2198c2e782270e1a11a43db810503e208a404386d10b8603444cd828092db206c330c2230e550d5e28e843d0f82139440d87b70e560414111875d1342089c386872b03c21e7c0f88229010e26643684045808a01b620384e50f6d01163a1835710361cac02287bb0aaa088c3ae40458e561f0427984fb0cc6173c113870d0cc2195c40781e10f3a1dbc346825104461d742ab87b512da13943db810503e2021c0448091011e1b44068804500a201b42bc857301da1dc249bc38f06220ee2483c79f126d0d5e29f833786a61ed20f3c81b0e55035612e899301aa269435089070a3a144427984fb0cae198c32c85cf105a10f435686ab0d021a9427284e90d661a7c0f088fd044e07c41e783d30d3a023404c8337078a0a5c149846d08ba079c1ab8007000a194a483c9070d79269620389a389ca1aca483c907118d26862e585c70fee19644cfc3cf099613ea4ccc0d10b8626624cec46508da1e9e3d38007000a00224cdc04d11b9266602688150501265e25584791075264e12e8993120503e607c83ce932b15cc4b1499384ba03544c886a30aae231a4c8c223131f13a434f400d827600340a0498d8136194a4c5c037027d262602886308d4f0c0418384ae8baf00042eb41e78c0a15bc2bd85eb03ce1a9c14e49878066004c0a140df8b4e049a06ac34d04b901b606f806c81a7034c06a852493070c1c182852080db00d40db831900d925b6288839312d9094628882510906148a4c0c43f07a60a5c301425d84ba1bfc4bdc4dd0df91bc63788005000e187a12ec25d0fce138c3a7873712f6260c4c0498586961e624c1c2070f5e089c4b2871892f71cdc3a7897b1303088c3b4497b8d761efc2ae8979868e1f2a4bac4df0fa918362d4812684bb13743a684e904ba25d435c87bd068e1f243f0834b103a1e5a12ec73512f225d439a81e10d721ef404a825d0fd2097c2998479050206a439a851d087a13943e9886d080607c4255859d0b95097625289750e6a078435c87bd012a147c288897f0c1a06a40d787170a3a0a0c14084e5087a1174124825d03ea1f4c436849f03e217142e5880f0fee254c44e897a92d7120427b85208c1b1cd40f080950a3a10f427287d310da100c0f885cb0b021fdc2ce88b1128e0f4c1e784b1006a0a5c1e183c712d60c6c30685aa92ff1ae44bec3470f7925ee3ed8797056e0faa4bcc2230ecd25d63de89750d7125de05380d092eb1cd411187670aae25ce1a387c8887f10fc1e283ce92e312bc1d3852692df11f421f84aa92db094c292496b83e2172c2ce84ab09aa063c0934969902212aa49bc005126d259e10389658b860a0a4a1c41d07861d223adc75b128524e6002893891e303f447847238bea1c8c15a81f107b2166c2e54963849a093c2bc494587860fcc1e747298e5225124b0c101079d20be41784aa92bf0e7c1a0495d8a22254a4adc3e307ce068c24f4959811a02643fa4831835e112418a883092af0a4c1e8495586220ef24a9c4f70902148a4a8c121027d253e27287d2929b119428e4935800a24d24a5c43d0a3925261c883931025251e01b840f0285251600380050c79250e00380050c95250615b841d07c524fe04d864c927b112444e45bd800216f40aa493b856e0b0a49cc0070c6d24de0038770926b001c326493389ba24c6271873691af06bc25848cf8f86101c37a4863809a05f23c4c49508750aae155802508de06123c3c1cf0652020a3c1c6bd06a61f323bfc66706a6194a3bdc6bd06aa1e6a3bcc7750d620d543c7477586a60d3c354476d82f205dc0134755816a190a391c1e303ca15ca384c4f3112e04c431846eb84ca086a365c03b01051a9e1e386508cef1afc08286d48cdb1e7c0ac815d000a1dc208fc18102fa11642308007000a047a16fc1a5119d0ae618582b8856b0c0c14382b4800f001c16f4005800a0b7a004c77f0011199e3ba80088cab1e1c00446538d4e0022326c7830011192e3aa80088c7b1c8c00446398ef6002231bc6cb001118d63bc80088c631e24004461f8dd6002230dc709001117763b6800885b70b6c004428d851a002216ac2d500110a2e14580088af717742bd45d98bba17622dfc5dd0b7d16b62ee85ac8b1b17742c6458b8bba162a169c61b05a5016e30d805a8003186c00045f18c3617c2306c61b0c1917de30d85f68b5319542d445f58caa17d2301c66710c515c633385708bdb199c31e45e98cce17b22e9c6670ba502162f480848b6f17a42db45c18bd2170226dc66d09b5164e336859280db187c036459d8c9a192a2cdc64d0c61165e33b859689b7194c26d44338c7210ca2cbc6350865164e31b843285a7180c16940858b3a0212036c59b00d9016e2cb805a8af3164c02d40018af200022bdc57b0001233e2968435096a127a41cc8cf11ad121e18384868a530c3c294482b907220aa497c4f51041208e27a8822917f10ac45f488588ba2212496c3f110e920d61028834824f00ac09341258056049214ec28505390e56182839485370a1414d4039805200e215ac02d05690c6e180831a9257156444f45fb861e)) (q (ReplayFast.packedGroup 6 0x27d62ac855d0ec927ce3ec855b0ec527c612b827c93df11144f6c3c307de0f3a4efc4450a0a277a4f5c4f7124d27a6216850293cf1d7c2ad87c693bf145c27b84810cd21fec474c3c307de0f6a1d9c4e109c61caa0a7c03f029d0c3e00c82b083470adc445834107ce256c18781a307660b6402f82c7058200f4158480986961ed20a5c14700f2052a13bc41f025e138c40481fd07ca0694474805f0a0622e427084dd04ee1d0412b89df039604ac0a3814d002e0a324efc9df093e15644f386c30d8e08c436049e78f0e1cb439589e5868e1a7a4efc2dd087214b605b822084ef084409781fd083e0f940d288e900be138c27084dd0a5a09dc0a6803f13be08a4395869f13c70d2c39249e18f7e0d0c3cc49df8d8608ac36e4097812e023c35748f9832e23e23c3c23f0f0d24e61a186a88d9f1b3c49c49dd8f56118c22b893487d310841f441a1833a068407949db8a96097c13e491f820a079404481f08bd71a8411f874f0e821d34273834d0e8516a61478087123e0f422b6c56d0bd60a6a0c5c5a90af1061e0c5818707b5210e29e884293b304141e949d7839a224a4eac48911150fa615b83e880cb019403384b093a7097c2fdc27f0bf609f24e8c4f507fa13ea4e7c41f085a0ae22edc1d5038608342a3881504fe176c29a49cd87de26f24e1c20d0aba140a4e0c28f005e0b124b4c559064e0b041638019008201dc03c8619077e0d6c41c47a192d2148a049c4450f41022e04580930ae126f64a9848112d126ee2ce84aa8e831d044de43e184be20ec1f081fc90eb111408288748e831d044dd49b981ca23744dc49bf883e20224c3c3cd1207133c28b474189ba1d3c3a0820713821cea3f8c1f710b51d0626e874f1382270c39d87410ea2097c42d8745068e1a823a0c73b1386137c3a3850309ba1d3c3a085050fe2105c20f874b0dca111408289030c4a19bc28b8665047a0da4382874501d2259a3f8c9c309be1d1c28183ed09ba1d3c3a483c3139a1d2c22289870c4226fc3f886e5085a1cfa4e6c9c30a06109c39f834b0d41261e40787fb0e9213dc26e874f0a0a120429089871229272e0da89c98806041409d49c7849a093c40943f7890611f44094315862a0fdc43249c5822e01440c2817d02cb10dc0b2452d8a5a069413549c393861a82456c3ef09ee1204456492787de249a4e1c4dd0e9e270439d855d0e8a0d1c4dd49c189c621124dfc3cf020a26f6271871c937713843a149b98b8609f24dbc953099e0f622e9c50d0ba526d607c81528ba7143c40942478ba6091a4d6c50f0a41261e3a483ed05660ae41ec842307861d1a4a2c1051289250e22484aa92530384139490d841a20ce48688dd106609f2486c0e503aa0a0a481c3ed113a0f3c4a1873e91c306d44a34845846a089438e48378b3a179240fc4e304461cda0ecc19b03b1042e08581f0903b219c32a41d981e2058a0e2c1d903891e8641783cc8f3f03641dd478784661da22ccc3db07b2048c2cc82b48bd30dec19083c08b1324a41e042bf857e003c1a9834500720a6c2f485888d5b074414046a583a20a0a347c45112c118662ac881c87c70adc1f183e712be068c16e849e862f1c9420e8730801b0c5c022800d13660d344dd45ff856e2362006c00d080e26b40068407069a26d22fac7a10d1d003600683168b7f073c4014593809a1e1a234c48d09850036022800d08d226ea006c045001a11a44dc86ad045a16fc34e4469801a01141a6859308d2142c1aa83530f1a1ed41e083bb121a0ca41c787c1103e13cc43c8657101e148423c84810f720adc09983ea8b7f07fc4b24593869a1dcc022457b81361dc20c7c18f031604ea23fc1ab08fd11062458530801b003418bc9030e85084e0e8821882ab17fc2fa82b4816304c41f2400d808a164c35789bb1372211400686b70abe231a006c9b7042608bc34c822d0d3a142c32c866b0a2e0da4358854d0d7a110435586a50a161964335844b0a2e0d9c3028657101e13cc128860306d21ac434e86ad0d0202c42bd800d04a6170c2928349071e1aa41dc81ff06521e7a006c65f0b3a198c2db86ab0d021a9441b859100d6019c18b84ab001a050c35484810242041c47086b48163142c32c866b0896145c1b386050b7e195c40784f304a2055430186190b5a0da432f859d0cc616dc2e880b1106e16441ca806b00ce14844c38140888303b44c681e981a2014432940b183d2094c0588214842719643358657101e142c220851706d21ac42a686bd09e6084c4da49bb84561a7a422c4fb0692231c27986a90d7a211446c49b9844a1a8a4dbc445136b13b43594593808a164c1a689b384561caa4d8c22504561c7a2c9c0450b260d343dd87730abe0cda3cfc8dd04f51dce112875c8d1f1a3c3b988128b270114112834d0b2518061aa878c8b2708b4386875d0a160d4c3da854d0f8213cc43c8657101e0d543c685930a4a25741c7887b0f71164e3cf824903fe20fa1b7c60106dd084e1e2847d0b26084c291444b86d6112c28b49878902049a14ec987053926be303831a81f30f1c07c49ad89da1eda12ec7a30eee1a44409404584ba01144d449ab87fe139437b49a98de60d3434d40ff83fe220c1414033806603fa4d3c0dd0af1269601981070285011612e80450d7626861a687be933700d409381409333014c17f447f88fe) (q (ReplayFast.packedGroup 6 0x8d443c87f30cae1964407882d1176260c291847d04ae0d640c0843d0ea61d844ec82e907460dba4afc15910ce095c37588b290ab1cd411a82570ecd1e260ac88f9052203cc433812b10de022427384e109de291408981a90b8605ec320819710aa017c47a808115021e2439a82350ecd1e2648d895f01a20d8c1c38a6f0f12001a537ca8314a6293c22287f314dd2a0e3b587610eca294622287f292bf03cc07a80c512be1e2400382ff051e0a7c52888a292bf158c1e0895f056e1de2540c867032e21bc320805f010223d40ac88f9052203cc0bd85c303520924095808909ce13842778a4502261f543f387690fc6101c37585630fd613cc43c85750cae198c32f880f0bce167454080e107821f2a540c37f070e1f2c00380d512e10a4609888f88113139c27786e30dfe2a0427086fd09de1b8c27386ff0d0a29140ac81130dee1bbc19980ed030205f408f843d01ea1bec1ff86eb0e0213cc11a86e714d621e41b186630cb2173c4168a6d07a610fc26b82e903e2021c00880d101d21bd434d836501120a442b64a818b86299247cc8f910cd29f60de88c094db06040be843d01ea0f3a47cc86f14da23e44604a6d89de21bc27381a1148a05640898a6d01ea05f40d485c311f6299c53cc24914f21cbc39b8731139a099439c4a79820a29f247dc6fb11f61cca536c4ef10de139c0d08a4502b2044c2708a6d087a06042e18a790fc629fe39982350ec929e6522815910de044c277843d0302170c53c872f14fb1f5453dc2350ec129e62708a4502b221bc08984ef034229dc21e8181032e017c0408a57088a1bfc3ee89d10786196441683d1051e1bac250843b000e0e1c17f4a778fa61f8422287e694db139c12b88418492099452b8a6714da225c53987e30faa1f7442089ec94e7225c53987d10fb229d627d8623125929ce534873114e308d43b14a6994d21dac537c2350e7129b63f487db0fc229a43f34a6b89f61964416866b0a2e133c28283cf0fad29a62828953137a19e40da882d13de1d82533c6e30dfe299611a86e694c70dfc1dc4a5b8dee1bec38089cd0df1044e0898a5b030506860ac821b10de291447a81a1023d298634f87330e4a251c37140e181c209ca52dc45b14b503860708a5f90961a7a0d0c159021a218c0d0805e94bb11b422e8006823f0604233811e94b711ac0034a598e66254c3984a5794ae29643e783f90fa129661f984030fb1295e37b86fb07de1be2528ca51046a1b8a528ca5114ab2954201840f0f2129563e884090f29294652882350d3d29465288a53846a1cca528ca510b62238411a872494a320b45268a4f846a1cba526c44507a5228e3b286a30eae1da43b086e7081211144518946949700941454a498ed615143af4a478fd21f242a487e091930b644644a45816a215206fc57101bd290e2068625101a0f3c26588c49483096410f4a3f890220ba2c4c2930b1128f605a80cc9477115c28e4a3980a206120afc25902be086a51bc15702f928d605a821c946710dc10d404981ca0124068488f8506223c13f4a31882e04c41f385590f6a1abc15b8a2f86a21e320cec1fd01e60674135458f820603dc2b940e38b1e038a450c8a111391ebe3d784270f321aec1a589e789c21efa3d7c4f90a0624cc27087bf13ce081c0fb81f90d760d2c3cc882706961e643b4834704461ebc3e587870e9a0edc1df86dd01820872516c3470d75279e27089e694471e641a586ba93cf1aec3df834b0f320c9c4bc47af8ed21ebc11182310e9a1c64434886103a60cac26284c708b2264c1ce84a29327119c22c806c911302d4067483182ba1164244843a86c302d41b0465d87fe197427d430580560c122e4c05d0b91055614381548b1304042c442ab85520aaa23bc41f111111c623882d908ed16564c18594860b1a9c4c94155860a05522c4c40f10610aae00f82aa85230a1414843f7860e0fda184c3090b1125261828948919708144654833840a20ca43ac3f910e915b6142856c938b000c4e24043840a010a4ebc46713ad25a621389688b2703ac2c949238396248a13bc20904ed207e112881e93ab27d44f3499d883227522bdc09f0af524d622e899c8f571eac49a474d8e821d323d9c98901a104d63d98005144503c6078813494570fe40da813a94530d1c3e64a2782ae086a512c15d044110a621485590a05288e3d980070c6128862f182728b93127415c8329077e0edc07385c8943f117428e41718096009400b817102ee087404182ff018202da50ec33f0585286e1158a1b04ae1d3250dc23d04f6072438b4a1983aa053a491c117124520d65028147021a19322fbc421104d049609285ab0bee0ad2317c66b0a2d070e317867b12b9010e41a812d0386010c00b8146808701740218834942f04b413181fc942b027431e4a13871214721f1c41d07c52436084844913d90a562a8890c85230a4414a87f494231aec34f82350d451ff63fe83d8941f09942994a0d850609f413088009417099442d4a0989c21aba503c10f02360022502c147002e0532501c5450a0518b631684aa9403280439b82270e312806115822d0e05232e12b81fd025a232c4fb49ff89ee120422283ef139a12ac124864503fa1fec09088e890170adc445880b068127362828445139927f621689c293f70bdc15849f9824222f24fbc80104f5) (ReplayFast.packedGroup 6 0x10ec1248479116612ac28286470f4220b4466408d8e561114157872505fe22741b1862680d321bc0ac8a4500d2023447a818080d301a4522815910de026452e87e701aa05f4077824505a7081c4574245948a026452e815910de03540be81110e6e230437f87e302261f5421e8769036a09143ee86eb03321faa122ca45013229740ac886f01aa05f407780690fce02243df86eb0a520f9420e8a228333100c51f894481ab29140ac886f022602640348a5d0fce10f40bd836f03521f543f189310806056408280d50b6220b44a2824481330564437818101321f8c16987dd03320e941d6c24910cd0e9e3fd880f115a25ac1598914874b29140ac886f03060eb407a81810352044c3ea8111021a1bfc2e187690dd61fac24083c308060e942ef86210c8a0f44257828f074d0eb621d8006874f0c4417f838301c21f2a1d2c86f02b2060c0c08a4502261f5408686ff0dd61fac27b84810f0a1a5c3fd880f11d2254c29381230a1a0e3c10d8869087619040308081000e0b844a487cb07060ee20ccc199060b1bac25042d390de05640c1809900d21f9c07782d305d7107441342d38132022451187be8343066424f409982b221bc0c085c300d2068404c84dd0ecd0a46351824786961d5a0d0c06909ba1f820c7c6b701db0d2c3ca409982b221bc0c08183043619040448003022225dc0ac886f0302060c086821b0352291408983850712001c21d8479049213743e986fd0f92100c37587e90132177c3228273075a12ba04cc403101e149c04c85e50b3a0e94257409992521ae2046ca5d132501a65228069011a29744c987e2811b01a40c7815910de060404688f50fc502360ac886f0302170c0c1810d022203d40448a45022603b410d81a1049219040cb86fb0f4a1ccc349877d0f76077c48d80810dd61f9427984fb0cae198c32c880f0b9e20b41488007086210ec23c852309a6133c28781f1079e0f4404c808d05d61fd20c7ca4502b221bc08987d50fa224d40d08111030501a60ac86eb00d1035609d812101e501a6522815910de044c07680d5031e23040c0817d087a297407a81110d2e1eb439b87d50fd61bfc1ff84f310f206d432b86630cb2197c40785e70b6e20b42ce8143027629b44f689d9096212ac267806900ce120c3068962831f02240018a4502b221bc089816703520c14088817b074e10340c787d50f461ddc3eb84f310f2086c32b865f04921904407859d048e16a40034247886210ec23c8523095612bc28782e705a618fc229418f81aa0e9c2068089148a056443781a9060a04440bd810d01ea063c25282470f821cac3df84f310f2195c33186590cbe086c40785e70b9e20b42ce82490c82065c13981df01020a44003843b08f2148c4b884d30f6a07c41c28894848f02240018a4502b221bc08981a9060a04440bd810d031e129412387eb043619040cb81df00f202042eb82b1000e10ec250834912761e6a2ebc0030b530e244bb424783520c14088810d01de063c27c8247049217f2123c3a7081a06a418280f501aa21e433185b7028600a432f859d0d4e04ec32c882d0b9e179c32b880f09e605ec086818f094a03b42ba806301b216a423c84830902091c3c281270b4e16ac4c0805b0a1e034a123c86f02b229140b3821101da02ec10d819703be020421d8127000e169c14882468b5321e432f859d0d4e1964416843f0cae203c27984ab0cba148c4b88447099e143c1e882850526121e2b789ae874f0224522815910de044c0d48305022205ec08680f5031e129407686ef0dd21b8c34286ff0dee1bcc38083ff09e613ec10d86570cc6196432f82490c82065c40785cf105a16740ef843f01020a44003843b08f212ac291844709a6143c4ac81f0860b29140ac886f0226060c21e8a5d0faa0c143f5436f94fa1bfa182c4f307fe13ec32f859d09561204122c7dd026203ca06ac18f094a29140ac886f0226059c10887690ed61d8410d824914fa1b9c52e8181035219040cb81df0102060c08883ff09e61d4c3ac876901761c7c08284fb0cae198c32c865f101e173c416859d087e0a4400380d50956148c223850f0aee1754122429187120bfc2d480d0831f0224522815910de044c10880ed017609b42e188c1030205f40888a5d02fa03d40c0843d02ce1efc34b87850e6e1f543f586ff080e21e433186590b9e20b453689d909ae0a640f88245011a175a044ca4502b221bc08984ef09c2139c47c812b0112219c124829101e603d43c48181023e10f40c787370faa1f9c3f184070dd61fac27988790cae198c32c865f101e179c2db882d0b3a29b44ec84cf00d2095c3b440698a4a06d413989c9028612c403480d3057a0b8c1d38304831f29140ac886f022623e4095808909de1e2408f84e110ce0a4407980f5030210f442a891b04920f541b787330efa1f441d1851f0a0a13cc27d8a6b0cae198c32c880f0b6e20b445d8523031e29b44ec8359078a0ba424343a38dd61f921b7ca4502b221bc08988f9025602242778789023e1384433829101e603d40c0843d10aa246c273836f0e5e0e8c37587388747092428f84f304ae158c38f8a430fe606d42ba86490cf60d8c25880d911760c441d3838f077a1cb21b7ca4502b221bc08988f9025602242778789023e13844338181087a215448d8249066602ec4af850509e6)))) (q (q (ReplayFast.packedGroup 6 0x13cc4b9830504ae23fc3aa87ab00a60234074838301a219340108015030a0bcc04188688c7f0adc20c899d064e224434287ab058e0a8c17a8851008301dc02045b5846a16d2175c4df0f9d07e62fe81a3883a0bac0d181f90a05068e20e84e109be068a2fec2b712d116d62fe84f709e6132c266863f0fce1f2c3ee87090fc606d43c4882703e216d42e587990b021fdc15b84df083a1f5420188b113820f42413c09513cd1e263f3810512e918fe26e863e8b6b13340f885b511c118fe279863f0efb139c3de463f860a13cc27b87db0bfa1f2431f8233044608c436d874d0e2e2184034834b0fda1e5c43482b70652013432680d1007a008c161468588320c9c160463f89ee13cc31f86850fce1f7438487e3036a08cc36e837f0f7e25d43a9c095099a0414201834b09aa1e6409082ea8e1315643d746e98f5e1f8a342c3850d091a4e1a587968d0b13cc26e82330db519761a587ba8c7f17f427987c90c4f13743e545fd89e60d1c11a85870bfa183626e87be8bfb13cc1a3823509c2161a2fac4dd0f79175e26e89e68b0f13c43de4575860a21a43268117100514a6104850289e3139c3f343ad875a09ca250c20503f9126e0e48218887708040f9418b8316049a218c12105a50eb641b84ae87570e1428e43a5822e28e21d1c11700360612186c11511690c2e27a83f114e90c16185830d06810b660d88449121a0fbc4174291942e017a077c8c900de25da046c08d01dd077e37d891b0fc103ce39786e3080e1cd2077c15910de03cc08983ad01dd068632d84aa831f12ac0c787df10f21f6a0c7c9d109021fa20bdca3f13d9047e1a387c6822723d4233818081df21bc0ac8a7d0dd603cc16c80690a260224522811314ae126c077811f022205f40c184e3035210f417d82f30ac606840bd87bb0fb21f943f084f709f60d1433187c70bce0f0406c827282f705ec3eb87c10fd2225c2ba80d90782231a0bdc505137a1f3c3dc87db112e15d41a280d907821f1208fc11f02f610f40c081a9031e06863b087630ed627343b2418f94a61114527411f81ea23ec0be81a9023e077c1d1417b94ae144c533817b031e294a077c25701dd05ee3b18a690ec903be0ac886f0b8605f408880ef01e624440448003034e20044bb411f835223d452d40f3948a0564437800710ce03cc0c0843b11ea065c046830481e721bc53e811f01e60a4437340f390de05640d0811102fa170c0ac8a4503420444079886710de05f40d4811f02f6044c03487610dd604c40fa876b13fe1d8a0d0c86f02b2291408f817b074a044c1d181a0874b29140ac886f0226100c1488760874703d40be85c30ec2041438f41a182f6047c21e8a4510ce0924034815910de044c148808d03421d8a0bdc11f148a001c22c886704ae1d9208fca45000e116421e886f02b229f4433811304da05ec3e886fb023e0e943f0891b074604440be80f30352048409d85b10b0220b432f899e874729140ac886f0226246c12480690746023428f8a72874b2914003845902f601a4172c4e314a5047e522886702b221bc07a817d0c82001c1108a7d04da116408f808101e6044c0bd88fb00d21bec04487bb0492144c375813103ea138c3f285630fb207cc3f0850509e603141a289d10f8e195c2c383bc82f72914003845910de056453e8867022601a40bd808d04da144c172811114cd0b96124815902fa06a43758a5a82f701a4522800708b210f4437815914fa219c1248113036a023452b817b0dd6138c0c781df83be08d439789cd0e71077e3e781050e61063e1368a69031d06863758a68831f08d4398417b811a06d41368a45000e116421e886f02b229f443380690a260224089817b08b2295c0da826d087a056411082490a2604440be80f3023e01f404080610dd607d42b181f3018a063c3e987e913fe1f6a0c7c1b500061c2427d86570cc6197c40785e70b3a09cc25884ab078210c40c785050fe6149424180d305ca0eac1ac85f4831f1f041a287cc82f729e4420411f82fa03cc0ca81de81ab201c3ae408d82b2035447a813101e604440958a4510de044c08f808d0e5e1ccc0d086e2811b047c0ac80d5026203cc0bd8a4510de044c148812b00d229940468a7a823f056409880f3011229144378113022201a428984f081ab056409880f302221bac148812b00d20224522886f0226060408f84a101aa10bc29480b081ab0e9406a82350eb903560958159026203cc07a811103020e9453285d701aa063a2ebc6b30b530d2c3c844a1948a056409880f3022204ac437811f03021bac15b852907d50e960ac8181026203cc08880f502561cbc39980d50dc50a4612b8866848b09140018a4502b2170c437817d022202240348513052225da1b7c6f30f6e101c3de43578cf2148a148c91107150916400825910cd0686044806901ea044404680d5887a0b4c17580d5046a0a443ae40d58e3e1cac392889d0c5616dc470869e811b0224522815910de044c088810d01ea01a40c081a90b8623d43758a7f088a100c06a872b0e7214140d0819703be0204175872b088a000c392808d113a001c312864906ad06860ac86eb03520f54086811101ea23fc0d080b1083a0c5c4508a6081ab056437580f50222044c0c08a7f0352043428980d5034202c420e82350eba1d5c14988a281ab1bac201844511fe) (q (ReplayFast.packedGroup 6 0x1f8c0828095036a07c426a85cb0afe04841eb85810fee16742f188b107a200bc14783e10a7614040fe824901c21f2c2a7c5c911b114ee3f182c9062212ba1f0c4dd09fe14ec44c80e083eb07d420f852907c2138402185470f26153a1f0c3e103ea107c28188b9082f137402180fc87c308240fa41f989c220243c741f5882e07e42a381f507c2140a20bc1f51222105c3a9491183f2150c3a941f989c2010c0fc41f5840e07d2478c8f10f3507d628084ff09c2010c0fc81f5091e1d4e3a982350c2b138426f84dd0c291d4e27084df09ba1bfc3f187d50ed21efc0da875283f31f0447883470f3607e43e646158c2a1b9a184c79f0611185630a876483eb0f940fa853291f713fc27084df09ba010c3f587010fae1f0447880950f361fe43f2834712561f3247cc34b0f7d18563b4875d0c2a1d8241dc9d3107523d645188a091e30d2c3e048e18f6a0e1436848dd8f9a0e1436f48db8a9e2922401c43d1005232e043828f1195234e0e588528a9f15742a387cc8a7714ec2a787ea8a7714ec2a287ca8b930e6c42d85310b92220a468c4e50f7d2336103875e91970d8c19e430591b623c43704291860a0a42046c3050119044e1828112848b0c14122488f860a223a464c30514190266182809880d30c140344089860a0222460c30513ed21f6182887c852b0c1414a48b3860a232a419c3051065228e18289b88bb70c142ed4801860a2002450c30512cd071618281c4907f0c1441f40ff860a03fa44ec30512c900161828004837b0c140de4007860a001a44ac30511b91906182864091070c14468485f860a217a40ac3051029220618288f490df0c144414869860a21ba423c305108d214e18288688fdb0c14429405f860a017a3cfc3050fd91e4e1a387c08f0f29c43ee46f98e3608f43f5465d820a11141e74615812a1fe22f4c05302fa244401080d08b9b21243b4823d0e0d16d611a85a9930a1efa154c09d05520cf223bc7870dba08d436340fd91661faa021c4f309ee03f402186fd0fb604bc2d48477023e1f9a2d4c4f3008603f437e82050ece11dc25dc2350fcd12e608b81490032005419e447789e6010c07e86fd09ee1f6c446879709ce068e1a587bc823f08d41158767115e1d32077c30511a5010e27080fd09ee010c37c87b901de13743ee811f13fa20ba08fc4f714e103be27b80430f8a13841a387b880871384021811f01de08244df8429056e1972077c11f01fa138428f86f303f203ba08fc04309c2068c10489bf083e140c23b811f0f7511de104812f056e107c23b84bb140a0a344208a30881f0d2c3c741a381fa1384207414d840e140a021c0fd09c2147c2528043034613740a6841f138612e41a585678eba08d43df44b98eae08d43cc414d8de603be1a586ec80870c1425281eb09c2147c26e84b9041211dc20f812f04ee0f8c281856703fa234c021827911ba053450280ef093d12e607e840f8de60d1c37a40fd881e1e4c2d484f3112a1f8407e84f70fb612e43cb83510f920dfc2cfc23f0db512e64ce8419056e0d0446f835b0f55103e279840f0b521f4c07e85b50ece13dc3ed88950fc222743cb8409006e07ac43688a10abe12e4043808f067a1b6c07485e9055a007c06844b9899613340f885cd0b96167c2c087f7028604fc1e781a9024210f444083050abe1e7c1f58491097218523cfc55f067e1e7c0564881860a157c1f284c709222202450c4f30b5203f427b87db112a1f8444e879706a21f2244ec30508320adc44583e7092204c402f864d06560a941604895860a13cc20785a90fa607ac43685b50ece132c26484030f261fe42228087011e0f3c115823d0db618943a687170eaa19bc12b851711fe0d8c3d5805301a20394434479389e603f427885a989c203f2207c4eb01f90bae09085cb0b0204fa07ec4f701fa1e4c20787b905d602543fc84dd0fb9103e44a8793094a03f409b84f30a3e16a420787b503f2137c26e878d0f6e29543df80371141103e44a80fd0b521e4c25284f30a3e0e841f1878d006e103c44e87b70c1a228608284cb088a0f3c115862b0e9a16dc4a882d2913b137c07e45a981fa137c04a879301fa04dc28f83470b52137444e87f903f21f0a3fcc4cb099a041420184450ff207c244ec1f90f9516a604a8793094a03f426584cd14aa16a4082834b03e2172c3fb84dd079e11143cc489581fa16d409b84f70a3e1d8c3ae834b0eae07e43ec485189ba1da23c9c0fd0b6a13dc3c987630eba21443b2485589be1d82428c13706961d5c2fe87d9868e1d7a3c9c0fd0b6a13dc42889f30f721f64103834b113e1e4a428c0fd026e147c42887bb06961e540fc811e90a303f4103855b082f105c281484186960d1c3c7482f86961e4a32ec65d0f29209e265882e81fb13cc3de882701fa25ca3c4c4cb0a3a139421e87d30c7f100c1e740fd860a13cc3c487e7012a13dc3ed85b50ece04dc0f584cb099a155c07e871709ca21b43e981f10696172c3cb87f7056e18fc1a087e108060f3c21e851d07620a040fb896481fb025426680fc904f13cc3de80950b6a1d9c26688270f92170c38b80fd81fa07c427987890fce16d43b3855709ee1f6c2e587f7129e04dc265834b0f2e18fc3f0882f8892100c4b0482789e625f23c4c4f30b6a1d9c115823f047a1d3436d87170f12170e18285c28f13) (ReplayFast.packedGroup 6 0x104e021803b09ce1e6a1efc005000e194a0c5c02b0315047e01d83df023e1aba1efc03b0f2a1fc41cd84130d6604dc47e87d70c560f7c43d86a88fe300ec021811f0f351f5e01d8043026e13e40f5820f0d461e542db822301121a84132884303fa1fc435b47c389ce022208fc4e7023d104e3eb87c30076010c47182b7082621fc467813302620b1c02f803d0ca51f5e01d84eb0d5d1f0e01d804309d61e6e46386ae8f2b010c279803b0d79010e01d80430d710f8e19f85388717193409881fc85530bd41c540438552010c26e803b040e1aec115823d0e821a743e189f080870aa401d854700860aa401d85470ab6157427086b10d5e0f8c49c476b8e2e119c22c87aa8b03160436d475388d6116c3d54601800a001c31a45759246072c42b864c855300ec15486b887bf132c20489568553137408fc03b0113212c35140438d7a13dc35a403b8076047c46a82a90112010c1ef8896855300ec154811e893314fc298449586aa1e52239c3550f310f7e09785f70ef504ae1a6860081c31a4c3de407588ba1eaa01dc04301c200ec03a811f011204ac27a87630f0e088c29f8a0b0e9101d644b87e88077047c04480e1008601d407e812b0292099401d414983d605244d882350e7505263cd8768807711dc2e681490ace0e6c0f58539092a12643cf803b136208d410c88d30e7500ee2e684770ed2088c3a7881d10a60874028803b039602d40418323864601b20a4c39b068204bc0a4853904d2220c0fb879f0396248c531828d00f6215a0a4c37f09320f7c02f879f0396298c25c807b051a04340a4412b8ece08d42ba4075823e022402181eb025614fc1cd84e710b614c41328495091e11cc13482650a7e01d444144738ea608cc11186c480eb0e143cf851d09ca0ef4191808100ea11cc06889c5014d15d62ba876682570e843b582330462088c36f88dd0e361d44095885301ce072c02680cd016a18c408b86cb110a0c8c09a47af869a1ee2380c7bf0bff08ac3a1411f8bfe047c380883a8f37088c3a747798eba088c3a147538e7608a4363470186a617fe08f87528aeb1f9c119823104461b6c38b874d04ca23fc03485748b030de41c487aa8aeb214c10e81cb0aea02d40fac46d0f55047e0fa811f09ea17fa08fc58109ce038404487e7040a08fc50d811f0db604b440041f58b0207d4044812f04be1282342c88d0ef1105e273876887af139c3e542ef816a1972044c04307ae0224380825f11e20224070868483f302741c3804881130f5c0fc825f011207e447883d683f3221c3d7808907ae038402187e9112e1f5c20b82ef06fe0dc436f808f03f10bbe02182ef04ae242a20bc04301c2105c3f442ef808603843f4889711b20bbc44882b70ef50bbe02181350f361fe4043808f067a1b7c17780e907811fe602180e10fd2225c0fcc7f90fca07e43bd479b808603843f4855f0fca1fe4043833d06aa0a7c3cd48d980862362443c3d70112235444348f18a9a216a46cc51304561be447f8750919f21fc194813300bd221e02180e10fd213ac20b47c3839e214a3d7c08907ae235407080430fd21fac3c7c4e7082d1dfe11486dc8553038402188d50fd10226044834d0551197600280070ccd0cde20884070f210aa604482a9066d17fe1a987c4855302243d782a906a6172611f86d2855313ac3d7865d011213d41eb84c9110e1f143e188cf05521f1c2ff84450ff21894115823d010e19bc3a2870f06aa145c122878f06c617243bf488786a60222404c00705151ebe04484e706a61f2a3c1c007000a18e232ec0430f0602222ffc4cb0cb9022607087c9068e02222dfc5bf10a50aa62a5888681130f5c02180e10fd2097c3de84e70fce08fc115823d0db61d3438b80890eaa23fc3d5864d070e0aa225dc3550dd90f5e25d84f50f5e0f5c1aa88090ec617fc3ab48b989d61e42404c3d70f5e12ec11a8355069a20243c6884189ce1e62404c34d09ea20242ff84e70f7120262ff87dc899b16ac09344bb81c21d9c26684ba8f1313ac3e944cd81c21d9c37e87af07ae07ac29f84e510da139c3de8095099a07c42e587f701c208cc36d83850462147438b84650f121f823d7c5810f5e202441dc34d0f6920261a987ae8fe304844e547d98cda1baa3d7c5810ea7038437ac97d0f911a1637e83530de916062c0868506a61d7a342c58109ce0d4c30ac2350f951726152833c8b53001c2ee458189ce038425d87668a771044206879487af010c07087e907ae105e1a687c087af010c27380fc83f30adc4ce8685053e04d20fac04301c21e0c3f440e181c207d42a38207107507d607084e100861f040fa81f906961e6a0fcc9fd145107d60708043040e13843e0809509be1f5c26e87eb0e0223ec47887f9113e1f92070c1f501c20ae420b88d901c213840fc8347145d0386070842d082e0f5c2a1852887af105c0fa84e109ba0f5c29d84e1046a15fe3ec875c8a77105c070842d09c213743df8209140625e2214c209085103860fa84170afe0ae446c857f01c2105c2a1853b09c208d4420875c8aff038421384170a86138428187f10afe1d741a388cc8aff08d429d454f910614cc249805e8a7713743d740e1882e185411a80e087c30ae41a040e189ba138407085a887af15142a740e183ea137c52b84e109ba010c0f584cb099a1bfc3ea87dd0f7e))) (q (ReplayFast.packedGroup 6 0x2204449405b846a221c00c80f709c608dc3818239108a1b0c4298085064e109c2ac81d301ce016c42640858ab209241258741146a021207bc09909c6278a042c8ff0e520c841c1805307821e7c0ab811280b70d8c30c4019810a016c37f87e301ee048c00c84df04621c640da87ad0f0a1a5c44383330faa23e43cc82230e82041c458802f0332062a083c105080602540da85af0b6216cc40785c7105a247c0f884d309ae078c29181070ae6120c51080db134d066619488528033048c07b805b010a092c3a08249110e0ccc13688f90f321074424847700d223fc197831d03160adc16a80190581062e20e88288247016c49940f78d76016e17287230a0a06d402d86a70806137c3d1405b846a016a06ec7a104e6120c06d80dd01ee136c1b38516820706d420185e50b3a12c42f0882d01f2178c2d985050f42120c07b851706ce112c23e888707420d2c30286030b5a18244cd831a81ef100c0da86730cde179c2db862504e603e406d80dd0156062c0a040ad850a0a241e6405b810a03dc05684df00b61114081405b844a1d0428281b507aa221c1d084e30e421a24209872f08061e8423e848300b6112c28b836706961c842b786070d1206d424288130636036c258883704e5016e20181b50ce619bc2f3862504e603e406d80dd00b613340cc40ad81ee02140568445024502b6091824b0e8209c411b824f049a14140da83d5110e0e8420184e30e421a24209808b8116112c28b8367090a02ca045c4030ce619bc0cc85850c4a03e409385a70b56022c02d80350159066620186730cde19c42db86130c4a16744d2814101f212c401a88ab0b220dac14b808b0ae20cc419d412389be040e271872e81ef08d404c40b3849a093c2c885b9049606d44e383f712de0f1432286470b2e20b44da409989c61a7a042c887074202640cc86ff0d2e1e143d687e30fba06d41fc84810406207c39b86bb0e82104c119829d01ee214c0308103099e02cc091808501b609cc1d685e505ce26ea059c3db0c66179c2db827301560502042c1b507f2040c26884d3059a025424085910afa15e42d1861d016607b40f8858f012a12041ca8527010a19fa0f6c5c5101e0e5429341038902254c4de867d05ce1f5a07bc23109020fe40da8887074203dc267850d0a1e214c2b7860300c2181c31d81030246164406d83ad06960c6a081c3f9116e0f6c229862c81ef08c424083f9036a221c1d08953137a19fc33e85e70b6e167413984af01b6037447d8105020603dc0f682e10c12164418d8123006e0502170c5ed0ae2114c1988356853b066404c87e30dfe1f74101873704da1a5c3c287ad0d76207c3a0847708260ccc124824d049e23fc2da832f05c20a7424285d2865f28d4036429d85761a5c3d6881f0e820254242824f049a12041fc81b5110e0e844b1857d0bde1874307831b095e191432786470ff6203c2db861112d60e541ac832f067616641e1829c833302640cc820303f1066604c81990406294a0ccc09904da080c0cc8099040623c247dc3f9036a28ac0a18123115523c611a8505036a120426f88f0915700d401b88aa91e30fe43978445078623a62558647102320b433583cd0672145a353c98310221a9a04cc0990e47138c0fc409984da026427181998f0e1cc204cc09905ca1f8a04cc8d9110e0ccc47484e30e6e025426f87ad0f0a1a5c0da881f0e8212041fc826d07421f5447c82d9078606640828719087a111c23b8099116e048409181fd0492098c02f80610caa002c391860b0af20c6c06d83ac8c370fe430d48e989c6137c0da89ff149d23761c180d091b3138c52f48b791d222dc4e441c5885607140a7812d028d053e21581c5029e017a088c11d02221932143c28705120f6246ac1d90b4b0b742d2461b820211240bd411b80861bf2087c115021e046c30d488784da0ccc2bf88870e5a21ee271887a91a724fc36d48cf8e2e233c36d488784da0ccc443857f09c62792426c505098a131c23c843d109a148a467c08d127d0676094819c912f07cc046898c909b213428b4891806e10440a14887868e231c35c488585f6061230ac3470e5915fe30a857f0d4521c61a3875c831b06341ed458b8b16183a30ac6f50c2a159a2efc5df0bc2203c2e3887103e1185637a8089068e1852294c41f0a511bd626e86f4910711740ae817e90ff0de451e487b918e1f2242bc347068a1ae2425c34d0fcd1bd642586f50d71212e3cd8843918e1ed241dc6b51057223435442ed85d20bb41e9479b86a61e6a402c2a3004d1fe624087fb101e26da3f8c11503e51f5e2ce84ae8b43111420185170b4227623cac40709f50a6641580250589041e08382988d0b007c15644db8a0a112c1fb429985320f42154c05101a20324013835d05510a4e149883c85b3120416c448580c2214a1e4c3c307e61a3a1abc3c9090a136c1ab45f791020612078c19b01e113d602887708827212439b82370e0507e637182350dfd047e42281490e6d010e087811b0c9900ee01d804309ea1ad43ca81f90736047c2a68804823f00ec04480430076047c09785f70d52139c122c3490d5d07e608f86850085047e08f803b0d35047e08f81f911aa1e520fcc03b00861e5408f84130d76097c136822b047e08f435086990d3a1d5412288ff10c20f7c32988531002170c10c81f90d5d) (q (ReplayFast.packedGroup 6 0x2ae021869f00760064504406791fe28d41ef4063813a194a030c3fb07e21e42015c02d00560f72021c4e30d71008e031834d00460184111874c8047018c1a6804301f6008a030c063069a010c011810301b6010c0118333110e006439a86db00c2019c1c2885301e2039c02681cb019a034410b80a70042218a030c023110e036c00c86db070a018c0218735012a018437e81b504621c5c272886d06961e5c05582730bbe0e3c429819901ce0ee2055c0190046018c021873500c21bf427287d3036a1a543c087a9020e02ac45840618046010c0308103807603ee26e873480c3092406d80230086018c44380190e6a1b6c04a821b09ca018403380f1946a214c046810311fe072c32681f5074501863e987a90f021a5439a824904da1bf410781b510da100c0fe812101e2066c26a838b00be078c0f2800b00c2265206dc063069a008c26e804304661cd2033c2310e2d010e274802280530a14144877707fe0f42011c043023e010c2528029007613cc39a84df00861294014803b0e6e08e436182370e06023427b873109e61cd41998067062e1c9415b863d10a600f41638299058a0ca403f80230551019e1a580628087129401484f309ee018c27187e70fb6019c37e804300d208040978291029610843494067894a00a427984e30fce019c034c2250e99019e27184a5005213cc03184c90fce08e436d81b50f021a5401d84cb00ce08dc38b81ed119e02343e98a7708061934088805110a601841a58797007a009c14783cd0c5618942f3866f0c9209cc28b84ab01b60d9c26d4067894a00a4279803b03da018c252802909e61f9c27b87d314ee0d1c033406380c613cc01d80990d71018e252802900c62644350406380321ae4252802903721294014818b0d32221c1c280190d72067428f806310f204dc27480690cae198c34f81a9035a06c440785cf0d3a218427286b301f61ad4097812502aa134c0f8834901ea1aa4441849f07d10496291847902490556043879f03d104961a483e90d5103ee43c8659105a198c2e78657101e1fec24083c312a6092c4f585270a1a143c07d81ef079e0a4c223815481f7134c0f880fb069204920b8c2d702e107a604681e8849f06bc30d424d888a290a0bdc3ef02f5092e27b87f8840702343d9400d826e00320d0c3a10f35047e136811e81c711944c940d385f21a12034c69900321ae427d86630bce197c2ce8657101e221c1c2827301b201a435a8349105501a624084af126e149a031c5130032221c1d086b90d021aac34c869b070a06d427d86570cc6203c2f385cf0b6e09cc06c898f04621a7403484e503d21acc47e8087116207c403184d30a46034c24180e2833b092c350819d0316068401441b987fe268a0d0c249131e08c434c869d146a218443388ff0ca60f7c08b846d00be072c449419d837200a434d8249033a13ec33185b7131e09bc00c826d03d6083c0fe84e502422724359419d881a26aa0c5c233131e00a600c80290fce0d34091c0290d7502ce48087e0805308d4059834d005103de08a843a805308e411b80290032147c13687350e2e1b6c08a80f7040207cc0ce893e81ef08dc00c8735047200a410080f68207023451a821b02ae0574326879f0f56014446e40f78e2e233c3f840b38166037611286a0816700a411c823701171a7c34c869d0402045444b4029803200a4042c7e7069a1aea014c2350052068435d802980521adc00c818a805300a4042801902450216014808504060d340da85050032221c1d087810d2a1ea43e98a770806019c08180dc80cf100c28287a90d2a1e040da824b049a093c3a6823704e2022c38b40298d3603dc04281b90a0a231432c866b089608dc11c865f0b3a20b433185b70bce195c40781b512361a9c28f801904da158c44383a10052148c292827308f2120c1c780d901a6019c22286910f9e038c031814102420fac1f282b7085d019e3f984b106c62552014c1b50d6625bc12681b50a0a11143f980ad01f212c41b386050b5a049c0a0802900ce02ca0dcc0190d71021604281b9040700641a681ed89da1cd20dcc08501ef13b434f4085810a03dc0d0c019109503de00c80f703170d343f0411386d6113c28b40f787aa295c00c80f70032044c091c34d0df9044e22283c3090214140da88e881ef0d343e940858d76006435b83d514ae120434d81b50d721acc27d84450341006626f84dd010a221c2148018810b138c0428a530fc502162718085149e1f52042c0190a3e021408987dd083e138c39b826d041209dc09781fd07ca069402f849f04d610d421c80f71091044e11a808509c60064398841f09c6147c136820904ee04bc0fe83e5034a140c24f826b00be0b7c21c82370e0603de43481cb030102162718085110e23642718737012a0b6438c87ad0f0a0f0c1f7848100320e84136820908ee047c42981cb024609240c589530a4e134c286850f071e044c2e286210c8a07c41a580f5100603da089c3ef0225062e33e834b0b361e64493842d13f1048e42981cb10c21e7c434881d11fe28d419186ca82271fe41598340810b0064104808481ef0f3425584a9052e06e42434085888a14141ea83ef078608d40428a59102219e2042c26f13fd00e601c858b0635016e00285a880331374443801900b61c22012c4670642014c17f82af004a) (ReplayFast.packedGroup 6 0x14a624982610a6d0f562798068829f0f540a7419f87aa067a1cac3d50729005e45380168a4f229400b450f9282005a25fc529002d063e1ea818e8947223400b44979062005a248c80b002d0fa61f48016891f222c00b448992b6005a243c99d002d02c60588016826704cc00b41318262005a15bc2b7002d121624880168843122400b441d892e005a097c12f002d106e20d8016882b105400b44198842005a1f5c41d002d0f9e20c801687cb0fac00b432387ca005a15cc3e7002d0abe247801682c70f54251410b87aa0ae2081c455097d03762ea82428123024408540a58316037200bc1630e620abc3e28017090a139c00bc0170fb61ebc35a4017890e13743ee86b5055e1f140b18731090a08fc115823d0f0e1ee436b87490e2603a419180a507060dd43c1810302ba170c140817d0fda005c2c9882e814b0344052844e890f13e415787c50aba1514243450784be150429a44d584ae086a191c08d09a9029605280bd0186029c2e18021122e0a0205ec0bd0645133610388f4855f0abc266445384ae114a24cc1db01ca20043f6849883b709fc14181db0fd9136e43088c089ab014431c44d190020c8c0ab80bf030113363dc83470d690abe15784e10fb50d9628483650a2d132e22688d6806706bc01944af802e020a24ec36d14a112660e3827c87c303bc141416389c61f6c35a84ef0f5d053e07786170c86086c2d280b70372058c16b83e1029e0612243c7df00d21d8a242c7dd047a08fc11587870e261b5c3a480e906fe023431c810780a2041a22fc5470a69114e1028616889f0c8c066444b88aa117c002444389de1c7a17cc75f06a61a8a158c3db0ecd007e00f82f9056103c615280f0887710a4332877e88531cdc11786c2882713843f443f7824e0a6c2f885aa828306dc0a043db89c21d74351834b0eca1d5c21386a307b61d5c270834b0eb90f6e3b2841309c61c7c1ed8503041225a4214876511020fda214c3db0a06082437384df0ec20acc3b28327098a131c23c843d083e0adc3b1441f80760f0c1f987fd1289104e3af86a309c221c21fbc4dd0b990f8e0b3882507490f6e271871f13ea052a1d6c5070886145a1d5c5ef0c150e5610d819f0a650e2e2bd86d086b30cac2624357811a1a72197c3570d3e0cbc06e435789de0372198c4ef0d3d0cbe13687c284b30964513432582ba170c0c043239002055c520432187fe29320b0c16104350c7e03487c103161af2184c03b05cb0ffc27d42e189ae18fa16fc03b09f50b662018625101a209c27d41ef835e07ba166c7fb101e27ac44d8952855f0d4c35a42ab907a20b432c8822853f07fc0fe401d804200740644125853e137409242a986ee2222013c051004e0aac0ae817c853f0494270829e8547159c395429f83161efc0928235053b062c1d94155888a1eda03ac46d00e9049614e87e7024a055214ec18b0ef90a660c5829389c21b42135c4e10e19092e27086f283370e1c1bb865c824b04940c5c18b033609ac0cd818b04da092c39c84dd01f9092e1a6818b035a066e1a6819a829f053c23741b1819e01c4065419b833613740cd851303621b6c11982768363066c1a5879704de0e6c29f849910ba0e140d283088337066c19981b111f21e6403386dd0826047c132886110a623fc40e832f007a07d4125419b836208d439a811f04ca066c30a41b183d6138c13b8239046e089436d871703621d32148c903079d06c613281b084970c7c151824a85130c44254427784ee24cc33a4285850a13744a7428592ea1f9a13bc9330e6909c626e86e884df0d344b9426b869a1fa2125c93b058612741f141f58436055c02f8a3501c6220419281711125067e21c819f093907be2018101027507b636e83830f9507a63f184e90e65074e51a80048397220426141c58ea61c5a0dcc35f016d06c610d815d10ce28d40d884e30c9a04443d5805110a60d2c3cb803d100906c604d84e30c9906b627187e8833b138c467419b8a8a216a0ccc4ed09c61f4a0c5c34d00d1048e10081c481f7014408e85f680cf08e403340dd804a1394055c26d09da2842045c45507bd009601286ae80cf08cc39b4025804a008c06d86b70aa613a434f82330d320e144a682310d39009635d82350d76037434f86b301561a6435d850500d213cc09180db046e1a74045808d0d36263420384fb004a1964131866b11021e7c02f81e9009a0d8c06488f30fdd009634c869d011a0844033838301f6009415182d481b7221c35740258d421a7434c802500cd02ae11c86ba80d301a427380190f7a008c3f0806901561cd406d86f481c313a439a40ab89d201a600c87e702aa13bc00c87bd015625cc00c87e700321ef411c801900461f84070823700d21c5c36d832710d2023442980e703a6020c01e864c8033137400c40f1853e202200cc0f109c61cdc01d801913cd03c607884e309c202ac136818b003200ec0cc40f189c2138c11a80f083331854395414b89c215fa078c0e10e56008c00c873309ee1cc421485fc81c303c427380ab029603820c5c57f0e55052e26e80f181e21f9c0a58155846a1cd20a5c0f10f2e04941a580aa824b13bc3de4107813a0342081c639011a1c4a078c4e104da03c401d80190acd03ee1908467133103c605584e313c61caa055c0ab0d71036e2a9823104661c5c36d84650755))))) (q (q (q (ReplayFast.packedGroup 6 0x241c33688ff0c8205f227ac08d09ea03422dcc12b0d5d16a628285a912a506c605a81b083070e0c1ba81828b4b13a4395430f86e60e0418042a389f204dc1b784e509da0a8a12ec32707ce0adc2a4825d07820b1c46f830e8a93104c2a4458b86a60d342c585a50f8204ac484887913a21eec1f682b7064e121c12e82a1120e0e5c1a045a589d6162e1a681370b4a27442c545a589f21f041b788788b17162c46283530b4a21e448d8059066d16963bd87e500b30adc02c83408b170d3401d84f30e7215fe27787c08afb1e3c3f441038842040a00cc4f90031060e27c890706c602343368a250ade031c276811d03060dbc3ec843d0fe61f02011c0230fe9095601182548377008c0dd4577804615da2bcc0230c0515ae01186048ad3008c2be4565804615e22b0c12b11c5157618f855c863703ac44a430782420a7a180c75b05f3001c002858485df228c44e42df873616d2168c69d03161c1a167c32901d60072165c39b076d09be19383e704bb0adc160405587360d02011c0550f52008c137405584ba138c393402380aa1aac1a9802283f70abc24740238ac213bc39382ef03f6008c3c587a500b30f9c1938397056e121c07882c080af0cb440a405589c21ea2011c2d1059e0b2c02c805700aa09743d482f905be0ffc01142df860e0c0418d825d05be1ea22b0c56109de1c9a2b0c2ef03f61e2c2afc2b7068101fe1dd807f076d11061cd84408abb0e0428e4557864e131a07fc0ff01d621bc2a9c89504f915361f3832707821526075805f10de1214262418f87f2063a109c26d0425126e136849a8a8b08141f045298a9614a21b0c37706c110ee108843a8a7f0df447040db8aaa036a1d0c3a10ac114f61d0856489b70e842b443bf874215aa1cfc3a1073d00761df801c87730ee400e43bd877a00721ddc3bb00390ede1db801c87830f0400e40eb81d600721cbc39700390dd61ba801c86e70dcc00e437186e200721dac3b500390cb6196801c86530ca400e4327864e00721d8c3b100390e661cc801c87370e6c00e43af875e00721bdc37b00390e0e1c1801c87030e0400e431d863a0072238c54900390dfe1bf801c81cf039c00e4385870a0072209c55f00390df61be801c881f154c00e43d98a7e00721ebc55d00390e8e2a6801c81d303a400e43258a8a007218fc5570039036e29e855301b50c6e32d84a886070adc15c42f989d61e8c22284e70f590bbe12e87a906aa1aaa12ec6ab05de081c355825d0a0607ec35583eb0f160d2c17c425d89f20974181801c85df1d640c582f883f71aac177801d03f61ea4181c34705f313843ce42ef8d560bbc0fd87a909c2137c3ce87a303161d6417c86ef13fa0d2c3c542f983161d640fd87a9060e0c0c1a5841f0f1611143d28207125509763d485450aba09743d842ef83f61ea426e87ac84bb01a43ac41fb83f60f0c12e87a283f700ec12e87a307e207ec3fd865709f509be3ce834d0d55097635584eb069a1e720fdc303060e0f620a5c4e1063d036e06d814b063e01a4209419b89021884312880f0c9216520a5c0db02961d9a06dc0db0afe066c20b40db803a0d4c0cd86bb09ce036a0cdc23505f1008e275825c803b00742f1831b0ebe00742ef83d7047e08ac3698745011a008c3338177820e096440040238bbe0f5c1158745047e1b4c18d875f003a16cc0cd401d8f6a16942f883d7003a17dc369401d84de1d142ef801d0b7e09bc3a285df00461f3412d88670cce014400e858b02ae05740bb83d70a2605cc192875511dd05de40085c3146d0076137874500461f342ef825b10ce199c00e81770dd500762ef80210b86014426880d1003a0304177402390861f24271872d07ae172413787450f6a07ec3e380230ebe177c1d182570b86136a1d1c8430f921ed40fd87c700462332192c5df00a203442278015016a017c48e865c84df1ac43da85ef04de1cb2177c5df01920c94177426f89c609ba0fdc7b50d6209bc0fd8427081d07ee3da86b104de12942dc847104dd0596097812d039207ec05183a3003605f40a781648c0f08344f445fd83921ffa2fbc23f0e5917b608a85ec8be321ec3da45ef84560f5a1d5c20504f50c6e18d86b0836306c4423439584ca0e5218dc3d703161ed411a85e285370b8c14d83ab0635178e277872c8bbf177c39684e30f92231c2f145ed800622d427780a28bcb067c29c45e389de1ed22f0c8d509a916e628184e10b7223322efc70f047a0f5a2eac12f040a22fc293c8950a4d174e080893c8b73062c3da45b5855e14c21f4c12f07d116b610285ac8b67057426a43d787ae16ca2d2c5a50ebd16ce31388430f9116be3f6821c8b5b095c10d83e113e2064c43e416d82da05a425545a9923220822d2c18b0d61168e40783a707d612422cdc4f9041a1d942ccc1250d6d165e12b89f10b2309fc0ca887c8b1f08ac2c8874a88e3062c1a389d482e31d943a581710b1e139c00484eb08e211bc16b859382b202342964591847e08f436c808d0e29163e21b84d482e305c426a87648b17170c0be417189ce1d9421b87e304ae13bc0b88733047e08f436c871502ae2004083417185f623943d3415582aa1eea060c2f105f6014406085c30bd206143f7815702e2017a2c2c6530adf062c3b8856f09ce19522b7c18b0ee208d4277863c8ab3194c1a684e70ee1) (q (ReplayFast.packedGroup 6 0x1732181c70305a209ae277870c82b704c41f38302828b11c42df4129856e132208dc4eb0e1903be077869d0e2e13841a3870c822b027416a40ef8e2e03bc26e871881df1c5c07783d7022a138c381822b0e9a165c45741158e2e081c077c71705a209aa037c1390955017623786fd00ba045438b815b028a04b408d80c503d60814077806f09e101760ad86fd028a11bc09484e90fce01742bd874c823715d4237405d88de1bf40ad8205092e051409680ef00ba095c46084ed09d209ec08d8071029d15ee11788d3116915d635c852789de25f2237c6fd01de056c0a2812d08de161c39a82050a4e095c460859e8a5f09ec13e83a10189149e20a873488df1cd409686b908de1f9c1a380c5040a146611584f184f6095c3a644db8a320612268c3470d7113261cf834088df134435c41458dfa056c0a2846f0f7a128435c84c909a30d1c0b244c984ae1d3439a822b0fcd11be27881450e6a1bf40ad84a104ae1056115874c828b046c0ad86fd040a03bc35c814509de1ef414f834b112a00fc3cb40ef8dfa03bc0adc767024a1ae202ec6b900ba04943b3405d8dfa128c02e879681c3081444a80ef1179017637e84c901c213bc02e8717017a1d34113873481c3068c35c406f845a038202ec2050a4e1294268841503920814097805d124607f412f864d0aea04340ad807700de01ec24f83e5067e0614447851908de0e8417d83b889a30724102812f1069132637e87e10d7204943b385d50f2e0d4409a40e181c21f9a227c39906e60ef20dcc265043608740dc85e486af104c3f042cb846a1f8c16584e70f750c36085805485eb021c19e42f389d61eea165c18b0d6d080e34f822b0d7505de2e1871480c71a8434c835700c505d6351820b0d350596102831f05ea0b2a09ac20503ae04d4209827c826b104c17a40c98d7e13bc2f6820b09d213b418681150c6e072400a816502890306108800c817b081409788ae8043144c115823f0df21d4436f85b30182170c06480bd004204d405a844f009a16ba010c08d00a618c401085e9002a06140ab82f30106017a064c0c1011a080c07486bd0c6205dc3c940c181820bec3aa8134818303042e184c88183095c060821f02ea0322060c0b5018204d2064c5c309a20322060c08d018218c2064c08d0192008431844c9811a26240c24141806a050224cc4dd0afa1af2210c3270781036e06d84da835b10840d64497912a239c02f44218d7a0d342bf441b88261a92191c41b064506de2ce87f707a60a6c2584031836e00c40a143f5803219843a143d5871e0c441db43b181ce017a0cac383120d006600c870d1036065411b875c832b00643868195103607fc120822d0da212643a14323884204bc191438d86e60e0448342ef87360b3c177435f8856075c41c42fd8f7a0d5435742ef8a52017a0cac2ef0e86006417e825703fe27c413f807d01de07740ca81fc85fb1d7400c870d046e184217ac89501d6151215ec3ff057a13ea177c0190e1a08b440d42d787fe21e415ec2d90cc6196432485b7105a0af2165c0ef04f90af62248101035e050c1e984b100ca003c15e829a849b0bd41c640198032206a10bc2250e85060e0d082ca81f70b5c16e846e803300643a1822f00321d0c368877303fe0bba00cc0190eba013e12b81ff0b8609f200cc81b00321f04276818301f6085c03488790cb219ac282804e81f703ec00c87c109da060c24b8069004a13e41b7811504721b440d889d7120e0d4c1ba41838f6e01a43dd83ff030503ee00c87c100d203ec3dd83f5103613b40c1c06902aa1fcc1b1824c82ff06c436840fb903600643e080690a0a13b43db83f110f2196433582390da2013e04681b106c6145c21e80fb0ee10066461804f07361f040bf881b071e1d7400c804f0762060c33d880d07aa1bcc08a806906be2894357812b072e241c0de831d07820bf444243d58eba0f5403482a309f50ec6124821c86bf206c0bf875d009e0ec4126c1b1042f08e4368418387aa22ea027c17f009e1f043ae81a100d105fe00c8642818b03ac02f4019809e006406282570eb903161af881b09da1edc1c787c1073e0064282806907aa092410b84f90a4a060c33d8115037a20340bf82e50bc61eea00cc35f073e1f0440d80c509da289c02f824d0eba00643e080f703071ef401282390da2060c0d8424d8b8603ac14040c5818a06c405b404f941e14bc027411d888a093433785170992133c17286230c7d013e433804f023a1dc2027c21d06be086c0ae890702ae017c0278867016e1dc40d8857b0c2e0bd447b461783620bec3b8811d030918561938613872e0eda0f3c0b503ce28d2308c4e90f7d079e0f3870d0c1f08dc2b3c7bf046216920f3c1e7011a09941318a250f82017c02685670e5613b42bd802501920d4c0734567809a13e413685670c1e241c23683890a3a033406d84db01cd183e43f81a101cd079e13687430ef208940f3415f82be017a2fbc2070bed182e07482808c1321bc13e4605847e1efa2fbc3b309ba1efc2fb823f0da1180e23c8895065a130a2fbc3b30ab6126438045f18ab6227a2f7c3510d5d117e1cd825f08bd178e2338459120d155e21585568b7f0e6c29a44f589ba159a0d8c08d0af606c427a8771023a01442df85c9030a05f417b81570eda177e03b805e8b931904513887c8b7f) (ReplayFast.packedGroup 6 0x1adc27286b307fe139c0b2869b11fa242433186590cbe173c416859d062e1a6404b8229047607c435080ef09ae095c47f83cf05b6252a18bc51301d20e14022851d04ae0c5c21e84b107ab0c441e043cd80fe069402f43b3864e0f9c2a442f589ce137435786b905ea0c9c47142f5881e0bd428e84631476184c1ef42f585ea0b6c22b81830d7a0cbc351840f10de130c24680c5072b0a040fb828285eb0e7c19386a906fa09120c1c40f09ba1ae40c1832705e9060e26e86b909ce103c1ca818285b70dcc16d42f585ea1aa21cfc4dd0d710d861cd83bc85eb0d8415d810b05ea0d021cac373070211041ef43918736141a1b0c5b505eb0d3c1cd42db87020f7a16bc4ef03410a9620386b28537118407741ed89c60b72035c37500d507562fb87ba82d301a43b0416186e60e043d54125800e0014146411f83161aca08cc11901dd02661368099066608fc34c86af0d46137c16d81eb0d6622cc41987410ab61adc1a181d5107501b6092869a80d701ac1c081ec80d701b41c286ce8093113425540158e5e1014392401385ba1cd41a6872b09ce0b7439a83550e4a0d4c033871f00261ce41d182ce80270b7439a87370a0a019c38f834d0e560d543928353002a1c742148a0106fe0bd407484eb0e661cbc2228013056e0d041cb80b9019a032c0268053142a017c3948131083a0f92009c2dd0e6a12041d383c307fe18843228012802b0b7439a834d0e560e4416e87350e6e1414033871f069a1cac1aa872506a60a9408f8733088a005412086c30092128c16e8735069a0d4c16b86e2809303a41bf82dd0e6a13cc240806b0a42254c1c7824906c20ee418e872902c2012431e406b8cf219f4416859d02d212aa00ac7370e66111416e873506a60d3439583550e4a0a9403380ef002a128c1e18481072a19e433e882d0b3a004e49683cd095612a4009806b05350e5639980ef0e3e072439b82dd0a0a147c4a98249040a285c29740158e6e111416e873506a60d3439583550e4a0a94108850509e6147c03386890dc6162c3f986570cbe0d8c407859d072a0adc1a0838f072e149412488ff002a0c743944015856e23fc39480f105860cf44338015022a02821cac4810b29047e20982f50d8621bc12080ef04ae0a0443080c480cf019c08f42a585ba1cd41f882a4872313ac39742a580b20ffc399406785ba1cd439b834d0e560d4c152837f00ce1b0a152c2dd0e6a0d54392834d0e5608dc11c80ef0d86023450a833d054a15ba17ec3690a2d0b7616e869f06960eca14ec69f05ba0bf422f829d0e3d07460e880ee85bf150c16f431783520a02181c5050cde192433d8517095214841b183d485bb0b7438f83b303161a7a0cbc493098a065c29942dd8e4a0b7410385f085bb1ccc39284dd0e6e0b7418b842d08461b8c397844509fa0ecc18187390a0a093c1d380ef0cd2133428b836d0d850c0e12f89e50b7d0b7610384dd0e6e1ccc28184df0766151c1eb872f0e720da422285050a2e19a41d388590682122416e839e85fb0d0c1d941d58a2610ec05d822b041a08b40ea80ef03920bf4222850b060619a428b836909c21caa181c739041a0b3217ec3d706050b6e10685470bb62322064c0c90db6138c06486db03aa0a5626e86dc83ab08ac36140c983aa1b7421d8137019208b407741d58d320d4c0b240b7845217aa038c20504ae190c0fe812d0b5a22cc229805f03aa09ec05b85e100e20b6c08b84da8323139c357416b872226b20b4c16b02d224b20c6c191031906ce0d9887282bf0ffc0af414389ce1d7417e878d02861eec2aa8295070a03a421042958f7617dc0c7c1a10f79050e3ae82fd01de050c0c7883301de13943db86f3052a13743de87c1080606bc22482d90c92265a14ac7b701de006439585f5080606bc224887905ae198c32c865f0b6e20b42ce81ef116203e44ec84ab07ee12c20c7c75d09ca1edc22480190e561294486862b0c4a20b42db86490cb2089c3a182950de606bc0f78121072a0b4c0c7429580321cac27287b7121a20b432c8295125e1ef20a1c75d0aa215043de87c109e613943db82e50cb220b40a1890d0b49050e2a887bd0a821f04279831f05ca197c2ce8659105a198c2db83ff089211bc37981af020207bc07c84ab0962050c1e983f789060c4c00783f688df169411388b30e850bf627384dd05f90a5614a875c82bf04241e9404986fe0274024815e859f0e6c2df82cf1029110623884408833062c0124305863e14720ddc4ab037612a2181c0e905050b46208898a803f007c164411b88261822077c11b122603ba135c59104f9046e08d826b0e05046e386811b05a2095c38284e703d62802070c12f0832038208dc70d02360c0a0c4c4130aad046e08d823f0d820c140c4870a860b0b44386871501de13c417ac41301d20dfc210418981de0d5434e411b8a521c6c16880ef00761c342ba86570cc6196432f880f0b9e20b42ce846f0e32046c38883ff088a08ac3f9870506c6062405e86e1060a18fc4ec84d7051e0bd40f841898a0a03bc168826d0d0e16a4240896b01ae165425584a9031206ee03581ba8aeb03bc168890910421b84250c12f094114a629484f101dd14a616883a304be16fa1dec54b0a5203141de44f186a61a72264c121121e04ba237c4e70e190c0e273871885a30b44386830309ce))) (q (ReplayFast.packedGroup 6 0xb4414a42ef8ec210643db42e9866e1bb420286f685b71804202805a800b0014437840f08ae14741ca80c5076a11a2002c01f000a27742ae87aa85a30d34111414586fa0e32002c1450aba00120c1c183120d0a6611181c789ce04aa0a2c463000b001c002855880af0e6c0a28299081e0ef402b8534828b146c0a241838692016a0a2c29903060cb440a814483070b440c1829909ce110420781c7018a113c1b08381071a0d2c02d42d18532103c17741c7838e2412164c6e703161bca14cc1450a260a6416484170eb90b260c1801f053b0d343b342998532062c1114299881e0994273829587ea1d7206ac2dd0e6902ee38f80d50ed101ae05d806a8297104c0a5429380d21d9a138c4ef0dc5076e37e81bb803e11aa04fc09f0021015602a8020831b063406b81ba8373146411e846c804f027401341ad86e60b6a0a1c2310476050c008412786fe0042010c02109321faa038c0e90023076c368829d03b61b44427829300e219dc35f81ad0db61b5413886d907fe102c32c882d0cc616dc2e781db0d921a0c43a84450642047407c863f05d2135c0f880110d32247c2b8856d0b4e0b4444880c98356049a038c29901921b1412b82710db20a6414980c90d8a1b540d686db0816196441680bd040a01c448681fd039204b40dc852e84e306b436d829904e21b1414a8259059221dc16fc413018a03ba164c2710d8a095c14c4295852a076c368823d053909c614a822b04e21b0a14ec4ef0d850a660ed86d109de1b1c3618235052b076c42786d08527076c27586d084a313cc128427183b613bc36842438cd620b43478451120507ee209854c83ef090c2ec856a83b71a640d6834d0db506b614a81ed0d3219942898477035a0b4c2cb83d7068e0a4a0d6c699040e0a6436341978b8e20b433581f113b2232c28b4021835a008439c416784ae03ba0a5c86f0c15047e028818080fb03a40684077874a161200fc077003e13e4252820702960f6a03bc077094a01f41ed84e103aa0d0c0b34077823e129403e83db0ab601dc08d87410fda03ac0ed4167894a01f41ed85f102ce1aa4252807d07b613841a381d482cf047c27182dd02ce08fc3664167894a01f41ed84e305ba21bc08f84f901d2146208fc4a500fa0f6c2ad827080fb007c0b34077845607b200fc01f05be129426183db09c20c342f784a509860f6c270801f061a0d0c16f401f803e0cac2a1854e803f007c2138543032e017a036c6bb03161efa00fc54303ee150c26f842709c2007c03b807d05921314263839d13f60bdc2458004803f150c21384df03f6138c14e84e1094a130c1ed84f90a5213142638479087a1524159801f00da107c08f401f803e020a036c03f00d9152616382c1007a27ea294c42700f20cfc16342df8736150c16f81f7884e140c0fb8534861b1aa40c5878c85bf0c3416f44c3840e21bc4ed446b80121bea063c4c308ce031c23583e0823f1edc08f876082cf13e40a540ef8d5a03ba0a1c1670285141e2e480ee836306c407741cb839603ba027c04f01dd13f62c980ee837b06f407744f1913a03ba26dc5fd01dd084e10980ee820f041c07744cd915203ba12cc25901dd07d60fa80ee81ef03dc0774027804e03ba03ac07501dd130e51280ee8973253407743a5874a03ba088c11101dd12a60b385cc811b0234077449b897203ba071c0e301dd125e50f80ee891b219c0774489924603ba0ecc16703b1120e45080ee88eb20fc077446f8cda03ba236c5c301dd086610c80ee88d72204077446791fe03ba232c86101dd118643580ee809b0134077404b809603ba0bcc17901dd05ce0b980ee8383070407741bf837e03ba0aec15d01dd117622e80ee88b7116c077445f82ce11d2028c05101dd05660ac80ee8393072407741dd82ce07720c0c18101dd014e02980ee88b311ac07743e388da03ba0c2c18501dd0f863f780ee85e7116407741e988ce03ba0e7c46501dd045e08b80ee821b043407741cd839a03ba0a7c1cf01dd03b600d80a389c61f8200dc4830d6d002600481e908de02f43b240098d6e002436c83e10fc6006c11f87328037006c2308764803707a407683e10012082c503825703e613bc0518a170036053a076c0ed0fc20d3417940f581ea286424b43e183d20f84038876483d31d2c00486d9045208bc0f440098d6e00243b283e18596062c22f8732801303b43f080090e6602ce35b834d08bd00261f180090fc602cc074831f07c102ce35b80ed06a61f82004c0b30f7608f4077800904561d2a059c0ed0165120e1a687ba88df0b2c39986b708c3062c22fc4ef0f750f8e102845e801309b41088171011a0f8c004445f8eca0b2c100873288a7126c07740ed81da1d9427c859881db1adc22f84f908a6166c4f480ec88bf13840ea44538d6e1f840c58765068e0f5a0e1c1c313d5055e0ab80ee82fb05f407740fd87761aea010c513004203f20bfc17f01dd11362c780088877004c34f441b883603ba214c0190e550b3e1a682cf09ce1d72167c34d09ce1f04167812a88470adc24443bb87760e7a20ec1af128504a628f812887ef112446b43bb84460c5e27381a084470c5c274822287230adc1f2431787b20c7c35e82f5865e1a8a16dc3970775088e34f82db0d460cbc35e85bf065e1af413282230d410b6e16d83910d790b6e26e86b905ea) (q (ReplayFast.packedGroup 6 0x147c1d042698a3e158a0b1c51f02c5099e28f849e804314e401042658a620082130c5350041097e299802084bb14dc010425b87460082126c325004108d6133802084670984010423184d2008210bc25b004107d612f802083cf124c01041df891600820eac2af0041074e2a58020839f150401041b78a8e00820cbc105032d06c620183f6832b100c20e415f8892057a0bbc1d102ed0626282852282ff075c0c4413b803e1daa00ac01501a90446271811081e70b74079412b8012077a001c3550005047e0ea8114822f106405440a5814a02a208ac0a90eb904361d88010820f13843f340cf87320082046c6b9003e1ada020c0410041009e0468026818f02a40c58223018e1ae2046c4e70152062c11180c7073d02261ec8020804f08cc008826d029208d4118806d0112023408a865500a2033c08382a90a0e009c07183e10219009e04681150caa0144083811702fa009c0ab85de822f292c19e408984660044136823500da02241bf84e106a61f9a08ac09d0ca904360fa846703a5036e0ff826b053d031e1a280a98c1e0094357404184ca119a012c26d004a1ef427184f505b9009602087bf004a0084054835307b210a4063885f0466004429f80db092e039c026887f120d031e012802107b216fa054c7bf004a0084136829506a60f62020c041042e13e42898235085209b41df872b0152086c08a8a3508de0e0c0d840a9804a01de1328020808308d4214802500420d4c2384025804a08d402082370049010613680250a2601a427c851f0852158c252853d018e085a012c5670f7e16940128233002100963df80250de602a402081bd099901064b687430f7e01dc136838503621cac086808d004a1bcc180845d008104364b6874303ce01a206dc3e3142501de03b832e8153043408b858480ef0d4c0344041846606f403b8010804b206c012403585c60b9c1e940258a3e010403484f309f2234427d86630b6e179c01287b7026e25b43a187bf04da1cac10781050466004401a80db0462023405481a9036a006c25c81cf06f20e24237811f0ee102a628f80410276226c49440358a3e010403484f309f6198c2e7891f020a196441685b70bce197c3468005059606d41aa88b11392269401a8121036e111c44c8273015207c426b81e30ada0f42063c01b085211c401084f3000a1efc282872b018e10f425a84bd05361edc012817f0cde203427d812b07e2123a0bfc51704720d8c0bf40c7803600143df872b022a06c41ba8383018e0be20adc4710041052e1a687b681a328d4008407d856e0b0a035c0d10021010602081950d7204dc0a5819500821f4c20181df07e6056c03e876700d60934209825c8533096402f424d832a01040ad897c832b056c00f8195049a07540a58199068e0fb414c424d803e06541f6824d05330f5c0a6424d8296056c20187b7003e0d1c0ccc6b308061ada0cac14b00fa1d9420187608297137c020815b02960a643de414b8082056c26f87bd00fa1d9c1e584ed050a03540a584df008213b406a83cb050a01f43b3819507da08ac3a68257091e108c21c821a832b137c02083cb0332065207fc1ff082603fa0cac041032a01040ad83f90fc21ef403e82b101aa052e35c822b0e9a095c1a3814b06c106561e5828482b70104270815b07e61e220adc24d09c2065402083ed056e123c242805f06560b1c01e815b0c9909be06a823f00221d5420a424d89c201043f084030f11065602084eb00d5040e116874c80d7295400f879708121f4a020c2a309d60a8c20683fd082201f41f6806b0eba1d5c27683450eca04dc00283270176040c15b826f058e0a8415380410eb60e5c1dc4103890e1d92035c2ad08760fb420883fd081a0a8c15681a1032a01ac48040e988da0862035c3ed08220ff420682a3055a06840ca807d0826001403581fb0f3208f40e8829b0426130424280c480d7104c1fe83ed100e03a41d9832700d60d6c00e406b88260c9c081806b000a093413741958e561e343dd83270826040c19b801103f60dd40ca4337800a1812156c4ed05450a9622a805a8547103420383fd082201f43c887d10ec20a8c209825d00b21f42151c3530549071e035801081d3104429d80050f31034e1bb801080fb008403483fd081a101c208826d00fa0bbc3c887d100b202861a986b280fb0084275806904da0294151400386a604ac001837f0022071c19b8798800704ac196812b117207ac0e3879900fa000c074812b07960ab419e80a1045608f4046873e80fb071c3cc812b09de10ec1b0812b06e60cf427580d309de10ec0e3879906a601f411a875686e704ac277843b038e1e642ee809d06c308fc00840e98256210407483610ead045611c801081d304ac1a981c70f320cb41bd823f045608f4008873f01d2014c046811501a10d86095823506590cde19b82390ead0cde354835306e20dec02d822f0e7e095c1208466865b13bc21d432189de10a2187c06d0ed10c361cd802085ef007c25284130526291a14cc79706961ae2002c01f09ce088c14c87bd000a1a4a168c75500210a6614c8005800a0dcc207861480af07f4099805e800b13a402b8021003e001414984e705a20c3422b840f000a139c28e838505ee0574296430d800a103c180830f08c61472168c2d10eba08c439542f780ae008400f8293081e) (ReplayFast.packedGroup 6 0xc35142e98d4609f43b282e90e3e23ac14b42e98142111420381050612047428a8659105a0d341e78115032f135c0cb42e789de035216dc4e9070109f60fb838104fa0a5e277811484fb07dc0c586b909c60e020fbc03f0ecd052e335882d130e145c1d682970a12142c0fb40a583a60b9c05240a184fa1f540a5872f047e028213fc20504ae05e450b80c484b70f5c3034007800e0eda0dfc25b04fd0286050827d0faa052c11e872e82d3085c10d40a182d2028427081be8307081c0c1429981ca0a62045c08b00bd06fe0b487b7068e1aca0b4c14b0e5e009c13e87d502961cbc0b482da82f307241d5416982f205a43db81270ec201c424681bf013a18d20bcc1690f6e049c13e87d50ec201c40a5872f02f20b6e115874682f305e43f641698ec201c40b4827d0faa052c074872e837f06fc0354179809a0b2c03580b5013a13f431a41698fa605e412683d702d105e63e9814b0e5e05e4038848282f3009c3b040e1849225740704011816a0b2c00887ed02f2087a12fc21704bd0a9612c84d504ae03140b98280850b0a9c28e427f861a0d6213ec51309ce1edc142834d0d6503ce278831b01e509960e780da8297052c359423580be03941404231852a014c03541bf80a218d200bc0e1002d052e27187d309de052a06dc1f501b5060e27880e508da154a092c0e500bd03ce13e827f037e0312071c23103f9022e11a808a8177007c27d8292814b0ddc052404b80960bec17884af030902960ea81d304bd022e0ab821a810b049c038806b0442014432a4061817a1d3a02dc05b00c2009c39b406189ce045a02dc4ef022d0096002802500b6206c39b405b800a08ec09387bf004b001400f8084802b001400386bb000e001400a812701761efa00ac0a5000e038c00282fb11da13bc11d8736800f029401282f705f610f41b185050a2e19bc4068879000e005402d845505d1016e02d84110de1005617d82f7014a009421e83630a0a145c337880d10f2001c00a800301160c8c16d401580c20fec1524007800e009417b843d06c6141428b866f101a21e400284eb002a01641f8876105ea009c2778066802b001c2758327024e009417b843d06c6141428b866f101a21e4052841309de0d7c11f80f2800f009417b843d06c6141428b866f101a21e41f680a505f6001c2098015064e21bc41c401585f60bdc01280a5087a0d8c28285170cde203443c800704da007c190818308aa018400a880706460dba003c1150692001c3ab805b08aa045a003c3ed064e001c08b82ef0eb60fc4243400788aa112c092800705160b02052c02505ee0dc4052841304bb0dec08a410b8ac216e2052c29b06e200140528605085102960128371014a0bdc002837b01761aec40380ff0d3d02ee1a682f68153062c0544025800a042c1b8829b06fa056c1b0810b06b60dc417b8005004a0d6405d410b86c212dc259810b064e056c41c410b82b60bec1ae845502160994186825d03ea0c02132c10b06b60992085c10b03a90d761ae837306fe1e321b9c2f706ba000c122435d86e20bec1ae82f3024a01521aec00505f60dcc22f410b8216015217bc005003e1f9c17b813b06ba08dc3b34383847a035217bc01f05ee0d7414942f786b60bdc00f835904ca1d9c0128381804e03521aec005003e1f9c07f80d507020d7411586430e990e0600f80050fce03fc06a823d02750c8620981eb06420ccc1bfc01f094a1584349808c86f70d3417a4025800a009417d843509da117a012c43505f6007c25280ff06fe1eac046876706f60dc4012437f800a10d425a82fb06020dc414d801911d60df611c806c86f7007c252808d03161d9a1bcc0c508350a0e038828286ef08cc02f437588560c9c209881684cb056c132437382b610d4041436182b6020a1acc1f504c10cee08187e6866f07d412f432b8e9a0c9611380d485d70d3435440a181421f4a173c3e706b10b8e3b280050ed10b2e0268010853b00fc14e42c7875e157a162c04d00d50ae61a68114856300fc1a98766855f0274325422182b213f405a8220848f139c08a403f807e138408a403f90aa00fc3514083861a099201fc3db007e1114428403f90a2138c38f803f0dce0d2c3ab8095020a00ec1ed83470106091c0f885c50b961fdc4a2863f07d6133c28185a311b5091e01f86e709c61c7c08283db0076134c26b81e10c7e1cec31085a3048d020e157828f09c600fc38f86e706961d5c1ed8095020a100c04189450c7e0fac15b84d7058a0ae40f8802f05d5020e271803f0dce0f6c38f8105068e144c1a58757012a00ec310862b0c4a173c33781f109a612a40a480830a2d091e46d8246855f138c01f86e707b6100c38f8105068e144c1a58757012a00ec4ec86210c5618a42e7858303e2134c26c84a902920cec041c3630105091e186807704c1020e407850109fe119403f830d074e124201fc6a3048e00fc1a386a2807f138c38f84dd0ed20824115823f0e7612a450b81bd00be039c01f8329009a020a03fc07f00bd0ab61b6823f08860452154c2f3039503360f3825e8023033400840cb81960042073c0e700210a9e1c2801085470e0c008429b86ea0042026c04d002101460288010813b0274008409b81360042072c0e50021014e0298010852b0e1c00840b5816a0042061c0c3002102fe05f801084d7)))) (q (q (ReplayFast.packedGroup 6 0x25143108625040e1fec407864913d612b4090831105a607f400e874d04920e3c288852a81fb03b43f3805d09d2001c03481f7063e0a9c03880d501fa0cac01284a5063e0a14003825709aa020c519819303b2099c1c840fd804a028420181af000e112424089450c4a19241ea84ac81db041c07e897d0bae0d1c07e40a389461bfa044c5f30bf215e42b4850d072625aa012c0250112028a052c41300e2049c2104089811203b405240db8826082c0eb8282814b036c003801f05260d34052808901db03fc01240b389d21bfa044c08906a6009427780b30d5d036e08a84ef004902ce1a28088814b0bd400340a389de03b2044c02501460234012801f0a4d00be1a9869e804b10ec11d843b047a001c017805b01120b8c01287e309ce006a012c1e700e200140128413084211ca045c34d03cd02261a2818b06a60642025c1350dfd011e003835305e9010e1298564805f035411e813f005e1df4270811e805f04fc02187e1005e0012021c4dd027d00be1a3808c8043047c3de4007800e00bc1a9802f0042138c2938006805f00840238042804310ec010823f005d0086025800706a60082020c0bf043d00860108089005e0104115874d08da029203bc09d0c990106025802f00420224003834704561d3410382210f7a010403b808b0f560394326809d0461012e06d802f00420224136869f047e07d411586a10442022c059814f009a039416a821900961abc031806a81f719ac416829081b700bc010808901aa08fc35c81b70305033611f869e814b085c052827a8167087410d80b502ba0f7a052c0e5011500ce02982fe805f00cc01784e702dd00ce083802f805e1efc5168006805f001c0d0800709ba25fa010c0cd0042028400380a5023a001c0108151031500860ad824101b613bc06d8089014a001c0ad80a1019a06bc2018101006602cc0db87bd06d20d0c12187970b62191c26580fb062207d40ff829f02620484469813d03e600bc5258a1d004102ce052800702b60284066840301b600cc044801906d2090c32380fb04be040a052c0db02d202cc003816900660224052877482df1aec1a9800682d3036c051815b0a2600cc044801f03a6075412f833a82b7036c0f58276827f1f9c00f87e2819b001c066813f06a61a6a0a8c17d01b7036c21d411d880e040416c811d0c920ea4265413f806602240fa84a081b704fc06d819f000d04fe0b480da81ef08ec06a40a583aa029206dc0d50112036c0ad81b7064a1d34103813e814b21bc05240db89ba1df42688006819b033437e80070d360d1c12540cd8066022402e81b7097d00ce01980cd008f0b5c0034033837a03340448007014206fc07b810107e6036c0db87810d721f9c53b87e1079209040d7862b0c4a17042db866f0c9208b41b28195036612c43a6847b0626085c10d856b02a216340b78033008d036e04480db019906fe066808903a6036a0dec0cd02fb099404440cd800e03340be843b033f08f40c5c3530d7505f60668169862e001a0a6c4e70e55033604480a101aa0534066815b02d2243431585b7044e07bc218874c82d3007c11e87e282b708f43f340cd81aa08ec04480d509ba073c06684a5044e1d3419b819f02d103360e787e1019a07d419b81df0b02147425b8234829b03540a6815b047a1bfa0adc97b029b022406a805d036e083409f82270e9904fe10b85fb04bd03360e78233019903de271805c81a30f8c0e5407780ee0342044c08901ee001c1a9818b022a009c17340f781120ac4003408981ee13bc04486a2825702d43d540fb88f207540ca80ec81ef04540038345022a001c07d80f701a903ee01386a281ef0d1402140e389f202841ff812a8193072404140b9924a0b2a041c071050100de01b8947019204fa003c1bf000d01b61f5814c80ab02e407d8184800f020c013832d000d0026270805c800f020c08a818b0446020c08a8007031608dc0f34007810604540c5806d061a079c02a80e3001207340ad80070ac1038e0418115031601b42528209021e080407181bd00be09f4086804d01ee06140be809b01f610dc32983df04420a8c05c82ca8413062c044c0270d3d015608a818b0d72093410480550a05001e19380070aad01564e7805481070a74273829d01061da427780ce8107089414e808301121da411e844281070a740938082844b08943b484e705390896112871f047e0aa2071c12d01c50aa614e871f04561cec110812708ca017c02680e70c960274035429d83ee23ac08a4297804e09c20e5c45d0de101b60e581e900d909862738736820f139c083406d839604540c5826100d909f60c582618472079a123c4e90ed1072e03681cb044b1a8c14e8296839707dc067876904460d3412340cf847e1c7a036c06d0dce1a6c0138271059101b603680cf046e079c0c5811509de009c009406d80da1da404482a701070c3404183cd04c101b6351806d019e08f438f834d052d01b60fb82db0396041c03641cb83ee08dc067c0cf039604540f4c4ef004e10ea0f3c2230d75072e199818b04460c3c013869f044a1a84045804d01ce072c110806b013616120e5c18b0666088c18782250d420a6c151804105f1033e13e86a3019e022416740cf8ed20ba4351827d069a0454177812702b6108419380e7076e017c06781e70552072c0f4875a85df) (q (ReplayFast.packedGroup 6 0x101c00388790cb220b42828105088a065c31f40098012012c27387e3014a002400784e70fc602dc12b825905bd00260f380a100060414203800f000e242432b86630cb2174440785cf0b6e20b448f8029087e012c00484e7024e01c434b80310e9e14440f0825103e20244043833d01960a3c05783d105560f1c06f85bd0ae6050402182148063139c042822100c9002615d80a10006001c48486630b9e247c32c882d0b6e195c4078105080e13cc1368333011e08a427381f10d2e134c26b81e30c7e0f44223856d006226940d584a70a46148406b82548007001c00180090dce016c28984ef03f1002600182710006003c27386ff045608fc372812700e2088401e809d0c3d000e00380090006009e03481f680070024001802700c213e400384a50a2609a4050844507fe13cc43c880d060611e424083e880c3002401ac00700b6105a004c00304b60174004806109de00d421d403d80d60cf4028828a8013009c0508007001e072400184ef04c20c2432b880f09ce018405b874f040a0384038827a8007001c004806900060cba004c009007a012a032c09d0ca90186007827e8097000c0f3403d801213bc01380a107fe001c279844505ca1fcc4068363087600f434580390095016603580510c95012e0978513029213e400384a504d202841ff84f3088a003c181847908ca0f9419f807e807b003c13f80348073028400384f305ca197c2ce8657101e1fec1ff84450a0a003c1e184810b5206344b54035804e001c27980a105ca195c22283ff0fe60d8c1158035047e003c038820502f204bc44a848901720ee403d84610e7900d60038505074e0282013c027007a11ac01a8039004e09c411f80a4807b0a5c3734035804e076c25d869a804f11ac0308007007a06ec1498039001e00d400382f5000a012c01380668097028402c83f1078610ac193800709e6003c0e6871f047e02ec093865704561fec407873b00960924233806505660f74090849b04420a32025c00709e6141400781890a4a11e41c783b9021a04b4025406586820b041cb80f080c300f40dd800700c20a4a025c26300950186003800305e9012e0ab81a6807b06ec02e846b0826003c0038039007a02940bf8375002a0bcc0fd8163034a136c024c23f087500f601e84ef00061a7a01ec03908d6000c209800f047e08ac09380c900e21a8403182c50fd900e62358005000e016c02582e2806b043c091402b8342004e07e802b0a26001c08b81f700ba138c0dd820d01aa00d40098039017a1c0201cc0a1080200ec22280070a26120418a86450e021fec26488ae802700d43c684a3006a1e3401d80a1088a02841f7842d041a03d40094035868e0262015c05d09ba28b43df4025824a05e200ec05f02ae087a009c0a10786001c24089ed02f6188431287fb101e192445682870056061c0b58865056a0c4c18c8088801f003c2778038801f00e4009800f004a129400e800709e6028403280350d5e0d240248007004a1294050801d001e00e4032806100e208b4009824f0d521a8415b81ff115e095c098813304f6194c02f809b007a02040f98a4b05850126120800e802700e42778013003a0d541224013807213bc01c801d002626a4024878d002e082c00380250142003c28282cd020101260038025094a007400780650ac2082c007824100e2005c003800f0a0a009400e84a501c602842248481078604044078953049209ec0d480490126191c19c862e80cb144c27c834504d60062009c01309de018600382f505720072009c007001e0bd411e80128073003c017c23d0875003e0128007003a13cc050802f001e079c01ac34d0579003e00780b3005e003c01a81e710320d3400e4035806a00bc0b24035801e001c02d8246805f00740c584e9001f003c00e802f06aa079a017c34f0039003e21d802f004a001c00e84a501c613cc0508449021201840d782d90f2a0af432486630cb20d340d885b7105a00d4458815f00ca003c01c406180da02840848025003a1124039830b044e050c03086fe80e7001c02d81430ed101b6017808b003900be01780730e6e01b40a64073814200740128007035e129407184f308920b643ca86490cc619640d981b10b6e20b418988b1057e057a017c01d005e1c943cc82eb028500be00e802f004a0074050844902120c2c0368143014501b61a2801d803a138c039401d870601cc270801d00fa01e43df806d0f3101f600e89e100f31374039c07305ce08f40838073803a1e5c01284a5000e01a40fb80a108921ef403c8505068608f406a805d026e093c2e9822d085e18943a682410cde19240388517032a0d8c23c81ff115e095c058813304f6234c02f807300d501e600e8797004a02843de805d0b1201b61a581e6803b007411d806d003a09043f384e901ee007600e8103000e01a40fb80ed00e2007401284a50142047402e8137049e08b43a6811f115e095c098813304f6234c0ee807903e60ca4525807c823f0474003806903fe07da080c0a1004a0fbc00384810c421914080411d87060072081c23d03d903b6076801d09c60e0a080c16d13dd03f637983470d3503b600e897f047a0b9a00ec00700d207dc076807101fa137400e806d89c6035200ec00700d207dc12d83d700da00ec01280a10dfe100c0d7800700d207dc1eb84490902) (ReplayFast.packedGroup 6 0xe000834707761aec00083470142000c00284e305ba041400f84f900020da40038505011a06641a184450b421aa417e80fb051e19bc323862510ea0fac28782b708f20a24160400580020d14268800080070ccc01580018006001400087bd000e003c08b801703ed00160038003022e00040fb800f0012006400a80070006045c00081f7001201c400786b900ba001412b800b0046035443680950052010c07787e08053001c28280a1088a145c339866f0b9e189417081f0804700c4027400b800e000c08b800103ee001412b821100ba1a543c080150a0a144c0048071001e02841b1836706d6006c043819d01aa21b423682810826010c19c833514ee100c4ec862b0b9e07c426b80230016029a011c0a10806001c1e786250c92188401d880f0ca2078c0f2802308fa1652002c00100ba0054004874d006a0014000874d0f021ae400385050a26000c08b81f700e2003c05081eb01fe07fc3f08a7701e6100c28b814b0cde191c312803906961e5c1638028806b00043a6805d002a0024002836300021d3435c8513000e000c08b81f700e2003c07f81ff0fc229dc01a86210c8a00dc01cc0a10806001c24089ef095606a409c827b0492070a01ac00f000e000c08b800103ee03fc3f083630e9a1ae401a803780521a4a01ac80f0ff6001c050895d13d60924183402983fe01c40148056806301c40ce801b05460a6c3d5815d0436044413a81f2803701ac0658051016a13f43264015801e001c0018117000207dc004801500330f5c0c14015801e00040038003022e07dc03887e7063e0a140d68074801300540008009003208fc06a4019800e000c08b800103ee095c1b6800f0142013c0ff8043115e04844ef8056802b001c0018117000207dc0078009002a005e1eb820701e500563f3831f08ca095c26a80c50502119c0b9816106090026000874d045e000405b8276800b08ac06a40018142005c20380090006001408a80710ede1a34003800f0d5e006401a87bf10f2195c33186590cbe1fec2e785b7105a167400a87bb02aa1fcc01880f906c6006c082891f13b218fc17684d7012200042b685ab006d006e39582210716006a01ac31f054e0a9418240198142005c20380090006001408a8071000e1d0c00c87bf001a08ac1b184290fe6104c0aa4019822a01c4153800c802f001400186f3002e003c00c401b80d601443b8401984fe045200bc003000a1bcc00b87bf0e8626cc00180050de6006c00b87bf022a0024038800701b6038c3f983630031006e0028003002e1efc08a813502a9005e001800502ca0452002c00706f6001400b8003003600560048071001e104c0b34005802e022c00380a1000a101c43c8657101e0024038800f09e6000c006801b002a074420980830492180c0c440178116001c28280a1000a101c43c86590cd6044c32f859d105a203400480710006045c22287f3015a03e41b18367006a0304007801701b900d632c882d080e0ce44ec4017801e001c05085bb0aee0f1423e843308fe054a002c00706f600140048071001e005c01a846b042604d43714035800e00140048071001e005c0508003022e0ffc43c8657101e00d407486e2806b0014003800900e2003c00b817904fe114c38e80e106921c92002c00900e200d423580050826151437f4035801201c40078003006a1bfc153830501a200440224035800e02841ff88790cae203c0048071001e05940bc827f03ce1d3c0708472802f001c1bd801700b100a644a832901720ee200cc00f0392043c0bc8895009a01541654017800e000c08b808b06920d3434d86810d5200e400b4009800600a400c872b012e028401a8029000600643958007047e1efc00287bb1212196441686630b9e02dc0078009020a101c0f884d704ae0f3c233843d028a0c1200cc0290006002400c831f0f7e104c3dd800709e602840aa8035080e1e5432f859d0cae1fec01887f306c6003c0ff805b00ad00d60148003006a1efc004800f0de608bc13f8742806b0024001802902ca1bca014c009000600f4025808b014200d4203802880af11d4075805680b7095c13c800c809703fc00d403580b6022c004800f007a001c0018117069a1a6c0ba80350095016e001856080b303fc235404b88d6046c1bc81a506e900f61a680cd011500d605083ff0053001c24e80a08013001c12e8003800e002401381e9007a003c00480350142001c27980030f2a13bc38f822b0e76196441680290eca049c2038221055e0cf402c828f021a039c4ec81c102ae211c21e80bf030100f6004803509de08e40674029807a049c00484f9000e00d428984a504d202842228003080e04dc27789090052195c331865f0e3e1fec2f3859d036a00c42588311078203640738273041e092402b403d8142000c01a8445000e101c0048239055a1fca01ac0350013002401e82e680870f5c1ab403d808600f4004822b00961d32016c4810c42189420f880f0c9200b42ca404b801e095c2338071024e138402582310256032a025c00f04ae123403b4043847e00f6004810680630284203800709020c2c03789ea80130cb40078009005208fc0938071006202942c7803d013a1132018c009047e08ac007802902ee00c435b86a10826095c0414031801e05dc01883550e7d00c612b808308261252014c0030142))) (q (ReplayFast.packedGroup 4 0x7640385fe802302d400880e50fda0072000c119000100660e28000802f02ac000401588b60002009c4590001003e276800080171394000400985420002003c4250001001626f8000800713ac000c0030002001c3de860d0006000400387bd09c60b7411f8004800f000427780d5000a08fc0834001800e000418b8001000a0d4c11f86ba800f001c0d08000800f005c1984005800e00140138005008e0002002c0050a2600640838008800b006400287e70006279a002c01904da004c002800b01420fcc00384f70a0a000c34687bd0042138c16e844510ea08ac0cd400b8142004c00283f3000e13dc282801904da13bc06a800b088a21d4115802c8017006400784ef01aa09b4115874d02ee095c00a801f040e05c4005827a802b003c27787e104de04ec12b846700161f8400a81d100ee056410f80c3030100160008019000a00a4277835109c2000400380230f2d00a600187bd09c60b74103822b0e9a0b4c09981250371008e13781288027006402e800109c2004a00cc005002f0d4c0004015803608c406987aa8017039423687ed00be055c0208180800b0eec00586bb001e001404f820300c5001600784ef0d3e08ac350825708ce0a64002400b80061aba004c5130006175c3de4005800a08c406580b507bd001614a80d307bd) (q (ReplayFast.packedGroup 3 0x1a8c01f876700060ae2000c005000e1ae400080110f2d001e00980018016001400086bb000e1f9a000c00f00920014007801500021f9c06a823d01aa000c20a82570019000600086bb000f000c4d04001802a000401780710876001c13680e8800f000c038826d0011000600a843b047a01c41368001000603a43794001800e07240008205028e286409688950049005642b8003031d004600181a2801b01c4168846700321eac151805308da004400d400980120032009c003021500464908184801b0074006400985a2095c0088467120e004c004831d0065004e14d82a3038e201c483401180260054483829b0021) (ReplayFast.packedGroup 0 0x40028003018e02a400b40018002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2456813 : (runProg 6 (evenMask 217) (s2456813,get4 s2456813 0) p2456813).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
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
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2612 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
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
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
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
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h28 h30 h44 h58 h64 h75 h91 h107 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u76 := (R u107 (R u91 (R u75 Z529 75) 91) 107)
  have u73 := (R u107 (R u91 (R u75 Z535 75) 91) 107)
  have u79 := (R u107 (R u91 (R u75 Z538 75) 91) 107)
  have u27 := (R u91 Z1341 91)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s2456813 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u91 Z1422 91),Z2659,Z3666⟩,⟨(R u71 Z370 71),(R Z1656 u94 94),Z2811,(R Z3895 u76 76)⟩,⟨Z877,(R u37 (R u7 Z1962 7) 37),(R u122 Z3093 122),Z3998⟩,⟨(R Z1126 u94 94),Z2369,Z3335,Z4097⟩⟩,⟨⟨(R u65 Z69 65),(R (R (R Z1498 u89 89) u94 94) u125 125),Z2683,Z3775⟩,⟨(R (R Z487 u73 73) u76 76),Z1750,Z2857,(R Z3944 u76 76)⟩,⟨Z917,Z2051,(R Z3232 u64 64),Z4020⟩,⟨(R u71 Z1172 71),Z2435,Z3439,Z4118⟩⟩,⟨⟨(R (R Z188 u67 67) u76 76),(R u30 Z1520 30),Z2755,Z3820⟩,⟨Z682,(R Z1865 u108 108),Z2907,Z3961⟩,⟨(R Z995 u28 28),(R (R (R u107 (R Z2217 u105 105) 107) u108 108) u123 123),Z3294,Z4055⟩,⟨Z1212,(R Z2487 u108 108),Z3534,Z4139⟩⟩,⟨⟨Z334,Z1588,Z2792,Z3863⟩,⟨Z777,Z1905,(R u122 (R u121 Z2975 121) 122),Z3980⟩,⟨Z1067,(R (R Z2325 u105 105) u125 125),Z3311,Z4073⟩,⟨(R u57 Z1242 57),Z2627,Z3615,Z4162⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),(R u91 Z1429 91),Z2663,Z3690⟩,⟨Z443,(R u37 (R u1 Z1678 1) 37),Z2833,Z3903⟩,⟨Z882,(R u101 (R u71 Z1988 71) 101),(R u57 Z3111 57),Z4004⟩,⟨(R u7 Z1137 7),Z2375,Z3352,Z4102⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u30 Z1506 30),Z2691,Z3782⟩,⟨Z557,Z1756,(R Z2880 u64 64),(R Z3948 u76 76)⟩,⟨(R u91 Z945 91),Z2055,(R Z3236 u64 64),Z4024⟩,⟨Z1182,(R u44 Z2446 44),Z3501,Z4126⟩⟩,⟨⟨Z284,Z1553,Z2766,Z3828⟩,⟨(R Z699 u94 94),(R Z1870 u108 108),(R u57 Z2919 57),Z3966⟩,⟨Z1019,(R u44 Z2237 44),Z3298,Z4060⟩,⟨Z1219,(R u57 Z2499 57),Z3566,Z4150⟩⟩,⟨⟨(R u7 Z343 7),(R u91 Z1597 91),Z2797,Z3873⟩,⟨Z800,(R u37 Z1910 37),(R u122 (R u121 Z2979 121) 122),Z3985⟩,⟨(R u30 Z1087 30),Z2341,Z3315,Z4077⟩,⟨(R u57 Z1254 57),(R Z2645 u123 123),Z3620,Z4166⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1447,Z2667,Z3708⟩,⟨Z454,Z1724,Z2839,Z3927⟩,⟨Z895,Z2011,(R u57 Z3118 57),Z4011⟩,⟨(R u7 Z1149 7),Z2385,Z3384,Z4108⟩⟩,⟨⟨Z153,(R u30 Z1511 30),Z2700,Z3789⟩,⟨Z611,Z1763,(R Z2885 u64 64),(R Z3953 u76 76)⟩,⟨(R u91 Z958 91),(R u57 Z2074 57),(R (R Z3258 u123 123) u125 125),Z4029⟩,⟨Z1197,Z2465,Z3509,Z4130⟩⟩,⟨⟨Z290,Z1568,Z2771,Z3833⟩,⟨(R Z704 u94 94),(R u37 Z1880 37),(R u57 Z2924 57),Z3971⟩,⟨Z1023,(R u44 Z2241 44),Z3303,Z4064⟩,⟨Z1223,(R Z2565 u58 58),Z3589,Z4154⟩⟩,⟨⟨(R u71 Z362 71),(R u30 Z1609 30),Z2801,Z3877⟩,⟨(R u65 Z849 65),(R u101 Z1933 101),(R u122 Z2998 122),Z3989⟩,⟨Z1103,Z2356,Z3319,Z4086⟩,⟨(R (R Z1312 u28 28) u58 58),Z2649,Z3639,(R (R Z1312 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z1494 u89 89) u94 94),Z2679,Z3752⟩,⟨Z460,Z1732,Z2850,(R Z3939 u76 76)⟩,⟨Z903,Z2031,(R u122 Z3195 122),Z4015⟩,⟨(R u71 Z1165 71),Z2411,Z3390,Z4112⟩⟩,⟨⟨Z163,(R u30 Z1516 30),(R u101 Z2742 101),Z3805⟩,⟨(R (R (R Z651 u69 69) u73 73) u79 79),(R Z1814 u67 67),Z2891,(R Z3957 u76 76)⟩,⟨Z971,(R u44 Z2128 44),(R (R Z3263 u123 123) u125 125),Z4033⟩,⟨Z1202,(R Z2483 u108 108),Z3519,Z4135⟩⟩,⟨⟨(R u7 Z316 7),Z1581,Z2783,Z3859⟩,⟨Z758,(R u101 Z1892 101),(R u57 Z2928 57),Z3976⟩,⟨Z1054,(R u37 Z2278 37),Z3307,Z4068⟩,⟨Z1227,Z2615,Z3604,Z4158⟩⟩,⟨⟨(R u71 Z366 71),Z1642,Z2806,Z3882⟩,⟨Z868,(R u101 Z1938 101),Z3052,Z3994⟩,⟨Z1112,Z2365,Z3325,Z4092⟩,⟨(R u91 (R u75 Z1375 75) 91),Z2654,Z3651,(R u91 (R u75 Z1375 75) 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u91 Z1424 91),Z2660,Z3668⟩,⟨Z386,(R Z1658 u94 94),Z2815,Z3897⟩,⟨Z878,(R u37 (R u7 Z1971 7) 37),(R (R Z3103 u108 108) u123 123),Z3999⟩,⟨(R Z1127 u94 94),Z2370,Z3337,Z4098⟩⟩,⟨⟨(R u65 Z70 65),(R u30 Z1501 30),Z2687,Z3776⟩,⟨(R (R Z488 u73 73) u76 76),Z1751,Z2858,(R Z3945 u76 76)⟩,⟨Z924,Z2052,(R Z3233 u64 64),Z4021⟩,⟨(R u71 Z1174 71),(R u44 Z2436 44),Z3443,Z4120⟩⟩,⟨⟨(R (R Z189 u67 67) u76 76),(R u30 Z1521 30),Z2758,Z3823⟩,⟨Z683,(R Z1866 u108 108),Z2909,Z3962⟩,⟨(R Z996 u28 28),(R u44 Z2234 44),Z3295,Z4056⟩,⟨Z1213,(R u57 Z2490 57),Z3545,Z4147⟩⟩,⟨⟨(R u7 Z339 7),(R u91 Z1590 91),Z2793,Z3864⟩,⟨Z780,(R u37 Z1906 37),(R u122 (R u121 Z2976 121) 122),Z3981⟩,⟨(R Z1072 u69 69),Z2329,Z3312,Z4074⟩,⟨(R u57 Z1244 57),(R (R Z2641 u113 113) u123 123),Z3616,Z4163⟩⟩⟩,⟨⟨⟨Z35,Z1431,Z2664,Z3691⟩,⟨Z444,(R u101 (R u65 Z1692 65) 101),Z2834,Z3909⟩,⟨Z884,(R u101 (R u71 Z1997 71) 101),(R u57 Z3112 57),Z4005⟩,⟨(R u7 Z1139 7),Z2376,Z3359,Z4103⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u30 Z1507 30),Z2692,Z3783⟩,⟨(R u44 Z564 44),Z1758,(R Z2881 u64 64),(R Z3949 u76 76)⟩,⟨Z947,Z2056,Z3237,Z4025⟩,⟨Z1189,Z2450,Z3505,Z4127⟩⟩,⟨⟨Z285,Z1557,Z2767,Z3829⟩,⟨(R Z701 u94 94),(R u37 Z1873 37),(R u57 Z2920 57),Z3967⟩,⟨Z1020,(R u44 Z2238 44),Z3299,Z4061⟩,⟨Z1220,Z2541,Z3568,Z4151⟩⟩,⟨⟨(R u7 Z344 7),(R Z1603 u79 79),Z2798,Z3874⟩,⟨Z804,(R u37 Z1911 37),(R u122 (R u121 Z2980 121) 122),Z3986⟩,⟨(R u30 Z1091 30),Z2346,Z3316,Z4078⟩,⟨Z1288,(R (R Z2646 u113 113) u123 123),Z3632,Z4167⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u30 Z1449 30),Z2676,Z3710⟩,⟨Z455,Z1726,Z2841,Z3931⟩,⟨Z897,Z2025,Z3158,Z4012⟩,⟨(R u71 Z1158 71),Z2392,Z3385,Z4109⟩⟩,⟨⟨Z155,(R u30 Z1512 30),Z2722,Z3792⟩,⟨(R Z623 u5 5),Z1765,Z2886,(R Z3954 u76 76)⟩,⟨(R u91 Z961 91),Z2117,(R (R Z3259 u123 123) u125 125),Z4030⟩,⟨Z1198,Z2469,Z3510,Z4131⟩⟩,⟨⟨Z293,Z1569,Z2778,Z3835⟩,⟨(R u7 Z713 7),(R u37 (R Z1888 u5 5) 37),(R u57 Z2925 57),Z3973⟩,⟨(R Z1044 u5 5),(R u44 Z2242 44),Z3304,Z4065⟩,⟨Z1224,(R Z2567 u58 58),Z3599,Z4155⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z1631 u28 28) u64 64),Z2802,Z3879⟩,⟨(R (R Z859 u89 89) u113 113),(R u101 Z1934 101),(R u57 Z3000 57),Z3990⟩,⟨Z1106,Z2358,Z3321,Z4089⟩,⟨(R (R Z1335 u89 89) u94 94),Z2651,Z3644,(R (R Z1335 u89 89) u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z1495 u89 89) u94 94) u125 125),Z2680,Z3756⟩,⟨Z483,Z1734,Z2853,(R Z3940 u76 76)⟩,⟨Z904,Z2033,(R u122 Z3201 122),Z4016⟩,⟨(R u71 Z1167 71),(R u107 Z2414 107),Z3397,Z4113⟩⟩,⟨⟨Z179,(R u30 Z1517 30),(R (R Z2748 u113 113) u125 125),Z3810⟩,⟨Z652,Z1818,Z2894,(R Z3958 u76 76)⟩,⟨(R Z992 u28 28),(R Z2142 u58 58),Z3291,Z4050⟩,⟨Z1203,(R Z2484 u108 108),Z3522,Z4136⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1583,Z2786,Z3860⟩,⟨Z764,(R u101 Z1898 101),(R (R u57 Z2929 57) u58 58),Z3977⟩,⟨Z1056,(R u101 Z2304 101),Z3308,Z4069⟩,⟨Z1228,Z2616,Z3610,Z4159⟩⟩,⟨⟨(R u71 Z367 71),(R Z1653 u94 94),Z2807,Z3883⟩,⟨Z873,(R u101 Z1939 101),(R (R (R Z3074 u28 28) u58 58) u64 64),Z3995⟩,⟨Z1115,Z2366,Z3327,Z4094⟩,⟨(R u91 (R u75 Z1384 75) 91),Z2655,Z3661,(R u91 (R u75 Z1384 75) 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u91 Z1425 91),Z2661,Z3670⟩,⟨(R Z410 u11 11),(R u37 (R u1 Z1666 1) 37),Z2817,Z3899⟩,⟨Z879,(R u37 (R u7 Z1973 7) 37),(R u57 Z3106 57),Z4001⟩,⟨(R Z1128 u94 94),Z2371,Z3339,Z4099⟩⟩,⟨⟨(R u65 Z71 65),(R u30 Z1504 30),Z2689,Z3778⟩,⟨(R (R Z489 u73 73) u76 76),Z1753,Z2859,(R Z3946 u76 76)⟩,⟨(R Z938 u27 27),Z2053,(R Z3234 u64 64),Z4022⟩,⟨(R u71 Z1175 71),(R u44 Z2440 44),Z3469,Z4124⟩⟩,⟨⟨Z247,(R u30 Z1524 30),Z2764,Z3826⟩,⟨Z685,(R Z1868 u108 108),Z2910,Z3964⟩,⟨Z1017,(R u44 Z2235 44),Z3296,Z4058⟩,⟨Z1215,(R u57 Z2493 57),Z3563,Z4148⟩⟩,⟨⟨(R u7 Z340 7),(R u91 Z1592 91),Z2794,Z3866⟩,⟨Z798,(R u37 Z1907 37),(R u122 (R u121 Z2977 121) 122),Z3983⟩,⟨(R Z1075 u69 69),Z2332,Z3313,Z4075⟩,⟨(R u57 Z1245 57),(R (R Z2642 u113 113) u123 123),Z3617,Z4164⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1438,Z2665,Z3694⟩,⟨Z450,(R u101 (R u65 Z1698 65) 101),Z2836,Z3921⟩,⟨Z891,(R u101 (R u71 Z1999 71) 101),(R u57 Z3116 57),Z4008⟩,⟨(R u7 Z1146 7),Z2380,Z3380,Z4105⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u30 Z1509 30),Z2693,Z3784⟩,⟨(R (R Z567 u11 11) u28 28),Z1761,Z2882,(R Z3950 u76 76)⟩,⟨(R u91 Z948 91),Z2057,Z3246,Z4027⟩,⟨Z1191,(R u44 Z2453 44),Z3506,Z4128⟩⟩,⟨⟨Z287,Z1562,Z2768,Z3830⟩,⟨(R Z702 u94 94),(R u37 Z1875 37),(R u57 Z2922 57),Z3968⟩,⟨Z1021,(R u44 Z2239 44),Z3300,Z4062⟩,⟨Z1221,(R Z2562 u58 58),Z3569,Z4152⟩⟩,⟨⟨Z360,Z1606,Z2799,Z3875⟩,⟨Z811,(R u37 Z1913 37),(R u122 (R u121 Z2981 121) 122),Z3987⟩,⟨(R u30 Z1094 30),Z2348,Z3317,Z4080⟩,⟨(R u30 Z1293 30),Z2647,Z3633,(R u30 Z1293 30)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1473,Z2677,Z3713⟩,⟨Z456,Z1728,Z2843,Z3933⟩,⟨Z901,Z2028,(R u30 Z3168 30),Z4013⟩,⟨(R u71 Z1161 71),(R Z2404 u43 43),Z3386,Z4110⟩⟩,⟨⟨Z158,(R u30 Z1513 30),(R u101 Z2729 101),Z3801⟩,⟨Z635,(R Z1787 u43 43),Z2887,(R Z3955 u76 76)⟩,⟨(R Z966 u67 67),(R u44 Z2118 44),(R (R Z3260 u123 123) u125 125),Z4031⟩,⟨Z1200,Z2476,Z3512,Z4133⟩⟩,⟨⟨(R u7 Z306 7),(R Z1574 u27 27),Z2780,Z3854⟩,⟨(R u7 Z714 7),(R u101 Z1890 101),(R u57 Z2926 57),Z3974⟩,⟨(R Z1046 u5 5),(R u44 Z2243 44),Z3305,Z4066⟩,⟨Z1225,Z2594,Z3602,Z4156⟩⟩,⟨⟨(R u71 Z364 71),Z1639,Z2804,Z3880⟩,⟨Z864,(R u101 Z1936 101),(R u57 Z3001 57),Z3992⟩,⟨Z1108,Z2359,Z3322,Z4090⟩,⟨(R u91 Z1372 91),Z2652,Z3645,(R u91 Z1372 91)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z1496 u89 89) u94 94) u125 125),Z2681,Z3757⟩,⟨Z484,Z1735,Z2855,(R Z3941 u76 76)⟩,⟨Z907,Z2048,(R (R Z3208 u94 94) u125 125),Z4018⟩,⟨(R u71 Z1169 71),(R u107 Z2420 107),Z3410,Z4114⟩⟩,⟨⟨Z180,(R u30 Z1518 30),Z2753,Z3811⟩,⟨Z679,Z1831,Z2896,(R Z3959 u76 76)⟩,⟨Z993,(R (R Z2165 u105 105) u108 108),Z3292,Z4052⟩,⟨Z1209,Z2485,Z3524,Z4137⟩⟩,⟨⟨(R u71 Z321 71),(R u91 Z1584 91),Z2788,Z3861⟩,⟨Z775,(R u101 Z1901 101),(R u122 (R u121 Z2973 121) 122),Z3978⟩,⟨Z1058,(R u101 Z2311 101),Z3309,Z4070⟩,⟨Z1231,Z2618,Z3613,Z4160⟩⟩,⟨⟨(R u71 Z368 71),(R Z1654 u94 94),Z2808,Z3884⟩,⟨Z875,(R u101 Z1940 101),(R u122 Z3089 122),Z3996⟩,⟨(R Z1123 u94 94),Z2367,Z3328,Z4095⟩,⟨(R (R u91 (R Z1389 u89 89) 91) u123 123),Z2656,Z3663,(R (R u91 (R Z1389 u89 89) 91) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u91 Z1427 91),Z2662,Z3689⟩,⟨Z440,(R u37 (R u1 Z1672 1) 37),Z2829,Z3901⟩,⟨Z880,(R u37 (R u7 Z1974 7) 37),(R u57 Z3110 57),Z4002⟩,⟨(R u7 Z1135 7),Z2373,Z3341,Z4100⟩⟩,⟨⟨Z87,(R u30 Z1505 30),Z2690,Z3780⟩,⟨(R (R Z490 u73 73) u76 76),Z1754,Z2863,(R Z3947 u76 76)⟩,⟨(R Z943 u27 27),Z2054,(R Z3235 u64 64),Z4023⟩,⟨Z1177,Z2444,Z3500,Z4125⟩⟩,⟨⟨(R Z269 u5 5),(R u30 Z1525 30),Z2765,Z3827⟩,⟨Z687,(R Z1869 u108 108),Z2911,Z3965⟩,⟨Z1018,(R u44 Z2236 44),Z3297,Z4059⟩,⟨Z1217,(R u57 Z2497 57),Z3564,Z4149⟩⟩,⟨⟨(R u7 Z341 7),Z1594,Z2795,Z3868⟩,⟨Z799,(R u37 Z1908 37),(R u122 (R u121 Z2978 121) 122),Z3984⟩,⟨Z1076,Z2335,Z3314,Z4076⟩,⟨(R u57 Z1253 57),(R (R Z2644 u113 113) u123 123),Z3619,Z4165⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1446 u76 76),Z2666,Z3696⟩,⟨Z452,Z1712,Z2837,Z3925⟩,⟨Z892,(R u101 (R u71 Z2000 71) 101),(R u57 Z3117 57),Z4010⟩,⟨(R u7 Z1148 7),Z2382,Z3382,Z4107⟩⟩,⟨⟨Z141,(R u30 Z1510 30),Z2699,Z3787⟩,⟨Z599,Z1762,(R Z2884 u64 64),(R Z3951 u76 76)⟩,⟨(R u91 Z952 91),(R u57 Z2070 57),Z3257,Z4028⟩,⟨Z1195,Z2464,Z3508,Z4129⟩⟩,⟨⟨Z289,Z1563,Z2770,Z3832⟩,⟨(R Z703 u94 94),(R u37 Z1879 37),(R u57 Z2923 57),Z3970⟩,⟨Z1022,(R u44 Z2240 44),Z3302,Z4063⟩,⟨Z1222,(R Z2563 u58 58),Z3570,Z4153⟩⟩,⟨⟨(R u71 Z361 71),(R u30 Z1608 30),Z2800,Z3876⟩,⟨(R u65 Z840 65),(R u101 Z1932 101),(R u122 (R u121 Z2982 121) 122),Z3988⟩,⟨Z1099,Z2351,Z3318,Z4085⟩,⟨(R u30 Z1305 30),Z2648,Z3635,(R u30 Z1305 30)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1487,Z2678,Z3746⟩,⟨Z459,Z1729,Z2845,Z3935⟩,⟨Z902,Z2030,(R (R Z3179 u58 58) u64 64),Z4014⟩,⟨(R u71 Z1163 71),(R u107 Z2409 107),Z3388,Z4111⟩⟩,⟨⟨Z161,(R u30 Z1515 30),(R u101 Z2736 101),Z3803⟩,⟨(R (R (R Z647 u69 69) u73 73) u79 79),(R u107 Z1799 107),Z2889,(R Z3956 u76 76)⟩,⟨Z970,Z2126,(R Z3262 u123 123),Z4032⟩,⟨Z1201,(R Z2482 u108 108),Z3515,Z4134⟩⟩,⟨⟨(R u7 Z315 7),(R u91 Z1580 91),Z2781,Z3858⟩,⟨(R u7 Z725 7),(R u101 Z1891 101),(R u57 Z2927 57),Z3975⟩,⟨Z1051,Z2276,Z3306,Z4067⟩,⟨Z1226,Z2612,Z3603,Z4157⟩⟩,⟨⟨(R u71 Z365 71),Z1641,Z2805,Z3881⟩,⟨Z866,(R u101 Z1937 101),(R u57 Z3010 57),Z3993⟩,⟨Z1109,Z2362,Z3324,Z4091⟩,⟨(R u91 (R u75 Z1373 75) 91),Z2653,Z3649,(R u91 (R u75 Z1373 75) 91)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z1497 u94 94) u125 125),Z2682,Z3763⟩,⟨Z485,Z1749,Z2856,(R Z3942 u76 76)⟩,⟨Z914,Z2050,Z3211,Z4019⟩,⟨(R u71 Z1171 71),(R Z2432 u79 79),Z3437,Z4115⟩⟩,⟨⟨Z186,(R u30 Z1519 30),Z2754,Z3816⟩,⟨Z680,(R u44 Z1833 44),Z2906,Z3960⟩,⟨(R Z994 u28 28),(R u107 (R u75 Z2214 75) 107),Z3293,Z4053⟩,⟨Z1210,(R Z2486 u108 108),Z3525,Z4138⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),(R u91 Z1586 91),Z2791,Z3862⟩,⟨Z776,(R u101 (R Z1904 u69 69) 101),(R u122 (R u121 Z2974 121) 122),Z3979⟩,⟨Z1064,(R u101 Z2317 101),Z3310,Z4072⟩,⟨Z1233,Z2626,Z3614,Z4161⟩⟩,⟨⟨(R u71 Z369 71),(R Z1655 u94 94),Z2810,Z3886⟩,⟨Z876,Z1957,(R u122 Z3091 122),Z3997⟩,⟨(R Z1124 u94 94),Z2368,Z3333,Z4096⟩,⟨(R u91 Z1421 91),Z2658,Z3665,(R u91 Z1421 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2456813 ok2456813)
