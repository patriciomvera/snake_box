import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2460265 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 1396149973103722518) (lf 61029808136231) (lf 3227993)) (node (lf 14026940553) (lf 55531042021381) (lf 69826572574827) (lf 12885426183)) (node (lf 4228128799) (lf 62127843385361) (lf 2072701) (lf 138549740404776)) (node (lf 1384489) (lf 53332555817045) (lf 3408153) (lf 16644636744))) (node (node (lf 13221568645) (lf 16980074653) (lf 62129453998121) (lf 3408231)) (node (lf 117108525703317) (lf 44535120453641) (lf 62129856946225) (lf 17046757502)) (node (lf 35736342732817) (lf 1744981) (lf 14093889002892771967038) (lf 105565599039546)) (node (lf 15906218155) (lf 123709890928797) (lf 3522857) (lf 16913129596))) (node (node (lf 22541666230281) (lf 69823350956063) (lf 136905372803241) (lf 3424627)) (node (lf 18143619768341) (lf 876623) (lf 8892402629997261095088) (lf 16644243480)) (node (lf 1335331) (lf 1540282755513466950) (lf 141304358969585) (lf 109964048269376)) (node (lf 1450033) (lf 106390194929471084095537232) (lf 3408193) (lf 126459138850916))) (node (node (lf 1302673) (lf 17248559281) (lf 68726792429645) (lf 3383707)) (node (lf 972861642219094152) (lf 15906480325) (lf 8389566549) (lf 138548935098396)) (node (lf 15369314469) (lf 123709622493385) (lf 3285391) (lf 15435874371)) (node (lf 7084346957107568115856) (lf 7181492323) (lf 3293515) (lf 7084346957107568115856)))) (node (node (node (lf 1597573) (lf 3825541145) (lf 13208364209916567142438) (lf 3408225)) (node (lf 1543675923) (lf 125908377247941) (lf 69826438324327) (lf 1695751)) (node (lf 10805829783) (lf 132505178579089) (lf 14020102025499227553884) (lf 1409091)) (node (lf 89464347826477860678582308) (lf 53332555767885) (lf 3522841) (lf 14228774996))) (node (node (lf 73735) (lf 1417373) (lf 136905372803303) (lf 3539303)) (node (lf 14295408773) (lf 99135754527527676485877768) (lf 70926084186161) (lf 102264782405656)) (node (lf 53328528744465) (lf 102762974708232082422267924) (lf 70927023841377) (lf 12482895930)) (node (lf 3288719403) (lf 69825498701915) (lf 3326257) (lf 125358553464916))) (node (node (lf 92919001325701) (lf 1144019871287689390) (lf 7449976939) (lf 3252619)) (node (lf 48930482233367) (lf 1925325) (lf 1007733) (lf 11544002588)) (node (lf 93469629776035) (lf 1777753) (lf 141304224751857) (lf 123158187999296)) (node (lf 62126769446953) (lf 141302345474257) (lf 3522881) (lf 139653278580836))) (node (node (lf 1695919) (lf 680003) (lf 139104127639725) (lf 3506559)) (node (lf 32437539397651) (lf 647239) (lf 2089191) (lf 105564391079976)) (node (lf 8412490009117514285188) (lf 119311307448473) (lf 3449251) (lf 2031811)) (node (lf 417811) (lf 107598678076773038304280612) (lf 3375445) (lf 417811)))) (node (node (node (lf 1597587) (lf 11585104751532957909018) (lf 57731273498697) (lf 3539297)) (node (lf 46731190542357) (lf 8412670172895966150788) (lf 110621361578709332567638062) (lf 15301640199)) (node (lf 1318945) (lf 132506252353681) (lf 17249050845) (lf 14228488276)) (node (lf 1044931881915957412) (lf 68725987057693) (lf 3522845) (lf 15302516836))) (node (node (lf 1122439) (lf 1564735) (lf 128108608430249) (lf 3309935)) (node (lf 1677910035) (lf 119311039013001) (lf 111225898279995991998988336) (lf 109961363914776)) (node (lf 123705863954589) (lf 121510330671253) (lf 70927023611969) (lf 125356808634426)) (node (lf 7449468971) (lf 8523604059) (lf 3473719) (lf 138552693194836))) (node (node (lf 110512261243017) (lf 70922862583857) (lf 7181459499) (lf 3375485)) (node (lf 84626873552489231146975240) (lf 1679437) (lf 1007715) (lf 10469629980)) (node (lf 1315073083908046852) (lf 6510288969) (lf 141303956250849) (lf 16644571200)) (node (lf 132503030849709) (lf 9445746397716005191888) (lf 3408201) (lf 139653412798566))) (node (node (lf 3288473609) (lf 1613893) (lf 139104396091565) (lf 10201653272)) (node (lf 1286173) (lf 1695943) (lf 140754200363224) (lf 11274936360)) (node (lf 6912548903) (lf 136904298930329) (lf 3383707) (lf 17047249022)) (node (lf 3825623079) (lf 107598678076773038304034852) (lf 3490133) (lf 3825623079)))) (node (node (node (lf 2483200005) (lf 1532077) (lf 57731273269289) (lf 3457381)) (node (lf 10268876947) (lf 927851487757353094) (lf 9372022478413690945710) (lf 2031623)) (node (lf 53328528793625) (lf 696403) (lf 70927023726655) (lf 16107536496)) (node (lf 1400875) (lf 105180088500219139439820828) (lf 3375401) (lf 16107823216))) (node (node (lf 1122313) (lf 4362592303) (lf 136904835899593) (lf 3457393)) (node (lf 253975) (lf 8560262142083443769480) (lf 141303419347153) (lf 123155503644696)) (node (lf 123708011454617) (lf 990910679573102740) (lf 14167680482237615964224) (lf 138550948364346)) (node (lf 16040468655) (lf 1144036915530023070) (lf 3391803) (lf 131956428636256))) (node (node (lf 647185) (lf 11806492703664705568800) (lf 68727060930667) (lf 3473789)) (node (lf 84628054252200188107194376) (lf 7315628109) (lf 811059) (lf 125354795368476)) (node (lf 15369281699) (lf 53332287332377) (lf 9482770506746634698944) (lf 1695811)) (node (lf 132504104607917) (lf 9445746396616225063072) (lf 3539273) (lf 16913465468))) (node (node (lf 5436219409) (lf 46734143692805) (lf 139104127393965) (lf 1409031)) (node (lf 10537361557) (lf 53331750395977) (lf 8389615675) (lf 125355600674856)) (node (lf 96218610196643) (lf 6376104027) (lf 3260687) (lf 123158724870216)) (node (lf 3825524759) (lf 127558718357668) (lf 3424599) (lf 3825524759))))) (node (node (node (node (lf 1106053) (lf 1396149972701069334) (lf 13208364209916567371846) (lf 3277149)) (node (lf 14027071633) (lf 117111747322053) (lf 69826572574823) (lf 12886007872)) (node (lf 6375612447) (lf 62128917192721) (lf 114852675792889672658419804) (lf 139649252048936)) (node (lf 26940786663461) (lf 68725987057755) (lf 3424537) (lf 138551887888456))) (node (node (lf 11074183301) (lf 1581229) (lf 132506789404901) (lf 3424615)) (node (lf 10268876933) (lf 44535120437257) (lf 62129856913457) (lf 85772107743256)) (node (lf 53328528777233) (lf 102762974726248130400632900) (lf 1153061708313116862) (lf 12482797626)) (node (lf 11879686309) (lf 139103053717661) (lf 3244331) (lf 17046683727))) (node (node (lf 40133852274697) (lf 8523341883) (lf 132506789159081) (lf 3473779)) (node (lf 31337759301653) (lf 876635) (lf 9445818464107209818288) (lf 138548666662936)) (node (lf 2885984291) (lf 1540282755513466902) (lf 141304358969569) (lf 12885549120)) (node (lf 35737416622121) (lf 106390194929471084095537184) (lf 3440961) (lf 131956697071716))) (node (node (lf 1433745) (lf 1153027620231053472) (lf 13429734148749317144652) (lf 3408255)) (node (lf 972865490711134344) (lf 15906611405) (lf 7852564565) (lf 139648446742556)) (node (lf 125905424130181) (lf 136904298930389) (lf 3293443) (lf 16107044931)) (node (lf 8855301943827497320592) (lf 6913024035) (lf 3342667) (lf 8855301943827497320592)))) (node (node (node (lf 1204359) (lf 35737953443865) (lf 1071984270166769830) (lf 3440993)) (node (lf 1220629) (lf 125908377182341) (lf 69826438324271) (lf 1695879)) (node (lf 14966595743) (lf 132506252353737) (lf 14020088513050675347548) (lf 1597612)) (node (lf 89464347826474012186542088) (lf 68725987057749) (lf 3244315) (lf 15033172047))) (node (node (lf 188423) (lf 2072749) (lf 132506789404873) (lf 3309933)) (node (lf 7822122132367603810436) (lf 99135754527527676485861384) (lf 62129722499121) (lf 105563317338136)) (node (lf 53330676293657) (lf 102762974726246480931749908) (lf 70927023841345) (lf 13893058618)) (node (lf 3288719399) (lf 8523620447) (lf 3359031) (lf 126458065109076))) (node (node (lf 110511187370117) (lf 1144019871287689374) (lf 7315742763) (lf 3449251)) (node (lf 31337759301641) (lf 1794255) (lf 958563) (lf 102265050841116)) (node (lf 1351717) (lf 6510288981) (lf 141304224751841) (lf 125357211287616)) (node (lf 62126769446929) (lf 141302345474209) (lf 3547567) (lf 131956831289446))) (node (node (lf 927837191354318982) (lf 811075) (lf 139104396091621) (lf 3539327)) (node (lf 50031738724379) (lf 778319) (lf 17249018089) (lf 11274838056)) (node (lf 1368103) (lf 136903762026649) (lf 3482023) (lf 16912449603)) (node (lf 3959840803) (lf 107598382910851810972958756) (lf 3391829) (lf 3959840803)))) (node (node (node (lf 1597603) (lf 11585104751532957843482) (lf 57731273498665) (lf 3375461)) (node (lf 46730922074117) (lf 1630279) (lf 132507192090855) (lf 15435874311)) (node (lf 18144022470681) (lf 8265082710607389065360) (lf 140754468831452) (lf 15033794656)) (node (lf 1044928033423917192) (lf 68725718556749) (lf 3178785) (lf 15435874383))) (node (node (lf 1237127) (lf 4362592315) (lf 136905372803301) (lf 3342703)) (node (lf 2080579607) (lf 8560262142083443769540) (lf 111225898279995991730552880) (lf 10201194520)) (node (lf 123705863954585) (lf 120960776315076) (lf 70926889525345) (lf 126456320278586)) (node (lf 7449468967) (lf 6376087583) (lf 3506487) (lf 139652204838996))) (node (node (lf 6198790635083801870468) (lf 35737953509409) (lf 16040960235) (lf 3391869)) (node (lf 84628054252200188107210772) (lf 5436448837) (lf 1007699) (lf 13892812828)) (node (lf 11342749859) (lf 6510288921) (lf 141303956250817) (lf 138551351017536)) (node (lf 132503030849705) (lf 8302034753247350751392) (lf 3424585) (lf 16644964464))) (node (node (lf 5435957257) (lf 46734412161093) (lf 132507057627309) (lf 10469212167)) (node (lf 51129505521691) (lf 1827023) (lf 8523849851) (lf 13892911144)) (node (lf 6912532515) (lf 136903761928345) (lf 3162383) (lf 13422420040)) (node (lf 3825623063) (lf 128108474179749) (lf 3539285) (lf 3825623063)))) (node (node (node (lf 4630814725) (lf 1532061) (lf 62129454227529) (lf 3506533)) (node (lf 117108257235091) (lf 1035941177349128326) (lf 1974385) (lf 2031751)) (node (lf 53330676293663) (lf 6107603027) (lf 14093889002893577404510) (lf 2031788)) (node (lf 1342130966160039970) (lf 123709890978005) (lf 3408169) (lf 2031695))) (node (node (lf 22541666164741) (lf 4362592287) (lf 136904835899561) (lf 3482023)) (node (lf 83573018345606) (lf 8560262142083443753096) (lf 141303419347121) (lf 125354526933016)) (node (lf 7084274890716363292816) (lf 5973368855) (lf 141304359002361) (lf 139650460008506)) (node (lf 12819226791) (lf 1843297) (lf 3522875) (lf 16644833376))) (node (node (lf 647199) (lf 11806492703664705503264) (lf 68726792478821) (lf 3506557)) (node (lf 88520954912905) (lf 14027432133) (lf 679987) (lf 126454307012636)) (node (lf 11611218085) (lf 48933972287513) (lf 3195139) (lf 14227767363)) (node (lf 132503030833297) (lf 6913040483) (lf 3195211) (lf 17047683198))) (node (node (lf 10805715085) (lf 55530236715013) (lf 9298240007368015970476) (lf 1409159)) (node (lf 14832378013) (lf 62128917192781) (lf 8523833451) (lf 126455112319016)) (node (lf 127004935774371) (lf 6376087579) (lf 3293455) (lf 125357748158536)) (node (lf 1396149973103820838) (lf 129757741613220) (lf 3473751) (lf 1396149973103820838))))) (node (node (node (node (lf 1204357) (lf 4362543145) (lf 13208364209916567371814) (lf 3318163)) (node (lf 14027202705) (lf 125908377215173) (lf 62129856897071) (lf 1597575)) (node (lf 4228112407) (lf 101553901283135817486237712) (lf 14020102025499227619436) (lf 12483657786)) (node (lf 22542605918217) (lf 68725718605909) (lf 3473689) (lf 139651399532616))) (node (node (lf 13221666949) (lf 1581213) (lf 136904835916005) (lf 3457383)) (node (lf 14295441557) (lf 99135754527527676485877828) (lf 70926084202577) (lf 92369177608216)) (node (lf 53330676293661) (lf 102762089264516544363790356) (lf 2105473) (lf 13087752250)) (node (lf 15906250925) (lf 1826911) (lf 3178801) (lf 17047347326))) (node (node (lf 40134926016521) (lf 8523341871) (lf 136904835670185) (lf 3506547)) (node (lf 18143619768329) (lf 12175328519692063703106) (lf 9445818464106941382832) (lf 139648178307096)) (node (lf 6644097059) (lf 1540279456575832086) (lf 141304358969537) (lf 13893107776)) (node (lf 62126769446959) (lf 106390194929471083827036192) (lf 3473729) (lf 16644866148))) (node (node (lf 1695889) (lf 565315) (lf 132507057873069) (lf 3441023)) (node (lf 972865490711117960) (lf 8707854109071898083468) (lf 2089209) (lf 11544100904)) (node (lf 15369347237) (lf 123709622493337) (lf 3326211) (lf 16107724912)) (node (lf 483379) (lf 1876069) (lf 3178833) (lf 483379)))) (node (node (node (lf 1335431) (lf 1531963) (lf 1908841) (lf 3490145)) (node (lf 46730922074131) (lf 7822338331541218279556) (lf 69826438291503) (lf 14227767303)) (node (lf 14966579351) (lf 123709085524113) (lf 14020102025498824900700) (lf 13423181896)) (node (lf 89464347826477860678582280) (lf 53332555767837) (lf 3277083) (lf 15034081376))) (node (node (lf 319495) (lf 2072733) (lf 136904835915977) (lf 3211631)) (node (lf 1237015) (lf 128107132035269) (lf 111225898279995991999184976) (lf 10201096216)) (node (lf 87045020344130017658339344) (lf 102762974726248130400518164) (lf 70927023743073) (lf 116560715481146)) (node (lf 4228259887) (lf 6510338079) (lf 3408183) (lf 131955623329876))) (node (node (lf 110512261111941) (lf 1581121) (lf 7449960547) (lf 3187075)) (node (lf 18143619751945) (lf 1925327) (lf 958547) (lf 105563585773596)) (node (lf 55528088969251) (lf 5973385289) (lf 141304224751809) (lf 126456722931776)) (node (lf 11216124826914795094032) (lf 123709622460577) (lf 3227975) (lf 16644882534))) (node (node (lf 1187857) (lf 1614019) (lf 132507057823949) (lf 3342721)) (node (lf 10404368998033204142098) (lf 909391) (lf 17249018073) (lf 13087604776)) (node (lf 2751782947) (lf 136904298930377) (lf 3514795) (lf 16913031292)) (node (lf 1351829) (lf 107598678058756990325784612) (lf 3424597) (lf 1351829)))) (node (node (node (lf 873787397950718084) (lf 1581243) (lf 62129454243913) (lf 3391845)) (node (lf 46731190509573) (lf 6912811079) (lf 140203907735787) (lf 16107044871)) (node (lf 35736342749213) (lf 8855378520966094717072) (lf 2089087) (lf 15302230116)) (node (lf 1044931881915957384) (lf 68725718556701) (lf 3309861) (lf 15436734566))) (node (node (lf 1368199) (lf 35738356244511) (lf 132506789388489) (lf 3375473)) (node (lf 204823) (lf 7969930299079227113608) (lf 111225898279994892218925104) (lf 13892780056)) (node (lf 123705863938201) (lf 120960776315028) (lf 70926889525313) (lf 131953878499386)) (node (lf 7449600047) (lf 8523603999) (lf 3522871) (lf 125359358771296))) (node (node (lf 7379382255801213173892) (lf 11806208975238511067168) (lf 130857723322538) (lf 3416479)) (node (lf 84628054252196339615170568) (lf 6241787981) (lf 1007667) (lf 116558702215196)) (node (lf 125905424130211) (lf 5973286937) (lf 141303956119745) (lf 139650862661696)) (node (lf 106114751766697) (lf 9445746397716005191840) (lf 3457353) (lf 138554572243056))) (node (node (lf 3288604689) (lf 55530505183301) (lf 139104127590573) (lf 11274616839)) (node (lf 10478164982626875818004) (lf 1958095) (lf 8389615723) (lf 116559507521576)) (node (lf 6912598055) (lf 1008925627771322520) (lf 3211535) (lf 13893173320)) (node (lf 4228325415) (lf 129757943210180) (lf 3359063) (lf 4228325415)))) (node (node (node (lf 10000343173) (lf 2072763) (lf 62129454227497) (lf 3539301)) (node (lf 14295408787) (lf 1646665) (lf 70926084202605) (lf 16912539772)) (node (lf 35736342732825) (lf 745555) (lf 14093889002893577404478) (lf 16912842876)) (node (lf 129205167038635) (lf 123709890928845) (lf 3424553) (lf 2031823))) (node (node (lf 40133852209157) (lf 8523358271) (lf 128108474212521) (lf 3359091)) (node (lf 86871553228934) (lf 647245) (lf 9445818464107210014928) (lf 126454038577176)) (node (lf 8264866511433774596240) (lf 6376022039) (lf 141304359002353) (lf 12885450816)) (node (lf 16040452263) (lf 53332690051153) (lf 3350935) (lf 138553498501216))) (node (node (lf 647215) (lf 96718788228421268019740704) (lf 68727060930661) (lf 3539325)) (node (lf 119307280490633) (lf 15906513101) (lf 13651140117477859147826) (lf 131951865233436)) (node (lf 125905692598437) (lf 53332287234073) (lf 3227907) (lf 15033172035)) (node (lf 132504104607913) (lf 7181475939) (lf 3244363) (lf 139654889193596))) (node (node (lf 10805715081) (lf 55531042086981) (lf 1957999) (lf 12482723847)) (node (lf 1302559) (lf 62128917192777) (lf 8523833435) (lf 131952670539816)) (node (lf 127005338443943) (lf 14967087323) (lf 3326223) (lf 126457259802696)) (node (lf 1396149973103820822) (lf 1062977070777794724) (lf 3490135) (lf 1396149973103820822))))) (node (node (node (node (lf 1335429) (lf 4362543129) (lf 13208337187768711561254) (lf 3375457)) (node (lf 1204243) (lf 117111478853765) (lf 69826572574767) (lf 13422362631)) (node (lf 6375858207) (lf 132506252353741) (lf 14020102025499227619420) (lf 12886310976)) (node (lf 89462576903014139050622984) (lf 68725718605853) (lf 3490073) (lf 14227767375))) (node (node (lf 13221798021) (lf 2072769) (lf 128108608659625) (lf 3506535)) (node (lf 14295474325) (lf 99135754527523827993837576) (lf 62129856716849) (lf 11543969816)) (node (lf 35736342700049) (lf 102762974726248130400632852) (lf 70927023841393) (lf 109963645616186)) (node (lf 15906218149) (lf 6510338139) (lf 3309873) (lf 123159530176596))) (node (node (lf 40134926082057) (lf 8523341855) (lf 1925227) (lf 3539315)) (node (lf 31338296188951) (lf 1695949) (lf 9445818463007429755056) (lf 92369446043676)) (node (lf 11208532131) (lf 1540282755513368598) (lf 141304358904033) (lf 116561118134336)) (node (lf 35737416572945) (lf 106390194929469984315408416) (lf 3506497) (lf 138553766936676))) (node (node (lf 1433759) (lf 581699) (lf 130307900350637) (lf 3473791)) (node (lf 32437673631771) (lf 663631) (lf 2040039) (lf 102265856147496)) (node (lf 15369281669) (lf 136903762026697) (lf 3350935) (lf 2031683)) (node (lf 417827) (lf 107598678076773038304280644) (lf 3211601) (lf 417827)))) (node (node (node (lf 1335443) (lf 11585104751532957909034) (lf 62129454243941) (lf 3514795)) (node (lf 46731190509587) (lf 8412634141899923931268) (lf 110620845065368920025317422) (lf 15033171975)) (node (lf 8191210140627843104918) (lf 132505178546321) (lf 17249050861) (lf 1695916)) (node (lf 97318121824421) (lf 68725987057741) (lf 3326235) (lf 15301640271))) (node (node (lf 581639) (lf 1135012671697289372) (lf 136904835915945) (lf 3285391)) (node (lf 1677910035) (lf 119310502109321) (lf 111225898279995991999184944) (lf 13087473688)) (node (lf 87046200935750735069642768) (lf 119311307415701) (lf 70927023743041) (lf 123157785346106)) (node (lf 7449485359) (lf 69825498701855) (lf 3424567) (lf 16644735060))) (node (node (lf 110512261177481) (lf 35738356228145) (lf 7449960491) (lf 3219847)) (node (lf 31338296188949) (lf 1053962173398220994) (lf 958515) (lf 109961632350236)) (node (lf 55528088969221) (lf 5973385241) (lf 141304224686305) (lf 131954281152576)) (node (lf 11216124835161333678096) (lf 141302345375905) (lf 3375433) (lf 138553901154406))) (node (node (lf 2214731785) (lf 1630403) (lf 132507057823917) (lf 10200743943)) (node (lf 10404369013426501148690) (lf 1712335) (lf 16712016089) (lf 109962437656616)) (node (lf 3154452519) (lf 123709622395033) (lf 3547567) (lf 17046683715)) (node (lf 1343636) (lf 107598678076771388835266596) (lf 3473749) (lf 1343636)))) (node (node (node (lf 4630618117) (lf 16980123835) (lf 62129454243881) (lf 3424613)) (node (lf 86321931657363) (lf 98531217785703672605851654) (lf 140203907735783) (lf 16107233392)) (node (lf 35736342749209) (lf 8855446076609906966672) (lf 70927023726687) (lf 15436447846)) (node (lf 1044931881915941000) (lf 68725718491165) (lf 3227943) (lf 16107044943))) (node (node (lf 1630343) (lf 69823350956091) (lf 132506789388457) (lf 3408241)) (node (lf 188435) (lf 8560262138234951729288) (lf 132507192107217) (lf 116558433779736)) (node (lf 123705863905425) (lf 118761551593620) (lf 70926889394241) (lf 16644522042)) (node (lf 11879702695) (lf 140202833862875) (lf 3359035) (lf 126458870415456))) (node (node (lf 7379454313395251101828) (lf 11806492703664705568816) (lf 1941613) (lf 3441021)) (node (lf 84628054252200188107210760) (lf 7315529805) (lf 811091) (lf 123155772080156)) (node (lf 11611185315) (lf 53332287332425) (lf 141303419248833) (lf 13422362691)) (node (lf 132503030833321) (lf 9445746397715736690848) (lf 3490121) (lf 139654083887216))) (node (node (lf 5436088337) (lf 55531042054213) (lf 130307497500845) (lf 11275395112)) (node (lf 10478164980977407000588) (lf 1712209) (lf 8389615707) (lf 123156577386536)) (node (lf 88859811084653856798556166) (lf 1117015867454455960) (lf 3244303) (lf 116561655005256)) (node (lf 4228325399) (lf 129757943210148) (lf 3408215) (lf 4228325399)))) (node (node (node (lf 11074084997) (lf 12550774941) (lf 57731139051561) (lf 3359079)) (node (lf 10537345173) (lf 44535120453701) (lf 62129856946257) (lf 17046683655)) (node (lf 53328528777241) (lf 679955) (lf 14093889002893577273406) (lf 17047060606)) (node (lf 129205167022243) (lf 139103322218709) (lf 3457321) (lf 16912449615))) (node (node (lf 40134925950981) (lf 69823350956079) (lf 136905372803273) (lf 3391859)) (node (lf 1253401) (lf 745551) (lf 9445818464107210014896) (lf 131951596797976)) (node (lf 8265006124671624773776) (lf 6375923735) (lf 141304359002337) (lf 13087801408)) (node (lf 16040583343) (lf 53332555735073) (lf 3375425) (lf 139653010145376))) (node (node (lf 9961593105864873607174) (lf 11806492703664302850080) (lf 68727060930637) (lf 3359103)) (node (lf 972865490711134356) (lf 14832738501) (lf 8389566565) (lf 16644276252)) (node (lf 11342749829) (lf 12691792317210304249880) (lf 3252619) (lf 15301640259)) (node (lf 132503030800529) (lf 6778806307) (lf 3260747) (lf 132503030800529))) (node (node (lf 11879456905) (lf 46734412128261) (lf 62129856929895) (lf 12483354682)) (node (lf 2214846491) (lf 53331750363153) (lf 8523833403) (lf 16644374568)) (node (lf 1035923583015338118) (lf 1810525) (lf 3375385) (lf 131954818023496)) (node (lf 1396146674166186006) (lf 1892455) (lf 3539287) (lf 1396146674166186006))))))
set_option maxRecDepth 524288 in
private def p2460265 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x202e1ed84048cc30574398462d863216ee05a83428af315e402f455b8ab600022dbc5cb0b75162e33085b68abb198440541d183b60744035424b81da00042ae858a8493092c03382488bb70b1424785db0c9e18b249bc8e10a0d0ff623783fc926b0ed41d888448b27164c02f429f87820a7c1a0412d80be04b42c9c5730c9a164a499c47d097d24c617982ef07ad18be27985068af318bc2bc492f88ae140a496c72f07561cea495c47309852496279851e92432484492492986320c9a493c16b0321248e1498922924b131426382e308a60b3a491c27105652486136826f0565219617a82ef098917c62f888650a19247e28384d30645247618c834491670134459491b83be013c0ca4919863a0e9c1a0491789e614a428f42bb86e6111402882ba922b17d42e74913816a047c1a185f9878615a62b485f881b701f400e80db00a5244603e801d01b60152487c84701ad24363fb86509217110442e490989f2241e1c885068bc7178c1624895899e2252482c8df0fe60962481c0d70fde097a2cdc3db082622ec2cd83e89203029c19a42ff85fe0aa247fc8f31132141a47ec4df09aa1364285861907d123ee18c834d04ee0ca443383e691f30dcc22288f780a20ada47ac3e107c61f9a479c4e107160c9a478c2070466079412a88ef8fe6237a476c43f11d70db427848e989a60c9a057c0b3015e1fb2473c8cf0f912396114871e90b709dc42d48e389c2142c470c899064d237e05a81fc91bb0a5420345a58b4a017a437c3e70c3321bc30c48db84461c7a46cc4df0b13117428245838c96160a2b7c56f0b1115d62ba805e91af0a5446ac3db08051f8e11882628ae315c405a87e28b3f170c2d788c28ad715ac2cf48d382ae1c7a468c15b0e3d1676325859c919f059438f45dd8bba0b12466c11d04b1232e2cf863b0b092056115871e8bd720542f5459b8c2a166a42dc3db07cd18f61ed83190652216c31e85e8877b0a9419183bd068118f6330863c91930d6409580d28c070e3430148c787da135c194460386ae180a458c27710bd180e13b83248bbf0d6c02380d88ac3180c16285610bbd161e30785868fdf1fbc2c1480d9162058c0c983f707f20b84010828c826704cc40648c588420bf415448c382e207ea440c4f90a4e090c4408504918313e411985050ffa095a45fc4e109e60eac1c5851f117b213428348bb882605c40c4481789aa205a45cc23d0a5e095a45bc537025620ec2824339873e0d8c19c45f58cc217d245ac43b1167058c0c948b182c60a2c1fc48af847a095a408c8110b6d22b63f886509157074c03548a989060eac29048a783fa07ec05b817502e61fb2452c4f30a090cb611e8483082e0cb2037c07100de0972451c3190685228615380730549227e27f820e913b135428f489b837a06e40ca48998cae17b632585ec827f042409f4897848607f244ac4d50a0d224e18583d691230c6c1c2832a911f120c256488d82c21aea445c5db058922263a5846b0e9d221e1218754874702841d18334910b0eac28f4883888a21f2435c86b0e91220628f884d905619420a3c195028e065a30fc84d0c3d21fe0ae819690fb0dcc278487b806e0f3a23ac16508ea0fda43cc46b07ed21de0ad81d7032d21d617082df0a2521ce1b888588ff31fe420348718ff20fb21e7c4e7053504fe1e7813e90df18ec32c486d850a0fe2435c8590ea5038e09c837101c521a6136826f056d219e30c863b0bdd2196307865a90c70bbc17882b88b2315bc2c846378c6e185632a861485230ae415b82db052115a62b4860a90c30cc41ec485f86320ca241bc8370bd5026e1b4809b01c121762a484f090b70c6427184dc90b3152c27848578a9a13c242ac28507e9185e32586168e4b1c9433f801490a710f40b08192902f205c12b484b887613c22d5c5ab0eee138442548518cbe096a427c51b107f20ac30348338fe216622d5c83f014a029c35886cf09ca1e1405a88330e8204742d5484d8cc218d22d5c4cf047a081c0fe85ab0ae216fc12c852b10971fd43c1484981a6211e2d586610afd11fe242847f108b017c16285750c9e176a421c36307430e8419a484186c620f241fc1ef0e1a08ac0b2878309be1dea41ec39f066920ee3fe825e8c1b183c30648398786194e32988378caa182241ac7fb0c6d20ce111870c906320ac31a48178a3a197e40b865e8c47192c31145b58ade16d2417c43b07ed20b61c68125078520ae330865e9043133c26488209053188c3258664904f15c42fa8342904b0eac1e14823823a097a410c207047a02d428f81fd103f19942d7c64b0b5d2076332881b8c9617e240cc4cb02e2101240bc6610b7d205632a858090271374283863d10231984328480f872a141a406c13700d5202e31e84dc901307940ff457d86fe140a2b3c05f0ace15f2403c391078520161388328900711bc0b283f68adb15b42f847ff82561ffa400c7fd04b11ffe12c85070ffb17043fdc6550ca51fe630987f78cc2187a3fac22b0e191fce2df87f18cc216aa3f7c64b0b851fb6000805f0ab6193c2ba455f800215762af855c8fd718ec30c45c98ade17223f4c6550bd51f9e00082c50aba19242ee47e58622077c26247e38b5607f22d2c5730c9a16923f0c7270e621cb413b8322865b05c4102840509b207ea192c325099a0cb23efc2850665) (ReplayFast.packedGroup 6 0x27ce272892c8cef133c2668171052a19da4f8c1ef02ca1c122ddc4cd125a16ea4f7c43710f127b608880e491c31384048839511c2269a4f5c2290e0d27a60b083f89377237c4dd862c9157077c455498f8a62263a4f3c27709c60f6c1ad829510d2217c2f485ef0fee1754201849f054918de31b83e693cb05c411e89e48b8b171412e49e584ba10142e2c6250b89278e14a80b512392786050833493bf05c4461840913bb18942d849db804a0a3a4ecc4d50a390c7e18e831f0fcd0ece1a28347063e157c1d9419f833e05221d9c5dd0766158a495c1e703d2156a184c4190612136426b88c313760d02184c171040a101c31486270b6a17f446184db0681076e0ed8309125517e61ac85f90c5920ee41d850c93af088c38249d5844a1b2a4e9c51b106320c42564835914a20d425749d187aa0f641d282f70682245415449cf89ca1cea4e6c27107e9272e3f586590a0927261d5851a938f08244db49af89c202441ca89af134d0dd61ba84f0938b196c30686570bda19442fa835909c20c644dc895d044a1b8a4e1c329138317ac06a43fd82ca0ff24dfc55106160db41ec45df8416024408e85de937b138418d8385135a141a475c43911d519de33b81fe937717f42d9495792ae19341fc484f909e0f0242fc34f10bd24a62708359071626bc28148238392208a23fc34f12510bee25a84af06060bec23f49b987160c641d588f3068603041e149b7848607944ac881f11bd26d61ac88f28fff13841c587fe9367079412188c31363207c4aa49af8cae17b419249ad8cae26ae2f6832281ff08d407f825883d707ac1ef8576935306cc0d78188934f13e440740ff81fe08424d2c4d7080d268e2ee83df0abd26860e1823f04ad18ae0f288c288c7090c28e42c588c60b14315448b891614724cfc69f0ede21124cec1c7024e097a4cdc2290dc5266636e82290e31265e36b82290e25158608c80b301ad0e662b08398932b089411186c8932709a4132832293231e3c3af869110891a160fd868503f9066e227819a8c8b1e840098009002219124c7c12b04b111e6235851288e311c423c8799002600240088014931b091c12285749317010409380d89313049412c454f87020f0a014c02b0052035a29fc227045a1b3229ec53d0fae153c3df453d8a7e14f43dc498785aa0b4c1924985845608b4364498385ce0bac1e2438985f60e241e04981822e08d412c497f838e049c12e41018202040c28f497d85da0bac28d457b8af619924bdc22d0d8d25e611586e492ef08dc4aa49758dc225ce114871c92e3120c28d496f84561c6a4b6c831095d25ae11b88cc92431d1449048bf86b622fa4b4c23f0482158a2e8c6150ba1259e27f823711092596095811d0dad258e3f4895c92c317d42bf495f84561c1231bc637095d25761ac8091071a0c9a4adc1650e0d256627f888492af10941fb495589fe252a4a9c51b103a0d024a8c3810712178a4a7c4ff046e095c32f894a929b08ac353494b890614724a4c171082625124a3c171128b0f6c20348bf883e09dc45f49438ea6088c38e49418b5e1994442493f89ce1f3a34ec0090d3924f62a6853b0ea924ee11587069243004c00880090c75246e2a68706920b113c02f8631091d23ee273873291eb0bec422488b89ce1c5a3b8c1e511bd1db6415851c8ddb090c0f282090dda225a3b4c1e5046624123b2c22b0d851cfe306892d07851c2e27386da8ddb1a140fd46af89ce1eaa342c16f0d091a7600980110c811a5e2a6854b0e911a2e11387068d0b05b4057467b89ce1d3233bc5b30bfa0d1232ac205040e1a92327c3f907ee1936170828c8c971d743c5868f0fd919260e284591089191e37c845d0df909be178826e802b1a5c00a46458d3a1912321c6710c85190634d86408c771a0c31d460f8d42183a302c6770c0916f633d85bc859f1a2c167431785e20c5a14dc2f105350a661788298852f0ba41338296859f1a14167401380260b3a004c009059d004600882ce802b1d9400a46458eda0052321c6af002919063b480148c771cfc00a460f8ee20052302c6ed002916f6385801484db09b400a45658b7a15922d4c5bd0b51163e2de858e858b1814162405f8c0a017a000c6050001180632486008b2f19242cb45cd8c9217322e5c64f1115156e327855a8ae719342b945a18b9616822bdc64b0af5174e32585d28aef19542bb45b98caa16e22fec60f0bf9175e30785d68c7318ec31c46258c7618922eac63b0ba9137632184dc8c7f191426e45e18c8e13722bdc64109b915de31f84dc858b1784162405f8af6017a2b9c57300bd158e2bb805e8003158c00045658aca000214fc351053d231e4328920815f00ac057463d89c618f2406c009101922fe27188c68bb70bb42ed426b84d623d2434c4e311f50a4643482908c5b0d3c31648a98a5a22a243dc529117d09be137887a91db110c48d413f810604fa448c4e11121225e0f2889690a701444294177805a05da248c2ed09210c161738304891f0bb42474297805e0a5a1e7c55111d90c5e13783ce851b09b414640578062015a029c03100a501560188054862b0bbc18a431385de0c4a05ec2ef062d00ce01980bc82ff00d40bf428f84da0a3a1dcc2f307710a6e137829a853309bc14c449985ea126205dc03301752446018891081b700c406d49398906)) (q (ReplayFast.packedGroup 6 0x38a2ddc4f70a0d15a62e087fb0b7e20ac27989250a3a2294283837908920b642f142a98c421fa419140e38e5e1cb429b8a38812f1aa447d89cf0552025c3908295083205c44af873901b613cc29580e306e215a439883db080e18843fd85068ad3257c39c852b021a1cd4242c551061310cc27842a9812e1c841028295083205c44af873906fe0aa4396834d07160e5439786cb06e204d4272873b09e614ac11e8309074a0f542a887350773120c51e42a986fe0dac505410d847a08142dd84830392205a071c23d0a2a081414a872f125a0d441844097853a257c39c8569012e1cb4071872f146a025c39680a5053a10642b480970e5a038c272872f052a257c39c873b125a13cc294835101b60cdc138810d022220e2086c0e501be00e405682a7122a0d1a071c1810aaa04e42728a0b0736029407283370042015c030808107720f5a04bc569052a10640b8895f0e720c641a684850e5e155409c82a906fe0e544e883d50d9600e407280e3012e043401942a989e20d3418c8295053a257c39c80db14be1cc4219873509ca1cec27985270906254c20483a50c42189c1eb87e90bae0bdc19382a9011600e40724485869a0c6414a841902e20a744af873901b60eec1c58a5f0e622984242456986920dc4397836b0e5a0c644af873908320a740b882950716297c3988a6101b61216191827304e212142fd89f2890b1cbc14a841902e2257c39c80db0cfa1c8c39485d50c4a101c20484d107c2121439a843309ca0fd439d892d08ae14a41a085030ff617da242c2950a660bf44628485008a298c2b483c094c70eb41d3884494c30c6414a85e90bea27ce4f9834094bf0f941ed87e1080e297631285ee94b7036c42f4a59881a257c39c80db085e10ec3998a3b0e61295e06d88a508ae117442a8730848308fc120884494ab0714324884509ea1412529c5450e7624b427989708903121c240884491ff0c641c588fe907320e42834a519056245a527c2590fde035a526c01d0046064a525c43b02ba0642524c2250d96291e08f8806948b27ec3734a43929624b4520c5510e6928265048608947f1fec4524a3d929620a42044a3b88ba235c486c90d11490aa620a8295055128e618c872f0716036c39d892d09e6141c32886570cb617d42f68a378c1a0a7c19146538a06194c1e045698ad20d0251ac37f07220cd405086ca91ab103c24188d49273103c49c4a33814a05940f748d78906235a518c45d0e6128be492881d068d28b621983f89457229411e8800856b02940f742a1852600e420682f705421c9c21c836d0e620ad4514c27107cd289e2038a2593fe0d1a511c2fd078928864a584d108050c0e253830309f6147250ac5b30b5e17f43328a14941f283c1fa4a0382c2280a41bc8370645287e18c83408cc3198438245cf854a100c3fb85ce91eb135c2014303860623d250ec0b514370d4c46f84db0685286639784e50e7624b405a823d142d06e621983f505b6131c25e81b90931285e1a98531131e16fc2fa882b142b0d0c2698884942710fc43e4a11886611ac1fa83f710ea283e013828c830b10441ed8184941b111444184f10d520d9c316872c9417029419a49e18256049435486cb06d62782504c7e9064d223e241888f0c3f187c2014a058906213a0c2c5f70bf618542ea862507da0a9c0c2840693f3100c31386230bfa19941a089f189a62722447c52d111d27963f485f692c315b42d94893811607ba430c4410e690b5e16b88448bd7047419385eb01a51f8618c832101b61c9c1a687e0904305841fb45bb839208f42cf88b881b7036c35487370b761cdc4f888210e5a138427187390e6210cc235872583da0fda06dc0db13e2028c04c87249043036c4f8809d01521c9206dc73701b627c44af873909c2137c3968731014a10cc2dd86a881b727c406d86a9014a036c3548737000e1cb427084e30e721cc40ac83f907ee0b84501887d0519036e39b80db0b7716ec39a46778686258406945bb90421b9c26784cb09ca139c39d8733041202d420b8171090607fc4ee840481b7036c41086e7099e218427284e70e66082405a81710cee07fc39385b306da17f42dd486181b627e441086e713e2022c26784cd09ca139c3998171016a07fc33b85b30e4e161c2fe80d3068616ec08883a50aa2224a06dc82113e219fc1a483550e4e1cdc1a7872d13f2279439a831706a61cbc2a8830b05720acc06d886093f3208410486e693cb0d3c39683550e4e0d244f880a70d96279439c84df0e6227d60ac886c93cb208437384cb10ae1c8408e84e509ce1cec399852f13c9208639b8821087627d2410c9f1140a1cc426f84e30e721cb405286a9044e1c844fc84f110b21394292873b125a20824fcca050e62138c39689f1014a137c39c82270e421aa41b184e50e5e1cec49689f8940b281439684e10e7211d43824a05940a13c44f8832f13d1281e08f80d2940b14944f884cd09920584501873909c21cb405380a50d961aa41fb83f908ae0a1439384e509ce1cec39980b5052a0d541a285f710361fec332850907221cbc2aa85510e421cd411e894a9407143c1fb4a01852a0c223f9c8c30fe609724f2c4170392120c4f249ff8bfa189a4fec16103dd27ee0ad870493f314c44104511888a144427849f7847a273a4f8c9f113eb1cc426f895f0e71) (q (ReplayFast.packedGroup 6 0x23144fd8190941b218404b895f0e72036c2df865104b2141c08e837f143521860c686e709ca218439d491592be1ce4083818d0dce2834390895f0e7224541b3844509e2139427385530e761ccc39a89bf109a295a48ac1c10776025c1a98727122a025c05a84e509ce13b439d892d0e66278414a8231068e098c2ff81110ade035a48ac09706a602d41dd818d0dce257c39c80db09ca139c39d892d0e660a541a385f710361fec3328915114928361dd89bb9432025a324c65f131d044e22f8648820f14a44e740b3831a1b9c04b895f0e72036c059834906aa0d4c393872f088a0f3c0898a3b09e2139439a87210a4a28f4515873a8167041c26d80970166044c06b857f0bea0d0c1da89ce8227025c08b811313aa1c82083c0970166041c2bf8a0d1482035406b808b0232044c081872f0d9626ec421c8430e59290604b8a0d11be16bc332818d0dce257c39c834906aa0d4c393872f088a13c429285430e760ed44924a3b8aaa13c2506c247139d041e04b80b3031a1b9c3f885f511be08ec12381070e421cec2a28a0d0e4e139c1aa873314730a541a34a35908e237a0b7c16f02da1fb250dc335014e1b2a502c271066527ce4b081fe831b06344e849bf92be1ce4292855514a5231e20c8833816a0d5414a8833068a136c26b81ff13ba101a419c5ff0bf616d431281ff09b2101a0c6c95f0e72063433fc52b139d06364fb867f062e06321bec81b09e6199428f418d831a273a150c92b0ae9063604b80b5031a1c9c1508209030202fc4af873909e6278403e873511f605c4419894a80fb0db42a8830b05660ae4010805300fa01fc4df83d706fa231a4f0c95f0e7213cc28a8097016a1cbc49688850cd619a42da85fd143506361508097041206340e487350e0a02d44fb84e70e6605c420c8295040216c44018625128a1cc24bfc12b110a035c4b6c56f0cd522de26d8344911f147c41f83c2831b063420c88fa90cf1474419c81f040106364fb818c8fe725b428e418d812e011c10480b5031a05c447d46378cc618541f3455b88ba18da0c6c18d1066080225ac08d0126156a150c2a111f50bf605383a08543103404b82090cfa1c8c394817105421cd421f84330e4e1cc402389f705fa17242da85a112fe07ec100818b031a079c0f480b3029e070c3f642fd881a0a8439a843f0e4e10cc39883db02e218a446e42a182e2103404b820903920a843938047031a16643f882fd09b202d40ff42fd812e08240e4840d02e20a843938047031a16643fb88dc854305c404b820912be1ce406d84390e62117415085b10cb202d40ff84d50a090a86150823b047210e439883db12be1ce422e81c902e2103404b820901b619f439187290ad61fac31c82fd031a0f9c25a84f509ee01041698844854310e439883db12be1ce422e81c902e2103404b820901b6219c26a88c30fe616b42d8812b0c2a15ac31286390e5e063420382a10969219e0b8809704120bf42d88817816a080217ec4390e620f6c4af873908ba07240b8840d012e082406d856b0fd6189431c818d080e12d415088b70e5d038e4a5848312d9025e4af8739012e1c9c07186e713ae1c84272873b09e614ac11e82fd081a10fc21c842d0e6a1cc439981c91296120c22e896c85fb23ec4af873913ae1c84272873b0a56038c37380970e4e1aa443e810d05fa0f3c39a40e38d52025c39384451106038c27289d705f91f8641589c885fb1cec397895f0e721c842ac823d111e21ec39640e3812e1c9c35488830a861cec2aa8721047a257c39c84f3079e1cd4292844501b61f8204bc6a9012e1b9c07182fd0e5e0dc440b843b0e62110439a842f0e6610344af873901b6139439d85271475205e4af873901b613c429285430aaa154439d87210e6a13cc11e87e189ce28f43998505109a252a17ec8fb0fc210ec1dd895f0e720d4440b872d06d6223c278873509ca149417e8a350e7624b42798a04902f0d441dd895f0e7213944f9873a8fc30a744af87390e62104440b886708ba1cd41a88295111e1cb41c587e114be17a40fc85f51239223e1dd895f0e72036c4f048678e620eec4af873901b6223c39a88670e5a27861b584f109ca14942a98a350e7624b439084f3047a141c426891690cf1cc4208829d01b60e2c42d88670fc1223e17e841107b60a5444789ce902f10441ed80db088228c439a82fd06a20a542e8827104ee1cb41b580a5066d038e35480970dce205c07145d187ce174415240e389ca257c39c80db0e7613cc51c886101c6229432889d710561c8411e89250a3a231427884e714861cca071c73b147221844af873909e6036c4eb8721047a09640718a31147a1cd42a8872f110a22f44af873906fe0e2c4f0872c947b115c22e87050e62056c1fb4a3192be28c439c40e392be1ce407184f10e62110422e8734922b1cec430895f0e7213cc51e851b122a13c4518c441087628c439a4a3d918a13c42a98735090623ea430c95f0e721494293886109e128e639d895f0e720d241b8836b0e5e1cb44f9c5291471205e35480970dce257c39c85bf1056205c272873b0a56274240bc81713a3275c39049158aaa24b240bc95f0e72139439d84f3047a249428e8817118a13c42738733125a120c52048c5885e110439984830e69205e1b8892c81c7257c39c843b09e20d241b8836b09ca) (ReplayFast.packedGroup 6 0x1fb632887f70c011db627380b507561ca43e784df08ba0854440806e8e530eac24186010c4e188c2fe866513e20d0a1afc7c70f821ed427984831392088c11284230db101ae0e08445032205ac1a484f100d60d7c27284e710da190c396873f0e521d2c51d83530f691cfe39f874f06a615443a4473f869228ec2a983530f711cb61a4875506a628ec3df472986921cb427384f10a4a1ccc51d87290ca21fdc49c873789ce0d4c3db473583ca090c10147338ea61d34398c4df08ba120c48686008e5b0d2427883530d2d1ca61a987bd0dcf137c22e88a48c8713c429286ab0d8a1af435d8a3b0aa6215c35c86bf0d86120c27989c9105218061ed840f08090d7e22281c5869205e451d8747069e1aaa0bcc179069e0d4c3d341798d6e0d2c35c41139476154c05e406b849e1b9c27281ef0e52081c03540f5839603d428480eb022501ae037824d088a0d2427885250382065c0268191006a19fc14e86b30cde1ad435b86c5014e027427f86a30c8605e403580fd129a1b0c11781c50d7e154440186b90d7619f41c884df11790716126849b039607142ac8563077618041af4729840e086435346e7888a0d2412784f106960d3c35c854b0d861b9c391c6a7043201ba373c4f909c20d24278852506960d3c35c85430aa21b1435f84e70d4e1af4114894b0d46198c3fd89a68d97111402881968cff111402781968cfb14c4442466183ca230c45685068b7713cc24188a5106a1944127876c8ad31bd41a586f68acb0e5423f45618f7e1ef429387b880ff064403f819289eb0e4441c44db89e6241a211c4f30cc619a43fd860d0846137c28383910e25108e35d87b5023e0eac40344018c46199431385fd0682134c28d43dd852a0d441d589f909a2135c4a943bf8a5e253a1c3c4f508b614121c1c32909ae0f9a16cc3dd134507561c385ba8213039408480e0831b108c40140db83ba0642062c06f0e6d02ce426851c812f07bc00e805480df025c037820713a101be1c184eb070602cc01c818d0dce257c39c80c500de1c842a9873508ba1c1439881d510fd01be06283830a4a257c39c89cf09e61454059809701b619f43918729047a0efc2df8651020e263c03782590a0e1cbc430811705b20e142a88a550e690efe4e7823d016600e40c686e70fe20efc0b58193031a29121dfc817012d03161c18525139e257c39c84f3016600e40c686e7012e036c28286510fe210040e0819502d60efc390823d1456031410043bf92be1ce41c1852501b6273c27985050ca2155439789c10e5e257c39c89cf09e6145404b892d016a0efa200c95f0e720e0c29280db139e13cc282865d0b92194441581070e42154c47d87348707273c4af873909e602cc01c818d0dce025c06d89d70e4214ac11e83830fe220ac28e88c5080228ac28280c50cba08042e4816b020e12c60e081948803063437389cf12be1ce427989d70e4208f4295838310561474462847d08ae1004398845d0e0a1cd40eb84be8803063437389cf12be1ce427989d70e4208f429583831056147446284f10a2a025c27387331432252c1fa83f706c60db439a8027071f0a3416481b88707273c4eb8721047a257c39c852b0a2a02cc01c818d0dce025c2df85e90ca2041c4c78259070607043978861019a13c40cb836d14b61c9c13b86608707257c39c84f3031a1b9c06d844114621cd42938504820f14ac45740b392be1ce408387210cfe0e0c4af8739031a1b9c08387210166025c1c7834f06aa1cb4393844509ca1cec11e83cf04ae1cd42e087fb14ad0e3e04b80b50706041c39080b312060474365838f01aa022c421895f0e72041c39080b3012e036c33e87230e52023404984e50e7608f412b85690b7e15943f881e711bd0e3e08387210166160c2e189f704ad0e0e08389bb0e41041e4af873907060e3c083872e871f0e0c0c686e712be1ce41c784410e6a149c4e74383939e0634373838314620e3c39789c112be1ce42798515012e24b405a83bf0c0e29221dfc7f10bea20ac1a183471392136c149847d03fe05ac200840b0e650e3e04b8a3b06920d8c1b6872d0e4e02d43f684e701aa1ccc2bf85f513c50e0e1c1872f0aaa257c39c80db09e6141432e856f012e02d450684f106920d8c06a87ed0e590e0e4af873901b613cc282865d0ade06343738097077627042b083830e6a154c0ee80b513c2035c118811104c50e0e4e0895f0e72036c27985050a2a025c1c1838f023e27521c7c3bb0e7e196a1c1c9c112be1ce406d84f30a0a196431c865d0ade02cc04b867d0e461ca41c1838f077e02d406b43bf82520efc24084b091f726fc47d40e3881e038a51ec01f00a9286e3f4847e93830d4c04b49158c322292059c915012e02d41a780b30e421fb44e087ed012e257c39c80db08fe0e544ea47ed812e02444ea40b394361cd448a8097069e02d4059895f0e7219f4391872909ca1cec295823d13c20f3c39384e70e66278c2ff85c90ade16d412c80d503fa0804093808d0126079c0d587ec9437245404b834f016a257c39c85350e0a27dc11486cb023a293a48ac72d122a1394430c8610e7527ee41488d690c31cb4397836310c2283451d89fb0e4128360c686e70882111439a8a590e4d27ee04b872d0e5e02d44af873909e60d8c43081c1031a1b9c11e8a0d0fe220ac100851d02d6)))) (q (q (ReplayFast.packedGroup 6 0x13209ec44509e20db41b387b90f5a036e294826880cf111427284f106da139c3aa87d7009b07740268153027a065447682b1098a131c229849900ce06fc06d413d908605fc18780670376036e1318225027901360ee844509e20db41b384e701b619fc0cb804d10fd09a622284e509e20d2418c804f075623ec3aa40cf82b61c42063c4450a4a128407a811300d624b41d585e30aa61aac39f804f12520d9c4df8732809f0c6413480cf018e013c47945e3894201ac49680f5022613cc28085150d7e15642f1821500de1494222890704c2249a2f1c15b0e311286250824d09ca270436244a18942081c35f85490d85128629284a10a76081c2a6c6bf079e1ae229dc3ab0a7615343b283428a9b04ac134453b840e137c27986b7047a221433187fb0eca14460f780a70a0e0e4435144a18a4a111410386bf0d760f3c0b086b9068621b435b434389e60d2c270894103dd09a61a984e1071609a218ec4e1126d0b8e01c819684d30f0c30386090bea1fa445180c308fd06b638e853b0e3d046622e891512bd044e08985530a9a1f52089c74f0a921d4a07ac94f0eaa15043a7406b8aa215543a7404f93ca228a018c445050a21543ef82b705660b8c0278112802b205c103876d00d6056c0b0815f02a603d422281c10062205c0a58015035a0d9c08c41ad8e8e15343d8411989ca1494435837f0a221d4c3ee8555044a08544e786e100de0d4c1d5811f09fe231200ac0150aaa1c1a00ac015005f0d9c388401589ca139c389871110d60dfc38f83530a4a00543e0874b0aa6089410a87c30db201bc211824312a900561d584f306a6149426f84a1002a027419b82710a0e20e43288657023201d406385f51056185c1a18347110a25f413484d7063a00bc0d683ef0ace116c23085e2802b18ec2a9801490d70cd4199809d04d91db6035816101ea205c0a58445064224f427284e7040e07143b689a302c213840a58319137624b43db87b510d61efa4d1c4e1147615443a589c10e9a1d3c18c886b89e60f6c4af84830c261fdc2ae81f10c011db619081c50eda0eec51d886a927b13b407a476d8642273c3b687530a8a268a3b6c3190a4a153449e83ab045a1db436649cf8d2e1ef24ddc15b1376271610387069383081c3aa49bb87160c6427085250a8a271431788fa81eb111440b84f106ce0db44dd80f5044a086c03784e5040e1d243a38755048621ea018c031006a065207ac9bb102e01ac22284f106da0d9c0ad871309ca13c41a4871106321b24270895d0e3e17a4279852901e926fe0ad870693771114278836d06ce0d2440b806b09ca26ec10389bf0e921d1c3aa86cd02c20c6405a83ab0e960d0c27189630bed26fe0358817088a13c41b3836d09ca089c4d149bb80d6205c22284f106ce0db4272822d13471f743d887bd06320eac103862d0ea617dc0b087e90f8e138c4ae82250dc1257e26f845d11ff0f6c20783e8902f01ac3b2c15b0d4d1cd6271888c8e6328241e142af832a093e0a3817e81eb0eac2fa882b114607dc442406b838211140c8819702d601ac398824f0d7e03d427882af06da1ae427286c50a5a139c35e83f909061aec30087290c4607dc33288a88ca71d9435344a18a6613cc1d587351392129c25086528e6b198c33487fb0c1a140c25583c081eb13b407a425389f2138447f40f58e62149412786bf0d5a19bc359806b038211140c8816b102e1aac12986a704321394273806f045607bc36286bd0d8608a404584f312ee120c351866b0cc6199c2da85910ff6189439a860101721aec07a886d072a1ada40bc525049a15142a685550d861ae427386c509e6111435e864309062724331886d07f21fa435b8271102d201e22e84f3100d093e398806b088a07040cb8191079e1ae44af85250a82154c2a486c50d561b0c127825309e60eac43d888f0d6e0dfc1c8836712032404351495f888a13c415884e509ce210a4a7c5450aa61f5a4a0c08b11fd24b63a485530f7124a63a385530f59244e3d387b10daa0eac1c8888e921b13844d34907816a090c4a08734900f201c28148fb844a085437188e100dd22be10c87068e63139439882071103236c3aa4731840e01ac22281c1032e01340c8867f0e62220445785250aaa15342a987d50f7213cc1d58225042a1b740378391023e2316121888e915f139c278836706da21fa440c4e709ca11140cb81910e9e1ccc15884ed1087131c26281bd08a61262399c3cf0e920eac0f7808b088a13c448585250ea613cc399874b09be23fc3a380a70d9a0e4408f88388e670fe41fb886d04e2115c49487468e63139c03581c1088a06440b581970e6207bc05a808b11020eec1b6886b10b2149c399874b07f20fdc436827108ae1d1c18c84e110852206273874d093613943a4852d0e521d2c1fc83f7055e13c428785588e63139c03584450382065c026819102d619fc398836706da13b443fc1ef044a02ac007817f00ce06ec09e826290c3088c389473189ce11142788a3b10ae14941af83f907ee21b413884570e621ef43d381ef09c20c640458843914a2264194473187561cc43d88319044a1b843b6c38d12251cc61d584f30e6217a43038a470eda205e270831907160c8a3b6c2250da91cc61d585f5105618b44e484830f550d7e278852510ae139c1af876d0f7a1cc43db48078906) (ReplayFast.packedGroup 6 0x147401783a9075e122400e406d832e12ec1fb401d82c201b400e81ee80db1ab433786b300aa01b442282d1051a28b2075c01509ca1b140dd86ab0062152436184f30aa21ae435883db082208f41a883ab0cfa0a5433486670bfa18941a3808783f2101a018c1bb0882139400a81bd03be075c05580f9115603f4018816b012e052c0a9815f02c21a9c22084e709e215ec4e0873705ba0f6c2088295005a0d2410380b502ea05cc0f881f50e7a1d0c31d8087021e1cb41b1873107560d1c32185ff0bee17ec40d84890b6e18542ea8665122e1d4c10e853f00de13fc10880eb02620fac45082d7054904c613a827b0fcd043e1ed841104ee138c4f1872307d903e634182070ce102ae3a282070d6900c622081bb09ce06f40ef84f10692139400a8031012e052c0b080ab0d761ac436286bd0d5610441ed8295047a101c31086270c4618542fe866501761ae41b186b704ee138c1f640bb875619f4269834081570d242bd89c10e6e0a5416e841107b602ac203872d0c4e0d8c2fe8731075602d41a340ab852a09dc271841107b6077204bc097032500c622081bb09ce06f40e981d7038213c41a484e5002a05fc0c7800f000e07bc05d808b006215ec4e08737052a0abc1ba80ab0e5a08b410d813101f20c642f1824909c2043c1d283410bee1fa442f827104ee0fe416e42af852a0d241b1832f0e620fe41d582070e9610441ed80b5144d00c605d84f106921ac436286bd0d560a5411e82af06c60cbc05386b907f21a8c1d5853100621b0c2118916855f1aac362823d09e20d241ba80ab0d6e08b410d813101f20c6436182490a56043c1d2837d0681077620380c38c42189c3f485fd10be030c48e41bd89ce110427884e5002a06f41b182af05ee0c1c0ee816113fa0fe4012828c855f131c22984c483bb110427881bd06c60d240dd801503ba15ec3968737055e0b76103874a855f09dc271829508220f6c2e885cf08ae24ca0eec6b10d6e1aec35e81dd09c609dc14a841107b611f42e88457097d077635886b70d761af413b829508220f6c2e741bd8882139400a81bc8377110427280150aa6077427884e7037606f60de84bf098a0b741898063055d06f622984c70932018c0de83cc893312641648313055f0204157445388a612dc24c884300c60f3644d8a3d03210c4627985290a3506ee0ee81bb0322065400f805500c61f94188849908a6131a0ddc1dd10860f341888263037605fc0038055028d1cfe36d82290e2d1cde103874c8e6b185c2f6827701220e0a399c3450bfa18fa398c2070e911cb610387468e4717f430d467f8122279a321c295016a2894201461f8c3e12b2305c4e310b5089611286a28be31fa43fd891e85bf0cdc19a82df051d178e10387528af7081c3a04561832201fc0f1454d84321c62286c3ed0a13022c250c14b03dd127e22e89cb12bd08fe4d28344809f14342648508809b0d4c294804e805f08fc246851c802b1114026802f002a1494278836d09ca1ae429686c4802b00bc00a865283ef04941c687308063089c01886aa818f0db442c4031845a031c09286a2802b00bc27286c5009a005422284f300621ae41b68a3b0d56139c11e86bd1296198c3fd80e30d7605841fb81f708ae1adc27088a481c713cc22e80e283ef05844364031805e139436284f30a0219c4026849b002a11141dd81f70d6e0d9c278831709ce156401886bd049a1aec241840f0c8611740fa87f283ef0eac1a582b11036228c0fb887a85630d2c1c584e1075613cc32b860b0cca140c1e0849f1391089611486a6838b0c6406d402f840e013424d8445005e1494278836d09ca07142968749044e15820e2c7bf138214cc112402f840e00bc0e2835f09ca089611387dc838b00bc103804d002a111411281c505620d7e2728754856313943d9831911f50896222836709e2139427387d113821cb4350829b061e00c43df87c909be1174207869f0ede1e8c11282150dc601bc08f8391121213e441c82b10cb100be25084f30a02081c0268015088a15342bd802f042a01bc121830f0bc60d9c278886d04c206440b5835f06a621822f1c1c5044a178a187c445061d178e36a87a7023e244a017c15b088a089410a806f048600bc273815b02c2052c2798a3b0e26178c39b86db084622122f1c11912aa1b641a984228af711143a384e70e9a15ec0a5816102321d2a2bdc48310da1d2c20782fa8a9b12842798207088a0c840e2854d063227ac06d86cc8a9b11141038321038a0c3c02783190a9a089436b454d91c201bc29dc2190e25013e1d5804e8943081c4a18227068724ec4a1430f86da28ea17dc4df08ba20d208cc4df02310ac61d683a70c720bea09ec4e101220e542f8832681b702441ca831c818f08740378967046e2142026c04d040e036c22280c7009a139427883670a9a1b1435b8529068614ec44640db888a031c02684e509e20d9c27382070d7e153436186c50d7a1adc18c813d01b61aec1ed872304d314c427f8967037f07942bd413d89c61cd44f786ba81b7058443c404d888a031c278836d06ce019c09e80db009a1d243a98747075618b42fb87e904d2138c0df42698e96222441041bf8632257429f404d809a089c3ea413d8d7e013435540db818e019c22284f106da0d9c09e804d0e92036c3a3404d888a1394278836d09ce)) (q (ReplayFast.packedGroup 6 0xe3e3c281bb03261f240b5818e8213139427387d10d8a0dcc3c2829506e21efc1a480250f660c640a58109071e1c0c0b087c907b6104413b83ed0c26186c2fa85d70ada0ef21c7c14b09ca139c3e883730f0a0a5401287b302e2106414c87c907b609dc438818e8213139401287b309c6239a036c4e50d8a01b4276837302110df627288da8627059c1c783f48213139418981090e050c7e02488b5032e06dc0bf410989ca1e1401287b303761f242718277021101b627286c500da1c0c189c20505c31394440407180460264038425389ca00943d9875509ce1f4427888570a4a03d42aa87dd0f7e11741c582530296257c30b8657009d094e27280250f660d2c0f782150116094c39d406d804a1394350831705c21e142228051057201b4171c29104c3028c0af81ee80db0144441844502c2214c1fb806d0d96069413081b7010a078a170c4e5004a1ecc17084f105c60424138827713d21f22171c4e5004a1ecc27184e10f92280c3ee410985c2139401287b3069a0a7418c84e70fa20b8c0f7808b01460ca42f481090c9e1f22171c14b02c21f241ed84110212184c1f642e189ca00943d9834d0632139c3e8840d08761f2427183db04ee04242f486130a1a0ca2084c2950bea1fdc1a281f9031d03e622084f081a30424019402581a203e401240d1804a139427387d1004e008c19b836b0d8a057c381820901a10b5e21c886c85330594147c4e50e3d07d61428336804b139438f8229004904fe02880e5057204fc07041dd816a0d4c503419f89f208cc330402589ca009404dc8150fb9009627286e3004a1efc04d871e81a30d9c1b5878504a21b1204dc39109ca139c3e8822304321d5439d8537024a08cc04d81ef0116029436280b506a6081c46687ef01a5026e11984f902ca056c3e4870309be0814330407191a6183a012c4e50dc601c427284e70fa2026c0ac81ef014a1b140128703041209443c2843913e9026e1b184e50f920a64381809b0fba152c1cf851310b20ccc1708445051d026e272836302821f5c0a981ef014a1b1405a808b09ce1f443d287a30d3e1dbc068878506aa026a0a0c4410aa213c204dc29509be05041b1845d03ba09c413a827b06660dfc04d8447063e0d142fb85fb0ff61894285818f09f205ac0cf806e83bb1174208829509be0f6c1f385d10c26185c2fa81dd0cae0d1425284d30a09034626f86c507b60d8c1e78445061e00543eb84f10eaa103c22e852503ea047413883e70c3a17242b7825f01a20704171429989ca1f2414c86c5014a234c0f7429989ca139c3e8841307b60d8c10482510f0a0f3c3eb82d70fba0a6444042d789ca205214cc1c9023a137c29a845d104620ec2e0837f0c2a28a4199425182e2231a0e7c1710e05057624e850681370e6c1ce801280e3057403884e50c1e027446881ee80e313943e4860f06c60eec27387d10d421c0c435809d06fe0e7c19b82df0fba09c42508071040a07bc3aa822302d101c626f817108260f6c1f686130c3a185c3f887f70b42195c20288bb031626a401c8071013607fc100889511fa094425481cf0a7216a4336409b815a02d404d86c482bb1394307809d119e07ba012c4e506c610ec42c87dd0e3e10ec27284e70fa205741fc83f708ae0b8423787d70432088c0f7873b0eaa08a40d2808b004a13e43718a4b02d60a644368a330f0a1b1410382af882a20ca14cc7b3051a0c641ca86cb11c60d3c362424992c2237a0fac7550a4a0d8c19b833301160294053837f07921b14371811d009e19742b786a109d60c5c4e082b3016a034c1aa878483bf105414a81dd8bea1fdc47a8344834310f445940cb89ae20141fc40c3806e0a6203fc07f00aa064a018c01d09ca00542bd89c100620684273873703760b7406181bd0e61030e20a848311ae0a5431086270c2a1fec2eb85fd01861cb40ee8363140a032a0eec37f073e178c279845d09be149c28140cb852a0d541ed84150b9e0a9c17b80cb068e0d141d284cd07a20f9c1cf845d0bc5030e1aa84e304ee030a0dec415090614b41ee41bb8876212c0b089fd037a0fe41fb832f0c9906860d0815f03760b7421d81d383de06f601283f883770684292801d006213944e080150af606f403784e7037506f620d815f03de087410d80a90bc6074c39684f308ba137c46c835b0e6a195a0ddc4e5138213fc39b801d006200542bd841b0a4a090c4fd894a8343149400e803109ca270400a857b040e06ec0d082dd115e01bc121841b09ce1cdc4fd8954834313944e0801d0062005421d8161115e06f40e985e300de090c0ee81ef013a18ec0d0822e83bb1cb44ab84e10e6e269c42689548343079412183f70342139c0a4873702d602d44aa881f040506f60f783f907ee029c32641bb840e24ea018c2070e9d00762728015088206ec01885490aa200742bd89c10bc61cc41ae84f3075606f40e98229138906f6292811f072206f40b082dd09be20e20e9c2070d9906f608f8391148e18243fd8839009e137c22b83f705b9063e2088944812f01fc04b40fd88220f6c46e40f9815207ba00ec01d01d7139c35e401d89ca1b140dd86ab047a00c42a486c309e6154435c80150d62149422080eb0d760584036801d06a20eac33e82950cc619a43fd85fd06821334288401d847a13cc35b84e10716141c328882b122e) (q (ReplayFast.packedGroup 6 0x196c306829f110a06d4451810505da00ac1e183c100ee158c2e6829705a615cc2f2848306090c0e296830287d70824342409b89c2026a1f4c5270b750f361d58a16877b0d2c4dc419f840a067a033c88300cd04c61328130875b0d54321438389c60e0a1d3c2ed09010e3e2958a2a82df00b40b743878a6e1ffa1bec2eb12690bee29382fa8653137c24f410f86aa043a193c4e10be10c5e26f880685c3103c33f42a1882a279a0d0c1a110190466293811881c7149c071429b881e235a13ec52f021908ee1a689e280fb10fc03e423989ee26f20c4c20b1339061e104825082bb137c1c341098822182a018c0bf006103562988966819714bc4bb406b80d624b2038c46908e101b63ce869c806f00dc14d402589ca220403884e500da02d401287b309ce1f4410380cb02e209443c280d5099e138c0ff87c90b6210e42b58189030e1f5a06ac4e509ce1f440368207019609443c2817100e200943d9834f016a1e8c34f876f01aa024c0ae85b10ad606243eb843f0211062620b81c903110426065806d09ca139c3e886a1062e02d401287b3069e01c4103817104a21e143b7869f0f460354049815d021201042d985fd0c5a16c4312856b0b5a18540c080bf00fa1efc1d683a7030e1f241ed841311760fb41f48405038609f4224899e830f139417041098b66161c2d8856b030202fc06b818b0256103420b810882bb081c0ff8201125608e411d85750542071c09380d71196061a06ac4e5004a1ecc03680b500e2081c27387d1019605c41a787a30d3e1dbc0ae81ff040208e411d80d50b0a15ac150818b081a105c20987d70f920b86401871e8543010415040d5840e03544c582a180760a820aec4e509ce1f440368207019609443c280250f660d3c05a86a1062e16b42d987e90b0e17f442f847f01a60354464862d04e20dfc08880390f7e0e941b683d509d60ada065c4e50e0601b4103807109ca00943d9834f016a0c6427387d1019605843e484e307b6043c3c2844502ba1b8c048809b023a1f7406980c70b02258c3df415d840e08b410d87dd0e76079411984f9027b237c06ec5b50bc1032e036820709ca00943d9834f016a0c640f7808b027a1f74270809b079901c603680bf09ca0374381837d0eaa00c427280250f6601b41a780dd0e06052c0f7808b027a1f742708071016a0c6427387d101361b8c10d873b03ca08cc27c88df0b5a1fa42bb83db01961f2209ec0b5017e08b4113821d0dc61d54018873b023a07941198a3501a5037603884e501ba1f2409e87dd08ea1c7a09ec4e502ba1b8c09e814b00e203743e483f904e201b410484e70fa205c401287b3069e02d418c84e101360ca43aa85e9042a1fc4404873a82bb04f427284e70fa201b410480dd0f92052c03883f904e205c401287b3069e02d418c822d04361f7439d84e103ca27cc194413d89ca01b401287b301220f32084c7d700fa1efa06ec4e500da00943d9871f01ba02444cd40dd89ca1c7c01287b309c601b4104834f016a0c64115822904461f74371875501370e542f5407189ca052c01287b300da0d3c18c84e70fa2103427584ef03de022c04d870302e208244198785087e10e43eb87c90e3e08ac11482230fba1b8c3aa845d0a6a04f2036c4e50d8a00943d984e70fa2037403884eb02ba052c0368703109611143e481cf0f0901b60ae814b00e2139403680250f66139c3e883270f0a0b8421c843f0f921f5c27181c90e3e166c22e8108864f139427387d102e205740a58071081a0374362806d004a1ecc14a81cf0f9205640b3843305c2183c3eb81c9013206242cc8815071e14d43ee415d80e213ac20680dd09ca1b1401287b30632139c3e881ef0116027c371809b0e0605c41de87c9087210cc3c287d7052a0d3440a87dd09c20e5419385e90bda1fdc32b8407081213440ae88e2877b139427387d1004a1ecc06e807109d607bc045809b0e0605c4206806d09c60a643c282e1087e1f5c0e4871f045608643ee873b08ba14d4460429987b6138c18c8295069a09dc203825394ba0ca204dc40d1096111422087c90f0a1f5c1ed886908ba026a084c22b0fb901c606e84e50d8a01b401286a1062e139c3e884f10a4a042403881ef0116027c05186e3077a1f24148825300a20a6438143bd8a4a139401287b306320fe41fb827108ae143c3ee84e1072a0cac44c804e85331ecc3e484e30e3e08ac10c87dd0e760e540cf40718212139436280dd09e20094350831702960a643e4825307d61c0c03880dd09ca1b1403680250f66139c1de87d087d7057c1e4c05105210ef627183c90e760ef41e6c8e50dc50f2610c871e877b05c429281e50466230c2d687f10ff616fc1de89a71312072429e87dc877b16642df818704be00e44f6438f8fee1fc40b88189080e167426c85c3071e07fa084c4e50d8a037401287b309ce1f443c281090296073c473438f84be0d16056811101bd073e1a682950632138c1ed841104ee0fb4309861b0bea175c2b68345054e0ca4056803901160382084c4e5004a1ecc3c2834d09ce1f4414a831903de022c051864f0f92138c2088277065217a42f787f70baa063c153816b02e200e40c9870281bb139436280250f66139c3e884ef09da0dcc1b887850f7e0a5408481ef0116027c05180dd0dc6193c3e486030bd21fdc1c781cf031d) (ReplayFast.packedGroup 6 0x2ae1e180ab0702172a133c3ab143d02ee41585f504ce02ea25ec0d50e71046e08d83c2892f086438d447b8132028c320446784521c6a22ac3ab063201dc37087830f8e04941c684e304ee20dc1e1442b89e611521e2c22b0e250e661d58959103a228a187c4f308a50bce03b86f485e30c6433186690fd217f451b42ef9312197c06a415f82a6057c32042e183de057c16f42d588ce0fea167c23301890b361fd847708ce01b41cd833285970d2c1a8877681430dfc1c8833501421b7a163c7fb0c5d0a2e29a87d285130a2c14482cf05770044009826c842b125c21584bc83bf0d543be406580ca1bbc20886fa80cb107c209877c80130194004401180ca0042009c0650025074603281d08267019409941b588c20e620cac333066a21d44ed418f8fd60f9a0aac081010a06520a8c43f09e102ae1e182d5078901a63e684410f9501963ce80690f420bbc17981550f1a152c032878906c60b2a032c4e70f2a05543c681b500ca009424181510d6a01a43d0818f0e8a031c3ba80ab052a105411e823b0bfe17ec2da862511be136420141b582a21ad403487a1042a019421d84450f221dd4170822d0da5054603487a10a96009410a806505de0bcc1b8815110e6139c1e8877508761e541bf839f052a1e443c488d504ee0d3418c84e3055105560aa84c482ff0eac50a4155831e1d14012821500ca0bc417781bd0eea11140a886b5002a04ac0aa83530f120d9c15c8039016a08f406b896d115105560328025031e1d140de877502a21ad41d5823d0c5a20744544151842a11141b9850e80e309cc19140698f3a01a43a2821500ca0bbc17984c5004a13cc293848302a21e342aa830f00e21dd435a8355016a077c32881550f120d8c51d83d108760dfc3c8845d09be140a0aac0690e8a085401281510f1a0c3c3ba855500e21ad42628065047617ec312829b03761e420a8c0650a66131410a82f105de13cc24181bd13921dd433184450c2a05443c48367056609c4142879108ba137c1ed840f07cd05462798065098a120c29989c90cd218342fe86630fd206f43ba821505de138418c834b071606d419186b504e20aea034c70f0f3a01a43c884df00ca117429a82190e5608cc27c85050ca220ac0aa4001800216540a8415580ca139c012894b0f2901a63ce821502c2019429a824d0a0210ec27381ef004a0fdc3ca84f3047a252c034866b0cc6086411481a50b6a1fec39586d3149624340f2816b0f1207ec05280aa80d3139c10a843b00ca126c03482cd058e11ec2b0815502fd085610a86f286830a541a04215842a1e721ebc1c904ad0bd60b8893884eb21444aa41c5869e071210ac215031e1d1210ac4e70f2a009413e806483c3085406241d989c209dc22e83231132140a0c7c2230e1d01c61b8827480cb1e643ce82f505de01c403287450aa6130c0ec870e80cb1e74038879905de0bd403284410a8d0196126818f00ca1e820c7c53d0f3a01c43cc82ef05ea063c2a885410f1a1e94279823d09d6130433e81c10cd61724083418f8de614f43ce80710f320bbc17a84bd08521e540b881e10f1a148c3cc879d05ea0bbc03884bd087e1dd42148795098607042b5879105e60094277852b07ae0a5408885c5031d07863cc879d05ea0bbc03884bd087e1dd42148795004a08f41d58351052d01963ce80710f3201a403282ef05ea1524261822b03c114f63cc879d0a7a110410286f28a7b1e6417a82ef00e21304102853d0de515ae03280710f320bbc17a879d0866130403484bd0aa615ac40181e08ad71e643ce82f505de01c42198547898214f60eb870e8a7308f4234452385e60bd4118823d0f4a151c291451382e20802288c3ab147111d60f2847480e301c43ce42cb873e0f4213ac139126101c63cc80710f2211bc38740718e1e14443cc82cb00e209d2262c4e70f290c5e1ed82950ff2042213ac2cb062e115c0d2802509be1d6434482ef05ea13cc289878d0aa213142068429087e1e543ba83db0432088c3958745046e14ac45286510cba195c41585c90c2e00bc492851d02120f9c244878904ea0d8c498837d0222146e0e3825a8a27137c29488a50ca220ac10c82230e5603543a2451188ae1e6416586f30e1e11bc038831703ae1e4426f879d0882219429285410f4a2294328882b03ae110443285530e8a15043d285510f1a086406a872a8a1f0144431450d823a23c227bc1070ffa2292276c12b071d05560aa882e897f138426f87a8893f127c3eb852b0e9d12de0c3877e8953061c3a044a5830e1dea24fc5350a4e1d5224ec7c50fa611743ec449989e62212249c7490e9e1d043aa81bd0e99120637b86ef0e021bec35283ab052a14a405a8a2e88ff11fc24087c1082e1f0a240c413083a1f2a23fc6f90dfa103c37d43f188ba0fc217fc7db0f76151c3e94045808a0bfa23ac24303f511c602f863088db08f43e44469931e29442df4455872204941d58351111d114e1ca8319069a0c72097c593025d108e42381fc880b0f6c0b88413080e18a431185b50cca0ef644e88c2862f11cc2328644833b0674232849308a90c0e1b8814085a70b9c181409b8122026a14fc52d0e5106e623681b8852f081450041b58a520ef2033c0f500cd0416293831680ef0e2c270852909e6141c328882b13920d2c2fa831907560d0432b85ed0646))))) (q (q (q (ReplayFast.packedGroup 6 0x117427b412382261d2437b87a702460a4c11087bd09c214ac3898997072a067c10c872e8527044c1e241238f76044e17784e70526044c3a9852902461ba4022874d014a0cdc13883450e96137c20983db07121264331861509420fb21c4c243115e1c821a2ca330e0d0cb61d5852909320ef433586510b6a0bce44a88c28227048c17782930dd20114273821d0e42090c05283370a021d34179874b065a1d3c08984f1087e009e01381ee865b22a441482f485e707bc14283f310ba124a177c7510527048c17780a5047a0bcc38082930a6201141d584990cd217f419684cd09be1be427386fb066e0a14377835106810cb6380823d0a62126433187fb09e6141c1bf833485df081417982930a62048c02282ef047a0cb42df882b093224fc1d583bc865b08f4298832d014a126426c866b00de16d444b834504b10cb629886e102de136403742ef8526086c0378229047a0bbc44540b389e608f40cf8507091e02ca179c979040a0a4c0918045043a01bc11e83a3045605bc36442ef8a6205c41d585f0852725bc37f8531025a1f6411e84990cd6172423389890dbd05be29882ee805b049429883910059048e179812304861c84322874682470bcc3a3816f008a048c3a9852907161384149874f07560d2c18c84990bd6198c33487410fd217f4306843f0cbd0a4e179874702461d4c270838b09e614a40b7804507560d2c18c84990bd60ac433186690e8217b440d87fb0c1a0c8c1338503078209c4149845d05ee1d2c21c82b282470bcc374816f008a1404091852d071214fa091c16f0a020bcc3a386e9008a0cb41c483ab02450e263a3874f022613c4219843f0e961d0416584e30c4d048e273834b09360e34340873d0e9a124c24188a9082e19a433385fd0c1a189445183c305ea206405c81230e9610e41c4432d8a7e0bce0b7832d09fa0bcc1d586f5047a15a4291461d829623fa291c38d024a14c430e888e89fb0cb427e82f385e61c0227ec32d12f50e2618c838907820bdc27e86630cd21fa42fe83231246099a27ec5210a3e13f41d3432d82de0cb41d58205047a14c429189890b7e0ef4357460f89ce1f2a291c205047a0d2c307432d8756193436a823d0a6205bc022832d0a461b82196c53106961c2c11e832d052e1b74367854902a1193630283ab045a08f4298816f0c9a148c49f465f87820c8c13382f71245148e1c584e10a451936102823d0a6205c42d385f189fe11d440f851e8b4f086c0374599813e037a196c23d0906148433586670b6a18941964523924a0b1e163866282df05bc3a8430f82e2202a0b7c16f0dfd0b4e03c805f05a6169c0e6416f815605bc096823d0f5e26242e3860d075616620b7c6df045a1ebc03b87d880e701cc1e3404582de0dac3dd816f06d601143a8425f82e203f2022c04502de0c841b4836b0156148c11e825f0f0210ac3ec425f82de0dac4b7416f808a0d242f886f70e921e9c36b864d06e61de412f816f09c20f143de425f840a08f429587bd09ce1edc14b82950832145c4ef81e5043a1cba0b7c3730ef21bdc102823d0f4e1a3c3ae878b078a1ef41ca861b0c5e0c3c09081150ca2197404a808f0fe217240b7825f03ce157a326c7bb0be301141a485f10dd21d1c366875106e61d0431384cb09ce1d340b882950832099c4ff84068c4f193418c838d0c4e14b4294874f0ea6139c3a6829504ce17dc0c287e90e96222419184331399193612187210c8b0874321c0770ea5189e2f5875307560e341788959043a1c822f8c045069214c42f886f50d8e08f41c681250dfe0dcc37783ab0bd6223c380861d89fe182e10e806e8be3011430585f08c371384016460b840a0dcc1a4860b047a183c3bb83ab052e1aba307c5310c1e171c30683ab1059183e092853104b1182e1b983490d9e08f41d582970e1517c62988045025a25bc3d787d90dbe0e3411e84e1024a00b6400862e805700ac0168200808b01141b58466808b03c402289968443139c3db404588ce0dcc1a480450dd21bd411e84e70a621bbc2f582210e010116233837301e20d2405f85f10e861cf434087470e8208b43a985290bd6011433d45f186e60d2411685f10c0b08a438845f18be201dc3c145f1847a14c44b985eb89c2134228cc6ff025b08143a840ab8a621d42022c245048e0eac0b882950832099c2fd85f50baa18943038045081204b44c68519091202aa110c6ef0df60a54133881b0cca0354110806e89a30eac1c582f10931063e2f784d1031d05be0fd81fd016e05ba205c47d02d6102a2ebc71504ee1c321dec7f110560ef22e8c16702b218122e6c16702b21902013c2df004e0cda2e2c08b0b77138c45845a982c210dc0f780a30c9d16762c987168b37052c0e74599869620b22cac6db0dba06f436743bf83920efa2c9c70d037a1c62262c1990291130610c871c84bf26842608259098a097a2a7c3a90a9d16160a581610f6a138c1ed841104ee21c407e4253863209dc129829a861f14ac187457b887611043da829b0f71137614d862509b915b623d81ee8ad707bc0ad871a83ef1b843e381f702c2224a2b0c0a303dd061627181848a8f0e544cb453d84561c420c2c2770309148e36f836b0da9143e12b8259038e04ba27ac6db052a1b3a275c12509e9136610c8259024a1b22262c1c712d1130608a81210ac5) (ReplayFast.packedGroup 6 0xa417881bf86e209841908037063207e43c185ab0ef60e041ed84ff037e25520fcc445079105e6190829d03a605e43e081f90f9e0e9e115871683f309dc1a6831909e60e2439f417986420a740e98179074d074e0b0843b03a607e21d3c34d00520c0c1b887c304ee073c0a583a70faa08740f780c5078f022c27f81e50c790e9e3e18277069a0c642798389133105e614e832104c207e417883a709fe05e2178c4f305e10f0e32b861702110bc64a586630ff6138417882d305c107e60b0843b0c9d07ce0f8823d0d7a1b0400e80150d7e1ac420a834d052a07e427984ff03e61b0a0f8c23d049a195428c83c7063200a41d4837107860fc41e783991296198c3fd81f1087221641d182d307da0faa0f8c3a90732252c33386250cc6120c1d784e307b618040f8857687e3081437743c387860ea21f6c229040a1b921f5c2050d8d0f0e1e183c789e613fc30583a287870d340148371074e0e6424283af04ee073c0a581ef01160f0614c81f10c790ebe10286f8874f10541d343a9840a1bea1d3c34d052a07e64a583b90cd217f40fc891c874708143804399840a1bf21c6c39306f90e262708395135a0b4a1c3c4e104ee11744e583f08703087439343698d9e08a4386435986de0144221830b006e0ae21a0c5a90fa50c7e230837c860b048428d42fb8ff60b4c0aa42f1881e11741f442e18db208a438a42d389c2203a163c319069a0d02038c31906fa0d34038429988220a62151c483081e0bea148c34d052a24744ff8408839b05842e840298052093428a80630d720a443898219039a08dc39742918d72093439841cd845608a40e687bc84d325bc3ec4265907e288a10fc20b0d8105e603780a1843a1302039c71b043e1b7a014c515049a018c1908073014201dc0bc86c304ca01bc014897484cb1454126832100e601dc132838d04361b82132c515049a0c84039807700c61b0c0bc823d04ca18442e4898e84cb1454126832100e601dc03182910d8505e6361824d0bc5046e0d581af10cd02f640e889c814301cc050823d0a6209a41ac812b04161e6c3b386990fb213cc1c584e1111e0ea41d780bd0c5d02860318073014208dc089c71b04320312050c6c10fb213cc1c34073878a05e410e896f00de26141038029871a024411b812b06b214c446680730b8e183409583590a62028401440738b86171c2c1860d00e60362050c531075e046c44786090fd20b1a014c359078e153c2df85c10b8620ac3f4858306b200a408980d9064a0b1c4c3826501410a4e49583ea81430a8c0508292858f13244744293860a179c2f285cb0ae613ec24542918a6204ac1ac882482f3018c35c8269047a08b43518179052509a603186c083e7087435440a18a3a028428f41cd8a561b5c4b2813f872a186a05cc5a5039902861d783a680c7018c043c0250fb5018e0228063010e029413487ba810f018c16387bd09e61d24295823d008a1e9c27087bb063207cc328865d0cae1fc441585c90bda249428e83b1076a02e427387b7006e252c01787b9088213c413082d301421b5c1ca8087069a1de402882b9027e0a4425c8724810f1e9c18c8323010e09c447b40a1813e086c0f7872f02c2079405042d389120c64270852b047a1a3c3ae878b020e09644cb8075072a15d4422822104ff09fc04a832a844324ac45340b989e61e9c0f9865109c20d241b980b9010e08820f9c4e10a560b4a043c779052a0ffc3d383190bea1fdc48e857b03e607e404385850f6a193c042c007010902e617080b904410b86270852b0ca20b4e2a3862e81730dcc3bc8295069213cc295823d0d1e1d743c587f10bea20ac48e802f017202dc4cb839508a6186c04a8121114e079c32542cb89061fdc4158a20858f018c1e24087852a10441ed85770e66188404340fb813207ba050c7b507b61572042c43b063d018e022808500c6029405083350ea2139c01b80fb015502861b5875080c702140228063014a0284134c36b03ef139c01b80ab066a03ee4418051088a04fc07d80e4814302940fb87d90142137c4fe87c4814308f4298849901420b1a0fbc36903ee1f62127c295084e1f320fbc23d0a621e04215815480c70214022896f06d6139c485826f00c603b605280ab83de0584170406386d6014422288f905720a0c0314085808a021405587af03ee02ac3a3823d010a1ec429887770856181436a40ab810a190c02280ab010a03b40fbc8830ab211140288373110609bc13082b9052212e441040ed8156021416580770a6208f4022878301da132444286690bfa099c14a893e81db0c641d587830f3e1dac11e853103ee01bc25e84ff03ca0e64134866b05e202dc05c85b7071a0e0444f821108a203b42c7895083ef0c641d58531043611541f281f6815702140228751069602aa0aac1230e3502ae05581810fb20e2c270862f0cb6183408d86570bda264c2798651105625f432e85c9047a249428e83a90e36048c092825b078e06bc34c82d2824708a436f40bd8ca2197432d882b0b92183428e812304b5021629e83891275018e05e8063010a093c0aa4389869608f44b7898505270eac291411b875e046a091c3c7035e0b4a089c2ed05d61482022c04502261bdc09180a505261eec27387b70e2628cc3da87bd09be1d24295833504320dfc0cf872e85df137c29582050392)) (q (ReplayFast.packedGroup 6 0x7143644071803e07e40c08069005201c403784ff046e023c3ea86950f2e139c3e5871904521b7448683950ca2197430d882b0b92048408a802f0172095a047c19b011e06c627387c0811f066c11b84ff003e0604034802907760c8427180eb06e2078c273877d0f9e1e4c349876108ba229404781ca833713fc00f80290642032c33187fb0366138c0d8819b06da078a0d9c7c7121a0b820d8c0cb0cc61fec0d88783121a0da20d8c4ff046e05b20cdc5890d8501c6190821900e20db40f186a680e308640fc821b09ce1c6438b870d0d921c5438e84f305a611741e1401f80e225e400f418b8b6a237a0b6c94b10520a6a09ac27706e207c2038c02900e20f3c00f8069043a01bc1158719077e222a038c0710052007c0348135022f1454190814f09ce045c086414f8a96053a08bc4e7045a0874115806f022e1b741df86da822f045c2978718826b01c400f87f5003e01a410e806f02d2261411e811d0122177c2bf85810b061fc43f486150b8611d445f818304a9045e2ef87ef12d501c60388029003e152c19081351422007c27383a70fea045c0b4c22b0e29045e0b8802906e2045a0a7c43308d6139c18983f6826b253400f4071803e139c038810d8efe09f43be407180d208f4038852f0f96106410e806f069a0a540f282970a2e277a038c23d00d2043434a87630f9610640b8821d045a01bc14a86dd09fe079423a85f113be16b42d887f1091212342dc87e90c4a16fc108840704b20c1426580f300e1043608683a6824f1afc13e86bc803f00a4178801f024e1b0c3808061025f1e0c0c3893e824f007c380802905e20dc414084e7079e1f1c3e7878302e2045e0e785090531040e16481b88193049c05c40c186320ba417682eb12a5007e178801f018101d611e84f30a561384034823b0bfe17dc40d85c90ff6199412b8259114a18bc492851d005e01d4224838c818301a4295802909e60304352823d0639030614083cf0df21bbc007827705c61b1a00fc4e7003d01f62af824b0b46084c0d8819a80cb176433582a7067e2492019c1b30bb5007e00f80bf00520bc4019806184de01f2019c01f05e200cc219806110061c5a030c52b030e0182019c01f05e2126c01984a50f8100ce032852b00661df4030c7730eae1a1c0604033869e0c64279852b09c201a402382770472061c34987930ec202d408b89c308c2116c04680930bba0b642af816d03ce05340c585a10bc1007e178801f00520a0421988030d4d007e27382f100520f3c178823d0a561384014855102060dc4278840d019201bc007801f0db21f041ca819e803f13cc295806900520eec0978292801f0dc409a809f061a16640f78229003e05a402b800f00c200ca097c4e1072a067c0a7877c81930d6409780c886b300a42a8810304360dc4278840d0a5601a41dd812f05271b6c33986d109ea0d041ac8404825f13cc29582190bae0b8c386410389e614ac034802907761af433786b30d761ac4209834104ee0a5412b825913420b8c20281c7020604ba140c3710909053e13b82e2822f08f427984e100d214141c784f70ca2195c08b812703861fc441586170ace15d4149851d0c660a040a7848f089a0fba18ec27507050c6e10c86e485e3139c17841cb89e6194432e882b0b921474492825704b2121c08181cb025d032610d86d8818308f427984e100d20ebc4d082590312045c06083a90ca222942838393108a112428e866b0b6a0e8a060c4e1070a0c6c28386510fe2144c06480c106390ebe2df83a98fe20e8e05a851285e307e417887010faa04343e742f183f213cc17886fd0df608f44a586630ff60b4c1c1c6c704521b92178c1f905e201a411e87cb07060e1e13a8998870705c411e87970d2a138403480290776153403785f108ea067c3f88395070316fc1acc9a104b2040c2874341847a16fc3f887f7077a144c19f894685e301a408681c909e622e42e087fb0e2e0b4c11486da84eb047409f42618a5e08dc13a425b82b607ba034c20700d107e6295852f0fa907ce526807e8267138422e82770a0a195c2f68617070501a6099806902f314ac1344069826614bc0af852500520dc4278852f0a560c8412684e702f20c0c44181b700d21f543bf87c304ee07c61a6817d839e052c10e81ef078e01ba0bcc02909ce0dc4297852b07520e8c1cc83cf090a0fc41d78277069a073c0a5821d03de01bc04584ff0781057e32a801d0d7d04ce11e817903e207cc0fc869b00520c840af817d0266214a0bec161084e0984327415f82be09a2099c05106de05f40bd813308f603920afc1f90d3600a427982f10f020dbc2188051061a1b7c169865d0b92096c072809908f6057c0bd819284b70444099825b02fa12c2047c41b08ba09dc16983950cae0e1c2f6861707ce135c1ef808e861b04d404f80e483f3093428c41f389ce05e2047c32b0032023c00041f189ce1b020bcc23d03e207cc0bc87cd005207e43e9830d06820d643c0434186420a741a0430d861a1e0402881f90fa6110c43b871a861b09a4178c4f30f8a09dc38d82290dbe0b8e18c834d071107e613484f312960bec331417983e607c411e802906060dc4190824d02f206dc0f1877d03f21dfa0f1c44500a209bc17141b786060dc40b0843b03a61b2c1fb826f00a2214c0db82b9034a0c340f141f982f2) (q (ReplayFast.packedGroup 6 0x44406f80ad0a2616b42d787fb0cca05742828507124a040423083791089003e0158515049a003c017804900c6029442080950e01012628a824d00c6093403980490dfa02561b580a503ed0126052804913fa28cc3724049812a0dac0528335009203941e5888301d90126028804905bd025604a80eb89ce1bea04ac0a500be1be412d8714805f00ac0078515049a06040178045014a01cc42087d504fa24fa017c1810056145412680450056003c1dd8073005e02542738a330e2d0256039860f05de06c2039c36b014a01be14083cf004d00be015800f047a00bc13e8a330e3100be1ff84f30a56060423f827d0f2e1a541cc87c30a9a0d040b884df018a096423a819f03ca00bc2d680f30b720842007c017005614541268063001e1bd418181b709ce1eb43d487ab00be01ba007c00f00df14f43d8400f8d5e13cc2958205030214541268063047a1d6c346827d0f5a0a041e787a9097e1ddc2098341001e097c14a86d50c42101418287fb13420574283839706f900ae00b86b70d8208f403786a500e6139c35e80950d86242c116821d0d7e1a8c354852f09fe03ac35c813d002a00aa075c0c9018e1aec0b686b0812b01cc03786a5047a025435f815f02821ae4084866b0b9205a4112409589e614ac35284e70d7a017c35d8161087607bc16b81f30d6205ac14a8415077101ce11e834906c60d9c35c86b10a620eac03986c3045a1a8c092821d0d5204f406a826502bd01ce1b186b906ce1ac40b1822480df194c075806f0d72081411e8073065a0dfc1c8890080e708f41a483670d620eac14b406f81d60d8c279852b040a08f41ff8171024e15441e7848509e21ac435d840d052a03f420284df068218841d282590ff60444283837f07a9017e26f852b011d00ae0de86b0802f005c00f8178802f007c1348017018a007c3cd869900de00ac0aa81e509e601a4014813f05a6045409086510cba1fc42c5882b0b9211d444f851d020e06ac482402b803e01bc0158154805f07940b888c302fa1fc41c0401780de083400f879b0ece1a6401783ff00e613cc2708069005204fc1ca82d3022a0484328865d0cae20ac2e485910bda147408381af0af2017c2ba858d0c62123c161844d0632204c0f4892b01de0254195801701ed00be00f87cd00e600ae27984e1003e1e6c3b3869900d204fc1ca82d3022a048432886570fe220ac2f6851d0a3e00bc2448575063200ac13f837c81a7081c21180d2837f1fc441589d911bd00a624d8029003e25ba0d9c531036504fe295813e8343138c0d041638a5210aa042c163010906e61a58266805700ac11041b386a625fa0d0c34d04a5066e295827483230dcc0f1417d848617c20bbc53709d505be208831682d314dc4c4413d846e05ba09ac413061d046e29484da8227149c15841098a521262014c01f00521f62069c11d0122034a014c01f00521f4a038c94b07b618da014c029003e07e4037815509e613840c0801f00d20e54169861b0ca2048408a87f1105625f44a5851d090e1a6438d85630b2e0864062847503ca0c640bb8145102501be11b801f022500a600f87d9003e1f4c00f86ff03f2072411e801f09e601a412b82fb0b81007e014801f00e2036c00f807100520324084806f00d208f40fc84e70f9e09d439f4109864200a400f807100de09340db80ea80df007c038802900de036e2a883cf037501be00f8071005201bc064c54b018e06ea037c029003e01c4064823d03f2007c038843b00d2058406d87d509c209d405a86dd07ee086c22b806f114a22b444b40db803e01c40b0843b00d207bc1fc808b04e2036c4a584c909aa092442f40db8cd6198c2da87e911be133c42f40c9847a07e421d8321049a05840db86c30d7e1384279894b07ee198c22b8a3e80ff10ec0b081a100fd01c6064816900e1032603880c90456222a064c0710192007c01480db018e1fd206dc069016a08ec2ff85b5043a225c03740c9805201c400f80c906062532064c029003e01c406380c90a5e1afc09a877e819300a400f8071018e1404064823d01b5031e22280c681b70ffc35881bf0efd03260148277069a0a5406486bf06e205f2064c23d04ee10441ed806909060b2c2e785bf0c2622e4255810880e300a400f80710606032435d875f0d221f1c27383cf0f8201d43bd40c98052007c03880c906061b0c1a784e7079e1f3c3c1823b021e17dc0a587e90b8a07ba064c071027a036a019c23d09e614ac03480c90b7e17043f8882b0ff60c9c100851d02ba0e4c01940c9847a13cc295810704b2046c06440db832213cc295802909ce0f3c0ef831901b61cfa09ec07107b60644279852b09c6007c2208029060601a41e7823d04ea066c3678319027a07942d3419b8822043c419814b02d6025a0c8c01f005213cc2958303079e05043588349063209dc1c48224819b0d342dd408f8906117427988a50ca220ac11e851c80e307e40348071011e1f542a6806f046e0e1a047c07103f201a4047806f019a1f1c11b827505c103360fc806909c6066c49f84e300de08dc27f801f00d21624328865d0cae1fc441585c90ba6147412b82590946129c0e0888b02b603340998445032205ac23a413389ce1df2066c35b04ee04cc06682aa833701bc27f80cb0cd6198c2e487fb12d616244ba408f83f2086410d871d09e6) (ReplayFast.packedGroup 6 0x1e0406180390e3600f42df806504b100f61aa80cf049e0d540678073052a1f3201cc00f0fb208f410380b506aa14ac37f8047149e04740aa4033806a1f6401e80c5046e00e4007878100661eec1ae87c509be14ac05f837701ca134436f87af014e02aa04ac71b047a00b40914033806a1f143ec879b0ece003c1dd803d018a08dc01c803300ea02360f288df00fb08dc26f84f30a5616b43f885af0b721fec2df866504220574452862f12d624941bd81b480eb081c0074033830200d43ec87810f361a643b3800f040e0d6c2958277047226bc0148237016a01d403e8981006501f618c84df09e616fc2e0858b10561fa40f589250a3a217c1da808d012601f201cc0350dfe00d401e80c50f8a1f64007871b0f0201943cd86990072003a032c11d024500e61aa8047041608dc26f84f30a56096452785bf0b8220ac3fd892502ba18bc1bc833d03d600e201ec035092d00e61aa8047083e082c2958259149e1724058813100c900d6007803d006a025407b803881fb007c3d840f78f061ef41ae8531017e09342f1823d016a05fc03f816b0401025601a803d0072003c27387cf012a036c3ea4095849a178c3c180bf055e05ac03f4039806a003c0978700806b00f40078035012a00e4062824d006208dc063824d006208dc29581e511be1fc42df896b132d00e612680310876145406e853b025606ec0b0855903de022c1fb84bb032e00e406c85830b8608f44c74095806a003c27380dd017e08f42408095040e031a06ec35506a61de204ac779030e1eda02ac0550df610843be4055882a105c3774035812a14ac01e800f049a037407b80c506c610ec01880bf00fe05840b5803503de02a404e80a707ee0fe4198826d045e06940a3891100aa02041e983a502f9033e05a80ce81ef093421d8031017e01fc06d8161043205ac0f784e70116029c1fb845701ee1dfc36e823d06aa02d408e8849040103de38b84f30a5608f44a5866b0cc616d43fd81fb099e229206ec095007a003c06e80c5040e08dc29580f703ca0d8c46f82fd0fe21b1c2df88cc81ef139c103823701ee03f43e581e5039223bc08340fd840e0efc25b40f78866200c07b40dd812a00f4007820706c614ac06e84e70866200c17e80f70dde1bec363823d06aa02d414a811d04b216fc067c7f10bea033a07bc71701d7061c38640dd89ce0c6c10380dd0efe09443e540dd84fa086438b4095807a074c04a852b001e023c0628237003e1e9c37a812b041609642df882b0211023e00f808e812b00f4007809501b6093401880bf003e1ddc3d6807f02d6139c15787aa812f09f4357408f84321c4201ec03d0f061f1c047800f049a025c38085e3047a02d406e83cd0f7903761b1814109ce07e43ea87cf052a23540b6862909aa062a04bc03d025e003a01ec03d001e023c04b86f901ba1ed41d58515049a11b416e846881bb1dec1aa84f30a56145412683630282139c3e187c1052a11b416e80b5129619ac33485b50bfa033e45b88de812f1dec0078047041613cc06780970f69033e3bd800f008e0d542958515019e1b641b182fc819f082c08e846d016702d4527403d8166023c007803d019e03ac06e84e703bd0376126800f0062137c06e845d09ce13b43db40eb8dee0eac1038538819f03ac126803106c6137c0a084e70f9611741c7811d05fa1b6a01ec00f00be00f406786ef0ef20d4c06e40cf80be003c1aa80dd019d03ce11e80b50799037600780dd047a093401880c7132d0376126803109be14ac08e80dd0882039411e80b5149e1c4c01c887681df08f401640cf8dee04ac07e403d80be0d8c01e86ef02821dfa01ec36300be00f408e8363019e050407940cf86c60bf4363403d80be093407e803102820f6c20880cf09be14ac07787630d2a00f40218355016a0a5411e838f10660964230845b02e605d407b40fd87b6104406784df0a5619d43758355016a0a54103823d071e20cc527825908c2116c0b98175007a010c07bc5bf0bea0eca06ec0e50f7102ce06e813301ba02cc00740f385fa1b72059c0b309ce1cfa059c04709ce02ca072c4f301c902ce3b080b281df08f405a8355149d02ce0ef86930f2602d405940e5875605da06ec00f0416137c279852b01ba1d5c343823d016a144c2d687f10b5e1fec2df86650a0a05740c489a1063e249206ec187001d033e17682eb075902ce08e820b09be13cc2958a4f1206035c0e385810ff602cc28240c7875611a2059c15d03aa11841204097847a02d40d9408f801e02cc047801f088202fc00e87770f52139c3d58411106605ac0678096811f007c3d4801f0f62137c3d681f909ce023c3d540b3801e025600f87770dea061c3574073816a1fc40df840b040101b61cf854b08f100be24184f30fee188c31a8665095e12cc4b8845908be0c041be402b8a960e7c0638194802f0f6c06e88c2801f005c28a824d0056003c3d780a500c60d94017883d0fb100be0158017001e1ebc01780a5009315ac37f402f8056005c00787af005e1f14519871a805f003c126812d0056005c3d780a50a2a018c1b2879b0d321d9c17784df0e3600bc3e687d309e614ac11e879b0d320cd41d0837f07360e7436f850700da194432e8447033a162c2e480c513420c140f280b301fe11c2017c4df09e614ac11e8413068226840838259038e)))) (q (q (ReplayFast.packedGroup 6 0x1d3202bc4e500c501563a5808b013e1b3402a87490c0617b432b834309c6046c012405581161d2c272875509ce02f43a681a10e9d00ee19084e70e9a13943aa837105021d3c241803b0e82074c02a86e902e20a4405680570116027c366834309e6127c229405783de037c0708167026e015a01dc4e50eaa0c641dd88eb0872149434b87530076256c0f7403b89c2022c04f809901461b3431d839502b218bc1fc865704e200ea05ec4e70e9a0c0c1e786e90e8205c414c404f89ce1d341b8804f0ca21fdc05e86570c2e02940f78337029609c41a2874b07b60fba05ec4e109be1d1c3a5802509ca139c052836b00c61d344fe84850dd21d3c20b84831031013e05e84e109be1d1c3a584e5014a0dac0318335090a0dfc24f804e817b02f4012851509e614a424f850b0e920c0c14083cf06fe0dc4374874b0e82139c3a6817102de282c3a340bd914a0d7a05dc3ab068d02ce0f285b70b6a07ec107816b098902c604881dc815f007c3d9807f0d89008e011809d0c76055c38340618dd21aac273806109521d32055c01f12361c6a050c0d101c1026e119862a812f14dc11989090ffa05a204ac9dd026901fe00f802500fd01c60388580811f02442708564811b050c107407f840e01fc039808d043a0d3c05a80c503ca034a046c7d900fe0d3c18c80b50135020e29a83d68103230c4ee894880ff007c012815480fb27941634075896a24ac03a857680e701cc167406d803e01b203ac14503fd01ce00f821900d901c61ca809109c2286a036c0250e3501a600f802480bf25f4279879e80a7283c1fb403b8bda0caa01cc44300a221da019c1fb03fa05d40b980ae805b0d4c412401f803e25bc007c02d0066014c00f87d900721eec007803b0dfe082c0364053803e1f1400f87d909be003c01c87bb040e025201cc02d003e00cc1b08039050a1c6c0b282cc80770a1421e89e88073007c3e2801f047a1c6c03a802d07760c843ec879b0ece003c10c808d018900b600f87af003e1f6400f8069001e08f40cd8154805702d41a983ab007100a61b38439050a0adc159808103ea02a4029401f8066003c05f8029002a007c10e80c5007600ac1e2801e805300a400f802b001e087411580c500761c4a014c01f001e082c4bc401f803e01d40168029001e03cc0198285087200ac3dc83fd0e25007e03a802b001e007c07987a68083209c303402d801e00ac103802d01e61ef2016c02b001e00b41038321001e0104038805f0076031202fc21b0432017a038c51508da031a02fc4df01de1b22020c00f0eba1e2c3da80b50e26086406281e500fa225a016c02b001e081c07e84bf003e1e9c11e8711005a08a436a402980661454015824d09361564020805f001e02fc00a802910960d9c3d887a700db08f4063405f80661454015824d09361564020843900ca00a404b86f4808300cc02084450a2a00ac126849b0ab2017c032c36709e1017e01487b10f52139c02f87aa808300ac00784e7040e01c40628041045201b2020c2370a5e259412c8065008101c610d852f12ca086411e82590b821fec02086e70e290106380827d0f9d00f6207807080570104019803d09ce003c015821d04560f3c10380c50e3201b638b83bf0dc900f6020803306da00f414282d703da0cda023c16105ad00f60078033079e07e4023803d018a08dc036899912d616fc3f8877080db00f4062800f00660f3c02381f900da1c7411486e112d616fc41580cb127d01b6019836d001e139c17e806512d61b6402f86da80cb13fc2df85c110561fec06588d90f8100f601e8219001e00cc1e78047023a028438a871909be11741c740478066003c05f820b002a139c37c87010c8e1bf437d847f09be0fa2020c0b1001e00cc1e7808f018a08dc03a801f03f21eb40f284e70f5626c446f403d84360864364403b846e035201cc17f11be02f450e4033807225bc0194039806600e401d802b047a003c05f824d007a06ec03f85250a9205ac10e822d018a00c427384750fe216fc46685950dad00f60078033007200ec01580dd047a02fc126803d003a139c115821d018a01043bc8531008d010602085310f6a1edc0f280b507b6104414a88df0b6216cc31285fd0806145c1a34041936e1c4a01ec033007200ec11e800f0056019406180410079011e01889b6808310bc126803100e616fc4668984807b08ac01e402b81920d8c015403b816200ca01cc23d0066003c01c821d018a13fc01d86ef06aa007c37a80410a9201b437b812b0a620eac447837f08f1010601d86fd0a5e08b410380ce8077082c04180dd045608b43898531131e02cc2df8047008200ec3f880bb0ee61bb2041c515010601b40a740838416045c055822d09ce043410584ff008e039406c852f0392047413081df010502ae05584e7077e1eaa01cc23d006600e400740d58c92035201cc7f5007225e411680f70a620f1207bc04704160374059c965016500e605883bb0a96139c1158039030e1c5a072c6fd0dba011c1aa80b5023a243c44b40d9830e1b6a067c6c712d602d42df87f1112d020e1cf83630a9609742df85c31056160c28f80d9074a022c1ea83d106720b6c04183148163007c29e40ab803e1eb2032c5310a5e1ee201ec59d0e2500e637b8363073e065201ac437100500ce01a823d001e081c3ec80330a56) (ReplayFast.packedGroup 6 0xbdc06940df890620c44aa40dd888a03cc278402b80561c42041c1e5046608142cf808281830ca4058402b8056088c3a340b9823202c204ac47d0129029e05384c28057007c015409f888604a202ec1210fbd00ae01287ae800b0014015405b800a1f9a019c0050065016600280b8809b00141624047800a159a01bc00504d500a604f82290d4e01fc3834005800a1e6a007c16101f500160148773000a1e1c1a6800f000a1e1c095879f004a13cc0604029801e00143c3812b0f3e0bac17682e7005201341c5802509e60d2c4274029801e00a4206843f087202f43cb80e70f1d00a600287870632003c095879f05d60bb4174810f004a0d242798952801f04ac3cf8525004a149c2948797001e1dcc0798150801f02c429280050f0e0bac17682e9069a0b1c00785fb0de2189420c81710811003e14e80050f0e02c40dd80e0800b04ac3cf80050f36003c2948024801f1e6c002812b05820afc15e805d00b6016417582ed05d200a43b980250162003c3a18351080206f41ee80df0f2e10644c8855303761bc2013c0a506d6009a014c12b0f3e1e6c01486b3006e1e3c26f80a506ce001417582ed004a0cd4279831106fe22f201bc0a506ce07d2014c79b05820afc15e805d00b6016405f80dd132202c40238037005103763cd80b1000a0d4c3cd836702560bac17480b5068e17ec0728625021e103406e4005800a0136095879b020203dc097400582561e7c026878f0f3603fc0878005081a1e5c22e812b0f3e03bc0124005816203e4378843f000a1dcc0c386b2821f13c43cd40dd87b60372026c10f0f2e01343cd412f8e86003c3d1410f8f3603fc184879a80bf043c08680d2809b013409582ed05d203fc42580b10de205c420486230cca04c402f812e826304ac3cf8527025d0136098878f081e0132098c04d082e1e6c37880ff1095039e095879f05da0ba4173845d01cd04be27287a2825704ac3d1801f044e1d0a095c515004a1e6a094c115098d0136058879a805f149c017402b809a00aa03ac4f900e9049e2a98a12824b0eec2ac40d387a2034a091c3d901a504861cd80d2823704e4069411786de034a08ac30b01a504461db80d2821f0c1c069410d873a034a084c55701a5041e2a880d282070dc406941018aaa034a07fc36301a503f62a580d281ef150c06940f586c2034a079c36d01a503be17582ed05ce13cc29389d281cb039406985250bea206c30386651306017c09587a30a8a1d0a070c0e10f1d039e1ed861e81cb1e6c2a185550f46007c3a140e185da0ba417383db082209dc2e740df87b6104406ec2e905da100a037c0450a5a01ba06dc2430165034e06987ba81b3054c0f740d390c2034a06ac2050105034e0348748815b17d43fb823e80c701a43a740038006018a053c00303a1013e00f80250c8100361c5853309c2106c13b845d015a134c26b804e8017189449c4003814e0034001800b044616f2068c187016102161ff808480d7085403540cf831a01aa066c3ff0205032e0bd806a8193109403540c789d201aa061c42f00d502f6216806a806f0ffc01b40bb885201aa058c4e700d502b613b84e306ae14cc1c581d9031e0c8a053c00d0016000c053863b003e1a82053c4e50d35028e0b282d48133186446c408186d613c2035c08100d61d32049c0e704210206111871680eb0844408850480d701a43e64067883601143a84021852a0202002c0a505be0cdc002802080c70a1c14182ba80af2304062405589fe118a022c06b00ae1d043a78055088213c41a48045007606ec27386ab003a00940f7874b0e9a052c05a8295021e1d1c1b18749075602ec2ff85f50b6a181c44b87210436087436687530a52291a02bc74f00aa110427886810e861cf41e7887d06ce1d24355801d0e8e019c1d5802b00c618b202ac05509ce1d3437487410076061c355405589ce1d34374874f087e21f402b8054805714a4015405580761aac254817100761aac03a836706da1d1c3a480930d9a08b402a875281270c6405a80b10afe16043f887e903fe133c4ae407580d613c2031c5ff0ea615bc058853e808b01ac3a780450e8210fc27880450e820d9c3a3836d0e920dcc3558349011600c405a80750632228c33b85f7023e1fa4031407587560d7a031c8f30a7e1d4a022c04500c300ec02bc0310d550116035874f00c21d2c219804509e21d2c031874e808b011402b804500c21d2c14e806b0e9e10cc1ba4061808a1d24045803b0d560d7403a80b50e8e029c36681dd0afe17d427380250a221d32022c03b008a1d1c030874b011601d2022c74f06c60112030c74f0076036c030407580761aac06685e90bea08ec33d407180e202c2035c03b0d561c1c07a806b0a4a0864037872080570e2c27084f307560c6401580b50bf218b41238245025217fc2fb85750b6a1fa44da809300e900c601882090dd101be4db89c700621ba2031c023065e28b2020c0410059013e4378502808b0504030403b80761d1c052836b00ae0114037874e808b013c022874a809f00ec1a28746808b015c49d875300761d1c22e804e80430084050403b80ae00ec022405580ee0092022c3210e9601540c886e912761d4c03184e5008a1d52031c4e70e9a13941e787550e9e127c08c82a309061b9c0c187ec80ab1d2c3a0805500ae0dc427381ef0b36)) (q (ReplayFast.packedGroup 6 0xec057810700a614940388061016e00a4053809d0152008c31d800d0cd625540584029921a00a436640b78202018403881e5003a15c432840af820e040402980fd0a4a07bc0a5804100a202bc00f87dd09f20302057c1070202014c07e875301721d52053c0af0e8d00160538004806b00d400240ad819e0012055c25b000900e601c800481471194002409188e60012047c1a7000902260ab8004810b068c002408183ae001203ec15b000901de114800480c71f4c013806280e308cc443406d83b60012032c0a300090176237800480b700b40624019872205a429b801880a71f5c00f804480a31f2400f874a80830594002403f88ee0012017c803000900b610c8004804f088c002401d80761aaa00cc5bf0b821fc43fd82f2802b08ac002400d89fe036a005c0f500b90016002871b00161514006400b800a009c00c8051024a265438f8005004e0064292871d00160e4408f801d002a13341a980b50756010200ec00b0032047c013871d0722001438f85250cb6183401640158032009c38e8391000a1c7c292862e800b001400a8719004e1c7400c800b017e1c6c01786e500da007438380250a5226dc0f0402f8e22005438c871b005e1c3421f8064802b00fc386871b002a1c5421c84f106ce00143884015802a1b9400c800b0e360d4c0588025016a05c414f4005804e1c7400c800b0e361c2433c80050049005601f870d00da1c1c00580bf0e36111400a84f106ce1c444ca80270e3a0064038800a807f1c6c14e849b007e006600c871d004f089c00640198e3600340808019004e13c4029870d088a10e405e86e50e2a040402d40538e360034080802709e2103400c800b005e1b9421d80c30e2a137c22e83db004a13cc293848305360a5430f83ad0c420bdc1d287fb0afa034a017c71b01a2002a013c71b016200bc37284ef004d00be38d80f3001a04040dd80190e2a1c6c07f871101e61c34006800b01620a84048899480331c6438d800d02020064372844101ba1c3401780b10e36003408084f101fe1c4411d800a805f1c6c220800d020213c407f8711001617dc3f4808f1329006638c871b01620064013c71b001a040400584f1030e03cc386401980161c6c05d843f01d50036042871a80171c6c00c80cd0032014438c805300161c4438d806d001a1c5405887070a8a1c7c1c584e10a4a009c22b81230716138421c83f506320d2c08982711355009e24184f30a061f84328400d8032014c38d806d0e0e151438f84f30d4e002c388838b09c2014438c8525001a1b9422e841d0a06194432b86590fee185c31c80b1090624e44af8183095d006638d80250032007c34540198e3602c4017871500321c74353800d0dca1c6c013810300b71c6c147803782e2117420e84f30a4e0bd408287f70c460dfc31a866501c100be353871b004e040c00c871d001a1b9438486790162105c0368707023613c421c802502e200bc38640278e36009c38a805b08720064064849b006d016e38d801909361a9c43e803f816200de2c98024804f1c6c05886a700321c74005871107161c7400686e50e3605c4082802480331c6c353801906e61c3438e800b0e22040c1c583490e32138400686e50e1219e40878171052a1064013803f04e209e413980370ca2016c21984e50e3e13cc49783f480b714a414740378bea1fdc0568919080e02dc01b403f88320a540b88319064617a42f785f50fee02b42ea8919080e02dc15282a707c60f8417c803f00b5009e18c870d0e2a175c154825e80331c6438d871d00161c44353800d0dca021405881710e1219e409384f10e1a10cc012834d052a1c540c2829902de073c163891d00320224230845b029a0ec402d400b8d4e1c6c03b807d00161c6421f8433004d002e38d800b0e3a089c042400b89361a9c03b807d0e360034372806d0e0e139438f80b109e6149c24181710102164c4e484390cce002c38a40818162139438f840d06d61c2433c811b005e1c3421c8715020a0dfc0728332805f120c29384f3052a10241dc8231048a098c0e0802e80fb020438d40778d4e1c6c01280510e32014c052871b001a1b9400f8707020226541c8836b01620cdc091828502e2041438a40538e361c7405581ac80a303e438d400d8e360a3c087871b001a10ec38a83db088a1c342208719081a007c24187070b26046c08080510e22175c27180530e3a1174279852701ce00f40e087e280a7138c1ed82170e0a079427f831909b9014608180ec801b043c38d8119001a139438f80ab003e220c27887070e1a0dac2c98217052a1c4418c80530e0a06e438a81e509fe17f41ed84e30c7d003638d8119021e1c7403b806d0e0e139438f852909e60034388808106d609bc2a981230e320eac028845d0906103c4e982f705710036272871f09be0f941c5800d0e32049c38685d706ae0c641d5807d064500361c584f30a52137c006845d020a1c34281816b00a2195c0c986170c3901de38e871b0232043c03b8714810b01a43834077801e1394042871f0b7a036403b80a50e21048e2a985450b261c7a08cc71b020613c4066c0f702020332087c0b10e3503e62a08553019b1c7c00f870680a711ac21980cd00a5026620783db09be14d422e84f901320f9a077c0f5022a048a073c4df0ab50396156812281c3120c4b884ad074a) (q (ReplayFast.packedGroup 5 0x21a019c495010d006610280188063081c3b4402f840e00ba000c00d000100be0188750804708d40494021801a1a6200dc10d0011005e0888086801f04840044007801a1b02000c0070fa625bc3ec8017004201dc013802d003a1d4406280830dfe01f415a87af09c22434003896f0fb2008401680c503ca13e40138751046619442c5820f0332195c2f687f100ee007400b87d301061bfc03e87670d3200043e2802f056a1ebc1ca8271001e15840118045011605ac00d8202805f00cc052802f0f5d00ce00387d312de1f6400b80270ea200b40628083009100be3b38699000e1f4c4b787d9002e008403b801d004e1d4401680c50466079404180010f8a1bfc03e84f901160fe421e84530f01006e192833b0655000627c845d09be026419488d900ea006c32880e90b1602340004021851600ba00bc027000e1d4414585010fa6005c03e80410dfe14643e2849d003f072401684df00ad005e2b680070fa6005404487d900ee007401680c503ca13e40f78027014a1d443d7807305160b4c328865d0b16172400b820f0dfe066401e401780e60352003c02f002a1f6401080a50f5e022c00387c5003e021c00b86ff0072031c3c0802d018a079427c8277069a18f200bc015004202943d780070f8a00b4126812d003e021c3ec84df018a079411984f9018e0c6400b4021804202240f74021800e1f1401080390dfe009c01987510a32021c0278043022a012c016808f010a0314261806b012a026a025c47b0042013c08b80fb0c82012c050404f804e1d4401080390dfe001c3e28077005a005400e80c50fb2137c0274021804200be013875080431e0400387c5049a00bc37f851900a2016c0f282330041014600f804d818e021a017c47b0155001e020856d005a03140f280ad00ee007402e804107ca126c3b38007002a00d401783fb004e07bc3ec86ff086a09c43a885190116029427c823301361ebc14680b30b5a13841ca82d10be619742dc88910a16083c225804c809f081404b40458b9a05243204043801a126c084803305fd00f60658148807700343a84037801a00ce00f87508053003437f4023839a07ba00ec00d0dbd004e040809e8023010c02c400980260022006c4e5005a009c0628069001a0074037875480130044004804e801b1394013800d00d201140118755002a1d4c22e84df0936127c279873d003a0184014874100ce02c40168483018a015403881e50cd6038c01e80df0b6a01e413d80328053011406e80f3016200dc3744023801a01a40138755008a0054028849b0ea602c4016849f018a01844d986e901ba06ea006c05b00d203f408087530eaa) (ReplayFast.packedGroup 4 0x3800d000a000c022800b00021e0400481870051002e00380090052000c006801d002a1f6401682cf00310026002800d0006007408e80150fb2005c00680210fa500060138001001e002c00f801b0012004c008400180820002010c0350001007e03280008017002c000401b85120002009c03f000100461fd8000801f0a140004007804e00dc0264003804e00ea000c001004e00da000c027002a010c01d80050002012426f801d040e025c02d4001804e0004015803b000e003400786c1005e007408e801700c6007c00887810006028c0094011823a02d4006869903020d5401680c50a1a079427c823311be16b42d985b90b0e008c10780d70352004200bc5350062016a003c029000e003e0068268800f00ec0008007004a087a001c0f5022a000c02f800f01a5000e00b801b0005007e01c82fe800f00ec0008049003a007c0038021005a031427c823303ca237c28685ad0b62070c0e385b90c4a083c01180470c6600cc09a80508067113c248401f8a6a117400f402b807600ac03f80058002001a001c0ef022a042c01e801700f600140198009000602441724005800a01b40044049801a1f12022c07f0055010e00687d8805f00bc360400980122482002c0a3000900f6078813a803b01dc00e403981ee))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2460265 : (runProg 6 (evenMask 217) (s2460265,get4 s2460265 0) p2460265).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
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
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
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
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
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
  intro h22 h27 h43 h60 h90 h92 h94 h122 h123
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u91 := (R u27 Z1341 27)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2460265 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R u27 Z1366 27) u59 59),Z2613,Z3727⟩,⟨(R u71 Z367 71),Z1732,Z2808,Z3909⟩,⟨(R u7 Z713 7),Z2030,Z3158,Z3997⟩,⟨Z970,Z2330,Z3433,(R Z4111 u60 60)⟩⟩,⟨⟨(R u65 Z65 65),(R u94 Z1536 94),Z2666,Z3786⟩,⟨Z479,Z1825,Z2863,Z3938⟩,⟨Z772,Z2117,(R Z3236 u59 59),Z4050⟩,⟨(R u94 Z1111 94),Z2368,Z3515,Z4129⟩⟩,⟨⟨Z158,Z1563,Z2691,Z3837⟩,⟨Z547,(R u37 Z1880 37),Z2908,(R Z3957 u60 60)⟩,⟨Z811,(R (R u43 Z2191 43) u59 59),Z3295,Z4067⟩,⟨Z1182,Z2456,Z3615,Z4153⟩⟩,⟨⟨(R u71 Z320 71),(R u94 Z1647 94),Z2770,Z3881⟩,⟨(R Z596 u92 92),(R u101 Z1937 101),(R u57 Z2952 57),Z3978⟩,⟨(R u90 Z905 90),Z2260,Z3324,Z4093⟩,⟨Z1229,(R u57 Z2499 57),Z3668,Z1229⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u27 Z1402 27),(R Z2619 u59 59),Z3759⟩,⟨(R u1 Z389 1),Z1755,Z2817,Z3918⟩,⟨(R u71 Z736 71),Z2053,(R Z3182 u30 30),(R Z4003 u22 22)⟩,⟨Z992,Z2340,Z3439,Z4115⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u94 (R u90 Z1543 90) 94),Z2678,Z3792⟩,⟨(R u90 Z486 90),Z1843,Z2874,Z3944⟩,⟨Z776,Z2141,Z3267,Z4054⟩,⟨(R u7 Z1132 7),Z2385,Z3551,Z4134⟩⟩,⟨⟨Z181,(R Z1601 u91 91),(R u37 Z2703 37),Z3854⟩,⟨Z553,(R u101 Z1892 101),(R u57 Z2915 57),(R Z3961 u22 22)⟩,⟨(R (R Z859 u89 89) u113 113),Z2223,Z3301,Z4072⟩,⟨Z1200,Z2475,Z3619,Z4157⟩⟩,⟨⟨(R u71 Z332 71),(R u37 (R u1 Z1677 1) 37),Z2788,Z3885⟩,⟨Z605,(R u37 (R u7 Z1971 7) 37),(R u123 (R u121 Z3036 121) 123),Z3984⟩,⟨Z913,Z2264,Z3333,(R Z4098 u60 60)⟩,⟨(R u57 (R u27 Z1251 27) 57),Z2563,Z3707,(R u57 (R u27 Z1251 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1470 u30 30),Z2650,Z3764⟩,⟨Z453,Z1763,Z2830,Z3927⟩,⟨Z758,Z2057,(R u94 Z3200 94),(R Z4008 u22 22)⟩,⟨(R Z1018 u92 92),Z2345,Z3458,Z4121⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1553,Z2683,Z3824⟩,⟨(R u43 Z497 43),Z1862,Z2883,Z3948⟩,⟨Z788,Z2161,Z3274,Z4059⟩,⟨(R u7 Z1145 7),(R u43 Z2394 43),Z3577,Z4138⟩⟩,⟨⟨Z187,Z1615,(R u37 Z2719 37),Z3873⟩,⟨Z567,Z1905,(R u57 Z2923 57),Z3969⟩,⟨(R (R Z885 u22 22) u26 26),(R u43 Z2228 43),Z3307,(R Z4076 u60 60)⟩,⟨Z1212,Z2482,Z3653,Z4161⟩⟩,⟨⟨(R u7 Z340 7),Z1712,Z2794,Z3896⟩,⟨Z652,(R u101 (R u71 Z1997 71) 101),(R (R Z3104 u92 92) u122 122),Z3988⟩,⟨(R u27 Z926 27),Z2268,Z3341,Z4102⟩,⟨(R u27 Z1343 27),Z2567,Z3713,(R u27 Z1343 27)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u94 (R u90 Z1531 90) 94),Z2657,Z3780⟩,⟨(R u90 Z469 90),(R Z1813 u107 107),Z2858,(R Z3933 u60 60)⟩,⟨Z765,(R u57 (R u43 Z2067 43) 57),Z3220,(R Z4013 u22 22)⟩,⟨Z1023,Z2351,Z3508,Z4125⟩⟩,⟨⟨Z141,(R u27 Z1558 27),Z2687,Z3829⟩,⟨(R u43 (R u27 Z512 27) 43),Z1869,Z2899,Z3953⟩,⟨Z803,(R Z2169 u122 122),(R Z3289 u60 60),Z4063⟩,⟨(R u71 Z1165 71),(R Z2434 u107 107),Z3591,Z4149⟩⟩,⟨⟨(R u7 Z306 7),(R Z1629 u30 30),Z2755,Z3877⟩,⟨Z572,(R u37 Z1913 37),(R u57 Z2927 57),Z3974⟩,⟨(R u90 Z899 90),Z2236,Z3314,Z4082⟩,⟨Z1223,Z2487,Z3660,(R Z4165 u60 60)⟩⟩,⟨⟨(R u7 Z344 7),Z1727,Z2799,(R Z3901 u22 22)⟩,⟨(R u94 Z684 94),Z2022,(R u57 Z3112 57),Z3993⟩,⟨Z944,(R u37 Z2278 37),Z3386,Z4107⟩,⟨(R u27 Z1349 27),(R (R Z2591 u113 113) u122 122),Z3719,(R u27 Z1349 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R u27 Z1367 27) u59 59),(R Z2615 u59 59),Z3746⟩,⟨(R u71 Z369 71),Z1749,Z2811,Z3910⟩,⟨(R u7 Z714 7),Z2031,Z3179,Z3998⟩,⟨Z971,Z2332,Z3434,Z4112⟩⟩,⟨⟨(R u65 Z69 65),(R u94 (R u90 Z1537 90) 94),Z2674,Z3787⟩,⟨(R u90 Z480 90),Z1831,Z2866,Z3939⟩,⟨Z773,Z2138,(R Z3261 u125 125),Z4051⟩,⟨(R u94 Z1113 94),Z2374,Z3521,Z4130⟩⟩,⟨⟨Z159,(R u27 Z1566 27),Z2692,Z3839⟩,⟨Z549,(R u37 Z1885 37),Z2909,Z3958⟩,⟨(R u1 Z817 1),(R (R u43 Z2193 43) u59 59),Z3296,Z4068⟩,⟨Z1187,Z2458,Z3616,Z4154⟩⟩,⟨⟨(R u71 Z321 71),(R Z1657 u92 92),(R Z2776 u22 22),Z3882⟩,⟨(R Z597 u92 92),(R u101 Z1939 101),(R u57 Z2954 57),Z3979⟩,⟨Z906,Z2261,Z3325,Z4095⟩,⟨Z1232,(R u57 Z2503 57),Z3670,Z1232⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1411,(R Z2643 u113 113),Z3760⟩,⟨Z440,Z1758,Z2821,Z3920⟩,⟨(R u71 Z740 71),Z2054,(R Z3183 u30 30),(R Z4004 u22 22)⟩,⟨Z994,Z2341,Z3445,Z4118⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u94 (R u90 Z1544 90) 94),Z2679,Z3816⟩,⟨Z488,Z1844,Z2875,Z3945⟩,⟨Z777,Z2142,Z3268,Z4055⟩,⟨(R u7 Z1135 7),(R u43 Z2388 43),Z3572,Z4135⟩⟩,⟨⟨Z182,(R Z1602 u91 91),(R u37 Z2710 37),Z3861⟩,⟨Z554,(R u101 Z1895 101),(R u57 Z2916 57),Z3964⟩,⟨Z864,(R u43 Z2224 43),Z3302,Z4073⟩,⟨Z1202,Z2477,Z3620,Z4158⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u37 (R u1 Z1678 1) 37),Z2790,Z3886⟩,⟨Z609,(R u37 (R u7 Z1973 7) 37),(R u123 Z3083 123),Z3985⟩,⟨Z917,Z2265,Z3335,Z4099⟩,⟨(R u57 Z1253 57),Z2564,Z3708,(R u57 Z1253 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z1471 u30 30),Z2651,Z3775⟩,⟨Z455,Z1765,Z2833,Z3929⟩,⟨Z759,Z2059,(R (R Z3205 u122 122) u125 125),(R Z4010 u22 22)⟩,⟨(R Z1020 u92 92),Z2346,Z3469,Z4122⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u27 Z1554 27),Z2684,Z3825⟩,⟨(R u27 Z499 27),Z1865,Z2884,Z3949⟩,⟨Z791,(R (R Z2164 u105 105) u122 122),Z3278,Z4060⟩,⟨(R u7 Z1148 7),(R u43 Z2395 43),Z3578,Z4139⟩⟩,⟨⟨Z188,Z1623,(R u101 Z2729 101),Z3874⟩,⟨Z569,(R u37 Z1906 37),(R u57 Z2924 57),Z3970⟩,⟨(R u90 Z892 90),(R u43 Z2230 43),Z3308,Z4077⟩,⟨Z1215,Z2483,Z3654,(R Z4162 u60 60)⟩⟩,⟨⟨(R u7 Z341 7),Z1723,Z2795,Z3897⟩,⟨Z656,(R u101 (R u71 Z1999 71) 101),(R u57 Z3106 57),Z3989⟩,⟨(R u27 Z932 27),Z2269,Z3382,Z4103⟩,⟨(R u27 Z1344 27),Z2583,Z3715,(R u27 Z1344 27)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u94 (R u90 Z1532 90) 94),Z2659,Z3782⟩,⟨Z470,(R Z1817 u107 107),Z2859,(R Z3934 u60 60)⟩,⟨Z768,(R u57 Z2070 57),(R Z3232 u59 59),(R (R Z4014 u22 22) u60 60)⟩,⟨(R (R Z1046 u5 5) u22 22),Z2356,Z3509,(R Z4126 u60 60)⟩⟩,⟨⟨Z155,(R u27 Z1559 27),Z2688,Z3830⟩,⟨(R (R Z543 u91 91) u107 107),Z1870,Z2900,Z3954⟩,⟨Z805,(R u43 Z2174 43),Z3291,Z4064⟩,⟨(R u71 Z1172 71),Z2435,Z3596,(R Z4150 u60 60)⟩⟩,⟨⟨(R u7 Z315 7),(R Z1630 u30 30),Z2758,Z3878⟩,⟨Z583,(R u101 Z1932 101),(R u57 Z2928 57),Z3975⟩,⟨(R u90 Z901 90),Z2238,Z3319,Z4085⟩,⟨Z1224,(R u57 Z2490 57),Z3663,(R Z4166 u60 60)⟩⟩,⟨⟨(R u71 Z362 71),Z1728,Z2803,(R Z3902 u22 22)⟩,⟨(R u94 Z694 94),Z2025,(R u57 Z3116 57),Z3994⟩,⟨Z947,(R u37 Z2291 37),Z3388,Z4108⟩,⟨(R (R u27 Z1363 27) u59 59),(R (R Z2592 u113 113) u122 122),Z3721,(R (R u27 Z1363 27) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u27 Z1399 27),(R Z2616 u59 59),Z3756⟩,⟨(R u71 Z370 71),Z1752,Z2813,Z3914⟩,⟨(R u7 Z722 7),Z2034,(R Z3180 u30 30),(R Z4001 u22 22)⟩,⟨Z973,Z2335,Z3436,Z4113⟩⟩,⟨⟨(R u65 Z70 65),(R u94 (R u90 Z1538 90) 94),Z2675,Z3789⟩,⟨(R u90 Z482 90),Z1839,Z2867,Z3940⟩,⟨Z774,Z2139,Z3264,Z4052⟩,⟨(R u94 Z1117 94),Z2382,Z3545,Z4131⟩⟩,⟨⟨Z160,(R u27 Z1571 27),Z2693,Z3840⟩,⟨Z551,(R u37 (R Z1888 u5 5) 37),Z2910,Z3959⟩,⟨(R u1 Z827 1),(R (R u43 Z2194 43) u59 59),Z3297,Z4069⟩,⟨Z1191,Z2460,Z3617,(R Z4155 u60 60)⟩⟩,⟨⟨(R u71 Z322 71),(R u37 (R u1 Z1666 1) 37),Z2783,Z3883⟩,⟨(R Z598 u92 92),Z1957,(R u123 (R u121 Z3026 121) 123),(R Z3980 u22 22)⟩,⟨(R u90 Z908 90),Z2262,Z3327,Z4096⟩,⟨(R u57 (R u27 Z1248 27) 57),Z2541,Z3689,(R u57 (R u27 Z1248 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1447,Z2647,Z3762⟩,⟨Z444,Z1760,Z2824,Z3921⟩,⟨(R u71 Z749 71),Z2055,(R Z3184 u30 30),(R Z4005 u22 22)⟩,⟨Z995,Z2342,Z3446,Z4119⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u94 (R u90 Z1545 90) 94),Z2681,Z3820⟩,⟨Z493,Z1856,Z2880,Z3946⟩,⟨Z779,Z2143,Z3272,Z4056⟩,⟨(R u7 Z1137 7),(R u43 Z2389 43),Z3574,Z4136⟩⟩,⟨⟨Z183,Z1606,(R u37 Z2712 37),Z3866⟩,⟨Z557,(R u101 Z1896 101),(R u57 Z2917 57),Z3965⟩,⟨Z868,(R u43 Z2225 43),Z3303,Z4074⟩,⟨(R Z1205 u22 22),Z2479,Z3645,(R Z4159 u60 60)⟩⟩,⟨⟨Z334,(R u101 (R u65 Z1692 65) 101),Z2791,Z3892⟩,⟨(R Z621 u5 5),(R u37 (R u7 Z1974 7) 37),(R u123 Z3084 123),Z3986⟩,⟨(R u27 Z919 27),Z2266,Z3337,Z4100⟩,⟨(R u94 (R u90 Z1331 90) 94),Z2565,Z3710,(R u94 (R u90 Z1331 90) 94)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u94 (R u90 Z1527 90) 94),Z2653,Z3776⟩,⟨Z458,(R u43 Z1773 43),Z2834,Z3931⟩,⟨Z761,Z2060,Z3211,(R Z4011 u22 22)⟩,⟨(R Z1021 u92 92),Z2348,Z3495,Z4123⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1556,Z2685,Z3826⟩,⟨(R u43 (R u27 Z503 27) 43),Z1866,Z2885,Z3950⟩,⟨Z797,(R (R Z2166 u105 105) u122 122),Z3279,Z4061⟩,⟨(R u7 Z1149 7),(R u43 Z2401 43),Z3579,Z4147⟩⟩,⟨⟨Z189,(R Z1627 u30 30),(R (R Z2748 u113 113) u125 125),Z3875⟩,⟨Z570,(R u37 Z1907 37),(R u57 Z2925 57),Z3971⟩,⟨Z894,(R u43 Z2232 43),Z3309,Z4078⟩,⟨Z1219,Z2484,Z3656,Z4163⟩⟩,⟨⟨(R u7 Z342 7),Z1724,Z2797,Z3899⟩,⟨(R Z675 u30 30),(R u101 (R u71 Z2000 71) 101),(R u57 Z3110 57),Z3990⟩,⟨(R u27 Z935 27),(R Z2271 u107 107),Z3384,Z4104⟩,⟨(R u27 Z1346 27),(R (R Z2588 u113 113) u122 122),Z3716,(R u27 Z1346 27)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u94 (R u90 Z1533 90) 94),Z2660,Z3783⟩,⟨(R u90 Z476 90),Z1818,Z2861,Z3936⟩,⟨Z770,(R u57 (R u43 Z2076 43) 57),(R Z3233 u59 59),(R Z4015 u22 22)⟩,⟨Z1058,Z2366,Z3510,(R Z4127 u60 60)⟩⟩,⟨⟨Z156,(R u27 Z1560 27),Z2689,Z3833⟩,⟨(R (R Z545 u91 91) u107 107),(R u37 Z1873 37),Z2906,Z3955⟩,⟨Z806,(R u43 Z2183 43),Z3292,Z4065⟩,⟨(R u71 Z1174 71),Z2437,Z3613,Z4151⟩⟩,⟨⟨(R u7 Z316 7),Z1631,Z2764,Z3879⟩,⟨Z587,(R u101 Z1934 101),(R (R u57 Z2929 57) u59 59),Z3976⟩,⟨Z903,Z2241,Z3321,Z4089⟩,⟨Z1226,(R u57 Z2493 57),Z3665,Z4167⟩⟩,⟨⟨(R u71 Z365 71),Z1729,Z2806,Z3907⟩,⟨Z705,Z2028,(R u57 Z3117 57),Z3995⟩,⟨Z950,(R u101 Z2304 101),Z3390,Z4109⟩,⟨(R (R u27 Z1364 27) u59 59),(R Z2593 u122 122),Z3722,(R (R u27 Z1364 27) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u27 Z1400 27),(R Z2618 u59 59),Z3758⟩,⟨Z387,Z1753,Z2815,Z3915⟩,⟨(R u7 Z725 7),Z2051,(R Z3181 u30 30),(R Z4002 u22 22)⟩,⟨Z991,Z2339,Z3437,Z4114⟩⟩,⟨⟨(R u65 Z71 65),(R u94 (R u90 Z1539 90) 94),Z2677,Z3791⟩,⟨(R u90 Z485 90),Z1842,Z2869,(R Z3941 u22 22)⟩,⟨Z775,Z2140,Z3266,Z4053⟩,⟨(R u94 Z1120 94),(R u43 Z2383 43),Z3550,Z4133⟩⟩,⟨⟨Z161,(R u27 Z1572 27),Z2700,Z3841⟩,⟨Z552,(R u101 Z1889 101),Z2911,Z3960⟩,⟨(R u65 Z840 65),(R (R u43 Z2195 43) u59 59),Z3298,Z4070⟩,⟨Z1199,Z2461,Z3618,Z4156⟩⟩,⟨⟨(R u71 Z330 71),(R u37 (R u1 Z1672 1) 37),Z2786,Z3884⟩,⟨Z602,(R u37 (R u7 Z1962 7) 37),(R u123 (R u121 Z3027 121) 123),Z3983⟩,⟨(R u90 Z910 90),Z2263,Z3328,(R Z4097 u60 60)⟩,⟨(R u57 (R u27 Z1250 27) 57),Z2562,Z3690,(R u57 (R u27 Z1250 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1469 u30 30),Z2648,Z3763⟩,⟨Z447,Z1761,Z2829,Z3925⟩,⟨Z754,Z2056,(R u94 Z3199 94),(R Z4007 u22 22)⟩,⟨Z997,Z2343,Z3449,Z4120⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u94 Z1550 94),Z2682,Z3823⟩,⟨(R u27 Z496 27),Z1859,Z2881,Z3947⟩,⟨Z780,Z2158,Z3273,Z4058⟩,⟨(R u7 Z1139 7),Z2392,Z3575,(R Z4137 u60 60)⟩⟩,⟨⟨Z186,Z1611,(R u37 Z2716 37),Z3868⟩,⟨Z558,(R u101 (R Z1904 u69 69) 101),(R u57 Z2918 57),Z3968⟩,⟨Z880,(R u43 Z2227 43),Z3304,Z4075⟩,⟨(R Z1206 u22 22),Z2481,Z3652,Z4160⟩⟩,⟨⟨(R u7 Z339 7),(R u101 (R u65 Z1698 65) 101),Z2792,Z3895⟩,⟨(R Z625 u5 5),(R u101 (R u71 Z1988 71) 101),(R u123 Z3086 123),Z3987⟩,⟨(R u27 Z922 27),Z2267,Z3339,Z4101⟩,⟨(R (R (R u90 (R Z1338 u89 89) 90) u92 92) u122 122),Z2566,Z3712,(R (R (R u90 (R Z1338 u89 89) 90) u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u94 Z1530 94),Z2654,Z3778⟩,⟨Z467,Z1788,Z2837,Z3932⟩,⟨Z764,Z2061,Z3219,(R Z4012 u22 22)⟩,⟨(R Z1022 u92 92),Z2349,Z3501,Z4124⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1557,Z2686,Z3827⟩,⟨(R u43 (R u27 Z509 27) 43),Z1868,Z2888,Z3951⟩,⟨Z802,(R (R Z2167 u105 105) u122 122),Z3280,(R Z4062 u60 60)⟩,⟨(R u71 Z1161 71),Z2411,Z3589,Z4148⟩⟩,⟨⟨Z190,(R Z1628 u30 30),Z2753,Z3876⟩,⟨Z571,(R u37 Z1908 37),(R u57 Z2926 57),Z3973⟩,⟨(R u90 Z895 90),Z2234,Z3310,Z4079⟩,⟨Z1221,Z2486,Z3658,Z4164⟩⟩,⟨⟨(R u7 Z343 7),Z1726,Z2798,Z3900⟩,⟨(R Z677 u30 30),Z2011,(R u57 Z3111 57),Z3992⟩,⟨Z940,(R Z2274 u107 107),Z3385,Z4105⟩,⟨(R u27 Z1347 27),(R (R Z2589 u113 113) u122 122),Z3718,(R u27 Z1347 27)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u94 Z1534 94),Z2663,Z3784⟩,⟨(R u90 Z478 90),Z1819,Z2862,Z3937⟩,⟨Z771,(R u57 (R u43 Z2080 43) 57),(R Z3234 u59 59),(R Z4016 u22 22)⟩,⟨Z1067,Z2367,Z3512,Z4128⟩⟩,⟨⟨Z157,Z1562,Z2690,Z3835⟩,⟨Z546,(R u37 Z1879 37),Z2907,Z3956⟩,⟨Z808,(R u43 Z2188 43),Z3293,Z4066⟩,⟨(R u71 Z1175 71),Z2450,Z3614,Z4152⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z1632 u30 30),Z2767,Z3880⟩,⟨(R Z595 u92 92),(R u101 Z1936 101),(R u57 Z2951 57),(R Z3977 u60 60)⟩,⟨(R u90 Z904 90),(R Z2249 u60 60),Z3322,Z4091⟩,⟨Z1227,(R u57 Z2497 57),Z3666,Z1227⟩⟩,⟨⟨(R u71 Z366 71),Z1730,Z2807,Z3908⟩,⟨(R u7 Z707 7),Z2029,(R u57 Z3118 57),(R Z3996 u60 60)⟩,⟨(R Z969 u91 91),Z2329,Z3432,Z4110⟩,⟨(R (R u27 Z1365 27) u59 59),Z2594,Z3724,(R (R u27 Z1365 27) u59 59)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2460265 ok2460265)
