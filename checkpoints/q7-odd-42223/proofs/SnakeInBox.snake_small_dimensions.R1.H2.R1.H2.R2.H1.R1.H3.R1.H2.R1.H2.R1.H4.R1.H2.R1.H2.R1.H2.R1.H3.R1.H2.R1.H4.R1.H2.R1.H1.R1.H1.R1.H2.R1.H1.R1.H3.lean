import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2446301 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 134152365310100) (lf 9076870068535266164902) (lf 3318163)) (node (lf 927837191354318982) (lf 180325276237892) (lf 16175145169) (lf 475143)) (node (lf 118757524684936) (lf 12544308434414017740820) (lf 1007723) (lf 14227767354)) (node (lf 100617059377319) (lf 123709890928845) (lf 3490073) (lf 139653412798566))) (node (node (lf 4630814725) (lf 66524279136297) (lf 7449960491) (lf 3408231)) (node (lf 46730922074131) (lf 7315529805) (lf 2007251) (lf 16107233392)) (node (lf 4228128799) (lf 1540282755446358038) (lf 208914994790492) (lf 15435874371)) (node (lf 128104447385737) (lf 9371954918371161129118) (lf 3522861) (lf 128104447385737))) (node (node (lf 1368199) (lf 1597507) (lf 7584194637) (lf 3539313)) (node (lf 47830433718291) (lf 1827023) (lf 8121131093) (lf 126454038577176)) (node (lf 6644097059) (lf 123709622493337) (lf 2040033) (lf 15435874383)) (node (lf 1351139265060569100) (lf 15772459235) (lf 3211591) (lf 1351139265060569100))) (node (node (lf 756683911430455428) (lf 55531042086981) (lf 69826438291503) (lf 3441021)) (node (lf 7895918115861830975622) (lf 6107603027) (lf 17114783927) (lf 139649252048936)) (node (lf 15369314469) (lf 9224371956933029675162) (lf 3547567) (lf 125358687682646)) (node (lf 7583703057) (lf 9003074085041039229124) (lf 3277139) (lf 7583703057)))) (node (node (node (lf 1597573) (lf 11437260579666835947542) (lf 128108608659625) (lf 3440993)) (node (lf 114358941221000) (lf 12175328519692063703106) (lf 958547) (lf 1105999)) (node (lf 6107389979) (lf 121510599237829) (lf 8523833435) (lf 15435874362)) (node (lf 127005875364007) (lf 1826911) (lf 3440927) (lf 127005875364007))) (node (node (lf 13221568645) (lf 11585104751532957909034) (lf 16040943843) (lf 3539303)) (node (lf 46730922074117) (lf 100344827939109294114897932) (lf 2023635) (lf 17046757502)) (node (lf 6375596055) (lf 8191327264458147414166) (lf 1720444884832075838) (lf 16643981379)) (node (lf 127554691580040) (lf 1585320401457250336) (lf 3424567) (lf 127554691580040))) (node (node (lf 1677795333) (lf 811075) (lf 132507057873125) (lf 3375481)) (node (lf 47832447049751) (lf 7583965261) (lf 16712114405) (lf 100066832859176)) (node (lf 8338730055520019054755) (lf 1117015867454570648) (lf 3227907) (lf 16643981391)) (node (lf 7449468971) (lf 1876069) (lf 3424585) (lf 7449468971))) (node (node (lf 106501) (lf 125908377182341) (lf 132507192058031) (lf 3359103)) (node (lf 10330320810210796666888) (lf 6107586579) (lf 2039929) (lf 12214460470)) (node (lf 1368103) (lf 6510321755) (lf 3211535) (lf 139652339056726)) (node (lf 3691405331) (lf 9003074083391570215076) (lf 3473749) (lf 3691405331)))) (node (node (node (lf 1597587) (lf 135801968320663) (lf 136905372803301) (lf 3539297)) (node (lf 5570224147) (lf 1925325) (lf 1007667) (lf 14362402902)) (node (lf 6241394715) (lf 8117540287063797563540) (lf 17114816747) (lf 1695939)) (node (lf 1384489) (lf 53332690001951) (lf 3375401) (lf 1384489))) (node (node (lf 7231862348606289805445) (lf 34638576148511) (lf 7584194667) (lf 3211631)) (node (lf 14295408787) (lf 15906611405) (lf 2056371) (lf 10201096216)) (node (lf 14966579351) (lf 9076798001593970114710) (lf 17114816751) (lf 14227767375)) (node (lf 3959775267) (lf 1859683) (lf 3359035) (lf 3959775267))) (node (node (lf 2751602697) (lf 1859779) (lf 131957302001868) (lf 3473785)) (node (lf 118207768879251) (lf 7584096337) (lf 2007269) (lf 11274936360)) (node (lf 6778298403) (lf 6241869907) (lf 3293443) (lf 117661971955796)) (node (lf 91277957943850287122169894) (lf 13134604253569890156580) (lf 3195211) (lf 91277957943850287122169894))) (node (node (lf 1187975) (lf 6912925767) (lf 62129856716849) (lf 3473791)) (node (lf 10330428900450345582600) (lf 14295916691) (lf 206716307144760) (lf 126456051843126)) (node (lf 56628003282983) (lf 6510321749) (lf 3358995) (lf 136354475212896)) (node (lf 1466531) (lf 1612349146651181094) (lf 3424599) (lf 1466531)))) (node (node (node (lf 1409359877) (lf 1107986125593821334) (lf 1117024664621465828) (lf 3424613)) (node (lf 10403111059) (lf 1925315) (lf 13651140117477859147826) (lf 15301927012)) (node (lf 6241296397) (lf 9003002018649834291348) (lf 208915397509228) (lf 15033172035)) (node (lf 10920724719606218145800) (lf 105785658228184424664121374) (lf 3506473) (lf 10920724719606218145800))) (node (node (lf 319495) (lf 69823216672815) (lf 7584194661) (lf 3408241)) (node (lf 14295408773) (lf 778319) (lf 9224480056518695862450) (lf 116558433779736)) (node (lf 6509830169) (lf 136904298930391) (lf 2089209) (lf 15033172047)) (node (lf 3288686629) (lf 7181492323) (lf 3326271) (lf 3288686629))) (node (node (lf 92918464454789) (lf 5167947781) (lf 69826572574823) (lf 3219847)) (node (lf 100615985488019) (lf 101553901350691461298487312) (lf 16712130775) (lf 125355600674856)) (node (lf 11342749859) (lf 14832853203) (lf 3416479) (lf 131955623329876)) (node (lf 7583703087) (lf 128108474425541) (lf 3457357) (lf 7583703087))) (node (node (lf 1302663) (lf 8486466157489704943750) (lf 13577312605488510795824) (lf 10201653272)) (node (lf 119307280490633) (lf 1744981) (lf 16712016089) (lf 548922)) (node (lf 88858040197222780681601030) (lf 6241820749) (lf 3375385) (lf 136354743648356)) (node (lf 1466533) (lf 9076870068535266394310) (lf 3359067) (lf 1466533))))) (node (node (node (node (lf 1106053) (lf 1499191) (lf 9076870067985174806694) (lf 3342687)) (node (lf 1187857) (lf 180324605132808) (lf 1085498367919587536) (lf 1105978)) (node (lf 118757524668552) (lf 102762974726246480931749908) (lf 1007707) (lf 14362001466)) (node (lf 127005875314855) (lf 123160135155924) (lf 3522841) (lf 136355548954736))) (node (node (lf 78582687194285503361908741) (lf 66524279136281) (lf 109412288176133265261609002) (lf 3424615)) (node (lf 5704425491) (lf 7315497029) (lf 2007219) (lf 16643981319)) (node (lf 6375612447) (lf 1540278906820018198) (lf 2089087) (lf 15436636262)) (node (lf 92919873962120) (lf 1843297) (lf 3359023) (lf 92919873962120))) (node (node (lf 1630343) (lf 565315) (lf 893029) (lf 3359091)) (node (lf 30238650343447) (lf 1958095) (lf 958565) (lf 131951596797976)) (node (lf 87650737709102135901454371) (lf 136903762026649) (lf 1974497) (lf 15436734566)) (node (lf 3288719399) (lf 15369789603) (lf 3342663) (lf 3288719399))) (node (node (lf 756688309476966532) (lf 55530505150469) (lf 110620845065368920025317422) (lf 3473789)) (node (lf 7896026205551422750854) (lf 5704933395) (lf 16577781975) (lf 12214288438)) (node (lf 125905424130181) (lf 1810525) (lf 3178761) (lf 126458199326806)) (node (lf 62125695639569) (lf 9003074085041039229092) (lf 3375445) (lf 62125695639569)))) (node (node (node (lf 1204359) (lf 11437233557518980268054) (lf 136905372803303) (lf 3473761)) (node (lf 1204243) (lf 1695949) (lf 958515) (lf 1695879)) (node (lf 14631026843) (lf 119311307415701) (lf 8523833403) (lf 16107044922)) (node (lf 6715398561535624495238) (lf 53332690034775) (lf 3359011) (lf 6715398561535624495238))) (node (node (lf 11074183301) (lf 11585104751532957909018) (lf 16846282987) (lf 3359083)) (node (lf 5704425477) (lf 14832738501) (lf 2023603) (lf 92369177608216)) (node (lf 6375858207) (lf 9076798002144061571222) (lf 1720444884831944766) (lf 16644595832)) (node (lf 127554691563656) (lf 1585320401323032608) (lf 3473719) (lf 127554691563656))) (node (node (lf 2751537157) (lf 1614019) (lf 132507057823949) (lf 3408249)) (node (lf 84023517438318590189256710) (lf 62128917192781) (lf 16712114389) (lf 11274764328)) (node (lf 1351717) (lf 1117015867454554264) (lf 3252619) (lf 16644694136)) (node (lf 4228243495) (lf 13134604257418382426180) (lf 3457353) (lf 4228243495))) (node (node (lf 630797) (lf 954875284410613892) (lf 8855513644349823500462) (lf 3383707)) (node (lf 10330428900450345598996) (lf 102157552558725185994768402) (lf 25233924212) (lf 13893025846)) (node (lf 30239321546787) (lf 6241869909) (lf 3244303) (lf 125359358771296)) (node (lf 3959840803) (lf 9003074085041038983332) (lf 3490133) (lf 3959840803)))) (node (node (node (lf 1597603) (lf 100617260679318) (lf 132506789388457) (lf 3309923)) (node (lf 82814444134824463330082835) (lf 1794255) (lf 811091) (lf 15033171975)) (node (lf 1812111373) (lf 9003002018649834406036) (lf 17114816731) (lf 14227767363)) (node (lf 10920724719606218145828) (lf 69825498701855) (lf 3408169) (lf 10920724719606218145828))) (node (node (lf 1105927) (lf 69823216705591) (lf 7584194667) (lf 3285391)) (node (lf 10268876933) (lf 15906480269) (lf 1859795) (lf 13087473688)) (node (lf 2214846489) (lf 123709622509781) (lf 1148555360443678942) (lf 14228774996)) (node (lf 7181131819) (lf 6913040483) (lf 3391803) (lf 7181131819))) (node (node (lf 2751668233) (lf 1613893) (lf 1957999) (lf 3506553)) (node (lf 100615985504407) (lf 6510223377) (lf 2007253) (lf 13892911144)) (node (lf 2751766533) (lf 6376087635) (lf 3326211) (lf 123159530176596)) (node (lf 16040452263) (lf 107598678076771388835266596) (lf 3244363) (lf 16040452263))) (node (node (lf 1302673) (lf 98531217821735768159698950) (lf 62129722499121) (lf 3506559)) (node (lf 84122774184073) (lf 14698602707) (lf 25233924152) (lf 131953610063926)) (node (lf 56628540153895) (lf 6510321741) (lf 3211543) (lf 139653010145376)) (node (lf 1466515) (lf 1612345298024710182) (lf 3473751) (lf 1466515)))) (node (node (node (lf 4630585349) (lf 135252212498582) (lf 1080992019110461608) (lf 3457381)) (node (lf 7748434236364146507923) (lf 1053962173398220994) (lf 2023669) (lf 15435874311)) (node (lf 1279072873855795220) (lf 1761367) (lf 208915397509212) (lf 15033983072)) (node (lf 10920724719606218129416) (lf 140202833862871) (lf 3522857) (lf 10920724719606218129416))) (node (node (lf 581639) (lf 69823216672799) (lf 7584194661) (lf 3441009)) (node (lf 954846693886673028) (lf 909391) (lf 2007157) (lf 117657945423896)) (node (lf 6509830161) (lf 123709622509721) (lf 2089201) (lf 15034081376)) (node (lf 7315267621) (lf 6913024035) (lf 3350935) (lf 7315267621))) (node (node (lf 92919001325701) (lf 6778691653) (lf 62129856897071) (lf 3375485)) (node (lf 118209782145171) (lf 1008921229322190992) (lf 16712130743) (lf 126455112319016)) (node (lf 125905424130211) (lf 14832853147) (lf 3449251) (lf 136353669906516)) (node (lf 62125695688745) (lf 134706081112293) (lf 3490125) (lf 62125695688745))) (node (node (lf 1433735) (lf 5436399685) (lf 1657386792661942320) (lf 11275395112)) (node (lf 84122707067016) (lf 12544308438262509879364) (lf 1121531563521933528) (lf 1597498)) (node (lf 88859811120685952352403462) (lf 761941) (lf 3408153) (lf 139653278580836)) (node (lf 1466517) (lf 9076870068535266394278) (lf 3391835) (lf 1466517))))) (node (node (node (node (lf 1204357) (lf 34638307581975) (lf 132506789404901) (lf 3375457)) (node (lf 5435957261) (lf 180325276237832) (lf 1007733) (lf 1105987)) (node (lf 3959676955) (lf 12544308438262509764628) (lf 1007675) (lf 15033172026)) (node (lf 100617059360931) (lf 123160135155916) (lf 3375389) (lf 139654083887216))) (node (node (lf 10000343173) (lf 66524279021593) (lf 16040960235) (lf 3457383)) (node (lf 1677893637) (lf 5167947789) (lf 2056439) (lf 16644104312)) (node (lf 6375596059) (lf 1540282755446259734) (lf 69826438225983) (lf 16107044931)) (node (lf 127554691580068) (lf 1585320401457348688) (lf 3359031) (lf 127554691580068))) (node (node (lf 1122313) (lf 581699) (lf 7315693645) (lf 3391859)) (node (lf 47830836387863) (lf 1712209) (lf 958549) (lf 136349643374616)) (node (lf 11208532131) (lf 136904298930329) (lf 139654621692128) (lf 16107044943)) (node (lf 4228259887) (lf 15504007331) (lf 3375433) (lf 4228259887))) (node (node (lf 1155085) (lf 97926681115943859833552900) (lf 110621361578709332567638062) (lf 3506557)) (node (lf 1253401) (lf 6107619411) (lf 16577781943) (lf 12214362166)) (node (lf 15369281669) (lf 53332555817045) (lf 3227913) (lf 131955757547606)) (node (lf 3959873587) (lf 8707908163813707907236) (lf 3391829) (lf 3959873587)))) (node (node (node (lf 1335431) (lf 11437260579666835849238) (lf 132506789404841) (lf 3490145)) (node (lf 1543675923) (lf 1679555) (lf 1007715) (lf 14227767303)) (node (lf 119857371898002) (lf 121510330671253) (lf 8255266875) (lf 16643981370)) (node (lf 8486285992611741450374) (lf 69825498701915) (lf 3227943) (lf 8486285992611741450374))) (node (node (lf 13221666949) (lf 11585104749883086422042) (lf 16846250155) (lf 3441003)) (node (lf 10268876947) (lf 15906480325) (lf 2056419) (lf 100065759117336)) (node (lf 86441664369572614550798358) (lf 9076770979996205891734) (lf 1720444884026638398) (lf 17046683715)) (node (lf 1400875) (lf 15101305049) (lf 3506487) (lf 1400875))) (node (node (lf 22541666230281) (lf 1630403) (lf 131957302051044) (lf 3424633)) (node (lf 84023517546408279781031942) (lf 53331750395921) (lf 2040053) (lf 11274838056)) (node (lf 2751766563) (lf 1794139) (lf 3260675) (lf 17046683727)) (node (lf 7449468967) (lf 13134604257418382426148) (lf 3490121) (lf 7449468967))) (node (node (lf 13691363460) (lf 1026932878448541828) (lf 9372026984762365821102) (lf 3408255)) (node (lf 10330428896601853558792) (lf 14430150867) (lf 206716307144760) (lf 116560447045686)) (node (lf 56627600613411) (lf 761947) (lf 3260687) (lf 126458870415456)) (node (lf 3959840787) (lf 1892455) (lf 3359063) (lf 3959840787)))) (node (node (node (lf 873787397950718084) (lf 135252212596902) (lf 136904835899561) (lf 3375461)) (node (lf 10134659219) (lf 1925327) (lf 811059) (lf 15033491552)) (node (lf 6241394709) (lf 9002984002601856041108) (lf 139654822969562) (lf 14228676692)) (node (lf 10920688686960707141640) (lf 69825364451415) (lf 3424553) (lf 10920688686960707141640))) (node (node (lf 73735) (lf 69823216705583) (lf 7315742821) (lf 3342703)) (node (lf 117108257235077) (lf 663631) (lf 1859763) (lf 10201194520)) (node (lf 6509830175) (lf 136903762043093) (lf 17114800369) (lf 14362001487)) (node (lf 15704899755) (lf 7181475939) (lf 3522875) (lf 15704899755))) (node (node (lf 79790579942186610048679940) (lf 5704884293) (lf 62129856929895) (lf 3539321)) (node (lf 118208171548823) (lf 7583965201) (lf 17114800375) (lf 116559507521576)) (node (lf 6778331173) (lf 104576584825608357357961242) (lf 3350935) (lf 125358553464916)) (node (lf 130853629149350) (lf 13134604257418382180388) (lf 3260747) (lf 130853629149350))) (node (node (lf 1433745) (lf 963883583311200390) (lf 1657386792662171728) (lf 3539327)) (node (lf 119307280507029) (lf 14430134419) (lf 16712130793) (lf 136351656640566)) (node (lf 56628540137507) (lf 6510321741) (lf 3277079) (lf 126459138850916)) (node (lf 12282388643) (lf 1612349146650951718) (lf 3490135) (lf 12282388643)))) (node (node (node (lf 4630618117) (lf 1107986125593821334) (lf 1117024664621465768) (lf 3506533)) (node (lf 1220629) (lf 5436448837) (lf 2056437) (lf 15436144742)) (node (lf 1279072873855795212) (lf 52232641372183) (lf 208915397443676) (lf 15301640259)) (node (lf 92919941079177) (lf 140202699612375) (lf 3391789) (lf 92919941079177))) (node (node (lf 1122439) (lf 11732412989545260630046) (lf 7584194637) (lf 3457393)) (node (lf 1237015) (lf 1712335) (lf 991349) (lf 123155503644696)) (node (lf 53328528744465) (lf 136903762043033) (lf 2089185) (lf 15301640271)) (node (lf 1351139265060618276) (lf 106993846205060452603936802) (lf 3547567) (lf 1351139265060618276))) (node (node (lf 92919001391241) (lf 5704818693) (lf 69826572574767) (lf 3391869)) (node (lf 118209782210711) (lf 1728595) (lf 17114783975) (lf 131952670539816)) (node (lf 15369281699) (lf 16846151899) (lf 3482023) (lf 139652204838996)) (node (lf 3288670225) (lf 128108474179749) (lf 3178833) (lf 3288670225))) (node (node (lf 1433759) (lf 4765294601) (lf 1657386792527724592) (lf 12214255623)) (node (lf 118757524684948) (lf 12544200348022960848916) (lf 2056315) (lf 647226)) (node (lf 100616656707747) (lf 761933) (lf 3424537) (lf 131956831289446)) (node (lf 1351829) (lf 8781695141208057757862) (lf 3211615) (lf 1351829))))) (node (node (node (node (lf 1335429) (lf 11437260579666835947558) (lf 136904835916005) (lf 3408225)) (node (lf 5436088337) (lf 180325276221448) (lf 958563) (lf 1597575)) (node (lf 3959644179) (lf 119311307530437) (lf 8523833451) (lf 15301640250)) (node (lf 127005875298467) (lf 123160135106764) (lf 3522845) (lf 139654620758136))) (node (node (lf 11074084997) (lf 34638576050203) (lf 15906726059) (lf 3506535)) (node (lf 5704458261) (lf 7315628109) (lf 2023651) (lf 17046683655)) (node (lf 4228112407) (lf 9076798002144061571270) (lf 1720444884832075870) (lf 16107724912)) (node (lf 1044928033423917192) (lf 1585320401457348640) (lf 3408183) (lf 1044928033423917192))) (node (node (lf 22541666164741) (lf 680003) (lf 893005) (lf 3252619)) (node (lf 47832447000599) (lf 6510223437) (lf 7852564565) (lf 139648178307096)) (node (lf 12013838499) (lf 1117015867454570708) (lf 3195139) (lf 16107823216)) (node (lf 7449485359) (lf 15772442787) (lf 3408201) (lf 7449485359))) (node (node (lf 139277) (lf 125908377247941) (lf 140203907735783) (lf 3539325)) (node (lf 18143619768329) (lf 5839151123) (lf 16577650871) (lf 13087719478)) (node (lf 1026913085091496068) (lf 6510321755) (lf 3162383) (lf 136353804124246)) (node (lf 3691405347) (lf 9003056068993060733092) (lf 3424597) (lf 3691405347)))) (node (node (node (lf 1335443) (lf 11437260579116744491030) (lf 136904835915945) (lf 3514795)) (node (lf 5570207763) (lf 1794253) (lf 1007699) (lf 14228185172)) (node (lf 2214813717) (lf 9003002018649834406084) (lf 8255135803) (lf 17046683706)) (node (lf 8486322024707295297670) (lf 69825498701911) (lf 3326247) (lf 8486322024707295297670))) (node (node (lf 13221798021) (lf 34638576148527) (lf 1941613) (lf 3457387)) (node (lf 117108257235091) (lf 13758931085) (lf 2056403) (lf 10201022488)) (node (lf 10671579287) (lf 9076798002144061472918) (lf 14093884496544365527102) (lf 17047249022)) (node (lf 3959808043) (lf 1013431976714764496) (lf 3522871) (lf 3959808043))) (node (node (lf 1677860873) (lf 1728707) (lf 131957302051020) (lf 3449251)) (node (lf 100615582834835) (lf 62127843418129) (lf 16443547861) (lf 13087604776)) (node (lf 55528088969251) (lf 6376104027) (lf 3285391) (lf 17047347326)) (node (lf 7449600047) (lf 13134568224772871192612) (lf 3539273) (lf 7449600047))) (node (node (lf 9961593105864873607174) (lf 1630279) (lf 1974385) (lf 3441023)) (node (lf 10330428900450345598984) (lf 14698586323) (lf 206716307144760) (lf 123157516910646)) (node (lf 30239724216359) (lf 6510321749) (lf 3326223) (lf 131956428636256)) (node (lf 1499315) (lf 1612349146651181126) (lf 3408215) (lf 1499315)))) (node (node (node (lf 1089541) (lf 135252212596886) (lf 136905372803241) (lf 3391845)) (node (lf 10403094675) (lf 1794243) (lf 679987) (lf 15301640199)) (node (lf 6241394701) (lf 9003002017000365523092) (lf 1711434936395595868) (lf 14362894422)) (node (lf 10920724715757726105608) (lf 105784551419033653416149022) (lf 3457321) (lf 10920724715757726105608))) (node (node (lf 188423) (lf 69823216705567) (lf 893035) (lf 3375473)) (node (lf 14295441557) (lf 647239) (lf 1728691) (lf 13892780056)) (node (lf 2214797329) (lf 119311441764505) (lf 17114800353) (lf 14362992726)) (node (lf 15704875170) (lf 6778806307) (lf 3277119) (lf 15704875170))) (node (node (lf 84122371432581) (lf 6778626117) (lf 69826572574827) (lf 3187075)) (node (lf 118209782161559) (lf 62128917192721) (lf 16712130791) (lf 123156577386536)) (node (lf 6778298373) (lf 14967087323) (lf 3391749) (lf 126458065109076)) (node (lf 3288719401) (lf 130307766132963) (lf 3342667) (lf 3288719401))) (node (node (lf 1695889) (lf 1035941177349128326) (lf 1657386792662171696) (lf 10200743943)) (node (lf 119307280507017) (lf 14698569875) (lf 16712130777) (lf 139650191573046)) (node (lf 56628540203047) (lf 794717) (lf 3326231) (lf 131956697071716)) (node (lf 12282388627) (lf 128108608413863) (lf 3539287) (lf 12282388627)))) (node (node (node (lf 2483200005) (lf 31339772715033) (lf 7449976939) (lf 3359079)) (node (lf 1677893651) (lf 6241787981) (lf 2007267) (lf 16107044871)) (node (lf 1279072873855746060) (lf 1540282755446358086) (lf 1711434936395595868) (lf 15302418532)) (node (lf 128104447402149) (lf 8265145767599913156766) (lf 3457325) (lf 128104447402149))) (node (node (lf 1237127) (lf 11732696719070832476190) (lf 925805) (lf 3482023)) (node (lf 30238247673875) (lf 1695943) (lf 8121131109) (lf 125354526933016)) (node (lf 1335331) (lf 136904298930389) (lf 2040049) (lf 15302516836)) (node (lf 1351139264657915916) (lf 15504023779) (lf 3227973) (lf 1351139264657915916))) (node (node (lf 684626317392527492) (lf 6778560517) (lf 69826438324327) (lf 3416479)) (node (lf 6715326495144419672198) (lf 5839167571) (lf 17114783959) (lf 136350717116456)) (node (lf 11342749829) (lf 16846119067) (lf 3514795) (lf 123159664394326)) (node (lf 7583703081) (lf 130307497435301) (lf 3211601) (lf 7583703081))) (node (node (lf 1695919) (lf 5436399625) (lf 16175177937) (lf 12214919222)) (node (lf 972861642219094152) (lf 12544308438262509879316) (lf 1040507) (lf 1695802)) (node (lf 127004935774371) (lf 123709890978005) (lf 3473689) (lf 136354877866086)) (node (lf 2007189) (lf 9076843046387410583718) (lf 3277151) (lf 2007189))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x8223c4c3750755 0xfc23c5c321092e 0xc123c6c17708b6 0xc8a17ec2fd0912) (w 0x96c17d4305818e 0x1e4638387010f1f 0x19743c9c65f0c95 0x14643cbc4ed0f2b)) (q (w 0x152432385d28f33 0x17923cdc0010512 0x18fc30d479d8cbe 0x42a585488f3f) (w 0x151c32c85688a97 0x4143d0c00100de 0x47c08d8069020e 0x1e9633585a48f47))) (q (q (w 0x19723d3c66b0c3d 0x157c2f547a98cbe 0x17ae1bb83a68abf 0x155603785550add) (w 0x1254105456f8b86 0x190c24c45c387e2 0x1eb61bd851a8f57 0x1ebe05782f10625)) (q (w 0x190c3d8c66b0cb5 0x1462321c4990a36 0xbb419347b3885e 0x1ede0b983f08f6b) (w 0x193c2f847b9890e 0x16a23dec66f0f77 0x1efe33785a98c9e 0xe9a3e0c3890a4d)))) (q (q (q (w 0x116423b47c3871e 0x1f1e3d386488f8b 0x85a3e4c64f0c99 0x193c33747cb83de) (w 0x19ac33447cd8c46 0x16be2b085ae8cd3 0x18da311c64f0c45 0x1f4629387cf8cd2)) (q (w 0x1ea431c47d388ee 0x1f5e176832c8fab 0x1f6632e865f0c0d 0xd0c27d47db874e) (w 0x13e41ee83148fbb 0x1836307860c8fbf 0xc1e259830707cd 0x17423f0c4ab0401))) (q (q (w 0xa242b487e38cb2 0x19ac2bc47e580de 0x8cc29547e78b4a 0x1fae33586368fd3) (w 0x18123f6c7a50b21 0x1fc629387ef8cd2 0x1bee37d86830029 0x26a30cc64f0c31)) (q (w 0x1ccc04047f385e2 0x12cc18747f58d1e 0x1c5638a80148fef 0x1fe6180879d0c95) (w 0x16723fdc0b10fe5 0x156c304459d8cbe 0x1ff632f86168ab7 0x1e4c30b47ff8c72))))) (q (q (q (q (w 0x198c31f859e8c2f 0x161e2b085868b3f 0x84a3c9c60f0cc9 0x86a400c17d03ea) (w 0x17a2401c2130956 0xeaa402c61b0c7e 0xd1408048078c0e 0x202e1d983d09013)) (q (w 0x862406c17d0345 0x198a407c17d03ea 0x167c28c48118c7e 0x141428d459f8382) (w 0x205622185189027 0x192c275481789fe 0x157432848198ab2 0x207626484fa9037))) (q (q (w 0x13ea40fc3bf07c1 0x604040482189b6 0x187e3f5861e9047 0x6aa3f5c36f0755) (w 0x196a412c1a9028a 0x20a629588278cd2 0x14aa2acc559100d 0x13042774807871e)) (q (w 0x20b627082169057 0xa22417c1610401 0xf0c1f148318ba2 0x20d627382169067) (w 0x146a41bc45908e9 0x8cc10448398922 0x179e32785e69077 0x1244295483d8cc2)))) (q (q (q (w 0x21062858228907f 0x11f2421c4ff0a31 0xecc1e6484585ae 0xc52424c4bf108f) (w 0x1e9432d484b816a 0x1ec63d885b0909b 0xf9a427c0d30101 0x2146267816304d2)) (q (w 0x214e27587950a31 0x18cc2db48558872 0x19ac2f648578ada 0x21660b981968bdb) (w 0x146240bc4c3102d 0x146242dc3cd091a 0x20a628282331052 0xa1242ec173040d))) (q (q (w 0xa4135485f85a2 0x69c1f183e7055a 0xf32430c85102c6 0x1602431c51f091a) (w 0x3ac32988658c1e 0x4bc086486789e6 0xa242a785d4821b 0x153e0a9819a825f)) (q (w 0xf8a2eac17d0429 0x14c07848698812 0x85a436c13910d7 0x96c17e486f81ae) (w 0x432439c37110e3 0x96c1ea40998132 0x21d606b832c821b 0x15fa43bc3b30795)))))) (q (q (q (q (q (w 0xa222bfc5970c7e 0x36c10c45d38ba6 0x21ee16883aa90f3 0xf8a436c0a710d9) (w 0xabc1f4487d880a 0x16563278594855f 0x185e27586171091 0x26a424c1830429)) (q (w 0x15742cb487f81a2 0x165e40d85968abb 0x1ba40dc2530505 0x15842c145698ad2) (w 0x15f6327857c8ac3 0x160e26184390a31 0x186a2c0c7930b01 0x4e41d5461b9022))) (q (q (w 0x204630d83ca8f27 0x822440c27107e5 0x1f5423e4883818e 0xbfa443c519110b) (w 0x131428f8889907a 0x21de12d88769117 0x2fe06180bf0f41 0x191c2a4809f0001)) (q (w 0x223624782fe8a93 0x1314447c36f05fd 0x224e30d83cc9123 0x130c24884950a3e) (w 0xc442508318912b 0xc6630483aa8623 0x134c10084b70629 0x22662598402912f)))) (q (q (q (w 0x226e448883d0a35 0x85c0ce849b0401 0xb4c14242138426 0x19ac2d2820a913b) (w 0x20e624588388b4b 0x146a2ebc5d70511 0x2286282889f86ee 0x147416885590cb9)) (q (w 0xcbc17983a08ab3 0x156c2f842f3865a 0x17122f8c3a70ab7 0x228e140831f0bda) (w 0x119c1fc48a584e2 0x191c2b248a789ba 0x22a606380ec8acb 0x14aa2dfc6470b7d))) (q (q (w 0xe2c18f48ab89fe 0x1a0c04048ad85ca 0x229e1df88a6915f 0x13fc458c7970a35) (w 0xe1c14783829167 0xe1e1df83f88707 0x22d6221843f0eed 0xf9245bc2df0645)) (q (w 0xbea1f2c3eb093e 0x19842f2851b091e 0x1934325864f0cbe 0x17963cb852087d7) (w 0xd661ac8357064d 0x208a326c0bd01f5 0x208e10b821501a6 0xbfa32ec8190cb9))))) (q (q (q (q (w 0xe3c381481985be 0xfca45cc7050e1e 0x18cc2b6431d863a 0x8fc42b806e8adb) (w 0x22ee27f851a90af 0xca619484a9065d 0xcbe1d2827b063d 0x22ba45ec7950a2d)) (q (w 0x222428d48af8dfe 0x139c06e8216917f 0x174432c86309183 0x1eaa2e8c28908c6) (w 0x36c10b47ab8cd6 0x13fc3cb85169187 0x23161e181488f2f 0x16d22d8c66b0b61))) (q (q (w 0x78c3f245b58b7a 0x231e23a847d08ae 0x17f22a3c5470001 0x1ba144c2890fc6) (w 0x31c190456d8ada 0x223428d47e385be 0x232e1d983f09193 0xf403148cd88b2)) (q (w 0x9de126827680c7 0x9e213ac24d04e9 0xb041cf4279849a 0x11b6161846c873f) (w 0xe82136c24b04d9 0x1040c743a18582 0x62e020818a831f 0x632235c2c308d5)))) (q (q (q (w 0xfc06f418d8082 0x38e01f80e281bf 0xb6a070c03f01c1 0xf402f42bd857a) (w 0x18601e806080bf 0x1f2a135c24b04d5 0x132c3ee42db89b6 0x32e01b80ca8f97)) (q (w 0xb62066c0370199 0xec13942d9856a 0x15601a805484e7 0xe62132c24304c9) (w 0xae41cb43998572 0x118e15d8462872f 0xef2232c2bb08c9 0x91c17543bd8492))) (q (q (w 0x5e601c817885d7 0x202a0bdc03902f5 0x79441d480b897e 0x233e25f84ea9077) (w 0x13b2086c4c70219 0x12f445948d1897a 0x1f7e26587de9167 0x17423cbc4bd0f2d)) (q (w 0x13141f545d18576 0x2156261885487d7 0x2fa430c00910c1 0x154c00040bf806e) (w 0x15362a680008aa7 0x8a000c5510001 0x15ac03740238aae 0x1be2b3806e8aa3))))))) (q (q (q (q (q (q (w 0x4b2049c5710125 0x162c0a1412d8b12 0x7462d181d08287 0xaa22abc5db0551) (w 0x178417542a98bb2 0x159e2fd835485d7 0xef21aac5f906a9 0x18bc21143bd8c26)) (q (w 0x15c631584228ad7 0x1262211c62d0845 0x19ac04944998c8a 0x50e33581428127) (w 0xd520e8c66b03a1 0x19ac2b843558cd6 0x162631f85ca8ae3 0x18f22c5c63f0c49))) (q (q (w 0x18fc15445a38c7e 0x15ae31f856a8553 0x17d22e5c60f0b99 0x183c2ab45cd8c1e) (w 0x16ce32f85b28aaf 0x159a011c65f0045 0x197c24c45678cbe 0x172632785c88933)) (q (w 0x166a2d0c5bd0b41 0x195c037459b8b7a 0x151e32c854680df 0x16322dec6591061) (w 0x18cc2a6458d8c8e 0x630080008a9b 0x163a2bbc5bb0aed 0x16ec2dc458f8b76)))) (q (q (q (w 0x154e2dd85528b73 0x52128c2510029 0xa3400a424b8496 0x93e1278014851b) (w 0x5214cc2990029 0x93400a42418482 0xa5e14b8014849b 0x522ddc7110029)) (q (w 0x1cbc00a45d98d9e 0x178638f80148bb7 0x522fac7230029 0x1b9c00a45f98e2e) (w 0x180639580148bf7 0x52307c6b30029 0x1c9c00a46138e36 0x46008829a802b))) (q (q (w 0xa6a004c0090535 0x1a1c14d40138026 0xadc12282728537 0x16ee34585ba84e7) (w 0x9d213bc2bf04ed 0xafc13c4275857e 0x906342824084f3 0xa6a126c0430499)) (q (w 0x19ec2ec429b8d16 0x176e35485da8bb3 0x17d22f0c6990bc1 0x1a442fc45f58d3a) (w 0x189634787148bf3 0x18022fdc67f0bf5 0x19e430746018d4a 0x184e34a86128c1f))))) (q (q (q (q (w 0x13aa00ac6a10029 0x92c18b462b897a 0xff425384008c5b 0x128c25b831687fb) (w 0x18ce26783e88c5f 0x9da31ec0af10fd 0xcae194832b09c6 0x127624e84af0625)) (q (w 0x12be0f2816f040d 0x9aa31fc1550335 0x19161f383e3055a 0x9ca323c407077e) (w 0x65a2b7c2b70ade 0x662327c16b029a 0x195e05f816f03ae 0xc6232cc1df08f9))) (q (q (w 0x20ea18cc2d10afa 0x2fa32fc0ed0fce 0x6bc3d0466b82d6 0x12be11784ae8d0f) (w 0x19aa347c5ff072d 0x6cc2e8466b82de 0x12c0a980228d2b 0x8e055806904ba)) (q (w 0x4e41b8831910d9 0xb2e16587e484bb 0xbfa18cc59b0b9d 0x19c0e045cf85c6) (w 0xeec0a146b383ba 0xba404941438362 0x6cc2eb854b017e 0x1ac03482270362)))) (q (q (q (w 0x15440f281c1037a 0x24e118822f0aaa 0x66a113c8990661 0xe4c3f242e980a6) (w 0x172433746cf871a 0x1c461d983f28dcf 0x14a238ac5c90c75 0xb1c367471788b2)) (q (w 0x1ef418f471b85a6 0x11b2391c5270e3f 0x1c9e1fc83ff03a6 0xf8a395c50b0e2d) (w 0x201a397c3bf080e 0x29c44747e78a16 0x3741d083269063 0x1ffe3ff847681bb))) (q (q (w 0x11aa43fc09501c1 0x5541e6488f884a 0x15ec3ce88709133 0x171e3fe85c68af7) (w 0x29c1b8857b10d9 0x9bc22983f88af7 0x37606e832c90db 0x1bde26a84db0ded)) (q (w 0x8760b480bd0439 0x1f4a438c7cf08ed 0xd9417f47d388b2 0x116429348d385c2) (w 0x235e0f7821491ab 0xfba46cc3930add 0xfea46dc6710b16 0x94c01848dd88a6)))))) (q (q (q (q (q (w 0xc608f82fd00ca 0x19612382490f55 0x237e15d82b90a4d 0x238609081230a55) (w 0xb841b2838d06a9 0x238e0ef819886cb 0x662472c2d108f5 0xae41d448e780a6)) (q (w 0x94425c48e9856a 0xa7417e48eb849e 0xd4077429d853e 0x7943724035806e) (w 0x14c0cb406580ca 0x53e0a783cc853f 0x23b611d82390ad1 0x23be19080bd042d))) (q (q (w 0x23c6026813701e1 0x822479c4e111ad 0xf0c1f448f58462 0x81c335820891ef) (w 0x5340b5819291f3 0x153e023854e91f7 0x11d20a7c3b7029d 0x17ea47ec2b50576)) (q (w 0xae41d248ff83e6 0x10fc28c4901856a 0x241622b85289207 0x241e34987190fc9) (w 0x1ea428284bd0a31 0x14a2484c4f30c96 0x1ea43d6490b8466 0xdbc459490d8c96)))) (q (q (q (w 0x141425e890c921f 0x61c1fd490d8c56 0x152a488c4e5078a 0xfca489c5d3076e) (w 0x30c47a49158926 0x71c2e848f583ca 0x1eb628287ac922f 0x24660e681c70325)) (q (w 0x246e28284bd113d 0x13aa48ec63108c5 0x12f4429491f8f92 0x248e1da88989243) (w 0xbea483c739120d 0xbf2492c6610bce 0xd92493c6610bce 0x12841f043658212))) (q (q (w 0x8c411785508943 0xa1c2e486608463 0x13141b782d10a2e 0x78c22c88d89253) (w 0x11f423a83a503b6 0x17242d1860d10be 0x145c33086630cca 0x1efc44141db85a2)) (q (w 0x217e11981e50fce 0x10e4029825b1251 0x24a609c87ea91b3 0x4cc08d492b85a2) (w 0x7c4300492d820a 0x1f64495492f83e6 0x24c626287ad1257 0x1db2499c1ef0401))))) (q (q (q (q (w 0x1fc41d249358a82 0x10fc0ef88868fe3 0xf2c24982fa926f 0x24ee0e9818a9273) (w 0x24f626b83ff07f2 0x2fa49fc4431131 0x82c0cc815303ba 0x14c0b988590c9e)) (q (w 0xdec49387ac9283 0x1f92493c4c5014e 0x234e17e88d304aa 0x149a4a1c21f10bd) (w 0x17b4334831f10da 0x25163ea847490db 0xe3c29349478a32 0x1e7c33185189293))) (q (q (w 0x253649f84431297 0x11da2bec57d0c11 0x253e42186098faa 0x1f3e29387cf08e9) (w 0x12341e585c7050d 0x131421c88d904b6 0x25022e3c2d100a6 0x17c43f148d9843e)) (q (w 0x79c0f485468be3 0x31406087a083cf 0x7d40fb824a8183 0x25060f78218818b) (w 0x213a491c4351245 0x213e10a82170312 0x11e02380a501e1 0xc4c4a8c02d04d9)))) (q (q (q (w 0x25562c585aa92a7 0x1ed24abc3ed0835 0x1eb24acc4d9066a 0x1314053837b1112) (w 0x49c2ba80ca9113 0x256e10582070a9a 0x92a4aec5050dc5 0x14fc385495f84d2)) (q (w 0xe9a4b1c43f12c3 0x12dc18949659172 0x1c2c16888a492cf 0x22e426b853f0e12) (w 0x34429c87cb0e06 0xc5407e825307ba 0x1c1409c86af0686 0x12f438684bb0912))) (q (q (w 0x5940ae86fb05e2 0x1c1419a8964914b 0x1c2445c87d292cb 0x259440e84d709b2) (w 0x14740ef86650c1a 0x14fc4b1870f0e16 0x22941bb87df0a72 0x1c3424285410e0a)) (q (w 0xbc40b086cb097a 0x22960b2815d0df6 0x259605e83890655 0x15624b4c3bf07fd) (w 0x14fc1bb870b087e 0x12141a186af0272 0x257a2acc4bd0e1a 0x80444b81f303e2)))))))) (q (q (q (q (q (q (q (w 0x1a0c3828559112f 0x225a2acc4bb114a 0x1a0c4528559067e 0x156625e870d0976) (w 0x3ba305c5890c15 0x15fe029819b0afe 0x1564452c4c30e0d 0x257e2e686268ab3)) (q (w 0x15644b5c4c50e01 0xddc2a087048ab3 0xc8c2f787a90a3a 0x1c2438180c704e2) (w 0x208426b84d90dc6 0xf9c217830b09f6 0x1abc37d83c307c6 0x1c0405b80b10172))) (q (q (w 0x12242428161098a 0x3aa4b6c5590976 0x25b4452496f8272 0x25b420a88a492db) (w 0x17560f885d4914b 0x22944b6c4bd0e19 0xf0c0ae83e6914b 0x130c38087070616)) (q (w 0x25c62ac84bb098a 0x1164105895507e1 0x1c0c10f80c702e6 0x136438786e30e12) (w 0x121c26a84db09ae 0x25ce45286cb0916 0x1c2c4b9897109f5 0x12ee4b684bb0a7e)))) (q (q (q (w 0x1abc4b580b70ab1 0x9c438144bb8976 0xe243d3895907de 0x77c23b87d30c6e) (w 0x121c2428459087e 0x229436584c50e02 0x25c629c870e914b 0x1c2413b870b114a)) (q (w 0x130c38384070822 0x12ee4b684bb0d06 0x156405880b90df5 0x1e4425dc96b0976) (w 0x25222acc2df05f2 0x1734337831f091e 0x22961f786270c46 0xfba4b5c4590fe1))) (q (q (w 0xbc135461f8c3e 0xc84247880692db 0x25d624983d292e7 0x31c44184970641) (w 0xb2e16b82ca92ef 0x3fa16bc5090a4d 0x25e605a83150052 0xca24bdc49307dd)) (q (w 0x95c140497d817a 0x25fe1c786cf0ade 0xc3a4c0c5090fc9 0x182c140498385da) (w 0x260628389808c17 0x1cbc4b6c96d07c1 0xbcc25b88c0930b 0x19bc4b94987865a))))) (q (q (q (q (w 0x25ce2d685a90b9a 0xc9c098809501bd 0xb441d44989865a 0x14e413b89869317) (w 0x136c37f86830a82 0x1b9c4a4498d867a 0xb4422c84ff050a 0x14e402287050e1e)) (q (w 0x13e413881010a82 0x1b9e1f6898d0e06 0x9c44a487bd0649 0x2f406b87031172) (w 0x14e4373870f08b2 0x22f427546e78746 0x1c124a4c48d117b 0x1c2c26d84fb0dce))) (q (q (w 0x263e2ad831e8dcf 0x1b9c4c8c4ff12e1 0xd9c46346e78a7e 0x262c1d2812106e6) (w 0x14e438788b9100e 0x71c33485a30c1a 0x221c32d86630cca 0x1be437e8519128e)) (q (w 0xb4438184bb0d02 0x1f641d243678e0a 0x26441b343738a2e 0x1c2c38386cb0872) (w 0x1c242058407081e 0x1b9e26d84fb0dce 0x261c4c683f70435 0x35c26d86ff0a72)))) (q (q (q (w 0x21d425b82168437 0x86c37343f781ae 0xbea10dc4db09f6 0x17b42f3860d065e) (w 0x146c32d86610cca 0x12ec38788b909fe 0x1c0c16f870506de 0x261e13882848dcf)) (q (w 0x1c242ac83bf10d9 0x181430384590f3a 0x13fc16883a50fe2 0x14fc38788b90e16) (w 0x1c041b782df0a72 0xcf427c83430e06 0x86e26d87050436 0x156638b87cd07e9))) (q (q (w 0xa0210dc5410435 0x24ac28d47cd84aa 0x12ec29c870f09fe 0x1abc2a0870506de) (w 0x10e4443498b8436 0x10e41bb81da931b 0x13fc25d86810e0e 0xa1a0edc6cb0e1e)) (q (w 0xc3c33982530b96 0x3741c483570a4e 0x1c2413b84590f6a 0x1b2c02981db080e) (w 0x13fc10d86af0d06 0xcd427d82d105da 0x1c1429c870f09b6 0x1f420edc7030a82)))))) (q (q (q (q (q (w 0x11643da88370712 0x1c1c38482770872 0xb440ed8415081e 0x136c341833509f6) (w 0x1c3c27f85410e0a 0x251a0edc7030a72 0x1c023e8c43908b2 0x76e4b081db1316)) (q (w 0x17aa200c40f0801 0x1994306898b8272 0x1abc25d843f0a32 0x1c1429f870b0436) (w 0x76c18d85411172 0x76e29c870f09fe 0x146a10dc2d1106d 0x1f6c28d49918fb2))) (q (q (w 0xb7c1b7889a8fb7 0x117422b87e49137 0x10c428085189327 0x76e26681da932b) (w 0x19841e5848d0a2d 0x1e442f485e70f3e 0xf2417c84bb06de 0x14823c8c25b0872)) (q (w 0x265e0ef8885910a 0x24da4ccc3771109 0xdec445499b85a2 0x17a24cec2df014e) (w 0xe2c3f2499f8b16 0x263c1d2438b8722 0x1c2c168896a931f 0x1c3c45c84ff0a7e)))) (q (q (q (w 0x150429c87050636 0x22e62a0870506ee 0x20722acc4590ab1 0x19124b5c4d7080e) (w 0x24f41a18007028a 0x101c1df896b07fe 0x25824d0c4d70992 0x1c043c8c2df0f22)) (q (w 0x1c1c1a283430e0a 0x1e463c887049347 0x10e438784ff06cd 0x132c27d840b0e16) (w 0x268c38387910e02 0x1a0c18d82751342 0x1c2426b81db0322 0xd9e2a085391172))) (q (q (w 0x239411c81e30d9d 0x19a42d187170a4e 0x196c3318431087a 0x13fc168851b128e) (w 0x1f5441b443188b2 0x1c3a341c4ff0a2e 0x1c2438585390862 0x1be437e84070822)) (q (w 0x76c37184bb0d02 0x1c141bb84d909f6 0xd9c381833d0a82 0xb4421c899683b7) (w 0xddc0ed87070976 0x258435785410e0a 0x140c28d41db899a 0xb4421f883686cf))))) (q (q (q (q (w 0x14fc2a0870b0e0a 0x1bf626b87090863 0x13ec218840f0e11 0x1c02218c4cd0dfa) (w 0xcf41a283430dce 0x1bf620a881c8dcf 0x210c33185a30861 0x12ec38786e712c6)) (q (w 0x124c40844318a72 0x10c436546e78a42 0x1c5a0edc6af03b6 0x79c1054431904e) (w 0x11f438a82868e07 0x28405485468e2b 0x204643885288f23 0xc4c40ec3570741))) (q (q (w 0x25643eb89890262 0xbb419a84cb09b2 0x14ac3f783a6906f 0x82c24a83f28fdf) (w 0x17dc2f985af0b16 0x82c4aa83f290e3 0x21c419184970926 0x145a45cc0c704e2)) (q (w 0x149c3874955887e 0x5bc0b587a092c3 0x103c13b883682df 0x136419a84fb0a72) (w 0xdec40c47a18996 0x265e2218706906f 0x1c2a4d0c6051315 0x10dc28c49a3887e)))) (q (q (q (w 0xcd418945018a02 0x13ea4d2c4cb05da 0x258c42149a7866a 0x21ea4b1c4bb0f52) (w 0x14fc385813906ee 0x258c30385410e0a 0xfd20edc97103b6 0x60446b46078f8e)) (q (w 0x258e48a831e90f7 0x193604e80450c99 0x1542453c405114d 0x1394427458d8b1a) (w 0x64c2cb84f0909f 0xd9e1b683668b2f 0x1f5a449c893102d 0x25c606b84e7066e))) (q (q (w 0xe92489c3b51225 0xe341d349a985a2 0x223428b436986d2 0xbdc04b8360911b) (w 0xabe15982ae812f 0xace0c584e50319 0x229424684930e45 0x235a17bc271071e)) (q (w 0x7dc43c43618306 0x21e627f889e8e47 0x40244fc3770fb5 0x15c2452c0fd004a) (w 0xc0a238c2cb08e2 0x85a181c2470486 0x10e4421457181b2 0x8cc10749ab8986))))))) (q (q (q (q (q (q (w 0x1e9c46549ad83ca 0x205a465c4590cb6 0x160407449af8f52 0x15c62b880808b03) (w 0x15c2465c8cb0a2d 0x1efc403457183ee 0x1efe0638233135a 0x1ea43d6c4c50f59)) (q (w 0x26ce29f87589363 0x1e124dac53f0edd 0x232a4dbc5390a7e 0x226a465c43909fe) (w 0x10e4423489b898a 0x130c3ed49b98986 0x205a3edc13906ee 0x26ee4dc86190cc2))) (q (q (w 0xc4c18780b10495 0x26fe29f8014937b 0x1d924e0c2330e55 0x14fc3be49c38a7e) (w 0x22fe26288be938b 0x253a4e3c0a706f6 0x1f9a4e4c4c30872 0x58c0d547e78466)) (q (w 0x27363ea85169397 0x222a4e7c1830431 0x121428e49d18a0a 0x245419144858a42) (w 0x148625983168a3b 0x245621c894b1371 0x274e1f9895f0645 0x8024eac48d091e)))) (q (q (q (w 0x1f6424249d78296 0x1f6609c83770756 0xc5418982ab04d9 0x276630d84848557) (w 0xc4c12983630796 0x57c12749db862a 0x12dc10049dd82b2 0x21da4efc2f113ba)) (q (w 0x2786261836f13b2 0x21da4f1c50503b5 0x187c23a4877898e 0x179c30c893893cb) (w 0x1f6249cc51f0cc2 0x173430e49e785a2 0x27ae21c89e693d3 0x108e22a81b30845))) (q (q (w 0xf424f6c4ff0a4d 0x1e6a4f7c25b098e 0x220212fc25704be 0xb4c1d448818766) (w 0x269e26589a68753 0x57c49980250355 0x36c19849f1899a 0x13644d349f385ea)) (q (w 0x26be4d7866c934f 0xbda395c8270e55 0x254418749f588b2 0x25461478357134a) (w 0x9d2460c8c10101 0x10944c242758086 0xefc1fc87270522 0x27de3fe89b8930b))))) (q (q (q (q (w 0x115c22e813d12fd 0x168c30684750756 0x198c33283930b92 0x10e428b83730cc2) (w 0x18024bfc2d109fe 0x126c1f149f983ee 0x25ec19149fb894e 0x9c44bdc5ed0f4e)) (q (w 0x1d6c176876693fb 0x11c6239847093ff 0x31c36380af01f9 0x13643b486f7017a) (w 0x5cc45c447389aa 0xaaa500c21f1173 0x10fc4f34a03816e 0x1b1c29f8785140b))) (q (q (w 0x279c3c24a07816e 0x1b840b0853f116a 0x5841554a09843e 0x282e254849b0686) (w 0xf4c506c61b0a3d 0x1c521e9c3b30986 0x77c1688103008a 0x94c50586e1136e)) (q (w 0x28243638343062a 0x281c24d84ab0402 0x135437b85410ee6 0x10fc4db47158952) (w 0xf4a38ac7151413 0x123c18243d393c6 0x211c30a894b0bda 0xc541a186c704e2)))) (q (q (q (w 0x126c26183d304a6 0x135c3c086f70952 0xc1626a84d90ed2 0xf4e1a188b90d8d) (w 0xc8c32d84970b49 0x11cc1388871090a 0x1b842ed817307a6 0xc143bd816102ba)) (q (w 0x52c1bb84d70f02 0x15043b98a070402 0x135437b84d90ed2 0x282438a849b0956) (w 0xa061688280860b 0x1f82239c0c712dd 0x87c1e945a58936 0xd0c363815f0dc2))) (q (q (w 0x126c017802b062a 0x135c3c086f70952 0xc1426a84d90ed2 0x12ac05c820087a7) (w 0xc161e983050936 0xf4e059815f0401 0x1acc064845b0ad1 0x168419183f50a8e)) (q (w 0x199c2f687a70286 0x222c28f80ab0cb6 0xdec0b982df087e 0x26dc28281e5098a) (w 0x5942ed808b0e1e 0x1a9c39686f702ba 0x1da426b87810e9a 0x1354182875d09b2)))))) (q (q (q (q (q (w 0x16c0d546a78296 0x126c25386448e2b 0x1140d386e08fc3 0x1c44141816902e6) (w 0x178c2f487a70b12 0x1dec263825b0602 0x80404e80b30fc2 0xb7c37b849b0956)) (q (w 0x1d7426b878104e2 0x135426c8769060a 0x11404e80fe834f 0xc8c1418301017a) (w 0x18742f685cb0abe 0xecc12d83d10c2a 0x11613882df098e 0x1dec0b086a70dc1))) (q (q (w 0x9c40d3814b008a 0xc143ae84d70f02 0x1b1c27b84d90ed2 0x267c18041a789aa) (w 0xb7c138825b07e6 0x69a180c3b3098e 0x29c3ae41a789ea 0x69e26a81a7060a)) (q (w 0x1c3c21f837b13a1 0x13643b482df136e 0x69c26a83050eba 0xc160ed870c834f) (w 0x9e213bc04304ed 0x132439742798086 0x1356266893287a3 0x26d227ac4cd1041)))) (q (q (q (w 0x139c4f946a78a82 0x1c3627387228def 0x15ba17ac2f50c79 0x135c200403b8076) (w 0x15be1df887c8803 0x50a31ec4e710e9 0x143c1b2414383d6 0x143e261893e86cb)) (q (w 0x225a06ec4e701b9 0x121c4a44723899e 0x15c600585708e5f 0x1efa3f0c4d31379) (w 0x130c46547bf8a16 0x21d6261891490e3 0x2532367c2b90d9d 0xdc060487d8986))) (q (q (w 0x5be01c816e8183 0x26321c5c2b90715 0xad416548978986 0x22e615d89928597) (w 0x1c6a465c4c51119 0x90c12f471b8572 0x2456262893884bf 0x23e249cc4c91309)) (q (w 0x130c4ed48f9843e 0xc0e18188d2927f 0x231a238c2b508e1 0xa4422848c791fa) (w 0x1834197444d889a 0x19842f382fb0cca 0x196c2f682df071e 0xdbc26284ff0a36))))) (q (q (q (q (w 0xd86272836088a3 0x24e2323c4c90c8d 0x12cc25048d389ae 0x23760b488dc8943) (w 0x4c4155800501bd 0x1617687b51312 0xfca06fc83f10b9 0xa5c28a48fd890e)) (q (w 0x22fa49cc8eb0532 0x3324a4c37b05be 0xf8a4a6c56d0aea 0x1ea446544498892) (w 0x96c48a48cb8f3a 0x894364496f8886 0x13602680ee930b 0x73c293498d827a))) (q (q (w 0x7c447f49938a56 0x110c0aa859e91ff 0xdbc17e459f8986 0x22f61b788bc933f) (w 0x11da4dac795102d 0x11643ff49bd8c76 0x28605085ce8fff 0x22722e7c233040d)) (q (w 0xcf413a489d80a2 0x276e21c83d493a3 0x1e0a4f1c4ff100d 0x81a4f9c7790872) (w 0x71c0ca4a07892a 0x1ffc4234a09839a 0x131426187548fff 0x283e4d382749417)))) (q (q (q (w 0x89a508c3430205 0x1974421422789c6 0x28560b081a49427 0x135c1c34a178826) (w 0x1d1a1c3c2bf0586 0xfe40c74a198a7e 0xb0c25a81ef03e2 0x284a03fc2bf00fe)) (q (w 0x2dc391418f897a 0x2876046820a9437 0x192c50fc7a910f1 0x288e39d8a2189d6) (w 0x13ac32587a91175 0x150c511874e944b 0x22ca3a3c7470a76 0x1d1c3a54a2386ee))) (q (q (w 0x173e0f285ce8e8f 0x8324dac9b509d5 0xbc1364a2782e6 0x21ba514c31707ba) (w 0x12f43a3486f89ce 0x2f419247478e96 0x1d1e50c87469457 0x145a1c3c407070d)) (q (w 0x10e450cc2fb107a 0x266a516c4c504b6 0x28c639f8a2f8986 0x1d1c1c387c50e85) (w 0x121433185a31462 0x1d1c0ef843f06ee 0x1d3c27f85410e76 0xbc412747c58a72))))))))) (q (q (q (q (q (q (q (q (w 0x1f7c0ae81651463 0x2dc1a187cb0e46 0x5ee2c6817a8fbf 0x1414519c43f10a5) (w 0x1d1c25e86ff146b 0x12123e2c7c50e96 0x228251bc43d06fa 0x28e6278864b0f52)) (q (w 0x121251dc5051205 0xcf4194443d887a 0x28fe138831e947b 0x7cc03f88610b75) (w 0x105410084b503e2 0x16ee3e286d302c2 0x1d3a369c7c50da5 0x27c449c47c58a72))) (q (q (w 0xb6c2ea81ef012a 0x148c34582330dd6 0x24e636984cd0dfe 0x27ea4f8c3770909) (w 0x11bc14a828b089e 0xa2e36981610e8e 0x1ea44f8c43f13e1 0x1c5c521c66d1483)) (q (w 0x16ec2a089390e76 0x1d0c3a784ff0516 0x1d1c20a83870a72 0x17a145c4cd0da6) (w 0x8040d5802501f2 0x1b4c26684fb00ee 0x1dc03f81a480ef 0x8cc21840778da6)))) (q (q (q (w 0x141426184391086 0xb442a0873a80ff 0x14e43a78459128e 0x141403b840f0e86) (w 0x1d1c21c86d30dfe 0x1de145873f0986 0x1cfc3a389bb0f89 0x1d3a1c3c14b0516)) (q (w 0xfe429c83b11126 0x52c1c38743081e 0x1b4c15f82c300ee 0x1cfc26187470872) (w 0x1fc37f40778516 0x69c26d87430dd6 0xa2c39f807709ae 0x131434140778e8e))) (q (q (w 0x1baa03fc2d106de 0x2f40b482051006 0x19a44fe83f50e2e 0x9c427586490f4e) (w 0x1dc3a584ff097a 0x1d2a145c74708b2 0x1b4a1c3c0770c56 0x1ecc4fd443182c2)) (q (w 0xefc20483f90862 0x12f436982bf0586 0xb0e03b874b09fe 0x1ea416188170e7d) (w 0xa2c3a183870c96 0x10c625e89b48517 0x286a2ddc0770e96 0xb0c3a14683866e))))) (q (q (q (q (w 0x192c33487a90e2e 0x8cc11184ef0c92 0x1d2c27f8747097a 0x1a0c35b86ff00ee) (w 0xb0e34586d302c2 0x8041e180b904a1 0x139c37b81ef0972 0x58428a82c30dd6)) (q (w 0xafc14982950582 0xbb429186d30d16 0x1cdc2dd873f099e 0x2892145c7330516) (w 0xa2c149c4bd06f6 0x2892145c0770e96 0x14f43a74295897a 0x228437f428b8516))) (q (q (w 0x1cec03b874b097a 0xe1c32587a90516 0xa06138828080ef 0x1f72145c38f12e5) (w 0x208215fc40f09ae 0x1bf43ba42c1881e 0x1e7c1e542c38db6 0xc3c0168312870f)) (q (w 0x20603b80808b77 0x208a179c07705e5 0x1dc009468b80ee 0x4603b80108027) (w 0x213a004c0770011 0x1dc46046b780ee 0x1de03b85708da7 0xcb2216c42d0291)))) (q (q (q (w 0xc42002c2ed000a 0x119c1fd457186c6 0x62e0a2818a87f7 0x2f4375c1691005) (w 0x1bfe29c87728def 0x94c2b847338a82 0x1cde09380ee8ae3 0x1cee3b588770ed9)) (q (w 0x1cfe01f80430659 0x8523a1c1f513f1 0xf0c25c4747830e 0x44009824a8e97) (w 0x99e13482670536 0x4400480130c25 0x1d3e13a84028537 0x1e7e3a188c30c01))) (q (q (w 0x245a3e2c9251175 0x12d410a47dd883e 0x103c13b482387fe 0x18263048518909f) (w 0x25a202bc0570205 0x1d1c30048c1880e 0x9a442549258e86 0xe40bd484b899e)) (q (w 0x2c405c88ea82f7 0x8040af82aa9273 0x57c300496989a6 0x101c469497382b2) (w 0x264c2e8852691a7 0x274420788228a4f 0x182411c18309ca 0x18024c9c02700e6)))))) (q (q (q (q (q (w 0xea24fcc0ad0166 0xd0c3a843a98276 0x57430949fd8ece 0x117c3674a1b82ca) (w 0x247e48f866e8d9f 0xfca316c24f0c59 0x1e9c18f84930dd6 0x2cc10046eb8bda)) (q (w 0x5640af85f8944b 0x5640af8624948b 0x5640af8612948f 0x292e4fa87589493) (w 0x146a526c63108c9 0x35c07e4a4f8cba 0x143e1d9850e94a3 0x1baa529c1ad0291))) (q (q (w 0x1924375c5ed1456 0x2d43004a2b89d6 0x28ae1388a2a94ab 0x295e05680cf01fd) (w 0x5644ee824b0629 0x3fc10083d3007e 0x194207fc0b709a6 0xaaa1e9c2830b12)) (q (w 0x8040ac81611462 0x16c01e80b709a6 0x277452b80fe93bb 0xbc18a4a3183de) (w 0x96c4054a578556 0x5940ae85d89017 0x1e9433480de94b3 0x1c0a2864681bf)))) (q (q (q (w 0x296e1df893d07fe 0xe1e2f4848d070d 0x37c5138a070639 0xc763d387a502e6) (w 0xffc1fc81451275 0x135c2038a5a8bd3 0xdc01c820c9277 0x5740b285f48073)) (q (w 0x5740b28600940f 0x29760b985ce94b7 0xfd42e1826f12f9 0x2604294497d82e6) (w 0xec3e649819172 0x18d416685548f9b 0xb2e16584630ba2 0x26a2166c9650a55))) (q (q (w 0x121c1ea4965871e 0x9c44b143cf879e 0xcb4098881c87ab 0x13644d2827712b2) (w 0x17342c583d4903b 0xffa1eac6730ce2 0xae4296496382fe 0x6cc38d452d8576)) (q (w 0x179c4ba82fa934b 0x26a633089758c32 0x25a24a9c9531305 0x3fc178820102c2) (w 0x277a07fc0b713ba 0x105438a496989a6 0x7cc05682008e2b 0x277e25a820093bb))))) (q (q (q (q (w 0x258e20783c512c5 0x297e05680b30bb5 0x1426284838d0a55 0x145a47cc1e711f1) (w 0x20fa4d4c25b1352 0xdc4a647bd8f7a 0x20ce0ae8832806f 0x19a42e788dd0a51)) (q (w 0x139442448dd8f4a 0x25360b08a589093 0x1ffa4b9c9730dbd 0xfd23ffc1550876) (w 0x257e13888b712be 0x272252cc459129d 0x181c27549c988b2 0x298651582710a4a))) (q (q (w 0x146a531c0950175 0xb7c51f4a6586d6 0x91412483ee947f 0x5740b2801494cf) (w 0x29ae0b4819494d3 0x276a536c91f0e2d 0x131412d84391296 0x29be02e81029297)) (q (w 0x29c627385d50f3d 0x29ce26b840f09f5 0x3ba50ac4151429 0x1954277421d843a) (w 0x29de0f3820894eb 0xafa47fc1ef11fd 0x135c4b142bf8996 0x20ce268883292c7)))) (q (q (q (w 0x276a183c4cf060d 0x136c16149db8986 0x7d60fa87468587 0xfda3a3c4c109d5) (w 0x143421143f789ce 0x143626989388847 0x1e7a492c4e51249 0x924489479f89ce)) (q (w 0x24e626389749227 0x1e6242dc4c310b5 0xaec1654799897a 0x25d6110897c8597) (w 0x26024bec4c312fd 0x13940fa452d8a5a 0x108e219842283eb 0x22f207fc4d301fd))) (q (q (w 0x77c3ff4433898a 0xc76110831c8fff 0x273a160c8230581 0x142c032482389ca) (w 0x59410048bd8df2 0x2c4307497f8166 0x27d435d49818172 0x29e602d82aa939f)) (q (w 0x12e253dc0b50029 0x92a187c30f07b2 0x2bc52a402f805e 0x11261e0844887b3) (w 0x224e26184431125 0x374147835712a5 0x132c19a82ed12b2 0x2e4058801492a7))))))) (q (q (q (q (q (q (w 0x29f62dd87e094ab 0x1e9428582cd1075 0x13643eb42cd8cd2 0x2a061dc83ee94ff) (w 0x1d7c3778a010ed9 0x92c062874a9507 0xd5c1ae89830b76 0x1f5c4ac80dd01b6)) (q (w 0x136c176873f0992 0x2e4058861281bb 0x1d2e22583e08b77 0x2e4058825107cd) (w 0x20840b084d50616 0xb62542c4c9082a 0x8022eec06f0bba 0x22fa543c0b909a6))) (q (q (w 0x175a544c36b05c2 0x18022ebc447086e 0x1f72545c0b90162 0x210c45d82a7069e) (w 0x2a362a985d68fbb 0x175626d85d51509 0xa2c44187bd12ed 0xe4c41f822a8517)) (q (w 0xa2a3dec50b020a 0x15aa145c0c7071e 0x21ba2b5c1b308be 0xc307483f83de) (w 0x25b41f149778016 0x7ac0d8884092db 0x7ae27f88de8363 0x10f246fc50314c9)))) (q (q (q (w 0x131446f443d86f2 0x5060a0820a91bf 0x20d2532c4d10c89 0x29c44d4a8581b6) (w 0x79c0a084989137 0x5b40a141418f22 0x5540c94143829a 0x79e17082fe8327)) (q (w 0x20da170c1290731 0x1e460538499898a 0x1dd23e3c7c709e1 0x13443bc483789a2) (w 0x5a450a4a8f899a 0x1d4c19a875e9523 0x81610287109527 0x1d52133c2670e95))) (q (q (w 0x7dc46147118872 0x1bf4427800483ef 0x1619a84cb134e 0x123c28183990641) (w 0xb941a783208e97 0x1d2c28d85190bae 0xd3e2b685550bfe 0xd3c15b82b90649)) (q (w 0xb2416a852c869f 0x48609087368593 0x51e0a281470429 0x14b60b084130355) (w 0x1cde05b83410205 0x146c2428505132d 0x5940ae824e8e97 0x216e221885a9187))))) (q (q (q (q (w 0x293a4cbc1ef1509 0x77c0c94a8586ee 0x6bc0eb81bc8327 0x168435987a3152b) (w 0x141428f86670b0e 0x4e41bb84c30886 0x2a6619a8982952f 0x15a4049806911f1)) (q (w 0x12bc47a86b30382 0x16442c987a50b3a 0xfee26e83fa8127 0x8d411481c90a51) (w 0xcf426c86fc8393 0x20be0f7882e91f3 0x2a02290c5210c65 0x110c4d44a8188aa))) (q (q (w 0x49429549a9898a 0x294a092c2370456 0x16bc103822902d2 0xc92529c1e50b6a) (w 0x1ea44644a9b871e 0x1212464c4c50f3a 0xa40814a9d887e 0x1a9c22889b6953f)) (q (w 0x2a8e1e186449543 0x50230dc61b0a1d 0x16bc3ce88910152 0x4f42fb85ef0ad2) (w 0x17c43f1823b0472 0xe3c16f828b018e 0x2a61b784c509fe 0x41419287bb0259)))) (q (q (q (w 0x14143d5412d8722 0x2f416e832c8283 0x29c2af82fc8473 0xe461bd85170cca) (w 0xb322f8c50b1215 0x121c30f42cd8466 0x17de22c894f08ee 0x11140e082a5079d)) (q (w 0x81c09380ca854b 0x236c297461f8416 0x236e25580fe8fc7 0xb7405e89791405) (w 0xe3c138831f1536 0x236c37e490b8792 0x19cc2e6890b0eee 0xd0c4db84cb13c6))) (q (q (w 0x3544a883a091b7 0x136442787d7064e 0x270c47c89a705da 0x14fc2a086a711b6) (w 0xd0c29c82bf138a 0x106a06ac9b30996 0x1a844d384d90fbe 0x1224450870a91b7)) (q (w 0x19cc3d485cd063e 0xe3c4f182710cda 0x1e143be88db1386 0x19b2339c6a70a72) (w 0x1e144e189e3143e 0x1ddc26186a70a72 0xc5454f82aa91b7 0x236c17680b71217)))))) (q (q (q (q (q (w 0xd0c265867312d6 0x110c50646738eb2 0x25464d789e291b7 0x35606a853f0ce5) (w 0x210408281070d0d 0x1c7a339c50b0456 0x14be3f1852f0926 0x143e26188db0a1d)) (q (w 0x9a40b289df0c65 0x33c10b463389a6 0x5340a9879a8d0f 0x1c7e1df8868829b) (w 0x1cbe25e872f0799 0x1f8e3fe87a910c5 0x1ea43fe815510b5 0x195e327865690b7))) (q (q (w 0x1ec611587b10a31 0x13fc45587dd0a51 0x218e50289c48fbb 0x1f2c3ef853f0835) (w 0x136c34e88630d82 0x218e1a18a308837 0x17543ba89eb1389 0x1a7420d88630d82)) (q (w 0x14fc4cd877c8837 0x1ef2431c6db098a 0x14144314237846e 0x6444b782c290c7) (w 0x114429c87808587 0x24c4360833d0ec6 0x218c29f877d0586 0x1d5c384850506e2)))) (q (q (q (w 0x1a1a161c9350836 0x9dc3eb441b83de 0x55454b486389ce 0x12f42828a8490d3) (w 0x24c6221879891b7 0x25e625e8505149d 0x14142a189030ef9 0x12f4277864b0f52)) (q (w 0x1d5a4cdc2c30efe 0x7bc2fa87ad150e 0xb0c48d877e8beb 0x2c605882009237) (w 0x17d43d6875709a6 0x104c41945f583de 0x10fc21787750efa 0x1dfc25e85190886))) (q (q (w 0x266c3b649af8586 0x13bc32587a91236 0x246e161877f097a 0x2dc36d82250d81) (w 0x1d5c2698201135e 0x1dfc0f785f50f5a 0x1dd22fac5050586 0xd043d74815902a)) (q (w 0x1eb445087570eda 0x110c3ba8837140e 0x1b0428d851906c6 0xb0c3bf84bd044a) (w 0x20523d7c5f50a0a 0x17d43d786db02c2 0x1414161877f097a 0xb0c3bf84bd0cba))))) (q (q (q (q (w 0x13ba161c7091236 0x88c3cc45f58446 0x205609b811e8f5f 0x24c241bc37b1165) (w 0x150c3b6491b8a0a 0x26be46d87089337 0x26be4d7853f0efd 0x266a4b7c37b12dd)) (q (w 0x840e0499b935e 0xdf40f082cf0aae 0x154c2de856d00d2 0x17f42ff86030366) (w 0xe5c42081b10392 0x4242d886690b42 0x199c3328105020e 0x210c41487b10cb6))) (q (q (w 0x8cc21f850503ca 0x12f449a877e8043 0x1d04390869b0042 0x1d5c13b8958859f) (w 0x24dc36d4557898a 0x155c4d38959109e 0x4ec08783028c07 0x155c30187570756)) (q (w 0x179c1bb87410d36 0x27c4332860d0cc2 0x12f454245578efa 0xb2c2ab877f0c07) (w 0x14a40d981090712 0x21040e4822b1156 0x196c2d886690f7a 0x1a6c11982cf13e2)))) (q (q (q (w 0xb0c37881e50e42 0x266c3be87090a0a 0x141449042cf8ec6 0x266c3be843f0e12) (w 0x1d8e29c877e8aaf 0xb3e16787810aae 0x155e4cd8a050ef9 0x155e2ab853d0ed9)) (q (w 0x1bc43d785410efd 0x1df421f86c10586 0x1ef638485051336 0xddc1c781390fdd) (w 0xb3c28287bd0eda 0xb0c37887090466 0x155e36085570f02 0x82636d82210411))) (q (q (w 0x43cd82610779 0x16c442081b10366 0x196c1ca81070156 0x1f1441487b11116) (w 0x131416f87ad0c86 0x10fc28281e506f6 0x58410440018466 0x1dd432d87230f4a)) (q (w 0x2f425e88551086 0xd042a080fd0efe 0x1a6c0008757016e 0x7943a087210d3a) (w 0x266c3be843f0a0a 0x1c241198557059e 0x278a000c2c30de2 0x43b689f1104e)))))))) (q (q (q (q (q (q (q (w 0x1c2416186f10466 0x6167899b0efa 0x14143b686030ec5 0x2ae00087810e12) (w 0x2ac29b89210efd 0x1df421f80010f02 0x638485051336 0x2ae061813301d5)) (q (w 0x1fa2026c1370099 0x77c2a740c38a16 0x82621f865881d7 0x192a130c1f30ff5) (w 0xcdc18942c39192 0x16c4e542cf85da 0xef62818a88872b 0x2032281c33d0c79))) (q (q (w 0xdbc409454f82b6 0xe3c2f688ee8aaf 0xc2418681028c7b 0xc36176881c8613) (w 0x11fe240847f07c5 0x1b743b28a010de5 0x89427944818d86 0xfc02088028c87)) (q (w 0x30c45746598cfe 0x19fa34dc6a90cff 0xb3a33fc6490cd2 0x1b6e1ab86c1816e) (w 0xc00588a10df5 0x1bc632587a9001a 0x22ba09ec13d0755 0x14c42c470990be)))) (q (q (q (w 0x184c37884ea8e43 0x12f400680030016 0x192c4d886fa8de3 0x34001800b0c56) (w 0x10401f82268e83 0x19fc31542278086 0xca426f83890d52 0xfc17683330e7e)) (q (w 0x1fd437886590086 0x1c403d80790e82 0x1e434d86588cff 0x1924334807100f6) (w 0x285c33d469b8c56 0xd3c3508699009a 0x1bec47a89030886 0x123c10581cb0a32))) (q (q (w 0x148c190878b092e 0xcc001800b0d36 0xe8c25e80410d0a 0x158432485ed0f4a) (w 0x18ac32587a90caa 0x1cdc4bb80c70446 0x1ec03c87410fea 0x3401e86f100e2)) (q (w 0x72e33f86910cb2 0x146c1cc837d0511 0x141447a850106ce 0xc00586fb1076) (w 0x19643428689001a 0xc8608a80ee8513 0xe8c25e82890395 0x192c3d486490f4a))))) (q (q (q (q (w 0x25dc06382230c56 0x1e43a087f50e6e 0xf4378807100f6 0x19fc3488659001a) (w 0xa261b581e68397 0xd3e020803d0351 0xe660e586a5082e 0x26fa2bdc21f0af5)) (q (w 0x1a9400680030016 0x1a6e237867f8396 0x2334314859b0325 0x1a420c9c65902e6) (w 0x184c1d089f5147a 0xc01f800b1012 0x1e4021803d001a 0x1bc635481cb0d4a))) (q (q (w 0x52c14383190e41 0x12cc25083e304a6 0x184c1d082d10662 0xc01f800b0672) (w 0x87c03c8043001a 0x280434884d900a6 0x72c35284c90cb2 0x12ce2a082f28633)) (q (w 0x1a4434c84d90632 0x25dc10f8a010326 0xfc1fe80010de2 0x1e40218041001a) (w 0xa3c0e586a50cb2 0x1ec148846d0d52 0x12ca0c9c69b0d42 0x136403c8043007e)))) (q (q (q (w 0x1a9432c8a010d22 0x97430943198396 0xc6419a83390c4a 0x2c10f8a010d22) (w 0x1a9432c800d0006 0x1bc433c425d8396 0xddc1b9425d84ba 0x13fc26184390633)) (q (w 0xfc01e88090c26 0xc00581cb0d4a 0x1a441c784b3801a 0x184c1d082d1044e) (w 0xc01f800b1012 0x1aa403c803d001a 0x22ba39bc1cb0d4a 0xe8411386911286))) (q (q (w 0x1c4001800b0c26 0x25dc354807b00f2 0x1964006869d0e6e 0x1a7420386990a82) (w 0x1ec236819304ba 0xa4414781cb0d4a 0x1a920c9c69b0d42 0xdca113c1cb0a72)) (q (w 0x976262836f087e 0x72c35285390325 0x72c2a086a48327 0xbcc27c81a88e6f) (w 0x10c020803d007e 0x64c33d873700f2 0x14e40e586a509b2 0x1a7201ec1cb0d4a)))))) (q (q (q (q (q (w 0x11b4378873f8802 0x1ec0218041044e 0xa4414781cb0d4a 0x1cfa3a0c69b0d42) (w 0x104354846d13ea 0x72c352807b0086 0x1a6c14885390d42 0x34001800b0c26)) (q (w 0x64c33d81cb0d4a 0xf639b803d0d22 0xc420c9c6f10001 0x72c3528343016e) (w 0xc4601e82ad0562 0x1a7446984b30d31 0x10c23782d10de2 0x89c35481cb0d4a))) (q (q (w 0xca4348838f137e 0xfc11386a90742 0xc4414780790086 0x34001800b0c26) (w 0x12ce33c81cb0d4a 0x55417d8805079d 0x1a64261836f04b6 0x1a6e01e842f0896)) (q (w 0xdbc516838705f5 0x10bc1c3c25b098e 0xb7c34d86a1007a 0x89c49d8192898f) (w 0x1a6c35084c70d32 0x12cc19e869105be 0x1d0433d83110c4a 0x196410180430cf2)))) (q (q (q (w 0x184c14781cb0d4a 0x64e00680030016 0x19040b9859b11cd 0x87c0ef82090002) (w 0x10450a867b1276 0x1a9432c82030086 0xb4417c81930396 0x34001800b0c26)) (q (w 0xc44237844c8623 0x15ec34c4311807a 0x1a841cc844b0cf6 0x184c01e86590622) (w 0x64c00680030016 0x14d438486a88623 0x184c1cc867b043e 0x64c00680030016))) (q (q (w 0xac41568a990d22 0xc443fa84cb007a 0x1a94038807b00f2 0x23020c9c6590396) (w 0x1a94021804109ae 0x89c2ed44b38396 0x12cc00089f5098f 0x113400680030016)) (q (w 0xac41568a990d22 0xc443fa84cb007a 0x1a94038807b00f2 0x184c0c986a10396) (w 0x1cdc00680030016 0x64e1f6841c807b 0x2158c40b0001 0xfb413b4311880a))))) (q (q (q (q (w 0x10161f6841884ef 0x213cc3ed04f1 0x119c00043bf877e 0xfe61fc80008817) (w 0x21ffc3ff0001 0x100c00043fd87fa 0x10661f6846a8807 0x20c6c3ed0319)) (q (w 0x103c000441d89ca 0x10262048000881f 0x2206c40d0001 0x138c000444d89ae) (w 0x11ae26e800088cf 0x2203c4070001 0xf1400041838306 0x11a62348000878b))) (q (q (w 0x20c3c1870001 0x624000417f82fe 0x135e48880008313 0x21e8c3d10001) (w 0x24f400044dd8d6e 0x1396436800089c7 0x229ac8a70001 0x1004000457b92d6)) (q (w 0x15be2b780008803 0x233cc7270001 0x191c000436186c2 0xafe15f80008c8f) (w 0x233dc74f0001 0x207c0004691924a 0x1a761f6873a8d37 0x20fac1f50001)))) (q (q (q (w 0x234c00046a99276 0x17a62f480008d6f 0x2186c3ed0619 0x29cc00046f192c6) (w 0x1c9e42480008e13 0x239dc8230001 0x237400042c18582 0x1d061f68a828e7f)) (q (w 0x23a7c3ed111d 0x1c7c00043fb87f6 0xfb61f688628e3f 0x1a64000c4b30001) (w 0x1a661cc86a08967 0x86a0e5c1cb0d49 0xcc4250842f139a 0x1fc4179838909f2))) (q (q (w 0x12cc2fc845909b2 0x87c2e380a90bc2 0x1a143448033007e 0x26fc16880790086) (w 0x1cdc309836f0cb2 0x14e42ed84ff098a 0x34001800b0396 0x27d451684b28067)) (q (w 0x1cdc309836f05be 0x13fc00680030016 0xbce26c82f28153 0x183c05485f9067a) (w 0x14e44df85db0066 0x34001803f0016 0x1cdc0e580790086 0x1e403887f504d6))))))) (q (q (q (q (q (q (w 0x2c2ec803d00f6 0x29fa019c003001a 0x72c021803f066a 0x100c27c87f680e3) (w 0xd8c3e7845307fa 0x9b4261843906e6 0xe3c22680010966 0x14e42ed84ff13ea)) (q (w 0xf4021804105a2 0x72c26587370c26 0x3400580710bf2 0x633f80330006) (w 0xffc214822708d9 0x104207844d0802 0xe640e5807b0086 0xd3c00040338002))) (q (q (w 0x27d417985f8807b 0x1e4021803f0a46 0xcc34c87370c26 0xc00580010396) (w 0xc00584c7001a 0x72c01e84f9001a 0x10e437383868003 0xe1b784c504b6)) (q (w 0x2e24884971115 0x103420e818307fd 0xce0ef8476801b 0xf629f84f90cf1) (w 0xfe1c988e1074d 0x3b2020c7110eb1 0x158447880530cae 0x101c1f340438b36)))) (q (q (q (w 0x1792038c4c9077e 0x20203cc4c106de 0x4345407b8002 0x2a6000832a8103) (w 0x93a0e5c0010519 0x414c42278002 0x9ae0008296849f 0x92a128c00104a1)) (q (w 0x4475424b8002 0xa36000872284db 0x31214bc00109b9 0x43d040c58002) (w 0xbce00086d28533 0x1a0a195c0010fc1 0x4286434f8002 0xe66000862c870f))) (q (q (w 0x29f21d3c00112d1 0x42ea44018002 0xbe000802e8853 0x230a166c0010599) (w 0x43ef44a18002 0x1e0c06a86c28003 0xbb423384b881ab 0x131e44886a68967)) (q (w 0x37418680011311 0x37626c833505da 0x28540b487bf0e15 0x1bcc3b286c30902) (w 0x354119870a861b 0x26dc353830d01ca 0xc3637984e905f2 0x12062f687a70a39))))) (q (q (q (q (w 0x1a9c1c786eb1341 0x136c00086c3136e 0xc363b28271061a 0xd0c26ec0b701f9) (w 0x1436302898b0d86 0xb6c3bb82050de5 0x1e9c334852b061a 0x13fc05e82710a1a)) (q (w 0x1f5a102c38f0636 0x136419a89a7109e 0x26dc10286a68a1b 0x143426587090eca) (w 0xd8228ec759017a 0x2f42868765040a 0x31c37989b70ede 0x81605e850d0eca))) (q (q (w 0x142c11a84610a5d 0xcfc10286c2846b 0x81617c851d0686 0x254c1d086db0531) (w 0x150428685390262 0x1bf442784d312b2 0xa6619a84d9134e 0x1ea019c4530065)) (q (w 0x34c401450d81a6 0x14ae13b89708a3b 0x3c40768137017d 0x4de02e810081e3) (w 0x13c2297c1b10ce5 0x25fa2e3c4c10ff2 0x7cc30945d583de 0x9dc06e45d983e2)))) (q (q (q (w 0x10fc2fb40dd8af6 0x104436b876f03be 0x1562208c773082a 0xc3411986d71522) (w 0x13d437787410a7e 0x9c427f81db0822 0x3743af87730af6 0x17dc3b940dd8a72)) (q (w 0x10fc0ef85390ede 0x9c436b853f0ede 0xc3617c80dd1526 0x13fc0ed82330ab1) (w 0x1bbc0b487330d4e 0x9c41868429142a 0xc3617c80dd1526 0x7c4208c30b0401))) (q (q (w 0x13342f484e300e2 0x101c226833504ea 0x10ac01e4429877e 0xc1a2acc44d0a62) (w 0x10a2183c2f10942 0x12e40f785d910a2 0xefc1fc8559060e 0x9d4186844d080e)) (q (w 0x37626680dd066a 0x1a9c4d5884d1359 0x1dac1ff81690e66 0xc36377844d01ba) (w 0x164c04981150fc5 0x77c0aa863f0afe 0x14c34987190e72 0x130c0638439043e)))))) (q (q (q (q (q (w 0xac4207876f0dae 0x1bbc0ed80c7061a 0x3743b584b503de 0xcd413a82f91526) (w 0x5a410a86ee8127 0x14c31f8195043e 0x6bc06080e8822b 0x7040a78119022e)) (q (w 0x1f8c43286b3037a 0x164c2cc859d0ffa 0x5c0ef81db022a 0x10e426187190e72) (w 0x8040a580530ede 0x16ec1008167099a 0x1b5c06e876b099a 0xf3c13d84788183))) (q (q (w 0x5a4201845302aa 0x1254249820b0646 0x17b43fe863b1132 0x16442c985950f4a) (w 0x31c10f81df0c7e 0x3041e281f50dde 0x1dbc36b843900a6 0x1dac26182b1081e)) (q (w 0xbe4549844d01ba 0x45e049833504ea 0xfe42ca84531379 0x1dbc06083c5022a) (w 0xcd413a82f91526 0x1b5c0aa84430126 0x113408b80dd0ed6 0x45423786a6822b)))) (q (q (q (w 0x4540ef86a6822b 0xec418641158dae 0x52c3778893018e 0x1ccc100872703b6) (w 0x45c08a86f10b76 0xcd454982750126 0x3743b582f9099a 0x45626687088127)) (q (w 0x295c17680c10ebd 0x45406e85bb0402 0x113426684fb0562 0x4940ed40c18126) (w 0x196c24a817b0b62 0x224c10f82d51412 0x82423b84ff102e 0x19b4399863f032a))) (q (q (w 0x4fc42d85930c72 0x14c21c87390182 0x77c06e876b02aa 0x133427d82b10ede) (w 0x24c08a86d7089a 0x1f8c2c9863e8183 0x10043778363043e 0x30425b81ef03e2)) (q (w 0x10e4261815503be 0x3743b582b10ede 0x113426684fb00a6 0x24e04981150dae) (w 0x23540bc812b0b19 0x19a446687170be2 0x76432d81510f4e 0x210c43a81db03c2))))) (q (q (q (q (w 0x130c34987391392 0x1ffc22c843909fe 0x130c29c87730d4e 0x24e04980dd0ed6) (w 0x76c060c50512dd 0x45e049875301bb 0x267208cc4150c89 0x14fc3b78021087e)) (q (w 0x1a4c38c87390dde 0x14e43b984ff098a 0x5ee049875303b6 0x6ac10b802514c5) (w 0x5ec26d81ef105e 0x45c3b5841502c2 0x24c36b80e5099a 0x96c1bd891482f7))) (q (q (w 0x6f610f8a5c832b 0x116421f81df129d 0x131439986a70383 0x5ec04987530563) (w 0x1bbc0fb861282f7 0x1d7c010816502ba 0x222412982df00e2 0x1a9c39981db124e)) (q (w 0x45c3b5817b089a 0x1ce40498753098a 0xb6a010c6930e32 0x27443548093819e) (w 0x1af4226857b0002 0xdec4aa41178042 0x17bc3d4853f0ede 0x5cc13888b713aa)))) (q (q (q (w 0x1af40008753098a 0x2f4068875f0042 0x45c04986ef0dae 0x5ee01086bd02c2) (w 0x10fc0ef85f70e65 0xcf43af82710d4e 0x1b5c0fe817b01fa 0x58408b80210d7a)) (q (w 0x77c22c881082f7 0x1a9c16dc4ff087e 0x5ec0d381db0466 0x184c08b80930dde) (w 0x1af40b081650dae 0x26ec39940938042 0x1dac353814b022f 0x24c0b3417b8126))) (q (q (w 0x252c5088752861b 0xc3401386ff09fe 0x7f40a584cd0582 0x5ec35380930ed6) (w 0x19ca160c0210d7a 0xb542d881db0466 0x221c32d8495076e 0x1ce427f884310fa)) (q (w 0x10e426186930e32 0x1bfc1dbc1df0dde 0x1a9c36b830d002e 0xb0616080930ed6) (w 0x123c2af837b05f5 0x43412d894b0c3a 0x5ec16082bf0ea6 0x1dac26186a70872)))))))))) (q (q (q (q (w 0x8435e814b0126 0xd0c0ca87528127 0x8435e81db0a0a 0x16c36b410d8872) (w 0x43439983b70206 0x184c05984d5002e 0x1af404984cd13ba 0x2744354410d8042)) (q (w 0x2964399417b8af6 0x1b5c0bd843f03be 0x43a984c50e2a 0x1354255810d0ed6) (w 0x27743098a250166 0x8435e8093099a 0x45c3b540938d4e 0x2dc100814b02ba))) (q (q (w 0x133435382b10ea6 0x24c0f880210d7a 0x10e44ec8876821b 0x46208bc7530ed6) (w 0xdec00381170786 0x292410080b70ea6 0x7c4007810d0dae 0x8435e84cd0126)) (q (w 0x574323410d8d4e 0x1c17c80dd0ed6 0xca06ec10d0126 0x9d442d84030c72) (w 0x1dac0a282ed0872 0x410082ab0dae 0x1d4c05b834301fe 0x11341e286a701ba)))) (w 0x24c00381f1021a 0x8601086bd099a 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1121531562515144857),(1,62129185759317),(2,75264709037485961313067160),(4,128657491853445),(5,486439342995562516),(6,8892348565907723067494),(8,128657491853459),(9,128657491853475),(10,1080952980809744496),(16,16711942240),(17,229253878980613),(23,108312969625746),(24,56497950431275429831856089910334455828),(26,1261038684137005063),(27,212949262803023434589264822288),(28,1396149973103861767),(29,3763523139640452431888),(30,628948804666096241152162840678),(31,115465402853049207104438303),(32,1080989269122457684),(33,8782476496976644119590202094288900),(34,65287639426802823352459300),(35,10330428905398617710597),(38,10330428905398147923985),(42,9740061028098951421956),(43,972861642084851845),(47,83572548509828),(48,92368641532036),(49,92369178402948),(50,15237830327094265536571),(55,14351918195407746891782),(56,1121522214451314790),(59,1107986125325230224),(60,544994935049986104),(61,11678236816),(63,4685981960860659884117),(64,9076622340864785719440),(75,9224371956933029175443),(76,14631002263),(80,12544308438262509412371),(84,999917878962176150),(85,10330428913095131996180),(88,1098995419013480595),(95,1582191373794443236556237485244420),(96,6778691643),(97,1720444882952609847),(98,108314177724548),(101,10256777031044749778962),(102,10256777044239291965458),(106,8854977648914158043160),(111,1022576859644949523180732997673),(112,963857191877664914),(113,963870386419851410),(117,10920981429183024668677),(120,381129212263187681758577856305790416125956),(138,136903694557286),(144,10330460438842279403528),(146,115464000900499602628034591),(150,240186664340763817448954912790),(151,14794766178158820032578),(155,972870438513459345),(158,12986944727638283067409),(160,15237533076322437783602),(161,1860043274912604195),(163,135252212490403),(166,2150158270771006118232481115291654),(167,13134604257418381959203),(183,1582191373794258791636246970105860),(188,10846928735012546469922),(191,92919941062758),(193,100616656707686),(195,100616522457190),(196,100617059360870),(197,819750800968704165),(198,783718705347706983),(199,8523817068),(201,1117024664620957799),(211,16712130686),(216,1414200106143932451),(222,93696436957031684169343001),(224,572020931934609449),(228,115464000900499602628034607),(229,112710814679172),(232,124825649438156246720266278),(243,12544308438262912557076),(245,25636626511),(250,12282257510),(251,135254360121491),(258,9187559529727256297495),(260,202317723467817),(265,6752310064630167928969),(269,13577375657532561612897),(270,5679683810836719666283027829563400),(275,116009349562500),(280,119686534117683002794442758),(282,38387195225429858891292719),(283,14094726672422590177311),(284,9076770979995399643159),(288,89070240825411),(293,108312768168068),(294,109412279795844),(295,129203489095812),(296,124805442584708),(302,4501514514075646337104),(303,262473817026211139639362863110),(304,117108324352147),(306,11953940565911115702276),(307,4949504701120663904890212757184717),(309,120407396073604),(310,75566940622974765004636292),(313,179227241136199),(314,1753287),(315,1630311),(316,14362927207),(320,12101573075742717829188),(324,1531287651087982612),(325,38386973832962032150175769),(326,1031443076219175060),(329,8523817045),(330,8523817052),(331,824256598612508774),(332,136903627808937),(333,1053965472738410592),(334,1531270607986597908),(335,10920724715757726105625),(338,13135432915899916877860),(340,128452353245149422426816524),(341,73752887684684622807072900),(343,9003042556543501631629),(345,1112484776747786402),(350,123159329734800),(351,1121513416546263142),(353,207264116547604),(356,63473212944551049391407711317234270214),(357,18445188629502782599727253331441336326),(358,1022603762377029074481913987127),(359,9003002018100078125204),(363,1720444884026638427),(364,12396716473473078755344),(365,572019281995743273),(368,12913288357932669026327),(372,10920724719606218129433),(373,14757800630218742456338),(377,968374537145401488),(378,7933059316282608001171),(379,572017632728588375),(382,1531274456545656852),(384,3800484190580992426004),(385,3791284592382695815196468420250675255523278854),(386,983098),(387,1044961022195704019),(388,995412628858937480),(391,41543364945226286889026084396324241586),(392,132506789388390),(396,4501528030922043801680),(398,1022576860309072855975221190697),(400,84628238719637076710694920),(404,999917878962077846),(405,8117540287063797284996),(407,871613154393576503571420692549),(423,1031442526463361177),(426,124826092304153396034289690),(428,9076793500193768792262),(432,12282306662),(434,15237582615369187237947),(435,25502318683),(436,1585336894333083680),(441,36876517629313382823460944),(449,15034196180),(451,9224480039473044013205),(453,2150175607069896720337866078683142),(456,4501528030921238282265),(458,1044961018973986949),(459,12913153249393756520478),(460,73752592523240602864861316),(463,1008928926708973726),(464,1144037465621479582),(467,117112149713044),(468,193520556818449),(478,6107602964),(479,15369789542),(487,1603340847750348836),(488,1121526064956604518),(489,207262640013320),(490,1724935288440676390),(492,9150544416351278243960),(498,1062977070777794724),(501,207264116547652),(502,7969961830872681463911),(507,972895730301067417),(508,9076870068534930620518),(509,9408924972660584398950),(510,1071984267951915110),(511,9076843043636752203878),(514,1117024664621449319),(515,136904835899494),(516,128108473950310),(517,140203907735654),(518,132506788896870),(519,136904835407974),(520,9002988506200610848932),(524,1080995317913337959),(525,135252212392083),(526,16577388646),(529,15495773987504701325371),(534,75868766168444007664091299),(536,8523817061),(537,549505682241232981),(542,208914793275469),(548,9003096604688644874404),(550,16712130662),(552,69825498636373),(561,13503521126143666995246),(562,13503584177088541573166),(563,16577650790),(564,132507191599206),(565,17114783846),(566,1144046262788374702),(568,37726371512884956802973384372658518878577282498566),(569,84628386433218299480449044),(575,9003096601389707174052),(576,15237474523479162535958),(578,25502253148),(588,186922815889428),(590,1130524467246309524),(592,125908242702482),(599,11437247068867953811497),(601,75566866754954021261688934),(605,958522),(611,12544907428008066433044),(618,136901479923860),(619,1071984266945257574),(622,118761551241366),(625,616564265600477159501667254374),(626,68626385329631267472830494570520961106),(634,136904768684215),(640,25502318699),(641,9187446938089251332249),(644,1720444883154198590),(646,824254399589310608),(647,549495786166779945),(654,100616455315609),(656,604186074244222532060219474068),(659,63473212966840620113051787593081520194),(661,968391030155190375),(662,132506520461448),(663,52174774893716207465823237689426624516),(666,1148550411500175462),(675,14499438098204019703812),(676,119988322720105807885680644),(677,14647012050793696116740),(678,14794586003383372529668),(679,1031424931324518536),(680,14610172612439680614406),(681,15089733908562725355524),(682,15089787958356128956422),(683,1711431636585455675),(685,2892119),(686,3481897),(688,3547417),(690,3252489),(691,126035018123768025208995866),(692,14462598659850004201478),(693,1052287421288837999716224221243),(694,14794640053176776130566),(695,9003096605238198829158),(696,972894627433259077),(699,3350807),(701,136904567357542),(702,2892057),(704,14056563113100126093320),(705,208915397484645),(707,3547421),(708,3481929),(709,3481959),(711,3350823),(715,36574285940195603314425892),(717,3547433),(719,549494683097964556),(720,3547437),(721,3481969),(722,16577233044),(724,3449143),(727,3547447),(728,3383611),(729,3416379),(730,3547451),(732,3350847),(733,1008923425392205920),(734,14499618272979467206722),(735,3252549),(737,886458763938100008356550066198),(739,4464494916890578583572),(740,3449161),(741,3514697),(742,3514711),(743,11437553315291949621286),(744,277332120402588647808542720046),(745,14610298737421724516418),(746,1099004215441956997),(747,1837528577391312962),(748,123157315879008),(749,1144003375592931454),(750,2271867584580155762065474714730502),(752,1026909785281298532),(754,544999333834752056),(755,3449173),(757,193520556818464),(758,3383639),(760,1720444884026351671),(762,1693419988129865753),(763,4685981960860659662896),(764,963859390498111574),(765,819744202422255670),(768,1116981777828708472),(769,8188272737),(771,1697917539570991142),(772,4501528033671695401008),(773,194069171585092),(774,3514721),(775,729666712316706840),(777,1008895386771816544),(779,4464634542775027408932),(780,3449189),(781,209463878131753),(783,6288235297787831907632744384102418),(785,3449191),(786,954852191243370580),(789,3080313),(791,990909029164671124),(793,1062975420436217989),(798,1022612828139940448297787514962),(801,206716306530329),(802,73753035317191154599231620),(803,9187509989581264027750),(806,84114183200777),(807,10920724723454508818440),(814,25569468532),(815,314454603700608953585051533320),(820,3383679),(821,1582191373794258791633498526580740),(825,427415755929323171560023963161679183790084),(829,9076870065235590168678),(835,1107986125593714835),(839,14757827656764711682078),(840,9150409299564954583142),(842,2271904729128637598319290947584043),(845,9003074085041038983270),(846,107602810669865305176277077),(857,1351139264590807057),(859,76775977105067478829547622),(864,1098999269787607193),(871,21103746035596512866902670477015252998),(885,15237834820247056212038),(888,1121505170209136742),(891,12281241623),(893,89070240825402),(894,1121531562515169449),(897,7971754517008805719078215767605252),(900,1121530462130741350),(902,118209782268051),(909,314468810091802614296410963974),(911,9003074083387744747622),(912,89464310932993561550159897),(917,14056991003448674074683),(919,13134626775416519229476),(921,16711139424),(925,824256599686299750),(927,562187348620339343137427411504113648074807),(929,1116993324915392632),(931,25233924181),(933,208922511048796),(935,1080995318114664551),(964,1585320400517701664),(966,13208377720165357772847),(967,12544308443210781990994),(968,186922815889433),(969,1585320401323032601),(970,3121529),(971,572023680378044472),(972,67078330351672),(973,2150158270771006118228631549427716),(974,3416405),(975,9150553435096008917112),(977,386576056526328996030301003998396661497862),(978,3383607),(979,3383655),(980,3416445),(981,15237560107816880586802),(982,25502064699),(983,549505682240888857),(984,36876517629294139020820506),(985,208923115077748),(986,9076798002144061595846),(987,13208364209366475661353),(988,13208395738412493496361),(989,3449175),(991,38386973832960382815485977),(992,1720497661725851758),(993,12987079838376689066016),(995,197370458308664),(996,3449209),(997,1121531562716471449),(998,6652882915760803545168140197675024),(999,38387896287285699708436560),(1000,38387896300798147522502736),(1001,38387896287284599861264432),(1002,3121521),(1004,59380138115097),(1005,549494686386733081),(1006,7748821341412469912805588026769457),(1010,2150158270771006118235229424582662),(1011,14093884482798926389303),(1013,1585320400853270560),(1014,2548009),(1015,38387896215219308503482400),(1017,7859114700806403817619),(1024,100616656674966),(1025,12282282134),(1027,14093884496543493054526),(1029,13134626772667740102692),(1031,1107986124989816982),(1032,38387896287285699708174384),(1034,10478164978777981067276),(1035,25502408805),(1036,12544308438262644121620),(1037,180333127974920),(1040,1121530463204868279),(1042,127554691555464),(1045,206716306890808),(1046,140200014921878),(1047,1099004215442088084),(1048,12544308441011288948761),(1049,129757943210147),(1050,118209782366358),(1051,69827109232696),(1052,25502122035),(1054,3121493),(1055,14429905049),(1056,11585127269531094761514),(1057,208915733053548),(1058,13577312604388260708369),(1059,13134604257418516668452),(1061,8449581680390569140357),(1064,8560320698775009304709),(1065,67078330417260),(1066,67078330392677),(1067,311984466277949301900057903110),(1069,27985223721),(1070,93695551328666912121307177),(1072,73753035317191151713566853),(1074,3514649),(1075,4464364285010708185108),(1076,16783471033654712688885118260884963334),(1077,10330428905398617710612),(1079,118209782366361),(1080,4685981958111746555942),(1081,1531279405153427476),(1082,549501283859210276),(1084,208915733053537),(1085,135252212572329),(1086,67076988092457),(1087,963857191877664917),(1088,1612345298226176038),(1089,93694961032856553415655449),(1090,4280153591238311411760),(1094,114860497171836830669774868),(1098,486444291267649572),(1099,549501283724820528),(1100,13134604257418382426153),(1101,549492486692315161),(1102,1477234008789426193),(1103,549502932723941408),(1104,208914994700347),(1105,3468379744110322958404),(1106,118757524684933),(1108,84628017358724685071810568),(1110,1540284404982276166),(1112,549505682778062904),(1113,69827109290040),(1114,16107995245),(1115,1540278907021344790),(1116,2576145827663652890332513010057222),(1117,208915733053532),(1118,1860086710185918531),(1119,549489737779003412),(1122,8449410519962276364451),(1123,4103509998749566658334531033603039021064503302),(1124,229254349103124),(1125,1878060424416108564),(1127,25233924197),(1128,25233924152),(1130,14093884496544566927454),(1131,16510279846),(1132,51513588684947395550956777070414602265),(1133,8120967227),(1135,25502113877),(1137,10920981429183024775176),(1138,1657386792662081584),(1139,10920724719606218145817),(1140,193520556695584),(1142,118479416146543790589607942),(1144,10330428905398147907601),(1145,17114259622),(1147,9003074083389556687011),(1148,1121522215726424217),(1149,10920724723454978629667),(1150,1612352994941648934),(1151,12013568054),(1152,193520556802127),(1153,208915397509233),(1154,14093884496544566960190),(1155,554629177676250378731163729936),(1156,66527701721144),(1157,73752887684684622807113876),(1158,8120868923),(1159,572023679639789624),(1161,250093812170447533423001124868),(1163,277332120402588647808542720049),(1164,10920972421984172711972),(1165,66527231959096),(1166,14462751817976563679278),(1167,25703686260),(1169,1603345246199783465),(1171,46733808066585),(1172,1585320400853270553),(1173,1715933586945384473),(1174,10478164997470417002516),(1175,136351455412344),(1176,67078330294328),(1177,134152700854420),(1179,549502933797568553),(1180,127243427466073787505082404),(1183,604180029024783576819332587618),(1184,135252212498582),(1186,1715933587817988176),(1187,4501528033671695401040),(1188,67076048461844),(1190,125905155538984),(1191,4685995474408790917168),(1192,572012684523528254),(1195,1080992018975752295),(1196,1121518367436087494),(1197,3456732573873734306121345474368300143268118532),(1198,12214820918),(1199,4058747614812180889622),(1200,14094456453697041580090),(1202,12987079847173117673559),(1203,9003002018649834152084),(1206,73753182904656193365115084),(1207,8188108885),(1208,968391031162069145),(1209,1116983427096051752),(1210,59489240908062784699889769356160589865),(1212,8120926267),(1213,15237506057473788264470),(1214,21103786597941049091351412938182434822),(1216,959355791273533464),(1217,9003002018649968648388),(1218,6715371514091954159641),(1219,1477237308465479688),(1221,193520556818457),(1222,84628386293598462681464849),(1223,29319919527919614859804742),(1224,194071990534236),(1225,92370050998409),(1226,208914994831467),(1227,14429905043),(1228,4280153591238646956080),(1230,549498534006267929),(1231,1531277205324726292),(1233,16107020346),(1234,2576106208746360393272029276889094),(1235,136904768676053),(1236,549494686051115044),(1237,208915733028965),(1238,11437553315291882373142),(1240,27985092667),(1241,136903425654868),(1242,69827109486693),(1243,16711139440),(1244,1603343596663906340),(1245,572019281996062756),(1248,14093884491596093153335),(1249,136903559872598),(1251,67075914219545),(1254,1661895340494520412),(1255,64683139731600350546501656),(1256,136903761911961),(1257,31133455808773400576704534),(1258,4538362960727622598678),(1259,134152365178917),(1261,1603343596529418276),(1262,134151425695891),(1264,486445391383634005),(1265,1720444883154165822),(1266,34156213174254881468973126),(1267,62129655521305),(1268,2924887),(1270,210015244632158),(1271,1603336999258464292),(1272,25502294113),(1273,1117024664285020269),(1274,572019281996030039),(1275,1878063173933506596),(1276,1116981778298609784),(1277,1112518865903722660),(1278,8006850782430895980628),(1279,1117008714118381652),(1282,7584096281),(1285,15302557813),(1287,136904768659655),(1289,69827109486700),(1290,136904566972582),(1291,132506520461478),(1292,36876517629310633440329796),(1293,1031447471044313184),(1294,93693817303195486355890195),(1296,69827109486689),(1297,69827109331000),(1299,93695551328666912121233430),(1300,604185167217784900915444359316),(1301,6752053330311195115607),(1303,549501283724959785),(1304,972894629782691993),(1305,67078330417265),(1306,66528239034427),(1307,25502294093),(1308,544999333096284216),(1309,208914994831419),(1310,9187478466035421749398),(1311,1540287703718486101),(1312,27985322081),(1313,25703620705),(1314,963863240063991894),(1315,954856040809250900),(1316,1008899236337696864),(1317,72543371168378787367411796),(1318,14462814868921438257198),(1319,67078330417244),(1320,972895729294188692),(1321,71949049537185222856821988149388836919),(1322,1080981019430133872),(1323,73752887684684622807212180),(1325,1117018612743422072),(1327,1144003376062832766),(1328,453124442237856485114550673446),(1330,8560320698774942154884),(1331,196819964190787),(1332,1080989815724458096),(1333,10921224619164856254472),(1334,38387896323317795597901886),(1335,972870438513442961),(1336,9150553435096478679160),(1338,237502632722488),(1339,7971754517009027084520045758431236),(1340,4949472509238775234862699766775945),(1341,72543408219520413025321072),(1344,1612350796187099206),(1346,67078330417249),(1349,1117009816449097848),(1350,269898132273143560851442155524),(1351,16442654820),(1354,11068532865424234455076),(1357,12618144956902162350102),(1358,25502294108),(1360,136896714563669),(1361,73753035317183454796603524)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2446301,get4 s2446301 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2446301 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xce18883bf07f5 0x24e2bd89d10d6d 0xf0c12840dd857e 0x43613889d481ff) (w 0x45e42d864b119d 0x1dc439d81198dae 0x5ee3b581ef0042 0xdec0cac65d0909)) (q (w 0x110c25e80b70ea6 0x3ea0edc0210ee2 0x1c12109c1ef0426 0x1b5c43e82518a0a) (w 0x5ec1d981db0426 0xaf4241417b8ed6 0x240c514842f0ede 0xdec3d487531086))) (q (q (w 0xd6c2758a4f0c96 0x74c04d810b051e 0x634309807500fa 0x12f41098201028a) (w 0x5ec26885d509fe 0x843b8882d0ee6 0x85c20e84a91006 0x25243a9409b83de)) (q (w 0x26c0a2c09d016e 0x1dcc27f883f0ebe 0x1e3a04dc1ef105a 0x110c28f86610bce) (w 0x1d4c3b5837b05be 0x1d7c25e84d309a2 0x843b8809b01ae 0x35c0a2875e82f7)))) (q (q (q (w 0x45c3b5418d8136 0x80452486d71436 0x33c0f7817b031a 0x94401087710136) (w 0xd9c18e85d08137 0x1c1411984af0be2 0x210c280843f088e 0x8843b984bd0e32)) (q (w 0x843b8809b0dde 0x192c3d486690f4a 0x12f43af84ef0c92 0x26c37786d70442) (w 0x1daa0bdc0210ee2 0x13fc01087711262 0xdec3608752831b 0x134445881db86c6))) (q (q (w 0x13fc25e817b031a 0x1bbc36b82210ee6 0x5ee01087710136 0x12f426889b50ed5) (w 0x63601087710ee6 0x1f24010862b0ee1 0x76c28d82b18cc2 0x1dcc27f84bd031a)) (q (w 0x51215ec0210ee2 0x1dba0a2c75f09fe 0x2144204841314da 0x8cc02d8103068e) (w 0x80438284b50bb2 0x514218876b02c2 0x13fc25e818d057a 0x1dc404d86ef0ee6))))) (q (q (q (q (w 0x14620a2c17b0042 0x843b884bd04a2 0xfd40eb846482f7 0x5cc138814b0b2e) (w 0x9d42ec85350402 0x76c3a9875f0c66 0x51429184bd06f6 0x26c37786d70442)) (q (w 0x13443b780210ee2 0x514128851a828b 0x111c3b585bd0c62 0x5ec217843f0886) (w 0x1e9c3d483670a02 0x1ce438c86490c96 0x13b40108771097a 0x1bbc36b8221097a))) (q (q (w 0x51601087710136 0x1dc425e82510a3d 0x7940a0418d8042 0x5ee158817a8283) (w 0x12f42098a330edd 0x76e28280210ee2 0x6aa128c7950e8d 0x1764382805b03b6)) (q (w 0x51426881610402 0x1dac221817a828b 0x20f40c64145828a 0xdec04e825b05fa) (w 0x110c0a280b70ea6 0xac63e4874683b7 0xaf621f82510909 0x1d4c1bd80210ee2)))) (q (q (q (w 0x1912160c145016e 0x2dc160876f0622 0x1dac1e18a1b09a2 0x2cc056861303b6) (w 0x24454642c1828a 0x82c0f382ff031a 0x1e743d4802303ca 0x192432587050f4a)) (q (w 0x1b5c11081731056 0x1c6434986450826 0x26c37784bd0e72 0xdec04e80210ee2) (w 0x134409f80b70ea6 0x76c3b583c31436 0x51405980ad0c26 0xaf43b740238582))) (q (q (w 0x2dc3a9837b0046 0x8e0108771028a 0x12f4382850510a5 0x1dbc0108771087e) (w 0x134c2dd82008123 0x12d442885d88137 0x2440b084130136 0x7c40ac8200828b)) (q (w 0x79e0c388d683b7 0x5640bf840d0349 0xb0627f8798857b 0xb0417dc53b0ee5) (w 0x8c04886bd044a 0x104c4198144861b 0x110c3b5842f0122 0x65c0dd88e6828b)))))) (q (q (q (q (q (w 0x14c27886550b36 0x843b88223097a 0x1b5c0b980230d7a 0xc521adc17b028a) (w 0x1d7c1a482711036 0x172c0cb81690e1a 0x13c432a86530b36 0x286c2dd82f100a6)) (q (w 0x134c25e814b02ba 0x1af411284430ed6 0x5ec0a286d70046 0xd6c37780210ee2) (w 0x9c41f6875e8693 0x172c0768283017a 0x13c432a86530ac2 0x274185825300a6))) (q (q (w 0xd2404d820111ee 0x12f41ad86ef03de 0x110c3b5842f09a6 0x5ec0a286d7044a) (w 0x843b880230d7a 0x1dcc09087dc8137 0x70c0ee80330bba 0x65c174828702d2)) (q (w 0x15842cd87a90b96 0x195432586530cd2 0x94c02984f10c92 0xc442b7869b0296) (w 0x51436b82250136 0x10bc22184470ed6 0x1ce438c869302f6 0x1af40108771097a)))) (q (q (q (w 0x134c048846f0046 0x198412d89388067 0x5843b58443031a 0xcc3a9837b0296) (w 0x48641b82fa8137 0x7bc0a2c6ef0446 0x2443b8809b0402 0x1af401080330ea6)) (q (w 0x484048409b8046 0x89401987530243 0x8c35e809b0dae 0x63204dc0210ee2) (w 0x192c3d4817b86f6 0xcc3a984bd09e2 0x26c268876b0886 0x1af401087710446))) (q (q (w 0x4643b5418d8046 0x843b8809b09a2 0x9d406d8a488233 0x1cec0c1800d034a) (w 0x127c0488119081a 0x634377809b0946 0x1864330817a801b 0x1dac22180330ea6)) (q (w 0x1d4c34e809b09a2 0x13443b584430066 0x2232006c00d0136 0x26e3d4879d06f6) (w 0x36e010830d0ee1 0x124c0b8891907e1 0xbfc4968907029a 0x1c141bd88f10142))))) (q (q (q (q (w 0xa2406d8437088e 0x15842c3859b0f3a 0x192432a864b0f4e 0x1a4c36b822509e2) (w 0x1d4c25e87390e32 0x27401186bd0066 0x2860108771001a 0x104c1f28253124d)) (q (w 0x1d4c21784430ed6 0x24401186bd0066 0x36e382800d03fa 0x1dcc06188350ddd) (w 0x25404b8389073a 0x12b422580bb0536 0xf9c22483e5004a 0x7f404884130a5a))) (q (q (w 0x19b41c181ff03f6 0x1d7c3b884bd0136 0x94c3828505133a 0x5ec33085e705fa) (w 0x3404e80a101b6 0xdec01186bd0042 0x186434e80330ea6 0x1d4c06d817b0cc2)) (q (w 0xbea006c0a10066 0x1b5c1bd82251166 0x1d4c04887710306 0x8c35e80210066) (w 0x88c0904097801a 0x1d4c3b880970dde 0x8c35e80210066 0x2440a28770812f)))) (q (q (q (w 0x1af401080330ea6 0x107410a40218046 0x3404b802103de 0x8605b8200801b) (w 0x1cfa011c23314a5 0xb1c3c440338466 0xadc15d83ee8123 0x17b43d3831f0926)) (q (w 0x2862a08748812f 0x1cf421c83b313c9 0xad420b84150e8a 0x7aa06dc2bb056e) (w 0x14e4302874d0cd2 0x284006836f1202 0x14e43a640a189d2 0x1eec33781eb0233))) (q (q (w 0x86425a83fe8243 0x2f406386e90306 0x269c39a8121064a 0x113415c82b7141e) (w 0x2843984145881e 0x4620a2c1450143 0xaec2e2866913da 0x14dc00641198572)) (q (w 0x5ee19f800c829b 0x320c1c3390019 0x1504006418d8a7a 0x7ae1a2800c8387) (w 0x320ffc3410019 0x150c0064215875a 0xa261c0800c8433 0x3214dc39b0019))))))) (q (q (q (q (q (q (w 0xccc00642e98676 0xc2e1bf800c85f7 0xe7a006c3af0019 0xe8c1d0430d8746) (w 0xcce1d18384863f 0xd1a19cc3a30695 0xe8c2a2433b8746 0x36e06d840e867f)) (q (w 0x492133c28f04cd 0x142c0e441258a16 0xf629c803c8393 0x4b2147c5050f61) (w 0xadc04b412d826a 0x10fc3e740978572 0x894435434189fe 0x1d341a08744868b))) (q (q (w 0xaec15a818d0432 0xddc1d243418572 0xad427586530c1a 0xd041a3c4bd0572) (w 0xad408c82848693 0x14c1a48749056e 0x36c41080048697 0x132c35a834b0da2)) (q (w 0x36e1a48749066a 0xd8c129860b1201 0x36c05b82cf062a 0x132c1a082b7056a) (w 0xd243a4833505da 0xd0c265890a81b7 0x15c44c742cf816e 0x416782dd1146)))) (q (q (q (w 0xadc15a8343016e 0x1cd41a487490572 0x18121a5c34101b6 0x1b444748145012e) (w 0xad4142805301ce 0x1ad409083250232 0x1cd41a487490696 0xae415b834101b6)) (q (w 0x136417b8734812f 0xaec04b81a7089a 0x2841a487490682 0x25c1a38748812f) (w 0x5844ee40978682 0x21ec17940a189a2 0xdbc16184ea81b7 0x76423d40e78982))) (q (q (w 0x2904325411988b6 0x5161bd88c88243 0xad610b80cf0d21 0x2fa15bc0970f45) (w 0x25c2a840bf812e 0xaee04b85d28573 0x1ba161c0970cd5 0x25c2b4406f812e)) (q (w 0xd0604b856c864b 0x16f21a3c0970aa9 0x25c0974349812e 0xd2e04b87e4825f) (w 0x8c21adc09711d9 0x25c46c4231812e 0xc0e04b830286ff 0x5ba1c0c09710ad))))) (q (q (q (q (w 0x25c4be416f812e 0x97e04b825e8707 0xda1c2c0971225 0x25c3cd4037812e) (w 0xe7604b85d68737 0x21a21cfc0970ce5 0x25c02143a1812e 0x3c604b80f08087)) (q (w 0xaea04bc0970a5d 0x107425c42bb8b7e 0x27c08d43a383de 0x12f4458411b820e) (w 0x2dc269890a875b 0xede282850e875f 0x81a0c1c18304e9 0x79410f87210fda))) (q (q (w 0x77405f420782e6 0x239c327815303ae 0x2fe0b980530e42 0x134420488610c89) (w 0x1bb20ebc3bf02c2 0x8843cc43c58442 0xfee11084ec87db 0xfb2200c29b064d)) (q (w 0x4241cd44038a0a 0x14941aa4417820e 0x22e41cf841706da 0x124c042801d024a) (w 0xa941e7894f092a 0x21f42cf8923029e 0x10ec0aa81df126e 0x7633485b109fe)))) (q (q (q (w 0x2a12042c38f1455 0xf1436a42a5897e 0xf160bf8624873f 0xb444f887d50411) (w 0x10a61688208882f 0xfd20c7c43f031d 0x11643d3897b0dee 0x69c0f586fc8863)) (q (w 0x261c3268818834f 0x17b42e485e7116e 0x1126138865b0cc2 0xb4406e870f1142) (w 0x23e43b484c508de 0x37647c87691542 0x2b605680cf0425 0x3760d3836f01b9))) (q (q (w 0x1c3c06e890d0f0d 0x1e1c46d870e81bb 0x2dc146834303fe 0x3760b080dd0eba) (w 0x1e1a0d3c1ff1215 0xe9c0d382a5059e 0x2dc269870f0a0a 0x29320d3c0dd0ef6)) (q (w 0x30438742cf8692 0x69c3ae80dd0ef6 0x37610c87848183 0x1b1a0d3ca3b1142) (w 0x1e1a060c0c1140a 0x3044db85050c06 0x112e25e8a348183 0x37206dc4e701b5)))))) (q (q (q (q (q (w 0x37638780c10896 0x30406e87330f0d 0xcdc42540c18e1e 0x3bc099816e81bb) (w 0x5ac07882c3013e 0x4a4097868e81e3 0x5ae32484f28253 0xb0e25e891f13c5)) (q (w 0x119620483110db9 0x1f0a1f1c3bf07c5 0x12ec51044838ab6 0x27ea161c2c30466) (w 0xefc1fe83f90316 0xff60578a7a8317 0x1482247c2f1044d 0x127e267816304d2))) (q (q (w 0xbec17684df0801 0xb601680c48803 0x29b2062c2190809 0x13fc265c4bd14c2) (w 0x7fc3ae87590ea2 0x20b4401833f02d2 0x1462287c86f09d2 0xc32290c751021a)) (q (w 0x149625c853305de 0xcfc29284fd0a31 0x192c3d4852103fe 0x60410884eb0e9e) (w 0x3dc0d184bd02d2 0xf5c28780bd01a6 0xd84274842f07b6 0xf5e20981ef10de)))) (q (q (q (w 0xf6e267849f0731 0x14ca186c3570619 0x12b41e0833f0832 0xf6c18483e9061a) (w 0x1d72184c1ff099e 0x1d440c6810d0996 0x84418487590676 0x68c2a781690302)) (q (w 0x33c06980f701ea 0x21bc2748361017a 0x143c1eb841303de 0x4360f783610826) (w 0x6ac07b80f90425 0x2dc10940f9821a 0xcec10c850e821b 0x21bc2748361021a))) (q (q (w 0x21e43b4410d83de 0x2204042877a861b 0x192c3d387a9061a 0x14ec25e84eb0c92) (w 0x6ac0b480c5080a 0x3e408680f70346 0x7bc437836109d2 0x22dc2fe82e0818b)) (q (w 0x9c421e89950692 0x1da43c2872d147e 0xdec45d40f991be 0x192c2f687a901f2) (w 0x21bc1b087470c92 0xcec0c682190982 0x21bc27480c505f2 0x3dc0d140c583de))))) (q (q (q (q (w 0x12643ad40f99006 0x43404e8212821b 0x3e40b4895f017a 0x9c422c84310bc6) (w 0x1d9c3c387830eb6 0xba40c6821903fe 0x436062836103d6 0x136c19d83d90425)) (q (w 0x21bc08680c5042e 0x84e07c817d03de 0x121c20987b30611 0x9c444083f30ef2) (w 0xb860d584f90ece 0x14ec217830913e5 0x2a6c24487870a32 0xb8431385cd0646))) (q (q (w 0x9c4240865b13aa 0xcec0d584f90ece 0x3d410881ab09f2 0x2f406780d301ee) (w 0x5a40c0817d0426 0x7bc1b0886f01f2 0x1e0a062c10d018a 0x3cc10040d38432)) (q (w 0x17404088030936 0x3f207ac1ef0346 0x192a07bca6f0a1a 0x2d43a88747028a) (w 0x5f406780d70bf2 0x3d40c080f7013a 0x36c2fc40f9818a 0x40445280ad00ba)))) (q (q (q (w 0x5f406281ef01f2 0x252431240f981ea 0x5f405680b709fe 0x31445280f7013a) (w 0x43607c80f50302 0x13ac243848913a5 0x51613884810c92 0x5a407c810d017a)) (q (w 0x297a07cc36101ea 0x7bc0a280bd105a 0x60407b817d02d2 0x3e41b080c501ea) (w 0x39c05a8750821b 0x6341fb80cf0bf2 0x36a05ac09d105a 0x1da2073c0d7026e))) (q (q (w 0x5f407c810d016a 0x604073827901ee 0xd840f780c501ea 0x1d841bb8870816b) (w 0x270c0e186fd0ed2 0xd843b3853909b6 0x3e44fa836081f3 0x5a40f780e7016a)) (q (w 0x178a086c0c501ea 0x26cc16f84c70c7a 0x136c04e853f07fa 0x2d407c810d13f2) (w 0x60407b81ef01ce 0x31407a816902fa 0x39c0e189f881cf 0x5f40c080f7016a)))))))) (q (q (q (q (q (q (q (w 0x3dc52f80c501ea 0x31407a817d0302 0x39c29c89f881cf 0x6040be80f7016a) (w 0x176a05ac0c501ea 0xc043bb40c593ea 0xcf44fc40e78eb2 0xac05685f881eb)) (q (w 0x58407340f9816a 0x2d404e80f913ea 0x136c40780c106c2 0x3e6525875c81cf) (w 0x136c4a0816901cd 0x39e07d853f0a72 0x43605a819d1005 0x4341a180e703d5))) (q (q (w 0x39c40089f881cf 0x434080810d01f6 0x2d40fe810281cf 0x20842518080826f) (w 0x1143ad421189b6 0x126c25487790556 0x1d9c300808102b6 0x68407982110e86)) (q (w 0x52c1b0802700ba 0x11607380cf016a 0x2063bd89f50eed 0x2d2022c045026d) (w 0x3ce07380cf148a 0x22dc4f483b313dd 0x3cc04080f904e2 0xd0c05e80b50296)))) (q (q (q (w 0x14fc1b0853903d6 0x17e2040c0e7008a 0x58c0ad8015018a 0x7ac29c853f0102) (w 0x11406780b506c2 0x39c067897301ce 0x3ea022c0b50322 0x434407810101ea)) (q (w 0x11602280d709ce 0x20606780af01f5 0x40a062c1590169 0x57c05a40e783fe) (w 0xd8425e808481e7 0x7fc5184085808a 0x25c405a8a45010a 0x216040836104ee))) (q (q (w 0x21406288f30bb5 0x2d40cf808101e6 0x2140568a46810b 0x2dc07d4085816a) (w 0x17e40228145017a 0x20604083610a56 0x20207ac1fd01f5 0x2d40af81a902d2)) (q (w 0x2b43124081904a 0x214412808101e6 0x21607a80b48103 0x17e207ac33b0431) (w 0x11407b802b028a 0x5f406780bd02d2 0x604042836101ae 0x27dc2f0402b816a))))) (q (q (q (q (w 0x54275894d0c96 0x3d40af814b0322 0x21406780d70056 0x13a405a836102fa) (w 0x11404084c105f2 0x17840a5880a8057 0x1eaa042c191129a 0x110c282837b112a)) (q (w 0xecc04286150df6 0x17e416f894d0bc2 0x2d40a5819101e6 0x11404084c106c2) (w 0x752040c0c5015a 0x35c4014085836e 0x212015c02b0102 0x13ac324897b08a6))) (q (q (w 0x17e41278271097a 0x1ec0138361008a 0x33c05e819d0a3a 0xac086805d01ae) (w 0x9e05a8159016a 0xd2a015c4d31265 0x200a02ec109020a 0x1ee007807d0566)) (q (w 0x1b7a03ec0450dbd 0x2a2c015408186c2 0x4e42c08878810b 0xf1c21684b8815b) (w 0x384039805e816b 0x139c36f81a300fa 0x1c00786df1002 0x254401400791ae)))) (q (q (q (w 0x3e04280250176 0x3c100896f151d 0x13fc00380850eb6 0x7bc36f807d0346) (w 0x862003c8f30f0e 0x1864423400f86ee 0x1e0c007851f0cc2 0x142c26184431376)) (q (w 0x52c0b08779060a 0x2044798787000e 0x26ec3c140078dbe 0x3e0c682190f0e) (w 0x1d6a012c72b1475 0x52c2f3802b0f22 0xae2c188750cc2 0xac3bc8a8f105d))) (q (q (w 0x1d9c43f83050a0a 0x7bc416807d0d8a 0xc2015c0810dbe 0x199c2c380a70272) (w 0xc12018c6610bce 0x13143c1892b0aae 0x265c4b980850eb6 0x1f436287830056)) (q (w 0x1b7c003818d02fa 0x226a015c53b00e6 0x214182875b0a0a 0xbcc03b876712e6) (w 0x13840be807d0d8a 0x1c0c0818d03de 0xfc2015c02b0dbe 0x124c14e81c90d9e)))))) (q (q (q (q (q (w 0x22fc4c58929092e 0x1ca402c8031013a 0x16c428580830d46 0x179c32d86690f4e) (w 0x22ec332860d0cc2 0x1d6c53884c506de 0xc60f780db010a 0x1b14018899712e5)) (q (w 0x1c0be816900fa 0x1e1c18286df0102 0x1f6c3bc40318056 0x1d6a02cc6c502c2) (w 0x13fc02c808508a2 0x1f40188767071e 0x1e1c36f800702fa 0xb7c4e340318056))) (q (q (w 0x1e1c27f80850eb6 0xd2c1ce856a80b3 0x124c12a81c9068e 0x271c49383bd092e) (w 0x16c43348587125a 0x1eb432d86670cc6 0x1a8c39480a706f6 0x1e1c27f80850eb6)) (q (w 0x1643b380db0106 0x1f4362830503de 0x1c015817d0102 0x3c3bc40078dbe) (w 0xc4003814b02c2 0xc12003c6df0102 0x79404b400f8466 0xc603480670057)))) (q (q (q (w 0x7202cc1ff01f9 0x199c33085a10c32 0x7626189ab0cb6 0x5e2025c04b0735) (w 0x17e1f783f3039a 0x19e15182a1050d 0x1eda034c225053d 0x7a450e40778f8e)) (q (w 0x6400f819680fb 0x7e25189668033 0x12bc10580a501e1 0x3b432487a503ca) (w 0xc4a040c6550ac2 0x38a042c2ed05f6 0x1e4a04ac2f105da 0xb5423e40bb86ee))) (q (q (w 0xce2858032818b 0x1bb206bc0070de9 0x2112070c7510586 0x142c01140e383c2) (w 0x3b617d82cc8047 0xe92078c38d05ad 0x1aea079c35306a2 0x1ed207ac6b905f6)) (q (w 0x21c07740f785f6 0x19542b0804f050a 0x992043c6530b96 0x26a207cc2430576) (w 0x3ee27f836f02aa 0x263c1d284891321 0xd6c0b787028203 0x131428b410d8476))))) (q (q (q (q (w 0x10941fc413786de 0x794119884082b3 0x57e1dc842282b7 0x10fc10487d50909) (w 0x191c014807082c7 0x1b0c0d5843f00fe 0xbe40b084150a7e 0x60400186be8303)) (q (w 0x65e29f86c28303 0x4412641818302 0x227a0cec0130012 0x67e27f8139071e) (w 0xd220d0c23312a1 0xec2e0805100ce 0x4ec1a3403b84e6 0x4ee25e8a4e80cf))) (q (q (w 0x129c22684b30ecd 0x3da0d1c4a50956 0x78406241a989ce 0x78c01d847c818b) (w 0x1da01dc2d1113a 0x12341d640778442 0x12f403b83770442 0x7140ee834a836f)) (q (w 0x2342e3827d0332 0xde41a485730c3e 0x49c32a859b06d6 0x1e9442e81730416) (w 0x12f411084f10c92 0x1f44ad408d84e2 0x9c404682ff0032 0x166c32487a502e6)))) (q (q (q (w 0x13c4325879d0caa 0x19dc35884bd0442 0x12541dc83bb0926 0x25d43e086c68033) (w 0x9c435d80f50802 0x9bc0db80190d72 0x1e943d3866907ea 0x13c403b8649091a)) (q (w 0x660b98221097a 0x194403ec7b909e1 0x8842c8855d0f4e 0x166c11080be811b) (w 0x1e943d385c314ce 0x5cc11086490caa 0x90c14140f58032 0x82c02980bf048a))) (q (q (w 0x18a431385af0b96 0x3d4278848b0f72 0x5cc1108019011a 0x162c324807c8033) (w 0x1f611085ab0f4a 0x236138860709e1 0x2343b281b70431 0x2361108173097a)) (q (w 0x234432a859b11c5 0x3d60b9808d0442 0xfd40ef827f08f5 0x19243d386510b46) (w 0x3d40b9822111a2 0x1e9c0b5408d811a 0xba4110829b12ea 0x1f400c81b7011a))))))) (q (q (q (q (q (q (w 0x192425d84ec81eb 0xba411089750f4e 0x1f400c81b7011a 0x1edc246896082d7) (w 0xfec32487a70cd2 0x5ac1c480f5097a 0x122c24a807682d7 0x192c4d8875c80ef)) (q (w 0x173c07e862b016e 0x1dc105816b017a 0x234174807d01ea 0x5cc1108019036e) (w 0x107c1be82ce8033 0x14141b385190a36 0x12bc32587a91476 0x1940b987a50b9e))) (q (q (w 0x6410185050c92 0x28e2032c4bd0442 0x9241f94077897a 0x194279407d848a) (w 0x141c48240658442 0x3d61258314811b 0x1f64310827b07e5 0x1c40b4842f0136)) (q (w 0x10540b08a1507ca 0x124c12988730eee 0xdbc262883105fa 0x26e36180a70386) (w 0x26c2f3866110f1 0x1e0c26281c3136e 0x19bc4f181c28137 0x8cc14c87650b52)))) (q (q (q (w 0x130c0cf81c282d7 0x26b40b48a150eee 0x13a411980d502d6 0x26cc14c8765040a) (w 0x4e4241416b936e 0x26dc0e183771536 0x1d94102836104e2 0x1bcc01386c30532)) (q (w 0x13a418289b302d6 0x13a4072809a82d7 0x2a843b2409b82d6 0x13fc4b7877711f2) (w 0x5ac04d86c3136e 0x26c48687828137 0x236c3c1416b8e16 0x1d620dbc70b0136))) (q (q (w 0x19c1d5416b82d6 0x108423182cb0c6a 0x56c0e481250be2 0x16c433483650c1a) (w 0xdc40f2865b0cca 0x7160b0828c80cf 0x2dc0e283a7075d 0x9a400a41cd83fe)) (q (w 0x80410a81f30c5e 0x5ac26981db038a 0x294c53a41d582c2 0x75452a81fb0786) (w 0x88c48d877702c2 0x1e1411981cd0d86 0x26c3c184bd031a 0x7360b5870b0a0a))))) (q (q (q (q (w 0xa1c06d808305b1 0x154c13880490eca 0x1a7c24a81ed00be 0x172c32487a7027e) (w 0xe742c783610ca6 0xdb428083490bbe 0x142c527837d0e4a 0x64445a88f704a6)) (q (w 0x192c3d48843085e 0x1c2c01386c309d6 0x26c3c18785097a 0x63452a84d303fa) (w 0x5ac0e686f303de 0x13c06680e88093 0x5e453081070222 0x724420822d0696))) (q (q (w 0x163c0d68049024a 0xe741b088c50aee 0x1ea44218501116a 0xdf42d886690ac2) (w 0x192432a864b06da 0x4fc0be84eb149e 0x1e142858a5503fa 0x1a7c04e81ef031a)) (q (w 0x5ac38581910e4a 0x1b0c04d8783097a 0x1260e686f3004e 0x134c41789b50eed) (w 0x26c3c184bd02d6 0x1bcc0c687850092 0x832024c1b7039a 0x13e4c6816f021a)))) (q (q (q (w 0x1a40cc81bb0a31 0x1c2a02fc053044a 0x1d1c32587a90f5a 0x70c3c140838eb2) (w 0x1e0a066c0830137 0x1b7206dc0830a72 0x3a63bb804901f6 0x2ec05682d3006d)) (q (w 0x140c361403780a6 0x7f40388277006e 0x125c17181250392 0x267c45f825305ba) (w 0x13fc02486dd013a 0x196c33485b10406 0x199430686610bce 0x1d941b784c51176))) (q (q (w 0x7dc534403788a2 0x11443b280371266 0x1e0c26684db060a 0x28f4361403781d2) (w 0x9dc10781bd017a 0x1c9434f806702e6 0x8cc0f280490dba 0x19a406183890f4a)) (q (w 0x11443b240678cb6 0xc1426288a100ce 0x36c3c280370de6 0x20c3c18759019a) (w 0x87c063865e806f 0x1c605b898080cf 0x11ca010c4cd0041 0x36e09c87c30afa)))))) (q (q (q (q (q (w 0xbfa074c53f006d 0x1b72051c2e30146 0x23c17541118092 0x4fe12583e6811f) (w 0xf9a0b5c4ff12dd 0x15c0b3416f8822 0x7bc26a8297028e 0x11622684e9008a)) (q (w 0x15ec01e815907a1 0x1ada02bc44d077e 0x14fc0a6817b0306 0x2cc02d8102828f) (w 0x2ce1c389d680b7 0x24cc18a82f10941 0x105c3c24159899e 0x70c06086e10a7e))) (q (q (w 0x7fc14640c18f0e 0x1ea40d3870e82cf 0x30425e862b0c96 0x5e616881628183) (w 0x18e43d483770a2d 0x130c21c84ff0436 0x198c2d1821a82f7 0xafc29f804902fb)) (q (w 0x1241bb843f090a 0x23920c1c53f0182 0x69e22c86630b46 0x198c2d182d108e9) (w 0x116421f8377090a 0x6b64e187610af6 0x304332860d12c9 0x6de1bb843f090a)))) (q (q (q (w 0x8f443c817311f9 0xb942b385b70212 0xfc163834b0682 0x1814337889d074a) (w 0x1eec3d485890b16 0x13fc2f785f30bda 0x117c2308271071e 0x2f426e41cd85ee)) (q (w 0x15ec13881cd1536 0x1c9434f80d50eee 0x3940d681b70222 0x14fc1bb80c109d2) (w 0x6de00786f2835b 0xbb41d784d90001 0x73600782da8003 0x82000c0010359))) (q (q (w 0x11425b80951326 0x2dc1d7810301fa 0x60c060817b0043 0x82022c0010792) (w 0x60c26d87cb12ae 0x3040db853f0792 0x11406a853f09d2 0x14fc27480e50002)) (q (w 0x116452185f08003 0x8601381150dda 0x1d542bd81a713e1 0x8436a81df003a) (w 0x44d987130d1a 0x70c27483050182 0x282c02083188003 0xb441c789f50126))))) (q (q (q (q (w 0xcf40f5875913fa 0x14fc27f80010686 0x1fa000c0c109d2 0xbe40744021887e) (w 0x11617c80368083 0x30401080410001 0x251428b40418002 0xdbc26284ff087e)) (q (w 0xec3e6407f85a2 0xe342e485a3118e 0x19843318393071e 0x131427f851706e6) (w 0x115c21f82d106de 0x1c7436c807f08ba 0x24c38487770d2e 0x14fc17c80c10082))) (q (q (w 0xee0e184cd0002 0xb441c784ff04b9 0x8404940418ec2 0xcf40f580370082) (w 0xbe429f80c10076 0x74182403b8002 0x6e41c98470803b 0x400181c28083)) (q (w 0x114000403b8076 0x26a2000c53f0076 0x2534100403b86de 0x14e4000404589a2) (w 0xb443ec86ab00ff 0x1b7c29f8111087e 0x60a680008127 0x24e36f80930385)))) (q (q (q (w 0x44204ac8db0d95 0x25422580d58432 0x302049c0930d96 0x14fc08840958a72) (w 0x1720a6c6df022b 0x176114822b035e 0x5ee1da84350799 0x22ea0c1c17f0291)) (q (w 0x2744cf41a7897a 0x13441f3820104a6 0x6de06880fc835b 0x3ba0b3c0b702cd) (w 0x133c0b7410f821e 0x7561c784e482df 0x18443d28561009d 0x29404f823b0c0a))) (q (q (w 0x31c06d828b1316 0x13e1bb838f043e 0xc4a06dc3bf0745 0x78617781ff0616) (w 0x7940188815012d 0x245c1ad8528812f 0x3020f1c34903ba 0x2a8c31241eb8536)) (q (w 0xe540b080a109a2 0xa4413341ed8826 0x14fc39241f7899e 0x65c36242058e52) (w 0x1a8c29f869e832f 0x8461df867a841f 0x68a109c4d10ba9 0x123c19541a38936))))))))) (q (q (q (q (q (q (q (q (w 0x8ee05c8632842b 0x1c82002c4d90009 0x104c1ca423d843e 0x15e203805684bb) (w 0x1ea01ec4f70079 0x133c187407b81b2 0xe601c8a7681b3 0x10a132c4c50721)) (q (w 0x13840604043843e 0x9a626f80c084cf 0x302139c5110181 0x11ac06042798a26) (w 0x9f629880c084f7 0x30213fc53b0181 0x63406042838816 0x30629980c0831b))) (q (q (w 0xc7a142c52308d9 0x148c28a42878a46 0xa36291833e8517 0x74c14284251065) (w 0x14fc1ff83f909c6 0x74e1df8407089a 0xa1a012c2330049 0x2a2098c32d0262)) (q (w 0x2a617682fb03d6 0x17c40d985471239 0x19a40e4815b0362 0x2942143c2330b62) (w 0xaa214cc767066e 0x11141ba806b04ae 0x9cc0ce83f884af 0x67613d84ad04f2)))) (q (q (q (w 0xc143b387bf032d 0x88411186aa84f3 0xa6c4c286ac8537 0x36e26880da853b) (w 0x4c008822701e9 0x7fc05b84d30012 0x9a407b40098616 0x8cc02e401383d6)) (q (w 0xac131805c81eb 0x152415b402b8466 0x95a07bc22f0462 0x279c3bb41eb858e) (w 0x1afc0e1853f116a 0xddc14a422780fe 0x89c3018778845f 0x284a12bc7070a0a))) (q (q (w 0x1de425e8219116a 0x89e12b818d044e 0x22a2004c2890011 0x127212bc0c70642) (w 0x2dc0ff82730012 0x9ce0bf8a8a84c7 0xa7e37a853f0de5 0x1a6029821d00d1)) (q (w 0x266210ec45504bd 0x89c150c2d10986 0xaae25f86168547 0xace22183770329) (w 0x44e0df81130459 0xeda0dfc4bf0565 0x35a116c30506ee 0x295c0d542b380fe))))) (q (q (q (q (w 0x110c15541ab94f2 0xb9c0ba821c8557 0x22041e5847501e6 0x18642d1860d0ece) (w 0xc1419b87a70282 0x196c33086630cca 0x2dc1d389f1127e 0x130c001875b09a6)) (q (w 0xacc16880950d46 0x9fc088843b0766 0x3ce0498227031a 0x5d611381bf0319) (w 0xaac11640f381e6 0x89c0c680f302aa 0xe0401c832481e7 0xa3c08283248073))) (q (q (w 0x46c07180f70a8e 0x168c0a881570f1a 0x198c43a87a70b0e 0x14140f2865b0cce) (w 0x35c26189f106ee 0x10ec1d987290d46 0x188c54040f78272 0x3dc182415182be)) (q (w 0x3de08880950d8a 0x2543c1861b13e1 0x634113827f01ee 0x1bb2079c17501e6) (w 0x89a07bc6d5004e 0x275a0afc18d0006 0xe2c060817b0962 0x1d9c1b984530712)))) (q (q (q (w 0x7ac07181d9128e 0xa8c282833705a2 0x2dc1d38305075e 0x168c0af875b09a6) (w 0x27c433086630c32 0x1ca435184c306ee 0x3cc13d818d012a 0x9fc088843b0126)) (q (w 0x279c36240f3844e 0x44421d80f3012a 0x3ce0c6822704fe 0x40e19b8a790205) (w 0x6340afc65d13e1 0x9fc08880f3097e 0x1fc3c140f3844e 0xe120dfc27f02eb))) (q (q (w 0x474095806b06aa 0x6bc15c81050456 0x124c05281130a96 0x1acc0a788990742) (w 0x161c2d086190236 0x196c33386610b62 0xddc09c851f112a 0x5540c683050a0a)) (q (w 0x65c107820501e6 0x89c22184c3037e 0x198430c872e80d7 0x12fc0aa83770e96) (w 0x634079806b0886 0xa840c6406b844e 0x1ac0ef82270876 0x26cc3ad406b81e6)))))) (q (q (q (q (q (w 0x44e4f0822681e7 0x6843b38337127d 0x134c05b83a7060a 0x14fc1d981130eb6) (w 0x44e03582270886 0x55c24b82870609 0xec12d8a190146 0x179c221820f040a)) (q (w 0x146c32d81130cc2 0x89c261837709fe 0xc1201dc06b029a 0x6ac08189fd0fce) (w 0xec3ad84d3074e 0x44c15e840d13f2 0x196c334853f029a 0x130c1bb84ff0a36))) (q (q (w 0x89a01dc06b044e 0x5ec182806b0056 0x55435983cf112a 0x110c10782050076) (w 0x199c2d0865b0b62 0x13fc28d86610c32 0x1ac11384c306ee 0x1ac07d82268057)) (q (w 0xa641c7832e8077 0x124c01d875b016e 0xa7c0aa887d079e 0x1864306802b01ae) (w 0x196c33086650bda 0x110c27f83770a36 0x1ac113853f0986 0x794143402b82ea)))) (q (q (q (w 0xee1078205060a 0x28e035816b044d 0x15341d9808f0281 0x6c408f80a50076) (w 0x8cc08d85090062 0x81406b80a3060a 0xddc09c853f041e 0x130c0158197033e)) (q (w 0x161c32d86690b62 0x89c03588170cce 0x151c54a8324811f 0x8dc08d83a1014a) (w 0xddc09c84c3029e 0x161c32d86690b62 0x55435986610c32 0x205c33385a10886))) (q (q (w 0x28e182822700d6 0x65c1078205011e 0x28c088408f8056 0x83c0158197011e) (w 0x72434a402b840a 0x7940ad85f1071a 0x13fc152408f8186 0xae035802b044e)) (q (w 0x3f402d80d10c01 0x86202dc9f905d2 0xac04d40a38056 0x28c08881170146) (w 0x3c4020402b844e 0x23543c6847708ea 0x10ec22c83b31372 0x1e9c01584ff044e))))) (q (q (q (q (w 0x198430c865b0cd2 0x10603586630b46 0x97c44b81b913b5 0x72408381090592) (w 0x8a40d8808d024a 0x16c43348619051e 0x196c330823303ca 0x10ec06b8843060a)) (q (w 0x89c26186a30e52 0x74015806b09fe 0xac11387290d46 0x1044f8401d80d6) (w 0xac001868d0e26 0x6843804041844e 0xac001833d13fa 0x24c0208709044e))) (q (q (w 0x23600e806b099a 0x23435c83770705 0x1a34389806b0082 0x106113802b0006) (w 0x13fc11384c30fa1 0x1bb41b0802b00d6 0x89c16880030082 0xf32001c0930056)) (q (w 0xec425684b50166 0x103c378845307f2 0xb4410d8475089a 0x10ec101800504ea) (w 0x198430c807f0126 0xc4f886630b46 0xac035801d099a 0x1ab2001c2270986)))) (q (q (q (w 0xb4410d83610176 0x19942d1860d0006 0x10ec03f89f10cc6 0x1ac1138093003a) (w 0xe00e81c30056 0xac03584ff145d 0x740e182270006 0xc42a82268007)) (q (w 0xe03584ff0056 0xd64002c131064d 0x7c0168982803b 0x33c02c401f8946) (w 0x7a4086402b815e 0x1ab2016c20b041a 0x34a020c2250442 0x43c115406b8386))) (q (q (w 0x169c2d685b310ca 0x14c06380671106 0x19e11981e5043e 0x23604f80a50735) (w 0x7bc179818511ad 0x1fc356409b89ce 0x88c37640a38dea 0xf2400140af8d72)) (q (w 0x23fc05885fa8167 0x1b244288161057a 0x4441df84cf0446 0x862058c00308ca) (w 0x2c413f81111446 0x2a2c10040b18222 0x21440b082bd125e 0x44423280b10dbe))))))) (q (q (q (q (q (q (w 0x2c600183bf099e 0x632068c43f1425 0x2c40c780f1940a 0x80413981a48163) (w 0x10244288161125e 0xefc26780b10dbe 0x95c0d340b18006 0x294099803881f7)) (q (w 0x22a4026808101de 0x158432487a5018e 0x1c2a01cc0530caa 0x136511827f00ee) (w 0x104026812109e5 0x14c07d404d81ca 0x1ea432a85610eca 0x10410c88d10c96))) (q (q (w 0x27405540c781ca 0x31c18d8085072e 0xdf4293812f0bfe 0x22cc280836706c6) (w 0x19a427f84bd099e 0x1ea432a85610c92 0x39402088d10c96 0x1bca055c003009a)) (q (w 0x13405580c78432 0x2f404380808157 0x1d9400980a904de 0x19243d284af0072) (w 0x1a7c38584f100a6 0x12f4055827f0de6 0x4e02680e50082 0x10a01cc43f1085)))) (q (q (q (w 0xd9c340839b013e 0x3ac28088fb146e 0x12f42cd81df1476 0x13cc32587a90caa) (w 0x10c51d86e28087 0x4c279864b0f52 0x2c407284bd0082 0x121421b839a8027)) (q (w 0x11c08d864f0122 0x16142c886050cb6 0xddc09c821f0af2 0x28143c1404380a6) (w 0x10c0198311008f 0x1a8c1df87ef071a 0x4e411984ff043e 0x13c0d1800306ee))) (q (q (w 0x196a021c6f50d46 0xd8c0358a9d01da 0xc37a84cf010a 0xd8c1c4800c809b) (w 0x82454e80c3058a 0x8c32086670cea 0x2a2c0fe81fb00d6 0x27fc3b382fb009a)) (q (w 0x13fc182804300ce 0x1bd410f83bf05f2 0x3c43c1400d8006 0x4c006827f0047) (w 0x12cc13a400d8162 0xa0c0fb819d07f2 0x9ec1df84cf0622 0x25e435740138006))))) (q (q (q (q (w 0x183c0f982008087 0x5840d2817f00e2 0xefc267840910a2 0x22c025404d8006) (w 0x52c01788fb0336 0xf8c1f0883303c6 0xc1df846f0622 0x12c01c86c28097)) (q (w 0x14041b3842f088e 0x19a42cd87a907da 0xfec32486550c96 0x12f402686ab0536) (w 0x133c35686c50cee 0x4fa025c00309fe 0x21440b080a103b6 0x2dc1df84cf0812))) (q (q (w 0x964154404f8006 0x174438d803b088e 0x142421481b3020e 0x8ac2f881c90186) (w 0x19a42d1803102b6 0x13fc32d86630b62 0xc1411981e50d46 0x19a4047403186ee)) (q (w 0xcdc0db403b8b62 0x19d42da805c80cf 0x1d9c1c788070752 0x296c01d860500ce) (w 0x10bc22384370ade 0xc44f884850f06 0xc140f2823306ee 0x8bc35186f50dbe)))) (q (q (q (w 0x13c05b84ff099e 0xee001800d0096 0x3c21f81df1021 0x114c14a86f500d6) (w 0xf7417a82750316 0xc5404c824f07be 0x7e41b1800900ea 0x854030848f0126)) (q (w 0x39c02c816502ba 0xec0b381ff03c2 0x13fc02580b7009e 0x26001800d099e) (w 0x1b0c21f84030d5d 0x1b1402686ab04fe 0x268c2f2400f8d5a 0x12f4049822100ee))) (q (q (w 0x5e4379403b86ee 0xee1bb803b0d92 0x1b7c025c4170f05 0x7e425c403b8076) (w 0x98c0b2815d091e 0x13c13f803b02ce 0x133c004827b001e 0x26001800d077e)) (q (w 0x7c413a80dd0499 0x4c1fc84b703e6 0x9ec1df83110506 0x288410c400d8006) (w 0x24cc0b2879e801f 0xee00184cf1516 0x52405a84690369 0xec0ae818709ae)))))) (q (q (q (q (q (w 0x133c17c89ff0ece 0xc440f7841d077e 0x67c10c404d8006 0x3e00786c5009a) (w 0xa02cc4cf0005 0x1344001405d8992 0x1c60b0800280c3 0xa040c4130005)) (q (w 0xf8400140858786 0x23e1ee8002810f 0xa04cc15d0005 0xf9c001409f82ca) (w 0x2ae15780028153 0xa058c34f0005 0x191400140c3942e 0x39e419800281bb))) (q (q (w 0xa075ca5b0005 0x25b400140d981b2 0x3be296800281db 0xa078c23b0005) (w 0xc4400140fb880e 0x40e23f800281fb 0xa086c3bf0005 0x1024001410f8e3e)) (q (w 0x45e10980028227 0xa08dc3950005 0x75c001411d860e 0x2860508002823f) (w 0x3e2090c25d0005 0x71400140b38166 0x4ae0ac800281f3 0xa02bc0570005)))) (q (q (q (w 0x114001412f82de 0x4c60a38002808b 0xa09fc2110005 0x6b4001414783da) (w 0x53e0e98002829b 0xa0aac1670005 0x299400140db81b6 0xe07f800282af)) (q (w 0x4e40ea86050f85 0x86427f810d06ee 0x122425e86c5009a 0x3e20e80fd001e) (w 0x1ea402f816911ad 0x13bc32a864b0b36 0x12f427f841d044a 0x6d2026c3610126))) (q (q (w 0x52405a809b00ea 0x1b0a03ac099030e 0x13625e804d01a2 0x16417680750075) (w 0xee0f7841d021a 0xfe40c4842b0509 0x1d620e810d07fe 0x10ac2cd8a6b027d)) (q (w 0xa2454e80110cce 0x23c18b83630616 0x279c13a805300ea 0x27c075848f01b6) (w 0x7d454589330296 0x1e0c21f81df0076 0x164007804d0d8a 0x3e1b08093083a))))) (q (q (q (q (w 0x9ac008c0cf04c1 0x93a01dc11706be 0xec145810b0022 0x1cc04c848f01b6) (w 0x2dc08b82971266 0x240f78059001e 0x166c0a580688023 0x27432a89330ac2)) (q (w 0x89409c886709e6 0xee0f78217017a 0xddc01d81790d85 0x24c02c818d0077) (w 0x10740f7801306c2 0x13401186c4809b 0x98a009c1ef0026 0x9ac0e583990666))) (q (q (w 0x2dc08b80cf04da 0x235c10b81870026 0x7bc20e80590022 0x1c40a740098012) (w 0x3ec507809500ae 0x8e03a827c8023 0x47450784b907f2 0x113400884f503de)) (q (w 0x164004853f01f6 0x2040244009821a 0x19240a086f8809b 0x1ac412482470bea) (w 0x2439484bd0dca 0x13bc45e864880af 0x13c402983d280d3 0x3e007805680e7)))) (q (q (q (w 0x1ce121824500e5 0x3e007801300ad 0x4741fc802301b5 0x43400884f5141e) (w 0x4622680fb0a7e 0x3a009c0330cb5 0x46027800f8022 0x44366822100d1)) (q (w 0x2439484bd0dca 0x180c01582408023 0x45c27f89330132 0x1640078009016e) (w 0x1ca400440118022 0x100c37c40118022 0x343668725087e 0x2439486e5009e))) (q (q (w 0x1bea011c011001e 0x1c9404c844b019e 0x7bc0068933042e 0x2439480b7022e) (w 0x4402c800f04f6 0x1d0c15a40098046 0x3c03f8008801b 0x21e407e80128013)) (q (w 0x4343768701051a 0x119c25e890f0012 0x184038810e801f 0x3c48780e08023) (w 0xdbc14a400f8012 0x4e0048011073e 0x179c4cf80a70085 0x13fc09b836f0cc2)))))))) (q (q (q (q (q (q (w 0x43403880a904a6 0xa74057811300c2 0x8e009842f0012 0xce1cf81470519) (w 0x5fc054811b0495 0x43408f80a100e2 0x10ca021c0610012 0xcc009842f09fe)) (q (w 0x3e004800f0046 0x1c02009c43f0329 0x13aa011c90900f2 0xddc01180af07d6) (w 0x94c004842f097a 0x43403880a90022 0x44c021811300c2 0xce11080928047))) (q (q (w 0x13e00480770e01 0x94c01b80fd010d 0x1e41f5842f087e 0x184004810d09e6) (w 0x13e019804f06e2 0xdc413f81790105 0x8c02786ed0d92 0x267a007c00f0012)) (q (w 0x147c05386610bce 0x10bc12985050d8a 0x4405483050086 0x434089806100e2) (w 0x3c3ad84c506de 0x10fc4e640238012 0xc445d40438852 0x13141b786f50e52)))) (q (q (q (w 0x8c36f80090eb6 0x5e43c14031801e 0x1b7c018827f009f 0x3c3ad836f0046) (w 0x3f4027400f8012 0x8e004875b06de 0x196c0b487a50b9d 0x1c040418a3b034a)) (q (w 0xc625e80710432 0x10bc018837b0f2d 0xc600481130022 0x47c050811b0789) (w 0x15e0898009015e 0x240ab802901dd 0x1c408681130152 0x94428b402980c2))) (q (q (w 0x10bc018805706f6 0xc625e84ff0022 0xc4376890d0dc5 0xb02018c00f0012) (w 0x8640418057887e 0xc441b8059873e 0xc40198009001e 0xc414986ec8063)) (q (w 0xc6007818d0012 0x1c408681f10305 0x25c00b81568067 0x16c43338587014e) (w 0x44217851f0cb6 0x1d6c1bd84c509fe 0x44c08680710012 0x1ca437a83050466))))) (q (q (q (q (w 0xfe200bc0310d46 0x16c4fc82750b4a 0x109c01980170d8a 0xa4156844f084a) (w 0x44c03880110152 0x184018800f021a 0xc4007806a8023 0x117433482c8802f)) (q (w 0x221432d81050212 0x77c51d828f129e 0x8cc1bd8017087e 0x4436f830503ca) (w 0x1d6c39486a3098a 0x63401886f50012 0x15c066400f801e 0x1ae436a8219044a))) (q (q (w 0xd84004822f0526 0x5e27e813a8023 0x24c030827f0075 0x440c68361083a) (w 0x79c3124011801e 0x1a1c08b841d0012 0x9b2014c1ef083a 0x85c0c380cf002e)) (q (w 0x1074014837b11ae 0x4408b81ef00c2 0x27c3cf4011801e 0x1d9c2f3814d0132) (w 0x21e422880230cc2 0x1d6c2628007021a 0x3c0f780110012 0x5c13f804a802f)))) (q (q (q (w 0x5e008800f000e 0x16c409240238432 0x95433682d51172 0x24dc30483bd0cb6) (w 0x210c13288cb0016 0x8c3c1843f03be 0x1ca435186c5014e 0x1d6c1bd84c5000e)) (q (w 0x13fc182800f0012 0x45c00640078022 0x44007841d000e 0x3b2003c017031a) (w 0xfe401e8291084a 0x281435c400b93a2 0x6040218092801b 0x131427f843f13ce))) (q (q (w 0x2401b800d06e2 0x13ec04a81310a7e 0x1c02e80fb089a 0x2408684fb0016) (w 0x1c22680fb00ba 0x15844c6802c800f 0x5cc32d86670f4a 0x1a004c007043e)) (q (w 0x54c359400b9382 0x15dc2a38341073a 0x41c06585730aea 0x26b411b822b0392) (w 0x19a40a183650b42 0x196c33387a50b62 0x13141bb88bb0466 0x1c0f281730a0a)))))) (q (q (q (w 0x35c0128304801f 0x1314008c0070382 0x8e169813c802f 0x11e2014c0c90259) (w 0x116c0bb81d10c6e 0xa403781d9035e 0x158c2b284410462 0x22b400d80550166)) (q (w 0x172c2e689870502 0x1c138815105a2 0xa603986b08037 0xd6c0ee80510331) (w 0x362016c00702e6 0x1400e835d003e 0x25641768335134e 0xe3c375400589b6))) (q (q (w 0x288a00ec00704e2 0x269405d401f8446 0x1834337815b0392 0x169c2d685a90b66) (w 0xddc11987ef03ca 0x4ba018c13909fe 0x47419884a70956 0x26b405e83290672)) (q (w 0x8cc3f783890062 0x30c0b4830504f2 0x13fc13b8071009a 0x1ca4351813906ee) (w 0xa7c0cb8007003e 0x45408882950126 0x1f86ee 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16711360608),(1,15234908292),(2,75263565330337945795682401),(3,102),(4,63307059405456599135901576696722145284),(5,1720444884227678263),(6,954846691470352468),(7,21103462039768472560367238464934182918),(8,1116962534630260849),(9,66528239034460),(10,1080952980809744496),(11,1116962534630236245),(12,544996034964021289),(13,583943318949380023750522455346238277681158),(14,1860087259941576791),(15,6715299459800142454824),(16,572019281996030037),(17,1585320401322582033),(18,4685995474408320753719),(19,12282306713),(20,5608355197738786684969),(21,959367336212717664),(22,970634455996146370368609001478),(23,108312969625746),(26,1261038684137005063),(28,208915733053553),(29,609140252658664985313424449577),(31,115465402853049207104438303),(32,819738703185780777),(34,97866468180008),(35,1117024657037074457),(36,16107511920),(38,15637749872),(39,9150665990447714500649),(44,64079783811092741043781716),(47,940923894869091044796731277337),(48,245),(49,92369178402948),(50,544992183720534057),(51,968391028141883539),(56,1384613),(61,1112489724550045843),(62,196819494133798),(63,2039961),(66,1859747),(70,262470491963644302907679088646),(72,193520556679200),(73,1376296),(74,2039934),(76,1351843),(77,118209782243472),(80,11342651539),(81,100063611633688),(84,1099005867595432100),(85,1099002567651000461),(86,38387674854252486139740168),(88,118211795517593),(95,732891635532022648989645217815),(96,1126035162746568830),(98,202317723697169),(99,100063075106870),(102,131955623329888),(105,136347495825504),(106,7516979240),(107,136347495350312),(110,9003056067342853505156),(111,1022576859644949523180732997673),(113,1657386792527863825),(115,15839592611),(116,16711843952),(117,136350516002936),(120,15839436933),(121,116556286525524),(122,427415756821848233555338955849528015716358),(123,954847239279657000),(124,118761551372436),(128,36875816589985437828382790),(129,1099010815397863588),(136,16107044904),(140,1657386792192180271),(144,132502493798533),(148,262472306053458114634186244119),(149,972894630655221908),(151,8560307183028324941988),(162,544992185599442966),(170,117108995465312),(173,1414200105942573098),(175,66528239034465),(177,62128581640233),(188,62128917282857),(190,14056991003449009954913),(198,1032288),(199,8523817073),(201,1117024664620957799),(202,66528238993500),(203,83570937692184),(211,208915733094492),(212,8191322759758202986592),(222,93696436957031684169343001),(224,572020931934609449),(225,2039904),(230,4686013488806830202921),(255,119311307055200),(258,8053981251),(259,31132127517084458569465881),(263,8053981191),(266,990910679572824196),(268,1974368),(279,8523817057),(282,38387195225429858891292719),(284,9076770979995399643159),(286,10920936392636995239961),(293,108312768168068),(307,16577388670),(308,16577650814),(315,1630311),(319,1974398),(326,136355549012065),(330,8523817052),(335,100063612108854),(344,28253823061),(352,69827109421112),(379,572017632728588375),(385,462803294968590797753475004832396416778246),(386,983098),(398,1022576860309072855975221190697),(412,1117012018827821153),(418,10330721639374396792852),(419,1841997538375368710),(420,1769972933713297474),(421,262470491963644309505084358662),(435,25502318683),(436,1585336894333083680),(441,36876517629313382823460944),(447,6288279868767549849566289473118233),(462,224307687669826),(490,1724935288440676390),(502,549505682240888873),(509,1693419988129865769),(525,135252212392083),(548,943356555628168575484674351184),(549,8121098299),(552,69825498636373),(578,25502253148),(640,25502318699),(681,15089733908562725355524),(686,3481897),(688,3547417),(717,3547433),(721,3481969),(729,3416379),(730,3547451),(732,3350847),(755,3449173),(757,193520556818464),(763,4685981960860659662896),(769,8188272737),(774,3514721),(801,206716306530329),(820,3383679),(978,3383607),(979,3383655),(980,3416445),(983,549505682240888857),(988,13208395738412493496361),(993,12987079838376689066016),(1001,38387896287284599861264432),(1011,14093884482798926389303),(1013,1585320400853270560),(1017,7859114700806403817619),(1052,25502122035),(1055,14429905049),(1070,93695551328666912121307177),(1074,3514649),(1084,208915733053537),(1117,208915733053532),(1119,549489737779003412),(1131,16510279846),(1139,10920724719606218145817),(1144,10330428905398147907601),(1158,8120868923),(1177,134152700854420),(1198,12214820918),(1227,14429905043),(1249,136903559872598),(1255,64683139731600350546501656),(1272,25502294113),(1282,7584096281),(1297,69827109331000),(1299,93695551328666912121233430),(1307,25502294093),(1349,1117009816449097848),(1358,25502294108)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2446301 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0xc654e843f02f9 0x7e0038377003e 0x2dc07c81f1025d 0xc05480dd0496) (w 0x184088804d0242 0xe04980a100e2 0x1c00f83770062 0x56c0dc88e6803f)) (q (w 0x16ac10385b30aba 0xc140de82330b4e 0xc6003821f02e6 0x8c04883690695) (w 0x11841bb8139006a 0x288a011c00708be 0x8c3dc40338082 0x2194306803f10f2))) (q (q (w 0x16643d386690f52 0xddc27f85910b26 0x1212011c007043e 0x2fc0a981bb0012) (w 0x87c011823d11ce 0x83c14f819702e6 0xddc00f8033040a 0x7c1bb8179000e)) (q (w 0xe3c1ea87e68013 0x3aa011c00702e6 0x1d9c05b80b100ce 0xcc007875a8067) (w 0x180c07283050046 0x83c14f807f09fe 0x7c0048603040a 0x7c1bb817909fe)))) (q (q (q (w 0x1aba007c0d50013 0x13fc21f80250f5e 0x1b8a00fc007097a 0x7e007801f0896) (w 0x10fc0d980c501e9 0x1ea42d1815b146e 0x19d433686710b6a 0x1a8c39481e50016)) (q (w 0x7c0e183050dea 0x2e00484ff001e 0x9433082b10e01 0x1c25e80030072) (w 0x1b8c48680f6801f 0x24c0388155001e 0x1d6a007c00b0012 0x1c40aa800f002e))) (q (q (w 0x2c00080030126 0xc74094400b8012 0x19dc0168a2701be 0xd9c153834900be) (w 0x6422f83ed034e 0xa400484ff02e6 0x19542cd86490f4a 0x104276864b0f52)) (q (w 0x3e00384bd0016 0xd144788133068d 0xdf41ce808d002f 0x14041b3817102da) (w 0x1ab402f88bb0582 0x166c3d4800f0cfa 0x13b432a864b0ac2 0x13fc02084bd0052))))) (q (q (q (q (w 0x65a007c0070016 0x2c007829f0062 0x3c404c8214803f 0xdec02c815503fe) (w 0xfb40d3842f06c6 0x13fc1fd864b0f52 0x240058191003e 0x34c00480c7097a)) (q (w 0x7e00f80090002 0x7c00781cd000d 0x70c37a40238016 0x3e004800f0046) (w 0x7c00584bd0381 0x73437a4023800e 0x7c00780010046 0x2600380090016))) (q (q (w 0xdfa005c11104fe 0x239c0e3805f0922 0x1c0b98019097a 0x1e942cd87a90d5e) (w 0x19432486550c96 0x12f4020802909e6 0x57a005c0070016 0x240c6800f897a)) (q (w 0x9fc379400b8016 0x2c00486e30896 0x2c00780028017 0xc004818c8007) (w 0x49c0e7823e8007 0xe74105885d0b72 0xddc1b381951072 0x1e943d387a900fa)))) (q (q (q (w 0xfec03286490c96 0x2400c81730442 0xe00384bd0006 0x634001895d0c05) (w 0x11c36240038012 0x2404a800b84fe 0x3e004818d0006 0x30404e84b10089)) (q (w 0xdcc09183890606 0x2c43ad84c50fd6 0x10fc16886a304d2 0x6604980a100e2) (w 0x1d9c00d84c50891 0x38c22984550032 0x168c30684750232 0x198c33281630bce))) (q (q (w 0xb4421f89f10cc2 0x394004827f0f06 0xc1428283770d46 0x2540038003001e) (w 0x3c07280a30012 0xe004818d0006 0x40c04480ab00d9 0x2e4042809b00c6)) (q (w 0x265c07589331516 0x80c06b819100c2 0x8e405640098006 0xce405384c5117e) (w 0x9dc27380090eb6 0x1b1410180d700a6 0xc117837709fe 0x1812004c007051a)))))) (q (q (q (q (w 0x1d9c007c7c3003a 0x1b1409c83770012 0x32004c003045e 0x1c00480e90042) (w 0x281400789c2801b 0x3e1bb80030272 0x1400789cf032d 0x13a40018277001a)) (q (w 0x42a002c0070012 0x33c03d87f3069a 0x4d4075834b0836 0xb4c05b85eb1266) (w 0x117c0798605058e 0x114400e8101046a 0x1d9c1c7827105ee 0x1a8c3948305107e))) (q (q (w 0x184146846f045e 0x9c1bb81ef09fe 0x1fc0038003000a 0x27c40884005800a) (w 0x13ac32587a90076 0xc002826700c2 0x2c002827f097a 0x260028095000a)) (q (w 0x12f40a280130ec9 0x235c0b4804f000e 0x20fc1338217017a 0x1413f80270126) (w 0xc0f7800906ee 0x154a002c005012a 0x5400b808b014a 0x3c4073817102da)))) (q (q (q (w 0x1ea4217839d00be 0xb041b685610b36 0x64c14a86550c96 0x4440248643044a) (w 0x33436187250d3e 0x12f4002821909fe 0x1d9a004c18f000e 0x9c41c4875b0352)) (q (w 0x442fb87d3098a 0x35c3c181df087e 0x80c13b82190012 0x1c27f80050006) (w 0x140c680050386 0x4ac04c802e8013 0x2dc0aa81ff0056 0x862005c0050006))) (q (w 0x12f43ad400d800a 0x704066400f898a 0x3c0138093001a 0x1400480010016) (w 0x140c680070006 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h14 h22 h36 h44 h52 h59 h62 h92 h93 h94 h100 h126 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u86 := (R u22 Z1076 22)
  have u30 := (R u94 Z1500 94)
  have u96 := (R (R u94 (R (R (R Z1550 u78 78) u86 86) u93 93) 94) u126 126)
  have u90 := (R (R u94 (R (R (R Z1551 u78 78) u86 86) u93 93) 94) u126 126)
  have u32 := (R u96 Z1606 96)
  have u95 := (R u128 (R u96 (R u94 Z1636 94) 96) 128)
  have u88 := (R u128 (R u96 (R u94 Z1647 94) 96) 128)
  have u80 := (R u128 (R u96 (R u94 Z1648 94) 96) 128)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2446301 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R u90 Z1338 90) u92 92),Z2645,Z3756⟩,⟨(R u71 (R Z333 u69 69) 71),(R (R (R u36 Z1839 36) u44 44) u52 52),(R u128 Z2902 128),(R Z3907 u93 93)⟩,⟨(R (R Z597 u80 80) u92 92),(R Z2141 u44 44),(R u62 (R u57 Z3110 57) 62),(R Z4056 u93 93)⟩,⟨Z948,Z2366,Z3437,Z4161⟩⟩,⟨⟨(R u1 Z45 1),Z1403,(R u37 Z2716 37),Z3786⟩,⟨Z444,(R u37 Z1908 37),(R u121 Z2933 121),Z3932⟩,⟨(R u7 Z713 7),(R (R Z2193 u44 44) u59 59),(R (R u62 (R Z3184 u30 30) 62) u64 64),Z4093⟩,⟨Z1012,Z2432,Z3534,Z1012⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1659,(R u22 Z2769 22),Z3832⟩,⟨Z497,(R u101 (R u71 Z1999 71) 101),(R u57 Z2949 57),Z3955⟩,⟨(R u1 Z827 1),Z2262,(R u128 (R u96 Z3309 96) 128),Z4122⟩,⟨(R (R u22 Z1102 22) u30 30),(R u121 Z2519 121),Z3644,(R (R u22 Z1102 22) u30 30)⟩⟩,⟨⟨(R Z190 u100 100),Z1729,Z2824,Z3876⟩,⟨Z541,(R u57 Z2070 57),(R u121 Z3038 121),Z3998⟩,⟨(R u90 Z905 90),Z2325,Z3339,Z4141⟩,⟨(R u22 Z1198 22),Z2588,Z3703,(R u22 Z1198 22)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z1364 u59 59),Z2677,Z3760⟩,⟨(R (R Z386 u80 80) u88 88),(R u37 (R Z1888 u5 5) 37),(R u57 Z2917 57),Z3919⟩,⟨(R u14 Z609 14),Z2154,(R u57 Z3117 57),(R Z4060 u93 93)⟩,⟨Z961,Z2382,Z3463,Z961⟩⟩,⟨⟨(R u65 Z65 65),(R Z1469 u30 30),(R u101 Z2738 101),Z3792⟩,⟨Z455,Z1931,(R u121 Z2937 121),Z3938⟩,⟨(R u7 Z723 7),Z2218,(R (R Z3233 u59 59) u64 64),Z4097⟩,⟨(R (R Z1021 u88 88) u92 92),(R (R Z2460 u44 44) u64 64),Z3575,(R (R Z1021 u88 88) u92 92)⟩⟩,⟨⟨(R u36 Z156 36),(R u37 (R u1 Z1678 1) 37),Z2780,Z3858⟩,⟨Z512,(R u36 Z2023 36),(R u121 Z2974 121),Z3982⟩,⟨Z859,(R Z2274 u100 100),Z3321,Z4126⟩,⟨(R u7 Z1145 7),Z2541,Z3654,(R u7 Z1145 7)⟩⟩,⟨⟨(R u22 (R u14 Z264 14) 22),Z1758,Z2839,Z3880⟩,⟨(R Z568 u44 44),(R u57 Z2083 57),Z3052,Z4039⟩,⟨Z917,(R u14 Z2333 14),Z3384,Z4146⟩,⟨(R u57 Z1251 57),Z2592,Z3712,(R u57 Z1251 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1387,Z2684,Z3764⟩,⟨(R u1 Z402 1),(R u101 Z1892 101),(R u57 Z2925 57),Z3924⟩,⟨(R u14 Z656 14),Z2165,(R u121 Z3142 121),Z4084⟩,⟨Z970,Z2389,Z3508,Z970⟩⟩,⟨⟨Z87,Z1565,(R u62 Z2755 62),Z3820⟩,⟨(R u90 Z476 90),(R u101 Z1939 101),(R u121 Z2941 121),Z3946⟩,⟨(R u71 Z749 71),Z2222,(R u128 Z3239 128),Z4114⟩,⟨(R u22 Z1028 22),Z2488,Z3589,(R u22 Z1028 22)⟩⟩,⟨⟨(R u36 Z160 36),(R u101 (R u65 Z1704 65) 101),(R (R Z2805 u86 86) u126 126),Z3862⟩,⟨Z523,(R u36 Z2028 36),(R u121 (R u90 Z2981 90) 121),Z3988⟩,⟨(R u22 Z871 22),(R u37 Z2281 37),Z3325,Z4132⟩,⟨Z1151,(R Z2565 u52 52),Z3663,Z1151⟩⟩,⟨⟨(R u71 Z319 71),(R u36 Z1773 36),Z2869,Z3884⟩,⟨(R Z572 u44 44),(R u121 Z2100 121),(R (R (R Z3076 u44 44) u52 52) u59 59),Z4045⟩,⟨Z924,(R u14 Z2342 14),Z3401,Z4150⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z2616 u52 52) u59 59),Z3719,(R u121 (R u90 Z1270 90) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z1391 u92 92),(R Z2694 u100 100),Z3778⟩,⟨(R u65 Z424 65),(R u101 Z1899 101),(R (R u57 Z2929 57) u59 59),Z3928⟩,⟨(R u14 Z670 14),Z2169,(R (R u62 (R Z3180 u30 30) 62) u64 64),Z4089⟩,⟨(R Z995 u52 52),Z2406,Z3514,(R Z995 u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1571,(R u62 Z2764 62),Z3827⟩,⟨(R u90 Z486 90),(R u37 (R u7 Z1973 7) 37),(R u121 Z2945 121),Z3951⟩,⟨(R u14 Z771 14),Z2255,(R u128 (R u96 Z3297 96) 128),Z4118⟩,⟨(R u22 Z1077 22),(R u57 Z2499 57),Z3612,(R u22 Z1077 22)⟩⟩,⟨⟨Z179,(R u36 Z1725 36),Z2811,Z3868⟩,⟨Z531,Z2035,(R u121 Z3028 121),Z3993⟩,⟨(R u90 Z892 90),(R u101 Z2307 101),Z3331,Z4136⟩,⟨(R u22 Z1186 22),Z2570,Z3675,(R u22 Z1186 22)⟩⟩,⟨⟨(R u71 Z327 71),Z1817,(R Z2882 u52 52),Z3896⟩,⟨Z587,Z2117,(R u128 Z3095 128),(R Z4051 u93 93)⟩,⟨Z938,(R u62 Z2346 62),Z3432,Z4155⟩,⟨(R u94 (R u90 Z1319 90) 94),Z2641,Z3733,(R u94 (R u90 Z1319 90) 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1341,Z2646,Z3757⟩,⟨Z334,(R (R (R u36 Z1842 36) u44 44) u52 52),(R Z2908 u88 88),(R Z3908 u93 93)⟩,⟨(R (R Z598 u80 80) u92 92),Z2142,(R u62 (R u57 Z3111 57) 62),(R Z4057 u93 93)⟩,⟨Z952,(R (R Z2378 u78 78) u126 126),Z3439,Z4162⟩⟩,⟨⟨Z61,Z1404,Z2722,Z3787⟩,⟨(R u14 Z447 14),(R u37 Z1911 37),(R u121 Z2934 121),Z3933⟩,⟨(R u7 Z714 7),(R (R Z2194 u44 44) u59 59),Z3211,Z4094⟩,⟨(R (R Z1017 u88 88) u92 92),Z2435,Z3536,(R (R Z1017 u88 88) u92 92)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u37 (R u1 Z1666 1) 37),(R u62 (R u22 Z2771 22) 62),Z3833⟩,⟨Z499,(R u101 (R u71 Z2000 71) 101),(R u62 (R u57 Z2951 57) 62),Z3956⟩,⟨Z833,Z2265,(R u128 (R u96 Z3310 96) 128),Z4123⟩,⟨(R u7 Z1135 7),(R u121 Z2523 121),Z3651,(R u7 Z1135 7)⟩⟩,⟨⟨(R Z191 u100 100),Z1731,Z2829,Z3877⟩,⟨Z545,(R u57 Z2074 57),(R u121 Z3039 121),(R Z4034 u93 93)⟩,⟨Z906,Z2329,Z3351,Z4142⟩,⟨Z1201,Z2589,Z3707,Z1201⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1365 u59 59),Z2678,Z3761⟩,⟨Z387,(R u101 Z1889 101),(R u57 Z2918 57),Z3920⟩,⟨(R (R (R Z649 u69 69) u78 78) u93 93),Z2158,(R u57 Z3118 57),(R Z4061 u93 93)⟩,⟨Z964,Z2383,Z3477,Z964⟩⟩,⟨⟨(R u65 Z69 65),(R Z1470 u30 30),(R u101 Z2740 101),Z3801⟩,⟨(R u14 Z458 14),(R u101 Z1936 101),(R u121 Z2938 121),Z3940⟩,⟨(R u7 Z725 7),Z2219,(R (R Z3234 u59 59) u64 64),Z4098⟩,⟨(R (R Z1022 u88 88) u92 92),(R (R Z2461 u44 44) u64 64),Z3577,(R (R Z1022 u88 88) u92 92)⟩⟩,⟨⟨(R u36 Z157 36),(R u101 (R u65 Z1692 65) 101),Z2791,Z3859⟩,⟨Z515,Z2025,(R u121 Z2975 121),(R Z3983 u93 93)⟩,⟨Z864,(R Z2275 u100 100),Z3322,Z4127⟩,⟨(R u7 Z1146 7),(R Z2562 u52 52),Z3656,(R u7 Z1146 7)⟩⟩,⟨⟨(R u22 (R u14 Z267 14) 22),(R Z1760 u100 100),Z2855,Z3881⟩,⟨(R Z569 u44 44),Z2086,(R (R (R (R Z3073 u44 44) u52 52) u59 59) u64 64),Z4040⟩,⟨Z919,(R u62 Z2335 62),Z3385,Z4147⟩,⟨(R u57 Z1253 57),Z2593,Z3713,(R u57 Z1253 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z1388 u92 92) u95 95),Z2686,Z3773⟩,⟨Z410,(R u101 Z1895 101),(R u57 Z2926 57),Z3925⟩,⟨(R u14 Z657 14),Z2166,(R u121 Z3143 121),Z4085⟩,⟨(R Z992 u52 52),Z2392,Z3509,(R Z992 u52 52)⟩⟩,⟨⟨Z88,Z1566,(R u22 Z2757 22),Z3823⟩,⟨(R u90 Z480 90),(R u101 Z1941 101),(R u121 Z2942 121),Z3947⟩,⟨(R u14 Z759 14),Z2250,(R Z3263 u95 95),Z4115⟩,⟨(R u22 Z1032 22),(R u57 Z2490 57),Z3591,(R u22 Z1032 22)⟩⟩,⟨⟨(R u36 Z161 36),Z1712,Z2806,Z3863⟩,⟨Z525,(R u36 Z2029 36),(R u121 (R u90 Z2982 90) 121),Z3989⟩,⟨(R u22 Z876 22),(R u37 Z2287 37),Z3327,Z4133⟩,⟨(R u71 Z1174 71),Z2566,Z3665,(R u71 Z1174 71)⟩⟩,⟨⟨(R u71 Z320 71),Z1791,Z2875,Z3885⟩,⟨Z574,(R u121 Z2102 121),(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64),Z4046⟩,⟨Z926,(R u62 Z2343 62),Z3424,Z4152⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z2618 u52 52) u59 59),Z3721,(R u121 (R u90 Z1271 90) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z1392 u92 92) u95 95),(R Z2696 u100 100),Z3780⟩,⟨Z436,(R u101 (R Z1904 u69 69) 101),(R u121 Z2930 121),Z3929⟩,⟨(R (R u14 Z675 14) u30 30),Z2170,(R (R u62 (R Z3181 u30 30) 62) u64 64),Z4090⟩,⟨(R Z996 u52 52),Z2414,Z3515,(R Z996 u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1572,(R u22 Z2766 22),Z3828⟩,⟨(R Z488 u78 78),(R u37 (R u7 Z1974 7) 37),Z2946,Z3952⟩,⟨(R u14 Z773 14),Z2256,(R u128 (R u96 Z3299 96) 128),Z4119⟩,⟨(R u22 Z1089 22),(R u57 Z2503 57),Z3613,(R u22 Z1089 22)⟩⟩,⟨⟨Z181,(R u36 Z1726 36),Z2813,Z3873⟩,⟨Z535,(R Z2059 u100 100),(R u121 Z3029 121),Z3994⟩,⟨Z894,(R u101 Z2311 101),Z3333,Z4137⟩,⟨Z1189,Z2578,Z3677,Z1189⟩⟩,⟨⟨(R u71 Z328 71),(R u36 Z1819 36),(R (R Z2884 u52 52) u64 64),Z3900⟩,⟨(R (R Z593 u80 80) u92 92),(R Z2138 u44 44),(R Z3102 u92 92),(R Z4052 u93 93)⟩,⟨Z943,(R u62 (R u14 Z2348 14) 62),Z3433,Z4157⟩,⟨(R u94 (R u90 Z1320 90) 94),Z2642,Z3735,(R u94 (R u90 Z1320 90) 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1358,Z2674,Z3758⟩,⟨(R u7 Z338 7),(R (R (R u36 Z1843 36) u44 44) u52 52),(R u57 Z2915 57),Z3913⟩,⟨(R u14 Z602 14),(R Z2143 u44 44),(R u62 (R u57 Z3112 57) 62),(R Z4058 u93 93)⟩,⟨Z954,(R (R Z2379 u78 78) u126 126),Z3451,Z4164⟩⟩,⟨⟨(R u65 Z63 65),Z1414,(R u101 Z2729 101),Z3789⟩,⟨(R u14 Z451 14),(R u37 Z1912 37),(R u121 Z2935 121),Z3934⟩,⟨(R u7 Z720 7),(R (R Z2195 u44 44) u59 59),Z3231,Z4095⟩,⟨(R (R Z1018 u88 88) u92 92),(R (R Z2456 u44 44) u64 64),Z3572,(R (R Z1018 u88 88) u92 92)⟩⟩,⟨⟨Z141,(R u37 (R u1 Z1672 1) 37),(R u22 Z2772 22),Z3835⟩,⟨Z500,Z2011,(R u62 (R u57 Z2952 57) 62),Z3957⟩,⟨(R u65 Z840 65),Z2268,(R u128 (R Z3311 u126 126) 128),Z4124⟩,⟨(R u7 Z1137 7),(R u121 Z2529 121),Z3652,(R u7 Z1137 7)⟩⟩,⟨⟨Z247,Z1737,Z2830,Z3878⟩,⟨Z546,(R u57 Z2076 57),(R u121 Z3040 121),Z4036⟩,⟨(R u90 Z910 90),Z2330,Z3353,Z4143⟩,⟨(R u57 Z1248 57),Z2590,Z3708,(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1366 u59 59),Z2680,Z3762⟩,⟨(R u1 Z389 1),(R u101 Z1890 101),(R u57 Z2923 57),Z3921⟩,⟨(R (R Z651 u69 69) u93 93),Z2161,(R u57 Z3123 57),(R Z4062 u93 93)⟩,⟨Z966,Z2385,Z3501,Z966⟩⟩,⟨⟨(R u65 Z70 65),(R Z1472 u30 30),(R u101 Z2746 101),Z3805⟩,⟨(R u90 Z469 90),(R u101 Z1937 101),(R u121 Z2939 121),Z3943⟩,⟨Z728,Z2220,(R (R Z3236 u59 59) u64 64),Z4101⟩,⟨Z1023,(R u128 Z2473 128),Z3578,Z1023⟩⟩,⟨⟨Z158,(R u101 (R u65 Z1698 65) 101),(R (R Z2801 u86 86) u126 126),Z3860⟩,⟨Z519,Z2026,(R u121 (R u90 Z2976 90) 121),Z3985⟩,⟨(R u22 Z865 22),Z2276,Z3323,Z4130⟩,⟨(R u7 Z1148 7),(R Z2563 u52 52),Z3658,(R u7 Z1148 7)⟩⟩,⟨⟨(R (R (R Z298 u69 69) u78 78) u86 86),(R Z1761 u100 100),Z2856,Z3882⟩,⟨(R Z570 u44 44),(R u121 Z2093 121),(R (R (R Z3074 u52 52) u59 59) u64 64),Z4041⟩,⟨Z921,(R u62 (R u14 Z2339 14) 62),Z3386,Z4148⟩,⟨(R u57 Z1254 57),Z2594,Z3716,(R u57 Z1254 57)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z1389 u92 92) u95 95),Z2688,Z3775⟩,⟨(R u65 Z415 65),(R u101 Z1896 101),(R u57 Z2927 57),Z3926⟩,⟨(R u14 Z665 14),Z2167,(R (R Z3155 u93 93) u126 126),Z4086⟩,⟨(R Z993 u52 52),Z2394,Z3510,(R Z993 u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1568,(R u22 Z2760 22),Z3825⟩,⟨Z481,(R u37 (R u7 Z1962 7) 37),(R u121 Z2943 121),Z3949⟩,⟨(R u14 Z762 14),Z2252,(R u128 Z3295 128),Z4116⟩,⟨(R (R (R Z1073 u69 69) u86 86) u93 93),(R u57 Z2493 57),Z3596,(R (R (R Z1073 u69 69) u86 86) u93 93)⟩⟩,⟨⟨Z162,(R u36 Z1723 36),Z2807,Z3864⟩,⟨Z526,(R u36 Z2030 36),(R u121 Z3026 121),Z3990⟩,⟨(R u22 Z877 22),Z2299,Z3328,Z4134⟩,⟨(R (R Z1177 u88 88) u95 95),(R Z2567 u52 52),Z3666,(R (R Z1177 u88 88) u95 95)⟩⟩,⟨⟨(R u71 Z321 71),(R Z1813 u100 100),(R (R Z2880 u52 52) u64 64),Z3886⟩,⟨Z576,(R u121 Z2106 121),(R u128 Z3083 128),Z4047⟩,⟨Z932,(R u14 Z2344 14),Z3427,Z4153⟩,⟨(R u121 Z1276 121),(R (R Z2619 u52 52) u59 59),Z3722,(R u121 Z1276 121)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z1393 u95 95),(R Z2698 u100 100),Z3782⟩,⟨Z440,(R u37 Z1906 37),(R u121 Z2931 121),Z3930⟩,⟨(R (R u14 Z676 14) u30 30),Z2188,(R (R u62 (R Z3182 u30 30) 62) u64 64),Z4091⟩,⟨Z999,Z2420,Z3528,Z999⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R Z1574 u32 32),(R u62 Z2767 62),Z3829⟩,⟨Z493,(R u101 (R u71 Z1988 71) 101),(R u62 (R u57 Z2947 57) 62),Z3953⟩,⟨Z776,Z2259,(R u128 (R u96 Z3300 96) 128),Z4120⟩,⟨(R (R u22 Z1098 22) u30 30),Z2511,Z3620,(R (R u22 Z1098 22) u30 30)⟩⟩,⟨⟨Z184,(R u36 Z1727 36),Z2815,Z3874⟩,⟨Z538,Z2064,(R u121 Z3036 121),Z3995⟩,⟨(R u90 Z899 90),(R u101 Z2316 101),Z3335,Z4139⟩,⟨(R u22 Z1194 22),Z2583,Z3689,(R u22 Z1194 22)⟩⟩,⟨⟨(R u71 Z330 71),(R u36 Z1822 36),(R (R Z2885 u52 52) u64 64),Z3905⟩,⟨(R (R Z595 u80 80) u92 92),(R Z2139 u44 44),Z3105,(R Z4054 u93 93)⟩,⟨Z945,(R u62 (R u14 Z2349 14) 62),Z3434,Z4158⟩,⟨(R u94 (R u90 Z1331 90) 94),Z2643,Z3752,(R u94 (R u90 Z1331 90) 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z1363 u59 59),Z2675,Z3759⟩,⟨(R u7 Z343 7),(R (R (R u36 Z1844 36) u44 44) u52 52),(R u57 Z2916 57),Z3914⟩,⟨(R u14 Z605 14),Z2145,(R u57 Z3116 57),(R Z4059 u93 93)⟩,⟨Z958,(R (R Z2381 u78 78) u126 126),Z3458,Z4166⟩⟩,⟨⟨(R u65 Z64 65),Z1461,(R u101 Z2736 101),Z3791⟩,⟨(R u14 Z453 14),(R u37 Z1913 37),(R u121 Z2936 121),Z3937⟩,⟨(R u7 Z722 7),Z2217,(R (R Z3232 u59 59) u64 64),Z4096⟩,⟨(R Z1020 u92 92),(R (R Z2458 u44 44) u64 64),Z3574,(R Z1020 u92 92)⟩⟩,⟨⟨Z155,(R u37 (R u1 Z1677 1) 37),(R u62 (R u22 Z2773 22) 62),Z3854⟩,⟨Z503,(R u36 Z2022 36),(R u57 Z2954 57),Z3959⟩,⟨(R u65 Z845 65),(R Z2270 u100 100),Z3319,Z4125⟩,⟨(R u7 Z1139 7),(R u121 Z2532 121),Z3653,(R u7 Z1139 7)⟩⟩,⟨⟨(R u22 (R u14 Z261 14) 22),Z1755,Z2837,Z3879⟩,⟨Z551,(R u57 Z2080 57),(R u121 Z3041 121),Z4037⟩,⟨(R Z913 u86 86),(R u62 Z2332 62),Z3382,Z4144⟩,⟨(R u57 Z1250 57),Z2591,Z3710,(R u57 Z1250 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1367 u59 59),Z2682,Z3763⟩,⟨(R u1 Z396 1),(R u101 Z1891 101),(R u57 Z2924 57),Z3922⟩,⟨(R u14 Z653 14),Z2164,(R u57 Z3124 57),(R Z4064 u93 93)⟩,⟨Z969,Z2388,Z3506,Z969⟩⟩,⟨⟨(R u65 Z71 65),Z1564,Z2753,Z3806⟩,⟨Z470,(R u101 Z1938 101),(R u121 Z2940 121),(R Z3944 u93 93)⟩,⟨(R u71 Z742 71),Z2221,(R Z3237 u59 59),Z4102⟩,⟨(R u22 Z1025 22),(R Z2483 u80 80),Z3579,(R u22 Z1025 22)⟩⟩,⟨⟨(R u36 Z159 36),(R u101 (R u65 Z1703 65) 101),(R (R Z2803 u86 86) u126 126),Z3861⟩,⟨Z522,Z2027,(R u121 Z2980 121),Z3986⟩,⟨Z868,(R u37 Z2278 37),Z3324,Z4131⟩,⟨(R u7 Z1149 7),(R Z2564 u52 52),Z3660,(R u7 Z1149 7)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1765,Z2859,Z3883⟩,⟨(R Z571 u44 44),(R u121 Z2096 121),(R (R (R Z3075 u44 44) u59 59) u64 64),Z4043⟩,⟨Z922,(R u62 Z2341 62),Z3390,Z4149⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z2615 u52 52) u59 59),Z3718,(R u121 (R u90 Z1265 90) 121)⟩⟩⟩,⟨⟨⟨Z35,(R (R Z1390 u92 92) u95 95),Z2691,Z3776⟩,⟨(R u65 Z418 65),(R u101 Z1898 101),(R u57 Z2928 57),Z3927⟩,⟨(R u14 Z667 14),Z2168,(R (R u62 Z3179 62) u64 64),Z4088⟩,⟨(R Z994 u52 52),Z2404,Z3512,(R Z994 u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1569,(R u62 (R u22 Z2762 22) 62),Z3826⟩,⟨(R u90 Z482 90),(R u37 (R u7 Z1971 7) 37),(R u121 Z2944 121),Z3950⟩,⟨(R u14 Z769 14),Z2253,(R u128 Z3296 128),Z4117⟩,⟨(R (R (R Z1074 u69 69) u86 86) u93 93),(R u57 Z2497 57),Z3610,(R (R (R Z1074 u69 69) u86 86) u93 93)⟩⟩,⟨⟨Z178,(R u36 Z1724 36),Z2808,Z3866⟩,⟨Z529,Z2031,(R u121 Z3027 121),Z3992⟩,⟨(R u22 Z883 22),(R u101 Z2304 101),Z3330,Z4135⟩,⟨(R u22 Z1183 22),Z2568,Z3670,(R u22 Z1183 22)⟩⟩,⟨⟨(R u71 Z322 71),(R Z1814 u100 100),(R (R Z2881 u52 52) u64 64),Z3895⟩,⟨Z581,(R u121 Z2109 121),(R u128 Z3084 128),Z4049⟩,⟨Z935,(R u62 (R u14 Z2345 14) 62),Z3430,Z4154⟩,⟨(R u121 Z1277 121),Z2630,Z3724,(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1402,(R u37 Z2703 37),Z3784⟩,⟨(R u14 Z441 14),(R u37 Z1907 37),(R u121 Z2932 121),Z3931⟩,⟨(R (R u14 Z678 14) u30 30),(R (R Z2191 u44 44) u59 59),(R u62 (R Z3183 u30 30) 62),Z4092⟩,⟨Z1000,Z2430,Z3531,Z1000⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R Z1577 u32 32),(R u62 (R u22 Z2768 22) 62),Z3830⟩,⟨Z496,(R u101 (R u71 Z1997 71) 101),(R u57 Z2948 57),Z3954⟩,⟨Z811,Z2261,(R u128 (R u96 Z3308 96) 128),Z4121⟩,⟨(R (R u22 Z1101 22) u30 30),(R u121 Z2516 121),Z3635,(R (R u22 Z1101 22) u30 30)⟩⟩,⟨⟨(R Z189 u100 100),(R u36 Z1728 36),Z2817,Z3875⟩,⟨Z540,(R u57 Z2067 57),(R u121 Z3037 121),Z3996⟩,⟨(R u90 Z904 90),(R u101 Z2322 101),Z3337,Z4140⟩,⟨(R u22 Z1195 22),Z2586,Z3690,(R u22 Z1195 22)⟩⟩,⟨⟨(R u71 Z332 71),(R u36 Z1825 36),(R u128 Z2899 128),Z3906⟩,⟨(R Z596 u92 92),(R Z2140 u44 44),(R u62 (R u57 Z3106 57) 62),(R Z4055 u93 93)⟩,⟨Z947,Z2356,Z3436,Z4159⟩,⟨(R u94 (R u90 Z1333 90) 94),Z2644,Z3754,(R u94 (R u90 Z1333 90) 94)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
