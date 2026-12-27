import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2483200 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 12819226791) (lf 9224371956933029675162) (lf 141304224686273)) (node (lf 11879456905) (lf 33539064504365) (lf 1153045214430625952) (lf 3309923)) (node (lf 990879889489084564) (lf 125907840344261) (lf 139104396091627) (lf 85772107743256)) (node (lf 125905692565637) (lf 62128917192721) (lf 811059) (lf 138550948364346))) (node (node (lf 10000375941) (lf 11879686289) (lf 139103322218709) (lf 3293455)) (node (lf 99516339626131) (lf 69823350956087) (lf 1603340847750348836) (lf 3482023)) (node (lf 53328528793629) (lf 1646665) (lf 9298240007368016167084) (lf 131951596797976)) (node (lf 15637717129) (lf 6107586579) (lf 2056315) (lf 15436636262))) (node (node (lf 110511187370117) (lf 12148170899) (lf 69825498701911) (lf 3522869)) (node (lf 1237015) (lf 1144019871287591070) (lf 9076843046387410583718) (lf 3383707)) (node (lf 8264866511433774596240) (lf 1925325) (lf 140203907735727) (lf 12080144436)) (node (lf 129204227498147) (lf 990909030104334484) (lf 16846119099) (lf 138552693194836))) (node (node (lf 774704907479523460) (lf 450585) (lf 1843297) (lf 3293515)) (node (lf 32437673631771) (lf 565315) (lf 16040960235) (lf 1105987)) (node (lf 55528357404677) (lf 14832738445) (lf 132507192107217) (lf 1597494)) (node (lf 8707655931444491223180) (lf 794709) (lf 1720444884831944766) (lf 8707655931444491223180)))) (node (node (node (lf 1597573) (lf 1450033) (lf 68725718605853) (lf 3162371)) (node (lf 7674638256168252833928) (lf 68723570860077) (lf 6778806307) (lf 3457381)) (node (lf 6375858207) (lf 125907571875973) (lf 139104127639725) (lf 102264782405656)) (node (lf 56628540137507) (lf 132506252353741) (lf 2023635) (lf 116561118134336))) (node (node (lf 13221666949) (lf 12953460881) (lf 139103053717709) (lf 3162407)) (node (lf 99516339658901) (lf 69823216705583) (lf 1062977070778040484) (lf 3252619)) (node (lf 106113677910169) (lf 114912455614601) (lf 9298240007367613317292) (lf 10469425180)) (node (lf 127554490237064) (lf 14295916691) (lf 8389615675) (lf 17047249022))) (node (node (lf 13490069641) (lf 1482805) (lf 105784551419033653416149022) (lf 3391803)) (node (lf 711652314142883974) (lf 4362592305) (lf 15638257893) (lf 3539327)) (node (lf 11208532131) (lf 1925339) (lf 8855513644349823500462) (lf 13893009460)) (node (lf 1053937981860438178) (lf 1108007568553951430) (lf 1711436586065559612) (lf 138553766936676))) (node (node (lf 9961593105864873607174) (lf 1405158271735988248) (lf 12986944728738600452128) (lf 3244369)) (node (lf 102815008792731) (lf 1614019) (lf 16040943787) (lf 1105999)) (node (lf 12148056227) (lf 647239) (lf 132507057856721) (lf 14227767350)) (node (lf 3288719403) (lf 794697) (lf 9445881521099734106302) (lf 3288719403)))) (node (node (node (lf 1597587) (lf 62125695672337) (lf 68725718491165) (lf 3293443)) (node (lf 10403094675) (lf 68723839311917) (lf 15369789603) (lf 3424615)) (node (lf 14966595743) (lf 8412634141899923931268) (lf 139104396091597) (lf 109961363914776)) (node (lf 11745419427) (lf 132505178546321) (lf 2056371) (lf 13422362691))) (node (node (lf 581639) (lf 3691421747) (lf 9298167940976811344076) (lf 3195179)) (node (lf 117110136316053) (lf 106115691405487) (lf 1612349146651181126) (lf 3375485)) (node (lf 106113677893785) (lf 1044945627757707400) (lf 69826572574823) (lf 116558702215196)) (node (lf 32438747504683) (lf 5704933445) (lf 17114833147) (lf 123158724870216))) (node (node (lf 24740957921293) (lf 12148162708) (lf 123710025162911) (lf 3522881)) (node (lf 84122774184073) (lf 141300197630113) (lf 132506789388489) (lf 11543830572)) (node (lf 11476983971) (lf 100344827939109294114897932) (lf 62129856946257) (lf 125356405981236)) (node (lf 33538393350181) (lf 1108007568553853078) (lf 1153060609606910172) (lf 33538393350181))) (node (node (lf 1302663) (lf 105015911211163) (lf 141302345474257) (lf 3424597)) (node (lf 981886983952621714) (lf 1613893) (lf 68727060930667) (lf 15033171975)) (node (lf 125906229436579) (lf 1695943) (lf 132507057660081) (lf 15435874358)) (node (lf 7449468967) (lf 6241869851) (lf 9408965512754617893054) (lf 7449468967)))) (node (node (node (lf 9463472261) (lf 12953460911) (lf 139103053766869) (lf 3547567)) (node (lf 1220629) (lf 68723570810909) (lf 1876069) (lf 3375473)) (node (lf 12819095703) (lf 127008023060679) (lf 139104127590573) (lf 117657945423896)) (node (lf 11208532105) (lf 8855446076609906966672) (lf 1126035161941164210) (lf 14228676692))) (node (node (lf 1630343) (lf 3959840803) (lf 9298154428528259072156) (lf 3178801)) (node (lf 117110136283269) (lf 140200686117023) (lf 131407143297191) (lf 3473789)) (node (lf 106113677861009) (lf 12175328519692063703106) (lf 132507192090855) (lf 13087637548)) (node (lf 10994736874783114616866) (lf 121510330671253) (lf 17114816747) (lf 14228774996))) (node (node (lf 95118293082253) (lf 4228309031) (lf 140202699579551) (lf 3227975)) (node (lf 84122707067016) (lf 1153027620231053472) (lf 1080992019110461640) (lf 1105974)) (node (lf 1351717) (lf 14832738501) (lf 1657386792661942320) (lf 139650057355316)) (node (lf 97318390292645) (lf 794711) (lf 140754468831452) (lf 97318390292645))) (node (node (lf 1187857) (lf 1126004372998078618) (lf 1013431976714698912) (lf 3318163)) (node (lf 121506572230805) (lf 55531042086981) (lf 62129722662957) (lf 16107233392)) (node (lf 12148056197) (lf 62127843418185) (lf 9445818464107209818288) (lf 105565599039546)) (node (lf 16040468655) (lf 14832853203) (lf 141304358904033) (lf 16040468655))))) (node (node (node (node (lf 1106053) (lf 16040452263) (lf 1810525) (lf 141304224555201)) (node (lf 14026940553) (lf 33539064504349) (lf 1859683) (lf 3375461)) (node (lf 990879889489084556) (lf 112713432342661) (lf 132507057873069) (lf 94568200896536)) (node (lf 125906229436549) (lf 101553310987325458780586000) (lf 1666398938913718322) (lf 13087801408))) (node (node (lf 11074117765) (lf 16174686381) (lf 123709890928797) (lf 3326223)) (node (lf 117108525670547) (lf 69823350956079) (lf 130307766132933) (lf 3359091)) (node (lf 35736342732817) (lf 4899528773) (lf 8855504637150434525356) (lf 138548666662936)) (node (lf 15637815433) (lf 102157552558725185994768402) (lf 8523849851) (lf 16107724912))) (node (node (lf 13490004101) (lf 12550824099) (lf 69825498701855) (lf 3359031)) (node (lf 87421443301523) (lf 1144019321196232862) (lf 9076870068535266164902) (lf 3408255)) (node (lf 1335331) (lf 1794255) (lf 140203773485287) (lf 13087703092)) (node (lf 129204361715875) (lf 120960574849172) (lf 2072701) (lf 138552827412566))) (node (node (lf 918820095555379332) (lf 532533) (lf 6510338141) (lf 3342667)) (node (lf 32437539397651) (lf 581699) (lf 15906726115) (lf 1597575)) (node (lf 55528894275589) (lf 15906480269) (lf 132507192107185) (lf 13422362678)) (node (lf 1062946280693907596) (lf 6510256153) (lf 1720444884026638398) (lf 1062946280693907596)))) (node (node (node (lf 1204359) (lf 62125695688749) (lf 68725987057741) (lf 3195139)) (node (lf 1204243) (lf 68723570860061) (lf 106993846205060452603936802) (lf 3539301)) (node (lf 10805829787) (lf 125908377247941) (lf 139104396091621) (lf 105563317338136)) (node (lf 56628540203047) (lf 132505178579089) (lf 2023603) (lf 117660629778496))) (node (node (lf 13221798021) (lf 16174817457) (lf 121510330736797) (lf 3211559)) (node (lf 117108525703317) (lf 69823216705567) (lf 1044961022799544484) (lf 3449251)) (node (lf 123705863954585) (lf 1044949476249747652) (lf 1957999) (lf 102265050841116)) (node (lf 127555161342088) (lf 14698602707) (lf 8523833451) (lf 13893173320))) (node (node (lf 13490135177) (lf 4094074917) (lf 123710025195735) (lf 3440955)) (node (lf 963857191810515078) (lf 4362592289) (lf 132506789404873) (lf 10200743943)) (node (lf 11476967587) (lf 1053962173398220994) (lf 9372026984762365821102) (lf 116560312827956)) (node (lf 1053944579064422562) (lf 999917328870719638) (lf 14020088513050138345532) (lf 1053944579064422562))) (node (node (lf 1187975) (lf 94905178124558541550665770) (lf 123710025212113) (lf 3342673)) (node (lf 102814874558611) (lf 1630403) (lf 9224444023324234498218) (lf 1695879)) (node (lf 15369281699) (lf 778319) (lf 132507057856689) (lf 14362001462)) (node (lf 3154468903) (lf 794649) (lf 9445881521099733975230) (lf 3154468903)))) (node (node (node (lf 1597603) (lf 11215908654132681342992) (lf 123709890978005) (lf 3326211)) (node (lf 12013707411) (lf 68723839311901) (lf 15772475619) (lf 3457383)) (node (lf 10671579287) (lf 8412670172895966150788) (lf 139104396091565) (lf 10201194520)) (node (lf 15503515811) (lf 132506252353681) (lf 1859795) (lf 13423370312))) (node (node (lf 1122439) (lf 3959857203) (lf 8265136760400524181660) (lf 3309867)) (node (lf 99516339626117) (lf 106115691405471) (lf 1612349146651181094) (lf 3391869)) (node (lf 123705863938201) (lf 1044949476249747592) (lf 62129856897071) (lf 98967589650476)) (node (lf 32438613270563) (lf 6241820741) (lf 16980599019) (lf 125357748158536))) (node (node (lf 24740957888517) (lf 99517749035156) (lf 140202833862815) (lf 3547567)) (node (lf 88520954912905) (lf 106115624206496) (lf 16175145189) (lf 12080021511)) (node (lf 12013854883) (lf 14027432133) (lf 62129856716849) (lf 126455917625396)) (node (lf 59927477723173) (lf 9076798001593970114710) (lf 140754468946156) (lf 59927477723173))) (node (node (lf 1433759) (lf 138001528610971) (lf 123709890896033) (lf 3539291)) (node (lf 1286173) (lf 55530505183301) (lf 62129722712109) (lf 15033491552)) (node (lf 12148121765) (lf 1827023) (lf 9445818464107210014928) (lf 16107044918)) (node (lf 11879702699) (lf 6107586587) (lf 141304359002353) (lf 11879702699)))) (node (node (node (lf 10000343173) (lf 16174686383) (lf 121510733455517) (lf 3162383)) (node (lf 86321931657363) (lf 68723570745373) (lf 1603340847750594628) (lf 3408241)) (node (lf 14966579351) (lf 7896134315035445444742) (lf 130307497500845) (lf 123155503644696)) (node (lf 11879637129) (lf 5839167571) (lf 17114783975) (lf 14362894422))) (node (node (lf 84122371432581) (lf 3959840787) (lf 9298167940976408625308) (lf 3326257)) (node (lf 6641530511650192507012) (lf 140200551866543) (lf 9076870068535266394310) (lf 3506557)) (node (lf 123705863905425) (lf 1695949) (lf 132507192090799) (lf 12080037940)) (node (lf 96218878664867) (lf 120960574963908) (lf 17114816731) (lf 15033172047))) (node (node (lf 112710479126669) (lf 11437260579116744491030) (lf 8265145767599913156766) (lf 3342663)) (node (lf 87971199107208) (lf 1153027620231053472) (lf 7449960547) (lf 12483354682)) (node (lf 55528357404707) (lf 15906480325) (lf 1657386792527724592) (lf 12482723894)) (node (lf 130303739076749) (lf 712777) (lf 2089087) (lf 130303739076749))) (node (node (lf 5436219409) (lf 1126004372998013082) (lf 1153045214564941984) (lf 3342687)) (node (lf 121506840682645) (lf 55531042021381) (lf 68727060930605) (lf 16912449543)) (node (lf 15369412773) (lf 62128917192781) (lf 9445818464106941382832) (lf 13087752250)) (node (lf 11745452199) (lf 16846135515) (lf 141304358904001) (lf 11745452199))))) (node (node (node (node (lf 1204357) (lf 16040583343) (lf 68725987057755) (lf 141303419248833)) (node (lf 11879587985) (lf 68723570860085) (lf 6913040483) (lf 3391845)) (node (lf 990879889489035404) (lf 125908377215173) (lf 139104127639781) (lf 98966247473176)) (node (lf 8412526040113556504708) (lf 123709085556937) (lf 2056439) (lf 109964048269376))) (node (node (lf 13221601413) (lf 106114751766673) (lf 139103322218701) (lf 3522845)) (node (lf 117110136283283) (lf 69823350956063) (lf 130307497435301) (lf 3391859)) (node (lf 53328528777233) (lf 5436416071) (lf 9298240007368015970476) (lf 139648178307096)) (node (lf 96768164659336) (lf 14430150867) (lf 8389615723) (lf 16912449603))) (node (node (lf 10268844169) (lf 12550824083) (lf 69825364451415) (lf 3178809)) (node (lf 118207768879251) (lf 1581121) (lf 132506789404901) (lf 3441023)) (node (lf 2886000675) (lf 1794243) (lf 140203773485231) (lf 109963242962996)) (node (lf 129205167055019) (lf 6376054807) (lf 1711436586065690716) (lf 126458870415456))) (node (node (lf 918828891648401540) (lf 434201) (lf 6510338129) (lf 3440973)) (node (lf 50029725442067) (lf 680003) (lf 16846266603) (lf 13422362631)) (node (lf 10773132750418740527108) (lf 8707854109071898083468) (lf 141303419363561) (lf 647222)) (node (lf 1062944631225090188) (lf 696393) (lf 140203773386943) (lf 1062944631225090188)))) (node (node (node (lf 1335431) (lf 35737416605713) (lf 68725987057693) (lf 3227907)) (node (lf 3422773267) (lf 68723839311925) (lf 15504023779) (lf 3359079)) (node (lf 10805829783) (lf 125908377182341) (lf 132507057823949) (lf 10201096216)) (node (lf 10846928735012479320070) (lf 132506252353737) (lf 2056419) (lf 123158187999296))) (node (node (lf 1105927) (lf 16174686353) (lf 139103053717661) (lf 3227943)) (node (lf 99516071190661) (lf 69823216672815) (lf 1062975421309026468) (lf 3187075)) (node (lf 123708011454623) (lf 936859236700815496) (lf 62129856929895) (lf 13087506460)) (node (lf 127555161325704) (lf 14430134419) (lf 8523833435) (lf 116561655005256))) (node (node (lf 7379382255801213173892) (lf 11363464594523139899412) (lf 140202833862875) (lf 3522875)) (node (lf 1253401) (lf 11806208975238779502624) (lf 16175145191) (lf 10201653272)) (node (lf 12013838499) (lf 1679437) (lf 9372022478413690945710) (lf 117659824472116)) (node (lf 1417261) (lf 1108007568553951382) (lf 1711436585126035516) (lf 1417261))) (node (node (lf 1302673) (lf 94905178124558541550665754) (lf 123710025212065) (lf 3195219)) (node (lf 120409073885339) (lf 1728707) (lf 1941613) (lf 14228185172)) (node (lf 99517413499043) (lf 909391) (lf 141303419347153) (lf 15033172022)) (node (lf 7449468971) (lf 598041) (lf 9445881521099197104318) (lf 7449468971)))) (node (node (node (lf 873787397950718084) (lf 11879702701) (lf 139103322218715) (lf 3350935)) (node (lf 10403111059) (lf 33538661785629) (lf 15504007331) (lf 3457387)) (node (lf 12819095707) (lf 1630279) (lf 132507057627309) (lf 13892780056)) (node (lf 15503581351) (lf 8855446076609906966728) (lf 1859763) (lf 1597519))) (node (node (lf 1237127) (lf 3959873587) (lf 9298167940976811344028) (lf 3457325)) (node (lf 117108525670533) (lf 140200686117051) (lf 1612345298024710182) (lf 3416479)) (node (lf 106113677893777) (lf 1044949476249731208) (lf 69826572574767) (lf 11543167020)) (node (lf 58826892337187) (lf 12544200348022960848916) (lf 16980599003) (lf 131954818023496))) (node (node (lf 42334217805837) (lf 99517749035156) (lf 140202699612375) (lf 3178821)) (node (lf 720660063086346376) (lf 140750441922736) (lf 15638241481) (lf 12080701492)) (node (lf 15235080355) (lf 14832771277) (lf 1657386792662171728) (lf 131953475846196)) (node (lf 90673421238059478307651620) (lf 5839167561) (lf 140754468946140) (lf 90673421238059478307651620))) (node (node (lf 1695903) (lf 855786745484361882) (lf 141302345474209) (lf 3211615)) (node (lf 85837127663781805736280084) (lf 55531042054213) (lf 68726792478821) (lf 15301927012)) (node (lf 11611185285) (lf 1958095) (lf 9445818464107210014896) (lf 16912449590)) (node (lf 11879702695) (lf 104576584825608357357961242) (lf 141304359002337) (lf 11879702695)))) (node (node (node (lf 11074084997) (lf 132504104607919) (lf 139103053766813) (lf 3211535)) (node (lf 99516071190675) (lf 1564735) (lf 1603340847750594596) (lf 3441009)) (node (lf 14966841503) (lf 8486430125394151096454) (lf 139104127393965) (lf 125354526933016)) (node (lf 15637733513) (lf 6107603027) (lf 17114783959) (lf 15033983072))) (node (node (lf 9731907717) (lf 12550840499) (lf 1826911) (lf 3424565)) (node (lf 7822122132367603810436) (lf 140200551866527) (lf 9076870068535266394278) (lf 3539325)) (node (lf 123708011454617) (lf 1679555) (lf 140203907735783) (lf 102266661453876)) (node (lf 102816082665643) (lf 120960574963860) (lf 17114816699) (lf 117661971955796))) (node (node (lf 95118293049477) (lf 450613) (lf 9371954918371161129118) (lf 3195211)) (node (lf 87971199090824) (lf 140750441808032) (lf 7449960491) (lf 12886007872)) (node (lf 55528894275619) (lf 13758931085) (lf 132507192107241) (lf 12885426230)) (node (lf 792728653582860428) (lf 712729) (lf 1720444884832075870) (lf 792728653582860428))) (node (node (lf 9731940489) (lf 1126002723126591642) (lf 9445746397716005126304) (lf 3490145)) (node (lf 121506572181645) (lf 97926090784102505085681668) (lf 68726792429613) (lf 16912539772)) (node (lf 15369281669) (lf 62127843418129) (lf 9445818463007429755056) (lf 109963645616186)) (node (lf 12819226795) (lf 14832853147) (lf 141304358772929) (lf 12819226795))))) (node (node (node (node (lf 1335429) (lf 8781505959783715651750) (lf 51133398294557) (lf 1157564759124345056)) (node (lf 14027071633) (lf 33539064438813) (lf 7181475939) (lf 3424613)) (node (lf 6375596059) (lf 117111478853765) (lf 130307900350637) (lf 10200989720)) (node (lf 1368103) (lf 132505178579145) (lf 2023651) (lf 13893107776))) (node (node (lf 11074183301) (lf 132504104607917) (lf 139103322218653) (lf 3309861)) (node (lf 86321931657349) (lf 69823216705591) (lf 1062977070778040516) (lf 3424627)) (node (lf 106113677910173) (lf 5436416069) (lf 9298226494919463764140) (lf 98966515908636)) (node (lf 127555161342116) (lf 14698586323) (lf 8389615707) (lf 16913031292))) (node (node (lf 110511187435657) (lf 837768498751226002) (lf 69825364451359) (lf 3359035)) (node (lf 118208171548823) (lf 4362592317) (lf 128108608659657) (lf 3473791)) (node (lf 3422904355) (lf 1925315) (lf 9372026984762366017742) (lf 12080242740)) (node (lf 129205167022243) (lf 122609976533143) (lf 1711436586065690684) (lf 139653010145376))) (node (node (lf 918828892453707908) (lf 532505) (lf 6510338081) (lf 3178833)) (node (lf 50031738724379) (lf 811075) (lf 15906726059) (lf 13422878792)) (node (lf 11611185315) (lf 663631) (lf 141303419347177) (lf 1695798)) (node (lf 1062946280693858444) (lf 696345) (lf 9445881521099734106334) (lf 1062946280693858444)))) (node (node (node (lf 1335443) (lf 62126769446957) (lf 68725718556701) (lf 3252619)) (node (lf 10134659219) (lf 35738221912093) (lf 15772459235) (lf 3408231)) (node (lf 12819112095) (lf 7822338331541218279556) (lf 132507057823917) (lf 13087473688)) (node (lf 10847144907794593103878) (lf 123709085524113) (lf 2056403) (lf 138551351017536))) (node (node (lf 319495) (lf 132504104607889) (lf 139103053652125) (lf 3309863)) (node (lf 117108257235077) (lf 69823216672799) (lf 1892455) (lf 3219847)) (node (lf 88521223381137) (lf 8560226109437932765320) (lf 69826572574827) (lf 109961632350236)) (node (lf 1400875) (lf 1744981) (lf 8523833403) (lf 117661166649416))) (node (node (lf 1155085) (lf 12148162724) (lf 140202833862871) (lf 3350935)) (node (lf 88520954929301) (lf 141300197744801) (lf 15638257865) (lf 10470088732)) (node (lf 15235063971) (lf 5436448837) (lf 1974385) (lf 123157382692916)) (node (lf 26941055131685) (lf 1108003719927611542) (lf 139105067180253) (lf 26941055131685))) (node (node (lf 1433745) (lf 94905178115550791936065562) (lf 141302345490593) (lf 3342675)) (node (lf 981871590655615122) (lf 1859779) (lf 62129722712165) (lf 14362402902)) (node (lf 125905692565667) (lf 1712335) (lf 141303419347121) (lf 15301640246)) (node (lf 4228243495) (lf 6241869907) (lf 9445881518900173848766) (lf 4228243495)))) (node (node (node (lf 4630814725) (lf 106114751783085) (lf 123709890977949) (lf 3449251)) (node (lf 7748434236364146507923) (lf 68723570810925) (lf 15772442787) (lf 3309935)) (node (lf 14966579355) (lf 98530627489893313900199942) (lf 139104127590605) (lf 116558433779736)) (node (lf 1035923583015338118) (lf 8855378520966094717072) (lf 1728691) (lf 1695939))) (node (node (lf 1368199) (lf 3691405331) (lf 9298167940976811278492) (lf 3522861)) (node (lf 117110136348821) (lf 140200686117039) (lf 1612349146650951718) (lf 3441021)) (node (lf 123708011454621) (lf 745549) (lf 110620845065368920025317422) (lf 102266124582956)) (node (lf 58827831877675) (lf 117112149942421) (lf 16980598971) (lf 138551887888456))) (node (node (lf 86321394720901) (lf 12148048020) (lf 140202699612319) (lf 3227973)) (node (lf 87971199107220) (lf 140750441922720) (lf 16175145161) (lf 442375)) (node (lf 8338730055520019054755) (lf 15906513101) (lf 1657386792662171696) (lf 138550545711156)) (node (lf 90673421238059478307602444) (lf 712789) (lf 139105000063196) (lf 90673421238059478307602444))) (node (node (lf 927837191354318982) (lf 1126004372998078634) (lf 1153045214564942032) (lf 3293535)) (node (lf 85837127663781805736230924) (lf 55530236715013) (lf 68727060930661) (lf 15436144742)) (node (lf 15369347237) (lf 1712209) (lf 8892402629997261095088) (lf 17046683702)) (node (lf 12819243183) (lf 14967087323) (lf 141304359002305) (lf 12819243183)))) (node (node (node (lf 13221568645) (lf 12953460909) (lf 123709890928845) (lf 3244303)) (node (lf 117108257235091) (lf 69823350956091) (lf 1603336999258325028) (lf 3457393)) (node (lf 35736342749213) (lf 8486466157489704943750) (lf 9298240007368016167116) (lf 126454038577176)) (node (lf 11879620745) (lf 5704933395) (lf 16577781975) (lf 15302418532))) (node (node (lf 10268778629) (lf 12148170915) (lf 69825498701915) (lf 3473717)) (node (lf 7822230220957683957892) (lf 864796144299262110) (lf 8781695141208057757862) (lf 3359103)) (node (lf 123708011454609) (lf 1794253) (lf 132507192058031) (lf 105565196386356)) (node (lf 102815948431523) (lf 117112082825364) (lf 16846250171) (lf 123159530176596))) (node (node (lf 112711552966797) (lf 532535) (lf 9371950412022486253726) (lf 3244363)) (node (lf 1269787) (lf 1597507) (lf 109412288176133265261609002) (lf 1597447)) (node (lf 55528894341157) (lf 15906611405) (lf 141303419363565) (lf 548918)) (node (lf 1062946280693907620) (lf 6510256201) (lf 1720444884832075838) (lf 1062946280693907620))) (node (node (lf 10805715081) (lf 68723839311931) (lf 1153045214564843680) (lf 3514795)) (node (lf 720662262378037388) (lf 117111747322053) (lf 132507057873125) (lf 17046757502)) (node (lf 99517413499013) (lf 62127843385361) (lf 811091) (lf 116560715481146)) (node (lf 16040452267) (lf 14967070875) (lf 141304224686305) (lf 16040452267))))))
set_option maxRecDepth 524288 in
private def p2483200 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ad434d86b10d821afc431825d009604f427d87770b4623842ef88f90aad238629585310ee2167c267831911c20d64198493985d20bac195492b84522122431c92b10c617f4427493384520b72431c26510da24ac427813d126608a4432886311360b5a49bc34b126b09743b04933827a0b722f7c045011117b62f785850bd91f861a087e0926308ac16e492f86ea0dbc2bd492d856a0b6a495c3e110b110ee19e8345086110d621d833f086924a611582da924f0bc419a492589d20722491c167037e0772490c1bf02ad247e1168049035524761198285049904be02c812f0209182635686090001195e35486569237012c0d5491982b2095a069c21f05a901fe03f801b01a6013248bc5a9122b10342e446638cc60ce2489c23d04a924462c483ba90e30a14438490f8b2e0952486c2530b2e0efa485c04b0262037444c80a701360052484c6890939241e025833091c30c6447084bb09260d2a482c5c7120720742ad4217844a085c03b4639842618e4034486b89361a26435868891e713dc2e3461d8c3a01a23acc8f30eb1240624284b08c7f18fc1264667816e094208bc11701e1186e03486670d5a186a04bc0c5012d23d60bd824e8cbf197c19c47cd8b6223d437f87a90b221f3447fc72504c21dda47ec591049d23c604a88f091eb16c447a875891f7132425448f9853a082416948f7845615f247ac5b111e709743bb41cb830e12d20a8c1fb02a2072a478c11301e123be18484aa91bb123426488dc8f5704ac3d5489f8b520a9c44f85c6914b13240d343b7876e0c3a451c8a30ba60d6445248e78832239a476c09107fa03ba475c13904520b6a0c0c18102de0052474c30b0775239e1d383c0898f123418284c7095523960be830d0955238e280857291c3112c1d583c8900b201432348df874e0eea46ec16b0951236e10d807691b313fc46bc48f094d235605783be91a70104183833091a308bc10e8076919f02140fc8076919b121424e48cb8702156a464c5a30b8d228e2ec85d50a02144445148c78b5e09aa338c6ab0ce122d610f88b4918b086416988c3840206aa460c5310aa922fe1538706917b17dc33f465d8cba0ce245dc23d049d18963cb862491730aec15e8076916f09743b548b582ce0692459c1bf04f922c6055842d10ff0e941de46258c4a135443f48af84ba1ca2456c60105b921561588854915711042f04891821609e413e810f112121de13188769153085403b4813814209423ecc6cd0e1e204c3ec824e90e704c4099878d90e61e32453c86d0e0922962d988a38b6a0d2a450c38d0901227e2f0889d902e1ac244dc2b7057201da44cc1ab029206b244bc21b0355225611181770359224e09980da912307f403b488f891a129a446c16d04a9146628c84a8911705b412748898a1612a2443c25f0e0d22160b982230359220e1ad83590ba122062d885d090ff0cec1b7837106260cb243ec3190b3e0f3a43dc5a309fa171a43cc3a9077d21de12f873a90eb097c3b4487384be1db2438c5a90b9121be2c2827890db097438347f983f61fe231ac1d70c6a171a435c6a10d7121a616e810f05a9219e18284aa90cb097436c486384ba1d9a430c01510bf0ba4175833090bb09743ad485b86761e5c1b7837106260cba42cc25d0ed9215e0a884cf032d2156159807690a7097439a48518e7e213e12e875c83ef07dc08780768ea31d4412e876e909b1d2c425c25d0ed118961b783710665186630c86248c6b1ae435086349093086403b48478d361a1635a8684830b06b40d58149030921160b4824e90870e9c1de484186660cc41a983129067164c2488833077d20fe2878227071a18142be483d84820274128483b843e05cc0d248398a32174a41bc09f01b118c635786308f331e6400a4835871a0cca419c09f00291dee1d480968d0f1aac34346db8ef61b6c00a483182f6095a417c13d01b51ece3d984d30f6920b605880d8905713540bd81a8905308ac2bd4827822e03ba412c0b10b160942411c2a70bc12086299852d103f01a419c861d0d5e197233fc5b10ba519f633f867c903b1fd434d481b902e1a6240cc241014a0942348c6ab0d21205e36086be902b123426484bc9027090411f80149023044c04a80c8901f10f42ee480d885a175a405c4ed0ba520261ee87ae8c8318643204807874a0f22351c5830b921a8c402c6c10d611fee04f83a907791f3e3738793016202b404e8015092212ac254835b061d1eae09d80768a831f3c37387ab0a821d8c130825f0e221e1411587fb057201dc401c13905b9200635185828ff71fec16d47ff816e09523fec0b104ad185603486150c451fee094813900ed1fe60a881968fef185c35b47f58d6a1aca3f9c25d0e891fc6360868c8c871b0432147ef81ee03d402980e301c2183e00080690c161abc30e460d8002183c306463f8c7e1fb635086888ca3186432847eb8e8a1fa612e87628fcf1d8c12f87848fcb01b403782be8fc7000419c860d0d52197a3e7c5e70ec61b9c3c9825d04c21d143e787108fc30d2421c463d84be1d8a30bc6170c791f7e2d485c68c73186c35686388fbb05cc12747db84e2078a3ecc16902f200523ebc3470029062e0c5853309651f561ec83eb0e311f4e18283ba8fa31dac1ec876c8f9f162c3e6c24f04a20274056816900291f2e36c825f0db9) (ReplayFast.packedGroup 6 0x1be400a46a78de61ab2352c6fd0d551a8636686a88d3f1b6435346958dba1a92349c6d50d411a0637687988cf31bbc34f46778dee1a52339c6cf0d2519be37a86808cdb1bfc33c464f8da219da1dbc6e70ce50dc601483b686971bac1a543698dd219b2016c02d0c9d0bae01c82ea85bf1b8416f4037806e1fe218fc371063d0c6e1b8831a863b0dc418e43178dd619ba171c36905c60c5a1a5c6e30695004e009834a801300241a5401180220d2a00ac7a300291ab63ce80148d571e9c00a46a98e1e0052353c76100291a963c180148d431d0c00a469f8f36005234ac7a100291a4e39680148d031e7c00a46798f52005233bc739002919ce3c980148cdf1e5c00a466d8f2a0052327c6df00290d161a2801485d70bac00a42df85be0052176c2ed00290cf619e801485d30ba400a42ef85de0052309c64f0c2518ee327863a867319e419c40698cf201a2000c6790001197633c86768c5b1aa431646598d52196230fc6af0c3d194e357865c825f1abc09746298d5a18a231bc6530c6d160e35585828c431ad431046498d6a192226fc6a109bd1996350869e8cc31a8434945838d4e160a310c6a50b05137e34a84de89171a0424543f58ce60fd2172c66f05c9187e33682e486a319941a843398cc20ce2034c62100d1184630f80688003184400046138c2600023f7c2870fdd0f4601a884886870f441a147bb925e1eea415c2e9114501d603a889090230bbc41947e190be21021e8c22707a11b0626b891e876f0ba41db4549847e22321d1c04b10550636017818c831f00bc0c742e585ca0e8a245c2e7091514de1b6853688930dac22442fd85c20bf218bc031062d0e0e1b3838286eb0dd44674397847e222a187c2e9061d0136019804c86df0dbc1cb439986de0e621cac36f0729032e01a80ca819300d4064445d86ea15220cbc037032d0dce1b9845c86230ba4188454786ea151a2a5c3750a95117e1b9845e88b70dcc22d431f85d60c7a18dc2eb063515361ba854c863b0bac18e46bf83fe249203fc03300fd1a3607c88ec887700d44084091909e01ac04886bf10c60f5c1f083e504ba0ebc12487290eb61d8c3b6876b081e21c4025843b0fc21ac441780dd0ee61ddc36080c50d1a02fc01381ad034a135426781870ede1dc442bc531102b121425947e18bfa113c23d46bf8122213c035825d05a60a7415882b3056a1d9c39480770eee0a6420785a30b921ac436086bf10da10f41f283e10ec620543b6464d8b3e0c6425d460b8632241a21dc60511410f462fd892c8123024443141f7832a081a097c60b00010246427806b04ba1d9c2e1812f05a60b7412e876107c21db42fe86050122016402e83e507ae1d8c3b5804b11260464062807707a20052097c2d304ba21543b08059025e10ec3f0809b014e07da323c045116906060e081de81e3194c326409182060414323811501220b0c07881fd067e0d241a281dd0302147a323c10303c604540fe82c2868f1b0432341f78bde248c0bb82dd0ada0d5c00a83470a3d021604281f690031b04400443b80b204bc0f1809b014e10ea429c5bf04ed20561c784788fc3040c13881dc8f6310f41e446b387ae0f9c38c443b837e005221ac5bf09c2139c21a85e886870d0c4964155844e0b720a9c15502a6166221ac58b04ed01ae035862288630f943b143438b7a0ad410e85fb11a203a413a82790b16090c49285e8866f0f941f087b083f7167c40a406b866e213c03581fb10c509ee037806d058507ee42985c3075e09ec359824904ba24ec3b0821f00960374417808f06861f8405f800702ea00840d681a509aa133c0cb81fb03c20d7c28f43438096087c07e80a705a600541a183d1840222d21e5c3cb0b120f4219dc5a30b9101ae431833710a6213c10f8337109e09ec2e183af00d61acc169406b843e01ac43285c3075e1acc19d889b0c0e0b72035c5c3075e10d4359843b00d601bc112804700b202241aa843107fa03fc04d80a7002a0d0e0b38899116a215c0ee427b8686218a13ac27b0b2209d23e3c3e107ce1c6a1a1c04b075e1f1c42d433b86760d0c218485b8b861acc21d84350456135c0d581ad113200dc46282d310a6135c44a817510b6005404d80d50232025403b805901fd1f1e3e3885290db168c2f047bb92721eea3e3c7c70096218e12e883f84ca1c1a3e3c605044e135c41f87c702ea06b23e3c38d09ae15f41af83af0f8d0c4e17483128f8f24e41898334887303cc21c46f1818a0f3219bc265066e213c37886228f8b0a7416946f18de221b23ddc57b0afa0d7c270834a8de3170c1d786b307c21eec26b86f08f7710d421d86f309ae08ac48546f18c0a0e3423f837307ee08ac2bd857d06be138449b46b3826204f421a4337866e19ae12e8772866f0cdc311c3e50fd10cde1eb84030b860ebc3118863066e133c45b859f063224d4218862587f20fdc1e4433786420a5c27d85cd0d661ad434d86b10d821afc1eb83e109f61bc43dd87c70f8a168c19b462384ca21b4312884e866f14c42ee85df0aaa155c084807b041601a4311864f0cf619ac2248337070524d61ac83550655203e295880e8c4b18941eb88b691c3012c06e484985ae0b7408c88488c4b0ebc09e8625126a2382312c5c306760d0c21c804b0c4a029c06e493b806a00cc41748e188060a5c27d85cd0d66)) (q (ReplayFast.packedGroup 6 0x57c07e46178b7e1ab207dc2c501f626ca03ac0750eed106e27f84a881f703ec45641e781f6079c456877483cf1cec16281e707c601ac3b443e38856106c3cb41e78e76026407c802702b2100c0f3875b123a185c35b887083cf16fc13e814d048a1a7a0f1c35f130903f62d481e2813703f404d41e3923a1fdc2e540fd86be140c3cb84170eda106c3b485130eea03f439d80a907c61c1a07ec2c500d5026e4da822701fa078c0f3814b0d3e026c050898d0e0d26d611380fd058a02cc05a80270e761da40f38513136701ac3ba49b182f2095a02bc13500ae04124c2c41d12f714043cb4959847e0942378c3ad0de12486121849502ce248230dc04501a90d9e01783668a5305ec4bd45218a420d04294436786ce186a407c59f101d0e061b38380928b0b844c2491786da2512304c2e10c111bb612186ec90b713244ac47f98516245a0c0c5070301025e1d6809680e301b40384761816e216a36dc0a90ff1198e3008760863f08f436d403980720c7a18ec039063906060b781808a5b0e741cf86130cb6198c171852c935f023c06d49ad815a05e412949ab92aa032a4d4c305077d269e28485d2934b045434649a380da011406580da878f0d4c1b7432d878e0cb24d0c2b104fa052c0e4499f8b0e12a24afc22912bd26763fa85c4933713e4105855691af0c1426a88d6933302d40518692918b132446249978a0a174a3e4c4fb0f91265634886c50f25211e27c8991108e230218dc03906350206040804d0351264e2cb83c89323057c4c7c4f91199263613282610e75262e003801b128600a40d684ab03ea12340cb4989913a1e4a4c3c495032612f24c2c2f305ee1f8a4a8c2dd05aa0adc4a8463f89f2057c31f88cc849b0a5c0af824c921f0ea4487898382d205e41764981877e0ef41788403093625fe34485cc92fb0efc1de8359062125ee12b8845049e165412084ab00521a7a3f6c4f70fda259200ec1a7003a06aa4bcc4fb1191203e18c864d101e0f224bbc17d035925d60b481790cd9211611f884492e713dc39b49718e521bfc127825102d220824b7c29110f525b61ad831292d70a9c3c94969877a0eec05282e892cf139c0e4496589ee233240ac5310d621fc440a4963846a0a9c12d4961809606b24afc0490359257635c86650d62205c29888c108ca17724adc01f062502060d38081035124562d1891492b312340be816b05d613024abc1fd0402055a484c28704d9091e009801100120d2c12387a88b4b140c0c044f58b4a13d42e34853890e214a32ac90910f51826304865505f9255606e810d01b1254609a895092a708ac0d34951824e01da4a7c2610e11253603f82529297046c06446db847e090436d47878f0e177a4a4c6c30d0a126a449c4f71125251e09880ab01ad240e48185cc89e313c42d285c6928b14d4297881e9287006c01381a8928313dc48249018a62240249fc0b1121924f619682f1093524ee1e783c90236023c064493986b20c4a2d6c5ab0b5924de1d283ba8e8714c43c185e30b561d0a2d6c5ad103d24be0548250925b10641de49258b5a177248fc30711a9244e10485588ae715f42b981f90a99242e27c8556920f16d420c85d491db16d42ea48db847e23d2415c50b0ba620ac2c684a6919f05e40b486da9143094c4868241047e2282462c48d0981228e2cb83bc9113134c44448a1861a0ba244ac75b0b521dd213fc5830d6d05b613f816c845b08b446d48938f2a126a448c1731175223608680c891170e3419a486f877a21960148310903b02c44894813860a12ac2c983be9013163c1e4473791920a3640e855682db0a3414882930e7a1cdc395880902fe05b436d8813048209423f6c7ed0d72171a220c4410bb9217e2e3881d0aa9208639480b30d3d1cbe39780b3076d0e062ad855707020dec410485b8166028434048538cbe12243064809849e095c120823f1011212613f82850e7d210615385de90670fb43d6482f8a5e177a40dc2410d3d14b629684b08f731244256461b8aae156c0f8861b07051aa63dc86a88def16d42d9871500121bda30ec5b30b6a1cb2157c7330a3a142439642ad855e0ab430e48138142202605986da8def1c542d985b50ded1fe605080b30d410d9e1b3836d0ab11ea617682ef0b31136e26d85dc8f4f0a743c147a38b5e0aa429a85de8f4305fc12b479f8a621772277c4ef090e12723c3c81b0aad1aa600486a884df038c137470f8f0e1c3a3cec2a3054a18423cdc5170a0a1cb63a4872c8f33138422e47978ece004c00480110d3d1e5642385568f2716bc3c1c5310bbd1d8628985d88e8710fc221881e8e731d242ec85d50a0214442da872d8026004400486928e1f004c00880090d291bfe12088128dfb000431981b88df30c6425d859307911bde00980110d411aa600986a88c1f06c43074113895612a41ad830e812b044c04a80ca8deb163c1de46f3808a01da377c21f05a51bb60df885300251bae35083dd0cf11ba63b686e787d61c1a371c76307da1c1a370c6e110121c42370c3db07da1c6236fc3eb07d21c4236ec3cb079a167c18e46d1891e1662367c24504860d1204bc09f012d1ad61af835b078100f601e80888d5f162c43746ad848609f2355c58f077d130e2cb83c0897f12fc2c384c28d530044340434385d20f0203ac5fb068501c60388074802b) (ReplayFast.packedGroup 6 0x21dc12f87d093a314a44da49c78016271a45cc25302f622e23e8c7d1074a2744025882d123e031405a89b493a30fa43b1486f90de24da4e7c3e10f131e243b449cd84be1daa4e5c25f0ee91e2612f87888d2b211441e86811242146a2f1c73f06db211441e81650d290dae1b6836b0bc502162988084938705f44e149c982ea059c34f49c7813a0eb406280d900961b724e2c7dd02e6146c05a49ad847a211412889ad013a1a7a02dc05b0e5110760b4841c938705ac34f49c1936e095a48bc277138209f22d6c9170b5a177a4e0c11501dd26fe1288277049e0274056814b0d3d1e8605687a0937b031c1e549bb8fc200ac19849938b16264a410c419104126e60128310853f0a8414f875a936f25f401583be8a53012c01f80330162094c0b4817b0a5225f24dac0b101b2094c4d6803502d2260c17483be9367012c4d0c30509aa0cc24c2c03301b12546055895092e319844804957860a13441954951885a1bd42eb494b82ce069410a822100ed24be0b481790d4d24ae0b481790d2924860b481790d010d0e1768342923b144439648f1813a02b434a48d58b6e174a468c0eb01fd22e6129817912f922ce05280b90f5122b6131875c90e30024009887091570c3446a48a9827204a403b48a1877e226e00f897c8a3305dc28c4889860212aa438c0110d41219606b80dd018e011403b403b80760372146c28d0b8d20ce1f3883290b71414256485592760efa410c429104120fe1d685989057002400880130cf12086008800900261a9a40dc30d06161f6e1a587bf8022004c17447b1892216623d5c013076d1cc63df84270e611e562468177095507964a583c880fb079403e476783ca24aa113c1e5044d03f60f280fc848f0794123474983ca20aa116c1e5045900260f2800880230794008421783ca085a009c1e500251c560f288b88ddb079444d43d183ca0f42374c1e511a11b3e0f287aa8cc7079442a407783ca01da324c85b1149189e00f83108c2f0eec01483bc8b4b0eec1de888310c9137e18283c2862f14bc26f41e58ece079412e8749108a20f418b816582f2146a048c21f01210006000862702c9159627d85c68a77268413c452987520bb228dc0ad04ad14560bd888887c708f4497427b82e6095a139c0b11141079638a82610ecd076e269817b12a5021627c8795132101d603a88cc80fb01f400681bf03b609ec491808502ce09cc0f280e907c509ee0df81db04f609d203ec1db037e0034003807d002609ec30b446380d61e221f1c35f02050cde3f8881712021e7c18a87b085831d5c12e877483b70034003807d00be076c37642858326248213dc0e904e700344918221115109c63a9825d0ee103f628380fc83b706fc006800700fa090c02f80590026215445c84970c2e16fc08a82c112ae08140ed84ea844f1474284801281fb146c00940fb8eaa1e0c3a940f989ee128206fc5d306be175204dc41908521e5a03ec0ed0b821b3c45940758a621e5202dc97101e61bfc02d81790169016e12b824f047e208200cc0190262218c39d80fb04ae05a40bc86ff0d3d015e2bd83570ae9006600c822705a6015c00c822701361b643b3885500b2040c3ed80ed0a2a140c3cb40578136016c08080df00321d6c331877500ae1cec1428233112a089c36c876707c60b7416987770c0a0a743b6826d068e192435886c300ea118c2f0405b81360064331877500ae1cec11382c50db2024407e4057813600640aa860500ae02a43744057820a017429d40198db21d9c2d285db0032026c07c810500fa016c0808057045e0b74169827b01da03ac13882730f2e1a7c24b88990ace159427540f9803208bc07982dd0c0a03e43b6873b10c614a405380ab008a06143b484d7066d1bce0e3861680331b643b380190eb6215437940198ece1b641f187770032026439a80f304560b7430086050eea1db414485290ede21ec35e8641103603e439d481b84660932294c4d30a521cec43180ab0fef0f843b4401981361b643b3810100320cfc40d88f10fee1b643b388d105ba181406b86e89037215407488d105a5006604d810500ca206c3b386d900ee234404d81050032008c16982010349206e04d81010fef0454379c22b05a51ab628085d88b4b1ddc1f1c5fb12a20f8c09388d08a77094405ac23f1035026e05a873b013614ec11f824113621a7a29dc09b016a094439d442f847a09420e2c2b1038a09da20ec1790d3d0f8e16e82d7045e226a03ac6d90ece21c419d80750eb502d620e893107c602d4162806b0ed2107404d86d90ece218c11582d3128e037408c86f287c702d4162806b0ed20f8c21585fb0eee168c302876d083a026c201806f043a10bc2e486b1068e205c43182d3053a0ac4455875b0ed608cc136894701ba037c062803f01fe1a7c03281670b4910be29d806f0db21d9c14282970eb61cd42df8855038a09dc281859509d51076098883e83cf09244c641e3838a09d205ac0b50ee9026e04d873b058a02d43ba806b01fb1da40558862816b180420e842f03c602d42e9409b813602cc050869f047e052c12740f98166028407c869e8137026c07dc0b301421a7c07980f9847e25c205ac5b30f2d026e115873b01361cd407c80990806079c07d8769085a02d405183b907c61dd434f84970c2e1d6c07e876f09fe12b207ec29709fa))) (q (q (ReplayFast.packedGroup 6 0x12bc22e4197895e065a25fc4bf04e112f625e82708983130413844bb897609c229ec4af0a8d136629e82708927124c138448d891a09c201cc4af00711316257854c863b12bc26c4183895e0c7201ac4c504e100ce28085d2801b08ac269857c80170bc4188849b099e121413840038db200cc0068003006a002c12e82610f961b5436680db030604f434083e10d4d060e0588182809f099c027482791720b5c11486628d7f16f42f485eb11021afc13b8275048a209a440c00f0486209c13c453b8b5214ea411c2050a991dc614b89788e570ee406e471f8262238233bc2dd05ae0894331422f85ae0b74117866284e319dc138468d807e25da2f9c5f3110110162d384050b8915962d788228a770a242b242b3847a10bc45d82b30d1a1cac29d46778ee2098438f883d108a059433b41f3847a23d20ecc0b904ad07260ec81f30391201613688050b8d25d6055810492df13dc24d48fb847e05a43ff43ff8096133c0d44317891a23ea189c5af036e0c5a08bc3ff022d0096012835d06250eb61d680c5079d252e206866891730b7416a81390cc5183e2d7826d118e0384071860e911b25f41df800512951efe12080a51171005e00b89d8819f033c047888c85ff0c1c17f87be8f531ea426a89b311ca05ac1754883931a229a420c8830cae1c2a1a5c34b0026002400882e905da0eea275c5af108107f60fe84ea92db16a4400474989a21d2241ac5bf106925a613f85ca9297007c429466989f60a6c2e6465784c21d72155c6570cd1041e155826d020e1782154c5cd0816197a0e3c1c704ed07b6154826b03da177a447c88f10a1252619f83490a45242e2db85d4919f0cfc1a48526911f0294495407589f201d2441c267110d214e4d580d8830700d44c24171830605c417646898d1212821bfc17b09a606b21bcc37906fe0daa286c50d0af9141e28389748f93206c429420d841e08343e48556846308c4119875a90eb043c15f432f80920cba274c8830a2e223a0ffc4e903fe117231ac34b002218d2413c3ff104d06ce11c81b3118d1cae2df88ce809f013c43a460b89ae242a1f1c83d108a1cac1f180a90c151cae39589eb11751d4e3a983190e99175e2eb85d89217012c44247db8c2e0eec17f87da91a3168c47948cf89ce09f237cc58f0b6616d437c46d18b7e1b42445c15f0ca9214e28684a6906b170440d461f8892187c33a4821830e215a409c3a912f91f1e40c80b90d491eae30b89688ccf08f4333476184ae093c11f87608cab13f432a441b891e106a3d4c30509aa219c4eb88128f3b135c11688988f2b00ac17446f990360eea367c51112f500ee057803a8baf144437b4227844e175a351c04b007e25f233dc0b9014a1a82018c031005e12d231ac00900261ea2305c8cf04ad0c7e056831e8a5b26b439d42e189920b821cdc39b0a5916b6267860a86af0d541ab85d886d70dac2d642e785ce214a30dc17d1315184e006894a8ae71234309451989921e5226dc1390c350e7e23087c6873b1084410434186ba26e2170c48d0a310b2e056809d0d490b263c1848512910b1e00880090f550a9628e8796828b05140c742a185c20b9c24d41cb84ce013a07ac8830625013e027888710ee097c16287cb13be0f9431e84cf0096072c0bd848d074612ac0ca83090d9e03d406e41cb87ca18f41d781cb053f0f5c4e641cb8096133c18c87e11376146a0bcc59f0df1013e0278887039605e443b41cb84be1dc20bcc2c50f96277c14f82c702f205ec1f2863d00960a9401c81ca82f30a7c16382c50f96277c2ed83af07ca0a8431e817913950b1e12f877282f3012c26b838d039617fc4458039054a05e44b68313068215ca152c4d700960a940d442a187ca18f44ef829f04be0a82152c1ad03ea08b436782a3818e036a150c04b0ee61dbc26b8485110a222c39a82f112de13f4435429f87ca18f4025829f074605ec26a81ad03ea236c0cb429f84be14c43b789ad0eb61e4c3638665041a271439a428f808a0372106c20f121507560ac864f131e278a091c28f0246083416641cb89ae20d20dac3150395013e02782a1028f098c39d41338a6225ca07ac6d9032a064c36789af0d3d039627d808d8a621cda027c2a1053a013c14f87070eea08f42db89be809f27a416382c90542277c2d189e7053e1b5c3b2875f011a05640bd841d0ede022c04e887b09fa1af431a8637009e0754072872902662342072c5a3054a0a8c207805300aa01443ce860d091206d40a3881f073a1a8a046c29f047a0b1c165825305421d7c3b286d70b460a9415189df08c2026405480ad013a1ca434f840f0286172435886bd102e186407b80f507ae014c02a80510f3a1854306867b073e0394046881f0892136c35149ed90f613f434488cc93d705e433949e985420a7c44887348c9f05cc0b481790c9d279e150870682db22ec0b649df858a277a4f2c2670e0d278e0bc816900292786120864e93bf099c3c688868db7211436d49dd82d205e435049db873e20024ecc65705f925c64b886c692eb123c25447c787d61f1c38b466d908a20f44ba851b0cd9275e057881093ab090404e825290b720f435347d1891e216a3c6c78d0fa20db43e8885093a7097439f492d874e24b2309c4c909550b9630982e4939f21144dac1790d4914a60588529136a0ea445c47d1939e) (ReplayFast.packedGroup 6 0x72621285d08217058417b849e80e308f416a82d70ece01c408585bf04ea22ec42281c88ddb0ae43768767027e0b72490c7610dfe24823f1c0e301ce1f8a4ddc2d505ae04b43b349b9889e0f224d9c76904c2147e34a8716867f0cfc1a4851e935f098438b49ad8e2e26ae13087688d0320f4340498f825a04fc03b498b871a0cca3b2c4d70ec9261e2ce844f0bd52616116857a92cf10542128976913702c44db80dd11362432462c605027e04b446243a7874e104c3e9474f8a9a1d3a48bc0ef122e01cc4b3460f8a8e0e9430745098b6217dc2ea89a7013507060e0850903bd25e602d873a854b142415245cf883e104c3cb436990fe1fec429430192f20da4180817b10a10da63e685cf009d0aa61b482a8895f0da425747e386d21f8a173c36905cd0e6e1b4839a8c730da431c494586d225123a1c3690e850ab61b482ac903f0da440f433986d20ce2329c3690ca518561b4861480d30da4034465f86d2197a308c3690c211fbe1b487ee93070f5c3a6497d871212024bcc98312fa0c042da85b3002225e4396497d9306173c426897d07c2169630185a4930705ec180497d860216d44be817b0f3525f618085b50b66145c008897984ba270a180c8fd12f216d42d9872d0b1a1e6c25683010e8a173c1f2874a8eff1dfc1f2877c92f316d42d9897912f709743cb49798b1a145c256825d06021d8c2e7896d87ca1da237cc3e50f09173e2c886f90b9e13544b688f50e8925de3878011002600241a2496d8df225b42e7c5b30b6a206c2c685cf094d02ee07980ba92eb263438246f98df20fa4210496d8b6616d440d858f12da0f042148011002600244ba496d8b1a16cc2da881b0b9e12b44b6816b12ed25b604f84d512d925de2c685b30b6a206c2e784ad004e25d626a83b68b9f173c37c496d84ca1c42497c2610e45243e1c7813f08fd033e067825291df0c6419548e382f62752407c80f04a521be2bd819b097d1d1e09e80d68e270e9443744c782f6131a307c3190791021e23d808708ed169621285d886d31c4c3078747108a20f40b283688a17108423b838d0a1615842d285890bcd1d961c6857c8e271c4c1308764917322e446ec4210ba9231603b86e90a7e15ea445c13d090120162d4880483db16bc0f641078b5e041a048c2c501211f2619f87c88e630a5c445471b826225d227ac4d709e901f609c807c8c0f1084398446188c2181a0a0c461028110de230843688671184219439988c20e621cac46107290dce230837288b7118422d447f88fe1c6a23cc4790e3511f623e871a88f711ec38d447788ee1c6a240c4810e3504ee09d871a827f04fc38d412b82561c6a096c12d0e35112e225871a882f105c38d4415882a1c6a23ac4750e35104e209871a827b04f438d447188e21c6a239c4730e350e4e1c9871a871f0e3c38d438d871a1c6a236c46d0e3511ae235871a88a3114438d446f88de1c6a229c4530e351136226871a889f113c38d438987121c6a20fc41f0e351096212871a870b0e1438d45f98bf21c6a211c4230e35109e213871a8c0b181438d442188421c6a2ffc5ff0e3517d62fa871a8bfb17f438d4137826e1c6a301c6030e3514e629c88e290b7180442d48b98b1e16cc2da839c9167151c18c84c08c1f09743b244f58456246a154c4f505510886182860e842b088410a80769153151c18c893a8707135c4b0434f84c2006217ec169032613344a942ab869e0bf41558382914b064c1ff488189aa23ba43ec23512d90a3e09c828e8107020c06e485b8456219236ac4cf0da9216614b848511151f6e24882ee8edb04a437443ad86320eb23a7c4d90bcd1c6e42c874f108a1f6c38d88590e9e02b442d471b8eda098438d47db90b21d3c1288257048224ba1cec39d0fb509e626686010456140429c8574821b032408c810d05b1074e331827883a3074c0e885568cef02c443f45ef8cee21940948216802b20f400a407d845217ba007c00f037e01f448b4521839a1482413c3a50a8e1662001c003104d19de0018676845f000c1174171800605c217fc00305fd1e5600187948f53000c3d44865800622e2048c00301211e76001879c8f57000c3d548618006243a1a1c0030685208e00188a89023000c432480f800622ca139c00304e51d9e00187668faf000c4c1422d800608b210bc003042d0ba600182e885df000c17747cb800621823c6c0030fad0bb600182ec867b000c19e46dd80061b7238ac0030e291bb600186ec86eb000c1ba46e980061ba2331c0030cc5183e001881080ef000c03b44af850e183a1e7c193097d00663ae872900321dca1a2c00304ce1a84162833d068a1f5c3c6804f08c20d2e1ce834a865f135c1c8832e83cb07941e74317895e208a0ffc4af03fd09c618b827087ff0ffc1384799895e1e62274c4e904e107ee0fd827082f305e413846d9930e09c2170c2e104e115ce2b982708a33146413845ad8b5a09c2324c64904e103ee25780fa850b0a1413846d5901e09c2366c8c504e11936326827083ef07dc13846a791ba09c2263c4c704e1167e45282708b3721f41384195832a09c225cc4b904e1064e0c9827086330c64138453f8a7e09c22a1c54304e114e629c8270892b1254138454d8b3609c22a3c59f04e1133626682708993132413844cf899e09c2265c4cb04e100de257803688bb)) (q (ReplayFast.packedGroup 6 0x1354205814d02961dbc4c882330d0e1d6c35b82b11296081c3ba84350b6e071429e41e385d20efa051c25d07b20fac1f483e109de1c1c131825d03c60a0c45780a30ee9078e12e82630eba092c3b587690eea028c3b1875b074a1ca4025885b123e0a543b9840b0a12087c2f7877702ee1dbc0f1809f13921a7c0d281bf07e6061c0ef885709da0a0434741e381ba0da449680d912aa0b3c411809b018a03bc0f144ef84c609741f482990fee12743ae825d115e1d8c250c0ab0e3d127612e86e6831b196431682e3031a12da222c5ab105d0c3641e88db02e20c341744407907a1a92047c0db011e03721fac13d06d724f420542218b26247c110430393661d2a0b8c0b1121a05c41df40f5860603d21abc4130e1d01562fe805486a3022c1cf88a705cf211440c867b03af277412b408b918a00cc392888900ab1bb44dd4033918a229c443870b117a1c7401987210e0e26ec14e808b0806109421384210d5e1bdc3808717134e174c405840b05661384271870900aa056446f824f07ca162c2cb82410d661c440f288a9062a25c43c94055850e16bc365870d05ce1a0c345868706d6205c31b82f900aa177c0eb855306a10b9e1f28711119a133c32686b28117221c38588c5114e26ec14e8845117a1c7401987210d961c342ea890b0bb223ec2c885a10dee1c2427687dd04a2093c1a6835706b608d4205867b0db6277438b870101160f94388836b09de2334250849d099e0bec2bf848905ce23bc35a87e3080e1c64078844507e90dae14382350d061a2c1a388170c6e242408381ed00a2039c1b5821103ad23ee0ac88c5114e23f42ea48df9232229a462c603111122f646f89970d5d175e1c684cb118900ce2ff80330bae1752019c5ff084a1abc37b803291131c1c12f870a8d7f05ec44446af882a1094438450f899619321cbc397081512be287840a886b22f42db82b50bee12bc35f84351216162c3578419122d232e45d87088e370e3438d4087889e021a45cc7610e7505de26a817712c122c609e83a51135222e1fb847e90730e34445416f82de102a1ccc0130012004417542ef892a0bba198c33306620e62406c30110711ffe0bb840a8aaf13ec2ab476184be1cfa393c38d0bf211da38dc13b08fd1bfe11a82a7118d07a60f481b888cf140448e42ad84120ddc481412f825e0ab21cdc2e909550a9637f8823056e086416a40f788ce03da051c7690156028c4a8892d05490bd624282f505f20e6a28dc51b0e511bfe16b82dd05721d9a21fc43f1249199e33387048d6b0a1c2d7890903661f8a26dc2410f19130e10888ca87e3163c2d985b505fe0f021aec16b07e1040e4d9884c8147028c081871704ca24843a541038d2a213206ac25d0e95028e35a80a310c610b4458871b026202ac080809509b6035401f806506ba130c1e0858f1019028e051842d0206263438288b10c0d1ad6427873f0dfe24ac3b0460787b21d32081c8fb020516fe0ca81a4898710b41ad83c28687057c2504103816e0f0426183a90fae1ffa051c42d01e6180c09b84b10c0e1c9c2c785b30b6a028c009801100120d0c05b887104ca2662051c42d0bb20d5c35a836308fa028c08b8102838f16fc12181c68e6b206432787fc8e67095c12882410c9d1c0e2c684930ba6037c291400390ca27d40014639871e0124199440b8e6a102c3994625832a246a205c73504c21c0c41e864f04ae093c05689da880b189443f43078c0622e2154c30701720efa00bc4f7090a25942e684050936102c00b82a8824b0494090863893c302c4470498b8096262a47dc0b711f6095c37f8794895b18b43084035891a12ac25680350a4910ee21d86dc93b708fc4f0407b8aae01ec2aa473384ba1cca11bc23713b525a6302849e91bf0c042ea48dd8c0a0b5c16a812d0dd1192e302876480f701ec31c44b18c062372257c5f701bd07c625884b503e20632248c9f907850fce26789f687e3124443340538832237a028c05300a208d425743ef87de09b41f883f312d10fbe32583470b061ac41f785ca93fb180c16e498b89aa06b2468c605131e0b6a40ac81511a126264c4853a930f135c4c3423984460e0a000c2390001261e025898a8ef7027c3bd42818d0a233201ec023007908ce11982808c7f04f406e44af836612ba22dc04b01b50f1e1fb845a85030a0431f40838786020c1e3413b827604ac03b471587520bb2043c59d130e179c043847b0e2a081443a49fb82760e3c23f49f987520c1c17649f7892a064c45949eb871a1202393c42301561fec23d81170201146e28d82610e01181e2db86070ba919ce30289288a370974393883d108a19cc4f5851a86ff08ac1bf46678e2e1c24333870093eb086441149178022004c48b49f384ba1cf218fc2571176093c18f8708910305f444049f1891a12a24f7c36d0e1527a6302813d05b5279e05280b90679278e264813f118a04b41c680770a7e065425f81fb063520fe120883e90cf135443349df82f6106a47fc1f5032d19b633688fe927b18140aa455186ee154449e49d989ae0e3419a4897832a225a0d4c17b000e00fc34681a90436065a2e8c4210ba10cc619983530661265e180899693af198c13b474f889a1d3a4e2c415084a1aa24dfc12d08a211fa0d5c899032e06aa3ddc4d704561eea24fc13d05b90bde23d835508fd) (ReplayFast.packedGroup 6 0xfba028c28700a1052e0af814a8017126400545d1899a21ba112c3010ba105be0b78224868713e41a141a989a606a2335c5a30bbd13ce1d487be862713cc189400f8486003a32bc17b1315192e115864a8c77134c4ef4611899a225a2f9c4150be505160f581448bf317e43c7460d89aa1afa2ffc3d70f1517e601980148443088431d444d889a191a2fac5f50c8d17ce30188ec8baf1d9c09482a28b8f17e4323444f874e0c141c684d112ae23641cc87c90b26169213fc27f0b8d09be227864684ab059412a825702d220f4337425582ca0274422866e843b09843b7417f845625a20a8c611103e18340db823b04dd05361de88a304a90416082851a8197087416a853f040212fa036c6050bad011e036838f008e0ccc06d808f0632032a010c14d0b31006e0bf873300360084051c363043e054405145d18ba2145c282834a8877033413086e28803112c21d84008b6309843b145a5883e23a22bec2490afa0f741f682610ed61d8c1d282a910321a7a2bec0cd108a25d22a0c26b04da06e4073866a879f112c23d40338bfe00cc20a88ec862f099c32b40558db20f3c2a3831a8067015432380330bfe0c5c4bb89670a2217621c4c13b102100ce01983178bfe021e28085b30ba500ce04385ff0066174c2ec85a50b22109c2108009002208ac4fe8251027a02f2019c08700aa191c2ff839d071208ac2be8579099a0c5c4f4898d0065021e02a8647010e00cc13086ce810f04f42ff893080ab0154043439d92f61cb2043c087073a10942f9439d8cfe0e74285c6fd0e1d0e7604384150be5021e288867f0b6217fc043839d0a161c9c20a89c50026002400883d70dde167433c439d889e11340098009002220ac17683d7073a1aa2043c5110cfe021c227844d10560f6c16340878cfe16c42ff850b0a820f6c1f289c5010e1ef237ec25f0f2d19fe2ff85010cfd1bde12b825f08391bbe17682eb07ae26e433c46ed84320b4a231c73f08c61e3a36dc25d11591abe29f858b0b2a065426684bc8d4b1a940a3c1470eb91a9612f89d28cdb19b412e874b03961cfa05bc0b70a351a5e1d289a881eb0cac19980f512b51a2e34b865d07ae112233dc74f0c8d19b6027875c8cd70ce4319465f90e6146a32cc045011e268a326c21f05b90426084807a815702ac28d46478cda1d62184c3090b5918ee18287a9013e21e21d6c5470759108e211851a8baf175c4f54137826e146a31bc28b0fbd08be302822f11b908963dc81bf048620d44eb822503bd18b611f87b082e30c14058887902e1185e05882670cf5166e1d2859a82ef087c0bb43ad899e012c1f983ad0f95184e056803f01b9182e2d1852b0a7e177c14e88d08bdf181441c437f80960dfa2d5c1af03bd156e102813a8aa7097400c42818502174c2c884a08a1b0e24286422f8cc604fc117454984020b6a20dc4d308350ee61dc8029127114f605a80ad0e0d149e4f2875c85eb0bec17a425586de149c12a4533816219ea248c4910779149e0bf87148a3b16cc28e440b8e2a0efa1adc35b06be0eea0aec15d081505de0bb840a839b07344a44525839a1c0a01ac1cd006908e611c840a8a471e84205400f801e102a10ac2150815146628c840a850b0a1420542b3839a0aca28ec9a70815144e0e688ce844f089c20545078a0e102a284c60b08150b86170840a8a07272420544ef8c26102a07ec0fd081506060c0840a81a7034c20544a18fba102a0aac15508151276448840a892f1bbc2054217842e102a232c923081510fe323840a886b22d4205436f8a92102a1b4c88508150d8e41d840a830b07340c2405980b2102a0ddc1bb0815019e0e6806686ab073429242cf839a149a152c1cd0a45017602e840a837f06fc205421f843e102a030c1cd00c101960e6806483c30784205405f80be102a14ac51d0815077e0ef840a8507140c20542818a26102a0bac1750815059e0b3840a82ff05fc20542238446102a0b9c17308150896112840a84f7219403882290cc5092e1b7847e8467218444d40158ee60984390866b002a1d52109c20508b900560b28014840f1d9c3e240918122102a00ac8450029077623f847b06aa0dba0e2c0c501ad070e406840a8383265442b41bd892e06440e1815680e701cc0948810831b06f42054163874a24dc3fd861705d1057604e827a829705740b186fc81b306940d3804b0639028e0ee840a80f3151c1d683190096133c1f98078802f0f641f483e104ba12743b587690ec6012c00b83190a8e133c1f983ad00f3234c3e5401787c20fa41ec849d04ba1d8c3b4876b074a247c1f083e907b2127412e82630eba1dac3b4876309421ca402580a301b2031c06287670d3e1e7444c877309aa1dbc0a58777002e264434386b712961dd42fb82a4802f1d743b1804b0ece226426a876f0f3a1dcc3af87690816184c0c38191104601dc470807901561ca42848775081a13dc4bf84f7090a005c35886b90fe2199425984b50a660c5417185510cb6156c31d821282971d8c3b3869f113213543b7879d0ee6050c3af876b0296102c4e48613030e00dc40a88570eea1a3c0e0868503ba077c04d836309da002c49b414b8a62264442380850d060dec232820b0fe2205c2ee818d087e16ac32f40d98096251c06c80db106e1ca404c882302521a7c10c81910f3a226430981a50ee6)))) (q (q (q (ReplayFast.packedGroup 6 0xc441a480330256008c32f82330871008e1af834909fe032c011812b003a0c440198233087202a406e81a104ad08ce0588861136e24fa0cdc9cb0f1d04ae0bf86a482370ae415b8076804705fc0114095816208ca011c4ff0196007435280230ade171c23a812b05de02c4197402389fe0a0c352835f003a032c1a48033007a046c235839303361e3404e84f3138e035c21c809500450bbe3c4804f0df1066e11f81690336094a140c877109d066e2948439015104ae04788990f19046e01e801d09ce138c019857b045a11fc08d80d701b60a040cd819f0f1a055c11f86a48197135c0648841019600d2064c4d7071a18144144035809623841dc89d8803b007426b8349003e0d7c0198183019204ac01a88408257210401f800508da197c21c80af10a6264c4e886a48193007c0c1801d0ad6159c00282dd025a11b409e80c907961b82088c72301ff09843ba401d800e007c07f8605045615ec00e84730a92065a07fc31701fd00f6095803c81ff00cc4448035019704ac23a803d88e6261201ac03f0c2603740578110803f00cc266801f006a032c302856d0ade11d418b888901fe0bbc1ab8045007a06b207fc04b11c20ee407f4357862e222402a82ef0f1a011404740cb806a133401980cb0ae211cc1c9838d05ba0bba197c86111410bbe02a831711120bbc3c6803f01ba009c0d642ef8502035c06180c500ee0c6c0ca84be8503027404f8110819713342bd822b043608b418b8889027611fc08d845108b6036c18d85d0806b13341af80350b8e03d433d80cb001200441774035803e00cc1af82cf0446133414081a7032a064c01a8605131e0b72194c4130b9e09743964035862e00d4163804f0e1623c412b42c788260b1c2e7428186be00cc0b9817d910604560bf8035822221dc1ab401f8066007c0bd817d094a05ac01a86050456278c16e4035822221dc447840a803f0d7c26684ff091a032c2578033065206b40d38193022a181418b8035003e0ba400884130f1204440e589d50e15045626681a7032606540d6848d019600cc2bd828108d611cc1c9838d05b601dc08c8115065e12ec2c58035003e0134089877b05d10cbe1cc831b07f21b72065c5c701ea19ec2a680ca865313fc266835f045608b42b7828108a6153407a85e685030c5c140850a858f097c38742818066104c3c48111039627ba026c57b035a0e4c02642798e4627b438e411190ee118a07fc38d09960cd2032c4d703b60b3c399807f06c5008e12b80ff00460192086c2610e2103d62a6858d0b72169c065c3990975021e300808709b215343e685e701960fdc2ea40cb8c02021c26c854d0f9a17a415c86e9056e01dc065827900120e6400882ef099a12ea065c511071615e2043c0870b6a18042e980cb0502180411582dd05aa043c26580f50af60ca4308810c81eb14fc25c86c100ed032e04385b507760a0430087490996174c06580f5021b0e442b8886900ed021e088810d0502180404382c7002104463008111010e037c0094111850218042d982c7002504361408601021a04441c380870011044626586010a72044400442c7870e044628886ee821b0a0430082ed0f1a0bbc17582e9067a0b1c2a3850f0a7e0cbc11583ad00ee04341e9811d02220b62163c2c700650eee14080330c02241c1dd84290bb2174c28082c70b37166c2ed860e8bb3180414083bb0852241c01985b30022002400983d9045619e42cd807902190eee48386ad0baa0bfc2c783ba858f0f6441542818c020a0448380330bb2144428082c68bb3180414080330ba617642d98429058d119e39c84290832187423385d2850300cc140867f07be212a33fc30305020f7c01942818cfe16d4300822b0fd21d1414085d50ba60b7435482d500fe043c159861105851abe09882dc8d5308ac300842f05ba094416a86af021e0b0a33fc601010e00cc354867f058f0fa4163467f8cfe1b3a377c4cd11ed1b3e30080df0b22094412780270d9e16c41a846cf907a1afe42283b68d531aa433f87e88d531d1433fc3e9006519be05584230779191e055887e84fb104c42141bf889a0502084c0ab08460f0a076c5310d621ae43f888170cca062c3cf81090f05003e0df800f01da09f22fec2270e2917ee1d2859b0c1e22a408d8373925a0dca2edc11b06e5146e29585ec8083010405380dc84270a9c4c441418bce084c2f540f381e60502219c0f3086510de0798436817b03cc05e40bf81e602fa033c0f300cd018e079806280c303cc03040ef81e603ba07fc0ff0a350406080851a884f109c28d4417882e146a093c1270a35016602c851a80bb017428d40a7814e146a059c0b30a3504d609a851a826304c428d442d885a146a050c0a10a3502a6054851a80bf017c28d442b8856146a076c0ed0a3503a6074851a81d703ac28d44618bb61182161c5db05850dce2ed8372898b176c262454b8bb6152a22fc5db08bd17c62f886468bcf179c32345eb8bd6191a2f4c5e90c8d17b62f6864688a7114c32345f78bfa191a2a1c5430c8d115e22b86468a8b151432342bb8576191a15ec2bd0c8d0ae615c8646856f0adc323445588aa191a22cc4590c8d0ad615a864689b3136432345e58bca191a2dec5fb0c8d16ee2fb86468a9b153432345b98b76191a2d3c5b90c8d16762ce864687df16f4323415f8b4e) (ReplayFast.packedGroup 6 0x61c06c814f00410bee15e804b045616f426b82bf857e0b5217cc04b0262092c17780a901b90bbe00b83e10e950b6609885bb05ae0bbc35742bd90820af41b68851057b000415e83e90c790af615e88770002012c12f83e10f1202c44168861055202d44e880c507b22732166c4590bd50afe46181aa857b097c293421782e620720e6c0df0ba607342ea40f58bee03d41ab8216853f174c06f84e1054908ee2ce8344800308ec00085f7053e04b43b382d4853f08ec00085f705ad0a462d887108047107c011427f90ba1cf2131c32d023508ee000811b0bee0cb209fc13f0cb1086e048884a836309744b687e881eb17dc1f783610bd6162c07a414584d609b40d8814501c212b210bc13705b108362a685a70a8617a20cec5f7027a085a08fc41f12f9022e229851a80030f3c13380011111002621180b7077900061e78877000202c443086a3077a0374004813b08ea11b42d38545104a179a000c3cf04ce00043e685f50116098c08f83d3079d048e1eb876a823f097c29682bf0339000642080010f12066c11d826f079e0f9408f80150b8e18f415e821b0e35047e1e783e5047621dc2ce826f0de218f402583b904be10741ba88fd081e07fc242829109fa083c33489030d621af435b86b90fe2194434386650936083417c852b0aa217c418a829d096a0b34091811f06cd08ee14f83ce8003000442040cf857a04aa000c1ff079e066c1e98789019e171c00a826f0b3a1bc41c8829309ee103c2e686b704be1a1c15086d707ca1d8c281887704c60dd424288cd09360bec1d883850eb6225413f823b00010e16137859d0de2140c45d42bd871a0e2c3b240cf8f120f94137859d0de2097c281876304de27ec15e859d10ee0afc2c8858f0b72169c1e68797019e0e1423f43d3853e1e221c8c877070f05cc1b1424b815623820cec0330bea1f342ce826f072206742f58425040a21d43f2824a857b09bc2ce83ef033a0af42f5437584de012c26783ad063205e40d68613070e0dd215fc59d04de06742f5820510ea0afc08c845a879f21041e5c36d10a10eee1d8849a8773197c05488e08013107c004439985161de21c8c5f50f9a09bc0ce847b0ab617aa1c7c08b0e450af610282bd00ed00d601a85ee8717007423b40578456133402b4361826e0ad433940578bee015a121c5931165085e16e82d70572085a084c42301560422007c243001d0ace20a813d079d09de08d85ea83ff07fc3a842558b6e242c15988d4843b0ae408d86e9100507fe10e82550e39074e2f2847c81eb0fbc2f682770bd607fc2a6405f8856017c08240e983a603a403b405789b215ec02b839301e90cb609f893285df08a408d41cd839a10ca15dc3ef05760bba187c911100d0bb60bf88b8833f04f4302847e832317dc09e804502360b6c11587670432068c0cf84530bda1e6422e899f0b4e17aa07ac54d09b2046c07a830e804b04f4025845b07e6031c176876701b2064403b838f00fa019c0128361065a11e21c3c45313790d8e054825685d708fc12082e905d6165c2c5836286d7098405a436390aa1baa1abc4530ecd0d1613785ea867716442ea432f848a090c3494311891a15344f883550a86169c25d819d06350c3e26c85bd0bd10c2602e80a702090bbe0c68276800f001c4a188ff0d190bb632b83a303ea236c0cb42cf86120eb2163c625104508b642287c6840308b443b410984020422113c0ab125a089a116c04f045a272a002c0050fae26da139c0790bf508b642288190c2e26c41a2414d816e108c0a6420186820412002c005102506f600e857508e215da0d0c04b13c2184409d419d84de16742f3417d84de1674403412b906604561f28710802704f444d4009882602c400480130022032e17681e2803b0d7c019801d0aba157c27085630ac2045406581a7040604ac167811d10820b1c09d819d02fa02a20cec01d00660d7c27081150196095a095c03302562104011898f011205f64458438825706b41c189d5007e09cc095411d931e0daa08ac01d09c20d7c019817c809b0b04335801f913a0cea00ec01f110600cc1af801d022900f63a283e50605007e00e835f00660134065801f0c0a15bc2e383830239007e019835f003a032c026801f070600f41fa82cf09a609cc34688e3025500f6026803306be0074065801f070600f408e85ed07ee142a08ec35f058e0bba032c1cb0df1007e019835f003a032c026801f0446086c2b582cf0352238c3ed84ab04e60ba4187801307ee1c6a01ec03d00ca08b42b8811d08fd04ae3ed811280cb019400f804d00660d7c00e80cb0706060c2bd81a708d60e4c1008077032e046400983cb08261e242ff825f0c7a0f543b540cb82f60b3c0b94065807a00741af85691116142a01ec04d003a0d7c019846d0cbe04f401e813b0ad6135c26982cf02e60b1c17784390bda0fec10085e7034a162c4a6404d803a007c1af803310821814115804d131e11cc2bd84d300ca0b3c10080d2809b0324115860500660b6c1b582cf09a605ec0ed804d0402001c0cb40238826173c1308870803b0d7c019834900462104302822b0112007421c4089826e0b7200ec023108208ac302888309fe032c00e84e709c60a0c1af842309e6019c3c6823f02d201340ab81bd0ad20674468898f011211fc08e8076804713fc1af801d0196)) (q (ReplayFast.packedGroup 6 0x1c2404c8707054e159402880f6821f08ac0ff87170f5a135c4b083d902b223340af40f38f120fac4448035816200d2015c0f3003601bc08782610eea0004066822b0c0200aa087c00104021d7413080f280c30a1c03040f380360f8428f80cb908a0b9c0b288190a66032a030c235054e1bfc03084ea813b02b404e83b7075a19e2037c06f01e60b141a740f380360f84077825702d2147c43088190f2a0efa077c0a9016e1c5a037c3e100361e2442080b7006b0db440c86f680570b7416a8255021e0b0c03780f28037006c015875505da220a015c883003600540bf82808037006c00b8755006a25d40ff8001053621ec35b868707d21d1445c84fd03fe08ac26b804b070606141ec815900561d3446685ac806b220c00b800104021cfc3aa8757006a0b32030c4dd0d6900d611580870c02135c02582be803703bc3aa8061110621dc39f8605026e006c3a583e5006a1d12030c0ef12ea03bc03088b881df03bc00a80171106097432f86a50c0a049400d8768824b0b1403585ef0c45047e0f3838e81df000410085528037108c4f588830156047c1e1862701b900162ce85b908aa17aa000c001000a006c07788190c9e095c127812181720daa077c3e71355000600d8005000203bc1cf8733108a14ca077c00500361cd400d81530001026e1c38717016e1cca00dc98d0035017e04f80af0d25006e000805f039a006c2e18005057a000400b821f0242026c13f82b5092e208c09482bb031a0cbc122827502ea03bc19f81de8137006c0ff8001057a001400b8121002a13dc39d821f0da61034162828b0b521fe41f083e90d621adc35d83d90e961d143f886870cfa1d34025859d00f212143f6818b02b203640c384b509660c542a88807120610f4092846880bf001415e8001026a026c2de805f039b005c382405f802e04c43a584970156092c08d805f072a016403e413587c2000204dc21f0269016e2918397080d006e00080050136006c399822d07c21f0200dc005057a16ec28e805b04c2128424e801b0169016e02d8350832f133c4b041398a9a124c2a184bc81370b044418005057a016e2dd864d01a604e408d4021843e1aba002c09b000a008402d8001032e0f8436f86e7099e0f6413089af0e32183c1f98319074a11543d58935086d065e15e802100b600041ec83e102be065c0588861036a0fa43d741b5936e1a8c03980dd0ece16fc411419787d21eb20afc145016202b41d687bc828b133c470882304320b1a090c5bd0439001602d8249000200140cb8978800b016c00080a906c60f8409083e90009048602d82bd015204c447040df846a051412d409b80b600842a682bd000216ec3e685d30baa021c1af8525053e0a942f485e705720f1c41f81e3039a209c11f878d017226c202dc8830002016c01083e907b20f843a2874d00f21d2a030c13107c20fa43a5824b0e89016e00b8000804307fc04d80610042121415e800101be005427c805b036a252c14d840d07d60e7c3ea86b10d7a1adc35c870d0d9616741d283470fe218643438665130225942618099014a05640ad81e511961c1c18a85a9046a062c25a87ef04b204840af826b039e0e020dac3eb0e45016e010806100b600040cbc261024f0f8438b80b71032075a06fc3eb0b7a037c242872309fa0a6c20683e9073e1f542e687110b3a0e9435884d713021fc42998169127606d44a940df826a08a43b3811b024e0b5a04dc7cd057a01842dd80df0ba60004010809b054a078c0e683eb05cd026e1a885bb0f9a174c28085d5108a08ac16a811b056e065c360826101361d8c1ef89b2826b0b7416a81350235078e42281e304a226c426d41e3814202cc3c640619106008600083e9000201840f1802103060b941f087ad0162218416884f30d46214a172c00101520d8c1f08005800a1eb2168c0010b3a19dc403845504660d6421b406183c60af42dd821d00c20b6210ec21d05aa1db416b42cd87d21d120f1c001004205461f487ea804307fc00082bd05f20bec00a802100c205440ac81e30162218449f89d512b20aa417441e3800200840a9c3e1136505461f084f90096233434383d90d6e252c3e087c3105a02c443080c512b20aa40f14061857a00042dd87cd0ba61754422835f02ca073440c878d054900860ff800105f6005400b84f9057a0be419084850da61d0439d80210eae0a6c206894b0d621af435b86b90d760f841ec83470fe2186434386650cfa1d2c3a6818b119a126c261815902b60584178806102a616841f785b90b4e1aac13f839d013221f43f7834d024218241d0815082a7167400a82bd009600040ff8153059a061c06c876705a20a8a166c321090a12cc25a852b062a0b8c2f885510cb610f430a812108d1054e2ce82bd03fe12142f485eb0a5611642598767030e0362030c29d056a09fc11a887d02be201407182e48043000417d801707c21d2c01081590c0e1f3415e804b0b3a0e9448f806101b2054c0a7c693018a20da030c59d0f9a16ec114876702360b32010c1ff00020bec00a8017057a0be42dd800304fe1cec11a83e10e961f3427c804b119a1a0c34383d90c861a743a6859d074a247c01081391046018408d83a50b3a1f342f585e908aa14ac2a28555073a0bfc1bb842906b60d92010c73b011e036c34980c1018e1d9c16d829d04b6) (ReplayFast.packedGroup 6 0x170c230827b0efa0f6410980f680eb051401584850536260201ac1ff000200942d1801b11e61ac440b897311f219aa014c02f004a009c0a9813d00521eb401a829b05120f8a01ac13d00521d8c3c886e5000200942d1801b03fe23cc04486b107ae0d1c01a823f02d2064c24a8157035e1bfc45d877c806b1ebc309809d038a0eda014c0250772012c14d808f0c2600a426787cb02d22292014c1ff000200942d1801b11e61adc343854f102a04cc0ea8124804f00bc3f58027005204f41d78001004a168c00d81ff09f2012c01588e1011e0a6c05788f301e61adc26786870f9606140c9820907fe24140ac8377124e03e2014c001004a168c0ff801b09f20f643f5802b1296257400b80790e99009e426802f03fe006c27c8001004a168c177813d07ae1fac02588e108b600d426780750052009c0208335032e0ddc104829b120901d601787eb05de04f41eb845b006a133c02587e1075a22dc3a94035800200942d1801b0a9e07fc42c80510e9a205c063820701f500be017803507da222201ac035064203fc352403587ca1e22017c8410d4a00bc00080250b46006c0ff8035075e02c4430806f01ba19bc1df813b05360bc447980f30d6e065434380f902b20ffc3f340358d4a0004027836c805f00bc1f58888805f005c45c83e100690096017802500ea0fb41c7408587ca26ca017c085004a0c840178075027a032c1f280950f81032e0428075005e20f42f98025108a059419e878d06960f9434a407587d20092023c0cd01961a52016c01b0002042c0ff4025804a1dd40178085004a00b408f838f07ce01d2012c085005a00bc09687b7004a1f04023812f827a2782012c12d0f6e0214016802f0036011c1d7854f027a0ee4025861311c2023c16589cf004a0f5c3e1412d810a00b40178047023f180c1968845027a20f40b283d108b60eda016c02d005e0f8403ac8450ed2206420e81d90d3d00b6042802d0f6e24bc017800107b21f0c00d854f08c21e9437d806504f601d43c08159025900b601680da821714d44cd40db84c20d42016c02f107a03341ec884502ca0b7c01683b70cf20eb403a8159025a0c7a042c001005e08041b68840805f00bc04287570002080439f888307d20f943a584210c060c8409e848101b60f6c3a6408587d2047c1f4825d07ca02143b4813d06421dd430184210902036c1ed876a81b724dc1a98712810b0004100875c805f000410080850e8a042c017874b0e7e0c1c3ab404784c20e3a017c0850e76021400082010eae042c441873f0c061d143a0804b027a000c06d873d005e133c02383d0810b042c12e8763028e1dd40428863099e180c09e804707a2116a042c60303fe006c00080850412127c431410b8216005c39d410f803600040ff84870625042e3f9800107b2006c0ff84f907c2035412e86d30e821d5c3a683a504e6121403a8159110604b439e810b09360bc41df893700a6017c214810f0739042e0ff84850036000427c86830d0e1fc440b869d10ae062c261810a825b000400d85310a9e07fc27c85af054e07043c38125830e082406c410f8de626940e34075803600040ff84f900ea233410582110d061a1c3f888170d3a215c085c8c104b20dec3a140658b5a0eb40148144805f07fc00d8001054e0704017806481e700042d1801b03fe23cc35b868709f214c424287ed0266217c24d816104220aaa067c5a310da177c21e852b02f1022600085a3003607fc47986b1102e12143f681330f0608dc0ad8161042204ba032c1ff0036121411a80010b5e13e43c981c105921b0c36381890c42198417a405183fe006c000853109f21a0c34c86b112ca0744464402b8262092a00dc0150056006c21d403388220bcc34485ca8037014400d824900ca00cc181406587ce00aa030c60504560222028c31700570144000802b00ca1814162801b049207fc115822f01120a6c43d86b1102e03cc38480cf060600cc38883db0e320e9403084cd05fa182c0de87aa80c300040ff8051053621ec35b870d0d961a1c35888170fe20d1c27e85c30036092424282790216126c0ad82f3064601840f882690c521912067c02b00ca03cc0ff8051000218141158089053621ec35888170b460ebc1f28711019214ac2ee843d019d03ce0ff805100020194015801b0c0a08ac044829b10f61ac440b822f049204f44f4829d0cd614ac064810f01e60c0a087c00103fe014414d887b0d62205c436866b0d6e1a1c1a385a309fa00ac1f2877d0ec608d437f826d020e07b40db80e70d1614dc24283bb0b0503ce058806f01b90196444801b01e6019201ac0350f1103ce00d80f3000200ac0d089870f12013c18c85fe81e707fc242801b01e60196032878901ff02c443089c080cb019400040f3803607fc02884fd005600041dc804b0536276443d82f110d501460288014806700ac302803300020e34064864b003a144c27089eb08ee0bfc096893708bd01460158051006603fa037c0b110c21a8a028c001005608042fc817f071d00ae00a801b00de0f8401583eb01e607fc14d8001122a1adc34383e909fa043c02882fd0a660f6407bc861000203dc38881b50f5d03de0af87190a8e166c18c840480a307fc14d8001122a1adc34386bd0c321ac440b87f1068e103427e8485119a00c4150849b02b20bc445d893f121a))) (q (q (ReplayFast.packedGroup 6 0xac28e84250f2d00be00a88dd023a0814064402b8c0600ba014c883004f0004013802500120fd400a813d03fe00a42d1840f09ee17141f286b1102e00ac0048001043e05cc24b87a7032d00ae004852302ba1afa014c00900b604f401a4027804a04f40008013009e009c014802b006200ce0bf801480631cec36980010b4607fc00484f707ca17143a283d70e9a019424280ec80570024048402980c60092013c0250012103c03040259082004c000804f06da0004009866c801f1bd4007803280270094004800103fe009c014804b002600ac2d18031007e00ec47986b1117202c40b989e113aa094c43089550276214c2c58215066e16fa01fc009042e22e2018c0130db500ae0008031002704f4470804b011e04bc015854f001200040ff80630b4600fc02f8013086a061c42b86910d8a125c14e80fa807f00042d181ff0012087c2a7829911e6097435885030fe2065c41080d8807700ec0a688490e7900ee1498398806704141e1810100ba03ac1744027801200a401387350d4900c610083ca804f00040148033006204f4012854f075e00240ff806309ee009c39d874500761cf431b828b054e08d4358889f100a0d1c40b83db01ce038437f84450f4600b422484890cea18c40dc403b8012087c24b8663008a0a3c02f8285063a2262013c025005207fc018803300c613dc00085a30012087c16283af053209743f488f30ebe1b5c35886b907b60d1c40b86650ed600ec118885d020e07b403d852b0a6214bc013829d00d218fc3a38389007e03140fb81bb0d3d01a61d2821f013e02bc34f8193002610fc06886dd08a201dc0dd81f6804f07fc00085a3053223cc3588817068e07b435b868707b613dc4028027118e038c07384890296251407c403b827a00240008497053a0ac43318783071200ec142809f0d3d018e0048061827a014616080358c061932017c33b094100a6441800902e61ccc12780b905d5009600a8009004a00a4017850910ee00242848850805f00a40048015044600bc43b80b102e608cc0378861077a0d041b481a5003a078401b84cc805f00a40128009002a088c01784cd10a205cc03781ac8063197c084402f804a1e140c1802f07b61e2a017c02500521a942948677046601bc4c9846d0e5500b62d1828b054e08d401340299082009600a817f0049009e1a388171002041c13685e101c6039c30f4025802a18140048001004a192c064801d050601b4262820501a5009600a800910c600943828009131a0096302873302e608bc0308155065a0e5c05c80a513ce01fc3c680630145006e1f081028027064c21a4009804e00c401780130642000401285a3003607fc1f483ed09e6002414d88f3005200cc37086cb13ba0e94465802d0dc500ce29488b10162165c4464031804e021400940298d6e1a1c35887f1004a006c00081ff090a2404191896e804f220c00983e9004e0c84017802500620a6c00983e9005e04f41ed80270036153c01285c30a4200042d181ff11e61af435b86410d0e00d429580290e761dac3988343090616041788327049a250404c820907120f0c35582d303fa173a014c02f0052004c190802707d200c409e83db04ba1b4c3a683a5005a1cf4019828f0712198c3764033805e00a400983db04ba1d342a38027074a1b4c1f4813d006a14ac190803100be050c0c986d900660a74169876703460a8a016c1ff000200942d1801b11e61ae4332802d09f21adc34382a10d62205c1a3864300260c8444f82a7046a10f440281070dba039c1bc80c11282084406f403383fe000401285a3003623cc35c8665005a13e435b868705421ac440b8643005e004c19084450bc210f436e80c1018e03443b381a502b2195401980f90b020c9c12d8941031e0844315862f0ca6111c0344031827a0422014c1ff000200942d1801b11e61ac440b87f10a9e216407d885704b21cea013c01307ca2132009c031004e00a401280090536004c01380290062014400080250b46006c0ff84f911e61ac440b807108760f74130876b074a22a436a8483130101c601380290062002400980510e22133c383807111961c240b48533085d01c636581ff000200942d1801b11e61ae4332802d09f21adc34382a10d62205c1a38643113e0a9c11a810f019e06cc402871901ce0f144b180df031e0844315890506fa194a004c0b710c20022028c3af04920094079829b051215f43334031804e00bc014801300620ebc1f587d507b21c4407b83f30a6500c60138013000200942d1801b03fe13e4298848500a21fc440b890110ae00c4220879f0f060b8c0f784430cb61854108873707d60a6c0934029805e004c01389ad02a60a44012802905360a2409b8071099e04dc1f386b30e12151c18c823d00ea0b4c31c866280eb08a43b3821908a220240744071800200942d1801b03fe13e4298848500a2205c3c1829d05a608242ab88930d360ecc4ce4029800200942d1801b03fe23cc35883e70d66205c01484cf0a8e0c640678707053a0a9c384807100ea263c237819504860f2203ac001004a006c0ff85a311e61ac440b84cf019e0a7401a82d30a561d9c2288178805300941f386cb0e1a022438340279106004e0178027005202c4012801b03fe13e44308075002607fc00d84f90a9e000401280b110c201d43b183af019a) (ReplayFast.packedGroup 6 0x48c3b4402780061d2c01b873b0ec20b14441873f00061d2c19083d7004d00ee15886ec806f0f943a2402f936a095a014c06900de2114120807505d1005e05b8069108a01bc016824100ea0ba404d4007819a0202001c02f000600a43524003800e00bc00b85bb000604f404980fc8007005c01b80070b7615340438097019a00bc057802901de02dc032800305b20c6c05184c100ce12ec1ca820300fa150c08d8077048e115c2f54037802e00bc1d28083000e00ac2dd854d010e025c06680ef016e000c16c80a3072a019c03e811b000a08341234017800e01540038017016e00bc01480870c0e151c01b806100da1064029816300761b640c9854b03f2069a01bc547005e02dc01480af0162029c01b879500be1bc40398372812f037c0034093889a104c23d4081807e018431a4055819a12c2017c02f005a220a017c883013602dc0578065108a2064174400b805e0052003c00b0492001c140400f8156108c04e800e800f042c003800b04ba03bc3b18017027a0f6c3b58055012a027c0e24055874a03fc09e80ef015e02dc03280b101020d5427084e500aa02cc413869f032a024c4084081815e02dc10f8081034e104c0c981628103017404b80808217001c0bf80170015001e431800a8003001c000410983220002083c37f000104163ed800082030b3c00040ff8b4a000207ec225000103e6227800081ef05bc000400d801a000207ac41b000103ce0f9800081df088400040ed8a1a0002075c697000103a60b8800081cf18b400040e38ffe0002070c1770001037e170800081bb070c00040d98c1a000206bc0fd000103563e9800081a726a400040d186ba0002067c657000103361808000819706a400040c5874e0002061c8670001030631d80008173220400040b789920002059c1fb000102c61388000815f123400040a78d4e0002051c4e90001027626f8000813715cc00040978a0e000204ac9c3000102464d080008113044c00040858fa20002041c8ab0001020640d800080ff076c000407b91ae000203cc181000101d630d800080e31454000406f90620002036c79b000101a647a800080cb2394000400980121eca031c3a300010186282800080bb12ac000405b8946000202cc16b0001015e3e78000809f1344000403f8a2e000201dc4a5000100de2538000806b12a40004031891e0002017c4d3000100b60bd800080370c14000401989aa0002005c01900161d5c01487228017002c00c8029003500ae186800080530004058848d099223940bd88e312b20e6a00dc001098e000424684c911ca05ec04081930a661a84120825280170064382873b0ec200a4005802f000217dc24684c911ca088402b801b02d6017c38a827d0c7e169439681990271002e014873b000200242d1848d075e13241108745005e00ac14d817f0eaa00943588347102e0f6c3a683a50a8e1694005873d046a0a9c48481b3020e1594016844501ce112432e848a80570004110848d09922394337802b0b121c5418d81930d9900be0008221059900ae0008547015604c403980d710221d9c06281950c91003e09e80ab084604043fd800f022e020c23c40298002123426488e50ffe087c28c859f035a06540c98045104601dc02f82e90186035a00dc001091a006a012c4fb0536232200dc4ab06160c4200cc001131a131c21d4013856a03d2005c00111ca07cc19786d10b32170439640098932000600488770002013c00c80130402006c12f876b074a0fa43b182c504ce22242e180b10cee0aa41df80b506b210dc1fe809713a1002601280090ed2002412e80250605002600480170025002601485e3005200040ff801300121cd41ec821f0e9a0e9401887570056005401783e90e8a012c48f814f02ce226421a818710ae1a3c342803703be13b414a82af0016014a017c00900521cd400983d9005d00c600480290e6a1d34009800103fe00642d1840d006200d400a84f712ba171201ac01300120fa43a2804b09ea08e40a48175029d00c6009800900521cd4017c3e9004d00ae3008466805300940048883135a008640c864f072e093c12b81210a65006e1ec80128033006400d88890db6006400483871171006e18b8019803625e413080188037099400cc009004a006c00c80250052008200cc009004a006400dc09b1105006600d8009004a004c04d801907b2097405581310e9a0e9435180dc80330024162801300320002014c42d001204c40558105061200a41a088e70782163c2fe4029815610b41f88227092100863b480d5004a1c5c00480ef0a460dbc3404019803200842a78460804f1d340328744804b0ebc00dc01b0027004c0138025001200a404d884c8053004c4d5802780520004009804f10a200ac0128137001200a44418497043e05fc048875507ca1d1402588e1004e023c053873d0d26198c02c8464804f0a74004804b08b623840478119014e1a4c01384ee8057009409b800900a200a60128009070e0094004824912f2098439980a101661f62013c00103fe061c0e08192804b0094009884d004a004c28f80131356009601280090052009c015840f00620f9c01780090002168c0ff84f707ae171438c86b1102e00d424e88bf0e1100d62d18783099e033a018c027022a0984218402b804a00240148027071e09843ba86030be6)) (q (ReplayFast.packedGroup 6 0x334016826f0b3a000c00280e7010a00641b8400b805600bc08280708013001c01680370022002c27d800104be05b400b8015003600e400786b10d6e0ddc01380230fe219c43b5863d003200a4018802100120cd40c381f5062a0bc4019801d013215fc00f4015800e000400b8035004618f2005c007005a00ac00a800b005e041402e884505d100e600d8668806f001c0b9800104be093c00687328013010c004403587720022001c141000500ce1c48008801b003429e4031819e0022017c0090196000a015c83d0011004e0e580128053018c004402787ae004a012c0ad0011008e1f280128043012c004401f876a004a00ec4b50005006e2078012802f0f84009c103001200ac0034001801200041e540118002066a007c4fb041e240a003c87700022142002c03f019a0014003803100690036000831680130004420400580060d240df4001800a00240078000801317dc13189ba80030014000801100021b7a002c00d00120014016800f0ffa1a5400983e5023d004e00083e50f6d003e00283e1008d003600086e30012036c4974009800a002401687fd0002014c001800501e60034000800f04261dfa007c005107a000429183970d2a0f941db4009801200043718003000a03cc0078213129d002600086e3002a000c0048605000a00040c1802d001603d411580ed04c221c4370802508960eac40380230035003e002800100420092006c003000a20f40168001002a002c065810500560222004c3e900021d8c0018005000200b400687b5001204340658057107a25641db400d801a000400280f30efa0a2c206801f00e50036002800100de211402f872e800b0014441800f0026003400180010306007408d80170361003609e85f70016005400689288027004c2fb8263003b153c000813d0bee23ac16d876708a6077200bc17d027d004e3aa813d001608ac00689e88023000c0c186e102fa0092006c22b0bee046c1c9800d0af600740e9400f801e00041ed87ea801f00140088013110622dc0078017000206c200bc0170582180c15980fc802f000c09e85310b4613ec14b8771051a1ac410488170f8a19aa007c13d00a204f410d800f004e04f412e875f002e000c12e80010fd60a642d185310f06013436486c30d8e100c204841101e21fd4330866502c613c44648143067213b431980f70eb608c4135854103d207ac2ac8325096d003e09e80510a9e003c09e821a804b10ec0958716803716142004013800a00cc4414011800a00043a2874d0022004c00d89750e76009430182b301fa00f2012c0030a621d5c2d1802509f60a6c358885f0fe2205c192878304b212da00dc003000a004c3a680110a9e00043a2802701c6087c3ab85a3110604f439d801701f61b2436183e501e21fd43a5801b0e7a08d4145863704d613b42d5401b800604f410f82d3074a020c07f80e30002060c3318045029e06b407b807901ae016c194844b061d005e14e849680271d34000874507ca25d43a584230c8d004600a817f12e900160a88001800a0c840088029023e00a40098011027a0014000802e80270c1c0024011910600141a88261003201a40378075016900160028013002e0042009c03700230444002c005007600440018029033a03a402080390036005427d80131366103c14d80438032012c06782ad06650046002803b0026004400180cf01c2082414d80e48023000c0748010808300a42fb813d002609bc2ce847b05ee015421c403b800a00de014813d002603bc000c0030032012c4708001006d00460088039002a006e01480130bde0e340278935033e0fdc21c4011805200542f7838d0c0a006a002c011110600ec01485f713661acc1f3826f121e046c002823b0b1a169c06c88708077220c0088003002600ec00a89ad07ce0104079870904261c1a020c7330942165412080b9017900ee014803a803726fc00e801a8077000c060807f0192080c262401b8dd21d92008c03b0006010401c801300c20164014841f0bee031400d801300320344048832b0092010c235811b0e2a17b406980bb0022138403d4061800600a407c8015008200e400985a30a62016420189750532172435888170f060a7435c866501f2005400d801906560ddc239847112260b6a02cc0d5013a164c1d480b9017500a6030805900ce000c01c8019019e041c3b381290051018602c80650096175c067405991060e7c01dc02d01a200ec2c3858d0b2a203a020c883074a0aa407580a5020a00ee01680c28053012c32c8330802701b401483b9058200a4036800300ee005407084fb026e0b14030801312f20a5c03580190096023c04a896104121d9c04684530bee11ea009c00301c201dc00a8137007617dc009825d0082042400c873d011e14ec3e586b900b22264332895f04121d9c08d808b0aad00ee00180e100ee005410989f30006018409b825d08b60064025803b03561d9c063898280ef17bc1c68605082e1eea039c96b000501b60148067015201ba033c02900cb0f84030c0ef109900a64418019005a00a4034859500b900c62c68595006218d202fc2410142094202ac5f70b7211344fd8276807f033401f81c880a710c43b44037811e02fa017c603019a109c2ea40278c06037200bc83d108a0b2c0174003802e009c00181b1004e000c441825d0202) (ReplayFast.packedGroup 1 0xe00ac00480010026097c00b8005004a003434f8003004e1daa002c06f000d000e2fa803f0016)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2483200 : (runProg 6 (evenMask 217) (s2483200,get4 s2483200 0) p2483200).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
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
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  intro h28 h44 h58 h59 h60 h64 h84 h91 h94 h122
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u52 := (R u60 (R u44 (R u28 Z3072 28) 44) 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2483200 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u71 Z1172 71),Z2325,Z3305⟩,⟨(R u71 Z366 71),Z1505,(R Z2487 u108 108),Z3773⟩,⟨(R Z701 u94 94),Z1750,Z2781,Z3939⟩,⟨Z909,Z2031,(R u57 Z2927 57),Z4063⟩⟩,⟨⟨(R u65 Z66 65),(R u84 Z1220 84),Z2367,Z3388⟩,⟨Z472,Z1560,(R (R Z2567 u52 52) u58 58),Z3830⟩,⟨Z762,Z1818,Z2801,Z3956⟩,⟨(R u84 Z1012 84),(R u57 Z2083 57),Z3105,Z4094⟩⟩,⟨⟨Z182,(R u121 Z1271 121),Z2388,Z3570⟩,⟨Z493,(R Z1604 u91 91),Z2644,Z3881⟩,⟨Z806,(R u101 Z1892 101),Z2841,Z4020⟩,⟨Z1056,(R Z2168 u122 122),(R u121 Z3150 121),Z4138⟩⟩,⟨⟨(R Z294 u69 69),(R u60 (R u28 Z1404 28) 60),Z2435,Z3668⟩,⟨Z602,(R u37 (R u1 Z1666 1) 37),(R u101 Z2729 101),Z3913⟩,⟨Z883,(R u101 Z1940 101),Z2888,(R Z4037 u91 91)⟩,⟨Z1125,(R u60 (R u44 Z2235 44) 60),(R (R Z3234 u59 59) u64 64),Z1125⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1182,Z2339,Z3317⟩,⟨Z386,Z1509,(R u57 Z2497 57),Z3780⟩,⟨(R u7 Z725 7),Z1754,Z2788,Z3944⟩,⟨Z932,Z2051,(R u121 Z2937 121),Z4070⟩⟩,⟨⟨(R u65 Z70 65),(R u84 Z1225 84),Z2372,Z3498⟩,⟨Z478,Z1568,(R Z2589 u122 122),Z3854⟩,⟨Z790,Z1851,Z2805,(R Z3963 u91 91)⟩,⟨(R (R u84 Z1020 84) u92 92),(R u121 Z2100 121),(R u57 Z3112 57),Z4102⟩⟩,⟨⟨(R u84 Z186 84),Z1288,Z2404,Z3591⟩,⟨(R Z540 u91 91),(R u28 Z1611 28),(R u84 Z2677 84),Z3886⟩,⟨(R u65 Z840 65),(R u101 Z1901 101),Z2855,Z4024⟩,⟨(R Z1072 u69 69),(R Z2217 u108 108),(R (R Z3181 u58 58) u64 64),Z4156⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u28 (R Z1415 u20 20) 28),(R Z2459 u64 64),Z3691⟩,⟨Z628,(R u101 (R u65 Z1692 65) 101),(R u101 Z2742 101),Z3919⟩,⟨(R u84 Z892 84),(R u37 (R u7 Z1971 7) 37),Z2897,(R Z4041 u91 91)⟩,⟨(R u7 Z1132 7),(R u60 (R u44 Z2240 44) 60),Z3259,(R u7 Z1132 7)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1198,Z2349,Z3325⟩,⟨(R u65 Z418 65),Z1515,(R u121 Z2523 121),Z3787⟩,⟨(R u71 Z740 71),Z1761,Z2793,Z3948⟩,⟨(R u84 Z944 84),Z2056,(R u121 Z2941 121),Z4079⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u57 Z1239 57),Z2376,Z3519⟩,⟨Z482,Z1581,(R (R Z2615 u52 52) u59 59),Z3873⟩,⟨Z796,(R Z1868 u108 108),Z2811,Z3971⟩,⟨Z1025,(R u44 Z2119 44),(R u121 Z3132 121),Z4107⟩⟩,⟨⟨Z261,(R (R (R Z1337 u92 92) u94 94) u122 122),Z2415,Z3619⟩,⟨Z574,Z1652,Z2685,Z3902⟩,⟨(R u65 Z849 65),Z1931,Z2862,Z4028⟩,⟨Z1087,(R Z2221 u108 108),(R Z3205 u122 122),Z1087⟩⟩,⟨⟨(R u71 Z327 71),Z1487,Z2475,Z3710⟩,⟨(R Z651 u69 69),Z1712,Z2755,Z3925⟩,⟨Z899,(R u101 (R u71 Z1997 71) 101),Z2901,(R Z4045 u91 91)⟩,⟨(R u7 Z1148 7),(R u37 Z2285 37),Z3263,(R u7 Z1148 7)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u84 Z1213 84),Z2361,Z3339⟩,⟨Z440,Z1519,Z2541,Z3826⟩,⟨(R u71 Z748 71),Z1799,Z2797,Z3952⟩,⟨(R u84 Z999 84),Z2061,(R (R u121 Z2945 121) u122 122),Z4086⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u57 Z1253 57),Z2380,Z3545⟩,⟨Z486,Z1589,Z2639,Z3877⟩,⟨Z801,(R u37 (R Z1888 u5 5) 37),Z2833,Z4004⟩,⟨(R Z1046 u5 5),Z2161,(R u121 Z3142 121),Z4115⟩⟩,⟨⟨Z287,(R u28 Z1346 28),Z2427,Z3645⟩,⟨(R (R Z596 u92 92) u108 108),(R Z1656 u94 94),(R Z2694 u124 124),(R Z3906 u91 91)⟩,⟨Z864,(R u101 Z1936 101),(R (R Z2884 u52 52) u64 64),Z4033⟩,⟨Z1103,(R u60 (R u44 Z2229 44) 60),(R (R Z3210 u94 94) u122 122),Z1103⟩⟩,⟨⟨Z334,(R Z1496 u94 94),(R Z2483 u108 108),Z3756⟩,⟨Z685,Z1729,Z2766,Z3932⟩,⟨(R u84 Z904 84),Z2023,Z2909,Z4050⟩,⟨(R u71 Z1165 71),(R u101 Z2307 101),Z3298,(R u71 Z1165 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u71 Z1174 71),Z2329,Z3306⟩,⟨(R u71 Z367 71),Z1506,Z2488,Z3775⟩,⟨(R Z702 u94 94),Z1751,Z2783,Z3941⟩,⟨Z910,Z2033,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4066⟩⟩,⟨⟨(R u65 Z67 65),(R u84 Z1221 84),Z2368,Z3390⟩,⟨Z473,Z1562,Z2579,Z3833⟩,⟨Z772,(R u44 Z1820 44),Z2802,Z3958⟩,⟨(R u84 Z1015 84),Z2086,(R u57 Z3106 57),Z4096⟩⟩,⟨⟨(R u84 Z183 84),(R u121 Z1279 121),Z2392,Z3572⟩,⟨Z520,(R Z1605 u91 91),Z2645,Z3882⟩,⟨Z811,(R u101 Z1895 101),Z2843,Z4021⟩,⟨Z1062,(R (R Z2169 u108 108) u122 122),Z3158,Z4145⟩⟩,⟨⟨(R Z295 u69 69),(R u60 (R u28 Z1407 28) 60),(R u44 Z2436 44),Z3670⟩,⟨Z605,(R u37 (R u1 Z1672 1) 37),(R u101 Z2732 101),Z3914⟩,⟨Z884,(R u101 Z1941 101),Z2889,(R Z4038 u91 91)⟩,⟨(R Z1126 u94 94),(R u44 Z2236 44),(R (R Z3236 u59 59) u64 64),(R Z1126 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1186,Z2343,Z3319⟩,⟨Z387,Z1510,Z2511,Z3783⟩,⟨(R u71 Z733 71),Z1755,Z2790,Z3945⟩,⟨Z935,Z2053,(R u121 Z2938 121),Z4071⟩⟩,⟨⟨(R u65 Z71 65),(R u84 Z1226 84),Z2373,Z3500⟩,⟨Z479,Z1569,(R Z2591 u122 122),Z3861⟩,⟨Z791,(R Z1865 u108 108),Z2806,Z3964⟩,⟨(R (R u84 Z1021 84) u92 92),(R u121 Z2102 121),(R u57 Z3116 57),Z4104⟩⟩,⟨⟨(R u84 Z187 84),(R u28 Z1299 28),Z2409,Z3593⟩,⟨(R Z545 u91 91),(R u28 Z1612 28),Z2679,Z3895⟩,⟨(R u65 Z843 65),(R u101 (R Z1904 u69 69) 101),Z2856,Z4025⟩,⟨(R Z1075 u69 69),(R Z2218 u108 108),(R Z3183 u58 58),(R Z1075 u69 69)⟩⟩,⟨⟨(R u71 Z319 71),Z1469,Z2463,Z3696⟩,⟨Z631,(R u101 (R u65 Z1698 65) 101),Z2748,Z3920⟩,⟨(R u84 Z894 84),(R u37 (R u7 Z1973 7) 37),Z2898,(R Z4042 u91 91)⟩,⟨(R u7 Z1141 7),(R u60 (R u44 Z2242 44) 60),Z3260,(R u7 Z1141 7)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z1203 u20 20),Z2356,Z3327⟩,⟨(R u65 Z421 65),Z1516,(R u121 Z2525 121),Z3789⟩,⟨(R u71 Z742 71),Z1763,Z2794,Z3949⟩,⟨(R u84 Z947 84),Z2057,(R u121 Z2942 121),Z4080⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u57 Z1242 57),Z2377,Z3524⟩,⟨Z483,Z1582,(R (R Z2616 u52 52) u59 59),Z3874⟩,⟨Z797,(R Z1869 u108 108),Z2813,Z3999⟩,⟨Z1028,(R u44 Z2128 44),(R u121 Z3136 121),Z4108⟩⟩,⟨⟨Z264,(R (R Z1338 u92 92) u122 122),Z2418,Z3620⟩,⟨Z583,(R (R Z1653 u92 92) u94 94),(R u84 Z2686 84),Z3903⟩,⟨(R u65 Z851 65),(R u101 Z1932 101),Z2869,Z4029⟩,⟨Z1094,Z2222,(R (R Z3206 u94 94) u122 122),Z1094⟩⟩,⟨⟨(R u71 Z330 71),Z1489,Z2476,Z3741⟩,⟨Z652,Z1724,Z2757,Z3926⟩,⟨(R u84 Z901 84),(R u101 (R u71 Z1999 71) 101),Z2906,(R Z4046 u91 91)⟩,⟨(R u71 Z1158 71),(R u37 Z2294 37),Z3292,(R u71 Z1158 71)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u84 Z1215 84),Z2362,Z3382⟩,⟨Z467,Z1520,(R (R Z2562 u52 52) u58 58),Z3827⟩,⟨(R u71 Z749 71),Z1813,Z2798,Z3953⟩,⟨(R u84 Z1002 84),(R u57 Z2067 57),(R u121 Z3036 121),Z4088⟩⟩,⟨⟨Z178,(R u57 Z1254 57),Z2381,Z3551⟩,⟨Z487,Z1594,Z2641,Z3878⟩,⟨Z802,(R u101 Z1889 101),Z2836,(R Z4017 u91 91)⟩,⟨Z1050,(R (R Z2164 u108 108) u122 122),(R u121 Z3143 121),Z4118⟩⟩,⟨⟨Z288,(R Z1367 u59 59),Z2430,Z3651⟩,⟨(R (R Z597 u92 92) u108 108),(R Z1657 u92 92),(R u37 Z2712 37),Z3908⟩,⟨Z871,(R u101 Z1937 101),(R (R Z2885 u52 52) u64 64),(R Z4034 u91 91)⟩,⟨Z1121,(R u60 (R u44 Z2231 44) 60),Z3211,Z1121⟩⟩,⟨⟨(R u7 Z344 7),(R Z1497 u94 94),(R Z2484 u108 108),Z3757⟩,⟨Z691,Z1732,Z2768,Z3935⟩,⟨(R u84 Z905 84),Z2025,Z2910,Z4052⟩,⟨(R u71 Z1167 71),(R u101 Z2310 101),Z3299,(R u71 Z1167 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u71 Z1175 71),Z2332,Z3310⟩,⟨(R u71 Z368 71),Z1507,(R u57 Z2490 57),Z3776⟩,⟨(R Z704 u94 94),Z1752,Z2784,Z3942⟩,⟨Z915,Z2048,(R u121 Z2935 121),Z4067⟩⟩,⟨⟨(R u65 Z68 65),Z1222,Z2369,Z3458⟩,⟨Z476,Z1563,Z2586,Z3835⟩,⟨Z773,(R u44 Z1823 44),Z2803,Z3959⟩,⟨(R (R u84 Z1017 84) u92 92),(R u121 Z2093 121),(R u57 Z3110 57),Z4099⟩⟩,⟨⟨(R u84 Z184 84),(R u121 Z1280 121),Z2394,Z3581⟩,⟨Z523,Z1606,Z2674,Z3883⟩,⟨(R u1 Z823 1),(R u101 Z1898 101),Z2847,Z4022⟩,⟨Z1064,(R u44 Z2177 44),(R (R Z3179 u58 58) u64 64),Z4148⟩⟩,⟨⟨(R Z296 u69 69),(R u60 (R u28 Z1410 28) 60),(R u44 Z2440 44),Z3674⟩,⟨Z606,(R u37 (R u1 Z1677 1) 37),(R u101 Z2734 101),Z3915⟩,⟨(R Z885 u20 20),Z1957,Z2890,(R Z4039 u91 91)⟩,⟨(R Z1127 u94 94),(R u60 (R u44 Z2237 44) 60),Z3257,(R Z1127 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1196,Z2345,Z3321⟩,⟨(R u1 Z404 1),Z1513,(R u121 Z2516 121),Z3784⟩,⟨(R u71 Z736 71),Z1758,Z2791,Z3946⟩,⟨(R Z938 u20 20),Z2054,(R u121 Z2939 121),Z4072⟩⟩,⟨⟨Z88,(R u84 Z1227 84),Z2374,Z3501⟩,⟨Z480,Z1571,(R Z2592 u122 122),Z3866⟩,⟨Z794,(R Z1866 u108 108),Z2807,Z3967⟩,⟨(R (R u84 Z1022 84) u92 92),(R u121 Z2106 121),(R u57 Z3117 57),Z4105⟩⟩,⟨⟨Z189,(R Z1313 u58 58),Z2411,Z3596⟩,⟨Z546,(R Z1630 u64 64),(R u84 Z2680 84),Z3896⟩,⟨(R u65 Z845 65),Z1905,Z2858,Z4026⟩,⟨Z1076,(R Z2219 u108 108),(R (R Z3184 u58 58) u64 64),Z1076⟩⟩,⟨⟨(R u71 Z320 71),Z1470,Z2465,Z3699⟩,⟨Z635,(R u101 (R u65 Z1703 65) 101),Z2753,Z3922⟩,⟨Z895,(R u37 (R u7 Z1974 7) 37),Z2899,(R Z4043 u91 91)⟩,⟨(R u7 Z1145 7),(R u60 (R u44 Z2243 44) 60),Z3261,(R u7 Z1145 7)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u84 Z1209 84),Z2358,Z3328⟩,⟨(R u65 Z424 65),Z1517,(R u121 Z2529 121),Z3806⟩,⟨(R u71 Z745 71),Z1765,Z2795,Z3950⟩,⟨(R u84 Z950 84),Z2058,(R u121 Z2943 121),Z4083⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u57 Z1248 57),Z2378,Z3531⟩,⟨Z484,Z1583,(R (R Z2618 u52 52) u59 59),Z3875⟩,⟨Z798,(R Z1870 u108 108),Z2815,(R Z4000 u91 91)⟩,⟨Z1030,(R Z2142 u58 58),(R u121 Z3137 121),Z4110⟩⟩,⟨⟨Z267,(R (R Z1339 u94 94) u122 122),Z2420,Z3632⟩,⟨(R Z593 u92 92),(R (R Z1654 u92 92) u94 94),(R u84 Z2689 84),Z3904⟩,⟨(R u65 Z853 65),(R u101 Z1933 101),(R (R Z2880 u52 52) u64 64),Z4030⟩,⟨Z1098,(R u44 Z2225 44),(R (R Z3207 u94 94) u122 122),Z1098⟩⟩,⟨⟨(R u71 Z331 71),(R Z1494 u94 94),Z2477,Z3752⟩,⟨Z675,Z1726,Z2758,Z3928⟩,⟨(R u84 Z902 84),(R u101 (R u71 Z2000 71) 101),Z2907,(R Z4048 u91 91)⟩,⟨(R u71 Z1161 71),Z2299,Z3293,(R u71 Z1161 71)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1217,Z2365,Z3384⟩,⟨Z469,Z1553,(R (R Z2563 u52 52) u58 58),Z3828⟩,⟨(R u71 Z751 71),Z1814,Z2799,Z3954⟩,⟨(R u84 Z1006 84),(R u57 Z2070 57),(R u121 Z3037 121),Z4090⟩⟩,⟨⟨(R u84 Z179 84),(R u121 Z1268 121),Z2382,Z3566⟩,⟨Z488,Z1595,Z2642,Z3879⟩,⟨Z803,(R u101 Z1890 101),Z2837,Z4018⟩,⟨Z1051,(R (R Z2166 u108 108) u122 122),(R u121 Z3144 121),Z4132⟩⟩,⟨⟨Z290,(R u60 (R u28 Z1398 28) 60),Z2432,Z3663⟩,⟨(R (R Z598 u92 92) u108 108),(R (R Z1658 u92 92) u94 94),(R u37 Z2716 37),Z3910⟩,⟨Z873,(R u101 Z1938 101),Z2886,(R Z4035 u91 91)⟩,⟨(R Z1123 u94 94),(R u60 (R u44 Z2233 44) 60),(R (R Z3232 u59 59) u64 64),(R Z1123 u94 94)⟩⟩,⟨⟨(R u71 Z361 71),(R Z1498 u94 94),Z2485,Z3762⟩,⟨Z696,Z1734,Z2771,Z3936⟩,⟨(R u84 Z906 84),Z2027,Z2911,Z4053⟩,⟨(R u71 Z1169 71),(R u101 Z2311 101),Z3300,(R u71 Z1169 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1177,Z2336,(R Z3311 u124 124)⟩,⟨(R u71 Z369 71),Z1508,(R u57 Z2493 57),Z3778⟩,⟨(R u7 Z720 7),Z1753,Z2786,(R Z3943 u91 91)⟩,⟨Z917,Z2049,(R u121 Z2936 121),Z4069⟩⟩,⟨⟨(R u65 Z69 65),Z1223,Z2371,Z3495⟩,⟨Z477,Z1566,(R Z2588 u122 122),Z3837⟩,⟨Z787,(R u44 Z1829 44),Z2804,Z3962⟩,⟨(R (R u84 Z1018 84) u92 92),(R u121 Z2096 121),(R u57 Z3111 57),Z4100⟩⟩,⟨⟨Z185,(R Z1282 u91 91),Z2398,Z3589⟩,⟨Z526,(R u28 Z1607 28),Z2676,Z3884⟩,⟨(R u1 Z828 1),(R u101 Z1899 101),Z2853,Z4023⟩,⟨Z1067,Z2214,(R (R Z3180 u58 58) u64 64),Z4152⟩⟩,⟨⟨(R Z298 u69 69),(R u60 (R u28 Z1413 28) 60),(R u44 Z2442 44),Z3689⟩,⟨Z609,(R u37 (R u1 Z1678 1) 37),(R u101 Z2736 101),Z3916⟩,⟨(R u84 Z891 84),(R u37 (R u7 Z1962 7) 37),Z2896,(R Z4040 u91 91)⟩,⟨(R Z1128 u94 94),(R u60 (R u44 Z2239 44) 60),Z3258,(R Z1128 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1197,Z2348,Z3322⟩,⟨(R u65 Z415 65),Z1514,(R u121 Z2519 121),Z3786⟩,⟨(R u71 Z739 71),Z1760,Z2792,Z3947⟩,⟨(R Z940 u20 20),Z2055,(R u121 Z2940 121),Z4077⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1228,Z2375,Z3505⟩,⟨Z481,Z1572,Z2594,Z3868⟩,⟨Z795,Z1867,Z2808,Z3968⟩,⟨Z1023,Z2117,(R u57 Z3118 57),Z4106⟩⟩,⟨⟨Z247,(R (R (R Z1336 u92 92) u94 94) u122 122),Z2414,Z3613⟩,⟨Z573,Z1642,(R u84 Z2683 84),Z3898⟩,⟨(R u65 Z847 65),(R u37 Z1906 37),Z2859,Z4027⟩,⟨Z1077,(R Z2220 u108 108),Z3192,Z1077⟩⟩,⟨⟨(R u71 Z321 71),Z1472,Z2471,Z3706⟩,⟨(R Z647 u69 69),(R u101 (R u65 Z1704 65) 101),Z2754,Z3924⟩,⟨Z897,(R u101 (R u71 Z1988 71) 101),Z2900,(R Z4044 u91 91)⟩,⟨(R u7 Z1146 7),(R u37 Z2281 37),Z3262,(R u7 Z1146 7)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1210,Z2359,Z3333⟩,⟨Z436,Z1518,(R u121 Z2532 121),Z3824⟩,⟨(R u71 Z746 71),Z1787,Z2796,Z3951⟩,⟨(R Z969 u91 91),Z2060,(R u121 Z2944 121),Z4084⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u57 Z1251 57),Z2379,Z3534⟩,⟨Z485,Z1588,(R (R Z2619 u52 52) u59 59),Z3876⟩,⟨Z800,(R u37 Z1875 37),Z2829,Z4001⟩,⟨Z1032,Z2152,(R u121 Z3138 121),Z4112⟩⟩,⟨⟨Z284,(R (R (R Z1340 u92 92) u94 94) u122 122),Z2424,Z3635⟩,⟨(R (R Z595 u92 92) u108 108),(R (R Z1655 u92 92) u94 94),(R u84 Z2692 84),(R Z3905 u91 91)⟩,⟨Z859,(R u101 Z1934 101),(R (R Z2881 u52 52) u64 64),Z4032⟩,⟨Z1102,(R u60 (R u44 Z2226 44) 60),(R (R Z3209 u94 94) u122 122),Z1102⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z1495 u94 94),(R Z2482 u108 108),Z3755⟩,⟨Z678,Z1728,Z2764,Z3930⟩,⟨(R u84 Z903 84),Z2011,Z2908,(R Z4049 u91 91)⟩,⟨(R u71 Z1163 71),(R u101 Z2304 101),Z3294,(R u71 Z1163 71)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u84 Z1219 84),Z2366,Z3385⟩,⟨Z470,Z1557,(R (R Z2565 u52 52) u58 58),Z3829⟩,⟨Z761,Z1817,Z2800,Z3955⟩,⟨(R u84 Z1008 84),(R u57 Z2074 57),(R u121 Z3039 121),Z4092⟩⟩,⟨⟨(R u84 Z181 84),(R u121 Z1270 121),Z2385,Z3568⟩,⟨Z491,(R Z1600 u91 91),Z2643,Z3880⟩,⟨Z804,(R u101 Z1891 101),Z2839,Z4019⟩,⟨Z1054,(R (R Z2167 u108 108) u122 122),(R u121 Z3149 121),Z4133⟩⟩,⟨⟨Z293,(R u60 (R u28 Z1401 28) 60),Z2434,Z3665⟩,⟨Z599,Z1659,Z2722,Z3912⟩,⟨Z882,(R u101 Z1939 101),Z2887,(R Z4036 u91 91)⟩,⟨(R Z1124 u94 94),(R u44 Z2234 44),(R (R Z3233 u59 59) u64 64),(R Z1124 u94 94)⟩⟩,⟨⟨(R u71 Z365 71),Z1504,(R Z2486 u108 108),Z3763⟩,⟨(R Z699 u94 94),Z1749,Z2780,Z3938⟩,⟨Z907,Z2030,(R u57 Z2926 57),Z4056⟩,⟨(R u71 Z1171 71),(R u101 Z2317 101),Z3304,(R u71 Z1171 71)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2483200 ok2483200)
