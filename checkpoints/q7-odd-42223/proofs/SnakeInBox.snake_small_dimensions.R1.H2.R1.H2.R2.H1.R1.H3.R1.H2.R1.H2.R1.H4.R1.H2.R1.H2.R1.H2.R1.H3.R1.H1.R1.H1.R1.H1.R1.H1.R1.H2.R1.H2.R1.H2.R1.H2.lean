import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2185296 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 102264782405656) (lf 155653) (lf 155653)) (lf 303109) (lf 14564335813) (lf 140203773485287)) (node (node (lf 95118293082253) (lf 131953878499386) (lf 95118293082253) (lf 95118293082253)) (lf 59926672416781) (lf 6241804357) (lf 17114579134)) (node (lf 47832447000599) (lf 106114751766697) (lf 123160135155916) (lf 3211569)) (node (lf 12819112095) (lf 35738356244511) (lf 130857454854342) (lf 3506533))) (node (node (node (lf 873787397950718084) (lf 105563585773596) (lf 873787397950718084) (lf 873787397950718084)) (lf 100616656707747) (lf 1925325) (lf 70926083956785)) (node (node (lf 927837191354318982) (lf 15033983072) (lf 927837191354318982) (lf 927837191354318982)) (lf 6936768500368374268044) (lf 122610110881991) (lf 3449251)) (node (lf 1253401) (lf 417811) (lf 8265145767599913156766) (lf 3326271)) (node (lf 53328528777241) (lf 105015911309487) (lf 15638257833) (lf 3539313))) (node (node (node (lf 13221798021) (lf 123156577386536) (lf 13221798021) (lf 13221798021)) (lf 57727649128487) (lf 15906611405) (lf 974931)) (node (node (lf 14027071633) (lf 1015887) (lf 14027071633) (lf 14027071633)) (lf 16040468655) (lf 14564384921) (lf 3326223)) (node (lf 10404368998033204142098) (lf 104465886920854) (lf 123710025179345) (lf 3293515)) (node (lf 123705863938201) (lf 11806492703664705503264) (lf 1941613) (lf 3506557))) (node (node (node (lf 92918464454789) (lf 12214362166) (lf 92918464454789) (lf 92918464454789)) (lf 1044931881915957384) (lf 15101206733) (lf 8389615707)) (node (node (lf 204821) (lf 16107143280) (lf 204821) (lf 204821)) (lf 62125695672361) (lf 68725987057755) (lf 3277089)) (node (lf 6936696433977169445004) (lf 11585104751532957909018) (lf 7315726405) (lf 3277149)) (node (lf 11208532131) (lf 1630403) (lf 68726792233005) (lf 14362001415)))) (node (node (node (node (lf 286739) (lf 10201194520) (lf 286739) (lf 286739)) (lf 92370051022980) (lf 1044953874766020804) (lf 8855513644349823500462)) (node (node (lf 112711552966797) (lf 13087801408) (lf 112711552966797) (lf 112711552966797)) (lf 11068532859376786243596) (lf 5973254165) (lf 70926889525313)) (node (lf 84023517546408279781031942) (lf 132504104607917) (lf 1826911) (lf 3424565)) (node (lf 14966579355) (lf 34638576148511) (lf 1071984270166769830) (lf 3457383))) (node (node (node (lf 2483101701) (lf 131951865233436) (lf 2483101701) (lf 2483101701)) (lf 127005875314855) (lf 6241787981) (lf 111225898279995991998988336)) (node (node (lf 3288473613) (lf 16107724912) (lf 3288473613) (lf 3288473613)) (lf 8707709976289488437388) (lf 122060287959190) (lf 3178761)) (node (lf 84628054252196339615170568) (lf 3825508373) (lf 70925010329693) (lf 3440961)) (node (lf 53328528744465) (lf 140200551866527) (lf 1908905) (lf 3539315))) (node (node (node (lf 188423) (lf 17047027752) (lf 188423) (lf 188423)) (lf 89462576903014139050622984) (lf 647239) (lf 1007667)) (node (node (lf 82814444134824463330082835) (lf 123159664394326) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12819226791) (lf 15101272217) (lf 3375385)) (node (lf 102814874558611) (lf 104465886920854) (lf 1013431976714764448) (lf 3244369)) (node (lf 106113677861009) (lf 106115691323553) (lf 8389501035) (lf 10201653272))) (node (node (node (lf 92919001391241) (lf 117659958689846) (lf 92919001391241) (lf 92919001391241)) (lf 32438613270563) (lf 123709085556881) (lf 70926889607277)) (node (lf 172037) (lf 62126769446953) (lf 6510321741) (lf 3375401)) (node (lf 8117414157133615890572) (lf 104466222637210) (lf 1603340847951921220) (lf 3342687)) (node (lf 2751766563) (lf 13758931077) (lf 131957302050988) (lf 15435874311)))) (node (node (node (node (lf 1204357) (lf 126454038577176) (lf 1204357) (lf 1204357)) (lf 30239321546787) (lf 1044953874766020744) (lf 1974385)) (node (node (lf 9961593105864873607174) (lf 123158187999296) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 130304007577771) (lf 1531272257321074708) (lf 3187075)) (node (lf 118208171548823) (lf 132503030800529) (lf 12913148743045081579550) (lf 3359031)) (node (lf 1318945) (lf 106115691405487) (lf 7047274537) (lf 3211631))) (node (node (node (lf 2483200005) (lf 100066832859176) (lf 2483200005) (lf 2483200005)) (lf 6715398561535624495238) (lf 5167947789) (lf 132507192074417)) (node (node (lf 3288604689) (lf 2080963) (lf 3288604689) (lf 3288604689)) (lf 4228259887) (lf 6510288983) (lf 3195149)) (node (lf 972865490711134356) (lf 169328146415636) (lf 53332287299617) (lf 3547567)) (node (lf 87046201075363972919820304) (lf 1581121) (lf 7449960547) (lf 3187075))) (node (node (node (lf 1237127) (lf 117659287601196) (lf 1237127) (lf 1237127)) (lf 89464347826477860678565896) (lf 1695943) (lf 13651140118577370775602)) (node (node (lf 1220629) (lf 17047404630) (lf 1220629) (lf 1220629)) (lf 1450033) (lf 8255168603) (lf 3522841)) (node (lf 1286173) (lf 35737953558569) (lf 843875) (lf 3424597)) (node (lf 8264866511433774596240) (lf 869299194305052832) (lf 7584194637) (lf 12214255623))) (node (node (node (lf 6198790635083801870468) (lf 12214829110) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 10994736881380318601250) (lf 16174948497) (lf 14020102025499227553884)) (node (lf 83572884127876) (lf 91882494582086001678942224) (lf 68725987057693) (lf 3195179)) (node (lf 4228128799) (lf 106115557187757) (lf 1603340847951675428) (lf 3473761)) (node (lf 3020234789) (lf 12027736546106338197510) (lf 62129856929895) (lf 1015815)))) (node (node (node (node (lf 1335431) (lf 92369446043676) (lf 1335431) (lf 1335431)) (lf 56628540137507) (lf 876611) (lf 62129856913489)) (node (node (lf 1302663) (lf 17047224384) (lf 1302663) (lf 1302663)) (lf 130303739125901) (lf 103367511432038939215151174) (lf 3285391)) (node (lf 118209782210711) (lf 8855301943827497287824) (lf 140202833862815) (lf 3522871)) (node (lf 53328528793625) (lf 106115691372703) (lf 16175145191) (lf 3408241))) (node (node (node (lf 13221568645) (lf 13087604776) (lf 13221568645) (lf 13221568645)) (lf 1384489) (lf 14832771277) (lf 1085498367650955440)) (node (node (lf 11879456909) (lf 15034081376) (lf 11879456909) (lf 11879456909)) (lf 7449468967) (lf 15101272279) (lf 3211535)) (node (lf 1269787) (lf 93694038668630720082395158) (lf 106390194929471083827036192) (lf 3162443)) (node (lf 106113677910169) (lf 70922862534705) (lf 16040960235) (lf 3391869))) (node (node (node (lf 22541666164741) (lf 11543740460) (lf 22541666164741) (lf 22541666164741)) (lf 128104984289447) (lf 62128917192781) (lf 1684411688424226870)) (node (node (lf 172051) (lf 17047486560) (lf 172051) (lf 172051)) (lf 62125695688745) (lf 14967070875) (lf 3490077)) (node (lf 88521223397517) (lf 3825541145) (lf 6913024035) (lf 3359063)) (node (lf 2885984291) (lf 581699) (lf 62129722466349) (lf 12885426183))) (node (node (node (lf 9887797112474236461060) (lf 13893058618) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 129205167038635) (lf 679955) (lf 1711438235534458972)) (node (lf 30238247673875) (lf 132503030849709) (lf 68725718491165) (lf 3440941)) (node (lf 6375596055) (lf 103916332482716) (lf 108203214782563847118798886) (lf 3375461)) (node (lf 335909) (lf 15638077639) (lf 140203907735787) (lf 85772107743256))))) (node (node (node (node (node (lf 286725) (lf 105563317338136) (lf 286725) (lf 286725)) (lf 95119098552483) (lf 15637979273) (lf 140203773485231)) (node (node (lf 112710479126669) (lf 12483264570) (lf 112710479126669) (lf 112710479126669)) (lf 11068262641749675245580) (lf 6241804309) (lf 140203706269886)) (node (lf 47832446984211) (lf 97318390276241) (lf 123160135155868) (lf 3309873)) (node (lf 14966595743) (lf 35738356211759) (lf 130857454854310) (lf 3539301))) (node (node (node (lf 1089541) (lf 117658213859356) (lf 1089541) (lf 1089541)) (lf 127004935774371) (lf 1925339) (lf 111225898279995991999184976)) (node (node (lf 1187857) (lf 15435874371) (lf 1187857) (lf 1187857)) (lf 8707655931444491223180) (lf 122610110881943) (lf 3482023)) (node (lf 18143619768329) (lf 3959873587) (lf 9371954918371161129118) (lf 3350935)) (node (lf 35736342732817) (lf 105015911309471) (lf 1974505) (lf 3359091))) (node (node (node (lf 7231862348606289805445) (lf 126455112319016) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 57728185999399) (lf 14832738445) (lf 974899)) (node (node (lf 14027202705) (lf 1695868) (lf 14027202705) (lf 14027202705)) (lf 11745452199) (lf 14564384921) (lf 3358995)) (node (lf 10404369013426501156891) (lf 12752183462) (lf 123710025179297) (lf 3342667)) (node (lf 106113677893777) (lf 96718788228421268019740704) (lf 7584194667) (lf 3539325))) (node (node (node (lf 9731907717) (lf 13087719478) (lf 9731907717) (lf 9731907717)) (lf 1044931881915941000) (lf 16174948557) (lf 8389615675)) (node (node (lf 1946329093) (lf 17047617648) (lf 1946329093) (lf 1946329093)) (lf 35737416605713) (lf 8389369947) (lf 3359011)) (node (lf 8117288054694580748428) (lf 105015911211163) (lf 7315726373) (lf 3211615)) (node (lf 11476983971) (lf 1613893) (lf 132507057873069) (lf 14362402902)))) (node (node (node (node (lf 548899) (lf 13892780056) (lf 548899) (lf 548899)) (lf 94569074278532) (lf 972891882010476680) (lf 9372026984762365821102)) (node (node (lf 385041) (lf 12885549120) (lf 385041) (lf 385041)) (lf 97318390292645) (lf 6241689621) (lf 70926889394241)) (node (lf 100615582834835) (lf 132503030833297) (lf 53332690034775) (lf 3473717)) (node (lf 12819095703) (lf 11732417495893935505438) (lf 130857387475110) (lf 3506535))) (node (node (node (lf 4630585349) (lf 10469998620) (lf 4630585349) (lf 4630585349)) (lf 100617059360931) (lf 5436448781) (lf 111225898279995991730552880)) (node (node (lf 2214731785) (lf 1015875) (lf 2214731785) (lf 2214731785)) (lf 1433647) (lf 118761685827734) (lf 3211529)) (node (lf 84628054252200188107194376) (lf 169328549183524) (lf 53332690051105) (lf 3473729)) (node (lf 53330676293657) (lf 140200551833775) (lf 1925227) (lf 3228023))) (node (node (node (lf 319495) (lf 100067101294636) (lf 319495) (lf 319495)) (lf 89464347826477860678582308) (lf 778319) (lf 811091)) (node (node (lf 10134659219) (lf 126458199326806) (lf 10134659219) (lf 10134659219)) (lf 16040452263) (lf 1777817) (lf 3408153)) (node (lf 120409073885339) (lf 4362543159) (lf 1013431976714698912) (lf 3293521)) (node (lf 123705863905425) (lf 869299194305052832) (lf 7315742765) (lf 11274616839))) (node (node (node (lf 10268844169) (lf 123157516910646) (lf 10268844169) (lf 10268844169)) (lf 58826892337187) (lf 132505178579089) (lf 70926889607261)) (node (lf 86321931657363) (lf 62125695639569) (lf 8389402717) (lf 3408169)) (node (lf 1302559) (lf 855787295844155546) (lf 1603340847951921188) (lf 3375457)) (node (lf 2751766563) (lf 112163408068740) (lf 130307833036972) (lf 15436144742)))) (node (node (node (node (lf 1335429) (lf 131951596797976) (lf 1335429) (lf 1335429)) (lf 56627600613411) (lf 1044953874766004360) (lf 70926084202605)) (node (node (lf 1187975) (lf 126456722931776) (lf 1187975) (lf 1187975)) (lf 103915460059301) (lf 1531274456344330260) (lf 3195139)) (node (lf 118209782161559) (lf 132504104607889) (lf 140202833862875) (lf 3408183)) (node (lf 18144022470681) (lf 106115691405471) (lf 62129454243881) (lf 3285391))) (node (node (node (lf 4630814725) (lf 102265856147496) (lf 4630814725) (lf 4630814725)) (lf 8486285992611741450374) (lf 7315628109) (lf 1085498367919587536)) (node (node (lf 5436088337) (lf 14362001487) (lf 5436088337) (lf 5436088337)) (lf 7449485359) (lf 5973401625) (lf 3244301)) (node (lf 972861642219094152) (lf 169328549068820) (lf 106390194929471084095537232) (lf 3211591)) (node (lf 88521357631641) (lf 35738356162593) (lf 8255299691) (lf 3219847))) (node (node (node (lf 1368199) (lf 123156845821996) (lf 1368199) (lf 1368199)) (lf 92919941079177) (lf 1827023) (lf 7986798679)) (node (node (lf 15944596496403) (lf 126458870415456) (lf 15944596496403) (lf 15944596496403)) (lf 35737416622125) (lf 6376087579) (lf 3195163)) (node (lf 10478164982626875818004) (lf 31339772715033) (lf 876643) (lf 3473749)) (node (lf 8265006124671624773776) (lf 106115624206496) (lf 7584194605) (lf 12214919222))) (node (node (node (lf 24740957888517) (lf 17047142454) (lf 24740957888517) (lf 24740957888517)) (lf 102816082665643) (lf 8855446076609906966672) (lf 1711438235534573676)) (node (lf 85771907383428) (lf 91882494649641645356941328) (lf 8389369933) (lf 3309867)) (node (lf 4228112411) (lf 106115557187741) (lf 1892455) (lf 3490145)) (node (lf 24741763391493) (lf 15503909063) (lf 62129856897071) (lf 1106044)))) (node (node (node (node (lf 1335443) (lf 94568469331996) (lf 1335443) (lf 1335443)) (lf 56628540203047) (lf 12175328519692063703106) (lf 62129856716849)) (node (node (lf 1433735) (lf 14362001475) (lf 1433735) (lf 1433735)) (lf 130304007577765) (lf 103367511432038939215151126) (lf 3293443)) (node (lf 6715326495144419672198) (lf 450611) (lf 140202699612375) (lf 3359035)) (node (lf 53330676293663) (lf 140200686117047) (lf 132506789404841) (lf 3441009))) (node (node (node (lf 11074117765) (lf 11274936360) (lf 11074117765) (lf 11074117765)) (lf 26940786663461) (lf 15906513101) (lf 1085497268139327664)) (node (node (lf 10805715081) (lf 15435874383) (lf 10805715081) (lf 10805715081)) (lf 7449600047) (lf 15101272279) (lf 3244303)) (node (lf 32437673631771) (lf 93696104730989123407855654) (lf 106390194929469984315408416) (lf 3195211)) (node (lf 123708011454623) (lf 11806208975238511067168) (lf 15906726059) (lf 3416479))) (node (node (node (lf 22541666230281) (lf 17047060524) (lf 22541666230281) (lf 22541666230281)) (lf 1044931881915957412) (lf 62128917192721) (lf 1908953)) (node (node (lf 1946361877) (lf 131956831289446) (lf 1946361877) (lf 1946361877)) (lf 62126769446959) (lf 122060556427418) (lf 3522845)) (node (lf 121506840682651) (lf 35737953443865) (lf 7047241797) (lf 3408215)) (node (lf 2886000675) (lf 680003) (lf 8389501005) (lf 12886007872))) (node (node (node (lf 9887797121270329483268) (lf 117660227125306) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 129205167055019) (lf 6107619411) (lf 140203773386943)) (node (lf 47830433718291) (lf 106114751783081) (lf 105181121531399715726917660) (lf 3457325)) (node (lf 6375858207) (lf 1564735) (lf 108203214755541699262988326) (lf 3391845)) (node (lf 2751766533) (lf 15638143175) (lf 140203907735783) (lf 92369177608216))))) (node (node (node (node (node (lf 548869) (lf 10201096216) (lf 548869) (lf 548869)) (lf 95119098552453) (lf 14564335753) (lf 140203773452463)) (node (node (lf 112711552868493) (lf 17047175226) (lf 112711552868493) (lf 112711552868493)) (lf 11068532859376786292772) (lf 5570600981) (lf 140203706269886)) (node (lf 47832447049751) (lf 132503030833321) (lf 121510666272924) (lf 3375413)) (node (lf 10671579287) (lf 35738356211743) (lf 1071984270166769830) (lf 3359079))) (node (node (node (lf 872488965) (lf 123155772080156) (lf 872488965) (lf 872488965)) (lf 100617059377319) (lf 1053962173398220994) (lf 111225898279995991999184944)) (node (node (lf 1140957193) (lf 15436636262) (lf 1140957193) (lf 1140957193)) (lf 8707709976289488486540) (lf 119311441649815) (lf 3514795)) (node (lf 84628054144109948558278664) (lf 3959840803) (lf 9371950412022486253726) (lf 3375425)) (node (lf 53330676293661) (lf 140200551866551) (lf 16175145129) (lf 3424627))) (node (node (node (lf 1105927) (lf 131952670539816) (lf 1105927) (lf 1105927)) (lf 57727112241161) (lf 8707854109071898083468) (lf 1007715)) (node (node (lf 7674638256168252833928) (lf 2080847) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12819226795) (lf 1843417) (lf 3211543)) (node (lf 10404369013426501148690) (lf 12752183446) (lf 123709622460577) (lf 3178833)) (node (lf 123705863938193) (lf 11806492703664302850080) (lf 68727060930667) (lf 3383707))) (node (node (node (lf 10268778629) (lf 12214460470) (lf 10268778629) (lf 10268778629)) (lf 1400875) (lf 14027432081) (lf 8255266875)) (node (node (lf 1946329093) (lf 2080892) (lf 1946329093) (lf 1946329093)) (lf 62126769446957) (lf 6241869853) (lf 3211559)) (node (lf 8117414157133615939732) (lf 855787295844155546) (lf 7046996005) (lf 3277151)) (node (lf 93469629776035) (lf 630853) (lf 132507057627309) (lf 15033171975)))) (node (node (node (node (lf 9518817198302440767492) (lf 117657945423896) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 94569275629700) (lf 1044949476048404616) (lf 9372026984762097385646)) (node (node (lf 385055) (lf 13893107776) (lf 385055) (lf 385055)) (lf 103915728511147) (lf 1531274456747098180) (lf 70926084087873)) (node (lf 118207768879251) (lf 106114751733905) (lf 53332690001951) (lf 3506485)) (node (lf 14966579351) (lf 11732412989545260630046) (lf 1908841) (lf 3539303))) (node (node (node (lf 2483134469) (lf 17046929436) (lf 2483134469) (lf 2483134469)) (lf 127005875298467) (lf 6241755205) (lf 111225898279994892218925104)) (node (node (lf 3288473609) (lf 1597564) (lf 3288473609) (lf 3288473609)) (lf 3288719403) (lf 122060220711062) (lf 3227913)) (node (lf 720660063086346376) (lf 169328549183508) (lf 53332555735073) (lf 3506497)) (node (lf 53330676293649) (lf 140200551833759) (lf 7449976939) (lf 3252619))) (node (node (node (lf 581639) (lf 102266124582956) (lf 581639) (lf 581639)) (lf 89464347790445215167578120) (lf 909391) (lf 811059)) (node (node (lf 10403111059) (lf 131955757547606) (lf 10403111059) (lf 10403111059)) (lf 16040583343) (lf 1794139) (lf 3424537)) (node (lf 102815008776339) (lf 3825655849) (lf 1013431976446263456) (lf 3375445)) (node (lf 123708011454617) (lf 106115624304816) (lf 68726792478765) (lf 11275395112))) (node (node (node (lf 11342585993) (lf 126456051843126) (lf 11342585993) (lf 11342585993)) (lf 58827831877675) (lf 16175079633) (lf 68727732019293)) (node (lf 86321931657349) (lf 62126769446929) (lf 6510321693) (lf 3457321)) (node (lf 2214846491) (lf 103366643761306) (lf 1603338648525766692) (lf 3408225)) (node (lf 3020202019) (lf 1630279) (lf 131957301805228) (lf 16107044871)))) (node (node (node (node (lf 1597573) (lf 10201563160) (lf 1597573) (lf 1597573)) (lf 30239724216359) (lf 630851) (lf 62129856946257)) (node (node (lf 1302673) (lf 131954281152576) (lf 1302673) (lf 1302673)) (lf 95119232770189) (lf 1531274456746983444) (lf 3227907)) (node (lf 100615985488019) (lf 7084346957107568115856) (lf 140202833862871) (lf 3424567)) (node (lf 35736342749213) (lf 140200686117051) (lf 7584161833) (lf 3309935))) (node (node (node (lf 10000343173) (lf 105564391079976) (lf 10000343173) (lf 10000343173)) (lf 8486322024707362447494) (lf 7315496973) (lf 1085498367919587504)) (node (node (lf 5436219409) (lf 14362992726) (lf 5436219409) (lf 5436219409)) (lf 4228243499) (lf 53332287348761) (lf 3326221)) (node (lf 972865490711134344) (lf 1499191) (lf 106389051217826615441096736) (lf 3227975)) (node (lf 106113677910173) (lf 70922862583841) (lf 7449960491) (lf 3277179))) (node (node (node (lf 1630343) (lf 126455380754476) (lf 1630343) (lf 1630343)) (lf 128104447402149) (lf 1958095) (lf 7986798647)) (node (node (lf 1946329107) (lf 131956428636256) (lf 1946329107) (lf 1946329107)) (lf 62125695688749) (lf 14967087323) (lf 3277083)) (node (lf 10478164982626875768844) (lf 4362543145) (lf 811043) (lf 3490133)) (node (lf 1335331) (lf 106115489988768) (lf 68727060930637) (lf 12482723847))) (node (node (node (lf 42334217674757) (lf 105565599039546) (lf 42334217674757) (lf 42334217674757)) (lf 129204361732267) (lf 712787) (lf 1711438235534573660)) (node (lf 85772108734596) (lf 97318524526761) (lf 6241755165) (lf 3375405)) (node (lf 6375596059) (lf 103916399599773) (lf 61029808136231) (lf 3514795)) (node (lf 3020234789) (lf 8486466157489704943750) (lf 13503521126143666798638) (lf 2080775)))) (node (node (node (node (lf 1597587) (lf 100066027552796) (lf 1597587) (lf 1597587)) (lf 88859811084653856798556166) (lf 1679555) (lf 70926084186193)) (node (node (lf 1433759) (lf 14362894422) (lf 1433759) (lf 1433759)) (lf 130304812884133) (lf 103367511405016791359471638) (lf 3326211)) (node (lf 7895918115861830975622) (lf 483379) (lf 140202699612319) (lf 3277119)) (node (lf 18143888220177) (lf 140200686117039) (lf 1908967) (lf 3457393))) (node (node (node (lf 11074183301) (lf 13892911144) (lf 11074183301) (lf 11074183301)) (lf 22542605918217) (lf 14832738501) (lf 1007735)) (node (node (lf 11879456905) (lf 16107044943) (lf 11879456905) (lf 11879456905)) (lf 11879702695) (lf 123709622509721) (lf 3260687)) (node (lf 32437539397651) (lf 93696104730989123407855638) (lf 123710025212121) (lf 3244363)) (node (lf 88521223381137) (lf 11806492703664705568816) (lf 16040943787) (lf 3441021))) (node (node (node (lf 9739988966106397196292) (lf 102266795671606) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 8560081976655523119240) (lf 12396644407632502292496) (lf 1900760)) (node (node (lf 1946361877) (lf 15436054630) (lf 1946361877) (lf 1946361877)) (lf 35737416605737) (lf 1810525) (lf 3178785)) (node (lf 103914386186389) (lf 1531963) (lf 7315677253) (lf 3490135)) (node (lf 6644129827) (lf 811075) (lf 8389500973) (lf 1105987))) (node (node (node (lf 86321394720901) (lf 123157785346106) (lf 86321394720901) (lf 86321394720901)) (lf 1053937981860438178) (lf 5839151123) (lf 17114710238)) (node (lf 30238650343447) (lf 132503030849705) (lf 123709890977949) (lf 3522861)) (node (lf 10805829787) (lf 35738356244535) (lf 108203214782563297027211302) (lf 3424613)) (node (lf 3020201989) (lf 14564253833) (lf 132507192058031) (lf 94568200896536))))) (node (node (node (node (node (lf 286727) (lf 13087473688) (lf 286727) (lf 286727)) (lf 94569275629730) (lf 15638077577) (lf 9372026984762366017742)) (node (node (lf 95118293049477) (lf 12885450816) (lf 95118293049477) (lf 95118293049477)) (lf 11068532859376786292748) (lf 6241853509) (lf 70926889525345)) (node (lf 84023517438318590189256710) (lf 106114751766673) (lf 123160135041180) (lf 3391797)) (node (lf 12819095707) (lf 34638576148527) (lf 127558852591782) (lf 3408231))) (node (node (node (lf 1409359877) (lf 126454307012636) (lf 1409359877) (lf 1409359877)) (lf 127005338443943) (lf 1679437) (lf 111225344864161882050265136)) (node (node (lf 2214731789) (lf 16107044931) (lf 2214731789) (lf 2214731789)) (lf 8707709974640019669132) (lf 122060287959238) (lf 3547567)) (node (lf 84628054252200188107210772) (lf 3825623061) (lf 1843297) (lf 3408193)) (node (lf 35736342700049) (lf 140200551866543) (lf 16175145129) (lf 3473779))) (node (node (node (lf 73735) (lf 11275305000) (lf 73735) (lf 73735)) (lf 57727112224777) (lf 663631) (lf 1007699)) (node (node (lf 1543675923) (lf 2080975) (lf 1543675923) (lf 1543675923)) (lf 16040452267) (lf 15101272217) (lf 3227927)) (node (lf 102815008792731) (lf 12282282134) (lf 1013431976714764496) (lf 3211601)) (node (lf 123708011454621) (lf 106115691421873) (lf 62129722712109) (lf 10200743943))) (node (node (node (lf 11342520453) (lf 13893025846) (lf 11342520453) (lf 11342520453)) (lf 32438747504683) (lf 132506252353741) (lf 13946297033705294348346)) (node (lf 237589) (lf 35737416572945) (lf 68725718605853) (lf 3227943)) (node (lf 8117414157133615939724) (lf 104466222637226) (lf 7315431461) (lf 3318163)) (node (lf 1351717) (lf 565253) (lf 131957302051020) (lf 15033491552)))) (node (node (node (node (lf 1106053) (lf 123155503644696) (lf 1106053) (lf 1106053)) (lf 1368103) (lf 1044953874094915720) (lf 9372022478413690945710)) (node (node (lf 647215) (lf 117660629778496) (lf 647215) (lf 647215)) (lf 97318390292621) (lf 1531274456747098132) (lf 3162371)) (node (lf 100615985504407) (lf 132504104607913) (lf 12913153249393756454942) (lf 3522869)) (node (lf 14966841503) (lf 106115691405495) (lf 7584161895) (lf 3359083))) (node (node (node (lf 4630618117) (lf 94569274638376) (lf 4630618117) (lf 4630618117)) (lf 127005875364007) (lf 7315497029) (lf 132507192107217)) (node (node (lf 5435957257) (lf 2080835) (lf 5435957257) (lf 5435957257)) (lf 3288719399) (lf 1777753) (lf 3178765)) (node (lf 7969714099905612644488) (lf 1387139474911428628) (lf 70925010313249) (lf 3522881)) (node (lf 87046200935750735069642768) (lf 9371810785588483047582) (lf 7315742763) (lf 3449251))) (node (node (node (lf 1122439) (lf 105564659515436) (lf 1122439) (lf 1122439)) (lf 89464347826474012186542088) (lf 1712335) (lf 679987)) (node (node (lf 84672462880915) (lf 14362312790) (lf 84672462880915) (lf 84672462880915)) (lf 8781505959783715651750) (lf 6376104027) (lf 3490073)) (node (lf 981871590655615122) (lf 3825655833) (lf 1013430876934635680) (lf 3391829)) (node (lf 123708011454609) (lf 106115624304800) (lf 8389533805) (lf 11543830572))) (node (node (node (lf 11342651529) (lf 131953610063926) (lf 11342651529) (lf 11342651529)) (lf 10994520702001000833058) (lf 15101206673) (lf 70926889492573)) (node (lf 85772108734610) (lf 91880723694654925561987088) (lf 68725987057741) (lf 3522857)) (node (lf 2214846487) (lf 104466155389082) (lf 1603340847549022244) (lf 3440993)) (node (lf 303139) (lf 12027664488512300269574) (lf 1957999) (lf 16107233392)))) (node (node (node (node (lf 1204359) (lf 17046896664) (lf 1204359) (lf 1204359)) (lf 56628540153895) (lf 876621) (lf 62129856946225)) (node (node (lf 1433745) (lf 12885917760) (lf 1433745) (lf 1433745)) (lf 130303739125925) (lf 1761367) (lf 3252619)) (node (lf 118209782145171) (lf 8855234388183685070992) (lf 123710025162911) (lf 3506487)) (node (lf 35736342749209) (lf 106115691372719) (lf 16175145191) (lf 3375473))) (node (node (node (lf 11074084997) (lf 11274838056) (lf 11074084997) (lf 11074084997)) (lf 8486322024707295297670) (lf 14027432133) (lf 1085498367919390896)) (node (node (lf 10805715085) (lf 15033172047) (lf 10805715085) (lf 10805715085)) (lf 4228243495) (lf 6510288921) (lf 3162383)) (node (lf 972865490711117960) (lf 34638307581975) (lf 106390194929471084095537184) (lf 3342663)) (node (lf 123705863954589) (lf 35737953509409) (lf 109412288176133265261609002) (lf 3375485))) (node (node (node (lf 1122313) (lf 131952938975276) (lf 1122313) (lf 1122313)) (lf 97318121824393) (lf 1712209) (lf 7986667575)) (node (node (lf 1946329107) (lf 15033401440) (lf 1946329107) (lf 1946329107)) (lf 35737416622121) (lf 14832853147) (lf 3326235)) (node (lf 88521223397525) (lf 4362543129) (lf 7181492323) (lf 3539285)) (node (lf 2617548835) (lf 565315) (lf 68727060930605) (lf 12483354682))) (node (node (node (lf 42334217805837) (lf 12482895930) (lf 42334217805837) (lf 42334217805837)) (lf 102815948431523) (lf 745555) (lf 1711436586065690716)) (node (lf 1237015) (lf 106114751783085) (lf 8389369885) (lf 3391789)) (node (lf 4228112407) (lf 106115557073053) (lf 108203214782563847118798918) (lf 3539297)) (node (lf 2751766533) (lf 14564335815) (lf 13503516619794991923246) (lf 2080903)))) (node (node (node (node (lf 1597603) (lf 102265050841116) (lf 1597603) (lf 1597603)) (lf 88859811120685952352403462) (lf 1794253) (lf 62129722499121)) (node (node (lf 1695903) (lf 15033172035) (lf 1695903) (lf 1695903)) (lf 130303739076749) (lf 103367511432038389123694614) (lf 3350935)) (node (lf 7896026205551422750854) (lf 417827) (lf 140202699579551) (lf 3309887)) (node (lf 35736342732825) (lf 140200686117023) (lf 15638257833) (lf 3482023))) (node (node (node (lf 13221666949) (lf 117659019165736) (lf 13221666949) (lf 13221666949)) (lf 57727112241189) (lf 15906480325) (lf 974947)) (node (node (lf 11879587985) (lf 16107823216) (lf 11879587985) (lf 11879587985)) (lf 12819243183) (lf 1777879) (lf 3293455)) (node (lf 50031738724379) (lf 93696104703966975552176150) (lf 123710025212113) (lf 3260747)) (node (lf 106113677893785) (lf 11806492703664705568800) (lf 130857723322538) (lf 3473789))) (node (node (node (lf 9740061023700435124228) (lf 105565330604086) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1044928033423917192) (lf 12396716465226540220432) (lf 8389615723)) (node (node (lf 1677893637) (lf 17047535718) (lf 1677893637) (lf 1677893637)) (lf 26941055115281) (lf 6510321755) (lf 3244321)) (node (lf 121508719730837) (lf 11585104751532957909034) (lf 6644342821) (lf 3539287)) (node (lf 87650737709102135901454371) (lf 1614019) (lf 7315497005) (lf 1105999))) (node (node (node (lf 95117487743109) (lf 126456320278586) (lf 95117487743109) (lf 95117487743109)) (lf 1417261) (lf 6241853523) (lf 17114710206)) (node (lf 47830836387863) (lf 132504104607919) (lf 123709890863261) (lf 3178801)) (node (lf 10805829783) (lf 35738356244527) (lf 131407277777095) (lf 3457381)) (node (lf 368677) (lf 15637995657) (lf 140203907735727) (lf 100065759117336))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcf2473c2e50779 0x14341c2849b0c9e 0x17cc2bc48e9820a 0x8a413048eb8436) (w 0x6dc050459b8b36 0xd8c15241b7838a 0x1ec437f436386ea 0x1eec38346ff8d6e)) (q (w 0x23be331867291db 0x8da478c6a10e11 0x23ce130826303c2 0x1cf2282c4230a09) (w 0x3420d86950f5a 0x23de3dd874e91eb 0xcb2397c6a70e5d 0x1e7c3bf48f98636))) (q (q (w 0x15ac47ec70b11f7 0x3434b869491ff 0x1ae234bc6b30d2b 0x3404886930f66) (w 0x240e3d787289203 0x1c94482c7c50e21 0x24263e28784920f 0x24362bc890b8ef2)) (q (w 0x15440fa82170ad6 0x1eec3dc490f8caa 0x19d4489c7271223 0x244c1df4915877e) (w 0x24560d58914922f 0xcb248cc0570189 0x13242a6491b863a 0x1a943aa491d8396)))) (q (q (q (w 0x248647887bc923f 0x248e18e8677065a 0xcaa492c357077d 0x24a618e892783f2) (w 0x19e2495c31b0675 0x384196492d8ace 0x28403488f2925f 0x282479c39f061e)) (q (w 0x282498c1bb039e 0x7fc19549338386 0x24de0f8832a926b 0x1a7e048869f0d81) (w 0x20415446c18e6e 0x24ee0a383689273 0x17c35b87b10d51 0x1e8c32846a98122))) (q (q (w 0x23ce1cd88f2927b 0x123449fc91f0e19 0x19242b185610656 0x12322b1c6750cf2) (w 0x1c243a8832b0aca 0x158e2b187bd0d42 0x1e8c4a0c7c50f6d 0x1a023d1c6510cea)) (q (w 0x1eec36549438736 0x4a4383c707128b 0x1c3e353870e928f 0x1c524a4c2290b0d) (w 0x69429b47158f5e 0x1a9c38c494b89da 0x253648887988e33 0x253e3dc87bb0ed9))))) (q (q (q (q (w 0x1cb43b9c7750ee5 0x254e48983c492a3 0x255609c80f7019d 0x255e1bd85090d01) (w 0x255619e895506c1 0xd0c1a3818b0239 0x256e0c6868092b3 0x106c35c87b30e75)) (q (w 0x17cc2f8895d8122 0x1c443e286c892bf 0x1e5a4b1c12712c3 0x6240a747978f8a) (w 0x259e48286e892cb 0x258e07b8963067d 0x1bc24b4c7af0ef9 0x23b439346f18f66))) (q (q (w 0x213c187885692d7 0xc04182889492db 0x1ebc37c496d92da 0x1eec37b496f8e12) (w 0x1b4e3d986d28def 0x12424b8c4f70ced 0x13c40aa497388ea 0x103c21b83ea92eb)) (q (w 0xe541b444378822 0x25e63dd877a92ef 0xbec050497b8f32 0x1bee3cf86fa92fb) (w 0x1a9c36d497f8f7e 0x2606351870a8db7 0xafc4c1c1810141 0x261e1c980a0930b)))) (q (q (q (w 0x103a4c4c8fd0ad9 0x19fa4c5c3df07c2 0x132409a498d8736 0x1e7c3df498f839a) (w 0x124c32386749323 0x265633186749327 0x19fa4cbc3f30955 0xeb41a249998bf6)) (q (w 0x267618282629337 0x267e1e2896b0665 0x2824d0c96b0789 0x24fc19849a3858a) (w 0x269e265865c934b 0x2824d4c93f0921 0xe3c1a249ab844a 0x1e163cb8784935b))) (q (q (w 0x1e5e13081e104c5 0x26be1ce839f0141 0x11842a749b1879e 0xf061bd83c09367) (w 0xa0c14485af04e1 0x26de2d489a6936b 0x2824dcc3a50689 0x6044d149bb85ea)) (q (w 0x6060be836906da 0xda24c3c391130d 0xdb24d1c1470746 0x145434049bd84ee) (w 0xe9c1d480a0937f 0x1b6635286d89383 0x106a4e1c3a106cd 0x524067473b8e76)))))) (q (q (q (q (q (w 0x270e13989c2819f 0x268e4e189a30141 0x264a4e2c6490ce9 0x1a8435287bd0eaa) (w 0x1d42352c7090e1a 0x271e3de89938f5e 0x192432786750926 0x2242352c6a50662)) (q (w 0x1a924e4c1bf0382 0x23f419546a589d6 0x1914324856d1397 0x273e23a849a939b) (w 0x182c16682c706cd 0x248433949d18b72 0x275618e833113a7 0x275e176845b0c59))) (q (q (w 0x15aa4ecc7b30d25 0xc7419549db8aa2 0x277e089899693bb 0x1a4634887390835) (w 0x1ce605f82c10141 0x2824f0c4710141 0x2824f1c31305fe 0x250438d42fd85fa)) (q (w 0x279608780a09283 0x282088c1110951 0x1c724f3c183017e 0xe344f4c6bd0f26) (w 0xc341e949eb8122 0x4c10649ed8392 0x1f143ac4207840e 0x27be0708332841b)))) (q (q (q (w 0x27c61e9851913c5 0x27ce2c882170495 0x15ac4fac6450ce5 0x1dee3bd87b913ef) (w 0x27e6024804b067d 0xdf433989130779 0xe7c49949138cc6 0x24ce1bb83cd07aa)) (q (w 0x7e442a859f105d 0x15a42b8855103fe 0x85c19d49fb8b1a 0x44c1a349fd8caa) (w 0x280618e893693ff 0x1dfc33b86450ad5 0x1c2c35086a30f7a 0x240c36646a18e12))) (q (q (w 0x1b3e3ba86ce8e13 0x240e10a83870675 0x1a6620d86990e7d 0xd0a0f9c1f304a1) (w 0x169c31d473f8442 0x281607084909407 0xd0a503c1130689 0xba41e24a0986f6)) (q (w 0x15b432584909417 0x15442e9856a941b 0x12dc0d58126941f 0x284e02b82509423) (w 0x12aa295c52b024d 0x25e43754a158226 0x25164a2874e942f 0x161a39ec73d0835))))) (q (q (q (q (w 0x14ea50cc20f07da 0xdec1a24a1b92a2 0x287e1148342943b 0x4ca351c6a30dd9) (w 0x23f41984a218226 0x289635c80909447 0x1b42513c3571131 0x1ebc36646a78d4e)) (q (w 0x1b462e786728d9b 0x19c43bfc9910efd 0x1bfe37f80909323 0xbdc05042ef85de) (w 0x51c1b24a29860e 0xcf2515c39306cb 0x238a516c1010cae 0x271c2474a2f8b9e))) (q (q (w 0x1bb2519c6771463 0x193c24746ed9302 0xcca51ac32f1303 0xc6c1974a3786ae) (w 0x240251dc1f91473 0xcaa51ec0fd01f2 0x191c2474a3f8636 0x290e262865c9483)) (q (w 0x241c5164a458b46 0x291e275848e920f 0x103a524c5f111e9 0x292e26585a900de) (w 0x19dc526c77f0ad5 0x19d2527c6490c9a 0x12b2528ca47138e 0x260a529c4a907fa)))) (q (q (q (w 0x260e1a383450592 0xcb252ac31b067d 0x265a52bc12b0e0e 0x1eec3bd4a59897e) (w 0x27cc50b856a8ef7 0x94250bc5510b22 0x295a52dc1f90b2a 0x106a52ec4b701c2)) (q (w 0x169432e47438e86 0x298649f848e94bf 0x12ec2544a63865a 0x234432b887294cb) (w 0x237c32a887294cf 0x29ae2fd858094d3 0x1d543ba87c10cf1 0x13ac537c48d14db))) (q (q (w 0x173c34384750962 0x13ac3dc867894e3 0x16a4037841294e7 0x1eb43564a758996) (w 0x29de2e786788d5b 0x104c10780570499 0x1544449859d0b06 0x1ef43d7877d0ad6)) (q (w 0x29d441a81f914ee 0x173c07088030996 0x29de5368a46849b 0x189422b85ef049a) (w 0x1eec37587990c5a 0x173c168868714e6 0x38453b4a7989d6 0x3dc24e4a7b89d6))))))) (q (q (q (q (q (q (w 0x19c40c8863d026a 0x1d643b687c10a76 0x1d543e287bb0eea 0x160a53ec74d0e9e) (w 0x6cc0508739057a 0x34407381371042 0x30c1f68a7d148e 0x29d4525806f08ae)) (q (w 0x20d453d88030996 0x16342c785951126 0x11d425884eb14f2 0x173c34387db111a) (w 0x224444a8a7107c6 0x142433e889894e3 0x14cc31185ef14f3 0x29cc3dd876d0f32))) (q (q (w 0x29ee27585cf0d0e 0x8a413083fd0b0d 0x200c1a7885f14fb 0x217a53fc65d134e) (w 0x1a041bd83a5145a 0x142443a86491132 0x1f0429989950ce2 0x1eec3ba87110eda)) (q (w 0x1d343a787550f8a 0x26dc40180e1148e 0x1654449883514fe 0x1a1c53d858d0b1e) (w 0x1c4627584750b9e 0x1c423a7c1910a75 0x1c46448889514e2 0x291c24683e30499)))) (q (q (q (w 0x29cc3dd86eb09d6 0x217a126c6870b9e 0x29d41d288030202 0x7e41f1867f106a) (w 0x273c2b585691132 0x19c443a863d0c8a 0x1dd43e08781132a 0x1eec3ad824d0eaa)) (q (w 0x186430d8a7914e6 0x173c34384b10bde 0x936275847508ae 0x1ae424c850d0121) (w 0x1a4c20487b307da 0x1554449800d0b3a 0x15ac16c863f0aa2 0x20d42ca81f90c4a))) (q (q (w 0xf8c40184cb136e 0x123407080d901d2 0x1e643a8877d148e 0x1f143dd87af0eb2) (w 0x1f643db87b90f7a 0x173c343888b110e 0x93433c84eb08ea 0x115c2e786870962)) (q (w 0x32126c4eb08b6 0x1c4230cc7b10d1e 0x22442588895049a 0x2040de8168849b) (w 0x11ec28584988d1f 0x17ec2cc858288f7 0x1c4618e83308d73 0x1d46188806d04c1))))) (q (q (q (q (w 0x80c111827703c9 0x80c13b82a08447 0x1d662de827c8eab 0x1df607b85090951) (w 0x298a3dcc9cf1199 0x140a3ddc6430c82 0x160a281c507083e 0x1272113c2270c0a)) (q (w 0x29c61f6850788ea 0x29ce33a86470919 0x18e253cc37306d1 0x141253dc455089e) (w 0x44c09a45058842 0x2a06237854c94ff 0x2a0e1d583ad0141 0x1a0a542c30d12f9))) (q (q (w 0x1022543c9af0a32 0x129a544c3df07c2 0xc6c49b4a8b8a2a 0x293c350832a951b) (w 0xe641cb80a0951f 0x10f421c8408872f 0x2a4607b849a887b 0x3ca515c3731455)) (q (w 0x16e42124a93807a 0x2a5631c863b0882 0x26aa54bc2250685 0x26ae1a28343021e) (w 0x162622a84510b11 0x92a54cc475091d 0x129a376c32f0dda 0x158433b4a9b87e6)))) (q (q (q (w 0x17e42f186368ac3 0x16642fd86388c6f 0x2a7e1ca83d0953b 0xf7c1f54aa186e2) (w 0x2a265448a9487d7 0x27f226bc4d706d1 0x11042804a958636 0x1af63c986bc9547)) (q (w 0xbac1c589e90121 0x113c2a6438b85b2 0x1ec436e479388a6 0x278a36ec0910d6e) (w 0x2a7c1ca83731276 0x16ec1b349e986e6 0x2a7e0fc87fa8b77 0xd9a552c5f90cfd))) (q (q (w 0x2aa61ba8aa784f2 0x2aae02880530681 0x28c433a4aad8142 0xfe01f80f2955f) (w 0x110e22084430549 0x1a024c0c9810659 0x4641a24ab189aa 0x2ace0dd8aac8233)) (q (w 0xd9a55ac7bd0ce9 0xbe40504ab784ee 0x1f1449e42f98616 0x2ae6326856a927b) (w 0x1c6a4c2c0bf1309 0x1a4c006471b8f8a 0xc7c0fb86948d27 0x27643624abb8642)))))) (q (q (q (q (q (w 0x1af404846c5801a 0x11d4080849a8d7b 0x2af61f9858093b3 0xf4a55fc5150a91) (w 0x290433a4ac18736 0x2b162a885789587 0x1d62563c46f0141 0x11543074759858e)) (q (w 0xfd61f083f48c1f 0x1492290c4530a41 0x1154306452588a6 0x182e22a860a8c1b) (w 0x148a303c4550c0d 0x14c11b452388a6 0x8c60298230846f 0x8ca304c4550c11))) (q (q (w 0x14c11a423380a6 0x46e028811a846b 0x47208fc051023d 0x113c239411d80a2) (w 0x1c60278070889f 0x1ce2239c45313cd 0x124083473988aa 0x4260248108820f)) (q (w 0xfba22ec44708b9 0x1341f843ef809a 0x176023805c87e3 0x143a02fc04700bd) (w 0x112c288450f8896 0x17de22685f68a23 0x17d222fc44708bd 0x12c10e45f5889a)))) (q (q (q (w 0x87e025821e843b 0x29e23a8c5a70ea1 0x195447549e7871e 0x275e34689d691d7) (w 0x1aa24ecc4b313b1 0x164448746a9808e 0x10de4c58436921f 0x274204fc09f0301)) (q (w 0x195c474418188aa 0x262e0248a3c91d3 0x2aca4e8ca7b1511 0xba41c54a3d839e) (w 0x1a7634e800c8717 0x242006c69b0019 0x1adc048469b8d76 0x24635f80908d6f))) (q (q (w 0x77a064c6c30191 0x1d0420d41df8dc6 0x16de3c785b68837 0x194235dc7a50ca1) (w 0x1e9c32846bf8f52 0x19663d586588ca3 0x322333c7b50ccd 0x1f140ef40c98f8a)) (q (w 0x16de3e285b683bf 0x1e72361c79f0f11 0x1dd43ae46e38f3e 0x1aee3d786ba8e83) (w 0x1bba37ec7310df9 0x1ec435b46ef8e62 0x1ac63d986b08d6f 0x1cea349c7b30d25))))) (q (q (q (q (w 0x1eb439a47318f66 0x1b1e3d686c68e6b 0x1962373c7ad0dcd 0x1d9c3a546598f5a) (w 0x363b3800c8e77 0x106a048c7670121 0x1c8c35a441b8ece 0x1b5e39186d68d6b)) (q (w 0x1a72390c7230e41 0xf7c010469d8e46 0x107620e802087bf 0x821f0c3e10041) (w 0x22c401047239072 0x1d7645280208e97 0x823b3c89d0041 0x218c01047759112))) (q (q (w 0x1e3e40380208f13 0x823cec8ad0041 0x22a4010479f9142 0x7600e84248043) (w 0x109200ac0150849 0xf641f7401f803e 0xfc61ec83f087df 0xfc21f7c44907dd)) (q (w 0x11441fa43f18892 0xf8602a83e087eb 0x1d2a212c7cd0e45 0x1fac3ae44518fee) (w 0x1d2e3f187668e47 0x1e223aec7db0ee9 0x1f243c747678fa6 0x1e263f9879c8eeb)))) (q (q (q (w 0x823c7c7e70f3d 0x195c4ec40218fde 0x27e04c809e8f3b 0x268a3cfc66313a9) (w 0xf2451e47a586ea 0x135e1ba84d68793 0x8223d3c39d11e5 0xa842f1801f002a)) (q (w 0x176c39e4209854a 0xc6c19e47a98d2a 0x1eb60fc88188f57 0xd964c383650141) (w 0x24f23d7c5cf1089 0x154c49e47b18aaa 0xbdc18383648f67 0x184062436586e2))) (q (q (w 0x1f161d283668f6b 0x201e0a383a306d5 0x20e618f83210d29 0x10a431c14b13cd) (w 0xdba14cc299052e 0x23b43894889874a 0xc6c3d5832d113b 0x22960a483689143)) (q (w 0x22a618182f51559 0x1da2456c6010b7d 0x17144ae48b18d3e 0x1f9448048f385b6) (w 0xa824d1c89f116e 0x47a4eac3750102 0x24024ecc185019a 0x9424f3c83b106e)))))))) (q (q (q (q (q (q (q (w 0x25418b4a3d83ea 0x2a26384812a94f3 0x18b2507c1f5141d 0x8444c54ab385c2) (w 0x28b44ab879c9593 0x2b2610a8ac892af 0x102a3bec77d0a6d 0x11644ae4acb87e6)) (q (w 0x7400a875c959b 0x12ec55f4acf803e 0x16c0d4812a957f 0x2b4644e832e8353) (w 0x123a569c59d0b05 0xce2295c79d0a56 0x161c255820f01ee 0xce62ce83f3097e))) (q (q (w 0x15c2c3820f049d 0x12fc2ce83f3081e 0x1b3c48f852a95ab 0x12dc382870d041a) (w 0x19f2295c10108ea 0x1cd41f844a18942 0x85c02d8ad78d36 0x12740948389070e)) (q (w 0x8343678a2d067e 0xd4c382870d120a 0x2b6608086570646 0x2b6e26f84e90e85) (w 0x2b7606c80e911e9 0x12dc06e84ed091d 0x25ee4bd862495bf 0x1d9a570c20d0d91)))) (q (q (q (w 0x219c00f8015003a 0x6ac0cf882495c7 0x2b9e065811c95cb 0x15aa574c0f70251) (w 0x1a443a24aeb83ea 0x16442b54aed88be 0x7c44cf4aef8aa2 0x1b0e361870a95e3)) (q (w 0x20e41f7832f0aee 0x268448d4af38e6a 0xbc218807895eb 0x11c0944af7940a) (w 0x11d456f4af98092 0x2bf62d1888095f7 0xd22567c88d159d 0x232a57fc20f01ee))) (q (q (w 0x21fa57dc8d315f6 0x28a2580c59d0aa2 0x2c0e1ea83cf0732 0x247c197864f1409) (w 0x15b43c187810e1e 0x27404a8318960b 0x11dc26f848e960f 0x170c2a9856a89bf)) (q (w 0x87e373821e9613 0xd0a373c59d0cb9 0x6c08e4b0b841e 0x7c00e8424961b) (w 0x174439e4b0f802a 0x20f641e8b0e9623 0x2c242b883e50e61 0xf6c1ee893c961f))))) (q (q (q (q (w 0x6c636e81b09627 0x246a084c6c50211 0x133c24746c581c2 0xdfc1de44cf88ee) (w 0xf5c2484b1585ae 0x1d8427d4b1787b6 0x10b424844fb8d32 0x112c29c4761891e)) (q (w 0xc943d84b19888e 0x92a3d8c7430d3a 0x18ac31682b90ace 0x11343154b1b85b2) (w 0xc8c4304b1d888e 0x1d8427d4b1f9626 0xefa27dc4cf091e 0x69c0954b21834a))) (q (q (w 0x7ac2b54b2380b6 0x2c9e41c873c964b 0x4aa594c20f0af1 0x9420cec05b033a) (w 0x743c442df85be 0x2cae461801f002a 0x2c2458785d10e61 0xe261c4833c961f)) (q (w 0x2b2619d8ac90679 0x15da02cc05903e5 0x69c57a41f38be2 0x2be458b895c95eb) (w 0x2c962aa8b24965b 0x12324fcc9f90fa1 0xd12597c3db07ae 0x69c1e24b318736)))) (q (q (q (w 0x257259ac2e71667 0x257259bc7e5113e 0x1a4a59cc7f5115e 0x283259dca2503d2) (w 0x25e447b83e703f6 0x65c15d895c941b 0xef432f866109e6 0x2cd43398679078a)) (q (w 0x2cfe1168582967b 0x2d0639e85550d29 0xe2619180fd0711 0xd82481c3231205) (w 0x2d0e1c083bf02da 0x2d160b781790a6d 0x18925a3c55315d5 0x24e259ec2e9167a))) (q (q (w 0x22dc59b4939860e 0x1ef44c98494966f 0x245627589149693 0xf3a5a5c4b7148d) (w 0xe6c1e74b4d872e 0x2d4618383d4969f 0x189422d845912bd 0x64c0a9495f8c5a)) (q (w 0x12cc54c413b8276 0x13ac5a486708327 0x12cc4b94b49896e 0x214c1bb882492e7) (w 0x50436b874296a7 0x5061af83610b5e 0x11b42d7c4c50a9d 0x1604165823096ab)))))) (q (q (q (q (q (w 0x177457545818b0e 0x2d66490899496af 0x19cc5adc9210655 0x19ca5aec5cf03f2) (w 0xf425afc8fb0f7e 0x2cf25b0c30906ee 0x23c437187270f7a 0x7e44f7870b11da)) (q (w 0x189259ec35b0b9e 0x7e42b5494d929a 0x23ec3df867896c7 0x173c2c68b6316cb) (w 0x2d9e2ce887f0aa2 0x19e25b4c6030cfd 0x24c42a6495392a6 0x285a5b5c5ff0a2a))) (q (q (w 0x2db60fa82e10ba6 0x27925a3c5cb168d 0xe5c1a18345045e 0x153c28c8ac693cb) (w 0xe6c4724ac78a92 0x3f436083ee96df 0x15ec093819d0202 0x1d5c48486a711d6)) (q (w 0x67610b86550e9a 0x187431081f9142d 0x1e2c3b985350a6e 0x12a41f685090af6) (w 0x85c32a85510956 0x64c32788cf12c6 0x195410b819d15be 0x167447088dd0aa2)))) (q (q (q (w 0x1fc42d488470b46 0xd3c25b858d1182 0x235c0d084ed0cb6 0x190456f419d81ba) (w 0x1b2c48488f70af2 0x83c2f781270d92 0xd141a1898d01ee 0x1a3444b88e50736)) (q (w 0x18760d084b701ba 0x49a310c4a9119d 0x1b0636787730efa 0x15ec2bb82131491) (w 0x1a4c0f58b0e8d93 0xf9436483ef0e66 0x23d2364c55107ce 0x7ec0f585d10b86))) (q (q (w 0x1e04364856d0ad2 0x11d446786c10f16 0x1fc4320847708f2 0x154425b88c11156) (w 0x8f430a857883d7 0x18562a8856d0ad2 0xf8c20584a907e9 0x185622b80570c2a)) (q (w 0x1fcc30a86530c41 0x1d4c47d874d1212 0x49c07b853b0256 0x14dc28487570d4e) (w 0x7ac56f89930ede 0x68425b84ed01ba 0x167446e85510c3a 0x67443885a311c2))))) (q (q (q (q (w 0x6762c688d70cb6 0x6740f5c5a9108d 0x16a41ac8846833b 0x7e4582419d833a) (w 0x187647e89ee8c2b 0x2c0c1e689c30791 0x23921e4c38f06e2 0xf4c49882cb131a)) (q (w 0xd0c10786ed05a2 0xc745b788c30fe6 0x174c42c83c91106 0xccc38588fb0ad6) (w 0x7e42a888c30fe6 0xeec1078a088793 0x23c435187290496 0x67c17489ef0e16))) (q (q (w 0x3740fc83c9112e 0x1ac451243c986b2 0x54c0aa817300f6 0x7e418d86ec82e7) (w 0x1e343878a3a8c43 0x185c47f465b86b2 0x15e40fc86211476 0x21c432a82170cb6)) (q (w 0x16342a883590792 0x168c470819d01ba 0xf264d4832e833b 0x7e430a864d0c96) (w 0x167446e461586b2 0x7dc59d419d833a 0x188625d8a8a8c2f 0xbf20cec19d03d5)))) (q (q (q (w 0x78c13e41eb8622 0x229455b878885fb 0xa401583c88cb7 0x1b06100832e8793) (w 0x23dc19780331409 0xf2409586cb11da 0xb0c17e43c981be 0xf140148a8885fb)) (q (w 0x20f206fc0df133e 0xb2c33f46c986aa 0x25ac362477d8592 0x29723c5c357077e) (w 0xcb2461c1ab06ae 0x3ca475ca47127e 0x258e09a8133037a 0xe144e1c19b077d))) (q (q (w 0x292635d87bc9413 0xdbc1b38373029d 0x2a260d0812694bb 0x2c1624d8ae1024d) (w 0x49a59dc93d0e09 0x25160cf848f128a 0x221230ac0e10c29 0x2c042b54b6f8cfe)) (q (w 0x3844504b018b1a 0x1c5e48f871696e3 0x1c324fdc8fb13f5 0x14ac51d4b738e82) (w 0x23dc3ad4b7581c2 0x11d42478b778932 0xcfc4b0812896f3 0x70c18683d492c3))))))) (q (q (q (q (q (q (w 0x6d44be83cc96f7 0x25f65bd8b4d072e 0x3be077801101e9 0x15da07ac39d0c11) (w 0xc6c49347858f0a 0x2d362e98624924f 0x39c1e2896b0659 0x14ac4974b7d834a)) (q (w 0x2bba5bfc31b01c2 0xad44f54aef83f2 0x2b3622d8acc9703 0x1262588c5c31621) (w 0x1abc03c4b8388ea 0x12fc1fa4b858d6e 0x25464a88538970f 0x6d45c4ca290799))) (q (q (w 0x19da5c5cb4f0736 0x1edc19884930ace 0x1afc49e870f0e9a 0x2e3e2ff8884971b) (w 0x2e3c31c898516dd 0x2dbe43c87d7036e 0x2d545b784f7103d 0x4d240fc4dd08da)) (q (w 0x19e25b7c3ff0392 0x6441e04b8f89d6 0x19e426e854f0cfe 0x18b42f78457110a) (w 0x1ca43de879b0c4a 0x25a45b143c18d12 0x1544174858d0782 0xe6c44243c1898a)))) (q (q (q (w 0x2dd61a98b7496c7 0x291a23dc3f108f5 0x29425c8c47501c2 0xcb2528c47509d6) (w 0x19ca55dc3331576 0x23cc4ae8b938cbe 0x17145c94b9585b6 0x164c2f9862a9727)) (q (w 0x16540fc824a8be7 0x2e660fc8332972f 0x7e42b889cd16bd 0x17bc5944b9b86aa) (w 0x26345cec3431653 0x24244428b9f8736 0x194c0fc856b0ef2 0x21fc41985cf0aa2))) (q (q (w 0x168c2ce85a91102 0x21d432e858d1106 0x2e8e2d1865c9743 0x22044418b671065) (w 0x2e8c44086870b52 0xe6c4df887d09d6 0x21d45d0887b110a 0x19725b3c65d1106)) (q (w 0x1ef45c74ba18b52 0x2c0443e8b8f92d2 0x2e8441981f90782 0x220c44085cf0d12) (w 0x168c43f8b670cba 0xf0632e859d0cba 0x23ec2b585cf15f9 0x7e42a889ef0e16))))) (q (q (q (q (w 0x2cf257ec58d1106 0x21f259ec6890b2a 0x207e44184eb103e 0x21fc5b3c6530935) (w 0x263434085fb0a12 0xe6c1a2820d01ee 0x2e4444288750e9a 0x21ec43e84750d16)) (q (w 0x12bc44184bf098a 0x128c1a24ba58782 0x2ea61cd8ba78d02 0xe6c340854313e1) (w 0x2bf24f8c87d110a 0x165c419887f06b2 0x151431c4afd8b4a 0xddc05081d10596))) (q (q (w 0xf4c1a183cd02fe 0x15161848397068a 0x20cc38783591731 0xa7433c82630f86) (w 0x21f431d84eb0b82 0xf340e780bb0182 0x2e6618480e107a6 0x2e625d5c4bf10f5)) (q (w 0x21e43eb854516c6 0x2bf409083c11106 0x207c2474545974a 0x1c3c4c983310c9e) (w 0x38425787c30f7a 0x13ac4f84b6395fa 0x17740ff8b630cf2 0x21e43eb8545109a)))) (q (q (q (w 0x15165d283c11106 0x298240fcafd103d 0x271433a892f0c8e 0x264c4c0487981c2) (w 0x21e43e187bd0e1e 0xd5c40f887981c2 0x220c5d2854510ea 0x20022a2c3c1095e)) (q (w 0x15161e085450996 0x29b240fc59f1291 0x21f45c884eb0d0e 0x132c262887b1002) (w 0x12bc44185cf097e 0xf062a288810782 0x70c0da83971711 0x27c60bf83448a8b))) (q (q (w 0x276a530c6311319 0xcaa4edc5cf03f2 0x23b44bc8ab99572 0x173c0fc8a5b0dd6) (w 0x1434285895c95fb 0xb9c0d683c496c7 0xe0c0d6895c9713 0x2e661de83c51412)) (q (w 0x8ee19d823b0655 0x19cc21984e10e79 0x198433a4ba58cea 0x19725d7c4e1175b) (w 0x130c32e4bb18b3e 0x20025dac59f1767 0x5dc1c54bb7936e 0x1de4482892b067e)))))) (q (q (q (q (q (w 0x195410b8b01142e 0xd3418d81f90b9e 0x168c2ce888110fe 0x220c3ea88770cba) (w 0x200426583c110ba 0xef21c5cbb71066 0x1cbc38787190476 0x274211dc31b06a2)) (q (w 0x2f45aa854d09aa 0x104401c80710176 0x1c6262846d0812 0x1f5625b84eb0a6d) (w 0x1f52400c4bf0cb9 0x165c53547d58356 0x3dc1f684aa90ef 0x2414484833f0af6))) (q (q (w 0x15440708a3b0e0a 0x85c32a838b06a6 0x2c061e0885d0636 0x1c4c25a88f71721) (w 0x404038833f10fa 0x168c580887b07ea 0x8e409088830fae 0x19542b9838b06a6)) (q (w 0xf0442e831b042e 0x28ec47e89da896b 0xe2c1a9888301c2 0x12d444083c110ba) (w 0x1c5c19f44b58b22 0x21ec080831b1722 0x12bc26284bf10fa 0x220c32a8217096a)))) (q (q (q (w 0xe2c1e0885d06a6 0xf0418d885c896b 0x46e0c6811a8e2f 0x265c2c084a70036) (w 0x21ec2ce84bf07e6 0xe2c1e082390242 0x141a3ebc4b510fe 0x2414106833f1432)) (q (w 0x12cc0708a3b0e0a 0x1c5c25a887f06a6 0xe2c3eb81010cae 0x4a238bc3c110ba) (w 0x844480423d847a 0x167443f4211842a 0x1cc225ac717096a 0x143a38bc4e109de))) (q (q (w 0x175447947638ec6 0x251c49747d785da 0x12cc080831b01c2 0x12d42d4883290f7) (w 0xf3c2398680896b 0x11ce18682fb135e 0x22060d5868b0789 0x23ce32f85cd0ce5)) (q (w 0x12d432e89571755 0x24bc3828905041a 0xf0442e831b0716 0x21741c5834f110a) (w 0x18c4543438b8782 0x19da25ac31313c6 0x63c33f49478c8a 0x19f250cc5fb0cfa))))) (q (q (q (q (w 0x3d626a8ab101ea 0x2782543c1bf07a9 0x2824f0ca9d1432 0x94c2064ab1836a) (w 0x2ac60e18ab09603 0x1a525d5c1f90ae1 0x3541964bb783de 0x80441c869301ab)) (q (w 0xabc2bc4bb983de 0xe0c34d42b38566 0x2d40bd869a9777 0x2d6158853b0a6e) (w 0x2ef609b817f0265 0x2efe302839d0cfd 0x177419586490ce5 0x139c5d64bc183fe))) (q (q (w 0x2d062a98b40975b 0x19ca5e1c64b0ad1 0xf325e2c65f0b92 0x8f419f4bc78736) (w 0xec06289ae847b 0x7925e4c00f006e 0xef2162c2c50592 0x19da5e5c2e906aa)) (q (w 0x23b4488832b0c92 0x2f3e2cf8586979b 0x4400d83030415 0xff44ac825f04c2) (w 0x129602a8347094a 0xd1c0c580a10cba 0x160c166858900aa 0x167c11489490686)))) (q (q (q (w 0x96c05e825e97a3 0x2614549813697a7 0x42c03482610996 0x62c0508bd317a2) (w 0xd1c1a18055059a 0x8a42c489490b06 0x2e443fc45898b3e 0x1a344704a939046)) (q (w 0x93444b4bd18d16 0x13dc0c94bd5911e 0x247c3de8ac297af 0x2712561c70d11e2) (w 0x2b0c198864f1462 0xfaa518c0e709ee 0xd3442f40398072 0xd2c4184bd986aa))) (q (q (w 0x200a5edcbd9106a 0x1fea5eec35506b2 0x2f765ee883506ae 0x4725efc5130d01) (w 0xab44804be1830a 0x6b41d9835f03b2 0x2b3430d85b683b3 0x186e0368262855b)) (q (w 0x1bc1314be38b52 0x12bc32e4be58b52 0xd3c4014be78b52 0x203c258880c97d3) (w 0x12dc25988c897d7 0x15e25f5cbeb17db 0x183a5f7c5510b1e 0x18e4165860f8b72))))))))) (q (q (q (q (q (q (q (q (w 0xd3c4374bf18c76 0x3dc0c8812497e7 0xe5c1a286a707a6 0x2e4412688730eae) (w 0x23941ab80e1069e 0x93646388d911a2 0x26bc1e981830d01 0x114c33e4bf58142)) (q (w 0xd5c5ea4bf788aa 0x9343be8bf717ea 0x16a432e84c5097e 0x4543ae424d80a6) (w 0x2fe611083571336 0x2fee1ab8be910bd 0x8940298bf90141 0xd5c4464bf997f6))) (q (q (w 0x2f8c126488d97f2 0xb44131805704b6 0x9363088be70b52 0x21a25f3c34f10cd) (w 0x27c41e94bf9869e 0x8945fec3970142 0xd5c4474bff80a6 0x300e1ab88969803)) (q (w 0x8a45f883571129 0x21ba446c88d17f6 0x21ca45fc8bf17fe 0x18e45ff82cb17ea) (w 0x14c1a788bf14f6 0x93432e8405111a 0x98c033825b17c6 0x1dd2126c5a905a2)))) (q (q (q (w 0x1ffc110899b022a 0x4565fa88030696 0x18e416580a1102e 0x1974202880b00a6) (w 0x282110c0670b52 0x202c029877d022a 0x22361a587fe822b 0x19c1268115102d)) (q (w 0x16a45f1825b04c6 0x170431d424d85a2 0x266e3cb8236917f 0x163c2b54bff84c2) (w 0x12143d14c058aa2 0x19c43de89690ade 0x30262e78c04980f 0x13ac5b2c68716c9))) (q (q (w 0x131440785cf1812 0x9340f385a90cba 0x14cc1368b629817 0xe2c22b866306be) (w 0xdcc16a8bc906f6 0x2dec3fe820b07a6 0xf943fc89331562 0x264c198848d01ce)) (q (w 0x1f0c3de871b0e1e 0x1ffc18d86790f6e 0x1b413087970452 0x13ac34384750146) (w 0x203c40685cf17ea 0x12bc26284bf044e 0x79c16885a90cba 0x202c3e487c71012))))) (q (q (q (q (w 0x2a0c1a1426d900a 0x8a4130806d05ab 0x9b4401834b0ffe 0xb442d48c0b1022) (w 0x205c40587c9049a 0x198c18e8a4884db 0xe2c33c85510ca6 0x2a741d285c11022)) (q (w 0x142422b86810c76 0xd2c29b853b0ffe 0x203c16883b9076e 0x12fc40684af148a) (w 0x1424548435f8cba 0xe6c1dbc681068a 0x1b44cd87508f2f 0x17fc33f499b97ea))) (q (q (w 0x1e5a5e4c39d1523 0x27844cd88110ca6 0x11d41af88031792 0x13ac25784bf101a) (w 0x204c522880f0cba 0x16a43ad876d04da 0x205c40587c905a2 0xf4c1128ab084db)) (q (w 0x19da1afc39b0686 0x1774606c38b0cc6 0x24cc5bd87fd06e6 0x303e40587c917ea) (w 0x2f244088c0b1025 0x39c3fc8c0f044e 0x20342758475148e 0x12bc26284bf101e)))) (q (q (q (w 0x205c16885a90cba 0x302e136891111ee 0x1ff431d84710f49 0x17042e785dd1026) (w 0x1fe44ca86790716 0x203c51887ff09d6 0x197425784c50696 0x1f240f382d10b52)) (q (w 0x9b4488824d1016 0x205460588030772 0x107c1f5840c84db 0x2e1c29080110182) (w 0x94c0c6811d03a2 0x1a041a283d30b12 0x21c41cd835f0686 0x300c5fb87f3069e))) (q (q (w 0x1314136824d05a2 0x23942d4865d097e 0x28c61a7826c84a7 0x18d45e485fb1335) (w 0x1a1c2e0887310de 0xcc432489c51466 0x9340f382d117f6 0x13ac43387d3095e)) (q (w 0x1ef43ab870f01ba 0x21a423a8adf1326 0x21ac129826d097e 0x20742d4865d098a) (w 0xe3c1e648679462 0x5d426981449337 0x117c38880010a6a 0x1ac4369873b00f6)))))) (q (q (q (q (q (w 0x1a1c17987010e06 0x19d414084350772 0x605484eb1466 0x55400086490661) (w 0x1b6c3de876f02a6 0x2b7c3ab89930e1e 0x197425780dd0342 0x1e5c416400189d6)) (q (w 0xd5c329820d1042 0x2a4c41388230e9a 0x632e84af0002 0x4741b880110415) (w 0xf4c1e681e102fe 0x5561c78343068a 0x18ea000c1e70001 0x158424a417588e2))) (q (q (w 0x242448f87bd173e 0x1c1438688f111a2 0x300446580e10e22 0x191c32084eb08ea) (w 0x197425f84af0c96 0x55423a8c008503 0xb4400082810716 0x632e84bf03ce)) (q (w 0x1d5c1c5870f0e21 0x13dc448848f02aa 0x209423a835701c2 0x219c2c480011192) (w 0x9340f382d10472 0x12fc26284af04da 0x612985a90cba 0x22e4448835f11b1)))) (q (q (q (w 0xd7c46842818fce 0x2e4460088b50fc6 0x1c44386891f0502 0x9340f382d101c2) (w 0x12fc26284af04da 0x94c2d4865d0002 0x224a140c26d06ae 0x8a407b850916ce)) (q (w 0xe941a183450d02 0x11d43a6820d1132 0x30041ab88911722 0xb44140838b02aa) (w 0x1314257826d049a 0x94c2d4865d097e 0x13c029826082ab 0xe544638986849b))) (q (q (w 0xdcc5bd83cd0503 0xd3c43942f397f6 0x3842ee8a328773 0x198c275834f1096) (w 0xd3c43544d388ea 0xddc5fc84d30ac3 0x2f9c4d783b889a7 0x2dec16883cd049a)) (q (w 0xbcc1c58bfb09a6 0x12fc129800102aa 0x9b432e84af098a 0x62d482d1049a) (w 0x5561e582cf1561 0xfaa129cac30661 0x29b4247426d887e 0x290a167c0dd09ee))))) (q (q (q (q (w 0x10413642f38b52 0x2f8c1fa840d0c76 0x2fd44f0806d08e2 0x204c269cbc9061e) (w 0x205434586871006 0x16a432e84bf102e 0x134a369c80b0f92 0x134e2d4865d097e)) (q (w 0xfac380c43f0c75 0x18bc58044018802 0xe2c1d2867f0686 0x123c1938c070cc6) (w 0x170433c87bd1326 0x79c2d4865d095e 0x101408a82608c5f 0x1004317863b08e2))) (q (q (w 0xd2c3ff881508ea 0xfd440584d31006 0x12fc40686530f92 0x20442a885a90cba) (w 0x10164ad83448803 0x11c4317ca830142 0x1044ac840d044a 0x1ffc200801100ce)) (q (w 0x202c26988030696 0x16a432e84bf07ea 0x88413144018f92 0x16a4200825b17c6) (w 0x7ac54184048443 0x89c4f043118622 0xd2c3ff83110442 0x205427584d31006)))) (q (q (q (w 0x1b4c40587c90b52 0x16a453e865c8443 0x1e413486968803 0xdcc14482850716) (w 0xf944998b7b0ffa 0x3a406c848d0ff2 0x94c37e899301ce 0x19e40f387c30f7a)) (q (w 0x2fa45fa80a317c6 0x10043ff834b0636 0x1f243e38001044e 0x205425788051016) (w 0x197425f880d08ea 0x19c08a44058b52 0x79c12d8be304c6 0x173c2028811180a))) (q (q (w 0x29da033c5a9102a 0x161a08ac4eb0652 0x24f212bc3fd04ae 0x17bc33186250ab6) (w 0x26bc1b9867f0716 0xd2c5f4865708e6 0x11d440587c90002 0x173c32e84bf101a)) (q (w 0xb52000c5a9102a 0x1f2400087ff0452 0x8a425240019016 0x10341a587ff05ab) (w 0x418680c31006 0x39c19383e30ff2 0x264c371848f091a 0x12bc3db87bd0f7e))))))) (q (q (q (q (q (q (w 0x95c25f880d08ea 0x204433c85a90cba 0x2e3c03381151812 0x205423a84eb0b9e) (w 0x197425784bf101a 0x88440986d30b52 0x290c4074001902e 0x1582000c5a90002)) (q (w 0x19e00085a91486 0x8945f8847117f9 0x10042d48a7b049a 0x1d441cb4221861e) (w 0x93453d82210686 0x94a110c5a9061e 0x2f8212bc0e109d6 0x7b434a40cd819a))) (q (q (w 0x12dc18e8256864f 0x13ac2e78a6c84af 0x3844388b4b0d0e 0xc3c1fecbf3069e) (w 0x134c1fe440588ea 0x19c5f38405049a 0x197425f8bf908ea 0x41dc85a917f6)) (q (w 0x1824238840c80cf 0x4420f842307d6 0xfd408e852100da 0x1df4114818d0142) (w 0x2aac1a183450cfe 0x9362d4868117ee 0x300c27586631465 0xc44238863b0b82)))) (q (q (q (w 0xe2c05080e108ea 0xeac3ed8bd51802 0x9341cd83a5075a 0xd5c03385a917ee) (w 0x12fc25785270002 0xff634386788623 0x1ef411088e30b9e 0x23945c884eb1326)) (q (w 0x12fc1888a2711a2 0x19740338001095e 0xbcc46c43118b52 0xe6c25f824c880b) (w 0x101452188910cba 0x42d483570622 0x814131400180ce 0x3022033c30300c2))) (q (q (w 0xd0a126c5cf16be 0x19e2188c2250756 0x684278853b129e 0x1440298346880b) (w 0x23dc4888a72894b 0x19f40c7852089a7 0x1e1431146978cfe 0x1c0e1b9838a8da7)) (q (w 0x1a0239dc1ff0661 0x288c602476f86f6 0x28ca3c2c5d303fe 0x1f6e23a84f701ba) (w 0xf541e6839d1561 0x1a1c34488909017 0x22d61d2867e90cf 0x18e245cc90b0aed))))) (q (q (q (q (w 0x21c2499c63b0c1e 0x200a4a7c815069e 0xd0a446cbfb111a 0x2e924adc3470316) (w 0xd644184a23978a 0xbec5584a31869e 0x301217dc3cd079e 0xd0a536c1ff0ba6)) (q (w 0x2821d0c2250742 0x2562539c3970232 0xfec2544959894a 0xe3c1a143fb895a) (w 0xc36186861a94ef 0x29ee05980b10c51 0x6161b7818514b9 0x314222815b029d))) (q (q (w 0xa4c145829706d2 0x1fc0088041006e 0x151c0e285048023 0x1fe304846f0a9a) (w 0xb4434687290785 0x284413088e30d9a 0xdec03687510356 0xd0c05080f71132)) (q (w 0x231c4ad834714ee 0x23920e2c3a10fee 0x15b2149c4b31722 0xf24015864d0b1e) (w 0xb6c13186a903ce 0x8e434683c305a2 0x15c0d588c5096e 0x11c40f58bf08a0b)))) (q (q (q (w 0x284051850511c6 0x3fc1a2837b0746 0x23ec093812b01ee 0x1d5c3a9872f0d4e) (w 0x231c25b84750526 0x8a446f83a10fee 0x48400080e1038a 0x21e207fc1ab0b52)) (q (w 0x200446841c589d6 0x16a444c80ff0527 0x1a1c11088e281ff 0x88647284eb10f2) (w 0x12dc090800101fe 0x484000822081ff 0x28743c54221896e 0x141634588e48747))) (q (q (w 0x1b3c09380f70746 0x22640d586c50e1a 0x407f83c10442 0x3fe25b80e10242) (w 0x42d48b7f0525 0x3fe07f88730242 0x88625b868b0389 0x1142149c61f0559)) (q (w 0xab6463801f003a 0x19e21d1c9b71091 0x1dfc33b43c19242 0x187e2c6865c8a8f) (w 0xdb23a8c37d077d 0x24f43bc4a1d84f2 0x29f6377824a94bb 0x1492549c4c90cb9)))))) (q (q (q (q (q (w 0x9cc1b34adf89aa 0x3fe07f88d89603 0xcfa4a2c4f71289 0x2b4618d80e115a2) (w 0x1cdc3a183ef03e5 0x2d7e0f1823283e7 0x11dc23c869d03e5 0x231c00a82ac83e7)) (q (w 0xdfc0d6869a855b 0x11425b3c3bd078a 0x5a40b280870292 0x1541fa4b9f86ea) (w 0x2e1e02a8b8687eb 0x24e204fc095013d 0xd6c591493986ee 0xd6e1ad8b349647))) (q (q (w 0x1c251dc34d1475 0x12dc5c840718b46 0x27c61d689f0966b 0x21ea3eac68b0fa9) (w 0xb642f9487b869e 0x277e26089de8be7 0x279a4c1c4a51305 0x231459c49e78f96)) (q (w 0x196e1ba865a9673 0x276a5c5c3771715 0x12c452849db8b26 0x2b461a78ad094a3) (w 0x37a3c9c793158d 0x1a2c48a40df86ae 0x8460258210922b 0x2b32563c44b16c5)))) (q (q (q (w 0xddc2a24acd888e 0x3d621180f48a8b 0x2d258dc5951635 0x2fdc5fa40b59632) (w 0x2b261a98ac89633 0x13ea11ec3530479 0x2c744af44fb8896 0xa4e223829292bf)) (q (w 0x1ec258ec2ed1729 0x10842f647b187ae 0x1542c245e98bd2 0xd5c362458580a6) (w 0x249e1a689268bdb 0x2dc25b1c34f16fd 0x11545b54b71869e 0x2bf62ca8afc96d7))) (q (q (w 0x13ea4a2c0dd1289 0x25c03f44fb962e 0x2c763448b1c80ff 0x298a26dc14b09b5) (w 0x13b407384750962 0x28ec361857a96ff 0x1b0e2a88655042e 0x1b0a5c8c7190f05)) (q (w 0xdd41b446c38b22 0x104c1688a12972b 0x15b42e083e30c76 0x7e435188fb15de) (w 0x6ba509c5910aa2 0x12f42a446dd8dba 0x7a434a4ba58a2a 0x13bc33c41e983ee))))) (q (q (q (q (w 0x5a25f0c5db09df 0xda203ec1c300fa 0x9cc1504be38296 0x1c44490867697cf) (w 0x17740ff8be98cc6 0x2fce18783d497e3 0xd9a5fac8f71469 0x1e5213dc39104f6)) (q (w 0x21c1544bf78122 0x2fee18e873a97f3 0x20e25fec4eb17e1 0x10ec31a4c0183fa) (w 0xe441b54c038c72 0x302e1ca8366980f 0x26f61ba814b1379 0xcb2071c0e31071))) (q (q (w 0x303e4768911138a 0x249a608c63d0ce5 0x304e1a883bd12d6 0x2ada60ac5cf0ae1) (w 0xd941d74c1786ea 0xc6c5c889fc9833 0x21142c7884293fb 0x16442ca88da9723)) (q (w 0x30625c8cb911837 0x17941044c19857e 0x61c0504209854a 0x80c4ea836d058a) (w 0x275613b801906ea 0xb14166829f0b7d 0xdb40c387a5075e 0x20400f89871382)))) (q (q (q (w 0x644de83750112 0xc6c51643af84ee 0xef260fc85f183b 0xba446a4c2197a2) (w 0x27541044c239082 0xebc00c89bd05f2 0xdd41b3836d030e 0x285c46e49d584ee)) (q (w 0xcaa612c84710e2 0x19e43e1870f149e 0x1c9c4bc89da984f 0x16741fa4c299796) (w 0xfd2615c4130816 0x2972616c3f90b06 0xba46124a5d8aa2 0x276a612c89711c2))) (q (q (w 0x224c4fec85f13fa 0x30a66148898985f 0x26ea618c1f91089 0x26ee00c87550606) (w 0xebe1ba83af156d 0x1a245e5877b0e4d 0x13740b4477b8b2a 0x1dec44c4c3381a2)) (q (w 0x94422b8918986b 0xa842e081e70c5a 0x83c0f2462d854a 0x259c54a49198496) (w 0x3643494c3793e6 0x12fc5654c39965e 0x182e160860a9597 0xfac20984cb12b1)))))))) (q (q (q (q (q (q (q (w 0x6c60c860b0842 0xdd41b380190026 0x2dd446b495984ee 0x21c44238a43102a) (w 0x124449f8a3a9877 0x235c06883e30962 0x132c48e812f1856 0x19ec43889d91876)) (q (w 0xd9c1b689590f8a 0x2fc05e80c308ea 0xfcc18c88cf012a 0x16742c185870582) (w 0x64152836503c2 0x9dc1538203108e 0x30da33dc375075e 0x1f141b3887106f6))) (q (q (w 0x19ec48ec8dd11ca 0xd94423889706aa 0xa940f3820305a2 0x6413b83af054e) (w 0xdec55b467b86ea 0x8b4495887092b3 0x237431f81e5041e 0x24144bc8aef0ad6)) (q (w 0x24640fc86e90dd6 0x9dc0fc835512b2 0x18fc19d49198b2a 0xdd448c49d98c9a) (w 0x246644b82d111c2 0xdb261dc44102cd 0x246442389bb028e 0x19ec2e083650536)))) (q (q (q (w 0xdd400c8277075e 0x1a8c371862c9233 0x27044388a3b0e16 0x235c5e888e50f8a) (w 0xd5447082e90b2a 0x18b61b38847112e 0x309261ec3a70f25 0x225c1aa8c2595a6)) (q (w 0x14942a44c3f908e 0x30f40c08c3f13fe 0x344078862d0992 0x19ec2e0801b02d2) (w 0x1d5400c8013137a 0x246415081e103ce 0xdb41b38187075e 0x3092316c37504ee))) (q (q (w 0x7c2dc88e50f8a 0x79c2e0862d0886 0xa8444b835503c2 0xebc48c8755108e) (w 0xdd413b89bd0cf6 0x2dd456588ce8c5b 0x6f405d88d7102a 0x7c4e081b70876)) (q (w 0x30fc2dc81810c0a 0x211c13685c110e2 0xa840f081e70eaa 0x26f433d83af1232) (w 0x18b41b380190026 0x2b4a316c37504ee 0x18b40c0c7c50302 0xebc48c82a103c2))))) (q (q (q (q (w 0x247433d827706ea 0x238444b82e906aa 0xa840f38755108e 0x9dc1ba83af1232) (w 0x18b460588e48c5b 0x18b64ea837504ee 0x28ea33dc6891131 0x222c443885f15ba)) (q (w 0x1e0c3bd870f0fb2 0x197c1b3856b06f6 0x16542e786450cc2 0x13fc43386709117) (w 0x28ec068816909ba 0x1e0c4b4870f0f7a 0x13fc5ea49198b9e 0x30541f184451596))) (q (q (w 0x217c05e80c31232 0x261415f877b0632 0x173c101836706f6 0xd94213888b0b2a) (w 0x79c00c83af054a 0x7541ba82770c5a 0x22b460c41d593aa 0x644de801f156e)) (q (w 0x9dc1d78375054a 0x235427f85ae884f 0x270460980c317a2 0x238c1b3837b130a) (w 0x109c0ea889510de 0xd944ea8b0705a2 0xebc1ba82a50032 0x238a0eac20304ee)))) (q (q (q (w 0x222e13b84458f8a 0x173c553837b1869 0x25643bd48ad8f8a 0x182c2ce8b3e9233) (w 0x79c152888b115a 0x27540ea82770f8a 0xebc31682a506ca 0x7561ba801904ee)) (q (w 0x16ba305c77b17a9 0xdec166860b036e 0xebc10481e70c5a 0x26f400f84430406) (w 0x2adc13b83750032 0x16e41f9801f0876 0x17042ce85830b0e 0xdd44de81d50536))) (q (q (w 0x182e38381268b5f 0x1ef438789931469 0x13ac25b86710f86 0xe4455b470781c2) (w 0x222e1ba80191562 0x9dc1ba836507a9 0x16bc445c88b0032 0x8240c082a48b5f)) (q (w 0x9dc1168223075e 0x21220c0c375137a 0xa6c3e2822303aa 0x9dc0c0822d03ca) (w 0xfac615418186ea 0x2444608833a8413 0xef43928727120a 0xa840f282d1041e)))))) (q (q (q (q (q (w 0x1eac0b7895c8537 0x304416d866109e6 0xefc33986791726 0x241439487bd077a) (w 0x79c195870511e2 0xdec4e080a30536 0x2114344884906ce 0x20ec13b80190f5e)) (q (w 0xc6c11187cb106e 0x18b441a883113aa 0x6045ed8375075e 0x16ba0b7c88b0446) (w 0x1674209429b83c2 0x5a42208501098a 0x34405f80bd0186 0x83c15e86ed0632))) (q (q (w 0xa8415381e504da 0xc6c1118bdb0536 0x22542ca818110be 0xebc445816f13aa) (w 0xdd400989bd04ee 0xb4414d82a08633 0x9dc1d788950632 0x27540b7888b06ea)) (q (w 0xdd40ea82a68537 0x27da0eac3af04ee 0x1c2c47888fb0f7a 0xc6424583328633) (w 0x23322d7cc271736 0x2afc4ae88a1020a 0x18fc2a9848b042a 0x15c44ec81b70146)))) (q (q (q (w 0xdec1d389c10ad6 0x23ec26e84f309c6 0x1c2c3508367120a 0x21bc47189270e0a) (w 0x235445e87ed114e 0x16be2d78bd10d12 0x2f44456ca4311a9 0x19e427588ac923b)) (q (w 0x249c47887bd123a 0x16bc2c6859510de 0x275414d81d50b82 0x6041118bdb02de) (w 0x9dc00c862d1116 0x5be0b781f906ea 0x16540fd83e71829 0x88e0fc877a83ab))) (q (q (w 0x17041ba8ab706f6 0x1f14424429b8c5a 0x9dc0f282c5046a 0x2f6c324832a858b) (w 0x1e0c3e2870f049a 0xb140f38c091092 0x1a241d882771086 0xa6c456c16f058b)) (q (w 0x51c4dd8ab70c5a 0xdd41d7827706da 0x26ec2f18c310537 0xebc00f836d028e) (w 0x24761ba89bd04ee 0x5bc5c884450b5d 0xd5448e862d0b82 0xdb40a389bb108a))))) (q (q (q (q (w 0xa6c1ba83af04ee 0x644de801f0bc6 0x178c44588948537 0x111614d89bd003e) (w 0x27f248ec67b1851 0x224c48e87c517b2 0x18b413b888b02de 0xa6c1ba8ab706f6)) (q (w 0x302c4244445888a 0x26ec14d8445106a 0xebc13b836d028e 0x22b4422429b86ea) (w 0x26ec55b862d106a 0xa6c15282f906ca 0x641b68147075e 0x109a222c27706ea))) (q (q (w 0xdd41b681470302 0x18920c0c29b04ee 0x2f2c39586e30b9e 0x30dc43744278d12) (w 0x109c617472b91b6 0x18343e28bd90e56 0x17bc22281811722 0xb441b282f9057e)) (q (w 0xa9c15285bf03ce 0xdec0a389bb0536 0xebc00f8ab706da 0xdd400c89bd04ee) (w 0x2f6461741818c5a 0xccc61989c48537 0x1c9c47689110656 0x261414d86891796)))) (q (q (q (w 0x18b455b8bd906f6 0x109e1ba8019075e 0x170448c89590535 0xebc3168427054a) (w 0x79214dc37504ee 0xa841b382bf046a 0xebc14d81e70472 0x1caa0f2c37504ee)) (q (w 0x7940f38bd913aa 0x285a11ac2d106f6 0x236c43783551862 0xa9c2e085e5112a) (w 0x9dc1d782d1046a 0x79411c818106ea 0x22545ec85ae846b 0x17042f281e71722))) (q (q (w 0x9dc1d782a50542 0x60431683750032 0x2ada0f2c1e50472 0x7961ba81e5046a) (w 0x179411ac2c51089 0x9dc3aa82a5106a 0x20d41ba82348537 0xc2c4e08848846b)) (q (w 0x6040f2829b046a 0x305c1ba83af0c5a 0x51c61d42358032 0x8d410189bb054e) (w 0x79460b829b130a 0xdd400c8277075e 0x5520f2c1810c5a 0x641b282a103c2))))))) (q (q (q (q (q (q (w 0x55613b8375075e 0x3140b4806b01e1 0x181c0aa89870386 0xa9422185e50876) (w 0x6c0f283651816 0x640098277075e 0x3c60c0842106ea 0x796449891d1129)) (q (w 0x55211ac67b11c5 0x1dec4714155871e 0x21220f2c84903ca 0x28bc0f2429b83f2) (w 0x18b430381550536 0x26ec3e281810842 0xebc13b80f1100e 0x1794152415586ea))) (q (q (w 0x88446a41e585f2 0x5dc093429b9026 0x7944ac8154854f 0xebc0c080f1100e) (w 0x5bc1ba801904ee 0x556275895281e3 0x5be18d834b0655 0xbea0c0c3a511c9)) (q (w 0xb161b98b7b130e 0x174c536858f12f5 0x29b40ff89ca85f7 0x109e18d834b075f) (w 0x1154229867d118d 0x7e44e58aee888b 0x2bbc47e89dc88a7 0xd34546445583f2)))) (q (q (q (w 0xb740f882848b5f 0xb4c1718a248c0f 0xb8c4ae460d8e62 0x18b61a68a9485c7) (w 0x19ee0fc834d049d 0x2fe2395c34d142d 0x6b434f4755840a 0x174356869a8ef7)) (q (w 0x222e0f88332900f 0x172456c9c70ce1 0x7a439e48c78d5a 0x38e07183329233) (w 0x246248ec5d70ce5 0x13e433c49598baa 0xba41de44f98baa 0x17562ea867892f7))) (q (q (w 0x2fba0ebc1d71201 0x4045b849019616 0x6b417683c4930b 0x26ee1f1840c930f) (w 0x14e24dec5a511b5 0x2382214c5370852 0x12ec46749c79746 0x165457549d591ae)) (q (w 0x16542b549d98ba6 0x14b458d8b2c93fb 0x12dc26f81a90332 0x276631f89d88333) (w 0x16542e788ff065d 0x285e31f864303f2 0x24ba456c8ad1695 0x28d61728a2f9342))))) (q (q (q (q (w 0x25262d083f31291 0x284607083571421 0x104a3d4c1ef0f51 0x18e03183e908ca) (w 0xfa64388657119d 0x110c232c03d02d1 0x285a221c0890542 0x173c2b54a8d81c2)) (q (w 0x195c4474a9583f2 0x19544494abf90be 0x23fc1954acb90be 0x6de22281b691ff) (w 0x1e9a050c4450141 0x11143d247a7888a 0x26c622289b08f4b 0x278a498c4451261))) (q (q (w 0x11144c149e3888a 0xbe622282f89307 0x26aa556c4451559 0x11144f449ab888a) (w 0x26be22289ae93d3 0x2a0a4e0c4451381 0x11141cb4a83888a 0x7e222801e872f)) (q (w 0x22a21b2c44506c9 0x111451448a9888a 0x76222801c9453 0x7aa00ac4450029) (w 0x11144f241eb888a 0x2b762228b0293cb 0x2e2a558c4451561 0x111425a4aeb888a)))) (q (q (q (w 0x278622289e0896b 0x1512239c44508e5 0x11141af4545888a 0x25f6222897c86bf) (w 0x29ca317c4450c5d 0x11144054a73888a 0x2a162228a849017 0x3c20f2c44503c9)) (q (w 0x111416240f1888a 0x11165e2895c858b 0x88447082e9145d 0x211a517c6430356) (w 0x129a517ca2f0442 0x7e4417411b8236 0x194c46e44a783fe 0x232432b886a9607))) (q (q (w 0x2c2e3298868960f 0x2c6e428865310a9 0x236a581cb03119d 0x233259fc86f0caa) (w 0x232a5a5c86f0cae 0x2c2a5bdc86d0cae 0x25441df4b0b8caa 0x194c46449518356)) (q (w 0x194c41f4b8b91a6 0x194c4664b9b9086 0x14843404bd591b6 0x223c329889297f3) (w 0x2c2e5858b7a9823 0x28ba5bdc6551061 0x30aa60bc6110d1a 0x1fc5414c1987c6)))))) (q (q (q (q (q (w 0x14544df8c258cfa 0x21c2545ca8b00aa 0xf12613c8dd0caa 0x1aca614c1ab0d1a) (w 0x13145c5421f843e 0xb946144c2f897e 0x190c3448b5c9853 0x7841184c338c7a)) (q (w 0x12fc2628b06986b 0x234c32a886a960f 0x30ee34488d4986f 0x30f646f865311a1) (w 0x2b7261fc5a91091 0x13ac3dd45458a8a 0x310e5818c4181c2 0x225a622c0011735))) (q (q (w 0x2f445174c47951a 0x311e6238894945f 0x2362624c1b70f25 0x1c34522891f166a) (w 0x38450b832f11c6 0x2394468884903f2 0x2cf446a4c4b8c86 0x22dc44f87e511ae)) (q (w 0x16745214c4d945e 0x2102628cc4d189f 0x211460b859d1486 0x311c41a4c1798a2) (w 0xbe260bcc17188f 0x107c21185eb0b0a 0x13142908a9d0c66 0x286432e867d07ee)))) (q (q (q (w 0x16162cb85fb14d6 0x2bac47d89d910b1 0x2dfc497882b0e16 0x1fcc46b88cf07d2) (w 0x23524ecca8d0c86 0x2fac4ec88e11882 0x161460b8c4f0242 0x1a1c52849d99896)) (q (w 0x211c62780e11082 0x16144ec8845107e 0x1b424ecc63d1896 0x2362546c63d0d12) (w 0x239444c8221098a 0x305e4ec859f0cba 0xb5631782d5103d 0x167c32e87f307d2))) (q (q (w 0x197425282d48c5f 0x248454642d58b3e 0x2afc5a5881f925e 0x89c2c2862f05aa) (w 0x167c0908643182e 0xf1c1a14a8d93b2 0x1624114840112fa 0x2c1a1e3c7f714ce)) (q (w 0xb5407087bb09d6 0x2a341e382270c5e 0x27642cf865d095e 0x13ac42043c78242) (w 0x3843d78c4f1466 0x20fc42385850966 0xd64320863d1092 0x4841e38001078e))))) (q (q (w 0x28bc6268840878f 0x29ac250865c8803 0x1b9a250c5970bf6 0xf1e1e3862f897e) (w 0x239444c881f11c5 0x167c400481f8c86 0x1c2c2368a1292fb 0x24bc25f85a311b2)) (q (w 0x212444c881f0442 0x190c47288df187a 0x2a2c46b481f878e 0x1ca41a1837b1842) (w 0xcbc37688f1041e 0x23840fc80e105d2 0x190c4238b03184e 0x4ecc3c71722))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,11342643257),(6,14942159955973048942596),(8,296760788041313190439944448717391366594693),(10,128657491853445),(14,128657491853459),(15,128657491853475),(16,1080952980809744496),(28,13691822217),(31,108312365539474),(44,732891937394506636878170759173),(46,1188963496839159812),(47,1188972292932182020),(49,1044953874564259973),(51,1044930232648343685),(56,1085491218543345816),(62,66498041368780108037496965),(63,72544367756496607901319313),(72,14942214005766452543494),(79,103366643687583),(80,95668115996806),(90,65803925516475790999507945015663132678),(100,124824616366432827151122451),(102,117658147291287),(103,842259452048605331),(106,1387139474911371283),(111,38688873147385472677519365),(113,983017480915924712065113235462),(119,10470228117),(120,102815948365981),(122,9408920467961110290625),(127,139653010497561),(131,10256777031044749778962),(132,1744450650320982405170890815881220),(136,999917878961758361),(138,316950432973853925005018472485),(140,118210252169375),(141,65289927250954462520598674),(142,963857191877664914),(143,963870386419851410),(157,85837127659277656353087508),(160,28683330126454147512456834814838538996538088325138),(170,316950432973853912358889848864),(183,169329153204260),(185,25942680003083386629978382538154258800297690316804),(186,1085497268139065489),(192,105015911309436),(194,65893578467996486855745682),(201,1531274456679522324),(204,151403494804955460603148199727926607935658578896188620331068629012),(206,128101426372633),(212,693275741697817789794676277265),(216,1947304459941199242945950717706246),(219,1013405584475791494),(226,4722929486155286511641),(234,1603350194404270085),(235,12961311711839042777250506621497425924),(236,1924905699427054138844654218362020541764606029068599607300),(239,124825206662251983023669283),(242,596749063320563530166000779398),(244,14647012054643261980678),(245,1085464828318040198),(249,267898183950914175001502019993498514414306740859355140),(259,11544101029),(260,7969957324525684195460),(262,3383639),(264,1582191373794258791636246970105860),(270,10847144907794660253730),(271,9924807708507631837218),(272,563003284097794073),(273,4612194984563271254057),(275,1148545463831879849),(280,819750800968704162),(281,1035923583082487970),(282,1144046259633397885),(283,1035927981531652258),(285,130870942871226972125978665),(286,421996660355358394052522362193109764456468),(294,4722929499900859965476),(297,38690238328066108563947540),(299,4722929486153340190745),(310,15906414724),(317,1058452027922145455),(320,869299743993495686),(329,37726371512884956802973384372658518878577282498566),(332,71636086715060426458071173),(333,72543814002838642715271224),(339,693273020692386448246155976724),(342,139653681987788),(345,108203214755541699262816303),(354,869297543762387078),(359,38690238400123704749301785),(362,9408879909722786177176),(367,732891937394493123879929782280),(369,144294678971646624732516993322805295824902),(375,1582186420220897410657437207363590),(377,1843369),(380,1085464828586475654),(381,4722875450107590213677),(382,128654404575399),(390,1044941227764777105),(392,140200014897321),(396,11400664367031531667492),(403,119988322769652000655196164),(412,93700274384203823356239922),(429,11806492703663296028689),(431,77076142267900561949171846),(433,584365431650461100515561529484),(434,58337570675921678262050950),(452,93696104717478324525588505),(453,1523770),(459,869299743725060230),(464,102816619552937),(465,17046904872),(471,508963386500202541),(475,846828062902787512259419234386),(476,139650191007769),(480,1391682661991153756),(483,15503122457),(484,26599393549778999281131525),(495,887298196832829572),(496,109412279795844),(500,117659959001207),(501,13691822212),(503,21878194247),(504,21878325319),(506,15436792007),(509,128108004565142),(510,14020088508102336061532),(512,72543814074892935064125465),(514,316950432973853925004884025369),(525,14942340130748496445506),(526,923326993851793540),(530,756693807639068712),(531,508963387104223277),(532,106390194929471083827011616),(539,1044953874094424196),(542,1044956624082018502),(545,507612242114560930430376452229),(546,517250467903283076358683720499479365943302),(551,1080987069898653840),(552,139648849559684),(553,486445388363350057),(554,486445388564725801),(558,1513262256791060496),(559,1513271052884082704),(562,66497856797758229383839877),(569,9408708775685926494342),(573,846849518679389722198607069271),(592,140203907670231),(594,1499271),(595,11544100901),(602,77077913380538559080308870),(615,1531276106215915540),(617,15385161086951720943684),(619,8154447273364171366557),(621,999920078253678749),(623,1531277205727543316),(631,14020102025498287939661),(636,14020102025498623320093),(637,6896326306411387140990414398652436),(641,15034196124),(642,139646634565697),(643,12618104419557713690646),(647,1576312652513886238),(648,1576312102422495262),(656,1008928926708973726),(657,1144037465621479582),(658,1144036915530088606),(661,93393098625424360997068820),(674,7121289989798757638278),(675,1607853794636169308),(688,1008906378532036633),(689,316950432863150942564624302130),(704,8560329690579020873890),(706,140203907670230),(708,127005875314844),(717,8892371075659052949640),(727,169328482033705),(731,124826092376219787239112746),(733,1067482317055295675),(746,14020102025498623443021),(756,16108069036),(758,169329153237017),(761,111225898279992141828972585),(762,1648379043718709294),(763,1648378493627318318),(771,11068532868722635128873),(772,1080995317913796782),(773,93392766444406249623830548),(774,17614096554156082120668578286408024070),(775,1144045712898310318),(778,468422744321892377),(779,1582191371074175688496132072275974),(780,14351864145614343290884),(781,1044931881915941009),(782,196266583949337),(783,1769577),(784,140202833797318),(790,1396172513494884393),(791,1892567),(795,9408924974308643963053),(808,15643388478538002350130),(812,1787994479853748278),(813,7010605016258240872572),(819,14757953772948514619450),(829,10920940896236622626824),(839,66497856833785376866992273),(840,14352044320389790793794),(841,14499438098204019703812),(842,14647012050793696116740),(843,1148548761897353430),(844,14794766178158820032578),(845,14610172612439680614406),(846,15089733908562725355524),(847,15089787958356128956422),(848,11400650846886532186148),(849,3481897),(850,4722929486153944170516),(851,3547417),(852,23575750763100529028571140),(854,3252489),(856,3219725),(858,3350797),(859,14351918195407746891782),(860,140203907670182),(861,15532708014095745040434),(862,14794640053176776130566),(863,15938536383717355175986),(864,1387139474911297541),(865,463909248217456660),(866,169328750559257),(867,3252503),(868,8634058123376297779257),(870,3449113),(871,3514649),(872,1711438235534573681),(873,21270041536699583187071434083579592774),(875,3350811),(876,3514653),(877,3547421),(878,1947304454500553425822304321011718),(881,3481969),(883,1892568),(886,257508454977724304683071471636),(887,3547433),(888,3219755),(891,3416365),(893,3481901),(894,3547437),(895,11252865191024542220294),(896,8892375593004522053808),(897,106115556941882),(899,316950433490412303610844315673),(900,2629913),(903,3547445),(904,169328750395412),(906,3449143),(907,118781573940590636859768898),(908,3547447),(909,3383611),(912,3350847),(913,1035916984536039526),(917,3984960620922673635364),(919,3547457),(920,14499618272979467206722),(922,3252551),(924,1076457628526428294),(925,169328146489364),(926,14610298737421724516418),(927,104465886945443),(928,3514711),(929,15053020595190753755202),(933,963859390498111574),(935,106391412554193186641870928),(936,96718788228419618752356384),(938,71333560125763489614766213),(940,131403183644834),(942,864780198695960640),(944,1531272257321148436),(945,1765463836863447070),(947,819744202422255670),(951,17114579007),(953,3514721),(954,729666712316706840),(957,1012664271464551554390421651462),(958,17114194087),(959,3121509),(962,508963386097508372),(964,89070240825468),(965,4722659250934244442137),(967,1008895386771816544),(969,77077323026176456141308038),(971,846828063013467976701676544082),(974,1540282755446136857),(975,4722929492200654143508),(977,316950433490457340159290130482),(978,6899906537417474179206),(979,5172611206156295420621191768121478),(980,20771398479256600583629476418585411588),(981,11437512784544570728470),(982,92369446019100),(983,1080956277935153192),(984,37726371519691933227391263385283316031883854266372),(985,15237560108916996194354),(986,62870636635070970534658181),(988,846823530316114935664161259542),(989,535978939098005524),(994,1148521271623344298),(1002,12987070831177568362521),(1003,20771479616322655426023469252228661254),(1005,37783433354948290946506777),(1024,1900759),(1027,193132549882357630730099539972),(1029,9408708775685859287174),(1039,9371810772939870502937),(1052,1787965339372404740),(1054,1053962173263708200),(1073,986394433817075869),(1075,1008911878305325169),(1083,140203907670214),(1084,4722929483406507442201),(1085,47832447000584),(1088,96718677692073663105728537),(1092,1148520721598988442),(1093,1387139474575925268),(1094,105565331324985),(1102,2548021),(1104,4353710855362367897620),(1106,855787295844049043),(1108,7010587004059828691102),(1110,2596457951153457591199830930300948),(1112,12949965645805820968966),(1114,140203705983159),(1116,107900983327660189825122374),(1119,1085495067505197165),(1121,436884901338488840),(1123,1787942247279435780),(1139,96718788444595699803684909),(1140,6937351636592926365221033232228383),(1141,37782510927669312306429972),(1142,3416373),(1143,1711438235534458939),(1144,3449141),(1145,1711438235534450733),(1146,2150158270771006118228631549427716),(1147,3416405),(1148,169328549224468),(1149,3481957),(1150,2924853),(1151,3984965148162337947684),(1152,108205871442480931344859239),(1153,93696104717478324525719593),(1154,3383607),(1155,97019507036796783646097433),(1156,3383655),(1157,2941285),(1158,107900983327660189825122342),(1159,4058770141604397555753),(1160,3416445),(1161,316950432973709793872279167024),(1162,37783433305396048984211481),(1163,14056995480657270865952),(1164,2150158270771006118232481115291654),(1165,169328750559252),(1166,14020102025499227594797),(1167,3514709),(1168,3121461),(1169,37783433354950488090935316),(1170,11806492703664705372185),(1171,20669980713),(1172,169328750559273),(1173,11437512784544570728486),(1174,14020102025497213968421),(1175,169328549183513),(1176,1013416030708703366),(1177,76775681921134051944956078),(1178,169328549183533),(1179,1387139474911502377),(1180,8707732492637753811089),(1181,855787295844065437),(1182,15237560108916392214578),(1183,2793781),(1184,3121467),(1185,140202632290487),(1186,309511609214935383419042078742),(1187,1711436585126092892),(1188,127008022913193),(1189,106390194929471083826913309),(1190,115154907193743536816980016),(1191,100065759690809),(1192,2596388618048038926263045560139801),(1193,316950432973831394360752996384),(1194,427446163439695988188661863106101801050162),(1195,846844688030451563341510230041),(1196,170159961016954810958461577483912569044998),(1197,12282282143),(1198,2150158270771006118235229424582662),(1199,4103511359879034376757658085426249045511487494),(1200,19607897928538539447156311339269521416),(1201,65287639638496748743229572),(1202,1004422574141300882),(1203,2548009),(1204,3449189),(1205,2629941),(1206,797230050293841964),(1207,2531629),(1208,1711436586065690653),(1209,1531271706625384468),(1210,85838345315523856779345932),(1211,1148524020469555354),(1212,3416421),(1213,96718788444595699803684905),(1214,15503909033),(1215,3121453),(1216,12545173129391166128148),(1217,100616119697552),(1218,531472588946726937),(1219,96718788444613292191055889),(1220,1391669466039353380),(1221,1582191373794443236556237485244420),(1222,140203706032311),(1223,1013416029299327112),(1224,13171551798108588179548),(1225,3449173),(1226,1711438235534327867),(1227,127008090284182),(1228,140203907670206),(1229,869298094726373552),(1230,8892375573760652378248),(1231,38688024556625685660303380),(1232,11400664334042692714528),(1233,554626153516774707917492453380),(1234,187470088273940),(1235,1900697),(1236,1391660668872589332),(1237,7010586999660439797894),(1238,106115422937238),(1239,1148524020670529670),(1240,9408708775684785438854),(1241,1013430876934611104),(1242,6085460710890110692861538700902412),(1243,1384601),(1244,140200283398294),(1245,1044949476047913029),(1246,1049465168356835430),(1247,140202833797310),(1248,1148522920890466438),(1249,96718788372538105765756959),(1250,1711438235534327859),(1251,14496530544),(1252,725165861937872960),(1253,196266584064036),(1254,553999933335076900),(1255,12618104422856315822102),(1256,72846340916446987921522864),(1257,1391682661991268460),(1258,119305333899350),(1259,111225344855152483302383633),(1260,5172608725438225864349021599367193),(1261,1603350194404778025),(1262,169328750559268),(1263,127008022913177),(1264,9408924972107473207430),(1265,1085473624947933318),(1266,8523265057397478129798),(1267,415961757322706005379592093700),(1268,77077913200373681049804934),(1269,193137688850243785514731831302),(1270,869299193029795985),(1271,169328549068825),(1272,140200014782623),(1273,89464310932993562019962916),(1274,1711438235534458979),(1275,114861087521699731826606116),(1276,11437801045707047976967),(1277,1914157946280706116),(1278,13134590746619298521124),(1279,118209782268057),(1280,1387141124581597225),(1281,1085497266528452777),(1282,1531272257321074713),(1283,118210252169369),(1284,96718788372538105363095583),(1285,96718788444595699400908832),(1286,15385052980216275828741),(1287,13134590744420610842665),(1288,1261061226339966998),(1289,1052321879733467157148897574953),(1290,972895730301067417),(1291,4612222008909210394644),(1292,140203907670175),(1293,97021019827456608211435552),(1294,1058449279075852442),(1295,127006345191593),(1296,7969961814377993765000),(1297,980563363789814067391489491010),(1298,14462598659850004201478),(1299,139650862096409),(1300,869292046472691846),(1301,869297543829512349),(1302,93694961032856553415655449),(1304,100066832883737),(1305,37783433354950490037305364),(1306,316946804609790422300546564121),(1307,1387144421774139412),(1308,1387139475246972948),(1309,169328482000916),(1310,89464347826477860947042312),(1311,169328549224484),(1312,1531291499445813268),(1313,1900769),(1314,1974497),(1315,12544348973408136609812),(1316,14056968488198980911154),(1317,108864805871769),(1318,1715930838636183588),(1319,4612172464367922995236),(1320,4722929499899786092564),(1321,122060220317833),(1322,11437512781245968597014),(1323,26598434292055672545771528),(1324,15503909014),(1325,10920981429183494561800),(1326,13171524772661257977906),(1327,16175005865),(1328,9408924973208125759665),(1329,3394597271413501345812),(1330,123709958054038),(1332,139653413257335),(1333,1148550411701772486),(1334,195720653889581),(1335,38690238400125904175644740),(1336,12618469227620272365590),(1337,7932969247040181764230),(1338,114362364010649),(1339,106115422937254),(1340,8855234388183685071007),(1341,111225898279995991998603281),(1342,130870057148278909912268836),(1343,7969961814378463568008),(1344,1013431976445870225),(1345,1148522920622030982),(1346,869292046204256390),(1347,869298093987963033),(1348,693275741697817783197606526996),(1351,4612172464367923036196),(1352,140203907334319),(1353,15571099801),(1354,13134644792564009156649),(1355,104465886994601),(1356,1531274456747139092),(1357,127008492945623),(1358,1148550411634475184),(1359,92369177583640),(1360,9408708775136103604384),(1361,130307162087642),(1362,140203907702974),(1363,1058450378654703789),(1364,1058450378587480221),(1365,12752183431),(1366,855784546192572560),(1367,38690238463176298958831636),(1368,869290396399935622),(1369,911162558709718157057434427433),(1370,1891582220629393500),(1371,855787295844180131),(1372,13135468948547038543908),(1373,119997251088369715157041158),(1374,130857454854359),(1375,963875885588340800),(1376,1148524020133920928),(1377,11400664367030457794580),(1378,13208400242012188368934),(1379,2150175607069896720337866078683142),(1380,421969742677092898114105378711087295365124),(1381,1035933479626268736),(1382,2292174757820739162940200003551238),(1383,1053962173263904832),(1384,4353679320268096610326),(1385,15973802150),(1386,732930326656010581975555711012),(1387,30830486412029406969200646),(1388,420603628787006256175701531918310716899334),(1389,15053020599040051101762),(1390,7121289989798757662854),(1391,1144036915731415198),(1392,2810137),(1393,1053962173263822902),(1394,1008892082800304153),(1395,963857191877664917),(1396,84630378686081857726087176),(1397,9408708772936878891142),(1398,277330608654923736974124138512),(1399,195720318345257),(1400,316932297167877621877611692052),(1401,36264825269981265463183259767545767794379048665092),(1402,316932297278594116765081567249),(1403,841880227990969034623275892749),(1404,10330573028832560971783),(1405,102767181178441357364273177),(1406,4612194955974827909128),(1407,104465885880343),(1408,855787295844196525),(1409,126458199507063),(1410,19608019702233996458672799008914849812),(1412,1603343596932366372),(1413,126458199982199),(1414,963859941059395735),(1415,973128469445687182570123968548),(1416,14610330273065281896514),(1417,1860053724232704050),(1418,96718788228419618752290857),(1419,186922882850836),(1420,9408708769088655196294),(1421,1035945573583085612),(1422,517249969199395741771411336494911381028870),(1423,15237830327094399754299),(1424,96718788372538105765756957),(1425,84628054292737532555853841),(1426,1603340847951454243),(1427,262470492037476332792721752068),(1428,108207679151342560238952546),(1429,128657491853436),(1430,31060032041904160473543793246952518145326656421904),(1431,186923151458371),(1432,140200686051478),(1433,96718788228417968947798033),(1434,1531292599292977177),(1435,554629177676250378731163729936),(1436,76770700660638330011238416),(1437,11400637341584805478450),(1438,309519164853738530809942581254),(1439,1080990366620901488),(1440,245139331487481008941919420420),(1441,6491148538203333280464290913337375),(1442,106390194929469984315006999),(1443,1603340298195673129),(1444,316950433490412303611649531924),(1445,1080981570527879280),(1446,111225898279995991730290733),(1447,1148524020469522592),(1448,869298093786661009),(1449,8265010643660253265948),(1450,132506252443808),(1451,13134644787615803744297),(1452,1391682661991022651),(1453,209460723597348),(1454,38690238463187841683177513),(1455,1035923583283822759),(1456,8892199942721302167709),(1457,53332152868889),(1458,13171538280711696687196),(1459,539060440918986535972388533450929365827590),(1460,140203504681135),(1461,5172611208271731241102043914969222),(1462,4169428062209994760233),(1463,70427898882314430940627089),(1464,531458844581371926),(1465,2810165),(1466,436896996302069785),(1467,103065279977135281921474630),(1468,35666780080896968118288404),(1469,819747499144962088),(1470,38689205188783198704107549),(1471,436896996369252381),(1472,193137688850243783865464389638),(1473,12618104422856315822150),(1474,1582216129874555527191914881269764),(1475,15436816583),(1476,96718788372538105362980881),(1477,1035951073959796832),(1478,309521886412716319656584298516),(1479,1607855444104937569),(1480,131956831748201),(1481,1711438235534499947),(1482,855786745148711066),(1483,10920981429183494561830),(1484,29231460138606606613491561500529595238517309833222),(1485,1035945573314650152),(1486,886437308456641222540566257762),(1487,628940037776913479627451900052),(1488,1769641),(1489,1974488),(1490,9408852908468738457753),(1491,1148537216421052599),(1492,1148537216421077175),(1493,1603340847951675433),(1494,1711438235534319645),(1495,1711438235534368859),(1496,15503917225),(1497,15571017881),(1498,127008022798489),(1499,14647012052442963558404),(1500,983043179517860693355618607110),(1501,980472087565864149586362368006),(1502,972864940955304072),(1503,140203236270255),(1504,14020912675081622585389),(1505,1603340847951798340),(1506,208915800236139),(1507,1148524020469522608),(1508,140203907358895),(1509,11806492730053186011177),(1510,15385147566806989733924),(1511,127006881947814),(1512,131950053171265),(1513,1044928033423917201),(1514,1080990368768385136),(1515,12544348967906618581012),(1516,105565330546729),(1517,105565331456057),(1518,105564391800889),(1519,140202833830078),(1520,1711438235534368845),(1521,986392784616775837),(1522,96768365985945),(1523,56826413396900891879309452),(1524,4612172457768638513172),(1525,123159664853081),(1526,123159664336921),(1527,13208400243661858463782),(1528,563000534915981332),(1529,1085473625686220960),(1530,126041880303554044535013396),(1531,13540261456164526620678),(1532,9408848403769532596382),(1533,169328750469140),(1534,563003283695050772),(1535,70126183859674299409703048),(1536,14647012060141357146118),(1537,1085498367650930864),(1538,1603343596999467044),(1539,7121289991997915218074),(1540,1603350194404778020),(1541,1148524020469555370),(1542,1711470121371664476),(1543,15385161086951720681492),(1544,1035945574925262912),(1545,4722659250933976137769),(1546,13134644792564008910884),(1548,972895181215957061),(1549,131956831232041),(1550,11437373172956122243097),(1551,767580859511283963824234233881),(1553,8855446054062535483441),(1554,5172608729671569603230724852736134),(1555,126456052023415),(1556,96718234970215894076465177),(1557,972895181216448648),(1558,1071974373085733030),(1559,126458400792672),(1560,131952670539813),(1561,4612222008909814497321),(1562,819750800968704165),(1563,1035951071812313184),(1564,973123632967573384573434773508),(1565,8855446032624005152833),(1566,139653413519479),(1567,17047560232),(1569,69521130370286413110771737),(1570,8486466127797521162280),(1571,72542633483272217585713177),(1572,77077323026176456141283462),(1575,1892577)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2185296,get4 s2185296 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2185296 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28be5cd8c3317a9 0x2824ecc9d9078e 0x19f40c582cd00fe 0x188428a805514ca) (w 0xf1c20089d9137e 0x2c0a40fcc47103e 0x12ec40f49d9945e 0xf1c62389d90802)) (q (w 0x207e25f8ba28803 0x2e2a517c3c71606 0xfd460880710442 0x100451783c70242) (w 0x2a2e2ff80a094cf 0x2a0c340867f0a3e 0x14402a84aa951b 0x12fc5d18400960f))) (q (q (w 0x290c5c5440194ce 0xf1c6088b030442 0x1002533c4010b52 0x100653384bf1742) (w 0x22b627586871159 0x1004533c00117b9 0x2e8c47144018242 0x23944248a17097e)) (q (w 0x305e1e380e1187a 0x3fe60b82f301fd 0x1d84584852f0331 0x12dc09387bb140a) (w 0x247c35188fb0dc6 0x1c2c46b80f70d9e 0xcbc4df83450e1a 0x16441cd80e111c2)))) (q (q (q (w 0x309c46e8a2f03f2 0x190c46088471606 0x100407f83c70c82 0x2e2c5f58c428333) (w 0x23aa297c3c70242 0x190432180e1096e 0x2e8c46a47bb8332 0x1eec42080e1142e)) (q (w 0x285c5ea47bb8332 0xf1c5cd8a4501c2 0x2dac03f41998332 0x14544d7867d08de) (w 0x1eec0cc8b07137e 0x3fe20080ff078e 0x12bc25f8c43185d 0x210a07fc3c701fe))) (q (q (w 0x12fc297419996f6 0x3fc2d482f30cba 0x20f404282a281ff 0x17742fc8631105e) (w 0x78451985c10f5e 0x2d7c25b84eb14e6 0x210428d877d0466 0x19744df86810686)) (q (w 0x2ea41cd898d01c2 0x28c44248847094a 0x311420086410c7a 0x4841e380ff06b2) (w 0x3fe09080ff0002 0x7862fd85990c65 0x2a6a151c3190655 0x18fc54a43c78972))))) (q (q (q (q (w 0x7c00a87228803 0x17ec4c644b9803a 0x5400f878e8a5f 0x7c3a54599803a) (w 0xd22318c015003a 0x52c2cc4349874a 0x1eee07f88168c67 0x6c009806b12c5)) (q (w 0x7e45ad8674907b 0xd54475c68b09d6 0x190c42488d911ca 0x258c0504a178c7a) (w 0x8cc0c7801b0026 0xd141fd83ff0592 0x1974255805513fe 0x285c44c42c98226))) (q (q (w 0x238c1aa8c3287f7 0xfec522884911ca 0x132c5d843fb9132 0x2e821ffcc3d102e) (w 0x3fc1ff87bb0986 0x30cc40943fb87f6 0x3fc3fd8bdd102a 0x1eee4a6867287ff)) (q (w 0x2824a6c1bd026d 0x66c0ec496380d6 0x2536035894c83b3 0xfec2c289a707fd) (w 0x16144d388028b0b 0x288a2c2c59d01fe 0x2a7c345832b1242 0x20145ee880f102a)))) (q (q (q (w 0x3fc31e86431012 0x161424b86591766 0x19662ce83350ae6 0x200c50bc4c30dcd) (w 0x161607f85850cb2 0x194e40686531021 0xcac47884eb1569 0xd544758b028cb3)) (q (w 0x190c5cd8c111716 0x1a2c32c48eb8c7a 0x2f744078815153e 0x196607f863d0c86) (w 0xeac541883d0465 0x130c4ff84a5068a 0x23ac32c883d8226 0x196441e88028cb3))) (q (q (w 0xfec07f858511d6 0x19662cb8a428b0b 0x276241ecc4f0b09 0xd54264865d0b46) (w 0x20f45cd8c110ca6 0xffa41ec58501fe 0x44c25448eb948a 0x200a4ecc4bb0a2a)) (q (w 0x161441e89d911d6 0xb522c2c3fb01fe 0xb564db859f044e 0x20f62528a831355) (w 0x3fc16a89b70ca5 0x284541811885ab 0x1b4181826291d7 0x27fe2d4880084c7)))))) (q (q (q (q (q (w 0xb561fd858505aa 0x200c1ff85971001 0x195c408880d01fe 0xffe07f87ff0caa) (w 0x16164188657107d 0x782511c1e91775 0x2f40618c2b04da 0x8c44f080a10026)) (q (w 0x30cc5a5877d1432 0x14c2c28b0b07d2 0x2f6c1ff8abf0996 0x30cc35c8b4a8463) (w 0x2f6c5858abf07d2 0xffa118c2310b0a 0xfec16a8231142e 0x30cc5d18b3e87d3))) (q (q (w 0xfa45658199184e 0xffc11884c317b6 0x136a118c3fb05aa 0x195c40643e989ae) (w 0x3fc4db83fb8ffe 0xb6c1de43ff92fa 0xb541ff44d78706 0x195440843ff8462)) (q (w 0xffc4db85858ffe 0x8c616a80ff0462 0x19f216ac51b09b5 0x1ac09b43ff8a36) (w 0x25f608989ac89b7 0x10062e789910801 0x3fc40b84cb0dcd 0x2b0405c81629323)))) (q (q (q (w 0x13743fc880f038e 0x19cc33b80e70d0e 0x25a438787bd0662 0x173c2ca856b0f06) (w 0x8a440987fb153e 0x14bc5df8ae70142 0x144066818d0686 0x18f432183450d02)) (q (w 0xfec40a839b0c7e 0x269c31780ff1322 0x1a1c20040b98b3a 0x28545b7839687f7) (w 0x44c32e84a5068a 0x205c61e8a690986 0x204c343824c8803 0x20542d485a3153e))) (q (q (w 0x2e4408863d0cba 0x10044078ba901fe 0x3fc05c86530b0a 0x1614329839b137e) (w 0x93607f80b90802 0x7243048a6107a5 0xb2c29080a10846 0xd0c3408113021e)) (q (w 0xe6c2528345131a 0x6641fd8b3e8a5f 0x163431e89b70b46 0x14bc61b8c2709d6) (w 0x3fc05c84010cba 0x132c1264199849a 0x8220ccc2310332 0x11bc210801300d6))))) (q (q (q (q (w 0x43c30482330142 0xd0c12c84b50582 0x2b042528345131a 0x734549839b13b2) (w 0xfe42a640138992 0x4c58585150c42 0x6642648a93039a 0x3fc05c8401049a)) (q (w 0x6e405040b98462 0x293433940ff8392 0x176403b82888333 0x82628f80a080ef) (w 0x1a02118c4711539 0x6f44c142098412 0x96649f8332849b 0xcaa1fcc2dd15e1))) (q (q (w 0x141c3f040e381c6 0x2b5a1fdc049009a 0x7a407144018892 0x6540d1869a896b) (w 0x3260a180c88a5f 0x50e27680e71531 0xef22c2c2dd0789 0x13c4b1462f85ba)) (q (w 0x190e05586dc8c7f 0xd0c329c2c316bd 0x23dc4c0496386ce 0x1924528498191da) (w 0x27724c8c0e716fe 0x6f409649d99676 0x3ac3c74a1580d2 0x29b442d4a1781da)))) (q (q (q (w 0xb9c34d4a2f91c6 0x4c405d8982949b 0x2d5a530c1130266 0x352534c5510b22) (w 0x104206ac4b50642 0x115c60c44b588e2 0x192432288fe94e7 0x276618e89d891ff)) (q (w 0x2a5608580eb0265 0x4ca25ac5a70969 0x93409a4a99809e 0x26762d2899c849b) (w 0x185a0e9c1d30269 0x115c2054617962a 0x64424e853b07da 0xf8c099813701ee))) (q (q (w 0x2ad60ff83329537 0x2b32126c1130499 0x23ec4718bab0b86 0x123420887530b46) (w 0x1fd429d8a9b08ae 0x4dc0c88475115e 0x3dc4e7850b0a1a 0x15d4315450d8266)) (q (w 0x168c47182e9172e 0xf8c615840f08ae 0x1bbc47b86e3091a 0x14343bb876d0ee2) (w 0x234423a8355093a 0x14ea24ec13301ee 0x23dc3b5848d14e6 0xaac24e875b041a))))))) (q (q (q (q (q (q (w 0x2ef40c881bd0142 0x11d42c887f7026e 0x216a24ec8d10962 0x246c44280f11116) (w 0x123c22887570e1e 0xd5424e80d101da 0x127646884b108ea 0x143658786ab00b9)) (q (w 0xfd424e84eb11c9 0x237c46c8a95049a 0x11dc288424d9092 0x1da418e8b7f14c6) (w 0xb5c0bd869f13d6 0xf141df894b05ce 0xd544c087270eda 0x127627680e7034a))) (q (q (w 0x127425882c911a1 0x132c19a824d105a 0x226446c88c50fea 0x236444c85051092) (w 0x20b2126c4cb0dce 0x1e9442d449d893a 0x25e44ee8a6d110a 0x7e452d86eb11da)) (q (w 0x1fdc2d188e305d2 0x198c4ec457586aa 0x1ac2ba865c8b87 0x226426588df00ae) (w 0x2344258849d1092 0x23143fa83350592 0x132c46c88990a0a 0x132c373824d1092)))) (q (q (q (w 0xb2661f865c849b 0x936265824d0472 0x15b224ec7171449 0x40c108450587ce) (w 0x33a108c33b067a 0x66c3bd40cf821a 0x18ae07388f88aeb 0x1412067c0eb019d)) (q (w 0x10420741fb83f6 0x85c562440f886e 0x1b9e23c8a628a0b 0x1c5e0a48a1d0039) (w 0x53a0a2c14502a5 0x11e4083414f830e 0x53c1b6475388ea 0x3a4360414f86ce))) (q (q (w 0x1b9e06c86e68d83 0xf9c360893f0929 0x26a4360476b81d2 0x5ba3b8c0e907ce) (w 0x2ee4071477b91e2 0x24f2071ca250d36 0x654071493f8aa2 0x252e39983f0832b)) (q (w 0x1c3c1e280d51499 0xabc0eb49a98e5e 0xef41df892b0162 0x252c28340b18696) (w 0x252e4c4816e83af 0x2c24ecc2d71671 0x2c601887ab018e 0x31e49a85dd0781))))) (q (q (q (q (w 0x1784306c60d1731 0x2824275867911e6 0x288c11d4a1d8d16 0xd2c3458a091712) (w 0x276617389d89447 0x1bc22b874f026d 0x132c4ec884914ea 0x273438683e30ee6)) (q (w 0x34434e81ef02de 0x298c2b187431732 0x19e432386610bb6 0x22bc3fa8bc50cea) (w 0x13ac3b586e7118a 0xd2c3458a090636 0x6b405a83c48e9f 0x2c434a83830d36))) (q (q (w 0x1dcc0b788f903de 0x1f0c3e089050e1e 0x1fd4504874f0f6e 0x1b9c34588c5115e) (w 0xd2c18d84eb0ed6 0x134c496816e816b 0x2d439388ed1222 0x2264345824d10e6)) (q (w 0x2d647288d909d6 0x43404b809d03a5 0x2ed42288237019e 0x1bc102820304c2) (w 0x27642d1884917ca 0x173c5cc88e305a2 0x198450e885b0bb6 0x19d433c88850cbe)))) (q (q (q (w 0x231445787f5132a 0xd2c3458a0909d6 0x33e46c88731132 0x23e406c8a230591) (w 0x33c3e1870f02de 0x239446288af0fea 0x93443988990696 0x2d425888d1095e)) (q (w 0x19843d440b591b2 0x19e407480d90cbe 0x2444607816f0cea 0xd2c05a872711da) (w 0x21cc46288af0fea 0x13ac44c868b049a 0x183205ac8e511b2 0x10cc2b840cf9412))) (q (q (w 0x2814402410d885a 0xcaa0e9c3db07ae 0xc8437342379072 0xb264768bf4849b) (w 0xf6e2cf822904b5 0x27ba178c6ff05e1 0xd12216c92f1802 0x138c593443381ee)) (q (w 0x167e4768c0f065a 0xb8a306cbe30b31 0xf5c2b742e391e6 0x945c246e787ba) (w 0x116c50d83c28dff 0x2b8409443c385da 0x994142474f8a0e 0x12fc2d184128f53)))))) (q (q (q (q (q (w 0x27360d38a24925b 0x2a024ecc4e30ce9 0x2f0c24944c7898e 0x7ac30d80a09437) (w 0x89412d461b8b4e 0x96e2d381eb0c36 0x167e4888b930b3d 0x18a250ec0331071)) (q (w 0x2f8c5954a2388ba 0xf5c1ee8568949b 0x1ef41ad844494e7 0x30c44f788f10e52) (w 0x229c45e87ed108a 0x157e2af8492888b 0x29d65e5896b13dd 0xefc17682db0329))) (q (q (w 0x656397870f077a 0x2732540c31b125d 0x120c47c49cd832e 0x190e0238642952b) (w 0x2a6e0cf80dd024d 0xbb40d1c1a30789 0x364190832c957f 0x2b3632584929597)) (q (w 0x1eaa495c0b91255 0xd5c11047ab8172 0x1c5e1ba87168443 0x100225ac06d0969) (w 0x72c2634401809a 0x2b5e05c8b70898f 0x2b42578c6891795 0x7e43954ad18172)))) (q (q (q (w 0x261e34689868e57 0x18ba4c2c6571309 0xd542c2462f86aa 0x14162c885048b0b) (w 0x2e7a450c0b91141 0xd5422a4b0381e2 0xf761ee8b4088ab 0x55237fc0a50dfd)) (q (w 0x2e411d41558d16 0xf0e34683c28477 0x42583c0b91719 0x195c1084011812a) (w 0x2bce05c8af28423 0x2c20f9c64103e5 0x12c40a140b18652 0xca632a85048287))) (q (q (w 0x1bfa1fcc35507f1 0x2e42e14505808e 0xf0e0d683c28b87 0x42320c0e91871) (w 0xd544d44011883e 0xb8e16982e28cab 0x286a0f9c47503e5 0x102a2e8c3e50ba2)) (q (w 0x227451d46ff8c7e 0x233c08988149353 0x2c2e4b580d49437 0x2c9e493889d0c59) (w 0x234a59cc2e70345 0x1c1259fc841143e 0x179431d4b419626 0x2d6e2ab857696af))))) (q (q (q (q (w 0x2d7e2718477155d 0x17362f085cd0e85 0xc8c51644e189c2 0x2dae17288448647) (w 0x215407887170e45 0x28de0fc8a3696df 0x1a6c3e1870f0859 0x65c0d382d305c6)) (q (w 0x262a5b8c925077a 0xcec19e821b0432 0x5c007877496f7 0x2e3607383329717) (w 0x1a5441c81ed0655 0x3a40fe83328d2b 0x246a5cdc69503fb 0x27ba59dc31d1676))) (q (q (w 0x19844ec4a1d943a 0x175627985d493b3 0x2cbc32f842f0d31 0x23dc33a867909a6) (w 0x226a217c91113b2 0x26fc3f04b2f937e 0xd6a5cfc7f50fca 0x1e721adcb230e12)) (q (w 0x176c33c47098a12 0x27645e2895d09e6 0x214c4df88509647 0x17862f086789753) (w 0x22ba5d8c9bf10d1 0x288a597c89f165e 0xbf2511c08b0576 0xb403c42fd8b7a)))) (q (q (q (w 0x288a5dac287050a 0x10ac03c86b10e8e 0xa1c1428629005a 0x1f0c3df86fd0dc6) (w 0xb615a82bb0bae 0x2ed437b87991445 0x1d0c34886b50e8a 0x13cc2f046f7856a)) (q (w 0x226c3f0895c8bc3 0x259626c89648e8f 0x2ee64ae8b1d1665 0x2a2a5ddcb930baa) (w 0x2a2e340867f0a32 0x2f0e2248b831165 0x29a40fa8a7d0f05 0x1c3c5404a7d8b22))) (q (q (w 0x2dcc47c4bd58f86 0x1e725b9c0e10f3a 0x14245fac705041a 0x3843b788cd11f2) (w 0x22341bd886f137e 0x1dbe52283b10242 0x182a600c1eb1405 0x38454084b30202)) (q (w 0x1d1e45987468c17 0xf8c26285a30811 0x119c386891f140a 0x2ec4571892f0966) (w 0x17ec1fa85f917be 0x2682233c9bf0cfe 0x1d1c3eb8a81034e 0x1a245cf8b2f1166)))))))) (q (q (q (q (q (q (q (w 0x17544ec867316e6 0x1a042848bd51726 0x1d1e3448527137e 0x21e45af84f31771) (w 0x1f5e3448b9301c2 0xdec1c183850e8d 0xf142cf87268e8f 0x69c17689a181be)) (q (w 0x1a2443c84f301c2 0x5c40bb8b0495c7 0x13cc07089a096e7 0x24ba4d0c68910f2) (w 0x1f0c2db870f0c9a 0x16de5c985c50f6e 0x264c4978a1d12e5 0x3843e187bd0e1e))) (q (q (w 0xad42db873d0da2 0x13cc5718b7313d6 0x11d4259887916be 0x19fc43485090bde) (w 0x2e407089bf0d02 0x1d1c43288610fa2 0xec4090888d06f6 0x2cb22dbc76f0d12)) (q (w 0x384330865f15c6 0x2f0a2e2c12103a6 0x18f42e2844b137e 0x197c3448bb88b8b) (w 0x26fc45947478cc2 0x17142598b2f0e8e 0x1ca43de89f90baa 0x241410686cf123e)))) (q (q (q (w 0x2a04382870d11e2 0x22341bd8383070a 0x1a2429383b10242 0x288a3a3c63d0c92) (w 0x17143488b1d0e8a 0x64c2ea8b730cda 0x247c37187bd0966 0x21a4284820d0d9e)) (q (w 0x1c14386870b11e2 0x38449789bf0d02 0x1d1c43288610fa2 0xec4090888d06f6) (w 0x18f432486890a4e 0x16dc330865f0c8e 0x28c59145b78ede 0x17fc464851f0142))) (q (q (w 0x1ef4340867f12ae 0x1c144788905041a 0x22dc3f3889f0fca 0xa6c110831b1502) (w 0xe1409083b1111a 0x17162db837b0706 0x15f2336c22110d5 0xf244d1457d87de)) (q (w 0x3e42be864b0ab2 0x38405c8127066e 0x1b3c38289090636 0x1a7c39b8a810e1a) (w 0x2e8a2acc7e5116e 0x28c2ac857d895e 0x255c464851f0142 0x234c3828905041a))))) (q (q (q (q (w 0x17fc2fd831b1502 0x1a0433f87e70bde 0xa6c2e2868b076a 0xec4090888d06f6) (w 0x16dc33683850706 0x2c745998b368ab3 0x1ef45c985d513b2 0x227c3f288f10e52)) (q (w 0x1a241108a81116e 0xec4090888d0ab2 0x16dc33683850706 0x2ec423a84668ab3) (w 0x2bd44ae446790de 0x13cc2338b93163a 0x484446899513b2 0x1f4443088650762))) (q (q (w 0x1ef418e80e10cda 0x119a2dbc5ed11e2 0x19b418e85b70d12 0x15641bf838106fa) (w 0xec4090888d06f6 0x156607b89b888cf 0x12d22dbc9d911e9 0x58a25ac071098a)) (q (w 0xd1404180cd15ce 0x197455585431516 0x1a0428c89bf0b4a 0xfd409080708107) (w 0x58e4df867f0bf6 0x21e404184f71045 0x169432e84af0a7a 0x2f7c090863102c6)))) (q (q (q (w 0x19fc2fc8681137e 0x24445e0881a8a7b 0x1d6c04185e50e1e 0x4744e7801d0ebe) (w 0x1504600834501ee 0x2e42d2865d1556 0x146428489bf17be 0x1c433f85f90d02)) (q (w 0x12cc43c84dd09ee 0x19fc2fd83f50a7a 0x119c1bd8121137e 0x2aac3c9408386ae) (w 0xaac158899f0322 0xbcc26284451862 0x21e426e84e309e6 0x142423a84b316e6))) (q (q (w 0x20c4df8681119a 0xd5c05c846706f6 0x5c4153408381c2 0x1ca43de8bba823b) (w 0x11164ec82a786ae 0x14f61798b3d107d 0x2cbc4df88b30fc2 0x1506041852706f6)) (q (w 0x27ac15388f10bd9 0x150e0bd8b72854f 0x175c0168b930ded 0x138c57182a6805b) (w 0x2be2153c35710f2 0x12cc24b83fb15c2 0xcc006871e87f7 0x25cc006c31f071a)))))) (q (q (q (q (q (w 0x2b2c4f7892f0bda 0x1d7c3ad870f11ee 0x150c24b82a71786 0x3841fd84750966) (w 0x74a019c0b906ae 0x74e05c83d916ee 0xf6644480cd1371 0x64455584c50f25)) (q (w 0x23c15582b11342 0x14241fd81d30066 0x12cc43c84dd0d02 0x484041854108ea) (w 0x2e4233833506f6 0x2f0a019c0e106ae 0x169452140838896 0x23e4df88cd02c6))) (q (q (w 0x28c555877d0141 0xdec1c589eb0692 0x13cc1ee4163866a 0x2cec53183c909c6) (w 0x14640b18663063a 0x3ec07b854307f6 0xed42598475160a 0x1a0428480b901c2)) (q (w 0xcc344808f06ae 0x12420b1c37b08ce 0x27bc49785ed001a 0x1d7c3ad870f11ee) (w 0x26fc19a81631786 0x4840e9854307f6 0x12cc23a8b0501f6 0x142405c80e1076a)))) (q (q (q (w 0x1a2404783570d02 0x361bd84670066 0x341bf89b90715 0x11d42598b0501ee) (w 0x2e43408509011e 0xed434480e106ae 0x36233837b0066 0xce2d28ba70cb9)) (q (w 0x7c4303896f13dd 0xc2c5ab408f86ae 0x23ec534416388d6 0x2ea40f889ef0e16) (w 0xcc42085a302c6 0x2a34469851b0b32 0x19fc2fd85f90d02 0xd5c1bd81210536))) (q (q (w 0x119c11088c90fce 0x15cc59f430b801a 0xaac15a8609011e 0x175c4d0819713d6) (w 0x119c19a837b05ca 0x227c45b8ae30c22 0xd5c00682210fca 0x15cc59e8b3e88d7)) (q (w 0x214c3d280970c12 0x22dc1bd842108d6 0xe2c3f2889f0fce 0x13dc412861108ce) (w 0x8841ab868910f2 0xad45da446b801a 0x1c2c4d086fb139a 0x10b435a82e50bae))))) (q (q (q (q (w 0x1cf43a187311752 0xe2c1bd85ab1552 0x1f9444f88b715c6 0x13dc41284f309c6) (w 0xd5c185868910f2 0x2cfa216c00d0442 0xaec15a808f05f6 0x175c4d0819713d6)) (q (w 0x119c19a837b05ca 0x227c45b8ae30d12 0xd5c00682210fca 0x1d5421d87b48a83) (w 0x2102042c0851152 0x64404285ab967a 0x4744f582b11342 0x1e3c011859f0d96))) (q (q (w 0x1e940788375114a 0x1a1428f854110a6 0x38419a837b08d6 0x119c1c588c90fce) (w 0x1f9444f88b715c6 0x21e427b882509e6 0x8841ab830b0d12 0xb542cc4541801a)) (q (w 0x13dc412842d0a82 0x23241ab887909ba 0x1a24006838b0442 0x45c3c742d58616) (w 0x1cfc1a28aad00c6 0x2e02031c3a10b52 0xfe40478197034e 0x464031408f81c2)))) (q (q (q (w 0x1a242eb808e80c7 0xdec03185aa87f3 0x23243f2889f116e 0x12bc18584670716) (w 0x18e006822105aa 0x2ea40ff831913dd 0x173c2c7878f00ce 0x4641a28aad022e)) (q (w 0x2cfc1d085a90e7e 0x45e1c588c91082 0x7dc48885d50b3d 0xf144cf81f78e4e) (w 0x183216ac2e90d12 0xb5457283751552 0x18c08b83f910a6 0xdec1c5830b0d12))) (q (q (w 0x22dc0708357066a 0x119c11087e5113e 0x29a45d44063801a 0x21042cc85a302c6) (w 0x2a3401988d30a36 0x19fc2fd85f90d02 0x1f9c1ab81210536 0x111208bc2211192)) (q (w 0x1ef408b82d58d12 0x17b438588f111f6 0x1f94031837f0702 0xdec11088b7113e) (w 0x273a031c00d08ce 0x254a185c20d0866 0xdd43ac442d8b9e 0x25144448369104a))))))) (q (q (q (q (q (q (w 0x1cfc4dc80f7019a 0x2bdc14144458242 0x1c34385891f0df6 0x23c2e689ef0d6a) (w 0x138c070835b03e2 0x23e1ab887909ee 0xdd404a8be30a41 0xad404788530f4a)) (q (w 0x13dc4f588250562 0x22dc19a887906b6 0x150c3f2889f0fce 0x210434080b901c2) (w 0xd5c43e867f088a 0x18c24b84750966 0x34110837b08ce 0x62426c8520811f))) (q (q (w 0x3dc1a486531112 0x111404783b5160a 0x1a0433f85090bf6 0x11d424b837b11aa) (w 0xd5c05c80630966 0x88443e846701c2 0x108c13e408f801a 0x22241b4852106ea)) (q (w 0x26e434280cd031a 0x33609084450e7e 0x1664290846b0d09 0x1e941ba809517c6) (w 0x21041fc88531552 0xaac27b8825019a 0x23c34482a710f2 0x125c19a837b10fa)))) (q (q (q (w 0x1f9444f87e7116e 0x12cc07085430442 0x2e41ab806308ea 0xf22047c00d08ce) (w 0x155c3d88b37034e 0x17ec4e788d301f6 0x2354340867f0a12 0x138c27989730fae)) (q (w 0x83448f87290f7a 0x1c1438688f114c6 0xdfc2f6831d1676 0x1f942a1808f0cc6) (w 0x88407088b7113e 0x11d425980b906ae 0x36006837b00c6 0x295a031c7bd05a9))) (q (q (w 0x2c8c0d383c5015a 0x2914471408f81c2 0xe1454088f100c6 0x23143fa88730706) (w 0x23641d888af144e 0x237a13ec00d0442 0x168c1f9870b1426 0x212451b846d00e2)) (q (w 0x12ec070812114be 0xd6e59e884885ab 0xf8c2bd890b0ad1 0x1b4208841307da) (w 0x173c2c7855108de 0xd0c46f8aad041e 0xe844a485a90232 0x238c1ad88850976))))) (q (q (q (q (w 0x1fd4468827d05aa 0x236405c88af118a 0xdec1d88a270442 0x69c458427d801a) (w 0x1b3c3ce81270a1e 0x1c1438684e3041a 0xc6c540810114c6 0x88446287f50706)) (q (w 0x38423a84b30a86 0x3405c83b1144e 0x88452288d886b7 0xac401643a1801a) (w 0xab4234854a805b 0xdd404a8be30a4a 0xb442d8aa90f4a 0x13dc155882d036e))) (q (q (w 0xa9c26e84e309e6 0x238c11a8ae310f2 0x150c1ad88730742 0x9f424b84750966) (w 0x22bc3fb88c50fea 0x88446c80e10172 0xdec1d88a27110a 0xc74047402d801a)) (q (w 0x17b447887bd0e52 0x49c07d83dc811f 0x138c04783b50792 0x12cc0c98b3b0ec2) (w 0x238c16a88d108ea 0x23c4367891f00c6 0xe042f6831d0e1a 0x2364016866306fe)))) (q (q (q (w 0x22bc05c822101c2 0x343fa88c5144e 0x192c149400d8762 0x1aa401584910c8e) (w 0x4ac58b85110a72 0xae35e876509be 0xac137800300bd 0x1bcc34d86ad0256)) (q (w 0x26fc46b402b8122 0x13fc46b402d919e 0x7d4125405f9056 0x11dc247408f8b2a) (w 0x16f416386088123 0x6de1be88708257 0x21aa137c45b0a75 0x117a13ec87d06fa))) (q (q (w 0xba401542938c22 0x10a414988e1146a 0x1d143b485110a72 0xf1405686b70d3e) (w 0xb40d584df1186 0x23043f880e106f6 0xe141c1837d001a 0x247c36787050636)) (q (w 0x23c4394870d0ee6 0x255a015c3571502 0x83448282938636 0x2f42153ca810e0a) (w 0xb4467802b103e 0xd5c1bd800d054e 0xdec153802d096e 0xb2015c357001a)))))) (q (q (q (q (q (w 0x2e8a153c4b70966 0x10cc09342ab974e 0x3841ab837b05ab 0x2121adc00d10e2) (w 0xda4526829902ae 0xf8c030875506ce 0x196c55387a502d6 0x27ac502884706ea)) (q (w 0x193c16882e910b2 0x24bc1e28c29130e 0x1b3447688f70e52 0xdec1ae835b0d96) (w 0x23043f987f106ae 0x1860d5800d10e2 0x17b438686cf05a9 0x216070835706f6))) (q (q (w 0x24bc093831f0211 0x1ca447686cd1596 0xac406f83c50e4e 0x1fc40708357011a) (w 0x2602046c00d1156 0xd6c41586cb09da 0x214441808d00c2 0x3841ab82ab11c2)) (q (w 0x233c0158871054e 0xdec006802d0356 0x21625f89c680c3 0x233c01680610d1a) (w 0x2c12030c00d06f6 0x2e434085090866 0x18423a808d86ae 0xa9c015887101c2)))) (q (q (q (w 0x2d5206fc37b001a 0x4262fc8b2b09fe 0x2e42f6830b0e09 0x1840158871054e) (w 0xdec00686810a12 0xbcc51b884682d7 0x38406f81ab11ae 0x1a8c5cb4299801a)) (q (w 0x27ac15b82990e16 0x1fc446081a702d6 0xa9c05c84750a86 0x42447082f3108e) (w 0x67c4158bdf0cfe 0xdec1ab81910766 0x18406f81ab11ae 0xae00680e10056))) (q (q (w 0x2392030c31d14c5 0xb8a006c00d0056 0x2c72015c5e113b2 0x144206fc5d513b2) (w 0xcf43b287d501fa 0x1cb4482842f0ee6 0x18f433087250e4e 0x13ac48a83bf0c92)) (q (w 0x241a084c00d0356 0x6ac48a83bf0c92 0x65c06f416b801a 0x50214cc3bf077a) (w 0x245c33942a7832e 0x69c01582f08557 0x341df83bd032e 0x5ae345816a8057))))) (q (q (q (q (w 0x254216ac3a50685 0x3408484470896 0x1a2c61d4109896e 0xc2e344897a85c7) (w 0x21b218fc593141d 0x5ac084435b930a 0x198c59d41098d16 0xd76036840c82d7)) (q (w 0xe86006878b0715 0xece18d831d10b9 0xf2643789851199 0xfe60d5868d1249) (w 0x1882209c9851191 0x2a0c545442980aa 0x10ce2388a02885f 0x237222dc0dd17ad))) (q (q (w 0x426469886d0212 0x21aa1adc35b1195 0xe941c544138826 0x1cbc3de829888bf) (w 0xa66006878312d2 0x1ef4495821b0055 0x1c1447889050e52 0x2a0444f88b70fca)) (q (w 0x19b40848221164e 0x18dc2cc402b801a 0x214c2d1847102c6 0x341de8b7105a2) (w 0x138c3f288b7113e 0x117c08b410989e6 0x1c9c47689790bda 0x4242be8878822f)))) (q (q (q (w 0x8843f38a8d022e 0x146c30884970056 0xf9c2ee856e8213 0x9745bd82f103ce) (w 0x295c1dd8057015a 0xc6c2a880e10172 0x23ec5938ad701fa 0x83c47887290e16)) (q (w 0x1c14482892b0436 0x15ba0b1c00d1502 0x8041f3876b0cde 0x340b181a716f6) (w 0x241418d85510172 0x2a0438588fb0e0a 0x19ac23f893c82c7 0xe9c2e08c0c834f))) (q (q (w 0x86e2ff867f0c6a 0x2dec496802304d9 0x28c238843300da 0x58c0d3821b0142) (w 0x24143de85a503d6 0x2c9c38288f11082 0x18440068a810636 0x1f9445b889f0a3e)) (q (w 0x234c2a880b90fce 0x58e25081090d16 0x28da0d3c5a51001 0x69c4208aef11fa) (w 0x168c0ba41a781c2 0x17042ee885305f2 0x58c4358a8d034e 0x42434587e711a6))))))))) (q (q (q (q (q (q (q (q (w 0x502084c4a10a3e 0x1c1423b84790e36 0x17b418e816b0bb6 0x69c0cf81970cc6) (w 0x384492838b0aa2 0x227c45b88d30172 0xac1108117074a 0x12843088497001a)) (q (w 0x12b2015c1090d02 0x49a08bc4a9170e 0x15f40068a9b054e 0x11dc23c871b0d9e) (w 0xc740b587050e1a 0xe2c2ed86690bda 0x228443583a5034e 0x3842a8811701ee))) (q (q (w 0x227c45b88d30172 0x424340802b0d16 0xae0068a450942 0x28403f857f0cb9) (w 0x62c02a867d059a 0x26fc31084bb14ca 0x135a03fc02b0a2a 0x23c4031c0630e52)) (q (w 0x3f444f88b70fca 0x19b41108a8115ae 0x98a084c689001a 0x29b40f388530b52) (w 0x58e46981179812 0x210418888eb1292 0x1f943f382230532 0x424110889f116e)))) (q (q (q (w 0x1fc14d86890b9e 0xae00681210056 0x2a4203fc611010a 0x2992042c0a11382) (w 0x14544388ad701ee 0x2754612802c8213 0x14428a8527092e 0x4241e3851514ca)) (q (w 0xac03f800d0a2a 0x235c1fc88e0805b 0x235c2ac8a108213 0x17b4438838b02eb) (w 0x1ca447686cd1502 0x3401681090e4e 0xe2015c07f0056 0xbcc038402d8e02))) (q (q (w 0xac32c812107ea 0x126c57f857880e3 0x1c1403fc20d1212 0x11144208591146e) (w 0x234c2a8816b0716 0x19fc28485ef0bf6 0x2fb407080b90d02 0x232423a800d0826)) (q (w 0x65e03882210056 0x234c07d8a7114d5 0x13cc10683dd0b46 0x1c143b8855109c6) (w 0x17b418e816b00c2 0x11d40cb83a50716 0x104c46488b70fca 0xac006807117da))))) (q (q (q (q (w 0x1c611080e10172 0x2b5c47880fd00c5 0x1f84459889b1502 0x18e344800d10d2) (w 0x10243cc84570c45 0x15a410083e30b3e 0x163c60484c50b52 0x20c41fa835b0aa2)) (q (w 0x21e427985cf0446 0x1a2443282990966 0x218405c80e107f6 0xac1e48063130a) (w 0xe9c1c54197801a 0x15442f7816b0cfe 0x3124113835b032e 0x207426e84c50b52))) (q (q (w 0xb3c43c87d31062 0x18c23a84b3130a 0xf2434485cf0446 0x38405c802b001a) (w 0x14f4466406380e2 0x65e3f088b31136 0x1ebc32486890ce5 0x1edc51b892f108a)) (q (w 0x1fa0d3c0e10e0a 0x2cf4421407f8aa2 0x17bc0e9807f11b6 0x484340867f0a12) (w 0x1fe25984750172 0x13143f58c49104d 0x1842a884dd09ee 0xeac1d2838b02d6)))) (q (q (q (w 0x69c106808300fe 0x12cc23a82f31722 0x384015819707f6 0x2e41db407f8172) (w 0x141a0e9c4b308ea 0x1cf407d873507e2 0x154c27184f307ba 0x5ac0308b130ee2)) (q (w 0xe941c58663063a 0x69c106808303a6 0xfec03f857305e6 0x18c0cb84750966) (w 0x1c407080b90056 0x5ac066838a80c7 0x234c0b185511506 0x1f9c5f680e10172))) (q (q (w 0x2cf442088c908ea 0x88444f87e5116e 0xe2c0f3879e80ff 0x8a41d28a8317a6) (w 0x16a4188807f143e 0x2cf427b8841104a 0x1a2443c82990b9e 0x227c45b87e50fce)) (q (w 0x18c5f684130536 0x34090822100e2 0x233a031c0e10056 0x12d2038c871130a) (w 0x484217865907ea 0xfb44dd407f8fe6 0x168c2388b8312e6 0x14a4106891f00ae)))))) (q (q (q (q (q (w 0x184382870d1186 0xe2c1d085ed063a 0x6ac04683a51506 0x11d4259807f11ae) (w 0x38405c88cf0fe6 0x34015806300e2 0x67c27d89ce80ff 0x94458483bb0246)) (q (w 0x247c35188fb0e52 0x1c3438588f1041a 0x16540fc8a370e0a 0x149c179884705d2) (w 0x238400680e10172 0x233c259847500fe 0xe82041c0630056 0x6ac34686cd02ea))) (q (q (w 0x20c08488d70e52 0x18c038807f11c2 0xae1ab802b001a 0x2364031c22111c9) (w 0x29d2038c02b148a 0xec411a830b03ee 0x22bc46287f5001a 0x36070802b11c6)) (q (w 0x23640068c3f1485 0xac038806311ca 0x341d88a26801b 0x17bc194400d8056) (w 0x19c432289fc8057 0x1c649d80a080c7 0x24d203fc201176d 0x7fc0b7408391da)))) (q (q (q (w 0x2654490891a811b 0xe0c16983bc819b 0x11345fb85f48213 0x58e0fc82508247) (w 0xf401d837702c1 0x3fc05a403b840e 0x5e43d5416b8396 0x5e616e8b6a82eb)) (q (w 0x27da0cbc0511531 0xb84047419f8bba 0x12640828400811f 0x108c2f541a78936) (w 0x3440b41ab883e 0x7ae12c819283a7 0xd220e2c4b70389 0xf120fbc8890ca6))) (q (q (w 0x9cc6034207834a 0xa92110c3751562 0x16ea113c27906ca 0xc7449a42598502) (w 0x98e2f88b5a84bb 0xa6617682db0db9 0x190a14dc3911601 0xc1410542a782e2)) (q (w 0x18e2167c25f04c2 0x175c33c42d388e2 0xbac16c895c85e3 0xbae48d887485b3) (w 0x1a041bd83a5183d 0x1d5c482870f05d6 0x2cd444b42eb8e9a 0x164445c8aee8617))))) (q (q (q (q (w 0xda21a4c0b90aa2 0x270404286810312 0xda4146836e86af 0x1c3448f830a851b) (w 0x200c447889113de 0x197426584c5097e 0x207c44a430b83f2 0x269c533830a8723)) (q (w 0xc2e41a88950b46 0x21d407b89b910bd 0x142448d89cf0f3a 0x1d5c175820d0e1e) (w 0x38444b8b350e9a 0x444880b91132 0x12bc52289a71006 0x225418585a50cba))) (q (q (w 0x22d2175c391111e 0x68429a430b8bf6 0xe8608989b88723 0xa8c47f864d0331) (w 0xa2421885708333 0x173c22942a38bbe 0x88e2e78222876f 0x6545a18299077d)) (q (w 0x1edc3e1871b0e5e 0xc6c33189130da2 0xc6c22943bf8696 0x2da429f8792878f) (w 0x2c740d143c98d02 0x2e4c5d684f912ba 0xfe649887928347 0xcfc19d8177020d)))) (q (q (q (w 0x104e2ee8546820f 0xa02217c5a3134d 0x11161ea83cd0392 0xbc2209c41314d1) (w 0xa22178c4f10d0e 0x7c4170833112de 0xa405586a888bf 0x49c08e82b7047a)) (q (w 0x307419f832f0252 0x1d5c482870f0d4e 0x38418d80b90e9a 0x3ec0eb40298202) (w 0x17844ec873c81f7 0x168412f41d791e6 0x2b2c2db423d80de 0x25e40fa819e88cf))) (q (q (w 0x1384339419f9222 0x1bc5de44698cea 0x34408446b8996 0x31a23fc843136e) (w 0x59a063c68b09d6 0x19ca248c3750442 0x20f21b0c3611282 0x204224cc10b142a)) (q (w 0x128626584bf15f6 0x237a256c2ff0799 0xe5446f447388e6 0x12e225ac66310fe) (w 0x26bc07a84390792 0x7342638ba50a9a 0x237a07ac5150fd6 0x1621e4c4b5137e))))))) (q (q (q (q (q (q (w 0x27645cc405985c2 0x2f8a25acb930baa 0x2040448b6f1382 0x21541ba87eb010e) (w 0x138618d80c6898f 0x3427dc42f1021 0x14465c486168a0f 0x88413981590549)) (q (w 0x27b441e42a59562 0x146e283889311be 0x224c28d839b11bd 0x183c219451b8a0e) (w 0x11c404b85a70c72 0x6ac0198bf88a4b 0x96c0e88433053a 0x2f1c1cd89f10fd6))) (q (q (w 0x146c46f830f1582 0xd7c29385071126 0x224c18787eb11be 0x26bc10440338a0e) (w 0x12fc30588ca8357 0x6444db88110002 0xd6a104c65d10da 0xdec32e8811097e)) (q (w 0x18444de820907a6 0x141c449830f0066 0x96c3d388de84b7 0x1fac4de820907a6) (w 0x141c449830f0c22 0x300c25c40338066 0x2f8c1b3827b058e 0x247c250865c8413)))) (q (q (q (w 0x36c199870d0b46 0xcc42181f90a4e 0xd6427d425b89f6 0xcc421825b04f7) (w 0x1a84073833084b7 0x96c413429d949e 0xb1e189828084b7 0x11c44f485a31265)) (q (w 0x1fac04b83130386 0xa041b9807086b7 0x224c3f5825b06b6 0x168c10440718a0e) (w 0xa041b9807105fe 0x224c3f5825b06b6 0xb1c1ea40718a0e 0xa042564209879e))) (q (q (w 0xdcc10481c31562 0xcc13d88428413 0xc241bb880a84b7 0x19dc2ee88df10aa) (w 0x96c19588f10f7a 0x224c3f5866309d6 0xcc42181f90a0e 0x2374038887f063a)) (q (w 0x86c23881aa84b7 0x2dfc46585a30c76 0x17042ee88550612 0x23c43de867711be) (w 0x141c44987eb0656 0xc74019884303f2 0x198c12d882709e2 0x210c13d807110fe))))) (q (q (q (q (w 0xd9a019c8dd0066 0x44214071871e 0x2d7a10dc81106b2 0x256408a425b8cc2) (w 0x191c32f825314c6 0x96e12d84eb0c92 0x193c13dc1f904a5 0x228c3f4825b155e)) (q (w 0x13ac01988db1176 0xb1e0fc833084b7 0xc0417fc47f1125 0x1e7c42a81e717ca) (w 0x236c2e7823917fa 0xa6c5ff435b8066 0x2152250c3710602 0x21b4250831b0e76))) (q (q (w 0xd6c43f82ff12fa 0x173c33c87c30e1e 0x8e4275803311b6 0xb1a17fc06f0b52) (w 0x19742c681f9149e 0x210c33c87c30e1e 0x1a1c2e788cb0986 0xb1e275803311b6)) (q (w 0x12c4528864904f5 0x237434384eb058e 0xcc46d89b71086 0xc1c14042c781a2) (w 0x882183c3d5079e 0x1a1c0e2415782ae 0x86c01988db06b7 0xb1e46e82c71022)))) (q (q (q (w 0x2652250c4c114fd 0xdfe1c0837f093a 0x6fc03784c1026d 0x12b60fc847e893b) (w 0x5bc43f83a110d9 0x1f0c38784ad13ba 0x2e444980b50cf2 0x7e40cc44ad91ba)) (q (w 0x13ee4218b910983 0x141e46d85cf093a 0x141c41383c10c55 0x232c2568a6110da) (w 0x1a1c27585cf0962 0xcc46d852711ba 0x23721e0c4af058e 0x12b601988db0d0e))) (q (q (w 0x2154263837502d1 0x8ae1158342898f 0x127441380e705fd 0x2374436834d1086) (w 0x12bc25682c714c2 0x232c25b88110782 0x1bc51042ff8962 0xd541a5884310da)) (q (w 0x12c446582ff1126 0x12bc25b88110782 0xd5423f42ff858e 0x1a441e43c19126) (w 0x141e275899480d3 0x210c1748afd11b9 0xcc46d805700d2 0x224c05c8527016a)))))) (q (q (q (q (q (w 0x644216451b8782 0xba4216c4cb026e 0xcc46d868d058e 0x224c275851b0782) (w 0x2f941fa840e8a53 0x10b409982d10226 0x14a442184cb0b52 0x236c34682c709d6)) (q (w 0x146c1e088930066 0x2b0c315413391ba 0x2b0c47c440f81ce 0x282406f84b4885b) (w 0x37e34687290f7a 0xcc46d82e908fd 0x1a54263887e88ff 0xf1434d837d0322))) (q (q (w 0x261c50484d70162 0x2e445d88a30fd2 0xcc46d868d058e 0x134c2b383fc8163) (w 0x11fc05887271222 0x37c478871502de 0x103c413842d01d2 0x21b446e84eb049a)) (q (w 0x2d434683c10266 0x22ec45187e91126 0xcc46d85270172 0x1a3c4d840b185fe) (w 0x24d2099c1bf06ee 0x175c33c87c30e1e 0x1fac46f813310aa 0xbfc163840f104e)))) (q (q (q (w 0xcc46d86870162 0xf2a099c31b09d6 0x2c40df87eb08e6 0x61c5428a868783) (w 0x210c3f581650782 0x6fc1638133069a 0xf8c52541658162 0xfd44658475091a)) (q (w 0x141c3de8993093a 0xbfc0b2837310fe 0x13ac01988db0d0e 0x2c4099834d1086) (w 0x2b0c39d4165858e 0xc6c0b2882701ce 0xcc46d868705fe 0xc045f2418789d6))) (q (q (w 0x94c0f3818710aa 0x210c0b2882701ce 0xbfc18d8133069a 0x13ac01988db0d0e) (w 0x27b44d541338162 0x2c43f588df0736 0x2820b2c13310da 0x42c08787230456)) (q (w 0x4dc098839700ca 0x61e3f581bf129a 0x39c12d832104f5 0x210c2658187104e) (w 0x13ac099886d02ca 0xb1c01988db0d0e 0x2c646e80b105fe 0x4ce46d85cf09f5))))) (q (q (q (q (w 0x86c0b2c35b11b9 0xcc46d80b11022 0x94e48f8a408163 0x18e3e0878100c5) (w 0x596019816511b5 0x5960b289b71021 0xcc46d86870265 0xcc20b2c16511ba)) (q (w 0x61c0688a4f0632 0x236c0fc85030b9e 0x12b405884dd0066 0xd54449852711ba) (w 0xcc11c8b9102ca 0xcc5d088428067 0x26dc42140338996 0x594019886d069a))) (q (q (w 0x2042019c1650436 0x3444940b181c2 0x1a844f741659022 0x20445c881f90b9e) (w 0x96e46d82390436 0x11b431d830910a9 0x96c2e085dd0b46 0x64c46583c90cee)) (q (w 0x1c34478891f0f7a 0x59405888dd1022 0x2c601988d309ba 0x204405881f913dd) (w 0x71c4d940b18436 0x2f7c5b488270972 0xfe412d839d09ee 0x2c40b288dd0fd6)))) (q (q (q (w 0x237c01988d3098a 0x291446d40b18c22 0x2c601988d30162 0x234c05882f31085) (w 0x35439e40b18066 0x86e331891c82cb 0x2e4c27c88ed02c9 0x2bc43e18727175a)) (q (w 0x2c20b2c6890476 0xd54099425b936e 0x236c344825b1086 0x293c49b413391ba) (w 0x2c213dc5dd0d42 0x4ce09982c7885e 0x2c401984c911a5 0x1534203898e85ff))) (q (q (w 0x2a4c514818f0316 0x62e0e683cf07aa 0x237a0c7c77f0da1 0x234c26488cb01ea) (w 0x2c409988930066 0x9447d850c81eb 0x2bf438584e3014a 0xd3451f845f04f6)) (q (w 0x237c009886d0636 0x163409088bb1146 0xb842e980b11526 0x224c0ff82f31086) (w 0x236c01988d30266 0x61a009c8dd058e 0x209c05880d105fe 0x4cc449801301ce)))))))) (q (q (q (q (q (q (w 0x1c2c24589fa830f 0x21b41a6892704f6 0x163412d8843030e 0x2c446e85dd1526) (w 0x4c13f803311a6 0x157c583401383fe 0x264c073847517d2 0x3d42e786770f7a)) (q (w 0xc741bb882711b6 0x23741b8887f0cc6 0x234c05884c90316 0x4c42a87eb0066) (w 0x2c421781331126 0xddc46e882709ee 0x224c3f584c90316 0xcc46980b10266))) (q (q (w 0x1f4a009c01310aa 0x138c0484033894a 0x13c2d184108123 0x169416740b180aa) (w 0x14c0278019001e 0xcc0fc894a81eb 0x6400b800f0eba 0x132c0068b8a8267)) (q (w 0x5c3ae84630162 0x1fca0c3c019001e 0xb4418487cf14fa 0x118c5c5863b06a6) (w 0x85c00c85a3085e 0xcc02a88770026 0x1fdc0c380f50f9a 0x14425f84aa830f)))) (q (q (q (w 0x2dd43c7418b80aa 0x64007801704b7 0x9ee019818b0fc6 0x118461583e30c29) (w 0x1f8c13d84b3098a 0x1fbc2ca804f0316 0x6fc079418b830e 0x14400b8135032e)) (q (w 0x1f24265804f001e 0x1a5c22840f38316 0x62e00c800f002e 0x62a0cbc67d08a1) (w 0x167430484ab083e 0x1540278051086e 0x1f2426584210136 0x5c007875d001a))) (q (q (w 0x1544099418b8032 0x16542ce83e30026 0x10a423084371856 0x343e484cb0316) (w 0x5c079875d08a2 0x1540278019001e 0x1f32079c1870fde 0x2f3a099c0f305e6)) (q (w 0x10da0c5c05500a6 0x13c00785a9097e 0x9ee07987cd00aa 0x1fdc0c586090cf9) (w 0x1f340c384210136 0x26413d852101e6 0x82a079c133083e 0xc0412f8019001e))))) (q (q (q (q (w 0x4ce029804f04c2 0x1fcc1a5877b01bd 0x1f7c022825f03ce 0xcc029804f0fba) (w 0x5c007875d0fde 0x18240cb40458032 0x12fc2d1859d0a42 0x3c00b840b081a)) (q (w 0x26402a804f0032 0x10fc210841f0136 0x102a029c0f30876 0x10fc02a804f098a) (w 0x14e02980f30876 0x4a04cc5970025 0x15cc1fa409b8b36 0x3ce2fd801281bf))) (q (q (w 0x4a0c3c5870025 0x162c009418b8b06 0x82e2b98608832f 0x4a119c5730465) (w 0x1684009425f8b3a 0x8a6114801284c3 0x4a13dc6010025 0x17f400942c78c0a)) (q (w 0xb461f98012859f 0x4a116c22d0025 0x265c009422f845e 0xc6652c801285ff) (w 0x4a190c6b90025 0xce40094353953a 0xd6e56a80128673 0x4a1e0c9e50025)))) (q (q (q (w 0x21dc00943c98b02 0xfce50c80128797 0x4a1fac9990025 0x278400943f9957a) (w 0x10b62b98b86881f 0x4a22fc5890025 0x277c0094473977e 0x122e2b98b9088ff)) (q (w 0x4a246c5731835 0x15cc329449d95a6 0x7860f08012894b 0x2c6a118c2310025) (w 0x313c00944ad8ae6 0x12e62b98962896b 0x4a1edc3db0025 0x8f400944c7943e))) (q (q (w 0x7de2b981f6847b 0x4aa009c30b0025 0x15cc292412b8ae6 0xcc2e7872a8617) (w 0x1d74212878905d2 0x134e0078019002e 0x10da058c46d0161 0x2c401084d304be)) (q (w 0x6400b8055009e 0x85c12f40b1801e 0x4040fc843715a2 0xcc02a84290e96) (w 0x2c44c78775084a 0x5c0078051009e 0x6400b84510032 0x14626282f3001e)))))) (q (q (q (q (w 0x2c620585a3089d 0x24c02a804f0cba 0x96a214c05100a6 0x5c019842500a2) (w 0x10da019c019001e 0x13c1f584bf0162 0x24c028805300aa 0x5c00780330e96)) (q (w 0xfac21440338032 0x1dd4029800f0996 0x6400b800f0066 0x144022878e8067) (w 0x3d400c800f002e 0x16a401981330066 0x193c519400f8066 0x290433b40178c92))) (q (q (w 0x23c448f87bd0033 0x39c00b83310e1a 0x46c255403389ee 0x13e06d88f8808b) (w 0x1462d3847106b9 0x2a22029c00d0ee9 0x44050405581b6 0x110c154836304e6)) (q (w 0x21c0a3815b1452 0x3c1ba84390882 0x24e00780a08023 0x26c2050c00f0501) (w 0x3c4f140b1801e 0x46e007873881eb 0x26ba099c00f05f1 0x3c4e0425b801e)))) (q (q (w 0xbe600783968503 0xd921aec00f0839 0x3c1ef4363801e 0xe5e0078a2886cb) (w 0x2b721e0c00f0781 0x3c55843df801e 0x10760078aea87d7 0xd7a207c00f081d)) (q (w 0x3c58c435f801e 0x10de007880a8853 0x792162c00f0589 0x3c07f41e5801e) (w 0x113e007861a81ff 0x1112042c00f0109 0x3c1104445801e 0x96600782588443)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,11342643257),(6,532505),(7,135),(8,547231461933678811951114969221),(9,1148550408681480294),(10,128657491853445),(11,4612172457770584793108),(12,114860497212369227316133908),(14,128657491853459),(15,128657491853475),(16,1080952980809744496),(20,103064173140960162318049305),(21,1612420065150820393),(22,8892375593003985010825),(25,563009332955086877),(28,13691822217),(29,58336869645596534072623237),(31,108312365539474),(34,7969961822626277163154),(39,1387139475246915609),(40,1085476375002161297),(41,729666712316706881),(42,84628386437721897362989078),(44,732894659248524229666949767173),(46,1188963496839159812),(47,995408225913012252),(48,3394597271413702721556),(49,1059715363866708168012323954724),(51,1044930232648343685),(52,1148518521636069513),(56,869298094726373546),(59,90673605782061409068417053),(62,66498041368780108037496965),(63,1787965338432978950),(65,229251932897325),(66,1148550408681275536),(70,169329153204269),(71,10920981429183293235238),(72,1531292598890332180),(73,11678236816),(76,16175145062),(77,8892154899028178436198),(79,103366643687583),(80,106115691405456),(88,1148524020469334160),(90,1144037463540572278),(92,119),(99,4612122903329129250861),(100,562193327265861663952377045139369488449555),(102,4722929483404561285140),(103,29231460138606606613491561500529595238517309808646),(106,119997251088369715157114886),(111,14362927207),(113,6247175296520185276058351991652358),(119,10470228117),(120,102815948365981),(121,140203907735654),(122,132504104607902),(125,970648358311206203257147039763),(127,106114550341785),(131,51513223638715148482154902050486550546),(132,96718788228417969417740333),(134,1603338648190296100),(136,999917878961758361),(138,316950432973853925005018472485),(139,881481014052741762548818042976),(140,118210252169375),(141,131403519107230),(142,84628054283738580041015316),(143,963870386419851410),(145,33854018603800831694340102),(149,131957435752551),(153,132503030833310),(157,85837127659277656353087508),(160,28683330126454147512456834814838538996538088325138),(161,186923486994461),(162,47193313717680913458562447735689216018),(167,8043627195683057139858),(170,37782916796561984714047520),(171,58337570657900681810321542),(177,10920940896786848227336),(178,170159960388101070485740250489465377890310),(181,76773209737630265895862390),(183,169329153204260),(185,25942680003083386629978382538154258800297690316804),(186,11437409201753141207071),(188,1080956273908129837),(192,105015911309436),(194,65893578467996486855745682),(195,127556637737062),(197,130857454321766),(199,1607855444105052273),(201,1531274456679522324),(202,71947061700085864401974235576005795846),(203,130855172620390),(204,4722929492203674206244),(206,128101426372633),(207,15385161086952525897769),(209,34714232180086052550100216904138896271808756162566),(211,56826890396706565481745112691793838096),(212,693275741697817789794676277265),(213,9408807857626306183302),(216,1947304459941199242945950717706246),(219,819723306264944699),(226,576529478290178073),(233,17046896705),(234,1603350194404270085),(235,119697676243873784570331181),(236,234973840262091569683185329389895085664624758602383364),(239,124825206662251983023669283),(240,1148550411970019430),(242,72845344643623477803466892),(244,14647012054643261980678),(245,3394592753518880432148),(249,3991987215448883082574797274655697011468189700),(251,77075920906967278381351015),(253,1603338648525545477),(254,169328549142533),(259,96718788372538105363038237),(260,1085473625619013766),(261,1080995317913337959),(262,3383639),(264,3456733936997246824981584219912791172441047044),(269,14020102025498623172653),(270,10847144907794660253730),(271,9924807708507631837218),(272,7121285480700766822554),(273,563012080190865449),(275,4787230556617865963226574974189702),(276,100616656707686),(277,104465886994595),(278,100616522457190),(279,100617059360870),(280,1148550407942971494),(281,783718705347706983),(282,1144046259633397885),(283,119997251088369714821382148),(285,15975456864323064225833),(286,761199607497826406),(294,50583440916499),(297,1932111866281787412),(299,4722929486153340190745),(300,8744815142966249611408),(301,140200686117008),(302,169328750559277),(303,1908838),(304,15637749862),(305,108203214796076295335501894),(310,15906414724),(311,871548477452536442068228374545),(317,140203773485158),(318,8264979114614571147327),(320,140200551866512),(326,855786745417277594),(329,103374595706842231853211673),(332,18777292744922180246144588776728625158),(333,869298094726308013),(334,4612172464367922872349),(337,107605466460562917945614372),(338,4787126568143371773737453927768198),(339,237708063920772435063622270985),(341,316950433490412286019061088288),(342,139653681987788),(345,108203214755541699262816303),(354,106115422822557),(355,140203772993638),(356,15384998937021754146836),(359,132507191599206),(360,14430036070),(361,1085498367650693265),(362,140200283398310),(364,18777495598732707710884511605890203654),(367,732891937394493123879929782280),(369,1080987064529297473),(373,12885819456),(375,1582186420220897410657437207363590),(376,14020088508101597437981),(377,1843369),(380,106115691372688),(381,4722875450107590213677),(382,131403183644839),(383,118761685434470),(387,7121289991997780918406),(389,9372031453723014340711),(390,1044941227764777105),(392,140200014897321),(396,14429634662),(399,1603343596663447593),(400,140203907137638),(401,93694961032858202750246937),(403,119988322769652000655196164),(404,1612349146650828841),(412,93699683579486706757722162),(420,495455339551440937),(425,1148550410090709094),(427,9408924948468711161990),(429,732925490251341516392664211492),(430,112710814679172),(431,9408708772937080316061),(432,316950433490412284369592270874),(433,7121285482900595490973),(434,108312768168068),(447,4237315833064019527126321420898362420329840646),(452,93696104717478324525588505),(453,1523770),(456,871539107576435633693464436761),(459,106114751766686),(464,1148536115030319257),(465,17046904872),(471,508963386500202541),(473,12483739699),(475,4612194981813888106537),(476,139650191007769),(479,11693407049047707883087567040215088282714792722438),(480,869295343665283174),(481,279803768724218858952743911441),(483,486445388363391017),(484,8560181062994285052006),(485,140203907399782),(492,9408803350728748122264),(493,824255500174786662),(494,29924234800717893378031620),(495,869298094457856160),(496,109412279795844),(500,8191340761511590469789),(501,106114550341789),(503,21878194247),(504,21878325319),(505,140203907080294),(506,140203907334246),(508,130857454723174),(509,4353823445351038877703),(510,14020088508102336061532),(511,140203706245335),(512,459406197741830160),(514,316950432973853925004884025369),(519,1148550407943209062),(521,4612235514212950319145),(525,14942340130748496445506),(526,1148524020133896349),(530,756693807639068712),(531,508963387104223277),(532,1148524019664142480),(534,14564253799),(535,1974425),(537,1085497264380911761),(539,1148524020469465245),(542,1044956624082018502),(545,507612242114560930430376452229),(546,869298094726316185),(551,1085463179050647710),(552,139648849559684),(553,486445388363350057),(554,486445388967403561),(557,1531292598621413401),(558,1513262256791060496),(559,100616656617574),(562,66497856797758229383839877),(563,4237560836867048489304748960768922110855790596),(564,8276163991409976885158448925786157),(565,92919404109972),(569,140200685985894),(573,846849518679389722198607069271),(575,118209782161510),(581,131952670482535),(582,131948442607657),(584,544751954856225219438200324230),(588,77075773269958246540673171),(590,15973269606),(592,968374535937269896),(594,94019519832167),(595,11544100901),(598,963864886244073516),(602,1843302),(604,7010609527556194762855),(608,4722929492203674206249),(611,104465886945382),(615,1531276106215915540),(619,96718788444595699401023535),(621,972865490711117969),(623,1531277205727543316),(624,4612122903329129291821),(631,14020102025498287939661),(636,14020102025498623320093),(642,23576857594766550171230217),(643,1711438235534368827),(647,1576312652513886238),(648,29231460126353284001037765573684676426837801451526),(656,1008928926708973726),(657,1144037465621479582),(661,93393098625424360997068820),(663,119686534126683053747314694),(674,7121289989798757638278),(688,1008906378532036633),(689,316950432863150942564624302130),(698,123616244075262640916799494),(706,11806492703663564595232),(716,1053965472738410592),(727,169328482033705),(737,4612127416274806833188),(742,123315045777652445849600045),(744,107606942240636057716105236),(746,1711438235534499917),(756,16108069036),(761,111225898279992141828972585),(763,1648378493627318318),(771,11068532868722635128873),(773,391843957598060569),(778,468422744321892377),(780,14351864145614343290884),(782,196266583949337),(783,1769577),(789,169328549224477),(790,1396172513494884393),(791,11806492703664705478697),(793,70730425507637967457575008),(799,95668116070537),(800,118789505977486985421561862),(801,237708063293524588113074257929),(808,15643388478538002350130),(810,589390328737189354189289098106643601924102),(819,14757953772948514619450),(829,10920940896236622626824),(840,14352044320389790793794),(841,14499438098204019703812),(842,983017480915924708765370204164),(844,14794766178158820032578),(845,14610172612439680614406),(846,15089733908562725355524),(847,15089787958356128956422),(848,11400650846886532186148),(849,3481897),(850,4722929486153944170516),(851,3547417),(856,3219725),(861,15532708014095745040434),(862,14794640053176776130566),(863,15938536383717355175986),(864,169328549183493),(865,463909248217456660),(866,169328750559257),(867,3252503),(868,8634058123376297779257),(871,3514649),(872,1711438235534573681),(873,21270041536699583187071434083579592774),(875,3350811),(876,3514653),(877,3547421),(881,3481969),(883,195720318050340),(886,257508454977724304683071471636),(887,3547433),(888,3219755),(893,3481901),(894,3547437),(895,65289668996545128644722841),(897,106115556941882),(899,316950433490412303610844315673),(900,1540353673946128409),(903,3547445),(904,169328750395412),(907,8043699253277296402579),(908,3547447),(909,3383611),(912,3350847),(917,486445388296224809),(919,3547457),(920,14499618272979467206722),(922,3252551),(925,169328146489364),(926,14610298737421724516418),(928,3514711),(929,15053020595190753755202),(935,2393542236974530709957986289352712),(936,96718788228419618752356384),(937,1252046328155013143),(942,864780198695960640),(944,1531272257321148436),(945,1765463836863447070),(947,819744202422255670),(949,414379547988213765),(953,3514721),(959,3121509),(962,508963386097508372),(964,89070240825468),(967,1008895386771816544),(971,846828063013467976701676544082),(975,4722929492200654143508),(977,316950433490457340159290130482),(980,11068816619138860818468),(981,1396149973103861782),(982,92369446019100),(983,1080956277935153192),(984,37726371519691933227391263385283316031883854266372),(985,15237560108916996194354),(988,846823530316114935664161259542),(989,316950433490434828759296966704),(994,1148521271623344298),(1005,37783433354948290946506777),(1024,1900759),(1027,193132549882357630730099539972),(1039,1974487),(1052,1787965339372404740),(1054,1148518521636069520),(1073,986394433817075869),(1075,1008911878305325169),(1085,47832447000584),(1088,96718677692073663105728537),(1093,1387139474575925268),(1102,2548021),(1106,855787295844049043),(1110,309521886228293917664541351956),(1114,140203705983159),(1119,1085495067505197165),(1123,1787942247279435780),(1139,96718788444595699803684909),(1140,6937351636592926365221033232228383),(1142,3416373),(1143,1711438235534458939),(1144,3449141),(1145,1711438235534450733),(1146,2150158270771006118228631549427716),(1148,169328549224468),(1149,3481957),(1152,108205871442480931344859239),(1153,93696104717478324525719593),(1154,3383607),(1156,3383655),(1158,107900983327660189825122342),(1159,4058770141604397555753),(1160,3416445),(1161,316950432973709793872279167024),(1163,14056995480657270865952),(1164,2150158270771006118232481115291654),(1165,169328750559252),(1167,3514709),(1168,3121461),(1169,37783433354950488090935316),(1171,20669980713),(1172,169328750559273),(1173,1396149973103861798),(1178,169328549183533),(1180,8707732492637753811089),(1182,15237560108916392214578),(1183,15237560108916727758898),(1185,140202632290487),(1187,1711436585126092892),(1189,3837364157482826915876),(1190,972863841443676305),(1191,100065759690809),(1193,316950432973831394360752996384),(1194,427446163439695988188661863106101801050162),(1197,12282282143),(1198,2150158270771006118235229424582662),(1199,4103511359879034376757658085426249045511487494),(1200,19607897928538539447156311339269521416),(1202,122606016749714),(1203,2548009),(1204,3449189),(1205,2629941),(1206,797230050293841964),(1208,1711436586065690653),(1210,85838345315523856779345932),(1211,1148524020469555354),(1212,3416421),(1214,968380035307593881),(1215,3121453),(1216,1878051628054413332),(1217,100616119697552),(1219,11806425167262682382353),(1220,1391669466039353380),(1221,1582191373794443236556237485244420),(1222,140203706032311),(1224,4722929486155219402781),(1225,3449173),(1229,869298094726373552),(1230,1085462629294833800),(1231,38688024556625685660303380),(1234,187470088273940),(1235,1900697),(1236,170977749442580),(1238,106115422937238),(1242,6085460710890110692861538700902412),(1243,1384601),(1244,140200283398294),(1249,96718788372538105765756959),(1250,1711438235534327859),(1252,725165861937872960),(1253,196266584064036),(1255,12618104422856315822102),(1256,72846340916446987921522864),(1257,1391682661991268460),(1259,111225344855152483302383633),(1260,208915800236123),(1261,1603350194404778025),(1262,169328750559268),(1267,415961757322706005379592093700),(1269,193137688850243785514731831302),(1271,169328549068825),(1272,140200014782623),(1273,89464310932993562019962916),(1274,1711438235534458979),(1276,11437801045707047976967),(1278,13134590746619298521124),(1279,1761449),(1280,1387141124581597225),(1281,1085497266528452777),(1283,118210252169369),(1284,96718788372538105363095583),(1285,96718788444595699400908832),(1286,15385052980216275828741),(1289,1052321879733467157148897574953),(1291,8264871014483444801632),(1293,824241753258901528),(1297,61151303012679763311228141968850026543),(1298,14462598659850004201478),(1301,869297543829512349),(1302,93694961032856553415655449),(1303,1603421121428160615),(1304,100066832883737),(1308,1387139475246972948),(1309,169328482000916),(1310,89464347826477860947042312),(1311,169328549224484),(1314,1974497),(1315,12544348973408136609812),(1316,14056968488198980911154),(1317,108864805871769),(1319,4612172464367922995236),(1321,122060220317833),(1322,11437512781245968597014),(1325,10920981429183494561800),(1326,13171524772661257977906),(1327,16175005865),(1328,972895729294188692),(1329,3394597271413501345812),(1331,12886147129),(1332,1603350193733214249),(1334,195720653889581),(1335,38690238400125904175644740),(1337,195720318353475),(1339,106115422937254),(1340,8855234388183685071007),(1341,111225898279995991998603281),(1342,37782732144464316309250086),(1344,169328549224473),(1351,4612172464367923036196),(1354,1387159818091298871),(1355,104465886994601),(1359,92369177583640),(1360,9408708775136103604384),(1361,130307162087642),(1362,140203907702974),(1363,1058450378654703789),(1369,911162558709718157057434427433),(1370,169328549142548),(1371,855787295844180131),(1372,13135468948547038543908),(1373,119997251088369715157041158),(1375,96718788444595699400810513),(1376,1148524020133920928),(1378,13208400242012188368934),(1379,2150175607069896720337866078683142),(1380,421969742677092898114105378711087295365124),(1381,20669988883),(1382,1531278305306116116),(1383,1053962173263904832),(1384,247718872642428950),(1388,420603628787006256175701531918310716899334),(1389,15053020599040051101762),(1391,1144036915731415198),(1396,84630378686081857726087176),(1398,277330608654923736974124138512),(1399,195720318345257),(1401,4426847663431827182574088472029815596306710532),(1404,10330573028832560971783),(1406,4612194955974827909128),(1408,855787295844196525),(1409,76774906955189633609343124),(1411,37783433309914493360685076),(1412,1603343596932366372),(1413,119997730703715631605456902),(1414,963859941059395735),(1415,973128469445687182570123968548),(1416,14610330273065281896514),(1417,1860053724232704050),(1418,96718788228419618752290857),(1419,186922882850836),(1423,15237830327094399754299),(1424,96718788372538105765756957),(1425,7707632599819501670745856251396102),(1426,1603340847951454243),(1428,108207679151342560238952546),(1429,128657491853436),(1432,140200686051478),(1434,1531292599292977177),(1436,96718788228417968478068753),(1440,1391679362986172466),(1442,106390194929469984315006999),(1443,1603340298195673129),(1444,316950433490412303611649531924),(1445,1080981570527879280),(1446,111225898279995991730290733),(1447,1148524020469522592),(1448,869298093786661009),(1449,8265010643660253265948),(1452,1391682661991022651),(1454,38690238463187841683177513),(1456,8892199942721302167709),(1457,53332152868889),(1458,13171538280711696687196),(1459,539060440918986535972388533450929365827590),(1460,140203504681135),(1462,4169428062209994760233),(1466,436896996302069785),(1468,35666780080896968118288404),(1470,38689205188783198704107549),(1473,12618104422856315822150),(1474,1582216129874555527191914881269764),(1476,96718788372538105362980881),(1478,169328549068829),(1479,1607855444104937569),(1481,1711438235534499947),(1482,855786745148711066),(1483,10920981429183494561830),(1484,29231460138606606613491561500529595238517309833222),(1485,119997251088369715425460230),(1486,886437308456641222540566257762),(1489,1974488),(1491,1148537216421052599),(1493,1603340847951675433),(1494,1711438235534319645),(1495,1711438235534368859),(1497,15571017881),(1498,6085386449600359341903236829511696),(1506,208915800236139),(1508,140203907358895),(1509,11806492730053186011177),(1510,15385147566806989733924),(1512,131950053171265),(1516,105565330546729),(1517,105565331456057),(1518,105564391800889),(1520,1711438235534368845),(1522,96768365985945),(1523,56826413396900891879309452),(1524,4612172457768638513172),(1525,123159664853081),(1527,13208400243661858463782),(1528,563000534915981332),(1529,1085473625686220960),(1530,1391663967742910489),(1533,169328750469140),(1534,563003283695050772),(1537,1085498367650930864),(1538,1603343596999467044),(1540,1603350194404778020),(1541,1148524020469555370),(1543,15385161086951720681492),(1545,4722659250933976137769),(1546,13134644792564008910884),(1550,11437373172956122243097),(1553,8855446054062535483441),(1557,972895181216448648),(1558,1071974373085733030),(1560,131952670539813),(1562,819750800968704165),(1567,17047560232)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2185296 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x89a1abc00f06ad 0x3c0b54227801e 0x1246007849082d7 0x6aa152c00f0549) (w 0x3c10441ab801e 0x12ae00785448413 0x55a183c00f060d 0x1f412c400f801e)) (q (w 0x55e13f85e880fb 0x6c13b80f1029d 0x11140dc8396829f 0x16c34f41b9860e) (w 0x1a8c39b82b30cf6 0x1c1438583ef1212 0x1b0c376810101fa 0x2e40708ad11472))) (q (q (w 0x85c2a8834d0636 0x2b42d6812281fb 0x23ec4f9867b15de 0x123461887ed0d46) (w 0xc6c05c833f02ee 0xca415d8217069a 0x2114482862d1212 0xac405688068247)) (q (w 0x18b40bb89f30cf6 0xd3418d80b9067e 0x48c38540ad842e 0x48e42289270e0a) (w 0xaf40bf80bf0125 0xddc21b40bf879e 0x5de1d8885712da 0x27bc1ac80011081)))) (q (q (q (w 0xa4a222c80f04b3 0x11d43cb886b0ac2 0x197425784bf1192 0x3444888d90172) (w 0x11143828905041a 0x29b40ff825f0527 0x3542974445901e 0x1cf206ac70f0caa)) (q (w 0x2eb427c81a31616 0xe0c06a87c31726 0x3564338165070a 0x8f20b2c34d16d9) (w 0x96c34041a38452 0x1e435886aa847b 0xf9c056448d80ba 0x13e6050836889a7))) (q (q (w 0x26c1a3805715d1 0x1a84198409b8452 0x13ee27b8678868f 0xe5c14781470921) (w 0xe5446c450386c6 0x214c04187128a1b 0xce446440838636 0x149618d851b983a)) (q (w 0x97c29289a7101d 0x23ec46b884114d2 0x20c18d89350e16 0x146c407452590a6) (w 0xc64464451b8636 0x9844d3880f183a 0xc6c05c833d01ee 0x203c60e88c88633))))) (q (q (q (q (w 0x169432e89b7097e 0x149418c8c0511aa 0x23ec46b85dd03fe 0xc6c04189350e16) (w 0x300c2cc408390a6 0x17fc1ff8b690bfe 0xffe217880e8633 0x9844d34525869e)) (q (w 0x14be24186768a53 0xb1443e86630ca2 0x1ef439d80e7104a 0x1e0c4b488fb0e1e) (w 0x2e429485511812 0x23542eb88910636 0x1494294c1ff11ae 0xd3c1a6880f1082))) (q (q (w 0x20e42980830696 0x2c8a292c52910a5 0x1ef414483c5014e 0x1c2c47886fb0e52) (w 0xe141c181ff126a 0x14941a5868905ca 0xc6c45b889f0fca 0x214c46a85d70106)) (q (w 0x97c4d3452591ae 0x235c4298a690a53 0x21042d7870b11f6 0x1112292c8530a4a) (w 0x24d4222c70b11f6 0x2354292880f069e 0x2322292c31b10a6 0xf4c0c8860b097e)))) (q (q (q (w 0x1694448830f0cba 0x236229ac34f001a 0x14d44208a6907ea 0x24d438588fb06f6) (w 0xc6c407834f11ae 0x298a29cc9b70a6b 0x14d229dc0e709ee 0x29a404c4535934e)) (q (w 0x16bc38588fb0a6a 0x149446b85391082 0xa4a041c8530106 0xa4e40785a303fe) (w 0x7fc12c844511a9 0x966429880f0526 0xd0c170820f14f9 0x269c1cd884104be))) (q (q (w 0x235c46c8867136e 0xa4c30f81988527 0x964041886b0996 0x214c0ff88d70bae) (w 0xb842f782fa8527 0x269c420825f131a 0x210217dc8d9136e 0xbec4488355136e)) (q (w 0x17bc107890c85f7 0x19fc1a1831f0aa2 0xe6c420858d04be 0x236443389b7134e) (w 0xa4c46b80b905f6 0x214c12c808310d6 0x20c21788d48107 0x3d4207408384b2)))))) (q (q (q (q (q (w 0x6627b801884b3 0x235c46a82e30da1 0x21ac13e89548527 0x80c3c780eb0932) (w 0x2e41d880b5040a 0x1c1438d8905063a 0x198c04181e713ba 0x235c006880f10fa)) (q (w 0x232423a853a8407 0x19745d984af05f7 0x80c41288d70b4a 0x277447887bd0526) (w 0x3440781e7063a 0x80e46b887d0cc6 0x45a034c0691339 0xa4c1ed87bd12d2))) (q (q (w 0x1a446a883d0606 0x235c43e86630106 0x3446c880f0406 0xa4e2e783be80d3) (w 0xd84155816d0531 0xa4a0b6c6631226 0x227c3f288d505c6 0x21f446b800d116e)) (q (w 0x1a6034827d10d6 0x80c034806f1339 0x1a6006880f0106 0x662037c00d07fd) (w 0x173c46a420380fe 0x2c0213ec8d700de 0x11ac4a680930502 0x3c450b83750996)))) (q (q (q (w 0x203c05a80690106 0xa4e05c83b1001a 0xb5411481171079 0x1c3c4b4862b10d6) (w 0x209427d87c30f7a 0x2354034827d0526 0x2d446b806f05c6 0x2e41d8800d101e)) (q (w 0xc0421b88d880d3 0x1a4448808306ee 0xc0428683cc80df 0x1a4448808306e2) (w 0x2d65e481aa80d3 0x197425784bf05f5 0x1bc41288d70b52 0x4034887d063a))) (q (q (w 0x79c5f24069936e 0xc0c17a809280df 0x43c1cc8344822f 0xd644078083072e) (w 0xd3443583551122 0x23620d5c0691082 0x21ac1aa88911582 0x6ac0348841069a)) (q (w 0x9f652783468357 0x39c0fc85cf0b2a 0x209446a829389ee 0x203c1aa81ab1392) (w 0x235c034884106b2 0x21041ac880f085e 0x116c46441ab80d2 0x197438684bf123e))))) (q (q (q (q (w 0x1a442081f90666 0x203c07388d70356 0x6c0224299885e 0xa6200dc2d10792) (w 0x89c31940458b46 0xfaa14cc08302c2 0x4045b088c90632 0x18b419f837b11b2)) (q (w 0x6ac48d8705120a 0x85c05c80830612 0xaae18d80691082 0x21ac155820910f9) (w 0x209425580e10b46 0x203c006889116a6 0x826041827f008a 0x3841bd89a90a35))) (q (q (w 0x21041ef83d110d6 0x2d4c18481ab00d2 0x114407800d1122 0xaae104808304fe) (w 0xb3c30583f91191 0x12ac0c883eb10d6 0x2d4c10480990556 0x9fc407800d1122)) (q (w 0x11441281ab0106 0x1644269894a808b 0x1c1448281f90aa2 0x826493870b0d46) (w 0x2102022c42f0089 0x11446a806916ba 0x235c0d5831d0cc6 0x27245a980b08557)))) (q (q (q (w 0x2094041827f1122 0x2c45a98b508163 0x20c13f88911392 0x173c33b40b1904a) (w 0x39c48d88f10f7a 0x198c0d580b109ee 0x11446a82ab05c6 0x173c4b840b191ae)) (q (w 0x1ef402288d50cc6 0x2c440786c511e2 0x2b62171c8d70356 0x1f944648beb08ea) (w 0x1b140348841116e 0x2c440780e10356 0xb8c412841d10d6 0x235415588670106))) (q (q (w 0xd6a155c8d7008a 0x7e44ed8bab07c6 0x23ec15585cf0b2a 0x203c362870b0d46) (w 0x1a442088d70162 0x236402288d50356 0x1e3c55184648163 0xa7c1b581490296)) (q (w 0x2c443e80f1052e 0xa2c1b1429f8106 0xec00882988517 0xdc403482a502d2) (w 0x20c01e828b010e 0x203c07e84728077 0x1f144e483eb10d6 0x165401d8297053e))))))) (q (q (q (q (q (q (w 0x210445b87e503ce 0xec402288d500d2 0xe5455b88a50f1e 0x21f446c808306e2) (w 0xe5c5f3403b8162 0xa5e1b881b507d6 0xa661b883630541 0xa6414b82911541)) (q (w 0x22943c780870076 0x23641b88395156e 0xa46058887d0106 0x24e4049814712ed) (w 0xec14c82730522 0x2adc452878f010e 0x23640418371072a 0xc1a01dc0b110fa))) (q (q (w 0x2c443e808306e2 0x20c1b88397013e 0x179a148c0b110fa 0x11402182a9087e) (w 0x2c443e827906e2 0x1a82021c2910106 0x79c4f785cf0b2a 0x74405d80b70086)) (q (w 0x3fc40780ef013e 0x6ac03488411542 0x23641b8804511aa 0x21f4041827309ee) (w 0xec41282910162 0x20c1b88c0b11ae 0xee058887d11b2 0x25dc0a683970799)))) (q (q (q (w 0xe5455b803b0f1e 0x2c443e88d906e2 0x1bbc5cb403b8106 0x308c46a81ab1082) (w 0xd0c1078069008a 0x21f41d2803b1122 0xfc2021c8d90162 0x22c24f845d0be6)) (q (w 0x11d40b8838d0a1e 0x1a411188408107 0x224446b804511aa 0x3a411b409f8076) (w 0x23b45658abb03d2 0x27c04183c50e4e 0x1cd439087650e8a 0x1cf43a186990d22))) (q (q (w 0x1f0c4ec85d51726 0x3dc021875f0f42 0x21ac1d089b91192 0x210445b889f0fca) (w 0x2364058887d0356 0x11461188d510ce 0x2e4006880f00d2 0x10e01d889111ae)) (q (w 0x27642ea8b931231 0x23b44888acb02de 0xe143218a5a8107 0x1bac5e583c509ae) (w 0x10c06a80830e4e 0x2244433800d1846 0x1f9402288d50076 0x210446b88b7113e))))) (q (q (q (q (w 0x130201dc1ab00d2 0x6e2021c5cf0b2a 0x10c472404586e2 0x20e0a58b9480d3) (w 0x27e4418929108d 0x22f2058c6890085 0x11241a485cf148a 0xbcc41d40b7889a)) (q (w 0x1b4a05bc8c1016e 0x22f42e786870aa2 0x1124223858d0b4a 0x200445940bb889a) (w 0x12dc27580e116f2 0x35622584490172 0x2ee01d80b90176 0x168c45e85cf0691))) (q (q (w 0x354077c44d0892 0x2dc05d883b0076 0x197205bc8c11012 0x230405b84cb01de) (w 0x20ec4db80b68177 0x131401d40b78176 0x2c206ac0d50177 0x12d401d40b186aa)) (q (w 0x6ae021868701df 0x97a0dcc0b70a51 0x35446040b7816e 0x6e440480b70cba) (w 0x97c25f801a816f 0x35616881868037 0xea0dcc1c70075 0x132401d41c78976)))) (q (q (q (w 0x7060e0803a83d3 0xea111c4610075 0x145401d423789fe 0xa7e289803a8523) (w 0xea150c5190075 0x11b401d42ab8a2e 0xbce237803a85c7 0xea17ac4bd0075)) (q (w 0x13f401d41cd839a 0x6ee0dd803a85f7 0xea0e7c1cf0075 0x153c01d41cb8396) (w 0xc662a4803a8607 0x148201dc54d0075 0x149c291431f8a4e 0xd1e2938500867f))) (q (q (w 0x5aa0e8c52703a1 0xd3c540416b812e 0xd861aa89288693 0x182a1b1c34f1839) (w 0x198c5ae43bf869e 0x18e2e780628793 0xa21edc2b11445 0x195c0d34029869e)) (q (w 0x3f62c880fc834f 0x24c07a82cf0c71 0xb440e38408859f 0xbcc0e7803a87f3) (w 0x1ff4006884e87ff 0x10de04080a0881f 0x29e2205c2f30815 0x2dc4f5409d813a)))))) (q (q (q (q (q (w 0x111605b898a887f 0x1cf2223c0b70d35 0x2dc56c4449816e 0x113605b8a248897) (w 0x1a7a22ec0b70d79 0x2dc3a14461816e 0x11ae05b873088cb 0x106a236c0b70d31)) (q (w 0x2dc587441b816e 0x11ce05b87b088df 0x2b2224cc0b712b9 0x2dc0d844b5816e) (w 0x5ce05b81728363 0x2e620a0c0b70281 0x2dc5c244bb816e 0x130605b8ada897b))) (q (q (w 0x2d9a0ecc0b703b1 0x2dc17744c5816e 0x7ce05b81f285df 0x842264c0b70ae9) (w 0x2dc1ee4211816e 0x134e05b850487bb 0x38a067c0b7019d 0x2dc0ca40e3816e)) (q (w 0x13f605b8b22832b 0x173227fc0b711e9 0x2dc5764501816e 0xa9e05b82a68a0b) (w 0x2c4216cc0b705b1 0x2dc0eb450d816e 0xa605b802883af 0x1442233c0b708cd)))) (q (q (q (w 0x2dc1bf450f816e 0x11a605b846886ff 0x2b207ec0b701f9 0x2dc0b640ad816e) (w 0x2de05b820882db 0xe1c0d8c0ab0361 0x14ac51683bf10f6 0xcb438289050712)) (q (w 0x1ea104c0b9063a 0x54a1c3c0250856 0xb3a069c13d01a6 0xe209ec1cf0376) (w 0xfe41818411087a 0x2640e382d1027a 0xbe4503403985c6 0x44c0e6813500d6))) (q (q (w 0xf340e780a08133 0x4da167c371060e 0x30c05e830302be 0x19fc1bc82c1062e) (w 0xc1e0e683cf07a6 0x15ba18bc1e90cb9 0x23c447d87bd13ea 0x248a1dfc16f0e16)) (q (w 0x2c3411943f98cc6 0x10f61bb84aa8857 0xbd41e7838f023d 0x24a08fc12d026e) (w 0x179a096c1bb039e 0x280a0ddc41f0846 0xe044e141cf860a 0x107e05d865c860b))))) (q (q (q (q (w 0x140427744ab8b52 0x22d45948a7689df 0x3b407584508a03 0x144e5658b9a8a23) (w 0x1284089816b1305 0x145617189d082d7 0x295228bc5dd0cf1 0x7fc0cc45198172)) (q (w 0x18c12987068a37 0x13ac07081f90b9e 0x1142129c359096e 0xaa40438521914a) (w 0xf4290452381e2 0x1142290c0f102c2 0x4607881490022 0x1482041c0830559))) (q (q (w 0xa961b8828b054a 0x460a580110559 0xdc41b582950549 0x12fc25442958022) (w 0x294c06242a589aa 0xab411b8439067e 0x24141b188d1054a 0x205c1dc8a390e0a)) (q (w 0xf422880eb0196 0x204439816101a2 0xdec0508393071e 0xdc40f3828b052a) (w 0xa2e008822101e2 0x8dc14ac68704a5 0xc04424830911c6 0xdc449c80a10a46)))) (q (q (q (w 0x58428888170106 0x284291836b051e 0x3c41b8828b1272 0x20e008822111ca) (w 0x28c16487130969 0x21241bd80a103f2 0x6ec3b58bf316c2 0xc6c05c8371115e)) (q (w 0x12dc1dc886310e6 0x3c40688511102e 0xbec008822109ba 0x20c22082ad10c6) (w 0xfa421b81608143 0x110415684d50142 0xdc400882210106 0x212414a88e48023))) (q (q (w 0xab40f2820511c6 0x52c139829708a2 0xfac0ac88170292 0x6fc11081b902fa) (w 0x4407883711606 0x10ec06280928107 0x110c01a82a904e6 0x5240a38451007a)) (q (w 0xd6078808902ce 0x52c248808109f1 0x20c0078035055a 0x3e1b880110a06) (w 0xdc4113803d00f9 0x114413c80870532 0x3c21084230e2e 0x56c110401181e2)))))))) (q (q (q (q (q (q (q (w 0x127414d8c34806b 0x1c443987f501fa 0xdc411381e70b72 0x21c14c82051092) (w 0x108c38b845104f2 0x1c6078800f0842 0x1c440b8347023d 0xf401b8011006a)) (q (w 0x28ac22880870532 0x108421182790e2e 0x3e1b880f1001e 0x7ea008c6a1124d) (w 0xd607283e7159a 0x29da01bc5f70c4d 0x177428d403d8452 0x49c0d8812880e3))) (q (q (w 0x14dc059853280fb 0x20c23a81a68107 0x11f4081849a8107 0x83c07b8518810f) (w 0x72c179803a8113 0x28e17980928143 0x2ce488851303ad 0x15a2062c31d0f09)) (q (w 0x1a242e78663031e 0x113a072c58f0aa2 0x1d8a020c0510082 0x1d8426780f188d6) (w 0x49e211831e823f 0x4a60a180e71349 0x79c12a88bf0065 0x56e211820a82b3)))) (q (q (q (w 0x1ff42658ba310ad 0x173c5b28aee82c3 0x13ac4db882f10b2 0x59e3fe816110b2) (w 0x59c0bec25f0cb9 0xf1a0b3c7fd0996 0xc1a0c7c5cf069a 0x216c0f4839b0a02)) (q (w 0x12b44ed87791212 0x18440c7884b0132 0x20bc2ca816703d2 0x58442c87fd136e) (w 0x2c4417418f8aa2 0x5f20d3c859136e 0x7a40d3884f031e 0x5863fe816102ce))) (q (q (w 0x215c0b3c5a3083d 0x129c30e8aee831f 0x97c41785cf06b2 0x63c05d865d0b52) (w 0x5820c7c85902c2 0x1a1c4c841a7801a 0x22b20d8c859031e 0xb14426866301c2)) (q (w 0x214423a81b11036 0x16a4000865d097e 0x21640c781610242 0x5820d3c1a7109e) (w 0x20bc0c7868704a6 0x69e42c85cf034e 0x27ba0d8c0291669 0x214459a87570e1e))))) (q (q (q (q (w 0x129c2d1865d097e 0x69c42b8859031e 0x6ee0b083590472 0x21420d8c4b70361) (w 0x63c42c81b1097e 0x215c0dd882f14be 0xc320e5c161034e 0x10a4060881b02b2)) (q (w 0xc44560835f0686 0x72c425885b0736 0x6ec417896d0b4a 0x215c006840f096e) (w 0x63c0b08121034e 0x2b1411440c190b2 0x5fc0494159841e 0x2fe05f83cc82c3))) (q (q (w 0x30c0508adf0605 0xf541cd839905f2 0x7340f48099079e 0x69e31f84a0831f) (w 0xc60138031049d 0x6ee32f86610891 0x72e2ea8b9308cd 0x38a0ebc4831279)) (q (w 0x65455f84d7070a 0x9ba071c70f0e5e 0xe1419e41e5835a 0x28a110cb45040b) (w 0x4b418c83030542 0x13640c4831e8147 0x7a40e68136844f 0x94e26f84fe849f)))) (q (q (q (w 0x13fa12ac1ff0ae1 0x1132137c47908ee 0x2ad20d6c19b035a 0xf940f9427981b6) (w 0xffc11e428b8aa2 0x18e415f867e847b 0x6944a9428f8bfe 0xa661d38366852f)) (q (w 0x29f214bc4f1052d 0xdc4060429b85ba 0x2f241f98258854b 0x56e0ad831e84b3) (w 0x49a154c18d1661 0x28c2093c20b031a 0x1ac17c420b8002 0x44c1a28b3102d6))) (q (q (w 0x93c065803e80d7 0x24c31f81350816 0x2caa01fc1e9039a 0x343fd405f80be) (w 0xf4c54b83ea8197 0xbfc04481868227 0x22625f82d104be 0x5ae265800d1019)) (q (w 0xa1401284350919 0x23cc1bf42bf8506 0x23c437d87bd136a 0x9c01283330e16) (w 0x11c34580050006 0xc745a0837e800b 0x1a2c05c89dd0cc6 0x105425e89b4804b)))))) (q (q (q (q (q (w 0x9e22686f10016 0x11a433084ef0975 0x9421f802705a3 0x14264820711e6) (w 0x66c023844d0de2 0x9634583bd078a 0x1c2c51f89dd087d 0x66c02381f1077a)) (q (w 0xd545c482dd078a 0x1ef401242ff8d16 0x20e4195802591e2 0x1bec3788005004e) (w 0x7c417f844d088e 0x66c5c483bd040e 0xb741aa868b078a 0x1bec15f4005808e))) (q (q (w 0x13ac4e2402783e2 0x9c3df870b0656 0xef410381f1056a 0xd5434588811712) (w 0x944ee402785ba 0x9c17f80050df6 0xd545c481f105ba 0x12c21f40058d16)) (q (w 0x7c400285af0492 0xef4377870f1402 0x1a2c1e2819b1712 0xb42012c2dd0e5e) (w 0x1d3a013c68b11e6 0x81e08080e10966 0x2d2c10385291025 0x61c06a83ed119a)))) (q (q (q (w 0x163410783350642 0x165410b82450486 0x61e14f823c81ab 0x205a103cb5913b9) (w 0x8f606a858d134e 0x3542ca81d305d5 0x2342122c23d0242 0xcd411c852b0036)) (q (w 0x8f40908243042e 0x1c2446842bf81aa 0xe405d813d0076 0xafc2ca88e305c6) (w 0x38451c8705041a 0x8fc121858d042e 0xe6122823d01aa 0x2df201dc2fb00bd))) (q (q (w 0x1a2c283405f8d1a 0x8f617c83cc827b 0x111a11fc2b7087d 0x2aca121c4c505b6) (w 0x3a450642458ba6 0xb461708b4c857f 0xf6416581e30465 0xf4a0f1c2d5116a)) (q (w 0xc405640ff81fe 0x1c3c38c86ef1476 0x85c19481f90f1a 0x5d60bd81748063) (w 0x5ee15c82bb1255 0x9ba10bc2730181 0x25c449e85c90bb6 0x80405c8663063a))))) (q (q (q (q (w 0x264c3de874d03de 0xe2c1b8899a8467 0x8ce0ff80c10466 0x34137c9b71025) (w 0x1ac4664273912a 0xfa15cc0b90286 0x2b041a182a1057a 0x37c0e6839b1286)) (q (w 0x7a432e825f0132 0x48a15ec8e3007f 0xb5632e825f136e 0x54415e886f03d2) (w 0xb8e2ee8032857b 0x233406084b111c2 0x1c441c5897d008a 0x39c15c87570e1e))) (q (q (w 0x26dc42281f9057a 0x132c16a42b9912a 0xae615c886f057b 0xfe447185dd02ed) (w 0xb141c580e109d6 0x12ac090800111c2 0x25b411941779052 0x42a88ab513de)) (q (w 0x1c3c1a4886f08be 0xec445387ed0eae 0x5dc0a880e10242 0x116c4ff88cc8467) (w 0x9bc47081770466 0x16c16f417784e6 0x9be1ba80c08467 0x302139c3770181)))) (q (q (q (w 0x178c06042c58bca 0xb7e13f837885ab 0x30217fc27f0629 0x9dc06043018602) (w 0xbde17b80c084ef 0x30213ac2750181 0x2a9c06040818102 0x4ce09980c0860f)) (q (w 0x302184c3970181 0x19c060430d883a 0xbf613f82fc80cf 0x302188c3df0181) (w 0xa340604117822e 0x53e0a780c0851b 0x272022c0450181 0x10f4060409d84fe))) (q (q (w 0x73e0e780c0862b 0x302167c2cf0181 0x9fc517400f801e 0x7400a80528183) (w 0x8c40158638803b 0xa2a015c5a308e2 0x343ff405387ce 0x35c247423190be)) (q (w 0x7c00e40d788f2 0x7e0bb8844803b 0x9fe3e389b70f95 0x22440981b11199) (w 0x7c1a6865d0996 0x48c12f8705120a 0x6c466428b82ee 0x7c14589268643))))))) (q (q (q (q (q (q (w 0x14243dc428b8d0e 0xd143408ba701ee 0xb2412f875b0cba 0x204c25b80e106b2) (w 0x2e4275801f0a52 0x5dc61882eb0736 0x14141c888288653 0x2fc42e48477061a)) (q (w 0x6a41c583f900c2 0x1e1c365876d0a02 0xd6430a82c907ca 0x229c00f84b701c2) (w 0x6a62a880b909d6 0x104c5a786630e05 0xae4414830d037e 0x250c28481a91026))) (q (q (w 0x7c61883290916 0x21bc17584eb02ee 0x1a2c34388e30516 0x284c23880b48353) (w 0x2cd443484bf0036 0x1c3438585a3123e 0x7e4090835913de 0x10bc3ff428b9062)) (q (w 0xa2e43982eb0516 0x10cc028804104d9 0x10b42148041812a 0xc3c52f82591792) (w 0x14617588730516 0x10b44f8804103a1 0x9645608bc906be 0xa2e52f830f136e)))) (q (q (q (w 0x44c1e9817f03a1 0xc2c4db82f9068a 0x3844c086cb0136 0x12bc275828b102e) (w 0x26dc1878a5f0002 0x234204dc2eb00a2 0xd6407084eb03d6 0x10bc5d18817097e)) (q (w 0x10aa089c84903f2 0x96415483431792 0x2e8c1a28681174e 0x44c0bfc39b085e) (w 0x14617580510136 0x3f204dc9dd0715 0x384361804d03f2 0x3d42d182d281fb))) (q (q (w 0x44e33f839f04b6 0x164407e87c70061 0x28c0c385148063 0x21c2051c5a30176) (w 0x2424015818780a2 0x18ec2e08aef0ef2 0xec4308842908e2 0x5fc2d1811301e6)) (q (w 0x7465e480a30472 0x20c20c3c611030d 0x1fec41f88470362 0x10a406f804102fe) (w 0x2f2421780a3103e 0x1060e8811301e6 0x28e41f8b630ff5 0x61c051834d0061))))) (q (q (q (q (w 0xa840c68345085e 0xc3c12d80b50d02 0x3cc020831301ea 0xc61d881130bde) (w 0x25c31f806d0195 0xac1184041812a 0x1de41c5890903c6 0xbac0208aef08aa)) (q (w 0x2f403686110062 0x18ec2e084bf0996 0x2e8c2d180bd06a6 0x13ac23a8a6e8057) (w 0x2052020c8150d16 0x34175406d801a 0x4a04bc0310c22 0x10341c5823101be))) (q (q (w 0xf8c2ad85c30636 0x25c0208475018e 0x299c0ff85dd00e2 0x12fc0b584af0b46) (w 0x132c036868b0056 0xc417581671746 0x3402040138c22 0x10b42e0840d07c6)) (q (w 0x4c09983530c76 0x12bc04a85a302ce 0x184417584bf02d6 0x2e8c26580310056) (w 0x1c3c28789dc8027 0x3343e180d90e5e 0xae275868b027a 0x1a04137814d12c9)))) (q (q (q (w 0x4cc1408357051a 0xac1be88308083 0x2c7c39789f9077a 0x198c3db87c3120a) (w 0x25605c868b027a 0xe2c0b584750b85 0x10425f855103f2 0x19740368a670196)) (q (w 0x78431d81cf085e 0x168c308803105d6 0x11d449e40418026 0x24c3db83f30aa2) (w 0x198c147816b11de 0x197403684bf0d16 0x184401882eb085e 0x2e400985a302ce))) (q (q (w 0x25e18e80410b82 0xac0ec87511061 0x3a406c89f913ba 0x1c6c589872f0e1e) (w 0x1edc3e180cd120a 0x198c04a813d09d6 0xae18e80b90d16 0x102204ac0970715)) (q (w 0x5406f84cb04da 0x1a0428e851f003a 0x254140808507ea 0xbac02082d5058a) (w 0x4c2d186110062 0x10440168408802b 0xc44db84cb05fe 0x37c2d1828f002a)))))) (q (q (q (q (q (w 0xfd404286810a3e 0x8c2016c0130502 0xbfc00089b909c2 0x168c147801502ce) (w 0xc4175806d031a 0x214340802d0c22 0x8c2020c0130502 0x4063831b068a)) (q (w 0x59c308803105d6 0x8c448780ca812b 0x18ec2e0809503ee 0x624016806d0082) (w 0x19fc34085ef031a 0xbac140808507ea 0x4c2d186110062 0x1c3c12e4013802a))) (q (q (w 0x299c2ee88ef0f86 0x1a2c00a80130716 0xc4175816700da 0x24a009c42f0c22) (w 0x1a0400e85ff0a3a 0x1e8a00acaa50cfe 0xf2c2a884eb08ea 0x184417581670d16)) (q (w 0xc7401880b90cc6 0x2e8c25f816b07ee 0xbac217806d0026 0x52016c6110062) (w 0xc4175838b0502 0x4c23184710c22 0xd82009c02d085e 0x562a881f91312)))) (q (q (q (w 0x1a8c394800504a1 0xb74195870b11e2 0x84c418402d83e2 0x13ac3d140318432) (w 0xc7405c868b0cc6 0x2160b98b208083 0x25609e892106c1 0x239204bc2b50c0d)) (q (w 0x132401340a38026 0xb742c28109004f 0x41410240b586a2 0x58c055844c818f) (w 0x24ac1dd8039042a 0x1a8c382890506a2 0x249c47887290e16 0x13cc4a3856e8157))) (q (q (w 0x74a066c5db07ca 0x142079c42f0026 0x59c40b88d10362 0x3cc2178013103e) (w 0x822009c0a30c22 0x2212028c0e1069e 0xccc48d81f1001e 0x28e5fa8348801f)) (q (w 0x72426d40f38a12 0x100207ac4cb0782 0x2b1c5c1849b168a 0x42600081c4820b) (w 0x6a42d489a70ff2 0x208a089c0131056 0x19743fc84bf0362 0x44c2554133934e))))) (q (q (q (q (w 0x4f618082ce8227 0x5bc565807f088d 0x4c1db8828829b 0x207418d81131032) (w 0x20a4058882a82cf 0x208408988190026 0x276c0d48b8e82d7 0x44c40c8529007e)) (q (w 0x5ac00988290b9e 0x114c294403f905a 0xfc40e834d0636 0x20a42e781131032) (w 0x4cc05d403f8026 0x59c40e825f0cba 0x206401f87f906b2 0x140404d41338226))) (q (q (w 0x1de43c189090e1e 0x165405c89db0aa2 0x1fe41ac81330356 0x1eb40b5882d007e) (w 0x4c41481131032 0x19943d9403f9056 0xabc158892a8137 0x220a089c17b0c4a)) (q (w 0x4ce40a88cf0646 0x1da0b3c1b9007d 0xa7203bc2e103e2 0xa4c472416b89ee) (w 0x3d20b9c01311c6 0x1ef406889690182 0x175c275867904fa 0x4c471859503e2)))) (q (q (q (w 0x16fc37e87a881eb 0xbec33c82ad0f86 0x7a418184dd046e 0x9142f7845701ea) (w 0x16540cf879905a2 0x175c17081f102ae 0x6fc472801311c6 0xfc44c83151132)) (q (w 0x205c1ac804281eb 0x4c47188e501ea 0x238a07ac17310e6 0xd5403441738026) (w 0x2392034c0f502e6 0x3d61d88013046a 0x2ec32e80c104bd 0x23ec47281a902f7))) (q (q (w 0x4c06d888b0e16 0x16340b5417f86b2 0x175c0d48187862e 0x205c0f8861111ca) (w 0x3020b9c17302fe 0x4c18b825f14ba 0x234418e866308ea 0x7a41b98099110a)) (q (w 0x239444c80b9031e 0x26607a8173007e 0x3c38588fb02f5 0x38444c801306b2) (w 0x205c07a8173007e 0x1a1c472400f8132 0x3c04cc01311c6 0xd6423a8060801f))))))))) (q (q (q (q (q (q (q (q (w 0x7a40e3881711a2 0x173c13e4061895e 0x238c32e858d03f2 0x2fc4d640c18026) (w 0x221453b838f054a 0x39c27b80c100c2 0x239411a8315007e 0x1a404c800f0026)) (q (w 0x12ac424400f90e6 0x274c1964061801e 0x422034c64f0c8e 0x205c009801f0d0e) (w 0x1840078849136e 0x4c00f400f91ca 0x266504844680c3 0x13041f782630439))) (q (q (w 0xe1411088e91256 0x1a4c22387370dca 0xc6c05c807f0d3a 0x23e400740bf83de) (w 0x238c2e780188183 0x6607088e50026 0x7fc442813d1091 0x13dc0b583f903f2)) (q (w 0x6425b88e50b9e 0x1c3447887bd123e 0x38400988e30182 0x71200cc00d1132) (w 0xc62060c0130352 0x6c05d88d101e6 0x276c0fc827d09ba 0x238c19a88490b9e)))) (q (q (q (w 0x6e407081210026 0x6401f800d1132 0x3c1a4870b11f6 0x239200cc8e50956) (w 0x2e5a00cc0190182 0x8541c1892b12ce 0x10c1d140f385d2 0x4c47188e50352)) (q (w 0x97a07ac019102e 0x3c18d8c3f08a6 0xc5c00988e30b9e 0x239400c881701ea) (w 0x3d6139803e8033 0x4c47185951091 0x107a09ec9b70032 0x239409e88170182))) (q (q (w 0xe8a00cc0190b1a 0x641a78817069a 0x70401f400f801e 0x4f625889ce8033) (w 0xb8a0b9c0e71569 0x13ac1fe417b83fe 0x626395884682ff 0x63600f8c09108d)) (q (w 0x296a0c4c18910e1 0xe143518447118e 0x249c60987f10e16 0x2382079c0f30162) (w 0x2d643788a7016a 0xea0c7ca3d108d 0x292c212403b82a2 0xf8400980210162))))) (q (q (q (q (w 0x5c531419f86ca 0x5e07084b308ea 0x1bf401280970779 0xff45e687c30e4e) (w 0x175c172868909d6 0x23b4059409783e2 0xe3421385f68167 0x1e540d7808b14f6)) (q (w 0x106c27586e10e3a 0x17544ec84fb08da 0x175c5c986790436 0xef41e281710f32) (w 0x1f1c40280b30e4e 0xa220d5c2e50d12 0xf142eb80a703fe 0x1a2417280b30e4e))) (q (q (w 0x1f0c40287c70dfa 0x10c41ed40a78356 0xad40348493050e 0x6bc22384f701ce) (w 0x5c43cc85d7014e 0x2cc39383bd078a 0x264c37e82e50d12 0x1a543a486df0f7a)) (q (w 0x7f440287c71596 0x29e0d587c30e1e 0xaec5da84590c51 0xa5c4c38447056a) (w 0x2b2c34a86b3014e 0x1f0c38786fd03fa 0xef41e281710356 0x1f1c05987270f32)))) (q (q (q (w 0x175c1728689100a 0x204a053ca67102a 0x29e05381718026 0x6ae2a985cb0ad5) (w 0x44617a82ab0221 0xd0c1a2822f02c1 0x13cc2ed867682c3 0x5b40ca87c2835f)) (q (w 0x5b618d837d11de 0x204c3fd859502d5 0x1b444b41958026 0xee01d803e80db) (w 0x6c607384f7181d 0x12cc568824712c1 0xe41ac80e10202 0x165440941b98636))) (q (q (w 0x12ec16b84988383 0x198c18e86ba838b 0x5a401f41c98172 0x77c120828482d3) (w 0x15541348325164a 0x36c44541cf83ea 0x74e148800e83a3 0x2c4a0ecca490ce5)) (q (w 0x77e05c8663063a 0xa620b6c34b02d9 0x9bc01f41e1842e 0x11b427481e483c7) (w 0x1c268866708ba 0x14643e840078016 0x2ed2024c0490096 0x13ac2eb867912fe)))))) (q (q (q (q (q (w 0x1ac437882711156 0x135c4c383c5035a 0x2df420c84150016 0x4c453868d05ca) (w 0x23b4046400b8636 0x239c1be800a8097 0x229c346804b0e4e 0x23c454a400b8026)) (q (w 0x2ed437a86f9127a 0x18a42da85b30b62 0x13a4260852d0b8e 0xcaa0d6c31b0172) (w 0x7960fe8acb064e 0xa1414185d90979 0x20c2f78bee83d7 0x24f411380070d0a))) (q (q (w 0x41c3a984970962 0x9ac0ee836f0a32 0x7b40f5826503b6 0x2e400680030012) (w 0x3c3b6875b0f0e 0xc6c1728b7d06f6 0xe0c1c284470d8e 0x12f420b82708007)) (q (w 0x113437889b503d6 0x2ed42da8628800f 0x14c423b80cf0b8e 0x1d401784950926) (w 0x1bc44da800701d2 0x118422686b1035a 0x247c1728b7d078a 0x79438586fb0e1a)))) (q (q (q (w 0xe0c1c28987088e 0xe2c00181ff0636 0x118422686b1035a 0x1bec382879916fa) (w 0x23c43de80270e16 0xe144c3844703ca 0x2c1e283830636 0x1ef405a400385ca)) (q (w 0xc00f85af11e2 0xe0098bd10026 0x7a003c01317a1 0x4c00388e70c5e) (w 0x7c4c38446800f 0xc47685af03ca 0x1c1be8383070a 0xe009800b0636))) (q (q (w 0xe001804b0e4d 0x1e5f08baf0389 0x24c004c1e1001d 0x9e00988a68017) (w 0x1a017c29f001d 0x1fb2003cbc51412 0x22742d7404b8026 0x135c04c40038006)) (q (w 0x66c06a823e80eb 0x145c485850492 0x81c39386eb077a 0x4c0bc81f10166) (w 0xb42758355001e 0xc438400586aa 0x5da001c0970fe2 0x4c0d4402d8026))))) (q (q (q (q (w 0x25e0bb8c308107 0xe1a04cc3a1001d 0x7a405040a5814a 0x21e32b80868143) (w 0x48a05ac35903a1 0x165416840cf82ee 0x31e32b80c681ab 0x13a083c6570371)) (q (w 0xc741d7404f869e 0x5de18e83c88247 0x1f6a014c4b30051 0x164400a419b8966) (w 0x2de00680b6802b 0x1312028c00d00a1 0xd2c07141a9860a 0x961aa802481c7))) (q (q (w 0x47a03ecaf900f9 0x192c0f9411f962e 0x2b60fc80ac835b 0x3a0dcc3a5001d) (w 0xe5400741c58736 0x76e163800e83a3 0x3a0eec3ad001d 0xe7400741e18756)) (q (w 0x7ae1cf800e83cb 0x3a0f6c3a9001d 0x9ec00741f18c06 0x7de150800e83e7) (w 0x3a0fec683001d 0x1a0400742058cfe 0x3e33e800e8413 0xfa0aec15d007d)))) (q (q (q (w 0x51c01f41498292 0x52e0a5803e828f 0xfa075c0eb007d 0x6fc01f421386e6) (w 0x6f60de803e837f 0xfa0e1c1c3007d 0x3b401f415f82be 0x206040803e81db)) (q (w 0xfa0dac1b5007d 0xbec01f41b38366 0xfe11b803e842f 0x8220a8c15105bd) (w 0x784049421983ba 0x26dc08488028437 0x42625588970106 0x8761a284a30411))) (q (q (w 0x11143d5811d00f9 0x74c0dc8208823b 0x11bc07d83dc8443 0x23ec0488aef13fa) (w 0x1c34385820d123e 0x7e42ca80b90e0a 0xccc048c4b301c2 0x12cc30a83e707ca)) (q (w 0x7e42ca88870fb2 0x20d4175835901c2 0x88442f40fb8212 0x88618e831b10ea) (w 0x1c2c47d8aef02f9 0x3ec4478221065e 0x7e417582950176 0x42441a835901c2))))))) (q (q (q (q (q (q (w 0x173c44b40fb912e 0x5f207dc2eb01f6 0x88607d880303d2 0x2f6418d86c10159) (w 0x4da118c7d910be 0x8aa032c06501da 0x43c37f875d03c2 0x37c20384030216)) (q (w 0x8ae53081370262 0xd0c0ae84a506dd 0x1c4443a81b90972 0x1974032822b01a2) (w 0x241438786ef0462 0x8844ed87790f06 0x225c2e7816b0032 0x20d40fc82eb0b2a))) (q (q (w 0x3ec40181e90212 0x8860dc84b882bb 0x173c0bf877f13b5 0x42441a82eb112e) (w 0x11ec447422b82ba 0x190453084ff0e66 0x2c2459283e50912 0x3a406c8969182a)) (q (w 0x247c3a08bdb01a2 0x10c13e87bd0996 0x13ac2e7817f00c6 0x2e444387d90106) (w 0x20d40fc82eb0b2a 0x57407d88030212 0x812021c8970456 0x882031c37b0bde)))) (q (q (q (w 0x6e40fe40e983c6 0x53c0a5836c81f7 0xd9a084c1e304ee 0x3ee0dc80fb0256) (w 0x17bc095c1b90409 0x460fc8010829f 0x5760fc89cb1755 0x2b3a0fec1c50411)) (q (w 0x794049401d803a 0x7fc54741e583d6 0x3e0e9800e8443 0x2ae2115c1e10409) (w 0x1ef4387823192d2 0x23c411842358f86 0x220c01e88708463 0xf4a01ec31d0636))) (q (q (w 0x6dc4414237838a 0x8fe0098156836f 0xda2120c1c50409 0x7b40a3c1e3028e) (w 0x24c0f08160848b 0xbf41a14161837a 0x9660f08342848f 0x4b212dc1b90689)) (q (w 0x98e1e683cf05ee 0x6d40e183090479 0xbc0fe423d8622 0xa6014819284d3) (w 0x65a135c1d10411 0x3840144197985a 0x8160e882048053 0xc22096c1db0259))))) (q (q (q (q (w 0x74410483d103ee 0xf3c0f5830884db 0x3d4137c1bf07aa 0x8f607a823c84e3) (w 0xc1a139c1e306d1 0x78c00442778372 0x6f60de81b30126 0x6e407d8147063d)) (q (w 0x84c1e740fb83c6 0x93a0a3c16703a2 0x30c05e830302be 0x2741e782c10126) (w 0x6fc11b81c50482 0x4b4136409d83d2 0x9aa05ec2a5040a 0x74c0fe40c383a6))) (q (q (w 0x6fe0dc8342825b 0x7f408782cb02b5 0x1ac1a283430482 0x1ae0e280130a52) (w 0x1cd424383f11705 0x197c0dd867901e2 0x24f43de80c70cc2 0xf942ad8905041a)) (q (w 0xefc38288f10b1e 0xc6c05c816f0332 0x29ea0adc4750b9e 0xbb41e283bd00c6) (w 0x1b8c06384d7088e 0x1f0c3df89050e5e 0x1fc0e580638f6e 0x7bc2e7831b1596)))) (q (q (q (w 0x40c06441bb8402 0x11b427f86d501b2 0x31c4ec85d51726 0x1c1447889050f7a) (w 0x56c0f782010376 0x24a064c31b08ea 0x82405082cd03da 0x32441f81d3001e)) (q (w 0x20dc3e5816d1066 0x32609080b10b9e 0x4bc07680eb033d 0x91408480090c7e) (w 0x3660f4801903c6 0x198c1be814111dd 0x3dc08180d90716 0x1ccc07883f1093e))) (q (q (w 0x23342358475018e 0x22406689d9178a 0x1c6c10688fb0f7a 0x1c1438588f1120a) (w 0x33c00f8097124e 0xc6c05c80c9114e 0x32434482bc8193 0x20c4058886e8193)) (q (w 0x121403440c98192 0x2e42e780e503b2 0x1a6331831d0aa2 0x542e18481040d) (w 0x1544034801f012e 0x2bcc2f7800e81b3 0x11d42428449119a 0xf941f385c908ee)))))) (q (q (q (q (q (w 0x25c00a84530b86 0x1a2445387ed003e 0x3a41c5831d01b2 0x19742c6825f0aa2) (w 0x10c0f480130192 0x1c42c689a6802b 0x85426940c9802a 0x134a06cc2510496)) (q (w 0xe449582490706 0x33446680c701b2 0x23ec3de80890512 0x23c448286a30df6) (w 0xc6c39587050e16 0x7c0ff85dd011a 0x83c0df838a811b 0x197412f829b08aa))) (q (q (w 0x1a2400f808d10de 0x5e42ee81e90192 0x560098043002a 0x2f2c1e282b7054d) (w 0x1a8c39482510496 0x236174870b11e2 0x5a401d827710e1 0x2412280930102)) (q (w 0x249c4ee80d10716 0xe2a004c1f90666 0x7e44ee800903c6 0xec0f9849c8013) (w 0x189c2f781968103 0xc0c18c845703a6 0x3262ca8aef0102 0x4d4087821b0685)))) (q (q (q (w 0x15b41f683e30816 0x2dc2a8857710e2 0x7e405c80190102 0x9d42df408183d2) (w 0xbc0498b2b03e2 0xc6411182f303ee 0x170430980810606 0x1c1448481e90192)) (q (w 0x48404686e311f6 0x83c1288057008e 0x2438586a30496 0x16540fc82e90032) (w 0x54009804311c2 0x4da004c015108e 0xccc12880d100ae 0xb740fa870f0dde))) (q (q (w 0x29b40f985be808f 0x181c13280470f06 0x23842e982310df2 0x7d400c803b047e) (w 0x7cc16185be8077 0x29b40648b2b0126 0x88c17981f7005e 0xc0c18c87830f42)) (q (w 0x23840ab80470ba6 0x7a401d82dd0032 0x11e2e980c88077 0xec040c59511c1) (w 0x10c00a80130012 0x5c2004c015108e 0x205400ac00d0162 0x24021800d0077))))) (q (q (q (q (w 0x2340658834811b 0xd5402140098012 0x8aa064c009011b 0x43c31f40cb83e2) (w 0x2f745ed81370262 0x15440d681c881b3 0x97c0f782010716 0x57c2e8827d04ee)) (q (w 0x25a406580d901a2 0x1edc3de89091326 0x85c01f86790d92 0x643e5883709ba) (w 0x1845ed88470d12 0x2f740f4865d0b1a 0x76c11540e9906a 0x1b240658092821f))) (q (q (w 0x7dc017822305e6 0xbe0f483030632 0x32c13e80d101b1 0xfc07486c903fe) (w 0x163401784dd042e 0x7a4423865d0f5e 0x4c5ed8bdd0032 0x2600480c9106a)) (q (w 0x17404580af006d 0xdba00cc6ab0f22 0xbe09581b9048e 0x2ce427e83830421) (w 0x19a435f4037818e 0x1b5c0a2403f8aba 0x146423283b50206 0xe4330865f1256)))) (q (q (q (w 0xfc0b58be912e2 0x2e418d80c7006e 0x1c3c058804b004e 0x1ca436c8705120a) (w 0x23ec47887bd019a 0x247c24983e70e16 0x11d40fc8b8d0e1a 0x2e7201bc0e709ee)) (q (w 0x170c1c5812b0372 0x19742c6825f0aa2 0x1c14484803710de 0x2c44668b8d08ea) (w 0x7a405c801303f2 0x11bc1bd80aa806f 0x2cac0fb84cd0412 0x62c0ed81f30126))) (q (q (w 0x2dc18d80c704be 0xba402481f910e2 0xf5c61582f30446 0x247c073849307c6) (w 0x1c1448284750e1a 0x83c0b1805711f6 0x1c2c35182e90496 0x127a01cc1f9171a)) (q (w 0x2ac07883f1066e 0x2dc18d80c70e66 0x2e4455887108de 0x2c24174804908ea) (w 0xe427284f503f2 0x23ec382820d120a 0x1c2c35182e90496 0x238446781f9171a)))))))) (q (q (q (q (q (q (w 0x102c04940398026 0xd0c4ad83e303c2 0x37c02b820f0ada 0x97c0b1824b0aa2) (w 0x7e4470865d05d2 0x1c2c35188fb0072 0x7e45c680130102 0xe60f480430012)) (q (w 0xe201fc1f91719 0xde0218009006e 0x82416681110125 0xdc0e980a1001e) (w 0x3401d804306aa 0x53c480400f8086 0x6b40e488330372 0x17442a881ef0402))) (q (q (w 0x19742c6825f02d6 0x38c4c989691062 0x1edc3e187bd1212 0x1ebc27b868909f6) (w 0x18400987cb106e 0x343fd81e90172 0x20d4004884701ce 0x89412c4009801e)) (q (w 0xde0ee8118801f 0x2e0f182450015 0x2201cc1f70431 0x142404340098956) (w 0x15e13880088077 0xd6c18c803b1019 0x1a8c04d84730176 0xf8c1f38481041a)))) (q (q (q (w 0x6bc26e84e3090e 0x57422987050e16 0x198c4ee8235151e 0x16542e7826d0716) (w 0x20543e38171069a 0xc6c02b87fb153e 0x2407a81670172 0x9c411e87fe8077)) (q (w 0x14201dc0090076 0x15e05c80e107f6 0x121c03e80f909fd 0xe240ea8b251612) (w 0x7e42ca815d1206 0x13cc48286cf11f6 0x20fc44d87e109c6 0xfe4382870d0e16))) (q (q (w 0x2e407086c500ae 0x28c41d885cf0636 0x3d419a826d0716 0xc6202bc00902ce) (w 0x3841fc84dd038e 0x28c42e7805703a6 0x3d419a826d0716 0xc8202bc00902ce)) (q (w 0x7c02580fd00a2 0xcd4136838b00ae 0x240b380f50242 0xe24481807c80a3) (w 0x241436781010966 0x6c382870d119e 0x211c07e80e11476 0x9b41c5801300a2))))) (q (q (q (q (w 0x59c1d88a310172 0xec090800901ea 0x2444344051866a 0x57422983e70036) (w 0xecc4ee8be909e6 0x173c0fc85950716 0x1f444308a3104da 0x4c11e886f1062)) (q (w 0x38409080f502ce 0xee004803b00a2 0xec02bc23d10e1 0x2fea01dc00900a2) (w 0x24f438787bd0a5e 0x198c3bc878312d2 0x1544245838b0ad6 0x2e40048529028e))) (q (q (w 0x1774009831b03fe 0x11bc5a3801880a3 0x2bf41f3879b11f6 0x574118870b09c6) (w 0x70400882e116da 0x20140b8834d0b5e 0x7fc2ee80510ff6 0x14a2008c0130636)) (q (w 0x2054470834d16da 0x4c01d8011108e 0x854243811c8023 0x88412a8b250466) (w 0x7fc2ca808f00b2 0x1b3c38289050bba 0x1c2c47d86a30e1a 0x38418d834f126a)))) (q (q (q (w 0x6ac0ba811e8033 0x41c23a84b30146 0x114c00d8019119a 0x48400981ff066a) (w 0x247c38289050bba 0x24d438588fb0e1a 0x66070831b069e 0x28b4284837b0411)) (q (w 0x63400d883f0146 0xcd400483b10032 0x1c1448281210026 0x24d438588fb0dce) (w 0x17740ff831b069e 0x11a00cc0110076 0x1c2c10788fb0dc6 0xb8451d86ed0176))) (q (q (w 0x211c04088e101c2 0x4c008834f0032 0xec0ff800902ce 0x27443740118636) (w 0x66009800902e2 0x2440a809d10e1 0x27441840478026 0x14600980090ff6)) (q (w 0x198c3bc81d70825 0x15444ed80c5063a 0x19740a3825f0716 0x6402380510176) (w 0x2e4008803b0012 0x23ec53480ee8023 0xd640ff89ef0e16 0xe2c091825e8033)))))) (q (q (q (q (w 0x238405d81470cba 0x4c01d80090032 0x97a00cc01106b2 0x2ec1c5865d018a) (w 0x6400f80e1028e 0xec00480130022 0xa4c15c81708023 0x2401dc3b10033)) (q (w 0x16c57e40478026 0x240c1c4844d05b2 0x2f4273838b08d6 0x2a3c5398b09021a) (w 0x2e42ca85cf1812 0x12438588fb03f2 0xcd44938705120a 0x116c4664051869a))) (q (q (w 0x48402880cf0036 0x249c386891f008e 0x11e19a80130012 0x174412f81ad127d) (w 0x1ef4484899312d2 0x25c40f782010f6e 0xe2c2c6866317d2 0x7c05c8045062e)) (q (w 0x14607384f70026 0xfe441f80c30715 0x1443fd834f002e 0x1f2c3d784f701ce) (w 0x2418d8047106e 0x4c01d40478026 0x13dc0c988cc8077 0x247c149886f025a)))) (q (q (q (w 0xd6406d83330e1a 0xee00981f90076 0x2fa4028819b153d 0xa941c5831d0cc6) (w 0x7140968263107e 0x20c43d784f701ce 0x11c01d88370f96 0x2b201dc0130012)) (q (w 0x2054294855103f6 0x241400980810fe2 0x1c2c47d86a30e0a 0x211c00880e71476) (w 0x11d4259844a808f 0x2f41c5801b119e 0x28ec023812101fa 0x1fc44238009066a))) (w 0x23c01101ce 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,11342643257),(1,55010294193511187549102121),(2,27916384369426829452527916192570351622),(3,4237577170420660672064447312280983832851775494),(4,1572960),(5,102814001233948),(6,532505),(7,12282355881),(8,11275075612),(9,241),(10,83571272851497),(11,4612172457770517725209),(12,8855000140521129877528),(13,968373986718318694),(14,1053962173263904920),(15,16107044904),(16,1080952980809744496),(18,130870832096186936620064809),(19,917571),(20,50583373799449),(21,450660953796425137817949503518),(22,1384560),(23,102816619380781),(24,819747498070695971),(25,563009332955086877),(26,107606942200097060577058821),(27,14429905055),(28,12282224736),(29,756673463317790749),(30,869287645137387571),(31,169328549109789),(32,4612127424522687619131),(33,1572928),(34,106115422691372),(35,756672913562066988),(36,170436516577287),(37,917511),(39,169328481902617),(41,7261382443992048220811492524834822),(42,84628386437721897362989078),(43,869262901427666972),(44,732894659248524229666949767173),(47,34155733365228339298959389),(48,917544),(49,539070576282494019104931888019121040146438),(50,972865490710994972),(51,1044928032014377004),(52,38690238422649948082757688),(53,869295343665070177),(54,12886147196),(55,96768365895717),(56,576529478759940141),(58,65803276479373310033696691318098624518),(59,11068555393317841739805),(63,1787965338432978950),(65,8658067553),(66,16071121453314159088894824025038792210212133570088200250114052),(68,1396234088830402615),(70,12885368873),(71,10920981429183293235238),(74,563003284097818665),(75,16107044901),(76,118210050842777),(79,1387210951086800952),(81,51682885427225),(82,1207009233309114377),(83,864774695701291032),(86,6288279869071146363526451994607620),(88,68727060570153),(89,126035239624294202171826182),(90,1387133426993438745),(91,463906499438387206),(92,119),(93,1777760),(95,80973718707926217684964920351912492729550690214290286229558572699645431037956),(96,68725986754585),(98,508963386701488148),(102,1711563579859771428),(103,131948912369719),(105,85837127659278206108901395),(106,13577380161132322725929),(107,1531274456746663955),(108,65289078592632984779784249),(114,4612194981814693535803),(117,84122639949852),(118,84122639835164),(121,21269940005792998703150902980976443396),(122,106115556016156),(125,4868318111417960583428787713441820),(126,56628540153881),(127,869299193499730073),(130,17678415036540548627691533137486789497114144269914614072999942),(132,102815276302364),(135,12282355814),(137,7464694295657967330057755998740527),(138,316950432973853925005018472485),(139,97318121750572),(141,131403519107230),(145,508963386701578285),(147,594283460402916228907131527265),(148,436896995966484509),(150,118210453495904),(153,767587508751158563835499446327),(157,85837127659277656353087508),(158,12618104424505985916950),(161,186923486994461),(164,102814740275228),(165,120409073868828),(166,6247145585657011012569289925459974),(167,12550856815),(168,103916331442205),(170,37782916796561984714047520),(172,108205613125040442998374504),(176,6752233497389389627420),(178,508963386433052713),(181,563009334028828701),(183,169329153204260),(184,10201464856),(185,169328549142557),(187,4722929494949433376809),(189,68725382684701),(190,1769574),(191,1711436585461710945),(192,105015911309436),(194,65893578467996486855745682),(195,5645266695888614752285),(196,6715371515744644554800),(198,13135162736757658943524),(199,732911282716629872596381704200),(202,50780492797022162506719256),(204,4722929492203674206244),(206,128101426372633),(209,824251651548455014),(211,7932924206095166324889),(212,8032626523360409320043895322968070),(216,1878071421746741277),(217,88521357598748),(218,106113677910044),(219,837769594571071551),(220,12819325111),(222,842261651272335388),(223,12550856870),(225,106113677795356),(226,12953575607),(230,106113677860960),(231,1022646077916202674487325696035),(232,12953575611),(239,227057540292667),(240,12819292335),(241,103916398542876),(242,12953575568),(245,12953575583),(254,14899749047),(257,8052433563082687043745164797558790),(258,15973490875),(259,4722929483404561285156),(260,1818814),(261,100065759141913),(262,3383639),(265,106115557187612),(270,119311441576119),(271,9924807708507631837218),(275,122609909063777),(276,100616656707686),(278,100616522457190),(279,100617059360870),(280,1896074823730659364),(281,732891937394493123879929847825),(282,1715930838635839524),(285,15975456864323064225833),(286,106115153362972),(288,15973490871),(289,539060440919026155796043308789213509582854),(290,102815007866908),(294,50583440916499),(297,462801633251032092418657395631086737866756),(299,4722929486153340190745),(301,12550856854),(302,169328750559277),(303,1908838),(304,15637749862),(308,120409476751456),(311,869298092443533340),(312,106113140097052),(313,855786743872716828),(315,1058449279075934252),(316,1387139474575826969),(319,2684551175),(329,68727060373533),(337,107605466460562917945614372),(338,106115557187628),(345,108203214755541699262816303),(348,1080948030725160989),(351,1878058225124057093),(356,15384998937021754146836),(375,158471136067117589551607054342),(376,14020088508101597437981),(382,131403116503085),(384,106114751733804),(386,96718788372538105564430367),(388,106114751643692),(400,72542264548408888558141526),(412,93699683579486706757722162),(430,112710814679172),(452,93696104717478324525588505),(453,1523770),(481,279803768724218858952743911441),(508,4612172457768638677012),(510,14020088508102336061532),(514,316950432973853925004884025369),(527,1900640),(530,756693807639068712),(550,1765436344710070278),(553,486445388363350057),(567,118790096367881736153481252),(575,118209782161510),(581,131952670482535),(597,1384544),(604,7010609527556194762855),(611,104465886945382),(617,2804112281281264459785),(619,96718788444595699401023535),(621,972865490711117969),(646,1783487582161289282),(651,1711438235534327853),(660,1253478),(689,316950432863150942564624302130),(744,107606942240636057716105236),(780,14351864145614343290884),(849,3481897),(850,4722929486153944170516),(851,3547417),(864,169328549183493),(865,463909248217456660),(876,3514653),(877,3547421),(881,3481969),(887,3547433),(894,3547437),(903,3547445),(904,169328750395412),(917,486445388296224809),(919,3547457),(947,819744202422255670),(949,414379547988213765),(953,3514721),(964,89070240825468),(975,4722929492200654143508),(983,1080956277935153192),(989,316950433490434828759296966704),(1052,1787965339372404740),(1142,3416373),(1143,1711438235534458939),(1144,3449141),(1149,3481957),(1154,3383607),(1156,3383655),(1163,14056995480657270865952),(1167,3514709),(1171,20669980713),(1191,100065759690809),(1199,4103511359879034376757658085426249045511487494),(1204,3449189),(1205,2629941),(1210,85838345315523856779345932),(1212,3416421),(1219,11806425167262682382353),(1224,4722929486155219402781),(1225,3449173),(1231,38688024556625685660303380),(1243,1384601),(1255,12618104422856315822102),(1259,111225344855152483302383633),(1262,169328750559268),(1267,415961757322706005379592093700),(1283,118210252169369),(1284,96718788372538105363095583),(1285,96718788444595699400908832),(1293,824241753258901528),(1304,100066832883737),(1309,169328482000916),(1315,12544348973408136609812),(1334,195720653889581),(1337,195720318353475),(1339,106115422937254),(1372,13135468948547038543908),(1381,20669988883),(1411,37783433309914493360685076),(1418,96718788228419618752290857),(1426,1603340847951454243),(1443,1603340298195673129),(1444,316950433490412303611649531924),(1466,436896996302069785),(1476,96718788372538105362980881),(1483,10920981429183494561830),(1506,208915800236139),(1509,11806492730053186011177),(1512,131950053171265),(1517,105565331456057),(1522,96768365985945),(1524,4612172457768638513172),(1534,563003283695050772),(1540,1603350194404778020),(1545,4722659250933976137769)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2185296 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0xc2440a82cb01fd 0xe40ce83430482 0x21c40e280bb0cba 0x44004803b008e) (w 0x114c29481948073 0xc6c2ee81ff069a 0xec0c387fa8077 0xc8201dc5dd03fe)) (q (w 0x4c27b8293002e 0x11e2ee84530242 0x13dc00b801b107d 0x1c2c47d8047031a) (w 0xec090834f009e 0x7fc00983350636 0x14a43fd403b8bba 0xec40b580190916))) (q (q (w 0x17740ff80130012 0x2332023c0110072 0x21bc09684f7002e 0x177400983590526) (w 0x4b4259883e802f 0x11c00b883102f6 0xe400880090076 0x211c3958528802f)) (q (w 0xbf40c281508077 0x9041e783430216 0x21c40e2834504d2 0x174c00481cd0076) (w 0x211c00988e105c2 0x20540ce841e8013 0x4401c80170012 0x2f1408240098956)))) (q (q (q (w 0x1f0c16b82e7019a 0x304c3af87770f06 0x13ac25884750476 0x23344378097016e) (w 0x7c013804b11c2 0x21c2008c0b917a2 0x5e05882e91826 0x1dcc0cc8113017d)) (q (w 0x241410689090dc6 0x1edc3df87c10ac6 0x11d41e1876b049a 0x13ac0bf831b0962) (w 0x211c3d78831107e 0x4400b88370f96 0xc44f3401197a2 0x135c4c386c11596))) (q (q (w 0x1c3c19d83391412 0x1edc3e189050e5e 0x1ebc418817f0636 0x4c5e88017108e) (w 0x241419c40178172 0x2dc18d89270e0a 0x5c00f804b10de 0x6da008c0130022)) (q (w 0x80a00bc37b04e6 0x11d4031824d0ac6 0x20fc0bf831b0962 0x173c41b87cb1062) (w 0x5c018c0b109d6 0xe61bd8209044e 0xe2c0db83810055 0xc6c02f80388057))))) (q (q (q (q (w 0x211c438800305d2 0xc60098bd10062 0x264418d800504e5 0x12c47088cd10de) (w 0x89c018801f004e 0xac104801317a2 0x16004801106f6 0x1ca40118b8901e5)) (q (w 0x5bc0a488f10f12 0x7e41748871002e 0x53200bc1090162 0x1f0c397870f130e) (w 0x20c40bf8383070a 0x20dc3e588470f5e 0xc02f80168047 0x2c417488710636))) (q (q (w 0xac0098bd10046 0x2f6c00480430022 0x2dc261817c8007 0x12c0b8886f000a) (w 0x2f6c009804300c2 0x2e2400340038006 0x249c47887290f7a 0x42401040058d16)) (q (w 0x2334085899100ca 0x4c04c84cb04b6 0xb9c36c8084800f 0x1c9c1f283e705ae) (w 0x6c4352899f0e1a 0x52008c0e7007e 0x13ac103838b000e 0x1e058868b03f2)))) (q (q (q (w 0x941de82b50509 0x2cc3e187270dfa 0x1c16e85dd0a2e 0x1a2c05880270096) (w 0x1432003c1f909d6 0xcac55c88390a16 0x23b44bc82bf139e 0x2e5c37486eb041a)) (q (w 0x233c07b820f0962 0x60404c825b0686 0x22ac3f881f90172 0x5e00988e10b2a) (w 0x3dc50d850b0279 0xdec226834108de 0x261c58a8305041e 0x23ec394824b1796))) (q (q (w 0x1c2c478820d0d46 0x5c1c5809f0e0a 0x2f44470859505d2 0x1b43f888ab0026) (w 0x2405c81f9000e 0x1092003c0030086 0x42c4c880650212 0x132c04c825b107e)) (q (w 0x279c16d81a88043 0xc1436081ef00fe 0x1f2c41b831d13ba 0x1092012cacb130e) (w 0x5cc536822d00ca 0x96c01083430216 0x25a401288330372 0x1f0c3de872f0e1e)))))) (q (q (q (q (q (w 0x1843d784cb07fa 0x211c34584eb0026 0x10c00387fb0012 0x8604680078006) (w 0x1e7c068810f01b1 0x211c00987af031a 0xdc0f081a6804b 0x8bc06c402b940e)) (q (w 0x94068838b037e 0x11d408a8a47031a 0x25a4015883f0962 0x132c0bf87bd1326) (w 0x1a2c00980610f5e 0x1c01088470ff6 0xe00480030086 0x12c002801310dd))) (q (q (w 0x552002c0b1004e 0x22003c2dd0bba 0x282a002c043000a 0x23c45e888e10e52) (w 0x1443889270026 0xc0c880090086 0x440de400597b6 0x2c404a804b0716)) (q (w 0x1a2c275801503f2 0x27a003c191000e 0xba400b83c512d6 0x240098bd111c2) (w 0x644004800700da 0xd5400280430006 0x245c0bf40058086 0x4c03087af0046)))) (q (q (q (w 0x20d4423868b17b6 0x20fa003c0090322 0x4604c81bd0286 0x39402081ef00a5) (w 0x562a8848b1812 0x20fc0a181b302c1 0x441c5401788fe 0x25a400b8a6d002a)) (q (w 0x1edc3de89091326 0x4c03087af02fe 0x211c3e588370012 0x1441a87fb000e) (w 0x136c00540038006 0x52c1b44005837a 0xc0068042800f 0x1e0dc80068007))) (q (q (w 0x45a008c0cf10dd 0x560f38be5048a 0x1c04c80fb098d 0x19c1ae40178372) (w 0xda4005801d0292 0x1ffc0dc8277000e 0x1f1c03f85a900ea 0x1a2c0cc8acb002a)) (q (w 0x29cc3e1870f0e5e 0x1b8c4eb87bd12d2 0x4242e7817f0f7e 0x3ac3b3400783c6) (w 0x424265800501da 0xd2c00081e3002e 0x90a002c611000e 0x1f1a003c30500fe))))) (q (q (q (q (w 0x79c00380490346 0x1a2c0cc8acb00d2 0x1c3c39787b7120a 0x1ef44b48a730f86) (w 0x5fc3df86e313ae 0x26dc000400b8b9e 0x141c5800b002b 0x2b2c13f807e800b)) (q (w 0x80403d86b3002a 0x39c0b585d112ea 0x29cc4eb8005034a 0x1b6c4c989690dc6) (w 0x1f0c3de87bf0e1e 0x173c11c84eb02fe 0x1602180090006 0x2e0b7807f00e9))) (q (q (w 0x2a00ac9b70005 0x2b2c39789870d16 0x173c0bf87c30e1e 0xe2c00382068017) (w 0x2c3ff8229037e 0x1cbc38789871596 0x1a2c275817f0f86 0x43e388050b9e)) (q (w 0x24002858f002a 0xc01680430006 0x144db8814800b 0x16021800d0006) (w 0x10c00689b7014d 0x42001c003000a 0x2405c801300d6 0x5fc42340058006)))) (q (q (q (w 0xb840bf8188800f 0x25a43de85d3000e 0x1405c806b14da 0x164db80030012) (w 0xf3c1e681830235 0x74410982050412 0x2e04188ee800f 0x2c06280e11029)) (q (w 0x25a43de80070716 0x3603085d314da 0x253c53b814f02b1 0x36c06283330716) (w 0x1c3c3de82f1102a 0x1de43c189691212 0x34030858f14da 0x2e400280030012))) (q (q (w 0x84c25c400d83fe 0x6641c58a3103a2 0x211c04182f10016 0x163c53689690f7a) (w 0x343fd80610ba6 0x7fc00280030012 0xd640418070801b 0x46009881311c2)) (q (w 0x2c00ac0070715 0x20c06a400b902a 0x81453b85ef10e2 0x48c047838b041e) (w 0x1ef43cd800b06b2 0x5943c189690dde 0x164400885d314da 0x2d417888148017))))))) (q (q (q (q (q (q (w 0x1e0c4b4870f0f7a 0x1644005801114da 0x140018009001a 0x37406b8252800b) (w 0x70c0f2400b89da 0x81a006c3cd07aa 0x205404184eb0002 0x21c425f81328023)) (q (w 0x5e1bd81c5129e 0x21c404480a3119d 0x8242638509129e 0x2ff43828905002e) (w 0x7fc00880e10662 0x26dc18e82610cba 0xc00480070716 0x95c3fd4011800a))) (q (q (w 0x20c003838b0a52 0xc0048011108e 0x233a008c1ff000a 0xf40948017897e) (w 0x174c25781ff0066 0x2403082610cba 0x7600880050006 0xe2c4188139005d)) (q (w 0x1b6c5f4804f02a6 0x1f0c0d080db0e1e 0x174c27882f10ff6 0x7403088470a52) (w 0x7fc00280090022 0x7600285288023 0x2384010c3590181 0x87a011c01302e2)))) (q (q (q (w 0x99c26980790712 0x63c04780590466 0x73c14482850546 0x1be448286a311f6) (w 0x97411887050e16 0x7fc05c881506b2 0x165417085d30472 0x17bc12087fe804b)) (q (w 0x5dc3dd8359069a 0x165401280830cc6 0x7401185d305c2 0xc00480050022) (w 0xae2002c003002a 0x12dc00540158026 0x247c47d8b25168e 0x9e4039870d0e16))) (q (q (w 0x22ac40a80770512 0x8c417886f90fe2 0xb842e981ff046a 0x6440a400b8b2a) (w 0x74011800b06b2 0x2400880050026 0x32002c0030762 0x1407a88470602)) (q (w 0x9c4001400b8006 0x6c4674011800a 0x205407e8b750033 0x8e402b8271047a) (w 0x1400180090016 0x23ec01a80ac8017 0x134482891f0d46 0x1b0c382870d0e16))))) (q (q (q (q (w 0x21c407385911476 0x26dc423852900d6 0x6e09084ed0172 0x13b44388029002d) (w 0x8740934017902a 0x7f4263800f068a 0x197400b81c50482 0x3e40a819d0026)) (q (w 0x21c407e80290031 0xd1200bc847102a 0x15407b8017038a 0x7e41ac82c90d96) (w 0x39c001800f108e 0x2440a84b709da 0xc004800b0036 0x3418087fa8017))) (q (q (w 0x1400180f504de 0x173c037879e801f 0x7c18080e70d0e 0x14c2b440178026) (w 0x14a42a8858f160e 0x77c4b480170f96 0x1edc3de81ef1212 0x173c343817f0f3e)) (q (w 0x198c18e8013003e 0x2427880050006 0xe2a009c0e70016 0x140018013008a) (w 0x264425f880c8027 0x20c2d480010cba 0x2c00480130ff6 0xec400a400f801e)))) (q (q (q (w 0x4414980110006 0xd340bb40118016 0x8f400387ff0716 0x5c4041829302e2) (w 0x1400180090022 0x32003c00f0016 0x3607a81eb0612 0xf3c0da83090799)) (q (w 0x1400180f5001a 0x3e1528368801b 0x461fc838b03a2 0x2d22009c1210415) (w 0x5634385cf0aca 0x257c15980a905dd 0x29409240178aa2 0xd1425780f7080a))) (q (q (w 0x1abc00b825f0cba 0x1a1c0d083b10c32 0x1f0c35387b71212 0x173c1fe87bf0dc6) (w 0x43e5401789e2 0x7bc00a80168003 0x34c09d813f0402 0x2e433181df0e22)) (q (w 0x1b6c4ba81530f6e 0x1f0c38780db0342 0x5627885cf07fa 0x400a800f0715) (w 0x4e40088013038a 0xff43e186db02a6 0x13c409080610b9e 0x3401080db0342)))))) (w 0x2400180050016 0xe 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h30 h42 h50 h63 h89 h92 h100 h105 h113 h123 h124 h125 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R (R (R u121 (R (R (R Z2945 u89 89) u105 105) u113 113) 121) u123 123) u125 125)
  have u58 := (R u122 Z2946 122)
  have u126 := (R u124 (R u122 (R u121 Z2973 121) 122) 124)
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2185296 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3944,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u50 (R u26 Z884 26) 50),(R u100 Z1855 100),Z2843⟩,⟨⟨Z287,Z4061,Z287,Z287⟩,Z1092,(R u42 Z2122 42),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨Z503,Z1219,(R (R Z2376 u106 106) u126 126),Z3546⟩,⟨(R u71 Z739 71),Z1556,(R (R Z2641 u113 113) u123 123),Z3782⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3965,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z945,(R u101 Z1892 101),Z2879⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4090,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1123,Z2201,Z3333⟩,⟨Z546,(R u57 (R u26 Z1245 26) 57),Z2430,Z3612⟩,⟨Z771,Z1590,(R u100 Z2683 100),Z3832⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3992,(R u65 Z71 65),(R u65 Z71 65)⟩,Z977,(R u101 Z1939 101),(R u57 Z2921 57)⟩,⟨⟨(R u71 Z369 71),(R Z4128 u126 126),(R u71 Z369 71),(R u71 Z369 71)⟩,(R u71 Z1165 71),(R u100 Z2258 100),Z3390⟩,⟨(R Z621 u5 5),(R (R Z1388 u89 89) u92 92),Z2466,Z3668⟩,⟨Z797,(R Z1630 u30 30),Z2753,Z3878⟩⟩,⟨⟨⟨Z179,Z4036,Z179,Z179⟩,(R Z1021 u92 92),(R u100 Z2048 100),(R u57 Z3111 57)⟩,⟨⟨(R u42 (R u26 Z456 26) 42),(R Z4163 u126 126),(R u42 (R u26 Z456 26) 42),(R u42 (R u26 Z456 26) 42)⟩,Z1195,Z2332,Z3472⟩,⟨Z699,(R Z1470 u30 30),(R u50 Z2553 50),Z3746⟩,⟨(R u65 Z840 65),(R u101 (R u65 Z1698 65) 101),Z2773,Z3923⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3949,(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R Z914 u90 90) u114 114),(R u100 Z1865 100),Z2855⟩,⟨⟨Z293,Z4066,Z293,Z293⟩,(R Z1102 u30 30),(R u42 Z2132 42),Z3279⟩,⟨Z519,Z1223,Z2382,Z3566⟩,⟨(R u71 Z746 71),Z1565,(R Z2645 u123 123),Z3789⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3976,(R u1 Z38 1),(R u1 Z38 1)⟩,Z952,(R u37 Z1907 37),Z2883⟩,⟨⟨(R u7 Z337 7),Z4096,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1128,(R (R Z2219 u105 105) u123 123),Z3351⟩,⟨Z570,(R u26 Z1302 26),Z2438,Z3616⟩,⟨Z776,Z1595,(R u124 (R u100 Z2693 100) 124),Z3841⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3998 u63 63),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z991,(R u37 (R u7 Z1971 7) 37),(R u57 Z2925 57)⟩,⟨⟨Z410,Z4140,Z410,Z410⟩,(R u71 Z1172 71),(R u124 Z2268 124),Z3432⟩,⟨Z631,(R (R Z1393 u89 89) u123 123),(R Z2484 u128 128),Z3691⟩,⟨Z801,Z1640,(R u50 Z2758 50),Z3896⟩⟩,⟨⟨⟨Z184,Z4042,Z184,Z184⟩,Z1028,Z2052,Z3160⟩,⟨(R u42 (R u26 Z460 26) 42),Z1200,(R u42 Z2340 42),Z3508⟩,⟨Z704,(R (R Z1496 u89 89) u125 125),(R (R u50 Z2562 50) u58 58),Z3757⟩,⟨(R u26 Z866 26),(R u100 Z1751 100),(R (R Z2801 u114 114) u126 126),Z3929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3955,(R u65 Z21 65),(R u65 Z21 65)⟩,Z919,(R u100 Z1869 100),Z2859⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4072,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1106,(R (R u42 Z2141 42) u58 58),Z3318⟩,⟨Z526,Z1227,(R Z2408 u63 63),Z3572⟩,⟨Z758,Z1581,(R u50 Z2651 50),Z3820⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3982,(R u1 Z43 1),(R u1 Z43 1)⟩,Z964,(R u37 Z1912 37),Z2892⟩,⟨⟨(R u7 Z342 7),(R Z4102 u63 63),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u7 Z1137 7),(R u42 Z2224 42),Z3373⟩,⟨(R Z595 u92 92),(R (R (R u26 Z1313 26) u30 30) u58 58),Z2453,Z3620⟩,⟨Z782,Z1606,(R u37 Z2712 37),Z3866⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4009,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z996,(R u101 (R u71 Z1997 71) 101),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z440,(R Z4146 u63 63),Z440,Z440⟩,Z1182,(R u37 Z2290 37),Z3439⟩,⟨Z652,Z1399,(R u57 (R u50 Z2490 50) 57),Z3710⟩,⟨Z806,(R Z1656 u128 128),(R u50 Z2765 50),Z3905⟩⟩,⟨⟨⟨Z188,(R Z4048 u126 126),Z188,Z188⟩,(R Z1049 u5 5),(R u100 Z2056 100),(R Z3179 u58 58)⟩,⟨(R (R Z490 u90 90) u106 106),Z1205,Z2345,Z3519⟩,⟨(R u7 Z713 7),Z1528,(R (R u50 Z2567 50) u58 58),Z3761⟩,⟨(R u26 Z875 26),(R Z1788 u36 36),Z2807,(R Z3935 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3960,(R u65 Z26 65),(R u65 Z26 65)⟩,Z932,(R u37 Z1883 37),Z2865⟩,⟨⟨(R u71 Z327 71),(R Z4078 u63 63),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1112,Z2191,Z3324⟩,⟨Z538,Z1233,Z2418,Z3579⟩,⟨Z765,Z1585,(R u100 Z2679 100),Z3827⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3986,(R u65 Z65 65),(R u65 Z65 65)⟩,Z970,(R u101 Z1933 101),(R Z2910 u128 128)⟩,⟨⟨(R u71 Z363 71),Z4119,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u7 Z1148 7),(R u100 Z2254 100),Z3384⟩,⟨Z599,Z1362,Z2460,Z3661⟩,⟨Z790,Z1624,(R u101 Z2729 101),Z3874⟩⟩,⟨⟨⟨Z155,(R Z4015 u126 126),Z155,Z155⟩,Z1003,Z2025,(R (R Z3024 u60 60) u63 63)⟩,⟨⟨(R u42 (R u26 Z450 26) 42),(R Z4152 u63 63),(R u42 (R u26 Z450 26) 42),(R u42 (R u26 Z450 26) 42)⟩,Z1189,(R u101 Z2317 101),Z3456⟩,⟨Z680,(R u26 Z1408 26),(R u57 Z2503 57),Z3716⟩,⟨(R u1 Z817 1),(R u37 (R u1 Z1672 1) 37),Z2769,Z3909⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4055,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1058,(R u57 (R u42 Z2074 42) 57),(R (R Z3184 u30 30) u58 58)⟩,⟨Z496,Z1212,Z2349,Z3530⟩,⟨(R u7 Z723 7),(R (R Z1551 u90 90) u126 126),Z2616,Z3775⟩,⟨(R u50 (R u26 Z879 26) 50),(R u100 Z1850 100),Z2834,Z3939⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3945,(R u1 Z6 1),(R u1 Z6 1)⟩,Z891,(R u100 Z1860 100),Z2847⟩,⟨⟨Z288,(R Z4063 u126 126),Z288,Z288⟩,(R Z1097 u30 30),(R u42 Z2124 42),(R (R Z3261 u125 125) u128 128)⟩,⟨Z509,Z1220,(R (R Z2378 u106 106) u126 126),Z3550⟩,⟨(R u71 Z740 71),Z1558,(R (R Z2642 u113 113) u123 123),Z3783⟩⟩,⟨⟨⟨Z35,Z3972,Z35,Z35⟩,Z947,(R u101 Z1901 101),Z2880⟩,⟨⟨Z334,Z4093,Z334,Z334⟩,Z1125,Z2203,Z3335⟩,⟨Z551,(R u57 Z1248 57),Z2432,Z3613⟩,⟨Z772,Z1591,(R u124 (R u100 Z2690 100) 124),Z3833⟩⟩,⟨⟨⟨Z87,Z3994,Z87,Z87⟩,Z979,(R u101 Z1940 101),(R u57 Z2922 57)⟩,⟨⟨(R u71 Z370 71),(R Z4129 u126 126),(R u71 Z370 71),(R u71 Z370 71)⟩,(R u71 Z1167 71),(R u124 Z2259 124),Z3401⟩,⟨(R Z623 u5 5),(R (R (R Z1389 u89 89) u92 92) u123 123),Z2468,Z3670⟩,⟨Z798,Z1631,(R u50 Z2754 50),Z3879⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4037,(R u100 Z180 100),(R u100 Z180 100)⟩,(R Z1022 u92 92),(R u100 Z2049 100),(R u57 Z3112 57)⟩,⟨⟨(R u26 Z457 26),(R Z4164 u63 63),(R u26 Z457 26),(R u26 Z457 26)⟩,Z1196,(R u42 Z2335 42),Z3477⟩,⟨Z700,Z1487,(R u50 Z2554 50),Z3752⟩,⟨(R u65 Z849 65),Z1712,Z2783,Z3924⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3950,(R u1 Z17 1),(R u1 Z17 1)⟩,(R (R Z915 u90 90) u114 114),(R u100 Z1866 100),Z2856⟩,⟨⟨(R u7 Z305 7),Z4068,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1103,(R u42 Z2135 42),Z3280⟩,⟨Z522,Z1224,Z2383,Z3568⟩,⟨(R u71 Z748 71),(R Z1577 u63 63),(R (R Z2646 u113 113) u123 123),Z3791⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3978 u126 126),(R u1 Z39 1),(R u1 Z39 1)⟩,Z954,(R u37 Z1909 37),Z2884⟩,⟨⟨(R u7 Z339 7),(R Z4099 u126 126),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1129,(R (R Z2220 u105 105) u123 123),Z3352⟩,⟨Z572,(R (R (R u26 Z1310 26) u30 30) u58 58),Z2439,Z3617⟩,⟨Z777,Z1597,Z2700,Z3853⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4000,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z992,(R u37 (R u7 Z1973 7) 37),(R u57 Z2926 57)⟩,⟨⟨(R u65 Z415 65),Z4142,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u71 Z1174 71),(R u124 (R u100 Z2269 100) 124),Z3433⟩,⟨Z635,(R u26 Z1395 26),(R Z2485 u128 128),Z3694⟩,⟨Z802,(R Z1653 u92 92),(R u50 Z2760 50),Z3899⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4043,(R u100 Z185 100),(R u100 Z185 100)⟩,Z1030,Z2053,Z3161⟩,⟨Z467,Z1201,(R u42 Z2341 42),Z3509⟩,⟨Z705,(R Z1497 u125 125),(R (R u50 Z2563 50) u58 58),Z3758⟩,⟨(R u50 Z868 50),(R (R Z1763 u106 106) u114 114),(R (R Z2804 u114 114) u126 126),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3956,(R u65 Z22 65),(R u65 Z22 65)⟩,Z921,(R u100 Z1870 100),Z2861⟩,⟨⟨(R u71 Z319 71),Z4074,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1107,(R (R u42 Z2142 42) u58 58),Z3319⟩,⟨Z529,Z1228,Z2411,Z3574⟩,⟨Z759,Z1582,Z2654,Z3823⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3983,(R u1 Z45 1),(R u1 Z45 1)⟩,Z966,(R u37 Z1913 37),(R Z2906 u128 128)⟩,⟨⟨(R u7 Z343 7),Z4116,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u7 Z1139 7),(R u42 Z2227 42),Z3375⟩,⟨(R Z596 u92 92),(R (R (R u26 Z1314 26) u30 30) u58 58),Z2456,Z3644⟩,⟨Z785,Z1614,(R u37 Z2714 37),Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4010,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z999,(R u101 (R u71 Z1999 71) 101),(R u57 Z3013 57)⟩,⟨⟨Z441,Z4148,Z441,Z441⟩,Z1184,(R u37 Z2291 37),Z3443⟩,⟨(R Z675 u30 30),Z1402,(R u57 (R u50 Z2493 50) 57),Z3712⟩,⟨Z808,(R (R Z1657 u92 92) u128 128),(R u50 Z2766 50),Z3906⟩⟩,⟨⟨⟨Z264,(R Z4049 u63 63),Z264,Z264⟩,Z1051,Z2061,(R (R Z3180 u30 30) u58 58)⟩,⟨(R (R Z491 u90 90) u106 106),Z1208,(R u42 Z2346 42),Z3524⟩,⟨(R u7 Z719 7),Z1529,Z2594,Z3762⟩,⟨Z876,(R u100 Z1799 100),Z2813,(R Z3936 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3961,(R u65 Z31 65),(R u65 Z31 65)⟩,Z935,(R u37 (R Z1888 u5 5) 37),Z2869⟩,⟨⟨(R u71 Z328 71),Z4087,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1115,Z2193,Z3325⟩,⟨Z540,(R u57 (R u26 Z1239 26) 57),Z2420,Z3589⟩,⟨Z768,Z1586,Z2680,Z3828⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3988,(R u65 Z67 65),(R u65 Z67 65)⟩,Z971,(R u101 Z1934 101),(R Z2911 u128 128)⟩,⟨⟨(R u71 Z365 71),Z4122,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u7 Z1149 7),(R u124 Z2255 124),Z3385⟩,⟨Z602,Z1363,Z2461,Z3663⟩,⟨Z794,(R Z1627 u30 30),(R u101 Z2736 101),Z3875⟩⟩,⟨⟨⟨Z158,(R Z4016 u63 63),Z158,Z158⟩,(R Z1018 u92 92),Z2031,(R u124 (R u122 Z3092 122) 124)⟩,⟨⟨(R u26 Z452 26),Z4158,(R u26 Z452 26),(R u26 Z452 26)⟩,Z1191,(R (R Z2325 u105 105) u125 125),Z3458⟩,⟨Z682,Z1411,(R u50 Z2544 50),Z3718⟩,⟨(R u1 Z823 1),(R u37 (R u1 Z1677 1) 37),(R u50 Z2770 50),Z3910⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4057,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1064,(R u57 Z2076 57),Z3257⟩,⟨Z497,Z1213,Z2353,Z3531⟩,⟨(R u7 Z725 7),Z1553,Z2618,Z3776⟩,⟨(R u50 Z880 50),(R u100 Z1852 100),Z2837,Z3940⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3946,(R u1 Z7 1),(R u1 Z7 1)⟩,Z902,(R u100 Z1862 100),Z2850⟩,⟨⟨Z289,(R Z4064 u63 63),Z289,Z289⟩,(R Z1098 u30 30),(R u42 Z2126 42),(R (R Z3263 u123 123) u125 125)⟩,⟨Z512,Z1221,(R (R Z2380 u106 106) u126 126),Z3563⟩,⟨(R u71 Z742 71),Z1559,(R Z2643 u113 113),Z3784⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3973,(R u1 Z36 1),(R u1 Z36 1)⟩,Z948,(R u101 (R Z1904 u69 69) 101),Z2881⟩,⟨⟨(R u7 Z335 7),Z4094,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1126,Z2205,Z3337⟩,⟨Z568,(R u57 Z1253 57),Z2434,Z3614⟩,⟨Z774,Z1592,(R u124 Z2691 124),Z3837⟩⟩,⟨⟨⟨Z88,Z3995,Z88,Z88⟩,Z980,Z1957,(R u57 Z2923 57)⟩,⟨⟨Z386,(R Z4130 u63 63),Z386,Z386⟩,(R u71 Z1169 71),(R u124 (R u100 Z2266 100) 124),Z3424⟩,⟨(R Z625 u5 5),(R (R (R Z1390 u89 89) u92 92) u123 123),Z2479,Z3689⟩,⟨Z799,(R Z1632 u30 30),Z2755,Z3881⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4039,(R u100 Z182 100),(R u100 Z182 100)⟩,Z1023,(R u100 Z2050 100),(R u57 Z3123 57)⟩,⟨⟨(R u42 Z458 42),(R (R Z4167 u63 63) u126 126),(R u42 Z458 42),(R u42 Z458 42)⟩,Z1197,(R u42 Z2336 42),Z3500⟩,⟨Z701,(R Z1494 u89 89),(R u50 Z2557 50),Z3754⟩,⟨(R (R Z859 u89 89) u113 113),(R u50 (R u42 Z1729 42) 50),Z2795,Z3925⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3952,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R Z916 u90 90) u114 114),(R u100 Z1867 100),Z2857⟩,⟨⟨(R u7 Z314 7),Z4069,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1104,(R (R u42 Z2138 42) u58 58),Z3284⟩,⟨Z523,Z1225,Z2389,Z3569⟩,⟨(R u71 Z749 71),(R Z1579 u63 63),Z2647,Z3792⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3979 u63 63),(R u1 Z41 1),(R u1 Z41 1)⟩,Z958,(R u37 Z1910 37),Z2885⟩,⟨⟨(R u7 Z340 7),(R Z4100 u126 126),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u7 Z1132 7),(R (R Z2222 u105 105) u123 123),Z3353⟩,⟨(R Z593 u92 92),(R (R (R u26 Z1311 26) u30 30) u58 58),Z2450,Z3618⟩,⟨Z778,Z1598,(R u37 Z2703 37),Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4001,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z993,(R u37 (R u7 Z1974 7) 37),(R u57 Z2927 57)⟩,⟨⟨(R u65 Z424 65),Z4143,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u71 Z1175 71),Z2276,Z3434⟩,⟨Z637,(R u26 Z1396 26),(R Z2486 u128 128),Z3707⟩,⟨Z803,(R (R Z1654 u92 92) u128 128),Z2762,Z3900⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4045,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1032,(R u100 Z2054 100),Z3166⟩,⟨Z477,Z1202,(R u42 Z2342 42),Z3512⟩,⟨(R u7 Z707 7),(R (R Z1498 u89 89) u125 125),(R (R u50 Z2565 50) u58 58),Z3759⟩,⟨(R u26 Z869 26),Z1765,(R (R Z2805 u114 114) u126 126),Z3931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3958 u126 126),(R u65 Z23 65),(R u65 Z23 65)⟩,Z922,(R u37 Z1874 37),Z2862⟩,⟨⟨(R u71 Z320 71),Z4075,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1108,(R (R u42 Z2143 42) u58 58),Z3321⟩,⟨Z531,Z1229,Z2414,Z3575⟩,⟨Z761,Z1583,(R u50 Z2660 50),Z3824⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3984,(R u65 Z63 65),(R u65 Z63 65)⟩,Z968,(R u37 Z1915 37),(R Z2907 u128 128)⟩,⟨⟨(R u7 Z344 7),Z4117,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u7 Z1143 7),Z2230,Z3380⟩,⟨(R Z597 u92 92),Z1341,Z2457,Z3645⟩,⟨Z787,Z1616,(R u37 Z2716 37),Z3870⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4012,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1000,(R u101 (R u71 Z2000 71) 101),(R u57 Z3014 57)⟩,⟨⟨(R u26 Z446 26),Z4149,(R u26 Z446 26),(R u26 Z446 26)⟩,Z1186,(R u101 Z2304 101),Z3446⟩,⟨(R Z678 u30 30),(R u26 Z1405 26),(R u57 (R u50 Z2497 50) 57),Z3713⟩,⟨Z811,(R (R Z1658 u92 92) u128 128),Z2767,Z3907⟩⟩,⟨⟨⟨Z266,Z4050,Z266,Z266⟩,Z1053,(R u57 (R u42 Z2067 42) 57),(R (R Z3181 u30 30) u58 58)⟩,⟨(R (R Z492 u90 90) u106 106),Z1209,(R u42 Z2347 42),Z3527⟩,⟨(R u7 Z720 7),Z1534,Z2613,Z3763⟩,⟨(R u50 Z877 50),Z1817,(R Z2830 u63 63),(R Z3937 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3963,(R u65 Z32 65),(R u65 Z32 65)⟩,Z940,(R u101 Z1890 101),Z2873⟩,⟨⟨(R u71 Z330 71),Z4088,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1120,Z2194,Z3327⟩,⟨Z541,(R u57 (R u26 Z1242 26) 57),Z2424,Z3610⟩,⟨Z769,Z1588,(R u124 (R u100 Z2681 100) 124),Z3829⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3989,(R u65 Z69 65),(R u65 Z69 65)⟩,Z973,(R u101 Z1936 101),(R u57 Z2919 57)⟩,⟨⟨(R u71 Z366 71),Z4124,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u71 Z1161 71),Z2256,Z3386⟩,⟨Z605,Z1364,Z2462,Z3665⟩,⟨Z795,(R Z1628 u30 30),(R u101 Z2742 101),Z3876⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4034,(R Z163 u36 36),(R Z163 u36 36)⟩,Z1019,(R Z2033 u36 36),(R (R u124 (R (R Z3103 u92 92) u123 123) 124) u128 128)⟩,⟨⟨(R u42 Z453 42),(R Z4160 u126 126),(R u42 Z453 42),(R u42 Z453 42)⟩,Z1193,Z2329,Z3469⟩,⟨Z684,Z1447,(R u50 Z2547 50),Z3722⟩,⟨(R u1 Z830 1),(R u37 (R u1 Z1678 1) 37),(R u50 Z2771 50),Z3913⟩⟩,⟨⟨⟨Z284,Z4058,Z284,Z284⟩,(R Z1072 u69 69),(R u57 Z2080 57),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨Z499,Z1215,Z2359,Z3534⟩,⟨(R u71 Z733 71),Z1554,Z2620,Z3778⟩,⟨(R u26 Z881 26),(R u100 Z1853 100),Z2839,Z3941⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3947,(R u1 Z10 1),(R u1 Z10 1)⟩,(R (R Z912 u90 90) u114 114),(R u100 Z1863 100),Z2853⟩,⟨⟨Z290,Z4065,Z290,Z290⟩,(R Z1100 u30 30),(R u42 Z2128 42),Z3278⟩,⟨Z515,Z1222,(R (R Z2381 u106 106) u126 126),Z3564⟩,⟨(R u71 Z745 71),Z1564,(R (R Z2644 u113 113) u123 123),Z3786⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3975,(R u1 Z37 1),(R u1 Z37 1)⟩,Z950,Z1905,Z2882⟩,⟨⟨(R u7 Z336 7),Z4095,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1127,(R (R Z2217 u105 105) u123 123),Z3339⟩,⟨Z569,(R u26 Z1291 26),Z2435,Z3615⟩,⟨Z775,Z1594,(R u100 Z2692 100),Z3839⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3997 u126 126),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z986,(R u37 (R u7 Z1962 7) 37),(R u57 Z2924 57)⟩,⟨⟨(R u1 Z389 1),(R Z4131 u63 63),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u71 Z1171 71),(R u100 Z2267 100),Z3425⟩,⟨Z628,(R (R (R Z1391 u89 89) u92 92) u123 123),(R Z2482 u128 128),Z3690⟩,⟨Z800,Z1634,Z2757,Z3895⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4040,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1025,Z2051,(R Z3129 u63 63)⟩,⟨(R u42 (R u26 Z459 26) 42),Z1199,Z2339,Z3501⟩,⟨Z702,(R (R Z1495 u89 89) u125 125),(R u50 Z2560 50),Z3756⟩,⟨Z864,(R u50 (R u42 Z1732 42) 50),(R (R Z2800 u114 114) u126 126),Z3926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3953,(R u65 Z19 65),(R u65 Z19 65)⟩,Z917,(R u100 Z1868 100),Z2858⟩,⟨⟨(R u7 Z316 7),Z4071,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1105,(R (R u42 Z2140 42) u58 58),Z3317⟩,⟨Z525,Z1226,(R Z2406 u63 63),Z3570⟩,⟨(R u71 Z751 71),Z1580,(R u50 Z2648 50),Z3801⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3980,(R u1 Z42 1),(R u1 Z42 1)⟩,Z961,(R u37 Z1911 37),Z2888⟩,⟨⟨(R u7 Z341 7),(R Z4101 u63 63),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u7 Z1135 7),Z2223,Z3372⟩,⟨Z594,(R (R u26 Z1312 26) u58 58),Z2451,Z3619⟩,⟨Z780,Z1604,(R u37 Z2710 37),Z3861⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4002,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z994,(R u101 (R u71 Z1988 71) 101),(R u57 Z2928 57)⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R Z4145 u126 126),(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1177,(R u37 Z2278 37),Z3437⟩,⟨(R Z647 u69 69),(R u26 Z1397 26),(R Z2487 u128 128),Z3708⟩,⟨Z804,(R (R Z1655 u92 92) u128 128),(R u50 Z2764 50),Z3902⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4046,(R u100 Z187 100),(R u100 Z187 100)⟩,(R Z1044 u5 5),(R u100 Z2055 100),Z3172⟩,⟨(R (R Z489 u90 90) u106 106),Z1203,Z2343,Z3515⟩,⟨(R u7 Z710 7),(R (R Z1499 u89 89) u125 125),(R (R u50 Z2566 50) u58 58),Z3760⟩,⟨(R u50 (R u26 Z873 26) 50),(R Z1787 u36 36),Z2806,Z3932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3959 u63 63),(R u65 Z25 65),(R u65 Z25 65)⟩,Z926,(R u37 Z1876 37),Z2863⟩,⟨⟨(R u71 Z321 71),(R Z4077 u126 126),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1109,Z2170,Z3322⟩,⟨Z535,Z1231,Z2415,Z3578⟩,⟨Z764,Z1584,(R u124 Z2678 124),Z3826⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3985,(R u65 Z64 65),(R u65 Z64 65)⟩,Z969,(R u101 Z1932 101),(R Z2909 u128 128)⟩,⟨⟨(R u71 Z362 71),Z4118,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u7 Z1146 7),(R u42 Z2236 42),Z3382⟩,⟨(R Z598 u92 92),Z1358,Z2458,Z3651⟩,⟨Z788,Z1623,Z2722,Z3873⟩⟩,⟨⟨⟨Z141,Z4013,Z141,Z141⟩,Z1002,Z2011,(R u57 Z3015 57)⟩,⟨⟨(R u42 Z447 42),(R Z4151 u126 126),(R u42 Z447 42),(R u42 Z447 42)⟩,Z1187,(R u101 Z2311 101),Z3449⟩,⟨Z679,(R u26 Z1406 26),(R u57 Z2499 57),Z3715⟩,⟨(R u1 Z814 1),(R u37 (R u1 Z1666 1) 37),Z2768,Z3908⟩⟩,⟨⟨⟨Z267,Z4054,Z267,Z267⟩,Z1054,(R u57 (R u42 Z2070 42) 57),(R (R Z3183 u30 30) u58 58)⟩,⟨Z493,Z1210,(R u42 Z2348 42),Z3528⟩,⟨(R u7 Z722 7),Z1540,Z2615,Z3764⟩,⟨(R u26 Z878 26),(R u100 Z1849 100),(R Z2832 u63 63),(R Z3938 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3964,(R u65 Z33 65),(R u65 Z33 65)⟩,Z943,(R u101 Z1891 101),Z2875⟩,⟨⟨(R u71 Z331 71),Z4089,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1121,Z2196,Z3328⟩,⟨Z545,(R u57 (R u26 Z1244 26) 57),Z2427,Z3611⟩,⟨Z770,Z1589,(R u124 Z2682 124),Z3830⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3991,(R u65 Z70 65),(R u65 Z70 65)⟩,Z974,(R u101 Z1937 101),(R u57 Z2920 57)⟩,⟨⟨(R u71 Z368 71),Z4125,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z1163 71),(R u124 (R u100 Z2257 100) 124),Z3388⟩,⟨Z609,Z1365,Z2463,Z3666⟩,⟨Z796,(R Z1629 u30 30),(R (R Z2748 u113 113) u125 125),Z3877⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4035,(R Z164 u36 36),(R Z164 u36 36)⟩,(R Z1020 u92 92),(R Z2034 u36 36),(R u57 Z3110 57)⟩,⟨⟨(R u26 Z454 26),(R Z4161 u63 63),(R u26 Z454 26),(R u26 Z454 26)⟩,Z1194,(R u42 Z2330 42),Z3471⟩,⟨Z697,(R Z1469 u30 30),(R u50 Z2551 50),Z3724⟩,⟨Z833,(R u101 (R u65 Z1692 65) 101),(R u50 Z2772 50),Z3919⟩⟩,⟨⟨⟨Z285,Z4060,Z285,Z285⟩,Z1076,(R u42 Z2118 42),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨Z500,Z1217,Z2370,Z3545⟩,⟨(R u71 Z736 71),Z1555,Z2626,Z3780⟩,⟨(R u50 (R u26 Z882 26) 50),(R u100 Z1854 100),Z2841,Z3943⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
