import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2374563 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3457353) (lf 155653) (lf 155653)) (node (lf 8412490009117514285188) (lf 1753167) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1679437) (lf 9224444023324234498218)) (node (node (lf 647185) (lf 3408255) (lf 647185) (lf 647185)) (lf 4228259887) (lf 121510330785941) (lf 141303419363505)) (node (node (lf 100615985504407) (lf 105563585773596) (lf 100615985504407) (lf 100615985504407)) (lf 104465886920854) (lf 121510733455517) (lf 17249050861)) (node (node (lf 14966579355) (lf 138550679928886) (lf 14966579355) (lf 14966579355)) (lf 141300197744817) (lf 1044961022799544484) (lf 3326223))) (node (node (node (lf 1409392645) (lf 3539285) (lf 1409392645) (lf 1409392645)) (node (lf 100617059360931) (lf 14363033684) (lf 100617059360931) (lf 100617059360931)) (lf 8707854109071898083468) (lf 132507057823949)) (node (node (lf 5435957261) (lf 12483354682) (lf 5435957261) (lf 5435957261)) (lf 62126769446959) (lf 14430150809) (lf 974947)) (node (node (lf 10330320810210796666888) (lf 100066832859176) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1532061) (lf 69825498701855) (lf 140204578824383)) (node (node (lf 53330676293657) (lf 139650460008506) (lf 53330676293657) (lf 53330676293657)) (lf 55531042021381) (lf 1044962122311188646) (lf 3326235))) (node (node (node (lf 73735) (lf 3457381) (lf 73735) (lf 73735)) (node (lf 128104984289447) (lf 126458870415456) (lf 128104984289447) (lf 128104984289447)) (lf 62127843385361) (lf 69826438324327)) (node (node (lf 10134659219) (lf 16107044871) (lf 10134659219) (lf 10134659219)) (lf 132503030800529) (lf 1117015867253227720) (lf 137454121795762)) (node (node (lf 50031738724379) (lf 139649252048936) (lf 50031738724379) (lf 50031738724379)) (lf 35738356211759) (lf 1585320401323032608) (lf 141303956250849)) (node (node (lf 2617548835) (lf 13423370312) (lf 2617548835) (lf 2617548835)) (lf 8486466157489704943750) (lf 128108608659657) (lf 3522857))) (node (node (node (lf 92919001325701) (lf 3506545) (lf 92919001325701) (lf 92919001325701)) (node (lf 129204361732267) (lf 139654083887216) (lf 129204361732267) (lf 129204361732267)) (lf 14698586323) (lf 62129856946225)) (node (node (lf 10537312403) (lf 109961363914776) (lf 10537312403) (lf 10537312403)) (lf 1466517) (lf 53332555817045) (lf 8255266875)) (node (node (lf 14832345243) (lf 16912842876) (lf 14832345243) (lf 14832345243)) (lf 140200551866527) (lf 15772442787) (lf 3416479)) (node (node (lf 95119098552483) (lf 16913031292) (lf 95119098552483) (lf 95119098552483)) (lf 13490495625) (lf 132506789159081) (lf 3522875)))) (node (node (node (node (lf 1335429) (lf 3244363) (lf 1335429) (lf 1335429)) (node (lf 56628540153895) (lf 15301640271) (lf 56628540153895) (lf 56628540153895)) (lf 5436448781) (lf 68726792478821)) (node (node (lf 1187975) (lf 3539327) (lf 1187975) (lf 1187975)) (lf 7449468967) (lf 14295802005) (lf 9445818464107210014928)) (node (node (lf 118209782210711) (lf 10469629980) (lf 118209782210711) (lf 118209782210711)) (lf 31339772715033) (lf 139103322218701) (lf 69826975227967)) (node (node (lf 1318945) (lf 13087752250) (lf 1318945) (lf 1318945)) (lf 680003) (lf 108203214782563847118798918) (lf 3211543))) (node (node (node (lf 4630683653) (lf 3293535) (lf 4630683653) (lf 4630683653)) (node (lf 8486285992611741450374) (lf 131955623329876) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 778319) (lf 132507057627309)) (node (node (lf 5436219409) (lf 13422878792) (lf 5436219409) (lf 5436219409)) (lf 11216124826914795094032) (lf 16711868617) (lf 1007699)) (node (node (lf 10330428900450345582600) (lf 13087604776) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 1581213) (lf 123710025195735) (lf 1153061708313116862)) (node (node (lf 123705863954589) (lf 12885549120) (lf 123705863954589) (lf 123705863954589)) (lf 125908377247941) (lf 62129454243941) (lf 3178785))) (node (node (node (lf 1122439) (lf 3408231) (lf 1122439) (lf 1122439)) (node (lf 792726454291169416) (lf 139653010145376) (lf 792726454291169416) (lf 792726454291169416)) (lf 114912724066449) (lf 140203907735787)) (node (node (lf 7748434236364146507923) (lf 16912449543) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3959873587) (lf 6376104027) (lf 8523800679)) (node (node (lf 87421711769747) (lf 1409091) (lf 87421711769747) (lf 87421711769747)) (lf 69823350956063) (lf 9445746397716005126304) (lf 9482770506747171569856)) (node (node (lf 11208532131) (lf 14228676692) (lf 11208532131) (lf 11208532131)) (lf 57729259986953) (lf 132506789404841) (lf 3178801))) (node (node (node (lf 110512261243017) (lf 3449251) (lf 110512261243017) (lf 110512261243017)) (lf 1053944579064430763) (lf 8043744303020015894674) (lf 62129454063665)) (node (node (lf 10268876933) (lf 14362542104) (lf 10268876933) (lf 10268876933)) (lf 34638307680295) (lf 53332555767885) (lf 17114816731)) (node (node (lf 14832345229) (lf 12214362166) (lf 14832345229) (lf 14832345229)) (lf 9371810785588751483038) (lf 107598678076773038304280644) (lf 3178761)) (node (node (lf 125905692565667) (lf 13893173320) (lf 125905692565667) (lf 125905692565667)) (lf 876623) (lf 9150666052579047833768) (lf 3440961)))) (node (node (node (node (lf 1335443) (lf 3178833) (lf 1335443) (lf 1335443)) (node (lf 56628540203047) (lf 16107044943) (lf 56628540203047) (lf 56628540203047)) (lf 7315496973) (lf 68726792429645)) (node (node (lf 1302663) (lf 10470088732) (lf 1302663) (lf 1302663)) (lf 16040468655) (lf 14430134423) (lf 9445818464106941382832)) (node (node (lf 1253401) (lf 123155772080156) (lf 1253401) (lf 1253401)) (lf 11585104751532957909034) (lf 139103053717661) (lf 14093884496544902529086)) (node (node (lf 53328528793625) (lf 116560715481146) (lf 53328528793625) (lf 53328528793625)) (lf 1859779) (lf 108203214782563297027211302) (lf 3408153))) (node (node (node (lf 13221568645) (lf 3408225) (lf 13221568645) (lf 13221568645)) (node (lf 89464347826477860678582308) (lf 15034138720) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 1827023) (lf 9298240007368016167084)) (node (node (lf 14026940553) (lf 14228185172) (lf 14026940553) (lf 14026940553)) (lf 132503030849705) (lf 15101239449) (lf 679987)) (node (node (lf 88520954929289) (lf 116559507521576) (lf 88520954929289) (lf 88520954929289)) (lf 2072733) (lf 140202699612375) (lf 141304359002337)) (node (node (lf 106113677861009) (lf 123158187999296) (lf 106113677861009) (lf 106113677861009)) (lf 8412634141899923931268) (lf 62129454243881) (lf 3211559))) (node (node (node (lf 1122313) (lf 3309933) (lf 1122313) (lf 1122313)) (node (lf 1044931881915957384) (lf 138553766936676) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 132505178546321) (lf 140203773485287)) (node (node (lf 46731190509587) (lf 85772107743256) (lf 46731190509587) (lf 46731190509587)) (lf 1499315) (lf 16846135515) (lf 17181909224)) (node (node (lf 1286173) (lf 1695916) (lf 1286173) (lf 1286173)) (lf 69823216705567) (lf 6778806307) (lf 3187075)) (node (node (lf 15235080355) (lf 15033983072) (lf 15235080355) (lf 15235080355)) (lf 57729796874249) (lf 136905372803301) (lf 3424567))) (node (node (node (lf 1155085) (lf 3391869) (lf 1155085) (lf 1155085)) (lf 11879686285) (lf 12544308438262509879364) (lf 13577312605488242360368)) (node (node (lf 14295408773) (lf 131951596797976) (lf 14295408773) (lf 14295408773)) (lf 93696104730989123407855638) (lf 53332555702301) (lf 2072701)) (node (node (lf 2080595991) (lf 13893025846) (lf 2080595991) (lf 2080595991)) (lf 35737953509409) (lf 107598678076771388835266596) (lf 3195149)) (node (node (lf 125905692598437) (lf 125357748158536) (lf 125905692598437) (lf 125905692598437)) (lf 1794253) (lf 7315742763) (lf 3547567)))) (node (node (node (node (lf 1089541) (lf 3391829) (lf 1089541) (lf 1089541)) (node (lf 100616656707747) (lf 16912449615) (lf 100616656707747) (lf 100616656707747)) (lf 14832738501) (lf 132507057873069)) (node (node (lf 1695919) (lf 1409159) (lf 1695919) (lf 1695919)) (lf 16040452263) (lf 999917328870719638) (lf 958563)) (node (node (lf 18143619751945) (lf 16644276252) (lf 18143619751945) (lf 18143619751945)) (lf 16845889723) (lf 9298154428528259072156) (lf 141304358985967)) (node (node (lf 35736342732817) (lf 126456320278586) (lf 35736342732817) (lf 35736342732817)) (lf 55531042054213) (lf 128108608413863) (lf 3522841))) (node (node (node (lf 11074183301) (lf 3514795) (lf 11074183301) (lf 11074183301)) (node (lf 97318121824421) (lf 2031830) (lf 97318121824421) (lf 97318121824421)) (lf 62127843418185) (lf 69826572574827)) (node (node (lf 1812111379) (lf 15033491552) (lf 1812111379) (lf 1812111379)) (lf 132504104607917) (lf 16711950537) (lf 2056371)) (node (node (lf 720660063086346376) (lf 126455112319016) (lf 720660063086346376) (lf 720660063086346376)) (lf 35738356244535) (lf 1843297) (lf 141304358904033)) (node (node (lf 8265006124671624773776) (lf 16644571200) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 12027736546106338197510) (lf 57731139051561) (lf 3408169))) (node (node (node (lf 40133852274697) (lf 3408241) (lf 40133852274697) (lf 40133852274697)) (node (lf 58827026554915) (lf 138553901154406) (lf 58827026554915) (lf 58827026554915)) (lf 1728595) (lf 9372022478413690945710)) (node (node (lf 46731190509573) (lf 102264782405656) (lf 46731190509573) (lf 46731190509573)) (lf 12550856883) (lf 14967070875) (lf 8389615707)) (node (node (lf 10478164982626875818004) (lf 15302230116) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 105015911309487) (lf 15772459235) (lf 3285391)) (node (node (lf 55528088969251) (lf 16107724912) (lf 55528088969251) (lf 55528088969251)) (lf 12101532530700077023240) (lf 136904835899561) (lf 3211577))) (node (node (node (lf 112709673787525) (lf 3506557) (lf 112709673787525) (lf 112709673787525)) (lf 15906218125) (lf 102762974726246480931749908) (lf 132507192107185)) (node (node (lf 30238650343447) (lf 92369446043676) (lf 30238650343447) (lf 30238650343447)) (lf 855784546461073558) (lf 68725718491165) (lf 1711436586065690716)) (node (node (lf 10805829783) (lf 125356540198966) (lf 10805829783) (lf 10805829783)) (lf 1441187619047604256) (lf 130307766132901) (lf 3211535)) (node (node (lf 11611185285) (lf 138551887888456) (lf 11611185285) (lf 11611185285)) (lf 1794243) (lf 16040943843) (lf 3342663))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3539273) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1368103) (lf 1753295) (lf 1368103) (lf 1368103)) (lf 5436448837) (lf 1941613)) (node (node (lf 647199) (lf 3441023) (lf 647199) (lf 647199)) (lf 7449485359) (lf 117112149942421) (lf 141303419347177)) (node (node (lf 118209782161559) (lf 10469531676) (lf 118209782161559) (lf 118209782161559)) (lf 855784546461073558) (lf 123709890928845) (lf 17249050845)) (node (node (lf 12819095703) (lf 139650191573046) (lf 12819095703) (lf 12819095703)) (lf 1153027620231053472) (lf 1062975421309026468) (lf 3490065))) (node (node (node (lf 2483134469) (lf 3211615) (lf 2483134469) (lf 2483134469)) (node (lf 127005875298467) (lf 123159530176596) (lf 127005875298467) (lf 127005875298467)) (lf 1695823) (lf 132507057823917)) (node (node (lf 2214731785) (lf 12886007872) (lf 2214731785) (lf 2214731785)) (lf 35737416572945) (lf 15101255881) (lf 974931)) (node (node (lf 10330428900450345598996) (lf 102265856147496) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 2072763) (lf 69825364451359) (lf 1153061709118554334)) (node (node (lf 53330676293649) (lf 12885450816) (lf 53330676293649) (lf 53330676293649)) (lf 97926681079912863791333380) (lf 1071984270166769830) (lf 3391773))) (node (node (node (lf 188423) (lf 3506533) (lf 188423) (lf 188423)) (node (lf 128104447402121) (lf 131956428636256) (lf 128104447402121) (lf 128104447402121)) (lf 62128917192721) (lf 69826438324271)) (node (node (lf 14161191059) (lf 16107233392) (lf 14161191059) (lf 14161191059)) (lf 7084346957107568115856) (lf 1008923978503880856) (lf 8389566565)) (node (node (lf 10404368998033204142098) (lf 12215222326) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 35738356211743) (lf 15101321437) (lf 141303956250817)) (node (node (lf 2885984291) (lf 1695811) (lf 2885984291) (lf 2885984291)) (lf 1646665) (lf 128108608659625) (lf 3195179))) (node (node (node (lf 110512261111941) (lf 3539313) (lf 110512261111941) (lf 110512261111941)) (node (lf 129204227498147) (lf 16913465468) (lf 129204227498147) (lf 129204227498147)) (lf 14295916691) (lf 62129856913457)) (node (node (lf 14295408787) (lf 10201194520) (lf 14295408787) (lf 14295408787)) (lf 1351829) (lf 68725987057755) (lf 17114833147)) (node (node (lf 10805813397) (lf 17047060606) (lf 10805813397) (lf 10805813397)) (lf 140200551833775) (lf 8634112179769926238370) (lf 3482023)) (node (node (lf 11342749859) (lf 17046683715) (lf 11342749859) (lf 11342749859)) (lf 8560226109437932765320) (lf 136904835670185) (lf 3350935)))) (node (node (node (node (lf 1597573) (lf 3260747) (lf 1597573) (lf 1597573)) (node (lf 30239724199971) (lf 15302516836) (lf 30239724199971) (lf 30239724199971)) (lf 7315497029) (lf 68727060930661)) (node (node (lf 1302673) (lf 10200743943) (lf 1302673) (lf 1302673)) (lf 91277957943850287122169894) (lf 121510330671253) (lf 9445818464107210014896)) (node (node (lf 6715326495144419672198) (lf 13892812828) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 35737953443865) (lf 123709890863261) (lf 69826975096895)) (node (node (lf 18144022470681) (lf 109963645616186) (lf 18144022470681) (lf 18144022470681)) (lf 1614019) (lf 108203214782563847118798886) (lf 3227927))) (node (node (node (lf 4630814725) (lf 3318163) (lf 4630814725) (lf 4630814725)) (node (lf 8486322024707295297670) (lf 16644735060) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 909391) (lf 139104127590573)) (node (node (lf 82209907429036952849055752) (lf 1695751) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 97318524526761) (lf 14430052505) (lf 1007667)) (node (node (lf 88520954929301) (lf 109962437656616) (lf 88520954929301) (lf 88520954929301)) (lf 2072769) (lf 140202833862875) (lf 1148555359906676926)) (node (node (lf 106113677910169) (lf 13893107776) (lf 106113677910169) (lf 106113677910169)) (lf 125907840311429) (lf 57731273498697) (lf 3359011))) (node (node (node (lf 1237127) (lf 3424615) (lf 1237127) (lf 1237127)) (node (lf 1044931881915957412) (lf 126459138850916) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 132506252353741) (lf 140203907735783)) (node (node (lf 1220629) (lf 16912539772) (lf 1220629) (lf 1220629)) (lf 3691405347) (lf 6241869851) (lf 8523800631)) (node (node (lf 837756402579759250) (lf 1597612) (lf 837756402579759250) (lf 837756402579759250)) (lf 34638576148511) (lf 1859683) (lf 9482770506746634698944)) (node (node (lf 12013838499) (lf 1753155) (lf 12013838499) (lf 12013838499)) (lf 57729796874309) (lf 136904835915977) (lf 3309873))) (node (node (node (lf 7379382255801213173892) (lf 3187075) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1053944579064422562) (lf 1744981) (lf 13577312605488510992464)) (node (node (lf 14295441557) (lf 123155503644696) (lf 14295441557) (lf 14295441557)) (lf 34638307581975) (lf 68725987057749) (lf 17114816699)) (node (node (lf 8117288054694580748428) (lf 13087719478) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1581121) (lf 107598678076773038304280612) (lf 3211529)) (node (node (lf 15369281699) (lf 116561655005256) (lf 15369281699) (lf 15369281699)) (lf 12175328519692063703106) (lf 1925227) (lf 3473729)))) (node (node (node (node (lf 1597587) (lf 3211601) (lf 1597587) (lf 1597587)) (node (lf 88858040197222780681601030) (lf 16107823216) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 14027432133) (lf 13429734148749317144652)) (node (node (lf 1433735) (lf 11274616839) (lf 1433735) (lf 1433735)) (lf 11745452199) (lf 14967038151) (lf 9445818463007429755056)) (node (node (lf 18143619768341) (lf 125354795368476) (lf 18143619768341) (lf 18143619768341)) (lf 11585104751532957909018) (lf 8265136760400524181660) (lf 14093884496544902398014)) (node (node (lf 53330676293663) (lf 14362820666) (lf 53330676293663) (lf 53330676293663)) (lf 1613893) (lf 131407277777123) (lf 3424537))) (node (node (node (lf 10000375941) (lf 3440993) (lf 10000375941) (lf 10000375941)) (node (lf 89464347826474012186542088) (lf 15302574180) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 1958095) (lf 9298240007368015970476)) (node (node (lf 14027071633) (lf 1753095) (lf 14027071633) (lf 14027071633)) (lf 106114751766697) (lf 16711852233) (lf 111830139851395718072385586)) (node (node (lf 10805780631) (lf 14362673192) (lf 10805780631) (lf 10805780631)) (lf 16979959965) (lf 140202699579551) (lf 141304358969585)) (node (node (lf 123705863905425) (lf 125357211287616) (lf 123705863905425) (lf 123705863905425)) (lf 8412670172895966150788) (lf 57731273269289) (lf 3227943))) (node (node (node (lf 22541666164741) (lf 3211631) (lf 22541666164741) (lf 22541666164741)) (node (lf 1044931881915941000) (lf 139653278580836) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 132506252353681) (lf 140203773452463)) (node (node (lf 15944596496389) (lf 92369177608216) (lf 15944596496389) (lf 15944596496389)) (lf 1532083) (lf 14832853147) (lf 2056315)) (node (node (lf 15944730714125) (lf 14228488276) (lf 15944730714125) (lf 15944730714125)) (lf 106115691372719) (lf 7181492323) (lf 3195139)) (node (node (lf 15235113123) (lf 15302418532) (lf 15235113123) (lf 15235113123)) (lf 12101532530700077023300) (lf 132506789388489) (lf 3473719))) (node (node (node (lf 1207006482650996740) (lf 3416479) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 15906250925) (lf 12544200348022960848916) (lf 13577312604388730732592)) (node (node (lf 7822122132367603810436) (lf 16644243480) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 93696104703966975552176150) (lf 68725987057693) (lf 14020088513050675347548)) (node (node (lf 4228112411) (lf 116560447045686) (lf 4228112411) (lf 4228112411)) (lf 11806208975238511067168) (lf 107598678076773038304034852) (lf 3244301)) (node (node (lf 11342749829) (lf 126457259802696) (lf 11342749829) (lf 11342749829)) (lf 1925325) (lf 7449960491) (lf 3227973)))) (node (node (node (node (lf 872488965) (lf 3424597) (lf 872488965) (lf 872488965)) (node (lf 127004935774371) (lf 16913129596) (lf 127004935774371) (lf 127004935774371)) (lf 15906480325) (lf 130307900350637)) (node (node (lf 927837191354318982) (lf 12214255623) (lf 927837191354318982) (lf 927837191354318982)) (lf 16040583343) (lf 15101255893) (lf 958547)) (node (node (lf 31338296188949) (lf 138548935098396) (lf 31338296188949) (lf 31338296188949)) (lf 9224227823600260169882) (lf 9298167940976408625308) (lf 141304358985919)) (node (node (lf 53330676293661) (lf 131953878499386) (lf 53330676293661) (lf 53330676293661)) (lf 46734143692805) (lf 131407143526599) (lf 3195163))) (node (node (node (lf 13221666949) (lf 3539297) (lf 13221666949) (lf 13221666949)) (node (lf 92919941079177) (lf 16913186940) (lf 92919941079177) (lf 92919941079177)) (lf 62128917192781) (lf 69826572574823)) (node (node (lf 1812127763) (lf 15301927012) (lf 1812127763) (lf 1812127763)) (lf 132503030833297) (lf 15101141145) (lf 1859795)) (node (node (lf 1269787) (lf 131952670539816) (lf 1269787) (lf 1269787)) (lf 35738356244527) (lf 1585320401457348688) (lf 141304224751857)) (node (node (lf 8265006124671624741008) (lf 138551351017536) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 127008023060679) (lf 62129453998121) (lf 3424553))) (node (node (node (lf 40134926082057) (lf 3441009) (lf 40134926082057) (lf 40134926082057)) (node (lf 58827831894059) (lf 139653412798566) (lf 58827831894059) (lf 58827831894059)) (lf 6107603027) (lf 1974385)) (node (node (lf 10182728842672787832836) (lf 105563317338136) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 12282388643) (lf 14698569883) (lf 8389615675)) (node (node (lf 10478164982626875817996) (lf 15436447846) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 105015911309471) (lf 15369789603) (lf 3293443)) (node (node (lf 55528088969221) (lf 2031683) (lf 55528088969221) (lf 55528088969221)) (lf 12101532530700077006856) (lf 128108474212521) (lf 3227961))) (node (node (node (lf 112710479126669) (lf 3539325) (lf 112710479126669) (lf 112710479126669)) (lf 8707655931444491223180) (lf 12544308438262509764628) (lf 141303419363561)) (node (node (lf 10256524826167014998022) (lf 11544002588) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 104465887019174) (lf 123709890978005) (lf 14020088513050675347548)) (node (node (lf 12819112095) (lf 126456051843126) (lf 12819112095) (lf 12819112095)) (lf 11806208975238511067168) (lf 128108474179749) (lf 3244303)) (node (node (lf 15369347237) (lf 139651399532616) (lf 15369347237) (lf 15369347237)) (lf 1925315) (lf 16846282987) (lf 3375433))))) (node (node (node (node (node (lf 1106053) (lf 3162443) (lf 1106053) (lf 1106053)) (node (lf 30239321546787) (lf 15033172047) (lf 30239321546787) (lf 30239321546787)) (lf 6241787981) (lf 62129722712165)) (node (node (lf 647215) (lf 3473791) (lf 647215) (lf 647215)) (lf 3154468903) (lf 14832804037) (lf 141303419347121)) (node (node (lf 100615985488019) (lf 13087506460) (lf 100615985488019) (lf 100615985488019)) (lf 35737953558569) (lf 139103322218709) (lf 1153060609606910172)) (node (node (lf 14966579351) (lf 105565599039546) (lf 14966579351) (lf 14966579351)) (lf 565315) (lf 1062977070777794724) (lf 3358995))) (node (node (node (lf 4630618117) (lf 3244383) (lf 4630618117) (lf 4630618117)) (node (lf 127005875364007) (lf 125358553464916) (lf 127005875364007) (lf 127005875364007)) (lf 663631) (lf 139104396091597)) (node (node (lf 3288473609) (lf 1597575) (lf 3288473609) (lf 3288473609)) (lf 62126769446953) (lf 16711950551) (lf 974899)) (node (node (lf 10330428896601853558792) (lf 105564391079976) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 12550774941) (lf 12913153249393756454942) (lf 1153061709118554302)) (node (node (lf 87046200935750735069642768) (lf 13087801408) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 125908377215173) (lf 1071983720075411622) (lf 3440925))) (node (node (node (lf 319495) (lf 3539301) (lf 319495) (lf 319495)) (node (lf 128104984289445) (lf 16644833376) (lf 128104984289445) (lf 128104984289445)) (lf 101553310987325458780586000) (lf 69826438291503)) (node (node (lf 10403111059) (lf 2031623) (lf 10403111059) (lf 10403111059)) (lf 8855301943827497320592) (lf 1117015867253227672) (lf 8389566549)) (node (node (lf 10404369013426501156891) (lf 12483657786) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 69823350956087) (lf 15101321425) (lf 141303956119745)) (node (node (lf 2886000675) (lf 1695939) (lf 2886000675) (lf 2886000675)) (lf 57729796874311) (lf 136905372803303) (lf 3309867))) (node (node (node (lf 92919001391241) (lf 3359091) (lf 92919001391241) (lf 92919001391241)) (node (lf 837765199746654370) (lf 17047683198) (lf 837765199746654370) (lf 837765199746654370)) (lf 14698602707) (lf 62129856716849)) (node (node (lf 86321931657349) (lf 13892780056) (lf 86321931657349) (lf 86321931657349)) (lf 11946721428) (lf 68725718605909) (lf 16980599003)) (node (node (lf 10805813389) (lf 102266795671606) (lf 10805813389) (lf 10805813389)) (lf 140200551833759) (lf 1876069) (lf 3514795)) (node (node (lf 125905424130211) (lf 17047249022) (lf 125905424130211) (lf 125905424130211)) (lf 647245) (lf 9150666052579048063176) (lf 3375425)))) (node (node (node (node (lf 1204359) (lf 3293515) (lf 1204359) (lf 1204359)) (node (lf 56628003266595) (lf 15435874383) (lf 56628003266595) (lf 56628003266595)) (lf 5167947789) (lf 62129722662989)) (node (node (lf 1433745) (lf 10201653272) (lf 1433745) (lf 1433745)) (lf 11879702695) (lf 990909030104334484) (lf 8892402629997261095088)) (node (node (lf 7895918115861830975622) (lf 116558702215196) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1405154423445192728) (lf 139103053717709) (lf 69826438225983)) (node (node (lf 35736342749213) (lf 12482895930) (lf 35736342749213) (lf 35736342749213)) (lf 1630403) (lf 108203214755541699262988326) (lf 3277079))) (node (node (node (lf 10000343173) (lf 3342687) (lf 10000343173) (lf 10000343173)) (node (lf 1384489) (lf 138552693194836) (lf 1384489) (lf 1384489)) (lf 1712335) (lf 130307497500845)) (node (node (lf 9731940489) (lf 1695879) (lf 9731940489) (lf 9731940489)) (lf 132503030849709) (lf 16711868569) (lf 811091)) (node (node (lf 84122774184073) (lf 11274936360) (lf 84122774184073) (lf 84122774184073)) (lf 1417373) (lf 140202833862871) (lf 141304359002361)) (node (node (lf 88521223381137) (lf 116561118134336) (lf 88521223381137) (lf 88521223381137)) (lf 125908377182341) (lf 57731273498665) (lf 3178789))) (node (node (node (lf 1368199) (lf 3457383) (lf 1368199) (lf 1368199)) (node (lf 8560081976655523119240) (lf 131956697071716) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 132505178579089) (lf 132507192058031)) (node (node (lf 15944596496403) (lf 17046683655) (lf 15944596496403) (lf 15944596496403)) (lf 3691405331) (lf 6376087579) (lf 7986798647)) (node (node (lf 981886983952629915) (lf 13423181896) (lf 981886983952629915) (lf 981886983952629915)) (lf 69823216705591) (lf 6913040483) (lf 9482761497348356702400)) (node (node (lf 15235063971) (lf 1753283) (lf 15235063971) (lf 15235063971)) (lf 44535120437257) (lf 136904835915945) (lf 3359031))) (node (node (node (lf 7379454313395251101828) (lf 3219847) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 11879686315) (lf 46734814781461) (lf 13577312605488510992432)) (node (node (lf 10537312389) (lf 125354526933016) (lf 10537312389) (lf 10537312389)) (lf 93694038668630720082395158) (lf 53332555767837) (lf 16846119099)) (node (node (lf 1302559) (lf 109963377180726) (lf 1302559) (lf 1302559)) (lf 35738356228145) (lf 107598382910851810972958756) (lf 3227913)) (node (node (lf 11611218085) (lf 14362935368) (lf 11611218085) (lf 11611218085)) (lf 1695949) (lf 7449976939) (lf 3506497)))) (node (node (node (node (lf 1597603) (lf 3342673) (lf 1597603) (lf 1597603)) (node (lf 88859811084653856798556166) (lf 2031695) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 14832771277) (lf 132507057873125)) (node (node (lf 1433759) (lf 11275395112) (lf 1433759) (lf 1433759)) (lf 12819226795) (lf 14967038103) (lf 974965)) (node (node (lf 13745439023113) (lf 126454307012636) (lf 13745439023113) (lf 13745439023113)) (lf 11585104749883086422042) (lf 9298167940976811344028) (lf 14093884496544365527102)) (node (node (lf 35736342732825) (lf 123157785346106) (lf 35736342732825) (lf 35736342732825)) (lf 46734412161093) (lf 128108608643239) (lf 3473689))) (node (node (node (lf 11074117765) (lf 3473761) (lf 11074117765) (lf 11074117765)) (node (lf 89464347826477860678582280) (lf 15436791910) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 1712209) (lf 9298240007367613317292)) (node (node (lf 7674638256168252833928) (lf 1753223) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 97318390276241) (lf 14295834777) (lf 2056419)) (node (node (lf 10268893321) (lf 123156577386536) (lf 10268893321) (lf 10268893321)) (lf 1135012671697289372) (lf 8265145767599913156766) (lf 141304358969569)) (node (node (lf 7084274890716363292816) (lf 126456722931776) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 1630279) (lf 62129454227529) (lf 3309863))) (node (node (node (lf 40133852209157) (lf 3285391) (lf 40133852209157) (lf 40133852209157)) (node (lf 1400875) (lf 131956831289446) (lf 1400875) (lf 1400875)) (lf 8855446076609906966728) (lf 8855513644349823500462)) (node (node (lf 46731190542357) (lf 11543969816) (lf 46731190542357) (lf 46731190542357)) (lf 1466531) (lf 14967070931) (lf 8523849851)) (node (node (lf 51129237069845) (lf 1753260) (lf 51129237069845) (lf 51129237069845)) (lf 106115691372703) (lf 6913024035) (lf 3227907)) (node (node (lf 8338730055520019054755) (lf 15435874371) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 99135754491495030974873608) (lf 132506789388457) (lf 3506487))) (node (node (node (lf 1207006483456303108) (lf 3441021) (lf 1207006483456303108) (lf 1207006483456303108)) (lf 11611185293) (lf 12544308438262509879316) (lf 132507192107241)) (node (node (lf 1237015) (lf 138548666662936) (lf 1237015) (lf 1237015)) (lf 93696104730989123407757334) (lf 68725718556749) (lf 1711436586065756268)) (node (node (lf 6375596059) (lf 14362787894) (lf 6375596059) (lf 6375596059)) (lf 1441187619047669808) (lf 130307766132963) (lf 3326221)) (node (node (lf 15369314469) (lf 131954818023496) (lf 15369314469) (lf 15369314469)) (lf 1794255) (lf 16040960235) (lf 3211591)))) (node (node (node (node (lf 1409359877) (lf 3473749) (lf 1409359877) (lf 1409359877)) (node (lf 100617059377319) (lf 17046683727) (lf 100617059377319) (lf 100617059377319)) (lf 13758931085) (lf 139104127639725)) (node (node (lf 1187857) (lf 12214919222) (lf 1187857) (lf 1187857)) (lf 1450033) (lf 14430150857) (lf 958515)) (node (node (lf 31337759285257) (lf 139648446742556) (lf 31337759285257) (lf 31337759285257)) (lf 1581243) (lf 1826911) (lf 141304358887615)) (node (node (lf 35736342700049) (lf 16644522042) (lf 35736342700049) (lf 35736342700049)) (lf 55530236715013) (lf 1071984270166999238) (lf 3244315))) (node (node (node (lf 13221798021) (lf 3391845) (lf 13221798021) (lf 13221798021)) (node (lf 128104447402149) (lf 17047404670) (lf 128104447402149) (lf 128104447402149)) (lf 62128917192777) (lf 62129856897071)) (node (node (lf 5570256915) (lf 15435874311) (lf 5570256915) (lf 5570256915)) (lf 106114751733905) (lf 16711950489) (lf 1859763)) (node (node (lf 32437673631771) (lf 16644374568) (lf 32437673631771) (lf 32437673631771)) (lf 35738356244511) (lf 1585320401457348640) (lf 141304224751841)) (node (node (lf 8265006124671490523280) (lf 139650862661696) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 7896134315035445444742) (lf 132506789404901) (lf 3457321))) (node (node (node (lf 79791760605864921497911300) (lf 3457393) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 58827831861283) (lf 16644964464) (lf 58827831861283) (lf 58827831861283)) (lf 5704933395) (lf 62129856946281)) (node (node (lf 86321931657363) (lf 10201096216) (lf 86321931657363) (lf 86321931657363)) (lf 12282388627) (lf 9224371956933029675162) (lf 8523833451)) (node (node (lf 10478164982626875768844) (lf 16107536496) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 140200551866551) (lf 15772475619) (lf 3326211)) (node (node (lf 1315073083908046852) (lf 2031811) (lf 1315073083908046852) (lf 1315073083908046852)) (lf 15638012103) (lf 136905372803273) (lf 3359035))) (node (node (node (lf 112711552868493) (lf 3359103) (lf 112711552868493) (lf 112711552868493)) (lf 3288719403) (lf 14832804051) (lf 132507192074449)) (node (node (lf 10256632915856606773254) (lf 100066027552796) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 104465887019158) (lf 139103322218715) (lf 1711436585663037532)) (node (node (lf 10671579287) (lf 131953610063926) (lf 10671579287) (lf 10671579287)) (lf 1441187618644951072) (lf 1062977070778040516) (lf 3260687)) (node (node (lf 125905692565637) (lf 14227767375) (lf 125905692565637) (lf 125905692565637)) (lf 1925339) (lf 16040943787) (lf 3408201))))) (node (node (node (node (node (lf 1204357) (lf 3195211) (lf 1204357) (lf 1204357)) (node (lf 30239724216359) (lf 15034081376) (lf 30239724216359) (lf 30239724216359)) (lf 7315529805) (lf 68727060930667)) (node (node (lf 9961593105864873607174) (lf 3506559) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7449468971) (lf 14832803989) (lf 132506789224625)) (node (node (lf 118209782145171) (lf 109961632350236) (lf 118209782145171) (lf 118209782145171)) (lf 35737953558553) (lf 123709890928797) (lf 2089087)) (node (node (lf 14966841503) (lf 12482797626) (lf 14966841503) (lf 14966841503)) (lf 581699) (lf 1892455) (lf 3195157))) (node (node (node (lf 2483200005) (lf 3277151) (lf 2483200005) (lf 2483200005)) (node (lf 6715398561535624495238) (lf 126458065109076) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 647239) (lf 139104396091565)) (node (node (lf 5435957257) (lf 13422362631) (lf 5435957257) (lf 5435957257)) (lf 62126769446929) (lf 15101255833) (lf 1007715)) (node (node (lf 10330428900450345598984) (lf 11274838056) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 1581229) (lf 12913288357382577569822) (lf 1153061709118423230)) (node (node (lf 88521357631641) (lf 109964048269376) (lf 88521357631641) (lf 88521357631641)) (lf 125907571875973) (lf 1908841) (lf 3522845))) (node (node (node (lf 581639) (lf 3359079) (lf 581639) (lf 581639)) (node (lf 128104447385737) (lf 138553498501216) (lf 128104447385737) (lf 128104447385737)) (lf 101553901283135817486237712) (lf 110620845065368920025317422)) (node (node (lf 14161207443) (lf 2031751) (lf 14161207443) (lf 14161207443)) (lf 1466419) (lf 1117015867253129368) (lf 7852564565)) (node (node (lf 10404369013426501148690) (lf 12886310976) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 69823350956079) (lf 15101321377) (lf 141303419248833)) (node (node (lf 87650737709102135901454371) (lf 14227767363) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 44535120453641) (lf 132506789404873) (lf 3506479))) (node (node (node (lf 110512261177481) (lf 3252619) (lf 110512261177481) (lf 110512261177481)) (node (lf 1053937981860438178) (lf 139654889193596) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 14430134419) (lf 62129722499121)) (node (node (lf 10537345173) (lf 116558433779736) (lf 10537345173) (lf 10537345173)) (lf 1499191) (lf 68725718605853) (lf 17114816747)) (node (node (lf 14832378013) (lf 105565330604086) (lf 14832378013) (lf 14832378013)) (lf 7084410014100092207262) (lf 59930162274341) (lf 3547567)) (node (node (lf 11611185315) (lf 13422420040) (lf 11611185315) (lf 11611185315)) (lf 745551) (lf 8855486620552901755048) (lf 3408193)))) (node (node (node (node (lf 1335431) (lf 3342667) (lf 1335431) (lf 1335431)) (node (lf 56628540137507) (lf 15436734566) (lf 56628540137507) (lf 56628540137507)) (lf 7315628109) (lf 68727060930637)) (node (node (lf 1695889) (lf 10469212167) (lf 1695889) (lf 1695889)) (lf 12819243183) (lf 14967038163) (lf 9445818464107209818288)) (node (node (lf 7896026205551422750854) (lf 14362574876) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1531963) (lf 121510330736797) (lf 14093884496544902529118)) (node (node (lf 35736342749209) (lf 13893058618) (lf 35736342749209) (lf 35736342749209)) (lf 1728707) (lf 108203214782563847118569510) (lf 3375385))) (node (node (node (lf 11074084997) (lf 3375457) (lf 11074084997) (lf 11074084997)) (node (lf 89462576903014139050622984) (lf 139652204838996) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 1695943) (lf 139104127393965)) (node (node (lf 11879456905) (lf 14227767303) (lf 11879456905) (lf 11879456905)) (lf 106114751783081) (lf 16711950549) (lf 811059)) (node (node (lf 10268893333) (lf 13892911144) (lf 10268893333) (lf 10268893333)) (lf 2072749) (lf 140202833862815) (lf 141304359002353)) (node (node (lf 123705863938193) (lf 14362869824) (lf 123705863938193) (lf 123705863938193)) (lf 7822338331541218279556) (lf 62129454243913) (lf 3309861))) (node (node (node (lf 1630343) (lf 3539303) (lf 1630343) (lf 1630343)) (node (lf 1044928033423917192) (lf 16644866148) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 132506252353737) (lf 140203907735727)) (node (node (lf 46730922074131) (lf 17046757502) (lf 46730922074131) (lf 46730922074131)) (lf 3959840803) (lf 14967087323) (lf 17249018089)) (node (node (lf 981886983952621714) (lf 1409103) (lf 981886983952621714) (lf 981886983952621714)) (lf 69823216705583) (lf 7181475939) (lf 3162371)) (node (node (lf 11476983971) (lf 15033172035) (lf 11476983971) (lf 11476983971)) (lf 57729259970569) (lf 128108608430249) (lf 3408183))) (node (node (node (lf 7379454317793297612932) (lf 3375485) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 11879686309) (lf 51132995510293) (lf 13577312605488510795824)) (node (node (lf 14295474325) (lf 126454038577176) (lf 14295474325) (lf 14295474325)) (lf 93696104730989123407855654) (lf 68725987057741) (lf 9372081034554964132026)) (node (node (lf 6375612447) (lf 12214460470) (lf 6375612447) (lf 6375612447)) (lf 35738356228129) (lf 107598678058756990325784612) (lf 3178765)) (node (node (lf 95119098552453) (lf 123158724870216) (lf 95119098552453) (lf 95119098552453)) (lf 1679555) (lf 7315742819) (lf 3522881)))) (node (node (node (node (lf 873787397950718084) (lf 3375445) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88859811120685952352403462) (lf 2031823) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 15906513101) (lf 139104396091627)) (node (node (lf 1695903) (lf 1409031) (lf 1695903) (lf 1695903)) (lf 12819226791) (lf 14430036119) (lf 1007733)) (node (node (lf 18143619768329) (lf 131951865233436) (lf 18143619768329) (lf 18143619768329)) (lf 12819325099) (lf 9298167940976811278492) (lf 14093884494345342271550)) (node (node (lf 53328528777241) (lf 125356808634426) (lf 53328528777241) (lf 53328528777241)) (lf 55530505183301) (lf 131407277777063) (lf 3490073))) (node (node (node (lf 13221601413) (lf 3490145) (lf 13221601413) (lf 13221601413)) (node (lf 89464347826477860678565896) (lf 16107880560) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 53331750395977) (lf 1957999)) (node (node (lf 1543675923) (lf 15033171975) (lf 1543675923) (lf 1543675923)) (lf 132503030833321) (lf 16711852185) (lf 2056403)) (node (node (lf 10268876937) (lf 125355600674856) (lf 10268876937) (lf 10268876937)) (lf 1564735) (lf 9371954918371161129118) (lf 141304358969537)) (node (node (lf 8265006124671624773784) (lf 131954281152576) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 12027628456416746422278) (lf 62129454227497) (lf 3375401))) (node (node (node (lf 22541666230281) (lf 3375473) (lf 22541666230281) (lf 22541666230281)) (node (lf 32438747488291) (lf 16644882534) (lf 32438747488291) (lf 32438747488291)) (lf 8265082710607389065360) (lf 9372026984762365821102)) (node (node (lf 46730922074117) (lf 100065759117336) (lf 46730922074117) (lf 46730922074117)) (lf 1466515) (lf 16846151899) (lf 8389615723)) (node (node (lf 10477894764999764770828) (lf 15033794656) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 140200686117047) (lf 15504023779) (lf 3252619)) (node (node (lf 1351717) (lf 15436636262) (lf 1351717) (lf 1351717)) (lf 12101532526851584983048) (lf 136904835899593) (lf 3522871))) (node (node (node (lf 95117487743109) (lf 3473789) (lf 95117487743109) (lf 95117487743109)) (lf 15906218149) (lf 12544308434414017740820) (lf 141303419363565)) (node (node (lf 30238247673875) (lf 139648178307096) (lf 30238247673875) (lf 30238247673875)) (lf 105015642742935) (lf 68725718556701) (lf 1711436586065756252)) (node (node (lf 6375596055) (lf 123157516910646) (lf 6375596055) (lf 6375596055)) (lf 1441187619047669792) (lf 125909316706469) (lf 3162383)) (node (node (lf 125905424130181) (lf 16644636744) (lf 125905424130181) (lf 125905424130181)) (lf 1925327) (lf 15906726115) (lf 3227975)))) (node (node (node (node (lf 2483101701) (lf 3490133) (lf 2483101701) (lf 2483101701)) (node (lf 127005875314855) (lf 17047347326) (lf 127005875314855) (lf 127005875314855)) (lf 15906611405) (lf 139104396091621)) (node (node (lf 3288473613) (lf 12482723847) (lf 3288473613) (lf 3288473613)) (lf 35737416622121) (lf 16711868629) (lf 1007735)) (node (node (lf 84626873552489231146975240) (lf 11544100904) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 1532077) (lf 69825498701915) (lf 141304358756543)) (node (node (lf 53328528744465) (lf 138550948364346) (lf 53328528744465) (lf 53328528744465)) (lf 55531042086981) (lf 1071984270166999206) (lf 3277083))) (node (node (node (lf 7231862348606289805445) (lf 3424613) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 97318121824393) (lf 125359358771296) (lf 97318121824393) (lf 97318121824393)) (lf 53331750363153) (lf 69826572574767)) (node (node (lf 82814444134824463330082835) (lf 15436144742) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 132504104607913) (lf 16711753881) (lf 1728691)) (node (node (lf 32437539397651) (lf 138549740404776) (lf 32437539397651) (lf 32437539397651)) (lf 69823350956091) (lf 1585320401457250336) (lf 141304224751809)) (node (node (lf 1335331) (lf 13422362691) (lf 1335331) (lf 1335331)) (lf 8486430125394151096454) (lf 136904835916005) (lf 3506473))) (node (node (node (lf 92918464454789) (lf 3482023) (lf 92918464454789) (lf 92918464454789)) (node (lf 1342130966160039970) (lf 138554572243056) (lf 1342130966160039970) (lf 1342130966160039970)) (lf 14430150867) (lf 62129856946257)) (node (node (lf 10268876947) (lf 13087473688) (lf 10268876947) (lf 10268876947)) (lf 1466533) (lf 1810525) (lf 8523833403)) (node (node (lf 10805813403) (lf 2031788) (lf 10805813403) (lf 10805813403)) (lf 140200551866543) (lf 15504007331) (lf 3350935)) (node (node (lf 10773348921001831055364) (lf 16912449603) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 15638012101) (lf 136905372803241) (lf 3391803))) (node (node (node (lf 918828892453707908) (lf 3383707) (lf 918828892453707908) (lf 918828892453707908)) (lf 3288719399) (lf 14295916693) (lf 132507192074417)) (node (node (lf 100615582834835) (lf 102265050841116) (lf 100615582834835) (lf 100615582834835)) (lf 100617260679318) (lf 139103053766869) (lf 16980599005)) (node (node (lf 12819095707) (lf 16644489270) (lf 12819095707) (lf 12819095707)) (lf 12953575601) (lf 1062977070778040484) (lf 3293455)) (node (node (lf 15369281669) (lf 14228774996) (lf 15369281669) (lf 15369281669)) (lf 1053962173398220994) (lf 15772442795) (lf 3424585))))))
set_option maxRecDepth 524288 in
private def p2374563 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c4a3a7c86b0e9e000a3f9c8670fe5300e38e82fa8edb219c3b64c018c9616725ffc6bf05c92ff652d86cd130521c62e686d08ec310f43b0887097f7163454a87b697f31b6c5fbc4f30ded203e40783ea96971a745a54bad824e2e0c1be4b738a9a16b45b98bad0ad52fd627f84dc961f0bfc17e8297161d2fce17c823b05c92fc6419854097df1b0c35586af0df621042b54bed8d8a13ac23a4beb8d5211d25f4c0f901ee2a1a5d4c39917512f9e28e849897cb1b1437d8be3969e11d25f0c74315152f662ef85d917b229825efc6f517bb21643394bdb84322ba25ecc60b14a52f5e2ec858094ef29dc0434bd5908215a2590c1970a81210659088408f2f2c443cb4bd38d861e6630586f48f2721a43c947678ece1e623bcc779010d2f462a685888fa31fa43e88b7a8f7b1b8c55a47638ec61ef25e7c087102221ac3bb4bcd843e0bea5e5ca89046d1eee43487ba979303545cd4bc7866e0bf25e2cadf0a812f0e39d8a8a978308dc5dfc37b15132a243dd4bbd887a06841ed837b17772a243ff4bb9887a15025dbc10705fd202640483ea976b06541bb4bb389da2ec65848ba0975f1ef442f8794956b0cbc4b14819956a20625d6c83d0f712eae198891c975315342b44ba7873216d42b94ba58342048a5c7c0c5171d2e8e2768ba1873211ca5cfc10305f92e7619b82fa9737065c5cb4b99872611ca5cbc05b02512e562e1857e826304c41244b9384320bea405c3a90b051d661f5875910152e4614981cf04d52e3e0be814e971b20e43cb4b8b874e16025c4c2ff05f603d419b8b8782460dcc5c1ca890f252d965b281f717052e1616882fe9707093c2bf8581083600c41d74b818b7610f41ec4b7f82060bfa5bec557077617042d04b7b8d9a08241774b798b86092a5bbc6db06721bd454e837496eb2cec37b4b738b5a08241184ab98d561a9455c4b71841216cc1194b6f8ba21d0c3684b6d83422b4c37a4b6b83620af41c14b698bb22d9e0fb824e96cb07dc1d6858096c7040404d4b61868a0dd2559cab30fb92d7e546886e96bb17ec3604b5b8562026a402c6b50e491d463a8880507d52d6615384430ce51c5e1e085cf077911ee36a86f4837b1b2c1a2863b0b6211ea0dbc1b7011606f2051c0a501460dea0c0c18109b214da38ac7170d3e1c525abc6df06212d5635286ab0e252d4e36d833916a31bdc54e8378969f21d440dc86910352d36365834d05e12d2e35586f69693116c2728478968f18ec3354b458ab615fa5a1c80707d52d06164833906250d860fa82e486bf0d7c1b0809a967f14b43934b3d83c2075258bc35d05f91d863b08b1696772b34437485789d61502423c857108d2ce610e809a966f07c41294b358aae15f2315c1fb0c5615fa550caa102b91e8e43987a29667180c3464b3183da2cbe15b8252965b0d9417e4b2b843e093a594c6e30e092c9e375831a964b1b6c37b4b238d521bda590c85f10ed2c7e1598b1d83da094a58dc3a50b012c6610c82db05fd2c5e4188540962b210442f881c962708741a98300962320e443c4b0f82f6026a3d3c7670f4d2c36157809a907b21cc41e479b90da1e6a585c0e315fd2c262a08ad995b22062583cb0705660adc4db4b07928e0afc4ae47c390da1f0a550caa10f452c160f689589393272400b4b03897e12d45154b01916227fc04d4aff88c6032241fc869107d2bf64c488a1002d2bee5118a2f0e6a28aa57cc4bf095628e255ccab906e92bde54c89eb0d8a2a4c4fc4af590fa0de2579cacd105d2bc635e858095df156c2c0485790fe215a3e6c7cd10fe1e3a576c08707d61de4575c86d100d2ba617d82ff03060432573c7ef06f92b962e886d095c716fc3684ad3953a0df255bca9313f21b0c4f88ab715a52b8629e8adf8fda20de41c883695bb14f456dc87115b321cc4184ad3938222a454989f913ee1b0c4f886c513d62b4c17280e301e2005c2ad8ad90912160256cc6cf13ed216654d885895af0c9c4a64ad5959a215a569c6bd05ae0b5400b83ad0d9e160255cc71110fb2ae443e484b90d2212a3ebc7670fad2b462ec857e959f13b40cd853c959b21fc43e4acb86160dea564c2d105f92b1e23186c0958b155c2e1859e821705f4062810a958706541be4ac18aae167a55fc8830fa321a43e84abd85a2087c17d85a10b46157414d8656957711843604ab990fe1f9255bc1fb12992ad64398790956721fc437486589ee1bda359c8650d651da6043805d0eee21ac3b4424d816209323c0c7f90ebf021c3af8780956313cc29e4aab8ba22aaa557c623155b07ec2bf4aab8c4615fa554c4ad13d91d963b2881e954f12944f64aa583422a7a551ca9d06ed2a8643987e6953f0ddc37b8a9d8fce2a6e43988709533127c4f64a9788a6152254ac87f108d2a4e197894c95230bbc547c7e5151b21fc3e641cd839a158a545c5df0da12a2643487e8950f000c043875310da1de2542c15d02b21dce039813f0ee61d5e00187558eae1d52541c85f10811fbe3b387ee950321cc40c4a7f811602341b34a7d80060fac3aa8867101129ee36d86f494f3114c160869094ef1ddc43587c894eb1b9c37483fe94e706bc0d4809a94e32534537c32d120d29b62e4821f04a129ae4c58997132229a61cc847087f70fec00b447b84120c142c586af05dd11ce239869b08f513c621d84f10a81) (q (ReplayFast.packedGroup 6 0xa5c1144c7798ee3206197895498ff155c2df857e98fb004400480f298f70cc448a4c798dbe314263bc2a50e7a31cc0d08c7517ea12a45494c7586160df2639c32f12ad2fd63f688370fd21eac3c9830b17e931c6197894298df16742d082990cad2df61dd855716fa167414c8657044e17d40e4857e98db1384274880e98d71b7c19f837518d321f46284c67887e10dc62a4c65906e1502631c43d06622344276819b178a0de2630c32f11a93146364863b0e21252e4a58c5118b5317e3d5885a98bb08242a6858c98b726ec62cc32712c1315e06a891a93c3002c4f049d38016274a62ac51f0a422bb2629c05b0b7608da628c94b1895313e0298232817f117407b80be97e3002c5f84c4d88ba11d2625c32b18930cbc4a349e5802a004c005885c9297252c4af894b13c9311607680e110cd252e4a5899f12c20ce447a8c4514592ef602d82a50b762ef2623c6b50e4531164e4832d1236065406a8bb50fd21e4c5cb8b42988710ec576494b865e252a3e2c0030f8a097a4a5c331129531063d5883708dd252e46a894b12a530fe39d8c3d8b8a1b425fac1a108dd2fc600980150ffd2fa6254899288df016c2dd843d172e0f6c237854097032b3438849cd832e13b44e68bc8968728ec593c4a913f127961978a6293c300540098afc93bb0054009882a93b30cbc51649d780b62e023a7c0150e9d252e18488fb129612a44aa49d1840e27423aac4cd0ea9274e00a801310cd27461028b64939b10f43c98bf08f03109c3c083b893930c1418388d2938b16fc2ab89c18b0215fc4d2c41b075d252e06a819512960ce44a2496b970604a24a5c3770fd21e4c094892980b625322bcc5790401249e36582ee920b13cc0cd815891bf24b44938a8691730a843038aec915b114c39c869291531d7c41646518ca2157430048a58ab21b0244cc2d906ba2c9a44ac41f08361232448c05f016921fe49b860b127513e637e86f509ce13e436b88088d7f1afc246474f802621ca0efc74f0eae1eb4404861103bd005e461801690db22e4436486b919621aa434c88d10d1219e463886690bf227442f485d91462172439c8b11391213645a884c907322fc41c482b912220aa414c8bb10512036467880c9003225440047ff91321ffa3fbc8a90fed1b963728bf48e2f10bc38b43ff915a0ffa1c6c04f07190f0621783c0877b10bc1de43bf885e0efa3f1c8ad0fc50ee621383b8876f109c1db43b9870e0ee21dbc387076d0ffe45283fe802b00541ff400b80160ffa009c01307fd005e4ec801690db274400b486b93c2005a434c8df002d219e4ee801690bf25ac00b485d934a005a426c9cd002d20e64eb80169057241400b482993a6005a406c9e5002d200649480168fff252c00b47f79382005a3f1c9c5002d0fe61fc8016871b0e3400b438f871e005a1f7c3ef002d0e2e1c5801687230e4400b475d8fc61d723d0c7e30f411dd63f1877487d720ac1f540879056021a001c82b00051fc641588288fb7219c3ed47b390ce1eca3c5c8670f151f7e43387f68f8f21b45a1475390da1d4a3c3c86d0f0d1dc643687708eef21ac3bb47c18fe21f023d5c8690ffd1e1643987de815720e4055478390be21723bfc85f10991dee42f8800838f21fc0e340bf90fe02fa1f5c80d07d50a2e3e3828a838f1eac0e340bf8f0a02fa055c7830155021e3bf80868eef1ddc043475b8ef6021a001c75b00051d763ae800296cb010c5f4476980162d92323c42b0c8d1a6e020876888db1a6c2364ba78d8e2e9a5fac46117e91c5e1c6871696931b145a44b4d85922d3210bc045042d084e0228212842b011410a4447884a111a1d1c3850745149e21485268a4b10a4292405d808201721dcc04707710ede02383b6888b109422240fd808603f207dc04301f530d61ae8c34875f0e2c1d7406d809201b2035c04900d5115e216845688ab10b422a410d80960432087c04b021d08a602682288cab10cc32a4227809a089a115c04d045514de218853688d30e3c23443b187160ec232bc4330cad07361c881cc8ac70e442b14535886214d21e0c38d07810ef61c683bc8cb310cc32c43bf871a0efa037c04900dd060621881808217012c0854c3b8c7615342c54c3983e2265a61bcbeb0ded1df63be8086986b1bac3954aeb8a4a0fac57588228ea71d4c001485380be09223f0c7f10fc11f7643f87dc900f156c0ea479d820e0bf2359c87f0d650ab615d82ad0135098e13181d48eab050c00187550f39191e1f58647100e21b44294c3382120bf2618c52d0e5530be5f186f694eb29d404d82d905f3012c02682f894eb263c53a4c2d8c461612615c3990ad130a610182508f531ea40434c278aae16923d4c77710d61ea2612c1f10b09308e31b868a984318dc33848558daa1bda28cc3ed07ea14623bec8550ef9201632588051801307e314868e87670e2c1d94c1d87261612236c6ad08da15ba60dc0310b013066219842f0b452ce617e82fb02022ce260bc0ff02710d5619b80f506010d4e1aa835301352c3615e8b0c982b1ca439384330d7217ec17d821f0ca9304e1b1836501352c46219842d0d21207e40f8b110df9304637b8c0f8d5211c2606c43d0ce5146e2ab859c8a2b146c1f8851496cf018c5b34a759142026a4c4c6eb131229d2605c1f70afd30260338250980f21d43794c058daa) (ReplayFast.packedGroup 6 0x294421e8b091aad356e3678a8b0bba174449f89f914a2328462dc30b18b52d0e52388f51ab624fc5a185dd0ba227e46afcca114a12d0e47a80cb148e065c2768d5b127e357452f8541087a2d0a6aec83b10621d9c5408b971aae27e42eb8a509ab7291c27688f5032e032c2ef8bb18bc6176452f89f9176229426acc8210ece065c40d883309da28ec25489f9173624fc2ef8bb914bd355e5d08b429aab014c069812896c70d4c17d82fd044a2d8a60fc2cb059a1d4a15dc2bb089a307a569cad30df9354e6a789849aa30ca447f4d4f864e251242cc47b10b219b26a6ca8310ee1bd26a5c6f510b219aa68dc6c30c16346a117c2d1024e04a407a80cb05fe34ac10181d7045d35262398ca9072a2bb2660c4eb0d8a1bdc43a883f103621bc1cc85b91742351469c84710c22182435886a308ba11b44078cc103b61d7268ac6c501aa13dc68a8d069a8f16842ce8299044d30b60fd8c2c9a6f1ccc3258d3709261ca26a2c3990b72350e2b486ad08e135062ad8aae9a7f0c4c05d8311062617c40a18d3d8f42203a69dc30b01aa06545cb4d398d8a116c2728d130ded34de2df8d358aae16842ce8653044e00240e48d3398fe26942c04d31922a03b46884d2f91fa03b442f4d2d8d8a13ac68a86f29a570b441724ac3854a2b0a694c3090616259a693c6c51a0e2b6c6904d2585ae0b544334d238886067c42b418b827a062c0ac4d21887a065c42b4d1d86161b142758d1c9a3f1b14275843d0de60f6c3d588749a370c2c68d4aa58d8a13ac5524d1d8db606841528ad30ded346e36d8d19854a2db268bca9b0ded345643a881b08e5344e43a881b08e133ee5028cfa9a23245407088389a1f155c5574d0d87720f62685c4f31219342607680e110e5341e36d88649a0b0a0c3234d038a9e15a21a5c2c901f20d2a680c6490dce1c8a67fc2eb0469214614f834706e91f0e3e187788c270b245bd43eb8c260fac42846438c861c4267ec8cd13c62bb267dc8b7139e2bb267cc2a3033a0df267bc917065a257267ac911065a255a0c8c19101f2049a679c329064e23ea0b8c171062533c648880e101da21b229dc425085214ea677c389070a11c266bc55119ad33b64a7889712922bb2675c4650d8133a617789d105e1339e296872899cb06743ad43038606049a671c55b072133862ad858299bf014c0ed823698b308dc0e08234846308c42cf4303860608d21a5c34b05e12f3e6558c590c1a1f1a222cbcf0889337650d80150016004c4354cdb83420dda3a7c9ff0e9d18be313862f142600540058013002d3366101858a99af07642b542318406075c1184cd583360dda00fc231003e08d2669c4e10a7933460218041024d322e1958c8a999f10942158670880b10142018472999b0cbc19888fa99970e3c1c886c099931094214853e96fb014c01582368b8317045be4cc7831e0cf41bb4cc5853e0cec1ba4cc3854606741bd470f885610a438743518dbe14841a84cc183b2154423686b2869f1b7c1a7863f0e2131666558573073e1f1a3b9c773152624fa5e4c6370b3d2a4e197891e92970cfc63c477392962a4c51688f5133e298c3b98a5f18b226ec65d89f917921b442e88a51197e0c2c5facca119712f261858cbb13f21ccc3a08a67148e0cfc0d083770fd21e4c5e48cb88ee726044cf88f5145a2fd43688c5913761dcc4fc8cbf190f0a9418581a1190d32fe5238cbd894a28ea3b9c4b90bae291c3b98a50996b03cc1724bf591ea32d453387370e6a26ec523830b054a06841be8bf5168532ee2548a3a8ee726ec3b980d51973246c65bc32d12c11dce152830b03420df43f487bb0f2616dc64e805700a61fb441b87e70f460b444ef88c91712080c11881d912c20cb448d84ed02b213c43b9815c996b32d41528c5a976310f45d84cb58e0e196c47a8c5913761d2c185833f06ea1fa43c987bb097227e402d85bb193932ce07a8cb1866e2b22657c7b3042d2a4e5498ca6995b10d429f4cab8c0a153c2b54ca988b6138423a435186a21c4a653c32f12bd3296028812895272a4c63b474f80161d3a651c33f176931de19789528607080c07a830293cb26ac4f249dd80162772625c34706921d6a549cc771526312a650c0d509da32845e44c4b9896318464086d106161294254832f0662255c4ae894d11f617445e480d509da2564650c79115022e82549cc7712962a4c6254c9b8f821d9c64e4a9398c20a941858a9312ca1b442d38c9b0fd21e4c3dd8c9d00b6327e5f4898a99370c2c152833106fa065447f4c9583420df2549cc6118e2325418582a50cb60b4419783310da2169c64d87e90f261eec64e805b1526169c168830b1926130c2e588fb01aa048c5c480f504060bf4118829703ae08a463e82e4952712e45494c9d85a208dc11a81d704060b9417f80cb01ea049264dc37506fa0cdc19f819505f61ef448e87050e4a165c14c85f50ca9326617d82ff0306325e060810c992b0c2c152832f066212942548c9306fa1fa43c98c9513de244406a8b96992b2fd44a64c93834206544884c9186160a940d08bf506f531de39d8c77065e2572647ca811911323617e82ff052e07241144c41865e2512430c43d0ce2218c42d88610ece3102643cbf506f931de63b8c8699170cc44804c8981aa13b423a4c878e7e312263bcc7718c1321617e82ff1907))) (q (q (ReplayFast.packedGroup 6 0xc2407b8b650ea6015c3fa8235076e2fea6dcc3d112ca361c1a183410bae265c2a68c41133e182c15282090b4e163c1848d71113e261c4c6876315061e0c6dc82350ad219cc36b86d900ae100c5764d878bae265c2a68c41133e182c15283d112ca082436685a70b1e0c246ef86ab16f62a3c3e981a10ec61dfc3c18995046a16346c386729bbf0a942c78db90fd62b2c6eec9951baf12944c94db98bae265c2a68c41133e182c15283d112ca082436685a70b1e0c246b887630efe1e0c11a858d0ce6361c5b689949b6f1ccc3684da78b6a182c1cc8d7109d6377437e86ad17a9364e3998a8a9b1b31044cf85df0bb236dc4cd4d898b9a177c4cc863b133535ee36c86f69af31bdc37a840f09c620226b5c2a31b4d2ae61a283051b1a18ec1528ab8821f061408743d19aa60f444b5cd6f13210f461e8858f9b7223621e8c3d112d62b944cb86d10bba262c1cc85c5133215342d38d710b1e20844228ddb0ade032c5d8c1d71a55163e1e8896b1516248c36885dd13161d9c69d858e92d7327c4cd896b132e354c5d88db911b235e449183d10da2169c620899f1ae2364c18589951bae12bc422887b13221bd41cc86a70ad125ae6b5899b1af2248c6dc88d900b6251469580cb1b7223646bc8923065a0c9c4b588fe976336e446c8d7912460f443688c41133e182c6a78945132e261419681fb0bae0c2c47f8d2b13162b0c0ca80cb176135e66b883d110e2266436885e3131635fc4cb8c41133e182c2d38d7913222ea4421876507320b446ed80cb1a5608f46bd82ff020e264a6bcc4b7093e35e44508d8901c62f6a5eecbdd0df937761cc85b50786182c2b2846b1ae213ac535881d10362a0c43a85690d4e1bca6edcc41133e11cc4c984eb1b75376625789949baf0a9402d8c9a9bab03546a84dd1868e0d2457646078c0e37426e9c2a111722bb46e8c6d70de9373e31f863915d92b7656e86f69b9b2b3460243558fde1d9c1bb8355024d372e1bb8b83024d372656d86f69b8f00b401c824e9b8b00c401e824e968f10f42d78b469b87065c5584dc19aee248a60ec5cd0b452fa638e829b06d1163e47f832d12890f466dc88d91882267c6b88993183a266c3a187410e6626144ca89a103421b545f4898b07a20c2c491849f132213ac37b887b10ea21e43b3881b106e150429e851d023a163c6e1849908b2119c6e084749b8703d408381211b8335ec6d0c0cb1a55163e4508da11b5904761e6811d08e50f465f4898b1882267c60e899b0e66268436a8743130a36e446c8741132a06844c982e71ae2227c4c686cf093e26442758aa50dee0d24437887b10f22a543f78767106e0df42a0853d053a02a4385870d18961e2c6e189231b8201441e383d114da09444cc82030b1d37066e081289b87016c5cb8dc1824e033c07e4d1f8c160e642da8d2d023a347a6cbcd97106136fe30585b517bd30764c98c1d1aa536f66908cf2983b30746ddc4a5132930766dd89970d9e36e446c81a11882267c6b884a9093e262c4c8843d09d6321c42b892310622a0454d86fd0dee180c354894508e207c460e4dbb9882267c6dc88d91ae2182c2528995034212a424f898b132210f4275885715b61bf26dcc4ad13252f462d486c90c762f4261dc5a9187536de305899698eb06841528c749b6b34ac0eb856b10821bf26d9c5d115dd36c623d834515451eb656986fd054a0a9c150887b03ba1fbc3d68d670eed361e1e38d868a7f10f429f4c438cca310c36e87109b5f2b7c29f4dad878212a41df4da191420ef424b84ad11b20c2c183892312ca087c5c2457d98fe36842be4dab86d20bf26d4c4970b4130e661c89448b130f4c2c487fb952a1fea573cae71075369e0d1837c9b4b15743604c438886310a2b8c6ad0ae1368e35886a319d1368601e83ae9b3f178c3684d9d8e461c9428e83370a7e366e56f837a9b3310f42dd86709b2f2a0423a4d9595ce218a6c9c30b03420a9421e805b0ce6218c3b387c1045d2b2e0d08aca908f211c2c44d91950229aa5d9c0d5032e2eca3eac7650fa92c562b48b1508e1363e0ca84751032048a6c6c2a5068a1f445b04d8b8e762b926c4c0e301e22bf24b5c985061606544b58ac297631fa402d8bb09b0f12e44c54bdb85aa2f6a6c2c1d10496093c25980af00d5360e37186c09b0312242c24a8f96f62a3c1bd4d758e5a1b42641cc83159135c66b889910d8a35d26bfc5d90da135f63f48372846f16e402d8237175e049a6bdc1f303c62bf26bccd2b1aef07b44a24c5386160a946294d759882267a6b9ca89046935c64ce8d6f893e264a6b6c5570b4135ae0fd894497972f2c1be4021804201ca6b4c9650db626026b3c3431acb064c1bb4d6386f219cc6b0c7830fd52f8e36280d509ee2f8c6834d5d953a1bd26adc9011ab30cb44a34a9183421b341838aa506ee1aac5484d57852e0a643924c5b8d4611742c687530fea0eda5d8c7930251099e14981cf04cd2d6e1608b5a973b34ec3c987e9158505ce0ac815d02e601cc3b887789687080c5ce49cd997a291c276819701aa356c52f8b43130227346b0893e939b356c52f8309176229442eb89cd13f12ec627680d51ab2355a5a1ca471ab6297c276819701aa04445d8893f18b62d0c6ae8541087a27e42e585d714a2355c4108767024603d41688c8d1a5535862f185d913f2) (ReplayFast.packedGroup 6 0x6460d0837d0fda20dc3f487930fce2a6c275839b0322150456986f7080e1b5436b86d90eb2209c2934989932a127c4c886d1095229ac4c544cb8952262a0a2c99312d60a7405f89230952262c4c480cb11422614252899514d605144cb81f504a60b9435e8c1b09950516620899f131611ac05f892307a225942b28da7028a266c1a28d93134129ae05f89231882267c2ef85d91336369c4cb49d1908211ea4c4c58f12d6264c4c4898513a21e4409481a11b752746620899f1ae236ec45cca9b150213ac45c49898b1e25ac4c98c41133e35c4252899509d61e6c094879115022a6c45ccb2317d91e6e3cd858e914337542c748459bb22642402c08d00d5200e15387bf8c1e22e23cdc1971aa119ce2e584c2817f251405f8327130913e62e281bc89970b5416b8afc88df0c246d140bf817e327a1e5c1a1073713ac29e40bf817e264a113ca9b08f506f632588051802168c2af8297044d02fe05f8945054a266c151829f053a06f41e88965131e0f2c19b834513421ccc24f839b133216cc4c489970c462abc61686930d6a156420987270a6227821e5c49f079511b63898af30a790f2e05f8945054a266c151829f037a163c1e889651882267c4c8839b133208242528a9113290e6e2c7899100b60f444b28309113e161c68789970b720e64252899503420e6c3c887fd024e0f5c07c8780873731044cf899109d6265c2dc858f078635c444f8987131a2a0441e8ba114d6351406b80cf08b611b4308860903b229f20a2cc41133e2644275858f034235c455283770d5236443f340bf8b1e016c1e183d112ca0c241168c41133e35c44c3898d017e16ec2d985b9133626644cb8993094a26540d08d6f132213ac0a28acb0fca1f9c3f487ed151a2a043c98837024e04a42a080d7079610fc23889d10d621a8c177414587a2259419b83451a6e268205fcd6f045a0f444b28145068a26840de858f017e266c399833700b60f0c1848c41133e228444f8987131a264427c880310760e6c4cb846f13320efc10482350f7e2e344c984a5132a068427581270a7a03d428e84990d6e1c9a237cd351a6e0ef21cdc3d112ca0d144d081bd0b1e1ccc19b805b13120e644cc83d7076a20120a2c9930b1e016c1e88965061231044cf8987131a127c4c884a5132a06842758acb0fce1fa43f68a810f261eec41b8145024e08d42a0843f13a102fe05f896a85d71d2c36840bf8b1e02fc6488ddc85d307ec63f40bf8b1e016c1e889651882267c44f8987131a0cdc1a083450686268427c883b10c602fc3bc84411a4619c44ca86370e6a1ca42968992817f26344c3889f07a225942c7805b09f220ec40181bd061202fc11a87bf171a0bac1cd82e9024d0e6e2c783d112ca0c24089899308de36ea175c58f07a225941848b9705d306846ee41458b1e035c1cd8dda817f1e6c4c68987113e0f444b2858f00b613e44108803068a26841a1846b07860c241168c41133e35c4104820505d60ba44cc8439024a1e3c3ca876318a602fc3a981db16fa265c1eb83b51a6902fe22e80bf08ea132c27b814489f30d0c1a083090ece1f04427823518b206741758779024a10e606780d70ea506f62c783d112ca0c24620899f1ae2227c4c3898d0b4e06f44cc85cb0b7e17144c589971336016c30582a509f20d041a18b73132a12bc4c883990ce610e42208779108a1d9c3e0823518b2337c1758753019e0492422c399104221146a28d0309ca2bb2427c309109d19ce3398c5f07b52dce152805b0612068421e867310c6213e3b387c119fe049a27cc1bd133217144cd82a51882267c2df89970c16163c2e5898b00b6169c1e88965061235c444f8987131a213c11a8c5919be25145b987e70fd21fac54d87930f0619cc22089d1065a23fc0ca84f9023e03343ab4b738b1e06f44cc85c513360f444b282a506120dd2427c1bd133217144cd82a50b1e0f444b283090f761ede3f48374837b169c2c783d112ca0c2444f8987131a1b3410481bd133617742e8898b132e016c4c487b70fde1f5c3e08cc305de0bd4119823505960b3407c81db053e2a1a3dbc5a7037a266c2ee898b0ba2265c4c4854d0b1e016c1e8896504121b341848c41133e35c444f8987131a200c41d8845109e22242c589450c6e264c5b989a1180a1914320849f13220e645d4856f07b6180c30881db03b210d43db8235053a0a8c3478c550e8226523dbc3090f6e1eec54687e905ea330c5b24b738b1e31044cf873316e61c8c24f86d313221294552899496e7263c2988b730c3218a44f049898a9a163c02d83d112ca0824366898f113e261c4c68337068a268439987d31076213c2c589450c6e1c9439489890c52264c5b9c51d131e22842968533132a0ab40d08cad0d1d1f4e1a1834106121f5c3e08233046a076c0ec82a316ca1de460f82f2837b0f444b282090b4e163c18482a50fa6262c02d82350f6e1eec5468a950fd2216c0de89a117f61abc5bd833713262dcc31b8d991b752fee2c783d112ca0c2415285a704121f4c4c5805b046a1edc5468a95037a26843dd87e90d9a162c31b899316e60cdc1ba4b738b1e0df40d089950e6a339a3e9c2a507a2259410486cd0b4e163c1848c41133e35c444f8987131a0f0c2eb89970c1615345b981db03b2361c1a08db90fa621dc5fd82f30d561bd25fdc2090d9a)) (q (ReplayFast.packedGroup 6 0x5a1b6c36d0f3712a43cd4c9f928e317e183894298b326f41838982988301240268250987307b44a14c298d86182c2a685a90ad5306e0f688d497f7365c29e4b238d9230ea1b6c36d0f3f12a4474436d9646178c14e825300c6092c3cf84a90da20db45be8bfb0e6628f25fdc04d136e284c530830712fa086410e8c131592005c082809a96fb1cdc3a18a6086db178c368829d04a612e42548b230966018c1258b7d06da2f464d78743146d2ede4d8874314852e364d6874314510db61b68371060e28ec4e588b31402288451889750daa1b142758219043e34ac37b8add109a28d406580e110de21ec43a851f0a421b244878acd0f4e206c388815d08e60a0c320809f081a2bb25c0c0e11a152df639d8a369647178c32d8b230e0e2dcc31284a91901189631286d096e712a4193895496bf1b146834b239b3e2c8c5aec4a914792c8e2f1829d04a6018c125879f0e6e12a42598a03164626ba59bc31f128d2c8e1838b2312e92cae19688fc9647013410c821d182634ac04d8ac9020a03cc19687fe963f10cc218872295fb0c9c4ab47bf854e056437c81410f7d2a4646a831f003929ae2f1806904a527761c4838508f1267e21487530eae208c293833f06220de413e809f0eb51e7e2f1806704a51b863be879f15da050c3708312933b06841858b9682fb05f4086425b9012096c3ad499b85922dec5af86f6932f0b6c11182fe931b1b54364863b08f62164437836d1701262e27586f6871b0b6c1c640af849602bc12748ff90e2087c2e6859b11fe21143408250931313cc56e49878daa2fda4c2c2dd05f60a6c38e82ff018e23fc5ae865692d70b745db48ff8d7a157417d871d0cad228610f85cd183a167c24b86bd05fd227e2ab81f703ca0e342d048458092087c2e68c19183a168435a86bd0abe0bfc17d8ccb03060a6c02f809a8f931734438821f18320b4417f82fb0096060c3e48845092e30742d0871d05361ad42af8abd0136332c5ad805f14d9211610f82d105fe012c2e68ae9097e04d41de8b2b0b4207cc0f186b519951f2610f82d105fe041c06087ad9a561e6e0f689548c4b12e43a54617921627722c7ca170c4a185c4e944ef8b9e0eec2d144e78dd233aa265cbeb0de511de36b86090de90f4623b86ad0ad10af615e82af06a6026c1e7c10106010f1e2738d7a86871ecc3ad427f850609fc2c543418b7a343a0c8c41d075d051629687390e45045e00e899c822b2dec10486af0b1502fe54d8a8108e21aa437d401d87a225942c7801d060e354a051c2e5005a01aa00ec1910d9e06440a28051017e248c620899f022e00744c287431336182c4a2899705662cda00ec117032231044cf801d0daa05142c783d112ca35c444f8987131a0d1408a87e510de2d8466d80a306ee1bdc4ca8845031e103c27287411ba6266a08ac01d07a225941a281170d9631044cf86d5028a014405f89231ae2261c4c68a8d159a301438885ed06820a745b087e715022a6c37b840f09921d6441381150406093c05f8dc0822b0f444b2801d0d9605142c78c41133e0bd417780f9022a1ac44c9852517da29aa1a0c14500a202fc4918d7704a5045e1e88965003a1b2c620899f0daa051402880bf1246163c6b886f510de2a341a0829d04a2080c1a18985068a36c408b82f4868731044cf81911ae2007436a86f510f220dc3a28743132a266c4c9849f1322132c21e8c41133e1e6c42b43419882267c0c88d71003a1b5437a887b0fde05141e8896516c226143a28743132a266c6b7899109d6264c45084a91a5a262c1e683cf17b90bce14e8250832302fc491801d1882267c36a83d112ca06444c283450d960bcc56687111b121b42179c01d07a225940c88985068a051402880bf1246163c3f2881710de2d8466d837705e60a744ca88450232094c25c8ddb13160e6461c4191803a051402880bf1246064443782f3163e2512179cc41133e1b5405f89231ae2363437a4191817e248c43889991882267c00e86d5028a35c454a86d10b4e177c2ec8d8d0bc636244cd899713162f441e38d4a803b268400e89850e6e264c2528988803b37740c8829d028a014405f89230b1e0f444b28c41133e35c444f898d034200741658d93133625140f6832d04a623fc2d385d91b1a178c279899713162fbc02a87ac803b26344c3889f1ae231044cf83d112ca02fc0c88145014a163c0d082f3053a0144491801d0f920d041a184ef0ef221ec43c87710f4e20dc6c9899b128a07b4196825311fe178c279898b02ba015427880728f9331044cf858f034235c41bb87e7132622e453542f38f9e2a3454d87e509de0dda00ec145003a163c0d08191014a02fc1e88965113e2634179887b10f21fbc41b8d6706ee0d043bb869b0f9225ac2a0843d055125ae620899f09d625aa179c29d05e625aa277c34106861ddc3e48a9109c613bc6e982a895231ddc3e486f70dfa1b643df82a885e7163c0a2811500a202fc49183d112ca31044cf8d7109d61bdc37e869f1b1a30a41794191828a02fc2c783d112ca31044cf8d71131a06443f287e70fda2a345408a9b106e375c4ca81a11ade264427588b90dee2d2c2a080d7022a1a7c35482f1014e11c41a08343079a1a6a0c8c58f192a37720a2cdd7132631044cf8d4f130a26542c7814507a225946b88987131a0644535c49f1321) (ReplayFast.packedGroup 6 0x3c401984c30a8a1c8c32a83fd0bf2151e23486c08a8b151c2a280b481871b8c07180c309861b042b185f90bee1c8c2a187049c230b446f28ac9182a061464b4e0f80921b446ff8a3b093e28b4706c9cd1971358e0d0843d1ac5382e02486d11bfe0cac194891b139a38265168e07893e28ea702c04b009a0c02701c4f7103e1aa46a1c6fb10ea206c41f8d429c03124c3914dff9bfe211e63088f48cd7211c3354ba98d8e2ea26ffc049151623c46bf88ed0c1621c447786d10b4e0db44708dc111d636ec6f388e69b771b0c2758dbb1751370625288e880930db439687370e661cd402488e111ea236c47888eb1bfa10f4279819b0a8220c454d8dc11bce1b144734dfd96e623425ffc46317fe37ee0f181f3071d2b6e279819b15b537de17b849898232a0454d8c109be713ac5ee86f906e221e441b88569bcf127c4744da79b4e1bd26ddc8410df13616025804d05fd242e21e8df291871b0c30586f510ea20fc5d4843d1be6217e48681f1893e243a08dc6db1215012636787350e6e1cb41b688c30092300c6918de710be26c40f8811b1a4326b4577c49f135d046e17282d3003a1b6c35e843d0d8a13ac68f8dbb136621d443c8581103620dc1c98857023611ca0f8c43d01962bbc4d686c503e220c46908d5a95df03c407180ef091221744808d851be6160430589b290bf0c1c4bb843d034237dc4bc80bf05ca032c6fc897301e2038c2448aef10bd37e60d086c510ae22e441840bf8d7a0b5c16a85810afe217c1c983ad0c0625cc36284eb10ae02fc4184df78c1610f41838df311fa0cb462f4df585ae03841724df3832e13cc56dc54115b61be26f3c1ed193d348e4c083071375300e4d3830712d9012638382d10092075c0f181f303ea07b46f982ff00961ffc08380c7077a379c6018d229be707b40f981e30e6a013410f8dad0ffe37cc261810708ce2b2438f84989be7078c0f981ed0ffe1c1c24f84631a46087c0f681f503c6075c601cc031217242c361895898070b4436986db0d8200742b1835d0bfe2b240be8898921725646f5895a80930b441728c030f92242c24f80f100920864426404995d20124127490b8e6a130c16882e51806379439987371a9e242c19680ed058a08643ff42c5849602bc1624de5843a0d8c17d490b8e6a130c16882e5180603cc6e3821d1215353e1ae8de5092a2b22485c0050e6a1cdc396801d066a378c6a781091602242c04d4d4f85a21cd43968ac9165a304c580890b93d2286c5038d271215300e39a800d01c6030c06084c315921f2438f8dad0931230e39a87330e0e0db46a78cff1486230c509830712fa0b446018a4d03ea0b940658df1098628a436288b910620f2c28e8df31bea005c083846709321f246d64df585a207d417287330e6e1cb4076802d00761f2412985851bca09cc19a4df384321bf40578c129be3230c24f80e301e22f6c00b4c038e66300c514849f146d36e618f895c98070b4439989f50e6a290c3838cff1a9e11ac2618db914aa087c60188a09b7313ac36182d10e66161c6f7887510660f2c28e8de51b7137be2d5854d0732206c41f8ba10ade032c6f6c1d705c937ae3058d4d185137a6125802f04a1379e399821f0b4616844c2865311fd3796375835d05b230d417d82fd043a124432a84cb8bf21b020f8c4eb15022a6c5d08473099626cc1c986030b0a07c44a34de3856a017c5c9c1ef04a51bf616d8b928df31bf434b86f880c7018c1d383e29bc3087c17f4ddf872610d402883e282fb03140be4ddd843e167c6edc2fb05fe37660c18be89baf1b241a386450e2137560828b2c9ba707dc129436d89520db44744bfb833613b45fd4b1b83ea2c6a6e0c6f70db62a426ddc2e505a636e637b8da78db600725b9c32d11a90db61b684a916e626ba6d1c31f12ad1e6e18f895486db12a41b6879a90b31b0c305885893a31b0c4e84d978f4e05ca6c8c31f12a5354e4868c69865a254a3cdc4b314410db63cd836d1aa61f246344d0f865a2552634c4a9097228c42f186d1034231a451d84eb0d8a0b4445a83c1146a343c69580cb11721f9c3c8883106f2215c19b843505fa0bec07a80c104320484426805100760f8a687c1d703ea343c5194c698e5a28f4191801d0f921b7c19f8c691469207e36280d509ee207c23a4d8d81aa13dc5e84d898d8a1bdc27b8cf498d331a41bc4d87867e0c8c00e479b8bc61e6c3684d7b866223f26bbca470e76290a6b8c36f15b935be17280ef0dee30be27988d097a31b14617479b89520db42f188e917a228dc6a984b90e76364c25982d1146228ec51e8a2103421b5436284eb0f3628cc0fa82e501961bdc45c88750fce1e4440d837908e60cdc1c98ac90b0a03d4342812100a2094a3cdc4a9146e1cec51d84b9146213ac3628d93147a1b545e881a105a228041e1822d0f360b9406586f715ba22e443a85210fce1e44418881b06f215042398337068e0e8456480f50242029c34d4d53860e354625489749a9f351439d8d9314cd351652f872d14c134de19889169a6b28b439d8a289a47258439689629a1f16a42a6860b0d86343c0658db49a1f182c6148843107e1d9443a84ca93a3182c4e88c289a17342c3a1873f14bd342e4db873b137533fe5be89bd0e6626da675c7410e8a26da673ca550e8626d2661c6090c22203a656c85d0e86)))) (q (q (q (ReplayFast.packedGroup 6 0x41c17f821f077e1a0428e81810796032441880cb1171125e1c985808237125c19b86fd0daa2a2c3a085df00920db41688ac91b0a0bec6198107043e046c4468685140e2114436468585a2361439d87fd09d60b446c286c50bbe07cc2fd8d2b0d0a2d6c01d86f70b0a21d46f78a0a911b0b446c285df13d21fdc422cb5b0bf51f660bf8368892f2a2c3a0849706da01245f089570bbe028c1688b31056e07b418f85fb049621b4035821d020e022c6d544978daa1b142758b750daa1b1454587410cb601241b684970c6e22843ec8007001a004416e8467020e0efc24c851d03021c4c06486a30d92032c6738bfb1a211f662ef830d151601241b680a30daa1cec2ef865b0fb232b458385fa8fb30b446c284eb0d8a06843ec87fd87f6332c1fc86ef063e1ffa3ecc5fb053a2d4208dc30d0bbe0db450788bf05a2028c3ec883908b2046c2fd40a385a2028a24bc30d0daa2a2c2ef804906da1c54388851d0d461b2424b88a1117e0b441df86810fb2028e0f18219015e028a3ecc83903e634ac6c68d308d03119c08384988bf707cc3fe44978d92177c3408c41092e0b443ec821d043219642fd85f90d82119c41c8dfb0ffb34ac3edc02d04a51f66168824b04a20bfc01781e3020e20e224bca6d043e0b4417f8107092e211221fc43f03461502186c7fd05ce012447b8a8b0e7623d436a874111d62f8446d888d06da08b4168830d0fb21f6c6d38d4f11022a6c60d8d2b1ade1b14473849f01c603c45ed88689adf1bdc6b784eb11cd36d636184771af1369e16888e5111a222c471833718961bf456482fb013a087404d8109020a130c4348d8983e603c46954d4f8e7623d436a874111d6238446e888d11c623a424f88e70d8a13ac37b88751036353c69580cb174211cc5f68ca911da0e5435188a30f8e1c4432088ee9a9f0b440f181f303ea21a447681071bde0bfc10f88ee8ffb012447b8a8b0e7623d436a874111d62f8446d836d11c2223432d88d7068a1b2c3fe88ef114623b43618de711ce0e642758d390dee30444378875106222043ee881b0e2211c435888d511ba0c7c196801d11a22d5c0cd85f3050e150421b86469147177c0fa8c7f0aae1a1433b86210b02094c2ce8031077a127c1d747fd809223dc5f088db15161cec47a874111d60db42ef85870ffa23b40fa8d1f1bce161c46b86cb068a1b5447386c509d61bdc4378acd180a1c446eb851f0a4219044514d1f84a6093c1588685168a08aa451c1f50bbe228c578c02d0062230e57882e49147237444588e30bbe01ac04e808d015e2bb41158401075e36ca3fec36d009223dc46b86cb17c2236c1a28a8b0e7623d436a874111d6238446e888b11c6177c2d586c311d2127c47383991b7613ac3088609182223543fe8881166230146eb805118aa10fc1ed439d872e0e7453e489d91462274183888c917726ac472830712e1215e1cc86c70add028e051824e848b0bfc0c182fa82370efc5ad81091866061c24c40c393660c1c4bc407f95022e8a024cd930236030c52f832b0092030c08d8a5f10e237fc1b689b7060e01fc4be411b818637fc0248d7f06da091442b811b1b2626dc52189f5060e25f44388a5505a21b0c4ae81ed063e34ac00e8cf71be22fe42798a291bde21d242bc0c31b260c9c4ae42458186090e6c984a5146d046e6c98a4c818737fc0248d7f06da21c41228243018626cc1838979023612946bf8a32823727c451f843d0342046c2618857160a34aa42bc8bb01c603c45ed88288237196c24f8d4f144a007436284eb10ae1b6c6e440c38486091402486d10b4e21c432d8dff06da1b0c305811b094a127c58a8d4f003a1b6c46188a7137e27cc4f789a713d6030c2a681a109d60cdc37a8df31b6a350c56e886f10f621d406583a1129a1f7454a87ef0f4e206c5f28ca9065a0de435886a308ba241c332831102ba062c2c581c5133d230e00e86db0c16230c5208a23175221046c448c3803a1b6c68f8a2718d2230a58ac60b0d86300c123854509d6347c1cc86a70d522c5208dc245048601246d38dff06da384c257860b10e21b446bf82d11c0634ac0eb823d03da0bec1ae811b0039380e168865b1c2203bc07180f106ca325c17f821910561fdc485886c9b4f0db44f68dff00920914510860b0d861b442d38871073228d45d48e03107e243c43a8c5f8642369a56bc915065a256a42fc9b5060e25ea121c24500921b442d38dff06da090c42f84af094a0c9c194831d003a27b448786db0c161b0c56b86fb09ee254a56bc60b0d8621d44a9883f10360e6406a83d090bf090c56b8afd0c161b442d3887112160ca448a8dbb10bd090e6bf832712b101fe03f84a5093e090c12042459bfe382c707824518920cbc62f4e13935e0c1c4ba454592ee0c1c4d8424792e60c1c4d642418dc61c9c391829b04810916371804910e2196c1b682d100fe3794252849f04861c8c120c65507e60ff42fa82408487127c25282d10dc621c46bf84950a62123c17f86c10432158c1f985f704830cc4289870481870b446f28ac9092a305203fc6e3163e21c43688d7f05a20cbc06182e5066208f412281e303e6091c17d82ff06ca012c0868c13018e1b042b183f307fa17e403f87230a8a14d2061c2d11bca1b8c58f88710da235fc7088365192e0bfc02682190486090460980c31996) (ReplayFast.packedGroup 6 0x340e32d8cf90b6a24da67ec61b0c5a005267cccf90b6e16ec4f84cf9949a16e44fa4ceb8c1615ca674c4ad097e0ef2673c95f0e6a258a656c6950d3e1bd264fc9bd0e6a26c2645ca65148a1ce452e492794a61ccc526434d869a249a626c0cf189931be1d686be98cf1a4420b868a98bf0efc24c4c5b8c921a3a62cc05b12d9315635a8726988702dc07e4c418efa1e3407e4c3999b637343f247cd8daa11dc23d86f70c22138c5764295848a0bec0ea829506d11ea666583fb07f21bba220c6210c2a33720d2c7a9034910e63e682f0840f16ec152805b06160dec5df87e90412081c10287930f5604a409380d708722d943fa84411a19306e70686d09823079c0fc886a98172d545bd4c03824e1f3417a4bbf977e08d23e9c2090d9a016c3e982090d9a016c3eb87c116f60bd45b882350596076c151829f16c92f261018bc897f718a430c8cdc97b7019409c47bf8db61efa05fc2d1017d2ef62128c4287130e245ed4ae981aa2ba231ac30b177918c631883f30c6927764ee8d4897e31b1c6f74bdb8d5a316a430c5bb10c12f3e1848ce895d31b145744bb78d8a350a5d4c6c7179d266e182899a873b0e141ce4ba78852319a1e8c6c707a12e862d58dba971b10ac6e74b818d8636fa237c38908dd04563668114951f0c145474b75885231525b4c6c31bd52d9e3628c1091731b1445c4b0f943a33f246fc89311bd1ff66c28b0e8ed31ff43b4489f8b86227a2f5c00f0bd52c6e2ed8b1a89f31ccc27c4b518db234e2429c30b19f1203615a88528cf319e440644778d8611da59bc5ab1751018e2ed8062818704440614781808e1e0258acceb176d18be0778d088c3b187431746518dce1942583c95117e127864c789e093a7285c4e9404f809e36b238bc04f0e2d0f0602783c0877f013c1df4af1839e08a2574c4f71b1d2b1e18f8962958701845b4828d84a60a341154a7d81e20b924cdc6db0672266a4d2cab514cd233e30186f891630c2c56148a39456117c51c489d8a9a16ac2b5488d85ba219a42fc8c700ce017c1df868110cd214e0f7885287bb0f7424c47fd8bb62d9a380c5c31ad91a1607a81208cb309ac13d45fb9b0a2ba22bec5570b3a31bc1f985f50af90ef602783bc8a8b02bc035824e86b30b6410e835905f50c3602f82528187028c1b68c03061a1964438885f0b5e35fc06187fd0a8a10f4709849f048e2c545d98d23066217ea32cc89d014601241b68659001207cc34280c30bb21c043a5802d05ca1af42c0876900620eac2528253077a0a34115859d0afe203613985f50c6500b6004802d1b8e00ec1298581051a155c11547018e0207cc60585850d7a00ec172468581460c34024836d18062034691873d0a8a10f44468bb30d0a091a446cd7b060e322a422c0d517452036378874b0ffb1294709465981460c340248c5906da300c32c89670d962114691874b101a030c30586c3166e00741a687fd10ba1b0c30584af048e0e6468a85fb1bea317c0eb8875107e2e9a3fec6d50dea21bc5668c790ffa1c42406c04918b2028c186836d0bb207d459b888d0bf6348c4b3801d069a12bc123880d0d8a217c6838895967631e2446cdf510ba0b542ad82e50b0215fc07789a4908b0db402480a30cb231223fec85f0c6e17342af821b0b3d19661868c59060e19643fe8c710e951ff6601873d1a461ff40618845095e091a422c5d9060e300c23586c5101a217c2d7898d0c0616144a18393063e0cb400e8d150bf520362ab8d328ffb1b541838969113625bc2da860b0d8611ec43a881b107e12bc1238ba707320f440138d391a0615a46a180cf0aa213d453e4659860e30e2186c97d060e26da051c04906da2f84545873b0e820c34051889d1806316469185450d0a091c3fe865901851ff62ef81f51146347c57885df00d60234057822b0ab636cc2bf8621075d196627586c50daa1bdc43a881b1742035432c4685893e384a32cc5fb065a327a2fdc8fd060e24022f5c01117b5028e08d830d15161d045f085df00920db405184c31b121cec51d82d11b0a0ef42ef87410e7617ec69581f503da196419086850bd60fc42308501076212322f5c01d0db634ac16887fd09be11f440685eb12ae251c0d0888d12c621142128add0dee21bc4f689cb146a22cc5668dd718cd223636d81a10a8220c454d86f7108b1b0c519480d8dde073436047fd8ffa20343778ac7199520361f983fb0762118c24647fd8d76158c24686ed87e60ec2342c21f1bb6168a32ccd850bbe1f2419a868508c61bb43fe848d07620fcc20d84130cb11ff63fe85168ddb0ff437681cd15751ff61f98895082a19660e686c106320bec10e82390cb21a32342c38b07de0fe41c78517091917ee071884c82370c3454587410e762f842ef865b00920db424f811b145e34d45c68a23116227fc36a81a105a2028c2fd887308ce041c17f82fd043e0cdc1df8a270d021b2428e818108da2e04064411b861a2a2c3a0873b17c2177c32d804906da046c5338d771376232c50d80a305a206842fd886b08ce041c17f82fd043e0cdc1df8a590d021b2428e81810192032c070891b09da11b434b86a917f517ee16885df0bf5046e1868a8b0e821cec5f085df00920db408d8a1f119e26f416880a30d0a17ee0f985fb1a560adc5ad80ed18660d6c19a46859492233c362880d08ce)) (q (ReplayFast.packedGroup 6 0x75458d826d00d6092230ec2d1036a24bc0fa82e501d2039c06f83350fc608642ad81d505fe09b4096824888471b0c15c8d330c161bd443a883f0c3a108c50785a90a9a15a450b863d13fe0e646bb89e88c7b06d4497849f01d6038c07885eb0fc5108e2118a168c3b1b0c15c8d330c161bd443a883f0c7a1874507463d857234cc5d88b688c3b0b440da892f085e10cc10f8c190b4a169c2a58ded0ad511a605c8a86884706d4497821f0b9a30621a1c60f0df106d60da8a16842f0a941ba42078686085a0dac1b505720fd41fb83ed162226ac1528207141e108c50d83310e7a1cb41918617140e287c4c7819b067e2bd463c44238a32108c3628d388847263c2118a0b0de20ae41038a0f162226ac0da822d07ea026404b83f70c3a281c39a8a1f0dde0da455c89710d9e11a230ec951040e283c15c8b1113560a941fa83f707da0cb430b84f303362fe44cd887b12e21fbc458837911ca0cdc56481031405108e15c8207141e16c458889ab054a06d4455842307ea0fdc1f6860b0d86342450f8735140e14644c786db16d21bd45ef895103ae076c43d8877088610ec19687ef0f4e1e0c30b866d09e6066c31e899b06f205cc6d089708a330c7c4a8420785722c444d582a507ea0fdc1f6851b141616dc4a8832d065e0c7c30b8a1b131e182c36186db0dea2f7c43d87ef1162239425f89e9087a35220dac1b510c2281a0dacb11135606d44b8861d068a0ae41f683f507ee358430b89c31156108c25e88e5032a12e425789e9040e27fa0dacd6105722c444d582a5153e025c047842d08621b4416885a71ada23940da8861140e12bc25c854913d2146402d86ff06462c7c6a1486190c2280a6b6c3ed07ea0fdc30b82b9097a12dc25f8a0713fe27a40cd84ed15cf10f457385409a9f075c5e5486185722c444d582a5153e10c4219849f13fe12a425689e911ca16ec02d8c9103420cdc4308729143e0d1438689711a9e14fa6b0c32d12a1353e64d883a9a9312f45034b4f8d8a0e643058471169e1bca54fca03095a23941858a13962226aa0e3c551038d1a266b086708a3716fc28d461d9ae6287a15cca13142e10cc216861d0d1226ac3a1868f05722542344ca170c3a284c21684330d12177c6b6468986d61a246c48a1a8d1324bc50b8a13153e25c434487410e66281c50f83450daa352450b8d4f13d212cc25f89ff154a23926a7c6d51ade282c50b89c31156108c6a74689953e24bc50b8689140e12945014689942e284c219842d0c3a1a242ee89e906d635bc50589c31156108c6b98a1f0daa353a6b9c099012e10c42198729163e1bac1b34a9f9a66285c4978d491ade282c30e8a13138622ac211842d0866363c4f485b9153e171460c868d0d12080c14e8741140e33044ff84b711ca016c6b98c949b1f285c6bbc4a914052a7e6b78a0b125e34cc50b8a13138622ac2118a9f0e82281c6a7ccc11a712a7e50b8d491ade282c361842d0c3a10cc509868f153e023c04c836b05860a744978a0f0b5a0b446bb88e500b60c7c6a1ca1f06d6026404b898f06d20cfc17d8375040635ca54fc08f01320dac1618d330de20fd41fb843107da10cc3948c35066e09bc1968d430c2e281c279819b153d35261b58d6f1416285c50989c31156108c6a485df0bba24bc4f4830b060a23944b88d89143634cc6a74d89942e18745098099011e10b4219873b0d1e0cbc1614d77925e34cc50b8d6f1416270c45584231a9f12dc25e89ff1982281a6a4ca17142610cc216861d0d1a35246a7892e9adf023c30e8a13085a10cc50b85d10d1a026434487431ade0b0c49789ab0e82281c39d8a1b0e66146c50783f5012e0fdc1f68aaf03f61ad435e82e5063e0cb46c0898f06d2185c4ff846909e61b144cd89709adf284c50b8433085a18742e88d6d8d1a353e15b89509a6b03fc17f457b867233521efc48d0af600f41ef83b097f708241764b11864e25421a6c2c90699187650b8a130c3a282c311895088d3146c1fa809905a22b2417d82290022156c0e485810d820b94244849108d118764a88d3514260fd430e83f517f6180c04c809707ee10b421883ed086609dc1398b11143e1ccc3948b1f0d221bac2e285dd141e27a46a18a07065a0c9c30b89ab06ce13cc69586f91742032c43d89ff0ece12dc4ce88e49a87026404b808f085a10c41968327097a0d9c0da8d2b0a92121c28c4b118d8610b42198b11140e1d0434885c50bba283c4f4847b10ea20fc59b84af13fd2c46361847b10f621d43f7883f1a862c443a189ab07ea0fdc1f6832d063e185c4c7819b067e0ddc6a4ca03061612b44724d438b8a177450789e9166e34e64ff849f140534d63018a1307ea24bc4a886230c3a2fec15b8a0b0d86285c2ef8b110e66287c23d887b0fde0adc2ef8b110e8626ac3998a1f0e82281c1fa83f707da0c7c196898f0c2e0cfc66a8a03095a028a699c3f507ee10c41f684330db61b544f08c35143d34c6217809908661af416882d50b3a08aa28dc42f0866146a691cb61153a11ea68fc0ed0fc5344635d849895a3156c0f28ad0975f09141ac809a910712e425283bc8d4b1b143618a2485eb220c62842ed85ea1a94176412580b608d45d781249a1b220438846af8d5e1a8417742918522195a657ccaf1895342631d88589a0f293c52e860b14c5202e0f4862d1015) (ReplayFast.packedGroup 6 0x1b5451d425f8fba1acc18983150a9e0cec3e1825e8a7b1d6c625829f06f5064e0c9853c8abb0b442ae821f13d22e145f4c0ff025e2f565ad82e48abb2be42ae4baf8646298a2aec55d175e2ec651584a114712ebe168846b0982040c5c282fd044a088c59a82e500da0da40bdc31f12bd01b6045817b027200bc0364b3581be03a44334a7381ce0c841728369005e2eba4f1c32d12bd15762ae8bd5095a28c461f84b7097e29cc46689e3143a25044fd8a2f14ce2cd45298cc10db62b1c00e4b358682258a539cce9187e12dc2568a73144212fc25688b31402272c4998bb113d929ce2e286d114e630fc1688d850aae167431b867718fe2cd40ff8393071603fc56483371442243c51d84ed0daa2d9c6864bd5895a28c42568a3d097e12b44f684b7095a288425f8ce9096e15f42568c81116628044e58933176328ec5b1ca330daa33022aec4b719d212fc25682d102a2039c1988321065a04cc00e8b630b8a2ec467a855d119a278c50e894113f628bc5298a670db633025d8ca730da234ac1688d850aae07fc2ce87a901fe2b2409c8be9175f022c0364b638afa28c44b1855d8dbe22cc50089cb126627b45108a3b198228ca148c5a10b46157414849e9843e33a42e689e88afb16fc2be413382662d8a072c0dd01ca21325b1c1ad085d06062338107019206043404b5b83c607cc433417182e234fa127c69f0d2a093a59ec1a10d3e1a542758aa50e162b7259cc21f05a2157c0f1829494e7157c53947fd80221ff258fc0e301e2332a58dc9af14070c2c49947018d7a087c5018700962f1b9c37480149623194c1b1872a840f01141034b0d85ee1ca257ac10116590af610f82bc83fb0eb40fe8582835706c40d5809a95a3299c3658980957b299c3648a58953f257c314861913a52a1e37485310e450d9e0c3836694f310340128172931706b404d425b8d3e1a544c54257881a009412d875704ae09745764a758dd20ea2539c2230b4129a604d84ff186510ce6c284ff086527fe4ff86fe8f5f032c3d74a1f9b0a13fc17d82fd044a040404d4a1b8a6a1caa50bc2a51b31284e351869514d1283e5fe86c90d9625ea505ca3d0d9625d2503c8f70d96235a501c5c30ed127fe1cc8bd493d316842d186bd05fe0bec07f829b11fd278654d885486670ccc4af49c39a2621524d5ca3d0d9228d24c7c8f70d9223ba3d7c4eb17a11e763d7879d10cd25c653c84fe8e2f169438b859e871b1af410f85a11bd20e32452c6e711491c0610f838d0e01254637483a90b0124be23386c0871b0b741c648e587262cd245dc00b0026005442648ab8026002c00a886c87530eb41d483ff002600541c5489f8ab61b02446c3a90c5a161243bc64b0289218616c8b168ffb088c2fd47e38dd60b6436047af85b62232299c4ff0e4e1c9429987638c9e026a37fc69f0d2a1e62377cd5704511a2664f87450e6e2922336ca2f0e5a28b231ec29d06e518ce325859e8c3b187451a4625834236bc1bb461d8d9a25d230bc51d15b9183634f869517ed018e0318bae8c0b018c586451b80c633f215ec063057914660318b628a1b018c5ad400b80c6002a009c06300250056031801486a7018c1a944ff80c6304a1afc06306bd10ce0318b388863018c53a42ad80c60ab2217c0630ff910b60318abc8137018c04d442380c629ca1fbc80d167a219a1f0c5c307c10fd627f850d13a50fb610f896b1142173416c835911fe09b21f0c557113e1da42a242f38b9a16fc49b42c589ae1b0215cc763046509b66d482fe84d332fc531424f95ba1bdc3858aa283bb127c51641b58ece1fbc17f82fb01ea0cdc093837b00a20bca09bc2d905fd02f652b85df14a9018e0318a1b065e254204cc68906f5025e15382a10c0a18345ba408f8f66312a035c6db16d1018e509895107ea285c031897100d6282c36182b90c160dac378865b085e026404b843108660c7c4c783670db61bd44378a8d011e283c4388c1d0b9a080c2ce86b50e5609b450f408f80c625c418f898f06721b6c164806b14161b0c15c860b0dea21bc3ee8311062621d441f81b5138622ac2a685a918521b342b486b30056070c05e800380061ebc0ee406b86d61bc415c865b07ea026404b808f086210cc50b85d900c609a40fa802d058a0c7c1b383ed049e04dc035862507c21cac35a858087db0fd42ec81f5005a146c04c83ed04560744568858104e6122412983e1075d0b1628d83f50bb20ae432d809907ee0fb431982c515a208aa1fac1b5125d09a61348a0b142e06d449781f50bb20b9435e82d505ae34c43b487e284d314644c786db012e018c04c836b06ce25c415c86f1036a24bc32d842f086210cc361860b0dea21bc5468acd142e09a43958a1f1296283c60e8871040609b63a584bd11760d32134c1b5125e0ae428c898f0db6285c21784330d6a1ae417281d716d2283c2e6859c80c70fd41fb83ed00c614644f040638de20dac18784231416187447282d1036a24bc0fa82e5057210bc1fa83f7085a0fb4134821904da185c31e87e300c603c44f489ff1a4e280c50384a5142d18f621784310d02280a136cdf51a3d09a61b5861d05a206d449781f505ca02641fb82ff018209b419680ed04d2201c3f1426d85a206d449781f505ca0dac19a826d1b8e176450b426d85a206d449781f505ca023c3f180f30ab6))) (q (q (ReplayFast.packedGroup 6 0x28e4386886f10ea21e461982fb0dfa0d6454a881b106e10c4101821f0f3a31342a0809d14ae006462587570fbe15542c8858b078a0eda607cc6d03420c2c50a89db118a298c36a84eb0d8a11b428f8521181e2152630c01f0fe231846b7c33f1adb257c6b0c31f022d3526076886a98c323cc5318c078daa2a9259dcb3b0de5100e190811681b71d7c40a86c509d61b543fd854108062bb422386090732036c37944038d8a18442018c068fe3318463947b58a4a1fc43da4d4786622442630cc61003e06841978323194e007436f833f199a13b440883070616046c5f54af383e6078c00b411b92aa247c08d836d0f9225744a6895b17722bcc628481189da035419f81a110222ed2601c2d105ca07cc0f18b5b0f3a041c233896b0fb3032414b87d897d7030c4904811814e190e3f68837034220443214bc581c203b400b481391f20c9448f40a78fd21fb43c98837014e04a21bdc2a708862f141bd48118a42064c23688310dbb2a042b846438a821fec3f287e70fd22b3454087930c851a5e0218041008a300a321ccd10e2a04a42398571080a0e141e68b4b0c8515c634b8bea8807100c20385708c87111c40988110f8e1ddc36e86429a872b7c1bb4a7981aa0c2c3c887930f462a043f4815d08e60ddc428885314f134e6206817299070304641896a98c3007c6304c6d803e23ca46cc33f06462362307c60f17191c062ab87011bb9050e0a185f318d92d2e3888b4b0e2534ce4888c9319c713dc6994b5580a604a253bc33f003913a63bf8794855329dc154443b89d210ec2a04b4b8a422e322acc5590afd2c3e2908b54803f007c18a4ac7958e26821d3c5d70b0a15fc1d38ce295870a8c14f8b0e803f007c5788a4494e71af4172418180120602250c2d701be0b920c0c5d91585007e250801f1456021e2568a20803f021c4ee801f010e29cc0888181068a12b467e84eb0d8a00a43e58b4b1a1b343c4874b4b8daa1b14275885510de2b343888879106e21ec3f785210a3e28044e588b3045a066c5a54cfd895a28ea636c7a118d900a636283451a3e00a20c0c18119f9021e539801f030226e41168a6309d61b1442a8879106e064c43a881b19de1b544378acd0e1e21ec3f7897f068a3014388851f12be1e340cd83790a820a0c46280868f1b0cb448c40db8ae221d2014c4eb0d8a215443c8837032621d440d8cef068a1b544378acd0e221c5443d87ef151a34345b0878d0506036c3bc86b1183e2fb401484708ae320fc40d857108e1303e437887b10f22b343f788370e222d2e5a5837894e729cc65340db85de036c17841938a42064a5a5c5410506021a3c6c1a306f602a42a047879a4a0b9207dcadf06f1036e38a80db08ea1aa469c87110f1a0a243be40db8e2a02dc07d87890f1a1e1c3be80db051200a46074715885610a438a4699864224422b9cb4b16f515b62b686990ae51f3636187cc9a7f342468fc19b09e6347a69cc45d01f52ef6197895a8f971b546b88c0513c22202043c0a9010e2ef43e582a89a63329c5314d0993c6246263cc1db18f1029e0538540803f007c250c4a1096e28e22a9c2a51b3614fa00fc01f15e2154a5a1cc73148d154e522801f9686154c68481811a6212b400f890f12ea0d141828a21033613b451d8d338d8a347a00fc4ad003e0c144ba401f897e12b4666801f0646259200fc9751442066c08884ed19aa1f943f487ed151a272c3dd88371a1a27b46648bb9146e30fc51a85b3003d34c66848181197e329c515897f14c6246427683450d8a066c68fcaa310a9303e60787109a1b010c02282ec806f00dc1d84d0993c612b46874c9f8b7e327a67ec4ad12e9334e49e8cbf93721916182897e803f2a54546834504122dec6058bfb022a0b2c16681770c8a03ec3c4878d003e1d4a64fc5571a8e168400481c9138931e61d0856e98172a345668c0a985307fc0f5880092cb0d1419f8964803f1df4151801e862f07fc0f58866852b086437e855b052a0c5c0ea4b2f8bbe2cba09bc04b009a02440498e05026e0da25b1ca3b13da28844998a011166272c5b14c19854a31aa609c25503a92fa618f89608ff7147c6694315862a28f23d6c7fb07ad07860f0824905560ad404d4315895a29920c0c181062a12b43d680df01d204bc58c884c8f5b12b43d64bd58a1a094a0c0c2d1062a2fa40c0455d83c607cc4264181862a157457c82d1077e060426080eb05ca2e9e0f6895e83030b4458c8b3503022f524c5c0e905c906b603281ad0271069e0d3898a83030b740c04b758e22375c3208b74862b0c545d38bfd895a28f25d3ca65062b0c545a1c9b913bb12b44d74315862a2774578c4ad146127765228315862a154e49e854f895a24ca18ac55d13ba12b44c48a73097e12b41688a3b116628044e58a3513da1b5436284eb0b662154660886f10f228cc54a8acd106e375c2a7890f03362ac42a08ba70aa6190418a8b430b15153e25f84ad05a2039c0998d2b03fe07ac42680ff15922e1414b854e94e712b464049dd9762329c168855d142a231452b8a6314722be436a86c509d6040c4fb8b8505fa0a5c19b8855045221bc43a887903922b3440d88371bae3014388843f05ca148432080cb13b9262651c84b714410a4e1498af08f8700f424646b383362622036c06d05c9153e07382d105fa29cc09c43158e22) (ReplayFast.packedGroup 6 0x129458d4abf927224ec36a891f065a0c7c47c801d112b1fec19f88948a13163c4e985090e09219668480278b6a182c1cc87fb09ee21d4409881b107e15a43568551004d034636a8864804f11e401380d100050a361468dc48e9328cc3638c810e9127864bd830512711d2651d8a330e9228da4cac95f03f2079c4334985897a24f2491ca39097227b2432c6c510c9224e3628a4d122e0e64432c4f71a261fea409c6c50732182c6a68cea9023078c43546478c8e1fc400f84a714711d262d487489003244c19689588ff71b1443247f18c8e1f2e25e801e8e93182c4c646478c8e23ca148c21f0b9a12944418c1d052226141c685fa8de71734441842c8dc3139437b46918e8230f2323cdc1003d190e31d85a910b113865ad893c88d3204c491443183ea30a21caca37131a28d2014c02901b707b40f181f30ffd00a648f81f903ce200200fc02906d61c1c00f88eb01b624d41ca8957063e0d4419f8994872b23ac383836b148a0db405189ef12ae33d4197831f148e1d2c00e8d7f1a2a0e6451f437184060d3206dc70706d600a400f88eb0616036c1a8895686b306743bc4351865e0cb46998a4685132a34566834d17921c420a1c7e5151a1f740b88b4c823707ac5a240db80520cfc6d18994819f20dc5dc4029805234c406d81d700520a241a8801d06e2046c1b58707003e0d6406788111999033e40886df13be286449f839513020b2455f8a3b095227e466d80cf0fca138454687dd159a2d345ab83130e2203dc0a14395923637d469580cb078a336c58c87e901ea1e4c5d2435991ea234c19888d119aa066c27687ed11d220dc2548bc311c22ee4478411b86e20d4400e86df051200a41b58707003e0e540d0830717d60d641978ccd09da046a1acc36b0e0e0d621b8c351003a00a41b883951022333465c43c59a92246a1cac36b0e0e007c014884686e300a41b58707003e0c2c423435180520a0a144c02905120cfc5d7811685130cfc00e828386462fa20c9c8f50616028c49f40bd988a2462014c0db005202f40c9411d92be0c9448c40bd83ae1b5414140298e0e1bc41b580290e92036c0c986c509d61f2c183897f05a2148451c830b127a285446289db03421b540eb82e50196215445c88750fce1e444188881103615042398435080a00ac08e871106f2199414e80a914ba1a445ba85c9017904761858337067e0d1c17d82fd1866087407a84310242027408e869a832700a41b5870718d900a636a80db03ae064c0148283954a068427586d5067e0d141a38349022e0b4c4f082e51992150406588b917a21f9c3c8845d192a2e940548c408053064c27586c501b6075c383836b003e222c46e885511d221bc2548acd11c200a446b8d2b01962ccc00e833f051230120c9c4eb0daa1b1406d81d706d61c1c00f819303420c1c18587cb17d610a429086f31a56032c42a88b917a221d43f387911062220422e881b06f215043888283015219946208c0f023a04820c9c4eb0daa1b1406d81d706d61c1c00f888b11ba238c42a88e910de21e425487dd159a20dc470843f0f96064c599801d067e1c4414480cb004e0b941638b5706260a1c0e18468851313ac362885510de2b3436a833f0e22147c43c8837087e21d440d87dd17da11cc358839516ae2d2c5ba82870be6191a067c33f0dbe336c3f28acd0e2218dc0d087ed106e1fec38983510fba2a344088a1913be23242a0843f086e190c5ba80cf14b222844c082c9069a0a2437040db8e0e0dac00f87f1078a036c1b888f5112600744088cb891bf0c8448d48938e0e0dac3f880db17d10dc647a836b06b30c2c49f80a30e96306a06dc70706d60f143f8801f0d8a1b54275835901b61bdc4748879095220dc470889311a6028c478874b177210f46bf8371170223b2449c6c509d61b5437b8879106e238443d87ef10de2b3447188dd1116330447688930e2218dc46f819b1bf91f661688d8505ca07fc0f587a9020e25ac23387d91591237e1bc8bb90a820a74478843511aa1744311868c91270cfc167cb33022d036e1ac84eb0daa1b14383836b078a007c183830b03422fac3e582d10852148428f86f30dee21bc43d887510f21f7456687ef0ece206c41b871106f233bc6268541050602a43328c0f023a10dc62081211896032c06a80d7003a0b9416780a303ea230406d8a4c859f224c46f82cf0dc131060218c408de70c2c0d084eb0daa1b1419f81170dee0c7c43c88370de5312e607811d0242035419088f90146245a607cc0706da028c4fa4c0792662cee254892a8de72f5448f8bb9014625721acc70706d61bcc383836b078a2cec4f0835897ab25545aac4a912990d660d0833f022e0b4c1a2833709d62d5418f891f12aa250c2548c331b0a0bf41ac86fd129a041c2188bb90ffe25740f9805f0bbe2f525aac1a1067e045c1698345066e13ac36a86c516aa25544a182fd01ea12a44a6805b024e345c3c84b55867e35824f0c4eb0d8a27844184b3b8e0e0dac60386f28d231b5434886930c6e180c59d8710957f0d2c55f83509523035c5aa46f3878a007c379833f15212cce18f88d48de7007c3f888f50d8a347c6fe45558daa1f943f38acd15361c44379863716650f163f8801f18c2303c19b8345067e0dbc479830b142a276c4628a6312fe045c49e86d509d61b1456e82d110aa)) (q (ReplayFast.packedGroup 6 0xcfc36f809f003e14a43cc886f10f621d456687ef0f561c441ba83770cc619943db8119097229ba08cc39907a204641ed47f9803a1b7c4a5888911021fbc54d8ca30f3232e20b7c31f12b212e418f896105a60c7c36a85af1299009e00f87f9003a009c25e88f0804f007c01384bd11d9009e00f84bd0d8e0cfc36f8041045a027c00f853911ea222c46e88e3109605bc25c802711c1212e3cc88f48ff312e416984bd11ea238447888ed0daa16be2d781d71025010600f80410f970cbc3dbc4a512a91eb669d86419706328a089c2a50c81010600f804102261f2c47a87411835111614e868a8227044c00f84a51265044e02081130b8a11123bfc6110c1234123aec75d198517060ed875682271fc42e0801f094a044a3aac7ad18b9044e51a8a0112ea22cc4e581128b831fc42e0809f0a52007c2528d0c8b830cfc00e83370daa027c00f8ac9094a03d422784978642243a227c19501aa113c3fd4445803e08163a086d0834b12944ba416d831e3392020c0410e0e007c04f816d127e0694222866f1302297c152846b06ea1fa43dd87ab040a29442df8557147617044fc857d0b76016c62983b503ae125c1eb4205854a027c1ba87e90f761f9456687dd151a277c46485b719be1dfc3db801d0dbe0b241a5834d169a0c4c389820501ee1d523dbc77f11bd0f1648d80e107891dfe3f48793003e34ec25c89f88cdf297c152846b046a12e44fc8cf900b619063db85258f261eec64e444594be0a94383846b066e0cfc1a2801d13020b4c56482fb046a12e407a8203064227e467c8c570249069602087cb11e90106020893b034a007c50888c1097227d44ae832d122e0c6e0ca84f714f234ea0d2c7cb11e101060b681a50082007c18d809f0a521e5a202c311038a085218dc6d50e0e11ac1a28b4b1241010636a816d054a0104212842b0e1e212c44285a70b6e1e0c504866f0aae253c3018aac808306940b680410daa0bd415286c5013e0dd43f287e70fd22b3454d87bb0e2211ec31b865d0c06182c1188800808306940b6801f0a72027c2c38041067e007436a82f50e0e11ac18d82358972220a020c60b054a1b5436286f510f61fbc1be885310ea20fc40d87c106920d1c1a285b719ae2f7c0208235008a32ba020c0410232101422241a58a4a1904469416f8daa21bc43d8acd0fde1c44602837506ee18fc0b782a7034919064c2801e8a4b1b140b6809f0a4a1f2c15286d506ea1f943f387e9159a2a6c3dd871108f618dc301860b0cba23b4118c5bf0aae08c463f45ef864223f2292c33f003e12f416744e580b608d2089c209068a1b54362809f003e14e4320885106ee214c0c7875f0ff220b408984e510de11ec37b84f515da17b42f78711111222143eb877f022a16442d983b689cb149460541138d8a139422d86f710de2a345fd811317a1190636a86c50fca1f9c5468acd18162a6c5fd87110dee03e432084f509ca2baa222c05700b61112425c70f15aa333a3cbc8f90c430cb448f416d82da2afc49f444f8f2e048a0b6c16d089e296452a86d50c2b0bd456b444f82da027c227855594be36e400e833f19ee14a60ca8ce2889f05b404f82a518d6007414186d505ea0e5618f832111f50c6e190891285eb22c4109ca9d0ff5023e047821282db05b43e588d282db027c3e5816c84cf040c564416d91e223bc60c82ce813f0bd46538647060e0bd44bf830b127a007c53186d5072a297404f816d07c227da0b6c2d103ea0b9406585d502220dac1e1854b0432087c62283bf123206543fd84f71b1a21ec43a8a3908b21e9c40d815908e604ec1c985850b0230b431086150d6a099c19a89d3063614a46fb409f85ea191c1ca8a5d060e25fc168830b127a231c04f85c9043e09142868ba70495027e32382f5060e25fc168830b127a295c425809f10ca07b41724149820a0524064409f8196007c17a8647072a29744fb844f061624f42f08a630daa1b14183897f142a2314463886503da0adc598831f0496019c08b832d043a0cfc48c809b032a1fec27b816d10de21ec2aa8acd0f4e0de46eb815d013e0aa2432c2f512bd1e7637e879c90970bd4531864705ea293c1cc895f0e930c7c19681171a2a24621cac2f5072a27dc00f83e1894628e21cac647060e0bd44bf82d1061624f408883c3072a295c10f82ff0e920f840fa80c105c91d2632382f50616298c36a86c5118a276c4328a4e8b5f16d417280cb07a10e5617a8a630daa257c18f832d022e225448c42f58c8e044400f82f50e7a12941ca8d7f10e20cbc051874912b50e56323830b15260bd63238111003e2d141b68aa70c8e044400f8b450146129451b8647003e2d141ca853905ea09a22a5cdc70a890bd61b5864706160c1c5f5801f094a1c1c08880a30de61b1451a86d503ea1c1c1b582d1052a34ac2ec836d026e16bc31d898d0c0615fc2c2854b0d6a00ec66585450182080c564858b066e212c17a4395803e191c5a2811101460e545ba48138b6a204a5baca5f149a0e644ae831f065a007468a8916872b191c383801f168a0dac185830717d6044405186f3094a0e521e8c6c50c160e6437a8875103620fc1e843958222028c51d8a330d8a182c2da8394969712e443f8883910615f243fc92b12761b1449b887f1a060e6440986f503ae21d4695881b107e032c1e84b4586d6) (ReplayFast.packedGroup 6 0x210437b423580da239c6f388f282db07cc4084047808e01142c6406d8e0e0dac323869f0d921b2c0b688f31472295c4bf8103094e12ac1688de1132e2e1417e8a4513ee24f459a822500da293c11a8a6306461ff211aca1513b62314660406d80da0b941b48319052905b6323801f0e0e05b40f28c3f046905b632386cb0d461a7c34a801f0e0e05b40f282350b8a1a44368828f13d212fc67484ad126627b451889cb1166280451d8cc109d6096c51988750aae206c2ce84710cee2392147c6a30d3e0dac47488f511d60ccc275825b17a221d4065881b142623b459987d8846b1f4c4c741e591e212b451b416d8a9e281a020c5ff03a6158a00fc041051e0ba400f82ec80c705b454687dd0f660b2a00fc37b0b0e0a3c174897f0d96007c29c834503ca0c1c0318235022e0b2436f8bb50fca2a343ee8acd06960c4c1a7871302821ed4165437b851e0ba402082ed051e0ba452b897f068a07941838235022e252c43e8bb485d70c1c21c854a85d301040f28707004e1a5435186cb141635ec6a884a5032a25b41bd8976851f0a3c031804103ca1c1c01386950d461b2417482eb080a0544666440599262ef425487c9125624d447c837b887a32242768b0885d724cc3e489aa85d31cf425286d1126617344d5406380c60a3e6538040846b0c8c020412580160054665406383ca0a9402080270d2a1a8c1918117067e049425284a9046a018c4f742358082049425281e50646045c19f830b0f5a32446a3412583ca01040138323022e0cfc351869506160cc44878bb50f5a1f9c647876880c72b2c3f38a8119123332020c65b0aaa1b2c383836b0082283c505897f00c6248443884a50e95018e1b581e500821554365897f0c3e1c1c5078981054a018c4b2894306ea1f9c54d8cad0dfe180c174897880c707942aa869f0d9601044c082f50bdd010632d85550d921a8c350869f0d2a1c1c1b582d10082298c51c8a57024a24f410f896b05f609145ad806316720da4433829b051e2b142778de9149e341c4fb85a713fd018e10f8063015e170c2e78a4f13ee2d3c27b811c824b15540208a630d3e0794089c2f51a11010632d85550d3e1c1c235836b022601042918933127e12a443f8ae3046a1d2a020c11305a2196c2aa86c90d3e0794383836b157a26ac49c84a913e616bc5258d7f00821d2a089c5550e0e1a7c0f2837b024a045c19f82eb1a1a12a453881e5061616ec02d8112824b0c8438381e50aaa1a7c1bd8125092e0bae185865b06d60bd44e6866f05d5049619081e50aaa1a7c20284a905a20cdc17e80f505f6080c0928497863e23ea092c30b054a0bd406a89f90b760492202c69f14760bd424b437b83ca1554364869f0e0e185455e41e5880a0794365870706f6153e50584ad12fd0dee2a78ca703ca10142a786c90646045c19f88c9054a0dea2a7c40503ca1b2c36487070a9e28e452b897f02060b445c28b9f043e0cdc49e87b11015153e20281e50d961a8434f86950cb61c1c1b5854f1302283c50587f1095225e44b6860b0b6a0e642dbc569107e21d43cc454f880a0794383854f080a079432d870706d60a943e987f10e2a0a9416883370e122e7c51d8a330b6e2162202c1e50d961c1c46b898f11e6225447988e9080a129447588d911060cca202cb3303ca1b2c46b88f311ea1c1c199898f0d421a7c34a8117067e2dcc20248c9865e256c4f4891e86f712f419887b7095a28c4432837a912b1f244694883854a318a432c4ed03360de4425cadf1771153e3e989e90a9d202e152822d06d60b4438a8a3914ae2e7c0818af9170a265c1128b350ffb01b41b447158e2a12b468647f195c612f43a547d3895a26aa3d8c17b06421ec43dbc4ad121d1ec615287148ed3248c518471599fa1a7c3fd887b0fde0de40cd86f3895a12f451845238de61d2c438440591a21f2446985bb054a196c23587fb10f621d43f7883f06f2066c475823511da182c615437b947212fc4f6433391d223cc18bc4a911c10bb6199891885970b2436f840506990a562ab892f062d05be38a852302ee0bc417686ab05961c44628863902dd07962aa8027194d067e184819e830707940c141a383460dea0c0c1f70301018e16c8062840b1b2c102419f8b721f4a0c1c2db052901b60c1806c814f067c05347018b861c02031cd8500c500b60fb802c8de71a4437946638d8e31e20f0c00f03c1190e16d87fc82930b740a4461f9a522faa0d8c1b117b511062ad880a883b187c2204037883a00da2fbc6ad08f1042601280728097012c084809a833306641be4555804e0d661ac8a628a97065406a812286b3027c323854b0a520d622a5c33f004e35b21acc0271a11063e31d8859054a023a020c1110e0e063c2528a34804f0104013801f06b2151639e8d7e86b3007c252835887b717640fa85450a9629cc3b443598fe2027c1ac43d1978a34aa1acca3b12aa343418f8a770a510a460ca80d5170d09a618f895a804f009c3e5801e842b17dc2b14205951a2b341768711040618dc60e4027804e010400f81c18bbe08120c7c29110e105be3e387b1042904660c78358811f16a431d860b0daa11ec4e886431a9621bc15382a1084a2a545668c3b0e2201140e08345011d009e04f80270aaa009c04f801f02de007419f811914a214a44004119803e14e413486c7003a))))) (q (q (q (ReplayFast.packedGroup 6 0x1b540ca8a0306ee1f943f38acd15361c443068a30844f127c3cd42238d960a220e0c05b032a2eb20c9c36b060e187a060c4af00c7018c022806d02221c1c1b582230bb207045118d7f07b607d40d0874b0406028c0608117067e0ddc3f287e9151a1e4c1a68973043234ac31780cb066a064c09440c18222028c0fa83db009a288c0d085d90daa0b4c1728321121a13cc127822712e600b41a284c3138a2704079846d077e1aec0608be6844f0b4c19082e50196044405184c3044e0cdc1ad83770a1a1fa412987931949089e5648c33020e14343ed80f283830dac01386cb03820d3c01386c902221c1c1b58d7f0e021d2c1a88a408383009c365836b069e009c364801f02221c1c1b582d91afe1d2c26180a3167a0702111c0630daa0114036870706d6096c08b833f044627ac511893103420c2c1bb87e50fd22a345668793133a288406587d912e61b2c1648227069a1c445bd8a29040618dc51385d11581088e1b580270d960f5c01386c90d46007c36a870706d60a542948aa51462290c52082d10ba2155c3ec826d044633c214ac36b06162c6c3ec87af1269096e12d8d91004e1a8c18786d5052a14a45528698852b0c2c6c6846884b7364436a80270e16096c0138b3d116e28144f7893506361a6212dc6c506160dbc49a84eb15b9018e0318044846326ac0138a20844f0a943658ab90462289a0dac01f004e1b2c4be4063894a018c17440d181ea2eb2031c74115c90116031849f1476018c022849f1465011e15289d717762b2a022c063093e011c0228063095e24cc0368d0d06d6030c36180d08327014459840d192ea28c41a28d1e808f018c24f89ed008a018c0238a350f9224ca023c4af1a1a1b0c047806d146e06542d5854d0d921b5408882d1008e261c359893310de21ec05185df152a06d468f82030e1a162a023c06d022224d405185df12ae07b459880510665005e07880e3002d01160228a9900c50116023806d00c6011424f805b061612bc4e5819300b616e411380d08327076c0ec8707141625d450088b306f628c2068c707141625d450088b3052a28c2022c045093e018a022c04700c634344e5806d032a16e402d830b0d861b540688bcb008a0a7c151842901060f941f383e90d6612bc67d40d180da0c2c08881d7066634ac4ad80f101c6190c3ff4045832a16e402d830b031e03d40688127008a0ae43ca418f85a22b2417f833704060ddc5448232808f018c023849f13da01b43648a010326063c686419380b616b41c383850eaa25a20c7c18f03b2076c0ca86c906161b0c4ba88b3068a067c1048db106ee21ec30886090fca0f1c546880905de0b343ab418f832a016c1858975068a2dc45448376808f018c54c8063093e011a068c19506161b0c36a8dcb175a049c15187911536034437a404780da018c0238d0d00da016c0eb806d06160ccc4aa4047895e127c4f68d0d14021b540238385139e13cc12d4047832a16b42a686c90616063c02384e919a1063e18586c3031e28c407a8cb11a3d063e02d85ad06161b0c0ca8bcb024e372c1518791107a2a6c44e80d188ee0f1c3088dd080c703440c7806d02221c1c1b580630d921b2c26182ed144e25cc0c9852285db1b2c364801f05da29644c08a5f0327171410f88a105a2064a176c01f02220bb45268a3f06a3028c59e42ed8d960dac176834f81860d42176c01f0d921a8c34a822d02220b440e084eb167a270c1cc8c0e8383290c52085df043e22840c9c26d12d6193447f406381a2063c0368111004e018c5168a251446028c361819312e60d1468f8d52832701b408880a3004e254c0f68b2f065a0144199890c81a3063c03682ed069e1b2c0688a2312e607044a940d180da04440688a51127e27e40c98bf5148d0346365806d06d603441ebc61f06a32cf44bb40d18d461a540688937125624d41cc84eb1385034618580d1167a28fa068c30b080a034459e89ee81a30c2c36486a30d421a7c34a805b073216e406884391042207440d8c9b0ef62a0c43a829f05460f5c2b48387084e0ee43c086090fbe0d246bc835088731a8c34a847109d633d2202c94d0d3e255c4a48897129e33021a7c06d031e009c51289311446254c0e0834f12e50dee1a281a10d86372c61c8db101ee147c3ae434f944628b418589530d860d1468f837a852b0d140d0830b0d861b5414a8c391b622f2c388851f0efd070603689eb12620c2c5128a2d0d86016c196890d1a3e0ccc19b81f903ce2b245b1810710e5063e1a781c1094a0ba2031c22d00da0dac01388af13fa27ac5168a2514521b5436185b50c16063c4b98247068a254c18f81170ff21e646918db110de0a84031418f804e28b43618a290e0e0dac291818f144d0d3e03682ed0e0e0d3c34884a513550dee196890c869f009c2528a20866701b40ca8d2b063e032c08b864102510bb6176801f004e297c4fa869f0d462574196889285db28b4512893114521b54361860b12a60cb44868d5d1161089e361860b18a6089c3dc42e99442007c51b419985460662165c03d071508c636a83450aae16fc5b087e50fd22a3456687bb0e2218dc2cf820305de1a7469186030cba08c214ac88911021fbc54d8d6b1ace21443e6408f8d861b24047428f9822258211ac0f101c621a2036c23500da2ec4256898884b71b0c2d6854d0ade) (q (ReplayFast.packedGroup 6 0xc2c68c4075897200b60238ca70059011e023849f0155011e023802d00ea15146bf81190e760c8c08e8c7680eb011c03a802d00da1c1c1b5809902322f0c07e8323022e1b7c08e8a25115e27f44e38a231452068421e8097144e050c0618973013e0ed419886cb121a0b242da843d0dbe2ed43f287e90c4a2a343ee8acd0f56147c1a68b4d16ae1c441e980f7038a18e41ce409f813e173436f8bb50fca189410282230a3a03d4688414390e2173416888a1085a166c6ee40978b6a10f431d8c51110e221441b87830a7e2d1c04b8670823b0dac00f8027036a1b241688a5511422f344388dd91bc10466036811109850266023802d0e0e1cf425288710461011e055802d023a02ac24f8119005a362c036802d01560464252830b00ea1c1c07e8323022e050c5148a23054a16ec21e8047034202641da863b0afa289a0a1c30b003e050a08cc119005a02ac08ec11d093e24c208ec01f004e24ec3648c3f12710466055849f023200b40368323022e047463b830b004e1eb43648c3f18f504764f580270d9230fc4f9411980da02ac03a802d02320c8c08b849f19f20c2c07e811d1452050e3d68d36823b016c185801f054a289445789c714462b2c0d0843d0c6a1fac5e0855301320e5c2b387830a42147c5ac8b8c8233129405540fd93d6007c4fa40ab990200b204fc331121901d66c3802c808b2a2c514402d805a257c07e818f008a25fc365834500da0c1c531809f0daa050c51588a3023a1f945468acd180a1c4428e863700ea1a7417882ef01ea080c5628c5e80eb00b4022897f068a298c36a86cb013e01b4183818f01fa257c0a18a2b023a1f945668711180a1fa43d587e715362a343f6822d0aca27dc50a88c513b611ec42a85ed081e13241f5875110121f1c31f816f18a21984307865d0cbe1dbc3ef811900b202ac1dc826d07aa009403a414394c601b4294878c8217126408584dc823b050c03640fd805a01144bf893d12be0474515818f00da0d14183831f022e0b2407e87e50287336c12d411d8d960d6207ec02d008a25fc1a28a630daa1b2c56687110c6e2a340c7806d060e027c4fb8b7b05de295c101849b0aae309c2cf8a45076a16f40238a5c808b00b4531809f031e03f4022806d0e0e0dac0fa82d105ca060c6228919023a050c2948a2b02a703c40718866828700b40c78045009a050c515411d85a207d4172870706d6060c6228919118e01b40b885291456054c08e417185a2231c02681dd1456054e18c8b1e81fb011404f802d14c60cdc19f811705b2063c07e8a2b023b07d453e879c81fb0cdc19f811705b2077408e86d500da113c07a82fc808b0b9c016893d008a045c0b8818f12be1e340168a63067e27dc036805b06161b5450a89db176a1f943f387e90fda1f745668a9b0f2609b434a869d0e220c4c5ab813f027a050414385f3032a0c2c6e58129188203f40aa8153054602ac3c486f9080e1f1a136c02d14c6347c12dc49b148905c60168045022e01b449e830b13ee28ac3d68d08826f06bc217409f805a298c50a89db00da293c361809f148a06840b8897f060e0d143658d1f023a045c09b851f187105c60b8802d013e29145318a4f0d861c1c1b58045022e0cfc12d826d1456050c68f891901de300a0a1c02d00da0444383836b05a2077460180f101c603bc4338143066909b636a806d009a2a9212dc02d00da027c08884c683bb01343ce8a2b03e629f20b8c02d013e29145318a4f0d8601b449e830b12be05c44bf83451a3e1e320b8c02d13ee01b449e805b0616027c52281a114c6293c36186d5142a276c17381dd022e0cfc68f8cdb1b961f943f387e90fba2b3454d87931b6a11ec42a899d0f16184427180b702e22c3c07e41dd805a298c527809f148a24f44fb81dd00da0c2c3618d3e83bb0b64036893d142a23144ed834706920cdc173805b0b720c2c0d081dd0fce1fa454d87930f761f34151830283bb0d1c1a4805b061606846b5853d0f9a1e2c43d8767133a310c093418f805a28e204fc02d149e011408b809f0181050e10c824506d220140f0413785920cfc36186d51b620ddc3088142813f00b453189f700da0e6468a8d08809b007c52e822d013e1b2451c82d114ae378410f85c9009a041c15884e10495030651580af893628e2031c1950f1901361168de1043e1724083804b09c202ba022c17b005b1c1c022802d009a018c51d80c10e0e0dac6bf849f0e0228b455e802680c71c1c51d80c107da04da026c02d009a01140368707127e018c5f48117031e030656880c0831f0cfc4fc830b148e0684383836b06ee1fa43c9899d01961f6209bc707157a030601381dc80c700b451d404d997a00b6022806d00c603040c7802d022e04dc24f836b01860cfc0888a3119b61f94546897506e20f6a016c36b026e044438385d91afe0f6c0fa82d30e9601341728489005a038c2c08db3072104de088870706d6127c09b824f8bd6089e2ec81f51a56122407880e3072216020c7c0c100c61b54022806d0e0e127c1de8227022e0cfc0c78193141624cc12d85bf0aae167431b824f0e2222243f78cdb19e9096e19f8a3119b61f9454689750c2628d20c7c933067e0ef40c785bf0aae167431b824f1a19063e185833f1462068466d87e90f2628d44f6899d0b66016c0658dcb1a5603d40eb818e849f) (ReplayFast.packedGroup 6 0xb940038011065a080203dc29d0d1e18a44af40798e521524327842280a7060c08b833b067a00cc0d284a500be24f419b80530da6044a03ac6c50f721eec54d87e90212181c03a40538a5a14e435c801f05f21b9c37488c5142a274c52e893d1916100418587290c96193c03c80f5009602743bb876f00f624640ca80d516be13dc43d87670f4e047c0ae805300e501ee211850b152d01e629686b70946317a02fc0330d720cdc0d282f90306045c19e833b0dce1ba436986c50de211ac1b58111045a2f3437e8de505f60bf407a8b8f017a017c1e080790092364c0b8824305ca02940eb81ed047a08ec0fa80db066a041400984c301360f0c22483e3013a01ec1c9841902d6062418684eb15ba2d9c3c88127174a035c214869a861b29045b48a3e814b1b1452188c11422068427580a50ded01e623584c480bf1ae417e80f51bca1bf437386e90da60444025810700be196c03c804901b634ac0b88243819633c445c8791174901e636286f106d61d345228c15034213ac30b405f845a0be41b5811100be364c1868af307a1017e619822d13a629743ce84e10a1a113403c805f05ca02d407681b6817b0cdc0d280330d720bf417d801f03060dac1218343094a285405e43438cb63794088833314710cfe0eb81f516d2293a199c7350da2305411e852f192e34aa05ec337034a00cc35c82fd1bca1bf41168183022e0cec37386e9094a012c083879d118a274c04e84e10032100417280cb017a06545af84f71b2e21ea0d7c5390d720be42528c8b035d090e12185390d720be43788c8b147206be52e86e90dce274c37e86b91bca09ac17e8bcd045a14b4619804b020e06bc3ce87290a1a13840a8807905120cd433a827a814b08b443d87ef0ece0df409380a5055106be35c82fd1bca1bf437386e90a5a1294619804b13a6217c52e89190a1a114c0d782b980f602d20d2c183022e0ce44bf8339034a25dc0d0896f04b60cec15c41a58672069218dc7390e4e1c9429787628067060c08b833b067a0ce4019801f1306299408b86db06331b1418c8a49034213ac37b8add10ea21e440d8837147a29242758a1d119a1b14378836b095227ec21f875f105a149c6548b5101960e643ec8a528633007c5328295894a28f2118c91d065a258a0c9c01103a2151a019c183022e0ce419e833b066e11ac0888231052a064c56480f500660c2c18c830302e21ccc063832d05da3474488431986162b2407a86db059a1ccc063832d05da347417a8cf485db05c448b40c792ba34744ab403384622b2407a8117052a0bb401980c7126604440248171121d00ce56480f505a211ac1b58111020e0b3401487331a560cb406580f3192606dc00c8033061a0c6449a892d11f222e46fc8d270f22110c34d8120863300242548de500960ad44488455082e0fcc32c430d822224ec48b804902e10bb611882950de20dac1768335018f188456482d1179a1bf414380c7020a37d436081f50ac60ff42fc8a1a86070b4417d8ac90e4e1c943688d57030a165c26185350bba0ff432a42ed8de20dac19a8ac9020e1884143c15105a20be437e8ccb050e0ba60f98d2a859b2b2424a872683270cdc19d8339052a064c4b7897703420ae64a1804316550a5608881430e6a1c9c392852f12ea0b4456486d1192e043417d8d2b00220a642cb823d045108c608b801f118a28544bf89e31232065406a8b5f09ee21ec43c87ef0f4e20dc0ae815900e205041188a4502de150429380a1115108c651c82d1118e14e4111895f0462196c458893d03da2f346f28a690caa0ad42fa85fd04f50a2616888c70f3a29a40f9830c815714340554183866e060c2148a15051228140d08321121203540b74289803e2874375814314010a1e0768d2f05f2332a140c9cb11662bb20c1c183032a0e52136c30f064211a448e80491231096e183819312fd08c65228c311471088e645820f967e28e2102c30f08d20c8448e89171b2624620eeca391b2624ca0c1c01f0222060c18581b5863e063e4b1895f0092247a0c1c337072a063c3f3818305020df20c7c0d5003e22e40b9418380860e520b9ca9b0ff61b4c18f896312ae25546738b3e808713dc06a804306fa1f9c5408a9b0ae21fea021c171008613dc06a817310f621d43b387a7103604a40ae8473014a006c69c417382e2010c27b80d50ff61be42b888210ece1e9c094815d014a006c208817282e3113c3548ae882df22e4418839a82871cd459f411d9536042454086c50dee1be45b38cef0dae102c3ac41098d8a042208cc4f50685042636c86e081fb1c3c36a8a188157019c05a40698bc201a204fc00d000a21a2034c0691661026617782f10422083c5b2404d8c4e257a00fc01f194e00b6026801f005a127451c406d81de0b92026c01f14c628ac055806d013e007c055806d0132007c036830b009a24f2055c01f1add027e4bf8307013314a468440978022320a047c771021101d64298aec804f0b4464c8095052e325c564401f805a12a4640801f197600b200fc02d0966007c01684a900ea01b45108027167a28c200fc01f005a0f0c03681110616303a00fc02d0e0e01d41b5865b0e96007c2eb86d0803f00b404b870700ea0dac32d874b096608b400f8a2d144a21c40478a26812f01d4016806d0966007c5168a25144624c436a86a50c16))) (q (q (ReplayFast.packedGroup 6 0x13fc026c25b05a20c2c49e8151003e11ac088818f147207b4406896b1969008e029825b02220c2c49e824305a2008c0268143003e0492026ca5d142a231c46280d5032a00cc27b804d06ba13fc08b809d16be345443d87ef0f4e0de40ae818b0542103403c404d9bca30542968a388047014c12d82d1118e0c2c49e80230c962f342e489708047014c463830b127a096c00f8a5700461ef404c804d08a60b042c78c5b0a11008e32d805313b6285446388c5061624f412d824301aa0654019801f06d604440a186c509ee008c30181af06ba13fc08b809d0db61bec5f2886f10f621d4358845b08ba1f743d3881b062205740c5825708e5008e121811100a60c2c0a184f70d8a276c50a88c7118a24f412d80d5032a00cc00f836b03b2071c1b2835d09fe143408b809d08a622b436d868f0b4e17842ea863713ee293c2a6839908e62edc410881d0eca184430487a7150605b40ae818b0ade04fc0a08aed0046077c0e1820d05150766088830b0286231c49e825b003e0dac14e81c706ba13fc08b88ad1a2a17842ea89f70732293a0e3c65b035f14e451c82230dd606ba0a2c8190a9504663b880728217209441188270fe61db43ab8c1f0f8e1df41d1805d04b2082c0ec81c680a7090c02980f9994e291406a8033011e1f9c66a40538486014c65381950066298c10986d30db6045c1ae820e81ef026c27f86530e49026627f831a809b13f40268b2880f712641ee83be80a7090c0298ca700ab0654019897f142a276c53184f706ee084c3f287e70d561a7c36b86d90db62a343d18a9b05e205b408c80f901ee34f40a34053803e044452e80530f7a28e429688771a02142427e84a3077e042a029ca3900a624f4531824302f625fc08b82c914ba14b468084f70d8a065401980550dd2274c22580990c96128c03d89f706e62e0c69d409981aa00cc52b82cd16f61f5423a405394c6090c0ca803300a6045c36d821280ab28e44bf8117059213dc3628a5d13b6285406a8195006621dc52b82cd0d9a11d440b882109462a343b389f700aa04a2029c97f048628e4375822d09ee1b1452e89db142a231c46280d5032a00cc59f814510ee0d7c31b8a57013a1b341668ae908ea03e440b8821151a2a543f787670f4e0dcc094815d0552006c10880990d5e014c60f87f4859b295c366852d05720f841df42b9806611643588499053303d4175421384260dda121c2430616044414c80490f2d0a66121830b003e044448c832d031d042e23285310215090e6668242850f17146db40598e66171432585a30b3e124c623405580b2015404c42838bba36da121ccb91a1200cc121828312222a9436d839500390a0e12184a5121d090e01982430642045c36d8aa519e90a06375835d0599009e0138228837b1ccc2e2864b1c0206f208ec033023a109421486248487129468741a586ba0bea0c4cd43177106166c981dd094a24d20c1caa30de905c61688d84823b00cc00f81a109d62a941bb86ab0d3e1b643f287e70fda2a3408e883705e2209c1e580f90a4d023e53188b9148901e604787788067007c03c8033134905b60ca80d502b1058e3988534822714fc02c8112824b0cbc0c740db81b604920a1ca63009224fa089c8a90a4d035e2b186c0817b35d42f184c2814b0ffc06b4079814a0ce419b801f08d6044403c87bd017a25d40898a39024b0b443968ac906061b4439382fb030a325c08685431aae34ac00380110e0a0ccc19785788227007c3de846b022228e406dc72f0e4a1c9c18186d10a8619d438240bd80f2029419b83390179035e0098124817b007c3de8c71194e1cb41664079814a0ce418780331476260405e8a630dce1ba435a8033066e11ac08884a5148e01e452f80d7196e031a06bcac9020e12a437e816d13f221ac695843d078a00ec5d989cd0b02294203cc2d105f61ccc5458078818f14543b940bd8066029419c898114760c3c19b836b14c602f4166873314be031c49f8c87164d031e4c08a6305a22b2408388cb0dfa3794143886b14d2246c19a89cd1bc502f651d8a470286298a052c11700660a0a03ac4ed02b1017e2e28c0080a716442c583c9076d010e50082808067007c0c180330da6010c4d0833b067a0ce44c18a65003e0c62021c183022e00cc369805f00a6010c32d8075014a347417a8911065a031a052c6c5126a068427586f710f220dc5dc8c0680eb291468e893c8087014c02f81a500661b9c37486d30d720cdc235811100862b2407a82fb00ea02943998db70bba01e426140a58616257419682ec80f32b2408386d10952125439482990b2e08a402586550012072400a844d0cfe01bc69580f302c60ae203ac6c5126a24ec27587331b6e2b9437b85c50bba24dc43a893917e224aa021c05300be060c08b833b142a291449e81a10616257c021878c80a7017c01986b9066e06940c18117067a0cec369805300f20294564873501ea0bec36882030b4e12e4499830b054a0bd406b8401017a240c4478909120e01d427240d78dce1ba445d40bd8b4e100419682a506161b144948c9b175a21ec0ce81090c0e33b2052c3370066069402f805300f21b4c089893c80f31ae417c8a39159203d4499830b02e233dc39a86b905f62b2437386e902221a44572890f00f22c5c0098229012a043203cc44b0a1601e42978c97021a) (ReplayFast.packedGroup 6 0x29a026c0d51bf210f459d404b8092129449a84ed05a21ccc254828715ca0a044958939126e045c3638bf110ea063c1978bf9028500960198243032a03540258079011e009402c802302a2007c235811100f61f2405d872d1a8a031c026810b10c102ee33986d080f701ec011805905a2023c03c804b003e090c0a8846b02220f0405d87bd0e5a036c05e8d7504820d9402984c30bae14d408683fd09aa00442b18d82817713b4019819501aa00942358111139a0ddc3f387e90fda130c5408793106e11cc0948ddf0a81023e0258079004611ac088808e80f3008c00f805900f20a1c12187c9009603540ca8033095203e401280bb0e5a35140268c8713f102ee121804b0046007c02c8079050e1f2425480f909da00cc0ca80d5004a0b4436889cd0f7a02ec4fa892b054a02a45c4851d0b2e1c8a03cc059048603540ca8151006611ac088807b00f2014c07a81151749029e24a824080f300cc121819501aa012c03c807b004a13b40118059003e12a4053872d1a8a0ddc42589f8814f0b440a8846b0da235fc4e687bd048214c424a848f1632360c10a85630e0a0fcc28940998c162b4a03dc04b048603540ca8033004a2d0a03cc04b00461ccc254805915160dac1218151022206dc00f80d5032a00cc23586d105a2014c2e88d8501ea1254248854b1a021e443c987a315021fa41b9829d00f213b445c815d139a01c43de8d830a661c8c2b1867d001201bc05a407981aa27bc51f839912ae11cc27b832f148d0166025807b00f2012c0118243019e016404c84a9014d042e07a82a50521029e27681950066029c05d8af713ea24ac4f381a306ee1f943f387e9151a2a043c98c89152211bc4b640bb89da065401981891276328452685570b7e18ac4ae409980b201e4011809910e1016606780790046090c019836b0e66171402c864b0952364c54381bd09f21b4c37186eb0dce124c55289f901763374394834118ce0a5c53f82c2819f01e402580230486033c085809989520262085c4a910e203e2067c0790096008c121819500661ccc2e2864b0952364c0c28a8713de06f469d86e70f2622ac3f4863d18cd01e60198243032a03540258079019e0094011846b146213b40858a3a822b2e0c1bb410b8e5a090428e80a881f327bc49a8b9d1485029e019819501aa009402680a7148e324452f40cf80f2012c011824301aa0654019846b095202643688025139a090428e8c7309da02a657083768133012c011824301aa0654019801f0e5a0ddc01280a7148e1fb46a284ed019d023e14184c280f3012c03c807b8486320406a819500660264518811d147501e603d80230952012c1218079011e0cbc4a6895712b2328448f408f8e662b9203cc07b0096008c254824301aa0654019808f014e01e405480250177357c49f40a981aa273c50288b7148e25dc51f893509ee0e640cf882108e5029e4f7896d023a27e2047ca4112f6047452c40798046174403d84a9077e012c12180d5032a00cc0478079013300944c0407980461744399824301aa065401986cd023a01e449f841d1736016c2d982090f1e2efc5468a95053a308c08a408f81aa291c49a84f71a761e444ab8a81173230b203dcd93004501e6019853108ca01e424c869d053101e629884650572126464480f50289014e1688ac905fe0d8c1148011001207240798d2a8097008c3e580230e6a012c121404d804a24fa025c0d5032a00cc36889cd004b13dc1bb82130dba1f9a011c0230486007c08880530616012c0928a4509da0094029830b142a231406a819500660dac08881430e9a023c0b7865b0fce1e44418851d06f215040548079022e0d7461a867b009901e606a8b5f0db62f8c437887b0d621f743d38311031609f4154404d81aa0654185893d05a2007c08882fd01ea04840288b31031d012e121802300a60c2c01282d1127a231c03c81110486008c029830b0e62050c00f8539191624f401282d11bca231c52b804b06ba1c7c27f8117009a1b6c5f1821905ee0cfc22c818f14720ad442f807b04a5012e27b82d1061624f44ed8a15118a03540ca8033003e044417e80990d621a8c35486ad08b61fec51c886f10f6063c025879d0fba2a543f787a7063e1d246f1809d00320de40b6815d022e169c13f813d081a0c44576825d15090266185801f02222f8c0da811680a7014c07c405583860c42029c033032a0ddc3f38a9b004a007c29c873114c62d7c08b835d02e500964ed8a15118a03540ca8033003e096c4bf83770fca1f9c3f487ed0f462a043c9883700a6297402a8731148a152c0948acf09e213b40538075017605dc0ae8bb908e6133429380250215014e3978739011d008e029830b127a096c16888c7048601e4029830b003e0444092805314ae090c0118a4509da0c2c49e825b05a2379446380d5032a00cc0888143011e05bc3f38849106214741bc85410132297460a86690cca199c27f881f0d461ab466c804c8133090c0298023148a13b4088830b0286065406a808f1062150421a80330fce0de414e816f0a3a0dac0a881b7127a096c1688de513b6231c462801f01321a4c301881f0df21ac4354845b08ba21bc43d8d2d14721f743d3828914d224140ae835d02ea01c40128117016a267c0df885e813324f408885e10baa27dc52783990e92063a03cc21f179a)) (q (ReplayFast.packedGroup 6 0xb441728d8500d600dc2468463007a2ffc1968201006a118422f8321095e12dc059816b02fa2cb40a7403d83fe02a201bc2d11b0a03bc172806b006e07ac2bb82cb08c602aa01bc0ef05a20b9401e832d0642361403589e3093e02bc01b83b107e2104c06d811302be08040858011017e05e40868363034d02be25989e2815712344528a750d8102a60f5838e80f32e3c0b5406b88fa0584196850f0a02141c16880ef00f202a4008814900262bfc3738119020e1b0406b85f90e56121403540a985a22c1c37381190d8217e42b080ab12be0ba400282d1093e12dc05485fb045202541b180ae81570b446c2839080f30cb4287850105a22294583406b86ca0b44077800d08c613fc24680ab00d6041c0b08afe80d7143c280801308c60b4437386c10bf2141c1b285350e4603bc69581d702321444008800706ba0ca4383832d02c2080457f80ff098e007403c89bb19fe26cc03589b480f30124116832d00f22352055c0ef08c61234287850100260b4437386c10bf2141c2888011001a001c1948115093a12cc29a87230e9a1144196816901560804172411b8966257a059c11508c2118c35b86bb022603bc19482d1064234ac6c285fb06620cb40b38165071e00f405981bb02f210ba059c08d016608a4132805f0c62108432880a4822b044c168811482331b9c6d2411581de0b9419681670f860802089c32905a237940b8832d034e01ea06bc53509ae0ff406b407b928e01ec46a410b9b0a2bfc17f81c907dd036e168816b171e0cb417e82ff1b0a13fc0e48201047208ec05a40d388c611840a740bf8392072c17d40af8e561cd429a406380c600ce03c89330066127c05740b98c36156203cc033015e01ec0888079095e364c24f85eb096605c4067832d044e03c4071801710d621b441587f7014e20a203cc0af006601ec03c80b9022e127c6c981ed065a12bc2598a3b01960b941638c930db628c405f833906ee1f943f687dd106e0c4c4878a3713da05545dc40bf81a6176405f4079806602bc7038033015e1c1c03d80b9022e127c2578d9303da0cb42598c9301b61b3c03c80bf06720ddc3f68837121e28dc4f680f989e62ee205fc8fd12fa25b4069890b087a180c05f8d8105c9036e64986db1afe21c430e807901a60ce4164869706ee1f943f487ed151a1f743c9883706960bbc1898311025233244878a3713da0a140a0811281a723f44be896d014e25e203cc01b00f102e618f807a815f01ec00d89310172032c05780cf83da34aa057c01b1442006c4b98a2d126200cc03d87070036364c18f84a91452045c19689eb0db60ce448680af032a2ed457d87ed087a13cc63240b9803628b4498803300f6006c18f8117065a243405c8a20817b182c51240b9832a006c6c98a29138e22bc4fe84a50952288c4f584f3177220ec41887ef0f4e2a6c66387bf06f902be00d8d7f094a289403c8bd303422a8a019c03300c70cbc03d40518a621b92019c93d00f6014403d8063015e24f403d80bd12fe298c1b583770fca1f9c54687dd0f462a6c0198a450e9a0adc06789db118a0c7c08b86db05920c4c18880b9065a2464279860d01a61be417785f1038a0a143e240cf83da0c7c08b86db05920c4412a832d123213cc0ae86f900e2180c13d40bd92fe02f403d40af815e24f403d8051803628ac16881ed065a0b9448c80cb01e2038c0ca886704322c6437e824501ea0cdc0f08051022a047a057c07b065e02ba063c6c316ed02be51c893d015e01ea060c3a90b0502be531897f003602bc52e801b14561e340198a45018212744fb40c189e606545dc883b0fde335405ec3391ac102be515897f018229143c680af149e1b0c6b080bb86722fe454e8cd4815f0adc0f683410c4617542c2868b111a046c34983a50c9e08ac126845681530b4458f8d2b0402001c37785fa814f182c485408f887a30846ce407b92be255400d849f12a501e6511805d893e28c202cc6b512a100ce00d80c0804b02bc52240238a36160a00dc01f00462ad400f802300362994088830b1282028c1b58a670066009452940338046007c00d8a6502220c2c4a080a306da27ec530825b05a216bc30586a90db6207c13689a0804b35fc14a874a8037007c01189a50046007c0128a61003625040198059149206841bb87e71a3a22e44d080d50729006e00f802300b229240d0802514c200cc1bb87e715362994116807914ce2eac0d0803306ee1fb441b843b0fd21e4c3f387a301aa13b40ae812903462ee400d805d02321daa03cc01f004629241b586f109d61d2c37c8bd90da10166011801f147a008c00f84a514c900960128023009b007c51e404b8da217742614025803e008c532804d1282007c011802514920684025803300b21cec1bb8a6709521fa43f684eb154a27ec3c987bb106e02a42a086d70db2016c1178127086e05dc5614059803e008c0128a4909522b944fd8a53194208c2026c01f004629940128a490342196c019822d17860ddc53387e7154a22e436d80d5040a2682025c01f0046260c0128a49023a2692012c01f052a008e0118111004a0124185893300460094088804904b60c2c12180d5003e129449a804b12760134254892b087a37e45d9814305e635d2026c02302220094024830b003e090c12d804b1276129449a815108d6014c02681430e5a) (ReplayFast.packedGroup 6 0x12e61e804a8213042402540278b0e009a06bc0d7009501ae035804a8063161c01840538b0e014a07bc0f700950806143804a80bf017c02541ff8b0e08520f5cbcd009506062c3818083bf327c02541d9932e012a0e6c2bd0095072e321804a838f287c02541c59622012a0dec717009506ee4e2804a836b1f2402541af8682012a0d4c8710095069e27c804a83471464025419f98fe012a0c9cb790095063e112804a8317166402541898436012a0c2c3bb009505f62cb804a82f3157c0254177843e012a0bac5870bcd05ce2df804a82e31724025416f8b86012a0b6c5cd009505ae2e7804a82d3172c02541678b8e012a0b2c587045105862c3865482bf161c11541558b4a012a0a7c5a10095051e2ce804a828b192c02541438b26012a09bc595009504ce2c381cc8253161c2b1409f8aae012a049c5870bc902462c383be811329b4025400f8b8a012a006c5870bd10016007800d000a02240078005001a0c9c3ff408990ba231c0498091011204a404f801b116a127c5804129918e12b445a4125802a09aa090c4eb164903e60cd80f8823f01846e9404b84d2012a06dc05b1759012e52b804b093e28d2025c04b177a2962025ca27024a295c06d89b5003e296c00d88ef097a2904025897b13320ce436d86c50dea047c43d8a550fde04a4090893913c2085a094ca2715ae04944cc86db0d8a036c4da8a57003623bc25e8a410dea21e441b811f14aa13ac025897b033602ec5a98bb913c20a744f981f514d5049652b80db136a006c47784bd1482012c4bd899906720b2450689d5117a2ef452c86db0d8a13ac37b886f0fba0c4c08f8a5515ae066c0a0813d10062d4a08fc0db136a295c00f8a5b003623bc25e8a41141a275445e8733097e364c57289f312723304525411b8e5e2ca208cc2d71615045606f8c168047118424180228097012c52b40a385a2004407f8c848097012c52080a3095e289a051c04b148212f4477801b0229012e0258a2701b60492025cbbd0232245445f8a59009608b425989f3096e23bc24f824f1496029c52a8be10146046c4da4119805e0ca452d801f1369012e0258115936a036e193895a809724e452c801f14b600bc48a819b01b623bc185804b14aa1ccc2598ae513e6292c02d86c312b60c7c4cc8bf910f61fbc3b38bb51966049a025c30b003e296c0178915054a0454025811912b61b0c0fd8a4a81b70b4407582e501b603fc08f4125936a006c47784ad1469048652584eb097e364c4f98a5502170e642da860b0df22edc43a86a7107e042a08fc11f12b504560cd86d10b4e007c52d84b7096623bc08a89f30616016c29287e906f9012e52b82d105ca048448a80cb003e296c11688bf0e661cb452a8a5909e6012c477801b11620c2c51387e70fd204640718a9b0f261b0c37c8b9b1496180c1d389f28097007c52d8a570e5a296416882e5024224544c584a101d620e4513812513321bac02581a5052607440c9889909b61b02092c6c503362fe443d87ef146a0de419b8b9e8233066c1be87e71536256c5fc8118824303bc0738a27003623ba08fc1f903ce20e208ec31315661bd208dc01f00c6296a08cc31f1331045649c88ef02270124031410d8a363382011c6bb08c6008c1c7410b8d86182c2da85688213155c5ca40d78b920e345e640d3875a07fc5398582817f0c9c4a940978dce132c392404f96ee045a025c10310c100ee06989b71516012c05f89b5124a26dc06b85d11366277446d89af093e12944d689b1007634a4027403b807634ac0eb809681b70b4464640bf987a26da04bc9ad13ba236c4d3854d07321b1c2dc856f10861d944228d5a809f251c06b804f136e17444d98ca1065a240201dc03b009f269c025c9b70bba035a01dc03b01a626dc1e1804f00962bbc3688a8b0b8a277446d84c3012e02fa025c9b70096036c4d9404b809e2bbc08480d3136e27740254097812e3564079410993ba236c02789b101a626dc5458925093e26b46508d5a81b7174406bc0d30da100ee01d80759362013e25289ae807701d401d80f1135900ee4a3803b136e03b448080d71366277446d80d3136e26bc2548a8b009e269a06bc5d1185900060008900809f013c49240d393ba236c6858b151ab224040008d208187156c555404f908a328440d8875009d02fe0618d29124902861d5867904a501d662489ba809f044427b86c5000221544d889bd094a012458d4001832e13dc06a86c51352268c05988310a822ac4027882110361e9c43a807502ba2d7c08486f702ea028420486d7101e1dd43d08147000201ca027c0d509ee11cc36280b3191226e44d7819710622ac428e84f70a821e4406a804f01ea04841e684a9134d013e4d784590a821264254804f134e10f41cc89b713660d044a340b38d8a2a0454d8c36811f068404740af85921f843eb82ef0622080c60940ab85a20d82054c5d91849009e1688027193101e600f8a2f003623da035c5c90c6500f610c81e0806f0ac46ab8248806300c414640358672184a017c0ef05a201ac172832d006e123422f8463005e07242fd84b712bd00be196811b01de0b440358321006e123423082e51b0a118c01e8bff065a0804017803500f2117c1de80a9015501e60998079027102ae231845f098e02ac069810d026e05aa055c1a9165a05f40b540a981de)))) (q (q (q (ReplayFast.packedGroup 6 0x16c07a81270f261fa4068ccdb067502f65168337159203d402b830b032a016c0938791153628845fc828c808b0114301831f132228a41978a2d017a07ec0cf8327135a0cb44868d7f12620a942d8804712e61b4469585d713d6034419b8ac901ea04bc473830b038103461528a2d01a2239c189819b01f603e2068c19500b60932023c2c906720c143e88216808b28ac0228327135a0cbc368804712620c2c02bc08711cd011e516801f145e28ac6c980490bc628a4196831313d6243421e8ada808b0114517801f05610116158831f132228ac1978a2d0db601144b98339008e28a402b8931006635fc47386a5065a0c4c19f818280af28ac18f8991054a015c3528b76808f0c7c4c8804512e60ce4164804714560cbc51686db151624c406886f515ca1a92068c86f10f62a343f78b7b06ea003c0a28444808b0c7c4c88a2b065e28b436d88af138e0cb4368890d0b4e034451480450bba003c2e8893113d62894352854d0dea21ec43a87ef0f4e20fc0c68199198a335c44e856905020a140eb81db072e1dbc695875300e6032c09f890502ae0c4c0ca88e681a30c7c4c88a2b065e28b436d80d1066235fc5e98a2481a30c7c4c88a2b065a24343688931054a28b436d83310dea1be435284f30bae05cc18989eb11ce014c0ca805b01a1011e4ec8a2b033a188c514804712e6015c6bf8930808f18b430d874f0c460b4436883270bae05cc2ba89ad008e03f451786e90e4e1c8c1b1816080af08b418f899105ce015c473831b065a243415882a50626066c1044057863e264416481fb138e0c2419389ad00ae0a9419c821716ee1f9434a8a8d05f22dec1778019013e05cc1018a21029e06ea0cec19d05630c9c4d6419d833a1a9418f89910db60ac451486f5066321e441b887b0fde28ac19686d1121a0cc418988e7022622c44984331945603e44f58b030bc6239c63a893085631a9418f89910db60ccc1a18973145602fc19686d1135a243433a801f145e0cc428e86b305610d0e18f8991068624c43528a2b017e26b400f8a2f060a1b6c37a886f151a00d41004343945602fc6c98342868b083c3474343935a067600f8a2e80af015c18f899080af007c5178a2b022624c41518057033a0c2c0fd837d0fd20d044b98339041206bc1068a2114520e4c254828d0c6a27aa1a0c6d10b4e149219fc19b12190cee1468a20866718a430c874e86631ca410887231a020aec374874e85971a4c38e868c82b3136416540cd827e03340ac431b897e051a18cc2d10d810c4e3798a2a840f007c152806312c500b60168206861f00b4620425f805a097a186c02d07390c0e0168cc085f300b45e742f5805a2bb2162c02d07d50a460168ba8851300b44074287805a1d7a142c02d0ef10a060168776839300b43ad4165839205920d4c0e7065a020a07ec4d5058902162ea8d408107235400d8946810307d4582402d805a2852021c1f5094100b602189fd05ea2864215808313ce02140d48081005a13ac143853b125a20bc41a8acd0f0603f450e87370e6626a450b8a10810306a404285a70106279c02189fd05ea28642138425010224b414084eb0a7620cc3d58a0107b212b402d88e2835306a4140c28d140106a634f82f51432010c4fe86c509d6372429d408585ea286402189fd0d8a1b4401684eb0a7620c454d80850d3e1bda042c6d1008627f417a8a19050a0a24471408389522802040c04313fa06a46bf8280808728541f483e707ca02140418081093e010a016c2f5142a0a440c289a9005a287217ac32f129d047636d811c850f0a1c0b641138222044a179c5390e950bc629c84c0837314e40dc42ed8a72145a175c539098d0b6629c84c2859b14e422a41b78a7206da165c5390a6d06ce29c853480bb06cc02e42c389f60172160c49b00b90af6253805c857312ec02e42b18a560172156c50300b90aae283805c85531d1c02e42998962017214ac50500b90a4e398805c85231d1402e428d894a0172145c4af00b9061639a805c829f06140a7417d82fa0bea142c28500ba1bc400d84eb135214ec39b882f143a2b3407e428185022822144c4ad14010a1e2158427084a169c2ef85d914222824305854d0cd50a1650a87350e8a287400f89a8850310ac21384250a9a16ac1cc858884fb254c136c4b3129909ae301819e82630ad4155809a81af06ac10e81311625022606b80888153180c1c980a884d303fc4304265972209ea12ec2dd1a69017602e8a4480d705e40c4806a84b3176c5c5425785a22c4c0d881ab04262fcc09c41df85b206920c0c36b0d1235fa0a3cce903bd028625681810bb201845eb83bd021202840a3424f8386000a121c305042d017602e8af111d5017602e8a230036090a126c30b0a4a35f2121cafd1361044e1168112838b071404d418d867a06341bb40d781ae0194109402384260e0a002c0050045090600282ca81ef001407b41cd800a07320d5c005035508c60028b1e845f0014302422b800a1ea2114c0051bf5068e00281a2844f00141c54225800a0e42111c00507f1087e00283fa843700141c74215800a0fba109c00506a5084600284fe841f0014156409b800a026a106c09f02e6160205ec0bd1451082e38c8146840b006c439820510cd042e275810a84130b2419c8a8e840b127c42640a38b0e028a020c5870081) (ReplayFast.packedGroup 6 0x257403d8961012236f4032405380ca0444049846b012e2574048895f00a6019c2ee82d880a702b448f809712ba257c03281110126020c025809100f6258427586c508d612a45b7894d12b2016c05e894305a22fc443a80bf02a2065c06a8845130e20844b187670d0a014a05fc09300ca04446798082817b0194088808301220c246508cf2815b257c04b8a8b12b9025e4aa8097129a12a44af4097812e251c03d8961012201940498cf3063a349c4a240978122019400f801b00a2258c4a9891f054a025c02d85bb015a256405e85bb00b60a9418581a1181a023c30186b50dce1ba41d48d4f0b0502f60328051123e0c2c4af80910342218c42d87ef06822b2c4278942815b0194028891f0b760a9404881a100f6258430581811819025e032895f003609f203dc0650656044403d409392a6257c24f89548123257c14689548117066c5dc40678da2257a032c06511a90136026895e80cb257c256895480a3257c00f811312c50136399874312c6007c4a3404180ca022c026800711e624f44dc801f0036299451582d1005e379404881df048a0bec033809b012e092c69580e31932054c0a5845f00a20cd402088a50ab6201c22084e70249010612480ad0496024c02083f70d82139c13181250e421c6c15d40418082158413d86290d0619d454389d280a3117c37180510d82156c2b0809307ea163c08d40978122019c4dc801f14ca24f400388f303be006c515802f05a201340f681f509c2078c19a896b08c61b8c17586c1052607fc0684091927a001c47989b905a2006c515801f14ca08640a982e905ca08146ea81ed127a001c47989b9003628ac00f8a65005e01340fa84e108c6024419a88610fc6031402088988123118c01782d10dc60c8c360813307fa17e40a6811905ee041c04b81630e55019e49e800711e626e400f8a6505a2379400d8a2b005e022c02681df048a026c033824904a207b40fa84e105c60cd44b584630dc61b0409983f307fa17e41ef82950e0606cc391408b927a022c159895e8117001c479893d1372006c515808b043208e40a98d2a811724f4168824501210136003893d02ee013403282d1048a022c048c13112bd022e4dc801f14ca0b440f5821102ee022c4fb816b1811022e47989b9003628ac00f8a6505a205dc0d2802f1232329c531833503da064c6958a4f1932029c1604065864e257a026c93d14ba02f44af4007800e24f201ec32f1821008e666891a802302fc00f8314800f001c08184ab002202440bb8b848023001c011803d05ba25ac10e80df002100f60038103095a2c6406b88668047099c0034011857a040c23380dd01921a040bf84d902b221840a64007800e0b6c10c803d12a9001e02680110046255403282dd04d2097421982b5000e07b40444007800e0ec425a83b281130fcc20d807d04c901964aa804d00460224120822700ca0924406813104220f3a032c955004602240328a37063e05dc0268393002228cc4c98077065e28ea03bc5a90a9a1b0c30586db0b6d01965978a38807b008c12e808908660914406803d10990136011804d01ca2554032808b007a03ec0f7807701d200fa07dc84d04ba08f425040e580460b44219806512aa0ad458e404d85a210ca008c023009a004416d8219011209140f08954809b035c021884c8047008c02689ae8113018403280891099035e07482e881130b6c219407f80c22e4a011c02302062c4c03f8b19035607dc09c40398a9a16ac42b4023807203fc2ae8022807300e403fc02304760194109830080732c4c0d581391632008c01c80fb1099008e04481350362035c0ce8203043204040118139019607040f9820901ca28e44c4890f0de635fc0de8a3300fe2122104c10101ae008c09c819d043207de2568b3483e72be455489f68383035c08080230272067410c82bf04a6177c59a4023833a035c09a8065047e008a080c19d043a04d4080419d826a0704117837f079d040608082f716d6026a06bc19d01ad06c609a82d108660d5c5b54135826a084c1c080650492094c10c82f70d9e2cd40d8413585a22e7c5648101026a08bc12986cf1471076e15e8a38837b28dc0de8a3c839b28a4512890d145a182c27986f8837b2c8c51941a389ee02ca044c177039a02241248065034502260e6808902ee068c04682d103d603ec0f181f316fe0d5c10f82250cae06f20d1c2d10345070612480d700ca008a0d6c4630435067615781aa833307dc12c418186160a946ca40d981b20e842fb866282af076c627414f82ae23dc0ca814e82af1bcc0cd814f865a24720a4ca65029228bc24f8a3c82930c5447b801b137a05245298329063a24744d0814f14ca060439f8b7d16ba299c69389fa829f294c6bf8a64829305241cc89fb16ba29920a4c31511ee006c4de81490656299a0a4c149123a0c5447b8d15158d052618a88f700360ca44de40fd85aa0b9207dc0df01fe095a06ec0ff01ba06b40a4809a81a30a5438240bf85a22bd2022c953008a28aa05ec1ed02ee05c415b824a810f193c04d4057867a3592022c31f1322011405f89ad010e25cc1648339009602fc4d6801f145e364c4988057017e26b41828b7b151a1f940684087808a02fc4d6831f1322007c517832f145a364c498832d0da224342ee800f0ba227ac35280bd010e239c029830b032a)) (q (ReplayFast.packedGroup 6 0xeb405c88ed11c2052c4784151840a21a204fc4b7030a01d40f8809f0212127c6f380b982a21bc406281a6813f02e402cc09f00b1081e0f8818500ea0b540ce817903f6016405cc0b911ae23b436181ff817605ce02489c881731bc412d8033093e07fc0d34059841a05cc05c83a900b22aea0d3c1130de2096c01986db02a212cc0fe83bd034d07fe27981510de202f406241f182fe07c20fdc0eb05c9061624f8093147501d61458074818f05fc47e802319ee244c152860b018d01d6068807503f61bcc0c2804500360a3447441fd91ae23f44be897917a62a7445840fb81f626ca0fdc1fb01a201d20fdc01f17fa0a2c03c41f98c3e235a0f5c1eb0afd07de0ce824080af01e44d6404d80ae013203fc07f009900f601e804c8113022402641f5868a01320f7c1fd00990216042804c800b001402641af835e0132061c0c30099033e067804c817302e4026406980d201320f6caab009907ae28d804c83d3110402641e7864a01320f2cd410099078e107804c83c3098402641df84e201320e0c279009906f6139804c8363186c02641ab84f6013203ec07d00990696314804c833f09dc026419d83ce01320c9c2750099063e137804c830f0adc026418183da01320bfc32d009905de0688a2914ba26dc00d81e482c702ec064415994ba03444db803b02260792086c10d0099053e396873f11ee007c46d414b887a182c56d413b8b721b0c152843d0c162f72054cde7015104c6311804c8153236c27988e70f3e238409888d3027623c4045843d10622b6c02680a916cd04ee00f8d9311ed04c646d813111e2174400f8db711ed04c627988db03360a9409d88e7096604c209dc19b06fa1f9c54d804d16be358209ac4b30516238466a8adf01f104c657388e08077298400f803a8253294c00f89b2824b007c08dc0d1137104660f4804c821307ec02641078c5a0132082c4b3009633e200bc017009903ee00d88ec81cb2abc02640d583f20132068c3270099032608b8091863e0132032c30b0342034202bc01f0292250425b88f70616053c0eb81fb14a61b0c5fc80bb096621ec4c189fb0f82016c2dc823304060d5200ec01f0292250418586db0dee02ec43d89830ece34ac25980cb173627ea00bc091003e015c399831f003a03241968065061603946a28917002e249c36180bb01f625f200bc31f003a137c05e897d1a56122c24080d5002d02f619c857b017a1f9c0cf8a9b119d03960d084df01ca246c45887ed106e2ee425989f881cb068426f86db18ea1f9c3f68a9b106e1bdc5dc84b3156d019619680c900ae024418f801d0e660c9c26f80e5096e23d4478809711ae34ac11a848100ca110458b40978672011c135809681cb007426f80e480c7018c46940c980ae02440648105096e234a082c03304b603ee2438d2a81ab0194374810c8193015c048831f003a0c9c26f8113065a12dc05f85d9090e121446140bf89660372048c32715dd01ce47a80c51301015e0fd81e703f207b40eb832709be0c7c196826f04ea0b8c16f801d017e03241768401096612dc24f80dd00a2240401d89bb1366029c4d34051803e068406280d5003e014449589f913f6346c39989f480a3068400f80fb01221b6c36186f710f621e43f787670f4e1f0441b843f02020c2c02d85b9198a334402b812704660a1407a82030ee22bfc09d805105fe23f2028c30b00a201cc0ad410192821ccc49d40fb83422ee441d87ef18ea24fc05388f881bb035c47a88ed11a2238400f86db0d86066c47b86f70e660372064c0bf09be0ff426884d3099e046406480e581ae007c25984b711ea23dc47688d111c21b6c361873303361bdc06ec76111e1035e4ee88da819304440db80c9120200ec4dd89b3014e12cc4d340c98222118c00f81a10d8204a4259806f093e031406480d5926e27c4493830b01a30a9457340c9803e068407a80c9127e27e41858237054a0242064c1a10db61b0c37b887b10f21fbc3b388370a8210d405a80c904b60c2c08281c5128103260d080f519b6049c19b80c9020a0bec0c7809a8193316449040c5860e243c51d8a330d8602ea05fc21504460bb2047c181011d02f63f287e7151a2a6c2b940ad84220bea04bc6f9153a090a049c32f009901ee324807b1a010246685801f1a8a1ccc4d24041808225fa041c4f316410206391807b8e4a061c0d9406781020422032c2db113d014e22f846305a208a417280eb0bd608c2028c1951aa901364af8065012201ec4b08053009a25740498737128e014448f809711f6019c4ac8d1b0805019e032811100a6257c04987370106254c04b88fb128e014448f804d12ba019c12d8207012206844a184b3129a16ec02d8d4f064225140238339033e180c6b1409780ca014c4af80930e6e251c028891f0222020c4a9804d12ba02440d0807b12c213cc45887ed106e02b2049c05300f6024402682f319e601ec4b080bd012e1b1404940bd80ca02440cb807b12c213cc4af8053009a257443c883717722f5204bc09100f62584279885512c5019e029804d00f6258404880650222019c04182f312a6025c029804d12ba019c4a3809100ca014448f8c750fda20dc088808312a606844af80ad977209b204bc02f09e623ea033c09300f62584029895f0e6e258c36a80910d8a13ac37b895510f220dc5aa8053009a) (ReplayFast.packedGroup 6 0x12c00e801b009a235c06788d2809b0074049801f002601d40288941127e12fc02640518126012c00e801f00ea12fc0a48d9302b2033c4b6810b1301012e363801d003601d4017804b02fe0244049811700a223d419c8023127e13b40cd8181097e364c0ac84a105ca27e443282d50b6a2ee414e886b105e20c403f8061152a2a0441e816d0492284c2a68b37040619842c54051803a006c025817f0d8e00bc03a811700a212fc46988d1009202ea028c01d00961b1c017801b002601d4029804d1b26056408589bf114e0142029c8d311c2364c085815880a3007408b83390db60b2403a86c7024221bc3ee8311168221d441f84eb009605fc0178013009a364c0ac810b120e066c09e813f02822d4c14e82a70542072414280510302128417282d50fed014600c807f0b4e1d5c0e18290809b24ac0858177095a0772025c3050d8e00bc1738565002601d4048809302fe045c19c8031004600ec039857a8077006c47a84bf040227e40bb8033854a2192018c091022e0c1401782e700ea13ac05d899b0402031a017c01f00ea05244a083050122024c0bf811714ce02ec48e401d802601d406b8017935a0006049817f000226ea009c0d115de01d41b5801f002605244a0809314ce02440bf8117123a13cc5fe88f7002e067400e8a53018600ec03284b313f5007627986c30039005e009801f0126299c048811702fe247400b898305a201d4017804d1a5500be07880e30455005e03a84f3003e05244a0830501761b0c52981090179004e049801700260b5416b84b702a20b4c16886b90d7a00bc03a849f096600c426f8de704b6044c031806f0a02143c00589ed00f6019451b4031893e004c16a82d7096e054407886bf075a004c16882d3005e01d40bf8032802f004c16a82d7096e054406a80f105a20b4c0178075002e1afc24f86cf075a00c40bf807c802712dc0098075012605fc048811706d6012c089804911ea23440548071017d012e24f80530096014423f8d2a80a303540ce81ac8097007c02580590122045c049805300ea004c00b8733005e0dac36086e70e360bf407a84b30d9e01442468027033a07ac03680870102040449588f9014e24da043c07101b9020603a81a101020c2c04f8099146d01b600f891b11ea351449f89f903360a9418580da80a311ac03a83a909120b9406a81f7076210040368050810301d4279880111f2346c48b4071985e23d2036c90f09e63822028c2e503ae0dac03a805101b9014e048849f0126012c038802e8027012c049802f096e004c22f8053012201b40bf8071896601be02f8063022e0dac03a8a3b121e01f4279810903da02f40548a3700ca25b2036c45f08c61adc25b85fb08fe355c0b282e480a7004c35b84b70126060408980490122014c545815900da23d446888d7022e0ce409a4013810212dc0258059012600bc03a86c10dce1bac0bf806f002603c407181510da2127c58b84b3090e1224038807d0226177c05c407d811e045a038c6d105c6032c0bf8c990bd6073c0ba807103be1a1c21040718da205d403a81ab00e201f410882fd01ea0774043830b11d1021e4878a3b033613cc0ae87a50f26048c474406f82120302009c0750126012c0bf849f0d821bac0178033019e01d41b584b702fe06dc02586c10dce020402c802f1a561b4406a819d031e064c259815102ea01bc6ea8013010e1054209848c810f07d405a8086810301d4049804b00b212dc04081a5020e00bc0bf84b709661b440ba81130173056447a88d111da052c470408181021b9c58b80a58026002c0a840818d82029422f85f5010101663748aba8097024c02c804b0d7600bc03a817f017234ac368810902660fcc1fe82ed07bd02e6017807500b205fc24f8091006604241724033822e12dc0198d93011f017c031890f00e6243c2bd897480e71f943f38a8d153600d44bc89811ad21b0c5fb4033822e12dc01988e880b31ad411881d103a615842ad819d01de032c02584b7005e01d4368849f0126024464c811700b2147451d86db011e0314487807312f1023e46888ed00e71b0c35940598d6a01d462a8723066e0a6c0b08d930cfe19d40d5807100be243c02c8a3a80bf0dac4e481f880b3066c2798aa119a9012e24f86b5005e01d43968017009608c40e8855b01d603bc399872d06d601d42598c990122045c039803311a213cc06e403380e61b6c12d8033018a07f2025c6bb091a12cc172810901aa1bb4099402f86d601d402582d1005e06d4259805900be03540ce81ad0122024c171818f0326127c25b81b700de05446ea808f0d6a02e400b848d07620fc420981b3016a071205cc6b504021b4407b8143016a1c8c16683f10365023e1688dd50966127c1de802f0d821ba40d9814d15fe023c36880b90e4205f205ccb0d02a9023e367820a80bf0b440fd8d2b01e2038c0a8849f0395016608480588097017c0258109090a0832025c0b910020614378807500be005c25b8de704b600cc02582a5017204140d084b31a36045c37581e7011e241a025c0b900ea017c0c286f1002e012c67b40b9830a1bc403a805f002e12dc6f3825b0066068402584b309be027c361809902c625f204cc6c3054a026202fc05f0191027e4f880651499017e0f8818500ea081c259809f0d7a0b5c24f84b7077a017c0a880f10d7e))) (q (q (ReplayFast.packedGroup 6 0x1acc279887b10f214743f7883706f21504152843514ba0514165868f02ce062c09b871b0d020c6423182f080af0194695899505a2034401d8027038e329c5318091022e1b6c00389b90022067c68480630aca017415c8299022a015c4fb8a2b01620e6427b8bb70c16341c645814503e90196003822d1a56028c4ca4063949e0424695405f822e01664bf86450175015e00089f70b72293a029c0010cb60aa401d8c8a80a306240ea404d800226e2025c01b1371012609c8495021d00f6000803b803e26e201cc001127900ce06580e71746008a018c09b044202b2017c43105c900a61558022804f000453240238002246200ec2d5113d005e07580e301e2081411a401594c625fc36280ba80270464086400f802a0292000c0d100ea003c06b8013002e0004022400f8126004c00b80450036008c0d4801d001e23c403c88f5002e2a2c46988dd1116004c022807515ca0a0c47688e100620c0a007c013002e008c07480df095a024c3688177001e2b9451d802f03e621340098017008a01d427582d50122045c5af887517e228ca00ec013002e011401181a900ea007401380e901be04bc25f809310d627e416a8091022e246c01e898116320bf449f83370065009e00e8013002e011400d8846803b01d40098017008a006c01181a9019613ac017801d0da2068c418808b005231f447084a902d2009c0248078804f009c02f40298026005c02280750046032c01440318db60322017c013002e011400d87b711a1007637880750026005c022801b004606a4065802f003a00a402c402f833613ac00d810b013200a44708d9f11a500a625684bf006100760cd84eb003623b425f81a313e220c45dc4017802601d4017801700f20074068800100ad00760178013002e01e40264017805e00a4011801300ea1cdc396873302ee00e400b801d0076239c47a81a911a20b3c36284eb024221e4474883701160c5a01dc023002601d400d81a1145a24c4634830b18fa243427988b100ca02643f389eb144a2a6c08484a90df2009c1354017802601d40bf803b0226005a01dc049045a239c47a805911da1e7c029403992ce25cc00d88d6805f044401c873f0e5a00bc06b403999fa044400980d101ae00bc39981770046039c065801300ea12fc2568a21006313ac059883113da022c487402f803e2ff2014c0c90062008c009807501a2035c017872d0052239c47a81a90d8a07fc46840298062034406b802f0e5a004c399803b004601d407380df005221cc0ce84bf145a2434279817713d600e449880970276289201cc90d145a13cc0cd817705ce012c4188a9b039a156c01c404b977227aa014c02301be039c01880d101ae00bc39680130e6605dc01d8075007a13ac362812110f220dc014882b011612fc3fb40298046037c01880d101ae00bc39680130e6605dc01d803d01ce0ce403a86c5024221ec3f78243005221e441b84eb05ce0144025855b1226022c25f89f080a301d408581f2807b008c07380cb00ea246c276819b007a12fc4fc8bb915b22e8a01ec02301be21ac14782e70026294425f855b0376011c01e402f803e004c0178a2f0d8a269201dc0310046004c03a80ed01d22344473814f11ea2d7c43d87ef0076013606880d6807701e40b9857a806300ec0118063006203b4173801300a2013451240518026008c031803101da2434173805100e9018e1738023002601d4070803b121a0134512805181a2065c08889ad00ae091c00f81130e66018c336817709e60262026c111002601d408480d10122024c4d68057048e045c089804d00c500ee00d807501a20002018c1110046004c0bf80f2804703440498051003a008c0368a5100262894362807509d604a401d822d012205fc0188117122625e4090819b1a5621e406a819d106e20a405184bf040227c45dc817680db014401d822d003a004c03a8109012212fc0bf8d2b05ca045c0a380930d7a07b40bb806d008e35a447e898112da1fec276819b0ec101b6023897280a3008c009806d02120142036c0fb144901460498091022e34ac01d801d002601d40bf804d845a017c02c801b12e628b448684f3017900ee011801d002601d401d801b012605fc028804d00f2234c02480fb00b323d405488d080a304240c08936809b007401d8023002634ac17286bd009600f40bb8a8b03da24da025c01f002600f408081771b26052201ec091022e05fc0498075007a244c52884bf09da066c5af876113e100f604881170126004c03a84bf007224fc3cb892b09d6066c3b08b5e807312fc2ec80388077008c00e801f002601145178a2512621cb408481130156176417288e716061af401cc0a11381008e00e801f002601d40118045145e1ccc3368177007224c4089817f11ce243425f814b13d500e600f8013145e0114399866d02ee01d401c88e71a36032201cc013003e01143368a2f0e6605dc03a8c69121a13cc09d84bf13d5008e00e804b009a014401c80750de2008c4b4889b012235a418184bf12d900e6028802301262602011c22d003e004c03a82d117fa34ac0bf8091012603540ce81170072008c01e80a301fe2f1c01d40399a56075c116801f17fa1b1c275812110ea20fc25f8039040205dc09d81f2807300e405187f680a3006c03a888b11ba024c47a82cf0db60c0c3cf88e0809b) (ReplayFast.packedGroup 6 0x45c5fc887b10f21fbc3b38837176a214c0c68cc5066e001c00b80130b5a00c400d8401001e009c28e8dc2803700645fc887b0fde214c1858cc5031a0a1c40a8879106e111c0414017850a1dc43618bf910f61e9c27986090c220bd40a0815b00422412009c1a109e61b0c5fc887b0f4e033418587ef198a0064429818d039221d441f801119ae17043618bf910ea20fc66b830b10f61fbc0c6885310de1b6c2798019002215ac0098bef0d421ab409f825e802b0004048805e80271b6c18581a10d862db453d8183053e0a8c43d8875067a07243e0883f19ae15ac3ab854d005a055a006c0d10019003e017802b001d0036006800100490036026800d0017006c001c0030025002600b84df05a2096c08882d505ae0544169801b001a1af408b8093000225fc53183390db6002c01482c30012065400a80530089002e00d800d19b61f9c54d86f90dee180c36181ef149d002616981170126000453186db05a225fc19c801f002e096c08882d505ae05441b5801b001a1ae435e802905860ab40ca800b002a011400480350c0200dc01d81e106cd01165318a4f0d86341c0c1401785a2044416a82d702a2006c006801705a631bc049811704b6006c0068023000225fc53186c314720b0405d80328047000452740098046000409284d1099e014c004803a808700045314009801217d433b841f01a2010c16180450002012c009400980020022021c00f13c900fe017802b13a5009e395802680771c8c01340378e4a009a01ac649004d00c60a28026805f1ba4013402b8dce009a011c001153d000e00080028033000446240158036003408881ef020e06c40074013800223ca008c00113b500360008a2a800f016c5cb8127016e0c3a001c00712fe23144ed800914ba024c531800d02fe034404880231372045c19c82c9008e24f40c08003149e00440098a2b16be00240498a630122045c003897f059203444dc833910ea206c0bf8023001a2974023893d0302276c4628003149e00440098a2b09ee0e4c0218015005e032c23940158012024c5318091022e001c4bf82c901a226e419c8879106e05fc011800d14ba011c49e818113b623140018a4f0022004c51584f70d7a34940cc89f70116076a009c0eb075a1e1a008c01113b623140048a5d0126298c006817f004603444dc8091022e001c4bf83390592011c0018a4f127a060417286bd1a4a160c03081c1007d00464ed88c5001229740498a63001a05fc01180d11372024408b800712fe0ce416480470006293c01d802705c22cd42ad801309ce28e2001c6db0c161b0c03b8b6917a60474015886f027e1f7402a8002801b034400489b90de22974003897f001a0604084893d19a6293c68382a501221b0c027400d8012003459a8a5d000e25fc0bf84a105ca02440118867058e045c19c8011145612d44fb801504861fb441b80f90531005636d80190012297446289db127a005430586c317a616d408e886f10ea050409f87dd107e0c440188551038615aa018c5b5000615b4655830c8023001c4bf83390db600640048a5d118a276c5af886f10f61f743f78b410622090c09f893d002227dc00a824f10250056527816f00ce06f408f401182d601fc14e837903360ae2006c00914ba001c4bf82d5012606740bc8a6302fe008c048811705921b6c17280d101d626e451580350ff621bc43d87dd0fde0034188893d04aa0142006c0350485002608d800d0126298c0bf8023002203ac5158009149e001c4bf88c513b6007c0138015127a01a403589f70122045c01881da806b0ce4064401582fe008c049801101d628ac003809106d632fc08b801503b50046006819d01f9003608d8009149e001c6538a63002224f40bf802301921b0c006403382fe008a008c011166a060417240318b56153436686db073213dc361819b02422e845a88b5310de21e430486110fba2a5441b8289168209fc21f813d050d004600f802706d62cd40048a4f0cb6001c35c8d2505ae0b4c06a817f0126008c5318011030e0184124825302e2057c0468095006e0a5c3278c8b0e5606e402440118d86004408b4009800e05fc08480910262008c250811700122cd443382e501a6034404986bd145626e453180e50d8a1754008c93d001b01640ed4009800e25fc0488117059206bc366817f004604c408485650cb6276c00482d5012602142ad81e519c203441728a63127a174c1c989b919a6032c07586db067200d451583af015e1f3c36284f70802208443d878516921bec18885f10589001e168805701d62cd4074819d02f600cc52780d10ab600ec4dc8027002200c400380e50262078c2e98583075e06442098089170a04b409580b4800f01741688057166a001c1168033149e034401d8027033a156c51c84e703d612ac006405d80ae017459a403383b6015c59a803300bb07640818a388067034400385ad05a2329c531805701ce2cd401983c302f6045c01180eb145613dc36281bf019623144ed803b1372009c008819b024200c4437887b10ea027451c8a950f4e206c41f8b7f01b2080c5428389073e11e2019c05701d628ac4fb8033103621d46538a6301ce008c362809117f2045a02bc2d1194e298c00380630d8601946848d2b01a202440c78995033e00ec4dc811701fe097401386db05fa0cdc02b819b17f2)) (q (ReplayFast.packedGroup 2 0xc51580d1001626e2001c001000603444dc8009000e00f408482e502a603c400281e9007e0072003c007003e0344026400781a2024c021804d0006003400380230d860004116804100660c1c0b14007812600e40218003009a00cc006830b09e6068401180990032004436181110002297400a82e70122) (ReplayFast.packedGroup 0 0x2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2374563 : (runProg 6 (evenMask 217) (s2374563,get4 s2374563 0) p2374563).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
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
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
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
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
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
  intro h22 h43 h60 h64 h90 h92 h94 h108 h122 h123
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2374563 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3656,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z913,(R Z4116 u43 43),Z913,Z913⟩,Z1905,Z2748⟩,⟨⟨(R u7 Z306 7),Z3882,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u7 Z1137 7),Z2150,Z2894⟩,⟨⟨Z525,Z3965,Z525,Z525⟩,(R (R Z1392 u92 92) u123 123),Z2362,(R u94 Z3199 94)⟩,⟨⟨(R u71 Z746 71),Z4048,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1641,(R Z2591 u122 122),Z3390⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3715,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z954,(R Z4132 u43 43),Z954,Z954⟩,Z1957,Z2791⟩,⟨⟨(R u7 Z338 7),Z3908,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1191,(R u108 Z2253 108),(R u57 Z2920 57)⟩,⟨⟨(R Z568 u44 44),Z3982,(R Z568 u44 44),(R Z568 u44 44)⟩,(R u94 (R u90 Z1532 90) 94),Z2392,Z3252⟩,⟨⟨Z777,Z4064,Z777,Z777⟩,Z1732,(R Z2644 u123 123),Z3449⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3780,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1003,Z4148,Z1003,Z1003⟩,Z2030,Z2817⟩,⟨⟨(R u65 Z415 65),Z3931,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1227,(R u108 Z2270 108),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z609,Z3998,Z609,Z609⟩,Z1558,(R (R Z2461 u44 44) u64 64),Z3307⟩,⟨⟨(R u1 Z814 1),Z4080,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1817,Z2676,Z3515⟩⟩,⟨⟨⟨Z181,Z3831,Z181,Z181⟩,⟨Z1053,Z4164,Z1053,Z1053⟩,(R u121 Z2096 121),Z2863⟩,⟨⟨(R u90 Z472 90),Z3948,(R u90 Z472 90),(R u90 Z472 90)⟩,(R u94 (R u90 Z1320 90) 94),Z2330,(R u57 Z3123 57)⟩,⟨⟨(R u94 Z688 94),(R Z4015 u22 22),(R u94 Z688 94),(R u94 Z688 94)⟩,Z1595,(R u121 Z2532 121),Z3331⟩,⟨⟨Z891,Z4100,Z891,Z891⟩,(R u108 Z1859 108),Z2692,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3665,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z926,Z4120,Z926,Z926⟩,(R u37 Z1909 37),Z2758⟩,⟨⟨(R u71 Z319 71),Z3886,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u7 Z1148 7),(R u108 Z2158 108),Z2906⟩,⟨⟨Z538,Z3969,Z538,Z538⟩,Z1402,Z2369,Z3229⟩,⟨⟨Z758,Z4052,Z758,Z758⟩,(R u37 (R u1 Z1677 1) 37),Z2615,Z3424⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3755,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z966,Z4136,Z966,Z966⟩,(R u37 (R u7 Z1973 7) 37),Z2795⟩,⟨⟨(R u7 Z344 7),Z3916,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1205 u22 22),(R u108 Z2257 108),(R u57 Z2924 57)⟩,⟨⟨(R Z572 u44 44),Z3986,(R Z572 u44 44),(R Z572 u44 44)⟩,(R u94 (R u90 Z1538 90) 94),Z2409,(R Z3262 u123 123)⟩,⟨⟨Z788,Z4068,Z788,Z788⟩,Z1755,Z2648,Z3469⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3786,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1017 u92 92),Z4152,(R Z1017 u92 92),(R Z1017 u92 92)⟩,Z2050,Z2834⟩,⟨⟨Z436,Z3935,Z436,Z436⟩,(R u57 Z1248 57),(R u37 Z2278 37),(R u57 Z3010 57)⟩,⟨⟨Z626,(R Z4003 u22 22),Z626,Z626⟩,Z1563,Z2485,Z3313⟩,⟨⟨(R u65 Z840 65),Z4086,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1828,Z2680,Z3545⟩⟩,⟨⟨⟨Z187,Z3861,Z187,Z187⟩,(R Z1073 u69 69),Z2112,Z2878⟩,⟨⟨(R u90 Z480 90),(R Z3952 u43 43),(R u90 Z480 90),(R u90 Z480 90)⟩,Z1352,Z2340,(R u121 Z3143 121)⟩,⟨⟨(R u94 Z698 94),Z4036,(R u94 Z698 94),(R u94 Z698 94)⟩,Z1603,Z2562,Z3351⟩,⟨⟨Z897,Z4104,Z897,Z897⟩,(R u37 Z1880 37),Z2698,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3689,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z935,Z4124,Z935,Z935⟩,(R u37 Z1915 37),Z2770⟩,⟨⟨(R u71 Z327 71),Z3898,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u71 Z1165 71),(R u108 Z2200 108),Z2910⟩,⟨⟨Z546,Z3973,Z546,Z546⟩,(R Z1469 u30 30),Z2374,(R Z3233 u64 64)⟩,⟨⟨Z765,Z4056,Z765,Z765⟩,(R u101 (R u65 Z1704 65) 101),Z2620,Z3433⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3759,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z992,(R Z4140 u43 43),Z992,Z992⟩,(R u101 (R u71 Z1999 71) 101),Z2801⟩,⟨⟨(R u71 Z367 71),Z3922,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1215,(R u108 Z2262 108),(R u57 Z2928 57)⟩,⟨⟨Z577,Z3990,Z577,Z577⟩,(R u94 (R u90 Z1545 90) 94),Z2420,Z3293⟩,⟨⟨Z801,Z4072,Z801,Z801⟩,Z1761,Z2654,Z3500⟩⟩,⟨⟨⟨Z141,Z3816,Z141,Z141⟩,⟨(R Z1021 u92 92),Z4156,(R Z1021 u92 92),(R Z1021 u92 92)⟩,Z2056,Z2843⟩,⟨⟨Z447,Z3939,Z447,Z447⟩,(R u121 (R u90 Z1265 90) 121),(R u101 Z2310 101),(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨Z652,(R Z4007 u22 22),Z652,Z652⟩,Z1569,(R u57 Z2497 57),Z3318⟩,⟨⟨(R u65 Z853 65),Z4090,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1837,Z2684,Z3575⟩⟩,⟨⟨⟨Z247,Z3874,Z247,Z247⟩,(R u94 Z1116 94),(R Z2138 u44 44),(R Z2884 u64 64)⟩,⟨⟨(R u90 Z486 90),Z3956,(R u90 Z486 90),(R u90 Z486 90)⟩,Z1364,Z2344,Z3158⟩,⟨⟨(R u7 Z716 7),Z4040,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1623,Z2566,Z3373⟩,⟨⟨Z903,Z4108,Z903,Z903⟩,(R u101 Z1891 101),(R u37 Z2710 37),Z3620⟩⟩⟩,⟨⟨⟨⟨Z35,Z3708,Z35,Z35⟩,⟨Z945,Z4128,Z945,Z945⟩,(R u101 Z1936 101),Z2783⟩,⟨⟨(R u71 Z332 71),(R Z3902 u22 22),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u71 Z1174 71),(R Z2222 u123 123),(R u57 Z2916 57)⟩,⟨⟨Z557,(R Z3977 u60 60),Z557,Z557⟩,(R u94 Z1477 94),Z2380,Z3239⟩,⟨⟨Z772,Z4060,Z772,Z772⟩,Z1726,Z2630,Z3439⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3763,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z997,(R (R Z4144 u43 43) u60 60),Z997,Z997⟩,Z2023,Z2808⟩,⟨⟨(R u1 Z392 1),Z3926,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1223,(R u108 Z2266 108),(R u121 Z2941 121)⟩,⟨⟨(R Z593 u92 92),Z3994,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1554,Z2435,Z3298⟩,⟨⟨Z808,(R Z4076 u60 60),Z808,Z808⟩,(R Z1791 u43 43),Z2663,Z3509⟩⟩,⟨⟨⟨Z159,Z3827,Z159,Z159⟩,⟨Z1036,Z4160,Z1036,Z1036⟩,Z2064,Z2858⟩,⟨⟨Z458,Z3944,Z458,Z458⟩,(R u121 Z1274 121),(R u101 Z2317 101),(R u57 Z3111 57)⟩,⟨⟨(R Z675 u30 30),(R Z4011 u22 22),(R Z675 u30 30),(R Z675 u30 30)⟩,Z1590,(R u121 Z2519 121),Z3324⟩,⟨⟨Z868,Z4096,Z868,Z868⟩,(R Z1843 u44 44),Z2688,Z3582⟩⟩,⟨⟨⟨Z286,Z3878,Z286,Z286⟩,(R u94 Z1122 94),Z2142,Z2889⟩,⟨⟨Z499,Z3960,Z499,Z499⟩,(R Z1388 u92 92),Z2349,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R u71 Z736 71),Z4044,(R u71 Z736 71),(R u71 Z736 71)⟩,(R (R Z1630 u30 30) u64 64),Z2580,Z3384⟩,⟨⟨(R u90 Z907 90),Z4112,(R u90 Z907 90),(R u90 Z907 90)⟩,(R u101 Z1898 101),(R u101 Z2738 101),Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3660,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z917,(R Z4117 u43 43),Z917,Z917⟩,(R u37 Z1906 37),Z2753⟩,⟨⟨(R u7 Z315 7),Z3883,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u7 Z1139 7),Z2152,Z2896⟩,⟨⟨Z529,Z3966,Z529,Z529⟩,(R Z1393 u123 123),Z2366,(R u94 Z3200 94)⟩,⟨⟨(R u71 Z748 71),Z4049,(R u71 Z748 71),(R u71 Z748 71)⟩,(R Z1657 u92 92),(R Z2592 u122 122),Z3397⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3752,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z958,Z4133,Z958,Z958⟩,Z1958,Z2792⟩,⟨⟨(R u7 Z339 7),Z3910,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1199,(R u108 Z2254 108),(R u57 Z2921 57)⟩,⟨⟨(R Z569 u44 44),Z3983,(R Z569 u44 44),(R Z569 u44 44)⟩,(R u94 (R u90 Z1533 90) 94),Z2398,(R Z3258 u123 123)⟩,⟨⟨Z778,Z4065,Z778,Z778⟩,Z1735,(R Z2645 u123 123),Z3452⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3782,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1006,Z4149,Z1006,Z1006⟩,Z2031,Z2821⟩,⟨⟨(R u65 Z422 65),Z3932,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1229,(R u108 Z2271 108),(R u57 Z2951 57)⟩,⟨⟨(R Z621 u5 5),(R Z4000 u22 22),(R Z621 u5 5),(R Z621 u5 5)⟩,Z1559,(R u108 Z2462 108),Z3308⟩,⟨⟨(R u1 Z817 1),Z4082,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1818,Z2677,Z3519⟩⟩,⟨⟨⟨Z183,Z3832,Z183,Z183⟩,⟨Z1056,(R Z4165 u60 60),Z1056,Z1056⟩,(R u121 Z2100 121),Z2866⟩,⟨⟨(R u90 Z476 90),Z3949,(R u90 Z476 90),(R u90 Z476 90)⟩,(R u94 (R u90 Z1331 90) 94),Z2332,(R u121 Z3132 121)⟩,⟨⟨(R u94 Z690 94),(R Z4016 u22 22),(R u94 Z690 94),(R u94 Z690 94)⟩,Z1597,Z2537,Z3335⟩,⟨⟨(R u90 Z892 90),Z4101,(R u90 Z892 90),(R u90 Z892 90)⟩,Z1867,Z2693,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3666,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z928,Z4121,Z928,Z928⟩,(R u37 Z1911 37),Z2764⟩,⟨⟨(R u71 Z320 71),Z3895,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1151,Z2161,Z2907⟩,⟨⟨Z540,Z3970,Z540,Z540⟩,Z1411,Z2370,Z3230⟩,⟨⟨Z759,Z4053,Z759,Z759⟩,(R u101 (R u65 Z1692 65) 101),Z2616,Z3425⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3756,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z969,(R Z4137 u60 60),Z969,Z969⟩,(R u37 (R u7 Z1974 7) 37),Z2797⟩,⟨⟨Z360,Z3918,Z360,Z360⟩,Z1209,(R u108 Z2258 108),(R u57 Z2925 57)⟩,⟨⟨Z573,Z3987,Z573,Z573⟩,(R u94 (R u90 Z1539 90) 94),Z2411,(R Z3263 u123 123)⟩,⟨⟨Z790,Z4069,Z790,Z790⟩,Z1757,Z2650,Z3477⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3787,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1018 u92 92),Z4153,(R Z1018 u92 92),(R Z1018 u92 92)⟩,Z2051,Z2837⟩,⟨⟨Z440,Z3936,Z440,Z440⟩,(R u57 Z1250 57),(R u37 Z2285 37),(R u57 Z3012 57)⟩,⟨⟨(R Z646 u69 69),(R Z4004 u22 22),(R Z646 u69 69),(R Z646 u69 69)⟩,Z1565,Z2488,Z3314⟩,⟨⟨(R u65 Z845 65),(R Z4087 u43 43),(R u65 Z845 65),(R u65 Z845 65)⟩,Z1830,Z2681,Z3550⟩⟩,⟨⟨⟨Z189,Z3866,Z189,Z189⟩,(R Z1075 u69 69),Z2117,(R Z2880 u64 64)⟩,⟨⟨(R u90 Z482 90),Z3953,(R u90 Z482 90),(R u90 Z482 90)⟩,Z1358,Z2341,(R u121 Z3144 121)⟩,⟨⟨Z700,Z4037,Z700,Z700⟩,Z1606,Z2563,Z3352⟩,⟨⟨(R u90 Z899 90),Z4105,(R u90 Z899 90),(R u90 Z899 90)⟩,(R u37 (R Z1888 u5 5) 37),Z2700,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3690,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z938,Z4125,Z938,Z938⟩,(R u101 Z1932 101),(R Z2776 u22 22)⟩,⟨⟨(R u71 Z328 71),Z3899,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u71 Z1167 71),(R u108 Z2201 108),Z2911⟩,⟨⟨Z547,Z3974,Z547,Z547⟩,(R Z1470 u30 30),Z2377,(R Z3234 u64 64)⟩,⟨⟨Z768,(R Z4057 u43 43),Z768,Z768⟩,Z1712,Z2621,Z3434⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3760,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z994,(R Z4141 u43 43),Z994,Z994⟩,(R u101 (R u71 Z2000 71) 101),Z2803⟩,⟨⟨(R u71 Z369 71),(R Z3923 u43 43),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1219,(R u108 Z2263 108),(R u57 Z2929 57)⟩,⟨⟨(R u108 Z579 108),(R Z3991 u43 43),(R u108 Z579 108),(R u108 Z579 108)⟩,(R u94 Z1546 94),Z2427,Z3295⟩,⟨⟨Z802,Z4073,Z802,Z802⟩,Z1763,Z2657,Z3501⟩⟩,⟨⟨⟨Z155,Z3820,Z155,Z155⟩,⟨(R Z1022 u92 92),Z4157,(R Z1022 u92 92),(R Z1022 u92 92)⟩,Z2057,Z2850⟩,⟨⟨Z451,Z3940,Z451,Z451⟩,(R u121 (R u90 Z1268 90) 121),(R u101 Z2311 101),Z3105⟩,⟨⟨Z657,(R Z4008 u22 22),Z657,Z657⟩,Z1584,(R u57 Z2499 57),Z3319⟩,⟨⟨(R u65 Z856 65),Z4092,(R u65 Z856 65),(R u65 Z856 65)⟩,(R Z1839 u44 44),Z2685,Z3577⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u22 22),Z3875,(R (R Z270 u5 5) u22 22),(R (R Z270 u5 5) u22 22)⟩,(R u94 Z1117 94),(R Z2139 u44 44),(R Z2885 u64 64)⟩,⟨⟨Z488,(R Z3957 u60 60),Z488,Z488⟩,Z1365,Z2345,(R Z3179 u64 64)⟩,⟨⟨(R u7 Z719 7),Z4041,(R u7 Z719 7),(R u7 Z719 7)⟩,(R Z1627 u30 30),Z2567,Z3375⟩,⟨⟨(R u90 Z904 90),Z4109,(R u90 Z904 90),(R u90 Z904 90)⟩,(R u101 Z1892 101),(R u37 Z2716 37),Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3710,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z947,Z4129,Z947,Z947⟩,(R u101 Z1937 101),Z2786⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3905,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1175 71),(R u108 Z2250 108),(R u57 Z2917 57)⟩,⟨⟨Z558,Z3978,Z558,Z558⟩,Z1499,Z2381,Z3241⟩,⟨⟨Z774,Z4061,Z774,Z774⟩,Z1727,Z2632,Z3443⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3764,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z999,(R Z4145 u43 43),Z999,Z999⟩,Z2025,Z2811⟩,⟨⟨(R u1 Z398 1),Z3928,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1224,(R u108 Z2267 108),(R u121 Z2942 121)⟩,⟨⟨Z599,Z3995,Z599,Z599⟩,Z1555,(R (R Z2456 u44 44) u64 64),Z3301⟩,⟨⟨Z809,Z4077,Z809,Z809⟩,Z1799,Z2666,Z3510⟩⟩,⟨⟨⟨Z161,Z3828,Z161,Z161⟩,⟨Z1038,Z4161,Z1038,Z1038⟩,(R u57 Z2070 57),Z2859⟩,⟨⟨(R Z461 u26 26),Z3945,(R Z461 u26 26),(R Z461 u26 26)⟩,(R u121 Z1276 121),(R u101 Z2320 101),(R u57 Z3112 57)⟩,⟨⟨(R Z676 u30 30),(R Z4012 u22 22),(R Z676 u30 30),(R Z676 u30 30)⟩,Z1591,(R u121 Z2523 121),Z3325⟩,⟨⟨Z880,(R Z4097 u60 60),Z880,Z880⟩,(R Z1844 u44 44),Z2689,Z3583⟩⟩,⟨⟨⟨Z288,Z3879,Z288,Z288⟩,Z1125,(R Z2143 u44 44),Z2890⟩,⟨⟨(R Z515 u43 43),(R Z3961 u22 22),(R Z515 u43 43),(R Z515 u43 43)⟩,(R (R Z1389 u92 92) u123 123),Z2356,(R Z3183 u30 30)⟩,⟨⟨(R u71 Z739 71),Z4045,(R u71 Z739 71),(R u71 Z739 71)⟩,(R Z1631 u64 64),Z2583,Z3385⟩,⟨⟨(R u90 Z908 90),Z4113,(R u90 Z908 90),(R u90 Z908 90)⟩,(R u101 Z1899 101),(R u101 Z2740 101),Z3652⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3661,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z919,Z4118,Z919,Z919⟩,(R u37 Z1907 37),Z2754⟩,⟨⟨(R u7 Z316 7),Z3884,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u7 Z1141 7),(R u108 Z2154 108),Z2900⟩,⟨⟨Z531,Z3967,Z531,Z531⟩,Z1399,Z2367,(R Z3205 u122 122)⟩,⟨⟨(R u71 Z749 71),Z4050,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u37 (R u1 Z1666 1) 37),(R Z2593 u122 122),Z3401⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3753,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z961,Z4134,Z961,Z961⟩,(R u37 (R u7 Z1962 7) 37),Z2793⟩,⟨⟨(R u7 Z340 7),Z3914,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1200,(R u108 Z2255 108),(R u57 Z2922 57)⟩,⟨⟨(R Z570 u44 44),Z3984,(R Z570 u44 44),(R Z570 u44 44)⟩,(R u94 Z1534 94),(R Z2404 u43 43),(R Z3259 u123 123)⟩,⟨⟨Z780,Z4066,Z780,Z780⟩,Z1752,(R Z2646 u123 123),Z3454⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3783,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1009,(R Z4150 u60 60),Z1009,Z1009⟩,Z2033,Z2824⟩,⟨⟨(R u65 Z424 65),(R Z3933 u60 60),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1232,(R u108 Z2272 108),(R u57 Z2952 57)⟩,⟨⟨(R Z623 u5 5),(R Z4001 u22 22),(R Z623 u5 5),(R Z623 u5 5)⟩,Z1560,(R u108 Z2466 108),Z3309⟩,⟨⟨(R u1 Z823 1),Z4084,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1824,Z2678,Z3524⟩⟩,⟨⟨⟨Z184,Z3833,Z184,Z184⟩,⟨(R Z1070 u69 69),(R Z4166 u60 60),(R Z1070 u69 69),(R Z1070 u69 69)⟩,(R u121 Z2102 121),Z2869⟩,⟨⟨Z477,Z3950,Z477,Z477⟩,(R (R (R u90 Z1338 90) u92 92) u122 122),Z2335,(R u121 Z3137 121)⟩,⟨⟨(R u94 Z692 94),Z4034,(R u94 Z692 94),(R u94 Z692 94)⟩,Z1598,Z2541,Z3337⟩,⟨⟨Z894,Z4102,Z894,Z894⟩,(R u37 Z1873 37),Z2694,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3668,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z930,Z4122,Z930,Z930⟩,(R u37 Z1912 37),Z2765⟩,⟨⟨(R u71 Z321 71),Z3896,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1161 71),(R Z2168 u122 122),Z2908⟩,⟨⟨Z541,Z3971,Z541,Z541⟩,(R (R Z1418 u26 26) u60 60),Z2372,Z3231⟩,⟨⟨Z761,Z4054,Z761,Z761⟩,(R u101 (R u65 Z1698 65) 101),Z2618,Z3427⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3757,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z970,Z4138,Z970,Z970⟩,(R u101 (R u71 Z1988 71) 101),Z2798⟩,⟨⟨(R u71 Z361 71),Z3920,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1212,(R u108 Z2259 108),(R u57 Z2926 57)⟩,⟨⟨Z574,Z3988,Z574,Z574⟩,(R u94 (R u90 Z1543 90) 94),Z2414,Z3291⟩,⟨⟨Z795,Z4070,Z795,Z795⟩,Z1758,Z2651,Z3488⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3789,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1019,Z4154,Z1019,Z1019⟩,Z2053,Z2839⟩,⟨⟨Z441,Z3937,Z441,Z441⟩,(R u57 Z1251 57),(R u37 Z2291 37),(R u57 Z3014 57)⟩,⟨⟨(R Z649 u69 69),(R Z4005 u22 22),(R Z649 u69 69),(R Z649 u69 69)⟩,Z1566,(R u57 Z2490 57),Z3316⟩,⟨⟨(R u65 Z847 65),(R Z4088 u43 43),(R u65 Z847 65),(R u65 Z847 65)⟩,Z1831,Z2682,Z3572⟩⟩,⟨⟨⟨Z190,Z3868,Z190,Z190⟩,(R u94 Z1104 94),Z2126,(R Z2881 u64 64)⟩,⟨⟨(R u90 Z483 90),Z3954,(R u90 Z483 90),(R u90 Z483 90)⟩,Z1362,Z2342,(R u121 Z3150 121)⟩,⟨⟨Z705,Z4038,Z705,Z705⟩,Z1611,Z2564,Z3353⟩,⟨⟨(R u90 Z901 90),(R Z4106 u43 43),(R u90 Z901 90),(R u90 Z901 90)⟩,(R u101 Z1889 101),(R u37 Z2703 37),Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3696,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z940,(R Z4126 u60 60),Z940,Z940⟩,(R u101 Z1933 101),Z2780⟩,⟨⟨(R u71 Z330 71),Z3900,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1169 71),(R u108 Z2203 108),(R u57 Z2914 57)⟩,⟨⟨Z548,Z3975,Z548,Z548⟩,(R Z1472 u30 30),Z2378,(R Z3235 u64 64)⟩,⟨⟨Z770,Z4058,Z770,Z770⟩,Z1723,Z2624,Z3436⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3761,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z995,(R Z4142 u43 43),Z995,Z995⟩,Z2011,Z2805⟩,⟨⟨Z386,(R Z3924 u43 43),Z386,Z386⟩,Z1220,(R u108 Z2264 108),(R u121 Z2939 121)⟩,⟨⟨(R u108 Z581 108),Z3992,(R u108 Z581 108),(R u108 Z581 108)⟩,(R u94 Z1550 94),Z2430,Z3296⟩,⟨⟨Z805,Z4074,Z805,Z805⟩,Z1765,Z2659,Z3505⟩⟩,⟨⟨⟨Z156,Z3823,Z156,Z156⟩,⟨Z1023,Z4158,Z1023,Z1023⟩,Z2058,Z2855⟩,⟨⟨Z453,(R Z3941 u22 22),Z453,Z453⟩,(R u121 (R u90 Z1270 90) 121),(R u101 Z2313 101),(R u57 Z3106 57)⟩,⟨⟨Z659,(R (R Z4009 u22 22) u43 43),Z659,Z659⟩,Z1585,(R u57 Z2503 57),Z3321⟩,⟨⟨Z859,Z4093,Z859,Z859⟩,Z1841,Z2686,Z3578⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u22 22),Z3876,(R (R Z272 u5 5) u22 22),(R (R Z272 u5 5) u22 22)⟩,(R u94 Z1119 94),(R Z2140 u44 44),Z2886⟩,⟨⟨Z493,Z3958,Z493,Z493⟩,Z1366,Z2346,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R u7 Z720 7),(R Z4042 u43 43),(R u7 Z720 7),(R u7 Z720 7)⟩,(R (R Z1628 u30 30) u64 64),Z2568,Z3380⟩,⟨⟨(R u90 Z905 90),Z4110,(R u90 Z905 90),(R u90 Z905 90)⟩,(R u101 Z1895 101),(R u101 Z2729 101),Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3712,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z948,Z4130,Z948,Z948⟩,(R u101 Z1938 101),Z2788⟩,⟨⟨Z334,Z3906,Z334,Z334⟩,Z1182,(R u108 Z2251 108),(R u57 Z2918 57)⟩,⟨⟨Z560,Z3979,Z560,Z560⟩,(R u94 (R u90 Z1527 90) 94),Z2382,Z3246⟩,⟨⟨Z775,(R Z4062 u60 60),Z775,Z775⟩,Z1728,(R Z2641 u123 123),Z3445⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3776,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1000,(R Z4146 u43 43),Z1000,Z1000⟩,Z2028,Z2813⟩,⟨⟨(R u1 Z405 1),Z3929,(R u1 Z405 1),(R u1 Z405 1)⟩,Z1225,(R u108 Z2268 108),(R u121 Z2943 121)⟩,⟨⟨Z602,(R Z3996 u60 60),Z602,Z602⟩,Z1556,(R (R Z2458 u44 44) u64 64),Z3302⟩,⟨⟨Z810,Z4078,Z810,Z810⟩,Z1813,Z2674,Z3512⟩⟩,⟨⟨⟨Z164,Z3829,Z164,Z164⟩,⟨Z1041,(R Z4162 u60 60),Z1041,Z1041⟩,(R u57 Z2074 57),Z2860⟩,⟨⟨Z467,Z3946,Z467,Z467⟩,(R u121 Z1277 121),Z2325,(R u57 Z3116 57)⟩,⟨⟨(R Z678 u30 30),(R Z4013 u22 22),(R Z678 u30 30),(R Z678 u30 30)⟩,Z1592,(R u121 Z2525 121),Z3327⟩,⟨⟨(R (R Z885 u22 22) u26 26),(R Z4098 u60 60),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,(R u108 Z1852 108),Z2690,Z3589⟩⟩,⟨⟨⟨Z289,Z3880,Z289,Z289⟩,(R u7 Z1132 7),(R u108 Z2144 108),Z2891⟩,⟨⟨(R Z519 u43 43),Z3963,(R Z519 u43 43),(R Z519 u43 43)⟩,(R (R Z1390 u92 92) u123 123),Z2358,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨(R u71 Z742 71),Z4046,(R u71 Z742 71),(R u71 Z742 71)⟩,(R (R Z1632 u30 30) u64 64),(R Z2588 u122 122),Z3386⟩,⟨⟨Z909,Z4114,Z909,Z909⟩,(R u101 Z1901 101),(R u101 Z2742 101),Z3653⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3663,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z922,Z4119,Z922,Z922⟩,(R u37 Z1908 37),Z2755⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3885,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u7 Z1145 7),(R u108 Z2156 108),Z2904⟩,⟨⟨Z535,Z3968,Z535,Z535⟩,Z1400,Z2368,Z3211⟩,⟨⟨(R u71 Z751 71),Z4051,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u37 (R u1 Z1672 1) 37),Z2594,Z3413⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3754,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z964,Z4135,Z964,Z964⟩,(R u37 (R u7 Z1971 7) 37),Z2794⟩,⟨⟨(R u7 Z341 7),Z3915,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1202,(R u108 Z2256 108),(R u57 Z2923 57)⟩,⟨⟨(R Z571 u44 44),Z3985,(R Z571 u44 44),(R Z571 u44 44)⟩,(R u94 (R u90 Z1537 90) 94),(R Z2408 u43 43),(R Z3260 u123 123)⟩,⟨⟨Z785,Z4067,Z785,Z785⟩,Z1754,Z2647,Z3458⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3784,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1012,Z4151,Z1012,Z1012⟩,Z2034,Z2829⟩,⟨⟨(R u65 Z428 65),(R Z3934 u60 60),(R u65 Z428 65),(R u65 Z428 65)⟩,Z1235,(R u108 Z2274 108),(R u57 Z2954 57)⟩,⟨⟨(R Z625 u5 5),(R Z4002 u22 22),(R Z625 u5 5),(R Z625 u5 5)⟩,Z1562,(R u108 Z2468 108),Z3310⟩,⟨⟨Z833,Z4085,Z833,Z833⟩,Z1825,Z2679,Z3542⟩⟩,⟨⟨⟨Z186,Z3854,Z186,Z186⟩,⟨(R Z1072 u69 69),Z4167,(R Z1072 u69 69),(R Z1072 u69 69)⟩,(R u121 Z2106 121),Z2875⟩,⟨⟨(R u90 Z478 90),Z3951,(R u90 Z478 90),(R u90 Z478 90)⟩,Z1341,Z2339,(R u121 Z3142 121)⟩,⟨⟨(R u94 Z694 94),Z4035,(R u94 Z694 94),(R u94 Z694 94)⟩,Z1600,Z2560,Z3339⟩,⟨⟨(R u90 Z895 90),Z4103,(R u90 Z895 90),(R u90 Z895 90)⟩,(R u37 Z1879 37),Z2696,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3670,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z932,Z4123,Z932,Z932⟩,(R u37 Z1913 37),Z2767⟩,⟨⟨(R u71 Z322 71),Z3897,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u71 Z1163 71),(R u108 Z2197 108),Z2909⟩,⟨⟨Z545,(R Z3972 u43 43),Z545,Z545⟩,Z1447,Z2373,(R Z3232 u64 64)⟩,⟨⟨Z764,Z4055,Z764,Z764⟩,(R u101 (R u65 Z1703 65) 101),Z2619,Z3432⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3758,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z991,Z4139,Z991,Z991⟩,(R u101 (R u71 Z1997 71) 101),Z2799⟩,⟨⟨(R u71 Z366 71),Z3921,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1213,(R u108 Z2261 108),(R u57 Z2927 57)⟩,⟨⟨(R u108 Z576 108),Z3989,(R u108 Z576 108),(R u108 Z576 108)⟩,(R u94 (R u90 Z1544 90) 94),Z2418,Z3292⟩,⟨⟨Z799,(R Z4071 u43 43),Z799,Z799⟩,Z1760,Z2653,Z3495⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3792,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1020 u92 92),(R Z4155 u60 60),(R Z1020 u92 92),(R Z1020 u92 92)⟩,Z2054,Z2841⟩,⟨⟨Z444,Z3938,Z444,Z444⟩,(R u57 Z1253 57),(R u101 Z2304 101),(R u108 Z3095 108)⟩,⟨⟨(R Z651 u69 69),(R Z4006 u22 22),(R Z651 u69 69),(R Z651 u69 69)⟩,Z1568,(R u57 Z2493 57),Z3317⟩,⟨⟨(R u65 Z849 65),Z4089,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1834,Z2683,Z3574⟩⟩,⟨⟨⟨Z191,Z3873,Z191,Z191⟩,(R u94 Z1113 94),Z2135,(R Z2883 u64 64)⟩,⟨⟨(R u90 Z485 90),Z3955,(R u90 Z485 90),(R u90 Z485 90)⟩,Z1363,Z2343,Z3155⟩,⟨⟨(R u7 Z714 7),Z4039,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1612,Z2565,Z3372⟩,⟨⟨Z902,Z4107,Z902,Z902⟩,(R u101 Z1890 101),(R u37 Z2706 37),Z3619⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3707,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z943,(R Z4127 u60 60),Z943,Z943⟩,(R u101 Z1934 101),Z2781⟩,⟨⟨(R u71 Z331 71),(R Z3901 u22 22),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u71 Z1172 71),(R u108 Z2205 108),(R u57 Z2915 57)⟩,⟨⟨Z551,Z3976,Z551,Z551⟩,(R u94 Z1475 94),Z2379,(R Z3236 u64 64)⟩,⟨⟨Z771,Z4059,Z771,Z771⟩,Z1724,Z2627,Z3437⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3762,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z996,(R Z4143 u43 43),Z996,Z996⟩,Z2022,Z2806⟩,⟨⟨(R u1 Z389 1),Z3925,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1221,(R u108 Z2265 108),(R u121 Z2940 121)⟩,⟨⟨(R u108 Z587 108),Z3993,(R u108 Z587 108),(R u108 Z587 108)⟩,Z1553,Z2432,Z3297⟩,⟨⟨Z807,Z4075,Z807,Z807⟩,(R Z1787 u43 43),Z2660,Z3508⟩⟩,⟨⟨⟨Z158,Z3826,Z158,Z158⟩,⟨Z1034,(R Z4159 u60 60),Z1034,Z1034⟩,Z2059,Z2856⟩,⟨⟨Z455,Z3943,Z455,Z455⟩,(R u121 (R u90 Z1271 90) 121),(R u101 Z2316 101),(R u57 Z3110 57)⟩,⟨⟨(R Z673 u30 30),(R Z4010 u22 22),(R Z673 u30 30),(R Z673 u30 30)⟩,Z1586,(R u121 Z2516 121),Z3322⟩,⟨⟨Z864,Z4094,Z864,Z864⟩,(R Z1842 u44 44),Z2687,Z3579⟩⟩,⟨⟨⟨Z285,Z3877,Z285,Z285⟩,(R u94 Z1120 94),(R Z2141 u44 44),Z2887⟩,⟨⟨Z496,Z3959,Z496,Z496⟩,Z1384,Z2348,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R u7 Z723 7),Z4043,(R u7 Z723 7),(R u7 Z723 7)⟩,(R (R Z1629 u30 30) u64 64),Z2577,Z3382⟩,⟨⟨Z906,(R Z4111 u60 60),Z906,Z906⟩,(R u101 Z1896 101),(R u101 Z2732 101),Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3713,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z952,Z4131,Z952,Z952⟩,(R u101 Z1939 101),Z2790⟩,⟨⟨(R u7 Z337 7),Z3907,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1187,(R u108 Z2252 108),(R u57 Z2919 57)⟩,⟨⟨Z567,(R Z3980 u22 22),Z567,Z567⟩,(R u94 (R u90 Z1531 90) 94),Z2385,Z3247⟩,⟨⟨Z776,Z4063,Z776,Z776⟩,Z1729,(R Z2642 u123 123),Z3446⟩⟩,⟨⟨⟨Z87,Z3778,Z87,Z87⟩,⟨Z1002,Z4147,Z1002,Z1002⟩,Z2029,Z2815⟩,⟨⟨Z410,Z3930,Z410,Z410⟩,Z1226,(R u108 Z2269 108),(R u121 Z2944 121)⟩,⟨⟨Z605,Z3997,Z605,Z605⟩,Z1557,(R (R Z2460 u44 44) u64 64),Z3303⟩,⟨⟨Z811,Z4079,Z811,Z811⟩,Z1814,Z2675,Z3514⟩⟩,⟨⟨⟨Z179,Z3830,Z179,Z179⟩,⟨(R (R Z1046 u5 5) u22 22),Z4163,(R (R Z1046 u5 5) u22 22),(R (R Z1046 u5 5) u22 22)⟩,(R u121 Z2093 121),Z2862⟩,⟨⟨(R u90 Z469 90),Z3947,(R u90 Z469 90),(R u90 Z469 90)⟩,(R u94 (R u90 Z1319 90) 94),Z2329,(R u57 Z3118 57)⟩,⟨⟨(R u94 Z681 94),(R (R Z4014 u22 22) u60 60),(R u94 Z681 94),(R u94 Z681 94)⟩,Z1594,(R u121 Z2529 121),Z3328⟩,⟨⟨(R Z887 u22 22),Z4099,(R Z887 u22 22),(R Z887 u22 22)⟩,(R u108 Z1858 108),Z2691,Z3591⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3881,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u7 Z1135 7),(R u108 Z2147 108),Z2892⟩,⟨⟨Z522,Z3964,Z522,Z522⟩,(R (R Z1391 u92 92) u123 123),Z2361,(R u94 Z3194 94)⟩,⟨⟨(R u71 Z745 71),(R Z4047 u60 60),(R u71 Z745 71),(R u71 Z745 71)⟩,(R u94 Z1634 94),(R Z2589 u122 122),Z3388⟩,⟨⟨(R u90 Z910 90),Z4115,(R u90 Z910 90),(R u90 Z910 90)⟩,(R u101 (R Z1904 u69 69) 101),(R u101 Z2745 101),Z3654⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2374563 ok2374563)
