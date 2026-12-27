import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2478316 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3391829) (lf 155653) (lf 155653)) (node (lf 55528894275589) (lf 126458870415456) (lf 55528894275589) (lf 55528894275589)) (lf 14564237449) (lf 1908841)) (node (node (lf 647215) (lf 3539327) (lf 647215) (lf 647215)) (lf 10994736874783114616866) (lf 14295916691) (lf 7315529777)) (node (node (lf 7822230220957683957892) (lf 123155772080156) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 97318457376912) (lf 6376087635) (lf 1153060609606910172)) (node (node (lf 1302559) (lf 12482797626) (lf 1302559) (lf 1302559)) (lf 139100905971869) (lf 9371954918371161129118) (lf 3522841))) (node (node (node (lf 1409392645) (lf 3408225) (lf 1409392645) (lf 1409392645)) (lf 125905692565637) (lf 1925325) (lf 109412288176133265261609002)) (node (node (lf 10805715081) (lf 1105984) (lf 10805715081) (lf 10805715081)) (lf 130304812884133) (lf 117112149942421) (lf 13651140118577370775602)) (node (node (lf 7895918115861830975622) (lf 123156577386536) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12617949332) (lf 53332555816989) (lf 141304358756543)) (node (node (lf 12819095703) (lf 14362001472) (lf 12819095703) (lf 12819095703)) (lf 69823216705567) (lf 141302345375905) (lf 3522857))) (node (node (node (lf 1122439) (lf 3539303) (lf 1122439) (lf 1122439)) (lf 127004935774371) (lf 15906513101) (lf 7315693645)) (node (node (lf 945840594210685075) (lf 16912539772) (lf 945840594210685075) (lf 945840594210685075)) (lf 7449600047) (lf 119311441748119) (lf 17181769944)) (node (node (lf 972865490711134344) (lf 125355869110316) (lf 972865490711134344) (lf 972865490711134344)) (lf 3691421721) (lf 139103053766813) (lf 3285391)) (node (node (lf 88521357631641) (lf 15435874371) (lf 88521357631641) (lf 88521357631641)) (lf 565315) (lf 13134568226422340206660) (lf 3178809))) (node (node (node (lf 1155085) (lf 3449251) (lf 1155085) (lf 1155085)) (lf 92919941079177) (lf 1712209) (lf 1067481769849749676)) (node (node (lf 99516339626131) (lf 123155503644696) (lf 99516339626131) (lf 99516339626131)) (lf 4362477615) (lf 15101272279) (lf 17114816699)) (node (node (lf 1286173) (lf 138550545711156) (lf 1286173) (lf 1286173)) (lf 11585104751532957909034) (lf 53332690034775) (lf 3326221)) (node (node (lf 87650737709102135901454371) (lf 16912449615) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 14295801989) (lf 1892455) (lf 3547567)))) (node (node (node (node (lf 1204357) (lf 3539285) (lf 1204357) (lf 1204357)) (node (lf 125905424130211) (lf 138553766936676) (lf 125905424130211) (lf 125905424130211)) (lf 972891882010476680) (lf 7047258153)) (node (node (lf 1433745) (lf 10470088732) (lf 1433745) (lf 1433745)) (lf 129205167038635) (lf 8043744303020015894674) (lf 1657385143260282928)) (node (node (lf 47832446984211) (lf 139648446742556) (lf 47832446984211) (lf 47832446984211)) (lf 3557187619) (lf 14967087323) (lf 1153060608667254972)) (node (node (lf 4228112411) (lf 116560715481146) (lf 4228112411) (lf 4228112411)) (lf 1135011022429847708) (lf 53332690018385) (lf 3391773))) (node (node (node (lf 11074084997) (lf 3539297) (lf 11074084997) (lf 11074084997)) (lf 8412490009117514285188) (lf 1925315) (lf 16040943843)) (node (node (lf 14027071633) (lf 1695879) (lf 14027071633) (lf 14027071633)) (lf 8707709976289488486540) (lf 990910679573217476) (lf 16779067602)) (node (node (lf 1677910037) (lf 139649252048936) (lf 1677910037) (lf 1677910037)) (lf 1499191) (lf 68725987057749) (lf 1153061708313116862)) (node (node (lf 18144022470681) (lf 16912449600) (lf 18144022470681) (lf 18144022470681)) (lf 105015911309471) (lf 7181475939) (lf 3391789))) (node (node (node (lf 1122313) (lf 3244399) (lf 1122313) (lf 1122313)) (lf 127005875298467) (lf 14832738445) (lf 68726792429613)) (node (node (lf 46731190509587) (lf 92369177608216) (lf 46731190509587) (lf 46731190509587)) (lf 11745452199) (lf 999917878962176150) (lf 8389615723)) (node (node (lf 32437539397651) (lf 100067638165556) (lf 32437539397651) (lf 32437539397651)) (lf 4362510377) (lf 123709890863261) (lf 3416479)) (node (node (lf 123705863938201) (lf 17046683715) (lf 123705863938201) (lf 123705863938201)) (lf 1614019) (lf 13134568226422339960868) (lf 3326265))) (node (node (node (lf 9887797112474236461060) (lf 3391869) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 1044931881915957412) (lf 15101206733) (lf 8523735147)) (node (node (lf 99516339658901) (lf 139648178307096) (lf 99516339658901) (lf 99516339658901)) (lf 35737416605713) (lf 14564384921) (lf 2072701)) (node (node (lf 10478164982626875818004) (lf 12214362166) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 1126004373065261226) (lf 53332690001951) (lf 3260687)) (node (node (lf 11476983971) (lf 117661971955796) (lf 11476983971) (lf 11476983971)) (lf 8412670172895966150788) (lf 108202919607636519910162470) (lf 3227975)))) (node (node (node (node (lf 1335431) (lf 3490135) (lf 1335431) (lf 1335431)) (node (lf 99517413531813) (lf 139654889193596) (lf 99517413531813) (lf 99517413531813)) (lf 1044953874766004360) (lf 1908967)) (node (node (lf 927837191354318982) (lf 11543830572) (lf 927837191354318982) (lf 927837191354318982)) (lf 1053944579064422562) (lf 12544182333624451366932) (lf 974947)) (node (node (lf 118207768879251) (lf 102265856147496) (lf 118207768879251) (lf 118207768879251)) (lf 3959840787) (lf 16846151899) (lf 69826438225983)) (node (node (lf 6375858207) (lf 126456320278586) (lf 6375858207) (lf 6375858207)) (lf 35738356244527) (lf 53332287299617) (lf 3490079))) (node (node (node (lf 11074183301) (lf 3457381) (lf 11074183301) (lf 11074183301)) (lf 1368103) (lf 5436448837) (lf 9224444023324234498218)) (node (node (lf 1812127763) (lf 14362402902) (lf 1812127763) (lf 1812127763)) (lf 3288719399) (lf 990910679573102740) (lf 7986798679)) (node (node (lf 88520954929301) (lf 11543248940) (lf 88520954929301) (lf 88520954929301)) (lf 104465886920854) (lf 68725987057693) (lf 17249050849)) (node (node (lf 35736342732825) (lf 14227767363) (lf 35736342732825) (lf 35736342732825)) (lf 140200551833775) (lf 15504023779) (lf 3211569))) (node (node (node (lf 92918464454789) (lf 3408241) (lf 92918464454789) (lf 92918464454789)) (lf 8486322024707362447494) (lf 663631) (lf 130307900350637)) (node (node (lf 46732801155093) (lf 102264782405656) (lf 46732801155093) (lf 46732801155093)) (lf 16040452263) (lf 1777753) (lf 8523833435)) (node (node (lf 10404368998033204142098) (lf 13087703092) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1405158271735988264) (lf 139103053717661) (lf 3547567)) (node (node (lf 1008894837821505680) (lf 14362001487) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 1613893) (lf 125909316706469) (lf 3326271))) (node (node (node (lf 95118293049477) (lf 3506557) (lf 95118293049477) (lf 95118293049477)) (lf 1400875) (lf 1728595) (lf 110621361574202983892762670)) (node (node (lf 117110136316053) (lf 100066027552796) (lf 117110136316053) (lf 117110136316053)) (lf 4362477609) (lf 14564368537) (lf 1711436586065690716)) (node (node (lf 121506572230805) (lf 116560447045686) (lf 121506572230805) (lf 121506572230805)) (lf 103916399665325) (lf 105785658228184424664121374) (lf 3490067)) (node (node (lf 1351717) (lf 138552693194836) (lf 1351717) (lf 1351717)) (lf 15503909063) (lf 128108608413863) (lf 3195211)))) (node (node (node (node (lf 873787397950718084) (lf 3211615) (lf 873787397950718084) (lf 873787397950718084)) (lf 125906229469349) (lf 12175328519692063703106) (lf 15638241449)) (node (node (lf 5435957257) (lf 12214919222) (lf 5435957257) (lf 5435957257)) (lf 103915460059301) (lf 119311307530437) (lf 1007699)) (node (node (lf 100615985488019) (lf 11274936360) (lf 100615985488019) (lf 100615985488019)) (lf 3557072917) (lf 9224371956933029675162) (lf 14093884496544365527102)) (node (node (lf 14966595743) (lf 1597504) (lf 14966595743) (lf 14966595743)) (lf 69823350956079) (lf 12986944728738332016672) (lf 3227943))) (node (node (node (lf 73735) (lf 3408231) (lf 73735) (lf 73735)) (lf 56628540203047) (lf 6241755205) (lf 7315742765)) (node (node (lf 10403094675) (lf 15301927012) (lf 10403094675) (lf 10403094675)) (lf 4228243499) (lf 103367511432038939215151126) (lf 17181769944)) (node (node (lf 720660063086346376) (lf 13892943916) (lf 720660063086346376) (lf 720660063086346376)) (lf 104465886920854) (lf 123709890978005) (lf 3195139)) (node (node (lf 53330676293661) (lf 15033172035) (lf 53330676293661) (lf 53330676293661)) (lf 4362592305) (lf 15504007331) (lf 3506485))) (node (node (node (lf 92919001391241) (lf 3359091) (lf 92919001391241) (lf 92919001391241)) (lf 57727649128487) (lf 1712335) (lf 130307497500845)) (node (node (lf 83417800140907063963435012) (lf 10201194520) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 26941189365801) (lf 53332287332377) (lf 16980599003)) (node (node (lf 120409073885339) (lf 117659824472116) (lf 120409073885339) (lf 120409073885339)) (lf 34638576115739) (lf 9298167940976811278492) (lf 3178765)) (node (node (lf 2885984291) (lf 15301640271) (lf 2885984291) (lf 2885984291)) (lf 11953940561512599404548) (lf 1062977070778040484) (lf 3440961))) (node (node (node (lf 647185) (lf 3408255) (lf 647185) (lf 647185)) (lf 58826892337187) (lf 6107619411) (lf 1144045712428351662)) (node (node (lf 117110136283269) (lf 10469629980) (lf 117110136283269) (lf 117110136283269)) (lf 97318524526761) (lf 15101272217) (lf 139105067180253)) (node (node (lf 8117288054694580748428) (lf 126456051843126) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 139100906021037) (lf 140202833862815) (lf 3277079)) (node (node (lf 55528357437477) (lf 126458199326806) (lf 55528357437477) (lf 55528357437477)) (lf 13356277897) (lf 1071984270166999206) (lf 3178833))))) (node (node (node (node (node (lf 155655) (lf 3424597) (lf 155655) (lf 155655)) (node (lf 88253503491431971867082756) (lf 138553498501216) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 15637979273) (lf 7047274597)) (node (node (lf 9961593105864873607174) (lf 10200743943) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 10994736881380318601250) (lf 14698602707) (lf 7047094321)) (node (node (lf 1237015) (lf 125354795368476) (lf 1237015) (lf 1237015)) (lf 97318323159184) (lf 6376087579) (lf 1153060609606910140)) (node (node (lf 2214846491) (lf 13087752250) (lf 2214846491) (lf 2214846491)) (lf 139100905906333) (lf 9371950412022486253726) (lf 3195163))) (node (node (node (lf 4630618117) (lf 3440993) (lf 4630618117) (lf 4630618117)) (lf 125906229436549) (lf 1794255) (lf 16040960235)) (node (node (lf 11879456905) (lf 1597575) (lf 11879456905) (lf 11879456905)) (lf 130303739076749) (lf 121510599237829) (lf 2056419)) (node (node (lf 7896026205551422750854) (lf 125355600674856) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12148048020) (lf 68725718605909) (lf 1153061709118554334)) (node (node (lf 14966579351) (lf 15033172032) (lf 14966579351) (lf 14966579351)) (lf 96111964126363120197550110) (lf 8302034753247350751392) (lf 3195179))) (node (node (node (lf 1237127) (lf 3359083) (lf 1237127) (lf 1237127)) (lf 100617059377319) (lf 14832738501) (lf 7315693613)) (node (node (lf 1220629) (lf 17046683655) (lf 1220629) (lf 1220629)) (lf 11879702695) (lf 122610110881943) (lf 17181769944)) (node (node (lf 972865490711117960) (lf 126455380754476) (lf 972865490711117960) (lf 972865490711117960)) (lf 4362526761) (lf 123709890928845) (lf 3293443)) (node (node (lf 123705863954589) (lf 15436636262) (lf 123705863954589) (lf 123705863954589)) (lf 581699) (lf 13134568226422340206628) (lf 3211577))) (node (node (node (lf 24740957921293) (lf 3187075) (lf 24740957921293) (lf 24740957921293)) (lf 128104447402149) (lf 6510223437) (lf 1135037413527748780)) (node (node (lf 117108525670547) (lf 125354526933016) (lf 117108525670547) (lf 117108525670547)) (lf 35737416605737) (lf 123709622509721) (lf 16846250171)) (node (node (lf 18143888236557) (lf 139650057355316) (lf 18143888236557) (lf 18143888236557)) (lf 11585104751532957909018) (lf 69825498701915) (lf 3162383)) (node (node (lf 11208532131) (lf 16913129596) (lf 11208532131) (lf 11208532131)) (lf 15369543813) (lf 57731273482311) (lf 3178821)))) (node (node (node (node (lf 1335429) (lf 3359063) (lf 1335429) (lf 1335429)) (node (lf 99517413499043) (lf 139653278580836) (lf 99517413499043) (lf 99517413499043)) (lf 1044949476048404616) (lf 15638257893)) (node (node (lf 1433759) (lf 11274616839) (lf 1433759) (lf 1433759)) (lf 129205167022243) (lf 1744981) (lf 1657385142991847472)) (node (node (lf 47832447049751) (lf 94569274638376) (lf 47832447049751) (lf 47832447049751)) (lf 3557187603) (lf 16846135515) (lf 2089087)) (node (node (lf 6375596059) (lf 117660227125306) (lf 6375596059) (lf 6375596059)) (lf 1135011022027194524) (lf 53332689952801) (lf 3440925))) (node (node (node (lf 13221568645) (lf 3375461) (lf 13221568645) (lf 13221568645)) (lf 8412526037914533249156) (lf 1925339) (lf 16846282987)) (node (node (lf 14027202705) (lf 14227767303) (lf 14027202705) (lf 14027202705)) (lf 8707709974640019669132) (lf 990910679573217428) (lf 8523800679)) (node (node (lf 2214797335) (lf 98967589650476) (lf 2214797335) (lf 2214797335)) (lf 4228309015) (lf 53332555767837) (lf 1148555359906676926)) (node (node (lf 35736342749213) (lf 17046683712) (lf 35736342749213) (lf 35736342749213)) (lf 140200551866551) (lf 6778806307) (lf 3457325))) (node (node (node (lf 22541666230281) (lf 3285391) (lf 22541666230281) (lf 22541666230281)) (lf 127005875364007) (lf 15906480269) (lf 59930162339885)) (node (node (lf 46732801122323) (lf 94568200896536) (lf 46732801122323) (lf 46732801122323)) (lf 12819226795) (lf 972895731106496662) (lf 8389615707)) (node (node (lf 50029725442067) (lf 102266661453876) (lf 50029725442067) (lf 50029725442067)) (lf 4362510361) (lf 139103322218653) (lf 3449251)) (node (node (lf 123705863938193) (lf 17047249022) (lf 123705863938193) (lf 123705863938193)) (lf 1630403) (lf 128108474425541) (lf 3359035))) (node (node (node (lf 9887797121270329483268) (lf 3416479) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1044928033423917192) (lf 123709085556881) (lf 8523735143)) (node (node (lf 117108525703317) (lf 92369446043676) (lf 117108525703317) (lf 117108525703317)) (lf 4362477613) (lf 15101272277) (lf 1711436586065690716)) (node (node (lf 10478164982626875768844) (lf 13087719478) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 1126004373065261210) (lf 69825498701855) (lf 3293455)) (node (node (lf 15235080355) (lf 123159530176596) (lf 15235080355) (lf 15235080355)) (lf 1630279) (lf 108203214755541699262988326) (lf 3260743)))) (node (node (node (node (lf 1335443) (lf 3539287) (lf 1335443) (lf 1335443)) (lf 95119098552453) (lf 647245) (lf 15638257833)) (node (node (lf 1187857) (lf 12080021511) (lf 1187857) (lf 1187857)) (lf 1417261) (lf 12544200348022960848916) (lf 974931)) (node (node (lf 100615985504407) (lf 11274813480) (lf 100615985504407) (lf 100615985504407)) (lf 1482805) (lf 14967070875) (lf 14093884496544902529118)) (node (node (lf 86441664369572614550798358) (lf 138550948364346) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 35738356244511) (lf 12986944728738600517712) (lf 3359011))) (node (node (node (lf 13221666949) (lf 3506533) (lf 13221666949) (lf 13221666949)) (lf 56628003282983) (lf 6241787981) (lf 1941613)) (node (node (lf 3422773267) (lf 15033171975) (lf 3422773267) (lf 3422773267)) (lf 4228259887) (lf 1761367) (lf 7986798647)) (node (node (lf 84122774184073) (lf 11543273516) (lf 84122774184073) (lf 84122774184073)) (lf 12752183462) (lf 68725718556749) (lf 141304291885280)) (node (node (lf 53328528777241) (lf 14228676692) (lf 53328528777241) (lf 53328528777241)) (lf 140200551833759) (lf 15772459235) (lf 3375413))) (node (node (node (lf 92919001325701) (lf 3441009) (lf 92919001325701) (lf 92919001325701)) (lf 1384489) (lf 647239) (lf 139104127639725)) (node (node (lf 46731190509573) (lf 10201071640) (lf 46731190509573) (lf 46731190509573)) (lf 16040583343) (lf 53332287348821) (lf 8523833403)) (node (node (lf 10404369013426501148690) (lf 12080242740) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1405152774043533336) (lf 139103053652125) (lf 3178761)) (node (node (lf 1008894837687255184) (lf 14362992726) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 55531042086981) (lf 130307766132901) (lf 3350935))) (node (node (node (lf 112711552966797) (lf 3539325) (lf 112711552966797) (lf 112711552966797)) (lf 25841543503907) (lf 5839167571) (lf 140203773485287)) (node (node (lf 99516339626117) (lf 102265050841116) (lf 99516339626117) (lf 99516339626117)) (lf 3288670225) (lf 14564368537) (lf 208915598770268)) (node (node (lf 121508719763613) (lf 117659958689846) (lf 121508719763613) (lf 121508719763613)) (lf 103916399665309) (lf 105785658223678075989245982) (lf 3195157)) (node (node (lf 55528088969251) (lf 139652204838996) (lf 55528088969251) (lf 55528088969251)) (lf 8486466157489704943750) (lf 131407143526567) (lf 3244363)))) (node (node (node (node (lf 1089541) (lf 3277151) (lf 1089541) (lf 1089541)) (lf 125905424130181) (lf 1695949) (lf 1908905)) (node (node (lf 5436088337) (lf 12482723847) (lf 5436088337) (lf 5436088337)) (lf 103915728511141) (lf 119311307530389) (lf 1007667)) (node (node (lf 118209782145171) (lf 13892911144) (lf 118209782145171) (lf 118209782145171)) (lf 1387137825643986964) (lf 1810525) (lf 14093884494345342271550)) (node (node (lf 10671579287) (lf 647232) (lf 10671579287) (lf 10671579287)) (lf 69823350956063) (lf 12986944727638820388896) (lf 3309863))) (node (node (node (lf 188423) (lf 3424615) (lf 188423) (lf 188423)) (lf 88858040197222780681601030) (lf 5167947789) (lf 59930565189677)) (node (node (lf 14161191059) (lf 15435874311) (lf 14161191059) (lf 14161191059)) (lf 7449468971) (lf 103367511405016791359471638) (lf 2097384)) (node (node (lf 7969714099905612644488) (lf 116559775957036) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 104465886920854) (lf 123709890977949) (lf 3227907)) (node (node (lf 53328528744465) (lf 15033983072) (lf 53328528744465) (lf 53328528744465)) (lf 4362592289) (lf 15772442787) (lf 3522869))) (node (node (node (lf 10268844169) (lf 3391859) (lf 10268844169) (lf 10268844169)) (lf 3288670245) (lf 1695943) (lf 139104127393965)) (node (node (lf 86321931657363) (lf 13892780056) (lf 86321931657363) (lf 86321931657363)) (lf 35737416622125) (lf 14564384981) (lf 16980598971)) (node (node (lf 981871590655615122) (lf 123157382692916) (lf 981871590655615122) (lf 981871590655615122)) (lf 34638576050203) (lf 9298154428528259072156) (lf 3195149)) (node (node (lf 2886000675) (lf 15302516836) (lf 2886000675) (lf 2886000675)) (lf 14295867589) (lf 1044961022799544484) (lf 3473729))) (node (node (node (lf 385031) (lf 3441023) (lf 385031) (lf 385031)) (lf 58827831877675) (lf 5839151123) (lf 7449976913)) (node (node (lf 6641530511650192507012) (lf 13892812828) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 97318390276241) (lf 1777817) (lf 141304224653533)) (node (node (lf 8117414157133615939732) (lf 138550679928886) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 139100906021021) (lf 140202699612375) (lf 3408153)) (node (node (lf 55528894308389) (lf 138552827412566) (lf 55528894308389) (lf 55528894308389)) (lf 14564253833) (lf 1044962122311188646) (lf 3260753))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3473749) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 95119098552483) (lf 139653010145376) (lf 95119098552483) (lf 95119098552483)) (lf 15638077577) (lf 57731273498665)) (node (node (lf 1187975) (lf 10201653272) (lf 1187975) (lf 1187975)) (lf 102816082665643) (lf 14430134419) (lf 1657385143260479568)) (node (node (lf 17044108140563) (lf 126454307012636) (lf 17044108140563) (lf 17044108140563)) (lf 3691421747) (lf 6107586587) (lf 1153060609606779068)) (node (node (lf 2214846487) (lf 12482895930) (lf 2214846487) (lf 2214846487)) (lf 1135011022429913260) (lf 1843297) (lf 3277083))) (node (node (node (lf 4630683653) (lf 3490145) (lf 4630683653) (lf 4630683653)) (lf 6641602578041397330052) (lf 1925327) (lf 15906726115)) (node (node (lf 14026940553) (lf 1695751) (lf 14026940553) (lf 14026940553)) (lf 6936768500368374268044) (lf 121510599237781) (lf 2056403)) (node (node (lf 1253401) (lf 126455112319016) (lf 1253401) (lf 1253401)) (lf 103366241058964) (lf 68725718605853) (lf 1153061709118554302)) (node (node (lf 14966841503) (lf 15301640256) (lf 14966841503) (lf 14966841503)) (lf 96114251522628260181950494) (lf 1859683) (lf 3244331))) (node (node (node (lf 1368199) (lf 3457387) (lf 1368199) (lf 1368199)) (lf 127005875314855) (lf 15906480325) (lf 8389501005)) (node (node (lf 46730922074131) (lf 17046757502) (lf 46730922074131) (lf 46730922074131)) (lf 12819243183) (lf 119311441649815) (lf 2056315)) (node (node (lf 1269787) (lf 138550008840236) (lf 1269787) (lf 1269787)) (lf 4362526745) (lf 139103322218709) (lf 3326211)) (node (node (lf 123705863954585) (lf 16912449603) (lf 123705863954585) (lf 123705863954585)) (lf 680003) (lf 13134550210374361710628) (lf 3227961))) (node (node (node (lf 24740957888517) (lf 3219847) (lf 24740957888517) (lf 24740957888517)) (lf 97318121824393) (lf 6510223377) (lf 1957999)) (node (node (lf 117110136283283) (lf 126454038577176) (lf 117110136283283) (lf 117110136283283)) (lf 26941055115281) (lf 1777879) (lf 16846119099)) (node (node (lf 51129505521691) (lf 102266795671606) (lf 51129505521691) (lf 51129505521691)) (lf 11585104749883086422042) (lf 53332690034719) (lf 3211535)) (node (node (lf 11476967587) (lf 17046683727) (lf 11476967587) (lf 11476967587)) (lf 125908377247941) (lf 108203214782563847118798918) (lf 3227973)))) (node (node (node (node (lf 1597573) (lf 3408215) (lf 1597573) (lf 1597573)) (node (lf 125905692565667) (lf 138553901154406) (lf 125905692565667) (lf 125905692565667)) (lf 1044953874094915720) (lf 15638257893)) (node (node (lf 1695903) (lf 11275395112) (lf 1695903) (lf 1695903)) (lf 837765199746654370) (lf 12544200349672429731908) (lf 1657384043480219696)) (node (node (lf 84022336846697872777953286) (lf 98967321215016) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 3959873587) (lf 14832853147) (lf 69827243663455)) (node (node (lf 4228112407) (lf 123157785346106) (lf 4228112407) (lf 4228112407)) (lf 1564735) (lf 53332555800657) (lf 3490077))) (node (node (node (lf 10000375941) (lf 3391845) (lf 10000375941) (lf 10000375941)) (lf 8412526040113556504708) (lf 1053962173398220994) (lf 16040943787)) (node (node (lf 7674638256168252833928) (lf 14228185172) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8707709976289488437388) (lf 972894631594852500) (lf 8523800663)) (node (node (lf 2214797333) (lf 100067101294636) (lf 2214797333) (lf 2214797333)) (lf 3691307031) (lf 68725987057741) (lf 17249067261)) (node (node (lf 53330676293663) (lf 1597519) (lf 53330676293663) (lf 53330676293663)) (lf 140200551866543) (lf 7181492323) (lf 3522861))) (node (node (node (lf 9739988966106397196292) (lf 3342703) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 6715398561535624495238) (lf 8707854109071898083468) (lf 68726792233005)) (node (node (lf 46731190542357) (lf 98966247473176) (lf 46731190542357) (lf 46731190542357)) (lf 16040452267) (lf 999917878962077846) (lf 8389615675)) (node (node (lf 50031738724379) (lf 12080119860) (lf 50031738724379) (lf 50031738724379)) (lf 3557105689) (lf 139103053717709) (lf 3482023)) (node (node (lf 123705863905425) (lf 14227767375) (lf 123705863905425) (lf 123705863905425)) (lf 1728707) (lf 128108474425509) (lf 3522875))) (node (node (node (lf 95118293082253) (lf 3441021) (lf 95118293082253) (lf 95118293082253)) (lf 1044931881915957384) (lf 15101206673) (lf 7449927727)) (node (node (lf 99516071190661) (lf 94568469331996) (lf 99516071190661) (lf 99516071190661)) (lf 3288702993) (lf 15101272277) (lf 208915598884972)) (node (node (lf 103914654638235) (lf 12214460470) (lf 103914654638235) (lf 103914654638235)) (lf 1126003273486385306) (lf 69825364451415) (lf 3326223)) (node (node (lf 15235113123) (lf 125358553464916) (lf 15235113123) (lf 15235113123)) (lf 12027664488512300269574) (lf 108203214782563847118569510) (lf 3342663)))) (node (node (node (node (lf 1597587) (lf 3359067) (lf 1597587) (lf 1597587)) (lf 125905692598437) (lf 745551) (lf 15638257833)) (node (node (lf 1140957193) (lf 12080701492) (lf 1140957193) (lf 1140957193)) (lf 11068532859376786292772) (lf 12544200349672429617172) (lf 974899)) (node (node (lf 118208171548823) (lf 11274838056) (lf 118208171548823) (lf 118208171548823)) (lf 3557187605) (lf 14698569883) (lf 14093884496544902529086)) (node (node (lf 10805829783) (lf 139650460008506) (lf 10805829783) (lf 10805829783)) (lf 69823350956091) (lf 12986944728738600517664) (lf 3309861))) (node (node (node (lf 13221798021) (lf 3539301) (lf 13221798021) (lf 13221798021)) (lf 56628540153895) (lf 7315529805) (lf 7315742821)) (node (node (lf 82814444134824463330082835) (lf 15033491552) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 7449485359) (lf 103367511432038939215151174) (lf 7986667575)) (node (node (lf 119307280507029) (lf 13087637548) (lf 119307280507029) (lf 119307280507029)) (lf 12752183446) (lf 68725718556701) (lf 3162371)) (node (node (lf 35736342732817) (lf 14362001475) (lf 35736342732817) (lf 35736342732817)) (lf 1144019321196232862) (lf 15369789603) (lf 3424565))) (node (node (node (lf 10268778629) (lf 3457393) (lf 10268778629) (lf 10268778629)) (lf 26940786663461) (lf 778319) (lf 139104127590605)) (node (node (lf 46732801187861) (lf 10201096216) (lf 46732801187861) (lf 46732801187861)) (lf 8781505959783715651750) (lf 48934106603545) (lf 17114833147)) (node (node (lf 102815008792731) (lf 13893009460) (lf 102815008792731) (lf 102815008792731)) (lf 1531963) (lf 8265136760400524181660) (lf 3227913)) (node (node (lf 1335331) (lf 15033172047) (lf 1335331) (lf 1335331)) (lf 55531042021381) (lf 128108474179749) (lf 3375425))) (node (node (node (lf 918820095555379332) (lf 3359103) (lf 918820095555379332) (lf 918820095555379332)) (lf 32438747504683) (lf 6107603027) (lf 1076488969238724782)) (node (node (lf 117108525670533) (lf 10469507100) (lf 117108525670533) (lf 117108525670533)) (lf 4362477585) (lf 1843417) (lf 141304224768221)) (node (node (lf 121508719730837) (lf 123157516910646) (lf 121508719730837) (lf 121508719730837)) (lf 139100906021045) (lf 140202833862871) (lf 3277077)) (node (node (lf 55528894275619) (lf 123159664394326) (lf 55528894275619) (lf 55528894275619)) (lf 14564253893) (lf 127008828350631) (lf 3260747)))) (node (node (node (node (lf 2483101701) (lf 3318163) (lf 2483101701) (lf 2483101701)) (lf 99517413499013) (lf 1679555) (lf 7449976939)) (node (node (lf 5436219409) (lf 12483354682) (lf 5436219409) (lf 5436219409)) (lf 130304007577765) (lf 121510330785989) (lf 811091)) (node (node (lf 118209782210711) (lf 116559507521576) (lf 118209782210711) (lf 118209782210711)) (lf 103915996881045) (lf 53332555817045) (lf 141304358985919)) (node (node (lf 12819095707) (lf 1695808) (lf 12819095707) (lf 12819095707)) (lf 69823216705591) (lf 123710025212121) (lf 3326247))) (node (node (node (lf 319495) (lf 3457383) (lf 319495) (lf 319495)) (lf 88859811120685952352403462) (lf 7315496973) (lf 68726792478765)) (node (node (lf 10403111059) (lf 15436144742) (lf 10403111059) (lf 10403111059)) (lf 4228243495) (lf 103367511432038389123694614) (lf 2097368)) (node (node (lf 972865490711134356) (lf 117659287601196) (lf 972865490711134356) (lf 972865490711134356)) (lf 4362526773) (lf 139103053766869) (lf 3252619)) (node (node (lf 53330676293657) (lf 15301640259) (lf 53330676293657) (lf 53330676293657)) (lf 4362477601) (lf 8634112179769926238370) (lf 3424567))) (node (node (node (lf 11342585993) (lf 3424627) (lf 11342585993) (lf 11342585993)) (lf 89464347790445215167578120) (lf 1827023) (lf 1135037413930598604)) (node (node (lf 99516071190675) (lf 116558433779736) (lf 99516071190675) (lf 99516071190675)) (lf 3288719405) (lf 14564384981) (lf 17114816747)) (node (node (lf 981886983952629915) (lf 125356405981236) (lf 981886983952629915) (lf 981886983952629915)) (lf 67624193450027) (lf 9298167940976408625308) (lf 3244301)) (node (node (lf 3422871587) (lf 15435874383) (lf 3422871587) (lf 3422871587)) (lf 15369609413) (lf 1062975421309026468) (lf 3506497))) (node (node (node (lf 385055) (lf 3473791) (lf 385055) (lf 385055)) (lf 58827831894059) (lf 14430150867) (lf 7449976881)) (node (node (lf 7822122132367603810436) (lf 116558702215196) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 97318457409704) (lf 1794139) (lf 141304224653501)) (node (node (lf 8117414157133615939724) (lf 139650191573046) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 103915996946589) (lf 140202699579551) (lf 3424537)) (node (node (lf 55528088969221) (lf 139652339056726) (lf 55528088969221) (lf 55528088969221)) (lf 15637995657) (lf 1071984270166769830) (lf 3342673))))) (node (node (node (node (node (lf 1106053) (lf 3490133) (lf 1106053) (lf 1106053)) (node (lf 99517145063587) (lf 126459138850916) (lf 99517145063587) (lf 99517145063587)) (lf 1044953874766020804) (lf 7047274537)) (node (node (lf 1302673) (lf 10469212167) (lf 1302673) (lf 1302673)) (lf 102815948431523) (lf 14698569875) (lf 1657385143260479536)) (node (node (lf 47832447000599) (lf 138548935098396) (lf 47832447000599) (lf 47832447000599)) (lf 3959857203) (lf 104576584825608357357961242) (lf 1139548160517701820)) (node (node (lf 4228128799) (lf 13893058618) (lf 4228128799) (lf 4228128799)) (lf 1135011022429913244) (lf 53332690051153) (lf 3326235))) (node (node (node (lf 4630814725) (lf 3514795) (lf 4630814725) (lf 4630814725)) (lf 8412526040113757855906) (lf 1794243) (lf 16846266603)) (node (node (lf 11879587985) (lf 1105999) (lf 11879587985) (lf 11879587985)) (lf 8707655931444491223180) (lf 121510330671253) (lf 1859795)) (node (node (lf 18143619768341) (lf 138549740404776) (lf 18143619768341) (lf 18143619768341)) (lf 103366241058964) (lf 53332555767885) (lf 1153061709118423230)) (node (node (lf 1318945) (lf 15435874368) (lf 1318945) (lf 1318945)) (lf 105015911309487) (lf 6913040483) (lf 3309867))) (node (node (node (lf 1630343) (lf 3211631) (lf 1630343) (lf 1630343)) (lf 100617059360931) (lf 15906611405) (lf 8389500973)) (node (node (lf 29139004465171) (lf 85772107743256) (lf 29139004465171) (lf 29139004465171)) (lf 16040468655) (lf 999917878962176198) (lf 8523849851)) (node (node (lf 32437673631771) (lf 139649520484396) (lf 32437673631771) (lf 32437673631771)) (lf 3691323417) (lf 123709890928797) (lf 3350935)) (node (node (lf 88521223381137) (lf 16913031292) (lf 88521223381137) (lf 88521223381137)) (lf 811075) (lf 13134568224772871192612) (lf 3277113))) (node (node (node (lf 42334217805837) (lf 3375485) (lf 42334217805837) (lf 42334217805837)) (lf 792726454291169416) (lf 12396644407632502292496) (lf 7449960551)) (node (node (lf 86321931657349) (lf 138548666662936) (lf 86321931657349) (lf 86321931657349)) (lf 3288703017) (lf 14564384921) (lf 9372081034554964132026)) (node (node (lf 51129237069837) (lf 12214337590) (lf 51129237069837) (lf 51129237069837)) (lf 855787295844155546) (lf 69825498701911) (lf 3244303)) (node (node (lf 15235063971) (lf 17047347326) (lf 15235063971) (lf 15235063971)) (lf 125908377182341) (lf 108203214782563847118798886) (lf 3211591)))) (node (node (node (node (lf 1204359) (lf 3424599) (lf 1204359) (lf 1204359)) (node (lf 125906229436579) (lf 139653412798566) (lf 125906229436579) (lf 125906229436579)) (lf 1044953874766020744) (lf 128108608659625)) (node (node (lf 1695919) (lf 11543085063) (lf 1695919) (lf 1695919)) (lf 1053937981860438178) (lf 12544200349672429731860) (lf 1007735)) (node (node (lf 100615582834835) (lf 100066832859176) (lf 100615582834835) (lf 100615582834835)) (lf 3959840803) (lf 14967070931) (lf 69826975227967)) (node (node (lf 6375596055) (lf 125356808634426) (lf 6375596055) (lf 6375596055)) (lf 35738356244535) (lf 53332555735073) (lf 3522845))) (node (node (node (lf 11074117765) (lf 3424613) (lf 11074117765) (lf 11074117765)) (lf 8412526040113757855876) (lf 1679437) (lf 15772442795)) (node (node (lf 1204243) (lf 14362001415) (lf 1204243) (lf 1204243)) (lf 1433647) (lf 990909030104334484) (lf 8523800631)) (node (node (lf 84628054144109948558278664) (lf 102266124582956) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 93696104730988573316399126) (lf 53332555702301) (lf 17249067233)) (node (node (lf 18143888220177) (lf 1695939) (lf 18143888220177) (lf 18143888220177)) (lf 140200551866527) (lf 6913024035) (lf 3178801))) (node (node (node (lf 9740061023700435124228) (lf 3375473) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 8486285992611741450374) (lf 1695823) (lf 139104127639781)) (node (node (lf 46730922074117) (lf 100065759117336) (lf 46730922074117) (lf 46730922074117)) (lf 12819226791) (lf 999917328870719638) (lf 8523833451)) (node (node (lf 50031738707987) (lf 12080144436) (lf 50031738707987) (lf 50031738707987)) (lf 4362412057) (lf 121510330736797) (lf 3514795)) (node (node (lf 1008894837821505688) (lf 14228774996) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 1859779) (lf 130307497681093) (lf 3277119))) (node (node (node (lf 112711552868493) (lf 3473789) (lf 112711552868493) (lf 112711552868493)) (lf 1044931881915941000) (lf 1008921229322190992) (lf 8523735087)) (node (node (lf 117108257235077) (lf 98966515908636) (lf 117108257235077) (lf 117108257235077)) (lf 35737416572945) (lf 1777877) (lf 208915598884956)) (node (node (lf 103914386186389) (lf 13893025846) (lf 103914386186389) (lf 103914386186389)) (lf 1126004372998013082) (lf 69825364418591) (lf 3358995)) (node (node (lf 1017906985415508131) (lf 126458065109076) (lf 1017906985415508131) (lf 1017906985415508131)) (lf 12027736546106338197510) (lf 131407277777063) (lf 3162443)))) (node (node (node (node (lf 1597603) (lf 3490139) (lf 1597603) (lf 1597603)) (lf 99517145063557) (lf 876623) (lf 1908965)) (node (node (lf 5435957261) (lf 12214255623) (lf 5435957261) (lf 5435957261)) (lf 11068532859376786243596) (lf 121510599237843) (lf 1007715)) (node (node (lf 118209782161559) (lf 13087604776) (lf 118209782161559) (lf 118209782161559)) (lf 29140480991253) (lf 16846119067) (lf 14093884496544902398014)) (node (node (lf 12819112095) (lf 548928) (lf 12819112095) (lf 12819112095)) (lf 69823350956087) (lf 12986944728738600452128) (lf 3211559))) (node (node (node (lf 7231862348606289805445) (lf 3359079) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 56628003266595) (lf 5436448781) (lf 8389501035)) (node (node (lf 10134659219) (lf 15301640199) (lf 10134659219) (lf 10134659219)) (lf 3154468903) (lf 103366625961301253300994070) (lf 17248887001)) (node (node (lf 88520954929289) (lf 11543371820) (lf 88520954929289) (lf 88520954929289)) (lf 12282282134) (lf 68725718491165) (lf 3187075)) (node (node (lf 53328528777233) (lf 14362894422) (lf 53328528777233) (lf 53328528777233)) (lf 1144019320927797406) (lf 15772475619) (lf 3473717))) (node (node (node (lf 11342520453) (lf 3482023) (lf 11342520453) (lf 11342520453)) (lf 2751782949) (lf 909391) (lf 139104127590573)) (node (node (lf 46732801122309) (lf 13087473688) (lf 46732801122309) (lf 46732801122309)) (lf 1450033) (lf 53332287348761) (lf 16980599019)) (node (node (lf 102814874558611) (lf 116560312827956) (lf 102814874558611) (lf 102814874558611)) (lf 34638576115755) (lf 9298167940976811344028) (lf 3326217)) (node (node (lf 2617548835) (lf 15034081376) (lf 2617548835) (lf 2617548835)) (lf 11953868503918561476612) (lf 1062977070778040516) (lf 3408193))) (node (node (node (lf 385041) (lf 3383707) (lf 385041) (lf 385041)) (lf 32438613270563) (lf 5704933395) (lf 1144045712696787118)) (node (node (lf 117110136348821) (lf 13087506460) (lf 117110136348821) (lf 117110136348821)) (lf 91880723694654925561987088) (lf 15101272217) (lf 141304224768189)) (node (node (lf 6936696433977169445004) (lf 125356540198966) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 103916399599773) (lf 123710025162911) (lf 3162391)) (node (node (lf 29140078370853) (lf 125358687682646) (lf 29140078370853) (lf 29140078370853)) (lf 15637995717) (lf 1071984270166999238) (lf 3342667)))) (node (node (node (node (lf 4630585349) (lf 3375457) (lf 4630585349) (lf 4630585349)) (lf 125906229502117) (lf 1794253) (lf 7449960547)) (node (node (lf 11879456909) (lf 524295) (lf 11879456909) (lf 11879456909)) (lf 130304812916909) (lf 121510330785941) (lf 811059)) (node (node (lf 6715326495144419672198) (lf 117659019165736) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12617949348) (lf 68725987057755) (lf 141304358887615)) (node (node (lf 14966579355) (lf 14227767360) (lf 14966579355) (lf 14966579355)) (lf 69823216705583) (lf 141302345474209) (lf 3408169))) (node (node (node (lf 581639) (lf 3506535) (lf 581639) (lf 581639)) (lf 100616656707747) (lf 14027432133) (lf 8389501029)) (node (node (lf 14161207443) (lf 16912449543) (lf 14161207443) (lf 14161207443)) (lf 7449468967) (lf 122610110882003) (lf 1900760)) (node (node (lf 972861642219094152) (lf 123156845821996) (lf 972861642219094152) (lf 972861642219094152)) (lf 3691421737) (lf 121510733455517) (lf 3260675)) (node (node (lf 53330676293649) (lf 15302418532) (lf 53330676293649) (lf 53330676293649)) (lf 1441187619047604256) (lf 1876069) (lf 3473719))) (node (node (node (lf 11342651529) (lf 3252619) (lf 11342651529) (lf 11342651529)) (lf 97318121824421) (lf 1958095) (lf 1135037413930598572)) (node (node (lf 117108257235091) (lf 117657945423896) (lf 117108257235091) (lf 117108257235091)) (lf 3288719401) (lf 119311441764505) (lf 17114816731)) (node (node (lf 981886983952621714) (lf 126455917625396) (lf 981886983952621714) (lf 981886983952621714)) (lf 67624193450011) (lf 1826911) (lf 3293453)) (node (node (lf 3422904355) (lf 15436734566) (lf 3422904355) (lf 3422904355)) (lf 15369674949) (lf 1062977070777794724) (lf 3522881))) (node (node (node (lf 647199) (lf 3506559) (lf 647199) (lf 647199)) (lf 58827831861283) (lf 14698586323) (lf 7449747505)) (node (node (lf 7822230218758660702340) (lf 117658213859356) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 97318457409680) (lf 8255152219) (lf 141304224522429)) (node (node (lf 8117414157133615890572) (lf 12482773050) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 139100905971885) (lf 8265145767599913156766) (lf 3473689)) (node (node (lf 55528894341157) (lf 125359358771296) (lf 55528894341157) (lf 55528894341157)) (lf 15638143173) (lf 1071983720075411622) (lf 3375445))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x284e19e83451199 0x165250ac3df0951 0x166a290c5210ac2 0x179a297c4630a5e) (w 0x6211cc2390cda 0x85c00c44298852 0x70c0484a17840e 0x84418f41c38396)) (q (w 0x1d8c43187ae8397 0x28660ac836c8f5f 0x1ed250dc6cd0dd9 0x10ac2ad4a1d8e96) (w 0x1cec42f87f28ab7 0x200250fc0050832 0x15342164a2190d6 0x1d443ef4a238a7a))) (q (q (w 0x289642b88308fbf 0x1cf439d4a278f6e 0x1cf63ae873b800a 0x5ac0b4806b0292) (w 0x1d92514c0930ebb 0x14041873910ca 0x1940a481471457 0x8a2516c16b02d2)) (q (w 0xcda517c0090026 0x28c600c824f016e 0x20ac519c877106d 0x28de27986bc946b) (w 0x1f5c51cc86b10d1 0x28f643587d69477 0xab415481e50521 0x29063a78806947f)))) (q (q (q (w 0x1652521ca1d10d9 0x1d1c3b64a458a62 0x1db63f687478106 0x1d4a523c0f70649) (w 0x20c027876310c6 0x292642c86a08ea7 0x1bba525c1cd0121 0x12042554a4d8a6a)) (q (w 0x21dc4334a4f81be 0x1a84377885914a3 0x295623e84c694a7 0x10b23ddc7510f75) (w 0x1f5229dc5490a76 0x11fc3544a5790ee 0x296e430880e94b3 0x297e25c8a5d90f6))) (q (q (w 0x17f42db82d30ced 0x298612283330bf6 0x21ec3dec8610f79 0x83c111801894c7) (w 0x299e2b3859494cb 0x47e0cd80bd023d 0x21ea534c6db0d51 0x21d2535c83b10c2)) (q (w 0x6e41df4a6d90ee 0x14ac0dc859494df 0x29ce087833494e3 0x21d241dc8611075) (w 0x394190487594ae 0x29d6536884e94af 0x214253bc6870e26 0x11f42654a799472))))) (q (q (q (q (w 0x29f6435882094f7 0x29fe2ca886990d2 0x12b2540c4f30d7d 0x2092541c6b70baa) (w 0x182c35d4825904e 0x2a1e36a8702950b 0xccc19b81a10241 0x2a2e43287f09513)) (q (w 0x2a3604184190eca 0x213a547c66d0cce 0x137435e4a9190ee 0x2a560cf815a9527) (w 0x1dda54bca6d103d 0x2a663f1877790c6 0x1b0a54dc875077d 0x1cbc4f94a9d89f6))) (q (q (w 0x185c3614a9f93d6 0x260c44e80189543 0x2a8e430882e9307 0x1b0a060c4810181) (w 0x2a9627a86c38e62 0x62553c4730d41 0x186c13549b39366 0x1e8e43287a29553)) (q (w 0x2aae27880df027d 0x20b2556c6170d7d 0x3741904a3d947a 0x29f653e8800955f) (w 0x1ea2558c4d10d7d 0x21943c147a990d6 0xc8406e8a648f07 0x13ec5564ab3863e)))) (q (q (q (w 0x2ade2398490956b 0x249255cc4fb0d7d 0x1d2c4114abb8c22 0x103421f83e8957b) (w 0x11fc255443f881e 0x2b0630d86be957f 0x81c18f4ac389f6 0x2b1e435882c958b)) (q (w 0x215c3d54ac990a2 0x1d443c747ab90de 0x116422d840e8f1f 0x2b360cb80909597) (w 0x209c4384acf858a 0x20c442b880495a3 0x103256ac48f15a7 0x6456bc3c90796))) (q (q (w 0x2b6e36189a895b3 0x103c20683db08dd 0x2b7e11f833695bb 0x1afa570c3df0bb5) (w 0x2b9630d8ae389de 0x1bb2573c85710dd 0x742574c2970f56 0x2b7421f4aeb8b42)) (q (w 0x2bb634c86ee95bb 0x1bb2577c6cd0ddd 0xdba578c6c70c92 0x212c3f54af38dc2) (w 0x103c1ee846e8fd7 0x1b0a57acacb081a 0xa7c17f46c389f2 0x2be61bf831e95ef)))))) (q (q (q (q (q (w 0xcd257dc24504d5 0x21ac3c44afd8766 0x2bfe1058af88f13 0x237a580c20b0649) (w 0x1344272849108e6 0x2c1639686b89607 0x20da583c2430121 0x14a42cd48379522)) (q (w 0x9b40f1826e9523 0x2c2e53688669613 0x2c3636b86d90859 0x1afa587c38d077d) (w 0x2c4e30d8b1189ea 0xc8418f80e1142d 0x13c4075813a962b 0x2b6e56d89a2962f))) (q (q (w 0xcd254ec61b1539 0xbe40484b198756 0x2c762b387169637 0x2c7e2a8847d0955) (w 0x1c9a590c28706d9 0xebc04845758aea 0x1f5c1df4b23875a 0x2006400838d0e92)) (q (w 0x1c12592c2190645 0x1d3c3c64b278e5a 0x1e361d383688e9f 0x2c52594c37106d5) (w 0x1fc420c4b158702 0x2cae33586848fe3 0x1e32596c3df0bad 0xea41b5478d850a)))) (q (q (q (w 0x1e340488b2f82aa 0x2bae0ca8aea9663 0x21b4401c8611005 0x1bbc51d83be9667) (w 0x2cde366838f166b 0x1c6259cc6d306c1 0x12e238cc71b0d1e 0x187c2e0471b88e6)) (q (w 0x21c0e9461d8c3a 0xb341b441cf839e 0x74e311867705a6 0xc1c18d8a430dd9) (w 0x290e36386ec8c3f 0x1a3259dc61507e5 0x170a59ec2f508ca 0x159c38c4b3f8b4e))) (q (q (w 0x1fbc20c4b418cd6 0x18ac3544b438e6e 0x294652887ca968b 0x1f3e3b4884b0f9d) (w 0x119a1d2c083074a 0x20c3b187370ff2 0x2e4286815a8e6f 0x89c005822e968f)) (q (w 0x8be43b880a844f 0x1a43f788630eb1 0x1fbe23184650832 0x1b94405c19b02b5) (w 0x202a5a4c36906ce 0x202e354836f08fe 0x2d2e2e186970dd9 0x14a438b8b0b0ddd))))) (q (q (q (q (w 0x2d3635686c70ace 0x16c41f8860d0bf5 0x2d4608b8336969f 0x170a0e2c1c51495) (w 0x20c4525c6f10d2e 0x1edc3a5874d10da 0xf8c2ed474d8f6a 0x57e0cd815e8f6b)) (q (w 0x2d4e16481e90521 0x1a941ed84db0951 0x10643a087f489b7 0x1fd61f285dc8e83) (w 0x12425aac23f0665 0x183c2ec4b5781a2 0x2d6e08b833496b3 0x17625aec4f90d79))) (q (q (w 0x13d45504b5f8c2e 0x2d8e27486bc96c3 0x1aea5b2c38d0665 0x1cc45ae4b678c32) (w 0x2dae27d86bc96d3 0x170a5b6c4e50d79 0x23a25b7c5a70c86 0x169c5074b7196d6)) (q (w 0x57e05e815e96e7 0xe341c7833512f9 0x18445b985c296eb 0x2b0c4744b738c02) (w 0x26ac1a4834b1252 0x132a5bcc6d516ef 0x21dc42c4b7b822e 0x1ac42488aa70ffe)))) (q (q (q (w 0x258a42cc5a708e6 0x1e7a553c6d516f2 0x1fcc20c479f958e 0x2de608d83368fe7) (w 0x2df635d86f70641 0xcd25bfc7311409 0x86418f4b81871a 0xf7430b85d69707)) (q (w 0xcd25c2c6a30caa 0x2dc5188337059e 0x9141994a318026 0x2e263ef83be970f) (w 0x123c1758b751012 0x6e42398947016e 0x27f41088a170a56 0x1344272831f140a))) (q (q (w 0x30c48486f70e62 0x2df458a86bb0d7e 0x1b6c4ca88c50c36 0x1b544d58aa71396) (w 0x2c561a78928942f 0x37447489ab142e 0x2dca5bac6d5154e 0x190c29584d315aa)) (q (w 0x1af435f8731140a 0x282c105894709f6 0x2dd453280fd0032 0x272c46280c30062) (w 0x24240f88aa70916 0xc8436a89fd08e6 0x1cc435e4a65954e 0x180459e8a2c95ab))))))) (q (q (q (q (q (q (w 0x21443c583bf0722 0x20bc3a4874b0fae 0x251c3218b73105a 0x640ea820b05e2) (w 0x30c01880dd1416 0x27941908ab30d7e 0x23144e488c31396 0x7c450b8929154e)) (q (w 0x6e429586db132a 0x1b544d58ad5140a 0x1d2e1a788e88e93 0x242453284e50e92) (w 0x1b544d58a171252 0x1bdc1a78b708e93 0x24a44d587490def 0x1af23a4c6d5142e))) (q (q (w 0x3a43a5482d89ea 0x285c49489ab0642 0x2a9c3a483810daa 0x20be30886b88e93) (w 0x285c49486f71355 0x2a9c3a4831f0daa 0x1d2607b83208def 0xc8250bca270635)) (q (w 0x169c2f24a2781e2 0x1ae627786b894cb 0x1a94553c4ef0951 0x1bdc4f986d71446) (w 0xf6c36a89cb13ce 0x27cc4e589e7161a 0x20a511c6d50dee 0xd2c4d547658eca)))) (q (q (q (w 0x2c3627686bc9567 0x1df23a8c7510f01 0x18fc376477d90c2 0x20c657388308f03) (w 0x1ebc0414ae78dd6 0x8fc54447af85ee 0x2dce53c868c96e3 0x138435e4b758dda)) (q (w 0x2e2e599848e96fb 0x123a5c6c699091d 0x16bc50f4b8f8a52 0x17c20645af8b5a) (w 0x170a5c8c4fb0c36 0x1a7c3788b939062 0x2ccc3774b958d36 0xb3c5664b97971e))) (q (q (w 0x1af2566c337066a 0xdc41924b998e66 0x1fde3fb84189737 0x1b345cec5310ddd) (w 0x1d62248074973f 0x11264fe86b512f9 0x2e8650786b312f9 0x132c26684830b01)) (q (w 0x203e55e880e9747 0x41c0d984b90b2a 0x2e962dc86a8957b 0x13ec30d805f0821) (w 0x1d5642f8754974f 0x9142fc871f0665 0x1f9642f87e49753 0x1cd643187350009))))) (q (q (q (q (w 0xc6a5d5c6c70e2d 0xa1c0f74bad860e 0x81414382a4975f 0x2ece316828e9763) (w 0x155a5dac55f0991 0x17da2abc55d083e 0x11cc25d455d8b62 0x201c56886f28977)) (q (w 0x170a568c647100f 0x10842ad4bb78d22 0x2ee602c80ac8ab7 0x2425ddc1170281) (w 0x19d25dec3b10766 0x117c3158333048a 0x23aa315c7290e4e 0x17f229dc9170a76))) (q (q (w 0x101a394c045008e 0x199438a4bbf87a2 0x90c1994bc1871a 0x2efe1f58bbe9787) (w 0xcd41998113160d 0x117c22d85fc960f 0x2f1e239848e978b 0xfa25e4c1110991)) (q (w 0x159c4c543e98792 0x1da25e5c98d132a 0x1f3c04147699096 0x2f365a187e28f9f) (w 0x13325e7c6c70ddd 0x197208ac1150aee 0x177a5e8c2a7088e 0x15b45464bd3842a)))) (q (q (q (w 0x56c1b54bd58ade 0x1b8c144836897af 0x10c022833097b3 0x13325edc0910663) (w 0x2e2c3774bdd822e 0x142c284872697bf 0x2f8e08e833497c3 0xda25f2c55f098d)) (q (w 0xa1c1b44be78dc6 0x292643b8a4897d3 0x170a5f5c2fb0121 0x29c5674bed8d3e) (w 0x1f2e43b87ca959f 0x99a3e6c7e10f99 0x1ce40024bef80a2 0x106454588188e73))) (q (q (w 0xbcc3e783a28833 0xb7c38986870322 0x1caa3e7c7150d0e 0x1da40414a8b8dc2) (w 0x11cc08384b88ed3 0x2fce5c686ee97e3 0x2fd633585a70bcd 0x2d1a08fc043023d)) (q (w 0xb345d94b4782e2 0xfce1e583f29767 0x160a2bfc45d0afd 0xf3c2de458388ba) (w 0x19e622f86788b7b 0x122233bc45f0ced 0x11742c04489879a 0x936022824c8b03)))))) (q (q (q (q (q (w 0x93a33ac45f0ce9 0x114128424f808a 0x48e021812284a3 0x11ba090c0430241) (w 0xeac545446f88b2 0x119e22884669517 0xfba1f6c03f07d9 0xe402643ef807e)) (q (w 0x13e01c804e809b 0x15c21ebc3c107ad 0x11542b9457188aa 0x19c622b86708ae7) (w 0x4321ecc3c107b1 0xf411d410d8076 0x8f601e823c8477 0x2cea054c0a915d5))) (q (q (w 0x246c29d4aeb8796 0x8e635982388a77 0x1d4a59dc4d517e1 0x2b5c21f47538072) (w 0x74e22f81d2887f 0x2c0a2d7c3c70b5d 0x11443f74b0389f6 0x28c600a8a308fdf)) (q (w 0x19da56bcad715b9 0x1256ec71f0c46 0x1cfc00247458e8a 0x163a180048e7f) (w 0x20a3a1c7670105 0x1dac04147638ec6 0x1d9e3b880b48107 0x64a05ac76f0169)))) (q (q (q (w 0x1e4c0f041938f22 0x1dae40b850683c3 0x1882283c8150a0d 0x210c310476f908a) (w 0x1dc642d86a08c43 0x2d2350c85d0d41 0x21dc0f040b590ee 0x141e43b850683c3)) (q (w 0x20f2310c8770c41 0x215c42a479190ae 0x1dbe42b876e8f27 0x1d9a408c8271021) (w 0x209c0c94767904e 0x1dae413876a8327 0x1a823b8c86b0ee1 0x1f843d646a190c2))) (q (q (w 0x1e863f087a08f5b 0x1d6a3b1c8630ec5 0x21943b9475b90ca 0x1ce643287388ee7) (w 0x1fa23f0c8650fe1 0x217c3cc47e990be 0x1f1642f87c48f33 0x1cfa3f8c84b0ff5)) (q (w 0x20743af473f9096 0x1640e80048ebf 0x1d5a041c81d0105 0x1f4c3b047578fa6) (w 0x1e1e3e987868ec3 0x1f223cec7d30f39 0x1f4c3e847c98fa6 0x1d163e987448fa3))))) (q (q (q (q (w 0x621e7c3cf0031 0x107400c43c98792 0xf361e68018883b 0x621e5c3cb0031) (w 0x26b400c4427884e 0x1fee4d780188fa7 0x6240ac9350031 0x272c00c4817922e)) (q (w 0x209e4df8018903b 0x6241ec8f70031 0x26dc00c48439386 0x212e4a88018908b) (w 0x6242ac9990031 0x235c00c485792d6 0x21764e3801890b7 0x10b200cc9bb0031))) (q (q (w 0x342164015802a 0x5e00b842c801b 0xfb2216c8a30859 0xf0c1f743ed8786) (w 0xfb622983ec87df 0x1fea1f7c45307dd 0x116c1f947fb9152 0x217e1698adc87e7)) (q (w 0x1f4a1e5c0470795 0x22a421647d3914e 0x218622d8aea885b 0x205a40ac8911029) (w 0x231440e4817911a 0x209e45c8826903b 0x210a41ec8891079 0x22c44224843917a)))) (q (q (q (w 0x218e45689b2908b 0x2152425c8951095 0x226442b48559142 0x216e442885a90af) (w 0x6242ec8c110b9 0x1ad459d4019916a 0x187e366861e90cb 0x28c2435c3771661)) (q (w 0x2bd456b4877801e 0x228e00a88549113 0x344ce82870512 0x218a454c99d0512) (w 0x1a9425648d7802a 0x1434372836c91ef 0x245e31f89228a1b 0xda249ac5ab1491))) (q (q (w 0xd9a4a8c3ab0dc2 0x2bca4b5c1550752 0x16cc35449998756 0x26be23680ac935b) (w 0x26ce1438be7002d 0x2f6a4dbc1130669 0x18c24ddc2fb05f2 0x12aa339c6730b6e)) (q (w 0x1b415249bf8d4a 0x2f409149c386ee 0x6e40b441238336 0x174c11449c78a62) (w 0xd0c1a288c89397 0x2b5e0fc8b6e9463 0x269256ec2e70d19 0x9d45154aeb8c86)))))))) (q (q (q (q (q (q (q (w 0x2bce39889a29457 0x20f246bc01711ad 0x260a57ac017002a 0x196c598c017002a) (w 0x1c1438486d70db2 0x2dbe1f884089677 0x1c525edc4e513f5 0x196c0064be794da)) (q (w 0x1c1438486d70db2 0x2fde2318a8c97e3 0xc825fcc6110bf1 0x2fc459d4bfb81c2) (w 0x2ff6105831e9677 0x228a59dc9871675 0x194c4ce8bf1002e 0x1c1436c87090cb6))) (q (q (w 0x21525f8c37f1147 0x2ffe00b8015001a 0x212a600cb6d1341 0x300e00b8015001a) (w 0x123a602c72d1355 0x18c14b4c0788ee 0xd1c46942e585ca 0x15ac5464c099462)) (q (w 0x19945fc4c0b8ac6 0x2cc60068b30981b 0x1804607c4e50d7d 0x304e0f386a89823) (w 0x1c5260ac4e51541 0x1afa60bc6ab0cd6 0x306e2728c198c22 0x239258ec6ad1639)))) (q (q (q (w 0x21dc42d4c1d9836 0x2be41058321043a 0x238c32188cb06fe 0x1a1c27286bf0c2e) (w 0x181c60b887d0f26 0xbc447485e10cd6 0x21de3968c1d11a6 0x2c618880b106c5)) (q (w 0x4343bc87eb07dd 0x2c61ca86d30162 0xc7c191838101f9 0x93c009800b03c6) (w 0x60405885e10ef3 0xcd419b82cf076a 0x204438d84b50206 0x1c5c440887f0f9a))) (q (q (w 0x11cc35684d30ace 0x1b4c1ca887711be 0x1cb446988e111d2 0x2c646788d10e62) (w 0x190c384837f1195 0x2be446547eb8c66 0x232a43bc1f103f2 0x307e17382f117e2)) (q (w 0xe041c68a6f118d 0x23a437b87050e4a 0x214434386650cd6 0x170c41a8ac70fbe) (w 0x307c2d387eb10ee 0x184430b88e511c6 0x23823f5c6bb0c02 0x234c35e87eb09ea))))) (q (q (q (q (w 0x234a058c8cd0162 0x21d460b47eb8692 0x147429387f690eb 0x1c4c52e84b490ef) (w 0x307e30b86ba94bb 0x303a058c7eb0161 0x1b4c60b47eb8c2e 0x4c00580fc9843)) (q (w 0xfd61fa85d69847 0x30962d8860b0bb1 0x93a613c6d31639 0xcd419b8c29859e) (w 0x30b61a780b09857 0x1364066852b091d 0x30c60708854985f 0x5f418f8321005e))) (q (q (w 0x67461788f50702 0xcdc16783b50492 0x204438d8103066a 0x1cb443c887f1442) (w 0x159c356847309b2 0x2152017cc0515e6 0xc7c1908031016e 0x288461788f50702)) (q (w 0x40c12484b9101a 0x2c741c683350666 0x11cc3568567005e 0x13646028c1b1342) (w 0x46c615402f95e6 0x30ce107822310aa 0x1b6408e8581098d 0x1c1c19b84e50d4a)))) (q (q (q (w 0x179c31983eb0462 0x2b1c3c885c30bca 0x1cb4398887910fa 0x4762d38c050d56) (w 0xccc08d81e310a9 0x474610838d066a 0xc7c19081f10062 0x1a1a08ecc050cd6)) (q (w 0x190c2e18c359592 0xb9c61cc1f9186f 0x169c08e837f1262 0x19ac30387eb134a) (w 0x1de208ecc05134e 0x40c19a8337059e 0x1c4c43f88110e36 0x19ac08e89a10ace))) (q (q (w 0x1b4c01789a70d56 0x2bcc602894d09b2 0x30240588c2d12ce 0x4760f1824e805f) (w 0x30ba3bcc337059e 0x25fa61dc7d71442 0x2c40178c3d869e 0x6c4480402f9812)) (q (w 0x2dc0904c3f837a 0xccc19b81a11883 0x31160fc85c29887 0x2c72601c9551805) (w 0x300a623c6d3072a 0x5f2624c6550c9e 0x78c07e833702be 0x1984114844b0026)))))) (q (q (q (q (q (w 0x1b5c36c85d30062 0x1c24382831f0642 0x2b4c2e1415f8d76 0x169c0fc8c2f0897) (w 0x185c4d38aeb134a 0x11cc30089a30c22 0x1af435d84f51342 0xe0447a8bf11262)) (q (w 0x2fc435e815f09ca 0x57e61689670162 0x2532225c1f90895 0xbc6048c2d02be) (w 0x57e5a187f8805f 0x2bae2d386050b85 0x2fc61cc839b0e85 0x17da616cc1b134d))) (q (q (w 0x1694625c3eb0cca 0x29244d384b50e26 0x2bd2626c22f14da 0x11cc6174af5801a) (w 0x31462ff89de989f 0x24f25ffc99d17fd 0x313e476893f189e 0x1d62058c34d0161)) (q (w 0x1a413d8c539686 0xba62ac297052a 0x267a017cc090162 0x2f341eb40b1869e) (w 0x2c605888dc979b 0x1c92604c3810e09 0x315e343838d0cca 0x2c246bc00d11ad)))) (q (q (q (w 0x193c383402f805e 0x29d434340b18dae 0x22c043830094eb 0x316e1e98a8c98b3) (w 0x29da62ec5a50b85 0x1c5a53bc6070cd6 0x18d43434c5f8742 0x14742474c618cd2)) (q (w 0x16a42e14c6388ea 0x19fc38c4c658c6a 0x11842cc4c678b32 0x19ac355871298d3) (w 0x31b660d89fa98d7 0x26a2637c4f51831 0x1e7c12e4c71869e 0xbc63888e68f3f))) (q (q (w 0x1b4c3358a5c805f 0xe546104c718d62 0x31d61a5891298e7 0x3400b8015102d) (w 0x31d663a88c898ef 0x78c01880e1102d 0x23ac1c0831f0642 0x1654081852b066e)) (q (w 0x21fc40888250972 0x11cc62385670d5a 0x11d432087f298f3 0x75c3b885c318ca) (w 0xed4157823b03ba 0xccc19b879d0342 0xfb411887ed0fd2 0x2b1c3c885e50bce))))) (q (q (q (q (w 0x1aac2d3887910fa 0x248c3018c730cd6 0x246460d87eb124a 0x1b4c4898329122a) (w 0x31e448f89111252 0x248449481bd09b2 0x2444398872d1226 0x1e4c62b83be83bb)) (q (w 0x30bc40488050fbe 0x18cc48588eb05d6 0x1c14380837f0702 0x6f463c89290dee) (w 0x13d448f892108e6 0x134435d860109ca 0x2434464891d0d7a 0x23240ee891318ea))) (q (q (w 0x244463a890d123a 0xabe10e832683bb 0x1a8443d479d81e6 0x31e633285f898af) (w 0x31da63dca311225 0xd2c4864c779236 0x77463d890e98fb 0x1f82017c02f124e)) (q (w 0x77663285c907a6 0x1b4c1cf866f0e29 0x1b4c2b58c5e873f 0x115c22a871298bf) (w 0xf141e0849098f7 0x3206218859a98ff 0x124624784390921 0x320e23185270b25)))) (q (q (q (w 0x321622884550b31 0x1f8c187893507b1 0x24d63fb8b430e8a 0x321e1e683cf0d51) (w 0x32261bf838111d9 0x10ce21984310929 0x322e22884570d15 0x1652646c38111e9)) (q (w 0x3cc42d4c8f8a3a 0x3cc4c14c9181c2 0x7cc2e14c9381c2 0xb9c1788930992b) (w 0x228e4518930992f 0x217246bc9cf11ad 0x278c00b800d002a 0x326e42386709933))) (q (q (w 0x31940ee86410fc1 0x32762da85dc83bb 0xf3a64fc3ed0bd5 0x199c2f24ca18b6a) (w 0x32960f183329947 0x27644de88b71519 0x223c4998a8c994f 0x16ac64a488f926e)) (q (w 0x114422b86849267 0x32563fc8466926f 0x32a61e283c10919 0x32ae22884550b25) (w 0x191629986450dd5 0x240407080f30031 0x24041be893e995b 0x230c4e48a8c995f))))))) (q (q (q (q (q (q (w 0x8f611e825c9963 0x32ce2dc82490bf1 0xfb265ac7a30ec9 0x1fcc3f48a8d0ade) (w 0x32e61878364996f 0x32ee07080f30fa5 0x293265ec5a90b81 0x3844314cbf8d9a)) (q (w 0x63c2ca4cc181e6 0x16a46224185830a 0x24140708842831f 0x21b4401848c9987) (w 0x331e26c8b8e998b 0x30c2664c61112bd 0xc7c19080310416 0x11942318a8e9997))) (q (q (w 0x2a42547c68d0d0e 0x6ee26c84650376 0x259a666c4d5178d 0x332a667c347069e) (w 0x1cbc5b04ccb86fa 0x2ade26a8ab696c3 0x334647880f310ad 0x334e48280f31985)) (q (w 0x33564768bfb1029 0x2dd266bc6171621 0x32b266cc64705ce 0x24fc18f83210416) (w 0x19246224cdb995e 0x16a41e9893499bb 0x292424680c5019e 0x219466686b50ac2)))) (q (q (q (w 0xc3411784d908e6 0x337e1be831e90cb 0x312c3894ce1843e 0x1ab41178a6d096a) (w 0x1bb453c86849897 0x1ab42b3871299c7 0x289443786ec99cb 0x33a666e864919cf)) (q (w 0xc8418f820b1981 0x82c6494ceb86fa 0x1a1a676c31f0642 0x33c65218cef94f2) (w 0x176c679c6a70959 0x18ec0c74cf587be 0x2f6e6668bda831f 0xcd267bc1d70bcd))) (q (q (w 0x1db41f647798ef2 0x1db62f385e50466 0x33e61f687e90fe5 0x1d925b2c23116c9) (w 0x5ac0c4806b0eb6 0xc407e475b82d2 0x8441b8831e99f7 0x33fe61a85c099fb)) (q (w 0xdaa680c1e9051d 0xb246804d0382ae 0x300c1a48c769a03 0xb3c16887249a0b) (w 0x295626e8a549a0f 0x24c2684c2190bb5 0x28ec3764ccb9996 0x28ee1758647077e))))) (q (q (q (q (w 0x33429a8b8b197d 0x21cc0d38b889717 0x18fc46886f30282 0x263c1788529069e) (w 0x342e4c48911131a 0x50409f81c70201 0x2594366897a9a1b 0x344627884ac9a1f)) (q (w 0x1af2689c4ef0959 0x1bfc35e4d158e5a 0x260a68cc3211a2f 0x345a68dc217040e) (w 0x13bc35e4d1d892e 0x348653a8ce49a3f 0x1c12691c4ef0961 0xcd2692c5450e62))) (q (q (w 0x1cb43924c299852 0x34a630b898e9a4f 0x2a9a695c72d0d75 0x1b543544aa787be) (w 0x39407c89829a5b 0x34c6398882c9a5f 0x2642586c7311619 0x2b4c2464d338c22)) (q (w 0x28da69bc5c11a6b 0x28844064d398e62 0x11cc24784b51a77 0x34fe34c8ce49a7b) (w 0x234241bc8370bc9 0x28842474d4196d6 0x30f661e8d409a87 0x20ba59dcb3b125d)))) (q (q (q (w 0x190c3434d4189de 0x351e1a189649a8b 0x1aea6a4c8370d15 0x186c35d4d4b8c26) (w 0x30f661e89111a9b 0x2fda575c1fb15d5 0xf842544bf788ca 0x354636887129a9f)) (q (w 0x3bc256802b027d 0x35562db86a89aa7 0x2a326abc0e90641 0x1b3c6054d598da2) (w 0x356e3358c170e32 0x12d26aec47d0951 0x1b3c6ac4d5f88e6 0xe6c3678a8c9ab3))) (q (q (w 0x35863358b4119ca 0x260a6b1ca7d0919 0x87457f837f155e 0x1d640344d6595f2) (w 0x25926b3c7630eb3 0xd3c1a2891114c2 0x6841da4d69930e 0x9b41998337058a)) (q (w 0x24444b283fb048a 0x23441a783451ad2 0x25fc30886bf09f6 0xfca6b4cc3d0e5a) (w 0x297c38c4d6b89ca 0xccc19b838d0206 0xe04649832094bf 0x30bc53e85949adb)))))) (q (q (q (q (q (w 0x8fc6b688f30a56 0x24444b2894b14be 0xd3c1a2834b08e6 0x262c5e58989037a) (w 0x13ec27284ef11a2 0x19ac4bf8d31131a 0x26546b489910d56 0x29f62688c3d0e5a)) (q (w 0x1afa5e5c21115f1 0x30e44974a7d94fa 0x169c468894b1aca 0x263c178834f0692) (w 0x25fc30d86171222 0x26546b489910cd6 0x29f43008c3d0e5a 0x2e8c0d28be294fb))) (q (q (w 0x21ec6334c39899a 0x30f61178a5b103e 0x12e4547818d077d 0x13fc2c6858f0d32) (w 0x21b437986ed0b0e 0x226c4c089850fb2 0xefa27fc68d0d62 0x21cc3ef878f0eb6)) (q (w 0x23cc0dc85310de6 0xc8c18f80c306fa 0x7c401381fb1296 0x170466e85c3125e) (w 0x13fa2c6c89b130a 0x16344158aa3045e 0x1a342d38b3d08c6 0x226e17886870cda)))) (q (q (q (w 0x2654633c66b19e1 0xbc4300882d0e5e 0x35a607883229acb 0x170c6b6c8310de5) (w 0x24426b7c32303e2 0x13444bf834f1582 0xf4c336858c9ae3 0x1e4c2e08b3d0d0e)) (q (w 0x1bcc436886f1546 0x264431f82f10b4e 0x186c308898f1222 0x29f44c985290c2e) (w 0x1c8419a458d8c02 0x35d623e84c91ae7 0x1b2c5e64d77822e 0x1bcc21c80270d92))) (q (q (w 0x28e42e085c30dda 0x169c44d8851158e 0x263c48889910c7e 0x262c30b861b0c22) (w 0x18042c689891aee 0x26142c287330d7e 0x35c446884d11302 0x10e653e899312fe)) (q (w 0x263c488863f1ac9 0x31bc30b861b1322 0xc8a2c6ca7d1326 0x1afa5e6c0f1043e) (w 0x25fc268858d8b1a 0x2fd221cc439131a 0x19ac5324bf58c06 0xed2532c6030d56))))) (q (q (q (q (w 0x132419b82cf034a 0x1bb453c889a9acb 0x186c4c789110c7e 0x29f44c9897f0c2e) (w 0x35c635f898d0c02 0x33b2407c80f0969 0x252c4798ced86fa 0x1bcc0fd892f0a62)) (q (w 0x2b1c51c85c319ba 0x244431f889b10a2 0x25fc30b861b131e 0x29f44c98d710d2e) (w 0x262c35f8601131a 0x1bac43485929ae3 0x1afc6b88d3290d3 0x45c6b984cc9a67))) (q (q (w 0x264c5c08d0a9ae3 0x185c1fe861b14fa 0x29f43998d771ae2 0x1afc699897f022e) (w 0x16344bf4d0b89f6 0x24422c6cd0b09f2 0x1634468861b069e 0x13945604d0b981e)) (q (w 0x350e6a188209a67 0x342e4c58d0b12fd 0xbac4798ced125d 0x1f7c51083bf185e) (w 0x20a60de88291042 0x21b41df86810de5 0x123440488030fbe 0x166c230840b07a2)))) (q (q (q (w 0x2ef430d805d1052 0x22742948b4d132a 0x264c6858439130e 0xcd41c6847114fa) (w 0x20a62c688d1037a 0x12046978d1b0645 0x33b4414898899db 0xd3c4888337047e)) (q (w 0x1634468834b1296 0x186410c85d89053 0x290c319863f131e 0x1b1c60b88791472) (w 0x20a44c6872f132a 0xcd4122838d1322 0x244453e8993066e 0x23441a5894b069e))) (q (q (w 0x314a414c6a70b1a 0x25421e806b0d92 0x5ac37786f3012b 0x1d443c7886d025e) (w 0xa4c24788091006 0xe2427e85350362 0x3cc4c4848911e6 0xc8c676801b0186)) (q (w 0x346c5b88983063e 0x26044c28103017e 0x16344688439113a 0x29f44c98d0b0966) (w 0x9141f9443d88e2 0x227421e83371052 0xd3c4888d0b0966 0x1634468834b1296))))))))) (q (q (q (q (q (q (q (q (w 0x1f5c51c86f2887b 0xefc49786470a52 0xb5c10881bd1312 0x9ac4c684ef071a) (w 0x2b041fd833304da 0xfcc430824518de 0x13f653e8993113a 0x20a638f82d30769)) (q (w 0xefa4c1c6130bf9 0x6f42e18a3d947a 0x1cbc4c682eb0c06 0x169c53e89930c92) (w 0x219c5368c1698a7 0x26543638a4319db 0x20a44c1899118a6 0x864497898f0c92))) (q (q (w 0xe3419181f10422 0x2a241998119016e 0x13f453e8993113a 0x16344688d0b0966) (w 0x227630185c289fb 0x2654521886d1546 0x346e2d38a7d1326 0x2a8c117885309fd)) (q (w 0xee430185c31056 0x346c3978c53131a 0x24bc4c786490b4e 0x342c0f882110432) (w 0xd2c4a58a7d1326 0xd3c48882451322 0x25227fc58d11a2 0x5ac37786f30a06)))) (q (q (q (w 0x21b438d812f02d2 0x200c11787510f1e 0x6c66687ff1012 0x3f429a81b10526) (w 0x2dc4c488f30712 0xc8c0618d2f1926 0x264435884ff063e 0x40c27e823f048a)) (q (w 0x342c21c8981130a 0xd2c4a58a7d1326 0x1634468834f1222 0xa9c3178290812b) (w 0x18436286330d52 0x5ac37786f305ae 0x1f7c3c7886d077e 0x6c466688091006))) (q (q (w 0x262447983890a6a 0xc8c0618d2f1926 0x90c27f838d063e 0x25419b8335047e) (w 0xd3c4a58911087a 0x234453e89930696 0x12aa04acd0b0b1a 0x2544bf429189de)) (q (w 0x10e653f86ee812b 0x10f623980d1171d 0x13f62398529172d 0x13fe33786691519) (w 0x163631b86c90dd9 0x1af23a8c30b0e71 0x14a44034981812a 0x262c468898d087a))))) (q (q (q (q (w 0x18fc27284fb09ea 0x26042688a7d1326 0x263c04a8c1e9303 0x191c37949819302) (w 0x2dce5b986f294ff 0x26044c480951a3d 0x18fc0fd8b3e9303 0x2e5e04a8d4c967f)) (q (w 0x34a2629c09516d5 0x1aec53e89930c7e 0x226c4bf4c93812a 0x30c66688050f26) (w 0x262c29485a71ade 0x26344c4898f1322 0x13bc30b861109ca 0x314c4688c9309ea))) (q (q (w 0x29f44c98b971222 0x252c35d86010d7a 0x2a3204ac0951302 0x164a44dc5690ac2) (w 0x182c35f480f901e 0x147c36586ee9303 0x262630c86be8a3f 0x23424c7c72f16b9)) (q (w 0x29b46724a7d9586 0x2546a34b978cd6 0x29f64bf8a7d1222 0x314e60b866b14e9) (w 0x324e06280cf0e71 0x33fa685c72f0d81 0x29d438a4cff8c7e 0x1c5c54b859494eb)))) (q (q (q (w 0x342e27a8d0a9a37 0x34a626c85290b29 0x34a2697c5a50b81 0x1cbc35e4d47837a) (w 0x14a45768cc69ae7 0x290a576ca391442 0x180c6294d779062 0x1d0440d85729af3)) (q (w 0x1b2431e86ec8e83 0x11f426e84aa9af7 0x29f41a2897e9afb 0x179a04ac09512ca) (w 0xf5a158c2b50562 0x2bc21ebc7350fc6 0x137c53d4a7d9726 0x43c5554b93822e))) (q (q (w 0xce608983389557 0x291a6bfc69d0b81 0x2e343754a4786fa 0x360e107831e9b03) (w 0x361616582cf03dd 0x326636d86e51931 0x164a6c3c6130d7d 0x23ec57a4d639ac6)) (q (w 0xdd4637873291f7 0x2dc1908d4b076a 0xccc19b81a1058a 0xeac1c44af5848a) (w 0x1740484d898e5a 0x2bd413681a1074e 0xc8c10883211b12 0x2f146a58333016e)))))) (q (q (q (q (q (w 0x184c12283370086 0x9b41fd89831052 0xc841088d8915ea 0x1afc6a580b70646) (w 0xccc19b81a10c26 0x2ae45444d8b848a 0x363619b80430c26 0x1c7c5304d8f848a)) (q (w 0x362c6c784c51306 0x9145e283370666 0x298630986bf1a96 0x68416980510121) (w 0x16e419b8333190e 0x2f144c185fb0d46 0x362e02082450c26 0x86c10483cb0bf5))) (q (q (w 0x131419b4d918b62 0x19da6c9c2451306 0x16de2db83330e3e 0x2fc2db8b450ced) (w 0xccc169871f066e 0x2e763638b9c968b 0x352a6cac5310871 0x2faa6cbc245168a)) (q (w 0x9ac136822d058a 0x260c2fc83fb0b62 0xcdc19981a11b2e 0x2f14004800f0026) (w 0x298430986bf048a 0x1ca427d8a889307 0x3632394c2450c26 0x260e1228c1b1306)))) (q (q (q (w 0x2400982fb0459 0xfec544826b04da 0x13160238337098a 0x298600480130455) (w 0x16de2fd85b70bf9 0x14d46664beb8112 0x365e23684109b1b 0x17ec2fc885f07e9)) (q (w 0x21b45f943f58b62 0x1ee63dc8a1d1482 0x247449084d3123d 0x366619f896690bf) (w 0xcf44874d9b8692 0x234a6cecd9b1226 0x31d41a48d9f869a 0x2a8c5f6831a98eb))) (q (q (w 0x2eac0c4810c97db 0x1ab42b68507097a 0x12f6536822f0d8e 0x33c443383b917cd) (w 0x1b1c355866b1486 0x3686124833697cf 0x9f63f9827d0e85 0x368e07584f10961)) (q (w 0x9ba0cdc19b0241 0x9ba6d2c61b00ba 0x2b026d3c61b00be 0x33f404a4da989a2) (w 0xbac4964dab9196 0x36be50989489b5b 0xcd26d8cae512e1 0xd044694db38232))))) (q (q (q (q (w 0x134c46f4341929a 0x27d26dac8dd11c2 0x27a26dbc4d909aa 0x36d46db89eb09ae) (w 0x234c26a89a09b6b 0x180c2f34db9933e 0x36f65358dbb8b4e 0x1b0457984d71341)) (q (w 0xe741974dbf89a2 0x34fc25c432f861a 0x20fc41d881110f6 0x20fe2b3866b1b76) (w 0x34fe4338a331b75 0x14ac55e4dc18cd6 0x212c6d98090957b 0x36bc11f8243177a))) (q (q (w 0x21526e1c0450696 0x8fc6e18afd0232 0x212c1a588549b87 0x36be1a58dae9b8b) (w 0x36be6d7834112cd 0x90c0228dc30121 0xd2c4ce4dc39b5e 0x370e6e18dc792aa)) (q (w 0x2546e4c6cd09f9 0x25bc1918a8b0186 0x278c4e989d7068a 0x117c22e89cf133a) (w 0x3f41be88149b97 0xc7c04883350232 0x8fc1218bbd0646 0xdf41934dcd808a)))) (q (q (q (w 0x13f447880c31b9f 0x374604a8d0f1716 0x25ec496847319fa 0x37344b9897112ea) (w 0x24c26e9c34505d6 0x2543798cfd0c8e 0x13f440186cd10da 0xc8c0618dd5999a)) (q (w 0x268c4d089a90a52 0x2b946e58dd3133e 0x1cbc3968dc31a66 0x9bc02b82691b4a) (w 0x370e6d4861b05ae 0x1afc6e5c4f50e65 0x258c4a3831f06fe 0x374e4d5834b05d6))) (q (q (w 0x374a6ebcb8b0129 0x370e30d8d4d1b86 0x2c726e0c6ab1b81 0x41c1ce832f14c6) (w 0x191c4964a638d5a 0x37661a589589ba7 0x376e30d87330d75 0x376a6eccdd91341)) (q (w 0x305a6edc61b1622 0x269c23985a718ae 0xd2c183899f134a 0x372c35d4ddd8d5a) (w 0x1ba46ed4dcb8d7e 0x16943b84ddb8e16 0x2d046ee88790bb6 0x267c4d38af308e6))))))) (q (q (q (q (q (q (w 0x1ab4369834b060e 0x16b434185e69bbb 0x20943c888770b32 0x21fc43e8d1b0e8e) (w 0xef417a82e10cd6 0x25344af8567163a 0x224c4a9895712b6 0x1b4c3568ddd129e)) (q (w 0xea469980951bb2 0x60408c8335071a 0x90c12280911b8a 0x8c46d78dc7047e) (w 0x2b946d48057008a 0x13d4200870b1b96 0x9bc6e186bb0d7e 0x186c16b8da504d2))) (q (q (w 0x159c2958d1a8b33 0x24f449f88ed0d5a 0xee41de82eb1276 0x259c5c08d1a90ef) (w 0x159c53181b30a56 0x26845798c8d0d5a 0x1b4c05b8877133e 0xdd41c0809501fa)) (q (w 0x34cc18f832315f2 0x1aec6e584f50b32 0x8c46e1870b0d7e 0xb5c137805704d2) (w 0x16665728da90c36 0x258a43bc0c309f9 0x2b9446e4a639566 0x370e69988de9567)))) (q (q (q (w 0x177a6e2c6ab17e9 0x1e446dd88e30cae 0x23a43358b4110fa 0x179a6efc6b11b96) (w 0x209454886830cfe 0x1bcc43388711466 0x176c2ef85a50c66 0x19fc5484de18a52)) (q (w 0x21c451988251b76 0x238c31f86f310ce 0x1cb447385291bc2 0xbac46586b11bbe) (w 0x37244734ddf91a6 0xc8c57c80950186 0x9144678a1319fa 0xbac4658ddf11ca))) (q (q (w 0x8c446983b9077a 0x34cc46f8da904d2 0x186c16b826f0802 0x13d447084ef11ba) (w 0x164a2ccc5991582 0x28e441286eb0d02 0x21a26d4c87910fe 0x36a4672867f0cfa)) (q (w 0x1b1c2b385290cfb 0x1b1c2b3867c90d3 0x186c2cc86ba8cfb 0x350e6a185948b33) (w 0x1394470886911bd 0x186c35f84d109ea 0x2d02434cae511ba 0x23946d4c66b1b7a))))) (q (q (q (q (w 0x40c19b8231048a 0x11cc2b38c3d0972 0x237c1dc83bd0d5a 0x34cc46988e109a2) (w 0x21a447387310d7e 0x2b9446e8d4d0c36 0x232c17588d290d3 0x238a6dec599042a)) (q (w 0x232a434cdbd10d2 0x36f650982eb0422 0x169c44e4ddf91a6 0x21a46ef88ce913b) (w 0x18fc44e48698b32 0xeac1bb8d029bbf 0x1b3429a8095118e 0x21b437686f30d8a))) (q (q (w 0x216c31f8ddf1546 0x854109820511c6 0x36f417588cf1196 0x2b9446e88d303e2) (w 0x37862cc886911d2 0x9b402e8bbd0665 0x234c6de88cf048a 0xb5c30d8de111ca)) (q (w 0x23a446d88850b32 0x34ac4734dbd90d2 0x186c43488e91b7a 0x30c6618832090d3) (w 0x36bc10382170702 0x2f3e2948bce9b7b 0x9b26f0c34b133d 0x30c26f1c041008a)))) (q (q (q (w 0x36bc103821706e6 0x18bc165828e9863 0x2ec1b5836d0d52 0x1b3464380950172) (w 0xc8406184fd0d8a 0x25d41a289a29bcb 0x26826f4cde51bcf 0x37a46f5c973068a)) (q (w 0x26ac1a2897c9bd3 0x36b61a28dac9bdb 0x23d43248807185d 0xdcc6d689a51262) (w 0x37be29486cd012a 0x23d44328c310129 0x36b44b3889f134a 0x200c4128ca91956))) (q (q (w 0x219c4368871019a 0x14a46f786ef09fa 0x379c23982110432 0x85c1038de91bd6) (w 0x2bcc5014c318422 0x36f455e88f49957 0x30144b385670d5a 0x32ac4d489a108e6)) (q (w 0x13946188dad1b7b 0x378c43484d109ea 0x8446a6861b05ae 0x30c630d86bf0b32) (w 0x12ac25480e50791 0x37a64188dde9b5b 0x37ae6188ae5133d 0x30c46f583451b61)))))) (q (q (q (q (q (w 0x30c64348daf10d2 0x2ea26d8cd3312b1 0x2a444af868318ba 0x21c455188251bbe) (w 0x257431f86f310da 0xef4175892b042a 0x256c4a684d90a52 0x186c6ed89630e5e)) (q (w 0x3176572895703e2 0x8c41228da912bd 0x30f425c8103066e 0x159c356847312ba) (w 0x24ac2688959042a 0x1afc699896312b6 0x1cc41dc83bd05d6 0x31744b0894d0e5a))) (q (q (w 0xef657289570c36 0x1c6a61ecd331bb1 0x2d146c54c5d9a76 0x91413683fb0bfa) (w 0x297a69dc61b0d7e 0x2d026c5c6ad04c2 0x21ec6d4c335071a 0x36ec41f883b0206)) (q (w 0xc6a41fc66b0d5a 0x21ec672869b8d36 0x1c6c4098a5b0f76 0x159c06883350206) (w 0x31a420548138d5a 0x2adc38d83d10256 0x21fc5108811104a 0x204c1c68b4110f2)))) (q (q (q (w 0x269c6b5866b1b16 0x159c35684731a76 0x34cc5798dbf1bb2 0x378c0f889a90d7e) (w 0x2b944cf80d10c36 0x30144d448138696 0x204e1a58813156f 0x377a3dcc7b91759)) (q (w 0x3602634c63f1aee 0x20cc5518a4110da 0x10f26b5c63f1bbe 0x8546ec893115a2) (w 0x269c6b589a50fd6 0x2541d58333048a 0x268c26c85290f72 0x3446ed89ab0e5e))) (q (q (w 0xef41a58813133e 0x21a42cc81f105ae 0xef66188ae51a9a 0x10f64d282eb1281) (w 0x1bcc49f85291275 0x35ba3dcc63f05d6 0x14a46638ad18186 0x267c4d089a308e6)) (q (w 0x2a8c520886d0f72 0x169c3018ddf1066 0xbac4a147b98c7e 0x10f43dc8a41934e) (w 0x18fc5688d6a8f73 0x1ee26bbc6030b4e 0x864572886903e2 0x13d469985990422))))) (q (q (q (q (w 0xef469d861b0d7e 0x1ee616b8d4d1862 0x21a64cf82eb1275 0x20fc335823114bd) (w 0x251a41fc6b10ace 0x2ada6c0c9450e5a 0x20fa6c5cd8105d6 0xbac49e483f88e6)) (q (w 0xbac49f4dbf9342 0x1ccc6df883f15e6 0x29044348d8b0e16 0xb5c69d87b9087a) (w 0x84410c8ae51a9a 0x13d42688d330b32 0x186c1de8c310d7e 0x10f622283e8877b))) (q (q (w 0x288438d81291999 0x165440f8821045e 0x1ee669989728b33 0x2643a94a41868a) (w 0x3845b88cc09863 0x3845b848ad915a 0x14a42cc4cc1995a 0x21dc1914d8b89ae)) (q (w 0x14c4463487789a6 0x37ae0de8d8a9b7f 0x3840798b7110b9 0x14ac2cc4def9182) (w 0x66c5d989989be3 0xcd419980b7047e 0x157c1d58a8b19fa 0x1a3c3668deb012a)))) (q (q (q (w 0x2e3a6f9c8770646 0x362c096812b18ba 0x81c668412b88e6 0x23c45fd831f0642) (w 0x362e10b832698bb 0x3176478838118b9 0x37d636d837506d5 0xd144bd8df118b9)) (q (w 0x159c6f581bd09aa 0x13546f84c5d8d5a 0x240a6f5c5670d5a 0x363a6f8c82701c2) (w 0x20fc661898317f6 0x85c10c8deb1be2 0x135418f8321040e 0x311c1ca8a9a9987))) (q (q (w 0x330c6f5c375012a 0xef430d8c5d1b96 0xefa62ec1bd1a66 0x30ee0de84731876) (w 0x18e43b7877f025d 0x32c43a985af0cce 0xd7c031806700ca 0x5ac0a4814d06b6)) (q (w 0xd6e46189e502d2 0x12542cd801f1861 0x1df44018821025e 0x40c1ad878b0f12) (w 0xe341c98391066a 0x3342958a0f1876 0x2544848983128e 0x94c1ba838106fe)))))))) (q (q (q (q (q (q (q (w 0x7e4f281bd09aa 0x242419a8801185d 0x85c40e80e1016e 0x7c18f8321040e) (w 0x6f462e8ded1b96 0x7e23983bd0c36 0x22721adcb131409 0x28041c68639947a)) (q (w 0x2dc3218983066a 0x27fc49f81610362 0x8641088cad0032 0xc840f88207042e) (w 0x2b0427a8975063e 0x21d643a83be8eff 0x30fc36983951402 0xe044ba80951306))) (q (q (w 0x2b046e584f506ea 0x186c00f835b0efe 0x336a00fc345077a 0x1bbc37685350c8e) (w 0x32bc67e8dd686b7 0x14d45ef4a3d927e 0x27fa62ec0cd1863 0x32b60f88219113a)) (q (w 0x24046568cc10645 0xd6c4368aa318ba 0x201c2474cad916a 0x2f7a658c0cd0a6a) (w 0xefc0bc812d0a36 0x38405e838d013e 0xccc1628acf05fe 0x91469d8d8f066e)))) (q (q (q (w 0x32b44398a010fbe 0xdcc04a86cd06b6 0xa4c3238cb11202 0x22d44eb8a03147a) (w 0x34cc1de877f12ea 0x1cbc23984d5068a 0x7c30d86bb0e5a 0x31540f88876825b)) (q (w 0x1bcc43987ad0d9a 0x240a1adc5290c8e 0x23c44c18905113a 0x22d61b983208eff) (w 0xc8c0f882190efe 0x10c42b0835b012a 0x2a446a380c3019e 0x331c24681bb190a))) (q (q (w 0x200c55188251952 0x32c4379886d10e2 0x6f423984d50c8e 0xdcc627435b8a52) (w 0x102a3bfccfd0642 0x9141308a3d87e6 0x24b44488df30666 0x186c096835b1a66)) (q (w 0x22461de8345003e 0x1b34448821110ed 0xf44230877f012a 0x1234548838d0186) (w 0x200c41283bf198e 0x21cc43688710fbe 0x11cc26a8d330de6 0xd6c29481bd0e5e))))) (q (q (q (q (w 0x7c30d86bb025a 0x33523bfc3bd068a 0xc8418f8031040e 0x8646f9489199fa) (w 0x313e1a2892d1282 0x84467e8df31ba1 0xd6c3bf863f189e 0x13541a28d33077a)) (q (w 0x186c35d872d08e6 0x37321adc12d003e 0xcc137826b05f6 0xc8c560861b0802) (w 0xe445fb477f8422 0x1f7c41183bf0b36 0x202440185690ac2 0x282431a8bdb0b32))) (q (q (w 0x2834358877f0bbe 0x30c48389830a56 0xc7c191809506fa 0xef44a2821119fa) (w 0x6f456084d50916 0x278c1a2897b025a 0xd6c4e289e1117e 0x7c30d86bb0e5a)) (q (w 0x362419a4c4f8c66 0xcc1e48def016e 0x177c18f83230b6a 0x190c50482190bb2) (w 0x34cc3198c4f0526 0xd6c460834512f6 0x7c30d86bb0e5a 0x21c17f826e989f)))) (q (q (q (w 0x90c42e812100ae 0xcd419980b7047e 0xc7c1918def1b12 0x186c35d872d1a66) (w 0xcd41c68c3a9953 0x30ee6f780b7120e 0x28344028a251139 0x32b64838983185e)) (q (w 0x22741c68b871419 0x20143ef8a25077e 0x158462a4cc19012 0x1ea406783d3096e) (w 0x1f5c5ed848d045e 0x5e41df851b0faa 0xe341f58093013e 0x2b3c17f8103017a))) (q (q (w 0xcdc19985fd058a 0x13541228d3b168a 0x6f430d86bb08e6 0x27144f089e31182) (w 0x29220bcc1610526 0xefc14a835706ba 0x20ac41a87df0f5a 0x2834358889d0b4e)) (q (w 0xdcc04a8cc102f2 0x282461d8321195a 0x81c10b821910ba 0x34cc1498ca903e2) (w 0x1aec3968ac108e6 0x2a3a0bcc1bd0c36 0x20142b485610f26 0x13545ed86030b32)))))) (q (q (q (q (q (w 0x1ac44e289e1117e 0x9bc02b8dcc86bb 0x177c14f8da504d2 0x14ac506835d1412) (w 0xdf406189071306 0x8443bf831f0646 0x278c6278179128a 0x4b40de835b12f6)) (q (w 0x7c35d8ac10e5a 0x122c1a283bd0c36 0xe5443a89f8803f 0xe0404a89830da6) (w 0x18e44fc412d86ea 0x190c19a8983071a 0x27dc49e80b717f6 0x81c10c8211108a))) (q (q (w 0xc8418f803103e2 0x1cb409689fc82f3 0x8646bb89f6825b 0xcc205429f83e2) (w 0x8fc09788450092 0xcd41998103016e 0xefc548838d08c2 0x2bb43eb877b1042)) (q (w 0x27e414f83230186 0x14a426888b107e6 0x6f40bc812d13f6 0x13d44fa861b0d76) (w 0x28ea14fcd331582 0x25449e835b8d9a 0xccc1b9837d071a 0x27ec14f82451306)))) (q (q (q (w 0x27d40de8179025a 0x290435d8ac109ea 0x34cc1de861b003e 0x4b657289e8803f) (w 0x1cb404a835b13e1 0x2bd41c683ab1276 0x34ec6c7833319d6 0x2b9469982451306)) (q (w 0x24ea0bcc61b0d76 0x2e7c51d88fd19d6 0x1994344429f8d9a 0x12e42af85871516) (w 0x28ec08186f30d32 0xeac49d83350c8e 0x8bc14f809519fa 0x1e4c3eb8a390faa))) (q (q (w 0x27ac26883bf0fb6 0x2b940bc89ef0d62 0x2b0427a86e90e66 0x177a14fc61b0d76) (w 0xcc043826f15ee 0x2dc431812100ae 0x186c10c831f0646 0x1e3c3ad435d9a66)) (q (w 0x21cc00d846508c6 0x14c45cf886316ea 0x30c05b86cd0722 0x33ac191809511fa) (w 0x2734149821119fa 0x2ecc39545879156 0x66c37089990346 0x22b405b83890242))))) (q (q (q (q (w 0x12e231cc31f0646 0x14b416086991136 0x36ec2c686ed167a 0x28cc43688531ade) (w 0x20ac55180b7045e 0x7c410b8ddf10c6 0x169c30185870c72 0x90c1ae89ed0c7e)) (q (w 0xccc0818231047e 0x34cc14f838d066a 0x134445589cd1362 0x5e44f786b113d6) (w 0x13d4374873315ca 0xa7e30d86bb1582 0x27b42d38603186d 0x24ec33581f10432))) (q (q (w 0x27cc6f5831f0422 0x27bc14f89f10e5a 0x13d44f581bd02f2 0x2b9435d8ac112e2) (w 0x18fc67841798c36 0x7c0bc812c853f 0x7e69983bd068a 0xc7a096c4731579)) (q (w 0x26842b3812d191a 0x32ac6de89a90d5e 0x2b046dc899f09ea 0x186c4b38ae50d76) (w 0x4aa096c01f1a66 0x3cc6c541798ace 0xd74562801886bb 0x376c096435d97f6)))) (q (q (q (w 0x14b6301829e825b 0x81c10b82111bc9 0x37522c3c31f1142 0x34244d246398a52) (w 0x200c246886507a2 0x294c433886d0b4a 0x191c366830d0de6 0xdf41b98931012a)) (q (w 0x161c31c80cd11ea 0x1aec39789a30a52 0x259c4d584730d6a 0x265c44f899b133e) (w 0x186c5728db91342 0x1dfe096801f1a66 0x1f6e4d58d2b1351 0x7c30d812d0efe))) (q (q (w 0x5e63568178825b 0x207a3bfc47318b9 0x16544d386d3172e 0x14ac0d98983012a) (w 0x159c646838106ea 0x21545fd88f4900b 0x330c10382170366 0x267c4d18805063e)) (q (w 0x34cc38589a11b96 0x13d42688ae5003e 0x201630d812d0d7e 0x1b3437887ab0529) (w 0x24c404a863f04ee 0x8641088373134a 0x324c19188f503e2 0x161c31c80c3019a))))))) (q (q (q (q (q (w 0x1f6c4cf89a30a52 0x13444d08997113e 0x13d43e188050d7e 0xca435f835115ca) (w 0x186c129801f025a 0x7e6998313077a 0x8c05782770e71 0x2ba442d8295091a)) (q (w 0x81c10b87ad1006 0x21dc439886d03e2 0x25432386cd0de2 0x220c1be83731196) (w 0x4b6294847311aa 0x7c410c8d7711c5 0x200c411852e86a3 0x1b243658b8f0fc2))) (q (q (w 0xd4419188770186 0x231c4c181b911ca 0x14a423988d511b2 0xc841038c9086a3) (w 0x1f0c1a8812d063e 0xc4c129832906a6 0x2914031889a825b 0x36413982790372)) (q (w 0x359a139c7730e72 0x162c0df86890576 0xcac08583bf0372 0x1f9c1f784bb096a) (w 0x377c01183d304e6 0xa5c14a8b8f091a 0x200c5518793104a 0x21c411787df0f5a)))) (q (q (q (w 0x219c439886d10de 0x232c057863f0de6 0x864108885b11c6 0xc4c0f88207042e) (w 0x11cc46a888311b2 0xc8a139c6b50a52 0x11cc5c783518186 0x2522c3cd3311be)) (q (w 0x1b346d5458b8d9a 0x21b437986ef0c8e 0x233c13985871006 0x23844738529025a) (w 0x2374397872d09a2 0x2b9435d8ac111a6 0x7c46f83bd0c36 0x19ec672412d9a66))) (q (q (w 0x208c43d86eb0b26 0x14a42b386c710da 0xcd4467427389a6 0x40c5a6838d0656) (w 0x134c1398a5b0e36 0x237c55985670d5a 0x7c09688e91a66 0x1b1c31f8d7884e7)) (q (w 0x9cc58988e08657 0x6e44634273803e 0x234c2c3c3811bd6 0x6e42958d428c73) (w 0x36d446984730cf7 0x32444638ae511ba 0x18e419080c3158a 0x239c55288e10ace))))) (q (q (q (q (w 0x186c09688e904e6 0x34cc00f88df077a 0x1a413b873c803f 0x9ce5998b8e825b) (w 0x18e629483190de6 0x8fc08c83e3190d 0xcd44dd82150bbe 0xeac46588e30666)) (q (w 0x18cc323863f0d8a 0x2bbc37986ef012a 0x1cf646d88850c36 0x18fc4658bd311c5) (w 0x11ba3b9c6330c8e 0x102c05587ab8882 0x2541d5833304ca 0x23943588a490d9a))) (q (q (w 0x176c2d285b107e6 0x237c442861b0bbe 0xe140bb47db8fd6 0xccc05e83ab159e) (w 0x216c14b8061066e 0x86c104825f1196 0x236c44287db042a 0xe1630d88e70ee6)) (q (w 0x2ef45f584c50d7d 0x91446d88850666 0xe144718ddf11ca 0xc6418a83d1118e) (w 0x123c24680c301aa 0x2b9446e83bd0c36 0x233c39688e7119a 0xe1600f88d31426)))) (q (q (q (w 0x2b9446e84731b85 0x1f6c55883848fb7 0x21cc43687ad1006 0x161430d873d10ce) (w 0x237439688e70a52 0x234c50988cf15ca 0x22721c2c01f1a9a 0x34ec6da88e50c72)) (q (w 0x238c31f87db1a66 0x1cb447388cd0b0a 0x284c4678ae511ba 0xe1400f8d4d11a6) (w 0x15c10d826e8fb7 0x216c08c8afc8437 0x369411f82430122 0x236c442861b04d2))) (q (q (w 0xeac0ab836e900b 0x1cd413b80950dc2 0x3541ec88c70fc6 0x1234011843b04e2) (w 0x200c14b8295091e 0x1bcc439886d0f5a 0x232c42d8647015e 0x20140f882150412)) (q (w 0x237c6da84730436 0xe143ed85bf0fd6 0x235444183bd0c36 0x239c29488cd0b0a) (w 0x233c57288dd0e5a 0x7c6a688d31426 0x413 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14942159955973048942596),(6,1053962173398220933),(10,1053962173398220947),(11,1053962173398220963),(12,1008895386771816544),(15,12148088984),(23,66498742336053757865033852),(38,1188963496839159812),(39,1188972292932182020),(58,995381289220677764),(65,14942214005766452543494),(74,1523770),(84,1157540014005125271),(88,1139539913710731452),(90,124824616366432827151122451),(96,959351393092796563),(134,10256632915856673923090),(138,8302007728899599098009),(142,1035923583082487973),(143,100065961246871),(144,963857191877664914),(145,117659959255191),(149,309520676712115437334411517977),(150,103456806871704112664787235904115217317892),(175,12433582936723997425730),(188,38388006895680451890552857),(194,12986944727638819987479),(199,13134563722822712401961),(201,129660762420795607546544150),(205,963855542610223250),(221,12987070831176964055057),(225,8301962670360853979270),(226,8301962670360853946502),(229,103366241132713),(231,123156108116120),(233,9372072020758840705211),(238,7971868418978875625020946746196004),(240,124825206662251983023669283),(260,13135230291305114116120),(269,1044961019443880069),(275,1026919682631073957),(279,3383639),(284,13208337187768711438383),(285,10846928735012546469922),(286,402943173672859391269022351191967659212808),(294,819750800968704162),(295,1035923583082487970),(296,1035927981531660455),(313,115154796441209404350152724),(318,65798611401359282513404559324264660998),(328,120960574963860),(335,4686036005155767099440),(343,846776247359012997),(344,108203214755541699262816303),(370,90673421170501635002310673),(405,4686036001307274756144),(407,93696437024585678579875862),(408,12752183431),(412,855784545655709849),(416,98966247571511),(424,12148047893),(429,4611978786491987238944),(430,8264988121268969775200),(463,1720444884563222575),(466,2555776747748960717202868393869318),(478,11342643249),(484,887298196832829572),(485,109412279795844),(486,950348591616016516),(487,1022406185653944452),(491,207996898736464502577602543620),(492,1459221259950268420),(500,1026937276964839556),(502,21878194247),(503,21878325319),(505,126458200121478),(506,77682044239947548274974886),(524,12950091770787864870978),(526,923326993851793540),(531,986377388634980484),(532,1058434982672908420),(534,128657491853447),(537,12544182333624384331796),(540,37783433305411993916342304),(542,1067478470241067140),(543,70126110225840184721735812),(548,1144031965311123575),(549,103064911087296951567622185),(563,1513262256791060496),(567,123159329734800),(580,981902380739747986),(584,12544182333624451440660),(605,103367511405016791560798230),(606,4605482298592619724392966538025287142198149138),(610,38552236804478320756767003659581194385),(621,1130524467179200717),(638,37783433305408695045890068),(639,2576140869556192473976841217114118),(643,124826092304153396034289690),(646,995415926790119594),(655,208915598680155),(656,106389051204313617468227613),(662,4686036005155699990576),(663,12986944725439058542621),(669,8634089657919538003996),(683,1135030266232471708),(685,1135036313546424476),(686,1071984270167023814),(696,12913288357932669026334),(697,12913288357382577635358),(698,9445881521098324631742),(703,1008928926708973726),(704,1144037465621479582),(705,1144036915530088606),(707,42040669190293292734655931453180084248),(709,12483272827),(710,25502392427),(716,2393564522011669832017055913869337),(727,255045572327589054522597621764),(731,77682044239930503562903718),(734,1053968771944571042),(782,13134581738870691110980),(783,4612172439626294001684),(784,124826092376219787239112746),(789,77380661294717442215755945),(796,309517654397539377514107281445),(802,1711436586065502285),(824,13503584176538450182190),(825,9408965507256858501290),(826,131407344877742),(827,139654017663150),(828,139654017630382),(829,240188780625134525141582323732),(830,38388006895682650980933681),(845,1387176308752285716),(848,15532708014095745040434),(860,17181769941),(865,139103792013465),(891,139105066270805),(908,1720444884026638398),(909,103367511432038939215175702),(916,71939609640231268873740434),(922,14351864145614343290884),(923,237708971168674583382570696710),(924,14499438098204019703812),(925,14647012050793696116740),(926,7707947054122557461003440264806424),(927,14794586003383372529668),(928,2555846082063747991168796903096350),(929,14610172612439680614406),(930,15089733908562725355524),(931,15089787958356128956422),(932,117110606307485),(933,1143997876692066345),(934,93394131737694472273362980),(935,3514653),(936,118779396986073866154590212),(937,23575750763100529028571140),(938,3252489),(939,3350793),(940,14315015690164528848900),(941,25942680003083386629978382538154258800297690316804),(942,25942680000359466078481550488527759928556655788036),(943,3318029),(944,3350797),(945,14351918195407746891782),(946,14462598659850004201478),(947,129660319644891343849947155),(948,14794640053176776130566),(949,129661795582611912733114394),(950,3991994022093162792976291258330381132134219782),(951,128452869835063674763231274),(952,15385134061506068627506),(953,70124929422517294576017432),(955,3186967),(956,1035928530884796566),(958,3449113),(959,37783433264875748509065241),(960,208915598884965),(961,3219739),(963,3350811),(964,3416349),(966,9224218816401341014189),(967,3547421),(968,3481959),(969,3481969),(972,3252519),(974,846776247359086725),(975,107900466539568310081847304),(976,3547433),(977,3219755),(980,3416365),(981,130307161989264),(982,3547437),(983,1582186420220897410657437207363590),(986,1044961022799282309),(988,100066900230198),(989,3547445),(990,3449143),(994,3252537),(996,3350841),(997,3383611),(998,3547451),(999,285879952189649324631164436841216453757681493283774470),(1000,3350847),(1001,89070240825423),(1007,3547457),(1008,14499618272979467206722),(1010,3252549),(1012,3252551),(1013,1876183),(1015,262472608100405034159400132612),(1016,3285329),(1017,14610298737421724516418),(1018,8707894651364686012580),(1019,15053020595190753755202),(1021,113810326306948),(1024,1535832480656261152),(1025,3449173),(1026,631404734885806421936239050776),(1027,187475122028636),(1029,5071162014192985097364679685234834),(1031,2393564522011669832017055712936006),(1032,3514711),(1033,5213032408601013645906370340757529),(1034,774708206148550700),(1035,756693807639068712),(1038,1144003375592931454),(1042,3514721),(1043,1026909785281298532),(1044,1157556508693053598),(1046,2097377),(1047,17181761752),(1048,3121509),(1051,111527760786504077349240902),(1053,3449191),(1054,729668911339962396),(1055,453124441573706141168128680021),(1057,1035916984536039526),(1058,963859390498111574),(1061,810737003167514676),(1066,89070240825408),(1067,819744202422255670),(1068,2474709017822220544144454808125460),(1069,729666712316706840),(1070,1134996176338190460),(1071,8265105231901643972648),(1072,1049456374277546118),(1073,954852191243370580),(1076,116559775957041),(1077,619032286222306828269533659270),(1082,38387896242224961335722016),(1092,574471886044236157014057746564),(1095,425883413369146834369548369936),(1096,6936818044362253762588),(1101,17614238573116594006839822204813836294),(1102,1603340847884836900),(1105,9445872497403911209004),(1108,8043699253277296517184),(1114,102816485187732),(1131,1053962173800874068),(1147,1130522268021588116),(1149,1053962173263609884),(1163,1026913082406707240),(1177,13134568226422339739683),(1178,309054435489316316998789229652240924964740272335405060),(1179,202317388120143),(1192,1148521271623344298),(1205,6936818045461833441437),(1216,15504023768),(1217,127005875314844),(1220,15369699497),(1223,17114603673),(1228,1148520721598988442),(1238,137454725931218),(1239,8301827554674377588872),(1241,539804124335263322627856769187),(1243,104465886863513),(1245,62266690297157462326059166),(1247,1130524467246309524),(1249,56523776100114064710279313),(1251,85838345315541998721253396),(1253,71637451769616633211142276),(1289,98966247579703),(1290,1031445275444158674),(1291,1607814207385141268),(1292,9224358428539813707933),(1293,208915598770235),(1294,3449141),(1295,2150158270771006118228631549427716),(1296,3416405),(1297,16980598910),(1298,3481957),(1299,117110606307481),(1300,25943270991886960299943602440687693649087540805636),(1301,106179065807071620372715647736749119029252),(1302,25942680003081725013854013281011702741382419578886),(1303,1026915284316102803),(1304,92369177813047),(1305,3383655),(1306,2941285),(1307,17181614233),(1308,3416445),(1310,70126184003807081147728006),(1311,584378427639960483573290868876),(1313,208915733127276),(1314,106390084249006641569333277),(1315,959366238043406493),(1316,15237560108916392214578),(1317,940942028867007175288410570788),(1318,1711436586065502237),(1319,990910679572750483),(1320,3121467),(1321,37783433399989785114329138),(1322,122060220833990),(1323,117110606307475),(1324,137454121869525),(1326,2576168112700718162342902378414150),(1327,3712091991949047133647127209238610),(1328,1026919682362613907),(1329,139650057355289),(1330,1612358492500041798),(1331,106390158035981836896362528),(1332,139103389237435),(1333,3137895),(1334,3383679),(1335,11806353092076257017885),(1336,106389051217824416216391709),(1337,104465886814355),(1338,314473646569911892749278756912),(1339,314473646569902882800573743145),(1340,3121521),(1341,972895731307823254),(1342,314474552895314696800511041572),(1343,208915598639149),(1344,15571001497),(1345,77682081124419699876339860),(1346,17181761765),(1347,1153061709319864508),(1348,7896030713549163741318),(1349,1148548761762881719),(1350,2150158270771006118235229424582662),(1351,500913590795190158330010026867103191252998),(1352,106390084249003342833516576),(1353,17181630677),(1354,1004422574141300882),(1355,3137889),(1356,2662679),(1357,1724914395571945504),(1358,17181253785),(1359,1157541660923265108),(1360,17181745368),(1361,3449189),(1362,16980443361),(1363,125908847075538),(1364,92919873962120),(1365,959367336212717704),(1366,1876184),(1367,103366240968851),(1368,1900633),(1370,1876121),(1371,141295700901952),(1372,1900697),(1373,128104379760680),(1375,990912329042010260),(1376,1769641),(1377,1384601),(1378,103366241099939),(1379,3416421),(1380,3023205),(1381,127557846032520),(1382,7600882805620897611910),(1383,927846538478362758),(1384,448172077138135766489616842773),(1385,2924885),(1386,16980386008),(1387,13134550211474074476585),(1388,70125667260751747770007684),(1389,1044953869128040512),(1390,13577290084189959725097),(1391,100616656674966),(1392,1044961022799683748),(1393,1900757),(1394,1745065),(1395,1607853794636169308),(1396,37783433354926297895436300),(1397,13134568225872584024105),(1398,15385147560759205765140),(1399,208915598639163),(1400,1711437685778587693),(1401,141304223498304),(1404,139100369035428),(1405,8560329682331811217544),(1406,140200014766230),(1407,139100369035427),(1408,846776247359135892),(1409,12544763297975442276372),(1410,140204712984792),(1411,62266690297153062937165958),(1412,1044931881915932808),(1413,3137917),(1414,16980386005),(1415,1441256888481480736),(1416,1900769),(1417,1843369),(1418,1144006672785088537),(1419,7859033637662579933320),(1420,140200283398294),(1421,62266210636771150550663302),(1422,14093884496543493054526),(1423,9335025397028340605076),(1424,9224218816400669827226),(1425,9408767324131020636294),(1426,125906229469332),(1427,1148557009979408572),(1428,9224227823600461521050),(1429,13577375654783514107984),(1430,1062977070778040533),(1431,9224218816401340883101),(1432,8634058124478226317370),(1433,3121493),(1434,37783433282878050847293472),(1435,37782326356633139330547744),(1436,11585127269531094761514),(1437,77380587498732848811556908),(1438,13577290084191100739601),(1439,107599010100151416810545193),(1440,14093884486098132590654),(1441,14352044320389790793794),(1442,9482702941203526369427),(1443,121506639339669),(1444,57430913249733199866814610),(1445,114861087508179586827198500),(1447,127008962699430),(1448,118209782268057),(1449,128655344099495),(1450,104465886945443),(1451,102761941677051505598177305),(1452,8707903660214080315556),(1453,118210252169369),(1454,17181712537),(1455,129757741858980),(1456,17114636513),(1457,17181630617),(1458,12281438247),(1459,17181745321),(1460,16980385945),(1461,2097305),(1462,2097367),(1463,8523368657784785109128),(1464,64684283618911595967692934),(1465,4612172464367923232816),(1466,4612235516962534981680),(1467,17046683701),(1468,118209782268051),(1469,7969961829224420925593),(1470,17181712599),(1471,1157564759190519904),(1472,12282150975),(1473,125906699329705),(1474,139105067114701),(1475,127006345191593),(1476,1950094376940470304),(1477,37782178872765186853543961),(1478,12544339963460102823956),(1479,102763306790159455309414420),(1480,108864805871769),(1481,968391031162069145),(1482,37782916828106975730884644),(1484,139654889996504),(1485,842272647731773588),(1486,1711437685778554909),(1487,1711436584387567645),(1488,1144040761404145783),(1489,628941247772833425907936116886),(1490,137454457340067),(1491,114362364010649),(1492,77682892794679638657261737),(1493,14093884498194169839678),(1494,1387141124380196884),(1495,8338770589565932830883),(1496,56826413396899792099238028),(1497,131403183644834),(1498,972895731106103391),(1499,13134617768217465888804),(1500,62870636635070971071570060),(1501,7969961814378463568008),(1502,9408767324130752200838),(1503,1044953874764980293),(1504,14094388937636923261046),(1505,104465886994601),(1506,127558852665510),(1507,12544200349672563974164),(1508,8191327264458147045523),(1509,139100369035433),(1510,1031441424804323481),(1511,1711437685778554965),(1512,5111746644975532476446456277139596),(1514,21103644603738431038246131263311314950),(1515,619035913110468662294100541586),(1516,1058450378654703789),(1518,8191327264457341984921),(1519,37783433282890696774795284),(1520,1153061707172241598),(1521,118210252169375),(1522,972895731106496607),(1523,4686036004056255488065),(1524,9224227824150619988131),(1526,1042438604351365667722918920212),(1527,6494015113553259929733),(1528,119688341966159519812812806),(1529,114860497212360430954651668),(1530,13208440778806814089254),(1531,2150175605558518093897894350536710),(1532,130857387704486),(1533,103366241001619),(1534,103366241132707),(1535,128657491853376),(1536,17180573760),(1537,1053962173263806516),(1538,141304223744064),(1539,12544200349672429223955),(1540,9445872513898734067869),(1541,21103644608692609047026881621257224198),(1542,127008760971375),(1543,1900759),(1544,1761385),(1545,137453047685283),(1546,17181745367),(1547,1720444884832018494),(1548,1892568),(1549,1892567),(1550,118207701368856),(1551,2097381),(1552,1720444883556614203),(1553,954852741670437013),(1554,129757876101284),(1555,14093884482798926413883),(1556,8486326525008387784854),(1557,1035928530884771990),(1558,14429241408),(1559,12544222866021097381913),(1560,37783433264874648796110868),(1561,569521637007372073917843021888),(1562,1607845547359404080),(1564,628941247772833425907936321686),(1566,98967388602393),(1567,1008892082800304153),(1568,963857191877664917),(1569,963870936712544405),(1570,107598382910851810972770345),(1571,14093884482798926438459),(1572,9335119980317432512564),(1573,68626101373420936270873794360755544146),(1574,4605419686637045488863085169211410357504442418),(1576,8781668106414274691174),(1577,38387896264764402700894256),(1578,27404360062709763976092039114932252269254893764612),(1579,14130755464493819117618),(1580,11879645343),(1581,144296506903552030783294527347498240049158),(1582,37783433264874648796110873),(1583,14093884494344469569567),(1584,13577375654233758277680),(1585,12544222869320035377172),(1586,1603340298196131876),(1587,4686036004056255488048),(1588,572025879065829412),(1589,1720444884832018526),(1590,138553968263254),(1591,1892577),(1592,314467903286725916984489852987),(1593,1720444883556638779),(1594,11275534389),(1595,1053962173263708200),(1596,1044962122310926447),(1597,1720444884832141391),(1598,810740296265826329),(1599,1531272257522393108),(1600,106389051208817216424812576),(1601,12986944728738332057677),(1602,1585320401054588960),(1603,1125988977083465860),(1604,1139514621720625180),(1605,202317119479856),(1606,1139514621720789020),(1607,106389051217826065685323808),(1608,6678451024144356253720),(1609,118780098020886115820675078),(1610,1747449437414326288),(1611,11543126057),(1612,1130532163022184572),(1613,14462814868371346866222),(1614,1062975419295498403),(1615,886463599936530901493638414374),(1616,1031449119036588164),(1617,108203214769053048236687430),(1618,104465886912675),(1619,564532698138107373520033136656),(1623,8264992624863697272860),(1624,37782916756040584928665625),(1625,1071984270166646947),(1626,11031504262140027600902),(1627,172881056593832654705548042119690953293830),(1628,11585104749882549493786),(1629,815240603533221967),(1630,13134568228071808999492),(1631,1711436583582261277),(1634,14056833363716612964420),(1635,102763306790157805840179220),(1636,128105185067060),(1637,99516338929708),(1638,12544200349122673451028),(1639,12214149145),(1640,55012803243485373355442204),(1641,8486317514509389709340),(1642,56826192017950459277180956),(1643,1876193),(1644,4612235514761900826665),(1646,107599010100150317097525289),(1647,99517413490845),(1648,125906229502109),(1649,4612235518062315241552),(1650,14093884496544365551703),(1651,196271215165548),(1652,37783433336941040000933929),(1654,1715941285204647998),(1655,1715931938416295984),(1656,4686036005156035559472),(1657,1022435876964696212),(1658,8560320693277451124884),(1659,886400735498763035597200465955),(1660,32039855021073394857205826),(1661,7822162666963474751634),(1662,102816485318825),(1663,37782990615083270971883568),(1664,128654404575399),(1665,9224227824150619857043),(1666,8634058123377103929409),(1667,1153061709118038183),(1669,17114661089),(1670,4381525415372725074774249677324420),(1671,1135009372893569078),(1672,959382182505422996),(1673,117112082825364),(1674,17114833112),(1675,139103053742269),(1676,1139532216256602260),(1677,2576168112700238546999185020272672),(1678,1139532216055521469),(1679,2097365),(1680,314473646274754978171178377264),(1681,120960574849172),(1682,1139548159779446972),(1683,1148557009979556030),(1684,106390084249006641368006681),(1685,17114833128),(1686,140204712935634),(1687,13135104156977221902404),(1688,2072801),(1689,1761449),(1690,13171389648178554486852),(1691,2190757759251544686370865824809028),(1692,139103322153113),(1693,1157552110109589673),(1694,292182262422707962826025648148),(1695,14056950469402760618022),(1696,17181761749),(1697,240188780772721990180549165076),(1698,13577299091390623776813),(1699,106390084249006641368277017),(1700,292187098568775839153142677552),(1701,17181761705),(1702,2097321),(1703,990910679573217413),(1704,14093884494345342271579),(1705,7969952822022146015365),(1706,137454725947602),(1707,103366241001625),(1708,2576170576490284032236265043787782),(1709,519972560238955430832119850388857202802694),(1710,990910679707459780),(1711,103367511432038939215175750),(1712,34894767828807867753190291423424546368605864984582),(1713,240188780772721990180549558340),(1714,628938829884278182256888438934),(1715,1582216129874555527191914881269764),(1716,117110136406169),(1717,309516143387856827865293422612),(1718,196271215050844),(1719,448179029088805865161474457692),(1720,77682892722613246647263385),(1721,17114603736),(1722,77682892722613247653896342),(1725,208915598762029),(1726,120960709206164),(1727,13134568226422340083780),(1728,1157519670690938924),(1729,125906699329699),(1730,1017918530891579555),(1731,15503917225),(1734,102763306745121806009704468),(1736,70126220964827780487618706),(1737,8781690629911110672553),(1738,37783433305411993647448093),(1739,8560302678877800636552),(1740,100059853529129),(1741,12214247465),(1742,12215189557),(1743,83567179112489),(1744,127005875265686),(1745,990909029164490905),(1746,96768365985937),(1747,96768365985945),(1748,115459167957137833887277143),(1750,544758907139085341769740632196),(1751,100067638968345),(1752,98967388602420),(1753,104465886863507),(1754,1008923978503487577),(1755,1008923970248548377),(1757,13208400242012121243686),(1759,5756068766866727477272),(1760,1715941283929563174),(1761,92918933798936),(1762,1612358492500041766),(1763,13893009433),(1764,37782510927672063031730196),(1765,17047716072),(1767,815246651317002388),(1769,819749698570919990),(1772,117659824472089),(1774,23478191409715498355339960359422874156970403078169),(1775,1603350193733672996),(1776,116553870123033),(1777,127555161366663),(1779,123157516910617),(1780,1715940184417935396),(1781,5131917625767301738456255799099424),(1786,1139515171880214682)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478316,get4 s2478316 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478316 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x238c1f182151009 0x191c31f87731196 0x2a8c43686f30e7a 0x284c29488cf0412) (w 0x353439688d311ce 0x7c30d8ae511ba 0x85650983408413 0x36a44724341803e)) (q (w 0x1aec3f588df1a76 0x1c6c46781030c36 0x1ab41178a6d0682 0x82447488df0ace) (w 0x1fac5728db511ba 0x2a6408643858b0a 0x61406b80cb07b2 0x1dc2086c48f091a))) (q (q (w 0x35c06583150b5e 0xc2c1848734862b 0x1f8c5a185ad0d42 0x18cc344430987b2) (w 0xdec1df87070b1e 0xcd404a838d0db6 0x9c18d851b060e 0x231c18a8b030612)) (q (w 0x40c086852b0a3a 0x21fc43d88110e36 0x23641de8ce510f2 0x1ab42df88d51106) (w 0x36d464184730d7e 0x2b9446e88cd0b0a 0x233c3f588df0ace 0x19ac00f88d31426)))) (q (q (q (w 0x43630d820911d2 0x2c41b68657051d 0xc2e1bd81570e0e 0xc5628d852b118e) (w 0x123c24680d707b1 0x90c11f885b062a 0x2545a187e314be 0x1b1436986cf0da2)) (q (w 0x34ec472866b021a 0x234c5098c83119e 0x213c4338bcf11ce 0x1ecc3ea87ff103e) (w 0x23746da8473070a 0x235446c8ae50d76 0x16fc00f88cd0b0a 0x1fac46f85670d5a))) (q (q (w 0x186c10d820911d2 0x216c243801481af 0x17641ee83e30c9e 0xe1646d86a90bb6) (w 0x173c17f80ab0815 0xe645a043dd8cae 0x11942318a6d1ac2 0xc542468d630ffe)) (q (w 0x177c1e883e310b6 0xb0c11f838507ba 0x19ac52f825f04ca 0x220c46c88e507e6) (w 0x159c35688d5110a 0xc5646988df08e6 0xc5412283f50665 0x1b4c36888e7012a))))) (q (q (q (q (w 0x1afc5b386c50d8e 0x2b946da88dd0c36 0x239218ac5850fd6 0x297c199866b07ea) (w 0x43447343858d5a 0x28e44128793179e 0x21f43ef87bb1442 0x3394440887910fe)) (q (w 0xe1412288e50cd6 0x36d435f8b670ace 0x1fac46f84730b0a 0x35c57288dd062a) (w 0xd04467820911d2 0x21e467240d78c36 0x19ac690410d8ee2 0x85446743158c06))) (q (q (w 0x1baa1a0c01f042b 0x36d441f438594f2 0x23742c28d3311be 0x1ab452f448795ca) (w 0x46416280908a3b 0x17f426283370666 0x11cc28e86650e52 0x34ec46f8db50ace)) (q (w 0x186c69986bb0d7e 0x23742c288db110a 0x121c472824515ca 0x23a406b834111c6) (w 0x238206bc01f0412 0x35e30d80d71622 0x8264ae834b1349 0xccc51982311b75)))) (q (q (q (w 0xcac343838d109e 0x1aac335863f0c06 0x121e335852c8683 0x2c4c4ad834b1345) (w 0x36ba296c0d7003e 0x269a2c7c0d7003e 0x255a2e7c95f0696 0x2f40cd473d9bc2)) (q (w 0x1dce4098da48337 0x1f6e1ca81bd077d 0x1364402c1791879 0x377408c8b8090cb) (w 0x24402b840110aa 0x36941378243047e 0x26a44098d3b04d2 0x378c6e38ae50696))) (q (q (w 0x34cc6ec861b0d7e 0x22043ef87da8803 0x3764200894d188e 0x23ba200c8651a66) (w 0x165428d852b0616 0x8fc10d88251096 0x297c4ae887f0486 0x173c335883f19ca)) (q (w 0x25840de86db1a76 0x1ab426c861b129a 0x34cc6ec84730ace 0x21541d48db28437) (w 0x90c11f809100ae 0x204c1348da504de 0x378c6e3821b0696 0x100404a88050c36)))))) (q (q (q (q (q (w 0x219439e405789b2 0x169c184421b95ca 0x1dc45ab849118c6 0x339443c887b1442) (w 0x1ab406884d90cd6 0x199428e426988e6 0x9a44d382450e52 0x1afc6ec856708e6)) (q (w 0x1cf426c861b1a66 0x266c44f899715ca 0x31343d943098696 0x7fc321831b062a) (w 0xc2e18385670d5a 0x16942d38c4b134d 0xcda200c6ad1492 0x4644d38491848a))) (q (q (w 0x2d5c1ea830904d2 0xbec04884010ffe 0x186c185893105f2 0x265c06884d91b8e) (w 0xd2c450899b113e 0x34cc6ec84730ace 0xc1c572873d00ae 0x16c463c851c84d3)) (q (w 0x18cc2eb4309848a 0x16942f183d10d0e 0x28843b8879316ae 0x31c4672887910fa) (w 0x269418485cf0cd6 0x136430d830704d2 0x11cc2b386ad0696 0x2b9439e8d331bb2)))) (q (q (q (w 0x176c1ee85de84d3 0x9945108b5707a2 0x297c43c824304be 0x173c1f9866b19ca) (w 0xd2c45084d90612 0x376423985670d5a 0x17f4262809084bf 0xccc33283a9074e)) (q (w 0x20fc4d382450a3a 0x9a404a825f0412 0x1afc6ec856708e6 0x228410d89a91a66) (w 0x13646e3861b0696 0x3534572873d00ae 0xef400f80d70a5a 0x8b414d817a8413))) (q (q (w 0x9ac567819b016e 0x241fd8333066e 0x19943948cb30bfa 0x12cc30d82450a3a) (w 0x5ec41f85ce82f7 0x166428d852b11de 0xef402b8dc70b7e 0x1ab44a681bd112a)) (q (w 0x186c35f84730ace 0x14b4572873d09b2 0x82400f8d4d01ae 0x2534587833480af) (w 0x1f7c408871b0206 0x19ac672888110fe 0x15c4ae83090b9e 0x186c356856708e6))))) (q (q (q (q (w 0xef4572873d09b2 0x7c104894d037a 0x7c61e80d70a5a 0x135c0bc405781ae) (w 0x7c02b8dae82f3 0x30bc47a405781ae 0xdac406837b1442 0xcd4081819b0e36)) (q (w 0x2d5a0bdc5851b6e 0x102c43c83d11442 0x36dc2e783f31682 0x37641a588a10b0a) (w 0x16dc1fa84c48413 0x1dcc0558209048a 0xea41d3809100ba 0x1afc2b3817b071a))) (q (q (w 0x26a44508dd90d76 0x1a3c00f861b1b8e 0x34cc1a586990d8a 0x15c36386d3012a) (w 0x13d456d417b81ae 0x2b944cf817b1346 0x35c30d834b0b1e 0x2f0a0bdc0570d8e)) (q (w 0x242104c2ff058a 0x90c11f828f12d6 0x19ac4ae8a5f0162 0x82469d85cf107e) (w 0x159c4aa889510d6 0x256c699895909ae 0x1aec5728957154a 0x2862104c37b0c36)))) (q (q (q (w 0x195c0588c49051e 0x2c242e7883f12ba 0x34cc4ac84d71a76 0x2b944ab8aa512b6) (w 0xdec383861b0d76 0x1ca40198a3c8163 0x5fc0be80b901fe 0x2c405580a7013e)) (q (w 0x74c104808900ba 0x14ac477837b0e0e 0x25340de85990a36 0x1c2c57286bf12ae) (w 0x25434c86c50d1e 0x135c2b388950da6 0x2a944ad8d3312b2 0x186c02b86c712c2))) (q (q (w 0x36bc06b817b003e 0x2cd202bc0d7003e 0xe341d580950d9a 0x199c1ab862080bb) (w 0x16bc49a86a10c6e 0x2542e783bf0d62 0x27e35186e11752 0xf642d5827f0c41)) (q (w 0x1d0c31b87e50e76 0x2541df83911136 0x18b41b740b18ad2 0x914121819b0cea) (w 0x2c40bdc333066a 0xef404f872b0cca 0x35c0de84b3003e 0x163c2af86bb0ac2))))))) (q (q (q (q (q (q (w 0x8dc6dd409f8c36 0x1f8c39d83ef07b2 0x1fcc5fb86650fce 0x12ec39587e11686) (w 0x27c34786c50d92 0x157c2b4856108c6 0x2a4409480c5019e 0x331c2468d470376)) (q (w 0x28cc3ef8803104a 0x21cc4368871045e 0x17423984d910ce 0x163c29480d7037a) (w 0x5ec04a409f877a 0x2c636286cd0e56 0x1a3c058855f0255 0x6f402e809f0dde))) (q (q (w 0x253c1de84b3129a 0x15c4b189531126 0x2b944ab84d90a52 0x36c400f80d70b1e) (w 0x258c685895b003e 0x15c00f861b12c2 0x2540688dc880bb 0x2c204fc3ab0e7a)) (q (w 0x1ac409584fd0abe 0x27c19982450b9e 0x1cf44d48dd901a2 0xd2c2c78ae5003e) (w 0x139426880d700ba 0x35c02b801f14c6 0x268a04fc61b0d7e 0xd2c04f8a631a16)))) (q (q (q (w 0x35c00f861b00ba 0x1cb4531405d80ae 0x35c02b805d0d76 0xcd200fc61b003e) (w 0x84c1374057816e 0x1aa2028c2fb00a2 0x339c6ef405d8e3a 0x7c4191409f8c7e)) (q (w 0x90c1d883328163 0x35e070832281a3 0x6f45488aed1041 0x10c02283368253) (w 0x146c6b685c0808b 0x4ae25684ab07a2 0x5ee51c851b0de5 0xf320e9c58b0dd9))) (q (q (w 0xc8c104c207042e 0x20dc342421b8902 0x7fc50b889c845b 0x122435442378c86) (w 0x1c0c1c0855484bf 0x108421586230e02 0x1c9c39182d30cea 0xd144cf42658daa)) (q (w 0xdcc0e9426992e2 0x1b841d5872483a7 0x8566d7821484df 0x68619b81a10665) (w 0x133a14dcd930d7d 0x23d217fc4850236 0x3082184c8f1068a 0x7c46ef430b9616))))) (q (q (q (q (w 0x7fc321889c86af 0xf76092801e877b 0x31d21facc1b123d 0xd3c4a64401824a) (w 0x13161ee8401121a 0x2caa28ec0451511 0x14b632183bd1592 0x162e2b3856319f1)) (q (w 0x34ba2c7c21317dd 0x101e20385f707a2 0x279c00b80151039 0x14e42a180168b33) (w 0x173e105881c8b6f 0xc8a144c28906d9 0x188607685e3842e 0x1fb43fb83ed1945))) (q (q (w 0x1ca60f4824e8caf 0x11d423b87450cad 0x1cf603689ae8caf 0x16664f3800d0b31) (w 0x21821f9c04707e5 0x1b8c64c4773808e 0x1f6e4c38b308f67 0x3242339c6dd0ce5)) (q (w 0x1abc197480581d2 0x163e17d858e865f 0x3642406c72f16f9 0x11456648138c1e) (w 0x2186129802e906f 0xf5a432c01316e1 0x181c59f43d78782 0x13f626984fc90ef)))) (q (q (q (w 0x22222c5c4550b15 0x115460548899596 0x22b63568a5c912b 0x29da458c45517a9) (w 0x115444d494f8d56 0x26be2288bf69137 0x4a227fc45709fd 0x115465b412989b2)) (q (w 0x285e6458a8e9427 0x1f3a23cc4790979 0xf0449a44bd98f6 0xbf404483028f9f) (w 0x197c210866285fb 0x1fa433583ee8607 0x16542c9809b0e86 0x1c6c0c684570076))) (q (q (w 0x21c44128b1d0582 0x11cc3568567096a 0x29b467284d3045e 0x14a436386ef10ce) (w 0xa6e309829a896b 0x162a32fc01110c9 0x864619458b8786 0x21961e18a128cc7)) (q (w 0x2eba41fc4d3107d 0x217249ac5b9040a 0x2172509c20b043a 0x3a445a4a1983c6) (w 0x10a421386e69477 0xb2c1da46e7990e 0xb2e0d0833303de 0x28f6505839712ed)))))) (q (q (q (q (q (w 0xdaa242c4851791 0xdb2520c6e502b2 0x7e45744a5b8dc6 0x14a424a4a5d8c92) (w 0x152c37b870494bf 0x298e3358c348a97 0x2c82062c0c5180d 0x5661bb81590dca)) (q (w 0x29de4be872f12e9 0x29e64d5872f1345 0x2a26461872f1165 0x1c12547c68f0dd9) (w 0x1b5454cc703088e 0x153c2544aa58e5a 0x18fc2e44ab387b6 0x248c3018924957b))) (q (q (w 0x18243038a06959b 0xb141db4acd959a 0x16ec37186a895b7 0x2ace0ac8ab3002e) (w 0x291a57ac659002d 0x270c0484a478416 0x25ac28e83a703c6 0xa1c1bb80110026)) (q (w 0x196c32980169387 0x1b6c2a887070cb7 0x18c257bc15906ee 0xedc6c282d30546) (w 0x296c371819d10d6 0x1b400b8b230b76 0x440ac837700e6 0x194457a42a3850e)))) (q (q (q (w 0x11f426e8ab2876f 0x2c0e178892095eb 0x1fd610686590fe9 0x2c2651b89510e65) (w 0x35ca585c2f11219 0xedc1554b0f89da 0x12740bf4b11841a 0xfcc2048b218942)) (q (w 0x28c0558ae30c22 0x18441f94b318122 0x2cc2208c4110812 0x2cc62778acf058a) (w 0x248c494832b1249 0x151c6d18214966b 0x8523d5c7ab10d6 0x270a091c123162e))) (q (q (w 0x1eac39e81231612 0xaa45238af70822 0x2bd41b6819d1662 0xda41518b210022) (w 0x13bc55982870d4a 0x2943d5412386ee 0x2e642a385a28e7b 0x2c84091873d0b06)) (q (w 0x6741518b310552 0xa1c1bb836906da 0x2bdc57a8ab30d4a 0x13bc0088159148e) (w 0xeac02d82148e7b 0x44523873d1646 0x13bc55986a506d2 0x48e091828706ee))))) (q (q (q (q (w 0x1ccc0e489c30429 0xdb40ce8b310246 0x1a941b482a315ea 0xa1c1bb84ef1566) (w 0x1cf60088a4715ee 0x2c8c1d581c70429 0x440918a470e7a 0x13bc55986a506d2)) (q (w 0x13bc35e8377050e 0x24a463489248247 0x269239ec923124e 0x21e41788ac71bbe) (w 0x1eae3638c1718a6 0x1eac4d5834912c5 0x2ec417d8b1a8f57 0x19ac14f486b8022))) (q (q (w 0x90612089349387 0xddc03982a31365 0xd244d542a382b2 0x2ace5a18c94926b) (w 0x1aa424484e516dd 0x1c0c38f867915eb 0x154c1f480170c62 0x2c0ac8b110026)) (q (w 0x2ac05181e70246 0x8141b482c50602 0xa8c15486db0556 0x1b6c3838377050e) (w 0xb1c33b4af786ee 0x1b8c3708676858f 0x31ac1f58be48cef 0x2c265198a6d14ca)))) (q (q (q (w 0x2c5e49383491351 0x82c1028af712c2 0xddc14382a30556 0xd2418f896095ef) (w 0x5f258dc9a906ee 0x2b3c3d9817d888e 0x21ac0aa836706da 0x196c14e8b1b124e)) (q (w 0x56414382a315ee 0x168a3d9c3770022 0x1ccc5b54b1b89f2 0x18245318aea9643) (w 0x25845d88b169647 0xa8c3d982a50416 0x2bdc32d828706ee 0xd0c4a447b382b2))) (q (q (w 0x82c57bcd9b129a 0x26cc3398ada962f 0xddc1548159002e 0x32ca56dc2870546) (w 0x2b1c5db4b318c22 0x1a1c363885114ea 0x18c41c68665126a 0x182431f86e317b2)) (q (w 0xb1c598493592a2 0x79c15482d7126a 0xb1e143895103e2 0x29d449ac6ad12b1) (w 0x17e42fd866507e2 0x1b1c199838d0c22 0x18fc30482c712c6 0xaa416b8b1712a2)))))))) (q (q (q (q (q (q (q (w 0xa8c10581e70f66 0x372a163c377050e 0x19dc5d24b178c22 0x48c009848905a6) (w 0x1b846e5467782b2 0x17ec1f8867717d2 0xddc37486110bf2 0x9722fdc7b303ce)) (q (w 0xcca15ac2bf056a 0x1ba458b42bf8492 0xddc14389510f66 0xa940f185fa8cef) (w 0xaac0f182c68bf7 0xb1e151828706ee 0x2874512886d1695 0x9046ce47b78f6e))) (q (q (w 0x2ff44ae4a1d8cee 0x56414382a31622 0x2522512ca1d06ee 0x17ec14e8343063e) (w 0xa1c1518a1d0cee 0xb0c180429d86ee 0x2af2180c2a503de 0x17ee30481fd07aa)) (q (w 0x2bda58bc34912bd 0x2cfe3d58b3192a2 0xe340f8820b162e 0x2b343d986331366) (w 0x5544358b11053a 0xa1c0ac801714b6 0x2c5a5a6c3770546 0x7ec4af4b178f56)))) (q (q (q (w 0xcac4b14b57940e 0x2d5e5ab834912ba 0x9444a8831f162e 0x2b345a681ef1b0a) (w 0x16ec58882f1053a 0x55443589b3071a 0xddc151828714b6 0x1ecc0ac80170c66)) (q (w 0x9444a88b34969b 0xa940f78d8505ae 0x36720f7c38d050e 0x82c486873d12a2) (w 0x1ba414381ef03e2 0x2ac0098af483df 0x82c15283010146 0x2d340f78a1d121a))) (q (q (w 0x2c4409183e90f66 0x21ac4d986e30b76 0xa8c1438a5b02aa 0x2c0ac801706ee) (w 0x287459f89a684a3 0xa1c1518b11129a 0x5644d9838d0f66 0x2bd6128863306ee)) (q (w 0x2cfe4d281fb1299 0xa8c58886091349 0x2d361bb8159050e 0x2d345888b3f15e9) (w 0xa8c143815904a2 0xddc18f4af586ee 0x244c57a8b4d8416 0x296c0aa886b04a2))))) (q (q (q (q (w 0xa8c1438159002e 0x2874486425186ee 0x26cc3d98b1103de 0xaac105886b0b76) (w 0x296c0aa82a304a2 0xa1c1bb8159002e 0x55433b8ada95eb 0xddc0ac801714b6)) (q (w 0x19e233bc251050e 0xb1457a86771662 0xaac15486310416 0x26cc2dd86e304a2) (w 0x56414382a3002e 0x18fc591425186ee 0x19de33589aa858b 0x26ce1bb8bfd15ed))) (q (q (w 0x1cf252dc2d71669 0xe5c52d82a503e2 0x21ac489890f1252 0x2fa41b386e102aa) (w 0x56414382a31622 0x26cc3d986e906ee 0xa940f381ee95b7 0x243257ac2871762)) (q (w 0x7bc0f38d9d063e 0x2c443d989b306ee 0xddc1518159050e 0x5540be41ef95b6) (w 0x7bc102886b0556 0x26cc56d8af5159e 0x56414382a31622 0x9443d983770022)))) (q (q (q (w 0x2c5c3d589a682fb 0x7be56686e90e7a 0xb5c52d8b57167d 0x1eae1bb81f1054a) (w 0x26ce31f834912b9 0x26944d3832b1355 0x18cc15482d71366 0xddc3d5873d03de)) (q (w 0x5645888bfd0dd2 0x25ac43589510f66 0xddc151828702fa 0xe3465282a483df) (w 0xa1c151817d03de 0xb144a642a586ee 0xaa64d289a71356 0x18fc162ca631139))) (q (q (w 0xd244ae895f12c6 0x2b34374873d0552 0x4d420842a985ae 0x5fc07f8335022e) (w 0x111c22080a3014e 0x7c41558301087a 0xe345f486a30026 0x944152812303de)) (q (w 0x2c440be896b10d6 0xddc00581590546 0x2c4443582a9050e 0xa8c4b582a502b2) (w 0xddc143817d12a2 0x28e1bb8bfd0f66 0xa744a640a7944a 0x287405382c7169a)))))) (q (q (q (q (q (w 0x2ff448640a78146 0x28c1208a1d014e 0x1ccc6a540a386ee 0xef43018c34814f) (w 0x1cb46a640ff8c86 0x5661188b508247 0x5f619b80b70ff5 0x7be22d845f0ab9)) (q (w 0x279a120c05f1595 0x1b3436387db1516 0x109422e841b08be 0xbbc1df42518846) (w 0x2f142dc824c853b 0x116c047845f0bee 0xc7c67d8320849b 0x82c10e87fa8547))) (q (q (w 0xaa61ba8320854b 0x932155c10f066d 0x184435d424d8c22 0x7be30581ee858f) (w 0x26741a784fb11b5 0x2ccc37542ef8d7a 0x476308811c8603 0xc9a21ec64719e1)) (q (w 0x79c628444181da 0x276c114809f03c6 0x15760f8845b08be 0x360c0bec24f02f9) (w 0xc84018855d03de 0x169430885f68abb 0x23ec26a877e8bef 0x3844e789d311b6)))) (q (q (q (w 0xa9407282ff01ba 0x106c18f82510642 0x116c211842508ba 0x1eae1a1896e8eff) (w 0x26723bfc99d0efe 0x159c33d47b38f56 0x274c6da88fb08e6 0xbfc06e80e1139e)) (q (w 0xc8415280c301ca 0x275c4f387b3063e 0x1dfc4f187310e5a 0x108c212845d0836) (w 0xa964ce82ef08b6 0x1b6c1b68b470e0d 0x7940f18333076a 0xc7c19080310452))) (q (q (w 0x106c330808f011a 0x267412987ab084a 0x236177872d054a 0x360c190822302f9) (w 0x2340f787b3063e 0x1572046c253011e 0x1eac047831f04a2 0x94c152808d13c6)) (q (w 0xca4126408d933a 0x17dc674408f84a6 0x117c047896f04a2 0x7bc4ed860908b6) (w 0x37ac60d89d2811f 0x23ec4eb89e70372 0x278c1c087310e5a 0x108c212841b011e))))) (q (q (q (q (w 0x2344ce82f105de 0x184427d8406811f 0x276c22d845908be 0x2a8c1a788db03de) (w 0x18fc36686ed10da 0xdfc1b889e3130e 0x276c304808f1272 0x23e046899d03de)) (q (w 0x117422f8a8b0f55 0xefc1a8875a82fb 0x1a1c29881b90cda 0x1f7c3c7879311f6) (w 0x21bc232846306fa 0x24e40f881fd10e6 0x33a404f86ed16ea 0x275c0be89870d9a))) (q (q (w 0x18fc4e189e70e5e 0x108c212841b0b4e 0xbc417788a5089e 0x277c303808d133a) (w 0xd3c46d417d811e 0x276c4ce86171572 0x12041e6417d82fa 0xc8c541820f0446)) (q (w 0x30820f7c0f11572 0x6e4126c3951536 0x23ec4eb89e7130e 0xe04398872d06ea) (w 0x23c4ef817d13c6 0x106c4ce82f1011a 0x2361778423084a 0x50a047c3491339)))) (q (q (q (w 0x1844394417d80aa 0x234047895484a3 0x23e34c8c6a811b 0x1bb2152c23517e9) (w 0x41405a42ef8c8e 0xdf46ab40b58e8e 0xbfe2778cf4820b 0x246a1a8c2eb0879)) (q (w 0x1e54101408d811a 0x85c2204005800a 0x101e3cc8bf08407 0xef220dc3811aad) (w 0x13ec1204423958e 0x232120c08d0c36 0x2a02046c241003e 0x1b6c38342418c26))) (q (q (w 0x10f63088ae2884b 0x113e32186091889 0x113a22cc6090b85 0x1444354444f8d22) (w 0x294055826c88b7 0x1ab469989f88157 0x1b845d2445d924a 0x259c35989a688bf)) (q (w 0x70e04681c28a23 0x712048c08d0121 0x2345d141c5811a 0x17de04688368abb) (w 0x2ef23bfc08d160d 0x23400b4795811a 0x1e6604689ba802f 0x3200ac08d0029))))))) (q (q (q (q (q (q (w 0x23461c400d811a 0x16de04685b68f57 0x196a1dbc08d076d 0x234051465b811a) (w 0x1a9c24e85dc811b 0x127628d85968147 0x27e23d9c6b112e5 0x1eca3edc9790d6a)) (q (w 0x1ac44fa47b38d66 0x2494358891e8ff7 0x268435889a6906f 0x1ece3d987da90d7) (w 0x10423edc54d17fd 0x1cb44f848a587a2 0x1cbc50148db93e6 0x2dfc50848fb8e5a))) (q (q (w 0x1ac44fe48fb91f6 0x10061ee84009237 0x24a248dc91b141d 0x341c12749398c36) (w 0x255600f8c7492a3 0x14724b5c3e10961 0x16d4354496f8492 0x5400b83c8930f)) (q (w 0xf944d9c42d133b 0x3411243e587ce 0xcee1d5833a844b 0x17e21f3c6dd1359) (w 0x237a2fcc5ff0ee6 0x17fe47486ad1836 0x1aac47249ad8802 0x1ab44fc49bb91d2)))) (q (q (q (w 0x2d4248dc91b0d56 0x30624e1cb930be2 0x26b64d689cf89f6 0x24944e9c349134d) (w 0x26ac1a4892893af 0x26b44eb86ab13b7 0x2c02d8d0c935b 0x1ab446f49d78026)) (q (w 0x270c60749df91d2 0x278e1a489249387 0x279e5a885f116f5 0x361a0b2c16506c5) (w 0x246c4ef8a0389f6 0x10046c389ba93bf 0x287620089df09ca 0x277c50e84e91581))) (q (q (w 0x13a46c349df8802 0x26b64ef89ac943b 0x112435786ad12e5 0x11be044846e8893) (w 0x2e8435586af12f1 0x289655c8c7493bf 0x1caa52dccef0dd9 0x71c0a14a638afe)) (q (w 0x2a0e02d80909503 0x289202dc05b1501 0x1ac44724a258c22 0x13ec68a4a8191be) (w 0x20dc1a4886a9597 0x13a46ba8a36906f 0x2240e84acf822e 0x1e544eb824e95b7))))) (q (q (q (q (w 0x2d4402283350762 0xc4c567811709d2 0x26b4512883718ea 0x26b6501801e906f) (w 0x26b42008ac31501 0x1143ca877e935b 0x20dc69989ac93af 0x26b636f83e4906f)) (q (w 0x1a442e08ad30925 0x1cec13e4a258d26 0xd840a4814d028e 0x9f6347869506c6) (w 0x3672567c6d51a4d 0xde43814ad3906e 0x2c1e29f83e495eb 0x2c4646786b511bd))) (q (q (w 0x2c4258bc1c70121 0x306c30984011572 0x1eca200c83715a6 0x20dc56984011a66) (w 0x1ece31f8ce68803 0x20de50286ad13e9 0x2b4e50886af12f5 0x1caa588c6e11a05)) (q (w 0x2bf2591c6df0af6 0x1b7c00b4b318226 0x24d44b14b338dba 0x1ab442249358802) (w 0xd3c48f4b35903a 0x3e46434b3f9342 0x3cc59a4b4d81ca 0x24d41c08bfb0642)))) (q (q (q (w 0x242435688fe96af 0x25be009896e96cf 0x2dbe4f986ad13d1 0x207258fc0f7163d) (w 0x5da5b8c20b043a 0x39c422415782ae 0x24c048417781b6 0x6b60d6859496f7)) (q (w 0x1d0a5bec5671abd 0x212a5bfc1ab036a 0x3545e34b8181ce 0x3b46434b978a56) (w 0xdd436d832101ba 0x36525d1c0451743 0x1045414ba58372 0x2ea616487289507))) (q (q (w 0x27a25d7c3690666 0x1b6c57a4bb189e6 0xcdc0f18ba295eb 0xdd4190831f026a) (w 0x2ef669a85c4976f 0x1a5e34b870d0bcd 0x4e2386c1c1162d 0x24258bc059038e)) (q (w 0x39c58b81390382 0x3b4191405380a6 0x81c10b88628273 0x81c10b88548383) (w 0x81c10b80189787 0x90e1218266978b 0x2b6e0cb8adb0769 0xfe42c081990275)))))) (q (q (q (q (q (w 0x132425584ad0a12 0x3209dca7b08fa 0x45c09d41998dca 0xe0c4df87068277) (w 0x2842fb43f98aa2 0x45c050c13f027a 0x26fe1ba831e8b03 0xea40488a831a1a)) (q (w 0x4c005824703c6 0x1146158337066a 0x181466e4a7b822e 0x7ac5344bc98b4e) (w 0x11f419b8045190e 0xcd25e7c6db022e 0x2f4e08b847d1aca 0x25625eac3711289))) (q (q (w 0xf2a5edc94b188e 0x2f9608b87ab1b42 0x1aa41b685150911 0x16e40f28be517d7) (w 0x1b6c18f80130016 0xf2a5f2cba306ea 0x1eac6d080dd01da 0x1f6a5f7c1170b02)) (q (w 0x11464347db8a7a 0x302e08b87aa97ef 0x2ebc1d3805b0121 0x25021bdc37b165e) (w 0x20fc4814b2f8c2e 0x30d63c88a649867 0x31cc30b887d12ba 0x29ec605809507d6)))) (q (q (q (w 0x257261bc95f0d7e 0x30dc4ac8617107e 0x1afc1a4895f12ae 0x30de27d86bf0c22) (w 0x185c43e8c351245 0x302c04a83eb18e6 0x30d649286bf14f6 0x247c30b883f1245)) (q (w 0x247435f8925186a 0x13ec35f8c370c22 0x30de1788340986b 0x30d627d8c351731) (w 0x354c06f8bcf17a5 0x4ee08b847d0276 0xdea1fcc0eb07f1 0xdee02286db01d6))) (q (q (w 0x29b46dd8b651681 0x24aa5e7c66b1466 0xe343218baf06f2 0x1f5442783bf0d0e) (w 0xdec47781b9179e 0x2c2c4ac86010db6 0x257c30b895d0cd6 0x29bc4774bd39572)) (q (w 0x18cc321892b07f2 0xe54440894f0fbe 0x2f4c04a8bdb0da6 0x2c2c2b3861712ba) (w 0x2ae41a4895f12b2 0x2ae427d813b0c22 0x127421243f9986a 0x2292212c6330d02))))) (q (q (q (q (w 0x109459585c108c2 0xe341d483bf1506 0x242c1bc878d175e 0x20ac42781b9077a) (w 0x2f3c47587d5103e 0x159c30086db06f6 0x185c49185a7123e 0x249455c84fb0276)) (q (w 0xa041008c6486f7 0x8ec3cb87a30e72 0x11ec6dd82b703b6 0x1dc43c88361077a) (w 0x21e443e87cd158e 0xe541838c271102 0x169c1bd80950da6 0x249430b866b1246))) (q (q (w 0x245455c86010652 0x4ec48f890d1116 0x184461a83f909f6 0x30d451b87331572) (w 0x20fc30b89a483b7 0x1afc4d38a7b1342 0x13ec35f8611133e 0x2ed463542b783b6)) (q (w 0x20ec3b8887b08e2 0x302c1f58a651072 0x4321bdc5a7022e 0x169c1bd89a108e6) (w 0x269c3358617134a 0xc1c30884fb0d7e 0x267c15b897f0da6 0x13ec35f81db129a)))) (q (q (q (w 0x18c45a38cf2821b 0x15345ff88a906da 0x1c1c33c83a90a7a 0xf441bc878d175e) (w 0xef42e286331262 0x1b6c5e7882b113a 0x269c2d3891303f6 0x12b4061831a856f)) (q (w 0x1dc42e2847107a2 0x220443c87bb158e 0x25fc369830718d6 0x26940fd85a7056e) (w 0x253448989a70c2e 0x26842b386bf0c02 0x76c27d810d0276 0x2c8427d86bf0c22))) (q (q (w 0x4ee3998a36821b 0xc7c0f381e517d5 0xdd436d8a7b0026 0x2a6a0edcbe51746) (w 0x31cc15bc2f10372 0xdee1ca89f911fe 0xfe61fe8adb0281 0x1afc08b8c0b066a)) (q (w 0xdee1bd891e884b 0x127647e8c331209 0x247233cc4d314e1 0x6e41df867905e2) (w 0x21fc3ef8825093a 0xdec2b38b1d1102 0xe543088617084a 0x1afc0ed80950da6))))))))) (q (q (q (q (q (q (q (q (w 0xdee27d810d0836 0x2b6c24ec4030285 0x12041e681e30666 0xc8c25884ab006a) (w 0x1afc0788d190552 0x268239cc41b008a 0x269c3c6c9a5107e 0x267c3088617084a)) (q (w 0x106c39c81db06f6 0x1ccc27d810d0d7e 0x256a086c4fb0d7a 0x24841bdc9a30692) (w 0x8cc3b14425821a 0x119c4ff87f91b76 0x6d40d584350c2e 0x1e443c983bf0d16))) (q (q (w 0x314c440887d0fbe 0x2754500866b18e6 0x1b4c17886011166 0x76c4c68611072a) (w 0x109420d87391202 0x268c49084fb0d7e 0x2bea086cb21021a 0x1096122860f1026)) (q (w 0x432047c08f0971 0x4fa086c4fb1582 0x12b221ac0dd021e 0x10c10382090792) (w 0x3c409f83230c42 0x183e2fb813c8413 0x82602f84350411 0x1afa3b1c4610821)))) (q (q (q (w 0x276c4b147978c02 0x106c5cc47f9821a 0x207e27d87f91027 0x282c1e885a71779) (w 0x27f423986170822 0x50c2c081f10152 0x283c3cb8323027e 0x14ac27d86bd0d7e)) (q (w 0x20fe0868a051212 0x50456d81db1731 0x123a452c117066a 0x251c2d386430896) (w 0x2e6430b8aff1416 0x20fc06180ed103a 0x1afc4948a0f0f2e 0x11cc484852b086a))) (q (q (w 0x1fe440f88a513fa 0x4344f984fb140a 0x207c45289fd09a6 0x43450289f30ff2) (w 0x10d627d8c1909f6 0xccc41a838d1711 0x8a432181e3188a 0xc8c190837f128e)) (q (w 0x112e49482f11416 0x4cc24788010669 0xbc42d3844b0186 0x1545cc86171416) (w 0x302c4fe84d308e6 0x24240dc852b07fa 0x1e5c3fc86bf1026 0x28144d589f3141e))))) (q (q (q (q (w 0x10d4086892909f6 0x1afa21ac4fb1832 0x43421a82531272 0x1ce45cc443589f6) (w 0x112e21a84fb0ff2 0x94c3cbc9391571 0x2592086c10d0896 0x215a225c397072a)) (q (w 0x83c40b47f98446 0xf542e248018446 0x20fe1e988b0903f 0x36639f877501b1) (w 0x1fe239fc21d102d 0x30c1544775841e 0x19ee369867b012a 0x37407681e510a9))) (q (q (w 0xdd4154831f06d2 0x82c42a47f98db6 0x207e0fe881e914b 0x103621f80350819) (w 0x24e606e80ed102d 0x13ec086881315ed 0x256e60d89789027 0xd0c086881311e1)) (q (w 0x181c34b8c169027 0x21ec3df8791046a 0x3b415746978f7a 0x19ac54d8718855f) (w 0x25e23dec1b905e2 0x215a3dec7bd1832 0xc7c06e80ed03ca 0x1b6c1ba82a906d2)))) (q (q (q (w 0x1ef41c6844b0f7f 0x13ec5cc8d9d1292 0x6740ad47bd821a 0xda41b68483033b) (w 0xc7c0f381e50d52 0x259636d83751742 0x1f545368c2112b5 0x259404a844b077e)) (q (w 0x5846ce894905e2 0x12145cc88990372 0x1ef42af856712e6 0xd0c40984fb021a) (w 0xde02a80368f7b 0x13fa065c0cb180d 0x204e38c87170da2 0x20442468bbf16f9))) (q (q (w 0x204c43c887f1442 0x11cc641859308c2 0x204e0868d9c8b27 0x23ac409841b1219) (w 0x256e27d8b990f7a 0x6e468d86990cf5 0x259404a467b8a56 0x15740a380430222)) (q (w 0xcb43a381810326 0xfb43f6823908ca 0x165c5328dbb07d6 0x21fc43e88250f22) (w 0x248c33585a70e32 0x306c3f58601124a 0x19ec42f84d30d7e 0x5841cb888b1232)))))) (q (q (q (q (q (w 0x10e48e852b0372 0x25940768011102d 0xfac26341118552 0x1dc43c8847114ca) (w 0x30842d3887910fa 0x18443f589251246 0x44404a830d0da6 0x159c48f84850d7e)) (q (w 0x5841cb80430abe 0x256c6ce890d1732 0x13ec08687bd121e 0x25346468d568087) (w 0x44602188f51026 0x6064b280131741 0x1fac4d382a51349 0x1c5c43e87910c22))) (q (q (w 0x1afc0c0897f0da6 0x185c2c941939142 0xa9408581b7134a 0x20943c8871b0b2a) (w 0x2d0443f887d1022 0x14ac44f8997134e 0x64c4d08c1909a6 0x42e0b0810d12ce)) (q (w 0x1e4426683eb0bd9 0x3084197887d0206 0x157c11a866b0d2e 0x604300897f185a) (w 0x42c2b389a10d7e 0x4440b08813129a 0x244c086896709f6 0x2c84021899f1142)))) (q (q (q (w 0x1fe457b89128217 0x4344b3839d12fe 0x10e021810b071a 0x2e62085c0ed1149) (w 0x2cb2021c4fb0086 0x26044bc41118c2e 0x35f437f83208327 0x2bdc0dbc0f10d7a)) (q (w 0x8e602184fb021a 0x6761b4819d06d9 0x27e2196c0f10551 0xadc478432f939e) (w 0x254225841b188e 0xd0c57b8973065a 0xade021810d0472 0xdfc1938a570e7d))) (q (q (w 0xefc175890b15fe 0x1f7c20d88eb0372 0x247c04a8c471102 0x243407881b7065a) (w 0xadc48783971b3a 0x2e6402184fb021a 0x4ec02142b789f6 0x120440083228277)) (q (w 0xadc11c8912890b 0x2cb437d84b08473 0x1a9c55083df0c2e 0xf4456385c8898f) (w 0x24c425888790c86 0x34740f8839d184e 0x25fc30089a506fe 0x2ae426383210646))))) (q (q (q (q (w 0x204c4a680f1065a 0x10c086896709f6 0x131e15b82391342 0x26945a08a6b0549) (w 0x3c425689a707be 0x259c196897f073a 0x204c4a689cf021a 0x13ec11c89a1098e)) (q (w 0x4ec02182b71226 0x4341a189748087 0x10e02189a31242 0x4ee103821710ad) (w 0x188411cc0dd10ad 0xa961ba8ac50552 0xade27d8ac10085 0x2abc43181c10881))) (q (q (w 0x15ac0d641c1958a 0xcb63218c52835b 0x2b141018aaf1089 0x13a45cc444192b2) (w 0x80c5578018898f 0x3741914203958a 0x157629a8900899b 0xfbe25d87e707dd)) (q (w 0x164e06e80ed1039 0x25f44d583430f2d 0x3282086c10d056e 0x185c2ef85d907c6) (w 0xf8e0748dce856f 0xdf41f18aaf16e1 0x176656088c88b2f 0x13fa2efc10d12a9)))) (q (q (q (w 0x118c2cd46978ad6 0x1a5c38b45278a4e 0xaf42f346978e2a 0x1bfc60a88de857b) (w 0x78c018885a8df7 0xdd4154831f016e 0x233c04a83350666 0x1cfe1c68397072a)) (q (w 0x37ac3b8c4e511bd 0x21840dc82e31a32 0xdfc0e788c71196 0x238437483210702) (w 0x7c46447978552 0x30723cbc7970f7b 0x325c3218609058a 0x82c471851d1196))) (q (q (w 0x20140708d8303c6 0x1bd443047f9863e 0x17c453486a90d76 0xb3c267824f0bea) (w 0x159c19a833711be 0x4c05b80bb0abe 0x73c46380fd0cf6 0x1ba418f80310ff2)) (q (w 0x94c3cb873f11c2 0x177c4668343119e 0x1dc435e44cf821a 0x218433d86ff0ace) (w 0xe041ba81cf118e 0x1cfc47086e9099e 0x133e08685df119a 0x3f405b8c2916f1))))))) (q (q (q (q (q (q (w 0x2bfc57c87f90062 0xb1432188cb06fe 0x306c47188e505e2 0x36d435f86010fd6) (w 0xd0c46784cf09a2 0x177c466879704a6 0x133e08687bd021a 0x171c4de45f1898a)) (q (w 0x2cea2e3c3c70782 0x2e322fac7050db6 0x6b468d88211442 0xc466a41ad8ad6) (w 0xc84562831f1796 0x38407988168ee3 0x23ac485808d0f2f 0x20460798c868ff3))) (q (q (w 0x11401881e5190d 0x204e19080b9063e 0x23ac57f87970641 0x24923b8c7711216) (w 0x1afc60d8601058a 0x147453486430982 0x78c0f38923066e 0x23ac07088171002)) (q (w 0x7c17582a90062 0xf7448744c1863e 0x2cfc60d89248f2f 0x38428e485f869e) (w 0x334c4c182450536 0x1c54332885f158a 0x1f545368c2718e6 0xc840de82eb077e)))) (q (q (q (w 0x1b4c1a2834f0f2e 0x1dc42608095072a 0xa6e1a2834f0f2e 0x7c1278c1b167d) (w 0xec09744c18026 0x18c1e086970ea6 0x5ac24a852700ca 0x28843be8825073e)) (q (w 0x1f643ee8a6d0f12 0xbac1df87d50fae 0x13640de852b035a 0x159c260403b8da6) (w 0xcdc1c682cf0cf6 0x58407e80b7066a 0xc8418f80310536 0x4341a2834f0f2e))) (q (q (w 0x6b626784d90be2 0x260c48282eb10e9 0x32241a7830911d6 0xe543698381037a) (w 0x242a14dc375012a 0xee01d8309803e 0x346c22a8563069e 0xe5414d80cd0a56)) (q (w 0xdfc1ba80950da6 0x43426c81bd035a 0x24820d6c5f1099e 0xe041ae84c1869e) (w 0x6b42f884cf1202 0x37d4409836886bb 0x1a5e04a86db06ea 0xe341cb839512ea))))) (q (q (q (q (w 0x190c13882948ee3 0x86405c89ff06da 0x1b6c154831f178a 0x1ea4610809506ea) (w 0xefc3ea87d714da 0x260c49f8a0105d6 0x379c1a789211796 0xd740b081b10ee2)) (q (w 0x6b626785f1035a 0xd3c1aec01f1219 0x78c40244cf919a 0x17c61b98321063e) (w 0xe3451e8057104d 0x1dc62728b9880af 0x82c19a811b102d 0xc8448f890f0062))) (q (q (w 0x1df61b88cfd063e 0x5e400f8771123d 0x6b40868179869e 0xc7a3d4c70b0916) (w 0x237a3ecc371043e 0x1ea43eec4b50ee2 0x1c2c24581ad021a 0x201600f89268f53)) (q (w 0x2862409c8e7069e 0x82c373485f8062 0xc7c1908bfb0062 0x434409487586fa) (w 0x1c2c24581ad0f52 0x1c2c08687dc835b 0x1c2c08681790dd2 0xdd440941798dd2)))) (q (q (q (w 0x2540f887a9863e 0x6b4385810d072a 0x4343d447dd82f2 0x5e40d681f10e16) (w 0x238c6f586fa8f53 0x73c0fc81b910c2 0x2be41c088cb118e 0xd3c12d88e7063e)) (q (w 0x7c4385810d0916 0x96e3d48179035a 0x96c385810d0f79 0x30c57c803a8df7) (w 0x158c04a84550646 0x136418f829b0cf6 0x1c2c08686fb100a 0x1f740bc81ad03e2))) (q (q (w 0x177c267825b0f52 0x6201dc70b021a 0xccc01880b703c6 0x5e618f83350642) (w 0x1c2c086834f11c1 0xf7447041ad8076 0xec0d68921021a 0x2dc42d403b8e16)) (q (w 0x233c46583350416 0xb2412841ad8062 0x1afc1998b4904c6 0xc84074831f066a) (w 0x82c4964251955e 0x2abc27c825110ae 0xc8418f8031035a 0x82c40b41ad812a)))))) (q (q (q (q (q (w 0x205212dc90b043a 0x96c1088207042e 0xe340d6803a842f 0x232a0d6c397072a) (w 0x24212dc8d106e2 0xf44123841108da 0x3b40998493102a 0x1bbc43688030186)) (q (w 0x44c08784f90a6a 0xa6e08b893d08e6 0x7141a0824b1285 0x12411181431282) (w 0x85c0f1825d102a 0x180414d832303e2 0xccc08786bf0462 0x1e84198833509f2))) (q (q (w 0x1b1c29a86ef10e6 0xec1b8837311da 0xe5404a83b9071a 0x112c1b8892c8537) (w 0xe540d6825b0536 0x1cfc47341ad872e 0xccc56a885e8537 0x29cc18f832109f2)) (q (w 0x2bfc10e82388cf7 0x25ec49689bf0552 0x2f5211cc3970896 0xdfc49746fb86ea) (w 0x8e433d86fb1326 0xe3401d81ad0536 0x17c407e41ad872a 0xc8419980b70062)))) (q (q (q (w 0xe3411cc31f066a 0xe544688397119e 0x17c649982828537 0x13d435f8601031e) (w 0x238c0fc8649052a 0x1f143d1835319ae 0x5ac0318bf10eca 0xe641ca83230186)) (q (w 0xc4c1dc83bb0736 0x14d41cb88d91106 0x141423b81528cf7 0x1e3c33d803a8a0b) (w 0x21b455188730f5a 0xdcc46385350dde 0x234424581ad0536 0x97233dc6c7072a))) (q (q (w 0x13d435f8601009a 0x29740318bf10eaa 0xec00d822311c6 0x21cc3d088d91106) (w 0x7c436385350dde 0x13466b8228809b 0x1ef4149803b04a6 0xe34199823103c6)) (q (w 0x231c1cb88cf0772 0x122c0d6829b06e6 0x13633d839511a2 0xa5414180391969) (w 0x7e40c7893304ba 0x33643fe84668537 0x191c14d88b70e8e 0x2a8c43987a10f5a))))) (q (q (q (q (w 0x335c29a86ef10da 0x31ec0b5806700c6 0x219c4398a6d0f1e 0xe542c285350dde) (w 0xee41dd839b0732 0xccc11886c7035a 0x13e435f8601071a 0x241214dc03b009a)) (q (w 0x20f415f864717ce 0x11e40a9467b871a 0x2fc401f8003115e 0x31ec0b5816900c6) (w 0x29b43c787830eee 0x21cc3e187c10f8a 0xa6c377835310ce 0x3b4300867b0a6a))) (q (q (w 0x45c08786bf0186 0xec19a84f90646 0xe6c1cb8395071a 0x1b1c0d683130776) (w 0x7340a14003809a 0xa6e198877f00b2 0xe5404a83730005 0x8a401a84108007)) (q (w 0x50c2d08cd708f3 0x21cc3d0825d0092 0x78c118825303e2 0x13e435f860116ba) (w 0xcd4199811705de 0x1814622425d8526 0x97401d467b8b4e 0xc7436383b9071a)))) (q (q (q (w 0x245c0318ae884bb 0x222c48c88010ed2 0x43c14d87c711d6 0xcd427c8a3b06a6) (w 0x1bee0f88313012a 0x1d56488837311d5 0xc18e825d0df5 0xe5c1ca838d0076)) (q (w 0x6b41dc839b0732 0x942001c04d0d8e 0x134001809509f2 0xe01d838d072a) (w 0x16a42d681931479 0x52c0598a8d14a6 0x7545f8873b08ee 0x215c032806700c6))) (q (q (w 0x3b406e816902d6 0xe6c1cc870b0186 0x13e44b4896d112e 0x1bbc439878f0076) (w 0x112c51d88f10a6a 0x25da059c6c7072e 0x1d9430587a30be2 0xb9414a89790cd2)) (q (w 0x18043238be719e2 0xe6c1cc83950d7e 0x13e44b688970772 0xe5c2258a3b11e2) (w 0x2a8c059832303e2 0x1bbc439886d0f5a 0xec51d88f10a6a 0x112c36383bb072e)))))))) (q (q (q (q (q (q (w 0xeec05983228297 0x2a3423a8a528167 0x1cec2d5827903be 0x194033806317e2) (w 0x1b1c1cd83990a6a 0xdcc0e481568327 0x18414a819311e2 0x19244398ae90f5a)) (q (w 0x25dc05780dd15e2 0x2cc0f882190276 0x25b44b4814b121e 0x134001844b112e) (w 0xee41cb803b0d8e 0x26fc4734003835a 0x190c162404d91a2 0x335c50480b383f2))) (q (q (w 0xafc11f8a0d124e 0x43c076860110ba 0xc8c1ba83330d7e 0x25419a84f9063e) (w 0xe541c6803b009a 0x13600181ad0772 0xda405c81e510b5 0xdd436d8df50062)) (q (w 0x4ee46888e70552 0xa40a185a108f1 0x98c42e80ed0446 0x45c08786bf03c6) (w 0x13e41998b5d15aa 0xec026813b066a 0x6b41498395071a 0x1efc4bd404d8006)))) (q (q (q (w 0xc026844b119e 0x2332001c397071a 0x4ee001804d92aa 0x52e2c1846b0b45) (w 0x1b8c37281579806 0x7a4123836f0122 0x52c68241939096 0x24437186e50297)) (q (w 0x205c0f4824706de 0x64e19881930692 0x15c0d6c3411085 0x15e5aa8989048a) (w 0x39c0b781750326 0xccc27c83b90e16 0xcd4089810f022e 0x7241ca8095071a))) (q (q (w 0x5d61238a8282df 0xd240c9c0551096 0x1540ba881683bf 0x5bc14d814303be) (w 0x1ba4149838b0392 0x43c199803b09f2 0x5d61c683350226 0x257c319860718cd)) (q (w 0xb0c142824b054e 0xd24208846d0122 0xdbc371819884a3 0x5a40488145050a) (w 0x10443c7846908da 0x23ac29a86ef10e6 0x6643cc8da68333 0x404016803304a2))))) (q (q (q (q (w 0x30c099816f0716 0x1ba41dc83bb0916 0xec27c83310d8e 0xcd4089810f022e) (w 0xe341ca80950666 0x666556895c82df 0x714125895f0682 0x13e41a481df0286)) (q (w 0xdc40b425d8076 0x1d6c0498091048e 0x1841e880230876 0x1e3c401816b0926) (w 0x354377887310da 0xddc23988eb0a6a 0x24344458919123e 0x5bc14d825d1216))) (q (q (w 0xee41dd839902ea 0xec27c83310d8e 0x44c08781170666 0xe5404a838d066a) (w 0x10ac3718bd6806f 0x2d241288d0102df 0xcc4073802d0066 0x43c08b833309f2)) (q (w 0x5d619a81330226 0x1b8c372817102ad 0x91c5d783670122 0x212c08082bf03d2) (w 0x122c129834902ea 0xccc27c83310e16 0x4c4089810f022e 0x18446cb4157866a)))) (q (q (q (w 0x19720bac2c90e52 0xbec1568bb908d6 0x5d44c4816f1a02 0xcc5a482c90122) (w 0x13e437480e7005a 0x52a016c1330262 0x24437186e502e2 0x7a41238baf06ce)) (q (w 0xccc1988817057e 0x4c4089810f022e 0xb40808057066a 0xee4385848b02ae) (w 0x43c19984f90662 0x2541c683350226 0xb245a4402d872a 0x2a0a02bc1c50392))) (q (q (w 0x4061c68b490592 0xccc087805702f9 0x4c619a84f90662 0x29429d85831635) (w 0x2ebc04886e30dca 0x4c440b8249048e 0x50c0ef810102c2 0xdc016829b00ae)) (q (w 0xccc08b810f0226 0x1c2c04a84f9066a 0xe3419883950076 0x9140d68826805b) (w 0x10742138d051312 0x1cf201bc4f90852 0x92c1c5822104ba 0x50c0e281c900ae)))))) (q (q (w 0xdc01880290536 0x7c4087811303c6 0x13e401683350666 0x1ba41dc803b0e16) (w 0xe5404a838d0662 0x2b02016c0030276 0x121c4bc403789f2 0x262435f89770c26)) (w 0x8544a48d9d09f2 0xee41cb803b005a 0x2d8006 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,54708579342028182018056216),(2,1338767792904755849467804898082820),(6,128657491853445),(10,128657491853459),(11,128657491853475),(12,1008895386771816544),(15,1384600),(22,38388006990254393321316376),(23,66498742336053757865033852),(27,15100879001),(29,1008876143438897217),(33,9371954888130228641910),(34,1499271),(38,12080840728),(39,1188972292932182020),(40,1044930232648343685),(41,52594508859882547132285061),(45,972863841443676305),(46,1157565307135082687),(58,995381289220677764),(65,14942214005766452543494),(70,102815948365981),(71,7748727257969557970344197315289110),(72,95668115996806),(74,1523770),(79,563017030543646756),(80,972878135094853780),(81,8707894648615906992292),(83,1144052859321188521),(84,1157540014005125271),(85,1044950023857815697),(88,12147916837),(89,38387232159458098061615145),(90,4605660599075025442605731966523623822646706182),(96,959351393092796563),(98,12544200349672429264915),(101,12544200349672429494291),(104,140200014897321),(107,99516809453715),(108,1338767789881998520019520950681604),(127,4058747622506614882349),(130,99517413433497),(133,54710276654189534816387136),(134,139653010366582),(136,129757741859029),(138,8302007728899599098009),(142,1049434381964599461),(143,100065961246871),(144,963857191877664914),(145,17114833065),(148,37782510914157414516465684),(149,4381527900319562712592897033412706),(150,103456806871704112664787235904115217317892),(156,99516809420933),(172,118209782161447),(175,12433582936723997425730),(178,777463220340090712152300855325),(187,7895936133009253769302),(188,8264997132317454934112),(189,229263006474348),(192,76472491032849636998193286),(194,12986944727638819987479),(199,13134563722822712401961),(201,453140462202256012408494563380),(204,118759336214580),(205,117658147291287),(206,75565907353110006476275858),(208,12282282143),(219,9335025397028340801689),(221,12987070831176964055057),(224,7822266263499940503636),(225,1013405584475791494),(226,1013405584475758726),(229,103366241132713),(231,123156108116120),(233,14020376775865171681388),(237,42208120870463230253684446949348278425),(238,7971868418978875625020946746196004),(240,124825206662251983023669283),(247,9482657895311513690246),(257,8264988121268969742432),(260,7969952807180618244249),(266,12215287960),(267,815242252061605928),(269,7859263334438789087366),(274,579421832369809290518511001762),(275,1026919682631073957),(278,292187098716354298092433571910),(279,3383639),(283,3800484171886946000916),(284,524944007570250976905598795800),(285,10846928735012546469922),(286,402943173672859391269022351191967659212808),(288,127007888580761),(289,6752301060730723270792),(294,4685936901221932990496),(295,1035923583082487970),(301,6973684494961540956184),(303,9224389970231692001426),(306,633902378470203585729769668789),(308,116560447045657),(311,1153061708312830135),(313,115154796441209404350152724),(318,3501378983537476785389349335626431174881099780),(324,9224430486133851660442),(328,120960574963860),(333,68010047202547279460507796),(334,11806208975237504303121),(335,4686036005155767099440),(337,7822266263499068080274),(338,76471457992663511998865462),(340,139100771754132),(341,100616455266451),(343,846776247359053957),(344,108203214755541699262816303),(346,89464606297067124970258440),(347,1062975417147867270),(350,886400735498763035597200678959),(351,127006345191587),(354,38387379737915390433820708),(355,2097383),(357,76775128311620416457441443),(370,90673421170501635002310673),(375,208915598884909),(382,11879678120),(383,1044961021926867092),(384,1535796200598241372),(385,138554371768492),(388,94568200896552),(389,1715941283929243707),(394,314473646200945482228935876656),(405,4686036001307274756144),(406,314473646053371529636910333997),(407,117658012663894),(408,12752183431),(412,855784545655709849),(413,1148520721598955670),(416,6752080356856761720880),(424,4686036005155766804525),(427,1603372185442639973),(429,4611978786491987238944),(430,98966247473192),(445,123157382692905),(450,1661896990164615260),(463,1720444884563222575),(466,2555776747748960717202868393869318),(475,1067479020399337635),(478,1603338098971156525),(484,887298196832829572),(485,109412279795844),(486,950348591616016516),(487,1022406185653944452),(491,25390246427773483714920452),(492,1459221259950268420),(494,1384473),(497,815246651317002393),(498,1053968221517553861),(499,140203505000658),(500,1026937276964839556),(502,21878194247),(503,970648358311206203257147531286),(505,15436792007),(506,127004868001832),(508,42207715222271156740678638133973295254),(512,974901),(515,89162965020890133151481862),(518,70126110225840184721973384),(520,972895181216448648),(524,12950091770787864870978),(525,139100368904345),(526,923326993851793540),(529,1878057676240756781),(530,8523427186985137225864),(531,986377388634980484),(532,1058434982672908420),(534,128657491853447),(537,12544182333624384331796),(538,9371954912321497931894),(540,37783433305411993916342304),(542,1892565),(543,70126110225840184721735812),(544,7896053233196634652724),(548,139652339515511),(549,837769594772398143),(551,1603346895064113193),(556,13134568224772870971428),(557,124259781009618),(558,1035897741270368296),(559,1148544912666878115),(563,1513262256791060496),(567,123159329734831),(572,4624924244414758110567559693877384),(578,69218862436271958973906984),(579,572025879065829424),(580,981902380739747986),(584,127005875314838),(590,8597155624180797087892),(602,572025878663061589),(605,103367511405016791560798230),(606,34897455101275552323140190044093742336648392548358),(608,1008898681950707737),(610,1474585),(611,1144052858851352729),(614,99516809420947),(615,98966247579700),(621,1130524467179200717),(638,4612235510914080219156),(639,314470320990737138909272211462),(642,10404346509174138716187),(643,124826092304153396034289690),(646,995415926790119594),(648,126456051982400),(654,963870936712544402),(655,208915598680155),(656,106389051204313617468227613),(659,12986944725439595782176),(662,38387232159458100209164333),(663,12986944725439058542621),(677,77380587521250845002809429),(683,1135030266232471708),(685,1135036313546424476),(686,8264843975289668870229),(696,12913288357932669026334),(697,12913288357382577635358),(698,9445881521098324631742),(703,1008928926708973726),(704,972895729294188692),(707,42040669190293292734655931453180084248),(709,4685950429615417294919),(710,25502392427),(711,779215655408902277),(713,9371761230047717007486),(715,9371761236095299428478),(716,1144042962843959422),(727,255045572327589054522597621764),(731,1053966022695624867),(734,1053968771944571042),(739,1603406818917769252),(743,76773468046097090494890110),(748,118757456674840),(751,139653010079797),(753,99517144924293),(762,9445872497403911159852),(763,100616119697552),(764,8781690634858845773990),(765,13134644785965663854597),(767,1144041309146636312),(775,7969817682697042165904),(782,13134581738870691110980),(783,4612172439626294001684),(784,99517144965253),(789,77380661294717442215755945),(796,309517654397539377514107281445),(802,1711436586065502285),(811,267898183850559459647635643346037609508232057520701444),(813,1139541012483776675),(815,963870936913961112),(817,69521684205001473866899520),(824,13503584176538450182190),(825,1148547663124029610),(826,131407344877742),(827,139645426655296),(828,106389051217823866460577821),(829,13134568225872583958569),(830,38388006895682650980933681),(843,1139515171611779130),(845,1387176308752285716),(848,15532708014095745040434),(860,17181769941),(865,139103792013465),(883,76776087542300703139610756),(891,139105066270805),(902,783714856385847430),(908,1720444884026638398),(909,103367511432038939215175702),(922,14351864145614343290884),(923,237708971168674583382570696710),(924,628950012780178044595717185689),(925,14647012050793696116740),(927,76471236496596944869122072),(928,2555846082063747991168796903096350),(929,14610172612439680614406),(930,15089733908562725355524),(931,15089787958356128956422),(932,117110606307485),(933,1143997876692066345),(934,93394131737694472273362980),(935,3514653),(936,118779396986073866154590212),(937,23575750763100529028571140),(938,6973684503757633945628),(939,3350793),(940,14315015690164528848900),(942,25942680000359466078481550488527759928556655788036),(943,3318029),(944,3350797),(945,972895180410650705),(946,14462598659850004201478),(947,129660319644891343849947155),(948,14794640053176776130566),(949,129661795582611912733114394),(950,3991994022093162792976291258330381132134219782),(951,128452869835063674763231274),(952,139654889996503),(953,128107467563177),(954,8449428540408032542774),(956,1035928530884796566),(958,57430876329225099252514856),(960,208915598884965),(963,3350811),(964,3416349),(966,564565342197563132776578457664),(967,3547421),(968,3481959),(969,3481969),(970,1148522920622030982),(971,100059182333977),(974,846776247359086725),(975,107900466539568310081847304),(976,3547433),(977,3219755),(981,76775054659769704774033558),(982,3547437),(983,1582186420220897410657437207363590),(985,196271215165541),(986,1044961022799282309),(987,11400650846886532259876),(988,100066900230198),(989,3547445),(990,10200875032),(996,3350841),(997,3383611),(998,3547451),(999,37726371519691933227391263385283316031883854266372),(1000,3350847),(1001,89070240825423),(1004,125906632220845),(1005,1139539363417989184),(1007,3547457),(1008,14499618272979467206722),(1010,3252549),(1012,3252551),(1013,1876183),(1015,262472608100405034159400132612),(1016,3285329),(1017,14610298737421724516418),(1018,8449626716386507464867),(1019,15053020595190753755202),(1020,56523960545025250742829084),(1021,1008923972261961824),(1025,3449173),(1026,138548666662952),(1027,187475122028636),(1029,5071162014192985097364679685234834),(1030,17114603735),(1031,2393564522011669832017055712936006),(1032,75564542176938467574038662),(1035,756693807639068712),(1038,1144003375592931454),(1039,107598235323386772274356229),(1042,3514721),(1043,1026909785281298532),(1044,1157556508693053598),(1046,2097377),(1047,17181761752),(1048,3121509),(1051,1144037465016688736),(1053,3449191),(1055,172881056715539494448266044985166612529158),(1057,1035916984536039526),(1058,963859390498111574),(1066,89070240825408),(1067,819744202422255670),(1068,2474709017822220544144454808125460),(1069,729666712316706840),(1070,1134996176338190460),(1071,9297911205007094595708),(1072,66498742336049359281422377),(1073,954852191243370580),(1074,2576128491667399616552897576304646),(1076,116559775957041),(1077,126458199466048),(1082,76776087542311150312202374),(1083,13134644787066249322537),(1092,70125962651879894840049796),(1095,425883413369146834369548369936),(1096,6936818044362253762588),(1098,2576128492272046993798200480104454),(1101,2150175607069896720337866078683142),(1102,1603340847884836900),(1105,9445872497403911209004),(1108,8043699253277296517184),(1110,314473646274691918979631038534),(1112,2576128491667288936085706539925510),(1114,102816485187732),(1131,1053962173800874068),(1133,1157541660923494484),(1147,1130522268021588116),(1149,141295700901984),(1163,1026913082406707240),(1165,139653413519479),(1177,13134568226422339739683),(1178,139652339499127),(1179,202317388120143),(1180,6678478048490966655016),(1191,38387896264763852340985897),(1192,77380661420840221007995042),(1194,1245237),(1205,990910679572709509),(1207,1040449173949014168),(1216,15504023768),(1217,127005875314844),(1219,137454323122339),(1220,15369699497),(1223,17114603673),(1228,1148520721598988442),(1230,8634058123378244501636),(1238,9408970009756571443397),(1239,262472608100405034160608231430),(1241,1053962173263945860),(1243,104465886863513),(1245,1144040759390822424),(1247,139100771754148),(1249,1040449725718257817),(1251,85838345315541998721253396),(1253,71637451769616633211142276),(1255,1892505),(1257,126450682732585),(1259,1148518521636069520),(1263,139653413257335),(1265,1035920280117583925),(1267,70428452361209934345855129),(1281,15503532185),(1289,9297974259800998035580),(1290,1031445275444158674),(1291,61146678563865986124268795509522808838),(1293,208915598770235),(1294,127008022798489),(1295,2150158270771006118228631549427716),(1296,3416405),(1297,16980598910),(1298,294662374184427781890899476500),(1299,117110606307481),(1300,25943270991886960299943602440687693649087540805636),(1301,106179065807071620372715647736749119029252),(1302,25942680003081725013854013281011702741382419578886),(1303,1026915284316102803),(1304,92369177813047),(1305,3383655),(1306,2941285),(1307,17181614233),(1308,3416445),(1309,102816485187737),(1310,9371972910221762240575),(1311,584378427639960483573290868876),(1312,986392784616775837),(1313,208915733127276),(1314,106390084249006641569333277),(1315,959366238043398301),(1316,15237560108916392214578),(1317,940942028867007175288410570788),(1318,1711436586065502237),(1319,990910679572750483),(1320,3121467),(1321,37783433399989785114329138),(1322,122060220833990),(1323,117110606307475),(1324,137454121869525),(1325,4612235518062315241520),(1326,37783433323401100503883788),(1327,102763306790159455309299732),(1328,1026919682362613907),(1329,631424986680928959785380331678),(1330,1612358492500041798),(1331,106390158035981836896362528),(1332,139103389237435),(1334,3383679),(1336,106389051217824416216391709),(1337,104465886814355),(1338,314473646569911892749278756912),(1339,1157525168248848438),(1340,141295700672576),(1342,314474552895314696800511041572),(1343,208915598639149),(1344,1035945572240908312),(1345,95668116070537),(1346,17181761765),(1347,1153061709319864508),(1348,141295700672519),(1349,1148548761762881719),(1350,2150158270771006118235229424582662),(1351,208915598860396),(1352,106390084249003342833516576),(1353,17181630677),(1354,1004422574141300882),(1355,3137889),(1356,1153060609606656188),(1358,17181253785),(1359,1157541660923265108),(1360,17181745368),(1361,3449189),(1362,140204712763580),(1363,125908847075538),(1364,92919873962120),(1365,959367336212717704),(1366,1876184),(1367,103366240968851),(1368,1900633),(1369,262472305868950137102397882384),(1370,1876121),(1371,141295700901952),(1372,1900697),(1373,128104379760680),(1374,13134644787616005259300),(1375,990912329042010260),(1376,1769641),(1377,1384601),(1378,103366241099939),(1379,3416421),(1380,3023205),(1381,17114833049),(1382,126459139391593),(1383,140204713033918),(1384,448172077138135766489616842773),(1385,1144052856032034935),(1386,16980386008),(1387,13134550211474074476585),(1388,70125667260751747770007684),(1390,13577290084189959725097),(1391,100616656674966),(1392,1044961022799683748),(1393,1900757),(1394,1745065),(1395,1607853794636169308),(1396,37783433354926297895436300),(1397,13134568225872584024105),(1398,15385147560759205765140),(1399,208915598639163),(1401,141304223498304),(1402,1153060608666984621),(1403,12215287849),(1406,140200014766230),(1407,139100369035427),(1408,846776247359135892),(1409,1008898681950707761),(1410,140204712984792),(1411,8634107672321068671133),(1412,1022603762377029074486142230629),(1413,810740296265924657),(1414,16980386005),(1415,17114603733),(1416,9408695264887715373203),(1417,1843369),(1418,1144006672785088537),(1419,6235706646178032681105),(1420,140200283398294),(1423,9335025397028340801693),(1425,1148548761561784510),(1426,125906229469332),(1427,1148557009979408572),(1428,9224227823600461521050),(1429,13577375654783514107984),(1430,1062977070778040533),(1431,128104648179756),(1432,140200014766233),(1433,140204578537635),(1434,9371909848834950332535),(1435,37782326356633139330547744),(1436,11585127269531094761514),(1438,13577290084191100739601),(1439,117659019165721),(1440,14093884486098132590654),(1441,14352044320389790793794),(1442,9482702941203526369427),(1443,121506639339669),(1445,114861087508179586827198500),(1446,9224331403092080894086),(1447,127008962699430),(1448,118209782268057),(1449,128655344099495),(1450,104465886945443),(1451,9372085517808794050679),(1452,8707903660214080315556),(1453,118210252169369),(1454,17181712537),(1455,129757741858980),(1456,17114636513),(1457,17181630617),(1458,12281438247),(1459,1144031963566235676),(1460,16980385945),(1461,2097305),(1462,2097367),(1463,1144031967324332116),(1465,4612172464367923232816),(1466,4612235516962534981680),(1467,17046683701),(1469,95668115914769),(1471,119686534126683053747314694),(1472,54407639334887458893611060),(1473,125906699329705),(1474,139105067114701),(1475,127006345191593),(1477,37782178872765186853543961),(1478,12544339963460102823956),(1479,102763306790159455309414420),(1480,108864805871769),(1481,968391031162069145),(1482,37782916828106975730884644),(1483,102762273731958381172138013),(1484,139654889996504),(1485,842272647731773588),(1486,1711437685778554909),(1487,1711436584387567645),(1490,37783433305411993647718429),(1491,114362364010649),(1492,126455314186407),(1493,14093884498194169839678),(1494,1387141124380196884),(1495,75566350083975525657141416),(1496,977398777151930452),(1497,131403183644834),(1499,9335029885232792117401),(1501,7969961814378463568008),(1504,14094388937636923261046),(1505,815244452360765504),(1506,8264956589474239889504),(1507,12544200349672563974164),(1508,13134644787066249257001),(1509,139100369035433),(1510,1031441424804323481),(1511,1022593785491975952461302866007),(1512,5111746644975532476446456277139596),(1516,1058450378654703789),(1518,8191327264457341984921),(1519,37783433282890696774795284),(1520,1153061707172241598),(1521,118210252169375),(1523,4686036004056255488065),(1524,9224227824150619988131),(1526,1042438604351365667722918920212),(1527,628943363688170165234767929497),(1529,114860497212360430954651668),(1530,13208440778806814089254),(1531,1126000523029397636),(1532,130857387704486),(1533,103366241001619),(1534,103366241132707),(1535,128657491853376),(1536,17180573760),(1538,141304223744064),(1540,9445872513898734067869),(1542,127008760971375),(1543,1900759),(1544,1761385),(1545,137453047685283),(1547,1720444884832018494),(1549,1892567),(1551,2097381),(1552,1720444883556614203),(1553,954852741670437013),(1554,129757876101284),(1557,1035928530884771990),(1559,12544222866021097381913),(1560,37783433264874648796110868),(1563,55313042283370592017588265),(1567,1008892082800304153),(1568,963857191877664917),(1569,963870936712544405),(1577,38387896264764402700894256),(1578,27404360062709763976092039114932252269254893764612),(1579,14130755464493819117618),(1580,11879645343),(1581,144296506903552030783294527347498240049158),(1582,37783433264874648796110873),(1583,14093884494344469569567),(1584,13577375654233758277680),(1585,12544222869320035377172),(1586,1603340298196131876),(1588,572025879065829412),(1589,1720444884832018526),(1590,138553968263254),(1591,1892577),(1594,11275534389),(1595,1053962173263708200),(1598,810740296265826329),(1599,1531272257522393108),(1600,106389051208817216424812576),(1602,1585320401054588960),(1603,1125988977083465860),(1605,202317119479856),(1606,1139514621720789020),(1607,106389051217826065685323808),(1609,118780098020886115820675078),(1611,11543126057),(1613,14462814868371346866222),(1614,1062975419295498403),(1615,886463599936530901493638414374),(1618,104465886912675),(1619,564532698138107373520033136656),(1623,8264992624863697272860),(1624,37782916756040584928665625),(1625,1071984270166646947),(1626,11031504262140027600902),(1628,11585104749882549493786),(1629,815240603533221967),(1630,13134568228071808999492),(1631,1711436583582261277),(1634,14056833363716612964420),(1635,102763306790157805840179220),(1636,128105185067060),(1637,99516338929708),(1638,12544200349122673451028),(1639,12214149145),(1640,55012803243485373355442204),(1643,1876193),(1644,4612235514761900826665),(1646,107599010100150317097525289),(1647,99517413490845),(1648,125906229502109),(1649,4612235518062315241552),(1650,14093884496544365551703),(1652,37783433336941040000933929),(1654,1715941285204647998),(1656,4686036005156035559472),(1657,1022435876964696212),(1659,886400735498763035597200465955),(1662,102816485318825),(1663,37782990615083270971883568),(1664,128654404575399),(1665,9224227824150619857043),(1667,1153061709118038183),(1669,17114661089),(1671,1135009372893569078),(1672,959382182505422996),(1673,117112082825364),(1674,17114833112),(1675,139103053742269),(1676,1139532216256602260),(1679,2097365),(1681,120960574849172),(1682,1139548159779446972),(1684,106390084249006641368006681),(1685,17114833128),(1686,140204712935634),(1688,2072801),(1689,1761449),(1691,2190757759251544686370865824809028),(1692,139103322153113),(1694,292182262422707962826025648148),(1695,14056950469402760618022),(1696,17181761749),(1697,240188780772721990180549165076),(1698,13577299091390623776813),(1700,292187098568775839153142677552),(1701,17181761705),(1702,2097321),(1703,990910679573217413),(1704,14093884494345342271579),(1706,137454725947602),(1707,103366241001625),(1708,2576170576490284032236265043787782),(1709,519972560238955430832119850388857202802694),(1710,990910679707459780),(1715,1582216129874555527191914881269764),(1716,117110136406169),(1717,309516143387856827865293422612),(1718,196271215050844),(1719,448179029088805865161474457692),(1720,77682892722613246647263385),(1725,208915598762029),(1726,120960709206164),(1727,13134568226422340083780),(1728,1157519670690938924),(1729,125906699329699),(1731,15503917225),(1734,102763306745121806009704468),(1740,100059853529129),(1742,12215189557),(1743,83567179112489),(1744,127005875265686),(1747,96768365985945),(1750,544758907139085341769740632196),(1754,1008923978503487577),(1757,13208400242012121243686),(1759,5756068766866727477272),(1760,1715941283929563174),(1761,92918933798936),(1762,1612358492500041766),(1769,819749698570919990),(1775,1603350193733672996),(1780,1715940184417935396),(1781,5131917625767301738456255799099424),(1786,1139515171880214682)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478316 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21741f980331721 0x249c5aa829b048a 0x45c08789610692 0x13e419a833315aa) (w 0xc1c6804d0076 0x186c3614057805a 0x8544a4897b1b3a 0xe5c001802d00ae)) (q (w 0x191c46540038076 0x181c4718be70fb2 0x231a016c2f10656 0x28e465f88cb10ea) (w 0x33c443c88d10c8e 0x305c303866b005a 0x1c2c022800305e2 0x2392016c6c70dd2))) (q (q (w 0xb601d802d18de 0x23240168d3111cd 0x148c377402d8076 0x29627a8d8680af) (w 0xb6026801f0059 0x1804026c63f17cd 0x40601d84f90d7e 0x190423386d102bd)) (q (w 0x1a2c6308c17036a 0x213c43d83bf0d0e 0x2104519883b0fbe 0x6d439b41318cd6) (w 0x1e4c1df868b0356 0x4ee440887d0fbe 0x25445883a716f5 0x190409d8c210e32)))) (q (q (q (w 0xccc0d082c50c6a 0x2fd411882570466 0xbc433580450262 0x2fd40ac89fa8277) (w 0x41448381310276 0x249c17880b3128a 0x40445f89c513c2 0x1afc3008ad50b0a)) (q (w 0x24f2080c03b09f2 0x1fda082c8ff020a 0x24641a985230f92 0xbc4377858d122a) (w 0xf1c2f241318c8a 0x26c559413b8786 0x4ec37783bf0a46 0x314c645868b0c6e))) (q (q (w 0x1e443c986450262 0x21e443e87df1472 0x16143358c171102 0x1afc30083130652) (w 0xc016803b09f2 0x335c50441318d8e 0x2b5400181010262 0x2b0401d802d09f2)) (q (w 0x406016803b09f2 0xa72026c6030099 0x3741e64131836a 0x13e44c4414b81da) (w 0x16046d0893882af 0x124a0afc4e3022e 0x200c5d58131107e 0x21cc4368a6d0fbe))))) (q (q (q (q (w 0x241429a8a4d10ce 0x22ec36380c301d2 0x316a098c4731382 0x17242b6856f0136) (w 0x1f7c5518bab077e 0x219c439886d14da 0xc8c0f886ed16ea 0x29d4334866f0262)) (q (w 0x1afc30082f10c7e 0x270450389f909f2 0xec49288bb13ba 0x13e435f41318d8e) (w 0x44c541416f8c22 0x13dc0e2813d0286 0x4c40b7803a82e3 0xe001802d0202))) (q (q (w 0x2a0c1fe857717b9 0xcdc16784e30d7e 0x7140a08117066a 0xcdc19a82cf0263) (w 0xc2718117008a 0x2832001c02d0076 0xc01d8c6f16d2 0x2602001c02d0202)) (q (w 0x335c001410189f2 0xb401d80370076 0x25841a489268007 0x5f6026895c82eb) (w 0x5f41a4804d1245 0x13e456a8175155a 0x5f6001803b005a 0xc0be89e312bd)))) (q (q (q (w 0x36e06d8b808007 0xe01d8c6f0005 0x9ac01982c302e1 0x2e44206843f1b4e) (w 0x55c27c861b00be 0x122c0228d3307e6 0x5f6001802d0076 0x5f40d5c4f91b0d)) (q (w 0xe001802d0076 0x233a016c2eb1a89 0xd0c4bd417d9462 0x24920dac927035b) (w 0x248a0e2c9790686 0x185c02689770686 0x71456a86bf036a 0x2432026c03b09f2))) (q (q (w 0x5f20dacd9d15ee 0x7c001c003009a 0x13401b803a809b 0xe01d8c6f0006) (w 0xc2a01bcd7f0925 0x23ac04a8a4d072a 0x191c4858ce10fb2 0x2b32026c6c7122e)) (q (w 0x24940268be719ae 0xd3c4938c6f069e 0xc092803b003e 0x4941ae803b1a62) (w 0xe001834f0696 0x239c4728c3711c5 0x136203823a8077 0x5f6006854902fd)))))) (q (q (q (q (q (w 0x33a2059c6070165 0x85c18f41df8b4e 0x856485837d17f6 0x1a22025c04b0e6d) (w 0x8e4466422188ce 0x257451d89028473 0xf041e385c08477 0x242c3fc8b9a84a3)) (q (w 0x97610e8b9a84af 0x114c22b84551159 0x233a135c9d108e6 0x78c413429b8686) (w 0x75c1cb804c853b 0x29b45fa8715007a 0xbd417084511466 0x31a42438ce310ce))) (q (q (w 0x19ac31f86c71486 0x6ac4af404d8c06 0xbc402641d7919a 0x27e2156c66b053e) (w 0x96c46642c3848a 0x109c4db815a8593 0xcc44df80ed03ca 0x37d4190836914e6)) (q (w 0xb8620d86db06ea 0x36a17ac69d0925 0x138c08a40db81d2 0xc2e2da87f4822b) (w 0x14a1a9cccf0f2d 0x180c2964053800e 0xd9e27489e686bb 0xb121c5c03f10c9)))) (q (q (q (w 0xe402542c58c06 0xe6634986568097 0x2ca1cdc4d3172d 0x114402540b385ce) (w 0xe6623983988097 0xda152c2a51291 0x1daa01bc3d30c82 0x96c11c43c788ea)) (q (w 0x239c46788cd06a2 0x8746124239812a 0x2cd4319893d13ee 0x9246788351053e) (w 0x27ec4ac89f9021e 0x1c2c5ad83350666 0x101e35686ab0802 0x277c2248c6f098d))) (q (q (w 0x1c2c2458239080e 0xee41c686af0802 0x8e600183950e1e 0x24d2203c5ff1375) (w 0x2ae4203440d96b6 0xc38582390c02 0xccc161891e8473 0x1cfc46642c396b6)) (q (w 0xb86170840c887f 0x112444c8a3b0301 0x243a170c2e115ee 0x10fc17082c3054a) (w 0xe341ca80950472 0x1ab435584010e16 0x29a11cc0030d5e 0x1c2c20340a5814a))))) (q (q (q (q (w 0x4c439940a78006 0x45c27483a70d7a 0x4c6022891b16b6 0x6e460d8c6f106d) (w 0x28e45268c6c854b 0x1a3c15283bf0fae 0x4c61788131054b 0x1afc2c0814b06cd)) (q (w 0x241408b84e91b42 0x180455c414b96ce 0x28ec098814a8587 0x306c2244131808a) (w 0x4c609882e193be 0xfc41b3ca830811 0x2dd4512846107a2 0x18fc30488ef0a6a))) (q (q (w 0x16044ae80c301b6 0xea41d38da11302 0x24d45ad811709d2 0x4c44b0894912be) (w 0x36e17884010d1e 0x65c08a83fd0281 0x1af435f83b50e66 0x45c5a884e9059e)) (q (w 0x1cca08ac91b16b6 0x27da080ca850202 0x4164fd810519d2 0x414098c4e90b01) (w 0x1a3c152814b01d2 0xb0c08080450d22 0x41617082f1022a 0x60c140809b1969)))) (q (q (q (w 0xd8c59c83bf1266 0x19bc3e587df1546 0x219c439886d0cd2 0x1e04674829f16ea) (w 0x4044ae863f0c12 0x25844af89531126 0xbc406d8095020a 0x1a4434786950e16)) (q (w 0x1abc35686ab0802 0x26e05382390006 0x246c06dcd331249 0x247c0af84c6820b) (w 0x243a082c1051306 0x52e4ef8449143a 0x24d20afca3b020a 0x1004486895f143a))) (q (q (w 0x280c098891e8307 0x52c08a810501d2 0x29c04d818302be 0x1abc35686ab0e16) (w 0x2b540ed409b8006 0x22640c04105976e 0x45651d81050892 0x2d6c35f83f90f55)) (q (w 0x106c197811709d2 0x454170813196d2 0x24d208ac2530916 0x100408a895f1836) (w 0x4140c08440822b 0x114098841b06ea 0x60c0a584010916 0x1c2c04d80a7022a))))))) (q (q (q (q (q (q (w 0xc35786ad0d56 0x1172053c34f0137 0x41605380030d56 0x29c08280a507e9) (w 0x29600186ad0e16 0x4160068017190d 0x4561c683950d2d 0x246c4b78b571305)) (q (w 0x306c06d4131923e 0xc35586ad0262 0x29404d81250e16 0x1ee4487409b814e) (w 0x29c00186ad0d5e 0x7b42de409b8136 0xd3c63e40a58c5e 0x27ec08b88e6814f))) (q (q (w 0xfc01e85ea81b7 0x4c63358350807f 0x179c34f81650ddd 0x1f3451c87910462) (w 0x21e443e85b50596 0x3084126885b1102 0x234407c80e5072a 0x232c10f87d90646)) (q (w 0x181c33582f10262 0x1b1c374870b0076 0x4c201dc6ab0bc2 0xdf446581318c0e) (w 0x237401d88c70e92 0x185c4f6403b8136 0x13e417883410d7e 0x1c2c355810d01e2)))) (q (q (q (w 0x25041b883208297 0x2b3433582f1053e 0x1b9a0afc5e104a6 0x87409e820b021e) (w 0x25040d384f30646 0xbc414f824d13da 0x4c40af80950cd6 0x17843748253159a)) (q (w 0xec0a580450e16 0x13cc47b41318136 0x43c64383c910c6 0xc8c10782231856) (w 0x26c022814b0262 0xee01d85e104a6 0x2e62098c60503bd 0x1ba43858c6f09de))) (q (q (w 0xec04d88dd11ca 0x57e63789ee8297 0x82c0b2c3030c61 0x150c42181e5002e) (w 0x12c447b805508fe 0xf442d28411095a 0x2a8c08785c908b2 0x1994230886d0c1e)) (q (w 0xa7c5ba86ed0112 0x1ba4178863f02e2 0x1afc30080450d8e 0xc8c0f884f90b02) (w 0x281a0c0cc6f01e2 0x26c0af818118de 0x27ba0afc14b0076 0x1145ae810103de))))) (q (q (q (q (w 0x1ba404d870b02be 0x2ec201dc14b0076 0x1ccc35686bd09d2 0x26c385803b0086) (w 0xee0a586e904a6 0x8c41bf8c430641 0x1e440168dc51196 0x2d045e7887d109e)) (q (w 0x19ac355811511be 0x1b6c0f38b4c822b 0x23444df82a914d2 0x2c7c46381b9049a) (w 0x185c471414b88fa 0x1afc0a5811502bf 0x11430382f109de 0x216a08acb0d11c2))) (q (q (w 0xc820a5c0f901ca 0x237c4b7814b0b0e 0xbc460d8b0d11c2 0x2374473811511ca) (w 0x251208ac09b0076 0x183c0878a130166 0xc8c50481710112 0x2da44f880f103de)) (q (w 0x1aac0868b5d09f2 0x28320b8c0450e16 0xec08a8171139e 0x13a45f741818136) (w 0x1ce20c1c9ef16de 0x2da4021818309e6 0x26c38581710302 0xee08a803b04a6)))) (q (q (q (w 0x2322026c6ab0099 0xec04d88dd15ca 0x55c02689ec822b 0x280c4f786ab021a) (w 0x2aea0b8c70b123a 0x7bc1048923009a 0x5c451b84f31572 0x11404d81150076)) (q (w 0x27bc355843482e3 0x24744f88a0316d2 0x2c3439c41818e16 0x6042798209124e) (w 0xec04d870b02e2 0xa6c3de403b822a 0xd0c4b841158076 0x21a4369832c82e3))) (q (q (w 0xdd41bf80951276 0x27bc301804d13e2 0x7040ab8d8713da 0x43427c8171123a) (w 0x1c2c4b883970d5e 0x55e04d81150076 0x1a1c527817b10a1 0x24b44bb86470eea)) (q (w 0x181c3358371090e 0xe5c190832305e2 0x25da0bdc0f10896 0xec1a182f10656) (w 0x314c5e68dd28303 0x1b1c1a182f10c0e 0x13cc01d817b0302 0x25e20bdc11502ae)))))) (q (q (q (q (q (w 0xec0bd834318de 0x13cc38586e91732 0x6b20bdc11502ae 0x6dc569418196d2) (w 0x5ec0c080430892 0x13cc01d870b04a6 0x25e20bdc11502ae 0x28f4487804d0482)) (q (w 0xc8a0c0c70b072e 0x191c4a081838422 0x28e4255851b0de6 0x248c45c88790436) (w 0x1b1c279804d182e 0x5bc492419781e2 0x167c5ae416f832e 0x86c255805f0286))) (q (q (w 0x3c412088bd036f 0x6040cb816f09e6 0xe5c592890e82df 0x242c28d8a7e8303) (w 0x3c42428bcd0956 0x6044c4892519da 0x13cc385816f0202 0x2e6407886c70dd2)) (q (w 0x406279870b0dd2 0x2da446081b7124d 0x243a0b7c4f301e2 0x43435789df0482) (w 0x55c0bd810102de 0xee08a803b0e16 0x2372080c65b0e0d 0x2334200800309de)))) (q (q (q (w 0x55e1a488cc822b 0x45601d81150bb2 0x5be01d809b12ad 0xc0bdc3491239) (w 0x94c02641818802 0x2da44f889ef0302 0x1004001870b021a 0x6040d5817a8303)) (q (w 0x1004001870b021a 0x5ec66b89ec82f7 0x1004001870b021a 0x3322001c11502de) (w 0x5be55c8b0b090e 0x5bc129804d03ad 0x257c4e1894882df 0x1c2c35586af126a))) (q (q (w 0x5ec69c810c82f7 0x4340b789610e16 0x5be4ae870b02f6 0x5bc2008acd0559) (w 0xec08a80030bc2 0x65e1a4816e8303 0x10043858c6f0219 0x6040b78197124a)) (q (w 0x60601d81150006 0x5bc0c083491245 0x60601d81150006 0x10043858b130219) (w 0xc0b78181022a 0x5d20c0c03b022a 0x1c2c0868a370e62 0xc0b781810802))))) (q (q (q (q (w 0xc572803b022a 0x5d666b810c82df 0x12a20bdc70b02f6 0x1b8c372818187ca) (w 0x172c35441978d4a 0x1c2c0ba41ab8952 0xc0b7817b0802 0xf22001c03b022a)) (q (w 0x3bc4b5403b806a 0x4563248a7c81df 0xf220b7c3730e91 0x5d62548d4f01c6) (w 0x5fa0bdca131289 0x5d425540f581ea 0x6de20085de82eb 0x2f7a0e0c34506a5))) (q (q (w 0x1fda0ebc52308ea 0x6020edc64d0c7a 0x60635286d70db2 0x77e092834b099d) (w 0x23b2104c2eb0499 0x24aa10dc37306e2 0x8e610d88ef06ee 0x245c4928acd17cd)) (q (w 0xd3c00f8c6f124e 0x34c466b8003024a 0xa6e1a78002849b 0x26c14fc34f1239) (w 0xab63638780854b 0xa94277870b1731 0x27ba152c24d0006 0x27c44f68d4b009a)))) (q (q (q (w 0x1ccc35c82530136 0xa9430d870b049a 0x1c2c1268733183e 0xb2e30b8ae2809b) (w 0xb8614d809b1239 0x6f448582eb1bd5 0x29c59f892106fe 0x1341268003069e)) (q (w 0xcae0018125003e 0xd3c48582091249 0xcac27286bf0c22 0xc1c08c3f06fe) (w 0x1341ba8095049a 0x1340ef8002809b 0x13619584e51582 0x22c1678c410669))) (q (q (w 0xd3c49342099886 0x12a41ed89b2849b 0x82408e432b9a9e 0xc7c19086bf1886) (w 0x13400181250382 0xc05382e109de 0x1bd426d8016823b 0x79c35486d70db2)) (q (w 0x3e440b432d88fa 0xc7c1908a57065a 0xa6c05384ef0d7a 0x474152804d0006) (w 0xf74001404d85c2 0xdd4383404d809a 0x135c53340a78db6 0xa6e0f18c42823b)))))))) (q (q (q (q (q (q (q (w 0xa22152c14502d1 0x1b2c02b42898dc6 0xb86370857480af 0x24a4588821704ad) (w 0x22ba12bc21b11d6 0x230c4598a8905c2 0x86e10d889085c3 0xcb63658523078d)) (q (w 0x34a2197c72f0ae9 0x95a1a8caed1042 0xe34026834f0436 0x200c666877c8437) (w 0x5140b4878b04af 0x33452686c51652 0x95c43643958a6a 0xd141a78309072a))) (q (q (w 0x49410d80cd0a6a 0x22d4484421b871a 0x193437942578dc2 0x5e60bc8974872f) (w 0x12ec40c83c30fc1 0x3cc20e43a98ae2 0x24242cc80e116aa 0x95c49488c512fa)) (q (w 0x95e37086e30dca 0x1de03b82c10441 0x8861aa801f0ea9 0x34042148031063d) (w 0xc8419980b903d2 0x95c110836b06d2 0x18b468042218662 0x1dc3f8878484af)))) (q (q (q (w 0x21bc3c98cb10a0a 0x2ac40c485350de6 0xe9416086870c02 0x5ac0c4806300ce) (w 0x21bc3c7879302d2 0xb8432386f310e6 0x14d40668355071a 0xb865d9872480ef)) (q (w 0xcd408183a90e35 0x8bc3c781690312 0x1a3c36486cb0c9a 0x317465887ff1012) (w 0x1dc23984d5199a 0x1de29a80cd071a 0x1da1d4c01f1251 0xd3c0e082210772))) (q (q (w 0xe3410d8293068a 0x106203bc125009a 0x200c3b785730866 0x1a641e2869d08ea) (w 0x1bcc658886d10de 0x76a1dcc535019a 0x318c63f85050f0e 0x1e3c40189c7171e)) (q (w 0x1d021e1c87310da 0x193431e83c300ae 0x1364066804d0772 0x5ac032804e8773) (w 0x20240ed878f0eae 0x11cc66685611962 0x4bc04c83510772 0x2bb4410859b0ef6))))) (q (q (q (q (w 0x13e29a84d9019a 0xae4027801f1229 0xe404c83a50582 0x166c19a8103025e) (w 0xd443bd88210322 0x14d403b84d915da 0xd3c0e08221019a 0x49410d8293068a)) (q (w 0xeec1aa838d009a 0x2ecc0f686a88073 0x340c39283690912 0xe5a027c6e11482) (w 0xcc464340778a66 0x2a5204cc0f319a2 0x5f43e941db8a26 0x70c5f4806d1976))) (q (q (w 0x554166862d0122 0x2904681836b06d2 0xdcc02788a706e6 0x34f2027c6e10e4a) (w 0x33429a8c310d1e 0x11cc26a804f11f2 0x122c197872f13a2 0x2794370845508a6)) (q (w 0x88c643404f809a 0x192419289d903ca 0x11541a886f30186 0x208451c8529114e) (w 0x1b60de84d9190a 0x223c5f4879d190d 0xdcc681836900da 0x104c040807f00f2)))) (q (q (q (w 0x1b844538417082a 0x13c4ea804d13ca 0x23e4066835080db 0x13c4ea81bd00da) (w 0xe61c6803908aa 0x25da027c6011a15 0x13c52d863f16c2 0x1b346a6890f05e2)) (q (w 0x93a027c6650e5e 0x4c16885ef04c6 0x310409083330646 0x15e402783350d76) (w 0xcbc39787270e4a 0x130c35e404f824a 0x178a036c3350e4e 0xcc45aa8c870132))) (q (q (w 0x3044343409982c2 0x21bc39587930cca 0xbac32386ef0abe 0x6f426c85290872) (w 0x46c04c8921042a 0xe24151417d866a 0x122c092811b02fa 0xcd404a86cd0dd2)) (q (w 0x15fc215867482fb 0x1aec68381a30bde 0xccc19a87270e4a 0x10ac3148a628387) (w 0x35c35482190b7a 0x2d5404c80bf0232 0x359a04cc335170e 0x209414b81bb0a4e)))))) (q (q (q (q (q (w 0x21cc43881f10f5a 0x30c06786ef0646 0x6f429482eb0c8e 0x246410a888b09fa) (w 0x58404c891f1242 0x26624581251b6a 0x78c05fc4fd1089 0xc7c06180b70062)) (q (w 0x2641c481790642 0x13c36686e902fa 0x35e1998335012a 0x1dec2328753025d) (w 0x246426c8aed0252 0x30fc00d8d331242 0xc8c1be80c301fa 0x49408d8217063e))) (q (q (w 0xa4c19a81030916 0x23ac06684fc8037 0x2641ee891f1242 0x13c36680d70036) (w 0xe340e0834f012a 0x2541c783930722 0x2c4c58a401b8072 0x1ba43b8404f809a)) (q (w 0x9841f9840a8133 0xd3c4948b8704c6 0x123406183d10646 0x2644fe847309fa) (w 0x200c412859b08c2 0x14a4377886d10e2 0x13c50281bd09b2 0xccc04a86cd009f)))) (q (q (q (w 0xe3c00d804d12fa 0x6e01c838d012a 0x98c2bc8c410645 0x26639786bb0c56) (w 0x2b4206bc72f1059 0x2b3448b8c630b4e 0x1fac2b989251246 0x46629484b31836)) (q (w 0x324c0a8827f1971 0x13f42b0889b185e 0x1e1408c891f08e6 0x6ec3b487651036) (w 0x1f2c4018825018a 0x1bbc433886d10e2 0x13642948439085e 0x24544458c77037a))) (q (q (w 0xd3c02689211232 0x1b7c36283dd01ae 0xe4c1c8801b0dba 0x2e2a08cc039012a) (w 0x46e475891f08e6 0x25f4026804f0665 0x1b1408c8995071e 0xe3402680390036)) (q (w 0x66c58c401b83be 0x14ac0b440399332 0xc8442f831e809f 0x1b6396806c8233) (w 0x272a082c0150209 0x4c380809906fe 0x341c19083230012 0x68c62081210b3a))))) (q (q (q (q (w 0x1af435d87270666 0x26639683350386 0x5460f5801304bd 0x4120bcc3810a95) (w 0xb3433a4105885a 0x188c082417d8c5a 0x2a6438185410387 0x86e1c087251812)) (q (w 0x70e54c81c30e05 0x886392870517c2 0x26212fc4650b35 0x1bdc0e0838d00da) (w 0x49400d834f100a 0x2eca00dc1df009a 0xde44cc81210026 0x2c64110819b0346))) (q (q (w 0x1b63968727159e 0x494110c34f0751 0x6e026801b04c3 0x93a13fc3ab0665) (w 0x79440842098412 0xda4681831f0642 0x11437083ab06e6 0xae63038ad68547)) (q (w 0x252036c3ab00d9 0x85415181bd06b6 0x77c166c8eb1242 0x6c092882d003e) (w 0x15fa168c1c1069e 0x189439186a9097e 0xecc38181050386 0x86c1c085530a82)))) (q (q (q (w 0x345447581791812 0x201437b801f03be 0xd3c026812505a2 0xb3440241798382) (w 0x1cb400f872f03be 0x4941a781c102f2 0xe5418441798036 0x200c04a864710da)) (q (w 0x4942478b8b1962 0x14d41a780cd0362 0x78c07e83228387 0xec412780130016) (w 0x363210dc335066e 0x1cb416342cd819a 0x1af42618264858f 0x7467b800485a3))) (q (q (w 0x169c6b5869308ee 0x19fc34189231962 0x4bc3f582eb0d02 0x1f5c41c877b077e) (w 0x6c400d812915da 0x136448a888b019a 0x1cb4168401b8a56 0x86c081801b100a)) (q (w 0xd2c0b0848b124a 0x7040ef880d1242 0x49400f834f02f2 0xeac04a401b9836) (w 0x11cc1a2811b0386 0x77c00d891f09aa 0xd3c0bc81610382 0xba00ec125003e))))))) (q (q (q (q (q (q (w 0x1b41d9857f0a12 0x1bdc396809904ca 0x35c0e7801d100a 0x7040ef801b0916) (w 0xd3c0bc8161009a 0x201200dc125003e 0xd3c00d801d058e 0x1340928221024a)) (q (w 0x120c2bd84c88037 0x1b638f8164803b 0xbba04cc3b70bb9 0x2b9449d40d78d9a) (w 0x13bc550411b8036 0x244a8851c8253 0x4be5a683230452 0x5962568b070955))) (q (q (w 0x5e637082e11331 0x4c0f681db06dd 0x1cac397857e8387 0x7b60e6810c83bf) (w 0x886508804d1351 0x1b7c28c42658756 0xb4636e8d54858f 0x344a170c6cd0261)) (q (w 0x304a177c0f70902 0x43c09e43099666 0xf9c2778164864b 0x2b94114416581ee) (w 0xcbe00680170646 0x77a198c045079d 0x1474127808b0762 0x12b426e84f3025e)))) (q (q (q (w 0x178c0038323006a 0x1aa431485bb0662 0x4be19786dd05a2 0x8a417784a31581) (w 0x4bc00480130646 0x153c29f80f702ca 0x93a097c74906fa 0xa320b2c47908de)) (q (w 0x14740b286730496 0xa411181430606 0x5965fb85e30646 0x32940f2820f00d9) (w 0x3dc0b283230d7a 0xdf41b985470aa2 0x11f4353874902e6 0x1a9408284970902))) (q (q (w 0x1b62a7853f025e 0x12bc1f389ad0d51 0x126402d8120825f 0xecc3ca833708fa) (w 0x4c65281e30612 0xf6c02280f70646 0xc841be8ae50452 0x16e07b8323006a)) (q (w 0x174401d8481025d 0xc8c036805b041e 0x1b4691804501ee 0x19245a5405b81ee) (w 0x25fc3248a1a80db 0x4864d289a91262 0x3562097c04d1261 0x59638987190566))))) (q (q (q (q (w 0x29b46e28b65182d 0x3945e1428d9466 0xbbe371819c85a3 0xa52184c6d70d51) (w 0xb94516827505b2 0x1bc4439878f0f5a 0x268216cc6490d9a 0x21c4412811d09b6)) (q (w 0x1b845ff86f11356 0x6cc0ce82ef0d8a 0xcbe47a85310c92 0x269c4d5847f08bd) (w 0x2a8c438867b173a 0x5140b4878b0e9e 0x14c419786e506da 0x51647a81b30c92))) (q (q (w 0xcbe0d9853105b1 0x1940b380b50e75 0x1fcc3fb886700c6 0x484574869f0d3a) (w 0x33c408a86690cde 0x190c44f899b132e 0x1b344d2893106aa 0x1964d485370a4a)) (q (w 0x168c546855f0ed5 0x18c0d381a902c6 0xb644388461086e 0x2ba4334866f0d3a) (w 0x454032812116ea 0x2c3c27689ab19e2 0x26a4366832f1346 0x234c44f899b132e)))) (q (q (q (w 0x325c4d286430c12 0x18e49883551226 0x269a032c4dd1ab9 0x1e4c44e8687181a) (w 0x1824436886f1546 0x269a05ac6431226 0x269a08ac89d087a 0x13bc5fc8d150cee)) (q (w 0x2a8c42986870cca 0x26943218609022a 0x24c40318913192e 0x83c10581e303ce) (w 0xc4072885503aa 0x3c416880f711ea 0x26aa031c1f10186 0x2d44d182ad161e))) (q (q (w 0x2d648988d3028a 0x67420f842b0cc1 0x2d44d480a70db6 0x3c4061806312fe) (w 0x24c464b89a501ee 0x83c0f181e503ce 0x215410581f1063a 0xb44489803101ca)) (q (w 0x1b842db8b9880c7 0x14340ce82ef0db6 0x1e6c11e40a790aa 0x19c04183470096) (w 0xa5c44e868d04ea 0x1e845518793052a 0x21cc436886f0f5a 0xb6437881a9035e)))))) (q (q (q (q (q (w 0x265c4d486cd065e 0x1824469889f1336 0x244c64b89a50c86 0x2ffa025c93112fe) (w 0x12c2a6853d0612 0x146c252849f014e 0x82c0f281e700c6 0x215447a81d5041e)) (q (w 0xc7407280f705a2 0xc406181f101e2 0x2da436a810c8097 0x2a8c34f845880c7) (w 0x1e043db886d0636 0x1b1403189a90c7e 0x187a041c6090802 0x4044bf89a90c7e))) (q (q (w 0x1aa452c849f033a 0x253406180fb0106 0x29e0758c748107 0x29840f281e70106) (w 0x7c44d282270456 0x244c025894d0062 0x175c35b87088107 0x2ffc2a686550302)) (q (w 0x1a8c36b86d907ca 0x38c1068854816b 0x1afc2ea84a881c7 0x146c29889a309da) (w 0x23d4071893081f7 0x1bbc37680fb0c8e 0x16dc08640e38062 0x1b8c3708855032e)))) (q (q (q (w 0x31d44bf80df09e6 0x38c43987bb175a 0x100401880c303e2 0x1b14352804b129a) (w 0x2d604180b51352 0x2ec35485cd15c5 0x25fc053819c81c7 0x191c0618a590c3e)) (q (w 0x16d410681e51262 0x7c44d480e310aa 0x20c025894d0062 0x174c36040e3816a) (w 0x3ee3828703094a 0x1cb402184c511a5 0x100469280fb180a 0x2d4041804b129a))) (q (q (w 0x1a6a041cae501c6 0x202a05ac09f0f6e 0x3452071c33b0756 0x31d44a640fb89e6) (w 0x1edc5f6886c8203 0x456363863f0f02 0x151457980630e01 0x38c6cc41458b0a)) (q (w 0x244c4a683870dc2 0x20c113829914c2 0x16fc11581e703c6 0x26ac572804b0062) (w 0x34b424f870081c7 0x25320b1ca230e5a 0x38c0258ae5014e 0x8ac0f389ab02c6))))) (q (q (q (q (w 0x16fc11382a10062 0x29e041804b15ca 0x5144d486090229 0x29c3858101021a) (w 0x7c42df82270542 0x12c4a684010186 0x20e57289130106 0x20e04182cb1349)) (q (w 0x23a2053c14907ad 0x38e02689f30036 0x1c5a080c2091885 0x5161d083630316) (w 0x2eba0b1c60914b5 0x2fca0b3c6e10756 0x24ca0cbca211472 0x269448983990c7e))) (q (q (w 0x1fac69989a7159a 0x227c4cd89971836 0x2a8c34e89a11072 0x21b461782cd0866) (w 0x8c0cb88210b36 0x1bbc439878f02d6 0x14d424a81b3171a 0x1aa0d4c0cd09b2)) (q (w 0x1e1c0a980010c8e 0x10dc36487f70ec2 0x1bcc377818b012e 0x13c0b58cbf00ae) (w 0x2024401878f10da 0x20842cd8a450352 0x3344cd8997032e 0x60d984d90a6a)))) (q (q (q (w 0xc8418f8aaf0215 0x28ec47a404f86e2 0x1bcc366853112fe 0x7bc51b406b8dda) (w 0x26ac4c789a28217 0x432035ca4300d6 0x34544d586ab16d2 0x54e4e789a709f6)) (q (w 0x19ac15682551a7d 0x26ac3558c69090e 0x62e4e789a7131e 0x10e4d586ab0085) (w 0xe343ca809304f9 0x265c288886b16b6 0x24e450889f1336 0xfb44d081590bd5))) (q (q (w 0x1d1406187ed09fa 0xc34188832312ce 0x23d4366809314a6 0x13c1f1839912fe) (w 0x24cc49881f107a6 0x33742fd8ddf0b82 0x21b43e58a331546 0x10c31f806b10ce)) (q (w 0x26a40c589a30a52 0x269c30285a702a6 0x269456189cf1226 0x2ad444f899b132e) (w 0xbcc16f8a8c8087 0x24e4e789a6809f 0x2a8c19181f11bbe 0x269431f806b10da))))))))) (q (q (q (q (q (q (q (q (w 0x3c44508a3703de 0x54c4d48043133e 0xc84041831e8087 0x54e1b988f480d7) (w 0x5661ee8ccf1225 0x62e07c83e10959 0x23d205cc0b906d5 0x208c08e41a98002)) (q (w 0x1cc439681b6823b 0x234c04f8092835f 0x25fc36681fb069a 0x19643288bfe8127) (w 0x82608b8b1883cb 0x193c04187db0961 0x20e1ef8b2d15c2 0x1a9c2d987db154d))) (q (q (w 0x17b2041c6170106 0x77a113c66d0466 0x8ae3328a8b0a26 0x8c45d485e706de) (w 0x2c64370827f0226 0x23a119c2090756 0x23e356822f14da 0x192c14b843b0b91)) (q (w 0x1a9c2dd832a847b 0xf841ed899c84fb 0xa8636a8b268533 0x28aa168c64915cd) (w 0xd8c59c81470292 0xb445e441478da6 0xb662988a7e85a3 0x100418386d31491)))) (q (q (q (w 0x1dc02b87f285bf 0x16c45ac40579af6 0x2b1c51c8a4a80ef 0xc2644d84b885df) (w 0x1cec3af80c700d1 0x25c14187a50f4e 0x3364010866f06aa 0x3194499823d0126)) (q (w 0x2694304811502c6 0x1eb4551829519ae 0x31d4439886d021a 0xb9c32386ed15d2) (w 0x100444f899703ee 0x26ac4d486c704a6 0x2b1c0fc806c80d3 0x2641e6406d9472))) (q (q (w 0x3272049c6a70902 0x185c17f4099876e 0x45600f8924818f 0x58e39882a10219) (w 0x1bb2038c07101e9 0x210a07ac36314a2 0x23920fbc21d0416 0x3dc07489ef0036)) (q (w 0x43c58b89d685ff 0xcc61c68b5a865f 0x1f7c4fc833b877e 0x2e7c366887309fa) (w 0x145435443478372 0x2ea40f581511332 0x2644370820904fe 0x3c442189ef068e))))) (q (q (q (q (w 0x24140618139099a 0x1cb4506832305fe 0x1de20a8c04d141e 0xc409a8843158a) (w 0xd4618f8321155e 0x81e31082071085 0x23940268acb141d 0x210a1adc9a70036)) (q (w 0x1de4111820f021e 0x185c35d82f102a2 0xd8e00d88e5124a 0x133409a8adf1085) (w 0x188410c8b251312 0x4d600d88e506c6 0x12438d82b51135 0x1a444fc841109a6))) (q (q (w 0x11642c0810307a2 0xc743bc8abd18ca 0x13ec35e815103e2 0x1e8455187930d0e) (w 0x11842328463045e 0x219c439886d10de 0x18fc30486f316e6 0x14a44e088bb05e2)) (q (w 0x4d45618925140e 0xd6c506801b11ca 0x9c44054135934e 0x1eb41c682950dc2) (w 0x16941df89430712 0x35bc3eb81f710e6 0x18fc177810f0de6 0x281c0f8877905e2)))) (q (q (q (w 0x3c40f786010646 0x249445e8ab9146e 0x16c48285310372 0x546506804d141e) (w 0x24940a8834f11c9 0x1344d34151934e 0x2b940a841ef941e 0xad63968d1e82a3)) (q (w 0x5444d3804d141e 0x54409a89ee82a3 0x239400d89a6826b 0x283c04d89a682a3) (w 0x2d740a842ef8e5e 0x54609a8a0105de 0x5444f78b0f03dd 0x7ba09ac1351402))) (q (q (w 0x11f454986a90e3a 0x32940f181e70a3a 0xc452b80f11086 0x54609a831f0642) (w 0x283417183471321 0x34544a1892502ce 0xd4450081f7040e 0x2414472898f155e)) (q (w 0x13417f801b141e 0x30c0a889ef134e 0x4d609a831f0642 0x546009810f1855) (w 0x24e23f84a10125 0x176a08ec8030239 0x191c56e41ef8c2e 0x71456188e483ef)))))) (q (q (q (q (q (w 0x4d64d381350382 0x17d20e2c2a506dd 0xa4c1aa837902c6 0x257c1a6811482c7) (w 0x75a08ac8e5026a 0x139c5dd41d78d96 0x1004582810c840f 0xa961238332821b)) (q (w 0x2bba09fc3fd027d 0x10ac0ce42ef8a52 0x4d44e9895e85ff 0x4d45608924826b) (w 0x266208ac11509f6 0x11444c413583b6 0xd1e28d8290808b 0x1c007834310a9))) (q (q (w 0x2212022c0450022 0x13400d881d131e 0x44007800710c6 0x2c3c40e43519142) (w 0x3c1a88855009a 0x7a007c011000e 0x10430d888909f6 0x1144468085008e)) (q (w 0x452003c007001e 0x17841f9400f950a 0x1062d881148023 0x452022c5e10b79) (w 0x17f408a40478be6 0xd462f08674810b 0x452127c5e1049d 0x184408a435b8c1a)))) (q (q (q (w 0xdb630a811486c7 0x452122c2450229 0xfc408a43958b72 0x9261248114872f) (w 0x452125c24b0229 0x32cc08a43a1969e 0xea66128114874b 0x4521dbc5e10cc5)) (q (w 0x352c08a43b99302 0xf0e6a081148777 0x4521e2cc1b0229 0x2d1408a43c79306) (w 0xf6e2f08acc879f 0x2ea21efcd870229 0x90408a43e38bc2 0xafe15f81148483))) (q (q (w 0x4521f3c5f90229 0x178448d43f18922 0xfd62f08a8087e7 0x4521fcc5e110d5) (w 0x368408a440792de 0x103621281148817 0x30aa20cc5e1175d 0x20bc08a44258bc2)) (q (w 0x86e2f0821a8853 0x8ca0b3c5e102cd 0x178408042338bc2 0x1de03b81148203) (w 0x1de208ac9cf0229 0x17840be442d8bc2 0x2962f080a482fb 0x205a0a8c5e102a1))))) (q (q (q (q (w 0x10ce092834f003e 0x176a21ac007190d 0x1af221bc04106b6 0x24221cc4e91ae2) (w 0x1c3ca4091800e 0x1076003841c887b 0x2b621e6c0070799 0x1c213443f800e)) (q (w 0xf2600383c8884f 0x2d32220c0071b59 0x1c15b4449800e 0x5d60038174856f) (w 0x1c3201dc0070075 0x1c14c444b800e 0x24e00380928533 0xc0a003c0070215))) (q (q (w 0x2340ce410b8526 0xcca046c013050e 0x67612483a51782 0x10a2124c4231071) (w 0x44c048430389f6 0xe54354405380a6 0x108e0f58332874b 0x1aea214c4df0b01)) (q (w 0x2dac470445d86c6 0x13447d89eb0036 0x13447d8d1f1346 0xd8c35f445f9346) (w 0x1302234c4ef08cf 0x11ae09289a3003e 0xc0629a83010599 0x10b21abc357063d)))) (q (q (q (w 0x13ec470442d821e 0x29e2236caad08d6 0x23844908b6b0686 0x2384561846f88d6) (w 0x27fc0f88c6908d6 0x2c641c4447588be 0x8445e2810f065e 0x11ac470845f0dd2)) (q (w 0x8cc1c44479863a 0x640e98a8f043a 0x25d423c8b6b085a 0x2a8c519886d08ea) (w 0x31a46ef8a051056 0x238437485a70c06 0x117c31f81f108d6 0x1572119c46d13fe))) (q (q (w 0x8cc08a41d383a6 0x268a119c46b11c2 0x4e400c442d8686 0x11ac4708233099a) (w 0x117c0e986f28467 0x2dfc0a6816883a7 0x1fea236c73b143e 0x52452480f50662)) (q (w 0x10b44ba846d0622 0x14d406180950d9a 0x19b4191839906e2 0xf4c49f8caf0cce) (w 0x17045e4868703e2 0x2a8c3c985fb1bbe 0x21b44378a330f1e 0x2c0c0e9886710e6))))))) (q (q (q (q (q (q (w 0x22cc4dc89d51346 0x94c0ea846b11c2 0x8cc22f863f0c0e 0x27d207ac9ff0b4e) (w 0x2ab426884e9178e 0x1bbc0e9c86d1006 0x3a448085350186 0x238407a820f0646)) (q (w 0xcc6119845f08d6 0xdc449f81d314fd 0x14d419886cd012a 0xc8c06180e91202) (w 0x238422f80f5041e 0xe2207ac23308d6 0xccc50283ab00b6 0x11d44ff897518d2))) (q (q (w 0x7c4107820b03c6 0x3d44f580f10646 0x11ac470845f0dd2 0x2b0c47040f58466) (w 0x3d449081d388d6 0x3d623588e1022a 0xc82119c09f0229 0x11ac47080f501da)) (q (w 0x25d40b380948663 0xb442378a050d9a 0x24fc29a811518d2 0x360c5fe890113fe) (w 0x7c419880191aae 0x80c4908aaf08be 0x238407a8a2713d6 0x6607a831f08d6)))) (q (q (q (w 0x2e4207ac74d0635 0x10435441678022 0xb4625980108407 0xa9a198cc6908cd) (w 0x43c58c42a796a6 0xbec17c8090885b 0x248400c837a88bf 0x2e5407a401983a6)) (q (w 0x74e07c825c81eb 0x244a12ecac11225 0x115c2f2437b95ca 0x6c4e6446b88a6) (w 0x11be2d3822c88db 0x186c27d86c30219 0x2794026899a821b 0x11be31f846e88eb))) (q (q (w 0x642948473101d 0x13a427c89cd13a2 0x114c22884d109e6 0x246222ac6bf08aa) (w 0x11e646c834d003e 0x2da400c4483956a 0x24640868478890b 0x8b223cc99b0692)) (q (w 0x11e44f086030c7e 0x100424189d90b4e 0x8b622b845308a2 0x8b41b6840108a9) (w 0x11e600d899a88ab 0x2732241c36d15c5 0x62241c48308f2 0x120c46c448989ea))))) (q (q (q (q (w 0x6da22ac22d08aa 0x6de69586bb0e62 0x8b41b6845513c2 0xdb41a4891886db) (w 0xbc4645436d9336 0x120e23688d888ab 0x62248c4eb0031 0x1cc400c44958e5e)) (q (w 0x12662708018892f 0x62251c4f90031 0x151c00c41c98392 0x12ee2d08018895f) (w 0x6225fc5390031 0x168c00c41cd839a 0x13062c285568033 0x73a261c5850afd))) (q (q (w 0x16142aa41cf8b0a 0x131e2c28558898b 0x1cca0e8c58503a1 0x13c407744cf8b0a) (w 0x5e61d5817881df 0x512113c607044d 0x13bc23641458da6 0x279455c8b0511b2)) (q (w 0x11b64cd804d06c6 0x1af425184910905 0x128c35e4483892e 0x120e241899a89ab) (w 0x11b43038ae51231 0x2614369826a89b7 0x86469589bf13ca 0x180c3038ca71232)))) (q (q (q (w 0x104c040807f00f2 0x8b44a98417082a 0x2734269860108da 0x1e64e8848309b6) (w 0x185c03fcd2b08e9 0x246422a899a8103 0x169c2358a33109e 0x2744358808113b2)) (q (w 0x1fa03cc46d00f2 0x1cb45b680790c36 0x1e64cd804d13ca 0x115c229845108dd) (w 0x11d203fc07913c2 0xd3c4cd4081892a 0x8b62778ac11232 0x18fc03f868f19c5))) (q (q (w 0x1c4ec8ab90c02 0x114411688d9022a 0x254c03c89e108ae 0x1ac403f422d86da) (w 0x180430b836313b2 0x9ae5b689d10d76 0x18fc3478385126d 0x185c1b189d900fe)) (q (w 0x9ac04085290c02 0x8b44e6807913c2 0x2ae423c88d880f3 0x1e603c822d139a) (w 0x1fe465801b1261 0x38442d837d17f9 0x206074801b01e6 0x1aa2116c0e900fe)))))) (q (q (q (q (q (w 0x116a135c5150a2e 0x2ff442a436d8a1e 0x3a403f837d045a 0x89203fc0e101e6) (w 0x13bc0c04225802e 0x1a8c30b85d70df2 0x60636b86d907ca 0x7ba116c6a316bd)) (q (w 0x5400b800d0792 0x1b5c351822d0caa 0x5c42a41ef8db2 0x60446b809b001a) (w 0x1b5c32a80151446 0x78c127400d8db2 0x26e03c85ae802f 0x1d1a0c0c0790e85))) (q (q (w 0x1e43fb422d80f2 0xf9603c87e0870b 0x3152209c0791685 0x1e40ee441580f2) (w 0x105e03c87ce83bb 0x1db2228c0791519 0x1e46b3445380f2 0x115e03c8d5a88ab)) (q (w 0xe6222dc0790f5d 0x1e450f439980f2 0x51e03c814688d7 0x13a0b2c07902c9) (w 0x1e402b404f80f2 0x1b5c5c2822480af 0xea03cc1ef0db2 0x185c5c285d7002a)))) (q (q (q (w 0x7bc36c86d70d46 0x1e4106800d801a 0x83c006401583de 0x2532006c1ef002a) (w 0x3410c8619036e 0x3651181ef009a 0x5623f84bf1429 0x13ec30d829f11b9)) (q (w 0x2a1a03cc6bb0d7a 0x13ec46e41b786fe 0x1e603c899e83df 0xea2106c4890d79) (w 0x5342354225843e 0xd3c46e43a98292 0x1494388850688db 0x13fc22a81470752))) (q (q (w 0x25c1cf8023028a 0x1724678869f0d3a 0x113c0c78933047a 0x182466c8ce914ba) (w 0x1b1c32181f905ce 0x1b0204bca6d0f96 0x23720a2c61b0912 0x43c2064147822a)) (q (w 0xd244cf418f87e2 0x45c0f685f6881b 0x2b0c00f444f840e 0x11d632486f288df) (w 0x1c40ba84811039 0x1c61be8491148e 0x2abc1578b011039 0x1c44f980e30102))))) (q (q (q (q (w 0x173c191408186fa 0x293c25881430056 0x23a44f984a301e2 0x20448481b10a6a) (w 0x2422015c51b034e 0x6f40dc88e90b2e 0xabc5fe881c8103 0xd0c4be4175955e)) (q (w 0x15440e810f037b 0x24a42c9813d0286 0x2f4223cc4a308de 0x101400c855b00ea) (w 0x21c0d28c59156a 0xcdc16783e3076a 0xd0c4be83350816 0x1afc23789290266))) (q (q (w 0xc8c0788aff0016 0xdc41be84790416 0x2dd200cc4a302ea 0x44204863f08c2) (w 0x2ad41b183d11416 0x18044fe84730926 0x1d408b81bc80eb 0x21b440180190282)) (q (w 0x1b3417889f3149a 0x242401580c301e2 0xdf447d8323132a 0x1af435f820b06e2) (w 0x69c251847902ea 0xae040846f1252 0x6c448484af00e1 0x20401588e901c6)))) (q (q (q (w 0xbd440f402b834e 0x25fa038c0d307aa 0x54c4bf407586ea 0x23440b788c68103) (w 0x42425c415391ba 0xb6c0c0410988f6 0x12041e6416f85d2 0x18fc29886f28363)) (q (w 0x6f64f688fd13e2 0x8da16dc5291ad5 0x27dc49e80d5060e 0x8de4ac898b11fe) (w 0x1cac54586dd16a5 0x90a0bec17d05d3 0x1644eb424385f2 0x268402689fc85eb))) (q (q (w 0x5de0bb832e85f3 0x59c12280ab174d 0x1af2055c2f913ae 0xbe20b3c4a3092a) (w 0x1dcc5c8417782ee 0x4344ac40ab8156 0x17021e6cbcb065f 0x169c31f86cd0f66)) (q (w 0xf344fd44798c06 0x2ad44fb898b08f2 0xf3612280ab07a2 0xda41b581db02f9) (w 0x9ba0bec6e10756 0x1bcc3328531092a 0x2a8c519886d1b76 0x100431f85c11056)))))))) (q (q (q (q (q (q (w 0xdc41bc895913f6 0xf440b083cd02fa 0x180c2d382310156 0x27dc49e82f9048a) (w 0xffc028417d956a 0x23fc22580530286 0x2ac019824302fa 0x14649e82f905ea)) (q (w 0x163c22f843d0671 0xec1e4805104ce 0x24f405582f905ea 0x111403782a680a3) (w 0x2aac1f440538842 0x34ac1c340098012 0x14c51f82630422 0x24210844500de))) (q (q (w 0x275c068805905f6 0x14421682ab02ee 0x2ac55a82f9127a 0x14e1318ab880a3) (w 0x8da037c0df0181 0x14c03789e9099a 0x164004841f02ba 0x10b40bb89d715fa)) (q (w 0x2ac55a82f9021e 0x2612280510526 0x11e44fd8621065d 0xcba029c3d113ee) (w 0xf2401989fb0552 0x327a019c0ab0012 0xcc02b8a8f0fd2 0x28cc43680531316)))) (q (q (q (w 0x190c2e0882b1546 0x26d41f089e90c06 0x169c118805107a2 0xf2455a89f7048a) (w 0x2aa2004c0ab0012 0x2415582f50076 0x2a72004c0ab05f2 0x2d541ca83e71052)) (q (w 0x8fc17c827f0342 0xffc69540338012 0x27dc23c89fb1a2a 0x9fc4c5803307a2) (w 0x2ad40558009047e 0xbba004cd3305f2 0x32042354033998a 0x940648561104a))) (q (q (w 0xcc27e8ba510e2 0x134c23981b905de 0x2b2401640338a56 0x1e7a016c643113a) (w 0x14630282b903f2 0x251c57f84cf0031 0x93c02482f100a2 0x13ec08a86bd0282)) (q (w 0x22c00cc2311252 0x68404381130bee 0x2cc40268ab51416 0x7b435881148093) (w 0x10440b980a880a3 0x13cc40e803b01de 0x106c0e84053826e 0x1f5c03688fb1422))))) (q (q (q (q (w 0x82c1c68947077e 0x69c0288053194a 0x289c55c86011416 0x28408782f113fa) (w 0x3c4214832309e6 0x252029cab5146e 0xe9c4a38a1105c2 0x12c4652820b1a32)) (q (w 0x1545418403103a 0x43c08a80530286 0x3c427983230142 0x14e55a8a0b1572) (w 0x25429a8a3b1211 0xc2202bca1b0de6 0x23ec2698b3d08c6 0x21b4429868d00ae))) (q (q (w 0x2a8c333866d045e 0xae4321802d1056 0x230c0f8820b128e 0xfcc17886051392) (w 0x19e202cc9fd08e6 0x15c03388fb1136 0x2094436829705ca 0x2a8c333866d0f5a)) (q (w 0x190c01688351066 0x272446182b903f2 0x2dd202bc2f10c0a 0x18fc36683d10ec6) (w 0xdc4508809508f2 0x242402b894715fe 0xc7c19180e90266 0x282c08a860500b2)))) (q (q (q (w 0xbc427d86bd156a 0x133a02bc10313fa 0x104425d80a90836 0x15409c80350286) (w 0x1af402b881d0b26 0x144048403589f6 0xcd419b82cf0032 0x2ad450589fd006a)) (q (w 0x124494805313e6 0x133a01ac11502a2 0xed40e6831f06ea 0xb3c00c8091002e) (w 0xd408b8b5b16a2 0x282c27d81150d7a 0x284a00cc049156a 0x3704156403586fe))) (q (q (w 0x1eb4551809680a3 0xab4433887310da 0x15e097894680a7 0x113c16781a51505) (w 0x11f42648b5b16a2 0x15a02cc11709be 0xd244984057892a 0x3c44958ac31216)) (q (w 0x1be0978d8080cf 0x339462f82f308a5 0x19ac35585a7090e 0x1e044338a6d1466) (w 0x14c411c40878d8e 0x1b3443680950de6 0x7c444e809f1546 0x18fc4958a270646)))))) (q (q (q (q (w 0x19c561890b0692 0x4bc4a38931092a 0x232c597836300de 0x232c51b88cb1572) (w 0x22e5b588ca80cf 0x242a04bc3491255 0x2a64658ac30686 0x21cc055c7df0675)) (q (w 0x24bc10382ef034e 0x1afc21c820907fa 0x30c13940c189f6 0x18fc2948d6f0de6) (w 0x11cc269809701a3 0xd8c2d380c1127a 0x13ec4a086bf0c12 0x24ec46582f1156a))) (q (q (w 0x133c561890b00ce 0x24b4045806f0dd2 0x15c49888cb0152 0x199c52d40578116) (w 0x19f418a40678d92 0xd3c485406f8d8e 0x15e49880570236 0x8d443b8a351b89)) (q (w 0x25e50d84bc8117 0xacc04ec09d08b5 0x12f4054c6870d0a 0x1e0458488668183) (w 0x46e0ca809081bf 0x80a097ca83040d 0x2743424133801a 0x169c338409d8d0e)))) (q (q (q (w 0x97a0aec5c1197a 0x124400a4177837e 0x144c0cf84c2802b 0x436086891282fb) (w 0x9720cac4ef0655 0xb0415e419f8166 0x54e0a988cc8343 0x24720d2c5631aa1)) (q (w 0x6fe48f88c91726 0x7362d383d30731 0x6d20c0c7e90301 0x15a0f6c6bf0c36) (w 0x80e319864315ea 0x104408781130325 0x64e5ad8333066a 0x2a0c0d382070821))) (q (q (w 0xe341d883b3077e 0x21cc23087df0326 0x1e045ba88cd07a2 0x252c366834f08f2) (w 0x2b0448686071616 0x1cb44b0863f03da 0x253402689630d7a 0x14c40368238840f)) (w 0x18fc3468b7310a2 0xdb 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,4612122914324782227481),(1,8523358232),(2,1338767792904755849467804898082820),(3,125908377051289),(4,100616656592982),(6,16980599013),(7,17181745254),(8,14362927207),(10,125908779966560),(11,783718705347731559),(12,76773541869103832089215041),(13,5704785945),(14,1148538315999994006),(15,1384600),(21,9371761236093218332705),(22,33249297426095925209964580),(23,66498742336053757865033852),(25,1393962650317459917625100991441478574825250822),(26,6973684506513594531964),(27,881516070503235680685217390612),(28,9408803350728748122264),(29,108312969625746),(31,13208400238713586335751),(32,15369789542),(33,12147957824),(34,1053967672365301863),(35,131406874599526),(36,6752323574879898247233),(37,959366237506412608),(38,1040449),(39,262470491963644311155090112518),(40,572025879065829414),(41,314474552636889119889436254214),(43,1409068),(44,9371914380474607411318),(45,1148535015250239645),(46,1157565307135082687),(49,139105066492022),(50,120960709206212),(51,4612172466017996169264),(52,9372080931738478813225),(53,117110606307392),(54,31406804520530965979055965055576571945),(55,2576175537318381102701092432183383),(56,7221379649562506696173298448048133),(58,1139514621720789050),(59,1062975417483559014),(60,17181605972),(63,815237854216757292),(64,851279839670779932),(65,1139536614303375424),(66,1071984267951915110),(67,2576175536109455283086461042499590),(69,38388006922709194332610601),(70,9224353924940186362019),(71,124826276812127629086482454),(72,11678236816),(73,69218862436267560658968708),(74,1523770),(75,285881051003123926041949506916824800573960124776128518),(76,8449590678241492107427),(77,31133492715769044853112836),(78,61146719138589014755664309916912566278),(79,563017030543646756),(80,972878135094853780),(81,8707894648615906992292),(82,125359560679527),(83,1703910594448858950704736826867716),(84,61146719138589014755740871110577864710),(85,130874152897478152079933472),(88,12147916837),(89,572013784303247401),(90,309517654655861357334598287380),(92,9224227824150619791507),(95,4340836791884848853320233430720532),(96,2341928568337607267378499066603240957905664653631351406598),(98,12544200349672429264915),(99,125908376912020),(101,12544200349672429494291),(104,3671425654706571685492520838144082),(107,208915598368813),(108,1338767789881998520019520950681604),(109,9297983254902872915992),(111,534855084482293101912914714725),(113,139652205051969),(119,120960574496901),(122,309517654655852345187541221396),(125,140204712829081),(127,4058747622506614882349),(128,64684283614407446584533095),(130,137454658732236),(132,103367511432038939214929939),(133,138554371768365),(134,1139494822659661864),(136,129757741859029),(138,1253478),(140,9298005789396570357884),(141,95668317380752),(142,103065612032041606598361113),(143,100065961246871),(144,14020660528482165817408),(145,17114833065),(148,17181745365),(149,4381527900319562712592897033412706),(150,103456806871704112664787235904115217317892),(151,7932924206095166324889),(152,4612235514213554298921),(153,139103590563942),(154,77077249090563231389548690),(156,99516809420933),(157,13208400242012188368963),(159,8597155625279838929044),(162,17181253728),(163,116555078336536),(165,7859128216003466666008),(168,824251101054394471),(169,5608188532665729908760),(171,810731500172812312),(172,12214337561),(174,7424243366329741547411545810042926),(175,128103306002456),(177,9335043396031002910838),(178,519972560543223766163619605086582148825094),(179,17114013792),(183,14610114067294798987270),(184,954863182198349865),(186,9371792765691811274878),(187,12986944727638820266001),(188,77380661137087606228795546),(189,9297974255401676275756),(190,122609909063777),(192,1472702368930988038),(193,99517413531796),(194,12986944727638819987479),(197,972894631594729605),(199,8449433037409784758374),(201,534852968345883700914245804084),(202,1053963273715228882),(203,15385147558010628513812),(204,118759336214580),(205,117658147291287),(206,945856314463810666059197759590),(207,7969565453626829701165),(208,108203214755541699262930991),(210,14093884494345342296155),(212,5755947154282820141081),(213,75566460940097947514347730),(214,1135007169977524265),(215,17249050677),(216,117112149655684),(218,12215287976),(219,9445881522748329992365),(221,12987070831176964055057),(222,114857251049340194953896020),(223,59848580335907143879557144),(224,12214345753),(225,75566239552130970614522012),(226,5760823354887593370179438433771540),(228,88521223381088),(229,103366241132713),(230,487301631484067362342694024927938430943236),(231,88521156264033),(232,725166411895406689),(233,959369537115234437),(235,562999987106652180),(237,122606016749714),(238,973128469113632278444939690020),(239,636378258438129907335257637022),(240,124825206662251983023669283),(242,1067479020399337536),(246,14497005748),(247,119311239381016),(251,13577366645383625023529),(257,1153060605378011237),(259,7969831208336176750644),(260,1148536115030319257),(262,2097248),(266,815243902067245096),(267,815242252061605928),(269,5172539390822867684757583414083687),(272,17047715964),(274,1062975418288939110),(275,13208400238161615511593),(277,42706621998074057777637450226859204719),(278,1841997538375368710),(279,3383639),(281,689119470652530724),(285,8412557554861224656924),(286,881503981245039526144649830436),(288,117109331009638),(290,100616656707686),(292,1616848897853268013),(293,100617059360870),(294,1134999473396129817),(296,1603340847951945795),(299,131403183644839),(301,6973684494961540956184),(302,14496038952),(304,139646432976921),(306,1135012122008674428),(308,116560447045657),(309,15168397467),(318,8375812721243422630051),(319,140200283398310),(324,1058449279075852442),(326,15237834833443074924645),(328,120960574963860),(332,128657491927237),(333,7896030713000146174101),(334,8412467489468834676836),(335,954855485616955417),(336,140204712886460),(337,1148520721599078557),(338,104465886994595),(342,208915733127269),(343,846776247359053957),(344,108203214755541699262816303),(346,17114833109),(347,129757741351058),(348,1603338098971090985),(351,104465886896230),(353,1253481),(354,4685959440113609343012),(355,9408839397670125191322),(356,6973553838894898053144),(357,1876181),(358,12544348967910376710169),(360,13355507799),(364,1711436584387452957),(365,309516143387879345863430275092),(367,15237582615918338859061),(372,77077802650515278797299879),(375,1711436584387780667),(380,17047404630),(382,11879678120),(383,75566534542408512601030802),(384,37783433354947741056475161),(385,17181122662),(389,1031441426414936227),(402,7969817686545534189715),(406,15827869416879370706970),(408,972847346889826340),(413,96721998493364877894484000),(416,6752080356856761720880),(419,117112082432093),(424,131407344418919),(425,12214255641),(427,13134928556725338169445),(429,15638241382),(430,4685936921014551617581),(433,1908838),(435,65289668996545128644722841),(438,15168430299),(445,14294712360),(450,1837526928123854914),(453,314468810017993117254992379920),(459,14430036070),(460,487301631484059934702458344171486427791364),(461,12544222867120810532893),(463,1720444884563222575),(464,125908511146086),(466,137453047668838),(468,2150123604822501335320604474130436),(475,69218936097147464044044352),(476,15369699430),(477,17181253734),(478,1603338098971156525),(481,17181614182),(482,1761382),(483,100616656617574),(485,109412279795844),(487,9482702914814106296422),(491,25390246427773483714920452),(492,1459221259950268420),(493,125355600715879),(494,1384473),(495,14496899174),(497,94019519832167),(498,1769972933713297474),(502,21878194247),(503,970648358311206203257147531286),(504,100616656568422),(506,963853891127795736),(508,117655730970688),(512,974901),(515,963870936511217766),(517,100616253915238),(518,116553870123049),(521,1751958535203815490),(522,3345258796717459895782673628447339088464445444),(523,4605269960899894192796785007392835296508821508),(524,75564874335441879613898855),(526,112710814679172),(529,124807321936035),(530,824251101658398823),(531,120407396073604),(534,1148520721598849171),(537,729663412841750553),(538,137449826304132),(539,125907236061286),(540,1148536115768516761),(542,140200551833744),(543,8560262116790984835204),(544,66498890031626628634001540),(548,1126017016979013781),(552,262470491963644309505084358662),(553,487303957775044286251988678975066149617670),(554,188180789725234124029280960516),(555,63473212919794364041416990683211890694),(556,13134568224772870971428),(557,158471136067117589551607054342),(558,2097254),(563,1769574),(564,1744998),(565,262470491963644302907209203716),(566,954846689523933225),(567,169),(570,1711436584656273453),(572,563006585048694843),(578,16979796064),(579,572025879065829424),(580,1777760),(584,14564368480),(586,17249067104),(587,17249050720),(588,14564384864),(590,8597155624180797087892),(593,14563876960),(602,572025878663061589),(608,1135028616360591457),(609,1004422578033639521),(610,8154442781860312612961),(611,9298154428527721807969),(614,99516809420947),(615,141304291885153),(618,17181122656),(638,4612235510914080219156),(646,995415926790119594),(654,963870936712544402),(655,208915598680155),(656,106389051204313617468227613),(659,12986944725439595782176),(663,12986944725439058542621),(704,972895729294188692),(709,4685950429615417294919),(739,1603406818917769252),(762,9445872497403911159852),(765,13134644785965663854597),(782,13134581738870691110980),(796,309517654397539377514107281445),(815,963870936913961112),(824,13503584176538450182190),(828,106389051217823866460577821),(829,13134568225872583958569),(848,15532708014095745040434),(909,103367511432038939215175702),(922,14351864145614343290884),(925,14647012050793696116740),(932,117110606307485),(933,1143997876692066345),(936,118779396986073866154590212),(938,6973684503757633945628),(940,14315015690164528848900),(942,25942680000359466078481550488527759928556655788036),(947,129660319644891343849947155),(951,128452869835063674763231274),(960,208915598884965),(964,3416349),(966,564565342197563132776578457664),(967,3547421),(969,3481969),(977,3219755),(982,3547437),(986,1044961022799282309),(987,11400650846886532259876),(989,3547445),(990,10200875032),(997,3383611),(1000,3350847),(1004,125906632220845),(1005,1139539363417989184),(1007,3547457),(1010,3252549),(1013,1876183),(1015,262472608100405034159400132612),(1025,3449173),(1027,187475122028636),(1035,756693807639068712),(1042,3514721),(1043,1026909785281298532),(1048,3121509),(1053,3449191),(1066,89070240825408),(1067,819744202422255670),(1068,2474709017822220544144454808125460),(1069,729666712316706840),(1070,1134996176338190460),(1072,66498742336049359281422377),(1073,954852191243370580),(1076,116559775957041),(1083,13134644787066249322537),(1098,2576128492272046993798200480104454),(1101,2150175607069896720337866078683142),(1102,1603340847884836900),(1105,9445872497403911209004),(1108,8043699253277296517184),(1133,1157541660923494484),(1163,1026913082406707240),(1177,13134568226422339739683),(1191,38387896264763852340985897),(1194,1245237),(1219,137454323122339),(1220,15369699497),(1228,1148520721598988442),(1239,262472608100405034160608231430),(1251,85838345315541998721253396),(1290,1031445275444158674),(1291,61146678563865986124268795509522808838),(1293,208915598770235),(1296,3416405),(1297,16980598910),(1299,117110606307481),(1300,25943270991886960299943602440687693649087540805636),(1303,1026915284316102803),(1304,92369177813047),(1305,3383655),(1307,17181614233),(1308,3416445),(1314,106390084249006641569333277),(1316,15237560108916392214578),(1319,990910679572750483),(1321,37783433399989785114329138),(1322,122060220833990),(1323,117110606307475),(1324,137454121869525),(1325,4612235518062315241520),(1326,37783433323401100503883788),(1327,102763306790159455309299732),(1330,1612358492500041798),(1334,3383679),(1336,106389051217824416216391709),(1339,1157525168248848438),(1340,141295700672576),(1345,95668116070537),(1349,1148548761762881719),(1352,106390084249003342833516576),(1353,17181630677),(1355,3137889),(1356,1153060609606656188),(1359,1157541660923265108),(1361,3449189),(1362,140204712763580),(1366,1876184),(1367,103366240968851),(1370,1876121),(1371,141295700901952),(1372,1900697),(1375,990912329042010260),(1376,1769641),(1377,1384601),(1378,103366241099939),(1379,3416421),(1381,17114833049),(1390,13577290084189959725097),(1392,1044961022799683748),(1394,1745065),(1396,37783433354926297895436300),(1397,13134568225872584024105),(1403,12215287849),(1407,139100369035427),(1408,846776247359135892),(1412,1022603762377029074486142230629),(1413,810740296265924657),(1418,1144006672785088537),(1420,140200283398294),(1425,1148548761561784510),(1426,125906229469332),(1429,13577375654783514107984),(1433,140204578537635),(1435,37782326356633139330547744),(1438,13577290084191100739601),(1439,117659019165721),(1440,14093884486098132590654),(1443,121506639339669),(1448,118209782268057),(1453,118210252169369),(1457,17181630617),(1461,2097305),(1462,2097367),(1465,4612172464367923232816),(1467,17046683701),(1473,125906699329705),(1479,102763306790159455309414420),(1485,842272647731773588),(1494,1387141124380196884),(1508,13134644787066249257001),(1516,1058450378654703789),(1520,1153061707172241598),(1521,118210252169375),(1534,103366241132707),(1535,128657491853376),(1536,17180573760),(1538,141304223744064),(1543,1900759),(1547,1720444884832018494),(1553,954852741670437013),(1569,963870936712544405),(1579,14130755464493819117618),(1582,37783433264874648796110873),(1586,1603340298196131876),(1588,572025879065829412),(1589,1720444884832018526),(1594,11275534389),(1595,1053962173263708200),(1606,1139514621720789020),(1607,106389051217826065685323808),(1609,118780098020886115820675078),(1611,11543126057),(1613,14462814868371346866222),(1618,104465886912675),(1631,1711436583582261277),(1635,102763306790157805840179220),(1637,99516338929708),(1638,12544200349122673451028),(1639,12214149145),(1644,4612235514761900826665),(1647,99517413490845),(1650,14093884496544365551703),(1657,1022435876964696212),(1662,102816485318825),(1663,37782990615083270971883568),(1664,128654404575399),(1671,1135009372893569078),(1672,959382182505422996),(1673,117112082825364),(1674,17114833112),(1675,139103053742269),(1679,2097365),(1689,1761449),(1691,2190757759251544686370865824809028),(1697,240188780772721990180549165076),(1698,13577299091390623776813),(1700,292187098568775839153142677552),(1702,2097321),(1716,117110136406169),(1718,196271215050844),(1719,448179029088805865161474457692),(1726,120960709206164),(1743,83567179112489),(1747,96768365985945),(1759,5756068766866727477272),(1761,92918933798936),(1762,1612358492500041766),(1775,1603350193733672996),(1780,1715940184417935396)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2478316 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x64c1e8822b19fd 0x44c4cc806d08c2 0x9fc58c841907c6 0x24343038b0b0412) (w 0x1cb44b084951582 0xeac37085a70d7a 0x1344b181ed040e 0xd3c466406d929a)) (q (w 0x2534560890d00da 0x13bc036c4670332 0x64e4a6801b12ae 0x1b20ccc1a30985) (w 0x1b60c988cd09f6 0xe8a0c9c5290dd5 0x63436983850fa2 0x23c63581a50342))) (q (q (w 0x28cc33585a71682 0x2152047c56714da 0x289c52b885b0866 0x107421384c683db) (w 0x1aa40228468840f 0x84602188d2808b 0x1204215850b0089 0x110c6894045840e)) (q (w 0x81c2408045098e 0x8740f6837d063a 0x25ea022c21f0416 0x234a103c8e7068a) (w 0x7f4053422b999e 0x169c04f81690b82 0x10bc19184690186 0x1e3c44f848b098e)))) (q (q (q (w 0x21b4551893310e6 0x1824366851b0dd6 0x26a447a81b30c7e 0x28a211ac04311a6) (w 0x170421e81fd0876 0x1694211809f02d6 0x1aa423480c30892 0x24cc439878f0646)) (q (w 0x1b34375886d1546 0x142c115863f0c12 0x337c47a81b3046a 0x265c44f80450526) (w 0x146c267804311a6 0x127c191422b9352 0x28a115c0450456 0xada051c47f03ca))) (q (q (w 0x7960f280c701ca 0x39457085b5084d 0x13bc0c580c70c2e 0x8ac4d280a303ca) (w 0x143404640a3808a 0x2e6c3708449050e 0x28c1bd40c786e2 0x11426780c7012a)) (q (w 0x140a481688147 0x11e404f878f004e 0x1b343c0836310e6 0x1b7c04c40058372) (w 0x7540028923130e 0x127c25288170d7e 0x30c07c80e5094e 0xc4c149851b0646))))) (q (q (q (q (w 0x222c48a80c7012a 0x28c57288eb124e 0x2b941498215008a 0x5260228cde804f) (w 0x6e40f2cd69118d 0xd9210ac2f1077e 0x8b41408887029a 0x211c42687a307ca)) (q (w 0x18742e0869f02ba 0x8c3ae415d84a2 0x35a4061888302d6 0x794115c1b90646) (w 0x854160839302ba 0x1e3c551893304a2 0x118c23287cb0fbe 0x296c433887310da))) (q (q (w 0x18fc304878116e6 0x1b34178804d0a36 0x5746b488e282bb 0x5746b488e682bb) (w 0xc2c599415d812a 0x52c24f898703cb 0xa4c0ae80070646 0x9c02280a3018e)) (q (w 0x28c013834f0292 0x1ba022c4cf004f 0x315c635406f8c7e 0x6c4f440a38b4e) (w 0x13ec27780c791be 0x57600d88e28293 0x15a013c02700ad 0x1344d24215844a)))) (q (q (q (w 0x20419042259416 0x41c64983ee846b 0x22542c58226820f 0x159c2b584530b5a) (w 0x181c335846508c6 0x52c0f281aa844f 0x11419180f90126 0x255435f806d043e)) (q (w 0x18fc02b88e30d7a 0x23a437486f305b2 0x1164698531009a 0x40c16483110ecd) (w 0xf5c06185030a02 0x170450b8335063e 0x7c40f981fd1ade 0x18fc5e4838d0322))) (q (q (w 0x238c1df85a71bbe 0x233c300861705e2 0x1afc23488c900da 0x235400f89551462) (w 0x14bc469848b1106 0x2a8c3c98825148a 0x21b443788710fbe 0x14c40dc804510e6)) (q (w 0x2bfc02b404591a6 0x88c1ad87b48357 0x7ce10f805683cb 0x13447484891a29) (w 0x190c56e421f91a6 0x8de1738d448447 0x23a211cc04d11a5 0x15a091c2390246)))))) (q (q (q (q (q (w 0xae4466823f86fe 0x90e4288ac70692 0x86a0abc37f02ad 0x233425c83810206) (w 0x2cf4231822f1136 0x20ac33686670692 0xae411b86430446 0x38c121815700ae)) (q (w 0x181c10f888311aa 0x11cc1fa81231192 0x55e46988df11ba 0xc8410dc29b0201) (w 0xd24466821f863e 0x1394277815711a6 0x1af426881231192 0x23a2091c6bb02be))) (q (q (w 0x11720abc72d0472 0x15a091c1570246 0x2dc0a140998132 0x199c4d741418282) (w 0x259c004891282af 0x8e6142805682bf 0x15a121c2491b89 0xb4c1a8424999fa)) (q (w 0x97e1be8056849f 0x15a131c37700ad 0x82c02b421d843a 0x81610280568417) (w 0x15a109c21300ad 0xde402b426786e2 0x9ce149838884df 0xa3a039c07300ad)))) (q (q (q (w 0xa4c11442818526 0xa161c180568453 0x15a143c65300ad 0x22a402b428f97b2) (w 0xa9e1498c968537 0xbf2154c2931a01 0x1f6402b42ab8526 0x95e14982568567)) (q (w 0x15a144c28900ad 0xa4c0bc41cb8396 0x60e0c1805682f3 0x15a090c2930241) (w 0xa4c51742b79602 0x58e0b18056857b 0x15a160cbfd00ad 0xa4c43440938126))) (q (q (w 0x23604680568527 0x15a0e9c1d300ad 0x5d402b42af855e 0xae015805682eb) (w 0x15a0dbc1b700ad 0xaf42664035806a 0x446351811080af 0xd04634825500a1)) (q (w 0x4441128ccf00a3 0x12a2088c04d0422 0x197212ac445088e 0x189c12a8bff002a) (w 0x1a9456089130222 0x12442338491009a 0x23a200ac04d133e 0x11bc53c8111962a))))) (q (q (q (q (w 0x38c4cf4015802a 0xaf6105803a84ab 0x197c20380511225 0x11f44d5821102b2) (w 0x134237811080a3 0x82c04c822500a2 0x14623f84490942 0xc8a04cc20b0645)) (q (w 0x14404c81b1043a 0x2661a988ce80a3 0x24a2164c1590421 0x29dc170c34308de) (w 0x442172c2c9009a 0xbce02681118032 0x267a17ac3311355 0xbd4268849118ba))) (q (q (w 0x21b455184590d3a 0x18fc4d586c7055a 0x84448984971352 0x97c11282f311ea) (w 0xc8c19081f103e6 0x1afa172c2e50306 0xb22179c35b0912 0x37c62142f58652)) (q (w 0x261c1d281eb044a 0x3e402884350d52 0x95400a849101ca 0xf1200ac6c7092e) (w 0x892028c6c7051a 0xb344d080510fd6 0x32fc433886d1006 0x259c66588f5002a)))) (q (q (q (w 0x10c10889a905ea 0x5617284971356 0x6429a8b3714ed 0x122c03f80e31212) (w 0x24a4178802b05ca 0x125c0268a1108de 0x3c43a5402b802a 0x11bc494802b13e6)) (q (w 0x561728015009a 0x99c4f98a270e95 0x254124804d1252 0x5d4071402b802a) (w 0x99c026802b0916 0xe5a015c015012a 0x126443384cb1612 0x2dc05d89a10dd6))) (q (q (w 0x23d407e83010a6a 0x89403f80310c7e 0x99c1598321063e 0x5404a82110086) (w 0x26a424589ab0d8e 0x267a028c4970056 0x99c015805100d6 0x561068015012a)) (q (w 0x832015c15d1349 0x28c200ac015092a 0x10cc42d4051803e 0x576353829081bf) (w 0x81c0e0847911c5 0xb046218267012a 0x1a9c27784a907a2 0x11240f585b501e2))))))) (q (q (q (q (q (q (w 0x54396802702ba 0xb1a0bac6a308d2 0x9f42bd801d023e 0x295200ec4dd0d4e) (w 0x108c35f872107ee 0x5d426e8065003a 0x9c0ae80f10892 0x7635180150e5a)) (q (w 0x347a04cca310131 0xa1c082401d803a 0x6dc1508aa50a7a 0x41611f86d50e5a) (w 0x12b208fc6df14b1 0x35f426e84c70886 0x74c04681b082bb 0xa620bac6a504ce))) (q (q (w 0x11f403286a90dba 0x1b840ba86a880cb 0x6de6df88e682eb 0x54298834f11d5) (w 0x1aa436e819483a7 0x41400a8d1f004e 0x6c20cac01d023e 0x248a0d8c21d0416)) (q (w 0x23ac48a888b000a 0x5418981d3069e 0x1144634005849a 0x41400a800511ce) (w 0x7408f8175012a 0x1afc0ea80930186 0x3e435284490936 0x160ca81b10646)))) (q (q (q (w 0x10c4232878f0455 0x1e0423c8b7310e6 0x6dc36682f10c7e 0x231c46a88e31192) (w 0x2cfa022c3db11ce 0x754002804509ae 0xc8c07c80930892 0x540ca86a50362)) (q (w 0x5d404a810508d2 0x47c032801d023e 0x41468f8027003a 0x97c3a44005802a) (w 0x745728004803b 0x293c15e84b0800b 0x1407884f31ad2 0x540828d1f004e))) (q (q (w 0x7602682e0800b 0x25f2022c4cf0251 0x14237801d0222 0x21c1e14005809a) (w 0x26ac02282250c12 0x26a41bd84cf113e 0x11604a8005002a 0x114032c267063d)) (q (w 0x135c03783c2808b 0x133c54989a1068e 0x8444d4804b044a 0x7cc00280151356) (w 0xc9a022c0450362 0x6ac0f680f9043a 0x2852022c045047e 0x14035404b8126))))) (q (q (q (q (w 0x170421d80a680d7 0x1e3c551816b02d2 0x169c439886d03fa 0x269431f8781013e) (w 0x227c24584690096 0x186c48980c30d9a 0x1af435f80270c02 0x6cc1338095008a)) (q (w 0x97c47a85310422 0xc7411f89a9002a 0x3e4072885503aa 0xc8c277800500d6) (w 0x7c46ef8468804f 0x1e044368aa3004e 0x25436682cb134a 0x1ac11f89a904ce))) (q (q (w 0x6a44d44005800a 0xc84013c23f04be 0x1400a8211133e 0x6c08a88e6808b) (w 0xabc565885c8097 0x732035c2b7155e 0x17040ec806f87aa 0x1acc48b86a10b86)) (q (w 0x245444586010b4e 0x16fc5618ab9022a 0xd843de80879546 0x219c43687cb1466) (w 0xc341c782ef0d9a 0x6c1a18015012a 0x2b0c4934093808a 0x8fc04988e7014f)))) (q (q (q (w 0x6c1a1832104ce 0x85c1914093808a 0x2b0c487811502a2 0x60c46441058126) (w 0x416022801b020a 0x24cc1e2803311bd 0x182431f8ddf18ca 0x1b34463886d1546)) (q (w 0x97c12d81f105de 0x48c190832311ce 0x5444188d5119e 0x1b3411940338036) (w 0x47e19181f10223 0x47c01a81510095 0xc8c133823f012a 0x1aa01ac2530642))) (q (q (w 0xd44be897b047e 0x8ca025c04d0066 0xd41338d0f0162 0x12e019804b0dd2) (w 0xadc55782af10ad 0x41401980350096 0x252019c0450126 0xc8c13381f10222)) (q (w 0x13403c88db0642 0xd6002846d000a 0x12e1ee8ac311b9 0xcc01a806b923a) (w 0x2622019c045000a 0x27b448e83dd03de 0x248a01ac033000a 0x41655a80939586)))))) (q (q (q (q (q (w 0xd400d87bd0066 0xac4f64035808a 0x4460f983228057 0x47e01980050056) (w 0x82c41381510229 0xd0c4bb8323043a 0xcc088803504a6 0xbd2019c11f008a)) (q (w 0xca400282690036 0x11600d81a8806b 0x29a088cab51411 0x21c43640a78686) (w 0x219c3e583611466 0xbbc1a186cd061a 0xd0c082838f002a 0x84400e872d014e))) (q (q (w 0x5c448e4087806a 0x1419480871586 0x84402880350422 0xd0c4644087806a) (w 0x1b8421a80dd014f 0x19410e8249003a 0x21c04a82670582 0xd41088033006a)) (q (w 0x13400c897c803b 0xd60dc875c8033 0x1d741c68b5b11fd 0xe640688591077e) (w 0x219c51981d501d2 0x14a4439878f0fbe 0x13ec35f8601167a 0x18fc01980c309fa)))) (q (q (q (w 0x1b343c0886f0f26 0x11e41ea85a7002a 0x21e1058065012a 0x221c45781b90675) (w 0x1f7c0748b73010e 0xdc31f825110e6 0x13f427d86bf0c02 0x30c55180150a52)) (q (w 0x1e0443688030066 0x82c03280950d9a 0x222c01a88ea810f 0x11e41ea808705e2) (w 0x94401b8b3d022a 0x14a427d86bf0c02 0xcc07480c3002a 0x21cc3c7863f03aa))) (q (q (w 0x1e4c4368aa31006 0x254366878110de 0x45201ac20b00ca 0x2dcc343839102ae) (w 0x18241df8189029a 0x6e429889c705e2 0x22ac4d888fd123a 0x1f7c3c78793006a)) (q (w 0x18fc3c0887310de 0x3a40618005002a 0x19404a86cd0066 0x2ac4fb40358416) (w 0x13f417881b910e6 0x27b4491890305de 0x19404a86cd006a 0x3a406180150416))))) (q (q (q (q (w 0x2fa01ac0050066 0xf2c21a84390d8a 0x2ad401a408790c6 0x30c0028015010e) (w 0xd601980dd01da 0x25dc043c63f142d 0x5343008ab5022a 0xefc4e386bf0726)) (q (w 0x1f7c3c7879309d2 0x13f4439886f12e6 0x19404a8d0f05de 0x243c0dc820b05e2) (w 0x225c4b488f110ae 0x84400c803512e2 0x4940618005002a 0xcc07680dd01d2))) (q (q (w 0x199c1d44035803a 0x17a40b48071006e 0x28cc3c48a21158e 0xfac1df87d50fae) (w 0x10e42d3838d0462 0x27ec2058335066e 0x22fc4e2812501b6 0xde30482f103aa)) (q (w 0xafc1ea835f10b1 0x5dc1c683590eba 0x208c1df81690a4e 0x202440187df0f1e) (w 0xdc2698473091e 0x75445f89c50186 0x44417881b90a56 0x19410880950032)))) (q (q (q (w 0x21740bd8907124e 0x5401a89f112f6 0x3740748125000a 0xd600e803301da) (w 0xd439680190421 0xd65618125003a 0x259c4b8801b119d 0x1b3427e8dc2806f)) (q (w 0xf7404a88dd11ce 0x30c00280150492 0x332c02240718066 0x54108899f1352) (w 0x6c14f40ab800a 0xf6c04340bf800a 0x5343f583c511c6 0x1e4c1df89c70726))) (q (q (w 0x21bc46f87df0f1e 0x1b3417784fd10e6 0x232417888d51106 0x2e421a40878372) (w 0x19437083ab043a 0x231c043809504b6 0x2374473807f1846 0xdc03880ab017e)) (q (w 0x30c00280150e5a 0x19601a801d0066 0x1403280e30421 0x4746664071806a) (w 0x2ae1e289a1010f 0xcd419b82cf002e 0x14ac0d98855016e 0x308c47a81cb043a)))))))) (q (q (q (q (q (q (q (w 0x9546658027063e 0x38c03880371356 0x5400e803500ca 0x5e01980c3000a) (w 0x40404c401d96d6 0x308c5b68363003e 0xcc03f86bb003a 0x76002801700f2)) (q (w 0x1c8c169835108b9 0x1c0c14389ab17c2 0x1fc54c84c50a12 0x1e401388a30066) (w 0x7400a8211000a 0x21c6004027802e 0x14ac0618027006b 0xcc03f88f50366))) (q (q (w 0x1e400e80150422 0x288a013c005002e 0x14ac0618027006a 0xcc03f88f50366) (w 0x844002801700f2 0x112013c015003a 0x5c03c803300fe 0x9c4d48211000a)) (q (w 0x123a002c015003a 0x123200ac4770192 0x23742948473100e 0x6c4f8401791ce) (w 0x14a4529401d91ce 0x9e18384010d9a 0x1162019c00500d9 0xd631f87811062)))) (q (q (q (w 0x1161ee8ac3118d 0x23d4022834911d5 0x21dc2948d6c80cb 0x23f400d88f480e3) (w 0x231a05cc46900ff 0x4d205cc0b9022a 0x231c545842d04e2 0x1994479829511e2)) (q (w 0xb450d8343069e 0x21b4059890911ea 0x377c41a8aa30f5a 0xb9c30481f90172) (w 0x14323804511d6 0x240a022c06500da 0x23f2032c045156a 0x231c47a801b0596))) (q (q (w 0x116022890300ca 0x196484804d11e9 0x13ec277807f118d 0x19402289071a2a) (w 0x1962b08c8e808b 0x39407c84330295 0x9844d5407f81e2 0x2fe53c820c8173)) (q (w 0x23a402183430031 0x6623789290172 0x3d205cc3e30665 0x11a2064c53501aa) (w 0x128c1ef40d190ee 0x180c31f80b481b7 0x3760758044816b 0x6600c8b7712c5))))) (q (q (q (q (w 0x28cc3c982270d15 0x19ac355886710de 0x64404e40e38c0e 0x31ac60b83bd0342) (w 0x90433585a70c06 0x2534200889f1226 0x1e4c068804d0086 0x21bc5198a6d1546)) (q (w 0x18fc156886710da 0x25343638ab5134a 0x267c00c804d0086 0x1b204ec019009a) (w 0x39609280d18422 0x4344d440eb809a 0x27400c804d01d6 0x64026899e81d7))) (q (q (w 0x2eb40618d1081eb 0x1eec56385c507a2 0x28c440887908e2 0x1004369830719ca) (w 0x1092051c5670b4e 0x23414482ff017a 0x153429e87db0536 0x25fc0b1826f0aa2)) (q (w 0x268424b80b30146 0x259c02c8a3700c6 0xf6c0fd84011352 0x3d419f85bf04a6) (w 0x64026809d01d6 0x3d423480190cd6 0x26a4041822480b3 0x27402c8019009a)))) (q (q (q (w 0x49406880f509e6 0x253a02cc019009a 0x1b1c323819301c6 0x2ad4112406385ce) (w 0x2760268042811b 0x244a051c1c90089 0x31a4026806901b6 0x88404e806d03fe)) (q (w 0xf7a034c08d0032 0x128c6d382d7090e 0x3540518140817b 0x814109831b087e) (w 0x186c02f80bd03e2 0x134182833f1226 0x21cc3dd84a300b2 0x2f60468019055a))) (q (q (w 0x11cc16f856f0181 0x180c3358c6b182e 0x13406d80090b4e 0x64363840100b2) (w 0x306536808d0c7e 0x119a06ac32510a9 0x259c060891310ee 0x21bc5518793017a)) (q (w 0x227c156886710da 0x128c04e806d009a 0x26a400c808d00d2 0x116a034c019009a) (w 0x1a1c2b581a108ca 0xfc6358c171656 0x180c33583bd10ee 0x2a8c3c981150b4e)))))) (q (q (q (q (q (w 0x21b44378a3314da 0x1b1c31f819310ce 0x1b420080690442 0x16400c804d013a) (w 0x1d443f34069811a 0x29940e683ed1492 0x180c2d386ab1466 0x27442780a8813b)) (q (w 0x9442e0820103ea 0x180c2d383bd113a 0x11940c0409d8cd6 0x29940d08b2b07da) (w 0x20ac5518a3310a6 0x2a630185a70d56 0x33940548aeb0139 0x1aac389856b0e2a))) (q (q (w 0x26bc6a4409d8cd6 0x17141e0858b009e 0x19ac30185a70d56 0x162c532404f8ad6) (w 0x7ec027882b1466 0x2541ce839f02be 0x27431a86410406 0x694672804d035e)) (q (w 0x19ac35587150e26 0x13c5b188ae809f 0x13e0d7866b19ca 0x2760d78b631341) (w 0x146c44e8317091d 0xa1404a85f50406 0xe6c3508045060e 0xef404e847309a6)))) (q (q (q (w 0x21e443d8a21158e 0x1aac02681af009e 0x13409280d10b4e 0xfb4269871a809f) (w 0x26bc22b87e7031a 0x299409d838b07ca 0x118c1178a3314da 0x20ac01e82dd05da)) (q (w 0xef412180ff06ba 0xf633586030d56 0x1f9c2ca84d307d9 0x15ac22b83e5030e) (w 0x2cac4d7846508c6 0xfc532813b0562 0x28cc536882510a6 0xb1441588331546))) (q (q (w 0x180c2d386ab113a 0x424047409d8cd6 0x11ac06587ff045e 0x159c2698d3707a6) (w 0xfc04e81f50402 0x180c335813b0b4e 0x1a645b182f90d56 0x1aac01e81630a36)) (q (w 0x1b3c36881af0406 0x1b4c04a804300da 0x13402c8069009e 0x32a01fc08d0032) (w 0x1f423581650b12 0xf943d882f700f6 0x2cac34383d308ca 0x213c43d82510b82))))) (q (q (q (q (w 0x28cc41d8a21158e 0x8040fa803f1072 0x58c28d809d03f6 0x1b40d78203007a) (w 0x1b4c36880950086 0x164026804f0d9e 0x180c2d386ab00d2 0x121400c866b011a)) (q (w 0x39201ec30300d2 0x134034803d035e 0x2b2c464403d8032 0x244c026801b0032) (w 0x13e29486f2807f 0x184145844d18ed 0x70c0b5836f06da 0x1cac061843503b6))) (q (q (w 0x1b841c683230272 0x6e413984c1077e 0x21cc3c787df02c2 0xbac49386470de6) (w 0x244c0268019000a 0x3a41914059899a 0x7c41e88059008a 0x19942d38ddf0b82)) (q (w 0x1a1c491810b08c2 0x45430086170d1a 0x6c17588c91572 0x21bc55187931226) (w 0x122c29486f310da 0x1401f89270c8e 0x640b388c880b3 0xf2034c04d0036)))) (q (q (q (w 0x1a4489407b82ce 0x1274607405980b2 0x12b425581730132 0xd5413980f700b6) (w 0x244c374804d0032 0x247423e84dd000a 0x2d1c0ae407d80b2 0x15f40e1844106de)) (q (w 0x1fac0c580a51646 0xe341b186650e56 0x1f7c3c983bf0d0e 0x6e416c887310de) (w 0x2a4c60784950c02 0x1432386e905d6 0x1aa41b9875509ba 0x1b8402c891d08fa))) (q (q (w 0x13400c807d012a 0x68c0ef407d9226 0x95c17481790856 0xe40cd81e90552) (w 0x1b8458c83ab04fe 0x247404c805b04e6 0x13400c800500b2 0xe603e86e91226)) (q (w 0x21b45518ddf06c5 0x1d546b482d903e2 0x640b3800506aa 0xe400389231572) (w 0x244c0268059123a 0x27c0f88d6880b7 0x16c04a86cd06c6 0xe455c80071246))))))) (q (q (q (q (q (q (w 0x249a003c059123a 0x13400c8007056a 0x1e02c891d1226 0xe600c804d1225) (w 0x248c00687030e5a 0x18cc3238643124e 0x11f402e8a92801b 0x32940f381e30a3a)) (q (w 0x295c190831f00fe 0x289c01c89130132 0x2b2c00c4039800e 0xe401f891c80b3) (w 0x185c1ab8922807f 0x21b455181151572 0xfc49385290de6 0x244c00d80691192))) (q (q (w 0x24740038005001a 0x3dc02240078072 0x249c6ef8922801b 0xfe06389a08073) (w 0x16e2d4863b0b85 0x46a02ecca50075 0x1a619983350496 0x26a203ec2450a39)) (q (w 0x14fc022401d803a 0xf440618a5e80ff 0x238a046c5db0646 0x2c414a408f8c12) (w 0x1cd40b7863d04f2 0xf643f187e50826 0x30c06985690862 0x29c42cd852100da)))) (q (q (q (w 0xe6c246848f002a 0x21c43d68803104a 0x6e416c887310da 0x1a8200ac52908e6) (w 0x1a8204ec6b5061a 0x29620086cd060e 0xa52054c17f0089 0xc3c49981e104b2)) (q (w 0x2c60fc85ab04ee 0xf1c02f82d1081d 0x248c27d861b0012 0x58419e834912ee) (w 0x306561802a817b 0x4543238601142d 0xefc0c880051572 0x2574060892305e2))) (q (q (w 0x2a445388461017a 0x75c3eb882110a2 0x14c445b89bd032e 0x26940dc802b13da) (w 0x144aa806c817b 0x2b0c48e40c1824a 0x2374002806d081a 0x236c35e40c18182)) (q (w 0x51a063c4fb009a 0x7bc1ef40cb869e 0x32e065891d07ba 0x2a7c20681451239) (w 0x843f740d1809a 0x31c05a851f05b2 0x255407f868d0cce 0x21b4429829701a2))))) (q (q (q (q (w 0xef441a8aa30f5a 0x190c14989b103fe 0x27b406586030182 0x25415181bc8043) (w 0x2a8c366897110da 0x190c33d81310686 0x1cb44ab80cb13da 0x1e446d8019092a)) (q (w 0x1ac060804d0042 0xd3c55a88dc8043 0x86025891d0042 0x112025c3730089) (w 0xa041b7406b84c6 0x306396801880f3 0x2552063c2b50031 0x844cf40cb956a))) (q (q (w 0x34e0e0815881a3 0xf206dc2090079 0x13940a4403d81f6 0x39602081e481c7) (w 0x88a075c609046d 0x134c03240f58c12 0x600d800080cb 0xb2033c63700cd)) (q (w 0x1ad4083402d8c06 0x3e6370801881ef 0x6207dc3ab0031 0xec400c40ff8766) (w 0x4161d780188203 0x62083c3ad0031 0x1c9c00c4109892a 0x43639180188217)))) (q (q (q (w 0x11200cc72b0031 0x5b4022411182aa 0x4762a780448237 0x112039c0730089) (w 0x38402240e981d2 0x47e1c0804481c3 0x112094c1c70089 0x39c02240f381e6)) (q (w 0x1160b9804481cf 0x73a09ac16102b5 0x58407e413b82c2 0x5060b084c681fb) (w 0x7420a2c1610989 0x584139414782c2 0x52e08080908293 0x42e086824f0215))) (q (q (w 0x140598aad1349 0x122412e80bf0912 0x5363f589a4817f 0x2fc5c18d330f19) (w 0x2cc4d241518592 0x544489821b076e 0x10c1648321063e 0x345c4304151800a)) (q (w 0x26a408f83750276 0x1394560891300c6 0x10c2458997113e 0x18e0a880bf000a) (w 0x1b4c2ca8a9719c9 0x47c03a852b0366 0x26842b384b51352 0x1364335815100c6)))))) (q (q (q (q (q (w 0x350a031c211017e 0x6cc295847309b2 0x1d610880cd017e 0x10ac31181450e01) (w 0x157c086810b0842 0x288c602811f00ea 0x1d603180bf0916 0x26c13d86670edd)) (q (w 0x2c94489409b882e 0x42a086c6070217 0x10c44d2810d19b2 0x136424686cd07a6) (w 0x200c66380c30a52 0x11cc323804f10da 0x49c38d410b9342 0x42c04d80650ac2))) (q (q (w 0x331c062848d019e 0x8bc40188250d9a 0x21b443788710102 0x14a4027800110ce) (w 0x227c03a89a90c8e 0x84405f84d9000a 0x1d64d0847307f2 0x21b4551867b0299)) (q (w 0x30144d48647009e 0x1394560891316da 0x18c05f800500ea 0x7c416d89a480eb) (w 0xc8418f87eb0186 0x1d410880bf09b2 0x26e0318c051352 0x26c069c21f01a5)))) (q (q (q (w 0x94c03a82110086 0x26c5b680d28137 0x1d4108804304a6 0x3cc07088548137) (w 0x26a4000832101a7 0x244c5628d4d180a 0x2fc03180750136 0x1d622e80638422)) (q (w 0x2ec00081331351 0xee406988550912 0xc40318211041e 0xfc204dc321063e) (w 0xc41148855016e 0xc41e284068063 0xc84164831f0136 0xc603180050086))) (q (q (w 0x119c4d084fd0911 0x2044d486cd078a 0x4c00580fd191a 0x30c03180430916) (w 0x21c55b400b8062 0x2684000852b0366 0x1d41e284670912 0x844061800b01a6)) (q (w 0x2ac602400b80c6 0x429581b31352 0x4e10880cd00c6 0x4c03ac48908cd) (w 0x14c489401380c6 0x227c2448a7907be 0x3da029c005132e 0x21e239809d0b56))))) (q (q (q (q (w 0x158416b81f10829 0xfac1fd84b704da 0x1f408183cf010a 0x259c19183f1048a) (w 0x123406783d3010e 0xf144d0847309fa 0x265c44f891307be 0x1b3400586430086)) (q (w 0x21cc3d68867045e 0x13641b1886d1006 0x20402981bb0a52 0x209410889a900c6) (w 0x14025812110e2 0xc40098c8d134a 0x8f439a87588017 0x7e42fd893314ba))) (q (q (w 0x31400582a70c12 0x14c26c85290376 0x18c1088997113e 0x26a404086cd0c86) (w 0x2a8c40188730f5a 0x484438882510da 0x32344d280050096 0x18c22e80310026)) (q (w 0x2c03182f28017 0xbe37f802e8027 0xeec10c86fd00ed 0x14c017800e80a7) (w 0x4ec00089a906ea 0xc410880430916 0x600980630016 0x2ba414a843b0259)))) (q (q (q (w 0x33c1e8843703e2 0x268423984fd091a 0x227c48982a7078a 0x1b340058063132e) (w 0x31443987ad0102 0x1364294886d1006 0x13c43888250376 0x32344d480050c8e)) (q (w 0x4c10880310002 0x3c10c808c801f 0x191c027886d1006 0x13640008c8d1352) (w 0x2c1ad80410026 0x1410880630062 0x11bc1a689128003 0x50a005c001129a))) (q (q (w 0xa92007c05501ce 0x44c1b388550202 0x442028403021e 0x4e2c08143027a) (w 0xbe00584d511a5 0xd8c061819d01a9 0x1a7c536800f0636 0xab401a8867036a)) (q (w 0x128c2008c690f6e 0x3240518a790d8e 0x6bc4d4863f03f6 0x1824000894d005e) (w 0x2c469846f1226 0x2c5b588d2805f 0xc6000894d035e 0xc44d4863f00e1))))))))) (q (q (q (q (q (q (q (w 0x11bc4898001129a 0x454469402f805e 0x2692005c02f0016 0x244c6cf800b156a) (w 0x2e000894d08de 0xbe00582cb01a1 0xc60058ae501a1 0x344129803d18e9)) (q (w 0xc448940358016 0x13bc0684035806a 0x301435e803d8016 0xa0c3d18c9a8083) (w 0x14e27780828087 0x344277819f0009 0x11a44d280410016 0x344029800b01a2))) (q (q (w 0xd44a640418016 0x3ec00c40358082 0x3411a401981f2 0x342020c0d705b2) (w 0x29e2029c00b08d2 0x2a8c43686bd0082 0xbc4d28bc90166 0x26a400580d100a6)) (q (w 0x974002803d006a 0x15657b8041807a 0x30c08d80ef0025 0xdbc28d853118ea) (w 0x29e41f186f3016a 0x1afc35e84190666 0x25fc07c805501f6 0xf400580d11436)))) (q (q (q (w 0x2bac551886d03f6 0x18fc020894d1226 0x25a005c0351352 0x2c363808b0cd6) (w 0x2a8c536886d10a6 0x227c4898aeb1056 0x180c020894d0802 0xc401a89a90c7e)) (q (w 0x4e09a836e8017 0x2e005802f1349 0x14a017c07f157d 0x6c010400b8016) (w 0xd611c83688063 0xdaa01ecb5b13f5 0xaa020c06b0222 0xd2006c0e9001a))) (q (q (w 0x10201ac0f9020e 0x238a020c0f9020a 0x40465240539586 0x3c0a182291506) (w 0x1024080805c80ab 0x15409481370122 0x2840088cd908c2 0xd0c4bb80490b02)) (q (w 0xc491811509f6 0x1402b8323024a 0xc8408f8a090d9a 0xc4c11d8095001a) (w 0x40403440038586 0x3a006c1290122 0x289c27880ef008a 0xe56180028023))))) (q (q (q (q (w 0xae0018ae50055 0x248c001834f11c5 0x3ec19a40038056 0x134c05e8a088057) (w 0x2dac01080c30182 0xc6528d690646 0x52010c04d00f6 0x11626989bd116e)) (q (w 0xa5452c82710025 0x27b43d684f319e6 0xb6402280f910e6 0x16450481490c8e) (w 0x4e419081f10076 0x44c010882701da 0xefc1c68335021e 0x134001807b0372))) (q (q (w 0x248a009c00505d6 0x86471834f003e 0x16450440138026 0x28e4010807b05b2) (w 0xc00280130fae 0x34cc4914013809a 0xc7a010c8e3069e 0x3040a480ed053a)) (q (w 0x36c5a880570b02 0x8400484e916c6 0xc002801313ee 0xd0c0494003809a) (w 0x238a004c00312ee 0x269400180090382 0x47403980a88007 0x248c1a580528013)))) (q (q (q (w 0x2694001895d0692 0x4e1a4806c8007 0x2432010c0f301bd 0xca022c34b000e) (w 0x832019c00b0692 0x3fc5f140538212 0x10401a809080b3 0x12c1b4403580d6)) (q (w 0x37a408a404181f2 0xd0c4bd852908ea 0x14003805d83f2 0xc0da800b0132) (w 0x5f2031c0d100a6 0x3ec00c836f16b6 0x1594196406981f2 0x1cec0ee822d029e))) (q (q (w 0x19c44248847109a 0x1c62fd8b3d01d6 0x21b4551867b0229 0x14c324852908ea) (w 0x182403840738006 0x19ec437879310e2 0x21b455188670162 0x1eb414a827504f6)) (q (w 0xb8c294847510e6 0x10a038c1f90c92 0x1c4499805b0576 0x1cc441808f01d6) (w 0x1e4c14a867b0b8e 0x21b443787ad1546 0x14a4324847510e6 0x7e417180d100a6)))))) (q (q (q (q (q (w 0x10e001800b0066 0x16e13280b900d1 0x1de0488a830159 0x46442e8149001d) (w 0x1dc08082d5048e 0xa5c14a806104e2 0x214c07a846100b6 0x199441a8aa30f5a)) (q (w 0x13ec08a802d0572 0x12402b82ab0c86 0xb8c0fc8043003a 0xc02980130066) (w 0x119a007c0630016 0x40409740438072 0x10a02ccb5b00b2 0x247c26984730c72))) (q (q (w 0x13c4368aa300b2 0x1c036891709f6 0x18c00789271192 0x262007c0d100a6) (w 0x6d4000800500ba 0x606880530006 0x25201ac1290069 0x4ec441804100e2)) (q (w 0x171c1c6827100e6 0x1eb455183bf052a 0x11d4439886d0fbe 0x34402985290c92) (w 0x7e4171800f034e 0xc0058013000a 0xe34032803c8083 0x118c1df839308a2)))) (q (q (q (w 0x16c07a8b3d012a 0x19b43ef882510a6 0x20cc55186650cce 0x45415c802d106a) (w 0x22fc4e286090c86 0xb8c0fc8041003a 0x40058013000a 0x69c00180d100a6)) (q (w 0x1c0da4001801e 0xd41cd891e807b 0x7d4037404181b6 0xf6c6ef8479004e) (w 0x252013c0030b4e 0x4541de80270082 0x21b451988031546 0x1b448b804f10ce))) (q (q (w 0x222c48a80530006 0x232401e8007124e 0x6068800f0002 0xb62007c0130015) (w 0x2a8c025802790da 0x11a4098867b1a1e 0xd0c0198a270c92 0x2c02980030002)) (q (w 0xce0058099001e 0xdbc023826b0269 0xa5433d827100d2 0x21cc43687ad1546) (w 0x12c199853108ea 0x192417180f901f6 0x1062788054807b 0x5243668131001a))))) (q (q (q (q (w 0x1402b803d012a 0xc8402480530006 0x3c419181f10016 0x3600780330002) (w 0x1b34551802702a5 0x192423481310cf6 0x34189848b000a 0x40298003001e)) (q (w 0x4a40a58ca4801b 0xc8c00880410452 0x3e0d6804901e2 0x4d4210808900f1) (w 0x50c23f8141028e 0xec01484ad0962 0x3e41328ca50452 0x124191800f0292))) (q (q (w 0x289c2798057035a 0x4c0788053000a 0x3447380010016 0xd40048c76801b) (w 0x1ac06e80fb051e 0x3e01c83628013 0x247c0df8117027d 0x4646484f30916)) (q (w 0x169c05284710255 0x25450d886d06c6 0x6d455c86010012 0x249c48b890d0006) (w 0x232427980dd005e 0xaa004c001001a 0x1b3404a80190332 0xb404f84b30cca)))) (q (q (q (w 0x6d455c84690022 0x374017800903fe 0x243400580530006 0x249c00088c909e6) (w 0xf8c0e24001801a 0xccc00783630632 0x1e3c0dc80f901f6 0x243c55c886d1546)) (q (w 0x14c43798873067a 0x14c493890d122e 0x5ac21d875c8013 0x8040fa831908f2) (w 0x2454001800f06c6 0x1e3c0dc890d1116 0x2cf44368aa310e6 0x1bcc43787930c02))) (q (q (w 0x7fc49389170a62 0x2ae40048095001e 0x14c4379886d1546 0x232400189170002) (w 0x24340058053124e 0x60068007001a 0xe000834f0015 0x400180451225)) (q (w 0xe07080208003 0x45b581230131 0x2600080c10016 0x2c00d80c701a1) (w 0x623780090002 0x260c285690e35 0x4006c04d0015 0x2007c5bf0003))))))) (q (q (q (q (w 0x2c9400040118fd6 0x661d080008027 0x2010cab50001 0x8540004027831e) (w 0xae16580008053 0x2016c0e50001 0x3c00a40018196 0x6000806c801f)) (q (w 0xc0694015800a 0x18cc32380288007 0x9e02f80268053 0x91400980191885) (w 0x3841904013804e 0x2c02880368033 0x362013c11508d2 0xa545c7802304ee))) (q (q (w 0x1eb44018095052e 0x21cc436804b03e2 0x13c05780190646 0x5c00188d51106) (w 0x6c06f802908e6 0x34400e803f080e 0x45401680110016 0x1afc24484d10626)) (q (w 0x4c00382e706c6 0x40028469004e 0x134400780e28007 0x220c46a83630d7e) (w 0x34400a800b0036 0x11a408a801d0006 0x30435d400380ea 0xe1b18003001a)))) (q (q (q (w 0x123c012867908a9 0x5c44d8009052e 0xfc1fa81f108e6 0x118c33680110646) (w 0x181c0fb80670d0e 0x2354000801f1192 0x8bc37482eb1106 0x200c43987ad10ce)) (q (w 0x5dc437879310da 0x191c0278871104a 0xc40688529002a 0x6001800b0056) (w 0x11cc001c011007d 0x200c00080c3171e 0x54323804f10da 0xda000c02b01a2))) (q (w 0x3040918d4d014e 0x2c0158031001a 0x42698002800b 0xac0688005003a) (w 0x10800d00a6 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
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
  intro h28 h30 h56 h58 h64 h89 h92 h96 h100 h122 h123 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478316 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3708,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z884,Z4148,Z884,Z884⟩,(R u100 Z1859 100),Z2647⟩,⟨⟨(R u7 Z316 7),Z3886,(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z1046 u5 5),(R u121 Z2100 121),(R u56 Z2875 56)⟩,⟨⟨Z491,Z3973,Z491,Z491⟩,(R (R Z1233 u96 96) u120 120),(R u37 Z2287 37),(R Z3205 u122 122)⟩,⟨⟨Z705,Z4051,Z705,Z705⟩,Z1545,Z2432,Z3439⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3759,(R u1 Z40 1),(R u1 Z40 1)⟩,Z909,(R u101 Z1892 101),Z2722⟩,⟨⟨(R u71 Z365 71),(R Z3910 u96 96),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1120,Z2152,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z541,Z3992,Z541,Z541⟩,(R (R (R Z1337 u89 89) u92 92) u122 122),Z2333,Z3247⟩,⟨⟨(R u71 Z748 71),(R Z4071 u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1569,Z2481,Z3515⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3792,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z947,(R u101 Z1934 101),(R u56 Z2765 56)⟩,⟨⟨(R Z436 u89 89),Z3936,(R Z436 u89 89),(R Z436 u89 89)⟩,(R u7 Z1149 7),Z2200,(R u124 (R (R Z3103 u92 92) u123 123) 124)⟩,⟨⟨(R Z597 u92 92),Z4011,(R Z597 u92 92),(R Z597 u92 92)⟩,(R u28 Z1397 28),Z2365,Z3324⟩,⟨⟨Z785,Z4093,Z785,Z785⟩,(R u37 (R u1 Z1666 1) 37),(R Z2562 u58 58),Z3581⟩⟩,⟨⟨⟨Z247,Z3861,Z247,Z247⟩,Z999,Z2011,(R Z2802 u120 120)⟩,⟨⟨Z472,Z3953,Z472,Z472⟩,(R u56 Z1191 56),(R u124 Z2255 124),(R u121 Z3144 121)⟩,⟨⟨Z652,Z4032,Z652,Z652⟩,(R Z1469 u30 30),Z2383,Z3380⟩,⟨⟨Z833,Z4128,Z833,Z833⟩,(R u100 Z1753 100),Z2594,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3715,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z894,Z4156,Z894,Z894⟩,(R u100 Z1866 100),(R u56 Z2660 56)⟩,⟨⟨(R u71 Z321 71),Z3898,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1058,Z2112,(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z509,Z3979,Z509,Z509⟩,(R u57 Z1244 57),(R u101 Z2304 101),(R Z3210 u122 122)⟩,⟨⟨(R u7 Z719 7),Z4056,(R u7 Z719 7),(R u7 Z719 7)⟩,(R Z1550 u96 96),Z2440,Z3452⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3764,(R u65 Z64 65),(R u65 Z64 65)⟩,Z913,(R u101 Z1899 101),(R u101 Z2738 101)⟩,⟨⟨(R u71 Z369 71),Z3920,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1126,(R Z2164 u122 122),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123)⟩,⟨⟨(R u28 Z549 28),Z3998,(R u28 Z549 28),(R u28 Z549 28)⟩,Z1341,Z2341,(R Z3262 u123 123)⟩,⟨⟨Z759,(R Z4077 u96 96),Z759,Z759⟩,Z1591,(R u57 Z2493 57),Z3528⟩⟩,⟨⟨⟨Z141,Z3821,Z141,Z141⟩,Z958,(R u101 Z1940 101),Z2771⟩,⟨⟨Z447,Z3940,Z447,Z447⟩,(R u71 Z1167 71),(R Z2219 u123 123),(R u57 Z3110 57)⟩,⟨⟨Z605,Z4017,Z605,Z605⟩,(R u28 Z1405 28),Z2370,Z3331⟩,⟨⟨Z797,Z4101,Z797,Z797⟩,(R u101 (R u65 Z1692 65) 101),(R Z2567 u58 58),Z3587⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3874,(R Z269 u5 5),(R Z269 u5 5)⟩,(R Z1018 u92 92),(R u100 Z2048 100),(R u56 Z2808 56)⟩,⟨⟨Z478,Z3959,Z478,Z478⟩,Z1196,(R u124 Z2259 124),Z3158⟩,⟨⟨(R Z675 u30 30),Z4036,(R Z675 u30 30),(R Z675 u30 30)⟩,(R Z1495 u89 89),Z2389,Z3386⟩,⟨⟨(R u65 Z849 65),Z4132,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1763,Z2617,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3722,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z901,Z4167,Z901,Z901⟩,(R u100 Z1870 100),(R u124 (R u100 Z2681 100) 124)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3902,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1075 u69 69),(R Z2141 u58 58),(R u57 Z2920 57)⟩,⟨⟨Z523,Z3983,Z523,Z523⟩,(R u57 Z1254 57),(R u101 Z2316 101),Z3231⟩,⟨⟨(R u7 Z725 7),Z4060,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1555,Z2453,Z3465⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3780,(R u65 Z69 65),(R u65 Z69 65)⟩,Z917,(R u37 Z1906 37),Z2748⟩,⟨⟨(R u1 Z398 1),Z3924,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u7 Z1135 7),(R Z2169 u122 122),(R u57 Z3013 57)⟩,⟨⟨Z573,(R Z4002 u96 96),Z573,Z573⟩,(R (R Z1388 u89 89) u92 92),Z2345,(R u124 Z3302 124)⟩,⟨⟨Z770,Z4085,Z770,Z770⟩,Z1597,(R u121 Z2516 121),Z3546⟩⟩,⟨⟨⟨Z179,Z3827,Z179,Z179⟩,Z968,(R u37 (R u7 Z1962 7) 37),Z2786⟩,⟨⟨Z456,Z3944,Z456,Z456⟩,(R u71 Z1174 71),Z2223,(R u57 Z3117 57)⟩,⟨⟨(R Z621 u5 5),Z4021,(R Z621 u5 5),(R Z621 u5 5)⟩,(R (R u28 Z1416 28) u60 60),Z2374,Z3339⟩,⟨⟨(R Z808 u96 96),Z4116,(R Z808 u96 96),(R Z808 u96 96)⟩,Z1712,Z2577,Z3612⟩⟩,⟨⟨⟨Z290,Z3878,Z290,Z290⟩,Z1023,Z2064,Z2832⟩,⟨⟨Z482,Z3963,Z482,Z482⟩,(R u56 Z1200 56),(R u100 Z2264 100),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z685,Z4041,Z685,Z685⟩,Z1531,Z2406,Z3408⟩,⟨⟨Z864,Z4138,Z864,Z864⟩,(R u100 Z1799 100),Z2630,Z3663⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3752,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z905,(R u37 (R Z1888 u5 5) 37),(R u124 Z2688 124)⟩,⟨⟨(R u7 Z341 7),Z3906,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1107,Z2145,(R u57 Z2924 57)⟩,⟨⟨Z531,Z3988,Z531,Z531⟩,(R u28 Z1302 28),Z2325,(R Z3235 u64 64)⟩,⟨⟨(R u71 Z740 71),(R Z4066 u96 96),(R u71 Z740 71),(R u71 Z740 71)⟩,Z1562,(R Z2460 u64 64),Z3501⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3786,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z935,(R u37 Z1910 37),(R u56 Z2757 56)⟩,⟨⟨(R u65 Z418 65),Z3928,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u7 Z1143 7),Z2193,(R u124 (R (R Z3099 u122 122) u123 123) 124)⟩,⟨⟨(R Z593 u92 92),Z4007,(R Z593 u92 92),(R Z593 u92 92)⟩,(R (R Z1392 u92 92) u123 123),Z2356,Z3319⟩,⟨⟨Z774,Z4089,Z774,Z774⟩,(R u28 Z1611 28),(R u121 Z2529 121),Z3569⟩⟩,⟨⟨⟨Z184,Z3833,Z184,Z184⟩,Z977,(R u101 (R u71 Z1988 71) 101),Z2798⟩,⟨⟨Z461,Z3949,Z461,Z461⟩,Z1183,Z2236,(R u121 Z3137 121)⟩,⟨⟨Z635,Z4026,Z635,Z635⟩,Z1459,Z2379,Z3372⟩,⟨⟨(R u1 Z817 1),Z4120,(R u1 Z817 1),(R u1 Z817 1)⟩,(R Z1735 u36 36),(R Z2589 u122 122),Z3616⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3882,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1030,(R u57 Z2076 57),(R Z2857 u120 120)⟩,⟨⟨Z486,Z3969,Z486,Z486⟩,Z1209,(R u124 Z2268 124),Z3192⟩,⟨⟨Z700,Z4045,Z700,Z700⟩,Z1535,Z2418,Z3427⟩,⟨⟨Z877,Z4142,Z877,Z877⟩,(R u100 Z1848 100),(R Z2642 u123 123),Z3689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3710,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z885,Z4151,Z885,Z885⟩,(R u100 Z1860 100),(R u56 Z2648 56)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3895,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1049 u5 5),(R u121 Z2102 121),(R u56 Z2878 56)⟩,⟨⟨Z493,Z3974,Z493,Z493⟩,(R (R Z1234 u96 96) u120 120),(R u37 Z2291 37),(R Z3206 u122 122)⟩,⟨⟨(R u7 Z707 7),Z4052,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1546,Z2434,Z3443⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3760,(R u1 Z42 1),(R u1 Z42 1)⟩,Z910,(R u101 Z1895 101),(R u101 Z2729 101)⟩,⟨⟨(R u71 Z366 71),Z3914,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1121,Z2154,(R u121 Z2939 121)⟩,⟨⟨Z545,Z3993,Z545,Z545⟩,(R (R (R Z1338 u89 89) u92 92) u122 122),Z2335,(R Z3258 u123 123)⟩,⟨⟨(R u71 Z749 71),(R Z4072 u96 96),(R u71 Z749 71),(R u71 Z749 71)⟩,Z1574,Z2483,Z3519⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3801,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z948,(R u101 Z1936 101),(R u56 Z2766 56)⟩,⟨⟨Z440,Z3937,Z440,Z440⟩,(R u71 Z1161 71),Z2203,(R u124 (R (R Z3104 u92 92) u122 122) 124)⟩,⟨⟨(R Z598 u92 92),Z4012,(R Z598 u92 92),(R Z598 u92 92)⟩,(R u28 Z1399 28),Z2366,Z3325⟩,⟨⟨Z788,Z4094,Z788,Z788⟩,(R u37 (R u1 Z1672 1) 37),(R Z2563 u58 58),Z3582⟩⟩,⟨⟨⟨Z261,Z3866,Z261,Z261⟩,Z1000,(R u56 Z2025 56),(R Z2805 u120 120)⟩,⟨⟨Z473,Z3954,Z473,Z473⟩,Z1193,Z2256,(R u121 Z3149 121)⟩,⟨⟨Z654,Z4033,Z654,Z654⟩,(R Z1470 u30 30),Z2385,Z3382⟩,⟨⟨(R u65 Z840 65),Z4129,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u100 Z1754 100),Z2597,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3716,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z895,Z4157,Z895,Z895⟩,(R u100 Z1867 100),(R u124 Z2675 124)⟩,⟨⟨(R u71 Z330 71),Z3899,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1067,Z2117,(R (R u56 Z2884 56) u64 64)⟩,⟨⟨Z512,Z3980,Z512,Z512⟩,(R u57 Z1245 57),(R u101 Z2310 101),Z3211⟩,⟨⟨(R u7 Z720 7),Z4057,(R u7 Z720 7),(R u7 Z720 7)⟩,(R Z1552 u96 96),Z2444,Z3454⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3775,(R u65 Z65 65),(R u65 Z65 65)⟩,Z914,(R u101 Z1901 101),(R u101 Z2740 101)⟩,⟨⟨(R u71 Z370 71),Z3921,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1127,(R Z2166 u122 122),(R u57 Z3010 57)⟩,⟨⟨(R u28 Z552 28),Z3999,(R u28 Z552 28),(R u28 Z552 28)⟩,(R u28 Z1347 28),Z2342,(R Z3263 u123 123)⟩,⟨⟨Z761,(R Z4078 u96 96),Z761,Z761⟩,Z1592,(R u57 Z2497 57),Z3531⟩⟩,⟨⟨⟨Z158,Z3823,Z158,Z158⟩,Z961,(R u101 Z1941 101),Z2772⟩,⟨⟨Z450,Z3941,Z450,Z450⟩,(R u71 Z1169 71),(R Z2220 u123 123),(R u57 Z3111 57)⟩,⟨⟨Z606,Z4018,Z606,Z606⟩,(R u28 Z1406 28),Z2371,Z3333⟩,⟨⟨Z799,Z4102,Z799,Z799⟩,(R u101 (R u65 Z1698 65) 101),Z2570,Z3589⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3875,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1020 u92 92),Z2052,(R u56 Z2811 56)⟩,⟨⟨Z479,Z3960,Z479,Z479⟩,(R u56 Z1197 56),(R u100 Z2260 100),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R Z678 u30 30),Z4037,(R Z678 u30 30),(R Z678 u30 30)⟩,(R Z1496 u89 89),Z2392,Z3388⟩,⟨⟨(R u65 Z853 65),Z4133,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1765,Z2618,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3724,(R u65 Z31 65),(R u65 Z31 65)⟩,Z902,(R u37 Z1873 37),(R u124 Z2682 124)⟩,⟨⟨Z334,Z3903,Z334,Z334⟩,Z1076,(R Z2142 u58 58),(R u57 Z2921 57)⟩,⟨⟨Z525,(R Z3984 u96 96),Z525,Z525⟩,Z1288,(R u101 Z2317 101),(R Z3232 u64 64)⟩,⟨⟨Z728,Z4063,Z728,Z728⟩,Z1556,(R Z2456 u64 64),Z3477⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3782,(R u65 Z70 65),(R u65 Z70 65)⟩,Z924,(R u37 Z1907 37),Z2753⟩,⟨⟨(R u1 Z404 1),Z3925,(R u1 Z404 1),(R u1 Z404 1)⟩,(R u7 Z1137 7),Z2170,(R u57 Z3014 57)⟩,⟨⟨Z574,Z4003,Z574,Z574⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2346,(R (R Z3314 u96 96) u120 120)⟩,⟨⟨Z771,Z4086,Z771,Z771⟩,Z1598,(R u121 Z2519 121),Z3563⟩⟩,⟨⟨⟨Z181,Z3828,Z181,Z181⟩,Z970,(R u37 (R u7 Z1971 7) 37),Z2788⟩,⟨⟨Z458,(R Z3945 u96 96),Z458,Z458⟩,(R u71 Z1175 71),Z2224,(R u57 Z3118 57)⟩,⟨⟨(R Z625 u5 5),Z4023,(R Z625 u5 5),(R Z625 u5 5)⟩,(R (R u28 Z1418 28) u60 60),Z2375,Z3351⟩,⟨⟨(R Z810 u96 96),Z4117,(R Z810 u96 96),(R Z810 u96 96)⟩,Z1729,Z2580,Z3613⟩⟩,⟨⟨⟨Z293,Z3879,Z293,Z293⟩,Z1024,(R u57 Z2067 57),Z2843⟩,⟨⟨Z483,Z3964,Z483,Z483⟩,(R u56 Z1201 56),(R u124 Z2265 124),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z694,Z4042,Z694,Z694⟩,Z1532,Z2408,Z3413⟩,⟨⟨Z868,Z4139,Z868,Z868⟩,Z1817,Z2633,Z3665⟩⟩⟩,⟨⟨⟨⟨Z35,Z3754,Z35,Z35⟩,Z906,(R u101 Z1889 101),(R u124 (R u100 Z2693 100) 124)⟩,⟨⟨(R u7 Z343 7),Z3907,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1113,Z2147,(R u57 Z2925 57)⟩,⟨⟨Z535,Z3989,Z535,Z535⟩,(R (R Z1313 u30 30) u58 58),Z2329,(R Z3236 u64 64)⟩,⟨⟨(R u71 Z742 71),(R Z4068 u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1563,(R Z2461 u64 64),Z3505⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3787,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z938,(R u37 Z1912 37),Z2760⟩,⟨⟨(R u65 Z422 65),Z3929,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u7 Z1145 7),Z2194,(R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124)⟩,⟨⟨Z594,Z4008,Z594,Z594⟩,(R (R Z1393 u89 89) u123 123),Z2359,Z3321⟩,⟨⟨Z776,Z4090,Z776,Z776⟩,(R u28 Z1612 28),(R u121 Z2532 121),Z3570⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3835,(R u100 Z185 100),(R u100 Z185 100)⟩,(R u28 Z981 28),(R u101 (R u71 Z1997 71) 101),Z2799⟩,⟨⟨Z467,Z3950,Z467,Z467⟩,Z1184,(R u100 Z2251 100),(R u121 Z3138 121)⟩,⟨⟨(R Z647 u69 69),Z4027,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1461,Z2380,Z3373⟩,⟨⟨(R u1 Z823 1),Z4121,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u100 Z1749 100),(R Z2591 u122 122),Z3617⟩⟩,⟨⟨⟨(R u7 Z312 7),Z3883,(R u7 Z312 7),(R u7 Z312 7)⟩,Z1032,(R u57 Z2080 57),(R u56 Z2862 56)⟩,⟨⟨Z487,Z3970,Z487,Z487⟩,Z1220,(R u124 (R u100 Z2269 100) 124),Z3198⟩,⟨⟨Z701,Z4048,Z701,Z701⟩,Z1536,Z2420,Z3433⟩,⟨⟨Z879,Z4145,Z879,Z879⟩,(R u100 Z1853 100),(R Z2644 u123 123),Z3692⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3712,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z891,Z4152,Z891,Z891⟩,(R u100 Z1863 100),Z2651⟩,⟨⟨(R u71 Z319 71),Z3896,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1051,(R u121 Z2106 121),(R (R u56 Z2880 56) u64 64)⟩,⟨⟨Z494,Z3975,Z494,Z494⟩,(R u57 Z1239 57),(R u37 Z2294 37),(R Z3207 u122 122)⟩,⟨⟨(R u7 Z710 7),Z4054,(R u7 Z710 7),(R u7 Z710 7)⟩,(R Z1548 u96 96),Z2435,Z3446⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3762,(R u1 Z44 1),(R u1 Z44 1)⟩,Z911,(R u101 Z1896 101),(R u101 Z2732 101)⟩,⟨⟨(R u71 Z367 71),Z3918,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1123,Z2156,(R u121 Z2940 121)⟩,⟨⟨Z546,Z3994,Z546,Z546⟩,(R (R Z1339 u89 89) u122 122),Z2339,(R Z3259 u123 123)⟩,⟨⟨(R u71 Z751 71),(R Z4073 u96 96),(R u71 Z751 71),(R u71 Z751 71)⟩,Z1579,Z2488,Z3521⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3806,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z952,(R u101 Z1937 101),(R u56 Z2767 56)⟩,⟨⟨Z444,Z3938,Z444,Z444⟩,(R u71 Z1163 71),Z2205,Z3105⟩,⟨⟨Z599,Z4015,Z599,Z599⟩,(R u28 Z1400 28),Z2367,Z3327⟩,⟨⟨Z791,Z4099,Z791,Z791⟩,(R u37 (R u1 Z1677 1) 37),(R Z2565 u58 58),Z3583⟩⟩,⟨⟨⟨Z264,Z3868,Z264,Z264⟩,Z1002,(R u56 Z2031 56),Z2806⟩,⟨⟨Z476,Z3955,Z476,Z476⟩,Z1194,(R u124 (R u100 Z2257 100) 124),(R u121 Z3150 121)⟩,⟨⟨Z656,Z4034,Z656,Z656⟩,(R Z1472 u30 30),Z2386,Z3384⟩,⟨⟨(R u65 Z843 65),Z4130,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1755,Z2615,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3718,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z897,Z4160,Z897,Z897⟩,(R u100 Z1868 100),(R u100 Z2676 100)⟩,⟨⟨(R u71 Z331 71),Z3900,(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1070 u69 69),(R Z2138 u58 58),(R (R u56 Z2885 56) u64 64)⟩,⟨⟨Z514,Z3981,Z514,Z514⟩,(R u57 Z1248 57),(R u101 Z2311 101),Z3225⟩,⟨⟨(R u7 Z722 7),Z4058,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1553,Z2446,Z3456⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3776,(R u65 Z66 65),(R u65 Z66 65)⟩,Z915,(R u101 (R Z1904 u69 69) 101),(R u101 Z2742 101)⟩,⟨⟨Z386,Z3922,Z386,Z386⟩,Z1128,(R Z2167 u122 122),(R u57 Z3011 57)⟩,⟨⟨(R u28 Z558 28),Z4000,(R u28 Z558 28),(R u28 Z558 28)⟩,(R u28 Z1349 28),Z2343,(R u124 Z3291 124)⟩,⟨⟨Z768,Z4083,Z768,Z768⟩,Z1594,(R u57 Z2499 57),Z3534⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3825,(R Z163 u36 36),(R Z163 u36 36)⟩,Z964,Z1957,Z2773⟩,⟨⟨Z453,Z3942,Z453,Z453⟩,(R u71 Z1171 71),(R Z2221 u123 123),(R u57 Z3112 57)⟩,⟨⟨Z609,(R Z4019 u96 96),Z609,Z609⟩,(R u28 Z1408 28),Z2372,Z3335⟩,⟨⟨Z802,Z4114,Z802,Z802⟩,(R u101 (R u65 Z1703 65) 101),Z2571,Z3596⟩⟩,⟨⟨⟨Z287,Z3876,Z287,Z287⟩,(R Z1021 u92 92),(R u100 Z2055 100),(R u56 Z2813 56)⟩,⟨⟨Z480,Z3961,Z480,Z480⟩,(R u56 Z1198 56),(R u124 Z2261 124),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z681,Z4039,Z681,Z681⟩,(R Z1498 u89 89),Z2394,Z3390⟩,⟨⟨(R u65 Z856 65),Z4134,(R u65 Z856 65),(R u65 Z856 65)⟩,(R Z1787 u36 36),Z2619,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3733,(R u65 Z32 65),(R u65 Z32 65)⟩,Z903,(R u37 Z1879 37),(R u100 Z2683 100)⟩,⟨⟨(R u7 Z335 7),Z3904,(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z1098 u30 30),(R Z2143 u58 58),(R u57 Z2922 57)⟩,⟨⟨Z526,Z3985,Z526,Z526⟩,(R u28 Z1291 28),(R u101 Z2320 101),(R Z3233 u64 64)⟩,⟨⟨(R u71 Z736 71),Z4064,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1557,(R Z2458 u64 64),Z3495⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3783,(R u65 Z71 65),(R u65 Z71 65)⟩,Z926,(R u37 Z1908 37),(R u56 Z2754 56)⟩,⟨⟨Z410,Z3926,Z410,Z410⟩,(R u7 Z1139 7),Z2191,(R u57 Z3015 57)⟩,⟨⟨Z576,Z4004,Z576,Z576⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2348,Z3317⟩,⟨⟨Z772,Z4087,Z772,Z772⟩,(R Z1603 u96 96),(R u121 Z2523 121),Z3566⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3829,(R u100 Z182 100),(R u100 Z182 100)⟩,Z971,(R u37 (R u7 Z1973 7) 37),Z2796⟩,⟨⟨Z459,Z3946,Z459,Z459⟩,Z1177,Z2227,(R u121 Z3132 121)⟩,⟨⟨Z628,Z4024,Z628,Z628⟩,Z1447,Z2377,Z3353⟩,⟨⟨Z811,Z4118,Z811,Z811⟩,Z1732,Z2583,Z3614⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3880,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1025,(R u57 Z2070 57),(R Z2855 u120 120)⟩,⟨⟨Z484,(R Z3965 u96 96),Z484,Z484⟩,(R u56 Z1202 56),(R u124 (R u100 Z2266 100) 124),Z3187⟩,⟨⟨Z697,Z4043,Z697,Z697⟩,Z1533,Z2414,Z3417⟩,⟨⟨Z873,Z4140,Z873,Z873⟩,(R u100 Z1846 100),Z2636,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3756,(R u1 Z38 1),(R u1 Z38 1)⟩,Z907,(R u101 Z1890 101),(R u37 Z2703 37)⟩,⟨⟨(R u7 Z344 7),Z3908,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1115,Z2148,(R u57 Z2926 57)⟩,⟨⟨Z538,Z3990,Z538,Z538⟩,Z1331,Z2330,Z3241⟩,⟨⟨(R u71 Z745 71),(R Z4069 u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1566,Z2462,Z3506⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3789,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z943,(R u37 Z1915 37),Z2762⟩,⟨⟨(R u65 Z424 65),Z3930,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u7 Z1146 7),Z2196,(R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124)⟩,⟨⟨(R Z595 u92 92),Z4009,(R Z595 u92 92),(R Z595 u92 92)⟩,(R u28 Z1395 28),Z2361,Z3322⟩,⟨⟨Z777,Z4091,Z777,Z777⟩,(R u28 Z1623 28),Z2537,Z3575⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3837,(R u100 Z186 100),(R u100 Z186 100)⟩,Z993,(R u101 (R u71 Z1999 71) 101),(R Z2800 u120 120)⟩,⟨⟨Z469,Z3951,Z469,Z469⟩,(R u56 Z1186 56),(R u124 Z2252 124),(R u121 Z3142 121)⟩,⟨⟨(R Z649 u69 69),Z4028,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1462,Z2381,Z3375⟩,⟨⟨(R u1 Z825 1),Z4122,(R u1 Z825 1),(R u1 Z825 1)⟩,(R u100 Z1750 100),(R Z2592 u122 122),Z3618⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3884,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1038,(R u121 Z2093 121),(R u56 Z2863 56)⟩,⟨⟨Z488,Z3971,Z488,Z488⟩,(R (R Z1230 u96 96) u120 120),Z2276,Z3199⟩,⟨⟨Z702,Z4049,Z702,Z702⟩,Z1543,Z2427,Z3434⟩,⟨⟨Z880,Z4146,Z880,Z880⟩,(R u100 Z1854 100),(R Z2645 u123 123),Z3696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3713,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z892,Z4153,Z892,Z892⟩,(R u100 Z1865 100),(R u56 Z2654 56)⟩,⟨⟨(R u71 Z320 71),Z3897,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1054,(R u121 Z2109 121),(R (R u56 Z2881 56) u64 64)⟩,⟨⟨Z503,Z3978,Z503,Z503⟩,(R u57 Z1242 57),Z2299,(R Z3209 u122 122)⟩,⟨⟨(R u7 Z713 7),Z4055,(R u7 Z713 7),(R u7 Z713 7)⟩,(R Z1549 u96 96),Z2437,Z3449⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3763,(R u1 Z45 1),(R u1 Z45 1)⟩,Z912,(R u101 Z1898 101),(R u101 Z2734 101)⟩,⟨⟨(R u71 Z368 71),Z3919,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1125,Z2161,(R u121 Z2942 121)⟩,⟨⟨Z547,Z3997,Z547,Z547⟩,(R (R Z1340 u92 92) u122 122),Z2340,(R Z3260 u123 123)⟩,⟨⟨Z758,(R Z4074 u96 96),Z758,Z758⟩,Z1590,(R u57 Z2490 57),Z3524⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3820,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z954,(R u101 Z1939 101),(R u56 Z2768 56)⟩,⟨⟨Z446,Z3939,Z446,Z446⟩,(R u71 Z1165 71),(R Z2217 u123 123),(R u57 Z3106 57)⟩,⟨⟨Z602,Z4016,Z602,Z602⟩,(R u28 Z1402 28),Z2368,Z3328⟩,⟨⟨Z795,Z4100,Z795,Z795⟩,(R u37 (R u1 Z1678 1) 37),(R Z2566 u58 58),Z3585⟩⟩,⟨⟨⟨Z267,Z3873,Z267,Z267⟩,(R Z1017 u92 92),(R Z2033 u36 36),(R u56 Z2807 56)⟩,⟨⟨Z477,Z3958,Z477,Z477⟩,(R u56 Z1195 56),(R u100 Z2258 100),Z3155⟩,⟨⟨Z661,(R Z4035 u96 96),Z661,Z661⟩,(R Z1494 u89 89),Z2388,Z3385⟩,⟨⟨(R u65 Z847 65),Z4131,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1758,Z2616,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3719,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z899,Z4161,Z899,Z899⟩,(R u100 Z1869 100),Z2677⟩,⟨⟨(R u71 Z332 71),Z3901,(R u71 Z332 71),(R u71 Z332 71)⟩,(R Z1072 u69 69),(R Z2140 u58 58),(R u57 Z2919 57)⟩,⟨⟨Z522,Z3982,Z522,Z522⟩,(R u57 Z1253 57),(R u101 Z2313 101),Z3229⟩,⟨⟨(R u7 Z723 7),Z4059,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1554,Z2450,Z3458⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3778,(R u65 Z67 65),(R u65 Z67 65)⟩,Z916,Z1905,(R u101 Z2745 101)⟩,⟨⟨Z387,Z3923,Z387,Z387⟩,Z1129,(R Z2168 u122 122),(R u57 Z3012 57)⟩,⟨⟨Z568,Z4001,Z568,Z568⟩,Z1367,Z2344,(R u124 Z3296 124)⟩,⟨⟨Z769,Z4084,Z769,Z769⟩,Z1595,(R u57 Z2503 57),Z3545⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3826,(R Z164 u36 36),(R Z164 u36 36)⟩,Z966,Z1958,Z2784⟩,⟨⟨Z455,Z3943,Z455,Z455⟩,(R u71 Z1172 71),(R Z2222 u123 123),(R u57 Z3116 57)⟩,⟨⟨Z618,Z4020,Z618,Z618⟩,(R u28 Z1411 28),Z2373,Z3337⟩,⟨⟨(R Z807 u96 96),Z4115,(R Z807 u96 96),(R Z807 u96 96)⟩,(R u101 (R u65 Z1704 65) 101),Z2573,Z3610⟩⟩,⟨⟨⟨Z289,Z3877,Z289,Z289⟩,(R Z1022 u92 92),(R Z2061 u120 120),(R u56 Z2815 56)⟩,⟨⟨Z481,Z3962,Z481,Z481⟩,Z1199,(R u124 (R u100 Z2263 100) 124),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z684,Z4040,Z684,Z684⟩,(R Z1499 u89 89),Z2401,Z3401⟩,⟨⟨(R Z859 u89 89),Z4135,(R Z859 u89 89),(R Z859 u89 89)⟩,(R Z1788 u36 36),Z2627,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3739,(R u65 Z33 65),(R u65 Z33 65)⟩,Z904,(R u37 Z1880 37),(R u124 (R u100 Z2687 100) 124)⟩,⟨⟨(R u7 Z338 7),Z3905,(R u7 Z338 7),(R u7 Z338 7)⟩,(R Z1102 u30 30),Z2144,(R u57 Z2923 57)⟩,⟨⟨Z529,Z3986,Z529,Z529⟩,Z1296,(R u101 Z2322 101),(R Z3234 u64 64)⟩,⟨⟨(R u71 Z739 71),(R Z4065 u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1560,(R Z2459 u64 64),Z3500⟩⟩,⟨⟨⟨Z87,Z3784,Z87,Z87⟩,Z930,(R u37 Z1909 37),(R u56 Z2755 56)⟩,⟨⟨(R u65 Z415 65),Z3927,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u7 Z1141 7),Z2192,(R u124 Z3095 124)⟩,⟨⟨Z577,Z4006,Z577,Z577⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2349,Z3318⟩,⟨⟨Z773,Z4088,Z773,Z773⟩,(R Z1604 u96 96),(R u121 Z2525 121),Z3568⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3830,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u28 Z972 28),(R u37 (R u7 Z1974 7) 37),Z2797⟩,⟨⟨Z460,Z3947,Z460,Z460⟩,Z1182,Z2230,(R u121 Z3136 121)⟩,⟨⟨Z631,Z4025,Z631,Z631⟩,Z1458,Z2378,Z3359⟩,⟨⟨(R u1 Z814 1),Z4119,(R u1 Z814 1),(R u1 Z814 1)⟩,(R Z1734 u36 36),(R Z2588 u122 122),Z3615⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3881,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1028,(R u57 Z2074 57),(R Z2856 u120 120)⟩,⟨⟨Z485,Z3967,Z485,Z485⟩,Z1203,(R u100 Z2267 100),Z3188⟩,⟨⟨Z699,Z4044,Z699,Z699⟩,Z1534,Z2415,Z3422⟩,⟨⟨Z875,Z4141,Z875,Z875⟩,(R u100 Z1847 100),(R Z2641 u123 123),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3758,(R u1 Z39 1),(R u1 Z39 1)⟩,Z908,(R u101 Z1891 101),(R u37 Z2712 37)⟩,⟨⟨(R u71 Z363 71),(R Z3909 u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1117,Z2150,(R u57 Z2927 57)⟩,⟨⟨Z540,Z3991,Z540,Z540⟩,(R (R (R Z1336 u89 89) u92 92) u122 122),Z2332,Z3246⟩,⟨⟨(R u71 Z746 71),(R Z4070 u96 96),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1568,Z2477,Z3509⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3791,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z945,(R u101 Z1932 101),(R u56 Z2764 56)⟩,⟨⟨(R u65 Z428 65),Z3935,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u7 Z1148 7),Z2197,(R u124 (R (R (R Z3102 u92 92) u122 122) u123 123) 124)⟩,⟨⟨(R Z596 u92 92),Z4010,(R Z596 u92 92),(R Z596 u92 92)⟩,(R u28 Z1396 28),Z2362,Z3323⟩,⟨⟨Z778,Z4092,Z778,Z778⟩,(R (R Z1630 u30 30) u64 64),Z2541,Z3577⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3854,(R u100 Z187 100),(R u100 Z187 100)⟩,Z997,(R u101 (R u71 Z2000 71) 101),(R Z2801 u120 120)⟩,⟨⟨Z470,Z3952,Z470,Z470⟩,(R u56 Z1189 56),Z2253,(R u121 Z3143 121)⟩,⟨⟨(R Z651 u69 69),Z4029,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1463,Z2382,Z3378⟩,⟨⟨(R u1 Z828 1),Z4123,(R u1 Z828 1),(R u1 Z828 1)⟩,(R u100 Z1752 100),(R Z2593 u122 122),Z3619⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3885,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1041,(R u121 Z2096 121),(R u56 Z2869 56)⟩,⟨⟨Z490,Z3972,Z490,Z490⟩,(R (R Z1232 u96 96) u120 120),(R u37 Z2284 37),Z3200⟩,⟨⟨Z704,(R Z4050 u96 96),Z704,Z704⟩,Z1544,Z2430,Z3436⟩,⟨⟨Z882,Z4147,Z882,Z882⟩,(R u100 Z1858 100),(R Z2646 u123 123),Z3707⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
