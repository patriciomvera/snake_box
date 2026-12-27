import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2479550 : Store4 := (node (node (node (node (node (lf 1204357) (lf 16040452267) (lf 14967087323) (lf 105563317338136)) (node (lf 99516071190661) (lf 833265998702641304) (lf 486445941139210276) (lf 139650862661696)) (node (lf 120956615032972) (lf 141300197695649) (lf 16040911023) (lf 120956615032972)) (node (lf 100617059360931) (lf 14027399313) (lf 572024230805094462) (lf 100617059360931))) (node (node (lf 92918464454789) (lf 97318390276241) (lf 15101305045) (lf 123156577386536)) (node (lf 819742003801809042) (lf 35738222026805) (lf 57731273498665) (lf 125359358771296)) (node (lf 158336117375009) (lf 125908377182341) (lf 17248886993) (lf 158336117375009)) (node (lf 101716168335497) (lf 1761367) (lf 3227925) (lf 101716168335497))) (node (node (lf 11610988677) (lf 32988906012708) (lf 140202699579551) (lf 102266661453876)) (node (lf 119307280490633) (lf 1432213954964701238) (lf 128108474212521) (lf 119307280490633)) (node (lf 123708011454609) (lf 119310502125705) (lf 679987) (lf 123708011454609)) (node (lf 129205167038635) (lf 5973401685) (lf 3244363) (lf 129205167038635))) (node (node (lf 10134659219) (lf 104465954168998) (lf 8302034753247350751392) (lf 126456051843126)) (node (lf 102815008776339) (lf 140200551833759) (lf 7315693645) (lf 102815008776339)) (node (lf 95119098552453) (lf 14027432133) (lf 1040507) (lf 95119098552453)) (node (lf 95119232770189) (lf 119311441764553) (lf 1474612) (lf 95119232770189)))) (node (node (node (lf 9463472261) (lf 8781505959783715651750) (lf 1810525) (lf 123155503644696)) (node (lf 14295408773) (lf 34638710399027) (lf 531485236149411938) (lf 125357748158536)) (node (lf 12819112095) (lf 1153027620231053472) (lf 1144045712696983726) (lf 12819112095)) (node (lf 1035923583082487970) (lf 6107603027) (lf 140754603065534) (lf 1035923583082487970))) (node (node (lf 92919001391241) (lf 11879686289) (lf 1826911) (lf 98967589650476)) (node (lf 48380659310612) (lf 4094124085) (lf 7047258185) (lf 139653278580836)) (node (lf 106113677910169) (lf 1026937276964839556) (lf 1153052362329948336) (lf 106113677910169)) (node (lf 8560081976655523119240) (lf 64877494992983) (lf 3326241) (lf 8560081976655523119240))) (node (node (lf 1433745) (lf 12416622757) (lf 1843297) (lf 117659824472116)) (node (lf 6789122479188201341064) (lf 140200686117051) (lf 7449976939) (lf 6789122479188201341064)) (node (lf 93469629776035) (lf 8560226109437932765320) (lf 1745077) (lf 93469629776035)) (node (lf 1053937981860438178) (lf 48934106505241) (lf 3277149) (lf 1053937981860438178))) (node (node (lf 1220629) (lf 104465886920854) (lf 9445746396616225063072) (lf 116560715481146)) (node (lf 981886983952621714) (lf 1581121) (lf 15906726117) (lf 981886983952621714)) (node (lf 99517413499013) (lf 13758931085) (lf 8523833435) (lf 99517413499013)) (node (lf 130303739076749) (lf 119311441666201) (lf 1638472) (lf 130303739076749)))) (node (node (node (lf 10000375941) (lf 167130062790700) (lf 6510321749) (lf 94569274638376)) (node (lf 100615582834835) (lf 4501284810151336165402) (lf 130857454854342) (lf 123159530176596)) (node (lf 14966579355) (lf 55531042054213) (lf 16040960177) (lf 14966579355)) (node (lf 57177826205732) (lf 51133264076821) (lf 140203706269886) (lf 57177826205732))) (node (node (lf 900803498022609028) (lf 12953460881) (lf 1576329145255452762) (lf 109962706092076)) (node (lf 84122774184073) (lf 4362575917) (lf 15638257893) (lf 84122774184073)) (node (lf 12953329817) (lf 15436792007) (lf 974947) (lf 12953329817)) (node (lf 1400875) (lf 999917878962077846) (lf 3260721) (lf 1400875))) (node (node (lf 14026940557) (lf 4161200178) (lf 123710025212121) (lf 139650057355316)) (node (lf 7969822190145161576584) (lf 140200686117039) (lf 16040960235) (lf 7969822190145161576584)) (node (lf 55528894308389) (lf 181426532859980) (lf 974935) (lf 55528894308389)) (node (lf 59926672416805) (lf 53332287332377) (lf 3211631) (lf 59926672416805))) (node (node (lf 10268876947) (lf 106115288719529) (lf 1876069) (lf 126456320278586)) (node (lf 14832328845) (lf 35738289143856) (lf 15906676909) (lf 14832328845)) (node (lf 8412526037914533249156) (lf 8707854109071898083468) (lf 8188166236) (lf 8412526037914533249156)) (node (lf 1062946280693907596) (lf 123709622395033) (lf 1867876) (lf 1062946280693907596)))) (node (node (node (lf 13221666949) (lf 106114751783081) (lf 123709890978005) (lf 105564391079976)) (node (lf 118209782161559) (lf 12752216234) (lf 130857387475110) (lf 123159664394326)) (node (lf 8191210140627843104918) (lf 125907840344261) (lf 17248919785) (lf 8191210140627843104918)) (node (lf 97318121824421) (lf 396363501956268052) (lf 17248821441) (lf 97318121824421))) (node (node (lf 9731940485) (lf 3959873587) (lf 140202833862871) (lf 125355869110316)) (node (lf 101715094462601) (lf 35738356244535) (lf 15638257833) (lf 101715094462601)) (node (lf 15101075617) (lf 57180510879817) (lf 1007699) (lf 15101075617)) (node (lf 102816082665643) (lf 122060220711062) (lf 3350935) (lf 102816082665643))) (node (node (lf 11879587985) (lf 7919353911) (lf 123709890961617) (lf 116560447045686)) (node (lf 12550660251) (lf 140200551866551) (lf 1941613) (lf 12550660251)) (node (lf 125905424130211) (lf 15705260236) (lf 8523800631) (lf 125905424130211)) (node (lf 3984766962290204688396) (lf 6510288969) (lf 3219847) (lf 3984766962290204688396))) (node (node (lf 14295408787) (lf 106115288703129) (lf 59930162274341) (lf 117660629778496)) (node (lf 87971266199692) (lf 141300197744825) (lf 201218077835366) (lf 87971266199692)) (node (lf 127004935774371) (lf 15101206733) (lf 7248511036) (lf 127004935774371)) (node (lf 11879702695) (lf 1794139) (lf 94568200896536) (lf 11879702695))))) (node (node (node (node (lf 1335429) (lf 12819226791) (lf 14832853147) (lf 109961363914776)) (node (lf 117108257235077) (lf 864792845495894168) (lf 15638241445) (lf 116561655005256)) (node (lf 120957017686156) (lf 869299194036617376) (lf 17114718383) (lf 120957017686156)) (node (lf 127005875298467) (lf 15101206673) (lf 572024230804963390) (lf 127005875298467))) (node (node (lf 92919001325701) (lf 11879686313) (lf 15101305037) (lf 125355600674856)) (node (lf 963857191877664914) (lf 35738222026797) (lf 7047274569) (lf 126458870415456)) (node (lf 10805829785) (lf 954875284611965060) (lf 1153052362330144976) (lf 10805829785)) (node (lf 97318121808009) (lf 531476438982516818) (lf 3326229) (lf 97318121808009))) (node (node (lf 13758734477) (lf 32988906012692) (lf 1144037465621479582) (lf 105565196386356)) (node (lf 119309428007061) (lf 106115691405495) (lf 15638012073) (lf 119309428007061)) (node (lf 11208532131) (lf 114912455598217) (lf 549504032302579762) (lf 11208532131)) (node (lf 102816082649251) (lf 48934106603545) (lf 3260747) (lf 102816082649251))) (node (node (lf 10403094675) (lf 104465954168982) (lf 9445746397716005191840) (lf 139650191573046)) (node (lf 120407194820755) (lf 9371810785588751483038) (lf 7315693613) (lf 120407194820755)) (node (lf 125905692598437) (lf 14832771277) (lf 1007723) (lf 125905692598437)) (node (lf 130303739125925) (lf 119311441764505) (lf 1490998) (lf 130303739125925)))) (node (node (node (lf 10000343173) (lf 1450033) (lf 53332555817045) (lf 125354526933016)) (node (lf 14295670933) (lf 34638710399003) (lf 531485236149411938) (lf 126457259802696)) (node (lf 14966595743) (lf 9445602264933327044768) (lf 16040960233) (lf 14966595743)) (node (lf 1035927981531652258) (lf 1744981) (lf 140754602934462) (lf 1035927981531652258))) (node (node (lf 110511187435657) (lf 106114751733905) (lf 69825498701915) (lf 100067101294636)) (node (lf 5905784852) (lf 4094124077) (lf 7047258153) (lf 139653412798566)) (node (lf 123705863954585) (lf 127008023060679) (lf 1153052362061512880) (lf 123705863954585)) (node (lf 8560118005452542083208) (lf 122610110881991) (lf 3244331) (lf 8560118005452542083208))) (node (node (lf 1433759) (lf 12416622741) (lf 53332690051105) (lf 123157382692916)) (node (lf 7969714099905612644488) (lf 106115691372719) (lf 7315742819) (lf 7969714099905612644488)) (node (lf 1351717) (lf 8560262138234951729288) (lf 15302557876) (lf 1351717)) (node (lf 1053944579064422562) (lf 5973401625) (lf 3211615) (lf 1053944579064422562))) (node (node (lf 46732801155093) (lf 106115288719541) (lf 6913040483) (lf 117660227125306)) (node (lf 10805797005) (lf 35738356260913) (lf 15906726061) (lf 10805797005)) (node (lf 125905692565637) (lf 15906611405) (lf 8523833403) (lf 125905692565637)) (node (lf 792728653582860428) (lf 123709622493385) (lf 1736788) (lf 792728653582860428)))) (node (node (node (lf 11074117765) (lf 97318524526761) (lf 6510321741) (lf 98967321215016)) (node (lf 118207768879251) (lf 4501275802401721630746) (lf 130857454854310) (lf 125358553464916)) (node (lf 12819095703) (lf 1459212463857270853) (lf 17248936169) (lf 12819095703)) (node (lf 6979657764) (lf 51132995510293) (lf 17249067233) (lf 6979657764))) (node (node (lf 900812294115631236) (lf 7084346957107568115856) (lf 123710025195735) (lf 116559775957036)) (node (lf 119307280507029) (lf 4094074925) (lf 128108608659657) (lf 119307280507029)) (node (lf 15100813465) (lf 1646665) (lf 974931) (lf 15100813465)) (node (lf 163834346438699) (lf 122060287959190) (lf 3326257) (lf 163834346438699))) (node (node (lf 10805715081) (lf 64875347238962) (lf 123710025212113) (lf 102266795671606)) (node (lf 7969822190145161560200) (lf 140200686117023) (lf 15906726059) (lf 7969822190145161560200)) (node (lf 55528894341157) (lf 1794253) (lf 974903) (lf 55528894341157)) (node (lf 59927477755949) (lf 5973385289) (lf 3285391) (lf 59927477755949))) (node (node (lf 99516071190675) (lf 106115288719513) (lf 59930162520133) (lf 139650460008506)) (node (lf 14832378005) (lf 35738289143840) (lf 15906480301) (lf 14832378005)) (node (lf 8412526040113556504708) (lf 1712209) (lf 8188166204) (lf 8412526040113556504708)) (node (lf 1062944631225090188) (lf 1008925627905638600) (lf 1884262) (lf 1062944631225090188)))) (node (node (node (lf 13221798021) (lf 11879702697) (lf 15101305051) (lf 109962437656616)) (node (lf 100615985488019) (lf 12752216218) (lf 1908841) (lf 125358687682646)) (node (lf 1318945) (lf 112713432342661) (lf 15906709681) (lf 1318945)) (node (lf 92919941079177) (lf 414379549934518292) (lf 141304291655872) (lf 92919941079177))) (node (node (lf 95117487743109) (lf 1482805) (lf 123710025162911) (lf 126455380754476)) (node (lf 119307280507017) (lf 69823350956091) (lf 128108608430249) (lf 119307280507017)) (node (lf 106113677861009) (lf 468422745127460932) (lf 1007667) (lf 106113677861009)) (node (lf 129204361732267) (lf 1777753) (lf 3227973) (lf 129204361732267))) (node (node (lf 14027071633) (lf 105015777091751) (lf 141302345474257) (lf 117659958689846)) (node (lf 12550627475) (lf 140200551866543) (lf 7315742821) (lf 12550627475)) (node (lf 99517413499043) (lf 6241755205) (lf 7986798679) (lf 99517413499043)) (node (lf 3984766962290204639244) (lf 6510288921) (lf 1245208) (lf 3984766962290204639244))) (node (node (lf 10268876933) (lf 101716973658265) (lf 486445941139456068) (lf 123158187999296)) (node (lf 990879889287708812) (lf 141300197744817) (lf 16040943847) (lf 990879889287708812)) (node (lf 100617059377319) (lf 14027432081) (lf 2089087) (lf 100617059377319)) (node (lf 12819243183) (lf 6376104027) (lf 98966247473176) (lf 12819243183))))) (node (node (node (node (lf 1335443) (lf 16040452263) (lf 14967070875) (lf 116558433779736)) (node (lf 117110136316053) (lf 864792845361676440) (lf 1062977070777794724) (lf 117661166649416)) (node (lf 10805829787) (lf 1153027620231119024) (lf 140203773485287) (lf 10805829787)) (node (lf 127005875364007) (lf 1008921229187940496) (lf 140203773386943) (lf 127005875364007))) (node (node (lf 110511187370117) (lf 106114751766673) (lf 14832804045) (lf 126455112319016)) (node (lf 963870386419851410) (lf 4362575931) (lf 7047274537) (lf 139653010145376)) (node (lf 12953329823) (lf 1026932878649892996) (lf 1153052362330144944) (lf 12953329823)) (node (lf 6789194545579406164104) (lf 531476438982516818) (lf 3211553) (lf 6789194545579406164104))) (node (node (lf 918828891648401540) (lf 29140413874196) (lf 1144037465621446814) (lf 109963242962996)) (node (lf 119309428072601) (lf 106115691405487) (lf 1049465172316979368) (lf 119309428072601)) (node (lf 11476967587) (lf 8560262142083443769540) (lf 1876181) (lf 11476967587)) (node (lf 129205167055019) (lf 6510288983) (lf 3342667) (lf 129205167055019))) (node (node (lf 10403111059) (lf 101167352037526) (lf 9445746397716005126304) (lf 105565599039546)) (node (lf 120409073901723) (lf 9371810785588483047582) (lf 7315497005) (lf 120409073901723)) (node (lf 99517145063557) (lf 15906513101) (lf 1007707) (lf 99517145063557)) (node (lf 130303739125901) (lf 123709622509769) (lf 1523770) (lf 130303739125901)))) (node (node (node (lf 11074084997) (lf 35737416605737) (lf 6510321755) (lf 126454038577176)) (node (lf 7822230218758660702340) (lf 4501284810151336230954) (lf 64878166204514) (lf 139651399532616)) (node (lf 10671579287) (lf 1153027619828400288) (lf 17248936173) (lf 10671579287)) (node (lf 1384489) (lf 51132995624981) (lf 1153061708313116862) (lf 1384489))) (node (node (lf 110512261177481) (lf 12953460905) (lf 69825498701911) (lf 102266124582956)) (node (lf 5905842201) (lf 35738221977645) (lf 57731139051561) (lf 5905842201)) (node (lf 123708011454623) (lf 14362935495) (lf 1153051262549885104) (lf 123708011454623)) (node (lf 8560118009301034123400) (lf 122610110881943) (lf 3326251) (lf 8560118009301034123400))) (node (node (lf 11678236816) (lf 101167217803412) (lf 436900847076180000) (lf 125356405981236)) (node (lf 7969822190145161576596) (lf 106115691372703) (lf 7315742763) (lf 7969822190145161576596)) (node (lf 29140078370853) (lf 8560262142083443769480) (lf 1040503) (lf 29140078370853)) (node (lf 1417261) (lf 53332287332425) (lf 3178861) (lf 1417261))) (node (node (lf 151736094490645) (lf 101717107974313) (lf 7181475939) (lf 123157785346106)) (node (lf 14832378011) (lf 35738356260897) (lf 130307900350637) (lf 14832378011)) (node (lf 125906229436549) (lf 14832738445) (lf 8255283261) (lf 125906229436549)) (node (lf 1062946280693907620) (lf 123709622493337) (lf 1753174) (lf 1062946280693907620)))) (node (node (node (lf 13221601413) (lf 106114751783085) (lf 6241820749) (lf 100066832859176)) (node (lf 100615985504407) (lf 105015911211163) (lf 1071984270166769830) (lf 126458065109076)) (node (lf 14966579351) (lf 1459221259950293061) (lf 17248936113) (lf 14966579351)) (node (lf 6979715113) (lf 414379549934633028) (lf 17249067201) (lf 6979715113))) (node (node (lf 1155085) (lf 3691421747) (lf 140202833862875) (lf 117659287601196)) (node (lf 88520954929289) (lf 11658630518499585720364) (lf 128108608659625) (lf 88520954929289)) (node (lf 12953329809) (lf 468422745127460932) (lf 974899) (lf 12953329809)) (node (lf 163834346553387) (lf 118761685827734) (lf 3326269) (lf 163834346553387))) (node (node (lf 11879456905) (lf 64875347238962) (lf 141302345490653) (lf 105565330604086)) (node (lf 1269787) (lf 105015911309487) (lf 16040943787) (lf 1269787)) (node (lf 95119098552483) (lf 1925325) (lf 8523800679) (lf 95119098552483)) (node (lf 59927477723173) (lf 48933972287513) (lf 3252619) (lf 59927477723173))) (node (node (lf 117108257235091) (lf 101717107875993) (lf 59930162520101) (lf 109964048269376)) (node (lf 14832377997) (lf 35738154827808) (lf 130307497500845) (lf 14832377997)) (node (lf 96218610196643) (lf 184724396580940) (lf 8188035132) (lf 96218610196643)) (node (lf 1062946280693858444) (lf 977398781112287384) (lf 2080894) (lf 1062946280693858444)))) (node (node (node (lf 7231862348606289805445) (lf 12953460911) (lf 14832853205) (lf 116559507521576)) (node (lf 118209782145171) (lf 104466155389082) (lf 7047274597) (lf 126458199326806)) (node (lf 53330676293657) (lf 117111478853765) (lf 17248919761) (lf 53330676293657)) (node (lf 128104447402149) (lf 14832836821) (lf 3285391) (lf 128104447402149))) (node (node (lf 11611021453) (lf 29140480991253) (lf 140202833862815) (lf 139649520484396)) (node (lf 119309428007063) (lf 69823350956087) (lf 15638241481) (lf 119309428007063)) (node (lf 123705863905425) (lf 110514274869385) (lf 811091) (lf 123705863905425)) (node (lf 102815948431523) (lf 53332287348821) (lf 3162443) (lf 102815948431523))) (node (node (lf 14027202705) (lf 105015642742935) (lf 141302345441489) (lf 123157516910646)) (node (lf 14698111123) (lf 140200551866527) (lf 59930565189677) (lf 14698111123)) (node (lf 125905692565667) (lf 7315497029) (lf 7986798647) (lf 125905692565667)) (node (lf 97318390292645) (lf 5973286937) (lf 1376296) (lf 97318390292645))) (node (node (lf 12147957909) (lf 106115288604825) (lf 486445941139456036) (lf 125357211287616)) (node (lf 120957017735316) (lf 141300197744801) (lf 17114718443) (lf 120957017735316)) (node (lf 127005338443943) (lf 15101206729) (lf 69826438225983) (lf 127005338443943)) (node (lf 11745452199) (lf 6241869907) (lf 100065759117336) (lf 11745452199))))) (node (node (node (node (lf 10872832132) (lf 16040583343) (lf 122060556427418) (lf 117657945423896)) (node (lf 12147925125) (lf 1531963) (lf 1892455) (lf 123158724870216)) (node (lf 10805829783) (lf 1153027620231119008) (lf 131407411994799) (lf 10805829783)) (node (lf 819750800968704162) (lf 5839167571) (lf 140754603065566) (lf 819750800968704162))) (node (node (lf 110512261111941) (lf 12953460909) (lf 1008927827197329612) (lf 139649252048936)) (node (lf 1253401) (lf 33539064504365) (lf 57731273269289) (lf 126459138850916)) (node (lf 15100813471) (lf 1026937276696404100) (lf 1071986469257216176) (lf 15100813471)) (node (lf 8560118009301034123428) (lf 64877092331602) (lf 3277089) (lf 8560118009301034123428))) (node (node (lf 1302673) (lf 32988905898004) (lf 1144036915530088606) (lf 116560312827956)) (node (lf 119309428007049) (lf 106115691405471) (lf 1925227) (lf 119309428007049)) (node (lf 11476983971) (lf 7969930299079227113608) (lf 1876149) (lf 11476983971)) (node (lf 129205167022243) (lf 5973401673) (lf 3211601) (lf 129205167022243))) (node (node (lf 84672462880915) (lf 855785096552431766) (lf 9445746397715736690848) (lf 109963645616186)) (node (lf 120409073868947) (lf 9371806279240076607646) (lf 13429720636300764741676) (lf 120409073868947)) (node (lf 125905424130181) (lf 14832738501) (lf 1007675) (lf 125905424130181)) (node (lf 97318390243469) (lf 123709622509721) (lf 1572928) (lf 97318390243469)))) (node (node (node (lf 13221568645) (lf 167129056116776) (lf 6241869909) (lf 139648178307096)) (node (lf 87421443301523) (lf 4501284810151336230938) (lf 64878568865895) (lf 117661971955796)) (node (lf 12819095707) (lf 1613893) (lf 16040960209) (lf 12819095707)) (node (lf 3221561380) (lf 46734814781461) (lf 1153061708313116862) (lf 3221561380))) (node (node (lf 110512261243017) (lf 11879653521) (lf 1576312652513886294) (lf 105564659515436)) (node (lf 48380659310612) (lf 4362575925) (lf 7047028777) (lf 48380659310612)) (node (lf 10805780625) (lf 15436677319) (lf 1007735) (lf 10805780625)) (node (lf 8560118009301034107016) (lf 122060287959238) (lf 3211569) (lf 8560118009301034107016))) (node (node (lf 9731940489) (lf 1499191) (lf 436900846807679008) (lf 126455917625396)) (node (lf 7969822186296669536392) (lf 140200686117047) (lf 7449960547) (lf 7969822186296669536392)) (node (lf 55528357437477) (lf 8560262142083443753096) (lf 974951) (lf 55528357437477)) (node (lf 33538393350181) (lf 6510288981) (lf 3244397) (lf 33538393350181))) (node (node (lf 151738241974293) (lf 101717107974297) (lf 7181492323) (lf 125356808634426)) (node (lf 14832328853) (lf 35738356162593) (lf 15906676941) (lf 14832328853)) (node (lf 8412490009117514285188) (lf 15906480269) (lf 7315628093) (lf 8412490009117514285188)) (node (lf 8707655931444491223180) (lf 119311307448473) (lf 1835104) (lf 8707655931444491223180)))) (node (node (node (lf 11074183301) (lf 11879702701) (lf 12839366271999406669900) (lf 102265856147496)) (node (lf 118208171548823) (lf 104466155389082) (lf 127558852591782) (lf 139652204838996)) (node (lf 14966841503) (lf 117111747322053) (lf 16040730801) (lf 14966841503)) (node (lf 57177826205732) (lf 414379549934632980) (lf 141304358772929) (lf 57177826205732))) (node (node (lf 17985798157) (lf 3959857203) (lf 123710025195679) (lf 123156845821996)) (node (lf 119307817394327) (lf 1564735) (lf 15638257865) (lf 119307817394327)) (node (lf 15100813457) (lf 57180510822468) (lf 1007715) (lf 15100813457)) (node (lf 96218878664867) (lf 999917878962077846) (lf 3277119) (lf 96218878664867))) (node (node (lf 14026940553) (lf 7919296562) (lf 123710025212065) (lf 109963377180726)) (node (lf 10671579283) (lf 105015911309471) (lf 130857723322538) (lf 10671579283)) (node (lf 99517145063587) (lf 1925339) (lf 8523800663) (lf 99517145063587)) (node (lf 2213825486369090469900) (lf 5973385241) (lf 3187075) (lf 2213825486369090469900))) (node (node (lf 12147925139) (lf 106115288703145) (lf 59930430971941) (lf 116561118134336)) (node (lf 14832279693) (lf 106115691389105) (lf 1957999) (lf 14832279693)) (node (lf 100616656707747) (lf 14027432137) (lf 67077457805372) (lf 100616656707747)) (node (lf 11879702699) (lf 1008925627771322520) (lf 92369177608216) (lf 11879702699)))) (node (node (node (lf 84122371432581) (lf 106114751766697) (lf 123709890928845) (lf 117659019165736)) (node (lf 118209782210711) (lf 12550750362) (lf 57731273498697) (lf 139652339056726)) (node (lf 158336117121048) (lf 125907571875973) (lf 15906513073) (lf 158336117121048)) (node (lf 97318121824393) (lf 990910679573102740) (lf 3326221) (lf 97318121824393))) (node (node (lf 112711552868493) (lf 33538661720085) (lf 140202699612375) (lf 100067638165556)) (node (lf 101715094446217) (lf 69823216705591) (lf 15638241449) (lf 101715094446217)) (node (lf 123708011454617) (lf 128107668906183) (lf 811059) (lf 123708011454617)) (node (lf 129204227498147) (lf 48934106603593) (lf 3195211) (lf 129204227498147))) (node (node (lf 7674638256168252833928) (lf 855785096552431766) (lf 9445746397716005191888) (lf 125356540198966)) (node (lf 14698373275) (lf 140200551833775) (lf 7315742765) (lf 14698373275)) (node (lf 99517413531813) (lf 7315628109) (lf 7986667575) (lf 99517413531813)) (node (lf 97318390292621) (lf 123709622509781) (lf 1409068) (lf 97318390292621))) (node (node (lf 14295441557) (lf 864792845495992488) (lf 468429893160960036) (lf 126456722931776)) (node (lf 120957017735308) (lf 106115288670369) (lf 17114718439) (lf 120957017735308)) (node (lf 127005875314855) (lf 123709085524113) (lf 572024230805094494) (lf 127005875314855)) (node (lf 12819226795) (lf 4501428942933745877018) (lf 102264782405656) (lf 12819226795))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ab634783c50d21 0x1abe34c83c70d0d 0x1abc1e283d90d09 0x19a418883948d5f) (w 0x6b2358c6670cde 0x1a359c4b902fe 0x162235ac15702ca 0x4e418446b78a06)) (q (w 0x4dc093804c8d73 0x1af62c9858a8d77 0x15ca35fc29503e1 0xc32360c567054a) (w 0x159c2b946c384fa 0x1b1e11a82428d8b 0x5be000800502dd 0x11ac364c14f08f9))) (q (q (w 0x1b3601e81f48d97 0xe0c23246cf845e 0x1b4e08e82f28da3 0x7d40f881450395) (w 0x1b5e11b82428dab 0x13236cc1510481 0xc2236dc12d0282 0x4d402646dd844e)) (q (w 0x1b860a3818a8dbf 0x902047c08f00cd 0x17a371c2b302a6 0x53412046e5807a) (w 0x1ba620485788dcf 0x1a2a375c0d90535 0x52c0d746ed894a 0xf2c34246ef8482)))) (q (q (q (w 0x1bce20d83588de3 0x14429646f58846 0x146278822903ea 0x15fa37bc10f080d) (w 0x12d424946f98852 0x1bf625281908df7 0x16fa37fc0d5051d 0x9ec30c47018bb2)) (q (w 0x4fc310470384f2 0x12f432647058c32 0x1c261be834c8e0f 0x1c2e1f78075019d) (w 0x1c360b184c10351 0x1c3e111822d0c5d 0x89c1be85990a59 0xd84194471189e2))) (q (q (w 0x5ca389c34d0696 0x5ce0d781ad0286 0x6b238ac2190099 0x97a38bc21902f6) (w 0x42402647198596 0x97a38ec1fb0e37 0x5ec38c471f82ee 0x1c8e163804c8e43)) (q (w 0x1622392c2350489 0x5dc1324727859e 0x1cae0ba81a88e53 0x1cb610f815f035d) (w 0x1a397c5670ae9 0x138c2b9473182ee 0xcac1da47338ac2 0x1cde27f85888e6b))))) (q (q (q (q (w 0x98a39cc17f0355 0x88c0d7473b85c2 0xaf42c0473d82be 0x1d060ac81aa8e7f) (w 0x3423a1c1ff0099 0x6ba3a2c3f10266 0x7b23a3c22302c6 0x5ec0264749837a)) (q (w 0x1d3616182628e97 0x1d3e0d68143035d 0x1d4616882d30099 0x1d4e1be83f108d1) (w 0x75c0ed84cd0369 0x5ec16a825e836b 0x76e16c826283af 0x1d0a3aac2130099))) (q (q (w 0x1d0e14d829f0212 0x10b42c14757820a 0x1c8e16287228eb3 0xd623adc2d704c5) (w 0x4cc065475d81be 0x1d860de829e8ebf 0x1323b1c4110735 0x10e42c5476581b2)) (q (w 0x1da61be84608ecf 0x1323b5c22d0605 0x3fa3b6c2db05ba 0xb5414c476f83ca) (w 0x1dce2df83508ee3 0x19a3bac1bd052d 0x6e4026477781b6 0x1cb613b872c8ef3)))) (q (q (q (w 0x1d923bdc2030359 0x6e43b8477d8372 0x36416b829a8ee3 0x1dc43c0c04d0eff) (w 0x1e1621d804c8f07 0x1d7a3c3c53b0ae9 0xafc12a475f87e2 0x4cc33d47898ab2)) (q (w 0xf43c1478b8262 0x1e3e1c383a48f1b 0x1e4608884050885 0xcb23c9c5610ae5) (w 0x11f23cac3310976 0xa84120479788d6 0x26439a4799846e 0x8c410e804c8f37))) (q (q (w 0x9418e834a8f3b 0x1e8610d804c8f3f 0x1323d1c11b05e5 0x10cc1d747a5812a) (w 0xb4c21e858e8f4f 0x13fc29587a98f3a 0x1eb604b83b28f57 0x12442c384390659)) (q (w 0x57400347af89fe 0x16402647b182d6 0x8ac13e830a8f67 0x134c1ac47b58276) (w 0xacc12047b786d6 0x1eee161829a8f73 0x6423dec06b048d 0x14dc2b947bf8942)))))) (q (q (q (q (q (w 0xb4c36f47c188fa 0x94a3e1c305061a 0x12cc24b47c58aba 0x26413247c78656) (w 0xa9c11b86e68f93 0x1f2e29b847c854f 0x72a3e6c3dd0155 0x7d23e7c1fd028e)) (q (w 0x16742e147d18086 0x170e2e4859d86a2 0x982151c2a305e1 0x2d40d245c982ee) (w 0x1f56116852c8fa7 0x40a3ebc14b0f31 0x9d413147d980d2 0x153c35547db8132))) (q (q (w 0x1f7e15b82608fbb 0xe6a3f0c09904c5 0xe623f1c3cd0622 0xed23f2c47f0a7a) (w 0x11ac23d47e78132 0x17062e083508fd3 0x98a3f5c5530cc5 0xe1c1cb47ed856e)) (q (w 0x1fc60bf82608fdf 0x3a2088c11101d1 0x83417a47f380c6 0x1fde03482428feb) (w 0x1323fcc4f70a51 0xa5a3fdc225042a 0x157c12a47fd81b2 0x20060a886a88fff)))) (q (q (q (w 0xe5a401c4290771 0x201e12288058a82 0x1b5a3f4c3110fd1 0x8d43dc46d78552) (w 0x202e29c83969013 0xe5a406c32b0921 0xbc1a5480f8822 0x204e29d85769023)) (q (w 0x1ec40ac071000d 0x2be03580ae902f 0xee2397c2a90e5d 0x1c6a1a0c3b30682) (w 0x1c6e13282630406 0x68613181a104d1 0x15e240cc23504ad 0x151c354481b89b2))) (q (q (w 0x17162e28350903b 0x93240fc2af0d01 0x9c4390482184ee 0x208e27f84908e43) (w 0x15e42b8823f0f95 0x6b23e5c411101e 0xadc1294825805e 0x16ee2ea85ba904f)) (q (w 0x1e34414c12f0205 0xf4414482b8f06 0x20b62b085829053 0x6b2417c7870485) (w 0x124a418c22f005a 0x3f2419c17d0a02 0x1c034883581b6 0x52c0aa81610e4a))))) (q (q (q (q (w 0x20e60de8148906f 0x20ee0aa81bd03d5 0x72241ec1c106b1 0x10a41d9483f89aa) (w 0x1ac40282429083 0x1024159880587ae 0x2116116830a9087 0x2112423c5610ae9)) (q (w 0xc32424c27d0262 0xb4c026884b8456 0x165413e884905a2 0x19b2426c1311093) (w 0xc1a427c2c9054e 0x188442781310b2a 0xd8c1c2484f909a 0x140c2928529097a))) (q (q (w 0x202432e4851809a 0x18840a6884f04e6 0x210c33d8609109a 0xacc3c386e6909b) (w 0x214e3c38240909f 0xe9a42ac357084d 0x14e41ca4857870e 0x54c42948598aea)) (q (w 0x2176159867d10b7 0x9f411682c90615 0x15e427186230cde 0x213c15981310e5e) (w 0x182a42fc5950812 0xacc42e885f10b6 0x163242dc4091086 0x140c27784270802)))) (q (q (q (w 0x8b4026885105a2 0x4d409281310bee 0x1cbc2ff48518b2a 0x17dc11683090592) (w 0x1cbc30b485d8b2a 0x213c2ee485f8592 0x214442e884910c3 0x21261c58409109e)) (q (w 0x52c187881b0909 0x186425f885310b2 0xf3c427885b1092 0x210c1598409109a) (w 0x148c22985869037 0x1b8c33e84bf09d2 0xd6427e82350b26 0x195440d84230836))) (q (q (w 0x1bce27e86f29093 0xde422987510b1a 0x182a2c6c5930706 0x213625f824102a6) (w 0xdac428c4fd06b1 0x14ac1b586f290a7 0x17f411a884d0a5a 0x163411685930566)) (q (w 0x2136014805e8b1b 0x8b42c6813f0d85 0x206c42185931092 0x212604b804c8b1b) (w 0x216e21c80990765 0x21761dd83c10cf2 0x1a404c87ef0cf1 0x1323f7c0d301a2))))))) (q (q (q (q (q (q (w 0x1cc2170c2df05c2 0xb8413182610122 0x1cc613a80290046 0x161a431c2e10b15) (w 0x8bc426836d0de6 0x1fbc22c845110c6 0x116639882750812 0x116422b813d10c5)) (q (w 0xb3c422445990ba 0x116613a8459027e 0xc2c379c22b0e29 0x9c42c58457087a) (w 0x164c22c8601059e 0x116640d88430b1a 0x163621e879d0611 0xb3c2c5859708ae))) (q (q (w 0x206c42186010b2e 0x9cc16783068e2b 0x1992398c597027e 0x108c1ac47ef854e) (w 0x162420084fd10bb 0x1fba431c81b0b16 0x1cc430c886305b2 0x164c22c881b0e2a)) (q (w 0x8d412047159036 0xacc30c8655029a 0x1e72398c71508b2 0x165c1f88467087a) (w 0x1d442c747ef827e 0x1bb6376861a90c7 0x1bb425784a30c49 0xa6c06f885c8ddb)))) (q (q (q (w 0x219627e86f490bb 0x218e1c1845310c5 0x1bd431184e90a46 0x165c15986e70dc6) (w 0x148c229858e90cf 0x15dc32984d90592 0x219c29d8235046e 0x219e2cb82b30812)) (q (w 0xa6c18480d90f39 0x194c435c2c910d3 0x21b62cb8615054e 0x114c21e879d0a51) (w 0x159c146486f8b2e 0x163c15b82c90c2e 0x13a426b81b110de 0x165c15986e70dea))) (q (q (w 0x17f409f886c851b 0x219c262828d046a 0x12c43d7428d90ca 0x218c3d547af8b2e) (w 0x188a431c4ff0b2e 0x902432c153029a 0x202432f84e31026 0x102414687af10ca)) (q (w 0x12dc431428d8566 0x218e15b87c49027 0x14ac296840110a5 0x12f41f887ef08ce) (w 0x53443285f70e0a 0x1c161be85970892 0xfc4164858d08cd 0x8dc2fe8653027e))))) (q (q (q (q (w 0xdf438287b9046a 0x1c5422c8843051a 0xa3640d87310b2e 0x116616682cb0099) (w 0xd122c6c4f70df1 0xeda37cc36706c6 0x114c1bf85071092 0x1be41a6880d06b2)) (q (w 0x141e1f8832b0f4e 0xeba382c54d0fb9 0xcac37c84270802 0x44c02646f987d2) (w 0xadc27b85808e2b 0xdac26883588e63 0x1bba3eec52b0a5a 0x189c13e802f045a))) (q (q (w 0x183c35484bd0dce 0x15d42bc856109c6 0x1bbe15984090f0e 0xedc01581850f09) (w 0x26428382730f92 0x12dc1f486f90656 0x1c14307869f0cc6 0xede2a685510aa6)) (q (w 0x189c0a584bf0909 0x15e437387b909b2 0x216418783110d52 0x141e1e982b3046a) (w 0x98c13080950e95 0x19cc16183028f0b 0x4c4204822d0e5e 0x198c42782730c4e)))) (q (q (q (w 0x1024307868d0a0e 0xdac24245078dde 0x13dc29546ef86ce 0x102442385068fdf) (w 0x211c34045078566 0xacc421828d0a0e 0x58c242428d8812 0x14f41c7847e8a0f)) (q (w 0x15b42398542871f 0x8fc1c787cb072a 0x216423c82408adb 0x14e42b847cb8af2) (w 0x1c941cd839708f2 0x154c11a87cb0ada 0x3c414f456d879e 0x1f2e187848481e3))) (q (q (w 0xa6240dc1510489 0xf041ca48438382 0x154c12b4849870e 0x13ac2944853846a) (w 0x89c1be86f509fa 0x18e40a8879690cf 0x130c25e84d90c22 0x1ea43ee85290936)) (q (w 0xdf420d86f509fa 0x14aa3d4c8130c76 0x219a409c4b709fe 0x1ea62cc87a90b32) (w 0x139c18a85bb0b9d 0x21242a1835d08e6 0xadc1844315870e 0x21262c1879d0b9f)))))) (q (q (q (q (q (w 0xf9423384290876 0x15c426383150c6a 0xccc20481390dea 0x15342b0837d0b32) (w 0x1ea431e862b046a 0x130c388854a898f 0x19ca433c23b0716 0x21b615b882d0e46)) (q (w 0x1b94438c72f0612 0xfc41db84670852 0x166420480a70262 0x14a2439c22706fa) (w 0x1664186487589e6 0x8ec1408139044e 0xac214887090ef 0xfc443983b708ce))) (q (q (w 0x219c43b80a70262 0xdf43d484c7044e 0x131e204838b0b32 0x1b923d4c23504a5) (w 0x10b433548678702 0x1c8c438c66d0ce6 0x21b63a883b710da 0x21ce2a885530cb5)) (q (w 0x7c243bc4030535 0xdb407c88798efa 0xc5243dc877084e 0x21f62b885430996) (w 0x21b6204872f10d9 0x21fe1e783c10d31 0x1f12436c38b10d9 0x194c3388881846a)))) (q (q (q (w 0x1be2441c4090e5e 0x21b444186f9896e 0x29c1c582b70e46 0x22161b5842690db) (w 0x1a43dc87710f6 0x1c4077807b0eea 0x206432940ef90f6 0x16541db84090e5e)) (q (w 0x21b407780a70612 0xe2c098822710ce 0x10b44164775898e 0x221e15b82c90c7a) (w 0x165431e856110f9 0x18b41c388870612 0x214c315487d8e5e 0x133c18a47758eea))) (q (q (w 0x15fc1c385710a86 0x21c433582350ac2 0xc5639786530ce6 0x8fc25e87cb0735) (w 0x64c26c866f0296 0x211c25285710ada 0x185c33986710ac2 0x8fe397866d0ca6)) (q (w 0x197435282bf0cd9 0x1be4441823f079e 0x3bc2ca83b7062a 0xccc20482270612) (w 0x21b41c58131014e 0x131c3ba802b005e 0x3e43c88340862b 0x165405c80bf0c6a))))) (q (q (q (q (w 0xccc184830310fa 0x109c1b682350262 0x154c397862d10ee 0x2e61c584090c6e) (w 0x1e721dbc1510c71 0x18b405c84cf8dd6 0x21b418a862b0e5e 0x131c20487750056)) (q (w 0x1cbc3d486528173 0xf3c1eb8608862b 0x1be62a687ea8adb 0x1c8c3a88315862a) (w 0x4d44334775856e 0x13642b847cb844e 0x52c29c81f50fd7 0x1a407b8807072e))) (q (q (w 0x6e414e40f78812 0x21ec0768125009a 0x11e4242866e90db 0x14e4187857109b2) (w 0x1c941cb839b0296 0x21b42ff865300d6 0x15b4204872f01ee 0x89c261887b8716)) (q (w 0x1ac2ff487d8f96 0x7d40a5872f100e 0x15b4204887b0a32 0x89c1c5886d044e) (w 0xc1418180f501e6 0x1f2c3ba887d0502 0x2e4204823b044e 0x12f42424519898e)))) (q (q (q (w 0x15c426c84790c72 0xe5c1cd8539061e 0x17e403587250296 0x1afa3bac56d0c56) (w 0x3dc07c8403110a 0xa041868595062a 0x8ec09a802d007a 0x14641c582270ada)) (q (w 0x102426380b90eea 0x1cbc2f24315856e 0x102418a87230f97 0xb41408302862b) (w 0x1654182487d826a 0x12dc4368281047e 0x8ec43d80f70986 0xe2c113856d0812))) (q (q (w 0x89c28c831510fa 0x8ec26380b90eea 0x205c07c40b98812 0x36414e81bd03be) (w 0x1b5218ac04d047f 0x109c1aa836b0d7e 0xf407b80f90806 0xe2c0248135044a)) (q (w 0xa740e086f4898f 0x854026872301b2 0x2e42f34519844a 0x1afc07c40b9851a) (w 0x48c3bc81f08d7f 0x141a07ac0f5025e 0x36c3d8477589e2 0x1c8a3bcc0f903ea)))))))) (q (q (q (q (q (q (q (w 0x6f40f8487b898e 0x1b9400f836b000e 0x109c07c836301b6 0x21ec0778877007a) (w 0x3be1c580f70262 0x21f61e983cf0d0d 0x3be2f380b901de 0xdac3e88161000d)) (q (w 0xa0421380db1076 0xf4181887701f2 0x8ec43d886d026a 0x179c077838b01ee) (w 0x179c11380b910fa 0x21ee413830281df 0x209e3298235104d 0x3be20480ef0f95))) (q (q (w 0x220e2ca84ff0a49 0x194a443c4f10909 0x3cc43648898e5e 0x1b5c33640f3826a) (w 0x223621683a29117 0x3bc2ef488f870e 0xe3c1ca40ef851a 0x19f42548311071f)) (q (w 0x1a407c80db0f62 0x1ec61e9814b100e 0x3c43d884eb03e5 0x4cc39786650382) (w 0x2e420486750dea 0x3c40f8489181de 0x13ac449c6f50382 0x1c8c18a48958dea)))) (q (q (q (w 0x4c444a8215044a 0x102444888531112 0x1fac0f9431581de 0xe5c0a580f10a72) (w 0x1bd433288070382 0xf4c035882f0552 0x2e420486750c02 0x20ba078c31501de)) (q (w 0xc323f5c06b0552 0x146444a48898502 0x1ac41782a90ca6 0xc5407888530bfa) (w 0x1b1a078c0ef0812 0x159c358431580d6 0x1fe228cc5770a72 0xadc39185810706))) (q (q (w 0x1baa3fcc5990612 0x13643fc879d058e 0x21ac31e85610ae2 0x4e431585530812) (w 0x3c431780ef0b32 0x13a428c47f9851a 0xe0c294451989b2 0x21bc2c787510462)) (q (w 0x211c31e84fd0a32 0x16643fc862d0552 0xf4c31784090716 0x3c437a80b90c62) (w 0x1b9205cc0ef051a 0x1c1b180ef801a 0x3b406d842703ea 0x8a401e81bd0f6e))))) (q (q (q (q (w 0x1e0c14c829b10ee 0x1cbc33240f185b2 0x2e420480f10a33 0x16c35f40f18716) (w 0x13427b803d0a52 0xadc16a82d70b02 0x3d403586008d7f 0x1f440a587b1100e)) (q (w 0x1afc43b842706da 0x2e42cd838b01ee 0xf3c2a6857109b2 0x102407886810ac2) (w 0x48c11f40f58cf6 0x27c16b8263050a 0x1c3c1148217009a 0x8ec447867901ea))) (q (q (w 0x1a042a680b9051a 0x27e33d83cf01e2 0x7c425b82010a11 0xd8c1b687dd0a52) (w 0x1afc43b842706aa 0x15342b0838b01ee 0x3d4114878281eb 0x15c426c809f0cea)) (q (w 0x166c33d83cf0812 0x2e407886810ac2 0x7d204fc4090a32 0x6f400340ef81de) (w 0x1de4077817081e3 0x1f440a2836310da 0x109c1b6836b03e2 0x1a440340ef81e6)))) (q (q (q (w 0x9c4139856d01de 0x1f440a580f30606 0x109c1b584090476 0x89c1c582c310ee) (w 0x3ce263845881df 0x4c439780af0bfd 0x102413883030236 0x19cc3f5860e81eb)) (q (w 0xc0c139859501ef 0xdac294423f8612 0x165435b44c786c6 0x4d409280f7009a) (w 0x3de204823f0262 0x12c419783f7075d 0x109c2428401097a 0xc3c3e8866f0cd6))) (q (q (w 0xe6c0a58151070e 0x17fc0358807101e 0x8fe336838b0812 0x8fc09882730605) (w 0x1cbc30b857109b2 0x3cc07a80f70ac2 0x1162077c0ef0812 0x9cc18180d10056)) (q (w 0x15b443e80990f16 0x3bc1dd83cf10fe 0x27c11380b9013e 0x17dc0a8860a813f) (w 0x1024449851881df 0x3ce04f86f509d6 0x3d601780990e89 0x146207bc02f01a5)))))) (q (q (q (q (q (w 0x2e4204804d05ae 0x3ce07981fb0452 0x199411fc4090e5d 0x27c37a80f31086) (w 0x14a426a81f081e7 0x1664275803d0706 0x1ae228cc6f508b2 0xec228cc5190b32)) (q (w 0x89c28c456d8132 0x27e05c809f01e6 0x7c205cc06b0dad 0xc1a079c36b06da) (w 0x46c054436d84e6 0xa3404f85de8153 0xa362a98252813f 0x169a28cc4eb06b1))) (q (q (w 0x7aa2d3c5b10ba6 0x1da22d8c0ff052a 0x17642e845d387e2 0x13e61a884f90b7e) (w 0x17a2dfc4290b05 0x20a41c184690182 0x104439740c1807a 0x1ae601588668ba3)) (q (w 0x1c06c8071011d 0x1040dc81bd009a 0x7d401e81f503da 0x37c3b7829c8d7f) (w 0x1b9627984eb06b2 0x1c3e07f877d03d5 0x3c23a2c1e50531 0x20a40f8807100f6)))) (q (q (q (w 0x21e407f40f1807a 0x1da40f082988ed3 0xa62078c6bf01e2 0x1b9407846bf837a) (w 0x6e414c40f1813e 0x8a410b804c8dcb 0x119428b858e842f 0x36c14d4769887a)) (q (w 0x1043bcc0070edf 0x1e2e0f681f5037a 0xd64005836500bd 0x37c06d84d3011a) (w 0x1c3c08180ff03d6 0x1ec606c82168e1f 0x46c057c3d7015d 0x1fae29f82448f6f))) (q (q (w 0x2641f384390765 0x175c2e684e68ff3 0x232273c3510b7a 0x3fc2dec01701b6) (w 0xf42d885cd8206 0x1e2c3a2870e8baf 0xd6406f82968e1f 0x1c3c2e6804303c2)) (q (w 0x15842b841e19086 0x173629f847c852f 0x1d4a3a2c4f303e1 0x1ac12147538b26) (w 0x16602c871c8f17 0x9f4426851d0619 0x10441e788068e3b 0x52c392865c900f))))) (q (q (q (q (w 0x1c942cc80c08e4b 0x16c4034814b100e 0x306391803d1052 0x54415484f10cdd) (w 0x1044403885f105e 0xc3406184628b63 0x1c742d8888b0b2e 0x3a41ab84050daa)) (q (w 0xb9c07f806900e2 0x124023803d1052 0x16642f742e78182 0x1c7618884808b63) (w 0x199c0a887258956 0x15ca417c6170cde 0x209a42fc5670552 0x1bfc07e48278df2))) (q (q (w 0x159c15486d700d2 0x1d4415b8827046e 0x179c04f80c105ce 0xb9e0a588068183) (w 0x15c2078c0c101e1 0x10443e546ff8822 0x6fc0f640f181e2 0x166407885ee837f)) (q (w 0x3062f380c10612 0x1ae4426885f105d 0x1364186851d09e2 0x1c407483570daa) (w 0x27c07f82cd1052 0x116401e82cb0586 0x179c06082730606 0x3c618883368183)))) (q (q (q (w 0x1c8a28ec06901f9 0x158437f45d78bae 0x8ec41b870e900f 0x1ac17348278716) (w 0x8ec2fe865d0e1e 0x209c14042e78716 0x8ec2eb830305ce 0x72c0f542e78716)) (q (w 0x19742e886528e1f 0x179c04f82e710a6 0x166418442e78182 0xe2c11d85d70ba3) (w 0xb9c06085e7013e 0xd4438085ca85cf 0x2e43294351885e 0x30417388530bfa))) (q (q (w 0x8ec16181e085cf 0x3042f3809f0716 0x1ac30441e185ce 0x179439786d70822) (w 0x1fca060c1e10182 0x1b4407f8103080a 0xc241668459007a 0xd5c38745d78b32)) (q (w 0x2340748003002e 0xf407f810300c6 0x1c0616582cd08b2 0x27c0f085d70181) (w 0x2042060c2e70bce 0x10e423141e18656 0x202c2ba42e78b2e 0x1c3e100883e8baf))))))) (q (q (q (q (q (q (w 0x1b82356c87f0d59 0xb642c846e183fa 0x204625c88328fe7 0x1c5a388c4bd0e21) (w 0x12fc3a3471784e2 0x1e2611c87888e8f 0x1e7a3cbc49d0f2d 0x12d4283479f87de)) (q (w 0x209e26188308a0f 0x1b2a417c3c30f1d 0x165c3d546cb8942 0x1e1613a87848f57) (w 0x16822ecc5d90ee5 0x16e42cf45a18baa 0x168e2dc85a28b3f 0x16b22d4c5b90b51))) (q (q (w 0x16e42d945ad8b72 0x16d62dc85b48b67 0x1a2dcc55f105d 0x1ff402645d581ce) (w 0x1dce10a82250e46 0xa623fec02100bd 0xb5c14e482f85b2 0x175414d483181b2)) (q (w 0x1c140c180068bab 0x20de06f87ba9067 0x20fe015838100bd 0x217e1ed83d90c05) (w 0x219e1e383dd0c0d 0x1bc643386f10c05 0x219e14a82fb03e1 0x1742435c84306b1)))) (q (q (q (w 0x25413145d1844e 0xb0c13983030ff6 0x21be014804c90db 0x69a3aac2210ea9) (w 0x7aa05fc1a9017e 0x1940524877807a 0x12ac3104879821a 0x1414248487f8d42)) (q (w 0x2246214858a9117 0x3a2151c20d0545 0x224e08180ff00ee 0x1f9244ac0870205) (w 0x11ac24648978622 0x157444dc4a11133 0x1d662ab8758913b 0xcea44fc30f08fd))) (q (q (w 0xaec3ac433b8622 0x5341db48a18ad6 0xc1c16687fa876f 0xc04648a3861a) (w 0x229e15b8580914b 0xffa454c2cd0f39 0xffe1c4840b0856 0x22ae1c483fb072d)) (q (w 0xe62456c5cb085d 0xe6a1ccc39706b6 0xaec15148af86ba 0x22ce04380069163) (w 0x154c31f48b580ee 0x22e611b878a916f 0x22ee01e87510611 0x119245ec20b0611))))) (q (q (q (q (w 0x15443c748bf86fa 0xb9e1f282e69183 0x98a461c03d0ea1 0xb3c13048c5859e) (w 0x23260218370918f 0x10e436882e10b1d 0x13401e88929197 0xc1a449c43d086a)) (q (w 0x1e72466c2cf04d6 0xc1a3b4c3090ed2 0x9ac454c30d1152 0x160c21486d0919f) (w 0x178a468c2b708b2 0xb9c32b48d384ae 0x154c43986f90cba 0x9340f3830285cf))) (q (q (w 0x105e2e1841683cf 0x79a2e1c3dd0d05 0x79e01e826b08b2 0x23562a682bb0b01) (w 0x151c35085930d51 0x159c26484db11aa 0x160c1d3835091af 0x164c2fa854d0576)) (q (w 0x235c055838d0bde 0x15d4208835f081e 0xf5c2b382a50ae6 0x235e2a3867c86a3) (w 0x179a46cc3890729 0x151c35048db86a2 0x237e1eb80aa91bb 0x15c4470c4110b61)))) (q (q (q (w 0x151c32f48e38ace 0x89c181826b11cb 0x239c2a3863891cf 0x160415b82bf11cf) (w 0x23a62ca881d0a9a 0xaac2b384c909b6 0x79c08148eb91c6 0x153437c863d03cf)) (q (w 0xffc145882c91db 0x652145c5670856 0xffe2e285b30422 0x165447685f50516) (w 0x1a415582e909c2 0x23c60a5819291df 0x1e2447382f9049a 0x1a44778595103a))) (q (q (w 0x238c15588eb11be 0x23842ba48e38b62 0x236e2b388db11c6 0x20b2470c5470d25) (w 0x23ae2a688e38576 0x17aa477c2390f89 0xaa432148db91b6 0xaa42f048f3854a)) (q (w 0x23de45c85e091eb 0x236e46d85eb11ea 0x176a47cc5470c15 0x60c24948db91b6) (w 0x23f6020810291f7 0x236c2f248ff800e 0x2406208884691b7 0x179a481c2270181)))))) (q (q (q (q (q (w 0x159c2b98905854a 0x242620885ee920f 0x136c485c5470be1 0x6cc1778290921b) (w 0x171405685ad032a 0x237c03480fd01aa 0x10542078567121a 0x241c2f383d70ade)) (q (w 0xa4626488d48367 0x241c0d984e31215 0x15be27e85868367 0x159c0d989050ae9) (w 0x16b629e848c8367 0x14c4126826b11a5 0x120423d814b0a7e 0xc34113863c91ab))) (q (q (w 0x22fa482c26b119a 0x195c2e882d11126 0x241431586630cba 0x241417385430472) (w 0x198419987ae8cc7 0xb9c37c865f0cba 0x2414173c5530a9e 0x1c442f447af8a9a)) (q (w 0x17bc2ef85f1066e 0x237c034839311aa 0x15cc2b882ab0822 0x2392449c3d70ace) (w 0x23362a988ed119a 0x17642d281210159 0x103c174812187ae 0x235627084db0822)))) (q (q (q (w 0x13fc25b82270a49 0x198418886570c56 0x153c4768395120a 0x23b6299854d0aa6) (w 0x18ac08182271175 0x17d423985430472 0xe241458395120a 0x17a245dc4e30ace)) (q (w 0x20b421485ef117e 0xc442a186630512 0xe2445d839508e6 0x23b42ba82e907fe) (w 0x1a446a84e109b6 0x159c44984d909c6 0x40a144c3d711be 0x229c18343ff9186))) (q (q (w 0x2392331c26b120a 0x132c33185430472 0x1ebc27384cb8992 0x48626f81208f5f) (w 0x103c20a838d0f5e 0x1ebe17485670822 0xffe47383ff0c55 0x132c331854111a5)) (q (w 0x233c46944cb8992 0x198e1ae83950a82 0xffc453c23904ad 0x139c1458905103a) (w 0xaac26580690cc6 0x1a821ffc5670aea 0x151c48288e711a2 0x229c47244cb849e))))) (q (q (q (q (w 0x15d415583ff0996 0x15d415588cd0ace 0xa2446f80690f5e 0x236c1eb81b31126) (w 0x6ce2ed85eb0ace 0x17ac144c8f311ed 0xc34380828087ff 0xaa431482270612)) (q (w 0x236c0d983ff0556 0x19442a688d08997 0x17441868281059e 0x4842b945d1844e) (w 0x15d420a840f0822 0x174431441218ace 0x15d4208864b0242 0xba42b384cb1172))) (q (q (w 0x17ac46d81b307fe 0xa0c12641218bb6 0xa0e23686c88367 0x1b32090c1210bc9) (w 0xa9446b43ff844a 0x132e2c988ca88db 0x148a1a8c35111ad 0x1a9c43f837d09fe)) (q (w 0x1aa22e8c49b0d12 0x151c2e884e70522 0x105426c88d706a2 0x15d42b98411081e) (w 0x12942368567039a 0x208a148c4ab095e 0x1a1c35185d18656 0x11b436246638d32)))) (q (q (q (w 0x10442ba47018956 0xd42449c5670f5f 0x8ca1a8c1210956 0x148c292838303f2) (w 0x17bc2f984ff0926 0x22ee26c84a50936 0x22c62ef88b10be9 0x148a461c4f70afd)) (q (w 0x22fc2c6c54d0b1a 0x19d4340867b06fa 0x12bc24d88bb1162 0x104438084d90ace) (w 0x159c14883510aea 0xa4609084ab08da 0x23e21a8c2b70b1d 0xa4609084ab0522))) (q (q (w 0x2392236c56711d1 0xe6c034878903ce 0x11b426484e706ba 0x153442382970516) (w 0x7342ca83d70d52 0x21fa0f3c5470822 0x16640f3828b8a8e 0xe6e155884683cf)) (q (w 0x10442a386390d52 0x16542cc81e70516 0x160435441e78956 0x136429284f709fe) (w 0x1a9c32f85530dfe 0x10a446186a88517 0xdf445f87ab0a56 0x197c145855310fe))))))))) (q (q (q (q (q (q (q (q (w 0x9ac2a386890d4e 0x89c184830d056e 0xaac2ba428b8936 0x10442a385670c72) (w 0xf942dc869a88db 0x22fc32f84690852 0x1a2443f88cf06fa 0x79c145846d0a8e)) (q (w 0x159c25284af0956 0x484255829111f2 0x79e09084ab11c2 0xd1427d831906b1) (w 0xf9419584910f4e 0x1c14346869f06fa 0x1932145c54d0aa2 0xa2c35242919172))) (q (q (w 0x159c47a87ae88db 0x193415482908e03 0x1914388864a8523 0x1c4615582a90c52) (w 0x198c16785950ed1 0x1544173846d0936 0x1942173c49b0a9a 0x1eac27b84290afe)) (q (w 0xdf42cc852308ca 0x1914327864b09b2 0x1c4417388b90ae6 0x126c14487010522) (w 0x159c25284af0956 0x4840f385eb0bb6 0x79e27483588243 0x203a090c1210bc9)))) (q (q (q (w 0x155c446428987a2 0x1a44074291870e 0x11b6207857485cf 0x198e23d853d0729) (w 0x1b22380c205030d 0x89c18646c989c6 0x1da62ab83a28e23 0x1e9e2ab842d0afd)) (q (w 0x1eae15e85590b05 0x10e41d7487f8ac2 0x8a41bd8874911b 0x22c6137826490eb) (w 0x1e92141c4dd0505 0x11641308263030a 0x14ec2c044dd84e6 0x22ee1be834e9173))) (q (q (w 0x5443f5815108fd 0x8d415e82548fd7 0x8be11787a084ab 0x1e860fe81470391) (w 0x22fe15782a50c81 0xe2c33383bf0d61 0x1ac3f546b1870e 0x113e214844e8fd7)) (q (w 0xbc2461c0610141 0x14dc2b848cb8562 0x23462048574919b 0x7d40f584d30395) (w 0x1fae18887ea8397 0x90246ac8cd08f5 0x14dc23d48d78b9a 0xd7c20685c091b7))))) (q (q (q (q (w 0x15d2470c5750ae6 0x1ea2472c40d0aca 0x15041d348e78ab2 0xf44208844c91d3) (w 0xe9c2a0825691db 0x10c21e4c55d0792 0x137c2b944318b96 0x88c29245418ac6)) (q (w 0x23de2d683a291eb 0x23e621c85930b0d 0x208a46dc8db0ae5 0xda419148238962) (w 0x141c0fa80150a8a 0x1902482c4f102c6 0x2032483c2b30a8e 0xeba3e3c7c70e02))) (q (q (w 0x158439f43e187c2 0x2436092804c8e7f 0x243e1168277034d 0x2432488c4fb1019) (w 0x14fc36c490d826a 0x5fc13a82609227 0x33c083822e922b 0x9d40bf81ad01a6)) (q (w 0x34c08380ce922f 0x2236195888c9233 0x15ca39cc2750e71 0x54c27187b90a76) (w 0x2641f183b49237 0x247e048870a923b 0x134133c09504cd 0x2486115821908b2)))) (q (q (q (w 0x17343dc492384fa 0x15ca492c4e302a6 0x15c2493c56309b6 0x53430a480b9016) (w 0x7fc10181489253 0x400281709257 0x24be15082f2925b 0x3423f5c4ad0fd5)) (q (w 0x342498c0cd0016 0x60c13249338066 0x24de21a858a926b 0xcfe249833f0931) (w 0x6ba49cc10d0145 0xbc0d7493b805a 0x1ade16886b6927b 0x171249fc1ff0391))) (q (q (w 0x243418145b38b66 0x250e15887329283 0x6ba4a2c70f0b21 0x4343dd494782ce) (w 0x5ec4a0822b009a 0x436161826304c2 0x992032c0651271 0x16b41d3493982fe)) (q (w 0x25060b081ae8b5b 0xc3418282d11219 0x252e16c85889293 0x14ac1b2805b0709) (w 0x15842bf494d8a4a 0x25461578600929f 0x45c1dc49538bf6 0x994089826092ab)))))) (q (q (q (q (q (w 0x256629c83a292af 0x402470c92711c1 0x2741dc495b81b6 0x5ec16a826092bb) (w 0x22403c800692bf 0x258616182608113 0xa7a4b1c22b1275 0x41ab85d5127e)) (q (w 0x7222eac0e7000a 0x24fe162829f028a 0xa6c02f80ed06e1 0x6c00681dd03c6) (w 0x127c23e40ed8076 0xabc40241dd88d6 0x107c1ac41e38822 0x25960e0829e86e3))) (q (q (w 0x22ea4b3c1470311 0x36c003496987e2 0x40c07e804112d7 0x6fe0ae81be92db) (w 0x1d5a488c4b71221 0x20cc37c4757808e 0x23061e088c09067 0x1fa235bc5950d6d)) (q (w 0x13b40df449f893e 0x11b62b2846c837f 0x241a3e3c4b30f8d 0xfa43cd47e98556) (w 0x241e27985188f37 0xa42086c2710219 0x12e448b4291877a 0x24161118904877b)))) (q (q (q (w 0x70427584fb09ad 0x20e60aa8838922f 0x15e24b7c27304c5 0x1b224b8c4e10826) (w 0x4cc41a44a18942 0x15438a497380e6 0x7ee186830703f6 0xa6a38ac4d30531)) (q (w 0x6e40f5497581be 0x7160e2829883d7 0x7124bbc5490c7d 0x138c2b841c5858a) (w 0x5b40b4865f0c56 0x25e602081f482db 0x15da4bdc2ab0f5d 0x1c8c26745778556))) (q (q (w 0x25f62a28658899f 0x1bfa4bfc2b71059 0x240432c498189c6 0x261648381f09307) (w 0x1cca4c3c2b30f25 0xd9429249898566 0x4d43a143658a56 0x26361b0839e9317)) (q (w 0x9324c7c2c50539 0x1d824c8c0690296 0xd5442a476181be 0x14f42be83a290ab) (w 0xf1c3e2848d091e 0xd624c9c4a70abe 0x7a426b499589ea 0x1e0c172892b040e))))) (q (q (q (q (w 0x1c8c3b6829f021e 0x1d84021803d06b2 0xabc17841e9837a 0x24ae27689948edb) (w 0x26124cac5610eb1 0x43c0f48761042e 0x265e0de8299053e 0x193430987bf0c9d)) (q (w 0x24ac0f949998eda 0x1d5441d492b82ba 0x20e60bc88389077 0x19520f4c1e90d7d) (w 0x1ec414e499b855e 0x14fc2988252933b 0x26861b580fe933f 0x1a4a4d1c1e91309))) (q (q (w 0x268a4d2c61d0956 0x24024d1c1bd0ec2 0x85c4d149a7855e 0x19da418c1bd1062) (w 0x14d412849a9813e 0x544327425184b2 0x1f412642598d4e 0x14663b085189357)) (q (w 0x36428c821703e1 0x14660de81e9053e 0x19fa4ccc18d1331 0x56c4cc867d0f7e) (w 0x6f40f4892b0296 0x1d8610582b70ec2 0x7a43b084f303e5 0x268c4ce8519037a)))) (q (q (q (w 0x6f43a24761837a 0x56c3b686128f7f 0xadc30c84f303e6 0x14643b087bf0416) (w 0x1d8635f81e9037a 0x20ec0f980d91341 0x1efc02c876102aa 0x14640de81e90d7e)) (q (w 0x1643b9874480b3 0x16628c81bd03d2 0xac40f4c4110af1 0x255c4af804c8a33) (w 0xb962bd82e48e8b 0x1e4a3b0c4d9130d 0x5440c9476d855e 0x20ee27187968f7f))) (q (q (w 0x25e2410c15f1041 0xc4442c492b82c2 0x91a4ccc41112f3 0x244132499d829a) (w 0x268e0a381869343 0x1044d6c07b0205 0x3e40048032935f 0x24fe49f829a8013)) (q (w 0x40604380410201 0x20124d8c0310349 0x87c06048058822 0x24be15d892e9367) (w 0x26d625b837d0689 0x1074212891706b1 0xe7a4dbc2b30c5e 0x5840d4800f0016))))))) (q (q (q (q (q (q (w 0x26ee187839e9373 0x26f615782b30c5d 0x18f24dfc7910765 0xabc33f49c18566) (w 0x21941db86109387 0x219627f8492876f 0x1a5a4e2c0650535 0x1a3431386a90fd6)) (q (w 0x271e0f185ea8fd7 0x90a40dc5351035 0x272634b806b103e 0x904400c5451001) (w 0x27242a68535103e 0x27262a685350c4e 0x2b22e8c4b70ba1 0x27361ed89cb823a))) (q (q (w 0x273435082af0db1 0xe7a4e7c5450a6a 0x13fc1318591075a 0xc3c33282d9136e) (w 0x1a4120847f0552 0x19540a884ab1036 0x273c33e867f0cf2 0x153c2a885530a8a)) (q (w 0x8ec14285310a6a 0xeb62ee89c9014e 0x1ac144481b938e 0xeb4299881b0cee) (w 0x1ac15782429037 0x206c348867b136f 0x1a3a1d6c535075a 0x208c34e481b8a8a)))) (q (q (q (w 0x13fc47c4823865a 0x273e36c869a938f 0x27462a885351036 0x10e41f288d108bd) (w 0x14bc2c9837d13a2 0x208c4e749d1855e 0x274e2a8854f0a6a 0x153c2a289c70d29)) (q (w 0xebc4e3832e93ab 0x1a4a4ebc43907be 0x27544eb86d98db2 0x14d415789d113a6) (w 0x14d44db83ad1392 0x10844dd8336936f 0x19d425787cd00d2 0x19fc1ef83af0656))) (q (q (w 0x154433c84390a9e 0x13fc05484ca8f9b 0x1f3433b806b013e 0x26dc33f86790caa) (w 0x15442a783ad1392 0x223433a40a98aa6 0xf744db867f0cf2 0xeb44e480a90776)) (q (w 0x1892054c5510a9e 0x2a430f854f138e 0x2a61d689c90aa2 0x1c9a1d6c54d0be9) (w 0x1974265c59509fe 0x132c43947cd8d46 0x178c26580a8911b 0x1b724dbc3ad0aa6))))) (q (q (q (q (w 0x18ec2ca86b7121a 0x1a9c16784ab124a 0x153c05489b70cc2 0x1ade2a283ad0aa6) (w 0x1adc34a84cb0cb1 0xeb42a9854f0152 0x26de15482408d6f 0x26ee25784ab0d11)) (q (w 0x153429982890d49 0x14cc14449c980d6 0x1ac2a9854f0f9a 0xa2605486b71392) (w 0x1c9c49b850506b1 0x153c439869d059e 0x26d235bc5970aa2 0x1f9419583e5061e))) (q (q (w 0x1a5c3f5806b07ae 0x1f36446869c8e4f 0x1e0a3f2c3e508cd 0x27041848673044a) (w 0x14d409c878b0552 0x1a5c05485990df2 0x1fae2a682890a8a 0x10cc27d84ef06b1)) (q (w 0xe0c368852b0a5a 0x1fac22c84b10462 0x151434b809f0272 0xa2405482e90b32) (w 0x154434f87050df2 0x1d9c3e645998a9a 0x1f362a8854f0b2e 0x1fae05482890b32)))) (q (q (q (w 0x10e436d86d10099 0xb3c16982d110e6 0x16642cb87eb0db7 0x1a3a3f5c0a90512) (w 0x1ade2a886b7083e 0x1adc3b382cf12f9 0x165c17487eb013e 0x154c05482890b32)) (q (w 0x1a444f839e8b33 0x54429a82450a62 0x154434f83df0956 0x1c9c14446b78a9a) (w 0x1aa425581510e0a 0x15342a8869f0b32 0x1c9c21086b68e4f 0x1664144854d0d52))) (q (q (w 0xa2405487cd0b33 0xa242cc85970db6 0x14142c346b78152 0x196421c841906e2) (w 0x1f3416788730cc2 0x1adc2a78553013e 0xba414485990b2e 0x132c31242898152)) (q (w 0x2a42a986150a9e 0x2a62a682890c4e 0x2192144c2d904d1 0x16660bf83718972) (w 0x154c2f180a9075a 0x1a72054c54f0be6 0x19da1d6c54f0aa2 0xaa433446b7855e)))))) (q (q (q (q (q (w 0x23cc15786648db7 0x11e419b47278476 0x12e427f84948f9b 0x1e542494495865a) (w 0xf5c2e147958932 0x1fae4e388728b87 0x14c418884ad08fd 0x227e26484f890cb)) (q (w 0xe52479c2751271 0xf362998311079a 0x13249bc12f01a5 0xac49b497d8056) (w 0x1f9e19787e68057 0x1e123a0c1770e81 0x10441e6478585c2 0x26d60c18496926f))) (q (q (w 0x176291805d0a49 0x1ae6114812f0d71 0x1eba4e0c22f0d65 0x25c43749c98a5e) (w 0x2632437c0cd01a6 0x1fc3678385084a 0x263621f85868d9f 0x124247ac4b911e9)) (q (w 0x1d321d5c5870756 0x54443249d18132 0x4ec094804c90cb 0x27561b3842693a7) (w 0x1cea491c17f1245 0x5fc12f49d7812a 0x207c4e449d984ea 0x15342a286970a9a)))) (q (q (q (w 0x2776001832293b7 0x90c2ba8393066d 0x277e297853507a6 0x207c4ef85450d2d) (w 0x276c352828b095e 0x26425888f30c4e 0x183c2a8869f0df2 0x1e0a145c54d0152)) (q (w 0x207c12046b98d72 0x1534354853502a2 0x207c4798626903f 0x154434f86f90132) (w 0xa2c2a680a90c1e 0x207e04c88f28517 0x9cc13280711065 0x154434f86f90132))) (q (q (w 0x3342a680a90c1e 0xa2c04c82731262 0x2a430785510d3e 0x1eba479c6f90a9a) (w 0x1a944edc52f0552 0x23cc1f1869707ce 0xa2c139874d0ce6 0x154434f86f90132)) (q (w 0x1d362a680a90c1e 0x9cc4e981850e31 0x2643a6828b0e33 0x2a430785510d3e) (w 0x176a145c6f90a9a 0x2544120474d8152 0x23ce07780a90a6a 0xcd240dc5511035))))) (q (q (q (q (w 0xc3c4a8c52706e6 0x18cc26c8887042e 0x90437385730296 0x12bc1ec84ff0962) (w 0x1e6c1d986830882 0x196434880990d6e 0x14bc29a881b0a8a 0x206e3a6828b0aa6)) (q (w 0x1a644e482af0cf1 0x4bc06546998aa2 0x1e0c03d801f13bf 0x110410b895093c3) (w 0xecc31b839309b2 0x12c437385750ae6 0x1a1c257824309fe 0xabc3cd89c910fa))) (q (q (w 0xa2c29785350132 0x110640d86990e9a 0x110432e899b1391 0x20aa220c81b0aa6) (w 0x1c9c4de809f05ce 0x154c32a83cf0a66 0x110433d87af0e9a 0x902173c52f1036)) (q (w 0x10242264441855e 0x9040a885f09037 0x14d436c487d8a6a 0xb9c157887c8db3) (w 0x1dbc4f0800690fb 0x1c9c4de82d9132e 0x2640a882410caa 0x21f433c86550cfa)))) (q (q (q (w 0x154c2a8853505ce 0x1102173c74d0516 0x1c43af487d8a6a 0xc7c19e80070122) (w 0x222c27688fb090a 0x1d4a259c4b30a0a 0x21cc25986f50266 0x52c0a686351046)) (q (w 0x1544145854f10fa 0x154429a82af139e 0xb9c2f1828b10b6 0x1952259c5530e9a) (w 0xb9c259867910b6 0xa2c2a985510e9a 0x1a3c1f7882285cf 0x2a4303854f0d32))) (q (q (w 0x273c14582e70aa2 0x154433c8535055e 0x2194411869a8967 0xfb41f8868f0d0a) (w 0x153c05486070966 0x12ce173828b0aa2 0x23ca34cc0c31055 0x1a1a37ac18d0152)) (q (w 0xf8c1f4869110ca 0x182605486090d42 0xa2c2a285d107ed 0x17aa2e8c4b305ce) (w 0x174425983e31392 0x17462f782e7055e 0x1b62343c9c90cb1 0x182437a83e31392)))))))) (q (q (q (q (q (q (q (w 0x12cc17382af0ba2 0x18bc34c81da8ba3 0x10444ed884f0cca 0xf8c04c8677013e) (w 0x174430086550cf6 0xb9c14585530152 0xa2c25989c70966 0x12ce145888d05cf)) (q (w 0xb9c2a984cb0bf9 0x25ba265c0a90516 0xa2c16784b30132 0x178a173c4cb05ce) (w 0x1ce2173c2e70aa6 0x12ce01784bb0fae 0xd841ac843f075d 0x12ec0f0888b069a))) (q (q (w 0xd861f4832b005e 0x2543c280291381 0x187c13a828b13b2 0x2a42a8860705ce) (w 0x19ac2598494887f 0xa2c33c843f05b2 0x187c0bf80a90c0e 0x5fc463855105ce)) (q (w 0x2a4303861f04ea 0x10fe173828b0aa2 0xabc2a289c90c39 0x1f342b9449585ce) (w 0x125431184a90482 0x14d43cd861b07b2 0xb9c05485f70a5e 0xb3c4b74495855e)))) (q (q (q (w 0x26424a86190967 0xa2c05485f70c42 0xa2a24ac43f05ce 0xdc624a817f06e2) (w 0x19742a985450d0d 0x12562a983711336 0x52c26c86cf0a4d 0x12e411182410ae6)) (q (w 0x196431583e309fe 0x14d42548937124a 0x18541b086570a5e 0x21cc05485fd05ce) (w 0xdc44cd865d0516 0x125432f44cb8aa6 0x12562a983710996 0x220c1b2898d03cd))) (q (q (w 0x12d42ca84ff045a 0xdc430a88730516 0x12d624a855305ce 0x5cc1d5801710dd) (w 0x15c27582d1035e 0x26341ac830b070a 0x220c1b2894d0a56 0x165427f822d0972)) (q (w 0xd8424a827d096a 0xdc443985fd0c2a 0xa2c2a980a90476 0x271c21f405785ce) (w 0x15c3f5828b00ae 0x270c3d740578516 0x153c29785450d2a 0x6e40c4417380ae))))) (q (q (q (q (w 0x20bc31d89970512 0x9043cc82ad0ce2 0x14d4312817304b2 0x183404c87050476) (w 0xeb42a986610152 0x9662a780570cfe 0x20c145c729000d 0xcbc017870b019e)) (q (w 0x9d404c83e3123a 0x33c01787e68107 0x14d43fb82750132 0x9d40ed86710542) (w 0x96433f87050132 0x2a430685530cc2 0xb9e02b854f075a 0xb9c1f489370d15))) (q (q (w 0x20c34a81730d4e 0x1984054860d04b2 0x15c1d6854f0aa6 0x183404c87050966) (w 0x153c2a986610152 0x1982041c057075a 0x18341d685530ff2 0x20c35187050152)) (q (w 0x19a02bc0570a9e 0x1a041c09d137e 0x5ce0ad80a982d2 0x52c0cb820d0c7a) (w 0xb9e097871a84b3 0xaec1474361818a 0xa862b582370542 0xd960c282d504d1)))) (q (q (q (w 0x2443bb43718f02 0xeae03d8006870b 0x15fa173c0b705cd 0x240430e443f89f2) (w 0x255c05d89c0892b 0x5fc25c84968177 0x12d600680328967 0x132e02381090192)) (q (w 0x26023810f0011 0x7c003452f85c6 0xb8c0268535870a 0x3240c281830012) (w 0x264173826504c6 0x1f8a004c38b07e6 0x19342e8c311071e 0xd9c00e814b02d6))) (q (q (w 0x3e442a840306b2 0xdc431480391052 0x1c25784110562 0xd9e1c582af0c8a) (w 0xd9c304c2af0c25 0xe141dd83f30132 0x18a21b3c9010716 0x2404306c2af0562)) (q (w 0xd9e1b38661932e 0x98c06481850a5d 0x31c1b3452f84ca 0xfcc04c83610012) (w 0x24d400340098716 0xd9e061807100f6 0xd9c00488bf1201 0x17d41c583f30132)))))) (q (q (q (q (q (w 0xd9e45086488013 0x1a1e320864707c6 0x23fa348c041000d 0x1a664cb8817070a) (w 0x15043fa844b087d 0x103420986990c66 0x158442383610812 0x10fa34cc3f30132)) (q (w 0x103420986a18992 0x1b3e21687a70d47 0x1b662b088470eda 0x1fc41546f58c6a) (w 0x16ac2d0806e8e0b 0x46c0818035036a 0x8340a682f5048e 0x1fc1ce87050dea))) (q (q (w 0x29c157869907c6 0xd62fa8287090e 0x211c3b686cf0c3d 0x187430483e30ac2) (w 0x2424380350c4e 0xbb440d8704806b 0x1a8c3c941b58c1a 0x26543d381b5108e)) (q (w 0x15841f18649085a 0xeec01a86510c8e 0x20b201ac009090e 0x6d615d892f0896) (w 0x6d443886a1129d 0x211c3c9840d0826 0xbd62f583e30ac2 0x1a5c33988010f31)))) (q (q (q (w 0xbd624382f50c4e 0x22fc17a86870ca1 0x642004c009006a 0x215c2f64035841a) (w 0x240436c868e85eb 0xfa424382af0bea 0x17bc2f0800907de 0x2ec13240098bce)) (q (w 0x12ca1cec27502fe 0x1f7c3ac45ab865a 0x8ba343c95902fe 0xe74004469992ae) (w 0xe7621686868013 0xcfa343c5610b01 0x15241f9868709ee 0x98415b88b10132))) (q (q (w 0x224a19fc00904de 0x1a8e33986a1854a 0x1a7c2a488570d2d 0x22c404c83bb067e) (w 0x14d41b8433f8012 0x9bc173807d0192 0x2641f4852f06e3 0x2413782e700fa)) (q (w 0xfca297c33f0306 0x14bc00485358a92 0xac40b486348d9f 0x10b41d446d9800e) (w 0x1a3c36c89008deb 0xeec12683850dea 0x1c160c1807d04de 0x21c434782a50f5d))))) (q (q (q (q (w 0x1c2e2b0882d132a 0x21c433588c10cd1 0xfbc382870b0576 0xcfc004852f0d9e) (w 0x19cc15289988d9f 0x1a342a383710d52 0x2641f183e90d2e 0xd431e43718776)) (q (w 0x1c35481690956 0x9341c285470296 0x1a5c351807d04de 0x189c1b8853507de) (w 0xcfc0c180090d9e 0xe1c3b440358bde 0x19e421683bb0cee 0x1a0429785490cf6))) (q (q (w 0x1a01ac009006a 0x22c2040c0730102 0x9bc01a817f0176 0x7f40c440098012) (w 0x7d201ac2690532 0x51c14c40bb842e 0xcfe01a814784d2 0xf8c2f589a70be9)) (q (w 0x14be37a85ec86e3 0xdc62fa83710776 0x113641682ed0899 0x179c2f783710bc1) (w 0x2404208844c86e3 0x45c14f82e28d47 0x80c4b383b90f22 0xfa44588263065e)))) (q (q (q (w 0x932367c26f0132 0x1f402c83850db2 0xac422688710c6a 0xeec3678411054a) (w 0x24041b8826f0012 0x112c17940598522 0xdc400486ce8db3 0x1b3c2a4868e8d9f)) (q (w 0x20aa02cc37100b2 0xeec1d4470580fa 0x16602c8739885a 0x17ba3a6c5490c39) (w 0x5ca02cc5e700b2 0x934339863d070a 0x1d4e13782a50562 0x19cc1c282590499))) (q (q (w 0x9bc3a985750ace 0x1a43558627094a 0x1a7c1c38411101e 0x1a941dd83710d9e) (w 0x96600480590d02 0x9641c2c5490d2d 0x13202cc05906e2 0x80c064802912aa)) (q (w 0x9d4131826505ce 0x1ec14542598132 0x14e42df83b884cb 0xb9e2d9820e8517) (w 0x19021b8c74b04bd 0x25fc3ed436786ce 0x16ce02c838b07e6 0x16ca313c07b04b1))))))) (q (q (q (q (q (q (w 0xcbc1f980991006 0x3222d9c38b0012 0x269c324436186c2 0x16cc1f482910d03) (w 0x1ca440b82588b67 0x4bc064425984ea 0xe9433546a58052 0x19aa1d2c5390ad6)) (q (w 0xe942c182bb0752 0xe9421685ec874b 0x1a943ad83708d57 0x1fc4bf837184ea) (w 0xadc1b843a5874a 0x112c49782f30cd6 0x192403f82af108e 0x9641f983a5085a))) (q (q (w 0x16400483bb065e 0xdc61f785ea84b3 0xdc412c80990a5d 0x205212cc5b30776) (w 0x13439486a50c4e 0x9d40eb87db05ae 0x1642c1856b0cca 0x75e00483e9065e)) (q (w 0x1a9406481230099 0xe96011807b06e3 0x16413a87ed03ad 0x1c038837083af) (w 0x1c7c12f817b074a 0xfcc017882d056e 0x16413a838b03ae 0x128c47b41d784b2)))) (q (q (q (w 0xfbc33c867506e3 0xeec0eb867707c6 0x75e12c80090cfe 0x75c04c83a90cf1) (w 0xee20ebc2590776 0x19e404c83e9065e 0x9640eb8429085a 0x200c4bf41d78012)) (q (w 0x241f48263065e 0x75c29a805904ea 0x9d403e83608013 0x75c0048059005e) (w 0x96635a824c8013 0x244059836184ea 0x260eb80590012 0x17ba02cc57d091d))) (q (q (w 0x10b435140098012 0x2600485f48167 0xbca0ebc2ad0fe9 0x14be32082bb117e) (w 0x19aa29ac4a511e1 0x25f44ef45b38576 0xcfc16b82d5009a 0x5340c746278fce)) (q (w 0x6d42f246a3841a 0x1fc2f541b5908e 0x1c7e03f86468d9f 0x1c6a3a9c0990c4d) (w 0x26406780cd00a6 0x1d664d385ea80a7 0x1ab405985b30e15 0x128623584a08b67))))) (q (q (q (q (w 0x32c02789bf01f1 0x189c1b2804d025e 0x40a313c77f0132 0x1c02680410246) (w 0x1d6e31988311052 0x26ec3afc91308fd 0x15144158639076e 0xe7c1da830f0656)) (q (w 0x269c42384090eb6 0x1d4c1b282af0d46 0x17b400480990106 0x20c31386488107) (w 0xf141d440838012 0x20e0418365885a 0x250c34286b90c69 0x1a6c20884ab0ba2))) (q (q (w 0x151c34786ad0296 0xd941378549049a 0x24041826f00a6 0x6d447186408107) (w 0x26445f83b30852 0x6d21b2c0830012 0x20c1b28367117e 0x15242d98668836b)) (q (w 0xaec3344365854a 0xd9448085490e16 0x240da826f00a6 0x1a041c5dd0106) (w 0x1c43ac86470cc2 0x1b3a0dac07f00f6 0x20c0da88bf1202 0x17bc2f3808300fa)))) (q (q (q (w 0x6d61c0834c8107 0xd960488071019d 0x9d404c826500a5 0x1e7c3a7800684cb) (w 0xd9e01784c3045e 0x9d4029807104c9 0xea63ef82f284cb 0x996041800904c9)) (q (w 0x1bd41dbc6810d1d 0x334352871a8b67 0x1aaa313c07f04ea 0x4bc330c04d12be) (w 0x25403f827501a6 0xa433046818c4e 0x16cc31380950d02 0x99404182750012))) (q (q (w 0xd9448c83668b67 0x1ab4357807f005e 0x20c13a80090b66 0xeda132c2650662) (w 0xd9e13a86ad073a 0x112c4a784f70f29 0x192415788470752 0x19aa1cec39d02fe)) (q (w 0x13408d895f125e 0x1924017802b01a6 0x2541ce83c50d5e 0xd9c13a807f0c4e) (w 0x20c0048265103e 0x962015c5ef0bce 0x96613a807d06ca 0x9960398091019d)))))) (q (q (q (w 0x2404182590055 0x1d0418f800684b3 0x9941a5871304ea 0x2c41b0426584ea) (w 0x8c13a80070e52 0x2c604182590056 0x1cc048871b0199 0xac13a80090162)) (q (w 0x17d404182590052 0xc4420883948013 0xa2c12886590cbe 0x1e4414d402b8012) (w 0xaf415d86530772 0xcbc004802b056e 0xae2f385470666 0x20e15e82bb0ca5))) (q (w 0x2c6004854704fd 0xfca12cc2bd0bc5 0x2f41dd83330056 0x942015c00904fe) (w 0xd2e32b828b857a 0xd2c1f4828b0cb5 0x697 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,9371954901326381654134),(21,23203903383254975219037563301466179732299710210121),(26,69520245232862934083059862),(40,9445777926758532939921),(41,7969961814929762885780),(43,974901),(44,4686004476659773464639),(46,1153052362330144913),(50,117658147291287),(64,99516675203221),(65,837769594772398143),(68,14295515285),(71,716157013416116371),(79,121501739647029),(84,815246651384152210),(87,46732801212441),(88,628942759225152255035442405494),(89,38387748641263419956830273),(92,46733204037657),(93,1062944630822387852),(95,70124191552762045392953493),(96,6494033124647932264501),(118,4219248810406530747288944932692101),(119,8412471985915394564120),(120,468429892490010697),(121,995408229403304106),(122,68010010358599278637949081),(123,65289410679062857581273236),(128,990891435434918021),(134,106115422937257),(136,1004422576154566802),(144,66498742336053757865033769),(163,855786745819848854),(182,55012803256987374534230070),(183,1026915284316102803),(185,99517413499026),(208,855784545856962697),(217,58035154771588933200576660),(218,8560262138234951311496),(223,1058471818326024355),(226,129205569806511),(229,56221544649715656311455884),(235,292763115857453088),(237,1148520721666203798),(238,486445391383437348),(240,574474001664461016664517189785),(241,436895897461628953),(243,130307497607372),(244,59380138156092),(245,6899875013320668119180),(253,9445602261633181343881),(267,11879686302),(279,11879653534),(287,14831542325),(296,507959),(298,572022028224618549),(300,100064081485887),(306,315817929958885634541107285734208589332612),(307,7010591510957521100953),(321,481942341511651369),(324,1148520721598955670),(325,8523358263),(326,4161200178),(328,69825498636373),(331,8523710556),(336,571992890763812890),(337,292768064599334953),(339,32439150157865),(368,140200551833744),(370,7084410011900531949695),(371,3911115109377618837544),(378,117655663738965),(394,382838957366747161),(413,3837377679278167687241),(415,8486358060652213633174),(416,999917328266346633),(421,65590941018057030752600129),(424,1153061708313116735),(438,9445602264933259804825),(440,4353895523840026140745),(450,139650124464212),(455,257522056942901639629253148693),(460,396363501956341780),(461,69825162862637),(466,6789185538379278893189),(469,89070710726802),(470,15436791927),(478,69823435900436328175796360),(484,463918595274367001),(486,4390780006437726363721),(496,999917329072070854),(511,1062955626542694545),(523,3911142140323983687756),(536,1765480329605013594),(543,314473646569893875051563532364),(544,35737685082148),(550,314472436869256960633098215485),(551,1004356049123803168),(556,106115691372688),(566,6107603004),(586,7822176161815746543656),(591,486445391383535689),(592,56631627194409),(601,127006882062505),(602,900812295524974729),(611,1153052361323290800),(613,4056954869442127651517530127909012),(615,106115422888080),(622,1040437629076840592),(627,4021867644610805334060),(636,499957839600238668),(643,8707903660212067082409),(652,486442091774746669),(654,120957017735189),(663,6862999513176230756384),(666,11073806377),(672,7181140013),(694,8191327264457341984921),(695,140754603040990),(699,549498534341599277),(710,77379960363496781145694330),(716,140203236188329),(718,220459195646028),(719,3350797),(720,3252501),(721,3350805),(723,2498849),(724,3350817),(725,1040449175090028713),(726,531481937547296855),(728,17248559200),(730,3350845),(732,423386199433338905),(733,3252549),(734,64079968332597566670831765),(735,1004372544080232510),(736,217710416576588),(737,116561655046169),(738,224307486343244),(740,855785096552456355),(742,486445941139071012),(743,1153027619291398207),(744,257522057127387096415266742308),(745,8302034753246343725209),(746,120409074008211),(747,414379549934452756),(748,216061149134924),(772,810740296265998376),(774,98967589756989),(817,32644834507276465109377092),(835,69826908110910),(840,95118628634765),(844,828762948629766310),(848,53332018733115),(849,35737685041193),(850,6789163011584847675537),(856,68916151253383460843855930),(857,8523224525002375504008),(858,99517145063570),(859,954868679756455989),(861,15100919969),(862,140202833854654),(863,104466155413667),(864,7248289851),(865,9445602257235738886297),(866,7248248891),(867,32989040254996),(868,468429893160771625),(869,486445391383207977),(870,1062946280693858449),(872,9445746397716004733073),(873,436884902144081945),(874,71335257271255916770336908),(875,3959857172),(876,3579096243395906486332),(877,954865381221572661),(878,1153027620231028896),(879,106114550341790),(880,126456052408487),(881,55528894382125),(882,104466155430061),(883,270245118056177705),(884,14831943740),(885,12752216223),(886,126457260343401),(887,1044961022464073892),(888,117661167190105),(889,106114751733918),(890,572022030372372567),(891,999920078253711519),(892,17047142519),(893,1071983720276500646),(894,56628070391844),(895,67077457846357),(896,1076460377775333538),(897,833265447134036008),(898,8117409666179983057049),(899,1049449226176331828),(900,8560302678878136615048),(902,69218419556783805007446152),(903,131403183644834),(904,1153027619828375712),(906,130307900031163),(907,8560158545546373832840),(908,8523265057398015074454),(909,828762947555868816),(910,3984965149813551734820),(911,810732055566123060),(912,869295345141883030),(913,106115691405456),(914,3984951630217771032612),(915,105565599014965),(916,828762948092846230),(917,70124191579785292424700040),(918,8560158544446727987336),(919,6174498869),(920,1076465322825826422),(921,69825766850605),(922,1040450275608436886),(923,140754603008190),(924,977350946047402071),(925,1148519072331456662),(926,8560118012050081652872),(927,572022031244599351),(929,102815142985872),(930,6899911046515465175184),(931,1031425481348817032),(932,8707705472689861066915),(933,824251651749822608),(934,99517077291048),(935,8560118009301034098824),(936,140200686117008),(938,97318390276254),(939,12550676639),(942,128656552190107),(943,31435797858561011438919716),(944,130300651151405),(945,436897548071370772),(946,102816015409296),(947,1153061707440644286),(949,869299194036560032),(950,69826236653621),(951,12752216211),(952,102816619552941),(953,869297544299389098),(954,1044961020786090153),(955,102814404739219),(956,104466155323524),(957,70124745022643749386526856),(958,842268249550971024),(959,12550856863),(961,102816619536528),(962,1148518521636069520),(963,6174507059),(964,8523309111),(965,382838957232504857),(966,102816619536525),(967,531476438982516821),(969,8523710524),(971,59380540940324),(972,35738087759908),(973,1040449724912951449),(974,12953460894),(975,8560248627436069265541),(976,128654404575399),(977,88515048620092),(978,824254399589310608),(979,572024230268117079),(980,64875347238965),(981,572024229194113079),(982,999917878961758361),(983,67076719550524),(984,102816216883355),(985,97318457319582),(986,9445602264932320223377),(987,88516390723609),(988,29140413947940),(989,106115422937242),(990,382838957232390169),(991,57181383073833),(992,486445941139144740),(993,9445881489759491457198),(994,56629010030642),(995,69823915659915026832359586),(996,968375087236694169),(997,12483002421),(999,128655344099495),(1000,1062962223813861540),(1001,455615133428830169469295992983),(1002,9445795942808658911401),(1003,90714071851061),(1004,120957017620501),(1005,968378385771602073),(1006,9445777922363506688176),(1008,968378385838825625),(1009,3726679202636424093716),(1010,77379554490086765215948960),(1012,125906564128813),(1015,1153049061915754607),(1016,1040435979876753577),(1017,1148548761762881719),(1021,106114751766686),(1022,62870636635070970534658181),(1023,47832917008434),(1026,436895897126084633),(1027,69826236915797),(1028,30240126902308),(1029,486439343197167636),(1030,1071984270166909129),(1031,436897548071485460),(1032,15503581353),(1033,9445881510651823202480),(1034,89070710726788),(1035,10872889493),(1036,7919296565),(1038,139650124464228),(1040,869294245496037524),(1042,70125113957525223174881433),(1043,905324691513983121),(1045,8117409666179446022292),(1046,69826907979838),(1047,140200283398314),(1049,1144006124372000887),(1050,990894733097336979),(1051,120409476784311),(1052,1040434329870999715),(1053,56631627194404),(1054,981896881503576235),(1055,7416383839136856023180),(1056,118761685434463),(1057,129205368479917),(1058,9445602264933326987424),(1059,8523579452),(1060,633883636688580848761388843102),(1061,9445602261633785397393),(1062,62870636635070971071570060),(1063,50581092016169),(1064,140203773345996),(1065,450613),(1067,64877092331605),(1068,414379549934518332),(1070,1053966022695436475),(1071,109961364119641),(1072,92365151182893),(1073,105010273116210),(1075,636372513937346227216120504460),(1076,1153027620231143584),(1077,981896881705017517),(1078,7121285486199130292377),(1081,14362787959),(1082,1153052360249286801),(1083,792728653582860433),(1084,117659959255191),(1085,58337459990946486061293618),(1087,69825297129527),(1088,56629010030645),(1089,9408902454662783312048),(1090,1067476271821963476),(1091,1044961020786090148),(1092,633883637500336694137533497496),(1095,4686004472810476068949),(1096,140754602672223),(1098,990891434562388101),(1099,31435797948646749223813140),(1100,64878166204517),(1101,64878099079209),(1102,56631627276329),(1103,499959488867680332),(1105,9445602261634725028000),(1106,7822230224806176006290),(1107,7919329335),(1108,1153027619828457632),(1109,427891998285537300),(1110,1765463836863447126),(1111,4021804587618616844308),(1112,824258248752439446),(1113,99516675170450),(1114,12148031637),(1115,100067638698036),(1116,572022031244574771),(1117,8560302678878136598664),(1118,1153027620230922289),(1119,102266661511229),(1120,6308946005),(1121,819742003801809045),(1122,1148524020201087126),(1124,8707854109071898083501),(1125,35738289045549),(1126,7248568412),(1127,1153027619761332384),(1128,14832058428),(1129,12214779954),(1130,486445941139406916),(1131,3984965149811873849380),(1132,414381199403425860),(1133,486445941139210300),(1134,123157449834592),(1135,5704458260),(1136,1783492529426800700),(1138,6510305340),(1139,69823149563957),(1140,64877092331571),(1141,69825297129531),(1142,436900846605959193),(1143,56629010063415),(1146,9445804952208480247977),(1148,140203706294487),(1149,1071984270166646947),(1150,990887036515942533),(1151,8117346604238918287506),(1152,69825498619964),(1153,7121222423154057019445),(1154,1040457421427155113),(1155,15906586797),(1156,15033147477),(1157,1482852),(1158,12953436321),(1159,8560158544446459527332),(1160,129208120172745),(1162,1040435979809530009),(1163,129208119943341),(1165,55529364168749),(1166,968391031162069145),(1167,64382716314359581811826824),(1168,58337460022481032725184665),(1169,8523265057399088947353),(1170,57181383073837),(1171,7181475900),(1172,6715371477258046119973),(1173,1062946280693899397),(1174,1026919682362613907),(1176,7969822190145161576581),(1177,4381495706021261492624337459609732),(1178,1040432681274597526),(1180,1040432681274646678),(1181,70125113957525223174865041),(1182,70125113957525223174865049),(1183,8633945524040033935514),(1184,70124486732196270763475077),(1185,69825766891565),(1186,9408839381174296338594),(1187,70126146975193350909526149),(1188,1153061705292906672),(1189,1153061708312830135),(1191,69826908110942),(1193,864790094702682136),(1195,101167352037535),(1197,990894732292022412),(1198,999917328065290387),(1199,842274297670394025),(1200,869297544769233062),(1201,70125113998062017867710609),(1202,129205167038618),(1204,8560302670631463493768),(1205,102815210102916),(1206,8117409660681149743252),(1207,869299193969320086),(1208,55531847393340),(1209,8302025727903804891283),(1210,14698397883),(1211,117110202613812),(1212,3726656682439263985724),(1213,549492486557884461),(1214,905319193217540233),(1216,549494686386659373),(1217,7822239212210529730614),(1218,981881487401238668),(1219,69826236555309),(1220,69825766793261),(1221,106115422757018),(1222,1153061708313092311),(1223,869297544165146778),(1224,101167216762901),(1225,38387195193896963911598121),(1227,12550774947),(1229,864791188107345973),(1230,270245117720600596),(1231,6644285495),(1232,828762947891437715),(1233,819750801170038951),(1234,1026937274548166740),(1235,572010484694786101),(1236,995412078766850101),(1237,101167217803417),(1238,990879889220534405),(1239,990887036515983493),(1240,4056937535863762914958918949142660),(1241,58337054131051664845045813),(1242,1044962120432017571),(1243,32439150198820),(1244,4706063786954326470570747131904133),(1245,125357748199465),(1246,105564659490869),(1250,963874786412527767),(1251,140203236532439),(1252,65427452108860),(1253,53332220059673),(1254,6510092313),(1256,7932969249239876427929),(1257,106114550341785),(1258,1008927827197329605),(1259,1148519072331456665),(1262,954875284611965091)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2479550,get4 s2479550 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2479550 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd2c33a83e90cf1 0x94a015c0090056 0xaa1a5c7ab0a76 0x13e42c0402b8e72) (w 0x104414b84db09c2 0xd86416842b0ac2 0x1c3bb82a50cdd 0xd9e15885de86cb)) (q (w 0x3e400e840313a9 0x19ba1cec0410206 0xd961b282a5132e 0x1ddc1d4c997000d) (w 0x3c41528667076f 0x26ec1b3839d06ca 0x265c1ce80068897 0xac433486330eee))) (q (q (w 0xfa4124844b054a 0x31c06280c30776 0xd8434d444b817a 0xd86243844b0d1e) (w 0xd84225c9010bd5 0xac004827f0a8e 0xd860b4839c8057 0xae00482590055)) (q (w 0x223c32c842d0695 0x96401580090776 0x1684036402b8012 0x138421587e30b82) (w 0x158420886ff09b6 0xaf4311823b105a 0x185405380b10c3a 0xfa430d800904fe)))) (q (q (q (w 0x1874447802b0c3e 0xae2f383bb0056 0x125c24881430e01 0x2c610688ca80db) (w 0xd843c483b70cd9 0x30c13f80b10c6e 0x188405e80c7018a 0x19ec004865d057a)) (q (w 0x269c32c402b8056 0x24128863f017b 0x31e4d3863e818b 0x31432a87a90c85) (w 0xd9448040c58012 0x5a42a3809301e2 0x56c003807d049a 0x26ec05885df02d2))) (q (q (w 0x17a403e824d0a8e 0x8e4152828e81e3 0x1ddc033866901aa 0x5a40ad80070126) (w 0x15840588633049a 0xeec1f980f10cb2 0x223c2f640f180fa 0x96607883e90776)) (q (w 0x1a3c13fc42d10fd 0x3c41f482590cb2 0x966049877681e3 0xac00480f10189) (w 0x2415e80bc818b 0x5140b68006817b 0x1dbc14c85610822 0x2f431f807d049a))))) (q (q (q (q (w 0xadc15e80830cb2 0x179c0158009018a 0xfa4447861e817b 0x2a2062c61d0776) (w 0x18441268259132e 0xa94158807d0c2e 0xfcc4d389010c26 0x2f430c861d018a)) (q (w 0xc92015c5ef0056 0x1ea432440bd802a 0x178c13f82bd07c6 0x179c01580090a92) (w 0x1ea42a4864a818b 0x31432e867b057a 0x962015c0090056 0x1eb410b40c580e2))) (q (q (w 0x1c0b4804103ea 0x18ac21480c5132e 0x18fc22684d90ca6 0x104437f82a50562) (w 0x196c4c18561134e 0x2432c83cf0056 0x2432c83cf0166 0x56c3a4402b8516)) (q (w 0x3c645c82528167 0x123a015c02b0bcd 0x25941ac416d894a 0x25c1d8425981b6) (w 0xd2e18f848484ff 0x1eaa12ac2550bc5 0x158415e88470db2 0x956004825486c3)))) (q (q (q (w 0x25da1b2c2a50c59 0xac12a80090516 0x9562a486128057 0xae2f7802b0bcd) (w 0x17420f5c21303d5 0x31a109c3cf0952 0x57c4d540c784f6 0x260a1dbc27b0763)) (q (w 0x9340af862b0562 0x269c31f80c700fa 0x242f3828b0caa 0xedc31940c78056) (w 0xd8415782b10c8e 0x2406386590cee 0xabc1b0402b8056 0x15242f080090bc6))) (q (q (w 0x6a2004c5e70056 0x211a015c15502f2 0x242f740c78722 0xbac0c840098bea) (w 0x15a4215858286c3 0x5440a684e68723 0xf461e880ac8857 0x22d2226c5b50b89)) (q (w 0x80436a448f932e 0x16ce27085708ad3 0xf422dac4db0ae1 0x12bc0cb43d1823a) (w 0x241e885da8ba3 0x189e04e83b28c43 0x188232fc4f10a59 0xc8a310c57b05d2)))))) (q (q (q (q (q (w 0x18842f74661802a 0x19b604882628c43 0x19be35a81730c21 0x6600580191175) (w 0xf041b884a300b1 0xe1c1df83a280b3 0x19de2618708877f 0xec4318467b8662)) (q (w 0x202340c6891286 0xf9c04c80530e52 0x6160c282e28d57 0x1a9c4a183b10c75) (w 0xfc401786768763 0x1884355868b0662 0x1a9e01480d28c77 0x19dc06780990661))) (q (q (w 0x16aa067c3f1005e 0x24ec02645ab87ce 0x19a33bc4c3045e 0x91a04dc09b01ae) (w 0x265c40b40d78726 0xd6421181028727 0x106c21182588d5b 0x1ae601e87428d5f)) (q (w 0x1b3e06d86af01f9 0x3fa36cc99712d9 0x1c0614e81b90d76 0x1044c287b101f1) (w 0x1abc1ac80070382 0x205c36c841b0846 0x1c2645f89970266 0x96214ac29501f1)))) (q (q (q (w 0x1f42385c95b0086 0xc9c093801b042e 0x1c4e4cf847a864f 0x16ca01ac9c50069) (w 0x52c1b045b3882a 0x1a721b0c26f1356 0x19b4337469d82fe 0x151c31f47399356)) (q (w 0x22fc1db83648e83 0x10be42b842e8e93 0x15f61e0857d0f1d 0x1afc3a9c9af000d) (w 0x7f44d147598ede 0x2f61b480bc8eb7 0x27423b4c2791355 0x156c1df478184e6))) (q (q (w 0x19b6137866c877f 0x26aa0f0c3e903c1 0x634090479184de 0x132e08984ca8243) (w 0x16aa355c26f0d55 0x152413245ab87e2 0x1e562a883a684cb 0x1d220f0c4bb03c1)) (q (w 0xacc48d47498562 0x1eae254871c8f53 0x5b2132c02f04c9 0x1a7430f416d8aba) (w 0xd1a2aec7e104c2 0x2743bb434792fa 0x1dde13689388d3b 0x9a23d6c26d0fe1))))) (q (q (q (q (w 0x153444d426982fe 0x2a23d8c5470be2 0x9923e6c9970d9e 0x33c1f884c30032) (w 0x1844367866e8033 0x1f40998943049a 0xf4c17a40cf8c46 0x17742a6868104cb)) (q (w 0x128c24e86888d03 0xcc400c86808fa3 0x188424385dd0d56 0x176c2a387b10a9a) (w 0x1a0636780068033 0x18d41c383c10f29 0x1884099824d0f9a 0x1aae2a6894300fa))) (q (q (w 0x1f435583e700a5 0x63a355c54d0c42 0x52c3e68639041a 0x1aac03e8133049a) (w 0x22c20c7c54d0c42 0x19b4048809b030a 0x26ac0ad8169000e 0x250c2f9807d0bbe)) (q (w 0x63c2f8857b05d2 0x18920adc5470bb6 0xec20c2c54d0c76 0x1d121d8c6250a8e) (w 0x16ac0bf83bd0052 0xef42a380ce877b 0x25d41ac40cf80fa 0xc7c4b443bd9086)))) (q (q (q (w 0x19ea012c4bd004a 0x9d401787db0fe2 0x6c00345ab87e2 0xde427988c88c4b) (w 0x18ee47487fe8c73 0x122233dc2b10c55 0x21da355c4c908de 0x171214ac03d052a)) (q (w 0x227a3a2c4e509be 0x1e4c423835f07f6 0x1e56277848487f7 0x1a269c4d3053d) (w 0x1054273425984b2 0x139a3e6c40f0f63 0x9bc3f047df8992 0x1f9e2ff866b0fc3))) (q (q (w 0x181c137818f0ab9 0x6415d82b70fce 0xadc2ed826f0fc2 0x15761e082f4831f) (w 0x1ce23f0c3a10a9a 0x1eb430b47e784de 0x640ad87e68fd7 0x1f840c747e784de)) (q (w 0x19b40b98790831f 0xadc0c786050c66 0x265c47f41738e66 0x18ac099807d12e6) (w 0x19b62fe818f8106 0x5ce15e873302e6 0x18e427983270205 0x265c1de88b50086))))))) (q (q (q (q (q (q (w 0xadc3f385ff0bf2 0x1c1431943278576 0xc9c30286338cd2 0xac433682b10576) (w 0x186a193c2bd02e6 0x12ac254868b122a 0x205c36c466d893a 0x18a4099868b932e)) (q (w 0xcfe04c833e8e0b 0x1d7a336c66d1131 0x22b421f475f82a2 0x112433687918bb2) (w 0x1572336c54d0ac2 0x103c336855d8742 0x158449388470b66 0x17ac2ed854d056e))) (q (q (w 0x18ac09987588cdb 0x19b42fe80830eb3 0x19b615e82b70e66 0x18340e68705117d) (w 0x19b44a98705855e 0xc9e2f882e9064e 0x22d44ad831b000d 0xef44cb80430c72)) (q (w 0x36c380466d8bf2 0x10c31c831b000e 0x1ccc2fc83bd132e 0x1c0615d85ff056e) (w 0x1c044a982b10cd9 0xaec15b82e90bfe 0x1c06017873c8cdb 0x12744d287ad0d29)))) (q (q (q (w 0x1cf615b87e68d2b 0x18ca0c7c2bd031d 0x5cc158818f0e7a 0x5ce193866d0576) (w 0x35e0a880d70ebd 0x18e4081831b1029 0x265c4ba83590086 0xadc2ef88430266)) (q (w 0x19ac13a80f4831f 0x211c06b857d0c2e 0x3d62b0854d0afe 0x5fc13a82231049) (w 0x127425586710c2e 0x174c21480f50936 0x63c31686410266 0x1d6207ac7330576))) (q (q (w 0xadc07a80830e66 0xc9c33685eb057a 0x19b40b9870502e6 0x640ad40f5864e) (w 0x3d42f8415b84de 0x24310860481eb 0x5ce2a6857b05d2 0xac421183bd0bf1)) (q (w 0xaec2ff8409108e 0x63e0b980f5056e 0x56c00c80cf0761 0x5cc0c7831b84de) (w 0x211c384860c864f 0x5cc07a8409064e 0x1fac1d84327831e 0xadc137815b0032))))) (q (q (q (q (w 0x22fc2ba457d8576 0x102419385610afa 0xc9e0c7817301ea 0x106c211886b0c55) (w 0xaf415b88470562 0x3d419380830812 0xd8439c432782e6 0x9bc34a8943108e)) (q (w 0x5cc07a8409056e 0xc9c32c8693031e 0x1adc2ba418f857a 0xc9c2b0818f0c8e) (w 0x5cc17480f50812 0x176c18d817281eb 0x35c423418f8bc2 0x47a06bc4ab055e))) (q (q (w 0xbc4179820f0b4e 0x35c1578733041f 0x5cc224818f01af 0x132c171418f81ea) (w 0x98c3bb820307e2 0x4cc04888b1019a 0xec403e89ab0cde 0x9bc2bd82e91286)) (q (w 0x1784137815b0032 0x11240c780d702e6 0x17c42ed80f502e6 0x63e261852a81af) (w 0x178a101c40f11b1 0x3d412840d781ae 0xcac32440d781ae 0x130c38040f58c9e)))) (q (q (q (w 0x35c2f542e384f6 0x1e5218dc54701af 0x151c4a943278632 0x71c14c436185d2) (w 0x17a402c85f28763 0x1f6c2d587f10bda 0xadc2a685e304ea 0x1660b985db057a)) (q (w 0x16922bec8570c91 0xbcc2a0811f0bb2 0x1696423840f082a 0x169e02c81730892) (w 0x6340b98449041d 0x75a02cc5a700b2 0x1d142ee85a9023e 0x103c02c81730892))) (q (q (w 0x1e3a08fc793108e 0x153409985d30852 0x33c00c818483af 0x65200cc15b04de) (w 0x75c1068791094a 0xccc22480190c26 0x211c20a840f0812 0x1d042a685410ac2)) (q (w 0x5cc06b8059023e 0xcfa00cc2bd0bb6 0x47e30f80cf8f36 0x47c0a680c7048d) (w 0xf0415b80590bb6 0x31e15e85e30032 0x47c0ad80cf0c91 0x1d0415b85db00b2)))))) (q (q (q (q (q (w 0xf0406382bd01ae 0x169415d85e50032 0x215a00cc1730892 0x265c34040c78a9a) (w 0x33e31a83930266 0x47e26488410afd 0x75e04c818589ce 0x1a107c54d08e2)) (q (w 0x83c3158997018a 0xaf41f88561019e 0xcce04c811e841f 0x83c04181d70cd5) (w 0x103c20a8793018e 0xfc42b08471108e 0x5cc06b854d004a 0x75e15d80190bb6))) (q (q (w 0x211c2078415041d 0x211a012c0250f26 0x2642b9811f0f9a 0xf0401280830cd6) (w 0xfc42b0847103ae 0x176c0b980d70a9a 0x174a00cc2bb0032 0x20b417984290236)) (q (w 0x962a688470812 0x11c42c087df0f25 0x103c2b0854d01ae 0x265c315411f882a) (w 0x47e08f884683af 0x5cc2ed80190049 0x65c25287908033 0x211c20784150a82)))) (q (q (q (w 0x53410685610a9a 0x12bc0ca40258fc2 0x943a0815b0c8a 0x83406b8449057a) (w 0x176c02c80190bba 0x5cc22485a502e6 0x4cc0628752804b 0x18c43428059932e)) (q (w 0xe4c09988fc818b 0x612067c635019e 0x33c04c83e708e2 0xcca067c54d0ac2) (w 0x33c33584e707ce 0x15342b082bb08e2 0x18ac02c865a819f 0x1e4c06380cf0106))) (q (q (w 0x211c204840f082a 0x942ed80d702e6 0x21740624059857a 0xf4c31886671086) (w 0xadc15d80590782 0x9400c85db02e6 0x198200cc025023e 0x7d4443802586d2)) (q (w 0x12fc27881630446 0xd9202cc6090c1a 0x49c07c40838562 0x31e15785e0818b) (w 0xe2c2a540cf8a8e 0x10fa067c0cf023f 0x5a405d415b8852 0x5ce00380bb8082))))) (q (q (q (q (w 0x1b3a0c2c0d901b6 0x1de03b895b0d72 0x15343108101000e 0x33c0c289970203) (w 0x1abc1d44185932e 0x2ea0cbc54d0c42 0x65c0438041018a 0x2ee067854d0c42)) (q (w 0x33c05d80d902e5 0x153431086af132e 0x40406740bb830a 0x136414b8409132e) (w 0x2ec27984eb0eba 0xa942f240bb86ce 0x52205dc0bb018b 0xf5c05640cf82ea))) (q (q (w 0x40c0218358815b 0x40630889751086 0x6542a384ab0be1 0xbbc46f80690202) (w 0x46c05d88470812 0x242a080c2b7015a 0x40608081739286 0x57c0f6877d0535)) (q (w 0x5d60af82230d9a 0x177a0c2c0690155 0x2ec3c984d902ea 0x4060b98101056e) (w 0x17820bac6d90c51 0xf5c0cbc0ab00d6 0x1a42080c101041b 0x5cc2ef40b38166)))) (q (q (q (w 0x40c07e80db0166 0x102426c80ab00d2 0xbc410588470f26 0xf5c08082f30236) (w 0x1792059c20d0176 0xb9a080c0b30576 0x1054264812102e6 0x1e4c2c08409081e)) (q (w 0xe2c0538561108e 0xbcc08d82f10166 0x65c05d854d0202 0x164c3b340b387ae) (w 0x18f431b86350177 0x158c1ae859c8203 0x11b42ba857910b2 0x65e272857882e7))) (q (q (w 0x762106c4d50f41 0x10c44a4037806e 0x7661ac80070846 0x23720cbc415032d) (w 0x17142cf803709c6 0x2ec2368541032e 0x2ee15b82990362 0x21c01c84550205)) (q (w 0x17b201cc7f30b12 0x2b4177811d0176 0xdc271881c8177 0x15040cb85c50b3e) (w 0xa640d880bb08da 0x2b417782b70166 0x2ee2a882f4806f 0xde1eb80370742)))))))) (q (q (q (q (q (q (q (w 0x17ba0cbc0b30201 0xa640e086bf03b2 0x4740cb876f12ea 0xadc2a988570236) (w 0x65e01b83d7015a 0x1c01e80870d59 0x1e0c4ba876f010f 0x178c2f786bf0382)) (q (w 0x19720d8c2990bbe 0x21c3c141d983b2 0x1afc14c81c103b2 0x1b32043c9750ede) (w 0x5a4442839d00aa 0x21c45a80070206 0x7040ec8783007a 0x25d43b781010d7e))) (q (q (w 0xe400340878532 0xa240a3804d041a 0x1dbc14c86370c56 0x6c201cc29b01b2) (w 0x46c08e8037032e 0x215a01bc2b7015a 0xbb4056411d8786 0x1aec01c4037806e)) (q (w 0xe84032828903fa 0xa6414d862b0202 0x19635d80868073 0x16da01bc0370bc9) (w 0xf5c05982c102e6 0xeb417a40878822 0x164c3b3858909fe 0x24242ba40ad87ae)))) (q (q (q (w 0xdc0568567054a 0x2cc2fa4037856e 0x1b4201bc037015b 0x1972080c6bb0846) (w 0x23020a3c63f03c6 0x164c3b386491122 0xdc15b831502d3 0xc542f041738bc6)) (q (w 0x51e01b8173028e 0x5a601b82b702d1 0x1bf20b9c147055e 0x24ac0fa86090296) (w 0x143427f85150c9e 0x1834020858b0b22 0x5cc32588ed0852 0x18344cb876f000e))) (q (q (w 0xbac17682af117e 0x51e01b82b7028e 0x1ae0b4806b11bd 0xdec27980ed0d99) (w 0x36c1ac8229000e 0x210c3c1899701be 0x21c306882f0536 0x51c12782b70c82)) (q (w 0x1a8401b806b0c96 0xde01b806b0c96 0x1ac01b81e30bdd 0xf442f74037815a) (w 0x21e142826280d7 0x1b4420d810110a1 0xdc36940ad8d76 0x51e01b82508203))))) (q (q (q (q (w 0x148a0b4c8d10241 0x1da0b9c4ef097a 0x15ca03bc0db0d5e 0x11ac23785750f62) (w 0xefa0cbc46d0a6e 0x10e43f241b18852 0x17b20ecc59306fa 0xb41a4411d823a)) (q (w 0x7f62af863a83c7 0x83e11a82370ca5 0xee408980ad0099 0x140c21c8593065e) (w 0x2b43d181d8815b 0x2b62c988f90ece 0x2b2080c1010bdd 0xde0808037138e))) (q (q (w 0x154408e40ad8bda 0x2cc2fa80ad006e 0x840b0801c806f 0x2b6466847c8043) (w 0xa62080c6eb0099 0x51c33d4113928a 0x10e4089411d806e 0x1dfc3b785c90146)) (q (w 0x47413681db05b2 0xf43564113814e 0x6e40e0804d0d76 0xa6c14c897501b2) (w 0xa520a3c113091e 0xb7402686bb0442 0x57c247814705b6 0xe8403241138226)))) (q (q (q (w 0xac401c40658146 0x29c08e824f05b2 0xe622480370166 0x29c45980a90365) (w 0x28e03b899705d2 0x29c125806503b5 0x93c22480b30716 0xd2032c77f05b2)) (q (w 0x29c21c84550e6e 0x40c35e82d9132e 0xb6435d878d00ca 0x73403b80a30ee2) (w 0x178403581130072 0xda01ac037055e 0x2cc2fa8035018a 0x138c0a981dc806b))) (q (q (w 0xe60ac81a6806f 0x982032c0350bd5 0x128c246406b84d6 0x274c00440778aa2) (w 0x12f40da4009827a 0xaac27186c48147 0x18bc15586648153 0x138c3e040838106)) (q (w 0x31625580b3829e 0x19f4317814f0c31 0x47627186c08227 0x263a0a3c4bf0cbd) (w 0x1b920d9c90d0372 0x53440441b5858a 0xd7c35584e683b3 0x17ea0eec5730aea)))))) (q (q (q (q (q (w 0xfec2c042218a92 0x92e2b0854d105a 0x92a128c9970bf1 0x14aa142c2bb054a) (w 0x158c2da42898702 0xaee27f894a852b 0x19f2160c5670a85 0xb9e30c867f0d96)) (q (w 0xbae02b85510c91 0x24ca176c31706b1 0x24c1da42ef9262 0x541b483288127) (w 0x446202811085e7 0x150a17ac4c10695 0xd7c20b847507fa 0x1cbc49383158ae6))) (q (q (w 0x1e2c2b3823700ae 0x6aa199c2370552 0x26f20d5c02f0976 0x150a19fc7270d16) (w 0x8dc4db4349871a 0xd960d980fe8697 0xa3615c82390519 0xae615884e311b5)) (q (w 0xd9e39089d30191 0xc3418382cd0de5 0xdee2b3857686d3 0xa5a1c6c56712f5) (w 0xe76204839389b2 0x12ac271814f0159 0xea6006805e8743 0xeb62b2840d0ae1)))) (q (q (q (w 0xa4a1dcc2350dc5 0x3ac0f84293846e 0xf0e48681b30372 0x251a01cc1770071) (w 0x1ed43c243d18046 0x12ac3e043fb8b2a 0xff60a882b309c6 0xc1c18682310e45)) (q (w 0x1c8c0da8100880b 0xc1c11287228203 0x9f40d74455861a 0x2dc390448f805e) (w 0xb0c14c40b793a6 0x1396116830889ab 0x62031c0630221 0x87c1404019806a))) (q (q (w 0x14b2286c309060e 0x148a28ac22d097e 0xb242c4454189d2 0x12c625885f28a87) (w 0xcba2afc6b30be5 0x121c284432f890e 0xcc624383308a13 0x17ca27fc4ff0be5)) (q (w 0x125c2f944918922 0x124e24985f2892f 0x62a24cc4990be5 0x121c0c4418b890e) (w 0x15de24386e08313 0x131225bc4b70be5 0x12ec2f944c5890e 0x12e625c85f28977))))) (q (q (q (q (w 0x17ca0bfc17f0be5 0x14142f944fb89f6 0x140628085f28a0b 0x17ca195c32b0be5) (w 0x5e42f941838306 0x5f60be85f282f3 0x17ca2c8c7350be5 0x141c2f9459d9026)) (q (w 0x167e24386ec8a0f 0x17ca2d2c8110be5 0x220c2f945a791f6 0x137626e85f28b53) (w 0x17ca2d5c9110be5 0x20342f945b58f8e 0x172648285f28b6f 0x17ca2e9c79b0be5))) (q (q (w 0x245c2f945f99072 0x7860f085f28c13 0x17ca308c9b50be5 0x23d42f946218e32) (w 0x18ae37d85f28c53 0x17ca316c9230be5 0x1b42f9462f926a 0x12ce25985f280db)) (q (w 0x17ca015c02b0be5 0x9a42f946338fe2 0x16662cc85f284d3 0xb9a0d5c1ab0be5) (w 0xaec2f942e7890e 0x121e13b830c8577 0x78e261838103c5 0x1eaa0ebc1d70ca5)))) (q (q (q (w 0x73c0ca45f3829e 0x70c06741cf8326 0x7e408387b2819f 0x1cc41304107860e) (w 0x60e0c185a70387 0x6ae13a817f0355 0x1bca130c2750c65 0xbee13e82fb04ce)) (q (w 0xfea2d3c2731151 0xa422c43fb859e 0xb2c4e946378c66 0xa6a31cc5a7060a) (w 0x274c068463b8e46 0x192e27f858681a3 0x1e72049c32b0125 0xbba094c6390252))) (q (q (w 0x3641b242ef812a 0xd963b987fb03be 0x209231cc4ff0b11 0x1164319464f84fa) (w 0x196e0bf8271104e 0x138c0a9849d0f81 0x4ec26e465d8566 0x4ee09d86a68cbf)) (q (w 0x243a160c2390581 0x19860ab81790972 0x19b62b382ab0ae5 0x7ca337c6611169) (w 0x1e620f9c1c109da 0x130c49e43338666 0x76e04881da89db 0x52c1a5467184ea))))))) (q (q (q (q (q (q (w 0x157e31b855e8cf7 0x274c0bd87d30e41 0x1fec16283048c6f 0x19fe22a8125121a) (w 0x193a340c3dd0671 0x12bc340464f845a 0x1a2e19584968d03 0x17ba1f5c3eb0bdd)) (q (w 0x165c2f741398272 0xfb61f685ee8b2f 0x17ba228c4510bdd 0x4cc2f74137826e) (w 0x108621085ee8267 0x17ba2c9c5930bdd 0x107c2f744238846 0xde61bc85ee883f))) (q (q (w 0x17ba21cc4390bdd 0x10dc2f74435886a 0x10f621e85ee886f 0x17ba21dc43b0bdd) (w 0x115c2f7445388a6 0xdf61be85ee88af 0x17ba1bfc37f0bdd 0xe0c2f7445d88ba)) (q (w 0x116e22d85ee8707 0x17ba1f8c3f10bdd 0xf9c2f743e587ca 0xf7e1ef85ee87cf) (w 0x17ba09fc13f0bdd 0x106c2f744198832 0x10ce21985ee8837 0x17ba096c12d0bdd)))) (q (q (q (w 0x49c2f7412b8256 0x5060a085ee824f 0x17ba09ec13d0bdd 0x117c2f7446988d2) (w 0x118e23185ee88bf 0x17ba232c4650bdd 0x119c2f7446188c2 0x1116224844488cf)) (q (w 0x109a221c4490885 0x11241fb44278892 0xfce22483f287ef 0x1dd2224c4490b35) (w 0x124004459b897e 0x5ce1bb81728013 0x24a1b4c27106d1 0x9f409d409387d2))) (q (q (w 0x17be261864e8277 0xe8a2abc5570de9 0x9cc09443a38ab6 0x157e13e855e8253) (w 0x26ca31bc27d0c6d 0xba4481464f85d2 0xdc62aa83708d23 0x15561f8813f08d1)) (q (w 0x1343ce85010a55 0x11a408581410d2b 0xdf429646a788be 0x118c02d845e8d57) (w 0x1ab619583e080b7 0xd12357c79d0fb9 0x10cc19585ab05da 0x175a176c37d07d6))))) (q (q (q (q (w 0x176a219c3cf0822 0x4a42d345ab806a 0x169e0a084588253 0x11a22ebc17f0c55) (w 0x164c2b7462b86f2 0x1be4439856f8872 0xbc421e83508d67 0xbc62c9820b042e)) (q (w 0xc4e18985bb0b81 0xd460a082310611 0xbb22a0c4fb0a81 0xbb619583e1096e) (w 0x16c40a0812d0d29 0x24c4039883287c3 0x9bc3e4809900a6 0x194434f83e70df2))) (q (q (w 0xbba029c0570aa2 0x26438d42ef808e 0x194434f813d04de 0x14e02b855100a6) (w 0x1c8a2ddc35f0fbd 0x1a5622a83050282 0x6a235bc22f0a55 0x130c355402d805a)) (q (w 0x1ae609c83088d57 0xd3235dc38308cd 0x504026434d86fa 0x85c29446bd825a) (w 0x15a62b481f08d7f 0x69a227c373089d 0x9b40bf84b90446 0x5041b4426d82be)))) (q (q (q (w 0x50418646c588b2 0xf1c21683708d9b 0x10b622c830486e3 0x15e2245c4f70915) (w 0xac405946cf8562 0x1b4621a864a8167 0x132369c1370099 0x24403886a50136)) (q (w 0x130c1be834e8137 0x1b862d887108d4b 0x1bcc11580d90c75 0x1b9615988048dc7) (w 0x1bb6112803b03e9 0x1bd631d80e10099 0x258237cc3790645 0x1b1237dc27102fe))) (q (q (w 0x16c418246c58b62 0x1b16138822d0d8a 0x1bf62d8813f0615 0x8460ca81cf0421) (w 0x1c0c30082770bed 0x86610c89d28e03 0x2221e2c3c50aad 0x1daa128c5ff04a2)) (q (w 0xdf4291455784fa 0x396072829c8e0b 0xc6a384c5b108cd 0xfc407b431b8a92) (w 0x1c461f0846481ef 0x1192272c5b109c9 0xdf4234471986f2 0x1c8a39ac3eb0e67)))))) (q (q (q (q (q (w 0xacc2f047378706 0x5e60bc868a8e73 0x4ae09e812b0099 0x1a2afc62d0abd) (w 0x1da42a5462d80ea 0x32442680110c5a 0x5dc12e84bf0a42 0x116401481a5035e)) (q (w 0x2dc13a822d0aae 0x2de214895c8023 0x148601484590605 0x9d417d8637034a) (w 0x4ec3d280cc834b 0x205a09dc9d304ea 0x5ec09d82fb82ee 0x16b2008c011034a))) (q (q (w 0xf1c25181a58a9e 0xda410c8636878f 0x116412f40118022 0x4413a819b0052) (w 0xd9e13a83668433 0x18c2068c72101a1 0x1a240b083699312 0x16b600883fb0d1a)) (q (w 0x16b4003815506d1 0x440ce82751342 0xda61fd868d0d12 0x16b6048807506cd) (w 0x55c1b4c3690c89 0xda2316c01102b2 0x18b4003816502ce 0xda600886830b5a)))) (q (q (q (w 0x18b609f83ed01a5 0x18d634d89890c69 0x584197891d06e2 0x18de2af801102ce) (w 0x18dc35480370c79 0x440b383fb02c2 0xdc432846378abe 0xfec31686370c92)) (q (w 0x4413a8165002e 0x157c197891d06d2 0x18de1b8855e82cb 0x1bf42d886bb08b1) (w 0x1fc3164721827e 0x18d2316c2750c6e 0x1ad4324815502b2 0xda4008862d000e))) (q (q (w 0x16b42af832f123a 0xdc328462d82ca 0x55c1fd863d0d52 0x157c008815502b2) (w 0x16b40b2862d000e 0xdc4362403786d2 0x1f2434783fb0d2e 0x440ce855f04ea)) (q (w 0x34201bc369006e 0x130c01b40d184ea 0x5562d68006806f 0x1d3a0abc2cd04cd) (w 0x4413a81431242 0x6b412e83028287 0x5c1b380950de6 0x274c008827502aa))))) (q (q (q (q (w 0xfca0aac1430e2e 0x1ed422e816583c6 0xcc40d687fd04ba 0x25404c86f3009a) (w 0x5c00983670276 0x442af82750036 0xdc0aa871713a6 0x24403883668027)) (q (w 0xdc0a18013000e 0xde17d83668027 0x1a0a1c1650df9 0x24409d8017802e) (w 0x440bd803702ee 0x189402683310286 0x24404a809904ba 0x5ec0bb8199006e))) (q (q (w 0xe2c008855f04ea 0xfcc36240378026 0xdc009838b0bde 0x11641c184688277) (w 0x1bf42d884470802 0x1bcc09f83fb0e42 0x4ec01b827502ae 0x274c17e82088287)) (q (w 0x1a6c44b868482ab 0x554069806910ae 0x153c0a581290a26 0x1bcc0d6849b0abe) (w 0x4ec01b827502ae 0x5140098143079e 0x6b4261801102b2 0xdc13a81570de6)))) (q (q (q (w 0x9d409880d28027 0x24400980170276 0x1f24008813b01a2 0x1482009c275006e) (w 0x68c13a8219016a 0xe2008c0110026 0x4e13a81770d32 0x9d4117819f12ad)) (q (w 0xde00c8682802f 0x5c087874b034d 0x19c0d0802904ea 0xda00bc09100ea) (w 0x19d40c6801700b2 0x1e1434685470022 0xa40118013000e 0x8dc2b5828e802f))) (q (q (w 0x43c02682d50cce 0xdc03a806701aa 0x18c412f82ad056e 0x1a3400b81630336) (w 0x151c04886450f0a 0x9d40118029000e 0x5e00980110cea 0x13433386710011)) (q (w 0x6b40a5817b0f32 0x324082822f035e 0x153c13a807500ce 0x1914048849b002e) (w 0x19d424e86890a8e 0x6ba004c0110946 0x1cec333822f0fae 0x2401b868d03b6))))))))) (q (q (q (q (q (q (q (q (w 0x151c0488645055a 0x1d1c31880110cea 0x1a2413a849b002e 0xe92004c4a3093a) (w 0xf44117821b012a 0x1a240098009000e 0x9d424d84a3093a 0x5e01189408013)) (q (w 0xa63e4817b0135 0xdac1ac403784ea 0x26413a83a48073 0x164024871a80b3) (w 0x26413a80230192 0x12401480068093 0xa613a80990e52 0xa41d580370bd9))) (q (q (w 0x17b413a80990e52 0xde3ed85ec8053 0x12601783f10699 0xe6445585d90861) (w 0x98c087806680b3 0x1ce137809500e6 0xe5c204837d08c1 0x1a7c03483c1070e)) (q (w 0x2461f883b3019a 0xe1c3c7846f00b1 0x32434f806900ee 0xbbc01983d307ce) (w 0x62400180910d1a 0x42404a80470096 0x932019c053022e 0x1c04080c9001a)))) (q (q (q (w 0x1cc04a80330c5e 0x22c413789d70212 0xb5c33986a1012a 0x254131826f13ae) (w 0x9bc4eb838504de 0x13b2006c0a70636 0x130c02440338446 0xefc2148466808f)) (q (w 0x14e2c986388093 0x1a2a02cc4bb02f1 0x164c2ce4073896e 0x4e421087348103) (w 0x16c435540918b62 0x2d6096879c8137 0xc12068c1070609 0x2d62d88307016a))) (q (q (w 0x64a082c59501a1 0x4144624107895e 0x16c4186410580d6 0x43e20a88ae8213) (w 0x1182096c1390619 0x15942e0413b8852 0xd406b41438ac6 0x216042839e81af)) (q (w 0x5561f8813f01a5 0xa6a0abc75b0531 0xf143244165858a 0x5e6153866882ef) (w 0x1be20c4c3c50d1d 0x49c369419986fa 0x67620583948337 0x177a0cfc3df075d))))) (q (q (q (q (w 0xf5419d41a1844e 0x228c2ef41a3895a 0x6be44385de834f 0x76e32684a90c89) (w 0x4ea0f1c12b08cd 0x5fc0e1413b8236 0x1d3c0c541c38bae 0x58e0b185de8433)) (q (w 0x15520aec15d0bbd 0x108c12c422786fa 0x1c9c19f89970836 0x8c429342598266) (w 0x89c200846684bb 0x97e1be83f107c2 0x302133c2350881 0x1bfc1b284d90786))) (q (q (w 0xb1c072428f813e 0x78e1be81e281cb 0x177a028c0510bbd 0x15c11042a789e2) (w 0xb5e25b85b6855b 0xbbe2c984390c95 0xbee2c984390b1d 0x27241e683610c15)) (q (w 0x21d42ef431b8822 0x17fc1ac82a3069b 0x252c4c682b705c2 0xc6c2b7859305f6) (w 0xb5c30185990bee 0x181c2a6860f09fe 0xab4302854f0aa2 0x34606882628547)))) (q (q (q (w 0x1804167826b0209 0x183c02b85fb0546 0x12dc1f041058a9a 0x13dc078426386fa) (w 0x74c0c840f18b6e 0x12f4296419183aa 0x1b842ef41d386fa 0xa8e09f81d584f2)) (q (w 0xab611a85cf0f89 0x212216bc553114d 0xb862d884290876 0x12ec02c879f000d) (w 0x1ba17dc0930656 0x6e42ef431b8b46 0xd8632785de8373 0x15ca1b2c3d312f1))) (q (q (w 0x41c0ca81cf03a2 0x31615880c4832b 0x73e208838f0ec5 0x73e0e789910ec5) (w 0x177a0e8c2250bbd 0x88c2ef415f82be 0x5ae0b585de8447 0x177a0b0c1610bbd)) (q (w 0x13ac2ef422589e6 0x7d60fa85de86cf 0x177a0f6c1ed0bbd 0xfc2ef436989ea) (w 0x10e02185de807f 0x177a0f8c1f10bbd 0x1b542ef41ef83de 0x7260e681c886e3)))))) (q (q (q (q (q (w 0x112119c1cd0465 0x87c2ef4045839a 0x6f60de85de843f 0x177a020c0410bbd) (w 0x8542ef41c18382 0x8a611485de842b 0x177a0efc1df0bbd 0x7942ef41b7836e)) (q (w 0x6ee0dd85de83cb 0x177a01dc03b0bbd 0x1c342ef403d807a 0xe1e3c185de870b) (w 0x177a1c7c72d0bbd 0x210c2ef43978ee2 0x85e10b85de8733 0x177a1d2c1cd0e1d))) (q (q (w 0x21b42ef40c18182 0x3ce07985de8757 0x177a1e6c8670bbd 0x21ac2ef43d18ff6) (w 0xf8641e85de87ab 0x177a1f9c3ff0bbd 0x7343d043fb8dba 0x72e0e585de87ff)) (q (w 0x24fa205c1cd0ba9 0x3b42ef4431839a 0x10ee36c85de81db 0x177a0dfc1bf0bbd) (w 0x20842ef44419372 0x11be4cb85de88bb 0x26f2251c82b0bbd 0x73430644ad839a)))) (q (q (q (w 0xb8e17185de895f 0x177a106c1cd0419 0xedc2ef44eb9256 0x13c64b285de876f) (w 0x177a279c59b0bbd 0x842ef41eb83d6 0x44e0e681128043 0x177a041c1cd0105)) (q (w 0x6cc2ef4147828e 0x5be0e6816e8367 0x177a0dac1b50bbd 0x11542ef41cd8b92) (w 0x13d628685de88ab 0x177a286c6290bbd 0x18242ef45138d22 0xf0e1e185de8a43))) (q (q (w 0x177a080c1010bbd 0xac2ef45518bf2 0x141e28385de8057 0x177a2aac7550bbd) (w 0x7cc2ef455f8cfe 0xbc617885de83e7 0x177a136c26d0bbd 0x1bb42ef456b8e16)) (q (w 0x15a62b485de8adf 0x177a2ccc6950bbd 0x1afc2ef459b920e 0xce01985de8b3b) (w 0x177a00bc0170bbd 0x9642ef43bd877a 0xa3e14785de84b3 0x195432c80350bf9))))) (q (q (q (q (w 0x16b624e88988b47 0x176c2f180370bb9 0x17060a581f4806f 0x6b22e4c3810fdd) (w 0x129c24441ad8432 0x23844b881428433 0x1c8c0a084048287 0x122611a85e2880b)) (q (w 0xe7a253c4eb000d 0x27342f344eb8842 0x16a625885a88b9f 0x12f4340855f0ccd) (w 0x13dc294852506e6 0x6842d4816d05ae 0x151c14085cf0b2a 0x6342fa80a7054e))) (q (q (w 0x22742f8455f849e 0x173e2ca86388b53 0xd6409084010c95 0x1f0c1b382810a92) (w 0x6840c6813507e6 0x13fc2ca834d0a86 0x173c3a882d10492 0x6842d489490502)) (q (w 0x6342fa80a70b2a 0xeaa124c55f049e 0xf0c2ff43f38cbe 0x1d740d943c38262) (w 0xf0c2ff8367044a 0x68415485130262 0x85418243c38566 0x9cc0d389d30596)))) (q (q (q (w 0x89e2d882268a87 0x2be057811b0181 0x157e02c8093000d 0xf542aa803f03e9) (w 0x6e407380e1009a 0x7b201fc2990536 0x101405a40e189b2 0x1af41fd40e78b62)) (q (w 0xe0c27f852a87ab 0x184a202c49b093a 0x16a6174827d0e06 0x5222e7c49d09fd) (w 0x1caa0a4c181036e 0x1fc1cf418182b2 0x7ec06641b78812 0x7ee1e2861e819b))) (q (q (w 0x2021cfc6d10be9 0x250c2fa408186fa 0x1274465820b0102 0x17d2105c4a90c36) (w 0x82c15b82bd00a6 0x185a029c49d0c2a 0x17d42c982bb023a 0x14e24e80531286)) (q (w 0x22da0b0c16103d5 0x156431f41eb80ae 0x76430e420b80ae 0x26a432142bb8cb2) (w 0x175639183fa8ab3 0x1bf20fbc1f70391 0x4fc36145a98b52 0x177e49482408baf))))))) (q (q (q (q (q (q (w 0x1bda043c269010d 0x6ec26b4269886e 0xe0c11885288377 0x17be2a485e0886f) (w 0x55a2fcc5610f4d 0x3c6078868b056e 0x9720abc41b08c9 0x29c1e1425d8702)) (q (w 0x233c2d380b48703 0x16021e1c26b0b62 0xadc39182f70b92 0x5c60b881ca8b4f) (w 0x10da0e5c5b106a1 0x102427b829709b2 0xb8415b84650b02 0x16c41c1814106a2))) (q (q (w 0xa3a1a8c5610a9a 0x175a147c2e90ac2 0x17d221bc22d0b62 0xc542ba44398872) (w 0xe9c2f64315924e 0x15c23b848d05de 0x199c1c3865685df 0x164c040840510a6)) (q (w 0x12a424e85cf05e2 0x15e420b835b08f6 0x15842b285f505de 0x90418a85370a72) (w 0x249c3d48333006a 0x2aa040c2af00ae 0x15ac253423d847a 0x17742f2822308de)))) (q (q (q (w 0x91c03484d90f52 0x12ac0c942ef855e 0xfe4157857305de 0x1024270823d082e) (w 0x14ec11b87870ae6 0x2041578927006a 0x17ac17685ec8103 0xf2c1ee85e90b5a)) (q (w 0xd402b89cd0102 0x8f62c985f48103 0x17d20e0c1c109ad 0x15dc0f742ef89fe) (w 0xb64215803685e3 0x179446988570482 0x158c1ae82570bc2 0x23940f488590a76))) (q (q (w 0xf3c01a86a10aea 0x17ac00c85f50822 0xd8c0764037818e 0xf400f83bd003a) (w 0xb6423784a3000e 0xac434e882f070e 0x2724034830f117e 0x4142fa880f072a)) (q (w 0x14cc2a681eb05d6 0xf3c01a8411006e 0x214c2f1401d8bd6 0x9ac068806a803f) (w 0x1ae04085f0806f 0x1ac01a85450bd5 0x20621a85f480d7 0x17aa042c3ed0109))))) (q (q (q (q (w 0x35c2f540198032 0x3461ee85e8818f 0xc9a06bc16705e9 0xec01040ed897a) (w 0x41611181468043 0x26a0a3c4b10a81 0x12fc009409b845a 0x26004859e8027)) (q (w 0x6720a4c15d0291 0xfc40f1415d8712 0x14e2558052833b 0x97a0f1c55b0431) (w 0x16c438841e98b62 0x95e2ca85f48433 0x17d212fc2d90be9 0x13f42fa42d98b0a))) (q (q (w 0xbd628185f485d7 0x17d2167c2cf0be9 0xb7c2fa42c98592 0xb4616885f485bf) (w 0x17d2169c2d30be9 0xb6c2fa42dd85ba 0xc9e28285f485b7 0x17d2199c5970be9)) (q (w 0x163c2fa435b887a 0xe1e2c485f486bb 0x17d21cac58b0be9 0x15ec22343a78b0e) (w 0xf762bd85088797 0x110a202c57b0889 0x15ec22444178af6 0x10d609b87428857)))) (q (q (q (w 0xe1a21ec79705dd 0xd9c2ce444385ea 0x63e117818e888b 0x6c621c81b10cf1) (w 0x1320abc13702ad 0x16e231805b024e 0x17a093c8570cf1 0x584026813706fe)) (q (w 0x11bc00380270082 0x4de06c80db0aaa 0x101c13482e50101 0x10d407f41618836) (w 0x5841f080430846 0x4dc14d829f03fe 0x17e01e805e826f 0xe9c24c84390659))) (q (q (w 0x36c2784161864e 0xed408a841683ff 0x9a603f84ea822b 0x61e16d825f030d) (w 0xf0423184390cf1 0x2f4081425f8776 0x3fc0ef829c85cb 0xc9e25b870483bf)) (q (w 0x3fa1bfc03d0205 0x9c431943b5807a 0xa2625b82888777 0x3a220bc4b90fa9) (w 0x10d607c81f5125a 0x4d40e488a501f9 0x37c205863b053e 0x82c2c0444786ae)))))) (q (q (q (q (q (w 0x112608586de8417 0xd5c02581c901c9 0xd64071808e81cb 0x8e4358866a811f) (w 0x10e42f186b304a6 0xd642a485eb084e 0xe9c15b82c90802 0xbbc12b8409070e)) (q (w 0xe1a071c4b70962 0x131c129c79d05a6 0x38e177825701c6 0x94e177825704a5) (w 0x10042298549084d 0x94c263852b074e 0x38e12b82ef01c6 0x93224cc525073a))) (q (q (w 0x45c0ce807d0996 0xdf425b834e8947 0x874251879c869f 0x128e09f80b5061a) (w 0xe9a253c2f506b9 0xe7c1ac44c7847a 0x1ada275c23d09af 0xe9c1c38453022e)) (q (w 0xf9c05244538972 0x132052c0d30192 0xd62069c2d305a2 0x13f61b584f18836) (w 0xf5c40544ff89a2 0x9dc116812c8a07 0x147c09645058b62 0xa5c06945098b62)))) (q (q (q (w 0x14242958231016a 0x16c427f84d90812 0xbdc1ce8386816b 0x142605a85b109fe) (w 0x142405a826b0931 0x180a05ac4ff0b62 0x94a24cc5c307a6 0xdf425b852b073a)) (q (w 0x4b2284c5b109fe 0x5841c380e304b6 0x2d428d85b109fe 0x16c41b584d70a12) (w 0x9e425140b5873a 0x178c47785e481c7 0xe74164826b016a 0x1e743664161856e))) (q (q (w 0x16c414b82d301a6 0x58620484d902c2 0x16c422b84a70d79 0xd3c2a4832884b7) (w 0x61c119800300aa 0xe1c24981f908a2 0xdf425b852b074e 0x67e21c819e830f)) (q (w 0x17aa0fcc439074d 0x8ce26c84090cc6 0x8ce11983110bd5 0x143c1c180d306b9) (w 0xf4c2f5426b88ce 0x9aa119c4210466 0x17a2135c23d027e 0x114c30d42338466))))) (q (q (q (q (w 0x1f4425489bb05de 0x1932119c23d0466 0x2c433e809f016a 0x188c1ac82b706ce) (w 0xdac229839f070e 0x10a426340b1847a 0x7e434d80b1077e 0x10843498689047a)) (q (w 0x134427840b18466 0x13f2058c36b0162 0x79a058c0b109d2 0x96c18440b586d6) (w 0x22220b0c23d02c2 0x96a0f3c387059e 0xbca119c6bd05a2 0xb4441f83470842))) (q (q (w 0xfc4119837d01a6 0xfc4135835b0612 0x8f40b0823303ce 0xcc4261851b016a) (w 0xe1a0b0c0b1096e 0x1b3c17341e785be 0x12dc26181610467 0x2d405884d90812)) (q (w 0x18620b0c03906ce 0x20c2bc425b8d9e 0x63c1ad835d05ba 0x10241be823d04b6) (w 0x190a12dc0b109b2 0xacc1588083030e 0xdac26c84090af2 0x6341b380b1047a)))) (q (q (q (w 0x136420482328107 0xd9c12d8083031a 0x34c1ad835c8107 0x14ac04182310f3a) (w 0xdf411e803902c2 0x1e7201cc0b50162 0xe2041c35d06b6 0xe611e81f90836)) (q (w 0x2c41be823d0fb9 0x106c01c85110a16 0x19603285da8073 0x149a05ac39d0071) (w 0x58605a852508b6 0x14a420083cb05b1 0x19aa0c3c0b508ce 0x21c31f4233878a))) (q (q (w 0x21e17482b7057a 0xa6212dc2e504d1 0x13c26e426b8372 0x9cc03880c90206) (w 0x1044d6404f8c42 0xb961aa84268193 0xb9e1778257070d 0x8c611882570615)) (q (w 0xbce0b583690add 0xdac1b183a903e9 0x7e4196403b8076 0xbbc1c343298922) (w 0xd3e21c8394868f 0x9fa1b1c2ab0ca5 0xb9a13fc3e706b6 0xb3c1c3436981a6)))))))) (q (q (q (q (q (q (q (w 0xe7609f870886d7 0x19021d3c5b10251 0xefe31f83a98f12 0x11941c184590e46) (w 0x153415b882d0852 0x10e43ff86488797 0x190431f84650472 0x34c16482cf0706)) (q (w 0xa142f24451856e 0x136427d89430382 0x7062f385f10eda 0x9aa229c03d0099) (w 0xb74375426b85b6 0x4ac35d804c88af 0x128e0a0884a88b7 0xc1418382150d79))) (q (q (w 0x6d43ab86de842b 0x4d41e8842c894f 0xda0d3c1a7024a 0xe0c1b44037859e) (w 0x18ea216c2ef0a56 0x12dc07844c78eca 0xa66164829881e3 0xc22268c041000d)) (q (w 0x72e09c81cb099e 0x133e27b816d05dd 0x14a226bc5b10d71 0x119226ec465016a) (w 0xb4c3ce44f185b2 0x13f60988307061a 0x25ba27fc25704f2 0x61c2344509812a)))) (q (q (q (w 0xfc40668154830f 0x15425a40cd827e 0x37c1da84c680ab 0xb241c34155836a) (w 0x37c4c58154896b 0x1c8c0f2829c82ab 0x79606f83b501fe 0x10841f6807f04b5)) (q (w 0x142e1c1884c84b7 0x3f408180db09a1 0xf426c837089a3 0xd6c0268573042e) (w 0xe1c1ca82eb05ea 0x36606c81de8a1f 0x77e10f82710605 0xc1c288c2d307a1))) (q (q (w 0xec0de80068a37 0x37c06d842701e6 0x3ce01e810301f2 0x4bc091826b0099) (w 0x6f6199842c8247 0x672216c4390ad9 0x2d4353451f86b6 0x14ce1be84b7064e)) (q (w 0xda229cc0b508bd 0x110a144c2570512 0xb7402642db85b6 0x10e443c4207840e) (w 0x79a065c4630196 0xd6402680cb05d6 0xd6c0408383001e 0x18ac2318469064a))))) (q (q (q (q (w 0x4cc05e80fb047a 0xfb4134807f0842 0x3c11e8734801f 0x2f62298102801f) (w 0x13207dc45704d6 0x25aa0f3c26b08ae 0xd341ac426b88de 0x8f429081e7073e)) (q (w 0x1b0433342dd85de 0xc963cb82dd0e4a 0xb740f384c500b9 0x14fc469405d847a) (w 0x154c127831108fe 0xa3433343698956 0x133c02e8369073f 0x8a4296405d8be2))) (q (q (w 0xb740f384c50706 0xdd419a4369847a 0xf4c10185d90b8e 0x138426d84ab0622) (w 0xb7c20480bc866b 0x159c152850f0aea 0xcd432b8667001a 0xc9426c805d06d2)) (q (w 0x1f411e81330be2 0x8a4295400d823e 0xb740f384c50706 0x133c36085e5047a) (w 0x1b0416e865280bb 0x17c402e8657093e 0xe7c2a9826480bb 0x178c11e84cf03f2)))) (q (q (q (w 0x9bc02e84d906d2 0x1f4006814b049a 0x17c026400d823e 0x167417a805d92fa) (w 0x119c05a835b042e 0x341f8837d08d2 0x17742f38133047a 0xd64175859c801b)) (q (w 0xd6c0408423016a 0x8f41be846708d2 0x4cc007405f87e2 0x342f5800f8842) (w 0x2f618882b8801b 0xfc41be86e908d1 0x4cc11e80bd0c36 0x14c05982b109c6))) (q (q (w 0x47e2f885e7001a 0x47c132c5490bd5 0x14c49280b30c26 0x362f885e7001a) (w 0x2ce2f0806b0bb5 0x16ac2f5811f8a92 0x36006826f8bce 0x147a152c3f10e65)) (q (w 0xbac0fc404b8096 0x1f4381824c8573 0x159c18a834a85bb 0x15c3938665046e) (w 0x7e4103839485bf 0x4cc12d42078872 0xbbc025818e862b 0xf4285432586fa)))))) (q (q (q (q (q (w 0x190219ac2230266 0x7c31f828d03ce 0x17a146c3b7066a 0xf0405d405f8266) (w 0x176c2f5828d0052 0x17a205dc5eb006a 0x14e4355428d80be 0x4f435d433586fa)) (q (w 0x118c2048364827b 0x81c3a48133051a 0x17ac21c83e7027a 0x342f380bb047a) (w 0x2ee2f380650be2 0x11c0c7833105dd 0x2f20c7c37d0096 0x63c2f480bd8952))) (q (q (w 0x179c00685f1047a 0xa3611e8324831f 0x3de099807d01ed 0x67208ec11d0ccd) (w 0x81c08e83350436 0x17c405e823d027a 0x63c1f384390bce 0x19405d85eb001a)) (q (w 0x176c007800d8bce 0x2ee03585ee801f 0x36007800d0bce 0x32a007c1a11111) (w 0x9a423480fd0686 0xccc1f6807f04b6 0x2f6210800d0272 0xa0427a85110619)))) (q (q (q (w 0x4e42a48333017a 0x15405240bd801a 0x334183816f0996 0x1f413c824d025a) (w 0xb240e540558272 0xc3c042407d8666 0x138c0a784210902 0x30c088805a810b)) (q (w 0xf408183b500e2 0x296222835880b7 0x106c21184cf0706 0xf44186828100b6) (w 0xb2416980d305a2 0xfec09c824f0666 0xc32061c1390666 0x34c16883d100b6))) (q (q (w 0x4e419982c905a6 0x184c2fb809f07f6 0xccc17480c30c3a 0x3412780bd0272) (w 0x1374040835880b7 0x133c1c1834d088a 0xb4c06983d1017b 0x4e41fd83330272)) (q (w 0x146c09640c38666 0x4e402d80c30e02 0x16e006833305d2 0xe0c09e8439030d) (w 0x4fc19982d301a6 0x32e20f862a8187 0x1912066c14f1011 0xfb41f885eb0be6))))) (q (q (q (q (w 0xccc02a879d0186 0x33416984e3049e 0x3362ed85f1001a 0xccc18484cf0105) (w 0x16c00680cd0272 0xb4c3ce80c28107 0x1541dc86128187 0xccc2f880830bee)) (q (w 0x16e02d824f001a 0x178a041c2cf0bc5 0xccc041821504e6 0x68435c4083801a) (w 0x20c2fe82cf019b 0x20e02d800d0666 0x15416788d70c7d 0xccc16482cf06c6))) (q (q (w 0x12ac271805b001a 0x4462f88083029e 0x17c202ac0550c7d 0xdb402a411d87fa) (w 0x4fc02d8333023a 0x1560888083001a 0x15430a82cf06d9 0x16c0068333027e)) (q (w 0x4461fe85f680ab 0x17f408880370bf5 0x3419985f100aa 0x178a02ac08300b6) (w 0x5041e88333017a 0x3416980d3001a 0xd6c1e886b880b7 0xbd41ea40838666)))) (q (q (q (w 0xccc02d808306ba 0xb3c35c405b801a 0x684006833300b6 0xd34052405b801a) (w 0xccc06982d90706 0xccc35c808106b6 0x187a041c00d0342 0x14b426287ff07ca)) (q (w 0x119c26e80b505de 0x5041c1823908ca 0xb3c06986170c2a 0x3419982b70592) (w 0x68404186b9014b 0x16e006833300b6 0xa24083899f0cad 0x12ac27186cb0d92))) (q (q (w 0xb3c16c82b7029e 0x1372041c2d30f3a 0x1b2c1c182ef0f3a 0xb4c06981410106) (w 0xd1a041c4e30666 0x20c27183330d96 0x20e02d85f1001a 0x2f624d849d0379)) (q (w 0xee4088c2550c39 0x10a421c861f0b72 0xb4c3ce80a4823b 0xdec30b40a5801a) (w 0x145c232840900fa 0xd7417a86bd0612 0x34199811d014a 0x235a03ec5f109c6))))))) (q (q (q (q (q (q (w 0x2961ad879d017a 0xacc052843d06b9 0xb3c01b861302a6 0x138c041807d0c2a) (w 0x3419985f100b6 0xadc35c405580aa 0xed4031810280b7 0x10842a54063807a)) (q (w 0x2d4228406380c6 0x178c1c185290772 0x1bcc164833300c6 0xb64069814105a6) (w 0x3402a8277059e 0xccc02a84a30be2 0xd62031c00d01a6 0x55c175807d8846))) (q (q (w 0xccc1c184dd08ca 0x50402a82d30de6 0x18e031800d01a6 0x3411683330d71) (w 0x179a006c05500c6 0x18e0068055803a 0x11bc11488b501e5 0x31435085e503ce)) (q (w 0x17742f885eb001a 0x1462031c0630bce 0x79c2f2408389c6 0x176c3508083025e) (w 0x18c2f885eb001a 0xc6c2e240638bce 0x138412388e5014b 0xabc0a887c109b6)))) (q (q (q (w 0xe2c2f080bd8956 0x179c031800d0be2 0x18e2ee80630a92 0x18c2f389cd0019) (w 0x31609180fa80c7 0x1d3c31240fb80fe 0x130c276891f036e 0x26c208ec3ef005e)) (q (w 0x7b401e80410aee 0xedc2f0412d83ea 0x741db85da825f 0x7d401e81e6827b) (w 0x8413580f88283 0x22fc0f38123007a 0x8646a8579061e 0x48e03f80c50c81))) (q (q (w 0x90c20983ad0149 0x249c15785730a76 0x842048123055e 0xedc360838b00fe) (w 0x11e412340218bb6 0x50c2d0833700de 0x178415780a587b2 0x176c1db80210716)) (q (w 0x158c189847a8043 0x15cc209840d0a6e 0x4bc091c2af0af2 0xe2c09182210716) (w 0x199c13a80328247 0x1bc12340338ca6 0x17a424681aa80df 0x1bc0a58475003e))))) (q (q (q (q (w 0x15e02b81430b42 0xe2c1db85e1055e 0x4f42ed80210246 0x52c06280328043) (w 0x15cc204853b0482 0x1fc42986c10af2 0x3ec3294033855e 0x9d408e85e880df)) (q (w 0x1e643c3840900de 0xcc23b82670482 0xce2548223055e 0x1782037c52106b1) (w 0x842ed83b70066 0x18c00685f1027a 0x2ec2f540218bce 0x862f38021006a))) (q (q (w 0x992019c7a90bc1 0x842f380330106 0x18fa010c5f1001a 0x6b2019c5fd00d6) (w 0x142402640638ef6 0x9cc16789d30462 0x2ee10e830a8107 0xb72062c2570251)) (q (w 0x1445240fb85d2 0xc242248394823b 0x48e12b82c905b6 0x53c3208613045a) (w 0x17c432e883b0152 0x4d406940a98042 0x8b42438305025f 0x4bc186413d84ee)))) (q (q (q (w 0x4f42ee412f860a 0x2a4010813d84ae 0x1962054c5f10942 0xa220a1c61d0022) (w 0x1224120415384a6 0x190416482e682df 0x54e1778152830f 0x63e271866d0bc9)) (q (w 0x63a01bc0370bc5 0x8412b82ef096a 0x10d2054c5f10152 0xb4c06983d1007a) (w 0x63e05480210592 0x234a0cec4bb091d 0x6ae2e6847d0a62 0x6b609781310a35))) (q (q (w 0x6b4097821f0bed 0x4c40d080c0835b 0x6b612b81ac837b 0x176c010827d0bb9) (w 0x6b60548021035a 0x63c01e835706e1 0xb2406982d105ee 0x7a0c7c0a90042)) (q (w 0x63a103c02104e6 0x84c26c864700fe 0x12ac006818d015a 0x20fc32285f1035a) (w 0x95c18480d3007a 0x8409880a90342 0x1c7c08140ad840e 0x17020c7c4090822)))))) (q (q (q (q (q (w 0x63c2b880ad09b2 0x34c320803d0ace 0x95c0d083090592 0x8409880a9001a) (w 0x94408140ad840e 0x1c060803b0c0a 0x36c0e8803d026a 0x11bc3dd81e7077a)) (q (w 0xa04167834b0bfe 0xba405685fb01de 0x6b40c680a90042 0x2b60d0812e8077) (w 0x8401d80ef84ae 0x9c400f403b8152 0x95c184412f8bba 0xdaa0c7c1a1059e))) (q (q (w 0x4d4180804d05ea 0x634140818f024a 0xa72053c0a7025e 0x29c010412f81d6) (w 0x84077803b0152 0x1d3201dc5e10152 0x22c22e40a7876e 0x29c2fb8605031f)) (q (w 0x8427f85da814f 0x95c27e41ad8076 0x8409e803a840f 0x840548248827b) (w 0x360d6800d027a 0xec0068257006d 0x1b142f1400d8042 0x344c485f08043)))) (q (q (q (w 0x6c0f040378bc2 0x12740ed855f033a 0x257c486401b8be2 0x2a61c884f88077) (w 0x1a078c24f01e1 0x17c209ec5f70cc2 0x67600685611302 0x6b62f58549006d)) (q (w 0x250c2f8419d833a 0x141401b41e1801a 0x9ec0ce80f68427 0x127c33a40f7806e) (w 0x17c4006838b018e 0x138c01b80f704ca 0x44c3cb42158be2 0x17c4271821503c2))) (q (q (w 0x12040a582dc842b 0x31c33a84a90622 0x17c427180370716 0x63407b8265001a) (w 0x56c23040f7806e 0x103c20a81330506 0x138c0ce82970812 0x12ac006854d0ac2)) (q (w 0xe2c06386190be2 0xfc407b8215001a 0x18620adc19d06fa 0x992029c4ab00a6) (w 0x17aa0adc03702b6 0x56c33a871d010a 0x14c0f081130c32 0x67401b85db01ee))))) (q (q (q (w 0x84c029c5f109c6 0x38c01b4085833a 0x2140ce80530b62 0x38c25085f681c7) (w 0x10fa07bc5f1010a 0x105410c84290506 0x15841d08409081e 0x17dc255800d0a9a)) (q (w 0xdf42f8808501c6 0x67402980f7096e 0x106427d83588227 0xfac39a85330196) (w 0x16c413181130bd6 0x14e07b819d00a6 0x14c301871d04c9 0x38c2fb814f0956))) (q (w 0xdc2f884e3010a 0x14c01a85e680a7 0x12ac0d54053835a 0x138c1e185dd029e) (w 0xdc02985050be2 0x37833a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(4,900820541056557159),(6,1867902),(7,633883637500336689738950049836),(8,106115154387097),(9,1031424931324518553),(11,70124486732194070666453036),(12,116556755902524),(13,4624921762186785987177026453053492),(14,116560312934465),(15,1490997),(16,106114214264886),(18,116561655931021),(20,100616656592982),(21,70124191552760394246045740),(22,70125113921492577663877265),(25,819754098429009974),(26,5704785945),(27,1867821),(28,130306959982688),(29,7121285486749557268641),(30,9731940396),(31,71333633962277180995166252),(32,9463439404),(33,13758472236),(34,918813498284212269),(35,905332388095271008),(36,5192831711501844954797100908585033),(37,9445638276685834993760),(39,66498041346259911011623014),(40,9445777926757928804396),(42,116561118920801),(43,230056303735013956672469947202974039580696),(44,968384432145981542),(45,1153027619290873919),(46,515043811359191457726523973676),(47,905307646197497900),(49,574461911225524617121948041319),(50,14228324417),(53,4362510361),(54,8560181062994285076582),(55,981896881502994476),(57,118210990227558),(59,56631426211913),(62,128657693294688),(64,122610244370528),(65,869295345074643070),(67,445704358858477490217320702004),(68,14295515285),(71,8633995048241497014419),(72,117111478820960),(73,968384431072108646),(77,1062960025931423840),(79,121501739647029),(81,8449581673792694001800),(82,2211040168855159427269620622860312),(83,7121258410166882467864),(84,314472437385819843390656315454),(86,1153027619827990572),(87,6493636755102017880089),(88,1067474621144481888),(89,12080840769),(90,15906611296),(91,968382783817932895),(92,46733204037657),(93,9445602264933327036576),(94,30528955991957792698474520),(95,70124191552762045392953493),(96,6493974536619681030188),(97,7969862739584237944928),(98,106115154255998),(99,125358553686081),(100,990879889220476972),(102,1153027620230397996),(103,842269348928454819),(104,13422501913),(105,106115691053182),(107,1062975419631083653),(108,66497930683823062074515500),(112,792727003912314924),(114,8080543201828076249133),(115,106115422945376),(118,125907840344228),(119,106115221143596),(120,532374972314988111454330994743),(121,524943100433042791730879668268),(122,7416487432919978786868),(125,869294244891926568),(128,106115422617644),(130,1153047412648255532),(131,4899282980),(132,869295894964732000),(134,106115422937257),(135,490940743599890452),(136,92364614303784),(138,67405658196827444154982497),(142,954862087989035157),(143,14295433281),(144,8117522257818525302825),(145,106115422879870),(147,7896071219553235542080),(148,140750441865369),(149,95668317397088),(150,39216282813192695660574616971796865068),(151,855786744947417229),(153,10805780576),(155,60755606827632617715400748),(156,12953329760),(157,8117540284307367256097),(158,477899564665962144609130053656),(159,106113677860960),(160,8707705472689256775724),(161,7822288766099209502760),(163,1153050712592744550),(164,1031424931727171628),(169,110513871634534),(170,990912327498293292),(171,9445732885267049750624),(174,436899197540278340),(175,99517145063468),(176,1071984269495500896),(177,125905424130092),(178,106115422871706),(180,64079931349030277663391785),(181,125905155432492),(182,60480052191273),(183,100059585093668),(184,37886770853767994887480929512261189676),(185,1153052361860161737),(186,66497819971824075770593324),(187,963869284827406388),(188,7822257202966586302505),(190,96218610196582),(191,100616656707686),(192,70126146939164004134969480),(193,574459795568361208039364018278),(194,9999941657),(195,7121253929660891742260),(196,963886877013450836),(197,819750800901554279),(199,959372835650084908),(200,490949538082037801),(202,549496334043160617),(203,463925193149481004),(204,954878033189175392),(205,11678261344),(207,968391031161602144),(208,12953460780),(209,3726625152843020312601),(210,57181517578327),(211,1153027619828457516),(215,1044961020786016300),(216,552179290609664534924084453440),(217,869297543225491500),(218,106115422871596),(219,972894630654976093),(220,102816082649132),(221,1071986469458272300),(222,7121132309928414191660),(223,1058471818325942316),(224,8670996640920169660469),(225,567032155332675947987733495910),(226,129205569806511),(228,1053937981793255469),(229,1153027620231143520),(230,1031434277172854828),(231,455616642187735187359204548676),(232,106114751537196),(233,9445795941158921568352),(234,7121258451955639648300),(235,819744746271850540),(236,30240126902313),(237,1026930678283706420),(238,302093036734698111710867718188),(239,7121298996997743968300),(241,4058747620859629346857),(242,71636972365953644620939308),(243,102814001905708),(244,70125778116882415158607968),(245,12215287927),(246,1062946280492531756),(247,8707655929794820931628),(248,1062946280492335148),(249,8671001141773501300780),(250,1062946280089681964),(251,1053939631060697133),(252,1153052360919990368),(253,963862687757639720),(254,48384350601271),(255,129205166825516),(257,50033685340228),(259,106115221364862),(261,6715425560590380023870),(262,131403116503085),(263,102266795630643),(264,1369151465620742185),(267,11879563308),(271,106114751733804),(273,11879653420),(274,15906480172),(275,990902431893364832),(276,11879456812),(279,11879653534),(281,963872583362289722),(286,17248010336),(287,14831542325),(293,69825833975868),(298,117109263073320),(299,17248559230),(300,58034084639716686973804588),(302,8781713156154645291153),(303,5192841610186456062963574966493248),(304,855784545856987238),(310,824258248953348140),(311,1573016),(319,7932991751842769649760),(322,69825834000443),(325,8523358263),(326,7416352310089361440864),(327,58337570450699909746565164),(328,69825498636373),(329,4501275802401922957338),(330,7181475932),(331,8523710556),(332,106115422830718),(336,571992890763812890),(337,869294244153262124),(338,9445723868168969199712),(339,15906676780),(342,77378373691270221328212021),(348,1153050711652548704),(349,7822239234749645627437),(352,531478637602889783),(356,106115691405438),(359,106115691372670),(363,483383),(367,58035301985213964899319861),(368,552186244405247747142592675936),(369,905323042246434860),(370,1058467423098404961),(371,106115623796838),(374,968391031362732128),(375,16040050790),(376,584362711161498060632718368812),(377,8449532129795189547052),(378,16040452222),(381,7933059328927998353510),(394,1026937826451857504),(403,9445804952206466400352),(404,77380034150460426097049696),(405,118210990497894),(407,13423403111),(408,14362927207),(409,141300197212256),(413,3837377679278167687241),(415,8117432171531856224309),(416,999917328266346633),(420,36876591371251481760382997),(421,3959857188),(423,1153039714858549344),(424,968380032488562784),(429,122606217838688),(430,1153052361390276734),(432,7121204408755547447340),(435,15906725932),(440,71335257271255916770066476),(444,14027432032),(446,14027399264),(447,990879888885030956),(448,869278846426783797),(449,14026940512),(450,69218419556781605782618156),(451,140753461821566),(454,53332018683949),(455,8560158544446459281452),(457,15905841244),(459,102816619552812),(460,129205368479788),(461,69825162862637),(462,8191327260608715497568),(465,463922444571959378),(466,131403116462125),(467,106115154255968),(468,837768495260688436),(469,7121285486198257819692),(472,129205368479907),(474,990879889287684140),(475,99517144965164),(477,869299193969451110),(479,837769598329675828),(482,8523620439),(483,6912925769),(484,463918595274367001),(485,5192841610489831459229369052692532),(486,636372513937346227214912421932),(488,106114751643692),(494,1076488965479981159),(495,119311441764448),(496,981896881503559724),(499,119311441272928),(501,119311307448416),(502,119311307055200),(504,119310501748832),(505,7121285486197787639852),(507,977397680794959969),(511,128654337433645),(514,1004420375252033633),(517,120409073803309),(523,9445795929613512548454),(525,14832853088),(528,14832803936),(531,995415378645057633),(533,141300130111585),(534,65289927250955012343316576),(535,105785363080279245311377493),(536,8633945524039564083245),(537,53332018692116),(539,106114214731872),(540,122609975935072),(541,990894733097336876),(543,314473646569893875051563532364),(544,4706063786954326470568547907051564),(547,4462672394620764214888697288654893),(549,116556756164668),(550,174279707279436),(551,1004417622379003936),(554,9445602263284059471916),(556,106115691372688),(557,77379443782578181850210400),(558,869294245227429932),(559,9445732885817342951520),(560,8191345279406278180960),(561,9445732885817342558304),(562,9445732885816805687392),(566,6107603004),(567,12550692908),(580,12214247475),(581,1076425189107753058),(584,130857454583910),(585,130857454321766),(586,7822176161815746543656),(587,127556637737062),(588,954873082366599253),(595,106115422756908),(598,105557210341421),(599,98960409075757),(600,15638241382),(601,108863933456486),(603,15638012006),(604,15637749862),(610,1049464070926041191),(611,106115422863504),(615,131400095686697),(616,8117409654633701474348),(617,130307900006554),(618,106115422937258),(619,106115624206432),(622,77380034105428831225774176),(626,869299193029853280),(627,4021867644610805334060),(629,1053954471447281760),(632,633897541549340921010334974048),(633,125907236102188),(636,499957839600238668),(640,16040452198),(641,486439342995349524),(642,106115020169312),(643,8707894634869057962028),(646,9445804952204318916652),(649,869282694717415468),(650,9445795941159391469737),(654,120957017735189),(656,129205166456876),(663,6862999513176230756384),(666,11073806377),(673,1153027619761102892),(680,842266049990410284),(683,869299193029853337),(684,995412078767800384),(686,7919558741),(692,72242025639121463295442988),(699,100067035111527),(702,7896017176357707096116),(710,77379960363496781145694330),(712,972895730502123622),(716,77378373740823016268103724),(717,15906586668),(718,9445804952206936621100),(721,954868686333870134),(722,11745435750),(723,42540001881855588631477969059113287798),(724,58337681351871520808796200),(726,7919689829),(728,17248559200),(729,67076987985997),(730,69218936178212807294337126),(731,1071984269093052518),(733,4095668131704727093292),(734,64079968332597566670831765),(735,1004372544080232510),(744,40135395975204),(745,968384433085423718),(746,9445602263282448728108),(748,216061149134924),(751,55012323168720061871833133),(759,1744948),(764,69826371133527),(776,1044943977483362406),(787,999917878961954963),(813,905329640255856742),(823,869294245227438182),(827,7416419875631530279070),(829,11073445941),(832,43985364394009),(835,69826908110910),(849,35737685041193),(850,7969898771131109802080),(854,999917329072070758),(855,77379812740001846789677214),(860,1153027620231053408),(866,106115154387040),(867,32989040254996),(875,3959857172),(877,954865381221572661),(881,106115422888105),(882,436895896656257049),(883,270245118056177705),(885,12752216223),(887,1044961022464073892),(888,117661167190105),(889,106114751733918),(890,869297544097849488),(893,869297544702009446),(895,67077457846357),(899,1049449226176331828),(905,3984965149812410794039),(906,130307900031163),(908,9445732885816604360800),(913,106115691405456),(915,105565599014965),(919,6174498869),(920,1076465322825826422),(923,941358437811839072),(924,12080095277),(927,572022031244599351),(935,8560118009301034098824),(941,100067035119783),(944,130300651151405),(950,69826236653621),(956,104466155323524),(960,968380035307593881),(964,8523309111),(965,382838957232504857),(969,8523710524),(983,67076719550524),(987,88516390723609),(988,29140413947940),(989,106115422937242),(990,382838957232390169),(991,57181383073833),(997,12483002421),(999,128655344099495),(1004,120957017620501),(1009,3726679202636424093716),(1012,125906564128813),(1027,69826236915797),(1029,486439343197167636),(1034,89070710726788),(1035,10872889493),(1036,7919296565),(1046,69826907979838),(1050,990894733097336979),(1051,120409476784311),(1058,9445602264933326987424),(1059,8523579452),(1063,50581092016169),(1065,450613),(1071,109961364119641),(1072,92365151182893),(1073,105010273116210),(1076,1153027620231143584),(1085,58337459990946486061293618),(1088,56629010030645),(1100,64878166204517),(1118,1153027620230922289),(1119,102266661511229),(1121,819742003801809045),(1139,69823149563957),(1141,69825297129531),(1152,69825498619964),(1158,12953436321),(1159,8560158544446459527332),(1191,69826908110942),(1198,999917328065290387),(1201,70125113998062017867710609),(1211,117110202613812),(1214,905319193217540233),(1219,69826236555309),(1223,869297544165146778),(1225,38387195193896963911598121),(1229,864791188107345973),(1230,270245117720600596),(1253,53332220059673),(1262,954875284611965091)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2479550 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xf72029c3d703f9 0x45c18140858402 0x32e33b83410216 0x179a071c115075d) (w 0x42e00680f7818e 0x44e00683811201 0x1924049801b1131 0x5c3a783c5000e)) (q (w 0x17c417184c3005e 0xdc0d0800d0a9a 0x57c07d401b84fa 0x24e08980370c8a) (w 0x12a418881cf0bc1 0x9f4089801b0126 0x6e08583cf0be2 0xdc397828f0bfd))) (q (q (w 0x6840578411001a 0x38437f4093806e 0x342b080370aee 0x5f403080ca815f) (w 0x2c48780af027a 0x11740af8277071e 0xdc0d085fb0c0e 0x130c00683c5049e)) (q (w 0x342a685ac8017 0x1172057c5f100c3 0xf3c00585e1030a 0x19ba005c093006e) (w 0x9dc14b84d9025a 0x2c322845d02be 0x684208800d049e 0x178a005c093006e)))) (q (q (q (w 0x2c2f480af0cb6 0x34063810b0036 0x1a422e85e08017 0x6c049800b0fc6) (w 0x104400685f1018e 0x2e2ee80370216 0x84006854d1031 0x6c28285e08037)) (q (w 0x8629786428037 0x176c2f8806b05bd 0x32e0dc82088127 0x27431380870b7d) (w 0x21e2108441000e 0x140404ec2d50195 0x32e01b80930336 0x21a070c32d0965))) (q (q (w 0x190c14286410aa2 0x342a68561006e 0x20d2043c3df02fe 0x1084220800700f2) (w 0x21c06580930aa2 0x12e4111838b07be 0x3840bf803704da 0x195203cc01b015e)) (q (w 0xca043c64310a6 0x152400680870516 0x272019c01b00f2 0x10a4230819b02f6) (w 0xdc343858309ee 0x1e6006854d0ac2 0x1904010813b11d5 0x17c403082ec8043))))) (q (q (q (q (w 0x13642458526813b 0xcc41a2830f08f6 0x15342f8846b093a 0xadc3bc40af801a) (w 0x154421080790882 0x5fc321809300f3 0x88c1c580af04da 0x130c1f5837d006e)) (q (w 0x24e00d8033013a 0x5fc14280790c81 0x24c0358549015e 0x176c01b8223013a) (w 0x130c1f5837d001a 0xdc09b40798066 0x3432a87890cca 0x6c0198079023e))) (q (q (w 0x1e6099833e8067 0x1782049c3150065 0xcc049803705c6 0x23c095805c813b) (w 0x1d404e81c10b4a 0xc742d6802b000e 0x130c01786a5062e 0xcc1f6809306fa)) (q (w 0x17c4111801b0a9a 0x6e2ee8037001a 0xae2f88151020d 0x4e411d82810211) (w 0x6c0c680370342 0x17616184d68067 0x6c02e802b0ccd 0xd2c01980370342)))) (q (q (q (w 0x2442f8801b02a2 0x16c41e583088037 0x108409c85490342 0x6e00d8037001a) (w 0xc52015c1d7000d 0x6e00d8421044e 0x152405980338bce 0x1794150802080bb)) (q (w 0x3f421d837d01aa 0xfb40068033062a 0x1742a4807f0266 0x6e00d80370842) (w 0xcea010c4f70b39 0xdcc1be861b0952 0x20b427b842909ba 0x17dc15b83d70d0e))) (q (q (w 0x16c415185050612 0x15342f881390342 0x42a019c037001a 0xea2019c0330036) (w 0x10a426e83830baa 0xadc343882d09ee 0x6842d885130612 0xdc019854d0bc6)) (q (w 0x184a02ec00d0272 0xcc02e85130d8a 0x31c2f38139006e 0x199a019c00d0036) (w 0xb0202ec5ff0346 0x13e41c4820308e6 0x131422c85e300ba 0xdcc1be83830932)))))) (q (q (q (q (q (w 0x1a1c27b81610a52 0x6842d886b9056e 0x102405a8571052a 0x6342a6801b0242) (w 0xcc2d98139006e 0xce00685610be2 0x178a02ec1d50c81 0x1742d885430f12)) (q (w 0xdc09c8033001a 0xce09c80370a26 0x20b427b842909b9 0x175415b83830d0e) (w 0xdc0d085b10612 0xcc00681390a9a 0xcc00d80f68067 0x6e00d85eb001a))) (q (q (w 0x6a019c0d907a1 0x1762005c38b0016 0x84423c85af02ba 0x15d41c580c70326) (w 0xa5c27084db0ac2 0xf3c006800b0956 0x2e00d84110be2 0x7d402ec03d0201)) (q (w 0x23e01e872280eb 0x17ac049c7bf0bdd 0x27600585f10956 0x29c057c01f0bc1) (w 0x2760058037013a 0x5c2053c00b0bd5 0x10740748001000a 0xb3401e810301f2)))) (q (q (q (w 0x68418182cb08b2 0xeac053807f0a92 0xdc09882730022 0x7c2000c5db013a) (w 0x1c8c02681b9025e 0x16092813507a2 0x176253805d0205 0x174212841d00dd)) (q (w 0x1524320405d806e 0x3202ec01f00ba 0x11bc320406f8f12 0x1bc02e808b0112) (w 0x17c42d6801f006e 0x1762f1800d0a9a 0x1be2ee818f0bc1 0x77a02ec05d014d))) (q (q (w 0xee13882c30076 0xdfa037c03700dd 0x2ac22c82fd00d2 0xdc13881a70776) (w 0x179203fc01b07b6 0x177401d807f047e 0x4037805d006e 0x342a685f10b5a)) (q (w 0x192435686448003 0x425580928077 0x600585eb0be2 0x253c21485490075) (w 0xdc28684f70bf2 0x153400585eb0036 0x2c2f58255001a 0xdcc19c403b89b2))))) (q (q (q (q (w 0xdc11184b90a5a 0x17c4254801b07b6 0x17ac00f803b04aa 0x44201dc4d90016) (w 0x1cfc31f405d8016 0x14341db84f70c86 0x10ac2a6803700ba 0x7c000800d0036)) (q (w 0x10ac26c803b0bb6 0xee000800d0036 0x272c037c0010bcd 0x1c4a03fc01b07b6) (w 0x76c14b81b7061e 0xf1432483e305f6 0xedc321863f057a 0x2c2f5803700ba))) (q (q (w 0x34000801b0be2 0x179c3b6800c806f 0x403f85db006e 0x2a410540378076) (w 0x1ac2a4863f057a 0x179c2b0800b0bd6 0x136c006854d0036 0xee00085f109c2)) (q (w 0x2f44bb828b0019 0x17c400585eb0076 0x6c00080370bce 0xdc3b685ee806f) (w 0x400585eb0bce 0x62f88061001a 0xde00585ef0bd5 0x92c15b82610bb9)))) (q (q (q (w 0x1ac05e82af001a 0xee2f8801b0016 0xabc05280570bb9 0x2c03580bd0bb6) (w 0xea005c5f10036 0x1ac2ed800b093a 0x42f8803700de 0xdc3b6806e8003)) (q (w 0x11c4000c00d0002 0x362a280008017 0xb9a00dc5470001 0x13040004037859e) (w 0x15e18c80008077 0x2028c0510001 0xa9c000405d897e 0x1ae242800080c3))) (q (q (w 0x2037c3210001 0xc7c000407f89de 0x22e25e80008113 0x2049c4830001) (w 0x564000409d82ce 0x29e2748000814b 0x2054c00b0e0d 0x6bc00040ab870a)) (q (w 0x2f600584e68167 0x2063c7e90001 0x13cc00040cb837e 0x3860b9800081b3) (w 0x772074c1050001 0x35c00040f78016 0x28e051800081af 0x207dc1cd0001))))))) (q (q (q (q (q (q (w 0x16d400041058962 0x4263778000820f 0x2085c1f30001 0x2c2dd4111828e) (w 0x4e00980008017 0x2089c1c30001 0x141c000411583a6 0x47e0b18000822f)) (q (w 0x2096c16b0001 0x604000412f8292 0x4ee28a8000826b 0x2076c0ed0001) (w 0xaa42f2400185e6 0x5ba09ec20f0482 0x12242ef41478566 0x14417c89628293))) (q (q (w 0x1c08f803f0dea 0x1cc02c82010f9e 0x7b401280150b6e 0x47c10f811703ea) (w 0xfe1ab800d0972 0x1b43ad81a103d9 0x14625b832b00e6 0x2cc036c02503e9)) (q (w 0x2cc0a5813c8167 0xefc00681050342 0xfc0aa813d80a2 0x125c19e80aa829f) (w 0x7b401281550f9e 0x47c10f811703ea 0x2ae1ab800d0972 0x7c43ad80930925)))) (q (q (q (w 0x101c07581f50ad2 0x48409283d1080a 0x53c05581fb02aa 0x5da049c00d06ae) (w 0x37c0b240ab803e 0xefa075c00d088e 0x24c0758125803e 0x37c0d981e48127)) (q (w 0x53e030809281d7 0x53c4c388070c8d 0x24e006809309b2 0x40416388c301e5) (w 0xfdc1d981a10606 0x3401f828100a2 0x87c03a4051800a 0x122443d4075823e))) (q (q (w 0x1d414081a10bc6 0x1534002805102ee 0x19a2028c0930802 0x1d6204809f0e5e) (w 0xfe028803f0279 0x14401f807502ed 0xfe049800d05d2 0x14606b8059000d)) (q (w 0xecc05082c70535 0x3c202cc00d07ee 0x153431f805900a2 0x1004205801f0156) (w 0x49401f80930806 0xfe04984090726 0x25c4be80a30099 0xcac0398591040a))))) (q (q (q (q (w 0x1461f484b70b6e 0x2cc02cc67b0cd1 0x4140d081310a26 0x3ca049c3bf001a) (w 0x52c080824500d2 0x3408281a10166 0x27c32c8097846a 0x4c4174800d0bc2)) (q (w 0xfc028809302aa 0xaa414782328143 0x28e0bb81891202 0x722050c00d0142) (w 0xa7c162806b13ba 0x37c082829b0862 0x2ae1ab8353001a 0x15d412184090a39))) (q (q (w 0x4c406f8659046a 0x35e2b082b31202 0x112a028c0510155 0x2ae00683bf0566) (w 0xacc480405180a2 0x1440bb818901e3 0x14601f800d0142 0x1bfc32340a180c2)) (q (w 0x34055856101ae 0xfc02884d90142 0x7b402b83e0807f 0x41c08f821f022e) (w 0x1b408b405188de 0x1b6006811f043e 0x196411a81a110f5 0x342f0828f000a)))) (q (q (q (w 0x14403682810a9a 0xfc2cd8125007e 0x196409880968143 0x14400685e1051e) (w 0x38a028c0a1007e 0x14404983e90656 0x166c05180a1007e 0x240201fc03f001a)) (q (w 0xfc00685eb0e72 0x3402a403f8036 0xfe01f801b00a3 0x61a049c00d0bd5) (w 0x6842924097871a 0xbbc082825700c2 0x7c0068647012e 0x15c035403f807e))) (q (q (w 0x14400d803e812f 0x424213403f8036 0xa6c04780f88143 0x106c075408f81be) (w 0x19a415f88e68147 0x1d8407440ab801a 0x17842d8837d0136 0xabc00c40d7807e)) (q (w 0x178407cc5e701c7 0x35e00680d7020f 0x54a084c78b0bb5 0x12b4084411781ae) (w 0x17ac2d18235026e 0x49614685e1001a 0x3409bc1090bd5 0x4941468727041e)))))) (q (q (q (q (q (w 0xfc06b81170bc2 0x14c1a8864881af 0x191c27282b70e46 0x4e431f85fb001a) (w 0x1cdc20b4053807e 0x261c26c85b109ca 0x35c07d80530272 0x14e01f8437007e)) (q (w 0x3407d80c7026d 0x14c06b83bf041e 0x62029c03f086e 0x14c08340c7917e) (w 0x8f41944053801a 0x35c02980fb85de 0x1962029c03f0972 0x14b2055c00d0156))) (q (q (w 0x16c41be81a100c2 0xd9c051835881af 0x1c8c01940a3844a 0x27c060803383a2) (w 0x12dc01f80d6822f 0xa0407383be824b 0x1f209bc053007e 0x89c1be81e90222)) (q (w 0x4dc09ec4b70b62 0x39c0554137807e 0x39e24481088157 0xfc14082b30156) (w 0x2ae09b812500a6 0x3415d809f044d 0x49409b80ab05d2 0x1f2055c053007e)))) (q (q (q (w 0x2ac083407d8836 0x16c400740ab801a 0xc243988524801f 0x4142d881a100c2) (w 0xd4439181ca8213 0x41424841258b62 0x1a1c15b81ca826f 0x494196813709ee)) (q (w 0x7ac01f83bf0b62 0x158408440ab8156 0x49601f813903d6 0xacc11a86e70bb9) (w 0x2ac09285e3026f 0x14e006810700a6 0xfc082815301f5 0x41e08280fa8157))) (q (q (w 0x11bc0ba80c91029 0x2ae02980aa824b 0x8f41528039064d 0x179c01a85db05de) (w 0x4cc083800d0bd6 0x17ac2f380350bb6 0x3401f80530156 0xa5c26c806c806b)) (q (w 0xfe03080b28073 0x14e00681050342 0xdf4070811109d5 0xbbc082823d01f6) (w 0xd600d803480db 0xed2055c2b10031 0xc0c391803d079a 0x118a059c4550066))))) (q (q (q (q (w 0x1902070c0810836 0x10443d7839b0566 0x83426a40fb8ac2 0x1c044806b025a) (w 0x13dc2bf842912ba 0x3d42db80730c22 0xa3a039c4b70c92 0x136403981078566)) (q (w 0x15843d786ff0522 0x1ce02880930a9a 0x446044812d00d5 0x13dc00380b70afd) (w 0x192407a85b70c22 0x136408887cb096e 0x158437f80fb0522 0x12dc03985eb0822))) (q (q (w 0x1ce2a6800d006a 0x185c2ff87b70241 0xe42f0809f0552 0x3403280fb0f5e) (w 0xe604985610822 0x15843d781070bc1 0x44a05bc0510126 0x2dc01c40f584e2)) (q (w 0x21a201cc05100e6 0x1ce16181390b62 0x176421f85cb085d 0x211c1af84df081e) (w 0xacc2b0854d130e 0x187403a8120816f 0x1d600680650c8e 0x484204839b01ad)))) (q (q (q (w 0x12dc00686130c82 0x3ee09c865b00e6 0x4842fb80b90c2d 0x3405cc065013e) (w 0x196c039807501f6 0x1d601c8139006a 0x40c07f85bd03e9 0xd6403e80430066)) (q (w 0xb0c09c80a30732 0x22f42e84033906e 0x1874019814d0b62 0xb0c09c86470d06) (w 0x19405b81168067 0x12642f08139001a 0xce00686fb0066 0x484204839b0211))) (q (q (w 0x19042b080f50c26 0xcc09c854d001a 0x48407a861c8087 0x3436d88470812) (w 0xd82051c5610a9a 0x28c24c80b9016e 0x1d40198043001a 0x179c01c80350272)) (q (w 0xdc019c00d00ca 0x1b40068055006a 0xa4432440338066 0xd400686470ba6) (w 0xe6019813d0066 0x174c021c00d0311 0x213c24a4065806a 0x4400683810a26)))))))) (q (q (q (q (q (q (q (w 0x4c401a80650822 0xcc09e80390066 0xb941b8403982a6 0x1c403380dd009e) (w 0x11641658007007a 0x6840298303025a 0x2643c086410556 0x41414881830c92)) (q (w 0x34323813104e6 0x1bfc42384d90ac2 0xcc01a85610822 0x153401c800d0c8e) (w 0x13e0198035074e 0xfcc289805900a5 0x14e0988035001a 0x10c11b87810cd1))) (q (q (w 0x93c00681430dce 0xacc48082b3006a 0x13c01c803300a6 0xdc0198035074e) (w 0x1f40924035806a 0x31c05581330a42 0x3e4006864300a2 0xce0198035001a)) (q (w 0x3401a805500d9 0x21a2019c01b0066 0x404640358586 0x131c06d83d101e6) (w 0xb0c1cb87bb0dd6 0x18fc16b86408003 0x11bc0c5802c806f 0x87c08f81b50202)))) (q (q (q (w 0x25a01cc0330076 0x10e08f803b044a 0x2ca000c0050001 0x1132027c0eb000a) (w 0x202c15a810f0992 0xfe404780690866 0x10441e7828705d2 0x2cc076842680a7)) (q (w 0x14d41c580530b36 0x18fc309816d094e 0xcc04980390502 0x13c2cd800480a7) (w 0x14c174809f022e 0x1604980390502 0xe2c2cd800106b1 0x141618399106e))) (q (q (w 0xffc14f40018126 0x33c263822b005a 0x1606f83570076 0x6a40c583ff131d) (w 0x39400386f3004e 0x102c1ab803b000a 0x1a002c03301be 0x102c00280a5013a)) (q (w 0x62c01684c6800b 0xcc01d8359038a 0xdbc3ec8502804f 0xb602b806b09b2) (w 0x1407686e3004d 0xbe42b085a6804f 0x258c0e383b10532 0x40c016804506b2))))) (q (q (q (q (w 0xc067811d121a 0x104400f85fb004e 0x1401d854f0716 0xec1c580a10066) (w 0xe9412e4027800a 0x134c263829f005b 0x1c06d8431038a 0x9c04e80a50076)) (q (w 0xe62088860804f 0x404980270bc2 0x1c044806a804f 0x1eec1d8871501b6) (w 0x20dc16180ed06b2 0x135401684c6808b 0xb0c1d881c50e2a 0xe940fb8526805b))) (q (q (w 0x1fc1bb84d5028a 0x2a4022802d06b2 0x9c08688370072 0x1782000c0010126) (w 0x404984110f96 0x9e37285da8003 0x95c16482ff10d1 0x6c000402d8246)) (q (w 0x155c11680628003 0xcc045827d005e 0x1160bc86468073 0x4c404985130bc1) (w 0xe42ee404f8002 0x64414b40398262 0x14e01984a5108e 0x14c016c02d040d)))) (q (q (q (w 0x104401c884f006e 0x20c12b80ba8073 0x125402ac2cf04e6 0x4600886130566) (w 0xe4008884f0bc1 0x13c1c581310822 0x600d80010126 0x184c008c03b01ad)) (q (w 0x20400283be8073 0x29c03f846506b2 0x26c1be85b1016a 0x430980390272) (w 0x1600086130d8a 0x3e09c8011001d 0x11941ac89870101 0x136405a80a700fe))) (q (q (w 0x4e404d837d0b62 0x44048861c8023 0x4415980e68023 0x22c06b400f801e) (w 0x3c36285dc8023 0x51a002c001000a 0xd4022400f829a 0x16c4006800f0272)) (q (w 0xe43de85da8073 0x442f0814d0566 0x1600d8001000a 0x22c1ce80b50b19) (w 0xfc4113837d0b62 0x12c35740118ac2 0xccc113837d0116 0x4e4008833301c2)))))) (q (q (q (q (q (w 0x6000800507e2 0xf42bb80310351 0x47c0fa806f03da 0x8b4000806101b2) (w 0x17401f40058066 0x46000821f023e 0x78a018c0cb06b1 0xe601983a30a7a)) (q (w 0x1cbc05c87b70bfd 0x441c58411051e 0x3c42f080930716 0x6f201dc0930bc2) (w 0x24c01d85e105d2 0xee04985e101e2 0xa0402e80050021 0xd72002c03b01de))) (q (q (w 0x243417a8529089e 0x1840d083090236 0xb3c000885f04ae 0x24a002c03b000a) (w 0x1600285e1004e 0xec00f802d006d 0xec00280c5000a 0x95c0d082ac800b)) (q (w 0x126430240118066 0x1b14057402781a2 0xda016c5dd000a 0xee00282810b32) (w 0x14a41c184590d71 0x15842a7858109ee 0xcc0d080610b62 0x6340d0803b00b6)))) (q (q (q (w 0xee00285b1005a 0xea01ec00d02d1 0x15840008645032a 0xee019802d094a) (w 0xe0c010401f803e 0xb3422c85810043 0x1ae403085b1056e 0x153c01fc5b10342)) (q (w 0x7c00280330ac2 0x4e4039803c803f 0xacc3dc84890ac2 0x1401d801f029a) (w 0x694019401f805a 0xb1c010816c8077 0x1ae401b863f0e46 0x16c403081a10a86))) (q (q (w 0x218c2f140218066 0x68401f86b90912 0x153c01080330b62 0x14a010c0330ac2) (w 0xf9c17084630812 0x16c42b0813f0a9e 0x14fc03b40378066 0x18fc01b86491326)) (q (w 0x4a401980010c8a 0x122201bc0210b62 0x5343dc85b10252 0xb40028021006e) (w 0xe0c0ab401f803e 0xd3c15c80d306b2 0x13c2010c3330872 0xe0c09d852b0162))))) (q (q (q (q (w 0x8b4199800101a6 0x1bc40cf8026806f 0x1922013c033065e 0xf24267803f83f2) (w 0xcc32285fb0c7e 0x3c19980ac808b 0x6341998281008a 0x4002801f005a)) (q (w 0x8403e8718801f 0x4e419984390572 0x13dc21480388043 0xccc210838708ca) (w 0x192409c80010c8a 0xfd402440398042 0x1a041b980390c8e 0xccc09c80210c92))) (q (q (w 0x1914002801f004e 0xb401985fb0002 0x8600f800f059e 0x1b9c29d80350079) (w 0xb3c19980cd0566 0x3c002802d0272 0x16a2007c021003e 0x63402e822d006e)) (q (w 0xf1c0194021827e 0xf9c061835c804f 0x133c01386490872 0x191419980210c26) (w 0x2112000c63f0002 0xccc02e827d006e 0x442f14021827e 0x6ec1ac4011827e)))) (q (q (q (w 0x16741c18379009a 0xd74040835b00c2 0xb6019816d09ee 0xd61f3827f08b5) (w 0x401081370021 0x8400882b30292 0x14007801f0002 0x7c007813f00aa)) (q (w 0x179c000c01b000a 0x3e000826e800b 0x6a2008c00100a1 0x47c011801505e2) (w 0x4d200ac00f0066 0xd5c19183dd005e 0x34019800f06a6 0x7bc1aa8084803f))) (q (q (w 0x3401980250646 0x8402180308043 0x3a4293823d003e 0x4400a80070332) (w 0x17408f822301b2 0x134200ac00d00c2 0x195416b86650266 0x3c00080110ab2)) (q (w 0x42c03e401f801a 0x8609980410192 0x4400f80c7000e 0x44200fc00d001e) (w 0xfa011c0610116 0x133c11e8645004e 0x8f401682b71102 0x17742f180258066))))))) (q (q (q (q (q (w 0x4400f80070046 0x4b4003401f802a 0x4043401f803e 0xb623780c6804f) (w 0x148a013c00d004e 0x133c012837d0116 0x1b5a012c23d00c2 0x8dc2b3872f0692)) (q (w 0x18fc4cd81970056 0xc01385dd004a 0x153c00a8011003e 0xe00080330126) (w 0x9d40098017000d 0x56007805d0446 0x5e00781330191 0x11bc06a82930cc9))) (q (q (w 0x25415b84290232 0x85c343857f099a 0x1054060800b017a 0x211c2b08793081e) (w 0xcc00780010a9e 0xd4093400b8126 0xa9419786750362 0x4ac005823d04be)) (q (w 0x5c0038259025e 0x442a785590c86 0x401980930006 0x31a00bc00d001e) (w 0x34007812d0042 0x50411481e6803f 0xf9c216402180c2 0x159c07b4025801e)))) (q (q (q (w 0x153c45f864108da 0x15f2013c0930066 0x942a7864507a6 0x960498033065e) (w 0x242a781970919 0x3c0498033055e 0x7c017c0250057 0xc00880070046)) (q (w 0x340164031802e 0x12942378026805b 0x3a013c0330c26 0xae015803580be) (w 0x5c018802d004e 0xe00180150022 0x11c22f84390661 0xcc11e837d07e2))) (q (q (w 0x2d408a4017801e 0x8f40258017045e 0x1a8c2ee4017801e 0x153c2ae8028805b) (w 0xc60198093001e 0x14018802d0bc1 0x205a001c003015e 0x15dc0f640138026)) (q (w 0x18408f8223017e 0x1b1a018c00f0066 0x1a402e8031095a 0x432186550006) (w 0x1b1c03d82588063 0x3c32a864300d2 0xc430c81d90002 0x4432180030caa))))) (q (q (q (w 0x4c00140318002 0x205a009c00f0062 0x8400781330016 0x1b5c33282470296) (w 0x3a005c00100d2 0x2a010c00100f2 0x4c30c8021133a 0x156432180110062)) (q (w 0x34000800300d2 0x8c00f80248003 0x400e8027000e 0xe00680af002a) (w 0x7400180e30055 0xe00680af0002 0x5c1e080090075 0x3c01980930052))) (q (q (w 0x12bc2f08019005a 0x740578003000f 0x3f2000c00d0002 0x7fc099807100fa) (w 0x3400780c701b6 0xc01a802e8007 0x2bc002801d0002 0x740578007001a)) (q (w 0xd800d000a 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h3 h14 h28 h33 h56 h58 h60 h62 h64 h94 h120 h122 h188
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u9 := (R u3 (R u1 Z9 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u67 := (R u3 Z88 3)
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u7 (R u3 Z303 3) 7)
  have u15 := (R u7 (R u3 Z311 3) 7)
  have u23 := (R u7 (R u3 Z312 3) 7)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u60 Z3052 60)
  have u126 := (R u62 Z3158 62)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u78 := (R (R u3 Z3897 3) u14 14)
  have u97 := (R u3 Z3912 3)
  have u39 := (R u3 Z3917 3)
  have u103 := (R u3 Z3918 3)
  have u4 := (R u7 (R u3 (R u1 Z89 1) 3) 7)
  have u11 := (R u7 (R u3 (R u1 Z99 1) 3) 7)
  have u19 := (R u7 (R u3 (R u1 Z100 1) 3) 7)
  have u35 := (R u7 (R u3 (R u1 Z101 1) 3) 7)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2479550 := ⟨⟨⟨⟨⟨(R u65 Z21 65),(R u71 Z1171 71),(R u101 Z2304 101),Z3945⟩,⟨Z480,(R Z1444 u124 124),(R (R Z2567 u58 58) u178 178),Z4078⟩,⟨(R (R u78 Z703 78) u94 94),Z1651,(R u120 Z2839 120),(R (R u78 Z703 78) u94 94)⟩,⟨Z954,(R u120 Z2056 120),(R (R Z3233 u64 64) u191 191),Z954⟩⟩,⟨⟨Z179,Z1220,(R u78 Z2368 78),Z3992⟩,⟨(R Z540 u67 67),Z1501,Z2651,Z4147⟩,⟨(R (R (R Z782 u8 8) u14 14) u15 15),Z1758,(R u120 Z2902 120),(R (R (R Z782 u8 8) u14 14) u15 15)⟩,⟨Z1004,Z2170,Z3415,Z1004⟩⟩,⟨⟨(R u78 Z290 78),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2427,Z4018⟩,⟨Z587,(R (R Z1579 u15 15) u23 23),Z2689,Z587⟩,⟨Z804,Z1853,(R u57 Z2928 57),Z804⟩,⟨Z1058,(R u60 Z2226 60),Z3665,Z1058⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z1389 u89 89) u123 123),Z2483,Z4045⟩,⟨Z637,Z1598,(R u62 Z2770 62),Z637⟩,⟨Z902,(R u101 Z1932 101),(R u62 (R u57 Z3106 57) 62),Z902⟩,⟨Z1108,Z2251,(R u3 Z3903 3),Z1108⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1177,Z2329,Z3953⟩,⟨(R u78 Z484 78),Z1448,(R (R Z2615 u35 35) u179 179),Z4108⟩,⟨(R u71 Z739 71),(R Z1656 u94 94),(R Z2858 u103 103),(R u71 Z739 71)⟩,⟨(R Z966 u67 67),(R u57 Z2070 57),(R (R Z3259 u123 123) u125 125),(R Z966 u67 67)⟩⟩,⟨⟨Z184,(R u120 Z1224 120),Z2382,Z3999⟩,⟨(R (R (R Z569 u11 11) u28 28) u140 140),(R u62 Z1507 62),(R u60 Z2661 60),Z4157⟩,⟨Z790,(R Z1763 u97 97),(R u120 Z2909 120),Z790⟩,⟨Z1019,(R (R (R Z2195 u11 11) u35 35) u171 171),Z3475,Z1019⟩⟩,⟨⟨(R u71 Z321 71),(R u122 Z1329 122),Z2435,Z4026⟩,⟨Z593,Z1583,(R u37 Z2703 37),Z593⟩,⟨(R (R Z859 u89 89) u113 113),Z1867,(R u122 (R u121 Z2982 121) 122),(R (R Z859 u89 89) u113 113)⟩,⟨(R Z1072 u69 69),Z2232,Z3746,(R Z1072 u69 69)⟩⟩,⟨⟨Z440,(R (R Z1393 u89 89) u123 123),Z2487,Z4056⟩,⟨(R Z651 u69 69),Z1606,(R u120 Z2780 120),(R Z651 u69 69)⟩,⟨Z907,(R u101 Z1938 101),(R u57 Z3117 57),Z907⟩,⟨Z1121,Z2258,(R u3 Z3915 3),Z1121⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z1206 u8 8) u23 23) u56 56),(R u62 Z2341 62),Z3980⟩,⟨Z522,(R Z1471 u157 157),(R (R Z2641 u113 113) u123 123),Z4133⟩,⟨(R u71 Z746 71),Z1726,(R u120 Z2889 120),(R u71 Z746 71)⟩,⟨(R (R (R Z992 u19 19) u28 28) u148 148),Z2130,(R (R Z3263 u123 123) u125 125),(R (R (R Z992 u19 19) u28 28) u148 148)⟩⟩,⟨⟨(R Z189 u67 67),(R u120 Z1228 120),(R (R Z2406 u15 15) u39 39),Z4005⟩,⟨Z574,(R u62 Z1515 62),(R u120 Z2674 120),Z574⟩,⟨(R u78 Z796 78),(R (R (R Z1817 u67 67) u97 97) u103 103),(R u57 Z2920 57),(R u78 Z796 78)⟩,⟨Z1023,(R Z2218 u105 105),Z3548,Z1023⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R (R Z1362 u11 11) u19 19) u28 28) u155 155),Z2462,Z4033⟩,⟨Z597,Z1588,(R u101 Z2729 101),Z597⟩,⟨Z879,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u60 (R u57 Z3002 57) 60),Z879⟩,⟨Z1089,Z2236,Z3820,Z1089⟩⟩,⟨⟨(R u78 Z467 78),Z1425,Z2541,Z4060⟩,⟨(R u78 Z687 78),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u120 Z2792 120),(R u78 Z687 78)⟩,⟨Z914,Z1957,(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),Z914⟩,⟨(R Z1126 u94 94),Z2267,(R u3 Z3927 3),(R Z1126 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1213,Z2356,Z3984⟩,⟨Z529,(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R Z2646 u113 113) u123 123),Z4140⟩,⟨Z754,Z1750,(R u120 Z2896 120),Z754⟩,⟨Z997,(R (R Z2141 u58 58) u170 170),(R u120 Z3310 120),Z997⟩⟩,⟨⟨(R u78 Z284 78),(R u57 Z1248 57),Z2414,Z4011⟩,⟨Z580,Z1554,(R u120 Z2680 120),Z580⟩,⟨(R u78 Z800 78),(R (R (R Z1843 u4 4) u35 35) u164 164),(R u57 Z2924 57),(R u78 Z800 78)⟩,⟨Z1051,(R (R Z2222 u105 105) u123 123),Z3613,Z1051⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R (R Z1366 u11 11) u19 19) u28 28) u155 155),Z2472,Z4041⟩,⟨(R u78 Z628 78),Z1592,Z2753,(R u78 Z628 78)⟩,⟨Z894,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u57 Z3012 57),Z894⟩,⟨(R Z1100 u150 150),(R u60 Z2240 60),Z3868,(R Z1100 u150 150)⟩⟩,⟨⟨(R u78 Z473 78),Z1432,Z2560,Z4071⟩,⟨(R (R u78 Z699 78) u94 94),Z1639,(R (R (R Z2829 u23 23) u39 39) u56 56),(R (R u78 Z699 78) u94 94)⟩,⟨Z947,(R u120 Z2051 120),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190),Z947⟩,⟨(R u71 Z1161 71),Z2276,Z3941,(R u71 Z1161 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u71 Z1172 71),(R u101 Z2311 101),Z3948⟩,⟨Z481,(R Z1445 u124 124),(R u122 Z2582 122),Z4105⟩,⟨(R (R u78 Z704 78) u94 94),(R Z1653 u94 94),(R u120 Z2841 120),(R (R u78 Z704 78) u94 94)⟩,⟨Z958,(R u120 Z2057 120),(R (R Z3234 u64 64) u191 191),Z958⟩⟩,⟨⟨Z181,(R u120 Z1221 120),(R u78 Z2370 78),Z3993⟩,⟨(R Z541 u67 67),Z1502,(R u60 Z2655 60),Z4148⟩,⟨(R u78 Z785 78),(R Z1760 u97 97),(R u120 Z2906 120),(R u78 Z785 78)⟩,⟨Z1008,(R (R Z2191 u35 35) u171 171),Z3420,Z1008⟩⟩,⟨⟨(R u78 Z293 78),(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2432 u103 103),Z4019⟩,⟨Z588,Z1580,(R u120 Z2692 120),Z588⟩,⟨(R u65 Z840 65),Z1857,(R (R (R u57 Z2929 57) u58 58) u185 185),(R u65 Z840 65)⟩,⟨Z1060,Z2227,Z3666,Z1060⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z1390 u89 89) u123 123),Z2484,Z4049⟩,⟨Z638,Z1603,(R u62 Z2771 62),Z638⟩,⟨Z903,(R u101 Z1933 101),(R u62 (R u57 Z3110 57) 62),Z903⟩,⟨Z1109,Z2253,(R u3 Z3905 3),Z1109⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1182,Z2330,Z3954⟩,⟨(R u78 Z485 78),Z1450,(R (R Z2616 u19 19) u179 179),Z4109⟩,⟨(R u71 Z740 71),Z1657,(R u120 Z2886 120),(R u71 Z740 71)⟩,⟨(R Z969 u67 67),Z2117,(R (R Z3260 u123 123) u125 125),(R Z969 u67 67)⟩⟩,⟨⟨Z185,Z1225,Z2385,Z4000⟩,⟨(R (R (R (R Z570 u4 4) u11 11) u28 28) u140 140),(R u62 Z1509 62),(R u60 Z2662 60),Z4161⟩,⟨Z791,Z1799,(R u120 Z2910 120),Z791⟩,⟨Z1020,Z2201,Z3521,Z1020⟩⟩,⟨⟨(R u71 Z330 71),(R u122 Z1330 122),Z2439,Z4027⟩,⟨Z594,Z1584,(R u37 Z2706 37),Z594⟩,⟨Z864,Z1868,(R (R (R u122 Z2998 122) u124 124) u126 126),Z864⟩,⟨(R Z1075 u69 69),(R u60 Z2233 60),Z3752,(R Z1075 u69 69)⟩⟩,⟨⟨Z456,Z1421,(R u57 Z2490 57),Z4057⟩,⟨(R u78 Z680 78),Z1608,(R u120 Z2783 120),(R u78 Z680 78)⟩,⟨Z909,(R u101 Z1939 101),(R u57 Z3118 57),Z909⟩,⟨(R Z1123 u94 94),Z2260,(R u3 Z3921 3),(R Z1123 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1209,(R u62 Z2343 62),Z3981⟩,⟨Z523,(R Z1472 u157 157),(R (R Z2642 u113 113) u123 123),Z4134⟩,⟨(R u71 Z748 71),(R (R Z1734 u2 2) u33 33),(R u120 Z2890 120),(R u71 Z748 71)⟩,⟨(R (R (R (R Z994 u4 4) u19 19) u28 28) u148 148),Z2135,(R u120 Z3298 120),(R (R (R (R Z994 u4 4) u19 19) u28 28) u148 148)⟩⟩,⟨⟨(R Z190 u67 67),Z1229,Z2409,Z4008⟩,⟨Z576,(R u62 Z1518 62),Z2676,Z576⟩,⟨(R u78 Z797 78),Z1818,(R u57 Z2921 57),(R u78 Z797 78)⟩,⟨(R (R (R Z1046 u5 5) u17 17) u23 23),(R (R Z2219 u105 105) u123 123),Z3551,(R (R (R Z1046 u5 5) u17 17) u23 23)⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R Z1363 u19 19) u28 28) u155 155),Z2463,Z4034⟩,⟨Z598,Z1589,(R u101 Z2736 101),Z598⟩,⟨Z882,(R u101 Z1891 101),(R u60 (R u57 Z3003 57) 60),Z882⟩,⟨Z1091,(R u60 Z2237 60),Z3823,Z1091⟩⟩,⟨⟨Z469,Z1426,Z2547,Z4064⟩,⟨(R u78 Z691 78),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u120 Z2795 120),(R u78 Z691 78)⟩,⟨Z915,Z2011,(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190),Z915⟩,⟨(R Z1127 u94 94),(R Z2270 u124 124),(R u3 Z3929 3),(R Z1127 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u120 Z1215 120),(R u78 Z2359 78),Z3987⟩,⟨Z531,(R (R (R Z1496 u89 89) u94 94) u125 125),Z2647,Z4141⟩,⟨Z758,Z1751,(R u120 Z2898 120),Z758⟩,⟨Z999,(R (R Z2143 u58 58) u170 170),(R (R Z3313 u124 124) u126 126),Z999⟩⟩,⟨⟨Z285,Z1288,Z2415,Z4012⟩,⟨Z581,Z1557,Z2683,Z581⟩,⟨Z801,(R (R Z1844 u4 4) u164 164),(R u57 Z2925 57),Z801⟩,⟨Z1053,Z2223,Z3635,Z1053⟩⟩,⟨⟨(R u71 Z369 71),Z1372,Z2475,Z4042⟩,⟨(R u78 Z631 78),Z1594,(R u62 Z2758 62),(R u78 Z631 78)⟩,⟨Z895,(R u37 Z1910 37),(R u57 Z3013 57),Z895⟩,⟨(R Z1102 u150 150),(R u60 Z2242 60),(R u3 Z3895 3),(R Z1102 u150 150)⟩⟩,⟨⟨(R u78 Z477 78),Z1434,(R (R Z2562 u58 58) u178 178),Z4072⟩,⟨(R u78 Z700 78),Z1641,(R u120 Z2833 120),(R u78 Z700 78)⟩,⟨Z948,(R u120 Z2053 120),Z3211,Z948⟩,⟨(R u71 Z1163 71),(R u37 Z2278 37),Z3942,(R u71 Z1163 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u71 Z1174 71),(R u101 Z2317 101),Z3951⟩,⟨Z482,(R Z1446 u124 124),(R Z2590 u113 113),Z4106⟩,⟨(R u71 Z733 71),(R Z1654 u94 94),Z2843,(R u71 Z733 71)⟩,⟨Z961,(R Z2059 u103 103),Z3257,Z961⟩⟩,⟨⟨Z182,Z1222,(R u78 Z2373 78),Z3994⟩,⟨(R Z545 u67 67),(R u62 Z1504 62),(R u60 Z2656 60),Z4152⟩,⟨(R u78 Z787 78),(R Z1761 u97 97),(R u120 Z2907 120),(R u78 Z787 78)⟩,⟨Z1017,(R (R Z2193 u11 11) u171 171),Z3470,Z1017⟩⟩,⟨⟨(R Z296 u69 69),(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2433 u103 103),Z4022⟩,⟨Z591,Z1581,(R Z2697 u124 124),Z591⟩,⟨(R u65 Z843 65),Z1865,(R u122 (R u121 Z2980 121) 122),(R u65 Z843 65)⟩,⟨Z1064,(R u60 Z2229 60),Z3670,Z1064⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z1391 u89 89) u123 123),Z2485,Z4050⟩,⟨Z641,Z1604,(R u62 Z2773 62),Z641⟩,⟨Z904,(R u101 Z1934 101),(R u62 (R u57 Z3111 57) 62),Z904⟩,⟨Z1112,Z2254,(R u3 Z3907 3),Z1112⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1193,(R u62 Z2332 62),Z3955⟩,⟨Z490,(R Z1469 u157 157),(R (R (R Z2618 u19 19) u35 35) u179 179),Z4113⟩,⟨(R u71 Z742 71),(R Z1658 u94 94),(R u120 Z2887 120),(R u71 Z742 71)⟩,⟨Z970,Z2124,(R Z3261 u125 125),Z970⟩⟩,⟨⟨Z186,(R u120 Z1226 120),Z2388,Z4001⟩,⟨(R (R (R (R Z571 u4 4) u11 11) u28 28) u140 140),Z1511,Z2663,(R (R (R (R Z571 u4 4) u11 11) u28 28) u140 140)⟩,⟨Z794,(R (R (R Z1813 u67 67) u97 97) u103 103),(R u120 Z2911 120),Z794⟩,⟨Z1021,Z2203,Z3525,Z1021⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R Z1335 u89 89) u94 94),(R (R Z2458 u64 64) u176 176),Z4028⟩,⟨Z595,Z1585,(R u37 Z2710 37),Z595⟩,⟨Z875,Z1869,(R u60 (R u57 Z3000 57) 60),Z875⟩,⟨Z1076,Z2234,Z3810,Z1076⟩⟩,⟨⟨(R (R (R Z461 u2 2) u9 9) u14 14),Z1422,(R u57 Z2493 57),Z4058⟩,⟨(R u78 Z682 78),Z1609,Z2786,(R u78 Z682 78)⟩,⟨Z910,(R u101 Z1940 101),(R u62 Z3167 62),Z910⟩,⟨(R Z1124 u94 94),Z2262,(R u3 Z3923 3),(R Z1124 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1210,(R u62 Z2346 62),Z3982⟩,⟨Z525,Z1487,(R Z2643 u113 113),Z4135⟩,⟨(R u71 Z749 71),(R (R Z1735 u2 2) u33 33),(R u120 Z2894 120),(R u71 Z749 71)⟩,⟨(R (R (R (R Z995 u4 4) u19 19) u28 28) u148 148),(R (R Z2138 u58 58) u170 170),(R u120 Z3299 120),(R (R (R (R Z995 u4 4) u19 19) u28 28) u148 148)⟩⟩,⟨⟨Z247,(R u57 Z1239 57),Z2411,Z4009⟩,⟨Z577,(R Z1521 u14 14),Z2677,Z577⟩,⟨(R u78 Z798 78),(R (R Z1839 u35 35) u164 164),(R u57 Z2922 57),(R u78 Z798 78)⟩,⟨(R (R (R Z1049 u5 5) u17 17) u23 23),(R (R Z2220 u105 105) u123 123),Z3604,(R (R (R Z1049 u5 5) u17 17) u23 23)⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z1364 u11 11) u28 28) u155 155),Z2464,Z4035⟩,⟨Z599,Z1590,(R u101 Z2742 101),Z599⟩,⟨Z891,(R u101 Z1892 101),(R u57 Z3010 57),Z891⟩,⟨Z1094,Z2238,Z3854,Z1094⟩⟩,⟨⟨Z470,Z1428,Z2548,Z4067⟩,⟨(R u78 Z693 78),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2798,(R u78 Z693 78)⟩,⟨Z944,(R (R (R Z2035 u8 8) u39 39) u56 56),(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190),Z944⟩,⟨(R Z1128 u94 94),(R Z2273 u124 124),(R u3 Z3937 3),(R Z1128 u94 94)⟩⟩⟩,⟨⟨⟨Z87,(R u120 Z1217 120),(R u78 Z2362 78),Z3990⟩,⟨Z535,(R (R Z1497 u94 94) u125 125),(R u60 Z2649 60),Z4142⟩,⟨Z777,Z1753,(R u120 Z2899 120),Z777⟩,⟨Z1000,(R u122 Z2155 122),Z3324,Z1000⟩⟩,⟨⟨(R u78 Z287 78),Z1296,Z2418,Z4016⟩,⟨Z582,Z1560,(R u120 Z2685 120),Z582⟩,⟨Z802,Z1848,(R u57 Z2926 57),Z802⟩,⟨Z1054,Z2224,Z3661,Z1054⟩⟩,⟨⟨(R u71 Z370 71),Z1384,Z2478,Z4043⟩,⟨(R u78 Z632 78),Z1595,Z2760,(R u78 Z632 78)⟩,⟨Z897,(R u37 Z1911 37),(R u57 Z3014 57),Z897⟩,⟨Z1103,(R u60 Z2243 60),(R u3 Z3899 3),Z1103⟩⟩,⟨⟨(R u78 Z478 78),Z1437,(R (R Z2563 u58 58) u178 178),Z4073⟩,⟨(R (R u78 Z701 78) u94 94),Z1642,(R u120 Z2834 120),(R (R u78 Z701 78) u94 94)⟩,⟨Z950,(R u120 Z2054 120),Z3231,Z950⟩,⟨(R u71 Z1167 71),(R u37 Z2281 37),Z3943,(R u71 Z1167 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u71 Z1175 71),(R (R Z2325 u105 105) u125 125),Z3952⟩,⟨(R u78 Z483 78),Z1447,Z2594,Z4107⟩,⟨(R u71 Z736 71),(R Z1655 u94 94),Z2845,(R u71 Z736 71)⟩,⟨(R Z964 u67 67),(R u57 Z2067 57),(R (R Z3258 u123 123) u125 125),(R Z964 u67 67)⟩⟩,⟨⟨Z183,(R u120 Z1223 120),(R Z2376 u126 126),Z3998⟩,⟨Z546,Z1505,Z2657,Z4153⟩,⟨(R u78 Z788 78),(R Z1762 u97 97),(R u120 Z2908 120),(R u78 Z788 78)⟩,⟨Z1018,(R (R (R Z2194 u11 11) u35 35) u171 171),Z3472,Z1018⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2434 u103 103),Z4025⟩,⟨Z592,Z1582,Z2700,Z592⟩,⟨(R u65 Z849 65),Z1866,(R u122 (R u121 Z2981 121) 122),(R u65 Z849 65)⟩,⟨Z1067,(R u60 Z2231 60),Z3690,Z1067⟩⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R Z1392 u123 123),Z2486,Z4053⟩,⟨Z644,Z1605,(R Z2776 u56 56),Z644⟩,⟨Z906,(R u101 Z1936 101),(R u62 (R u57 Z3112 57) 62),Z906⟩,⟨Z1114,Z2256,(R u3 Z3909 3),Z1114⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z1205 u8 8) u23 23) u56 56),(R u62 Z2335 62),Z3959⟩,⟨Z520,(R Z1470 u157 157),(R (R (R Z2619 u19 19) u35 35) u179 179),Z4132⟩,⟨(R u71 Z745 71),Z1712,(R u120 Z2888 120),(R u71 Z745 71)⟩,⟨(R (R (R (R Z991 u4 4) u19 19) u28 28) u148 148),Z2126,(R Z3262 u123 123),(R (R (R (R Z991 u4 4) u19 19) u28 28) u148 148)⟩⟩,⟨⟨Z187,(R u120 Z1227 120),(R (R Z2404 u15 15) u39 39),Z4002⟩,⟨(R (R (R Z572 u4 4) u28 28) u140 140),(R u62 Z1513 62),(R u60 Z2667 60),(R (R (R Z572 u4 4) u28 28) u140 140)⟩,⟨(R u78 Z795 78),(R (R (R Z1814 u67 67) u97 97) u103 103),(R u57 Z2919 57),(R u78 Z795 78)⟩,⟨Z1022,(R (R Z2217 u105 105) u123 123),Z3546,Z1022⟩⟩,⟨⟨(R u71 Z361 71),Z1341,(R (R Z2460 u64 64) u176 176),Z4029⟩,⟨Z596,Z1586,(R u37 Z2712 37),Z596⟩,⟨Z877,Z1870,(R u60 (R u57 Z3001 57) 60),Z877⟩,⟨Z1087,(R u60 Z2235 60),Z3813,Z1087⟩⟩,⟨⟨(R (R (R Z462 u2 2) u9 9) u14 14),Z1423,(R u57 Z2499 57),Z4059⟩,⟨(R u78 Z685 78),Z1614,(R u120 Z2791 120),(R u78 Z685 78)⟩,⟨Z913,(R u101 Z1941 101),(R u62 Z3178 62),Z913⟩,⟨Z1125,Z2264,(R u3 Z3925 3),Z1125⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u120 Z1212 120),(R Z2351 u14 14),Z3983⟩,⟨Z526,(R (R Z1494 u89 89) u94 94),(R (R Z2644 u113 113) u123 123),Z4139⟩,⟨(R u71 Z751 71),Z1749,(R u120 Z2895 120),(R u71 Z751 71)⟩,⟨(R (R (R Z996 u4 4) u28 28) u148 148),(R (R Z2140 u58 58) u170 170),Z3300,(R (R (R Z996 u4 4) u28 28) u148 148)⟩⟩,⟨⟨(R (R (R (R Z269 u2 2) u5 5) u8 8) u14 14),(R u57 Z1242 57),Z2412,Z4010⟩,⟨Z579,Z1553,(R u120 Z2679 120),Z579⟩,⟨(R u78 Z799 78),(R (R (R Z1842 u4 4) u35 35) u164 164),(R u57 Z2923 57),(R u78 Z799 78)⟩,⟨Z1050,(R Z2221 u123 123),Z3610,Z1050⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R (R Z1365 u11 11) u19 19) u28 28) u155 155),Z2465,Z4038⟩,⟨(R u78 Z626 78),Z1591,(R (R Z2748 u113 113) u125 125),(R u78 Z626 78)⟩,⟨Z892,(R u101 Z1901 101),(R u57 Z3011 57),Z892⟩,⟨(R Z1097 u150 150),(R u60 Z2239 60),Z3866,(R Z1097 u150 150)⟩⟩,⟨⟨(R u78 Z472 78),Z1431,Z2554,Z4070⟩,⟨(R u78 Z696 78),Z1637,Z2806,(R u78 Z696 78)⟩,⟨Z945,(R u120 Z2049 120),(R (R u62 (R Z3183 u58 58) 62) u190 190),Z945⟩,⟨(R u71 Z1158 71),(R Z2275 u124 124),Z3940,(R u71 Z1158 71)⟩⟩⟩,⟨⟨⟨Z178,Z1219,Z2366,Z3991⟩,⟨Z538,(R (R (R Z1498 u89 89) u94 94) u125 125),Z2650,Z4146⟩,⟨(R (R (R Z780 u8 8) u14 14) u15 15),Z1754,(R u120 Z2901 120),(R (R (R Z780 u8 8) u14 14) u15 15)⟩,⟨Z1002,(R Z2165 u105 105),Z3380,Z1002⟩⟩,⟨⟨Z289,Z1305,Z2420,Z4017⟩,⟨Z586,Z1566,(R u120 Z2686 120),Z586⟩,⟨Z803,Z1852,(R u57 Z2927 57),Z803⟩,⟨Z1056,Z2225,Z3663,Z1056⟩⟩,⟨⟨Z386,(R Z1388 u89 89),Z2482,Z4044⟩,⟨(R u78 Z635 78),Z1597,(R u62 Z2762 62),(R u78 Z635 78)⟩,⟨Z901,(R u37 Z1913 37),(R u57 Z3015 57),Z901⟩,⟨Z1105,Z2250,(R u3 Z3901 3),Z1105⟩⟩,⟨⟨(R u78 Z479 78),(R Z1442 u124 124),(R (R Z2565 u58 58) u178 178),Z4074⟩,⟨(R (R u78 Z702 78) u94 94),Z1649,(R u120 Z2837 120),(R (R u78 Z702 78) u94 94)⟩,⟨Z952,Z2055,(R (R Z3232 u64 64) u191 191),Z952⟩,⟨(R u71 Z1169 71),(R Z2299 u173 173),Z3944,(R u71 Z1169 71)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
