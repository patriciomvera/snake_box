import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2483558 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3342663) (lf 155653) (lf 155653)) (lf 11208532131) (lf 125908377182341) (lf 15772475619)) (node (node (lf 385055) (lf 13087473688) (lf 385055) (lf 385055)) (lf 1053944579064430763) (lf 778319) (lf 15906726115)) (node (node (lf 86321931657349) (lf 12886376500) (lf 86321931657349) (lf 86321931657349)) (lf 12282388643) (lf 48934106603593) (lf 2023635)) (node (node (lf 33537319477269) (lf 17046683715) (lf 33537319477269) (lf 33537319477269)) (lf 11658900734476825231388) (lf 139103053766869) (lf 572024230804963390))) (node (node (node (lf 4630683653) (lf 3309935) (lf 4630683653) (lf 4630683653)) (lf 29139809902597) (lf 3837319128084159971336) (lf 1062977070778040484)) (node (node (lf 2214731785) (lf 12886179868) (lf 2214731785) (lf 2214731785)) (lf 130303739125925) (lf 114912724066449) (lf 7315497005)) (node (node (lf 47832447000599) (lf 13087719478) (lf 47832447000599) (lf 47832447000599)) (lf 4228309015) (lf 123709622509781) (lf 8523800631)) (node (node (lf 990879889489035404) (lf 16912449615) (lf 990879889489035404) (lf 990879889489035404)) (lf 140200686117023) (lf 9298167940976811278492) (lf 141304291885280))) (node (node (node (lf 581639) (lf 12482723847) (lf 581639) (lf 581639)) (lf 1026915284114751620) (lf 745549) (lf 9076843046387410583718)) (node (node (lf 1204243) (lf 12482723880) (lf 1204243) (lf 1204243)) (lf 7449600047) (lf 51132995625029) (lf 1957999)) (node (node (lf 18143619751945) (lf 116560715481146) (lf 18143619751945) (lf 18143619751945)) (lf 434217) (lf 4501428942933745877018) (lf 8523833435)) (node (node (lf 12819095703) (lf 126458870415456) (lf 12819095703) (lf 12819095703)) (lf 140750441922720) (lf 140202833862815) (lf 3162383))) (node (node (node (lf 684626317392527492) (lf 15301640199) (lf 684626317392527492) (lf 684626317392527492)) (lf 2751782949) (lf 5436448781) (lf 7047258185)) (node (node (lf 46732801122323) (lf 102266124582956) (lf 46732801122323) (lf 46732801122323)) (lf 3288702993) (lf 990910679573102740) (lf 60480388137008)) (node (node (lf 10404368998033204142098) (lf 16913006716) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 855786745484361882) (lf 51133398294557) (lf 68727664771132)) (node (lf 123708011454623) (lf 55531042054213) (lf 8302034753247350751392) (lf 3309867)))) (node (node (node (node (lf 1204357) (lf 3260747) (lf 1204357) (lf 1204357)) (lf 11476983971) (lf 56630687899719) (lf 59930162520133)) (node (node (lf 1187975) (lf 116558433779736) (lf 1187975) (lf 1187975)) (lf 26941055131685) (lf 1827023) (lf 9224444023324234498218)) (node (node (lf 117108257235077) (lf 12080242740) (lf 117108257235077) (lf 117108257235077)) (lf 6863008549520194945170) (lf 6510288983) (lf 2056371)) (node (node (lf 3394471143134332092428) (lf 117661166649416) (lf 3394471143134332092428) (lf 3394471143134332092428)) (lf 69823216705567) (lf 139103322218709) (lf 141304358887615))) (node (node (node (lf 11074084997) (lf 10200743943) (lf 11074084997) (lf 11074084997)) (lf 55528894341157) (lf 128107132035271) (lf 4353927054535982596166)) (node (node (lf 5436088337) (lf 10469629980) (lf 5436088337) (lf 5436088337)) (lf 792728653582860428) (lf 5839167571) (lf 110016824868412175078228012)) (node (node (lf 100615582834835) (lf 116560447045686) (lf 100615582834835) (lf 100615582834835)) (lf 105015642742935) (lf 123709622509721) (lf 17114783975)) (node (node (lf 6375612447) (lf 117661971955796) (lf 6375612447) (lf 6375612447)) (lf 140200551866543) (lf 53332690034775) (lf 3162371))) (node (node (node (lf 1630343) (lf 1597447) (lf 1630343) (lf 1630343)) (lf 56628540153895) (lf 1695949) (lf 7047274597)) (node (node (lf 10403094675) (lf 13422362664) (lf 10403094675) (lf 10403094675)) (lf 16040468655) (lf 414379549934633028) (lf 7449927727)) (node (node (lf 119307280507029) (lf 138550948364346) (lf 119307280507029) (lf 119307280507029)) (lf 34638710399027) (lf 14832853147) (lf 16980599019)) (node (node (lf 1318945) (lf 138553766936676) (lf 1318945) (lf 1318945)) (lf 1597507) (lf 9371954918371161129118) (lf 3326223))) (node (node (node (lf 42334217805837) (lf 16912449543) (lf 42334217805837) (lf 42334217805837)) (lf 32438613270563) (lf 14027432133) (lf 860201)) (node (node (lf 46730922074117) (lf 109962706092076) (lf 46730922074117) (lf 46730922074117)) (lf 106114751766673) (lf 4353827965996922093590) (lf 1007735)) (node (node (lf 120407060603027) (lf 1695939) (lf 120407060603027) (lf 120407060603027)) (lf 1126002723126591642) (lf 53332555767837) (lf 141304224768221)) (node (lf 106113677893777) (lf 55531042021381) (lf 9445746396616225063072) (lf 3326257)))) (node (node (node (node (lf 1335431) (lf 3342673) (lf 1335431) (lf 1335431)) (lf 29139809902627) (lf 127008023060679) (lf 486445941139456036)) (node (node (lf 1302663) (lf 126454038577176) (lf 1302663) (lf 1302663)) (lf 59927477723173) (lf 5436448841) (lf 7315742765)) (node (node (lf 117110136348821) (lf 123157382692916) (lf 117110136348821) (lf 117110136348821)) (lf 270245118056103956) (lf 6510288981) (lf 1126035161941164210)) (node (node (lf 86322065875085) (lf 14227767375) (lf 86322065875085) (lf 86322065875085)) (lf 106115691405495) (lf 139103322218653) (lf 9445881521099733975230))) (node (node (node (lf 11074183301) (lf 327687) (lf 11074183301) (lf 11074183301)) (lf 99517413499043) (lf 128107668971721) (lf 128108608643239)) (node (node (lf 11879456909) (lf 123155772080156) (lf 11879456909) (lf 11879456909)) (lf 1062946280693858444) (lf 14430150867) (lf 139104127590605)) (node (node (lf 118209782161559) (lf 126456051843126) (lf 118209782161559) (lf 118209782161559)) (lf 1107986125593821334) (lf 119311307448473) (lf 16577781943)) (node (node (lf 6375858207) (lf 138552693194836) (lf 6375858207) (lf 6375858207)) (lf 9371810785588751483038) (lf 69825498701855) (lf 3252619))) (node (node (node (lf 40134926016521) (lf 13422878792) (lf 40134926016521) (lf 40134926016521)) (lf 100617059360931) (lf 1794255) (lf 860263)) (node (node (lf 14161207443) (lf 14362001448) (lf 14161207443) (lf 14161207443)) (lf 12819226791) (lf 414379549934518292) (lf 140203773485287)) (node (node (lf 972865490711134344) (lf 13423345736) (lf 972865490711134344) (lf 972865490711134344)) (lf 4501284810151336230938) (lf 14698569883) (lf 17114816731)) (node (node (lf 53328528777233) (lf 139654889193596) (lf 53328528777233) (lf 53328528777233)) (lf 811075) (lf 436900847076180000) (lf 3195163))) (node (node (node (lf 95118293082253) (lf 85772107743256) (lf 95118293082253) (lf 95118293082253)) (lf 10994736881380318601250) (lf 15906480325) (lf 15638249672)) (node (node (lf 46732801187861) (lf 117659287601196) (lf 46732801187861) (lf 46732801187861)) (lf 3959873587) (lf 9076798002144061571270) (lf 1007699)) (node (node (lf 981871590655615122) (lf 14362894422) (lf 981871590655615122) (lf 981871590655615122)) (lf 33539064438813) (lf 68725718556749) (lf 140754468946140)) (node (lf 123705863905425) (lf 125907840344261) (lf 6778806307) (lf 3277119)))) (node (node (node (node (lf 873787397950718084) (lf 3342691) (lf 873787397950718084) (lf 873787397950718084)) (lf 55528894275619) (lf 1646665) (lf 130307766132901)) (node (node (lf 1695919) (lf 94568469331996) (lf 1695919) (lf 1695919)) (lf 3984766962290204639244) (lf 5436416017) (lf 7315693645)) (node (node (lf 7822230218758660702340) (lf 139650057355316) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 99517749035156) (lf 5973385241) (lf 974935)) (node (node (lf 720662262378037388) (lf 15034081376) (lf 720662262378037388) (lf 720662262378037388)) (lf 106115691372719) (lf 139103053652125) (lf 141304359002337))) (node (node (node (lf 1105927) (lf 12080021511) (lf 1105927) (lf 1105927)) (lf 125906229502117) (lf 8560262138234951729288) (lf 131407143297191)) (node (node (lf 14026940553) (lf 139648446742556) (lf 14026940553) (lf 14026940553)) (lf 4228243499) (lf 14430134419) (lf 1135037413930598604)) (node (node (lf 6715326495144419672198) (lf 13087752250) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 450613) (lf 1008925627905540248) (lf 8389615723)) (node (node (lf 14966595743) (lf 126458199326806) (lf 14966595743) (lf 14966595743)) (lf 141300197744801) (lf 123710025195735) (lf 3350935))) (node (node (node (lf 84122371432581) (lf 14228185172) (lf 84122371432581) (lf 84122371432581)) (lf 819750800901554310) (lf 1925339) (lf 7047274537)) (node (node (lf 15944596496403) (lf 16912449576) (lf 15944596496403) (lf 15944596496403)) (lf 1450033) (lf 990910679573217476) (lf 1144045712696787118)) (node (node (lf 32437539397651) (lf 14362869846) (lf 32437539397651) (lf 32437539397651)) (lf 105015911211163) (lf 53332555817045) (lf 2072701)) (node (lf 88521357631641) (lf 1859779) (lf 123710025212065) (lf 3227941))) (node (node (node (lf 918820095555379332) (lf 100065759117336) (lf 918820095555379332) (lf 918820095555379332)) (lf 129204227498147) (lf 15906480269) (lf 7449960491)) (node (node (lf 117108257235091) (lf 138550008840236) (lf 117108257235091) (lf 117108257235091)) (lf 12550840499) (lf 9076798002144061472918) (lf 679987)) (node (node (lf 1286173) (lf 15435874371) (lf 1286173) (lf 1286173)) (lf 68723570810925) (lf 105181121531399715726917660) (lf 69826975227967)) (node (lf 1335331) (lf 125907571875973) (lf 106993846205060452603936802) (lf 3227973))))) (node (node (node (node (node (lf 286725) (lf 3162443) (lf 286725) (lf 286725)) (lf 11476967587) (lf 7822338331541218279556) (lf 15504007331)) (node (node (lf 647199) (lf 109961363914776) (lf 647199) (lf 647199)) (lf 1053944578930204834) (lf 909391) (lf 16846266603)) (node (node (lf 99516339658901) (lf 12080144436) (lf 99516339658901) (lf 99516339658901)) (lf 12282388627) (lf 5973401685) (lf 2023603)) (node (node (lf 51131384602653) (lf 17047249022) (lf 51131384602653) (lf 51131384602653)) (lf 1564735) (lf 121510733455517) (lf 572024230268092478))) (node (node (node (lf 4630814725) (lf 3252619) (lf 4630814725) (lf 4630814725)) (lf 55528894308389) (lf 3837319128084159954952) (lf 1044961022799544484)) (node (node (lf 3288473609) (lf 10469531676) (lf 3288473609) (lf 3288473609)) (lf 97318390243469) (lf 123709085524113) (lf 68726792429645)) (node (node (lf 47832447049751) (lf 109963377180726) (lf 47832447049751) (lf 47832447049751)) (lf 34638307581975) (lf 119311441764553) (lf 7986798679)) (node (node (lf 1302559) (lf 16913129596) (lf 1302559) (lf 1302559)) (lf 105015911309487) (lf 9298154428528259072156) (lf 141304291885248))) (node (node (node (lf 1122439) (lf 12483354682) (lf 1122439) (lf 1122439)) (lf 1368103) (lf 745551) (lf 9076870068535266164902)) (node (node (lf 1543675923) (lf 1572904) (lf 1543675923) (lf 1543675923)) (lf 11879702699) (lf 46734814781461) (lf 7449960551)) (node (node (lf 3246771085906328846344) (lf 123157785346106) (lf 3246771085906328846344) (lf 3246771085906328846344)) (lf 434201) (lf 14967087323) (lf 8523833403)) (node (node (lf 14966579351) (lf 138553498501216) (lf 14966579351) (lf 14966579351)) (lf 1153027620231053472) (lf 140202699612375) (lf 3211535))) (node (node (node (lf 900799099506311300) (lf 15301927012) (lf 900799099506311300) (lf 900799099506311300)) (lf 3288670245) (lf 6241755205) (lf 7047258153)) (node (node (lf 15944596496389) (lf 12886310956) (lf 15944596496389) (lf 15944596496389)) (lf 3288670225) (lf 1761367) (lf 495455339618631728)) (node (node (lf 102815008792731) (lf 17047224446) (lf 102815008792731) (lf 102815008792731)) (lf 1126004372998078634) (lf 68725718605853) (lf 563017030879117372)) (node (lf 88521223381137) (lf 46734143692805) (lf 9445746397716005191840) (lf 3326251)))) (node (node (node (node (lf 1335429) (lf 3293515) (lf 1335429) (lf 1335429)) (lf 8338730055520019054755) (lf 98530627489893313900199942) (lf 55531981545509)) (node (node (lf 1302673) (lf 117657945423896) (lf 1302673) (lf 1302673)) (lf 59926403964965) (lf 1958095) (lf 1941613)) (node (node (lf 117110136316053) (lf 13893009460) (lf 117110136316053) (lf 117110136316053)) (lf 1482805) (lf 5973401673) (lf 1859795)) (node (node (lf 88521223397525) (lf 125357748158536) (lf 88521223397525) (lf 88521223397525)) (lf 69823216672815) (lf 123709890928797) (lf 140204578824415))) (node (node (node (lf 13221568645) (lf 10201653272) (lf 13221568645) (lf 13221568645)) (lf 55528357404677) (lf 128106595147913) (lf 4353927054535982596134)) (node (node (lf 5436219409) (lf 13892812828) (lf 5436219409) (lf 5436219409)) (lf 1062946280693907620) (lf 6107603027) (lf 139104127639781)) (node (node (lf 118207768879251) (lf 117659958689846) (lf 118207768879251) (lf 118207768879251)) (lf 855784546461073558) (lf 119311441666201) (lf 17114783959)) (node (node (lf 6375596059) (lf 123159530176596) (lf 6375596059) (lf 6375596059)) (lf 140200551866527) (lf 69825498701915) (lf 3187075))) (node (node (node (lf 1122313) (lf 1105987) (lf 1122313) (lf 1122313)) (lf 56628540203047) (lf 1679555) (lf 7047274597)) (node (node (lf 12013707411) (lf 647208) (lf 12013707411) (lf 12013707411)) (lf 11745452199) (lf 414379549934632980) (lf 8523735087)) (node (node (lf 720660063086346376) (lf 139650460008506) (lf 720660063086346376) (lf 720660063086346376)) (lf 34638710399003) (lf 14967070931) (lf 16980599003)) (node (node (lf 53328528793629) (lf 139653278580836) (lf 53328528793629) (lf 53328528793629)) (lf 565315) (lf 9371950412022486253726) (lf 3211543))) (node (node (node (lf 9887797112474236461060) (lf 16912539772) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 58827831877675) (lf 14832771277) (lf 7047028777)) (node (node (lf 46732801155093) (lf 11543371820) (lf 46732801155093) (lf 46732801155093)) (lf 97318457409680) (lf 4353854988144777674774) (lf 974931)) (node (node (lf 120409073885339) (lf 14227767363) (lf 120409073885339) (lf 120409073885339)) (lf 33539064504365) (lf 68725987057741) (lf 139105067180253)) (node (lf 123705863938193) (lf 97926090784102505085681668) (lf 1859683) (lf 3244349)))) (node (node (node (node (lf 1335443) (lf 3277149) (lf 1335443) (lf 1335443)) (lf 55528088969251) (lf 7896134315035445444742) (lf 468429893160960036)) (node (node (lf 1433735) (lf 138548666662936) (lf 1433735) (lf 1433735)) (lf 2213825486369090469900) (lf 6510223437) (lf 68726792478821)) (node (node (lf 117110136283269) (lf 125356405981236) (lf 117110136283269) (lf 117110136283269)) (lf 99517816152213) (lf 53332287332377) (lf 2023543)) (node (node (lf 121506572230805) (lf 14228774996) (lf 121506572230805) (lf 121506572230805)) (lf 106115691405487) (lf 139103053717709) (lf 9445881521099197104318))) (node (node (node (lf 13221666949) (lf 1105960) (lf 13221666949) (lf 13221666949)) (lf 125905692565667) (lf 8560262142083443769540) (lf 131407277777063)) (node (node (lf 14026940557) (lf 125354795368476) (lf 14026940557) (lf 14026940557)) (lf 3288719399) (lf 14698586323) (lf 139104127590573)) (node (node (lf 100615985488019) (lf 138550679928886) (lf 100615985488019) (lf 100615985488019)) (lf 1107989974220062870) (lf 123709622395033) (lf 16577650871)) (node (node (lf 10805829787) (lf 139652204838996) (lf 10805829787) (lf 10805829787)) (lf 9371810785588483047582) (lf 69825364451415) (lf 3285391))) (node (node (node (lf 40134926082057) (lf 1105999) (lf 40134926082057) (lf 40134926082057)) (lf 127005338427555) (lf 1925327) (lf 7047274569)) (node (node (lf 14161240211) (lf 15033172008) (lf 14161240211) (lf 14161240211)) (lf 16040452263) (lf 121510330785989) (lf 140203773452463)) (node (node (lf 972865490711117960) (lf 1572943) (lf 972865490711117960) (lf 972865490711117960)) (lf 4501284810151336165402) (lf 16846119067) (lf 17114816699)) (node (lf 53328528744465) (lf 1614019) (lf 436900846807679008) (lf 3326235))) (node (node (node (lf 112710479126669) (lf 10200875032) (lf 112710479126669) (lf 112710479126669)) (lf 96218878664867) (lf 13758931085) (lf 15638233288)) (node (node (lf 46732801122309) (lf 123156845821996) (lf 46732801122309) (lf 46732801122309)) (lf 3959840803) (lf 8191327264458147414166) (lf 1007667)) (node (node (lf 981886983952629915) (lf 15033983072) (lf 981886983952629915) (lf 981886983952629915)) (lf 68723570860077) (lf 51132995575837) (lf 139105000063196)) (node (lf 123708011454617) (lf 112713432342661) (lf 7181492323) (lf 3350935)))) (node (node (node (node (lf 1089541) (lf 3178861) (lf 1089541) (lf 1089541)) (lf 29140078370853) (lf 44535120453701) (lf 128108474179749)) (node (node (lf 927837191354318982) (lf 98966515908636) (lf 927837191354318982) (lf 927837191354318982)) (lf 97318390292645) (lf 6510223377) (lf 7315693613)) (node (node (lf 7822230220957683957892) (lf 102266795671606) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 99517749035156) (lf 6510288969) (lf 974903)) (node (node (lf 990879889489084564) (lf 15301640271) (lf 990879889489084564) (lf 990879889489084564)) (lf 106115691372703) (lf 9298167940976811344076) (lf 141304359002305))) (node (node (node (lf 73735) (lf 12080701492) (lf 73735) (lf 73735)) (lf 125905692565637) (lf 8560262142083443769480) (lf 9076870068535266394310)) (node (node (lf 11879587985) (lf 11543085096) (lf 11879587985) (lf 11879587985)) (lf 7449468971) (lf 14698569875) (lf 1135037413930598572)) (node (node (lf 7895918115861830975622) (lf 109963645616186) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 450601) (lf 1008925627771322520) (lf 8389615707)) (node (node (lf 10671579287) (lf 138552827412566) (lf 10671579287) (lf 10671579287)) (lf 141300197630113) (lf 140202833862875) (lf 3178761))) (node (node (node (lf 110510650499205) (lf 14362001415) (lf 110510650499205) (lf 110510650499205)) (lf 1035923583015338118) (lf 1053962173398220994) (lf 860261)) (node (node (lf 46730922074131) (lf 17046683688) (lf 46730922074131) (lf 46730922074131)) (lf 3288719405) (lf 990910679573217428) (lf 7449976913)) (node (node (lf 50031738724379) (lf 15033958496) (lf 50031738724379) (lf 50031738724379)) (lf 138001528610971) (lf 68725987057755) (lf 68726792364093)) (node (lf 106113677910173) (lf 1613893) (lf 141302345474265) (lf 3162407))) (node (node (node (lf 918828891648401540) (lf 102264782405656) (lf 918828891648401540) (lf 918828891648401540)) (lf 129205167038635) (lf 8707854109071898083468) (lf 7181459499)) (node (node (lf 99516339626131) (lf 139649520484396) (lf 99516339626131) (lf 99516339626131)) (lf 12148170915) (lf 9076798001593970114710) (lf 549504032302579762)) (node (node (lf 18143888236565) (lf 15436636262) (lf 18143888236565) (lf 18143888236565)) (lf 68723570810909) (lf 123709890978005) (lf 69826438225983)) (node (lf 2885984291) (lf 125908377247941) (lf 15504023779) (lf 3162439))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3195211) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12013838499) (lf 8412634141899923931268) (lf 15772442787)) (node (node (lf 647215) (lf 10201194520) (lf 647215) (lf 647215)) (lf 1053944579064422562) (lf 1712335) (lf 15906726059)) (node (node (lf 117108525703317) (lf 13087703092) (lf 117108525703317) (lf 117108525703317)) (lf 12550824099) (lf 48934106603545) (lf 2056419)) (node (node (lf 51131384569877) (lf 13422420040) (lf 51131384569877) (lf 51131384569877)) (lf 69823216705591) (lf 139103053766813) (lf 572022031244836926))) (node (node (node (lf 2508919334607006007301) (lf 3187075) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 55528088969221) (lf 119310502125765) (lf 1062975421309026468)) (node (node (lf 5435957257) (lf 13087506460) (lf 5435957257) (lf 5435957257)) (lf 130304007577765) (lf 941365585509941392) (lf 68726792429613)) (node (node (lf 84022336846697872777953286) (lf 12214460470) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 4353710854812276670486) (lf 119311441764505) (lf 7986798647)) (node (node (lf 2214846487) (lf 17046683727) (lf 2214846487) (lf 2214846487)) (lf 105015911309471) (lf 9298167940976408625308) (lf 141304291655872))) (node (node (node (lf 1237127) (lf 1572871) (lf 1237127) (lf 1237127)) (lf 56627600613411) (lf 876623) (lf 9076870067985174806694)) (node (node (lf 1812111379) (lf 548904) (lf 1812111379) (lf 1812111379)) (lf 11879702695) (lf 51133264076869) (lf 8523735147)) (node (node (lf 88520954929301) (lf 125356808634426) (lf 88520954929301) (lf 88520954929301)) (lf 335897) (lf 14832853203) (lf 8255135803)) (node (node (lf 14966841503) (lf 139653010145376) (lf 14966841503) (lf 14966841503)) (lf 1153027620231053472) (lf 140202699579551) (lf 3244303))) (node (node (node (lf 1155085) (lf 15435874311) (lf 1155085) (lf 1155085)) (lf 3837138962656239321096) (lf 7315628109) (lf 57731139051561)) (node (node (lf 29139004497941) (lf 11543273516) (lf 29139004497941) (lf 29139004497941)) (lf 11215841098488869093392) (lf 4353854988144777773126) (lf 60480119504944)) (node (node (lf 120407194837147) (lf 13423370312) (lf 120407194837147) (lf 120407194837147)) (lf 1126004372998078618) (lf 53332555767885) (lf 68726725247036)) (node (lf 106113677893785) (lf 55530236715013) (lf 9445746397716005126304) (lf 3178801)))) (node (node (node (node (lf 1597573) (lf 3342667) (lf 1597573) (lf 1597573)) (lf 1351717) (lf 98531217785703672605851654) (lf 59930162274341)) (node (node (lf 1433745) (lf 123155503644696) (lf 1433745) (lf 1433745)) (lf 33538393350181) (lf 1712209) (lf 7315742821)) (node (node (lf 99516339626117) (lf 116560312827956) (lf 99516339626117) (lf 99516339626117)) (lf 3557072917) (lf 5973401625) (lf 1859763)) (node (node (lf 88521223397517) (lf 138551887888456) (lf 88521223397517) (lf 88521223397517)) (lf 69823216672799) (lf 139103322218701) (lf 9445881521099734106334))) (node (node (node (lf 11074117765) (lf 10469212167) (lf 11074117765) (lf 11074117765)) (lf 55528894275589) (lf 119311039013061) (lf 4353900032388126785574)) (node (node (lf 9731940489) (lf 116558702215196) (lf 9731940489) (lf 9731940489)) (lf 1062946280693907596) (lf 5704933395) (lf 130307900350637)) (node (node (lf 100615985504407) (lf 123157516910646) (lf 100615985504407) (lf 100615985504407)) (lf 1107989974220161190) (lf 123709622493385) (lf 17114783927)) (node (node (lf 4228112407) (lf 125358553464916) (lf 4228112407) (lf 4228112407)) (lf 140200551833775) (lf 69825498701911) (lf 3195139))) (node (node (node (lf 40133852209157) (lf 1597575) (lf 40133852209157) (lf 40133852209157)) (lf 88858040197222780681601030) (lf 1794253) (lf 57731273498697)) (node (node (lf 14161191059) (lf 1695784) (lf 14161191059) (lf 14161191059)) (lf 12819226795) (lf 396363501956268052) (lf 69826438324327)) (node (node (lf 972865490711134356) (lf 1572931) (lf 972865490711134356) (lf 972865490711134356)) (lf 2287666513556575436826) (lf 16846151899) (lf 16980598971)) (node (node (lf 53328528793625) (lf 138553901154406) (lf 53328528793625) (lf 53328528793625)) (lf 581699) (lf 1843297) (lf 3227927))) (node (node (node (lf 86321394720901) (lf 17046683655) (lf 86321394720901) (lf 86321394720901)) (lf 58827831861283) (lf 15906513101) (lf 7047028777)) (node (node (lf 29139004465157) (lf 13892943916) (lf 29139004465157) (lf 29139004465157)) (lf 1466419) (lf 122610110882003) (lf 974899)) (node (node (lf 102815008776339) (lf 14228676692) (lf 102815008776339) (lf 102815008776339)) (lf 33539064504349) (lf 53332555702301) (lf 1153060609606910172)) (node (lf 123708011454621) (lf 97926681079912863791333380) (lf 6913040483) (lf 3277117)))) (node (node (node (node (lf 1597587) (lf 3277151) (lf 1597587) (lf 1597587)) (lf 29140078338083) (lf 8486430125394151096454) (lf 486445941139210276)) (node (node (lf 1433759) (lf 139648178307096) (lf 1433759) (lf 1433759)) (lf 3984766962290204688420) (lf 6510223433) (lf 59930565189677)) (node (node (lf 6641530511650192507012) (lf 126455917625396) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12148162724) (lf 5973385289) (lf 1040503)) (node (node (lf 121506840682645) (lf 14362001487) (lf 121506840682645) (lf 121506840682645)) (lf 106115691405471) (lf 121510330736797) (lf 9445881518900173848766))) (node (node (node (lf 13221798021) (lf 11543085063) (lf 13221798021) (lf 13221798021)) (lf 125906229436579) (lf 7969930299079227113608) (lf 128108608413863)) (node (node (lf 10805715081) (lf 126454307012636) (lf 10805715081) (lf 10805715081)) (lf 4228259887) (lf 14295916691) (lf 130307497500845)) (node (node (lf 118209782145171) (lf 139650191573046) (lf 118209782145171) (lf 118209782145171)) (lf 9076653868811560468630) (lf 1008925627905638600) (lf 2056315)) (node (node (lf 10805829783) (lf 123159664394326) (lf 10805829783) (lf 10805829783)) (lf 9371806279240076607646) (lf 69825364418591) (lf 3293443))) (node (node (node (lf 79791760533807327459983364) (lf 1695879) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 127005875298467) (lf 1794243) (lf 7047274537)) (node (node (lf 7748434236364146507923) (lf 15301640232) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16040583343) (lf 121510599237781) (lf 1144045712696983758)) (node (node (lf 1269787) (lf 1695936) (lf 1269787) (lf 1269787)) (lf 4501275802401721630746) (lf 9224371956933029675162) (lf 16846250171)) (node (lf 10625473221738958618640) (lf 1630403) (lf 436899747296051232) (lf 3178785))) (node (node (node (lf 95118293049477) (lf 94568200896536) (lf 95118293049477) (lf 95118293049477)) (lf 102816082665643) (lf 15906611405) (lf 1925227)) (node (node (lf 86321931657363) (lf 125355869110316) (lf 86321931657363) (lf 86321931657363)) (lf 3959840787) (lf 9076798002144061571222) (lf 811091)) (node (node (lf 981886983818403986) (lf 15301640259) (lf 981886983818403986) (lf 981886983818403986)) (lf 68723570860061) (lf 68725718556701) (lf 140754468831452)) (node (lf 123708011454609) (lf 125908377215173) (lf 6913024035) (lf 3178821)))) (node (node (node (node (lf 4630585349) (lf 3211631) (lf 4630585349) (lf 4630585349)) (lf 24741763391493) (lf 3837319128084159971396) (lf 130307497435301)) (node (node (lf 1187857) (lf 100066027552796) (lf 1187857) (lf 1187857)) (lf 97318390292621) (lf 101553310987325458780586000) (lf 8389501005)) (node (node (lf 1237015) (lf 12886392886) (lf 1237015) (lf 1237015)) (lf 12148048020) (lf 6510288921) (lf 8523800679)) (node (node (lf 990879889489084556) (lf 15302516836) (lf 990879889489084556) (lf 990879889489084556)) (lf 140200686117047) (lf 8265136760400524181660) (lf 141304358772929))) (node (node (node (lf 188423) (lf 12214255623) (lf 188423) (lf 188423)) (lf 125906229436549) (lf 8560262142083443753096) (lf 9076870068535266394278)) (node (node (lf 14027202705) (lf 12080021544) (lf 14027202705) (lf 14027202705)) (lf 4228243495) (lf 8043744303020015894674) (lf 1067481769849749676)) (node (node (lf 7896026205551422750854) (lf 12482895930) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 450585) (lf 1794139) (lf 8389615675)) (node (node (lf 12819095707) (lf 139652339056726) (lf 12819095707) (lf 12819095707)) (lf 106115624206496) (lf 140202833862871) (lf 3211529))) (node (node (node (lf 110511187370117) (lf 14362402902) (lf 110511187370117) (lf 110511187370117)) (lf 1035927981531652230) (lf 1679437) (lf 7047258185)) (node (node (lf 29139004465171) (lf 98967589650476) (lf 29139004465171) (lf 29139004465171)) (lf 3288719401) (lf 972894631594852500) (lf 7449747505)) (node (node (lf 32437673615379) (lf 15302393956) (lf 32437673615379) (lf 32437673615379)) (lf 102816351084699) (lf 53332555816989) (lf 68727664902236)) (node (lf 106113677910169) (lf 46734412161093) (lf 141302345474209) (lf 3211559))) (node (node (node (lf 385041) (lf 12886147096) (lf 385041) (lf 385041)) (lf 129205167022243) (lf 663631) (lf 4501501009324950700074)) (node (node (lf 117108525670547) (lf 100067638165556) (lf 117108525670547) (lf 117108525670547)) (lf 12148170899) (lf 1777753) (lf 2056439)) (node (node (lf 15944730714125) (lf 16912449603) (lf 15944730714125) (lf 15944730714125)) (lf 68723570745373) (lf 139103322218715) (lf 572024230805094494)) (node (lf 6644129827) (lf 117111747289221) (lf 15772459235) (lf 3211591))))) (node (node (node (node (node (lf 1106053) (lf 3244363) (lf 1106053) (lf 1106053)) (lf 15235063971) (lf 1630279) (lf 1876069)) (node (node (lf 9961593105864873607174) (lf 13892780056) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1417261) (lf 1695943) (lf 16040943787)) (node (node (lf 99516071190661) (lf 109963242962996) (lf 99516071190661) (lf 99516071190661)) (lf 12550824083) (lf 53332287348809) (lf 2056403)) (node (node (lf 3394471143134332141588) (lf 116561655005256) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 69823216705583) (lf 123709890928845) (lf 141304358985951))) (node (node (node (lf 10000343173) (lf 3219847) (lf 10000343173) (lf 10000343173)) (lf 29140078338053) (lf 128106595147973) (lf 1892455)) (node (node (lf 3288604689) (lf 109961632350236) (lf 3288604689) (lf 3288604689)) (lf 130303739076749) (lf 1728595) (lf 59930162339885)) (node (node (lf 84023517546408279781031942) (lf 13893025846) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 100617327796375) (lf 123709622509769) (lf 7986667575)) (node (node (lf 4228128799) (lf 17047347326) (lf 4228128799) (lf 4228128799)) (lf 140200551866551) (lf 1826911) (lf 141304157438144))) (node (node (node (lf 1368199) (lf 1572999) (lf 1368199) (lf 1368199)) (lf 56628003282983) (lf 12175328519692063703106) (lf 1908841)) (node (node (lf 10134659219) (lf 1597480) (lf 10134659219) (lf 10134659219)) (lf 12819243183) (lf 51132995510293) (lf 8523735143)) (node (node (lf 84122774184073) (lf 126456320278586) (lf 84122774184073) (lf 84122774184073)) (lf 1531963) (lf 16846135515) (lf 17114833147)) (node (node (lf 8191210140627843104918) (lf 126459138850916) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 140750441808032) (lf 8265145767599913156766) (lf 3260687))) (node (node (node (lf 24740957888517) (lf 15436144742) (lf 24740957888517) (lf 24740957888517)) (lf 1400875) (lf 3984911095072614285324) (lf 860233)) (node (node (lf 46731190542357) (lf 13087637548) (lf 46731190542357) (lf 46731190542357)) (lf 106114751783085) (lf 4353854988144777773078) (lf 59380607877168)) (node (node (lf 102814874558611) (lf 1597519) (lf 102814874558611) (lf 102814874558611)) (lf 1126004372998013082) (lf 68725987057749) (lf 141304224768237)) (node (lf 123705863938201) (lf 55531042086981) (lf 9445746397715736690848) (lf 3211569)))) (node (node (node (node (lf 1204359) (lf 3211601) (lf 1204359) (lf 1204359)) (lf 24741763391523) (lf 98531217821735768159698950) (lf 486445941139456068)) (node (node (lf 1695889) (lf 125354526933016) (lf 1695889) (lf 1695889)) (lf 59927477755949) (lf 53331750395977) (lf 8389501035)) (node (node (lf 117108525670533) (lf 117659824472116) (lf 117108525670533) (lf 117108525670533)) (lf 33538661720085) (lf 53332287332425) (lf 1728691)) (node (node (lf 121506840682651) (lf 139651399532616) (lf 121506840682651) (lf 121506840682651)) (lf 11732412989545260630046) (lf 123709890863261) (lf 9445881521099734106302))) (node (node (node (lf 13221601413) (lf 10470088732) (lf 13221601413) (lf 13221601413)) (lf 88253503491431971867082756) (lf 114912455598217) (lf 4353927054535982366758)) (node (node (lf 10805715085) (lf 117658213859356) (lf 10805715085) (lf 10805715085)) (lf 1062944631225090188) (lf 5839151123) (lf 139104127639725)) (node (node (lf 118208171548823) (lf 125356540198966) (lf 118208171548823) (lf 118208171548823)) (lf 1107989974220161174) (lf 123709622493337) (lf 16577781975)) (node (node (lf 6375596055) (lf 126458065109076) (lf 6375596055) (lf 6375596055)) (lf 140200551833759) (lf 53332690001951) (lf 3227907))) (node (node (node (lf 40134925950981) (lf 13422362631) (lf 40134925950981) (lf 40134925950981)) (lf 88859811120685952352403462) (lf 1925325) (lf 57731273498665)) (node (node (lf 10403111059) (lf 14227767336) (lf 10403111059) (lf 10403111059)) (lf 16040452267) (lf 414377900465750036) (lf 110621361574202983892762670)) (node (node (lf 972861642219094152) (lf 1597632) (lf 972861642219094152) (lf 972861642219094152)) (lf 4501284810151336230954) (lf 14967070875) (lf 17114816747)) (node (node (lf 53328528777241) (lf 139653412798566) (lf 53328528777241) (lf 53328528777241)) (lf 680003) (lf 436900847076180048) (lf 3277079))) (node (node (node (lf 95117487743109) (lf 17046757502) (lf 95117487743109) (lf 95117487743109)) (lf 10994736874783114616866) (lf 14832738501) (lf 128108608659657)) (node (node (lf 46731190509573) (lf 116559775957036) (lf 46731190509573) (lf 46731190509573)) (lf 3959857203) (lf 118211661586583) (lf 1007715)) (node (node (lf 837756402579759250) (lf 14362001475) (lf 837756402579759250) (lf 837756402579759250)) (lf 68723570860085) (lf 68725987057693) (lf 140754468946156)) (node (lf 106113677861009) (lf 117111747322053) (lf 7181475939) (lf 3326269)))) (node (node (node (node (lf 1597603) (lf 3318163) (lf 1597603) (lf 1597603)) (lf 55528357404707) (lf 8486466157489704943750) (lf 130307497681093)) (node (node (lf 1695903) (lf 10469310492) (lf 1695903) (lf 1695903)) (lf 3984712917445207425036) (lf 53331750363153) (lf 8389501029)) (node (node (lf 7822122132367603810436) (lf 138550545711156) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12148162708) (lf 48933972287513) (lf 974951)) (node (node (lf 121506572181645) (lf 14362992726) (lf 121506572181645) (lf 121506572181645)) (lf 140200686117051) (lf 139103053717661) (lf 9408965512754617893054))) (node (node (node (lf 7231862348606289805445) (lf 11543830572) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 99517413499013) (lf 8560226109437932765320) (lf 131407143526567)) (node (node (lf 11879456905) (lf 138548935098396) (lf 11879456905) (lf 11879456905)) (lf 7449485359) (lf 14698602707) (lf 139104127393965)) (node (node (lf 118209782210711) (lf 12886425658) (lf 118209782210711) (lf 118209782210711)) (lf 3691421737) (lf 1008925627905638552) (lf 8523849851)) (node (node (lf 12819112095) (lf 125358687682646) (lf 12819112095) (lf 12819112095)) (lf 106115691323553) (lf 105784551419033653416149022) (lf 3326211))) (node (node (node (lf 79791760605864921497911300) (lf 14227767303) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 127005875364007) (lf 1925315) (lf 7047274569)) (node (node (lf 1220629) (lf 15435874344) (lf 1220629) (lf 1220629)) (lf 8781505959783715651750) (lf 121510330671253) (lf 1076488969238724782)) (node (node (lf 32437673631771) (lf 14228652116) (lf 32437673631771) (lf 32437673631771)) (lf 4501284809600976371738) (lf 1810525) (lf 16846119099)) (node (lf 10625756950164884619280) (lf 1728707) (lf 141302345490653) (lf 3277089))) (node (node (node (lf 112711552966797) (lf 98966247473176) (lf 112711552966797) (lf 112711552966797)) (lf 102815948431523) (lf 14832738445) (lf 7315742763)) (node (node (lf 99516071190675) (lf 126455380754476) (lf 99516071190675) (lf 99516071190675)) (lf 12282405043) (lf 9076770979996205891734) (lf 811059)) (node (node (lf 981886983952621714) (lf 15302418532) (lf 981886983952621714) (lf 981886983952621714)) (lf 33538661785629) (lf 68725718491165) (lf 2089087)) (node (lf 8264866511433774596240) (lf 117111478853765) (lf 7181459491) (lf 3195205)))) (node (node (node (node (lf 2483200005) (lf 3285391) (lf 2483200005) (lf 2483200005)) (lf 55528357437477) (lf 3837319124235667931144) (lf 1062977070778040516)) (node (node (lf 5435957261) (lf 102265050841116) (lf 5435957261) (lf 5435957261)) (lf 95119232770189) (lf 123709085556937) (lf 8389500973)) (node (node (lf 47830433718291) (lf 12214362166) (lf 47830433718291) (lf 47830433718291)) (lf 1499191) (lf 5973286937) (lf 8523800663)) (node (node (lf 990878240020267148) (lf 15435874383) (lf 990878240020267148) (lf 990878240020267148)) (lf 140200686117039) (lf 9298167940976811344028) (lf 141304224555201))) (node (node (node (lf 319495) (lf 12214919222) (lf 319495) (lf 319495)) (lf 810742502000967812) (lf 647245) (lf 8781695141208057757862)) (node (node (lf 7674638256168252833928) (lf 12214255656) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7449468967) (lf 1744981) (lf 1135037413527748780)) (node (node (lf 1253401) (lf 13893058618) (lf 1253401) (lf 1253401)) (lf 3557105689) (lf 6376104027) (lf 8523833451)) (node (node (lf 14966579355) (lf 125359358771296) (lf 14966579355) (lf 14966579355)) (lf 140750441922736) (lf 123710025162911) (lf 3178765))) (node (node (node (lf 110511187435657) (lf 15033491552) (lf 110511187435657) (lf 110511187435657)) (lf 26940786663461) (lf 5436448837) (lf 7047258153)) (node (node (lf 46731190509587) (lf 100067101294636) (lf 46731190509587) (lf 46731190509587)) (lf 3288703017) (lf 990909030104334484) (lf 60480388137040)) (node (node (lf 10404224882845128286226) (lf 15436611686) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 138001260044443) (lf 68725718605909) (lf 68727664902204)) (node (lf 123705863954585) (lf 55530505183301) (lf 9445746397716005191888) (lf 3326247))) (node (node (node (lf 647185) (lf 10201096216) (lf 647185) (lf 647185)) (lf 1053937981860438178) (lf 647239) (lf 16040960235)) (node (node (lf 117110136283283) (lf 102266661453876) (lf 117110136283283) (lf 117110136283283)) (lf 12550856883) (lf 53332287348821) (lf 2023651)) (node (node (lf 18143888187405) (lf 16913031292) (lf 18143888187405) (lf 18143888187405)) (lf 11658617006051033448476) (lf 123709890977949) (lf 572024230805094462)) (node (lf 3615787041520735256611) (lf 125907840311429) (lf 15369789603) (lf 3227975))))))
set_option maxRecDepth 524288 in
private def p2483558 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5423cac55716b91e4e3ca86fd0f25278e22789e296cb1d8437884c896c712a42744b61889611542cd4b5f967223025aec37916b12d6e22c859a8b4b1254373459f8b4a11342cf4b598d3e1d925abc7370ec12d56421809a96a71a7c3b14b518d0e09fa5a7c7370f012d3603881e303411ea641287a900091fe641187f8861f1d943ae830f15d12d2e27b84f9096e17225a4c73d168f15bc3b0480d901a111a5a2c2f906352d0e345877296831c0426c4b3f8962148c26d4b3d8b02155259dc4970841293e198832f05a2293a59cc36f14d12cde18c8b358e1e1372599c56709952cc637884ca965f0f845864b2d87b61a2c3124b2b872a058c1b04a8985d20b9c04d47e585ca1f940434a11839e17524f6ca3f0ece1d1c4d38749130627ac4d989ed151221bc383870507f6189426f8b2b01fe28423e1c7c3010d28fe3a38b1d0e8e28fc595caf712312ca62f68628947f1d1c4d38749130627ac4d989ed15121c1c0858a3e964f042c18b4a3f947e137a592c111062d28fe2388a3e93d71d1c4f5896295f706fc0bb4af98262053a572c2c3050127ae3a389eb11b528f63258b068f631c2437e8013018e1ec419882d1065d27ae57c8709062a0c5c01880d70e8e28f44c78983134e2a2443787490dfa0d1444a810301ee22e400c820115ca26f428184a913d62bea591c569099527ae3cf89ea964311b42358774963f12a42654b118662031c18b4a3d95f21d1c43789831622272c51e8b1d912a2c6e1a288da963308e418d4b1788e6189251ec70914792c463308b10962712542ea4b118a2a0f84588820d160a035c58949e98e1227a258ac71b1269201e403844696272be4384831696232be4587c70906292c362f6860e961704c427b4b0987c2197430a4aef819e2bba583c5ed0d361842582c6130dea1332287c50f07c21342581c3db09a12be63a38af912312c060f281a095ff1c5c4e74afd82620cba57dc4cb0ad2271257cc74715ef0d0446d4af587060b641de4a8b88f206824f5c9eb03e614cc545480987f618923d9c4470f662022579c07705612bc6165820905092bbe0dd817695db0fe43114aeb8ec62ba637786109403077c5004ae7804e283a572c33b06820d1449a8919112a0bdc571c13106612b862fd872f082219bc3204adf8e3e1cdc5484add8c221bbc3af4adb86c60d843ab81bb02e1200e249849b088e01ac40188250f7d2b2e2c08aca95b30bfc1c8836495af03242a4817095ab0be418a47f18f8e207c3f84ad38d2e1d7a568c0bb01352b3e11d823300312b361fd84d8959712cc26f4ac98bf60fd43378622958f04b404d4ac589661362561c10909b92b061ce878e957f02ec164809a8f571eac4018446957b1b1c2d68782957717b43084ab989361b9a55bc7370ebd2ad6177836f06212ace33f86d905aa0b3c1b14ab18952139a3c2c41f014a10723c1c7850dd21e0a557c743069d1bb637686f30f012ab6550809b02c60e941b24aab945a2342550c27515412aa61fa861e954f1b1c36f4aa58e0a1dca50dc79b14352a8e20884fa900b20142234aa187460d8a54fc72d065d2a761d483ab01352a6e2de872b0f21283e1808a0e953309dc1b44a97820a165c25884da8f731ee44064a9585de2a4e1b6831094ab0e4c52a4a918b5a1e0253ec36506d206dc53e4a8f8e66243a546c0fb062d079e0f281e712b52a2e24f85e895131d243a5845a950f0e7c1d0809a950b159c2ea4a8387220cba540c277055529fe1838305003129f6166809a94f717ec30f4a79867222fa53bc231063529d6118831494e71cb41d7832e94e311c4237876c94df104439784f694db1cdc352875e94d712d426e4a698e7a1d82533c6390f2d29961978a638dfa0d92530c3f50c45297e19c891c94bb1e6c3a38a5b873a1cb43c74a5985ee0c5252bc3c7077a0e743d04a55872a026a526ca4d0732294e381833294a30b1c527c1b7013529361cc832a949715bc1be86a50ec9292634d86e6948f0e5c1b24a4586fa0dc44a44a4385f60c52520c4b309b528fe3b787750e9227b2517c70b0bfe28bc26e4a3d862a0c5c07b8a1094771cac27a47d1904e1f4251cc2fd01ee0c5a51bc69b146b196c30a4a279202289c4ab4a338d661dba518c5690a2213424b6c96d003128be07c8018945b12a428184cc945724e4421801894531e644ad4a27821614c40a74a25837e05c2511c6c90d86288604384470f86209c4024a1f865a0cc40e0813a943b165c3b84a1b8e8e1dba50cc4b109ed285e17e80ff062d28563a6871094271b1c3704a11846a08f400c4a0f86060062506c5970ee5282e345876e9413163c2bf845a940f12c42784a0581f212d426d4a038aea1d82500c1f1013527fe04380570f8220943dd49fd82220c6a4fdc5570eb927e603882b093ef20043e4c0870f721f224fac56f0ba127ce1ed84cc93e30ac41568203050927be25d87108f63006412d80c70661062600480130481061e0c4818700ce05640ab8005010e1eb441387c28f5f00143d887ae93db16042c9845a93d715f42c6845a93d3035c18d49e787ce279600284470f5e208c40349e388b2168a4f0c73d0ebd1f963e088250fc9277e1ac82ac93bb080c13f845788ae0062125c24b0d9218aa4edc4930ada17524ecc5090a3a222a4ebc9a90a1226aa4eac3f509b1274e32d8651138d) (q (ReplayFast.packedGroup 6 0x5c22d400d801a116a00ac01508b500664b98018929f25fc00c488191020062490c921003124164a7801891cf241400c48c792e20062452c97b003121264528018904f25dc00c482593060062411c8c70031205e47380189017259400c480592d200623ffc96700311fce424801888ab115400c43d587aa00621e4c3c900310f5e1eb80188897112c00c43d387a600621ecc3d900311ede3f987b68fdf1fcc3f747e98fe61fa23f1c7f30fc51f7e3f987de8fa71fcc3e94447902e111a002c81700091f6641187d88f9b208c3e647fb90461ffa3fbc82710091eb641387ac8fb7209c3fb4087904a021a3e2c8250fb51f0641287fa888f202c22340878f82021a3dac7c5010d00163da80048f6f1edc00247898f1219fc36c418786e2061a2a3c4550a8d1ec600a87b0900711f44014aad85fe2ab25a8c503163d2ace2458ab2945f0f6451749ff807627fa2eec5050bb9299617f8a6484971c941254b3d89662cf2573c64b15752a8617f8aa094ef0bec53b424f807e093a126c03f0499049601e812487db0f2c1f646cf89061b3a2dbc4810b6d0fae1e583ea80af00ec02b405580760152207c041081d1036020840c88170104205449d88fa1272093c03d024d27c61d389f0957f122c55f4a7f85f629d2201c3d30805018e021806280c3010c03044a5890a129209dc045027504f6022813c8273011409c425d808e097212dc04704b51b5e24586d684b3011c12c49d794fe275a2e4c4890b9112f61eb84bc880b0f4c20246d589161b5236cc48b0db1172e24485ca8b8f12242e3441787aa105a209c3d5082510561ea841495af0b3c5a84acf83262b5a133cbb104ce2b3c1a18baf15ce21c45be887a95cf140c288851509fa0d045ea88cd118e234446988c902622ecc5734bd5867222745be891a97a71b1c2f6862a975f2ebc5a6857501e22f465988760969b0d0444b4ae78a521ccc0988151029a2b9c1974acf84ce2ec419c83bd07220e5c44e893506f615d45ab47c78e5e104431d45dd8952048427342858f8e021a133cbb102da12fc185826706862e241de88870bba0a124f8c72d0ea61e5a3f8c4ad0df50e3e3f8838e850b0e641cd8b7100e206740d080c9023205dc005803108b20a123d6c7ad00090a1614282a88bbb177452a4267976205b41a088cd077a0e0c1a0875917a22dbc5b8839d07320e6c0388b4d033a03d40aa8177089a116422a89f10d722b3c154826711b6230439b82ef06ad2f461de839116dd2f3e1f0841e979b1b1c3bf4bcb8dbe1b9c36282e314412f262b3875c978f1cf41b7875e978b17343d04bc38e7a2f02528c0bb14a12f062b38760977b17fc10546f78dee18425c2c135065d177603885dd03420674018816702312df62ba8b3894cf299c19a4819970a2cca2fcc0050bf21edc3f98818927309dc1b147b98eaa0d8a3cac279041517760ce83590551175e13784470f721f8a0b6c79502da168e1a088ba86671ce4347875c82db2dbc1998bb102da2ee22cfc5030a32222a0bac733026e0cba0b6c5dd05d20b9c3ac84bf0b46167c2ab830b16fa2eec5de809b025a05b449c85db0bae05340e38549019205d249cc30b097e1d642cf85dd05ce2df42ab82e9177a168c5dd809b02da04b449c872d0b8229cc5dfc7090f2105b60968bbb05fe0f04532832f0656176c0b6873104b60534005811a971b11d423b82ac8bbb2e343ac84bf0b3e0ef42ee83be9777003c02280070086046c0a54b8d87220e7449cc759097e168c4f189390b3d210e1a1887c86672dbc1998bb1171a210a5dcc343068221ca421c84306822332504c13109e5210e2ab81ed17720b9c1748bbd1086026c1a183c11776176c2eb8bbe908721345048842977f04b40e3819302992ef61c8839b16722d5649f8b54977307b45dc83bc977721ec4408a0996c228225dcc55706822ce41c888c0971b155c59c4b6185fe1d5413d836286cf1cdc3ae433396de12fc3ac8b61171a2ec41b382e705d20d0c1a0883310e6026c5b88b7d0666283e3d083c086671cb40968333065e1c243878301141e096c03a8101029605340cc805d037e14d43cb863909f52ede34b875c976b21cc111888e86cf2ec45b784bf0eb20d0c1b3882b16fa295a1b3c34106862ec43ac84bf16de0d9c1de8b7d10e50d9e3ac84bf171a0e745b881e906cd2ece0a8805f16e12ec61a088c2975f0dec1b7889e975b05c41b24bab8e1a18925d4c5b50b6628825d3c4c309912e962d385ce974715240cc4ba18bfe18925cfc08703aa1f0441287d4973b023404583b497371b443c744f9891212142f344f389e61c0427c4b998dea132a49cc557167224e44a58b9786f62d5a5cac72f082213e22d1c44908a2168a40fc66f0c3d1fc63f880868f8f207c3e343678f420f1a1b0c3670e120d825c9c68b0eb92c5638a8b149723144428c888c971f08341584a7f8a22140c4da45478a92151c0cc807514fd151e2a3854906c92e3622484510b352e2e38c871b12552e2619c834310f124e649c8a09113d2e1e254850309912e16378875c89871bd42618612970700ac3114b81823a2ac25bfc12902952df60f281f30b3d2dee1c18b798d821dfa5bbc1c101352dd62a2854309e12bfe38a8afe96e71c3c27a4b7187360e6404d4b6f86722db61a088be96d70eb41d7809a96d3128c2f34b678262) (ReplayFast.packedGroup 6 0x232c3b887750e921d2c3458c3d08ba2c8435b88bb13fe1e043bf85a70d8a179446985ab1802312c1708c0a93ff0e0c1e04003919e21cc28c88d91062232c1a1833d117a230c45f879b0f3e0bdc46d88d318821c546248c4b186a000c0e981cf0f86323444b4003917e31b417b83150062233446788330006027424d8b710baa174c2b485ad112e234407d87331046049e100832c8007233c61a88bf18da00c41068873118a20c446587b50f861f346228c8d11aa225c08b8239164615a406088bb095217540938187092a050c00189fe95471cbc5514c8d918a232c17b8c6d062a03ec086820d1046311411a88d499171b0c31441d583aa32261a28892990f1c5c3144c45986e311434c87f6990b1cb4641c2f7073a0cb2640c9a3002e003400a88a483ab075463e4c7f8b4e1e0263ec345111130b651f877087c7264c1f141d583aa0d14443882b0eea0d0419d887d10ee21e41e383c105ee30a4636839b16e21dc418a80b10e961e1401886b10482004c61647858e961d24443800d0f0931ee3a4874b17ed31e638c8ab0981b1b9c6068780918f231c4714c778b76179263ac8dd0d6e1abc5fe4c7393d61dc20eac1d518e30d1443d4bf1871a0e2c3e14aa5842618423eac20d14b107561a28c710e2a1d0c43e879f172222341a0833b10ee21e417b8c6d062a035c0188c3503aa05e42b481170996004c06680c70952222c399832f06620e0c1cc878104b6169c5524785910e1d243a58bf08dbb07442ea41d590fa1e7c4468715172219a46258c490e862214414887f10e2314c3c0877f18363074362878518160b8c36e808718021f542b281d50ba91e1644588910e5e169c3cf868b0ee61c1c3a5878518de066c5778aa589f613d4208853a8f0b1a2c3b9874b0e9222443cf888d110e2214414887f0c06005c22e880718021fec2078a7f10ea1a6c4478235154a207c1ed87851105302e3738c0b09361f0a629c383070a21e417b8c6d062a31bc1068231046a080443a888f065a1a6c5738731112115e662984cb102615e2638c8950f3621f2637c0fb021a2202636c2f7062d28a6514879b0f3e2712514ca2912c531ae23e84830dc931a63fc83ec98cf0f5c1ec871098cb20343d587b70fea318e179896907d931864d2879b12a5317e24985650b9d204e2658463099915e63d988130af1060e0c184ca8a8312ac0ad856118a615022dbcc530b6d31761c18bcc98b70f3c1e584cc98b324643cd890098af1acc3b94c55923a1e7c4964c53895614fc2654c51895615642d5854098631d0c0d78c30989f069c0d48780989b120c240877c98971d0c2d88c3098171b9c3708493181531263a18387188f1b2c3bf4c45986e18541f387f6954b2a943124c3d919a30f2621c2370639310606b8316987f1a644034c3d801a005c00a882298770e0c1de4c398d8e1c743be4c378d1a17bc3084c35895615642654c338d8a1a343704c3187121e0240fc3f1103d284e32a8a12985f1d243558772985b05dc0ce811687c700341f14c2b82b20d52614c3c707820e6c5444b0791be24bc583893097ef25545fb4921801a2482613c4070d8218ea612c6b10d562ff64858bfc9847087c3084c21924e005c006801510c52c8e28980e71645307e168825a983b1d0c6044c1b8e862f3260cc2390629305e31d864105a61b6260ac2df0d361692609c2c90dad30463458c0f8d821b82606c5a7091a1792605c6c50fed302638f8a90979b1c745e64c0790e203ec4404c058f6a1fec20647258e4a092432785ed0c592fbe0068bee980712343734c018b5616c45104bf3801a2fca5ffc4ad09952ff600b8015001a21425fbc017002a003442c48c78ee21d2c3ba86b70d5e25545fb8017118d2fee34d8b08951b0bf45464bf9892628825e7c665179d2fde3b887750e921d2c35b800c97eb06840ce80fb02ed2fce00a8017102d1f8e34586e684df1f8c1374bf1802e00544404bef802e00545154921802e005441743e3802e2482027c0ef00ce0f8c027821d00492fb640a85b697d70b7c3734be988fe27dc2074be781160baa5f2c7290da218ea5f1c9bf0cc6234a5f0c1bb019e04f25efc70709b52f7636886010d112f6e1c883bd05ce2a240968bd697b3100401a86b905612f5e17f832b065e1bf4398836304ee096a5eac2770f72005a5d9c4a3017d2ebe3ab855496fb147428d8882967b17f43884b13860e0c1422a4a6392fe2e34156898388e6137a4bfc47508e2137a4bdc163074a0d824bbc2ff074e25ce3a9836292e31d4c523496585ce0ba44b2496d8e06298a4b4c5f10df5259e34b88d492cb295404d816306c1253e18283688dff1c1c26e46438e1e137a31fc63f0dfe190a490c015109924161e984de91cf09d413b88050135231e00a88588f63003c3d847278a362c4a2eec7270bb9006642f8018914b21ac4a7488190562202431c83f12412166423890490a320ec473484d90b225b2424c85d118d20de43388a4905f20bc424482790c6209a412c86f1049208e4198822902f20dc40b480b90a2202a3ffc74b1679116e42a845a8fe7214c3ff403980721fca1eac04907a90f2642583c88f130b543c44417890e105a209c487082510562438414900b2154402440f88fe103a206c47f0819102e23f840a881f0f34207440d879a1032205c3cd0815116e426845a802f))) (q (q (ReplayFast.packedGroup 6 0x1c845f887c30b621e026c0c69706cd35fe38e8bd29af735ec34f88de9aef0c0c6bb4d7d8d2e2f226bbcb711aee026a6bdc92d12661314494432585e20e141924d798bda19243154d7782660cba6bac1bb027535ce082853109c135c61808255066135be03181509adb053401381509ad718d420a46f78dee0c4265cc575197135a618083d49acf223419f88d281cb03c4072888894a71cdc5a3492185f20d92455c8ab12410cae529832a9acb102438f85ad0c521bbc3be4ad183662b42599c56716663554378875b1781358e3a6875719010b3616682d10415358600580130e961dc42c08585022d357e3598a1a962f11e458b4a43846a290a6aec37106a1356e00b8015001a116c1848c669ab303c45a84d5787ee2cda6aacb310eb9133626686f50c1d354e2ae85ab0ba1354624a85ce979717bc5e54d4f8d8e18aa50cc1310e66149450c4d4d81ae0c426a5c56f06f6352634b87649a831cdc5694d2f8e5235022b1c5631a5d351e1a088c0830b06040c285d49a8b15742d585ce958f1cc456347a98f521fd41f54d4386f62ada6a0c6d3073e1e3a10cc2190f5d34fe1f08a2c9a7b07a40ed809a9a7717ec57087d30f8d028e05180a50dcd2b063968ac1177f0e7439683c1077e2efc55f4cd58822335269cc1c9078934de17d82fd145534d6349821313c934ce06d80e90f5934c638084dc9a5f1cec3b04d2d8ec21d7c232855b100d34ae08e833095771a5c1118aba977f06d40dc8bbe9a3707a40ed8b711a3534a6690860e824b19540924d278d1e1ce43af4d258d961b145104d23892a194c5534d1f848618ba3e6cd1f11c1049636486e48187030c09244af895e1f340924b298c921c743638b2897a719245e94d218dde1d725dfcbbf065d347e119823b14553476180873104aa0cd268dca89077d346624a85d29a0313dc27881c3018e04e25a5cbcd0dde18a23dfc4f309ee2d2c38781c502e9021e680861e80d7021c3df806a9a231cfc6884d178952139261fc68d187d345625884d89a271b1c5e687830e7e3002688c7411441343e08183169a1b1bd43144d0b8c021c42684c10909ba00ac0a74d078b02136a682c7410ef9340e1fb8ac297f3126c5fc4d01806a100a67fc4950cd61b9267ec69b0dc133ee3a585810ee133e62b48b1e99ef1d2435e4cf581fe044c5154cf3846608ec22b4cef86322cdc17e82fb19dd33c638784da99df10041e94ced92361cf44994ceb85a20b4c3c74ce98ffa102a672c2cb19c924e6182893899cf0c1c0b3836499cb082413f4ce38062045a670c94915070bfc5414cdf88161fec40349f78c5618a412389f70815337626c8cdb89b633660198404958f2dc4196832f04ae2b1a655c6951955335e17b833099ab1ccc0988a1899a70c0418183d299a30fac3ed87bc999f16b42e74ccd8e3e16b43be4c278e3e1394613877c99971a9461147d385a60962332c3e10cca19de30786f5099105861a783510cee05843e9880c99931a7c3af4cc7847208f411a8cc0998b0c5c18e82fd05f608e4661c23d102d330644c8a8d102d32be45a810d195d32fe44e810d10c532f609a84b914dd32ee07d831a9973141458f4a238dce1b8424d8493144532de1c28c1c996b1b1c38e86e104be18aa606c3c1078e0e0c16c8c0c800319a40004cb389760bf43884cb182b63142657c8b501f620da656c57517a127e617489f8800300046384cab8bde308a4f3c9ff13cd06be1e083c705d22a1a000c00300020d1443e8cad110e20ac39e875f0d3e32aa0d2c1a5035e1742656c88710560dcc655c875185232a619d8878994f043407d884c92d30bcc4b447f185ea1fc2652c73d06ea280a64fc2390c49321e2f7860e98a71bd43164c47890611fc2f585fb190e267a5e5c8070be21eba3efc82d11462882000c00118e1182e3fb8bf1188e2882262c56706cd0fb6398860304aa18f2000c003068a2224000826f977221da000c00110f9098e4478c1910e9000639e833b10f200043af87610aea1a5c34f8c8f111d000619d8879110e20ac1b9837510ea21c4647888f193e035c63781f90d2e0cec43c837306ea323c4478871110a20a443f873d0eba159c2af8571111a1e7444a8c5304c61c54624880d04de0002131c33b10f214542cf84c511061ccc30786150bd617b4106826311220c74370841118de1b0412a86448003203400087b702bb0fa41128b0480031eac3fa880d0fbe312400082f5095a057426686fb1796288405580a509321b841f686c70c160d5e127826482bb0bd41c4815d06ad314e1ba88710e7a1a3c3ae8567111a1e7444a87150d8a314c3bf4ca386de2402650c3850efd327e64981a0993b12ac2644c9380e22dc46494c9b8a3e261a64cc6c50efd325e1de817515112a7e1ce8a9e992b014c2104c93863a0a8c1de4c918ae21a743ae4c8f85ee31b418a823d047208d440b80fb1131323623e84810b9d310617e886296070f3c1e584c8954b11f424186de93ff17c4552475b8d161d6c581862493e717ec33786208ecf035c4f941d5933625d44308a2080070754460887311b2000c1a1833d117a22fc17b831513fe31b401882f70cce196c32888c911aa235c61782350bf61cc441180cd0e221d2c3b3881f187927fe32d88d50ee21dd4617874b0d6230f2001c8d90006230c3b88a3f0e2a31243a188c51062) (ReplayFast.packedGroup 6 0x22fc34d865f0aae165c04f893295eb1b1c5e68af50dc12c1e28885670a2f34846aa861108c3035c1a5c20d063906561b9875e80d705e441f8927151a37fc106806b062e04340818cbf117e37ac43c82031486081c10088df125e0b7c34d8195069625cc230892d0a2e1d343aa87570d7637b46108b0706c206740398a54960f1d5c3aa8c211bda197c06b81910a322c141ed8c0308f5145e4b98935165620fc493836306d20e0c52a8acf02d602745ce89330e6e24d432f887901ae12fc5838b1512460f8428b8b04973b31543b84b078e26197c06b883d123e2f343bf89310d8a1b2c397892b0b3e2c141f387450f0125ce1cb897288c324bc32f88df0d3612fc49a8c1512462c1c1c1846106d205ac5ce8bcd12622c543978ba2962b1c4458a84bc973b1bbc6114b15926a2f3449884110c8a1b0458a877e88c3173425f8460960f173425f836308c31d34692434b9a7a062c189c39306c106560bc8a8d00d60c5c65f8a43125e22fc32f8dff021a37ac46f8201040e040c43c820d107e246c1898b9d03b607b40ca8139125a144c230834b126a24cc3a187711ac2305438386fd0b92248c5fa83bf157e2c1c55186451256101c639c4a90b5a1c7c2724bf587062f344988aa3174730244954b9d82f22a346ff820d00d60c5c45f810310f204346f588df197e290c497831312361a6c10383c707820b1c175808b017a02c45ce877708c224b45d1893319da0dcc5fa85570ec52fd663b8bf49747164463944618eee040c43c83131236035c289834b126627ac6c78b5112561cac38883b7894e132a1a5c3730d361cf41db43138626144c1a543b78ace1d8a1a5c65f01ae05e423083e916090c4e48d8c55126633b41b98ad280d705e45468dff05f20c4c6208237005a01ac49681ed034206642bf8177012a022c0de82eb077901ae0bc8a8d1bfe310411b88df117e0b7c11e892f0cbe1a6c016801b05f2246c189820d107e249c492883d08c20d2c03589351b42380c1db8e0117460682701c7090e061e3c1e081db157d0d2e0bc8a8d1bfe083417c8c41003608dc46f823d125e22fc23082df0cbe1a6c016891b06261c24381883f124e20f448f837312661dbc3b884750b0a1af433a867f1c061d0c38a834a88c30b7c32f869b123620f448f846106e624cc3cd8935162a1d0c61b834b9892312c3738ba90b5631441a5878088c30b7c32f869b1236249441e806b126a1e6c4998567013f3484665406b8e2a312462582990dce027c230806a9c0724d46d0878f1c030edc1d081770331200e40182969bff0c7418a82fb197d37f620086429bf709f44a74df98cc237de1f08515099937d60b5819c9be708d418d4c4185f631026f8c78105821df26f7c345117d37b62bf858f1841253e3aa894e9bd703ec11888629bd309d415447b98d0a1ee2036c1e900da06826f3c55706cd379617d831696ef010c1e383c1058e02dc5bb456b8ad61d926d6c22104221eba31fc7290c7e18ec382860314b634bc12c4d7b846208dc4524baf82d62eba6bbc70b0c3d343e3818d0e8c171c8430541eb811a07aa2bccc5b0af12f661fe8bd899bf0f3466f46bf8ace2d5a35dc6bb089e1afa632c3cb18c934966bd89328c17313430541eb809207aa511cc6b144515e62408578996b195465a4c158cd630525ecc02f17b12fe62418d24975311f45fc474589022ea22a0c7450a8130062408c009a1b1c8c6864cdf8902337a69dc00f1aed2aee32a8aba8f530f2c3d447df91521f7a5eac30517a9293e6cd8a4e96930dd45a4412585ba0492658c66f1a752cbe3a28cb08f6300243d843278e060c9a326c64d165d0c96390832496171ccc5854c518e82314240fc5fb103d31e62818c7897d301045f44ca78e6636b2637c111194d2fce0818c6e97bb1d3c5ee4be58c022f92476c8ed17e52fbe49f8bee9ad7011c6b54d638eaa358a69bc2f91a6d105e0248416882b012420a4de38342066c03a81671049278e4d3800d13c52ece0388bb2991712ac25687b719153786104825a99172004406840b1915377e2a185ca9bbb02d40314ddb84f60da26ecc0b900c1375e1fa84dc9bab1abc3b74dd3837a2b3a6e8c13d02a1278e4d38017002a20922efc9071aca243a150c469094907ae36b84150946179c2ef81eb13c501be0378009006a00a414d82a106ca02fc23d818f02e1373e1c98369040609fa6e6c6530812343668684e89b971acc1584dc987220bfc1964d758e6635d26e3c3451b7d337e2d685ab19bd3716180830310a1370e34d82db0dc1370608780fd10a130ee47f8c3b183536fe1a188bc9b7b1aac3b743278e1e0c9c27d4a1f9b36287a209c049082536ee5b88175013536e61c8832c9b6f35d41974db58b321dd26d9c32d0e1e13c26d8c343067a23f26d7c8d512260cdc4974d658ca61b1c6b24dad897204d427d4dab892e174a6d4c33103820cb26d3c0330805369639b877c9b4704745b14da1878e0efc1cf8d3c9b3f1a6c1148ae69b3b137426d846f0809366e0228047066132ee17e8cba98a7314c2744d999b32245c1b588f89b330dbc1b988dc9b2f1a7c55b4d75819e35d2324c6c70d2e19243704d958d8e33326c9c73717993646086885892431d344904d8f8aae1dc26c6c3bd05ae34f26c5c3851835362626d84d901fe0f4a6c3c391077d361634b8ae69b07)) (q (ReplayFast.packedGroup 6 0xcfc480400b8022002c54c8277054e2024214844f084e25dc4e986d50856049c16c84c504620abc34586e112c61b1c4af44c597ea09dc213897700220a9c214844f0daa10ac093800b153220244a78dea824f09dc1538427098a0e0c49c86fd060a049c15444c584ee109c4bb8429089e2fd436a8a9d08570e44262442797ea00440058a9904ee0a9c404842b12ca0ab4154868b041a08c42778427125d13be6d7833915ce2452262c277054e00444b282a904023632215c8c3060a29d4008800b153209dc1538809129e2fd2214c429067e230a214c2a704ee004421482310552259418282770022002c54c80170c0a10a4118820b054e0aa416c880917ea2574215847b86762472215c97704aa258c324895e885300440058a9917ea09dc1538809067e240408c894e884f3614498435b8cbe08941f48c0282330cfc52f801104ee04646f582770022002c54c82a710120cfc4ae8bf50cd600440058a9904ee0a9c182860304aa082c3988119054a0d6c16c89770026303c34b801718ee0fb43228427082210a423d84bd0aae1c4439a875c86b709dc0088119060a180c12a800b15320a9c40487310ce60fb432082c90826349438884ef06610466182827704aa1cc44bb801100162a641538809055a0464339835b07d9046613b83050c06095415382ad0e6225dc08c84110c8a0d6e5598d2505aa0cb208cc42b098a0c1413b860304aa082c118873112f619ac153801100162a6400984bd0e2225cc1d1835b0136067c0f18118898b09dc008800b15322e340c7898a885709dc15382ad0e6209543018bf50eb219ac008800b15322f545c684c5002e1d5433f8aad07da19146b0842b17653586008800b153209dc153880917aa2e3400b82ad0cfe19cc1f64bd58022002c13b83050c0609541058231054e0ab4398897b12ee19ac009819d034204644b983a306b6026c55983ed0c8a0cc40988147082610a405f49738e620954196433f8cd60a9c13b801100162a640098965055208c419f897307222f6c5ea8119171a06824b9c277054e00443358bf512ca0aa4118833f12e6233c13388bc92e70c1413b82a70022002c54c88090cd62fd44b282a904620cfc10682ad0d1625cc143834702f2359c48189091226243448c865f1ac22adc2af857106fe1fb461b87b29acf004419c82671251166e15f82b704c913165c6859a867f004413b8965054e0aa4118866b060a25cc5fa81ed03ca34f41c989390e6a0cfc6b38910867f0ab43458d8f055a1a2c19f8bc911110cfe19f890d098a24626c7cbc9119d303e32f86970eaa303c3444d258eaa1d4c36c4c7785921b6262ace0111852fd65fa801100162a6413b82a712c2230c65f82af046238025fac01100162a6413b82a712ca0ab41548231197e2f7648b8a6386822362335c2a7060a31dc6928c550cd629461a089168cd700440058a9904ee0a9c404866b18aa0c1463b8a5114c6180c6c7820b041a0ab43458669050e05e45ee891317ea24644b9890097eb1c5439b890912060e0c1a38367156e0dfc5a7877f0fda14fc3628c0308c61eca5eec2a706823152528c30504ee19ac3018d8f0416298c1538c770022002c54c880912ca0a945288db917ea06842ab85951bfe2f7400b4e01868224026ffc9631b0225725fac10517e936e6008827712ca34944b04d8f8cd60a9c1828c77002209dc6c74a638cd60a9c1828c77002209dc5318d8f84020954154896514be2402531c30504ee24e438383610022002c54c8bd518ee36e46ff8a630316363c4804dff92ca24026dcc3050022002c54c827717aa24e437e870706c237fc531818b1b1e36e26ffc6fd12ca36e61968a5e854f00440058a9900ee0a9c5ea4c55802209dc6f5830518ee22f413b866b055208044618b6f0e6236e2335c277002219ac6f5801100162a6462a8bd504ee0d8433589390e0e298c0c58d8f118537ae4b288c28cd709dc62a836112721c14008800b15322f541d98d250cd6062c6c7895f18aa24e4382801100162a645ea83b31a4a09dc1b0866b0316363c4ae8c5512721c14008800b15322f541d98d2504ee0d84335818b1b1e1d4c4b18c5512721c14008800b15322f541d98d2504ee0d84335818b1b1e258465ac5ed1b0a1a5c65a4d8f84ee0d840b1801115120ef2335c0770b2a1c1c4bf84df14c60abc1ed83ef12ca083433589611806257262ac2a71a4a00440058a9904ee20241828c771bd60aa41068c550722363c6ff89331b0a24ba6ffc3391226361448b4ded94f222f26f5c01100162a6413b82a7101234941828c7712ca31524a7c94f12bd363e48a8339126135863ae86ef0e6e18444e54c559186257c4a78960953b258c6c9895e929f240455d895c901308cc16682ae876708cc35a8808859b1ab462a42a784ee00440058a99060a01dc038801714aa2a74302894f0eaa06f455683b3059a0b5415386889a4b00440058a990e9a165c3b98cbf8d6e1abc00b4c77846227f262ac6b5002d262e4a780168cd7197c335898a98071a5c30a4bf5908624025d1c3ef0b2a13625cec76f08ea1dc259dc051167502be0cd819f015e01ea5adc44f16b52cae17c8316962b16042c98c20953305ac3ab8b1315311b6e06d8bfe813f1d042d5877d0db6173a035c17900d624a450b81111bfe0c5c6208237047a00d446f892f0c86) (ReplayFast.packedGroup 6 0x25bc2d684e49ab315a46ac4e0f9c3623c2701c03d008213aa6e7c0431b9d268e4d181bd0331347611a823d10b12bfe4ad89631a3a2284461884512a6315427e831f1c1e258439b856f16922d5c49b837d15fe25642d68adf13ea37c40e581d1071d2bfe4ad873105ee366c27e81310a4a14ac1978b6d12ae25441d2866d1c060c74662820d15fe2572707c95b12c6315470789591c4205246364e2185ee1cc41978b6d070636ac60e89369c1f1cc4098852b19ae2db412b8e0f1c3f03dc08388589c3b08dc00c4e1b8b5a31e2707c2f7065e36ac6d783b09c0703dc08383d508aa0f5c5d34daf95ee0c626d5c2f71b361d346368d7181ee041c6334d1d8856315258fc56901e22c7a675c1d11b55324e3608cfe980b11fc6024bc1807a01045b1885a974f172427d4b6d8e6235c257fc3e1174e143a57bc08b036e052c54dc02900c529c63a6876e94cf0c5411b8231147731b407b884c87471cc412b83a30669287e3a48d0a9403180c70147998026287a0f5c71306861c5c38d8a3b1b1a2bfc448893102622bdc4e085bd0a5213cc20a879903d61e7453347998b7a04c429484f50e0e13cc02487991b5e2a6c16a8a0114e12bde38b8a3b0e3624c41a188911b1a04c4533871315fe0e74197870f06060c0470c89af0e1238144a3832b0dd2096c675879b1c1e2732533cc9314771c6c1a088bf16da0d0457b871906861c4c43988d1026216f429484f314761c3c3838a67073a230a5b6c71b16da387470d834115ee0d0c374871310e62364469813111860e74702832f1a3a2304387830306de38645e088ce9c3b0d0438c88d09c371c6c5b68af71c262ec270cc1310a4a286468483d49c2f0d0c4394e158b262da2709c39d18ee2b025b4c00d002e2da2708c6ad0c492936704825714992bde38a8af69c1f0dbc5e04ac388022b0a5cdc74f173538362008e0b84761892704c1ef03ba026a703c02b1b3938160988a82975f017c0a94a978a4a2a5a5b4c0151101151e2a38bae83d704c429485bd09e613d4258870703d528065008b689c0709543204dff967a0fea6f5c05902a536ee02f8dba9b9f017c04d4dbb83c6054a6dcc9630e4224726d7c7470f321e3264dc51919352b063cd8747158136860078007002221626c7c6ab0c49363638b87191371356e2c98d5a974712c42918ba29aeb12e43884d69860635a26b3c40f0839338e3a78ce29ac3003400a80171091356e00a800d002e006269ec00d047d0fee20083fb1a77116c692c015002e0f4a68dc68b1435338e3688a5a99b31e6c50e4cbf8bfe1c4250fc255143d325e00b880a99271c5c4af4c77808a011c1954c29935616444564c17823a090c607c38306552fd6100825883d701242de8a9b0f1a07ac53848cd8b262fda047c4b11199002e047800a96ef023c5bb4bdb811e32fa166c08f05992f560478da095a3023c5684bd3811e356a5dbc08f1a752ece0478dba971b023c68d47bf811e1efa5b8c08f1a7906be04781ae958f023c5634b6b811e325a57ec08f19252ace0478c28801b023c0064015811e0052544c08f151125960478964802f023c00b4a87811e2f6a53ec08f16e129c60478b6a94ab023c5434a4f811e293a500c08f1401282e0478a7c934f023c52a409b811e026a4d1c199034215240bb499d80ee0aa45c68031034126661ed84e0932f136401984da9327136426d8a7119b125562fd8c2f182d24fe2a68710924f0dbc569490b87720cba466c52313a9221e2ab877290ab197c3084061816a018236ec4590b021b72402c3f509c11b764d888b70b2a160c64046498b2e16042c988aa8aef0bfc19844c589361b72244c0350809121e50586e088a7090c08e832a88a31edc40044498d3e0d9a153c2f91831023e04788cc81430284211408f8682242c1a288870912121c0838805011e290c4ce408f811e112422884530682242c1a288870912040c455810b132615d419d8927054e2eda244c34112160cec6368926890f0d041a2890b1472221a242c3db0c29109e34e85770ec9023e047833b124d0cfe6e78364824f09245e9408f811e24fc4d184c50e121c1c37e8747134e109c2428997024e266460e8383065e0cb4094885514b231b4100833e824f109c4d1812712a9121624384890c91109e1a28886824f1144229848509121124093842711551316228845308920d1444384c5115610ac42a44c5868a221c4d1845108a611240bc84270682242c52c8a3918da1314018810b100a167411a86bd0ee5239e24d81d10ba5109e4aa89a3090a12243cf842703e613f429785290bca264c4cb85570952132c06b80f118da242a047c9551346023c42ac3411215060e1968d75065502660f283bc812f073c2e8408f87221d3417f836306ca215404c8097011e114c52c8c6d0406032401888e704fd06060c08182955b12c408584dc953b1bc461c4a99846a08f425a83d694eb0be45924a5f820e0c72529c1030639262e2f881fe8413082412c497b8ade25de1be8b5692e70bdc18c494f82520cc2404c73315f919ae11c8b448c9304c427d44f986f6294a277c11118d9131611882371009122e52c8ce318d910ae0818c6c88530f8430a442783e613e219fc03110090a9e228845309121124245873d0e6e2fbc4f889a6824f1e7c0f685910bc904662c8877080170c1453a800b0232)))) (q (q (q (ReplayFast.packedGroup 6 0x1c6468b4a258a9e2892719c10d1c653ab64b7885b14413aae3438ce49ccf1cec7334ea9989a1cdc4d04ea79796184a74ec2f304d22aba69ac7551d39327664e8bcb0c2634d430743b7833e066c03b8071076d00be239802e810f021c3104ea581ea0682751c9150822243a64ec55f19393a86007800711013a7e17b88089a77265c26c83ef1a751bb638586031d19055e3a181570b621bb46ae4e9d8d0a0da273fc7070e921d2c73f4e9b85f227f274cc7570e213a5e3ab83fa8ca7194c32a88c8894b02e42524e95848635fa749c10f03413a46020803b084135ee50b8d7b11f13a3e16584e09d1b265c6c44e8b822620ba744c82f04aa22d2743c31d062a0bec6374e8584a20caa741c40102121382740c03507a539fe1fd84d89bd704246f54e7d81fa043c4404bdb97b61dca73dc02b02a539e6088859709b61c3c18b4e77822603fc4404e6b820e38ce11e831892eb0f2c1e88e3312e90e9606983a49cbb003400b8c669c6303dc4054e299cbe0c72702c2f70dd739ac18a40e389521baa037c44d00dd0096071802498e713fc63947998e621e6266cc7331c09322e3a38cd88dd71bac6454b339c6238a2274c71909d101be045806e87cb1444599402587ca00926d7c1c11b5d2dae63b8b6a8f9f1c743e74b4b8e3a2d2a5e5c3d117952bde0e08af69c3312c470c4dcd8e4637326f1c00b1bc51e661808798824f1c740934c0580823012681c5311a0533562918cd4876717fc1d94d638e6639725c8c5cd1721356e2c48d5a87470bfc1d14b9b8e522e6a500c73114011b7625f86dc859711cc6b1420985960822620c2f7188139d63348872899f1bd42674bd7984a1dca4eec42b05fe1d344908c6d06c628e463b8ad5020e080c22a8171012a04b45eb89dc9ce7011409b809a9ce3041c07b88a49cdf1cc4196404d809a23da351c5710d461d72571c73315c539b635a86ad17f9325e00a800d192d2d1611b8b449cb339645a24ddb87960f443074caf8eae339a033cddb0eaa0052026c239063a290c657402580ce08ac02680249cd728e472f4e69891a10d2274c645080e13a21e6c3cd07a218a2733c55f0ec1285650a8ad51656033401883d69ccb33945d6c4590eaa2eb2731c21f1479193e2f6864f1845398602a82649cbf22ec11b8231104500be01784029cbb12e409a84f49ca316647284e5b914603ec08683c89cb3225c45d800b01f604344114e5785fa205a72ac7ef1019394e15e862a9ca31ac43b94e4f8e9a1dc26fac5851be939361f384d09c97159424985d49c9317f43104e478d6e1dca232c7410b561e02231c46308c92e4628e8b91111139160858a39063a0c5c38782fb119a340c4124e4394862094720c1071c7f08f418e4a9987ea2a645644e3d87ea2cdc54cca9909b938ee07b810710492d2e3638b4a9c730bf407b83189c6f28e400c4d8f8bfa363a050c0a10ba5341e2598d0699b7336c68a4e3586ea2b4a719c65b0c2538c624184810f05387670e831c9c5f16b42838d50837b0d8c0de83689c5b11c435e47cf8d8e1f3a32ec65d07c21072714cbf91a221dfa5ffc0e117fd389e02e80369c4329fc7108314837b06f40b84c43820e310a4f7c30713dd376e18381671bb60052711c69117512a061188a8095ff089457f4e21846e20da6d5c235047a20da6adc5811ab535c617c874d1ae20c5a6cec0d71655289e11a8a269ac700bc20240c38186347623d88c299f3040c595445188a2103266bc73719222fe2232c4650c292e66320863b04021f4a5b9c6190edd285617c8a1489e7029c2794aff87d2184a54ec23d046a208a513c23d10c5282e68e831a8187030c4b148cd9b3a00d426e47cf8c561bbc61c4577953a139a19ac3830f0106062fe86888187256c19a80c312be315417b857712b206040d247bf8b0223320c0c5ad108a254c09f851109521efc4b087370ace060435f47bf895214442d684e7023a38822bbc2f70e6204c405a87bf16da03dc08383d4835b06b427343a58aa212f219ac95b11861f3c19a89591c02142406b81030216228467c8956866b1f3c461862701861ccc09887bf080e10541d289370e8604c40618334874b04c439980d711861964423862705fe15dc713832f048609441d2809b1b9e05440f188a11c020c2c51385110ad22e6431647cf8c4e030c50587cf12b216b449b874318711f3e39981310f7e02d40a787cf0829282e17f831718a924162f6864f19951f3e02e8d68816b1ccc098814f029a02d452744f38156174a19ac6591872169c279840706691f2e3878d6916150ede6b18a0a866b1b1c39986290c5e1bbc1218bcd0efa0e0c2d38b7306690ec61eb890483a331fc27d40c392c6315417b80c3034b2c9c4ab40c395fe256c422895318aa13f409f80c312c21cdc2b38e290ec225642d684a9030317440c08e22818713f4422894d12a60c7c09f842b114215a41d889590b5a12a463c85d10b9e132c26481a5018607440bd845f0f961f3c62887f7050a1cfc6f843b185ee13f439981310a5636ac66b832f082a0b441d88daf038a035c1db84fa9c5708f411a8018983f307c66b4e2998aa2bfc39982f70262335c19782d104b6080418a4dab85ee0c5c18a814919ae08046d54e2785fe15dc60f832e9c4b0bfc1b1832d1bc30b2c6f04e239be217442e78c4f01522e7a1e7c3cd079e) (ReplayFast.packedGroup 6 0x742049c08910d6211c048883b012620fc023804506560e0c1ce886f06de217439e80430022001c022800f1a6a36340a5815101ae2b7c42f852f109a12a473387610ae20dbc17781eb0e7a212c4298f1b069e0aec0fe867b156a1d7c14585d69b1b0044003800f03e62b7c00c4d3580222d561a18ea0812721ac0088007001e2164048883b03d620fc0248047008a0cc4195870f07060e7469a84fa812320fc0038c411b35022641f80910112024c5aa8011000e003c6c6839110b1363663b883e9a6b21bc2d38b4e93c30dd44f04ceb81922bea5bbcb7702992b5e3a9878f0f2233ac56b836306c20c1c5124ceb80260c145128364928f1cf44a34ce599ca060a664c3791b2d30363968747073a1e6c3c84beb8e9a2a1c5508e0896cf0e4417f8362861f159c34b830f0ace270210cc7b5043228825aec4951a8a38bc2d6856d0ba633ac0e58bf91dd61b92560c7470f361dc210cc219186d18262b48608948f159c5ae4a118ace2d624e7c52b16cd062e0c58312939b0f1c1e082e9134d24563cd8a5a809b013448a409987220262156cb71062609d40c682ac938f12c429284da93831a5c6aa49b98e0e0d8a4d7cba90ba9267e39d855b0eb925e634f8bea92bf0dcc1a8494786e63322498c2f902d6291a490c68b06cd23de17c8b2b15aa0e545678d35067d235e34b84cc916b022c05b8dd0912315d46c0486586fa2ada101c72b0f1d013646b804d040520de04e849c8c13072c2e8450d8ad22842101c33b1261013617b895f009a251c1c882030dfa2b54636832f1d9e00c4063883684070bdc026894712be0e441b18de106562b5463680c7040600c441b41f985ee27743a6892106c637840c1404d9d260134286895f139a219c56089cf0e860bdc18a8c6d0062035c1068e211b1a26e44cf897910ca10ac0858a39116a26bc6d58d91106e12a44e388f711ae07e4331815d160a2d4440985411956155c2b489e513821fc43cf81f30c123032286ce2113720bdc281850d135e2c9c4484cbb8aea2d42026ca590e7a257c72a837306ea23dc45a804d1b2213bc07d8cbb138e26bc6be89c09cab235c74b8e551472224274bce211372395450b8a8d135e32e445a4e358e7a38d2710ce211d2722441a288d69c430bdc3998131066231b451c8315020e38846d58f1c96ff03dc5bf4e559b2223dc7198dab138d38ce33183e4983f0bdc0098129183e0cba0abc38902ad364611b8231106d32ee0f688671976068457e8915922a0d0446b4cbb8b1616444d789cd02da31b448a4b5b80ea3a4a56ec3130339282e3458ab693cf0fd42cb8d728e7330bc2008acb0019114608281a0859b0b345d043e5843e2b72116c4e709ca047c22840c3868224044b085cd1d5e255c2b3822d07ca040c39c895d13ce0be4335831b046a030c3b249e7845a3abc4ab8961126e159c4f34739845a258475789570ace1ce449b89e78e7a1d7239cc9611d5e255c2b38511045a0d040bc8953129a0d1c3ae86631a421bc439c873b0992332c3b283e71caa0dfa1f2c22d12c23abc4ab85670a220d04480884512a6253443e8bc90de21cf439c873b126e355436d84c901d20f944ae866313cd0f9617c8e96845b25841f2869f11c5030e0818edb18da0be40618a0b1c6608b40b3844f16b602ba1f2c34112023abc4ab89610d2e257411c8cbb063a035c1f285ff1b213c7e2ca83ef1ae53c7610082409d5f0d0448084ef08f5342e3948d0a843b140c757420f841e08744f24afb8a9e2bea78dc1eb05de1d0c37d4f19873a3a7a78bc56f1e013c561e383bf03de269a6b7cd6d1add0ede0b5819f076e01d45894f138e1e3aca692c3f707de3492788c1eb0e32243a51ac22914693c3e3cf87709e1b19fc22dc45b002e003400a83d307ae1362785c7011d6515de38f85769e131b24123862e99431d0c6504f078d6a1ab45fb4e979c663a5a782c0c906c93a5e5468a4310b136e63aa8e96818736e406142dd85c60b745104f0385ee02d2780c69f1dff0df43b246938e721a4c3ae4efd8eaa1c4277dc00b10e93a3639784b10e220bec74644eb8b5a13aa77cce150ee13bde5218e769cdf0bfc7374eb98e5a3ae20d5c38906a206ac3c04e158b02385274dce9b10e11ee64d387b89deb09ec4b282ac86272dc413a83129de7196c601427d84fa0d8a15dc387069e0aec3bf4ef18d6a1ab400a4843820a210a776c8c31dda3802777c44d08b21af2776c10b1da936ce6bf8b29179a30e412184070706169c6d94eeb8efa1e0c15a8d1099cf3b2452c422d8ea6339c0b3822c95bb1a9456e4ee992ba238c10f88c29dcf1ca45cc4ee582223b8e32183169dc308f411a83d69dbf1cf45694edd834206cc0bb4edb92c2238c1b989369db32b2411a823d07a93b5e0da813a9dab230c769c34510f93b461b986a513c1342e3a78d0a9d9f0804102832c9d9b07c470480c29d970bdc1964ec9942e397a5ecc075006e2f6413d82a89c931ab47244b8586062e12763c697135934b6403873b1a5908b61d4827f06d1086611682189d8b043407d88249d8715942ac84c71d4d3b0669086109d7f1bbc42a4ebd8a9a172a65cc0e7197139362b28e4c9d77084c3d64eb9874e0cb275bc56916a12a2e5458772859f1a1c16786d69d67116c7594eb58956132a759c0151cb93ac645b858f13853ab64ca8eac9d5f)) (q (ReplayFast.packedGroup 6 0x3afc3ae47a182262d121afcd3b16b6076c5b882ad06be09d432189b909bd0aa64b282a88633076c5b88a7d1bd106d614d8964828b169c0e3401991a60c6400c8759068a0d0419d888d1222256c49682f7028a29f40ee812d073629cc507414592b60c6417b80190eb2295c0f78bbb145e0efc51c87a10e5a2a7c765814504a238720d9c1b5036629924d5c67b082234024a7c303129d250e3388dc88ec70df42ba876291e71b5412a8c82832b1cf40ca431991a60c646ad48b18a6229ba18cc319125a0cec469431992b6335448882f70032343c094812d1b220c6439a873d0e6e250c4e283911d7239945b3431991e600646c888b106fa33544888d0f02520bdc4d5831911a638ac4df8be307c92d4e0f78832935723cc00c8d9111620df466a8911021626ac2ba8b529b23335421589109a1f335448888f3003236441b9837d128622c46878a829b233354488801905ee2a7c4e2842b11621cdc6cb810b1b21365e66a8c6d1221364650189aa9b1b03e426e4d898bfe0f626b8c4170e2134ee4b28a7d053a058c56e4d258aea1d924ebc12d1add274e1c28bcc938729ec07f8a6e936b087c5fd44e9838a0f0200ccd711386335448888d306760d14496888d18da0bdc52c8a391a760064692820d11e626fc51e84e90ce227cc22c89d3026212f200cccd5122228e452180191a4a38fa274c8d3043e35c44d589c319aa24444ad833b068a24b44468c6d05ee29647098d250402081c51e8671106627cc046811d02621b644da89d7095213a26b8ccd51222234c6b88c6d067624b26b8ccd51222234c0858d5b868a223269dccd5122231b453f8d249a6b0bdc7354d2f8a461b5a692ccd51222041c71b4d1f972a1c42685cd5b1a7528de1148a3699e71b643204cef8c0619c4180871099c71aec1b24ad185862b425c6cb8d151133561a088d285230a4414686e099a704b41954ac78d8e19442048d1f158d32f636381eb19412dee12a83ed16f60cb2658c10b138d31de1e082c5036a02ec04d4be5939a2f940ee8a7c837b004c13b800b0379319e298820297d712c433d871080db190c03687b8800f001c5f5418b800e062a4e6c00713990ab600382ac95bb001c56e4c5d800e3b32613c0071de9307e0038ee08f73001c3dc43b7800e0eda189c00706252a660038a989827001c6924c0f800e3a025f2c0071e292f660038e5c8ddb001c3764a15800e2852537c00714dd2f560038e3c8763001c1d84bbf800e35c22a3c0070a8d2eee0038e0892e3001c4b84bb3800e2f52568c00715a12e9e0038d889737001c5d94b8d800e2e325ccc007177d2dc60038b70972b001c6694b13800e33ca0d7c007035d20ce003883295fb001c6774abf800e319a559c00715f92a260038ab2950f001c5894a7d800e2a221e9c00707a50f6600383d888ab001c22a4457800e115a1ebc00707ad259600389648897001c2254a55800e2a1a133c00704cd28be0038a7c93bf001c52a49a7800e2afa35dc007134d11ae0038a2e8137001c04d435f800e043c200803500561aec5448bd886bb087c584418f8f9604c46b6406f800e11ac23a807502c6063c544899d0562277c13a835f06ba01bc04d4b6d8b62313c2e84b558a4613c2570c2df0dc12b263998b0b026214a45d34ac78812195c3638dcd023a303c5a5476396621d8a313c627182507e631381f8956b189c60f42cf8c4e0b3a026ce6f00992a8e773804c95333a340264a919a16013253dced900991bb6376804c89d313a40264a6f95320132526c6271c49287e5cc804c9403335402643a3874601324f9cb6d0099274e50f804c8f331e640264971949a01324aacb9b009921be671804c90d7280402648678c4e378242fcb95009921764aa804c8c7f18fc026485395460132425cd2f00991f1e3e3804c908f29ec026483f9962013241dcc27009920ce563804c905732f4026481f903e01323d8c9f300990fb61f6804c8f132f9402647318c4e1ec2397cac900991ca6570804c8daf29bc026425384a6013212bc257009918e631c804c8c6b18d4026425584aa0132208c411009918ce319804c8da71b4c02646d18da20132301c60300991b56394804c8cf71cbc02646718e620132337c66f00990976313825c84b7189c12d46458c4e1b5a320c645009918f631e804c8c77190402646378c760132318c6270da9180631389d28bf718dc02645d78c62013226ac6010099105e2fd804c882b189c20b43338c4e1052101c6270ce107461cb87530405061617c89708233157c75a40938e961dc2048cafb033502263c98729059d001e003833b106501262b38332808f12540c24045847217f470840438cb61b92008c1d30ba9003e34b86de800f022441f80070e5a21bc3a18731009a011c0228c5d0655001e41f8011000e003c6d08043104a0e7463b404381121d0c6d08091012620fc08c883b008e0044022833106561c3438481d107722d541c18049008e010c022814b02a213543b98bcd0f12191443341d1808a011c19583310e1220ec0f5804900860d0c4158a1910ba07440a5815109aa1dc20e8c3830022001c00781f31522006208cc091107600445aa883f008a011c6d0809101120cac198870f0e12024c1c1883b02322eec0f981d0823307443cf811883a31d0c0f58011000e003c00c81d1181221720e8c049008a) (ReplayFast.packedGroup 6 0x149c6b18083125a2964484408380fe24b44848717010602cc4cd407f8d06105c03f8985119619b44968909001e264428a8887134211fc23e841d12f22a941ed88eb0d16327a041c23d138501fe46588871222111403f8085010610fc2218185110a087475684110cf6003c4c885190cde221c4d0848308fa1e2433489bf0dbe149c2de868b09e235dc25b83f114c908760078cd5132106160078991090211fc0c2821d132916fe2818d16830b003c4c8866f08221ca420b87c705a6061428f852b0b7e026c6e784a30875147e44389a10ace29ca0c2c52b0822221c4d0800f1322120423e885f025e026c6e7843b0946159c28885ce801f003c44389a1088a110c21f8085010601fc28f87130dd207ac38a87170e321c6c48489a51d5a249425884ef0fbe15bc45489850a4610444158b55144a1d844a98375030a24f2454c887134215bc28d8c8c8a3f147c341c683133502ce32580b28a3f147c49689088a3f147c454800f088a110c21f8085010601fc27e85090a3a3ab455688849153221c4d0800f090211fc23e85cf0aae15bc454811109be129c25884e51329147e007847f08fa0f6c1fa89850a3610741fa851e801f221c00789530f3a244665089a48d07221c4d0848308fa1a5c52b400f8d06003a3f9c1f3029902ce2f68910801f221c4d080b3001e266a059c0b3125a1a0c48489b9130a14b41fa8a9114de23ac11c8afd059a285c08987f294df221c4d0848308fa1a7c36f495b934216f44ad89a4937324b44848887134211f446589b9047225e447549b993721114221843f010a020c03f8aa90a163ab453785bd13492aa6241847f08fa311c20e8b2d0dbd2a462a1854b09b129be4438ea892cb11fc23e896493731114221843f010a020c03f87150e3226e44d249c3846a1fca210c1f302a107562588cda816711fc23e8683016613f4297852d110a26142108053119502ce4a980b31a362692059c1d51386265438c8683125a2424240847f08fa02cc21989850a16139420e84a707b62a42219c66f086502ce4e18683125a242444389a1090611f436f8c6b0d161a7c16c88eb04720aac15882cf0f26277c0fa80b30031270e4cd888713421a5c55286838d06196c4cd46838ca2191c49689090866147e3338984886714b44e183f50e5e29bc21c8433047a042c6ec44a58cde105c55441d5910e0754389872b1d5226920eac92d121214842588445088610fc042808300fe281c5c984a50666147c0ea808f07ea161c2bd84dd14ca044c07f85fd0fe60bec11a8b3d0d06189228fc8871342003e241847d001d12965c98953125a242429084b10822261468d89a515220f6c28f84a511092a4626e84d9022603fc2c3857b0fe6299417d8a90894b07cc08585e30032054c2c384a49a37221c650c9a10902120c39b8d0a98c310445aa4b938ca2199c20889848a3f11fc23e851f083927162c68774910f254c4658b93138a221c240848308fa30e436f8d1b13492e4e32c8886938b1bbc3748911110d13a64e287711d7a06e427449c58afa176427485ca937316f47564887910e31844dc8985110e26943a389c50edd221e4dc898512a61c54443879f0e2a32843458b930edd342e38a877c937326e44a94cd5890211fc10e49b999aa342c6c88da113721dc26c8ccd51b22366c6d0ca3f0e2a2e4a6cdc771173a15f45324d9199aa1d243b7868b1941342e66a892d12121114221843f010a020c03f8481090613f46858d5b1322146428188851d5a07cc33d83c1070636442c6857d14ca1d243b7867f0f0626946cbc5bd0f1936463b885e90bc615343a48b2114c9356e5078d0f8b121dc2685c4fd088a110c21f8085010601fc6854cd5925a24242228443087e0214041807f0f3e335427e8d0b8a3a142428888851d5a26440858b27147212c4680c31d09ba08146074cd58f3e26e4630871519421a2c5c9877299432a9433488ca992b14cc0f985e885771d0c15d4c83834e2e7a0d5c7430355249e39e892698bb14b4685445183ca1142626c6551e1113ae38f84ea836706dc0d94c298e423282507c52d141d1e9e0468c5c8b9b162461445358b9a14d229dc5cd0a7514de2e6853683ef17340fb45a18b9a16822cec5cd0b3914e62e685388f4b17343d245e78b9a1e9a2e4c5cd0b91171e2e685c68033179c00c45e18bc200622f2c5e50031178e2f180188bd317a400c41f183e200620fac1f50031077e0ef801883c3078400c45b98b7200622bfc57f003115f62be80188af715ec00c41f383e60062290c521003114a629480188a4f149c00c45338a660062251c4a3003117662ec80188b7f16fc00c45c18b8200622ddc5bb003116f62de80188b0f161c00c458f8b1e00622c6c58d0031127e24f80188b17162c00c45918b2200622edc5db003114be29780188b13162400c479d8f3a00620f6c1ed00311e7e3cf80188a5b14b400c4be38d562aa25c9c48109061cd43a3877d13492d6e7878018968b1ac440f4a738a223232532c017002a00343f94a578cb61b7a507c7070e921d2c68549c58d162712443c51b090211f44e2868b1d5231342e78735110d27163338aa4937f159c64649b98aae32324b2c66d0a3e32524adc48109063692124c2490c5d24b61a088ca922311fc241862888d70fd4298846a91a71c3420086430c4a155c5c9488d8d2e))) (q (q (ReplayFast.packedGroup 6 0x28e44398619092a143454688968c331e7c4e24051809608d411e874d00a228ac51c8c7080a3012c11c8235047a014440b8a3908430d1443a405180960b7c0288421147211161a28ca888430cec5134051801e16fc0a3851513da1c5420c84210c8e012c11a823d0e8e1d2439a86fd0e0e1c2463680d70c3200ec029805117e6080c6248c5b088a095c6b5876b065e031c440882f177620241e0884916ba1e7a3b5cc6d01ae0e0c194877f0f021b142d384fb0c36212451c888a8c37316c25488130e89111637e8705088918660a384190842191c0258235047a08343a387490dfa1c141018265048611162228ecb07aa0e64679455183ea28ba222c6fd0e122c420a3c42100960c2c4f6874d0e6a051c46088c90cde11144e988be828f012c4f6861b0c8e08e411a823d0e6a1bf438485511472205c1ea880b062e0b7c337833b144e1b1c5e68383065e1b940a481471cd1154611a823d068a2204441866f0676154443c45bf809608d411e847d119e213451c8c7c8aa31cc46364421809608d4072847d0e961d2438487050c3e0f6c6078015147211bc3ba879f062e2a3406b84210a9731f446744219462107e44b83f1868a21c2072c04b13da1d1c3a587490dfa1a2c35886190d661dac00a8017001a23b41ea885d0d8e19440728c2515c22a72072c04b0e961d24358800d002e1acc185823e809711f458780e50e961d245fe8705184a18941f88621162e15444f685bf117a012c20ec33b11f9012e3a688ff0e2a241c4868647189222f428a83db0e6a1bf43838785121e1e242a5841d09321f7c20f804b00a621dc29484208fbf101c5f484fb071231fa20ec6fd0e0e1074211840700a613dc29488768f1331246258495083a108c0288be88f0b241c48687150a2a1d2c3a48bfd08de0f6c3a686fd0e1228b406b87890f0a226a3c4c00f120e191c3a5874917fa11bc41c890316ba1b263cf87748b7f2c3c072874b0e922ff43828c250c4a0fc410186208a9704c41ffc34510ed0396072874b0e92120a072c55108fa1d2c3a686fd0e121c143588b170c4a11bc1ff83410686152c06b85bf0d9203943c288708d93035c3c488cf03de03c40d088968b7f035c19c8b8916021b222a5c5bf16de154438286b10c4a0d041f883ff0c4211f45dc83db0e8e1d2c3a4874d0dfa1c1c38488cf0f12023404582810a960cc46b58ac91555152e384870502520f4c2a5820a8f131bf43848a2f065a0cbc0968129013609441e947859b6a067c0d08aef12151b2644e80f112511a0e57186351591025604a8be68b7f1c143588b170aa21d243a686fd0e120ac41578a7d15e236a45b74551961e31522a5c20304a911f63a587490e121c141fd847d0c4a154418a8c2488fb1d243a583fb0e0e1f7c2df859309be1b2423e8551117911f62df85930e921d2c1fd87df0e0e137c364855108fa112c07c84819b8e21da23ec7490e960fec3ef85bf0e0e164c26f86c90d0615442a586190eea12fc23e874d11fe1e7c73f8481083227b437e870504020d1443b85250292104c48789f30c8216b447e86c1070a1e0a364c23501fe112a341c5bf0b261d243a583fb0e0e3bb426f45bf8e921d2c3848c3d0aa22ff459385be8a971d243a583fb0e0e1c1430f854b0d621dac61e84df021616fe1a2878489031d243a583fb0e8e1bf438387050902187c311854b0d621dac3ef8235002a30f41ea880b10ba317432a868289031d243a583fb0e0e1c142df86250fbe1b243c4880b002a164c26f80ff09011e262df86c90e0a1d243a583fb0c4a08d4240c481120d1b263a4874b07f61c1431287df097e1d1c383866f18ba1e2411a80170b261b223efc74b0e921c1c018800d0b26137a3c4c74b0e0e1d2462e866f0e0a0fec3128647097e1d1c34185930896137c07f86c98eea1e942a8847c8d0727b438e874b0e921d3439a801517de30f401c83c90d8e15445fe823911da0b7c61c8c4918961b8437285ab1c4516fe4f6874b0e921a2c35886b3002a005c0068c3d11da202c16f8a130cdd12062408950822b05e408a45518aa22d343a4874b07f61c1c32484df020a2ee22a8c7490e960fec3a687070e0a0d044608c3d05de0db435885930c4a137c1068d4c89031d243a583fb0e0e120426e84df0b26005400b800d101614c45dc44818e0a1d243a583fb061616fc0bc86830c4a12fc0188551022a04fc240866f0aa70d04464455181f215442a946838e921d2c1fd87070d621dac00a8017001a39fc26f880b0a6204522dfc7490e960fec383864909be154445381050aa70d0c44145518cde0c2c25f834309031d243a583fb0902152e3a587490e0a187c31186b10d66147e00b8d3c89031d243a584810b26120e1a08c3c89031d2c3a484810d620f8c3c28c671cfd12064f687350eea1e7c101847f1cfe023c2988d95111511fe1a088ce88fb27b43a587490e6a2ff448685930eea1e7c10186c7011e33344874445917a31b43988a9c8887128c21a443f80e21aea059c0b311c509262a5893e843b15442a98710816729fc42c40838d920b6c372407f8a22159c5e8400f801e264428f847f090201fc38b800f1322020c2df8994810701fc38b888712b601fc04189850666232c4b280b3110a24940c2c5291411020e0418925119602ce03f8717090611fc32c8248810b128c0fa80188107) (ReplayFast.packedGroup 6 0x11dc456837d097206cc477869f156e26cc1cb868c88ef05244cc8476927f1a7c37048658d3e219229dc04b0ee114de0a481b311de233c29d8537136123b634f866905be169229dc53b119e05240258771173a0f8c02584170a8a232c23b453b829214ec4d8863f809636f229dc8cf036623bc0a4853798fa24fc25cc947128103562c28770808f052402380d5082214ec212ca431345035620b84130a6e19bc2128623046a08f44ca4047919e05240d988ef05be19a44ab80d518fa14ac4c384950dce25e434589b1008e1dba06ac669029206cc47782df12ae03544948417135214dc29a893f0cde250465b89b3154618fc60887b081ab0bdc06a85370a6a20cc69a866f03de017c4358b7f1099035617b8c7d106634d478c8ae30262022c12a884d01ee12e465388ed01a9268e51c8e41109926666368a4318dd13a62be858d07c50a962c6876c829305244dc415b836626c43a68a7111ee1dc20a4c149128226b40d988ef12ae0e446c383c101760bac46782c51cc601320a4c8cf135a0a944ab8999070606cc477834506762224494839d145e26cc3a187151cc61dfc3608149128e26c20a4c2f714b231b4018824104aa27cc1f68ae3029219cc274808482b305640ad87de9333233c346c345078207cc44442a592ae152c15287150e861ddc4d681b311de233c731833b12520bdc52c883318da00c43d38241078209541c18ae3181226a2152c54b068e06cc47789b30d1a251c4d981b3054a26c2346c1e50206294c5d983c113be02c40c489a2854b28fc5608a1b173a1af422c859c8367215c4b581b312820a9434589c513621dd43b787490e96155c0258a3f07c626b438a85990b1a22b4346899911122e440e78c4b1892027c4d749c5854a26e417b8c191d8d270e2098636937f08e43d849b992520cec46742a592ae233c0d98941054a26c439e875f06ea22b45c68476934b040c58047d593c2250223bc33b12510a96152876f009626b432d82a50ede28fc3ba87490e960f8c2c68599115a11dc02589ad0aae06cc4a0885712d6266444487150a3a073c6258c490baa354c5d48683186e0b645c742a5854a26c435b86af07c61d2c3b885450d6626b43ea89291322266653f89988fab196c3ea89a18c222b9c2f588ca93370bdc53342a5854a08e40d989410e7a1d7c1ba8e8711592666621899594722132152c957054a265444481af17760e7c17383be932b06cc4a0873d132a22b41ba875e932b255c5c6895a930b104433942a5935a255c0d98941130a0dd44568b8d12520a944c8c33d11110a9652981e5054a0f1a4c2cd411365260e3998db292cb113422c86b892bf19ec2088b748367255c5f2888912ae06cc4adc33d125106ce1c889cd077e06cc53e40898ea61e44044836292a707840fa809a927f0be451c8e6b148621322e6c5cd0ee124f62be858d17ed24b604589d6924b04c40f98151031e244602f8a2f1011242608588cd02a6381c59b48ed8a9e1722475c4b30af62752465c2f70ce21c420cfc0af1306067a454c04b185e394400a488785e20e144af48858cf612c4630485d933218523fcc3eb0ff20bca42ccdef10f1015e6688056903f042c53b46ed8dda2a620b9c5870af63082072c7af030d014625485010995012e025805102e6039411a8c5482e70144025823d18a903963a4874b00a22fdc072874d0dfa1c1c384844b10b2207c4618e0108f63b54094842b01ee03541978daf02e5216602888c300a21d243a58bf70896380402886fd0676247455a8ed2801f003c6964813801e2d7210cc00f043120360078c3e85bb003c16e4807801e320a107c00f041d1fde0078ec28fcb003c64e47df801e27923e4c00f1d4d1f0e0078d108f6b003c5e5438f801e0e3a3d9c00f173d038e00780e28f57003c3f24789801e360a3c2c00f1a25058600781608ed7003c4fb4683801e302a30fc00f17e118660078a208bef003c632447d801e3112223c00f088d117600787aa883b003c3d943ff801e1fda1b6c00f10190d3e00787c8850b003c142432d801e1f0a179c00f100d061e00787b480e7003c0c340518e961d24028836d0d061e24072861913da011c1b6847d00a2012c37e8709121a0cec47e807304da04740988e1b121d09b6198832f03ff0e642df407380a20ffc1b6404786da11f402880e50e961d343848759083a1dac22e8619103e1e24483804711361664240883303ca01cc3c281a0808f003c3a688ff13da1c5423e890d1896144441c890301ca012c10687470e961cd437e87070e121c141a28b2f10ee20cc04e808b0c3e037c077804703fe0bcc3d68c490f8507fe007883912060aec3e18a210f5a09b42fb834f03fe090c196461f8ad228c45a883db0c3e243a3c4c34106d91e1604581e90006067407a81768ed70db4028874b0e921a0e1a08bfc883b0db40288b6f0839187e341861e8b7f080412d432d87060e1419688fc86db0db42df47698012004c11f45bf8e961d2461e436d81ca11f4028804b041a1d3445e88c1119e0bbc1b68db5112e03c4549436d8096083423e88cf0e9a23041778bb90e961bf4384876906da0c442df8b6e8c8f199c464436d86da0dac44b88bb03ca08cc11d80771d4a112a2dfc0d701e2225c0f281a1033601cc5778147945e0cba028c0e500961d2c3a485bf028e14540288c3d153a)) (q (ReplayFast.packedGroup 6 0x22ec478871913da1e7c3ce88f911f616cc1de80950ece0bac162832b025224c40a98029102e0d04180831711b924c609d80d71976226408189de8ecf12a4299808d00be24c43b381528b671cdc1c18a2f0f021dfc04e85b30b6a335a4f6c1f30a6624941e083c7073a0e6c51780bd0dc6377c2f449d38276238c27e85190a22274a4f2cc77077d271656c8ad116cd23be09d811d0262383a09dc5a311ba238c4f289c51d961ccc195813b11de0bdc50b8b271dae0ef24e2c8ef0b4623746368a590402271209dc5a311ba02544f689f7031231b44f285a311ba23bc08589c51d9e0804399813b065527de2d18a5911b927b647785a311ba285c4eb8a5893cb168c46e88e3073a23ec1c888e10e861c541c188ef05ee1dfc3608b2718da296450b89c513ae081c1008bcd0ce21e644f1c3ed130a190236bc4b10a461b5a4e1c52d0a4219cc4e1462d81561eaa30bc4df0e72185c68f441b8f3e343a15fc5ed0d8e2ca4307841b0dbd0936314862d057e0932346c68d09c1275e11a8cc2933b19c44eb483b85ee26744788ae3040228e441d8c6c933b0bdc18a8a3918da267406b8d3f11e9277e2d188dc93a7140c28a887511e2249447446d788221b5c4e98a0693af135477e49d3838617224e6c7371b29271650b8113102d264e07e810f0895097e12f86e09077041c40b44ff8b021d2c259899289eb160456242d1895213fc2d6883a838b04c42928a190e6612c41998d0909ea35a44048ae303660b440e28dce935f0dcc6a047f38a5e1fca4b6c70f0e0212d42588ed7065d060e17f8dc9030625b22aac21d0aa9268e35886ab002913b617b88cb049213b425e499d9a6a08e411a881693330bdc29480b492b7101c20a8b630ce234aa498c09b1b9e07c42218151080e368a379c32905a2026c6e7893086a70cac19785bf0ce10d361a686f306a524c60f881508c571c5c31548d78736334a40cc743199918ae32886c7179a1bbc31540d58e2e195c06a48158b4e329a3ddc5ad0f9d1ede2a185c681ab102428580d48173138415080b902a5077e0f881df01351e9e25a83d68e373acc2cc8a8a8dc707c425180188d1b12d41fb83d68123162c2978105140a02442f145cd8e9a173232ec58d0afa36f445540a18b5a1424333849501420c4a322c87b10e23bec73e4547911221ec53a88708187030c45045379d362222279c7fb05e513a619d88d8899f230444b8a75119d12e619d889688ef0cec45e446d8b5a13940548d5118090e5608987388643032c78242b195aa2302091c123070a0cf419d8339064216b463c82b1117a0be41ca40a98152174221fc4170c410c4e2d68e0309c60f3c4098312872b21cc1c9cb27119d0ac647f894110f6042c18c4123957a0ce41c9812306720e4c28482b1120616b420c8c090e821cfc639840d0ffa317c1ff439385620cec19e8c0910e61d0c4608cf91656225c1afc0d71d6d0ac619c833b06be22f2091c90706720cf441c89030b5a142438d8adf18121e0c48b87350de2139c0918e2f0cce12544098d190d96155c3d9877305621f8a1afc33b067a32dc18c88cf021621ca18ccb2b118102a605485ce86271ecc68c42b18b5a13ca156c0ff0226112a155c41d17d90aa620e881483ef23f4035889c83a311743dd41b5881219720cbc2fd1ae9063636786e28317290c5468ec51c7e2092075c0ef07d2133c57f40bf8d2627fc3ae86ef0c1e2bfc1f387de80df2eec0a9406d8676236a033c3451129002e005806f089e116413d8067104a01d461382a90d5a1abc10689cb13a2236c0368557111901b6005806f089e1164033882504f601d415482371232309c35789d10d5a272c607803100da378c4d981e503da03ac44a406f80de34ec0c6818b017e278c3ab816b15ba01c403a8a8719c502fe0058077033a059c0b188250062267401382b104ea11b405f809a831b01bc69d800b1bc6079418981ed055a2dc40c6889502ce05ac1c98319104a278c11b823b0d6e24644e589d106be03ac4d9406f80de0c4c0da847513c615142a181970a8e10fc0cc419780de0c4c0cb81d0836b01bc18981b513f21aec1558361053a07420dac1f700de0d8414f81b480df05ac03789e2836b06d415681d080df002c0b3806f10490aae0058af305620aac03a827b104a32bc4f140eb8a26159c075869710310d6651c8c4314fe20920fbc00b12c61aec038839316e20e5453e81d106b2059c0b58825133a278a0e8c00b12c6066456e8ec5123207dc4f185950b3207420fbcdf50b0607464e8816d136506de32d88d68367273c09887a7149d007e28a866107c2183c6fb8615190e1bd42f8801f01be13243db85610ae60db20d1c4c909a212ac25680ef0986085c3ef415b8b121db20a4c5b10b56300434c868281ab1b1c6868b4b182e18ba044c957029202244d8842500961dc45ce876f0d560f8c06a84e90366056c1df83c1017602540fb415b829202244d8804b0ee21dbc35584e9173a0f8c06a8425111214dc0ad81a3078e06dc0fb808d0c8a074452d895a83a325041c181d0834702240ad8941070614dc0d181d1983626ca0d1c08913620524025876f0d5614dc3138a5b137102264678477036623bc16f869f0a6e194442b896b128e250417c8f17133e1b844568a230d821b1c0d189b3072e1d4c49881d10b8e022223bc1b311de) (ReplayFast.packedGroup 6 0x267a08cc119055216da23cc2f1070a2aba23bcdf101520cb2122c5f5048a353a117ce0b027503a6544813a81b703a406d87b483f707ec11744738b6a141430d8d33065902fe3ae873b017d11b62b386db133e02fa228c1f30f3e0f02226c77b0ef21b1436586c709ca11b4206856d0aba13ca071c5ed07c20f9c07144058ee2375432443b992d21eba1cac521140d0a3e14785d485af16ac682428f8a7e174a146c28f051a2b9a160c55909910a0e46c88d110e6225c54b88ce8503132425684ab0fbd080e2a3887683470b04729419f8d4e1a5433083e11606068a07ec3710e86357474e8158813312ac2b084c880d705346ee814e806b0bdc3858701096212d42598c1f0c4218941fd83f50802115c209820304aa1a1c5de4013813200d400989510aa6241c035833b1191004e04c8597002603f450e853b19ee1dd207ec0990b2e04ec07e88e30a5a283c506819f12ba39e432d868b0a5a2404114884310b9067e50788e30b2e23840cf40fd813203f41408901050602640098c7b02762574506868b08990a0607e80130132165c01a813b05020b5c1ca839b141a1af42cb839b141a1a14340868b19160ee438784a7080a2d9c3dc8def10f214c46dd44058b2e2cfc202844d089f0d0446a444d8b2e28d41ed8d73177110167888c59122623fc48787430cb614242d684e51896312461c8c0507ef0b8455c43b987362cfc26f84db07b60fdc298885916ce2e5438886710c020ee45868912877328d44e58945016226da1cdc7070e921d2c60984de872b0414189cbb909010b5e4f384810507279c5dc428181fa087618f8339015d03f604c859702222cfc07e8c8b00d601b4091833b11a101ae277806a81fb026407e84ef123903f619d88c28027026478f801310fa03f40bbc33d123903f627783431201004e1f78f1f1746165c009821d1439004e2cb8ee5089e0c4c1618c8b089a165c10e8a0d08f2004c1dc839b0342067407e8176843b1c1c26f8bb90439004e227844d0502004c4c9428189be25b40d040138502004c3cc8631050606741de809502ed0a0e5b883bb04a20b5a140cae505020a0c1de8e8500263b5a189c74d14ea0b0c56c8b6705fe0e4467242c3971202ba058c6c7103102be23b88fc81571b1c20588010ff602bc55386e10156124c1a7838d0f0902be34886a119be34141794035806a0262050c2df14910266467834106760d14486892908562222048c339121900d601a8091015e07ac1858c8b0b2e371c5dc8a9708a204141a0851b16de236c46880990cce35944608c491896028418983db013a190c41940998e9a02645b380b105860baa0b4c8fd0246243a057c4190122165c10e80af1596137c32184e10e0e12c45928a0d0a7230940b4421d8222041424040af883202446458597015e2c9448c88bd1b8e0cec43b88fd152e07940b485df0336012c5eb84170ce20872057c4190122165c38187090e1e283420280af117a371c19d887711fa185c0b440af815e122474340358b2e10645d8890102222c9474380350c8505a620c8a97082604140f2859708a2322c1658acb09be190c38587010e0e2c9c38d8a0d1232177c33f86730c6d02be0258a0d0b2e30bc7288111072a11cc05783fb0c3a05a44fe82fb076111ce2cb8739185e2b2c26f88a9002e0f5a202c59708e211e44bf84e108a2205a0cfce51185e2fda01ac035033e2834238861d0809067e01a85970e0e1d3463d804b0e96067c23981891db9126624c86e68123165c0bc879f03da106c2e680910e0e1d243a588f9002e005400683b102222da41a18dc091f3165c3ba8b2112fe11e42f280fd15f6067246fcc350fbd205e258853884fb1d54182827c866b1c1426a876f173a1af209dc13b11be0cd409d88df067a205a47ac7090ee121d629981f302a5205e43a813b11be28e440b833b1cbd205e18e8315020e205a478c1cf0e4d23be3cf85890e921dc2037c10b00be01ba475c3f702261372474c1e1134e0efa0dfc54f037e171a471c79f1ab5238629688ea91bb042c27048bb8aae2e92343c6870c8120ee36f82b70f5520d62ff83050e21205e17d8e568c5b343c3ba87070e9238b426c44218dc218b436f43358672237209dc33511d227dc09d88bb13be20ec210433593be238c41a89f705ee0cd447d872d102e2a7a19ac2f7126221d445d88e111e220d419a88ef06560cbc12186710cb21eea40bcecf18da00c4063881691cb012c6b848e193ee20d43998b851d9e205c018802911ca238443a48e58a562be2470c345106a1ccc5c289f71cbe277a41ac33511c60e641cd8835113224c443a48999776168a41ac8e3073a23ec1c888e10706307447845a39b9e273a19ac9f7041a238c41a88990a4e23941c1839d072223ec4708743066a1e7c47c85a311ba2f344e9882b0aae22ec4eb888d11e90cd647188e5145e226429380850b4e238c1ce88fb072223843a187150669239644c89df13ee1ccc5c28ecf102e00c4636489991e220d443a89f7041a04ec47188e501ae00c45a885570b4623744e9889907821e7c47c8cb9198e330447a8d850f31226609d88f101ae2d442ab89f7006221d425f88e303da226408b8cb9031223e40258b5a93a704ec25f88e307320e444a98001117524c61a288ba91cb31b44ef483593a627dc09d88e311ca20d4299892503e6))))) (q (q (q (q (ReplayFast.packedGroup 6 0xee625585ab0e821c543be86cb18a211945b68c35058202a41c78187004203141dc461d8a36354222ec45d10361aa230bc73f1931180e2128a39148613b420083d28bcf310c40f828b947222920a8c37105161a840ac8354818f054406381528a7314e4212890c8a7314cc1fa88e10c4a3bc42768e6c88d71c2c681846a859b0b3409d44ed82162cdc60f84dc893728e46218a7f07a61892110c68b0d6608821a7c7b31c95098e24e834f1021092e17d8df284432b8409d421b847a2202108c6fd029107fe3388012815717b436387211652092c16b840b015620043fd87e9101a1b7c370849b05c9052643980131951011e6ea8ef8802707840098889172221f4023882910fe21cc73a81ff041a052452c804b10ee088410d821102761acc6af8c57112a155c5ff8dad0f5a1ff413184170f62189444183db1c5e12546b342638d8e091c09286e50b9e175417181a9030d07fe43e826300962ee443b82f714b231b4521823d1102031c066832f066207fc6b8443785c61eca131c87d1cea21cc44782630e9a2b6421b88950f36296c60686c10612153c5b4844d02761adc3b7444d85be33f221bc87d03c2004c73a82630e9a2b640aa888f111221cc18f887f18a211f43de87dd086e04ec73180a105be2fec34d849b0dc218544ff86cb07d2093c730443784c621f413783910e9a24e452c8c6d03f2285411b83210a71098e0098889008e07845c88e75111e30dc43e882910fe21ec5dc887705ee296463680d70062384c61a8e4d112a179c6248c4b14fe1864440809d018e051a0a4c20d176a296443b40138026098c44740138c0605243b9843702761a6c3a5801282931a2c30384371dde004e21b813b10e60b7c0f0821f0cc612fc009887109da21f40238c370c9e308c05086e10dde1bd424d86c10292297444a4149883220a443f87770d961b5c0a4888b13b21e040d6844c8c0710dc09d8873043e198c25f801310e213b420c887d008e078443f8e150b021d2430b868b0cfe1a1448a8b67112a21ec51e87430dae222c4ec85ad0efa30240ab86031845185e2c08557043e198c20c81e110fe286c44a869b1cc61b5c44589d90b5a2ba43be8c0918462db4301c6f5089918063d383030e2113b64418263111e21cc33681e1092a10dc050813a886f2ee443b8c6d14fe39da131c26f1dee31b20f0c4ed03c228fc44a876f0ee2098c33f887d10e6296c65441e189da09bc43e84370bae296463680310bce2a240f081f514fa17ee51783be8bcf21cc4478715027606241208e630a721e6412a86711d9637241c1887b0e861dfc36089e28baf21e419d887289db1e7c43e449983d62b1a21dc2e1093110de29d863f04c715f42c68b68808f1c644458715112a07ac43b80471106098c2d385bd0a36125421b88930876222427788710ade173a21dc4950ace173a21cc68b0d3e189411cc239027510de38a83f3912a384c43e42638e2a2254131839d10f9098e38a88950e26098c4f887970f2621ec3a383f3112607ac43b87170e32222c38a88950e26179c4a388f302762e14440823714b1098e0f5887705ee21cc02388830e2a225473a86c1086e125443e8c0d11261b7c4bc869704c510de38a889507e62e6443e43f38f3a21f2023c71911161c5444a87170e261044301860104ae011c382870b09aa17ec2eb84390b8a170c04d800d00b60fcc21b443990a60ca43cb40478e2e1c644458439110a1c4c38a88950c061804023843b111207ac43b86e90942223c6be8893181a21f221dc2570822149c42f83291ce61e5c02d84a30c6610ea21cc0470e2e180c300825700121c4c0f588770e2a225438c888b05ee1ba42de85c501362fac44484ed0872224c6be888f094308f43378aec887307ac43b8603087200cc63644398c06016c30087170e2a225438c888b082210e4319861c808f1c5c301860104ae07ac43b8715112a1c6444584110dd21c1c3a3874f0ea2224c00683f30c2e1f1c337888f0c4216f42e287870136016c25084350a4635f402346218e261c5c38c888b08221ba444284f1111235f429346178e9e1d4400683f30e0e095c20886330f16214c739805b086f128421b46038e2e1c6444584110e2a22540f588770e26180c4478729082e19bc12a87c71102329c3c581968c071c6444586170a4e148c44487170e2a225437486030e0a18042fd8d7d1126187648a887c8c071c6444586170a4e148c444871303d621dc38a88950dd2180c440861d1afa224a30ec747032d180e38b81eb10ee1c5430188948c2f1c5c0f588770e2a225438c888b10562204301c8f310f918060f588770e2a2254642887c8beb14b44ea45f394fe04ea022c0450275174e62b813a8b9b3bb418b45b786fa0f922dac5890ee50ade56a887a850b1b9c15b86de83af0a143eb81d6848f195436384950936124c16b85b50f9e1e0c3be82470dde1bc439f87c30c520ffc0d68ce88b6b195436384950936124c2d685b10ed617cc6008cdf189916be29481f3096224222d2c4d50cf619fc32089850c790c263a4867f0edd032e06583088abb15fc244455b937e04ea119c2330275151e6eb88050e1e12d4259847517b114fe00b800d002a0f5229cc60307b114164c38567131913ce0258a32891312242c68eb0891332042c888aa8553199c2d241ad8b5e06b204fc55b013e) (ReplayFast.packedGroup 6 0x266457180f7020e3a222bccb4d11360bdc11188a10e2a22dc0c188a3105a07cc41989470b6612e617483bc835f1e740f981ae88c31a5c28b43f183061b5411188b7128e227c34f8b4d11360e5c426876b11661e7432d8b068773035c263831d041a300a1a4c65b161211846fb424599961a94690422d83e61b5a111c8250446225c1a28341114221c444d839113b9088e44f88a1069222e43a187150eb20ee43cf83f11166196c44b833b113a088c25c88af095225a461b82450952140c0c188a3105a31b406b8d3f02ba15e4453822d13da21c225cc897067622740c18341068a226c4388c6d147204c408389f3105d122e3cf8a5913da062424543f18096197429d43b9912e0d2425c88b907720fc44594489882e012c52c8c6d1196033460f43f186820d1444d884d10e10ee638a85110cd2312c624889d0306228c4168223077211f4196809d06820d1444d887105ee20ca1dcc55907710d263a3879b14361dc45ce868b03061e6c3a3884b0eb20d242be8953091218fc33f886f0d5e25544598631113a0e8444b88af17160d74281833d114e0c844384349897e16742a18c0d1049060e0c188a086431d9c04d429181161d9a0fcc37f0fde0db20c1c18310a607e445b83f10e6e2d3444d884d1166192c5e481f315e9060e4388183067a22720c1cb4d113612fc1a4889f0722060c14888b318da296411e81170e620c82148c1f9116e0fc43258a6d0d8e0a446c241838692227c1c88b4d11360fc464781831d2a22ca1a4cb4d1136214c0fc88b707e21cdc38b882d032a323c459864b0bda1fc4326860f0ebe1d7435183e90982157c37d85f706921b343bf48538d162d3444d81f9116e1a7c34b88b314861bc466282fd105e00c40198bab062921365218a391c8220ba1f8c1f9116e213434f88b907e214440fc88b70ace2d3444d8bc90e7a35546ce889e909b210c43888b907e214440fc88b70ace2d3444d865109362f246aa85170e7a035c459866b113d126e345869711661bc4663870d0935210e1a2889687e3225c1f8879d03f222dc0f981af0d3e065444f8397078120363bb8bc483f307e4122cb4d113507e6122804b03f213cc29d863f0ede2e74455868b0a862034412c4b9113920363288c0d112e22e43638ae083f307e444f84bf0f361e7c45c80b10e8622bc5e68383070a22743998e9f170a122a0fcc897169a226c19d889d072207e2111c20d0446296444d4245916617b43258717114620b4412879b0f3e22e428886c705ae210c44f8743112e1fc4123824515fe1ebc4068aa6908722cc44b8e6306760d1444e800710e1209644b882506762272412c8b3068a21c4731839981d22eec1cc82e7077d207e36b82ff16a5201e2f98e1f062d1c96020872510c11fde10f86a506fa2baa166c23305991f9608987950e1a1c4a35fc2fd01fe1c4a302c11301fe17cc41245d18026224a054c5670e6e16b435f8c090ba202a46f8837d100d14164c685050ade2c9445342798c0a09e434444ad8cc60f8428a87e481bf12b406f84ca86bf0d7c40546139a6e0c5a1eac2390d0e18921afc35f18da218c19d8e2886bf112c22b845507aa0f5c1af88490a562c2c431833b18790d7e085884d02060d7c41740e387d2038a140cc370c2a2c1430986990fee17c4140481b8d2e34a240cc6430fb6137a40bc113046e355a408c23704621e9a400c7070f0e06f43d347db8d6a1f6c18d47e9821639da346c68d09b51f6e11b87a68ef31d243bc462d8462303a238c47108ea13622f3c1891c7104ee2f3813a8a7314e409d449b893604ea023c04702750a1e143862c8faf39b409d47d1850e3bba19ac28706691f3e6e5813a880b101409d400b801604ea3e1c2871b311ee6723813a8f6b266c09d435986b204ea3d0cb8d02751e56706813a812b0a1c04a478b988604ea3c3c7a1027506f60de813a8a3f0a1c28f4769850e1da23c1c28711ed1de66ea813a800f001c09d476b850e2b5a0c4c28703110ede1db813a8e833c1c09d473f97b604ea2d5c5ab02751ce61438eda8e530a1c77447219c9204ea38dc2871d550a9e153813a8cd719ac09d4713963204ea381c93902750cfe143833e87670ecc09d4701962604ea0d7c1af02751bc660c813a8ddf2dac09d46e9956604ea36dca7d02751b5e52a813a84cf099c09d46bd96c204ea35bcaa102751ad653b813a80e301c409d429f853e04ea139c27302750a8e151813a85370a6c09d429d853a04ea173c2e7027509ee13d813a84f309e409d46af8d5e04ea356c6ad02751ace14386bc80eb01d409d427784ee04ea120c287048108fe143823e80f70a1c03d42eb850e0baa13fc28704fd0abe157813a80ef01dc09d46a98d6a04ea34ac6b702751a1e359813a846308c409d4237846e04ea11dc23b02750ba6174813a8d030e446e489e51505195626586f51845192633983ec8c631cac6cb462987222932310ca810275187629485e28b5718143ca44f389e604ea255c525095509d613a813a895712c468a8a05132e0f4a232c5090a36144427e81eb06822ee44618b6f038b233c46888c9096204c45008d09038a1f2c54f444187a61372160c8790e66004a0bdcb6f02bf234466c88c0818b12ac2d5874108821c543be86cb18a22db423b8c350582187405485d1030e1f6c3e8802102f603143d78c6302bd)) (q (ReplayFast.packedGroup 6 0x126a0cec19d093516462c8849a8b1f163c24d457f8afe126a0ecc1d90935076e0ed849a80e301c424d407580ea126a0c9c19309350406080849a821f043c24d410d821a126a0f4c1e90935078e0f1849a83cb079424d45978b2e126a07ac0f5093503ee07d849a8207040c24d407780ee126a2cac595093516662cc849a82d705ac24d41918322126a0b2c1650935058e0b1849a82cf059c24d47778eee1e921dac77707691e5e3bb87a28b931ddc2e446d98eee1b622e5c7770b95002e3cb800a8f1b1e3400547918f22002a3c7c78f00151e4e3c9800a8b83170400547538f3a002a368c6d100150ea61d4800a87570eac00543a18742002a1cfc39f00150eb61d6800a875f0ebc00545c38b86002a2e2c5c500151b4e369800a872f0e5c005439d873a002a1d3c3a700151d463cd800a8dab1b54005474f8ea2002a3a3c74f00151cae395800a8e5b1cb400547238ea6002a38fc7470015054634881508643077c190411998b6046223bcb6d08ed02a638f80a88dbb0c045bd42478e3a091a2fcc4e312b50ede36e83b6850f14ec143406b801201aa2c5c7230b150f461e885f88b4b1aac2d245018cd22b820dac501036902ee05d88b4861f1444187415b8096056a13fc66704fd0f2e1e587f88143197c050444d8cbe113202bc01d00ad144e39b877e8a1b144c286489d8eae27ba0c5c233031506f618281bc8943105c250489b85fe267244bc53312491b8e29986e2912b17f45f148718f4e2e9a0c0c74903011a262fe8688812715f404943f185f20fc2437c73317090ab6156897e83031aac0c0486d8a5e2372035c0f900d51ee63d38d8c8b7716ec00546458a9a22122dec5930f710ede24d887b0c8a0eda139c2f71d96279419740938f3e024a010c5bd0015003e2b38b651a4e09cc007802118d1156617b831714b228e4083842b104e26dc1008ae2818b156406247db8d8a24fa17ac34511a909ae0c386190f5e09ac17a8c2a89b7136c67887da90c312cc297857b09b5204604e8b4f0c2e1d120f8c53303e106860d0849a83e3017c0f881528337066c24d42358bfe08d453044ef89de126a344c6ad0f290826104868880df14c403745858b0a126a316c62d102213722aec55d093520b617f8e988b07160c24d415b82b61ac4355882c90bf04246f58153106600ac59a485d8b0e2b32429c2570c792136495892310c612c4475461d868a2342117c3f9045d16e62dc861c9097244c6fb890684d309a413587de833f14540cf45f787c20f9c1f485f690870b6469c482f8e121db2416c5890a5e116a412c341104520061a088d08abb05e42ae469d8e6e1a723f8c21f11191e864998339122d1dae47689068ecf1c340148b828ec7030c46147318c0e259c56989e106fa0dec46088bd05f2339c59386e9917e1b3619e88728223044424d469d8d3e2f22332c373178518160258b728ba7251c460406f85ee01bc419458b8812314a035c12900d515ae25885231bad122e1fa88e1059911b619989f283670bdc78c87330365067e0cf801e8857035c0818b510ad2126a210c12311a1031e06388b4836724440d941e783ce126a129c2530c750d764648d6511a1068e0d181b108410d662ab856f09c20416082849a84e71a742b542518096174a005c00b11b509162c5849a831709441398bbc83071bbc6db40678a2203c461a400b80160d0448c400b963a002c51c8e428017236c005835900cd01b613f879e8017272c0c1898f12c6002c46d806d182a1e7a036c8db1396087c005806d13d6060c4c783e10cc61dbc345861480db26cc58d8895084601b2005c96311b627440c1898f1396062c4d982450d2e060c4c789b30a2a272c1f088db0cc62604436801f0cca185424d8557041a294c00542458d4a0d720c5c18b163a14bc722418b91b6272c3318183131e1254050818b08d9060e46d8067030618144d9418391b611b425f842b093609144b188db05ee060c52c8c6d091600c40c480d70ad2090408b820115c62d444de442b91b610ac03646058a623912236c33b126909161ac8b1c801726cc46d8663130221b444a85190d2e11b4122800b093615d406f80be848b26cc46d894b000232940f6c1ed093501b603689348317236c0c189b30c0a31b20c1c9d105ee09144e586f10d9a225428c869f148631b40c580d70ec6060a366ca431c7631b2122c9d10cc6091425f86970d9a126c2ba89e10a2e252c2888519045a2252366c9d10f42002c5e2894b03da1cf43ae85570002269408186e8848b260410f89050d4a32ac12285b70ce218540ca85670ae2157c24d83e1129607b41ff83911b920ef4407824305b21b9c051c26501461272215c345068222542158918817f1a5c2ba80be8cbb0dd4534464d80620902318c79f02b516ce17d8cbe89db0fd4298810b14d613b20c1c183115a03fc7454579896a307a24dc897067622745a6889b030622b41a288710847042c636406f811a01ba20fc6110c1e08ac10b87a887e312cc400427f892a146c21142238e2a31220d7c4b11a5d060e450884310e206bc44f8b4d1136060c41282f90ce20e446e48a83106628e412b8255025a2b6c0f78bad04fe1b5a0d7c41f035e088c45b85670e7a2d3444d876117920dcc24d41af883e15e445c88a107e206ba2bcc825169a226c0c182f7112e0d144388579115e) (ReplayFast.packedGroup 6 0x38d443d442f8ea607cc217474b868223fa39cc4a319291b8e65288fe8cc30dbc46041718ea61c8c17c87910e220d942e085bb096a05c22f3c75303e60e741e045178daa236c49a418d821614bc3a3818d17bd01f6352821f0fee01f2242c753072e0be44b1895307861d2c167446183da040c18e88dd10ea0f040c48af712ce22e2063c0b7018d110605a81ed0ea610ba1d7c6c100150ea61d48275013505d61d7817486d3083457341df8aea3bfa0dbc65b0d2e15d428c851681b7146432d8697036e036c30740b5816a230a0dac6af187906362c38440816b0da407b86631c0211ec76a80b512b2063451489610cc215d4052418d88f6380417b8ed5164e03dc700847b1daa02d417b866312ae06344b088070bce087c0da8533136a25420dac2f7100e1a6c38f8957016a256439684610f1a1e4416a83af03be026c2f180190dc624f42468951036a1b42230c0b50b7612f44d040b585ee008429480b4831b0da44ab857501ee38043318959014b140c230407d890a21b202ac7bd103a015403e80a503191bce1d3870287570dd449b40bf8cc602fa05acae3016a3a7c5048e1f075e0954379833286d3230c1b48e0107561986455895687571d647008ed5020611ec39681e712b603dc3308e330fe2254439c85570a660c740cd81630755256e7008ed512ab11ec4a2c2f7100d0da61b48960925f078444941f983f21d92489ca291a1d135636a874709a923564fd81a0911f1c8c182473b98da24720fccd290eba1a4c1f3873b0e7a07e2026c3a70099209e369800a8f4707b43a98783872e0f02217c3c707820e8436d40cf848a14bc08287f90f06054c0a6819b085e033c57d85e0853b058c14e4783848a14bc08287a28e97170436d43698b2228a4616410f8b2e12c459f8467021e1d2c6778454869f0e0c517809d069e2cca182c30506d11d361cb878e889f15f40f985b881ef03dc22789128d0316ec45940f791aa03dc4c045598b221dc2083c74d1c9e1e0c53840f781ee2724083895d0f3e31b417b8a590c021f4401889450e8615441208201068a223c571845113da104c1c18673179a21aa001c59103da000a2a8c0e90aa21a02083c10712fd0bd60f281a1029606642c28aee820f041c2ac82f5111d156651c878b12a9041e0838559111e0cf449782f70b41156608389ad0ab22614497410791aa0bd4447810b12d903de4bf82f5111e256c08589ad0aea041c07b88271e0217ca4adc95b130b0cec46a4981867624ba4bfc2f5111e2354081896d8676256a4b3c0b7153521d60f9853316ee21d21a9c2f7025a0d4c52c42cf8e461e4c1b18791059e1b524b1c2f904e913ee08888fb048a206429684fa80ef165403b81a092bf1944363893e92b731b449749558be6209a4a5c8db07791f461ce82738e5a09ca3dcc5fb0e330dd45a345fb81d2076c0f486db0bf51a061df83c105ce254a300c3911b0e1a041e086fd138916a63e88178875716740a982411b9e0eb476743a98e460eac2d442758e460ea413a45a982c60d9229cc4b317f9139e48683f508d6238429c82330fae1e543dc885089a71d1c3c844b98a12333a247c39d0e5a1e3a200c4d308022e546ff445f8bfa08cc3ca86010e01055e0ab8223098a1a0c19686a10d220ffa13fc103063909964998373123501a6247806884130c1c182885080a7014c13f41d18daa1b443a382090c8101661ce893903de12e200dc8d9127207bc1ce82df013a19c409f897d05ee3b2c74f832f048609544dd811d0252229400d81071a6a01644e48153043e13f438c86630d3609946558c230c2a028437a845f092a139c02a85a903a124e641982f717b924d63c783c50da60baa48cc39d0ea60f12056c97113e603a448c85db015a2294498c07502020682056c97101ea0c0c0a581a1015a20ca48cc14d1ada2462492c8d914a223644da89c91a6a290c14547198e2a1c641ce8e9f137509d613a8362923303d445249158686245a488ce8f03411e8e27d87f88a4314843d149098b2e1dc239fc1051a0e1cfa482c45f07951bb629186ed12be119a47dc111048a136a27dc2cb0341070626b8da68273005429f80210e5613c427d85290f2607045fb839d027123e6010872b0f190e56010872b072923de64d8515110511062bd852f0216003400b801507ae1102479c8d911e30cec49948eb8a5e042c57e48dd83da0f1a46dc3a1073e026a465c33d126522e60a9814b0a5204f245bc17710f922d620b88ca91671cb41ce879090b32164366c33b0d9922be5b780ae8387148c0e148ad972a20ca2d0c315062e062401881168adb144428489a888cf06bc2d0888480d31a9c2b6806907be119a455cd1d11530bdc2e6466192ba0f8428a86970cc206dc30a830d069224020cec0710339229e38a8c4b0cc61a6c16f8c49018a1a0a14ec19d053a0d82451c105138d228608787a6913f160c52047f9820a0914270436984ee06f40b583688fef155c3fb82448f4b1c8c1d3800a8f4712c423881d48f3b1cfc3d345c98aae23c42cb41c3896206bc44289ab0386341c2e4479b8d82169c3c644f789ee16860e185c8806f01d401b43a58e220e941b2459d80ba04040a944d589aa1b443c686410042104a0bcc1790b39126e0bc85a0822f05e408b411b82f2046a03cc17900f105c60bc817082df05e40b741998332))) (q (q (ReplayFast.packedGroup 6 0x1ebc20e80c107be21441838906817f155c2b381a1020a243202ac055001a006407b8d4b11790156006801b000a006407b805510e61a5c45e892703ca233c4608397027a0ef446482d90551015607b800d003600642b38807061e1a5c48181f8801b02fc1a2801b001a0154449811f8f1617cc14540bf801a236402ac0bf068a006c05f871f000a1d445ce87710fa2006402a811f02f20cec2f988790f1628e422a411f817e1c7c002875100361dc43bc87d106762c5205fc01b000a1d443e880bf01bb0cf445f40bf8be621cc3c580979472208a02bc629103d003602b800d17b9011e413809a801b006c00280190ea21c7c3bc8771080a16f467d855717fa003400a80170f4e0f4c05f8047022a137427e80970b4e22cc19c8b1480af2f7405f805702b2243202bc057017e00645c880050e3e1d442b482c307e622cc2d38096817f006c0028751073222ba02bcbdd0036001402ac75103d20ba402b86da804b385c45e401b800a006402a830b017e006c19d8f1703ee13bc05f80f70032006c1a2865f0d3601540d28b071111006e00c80bf00aa0094002811f06760374499801b19110376002875101b9047e0e58019017e03dc32f869b00aa0094002811f136214442b481db1126039c32a41db803623c208fc0050ea2047a0e5c0bf034a322405f80250daa0d140a441a580aa00a4002417f877a002c04a81bf0f6e066a06ec055004a1b5400280190e3e1dbc19a8b9d10da1dc43e886b30f1e1e341d0839f01ba1eda08fc0190e3e0692016c71f121100a60f28103062e2cac18e82fb048200a4016814b034206642a48aee817f015400c80f7017e23643528807160e1a945258195099d02fe02a80250daa001400c87510e3e1dbc3b88475066a1f4443686b30f1e1e341d0839f0f6e02fc0d280dd97d60bec12c85a4817f22fc2d28bf504fe1b3202ac00501ee037402a817f0cc622bc05f85b7122d02fe3a8871f017e123a02ac0dd004a1b54002801901ee047c0bf81cb11fe1c8c1a288af10ee2d9c17f8a8300aa013466c812d00d1072e33189170f860f920bfc0dd1179047e06e8005117a0d1408f887682871c8c3a640dd81ba03dc11488070d362ba45ee80ed86f22b4a06ec143000a1c7c3a8834106ee201c07b8229004a1b5400c869b08ca20c437b80f101da03744ba8a370c220fdc2f887ad03b6072c0bf832d05b60a620edc1d30499050e0a1815986860fcc1614143800a047e0f288af01c70e7408f40698b8e1c6c3d2405791b6076c08f402581ee398c07b83650286038c00c836914961a6c3258869112625f428e81cf00ae2b9c24a8025041a085c0348ad51a320a3c1fb86df0dce0a1452289490d860a240ac861903620d321b4c01901ee050c1b2869b0c9623647688b07099d07a61df81e9078d0d9600280f70ea21c7c3b7868b0c9e00140a180e30ea21f4437441e983d2236a1aac0fb021a115a0bec56901ce037c46f40e381ee398c0be8143003203dc46c86a51496038a1a5c33b03ed05f60a180050ea21c7c3b7868b003203dc07181a515ce042c1a5414381ee367c73188bc823f1d441e040e386d209fa06cc17d06a9015e38b85ed0cb61a6c28e81cf15ce085c115860f13b60fdc071841f07d6015c06c87f502861f043e2833d023d038e0718b2283b32b2c3218f0b09bd05960ec8165033509364ed87a8823f093408f840a83c70f9c33b41d3892a34643cd86de839b1a5c4cf865b0a3a34a4760869300460f2c0f1849303a6073441d86e6800b0014461430780ea389a0dac69503690016002813f1da906965ce876f0b521dc20bac10318d901561d38174800b21f4700847b05ee069407b8019060e0d9439485690a22198c4a688450d360b7c7318c15195627fc30a83e901be113400287ad104201542cd86ce86cb21f44aa8e00860f21f40face01020631b423d41e3933e175434989051a51067e2e6895682eb05ac1b2413d911e0414298813d0e1e0c1c6818822827b04f45d783a8827b078c1d440c7826235b43e5880902ea0eb42d140bf8d82113205ac5750a22037c05f401980321c7c05a875301ee343c220839d0742236c43a81f50ede1dc404483c70d16155c2c882e910da23e440380c703c2167c0738b511039031e05b8a39018e04f427e85330296067c06b865488831c7c3a983c108821e4c2ec877090eb02d41ce88ae90db1dbc5ce886c833f2314418819f119121b633f86b2903b195446848078cb603da238c47119b91fde6a388fe8f07251c43d4661928e23fa0cec071033a33ac0d0444191d20f02132c34511b1006600c80b50ea6099419e88bf0fa236fa162c52711a109be3308ad284cb0d1400c421d81ce270200cc0b5043a09bc132892f12661d4c1ce81f3078a1cb404a8a63122e0bdc7658e9f065e0b144dd811d013602f405b87830032169c22047838a5e14cc274c9b1124a2632220c153021631e44d84265843a02d4132887310f21d4c1a087d110ed099613280b503e61d4c1e0426581ee09bc10e80b5072e0e741328ced15a5096e09688d704b60c04197426f843a02d43a9844110f21f4413743c383da0f0a230c8330b821c244594441885e02d210ec4e908820c7c05a875301ee0cec43981f3043a11843c1837d1dbe2302220c44109d11ef636a87470da21e3a220c0b501ee110410e8485085e) (ReplayFast.packedGroup 6 0x2b4c146895e800703dc05080030832020410f83451cc619cc5fd80fd182a24bc08781f3067626c449985af021614bc2098973119a217c43587a681fb028400180f70102087c5fd834510fa255c19d810b0e75020646c88c3000610640508005100e03dc34d80fd01261e7c0408335106219cc09a88cf11de16246878c3d0eea0a1c38386fd0a420ab44e1841304a61b6209acddb0852007c6fc820d0b2227a43b840fd81fa000c20c80a1100e03dc34d849501021b7c36086730d9a22fc52c8c6d07da193207ec0fd11b1041e214801f041a09fa07ec8c301fa0284002879f08a20e0c083810f1836230207ec0f70d36201c00287150006376c28d88c3014228e41a488310052204c0e540ab800a201c05580f68103001440380f70d360afa001c081000603f41a2892e81fb03f407b80050006398c04080a10e2a043c4c6833b126606cc49c89bb011a022c09a806f136104d62818320821f00143cf845103d2296463689ed03f200c4324824081fb3b54001833b123a028417b819f000a028404080f70006398c19d891d016a256433882f7043e1c5434d850310aa11342f586c118da0c5470f82010bf2190205ac2f713322b8c12a8e1e8007020405088c3016a232446c88bf11c61e7c0f1860113da000a05ac8d911860204050831f000a07a436640818142001407b80811cc606b419d80b510d225f44c6880d126626ec1128411011219c42918a0708ce153437640b581ee398c05a80fd068a07fa07ec33b035a03dc0028e63124620f448f892b044a070c49440b5835a28e405a82f714b231b4593803104820804571885b135225bc11240b5867606b4491883d123e24ac112852b1252213417d8b26810302040508005100e1c5407b869b1186232445f8a5918da08340c480311046081c10080b515ce2ba433887991d9e10441c180bf96f2190205ac8bf18da296401881b303b610ac468408181022362055c6cb1b8502060408005024602d4055833d111502d619e8828815703dc34d8807000a376c0408123015619ec19e81488103028446180050246201c07b8a39118a20c401481cb0a220204106822b056202d405f40a1800a03dc0878419026a245c48080a10f3e22f410f834517f621dc486833b03e614bc2c480fd11f9028607b8495014222f209ac341026a085c09a80f7000a08a45fd84191186233c0f9852f14f22364496879f0b1213fc2f185e90b96345423481d4826b03dc00287150452201c34d851b092a2ba46ed8a37186e0fdc14283df068612544188c011a32313c3d98d450c31043e0878135122e2404126833b11fa1e7c483834513da21da126c8bd026b0d0409a4217868624ba0d7c095078904d6087833911920d0c49788bf118623643cf89ec821f001407b82171cc60d0441c8903122e241c19d88fd044a24340d6890f021e280425881af08ce148c09a85811a0e265c08a41ad81ee0014731821f100e1c5434d85ad0a122ba468586cb181206b442a422585be03dc10f8005100e1a6c28880c5016a229c4ff8cab0c2a111c28083f701420fa43f086cb17f2300413886091005085e464821718aa22f4002871501ee1a6c1148ae7044a093412c88bf11b20d0c0ff4259919e14c40e288be849b03dc34d800504522b9c40387150b5a14245748d0b0d96302430881ad87ee1bd427281ad1809089607b869b04522b9c1128b890ce20d0c2e8422581ee201c114869b000a144430885f1146e0fa461b8ddb016a2b9c41880c508fa1f7c3fe80e1081a1bdc639836b02be22fa10ecdfb1ba609f210bc3391179020607b869b100e00142888ddb018a0fdc05a8ae9186e11f430580810f1107a63cf81e9020e11420fcc00510da0b543a486d883d31e7c0f98451078e025416383b483c71e7c17b89ed0b41043e291882b021d02fe1b880be8397233c4688b27021612c42928d00817f0bc41c28479017e30a20dbc1030222222207ec4ff125a178c2e58a19026211b425540bf8cf203f205ac5650d4e078a02bc46700362212006c3ff0c3d0016002834500190156088859507fa206200dc5830a9e066a00cc72b0e9e170c3c8400d800a006c02a800d003203dc05a869700ae285c2f98e5f063a2b544f08cf480af06dc28e885700ad02d600c800d00aa006c07b88070d2e2c1c4678111142e38a2002c0050036015407b800d0032072c2b781e90cc602fc43f88290cba21ec391839705f21c0c34b80b51d82222410687e9063502fe331856f0f161a5c58380bf1a6e2c9c4a08723072e1c0c4ca41e9801a00640e5801b00aa03dc40388730ade07e405f81e883f31a5c58341e98f1634dc1c941db919e07366208b2683970064006801b00aa001407b81cb0cc61a5c0e6866306160cec0fb8b0709de22220e6c10304fe07941068ae911aa01c4151894a83970064006801b00aa03dc4038697160e06920ddcddb03f10696439827f1d92233a09ec13f090102fe1ba8d4880af073c2b78727043a073202ac055068a22f41a18055801a006c002801901ee01541a08877017e22bc3968b4911fe1c8c02b40bf827a018e0f285570ace02fc486807100ea041446d819b077a1b6c0dd814d029614c4031413d8cc622341068225042604f20acc0f90212214209ec697133e240c41c86930eba07e46a4881b0e7a24341ed88ff06fe041444787eb0fda)) (q (ReplayFast.packedGroup 6 0x13341a38c49098225a4464809d077a0b6437086c7077a1b6c17b86ef0ce20cbc0c187990266066c0868822813b20c407b86970cb600146ed871506ce155c03c81ed00060e0c5178b4f0c2e0274251819d08e60b142f0409b86161b340fb402381ee376c00180050fd61fb43ec841d0bde30dc64386c50cfa008c0fd4081800601e446c8591015501e601480790102026c1a0890c8137020401480790136000c044879f13623b1c1a2833b111224a411687d48167001407b86c71b0a09846bc40818052233c03cc079010224bc1a28079016502de0028d8101ed02ce04d8003010224bc19e88d90f3e024c05585510ef2163461040ab812606d4364408180f2020204bc00501ee248c4c481311332260c4f98e308103026c0018081012e047c3c581f30f3e17cc0748a3901330cec43140978102000c04b408180f202ac04d8003115e0d0448b879f0731007e07b866301d6001438a851507c2007c06f80990d321f241098080815701e445e8003013629e404fc1f311b21e7c074409b9daa230c700800312a90256077815c8103001407b87df0f5a185c61982e30c3d01e6002889101ed019643881130d1900a604d8065005214bc769402980f203dc34b80051bce026c0328081000600a4700408181ee026c03c83410d2e001439b806500062b4c70080950f0e027c1f880b710e2111426c8cef11361d5c609407981360194700806500f214bc76a407980ca2584001858909b6044c07f80b280cb000c03280ab03e60914297810500fa033a032c09b01ee001400180ab0a5e02f403286970682036c001808111c60194055852f045a01e205ec10b147218b418e407981ee1a5c0028de700f222ba032c003013602ac1a080648103001407b80ab0006020403286971bce02f407b8003015602040328697000a14bc01480db91fe0dd455b40bd81ee000c055808100ca1a5c0028de7000602ac116852f013e22ba032c06502762c9c3cf858911e902061a0809a80f3000c1f8881701021364118827707de02f431082af05d201e205ec00312ca1ae43aa81bc813f000c26d811310e208c41f88277013d02de07b8663000a1b1c573825f1afd02ae5dc809b000602ac1a280b590ee31b42f987e88157111404d409f8006136423882cb055d026e4618003013e026c051c8bd012f1e2c2f98096813703dc04f81f30006026c46c869716de1b5c5e388c0814303e409487f280fb2f7c182807c813f21cc00280030136236407b87370e6207b427d8dc681371e7c2c48cfb036a1dd204ac3ab11f6328c47f4081902e21c203ec1a109c2066c03a816707a5019648b879f0b1233ec63a877480b703dc00287150cb61a5c39b80030bda1b1c6c981a3187100a608584da803b2dd427b84f0800703dc0018081043e0d04719837d06e63bcc1ed8029097e007403e82030a5e1fe200ec029097e001438a80f70102016c05580030fe2087c40384631de632ac34d89ff1bb6398c16f833b182a027c1e583ff003a1f741ab402981ee020410f88070d3600a403e88890852019203ec34501010196014800501ee1a6c403800300fa03f404080ab12f21fc410f846313fe376c73182df1112157c19d847d0fba203c12780a28053001407b869b100e000c03e80fd010202ac3f8821f08c632ac4ff8ddb1c660dcc1be855705be040c0f381a100ca0a5c13887e1088e157c014895680fb02040018807000a03dc4bc87f1043e118c34d8ddb1c660dcc73183410e6e240447f890d1afa10a41a2855f067621dc23e88fd101e0bfc41b883280b7000c04080f7000a398c04a805b068a0cec03e887d10f219c44d7887b056e0e4476787e918d901f607b80030102026c02d8095100e01f204dc05b012a03dc00280811cc6305428e809b13b2220c23386450dd9026e28480810676025402d84fd0006042c04d8f170051026e48e8f0312b1016e04080b5068a22242cf85150142001407b869b0006025407e809b03da02d4087837309fa0204731888310f6104419d82f910f220ac4a1839104aa095c1de88811736043402d80bd063a303c21a40b581420254014809a814303dc0408003100e16da04dc00501ee1a6c001809501fa0204731895706760d14281891d10fa02d44ac409589fa000c04080f7000a398c1a08901090226bc47f8095121a0cec47e867119b2250c54182ff121e095412b81291066142442889531bd5025604083410902240428885150a060cec483890f112e23f2040c00500061cdc40380f70d360204050894706ce2b4c1be84cf106223141f081070abe15c406d887281030014001873701ee028404084bf15a60df41b984ce810302840c488c3000a000c39b88070e2a03dc34d80fd118a20c446788730a32077c1b38ad303da157c2b8837301b6230404080ab098e02dc468819f077a0b6404a86e718660ffc3fe880f081a12745b1809d023a048404d83a3117d02de050800501ee1a6c00180fd11860624467887310620d9c2b8855f01b60f6c040873715a60dcc46081df03da2324293867b082206b44a18391150604dc12b83bd013602dc22141ad83121ba20cfc3830d76185c3c0809d0c35062646180a10006043c1be8028826b040c309410f81ee00146a0800281fb1cdc3ac8bc9101a0222076c3011045028607b800500061cdc07688bc81030014001873701ee) (ReplayFast.packedGroup 6 0x152c0208003016a0d146738dc680cf000c48b8d7b14b1010600f8003088a0b0c45f8991007b285c72f85f3062a0c743f48113067a310201dc01f0076255c0008003000a00f42cb8777118d00f601d80010186230c01dc03b068a00f4020803b09de371a02dc58317dd010602d804103ed016e1a1803a808704fc2224041867a00ee001801f0002001401d804100861d6402d8889002608442cb87330b7a1dcc44586af01620edc5b4405b803e0202021c0030086010601d8003003e001402d87590082222410888790b2e16f43b986af06762da40d283b7197a21da020c05b003e019c020405b80760244414889300b61114048c003003e02440d28dec812302440018095126604ec19b8916812b00ec1a58abb01ed024600f892900af0cec01e403b803e00ec3388057002602060ba806700f311fc48640578076000c021403b8002001401d805700ce01d643c81230155019e2cb800303ca04140d0893100ce0b2c56584df0e0e1e72033c1050b2e14c41cd873f0d19015e00f80419252024400f8889000606dc3c586b5132900ee001801f00760694161803b117e007c000800502460a0c0028001024600f446881e5020a0004002852500ae24442ab80b6807b007c467403b995223c40f2803b01ee007c0008005067624a449581050d2e149402b83670aae244201dc001000a048c1a080c0803f00ec462803b1062010418f801f000a1c5407b80010a22196c062803d0ad2073c0738b231462131459889db0df20fa45b6806717f21dfc1c782bd056a0ae461986e102fa18344c5403d808200ec001803d14b231b407d8e5e80cf001438a80f70002144432d8c4b1892031401d80030f5630cc30c40438002001440685fa808300ec06e801e807b371c00f403b868a007e01d88730076007c03380031c0a22f201dc01f063e00140008511008615a45818079007620a444981ff0582091c25c888a8077007c033800300ea007c0338043000a1c5407b80010a22000c01e800701360204020803b178220e45e781b3109d0206002871501ee0004288865b1896312404a8569098a2c0c06f80c501020cb204dc0030fee1e2c2f98a391455020675d847c807b019c01e403f83de293a00fc01f10e6007c418801f000a1c5407b80010a22196c0218569098a2c0c00180c5007e312462587ab065a30cc341869907fd00fe0018067003e22f43c58d370dd500f603c8080803f01e400f80b31125007e03380050e2a000428880790006007c01e803f10d22f0441e88390e4a0c9433d85f3177e210200fc0010a22010c2b48b03000622bc3c585f31472218c00f835e80cf001438a80f70002144432d80430ad2131458180df00ce03c46ac8e4d16622db41a0809b1062086462488c302be21ca04dc0f70cb6010c1a08001000a1c54288856901e22cc45b68e4d00ce131458180df10622fe410c877f071622fa021c0a30136000c021887d00eb251448040438146026c001804310ee296463685f3046e301a021c0a3013605d441c8903000a1c5407b80010a22196c00180a3013617ec40681e50dae033c6258c490e8601e4062834f077a0b6417486db05ce30cc34188d706a62ea434586990486010c1b68d7f0fde19c412a883307022edc176870910a21dcc03a81010aae06642e781550ef60d42067c0db11fd028e1a088c30682028c43940a590f602c444540a38006026c002834110621c5407b80010a22196c2fd81e5101a1b5c46288c1014a03146248c4b069e0ef416c82e90db60b9c34188d70d16090c6bf8671106609545db870910461dcc03a81010aae0bd4287805d1191026e067800500022dbc0608123013603843a18385179a02ac00180a281c3033c439800316de033c45e80db8f1604d2067cb6f067603060fb891c8167000400280f710f2048c09380ab829219ec44540a58002144407b865b000a03143a1871501c203cc1868c37098617dc140409b80f2224c4998339010101e600080050e6e35f407b4029921e33643a54023853a1b6a000c029000601e40008023068a0d0419d8889121a24a43c5827f046228ea011c029119e000603c8023000207d40008ed30045025e11b810d063500060118079000607b41a28341067607dc04b887700020e441de86db02c60d8414d8a58812f008c1a0800300f20cec0fb80f7068a030434b86630376155c0118341012e20e4481800300f20cec0fb80f7068a030434b80050e6e07b4331871506b602cc35186710155025e07b80230682000c03c833b03ee15441a280c10d2e198c002827f041a10a408182f70f161cdc0f680cf013620cc2ab85db03e2029404b40cf800a32d407b40018052008c1a0800300f20cec0fb80f7068a030434b80050e6e07b44fd8000818315443cf892f02ea245a055c09d0ce6241c42586dd095a035c06081a100ea214204ec1ed0a66225c2ce890f0a060a446e288328137040c17b81a100e220ca040c003023e245a011c8c30046001400180f701021cdc04d88bd177208b4137409b804622ba040c003004622bc04f8551125e1e7c48a40239186020403c81ed000603dc32d86970046040c13f88c51062397c08388c90a660534094812b17c223440cd85570149008e439807903da000c00280810e6e026c07b86970cb60c2c38a851906ce2b4c2ab855f0ae20d2401183b906fe)))) (q (q (q (ReplayFast.packedGroup 6 0x20adc15b000108ee344800084731d9c000422f845e00020c0c1810001003e6fe80008007000c0074235846a000211bc6bf000108ce24480008463000c1e8422b8c0a0002114c56b0001089627680008443122c000421f8b66000210dc3d50001062e0c58000843308ec000421788d60002109c713000108463018000840f1c04000420384420002100c687000107fe11c800083f713cc00041f98f2a00020fac2a70001079e001845c83c708cc0004045808a00020edc439000107562fa8000839b094400041cb8de200020e1cdd7000106f625080008377268c00041b78a7600020dac835000106b63e78000834b239400041a3894a00020cfc63f000100d601a80008097012c0004189884a00020c3c8e10001060e2ad800082fb225400041779a6a00020b8cb450001059e20b800082c7211c000415f8f6200020aec66f000105563978000827720140004137983e000209aca7b000104ce5d0800082571c840004087810e0002093ce830001048654e8000823f2f54000410f944e0002083cd8f000103f6561800081f30fec000408f811e000207bc66b000103ce1d9800081df290c00040eb8f9a0002074cc2f000103863ad800081bb309400040db991e0002067c6ad0001030e35580008183188c00040bd847a000205cc3f9000102de3548000816b1ac400040b38c4a0002055c5ff0001026e2fe8000812b0fd4000406f94b2018e0008a17153900164808917003e12040028063073a179c000869f117a0b7c33882a9120e1cbc2988f170ed23b3c0f2885f10a1018e031852f03e6028442f885104aa250c3304063800222f43b583f5094a14c41ac8920800b01ac48789170ce2207c47f8005073a01bc483850b00c614bc0f98919125a1b6a031c8bd092a2d2408281e500c601dc1de85cf00fa0b642d383af19fd0016000806b103e23fc48b8671082e015429781f3000a028442f841310a208cc1808255031602062d586d90c81015639e880d0f71010e3a9874f0d0100a600082ff0e4600f437980290e2100f6259882c803f007c479403b8002105c31281d107f5007e00f88af007621f402180550216000436a84170d3e065401e893680b7000408588b080ab000402188af003e00ec43e810b0cd601540c6852f10c2015447d80010472105c3a089370f2a18941fd86d10cba09e42ab887080ab1d8c5a4893680870004457801f007621f4021805508661e5c432810b10c214bc12281e70ff232c42f485e30542022c2e5405590ca1d8a021c001007622bc00f887d021608e433588eb0e6e1d8c1d58b46807722bc00f8043007600040858055164e0c7411e869f032a34da02accc5000100ee00086d5082e00ec34f819510f600f40888f17008100ee00086d5082e08e404a872f10f600ec4f08b490d161d4c02a80810fd20bec02d4043800222bc00f84bf0136010c055852f0c0502ae457801f0136010c055897b03ed02ae09180a38002042c25f8a390c06092c18e8525047a2122021c879008621940008737097e044412281ed0496066c0aa80a3110e21ea051c0010a6e059c10d404390f2048c4458873008623b4441409b8002175c0858cc4812b000417c866b07e21c443f48db90eae0b32048c37d168d020600084170c4a10fc1fd81d11ad6135203ec74f0e8e2ff2037c0010daa129439785310d5a1f5c119874f02b2151a033c1f30a5e0414122819b140a01f457d80b90bc1007e00f88ca80b71d3c2dd857b09661552021c0430001007e00f8176808719bc11a883e803f010c00f40558002092c11c86bf0e26015439e865d11a6155c1d8405580021c4c69b86890fca37f4354857b17dd00f600082f90e460c6c2bc871080770004088824b04721afc389803b0e7a234c1d883d30aae10e43ae403b80020444389866b0d7e092c51586891bfa015402d40298fae12d43ca8850803f000420b801f00761b5401488bd007a1a7c1be804100af1d7c39e88c080830e5c0b84029917a3c5c014403b9b62219401e4029800233141538a43169233d200fc33d03ed001600088e1094a10cc3eb40038c0e000600f8003005225ac000800512060d04462400598da285c08985f307910006014891f000600ec43f801f12d60014000812312de149405e8339120500ee014833d123d00a600f8041005200ec49488cf0682007c00187b5121900ee02b802980520104040842318a900a6040804100020014001802900ce01bc01d80070682351c05888d0807700a40008005007613e4531406f800a1c5400f84e30a4a2864199834108320712033c041010200a418f813f0002001438a803b0006207c1a08d47106201ac40388d10a1216b460e83870712204c04a40298006108c00080050052019c003809b00de0244058890e8123001407b8a19080e2ca2037c003084600a4033803b000e026c41c80f70122198c00080050e2a01ac487850900de204c48340298846000400280a30052273448740298006024421180010076138c5a48028814700ec00080050e6e000c211881f0e321fda037c001000a1c54625831f027e00ec20c806f1072243c11185090b5a02564738005000216b4602818709d612bc272406b8a4a2804098806b13e63862048cce7117902065b780410006020419d88af0f160732040c041000622f42f9878b142e208a020cbb9003e) (ReplayFast.packedGroup 6 0x31a046c5670a221a7c45e839d03ca35545e4866501ae140439a88ff0d8233640bf403783ca19c41de82e910662edc1808851017201740808219006d022e0ae831303ca00ac0008715021e26c449c808d0116168c4dd8503064200044d8867102ce16b463c82d1023a1d0c670410f86260794015810f025e14cc2ce812306823324076c67104ce0b9c1748833176e03b2097c10f024f00ac0918567101a17ec1bc8b568247000423f410f8e2a0c4c0158001121a02740158001121a1cdc4068bc90d3e17ea085c67102ce1b4c4294109840e02ca07cc15d02ce243c75187c710d61b0442888150ef903de345869f030503ce02580b50549032e3cf8a711c9e15f406e40c38f3e012c2ac40a38f3e07ea017ca3901de39c401740a18d3e040c51c80ef063a065405e8a2a81330bf407d8212810f035c07380f710f502061a2888080eb07fc13f406d8afe163c2ae816d07c501ae0f6875300c6178a034c0f510a1018e0f687530b82067436d88db0785016e294812f1add008e0b6826705d21aec01140598a8a05e202ac403047e041a026c04b0ee600040b3816308de021a01ec1cb0f16310201dc33b000900d651c810301de00be18e80bd114900b60258b9d0096067c3b8858517f900ae45780ef10b2001451c8099003702f452f401989a205040364013853e0602007c04b0ede1dcc0008167016600bc2378403038206b401583bb0db604bc0a5400581de28e4411812114bd0006002804b0026003c00c801b0002056c3cf804c8037001400c867105ee006c01a4001801e00b462a800500320004025801300d61d4445985c70372022c28b402d80aa003c0168557002601ac01d890f1c5e241a01dc3410aa638bc468402d801e004c01683010606018c4128850805b00140078671003201a200dc04b00590066338804b002612cc2c08cef034a0c0c0318454801f006c00c8005002600f402c805b082601d43df801300ea1b5400780f90216012c26f81d9096a04dc05a803a801f004c085804b02ce12cc2c08cb3034a087c007845480eb059c06181d080d3012c3b980e9016a3aca031c109001d006e002801300361624297812700b2042c6f28870809b01342da405980323152026c0b501862fda00cc005002601343a880190a5e07cc050815a8033001402687510daa004c00c88af00b6042c59382fb08260c74115807480ab00040028013012a14c40ae815502e205f427a851e8033001402687510daa012c00984e30a4a028c02a8059016a030c5e985810b86006450288a30ffe0e840b74059800a012c3b74055809a001402a81670096004c29287510daa03cc0a18309173a120a02ac013000a138c051804d0ea21b54000804b0196241c28d84950cce22f416f86e719fe1a2c360876d11761e32026c0050096106c00dc013007a006c026834102d101360858b2705fa028c18e8123021d00f600984e3014622ba00dc421117d0006002801b01022ec400282010346006c338804b0026059c11b806b039a18c42ab85810b26000405982411ac238bc64b401b800a059c0cb88ae800b018c12c80550026179c0028a6300aa096400d803d008e001201ec39d002601ac36a816705fe00f4391804d150604b403483628037096402a801300b2096402a80050026207c00d836f1a8d006e1ce8013103e01ac36a834111821cf43b08b470aae04140f2801b033601dc61e81bf0da21d1c00540478682174a00dc01303ca041436a874f0b06059400d81a100e2236c02340f3896622740da80fd08a902862dd857b0bc501d60b3863b0fa618da02ac05500c72ec40024055800a298c0028cc900aa1a2c12c8013000a018c6a1806680c720346a185fa80ab0964009806b103e00140b381a303f2104c1a088c100aa0284411830103c6018a029c80d00a500b605a80c31d65004e5dc8075002600b201ac04b006a092a009c671002608cc09e408182ce065c025808101e60c0412a81e30b5614e4677408182ce08040fc81970ce21e9c4288303034901d65dc800480c719c40b380b307a6062c12a808080a713e42fd402d80ea09440258913005a1b540a4402d9712098412f86d502ce032c09e802d068a018a016c18d005a230c0298950805b012c3a8876f005a067c5ce8cfb0d16073c0e98c968197059c0ae8155019606f411a87a7143e069417e8134819705540d1809501ba12cc56581a50062081410480ca84c308040d1823712a217240e642378ea207ea0cbc20103f208dc10d407584b201d445b804b083501d612c8261058601d46f781230c3a012c0b3867b032e0d14090426184b201d40aa8259031a09840b386cd117e248c029c49500a60b7c1ed87e30165098613081ff058509860b3820103f202cc16182378402012c11b877307a6135c35a425f89fa27645be84b1135608a2067c0b309ba1bfc0678f1280cf14bc08282450276019a12ccb6f000909465c48004836b1d5c0da418d8cd2191a00fca0b0165001600f80051152007c002818d00de0bdc1a28b271125063600f800509de0bdc3388251073a3b2c197825504b2042c0bb8129157e115422583b10936063212cc67105ee01bc27781cb02ce094c02083450f05094e17b8f170395094600f800505ee072c43284ee80031004000424f9b120002126c4e70001092e45a80008483117c000423d90ba)) (q (ReplayFast.packedGroup 6 0x1654577805f00f60662026c1e500f2010e04a8531020a085c0e186ff1a6201dc44f870f096a3acc10380ce80670c4c01b88588027026438680ab012e0f62007c2f908b21d5c0b5833f15a9002e382870d01363aca004c2fd01f60c5a000c02b001608cc62a802b06260004005804b00120164009800f00661e7c079804d00a2123c36880430905014609f847f1a8e0d04027c74305de03c41bb81eb031a231441888c90a2a06ac6248a950a82085411381510876075c135857300e5013600080590026003c019879f01e607cc0c6804b11fe013424786d100862ff2026c371000224344838515117a0b7c41c80f3009619c40b387150e86013c02680df00d21db42be8bfd0cea015448784a900a213241ed80b3041a1da425e81a505da1bec11881fd01b20a4a034c2df1072240c34580dd04061b9c29e86c5092209a4107829480ab0004098852913e635b402a404d989220e4481804b0aae15cc2b0876d0d160374101843b0b721b145fc890f0e8a30c45584033831a012c01980150ea222cc2d3847f0a2215a41a08d51119100561bb81eb08fe14442b480f10682231441888c105de00540d582bb06220b8406f8215044e0392019c18d009624344818839117a241c47f82df002a1d44649848e801f004c02c867102ce080405181cd0aae003c091851101e2132c26884a707b606940598303041a2a54075400f839a155c11b8201009a028c3388001121a241c28884951c5e243c098800f0b9e27cc10c85a710a2329c31a894e802700040ae801300d201b40f985330f3e01c402f84a303e210f4019811a80e319c40b38a2f078a0bac12b82c90c7901b6009806902ba0004038806d02162eec05c847f1ab22002036c1eb00b2000423f834111821d0c0ae867102ce0b4403688d1026225c2038c01302e2016402586710002059c4868903107222f447f82df0cd200543a8848f0da222cc3608bfd0a860924101882e802b15a428880c502ad0026005802b062604fc000804b0186079402c80e3002a1c540c6800900f2144403883410aa6231441888c1092a0314177874306d63124625834f077a0b6437286e70d8a1a2c350877307fe155c23b8bff0ef60582038c715031a14440258903107222f448388ff05be031424a8c4918961b9437386c50d422d0c30c82f30aae2cec3fd8e2f081d00260158313001600540f280e30186073400485850b3201c404381e304322092043c2010002059c00780b30a6a100c6d38e7a80e307342ab8201120e2ff47178207001e243a00ac0c303ca038c02c8001002a01a403c807103d60d04460874300db0574338816705a21b74468806d104501c6061800100f2057402c81e50ce2059c01688ff0ea21d0c38a82d1121e03e4036c05d139d016602586710002059c17f8cd907220e9200ac15d02ce0804003816302be08bc45681e3181e01c402f80f505e9004e0b8815d0ce200040b38201014607340b1822f00b22e540d24009839a16642c28201009a07ec338800100120c0c00a8403034a041c06880d3019a0cc448581990c66004a034c67106061da40d2815f097606ea005c02b001601a4036808712c2000404389570aea3c0417b81ca810f05dc17b8671063e00f4043802f06fa15d4056839d1d960cbc12a8129157e1cd43b040ad810e0c7c01e873706fa280a043c001031101b604e802b001601a4036800102ce02b44ab8575016e23dc6528f0103fe021c05fc5751aaa038465640b78002255c2ba80f71dfe0574000895702ce07fc0958183018202dc1ed8bf7170e1d3c4ac84b7049502b603682f70002072c1be82530ea6022434f8d2480db01b404ec265112501b617b8865039501a6015800b02ea00ac005803785ee0c5c18a80ef01f60434040812080173154189802b001600dc0348a6300d20004036808b0bcd01b61bd800108fe03c403f875303e6246417484610db501a648b8001121a15d465288ff1e02207a01bc00b062600ac01b8a63006e1cdc1bd8001140611fa01bc001121a245c2ba89770002243440f86e2801700ac1898001006e01a400587530f4617ec036804709d101b6330891680170c4c015803700d20004036800b09d2022e1bc8a1108fd002e015839d03ca19c400083bd05d21b6c41988d7125a1c2429a85c5001618e4193406d80560c4c0348037000219c44868917011a00ac1ce81e50ce200041de82e705d21b6c4198bb711ae04b449687090602214429a81010b8a052c0058633047101a601b831303ca00ac000867102ce1c54034806d011626c449c898d124a207c05682e9129204c41de874308260e0c19480be81173324000847f06820272036c06914c6049c034c715006e0c4c0f2802b000219c448689031072245c45e89070e6e19b428a806d192201a4487808b05be24fc4a3869f08761f6c36588ff0e8a2e04541408b83ca01a448787370002243438a8c911072240c40f88ff0446022c1de8383102228ba045c5fb03ca19c417382e90db620cc5db892d060221442ed893080d304c429489f31ada01a40a6406d806e241c48b802b117a203447685fa806f0c4c015808b17ba0574085839d03ca000401b80c70ea624642fd87bd05d601b439c40c7806e0d0401b8123148e02760b681e5126203b201bc1e501723c440ae810b073a19c4000890d006e023404e40b98a56) (ReplayFast.packedGroup 6 0x5c288805f039207942b482470ba9002e0018419097e0254298800b002e009c1a080010e2e0714017c0b11181009e000804b15b218a45b38b411a62219c46b8ace802f00044878509117a20e44818651002e001c00fc0010d8e007a007c247024a17542e786e5035210da004c003001207843cf80f30126067c1a28c3c8013000c18980090ea21f4442c40098002000c189804b0012003c42c831f18da296405e811701922b64009834505820292009c001118202c43a188d1179a0e0c437400f86262164636806f01de0d143f440098002000c01386510d8e2e440078c6d00c6036c07780091cb6043416f8039048e1b92007c0010006009c3288b91061626e4009800f0b0a16640fb833b00da30f4460802f043a0d52017c33b00da0c62007c0010d8e0c2c025877301d202d410181f7187a01b400788c08027000c1008099039a004c2ab821b045e0f6c1e984d101ae1ad2013c0950b2e0444771401f848e007616f86e48017025402584b1011e08a439985230b02164c00e800b0a7e1c4408380311ad1005e000890f016223fa001c017000600bc0018bdc802f0274001c017003e009c001842f044a1a7c019875303be0222013c017003e00cc002833b10ca00f200fc017003e000c010c5e7115d007e00b800303e600cc00f88af00f221942ba86d700aa0d04371401f842e025425f80030a6600cc432824d04420dec00f8b570432155c3d381d4802f005c189802100061d4c04480330aea000c3a98f010cba12143e888c1004b0cec48d40218626005c001803300021cdc6c98c3910ca06c40ff8a59137215d46528c9106ce1a3c01081f510f5008607385191972046200bc001000600cc04a81870a5a008420a8025004e005c2c380350aae025408f811301fe093c0ed8764806b0df41ba8485008a2fba00bc7530a5a061c04a81d5168204ec032870b0e1e1c1c25a8137022604cc01a803f093e005a01fc43500c217a201ac0010d0a19fc105848f0f1e0e7c12e4027804e000c0128095006600d42ab8042806b000c2968025006601944328220804f000c2968025012a00cc08f811301fe093c4118221128e3c0443288c10aae2d0402040258002008420a8003030e00cc01280270aae161c5dc8bfd00fa197478088ff04760e5c104827b06c5009e00187530a5a061c04a803303aa2d0409d870b0e0e12d408a80270062110c21a80b311b6127c786878e804b00040108415000600940c38033006a155c2c38b9700021cdc5fe833b0ec22f3447e844906ea0e0c35e88fe806b14b40c3809503aa04ec25a8115004e10d424f845b10ca08ea010c0030a5a061c04a80330962023c11e8557004200d401f80439e0207fc0228a59067605ca01fcc3d0892011201ac0351772000439b808f0aae02545fe833b06ce30e404d88fd0d161a7c2d38d63021100d60478557172e22f2010c52d096208f40c38753072a008439580850a7e236c2694003806a000c017800317b900a60388000800700cc01a8419000601342b78b470e7a2d643c58d370395000e01f80350066106445780430052000c1bd837d06ea243c47f850905fe1b5c0e48bbb13ea16b413a40038682240c487890d0a12000c03f4029812a14c410b802906f60df41ba88ff0dae0bfc5dd818b0d6e056437f40298ade2d5c3968b470eca1cf41a0869f005223fa021c001006622bc45e837b09f21cb41ce8b470e6a1cf446082ff1b92219c1b1403f806a00fc0178bdc807f000401a803308321c5c01f80430366001402689b9067601fc5a380d7165633b2026c37d147203bc3c5835e808714ac01988af00be1ccc09881ef149e1c343e5805d029e035c01880790a2202fa01fc52b044a12c407e88af00be1ccc09887cb007d00d604e83130066094c42c4033809a00cc03a8103006a2cac050403397ba00cc026804300ae0d0403587a30cc101ae021800100d30b7c4af4057800200cc02680430cb214cc02b85fb0ea61cdc00085fb0ea607b43638bcd070630e41de85a705b21b6c372812d091a05340e381930bc1015e02680330086015c1a081f680af00cc026833b0087010c34f88bd06f22adc3d180568087000429981ed008622f44678267004605b417382e90db62304035836f0e7a32f455b88bf0d1628bc46b812d10ce16fc0a682af187206440a2404d80660c4c0268c890002013403480db05be257c3a987d080d31114026c063009a2362031ca5900120482026c06300d20c2c20c81f70d3e21cc41888cf032a230417c804d0ea60e5c16785a700421774468404d80021a7c328804c80d314b412281110275018e18581ff01b6026400980691cb207dc43988cf1182146439e806d00c6155c3b0875d0d16076c070822f07a6035c6f240638ea607b4031806b0bca10c421680c080db362c0004069812a14b4122822109c2228426c404d8e6e364c363895f19221b7c1c5838d05c2098a019c033009a0c2c0ba834b00090136019804d00d201b45ee40718e5a1c8c314406d8a2212fc0f2813f115e017c03683411072243c054872d011901b604588bc80bf1ccc09889cf0a56017c0c7814680d322bc000803303ca17ec406872d073a01661de82e704b61b6a02acb5f1179014645e802316bd010e0f28042809b013400088af03ca01e404a8531020a1bfc698813b113e16740a681530c52))) (q (q (ReplayFast.packedGroup 5 0x1b1c32888bd1192142c2048dcd169618bc1918499117d003600388bd0626234409f8003001a33240078011119e013c0bd401180023324001833314321e843cf844f02b5003e06188d8801b003c006837b118a002e00087370d8e1c5c2898c390ac6349c213800a801b0034007c09f115d003603381f30006233c13382e900b61b6a005c1b10555001e000800700061944457839d0e5a002c0258751046e1e4424785a70d82003c006851b092a346442186e4801f00043288907117a125400e400b915e001c189800b001e00a45318b491a8d003e396839d001200a40238a6280130024000400b80021cb41ce8003122e241c45e88ed005223fc5a4800983ca0162003c0010012002c38e85110d8e19441e68007001e0034000871d0d8e0b5c24a8d231d221b9404186a10d220b843c286191802069c68c400f839a155c00680010a22194436384951aa23a4437285d50b62029c00783410f55003e00082b3056a18aa006c0030aa5001e000871d0d8e144416b8651079a000c41c8907092a348c372800d10ee001c00f88bc800f000436386510006241c24a86e505b207342ab85d5039202bc0038c3a801b00043458003120e125441c86510a22012c3ac850d005a1dcc2ab85990b0a35442ea800d17fa16c400c867507ba186416d81e680130004005871d00060c4c3638651079a003c34e8869131a24940048932801f000438e86c70ca2002c1e6800f14c60004005871d0d8e19441e6800f0626159c02984f916720794011802500a1003e000871d0d8e0b5c3288511000620e448b89070e6e159c6488513009212545b683ff0dca2a143f382b505ba029c172400d892e0042005c079115e0c4c0008003066628642ef834106b90026000871d0d8e0b5c24a8d230dca020c350869105c200343c240038002000c004800b01461e7c29981f301e6003c049801b08a228e44f6819f078e03bc1eb81e90c4e04e405d88da801f002c00480030f3e27b4457400b800200240058225003628e40c480ef0e2e003c63681b308562122007ca39003603bc01d886280170024001804b115e002c3a88237073a123c459800f002a1edc0db401582622264169832a801f07740d7400b8002194400488af0016005c0078027068200544678cd90a222c7c46840278006001c0138341005d009e00181fb040214ac02f81310e66242c386822f0f95003e000800b0ca21c5c00181e500be15b41e7800f00f22f0400f88d1005e16b43dd85770722114a007c0010ada1c5c1e786c70ca204fc0e680070aae009c5e0800f005f000401788d0804f00044d480b11281005e000800b0006240c41c890d117a) (ReplayFast.packedGroup 4 0x1e7c49289b0801f0034001892f000e0024007804b0f3e03cc0498a590ede03bc0cf8c3d017a06ec040400f801a0992005c00300150036001800d00120e743a98273000d0036000800700120bdc0e5895f05be219403140038002001c00482f70006003c1ce872d1d960cbc121811d00263a7c3298011001a141c2c54013801e004c00480070fa2003c3a8809c8027001c00482f70396004c78b800700120bdc0e588ed00c5004e3ac800f000e002417b81cb000614145ac8373005224ea007c001001e00440098d650019004e000800700120bdc399813104da2962008c009000e05dc0018a3901de202a007c001001e004c6b2809d00220054468400f800e002417b81cb0e6e02440074015868a222a009c00311920d1444140118002001c0048a59017a03bc17b804b063e0b043998629157e0d14009400f800e00dc004400d800e006c51c80ef1091002e00384bf0a5e0842004c00710b2002c19d80088017006c51c80ef10c5002600380050dd1001e003800900420c4a004c007001a0c4c00483410002000c1998907122e02bc06588ff0e86000406a8c39121e169c0c2400980020c4c006800700d20d0439b80031206241c057822d11fe00241ba800101aa002a004c001015e000c4838bcd070603545478008801b000438b8003001a)) (q (ReplayFast.packedGroup 2 0x607780030002387a002c00118a9000e76a8001800e002417b81cb00060034007800b002200041ce875308a2249404440018002001c004800f000a004432b82f703961b1c16f8013002a012c2434015801e002c003801301120034008800905ee24940e54013801a003c008800b0006001c00482f70396) (ReplayFast.packedGroup 0 0xa00040028c6d0055))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2483558 : (runProg 6 (evenMask 217) (s2483558,get4 s2483558 0) p2483558).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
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
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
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
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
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
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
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
  intro h28 h32 h56 h58 h60 h64 h84 h94 h122 h188
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2483558 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3651,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u65 Z840 65),Z1758,(R u121 Z2525 121)⟩,⟨⟨(R u7 Z314 7),Z3947,(R u7 Z314 7),(R u7 Z314 7)⟩,(R Z1073 u69 69),(R u37 (R u7 Z1973 7) 37),(R u101 Z2732 101)⟩,⟨⟨Z477,(R Z4019 u32 32),Z477,Z477⟩,(R u121 Z1276 121),Z2225,(R u121 Z2937 121)⟩,⟨⟨Z664,Z4101,Z664,Z664⟩,(R Z1526 u32 32),Z2361,(R (R Z3234 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3824,(R u1 Z44 1),(R u1 Z44 1)⟩,Z878,(R Z1843 u164 164),(R Z2589 u122 122)⟩,⟨⟨(R u7 Z339 7),(R Z3965 u32 32),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1109,Z2050,(R u56 Z2769 56)⟩,⟨⟨Z503,Z4037,Z503,Z503⟩,(R u28 Z1347 28),Z2250,(R u57 Z3012 57)⟩,⟨⟨(R Z704 u94 94),Z4128,(R Z704 u94 94),(R Z704 u94 94)⟩,Z1589,Z2379,(R (R Z3311 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3907,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z913 u84 84),(R u37 Z1875 37),Z2644⟩,⟨⟨Z387,(R Z3983 u84 84),Z387,Z387⟩,(R u7 Z1149 7),Z2122,Z2806⟩,⟨⟨Z557,Z4056,Z557,Z557⟩,(R u60 (R u28 Z1409 28) 60),(R Z2299 u173 173),(R u57 Z3117 57)⟩,⟨⟨(R u71 Z748 71),Z4148,(R u71 Z748 71),(R u71 Z748 71)⟩,(R (R Z1655 u92 92) u94 94),Z2418,Z3382⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3927,(R Z188 u84 84),(R Z188 u84 84)⟩,(R u28 Z972 28),(R u37 Z1909 37),(R u60 Z2661 60)⟩,⟨⟨Z450,Z4001,Z450,Z450⟩,(R u56 Z1198 56),(R Z2169 u122 122),(R (R (R u56 Z2881 56) u64 64) u184 184)⟩,⟨⟨(R Z621 u5 5),(R Z4077 u32 32),(R Z621 u5 5),(R Z621 u5 5)⟩,(R Z1494 u94 94),Z2336,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z794,Z1726,Z2483,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3666,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u65 Z849 65),Z1773,Z2547⟩,⟨⟨(R u71 Z319 71),Z3951,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1077,(R u101 (R u71 Z1999 71) 101),Z2748⟩,⟨⟨Z481,Z4023,Z481,Z481⟩,Z1282,(R u60 Z2229 60),(R u121 Z2941 121)⟩,⟨⟨(R Z678 u142 142),Z4106,(R Z678 u142 142),(R Z678 u142 142)⟩,Z1569,Z2367,Z3246⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3895,(R u65 Z64 65),(R u65 Z64 65)⟩,Z882,Z1850,(R Z2615 u179 179)⟩,⟨⟨(R u7 Z343 7),Z3969,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1123 u94 94),(R u57 Z2067 57),Z2778⟩,⟨⟨Z522,Z4041,Z522,Z522⟩,Z1384,Z2256,(R u121 Z3036 121)⟩,⟨⟨(R u7 Z714 7),Z4132,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1594,Z2383,Z3317⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3912,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z926,(R u101 Z1889 101),(R u56 Z2648 56)⟩,⟨⟨(R u65 Z418 65),(R Z3987 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u71 Z1165 71),(R (R Z2138 u58 58) u170 170),(R u56 Z2813 56)⟩,⟨⟨Z576,Z4063,Z576,Z576⟩,Z1448,(R u101 Z2311 101),(R u121 Z3136 121)⟩,⟨⟨Z758,Z4156,Z758,Z758⟩,Z1659,Z2432,Z3390⟩⟩,⟨⟨⟨Z267,Z3935,Z267,Z267⟩,Z1028,(R u101 Z1932 101),(R u60 (R u56 Z2665 56) 60)⟩,⟨⟨Z455,Z4005,Z455,Z455⟩,Z1222,(R Z2194 u171 171),(R u57 Z2919 57)⟩,⟨⟨Z632,Z4084,Z632,Z632⟩,(R Z1498 u94 94),Z2342,Z3187⟩,⟨Z798,Z1732,Z2487,Z3551⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3696,(R u65 Z26 65),(R u65 Z26 65)⟩,Z866,Z1799,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u71 Z327 71),Z3955,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1094,(R u56 Z2023 56),(R u56 Z2757 56)⟩,⟨⟨Z485,Z4027,Z485,Z485⟩,(R (R Z1313 u58 58) u154 154),(R u60 Z2235 60),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z683,Z4114,Z683,Z683⟩,Z1580,Z2371,Z3260⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3899 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,Z895,Z1861,Z2624⟩,⟨⟨(R u71 Z363 71),Z3973,(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z1128 u94 94),(R u121 Z2093 121),Z2796⟩,⟨⟨Z529,Z4045,Z529,Z529⟩,(R Z1391 u92 92),Z2264,(R u121 Z3040 121)⟩,⟨⟨(R u7 Z725 7),Z4138,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1603,Z2392,Z3322⟩⟩,⟨⟨⟨Z160,Z3916,Z160,Z160⟩,Z954,(R u101 Z1895 101),(R u60 (R u56 Z2652 56) 60)⟩,⟨⟨(R u65 Z428 65),(R Z3991 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,(R u71 Z1172 71),(R (R Z2143 u58 58) u170 170),Z2843⟩,⟨⟨(R Z597 u92 92),(R Z4067 u32 32),(R Z597 u92 92),(R Z597 u92 92)⟩,(R Z1470 u157 157),(R u101 Z2320 101),(R u121 Z3143 121)⟩,⟨⟨Z773,Z4167,Z773,Z773⟩,(R u37 (R u1 Z1678 1) 37),(R (R Z2458 u64 64) u176 176),Z3443⟩⟩,⟨⟨⟨Z287,Z3939,Z287,Z287⟩,(R Z1049 u5 5),(R u101 Z1937 101),(R (R (R Z2698 u84 84) u120 120) u124 124)⟩,⟨⟨Z459,Z4009,Z459,Z459⟩,(R u57 Z1248 57),Z2217,(R u57 Z2924 57)⟩,⟨⟨(R Z647 u69 69),Z4088,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1508,Z2346,(R (R Z3207 u94 94) u122 122)⟩,⟨Z802,Z1750,(R u57 Z2497 57),Z3610⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3774,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z873,Z1818,Z2580⟩,⟨⟨(R u71 Z332 71),Z3961,(R u71 Z332 71),(R u71 Z332 71)⟩,(R Z1102 u150 150),(R u56 Z2030 56),(R u56 Z2765 56)⟩,⟨⟨Z490,Z4033,Z490,Z490⟩,(R (R Z1338 u92 92) u122 122),(R u60 Z2239 60),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨(R Z699 u94 94),Z4119,(R Z699 u94 94),(R Z699 u94 94)⟩,Z1584,Z2375,Z3293⟩⟩,⟨⟨⟨Z88,Z3903,Z88,Z88⟩,Z908,Z1868,Z2639⟩,⟨⟨(R u71 Z367 71),Z3979,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u7 Z1143 7),(R u121 Z2106 121),(R Z2800 u120 120)⟩,⟨⟨Z540,Z4052,Z540,Z540⟩,(R u60 (R u28 Z1398 28) 60),(R Z2274 u124 124),(R u57 Z3110 57)⟩,⟨⟨(R u71 Z740 71),Z4142,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1642,Z2409,Z3328⟩⟩,⟨⟨⟨Z178,Z3922,Z178,Z178⟩,(R Z964 u84 84),(R u101 Z1901 101),(R u60 Z2656 60)⟩,⟨⟨Z441,(R Z3997 u84 84),Z441,Z441⟩,Z1182,(R Z2164 u122 122),(R Z2856 u120 120)⟩,⟨⟨Z605,(R Z4071 u32 32),Z605,Z605⟩,Z1487,Z2330,Z3158⟩,⟨Z785,(R u101 (R u65 Z1704 65) 101),Z2465,Z3491⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3943,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1056,(R u101 Z1941 101),(R u37 Z2716 37)⟩,⟨⟨Z470,Z4015,Z470,Z470⟩,(R u121 Z1268 121),Z2221,(R u57 Z2928 57)⟩,⟨⟨Z652,Z4093,Z652,Z652⟩,Z1518,Z2353,Z3229⟩,⟨Z811,Z1754,Z2511,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3661,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u65 Z843 65),Z1760,(R u121 Z2529 121)⟩,⟨⟨(R u7 Z315 7),Z3948,(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z1074 u69 69),(R u37 (R u7 Z1974 7) 37),(R u101 Z2734 101)⟩,⟨⟨Z478,Z4020,Z478,Z478⟩,(R u121 Z1277 121),(R u60 Z2226 60),(R u121 Z2938 121)⟩,⟨⟨Z668,Z4102,Z668,Z668⟩,Z1553,Z2362,(R (R Z3235 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3854,(R u1 Z45 1),(R u1 Z45 1)⟩,Z879,(R Z1844 u164 164),(R Z2591 u122 122)⟩,⟨⟨(R u7 Z340 7),Z3966,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1114,Z2055,Z2770⟩,⟨⟨Z512,Z4038,Z512,Z512⟩,Z1358,Z2251,(R u57 Z3013 57)⟩,⟨⟨Z705,Z4129,Z705,Z705⟩,Z1590,Z2380,(R (R Z3312 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3908,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z917,(R u37 Z1879 37),Z2645⟩,⟨⟨(R u1 Z389 1),(R (R Z3984 u32 32) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u71 Z1158 71),Z2126,(R u56 Z2807 56)⟩,⟨⟨(R Z568 u140 140),Z4058,(R Z568 u140 140),(R Z568 u140 140)⟩,(R u60 (R u28 Z1410 28) 60),(R u101 Z2304 101),(R u57 Z3118 57)⟩,⟨⟨(R u71 Z749 71),Z4151,(R u71 Z749 71),(R u71 Z749 71)⟩,(R Z1656 u94 94),Z2420,Z3384⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3928,(R Z190 u84 84),(R Z190 u84 84)⟩,(R u28 Z981 28),(R u37 Z1910 37),(R u60 Z2662 60)⟩,⟨⟨Z451,(R Z4002 u32 32),Z451,Z451⟩,(R u56 Z1201 56),Z2170,(R (R u56 Z2882 56) u184 184)⟩,⟨⟨Z628,(R Z4078 u32 32),Z628,Z628⟩,(R Z1495 u94 94),Z2339,(R (R Z3183 u58 58) u190 190)⟩,⟨Z795,Z1727,Z2484,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3668,(R u65 Z22 65),(R u65 Z22 65)⟩,Z859,Z1787,Z2551⟩,⟨⟨(R u71 Z320 71),Z3952,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1083,(R u101 (R u71 Z2000 71) 101),Z2753⟩,⟨⟨Z482,Z4024,Z482,Z482⟩,Z1288,(R u60 Z2231 60),(R u121 Z2942 121)⟩,⟨⟨Z679,Z4108,Z679,Z679⟩,Z1571,Z2368,Z3251⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3896,(R u65 Z65 65),(R u65 Z65 65)⟩,Z883,Z1854,(R Z2616 u179 179)⟩,⟨⟨(R u7 Z344 7),Z3970,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1124 u94 94),(R u57 Z2070 57),Z2784⟩,⟨⟨Z523,Z4042,Z523,Z523⟩,(R Z1388 u92 92),Z2258,(R u121 Z3037 121)⟩,⟨⟨(R u7 Z720 7),Z4133,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1595,Z2385,Z3318⟩⟩,⟨⟨⟨Z141,Z3913,Z141,Z141⟩,Z935,(R u101 Z1890 101),(R u60 Z2649 60)⟩,⟨⟨(R u65 Z421 65),(R Z3988 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,(R u71 Z1167 71),(R (R Z2140 u58 58) u170 170),(R u56 Z2815 56)⟩,⟨⟨(R Z593 u92 92),Z4064,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1450,(R u101 Z2313 101),(R u121 Z3137 121)⟩,⟨⟨Z762,Z4157,Z762,Z762⟩,(R u37 (R u1 Z1666 1) 37),Z2434,Z3424⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3936,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1032,(R u101 Z1933 101),(R u56 Z2666 56)⟩,⟨⟨Z456,Z4006,Z456,Z456⟩,(R (R Z1231 u84 84) u120 120),(R Z2195 u171 171),(R u57 Z2921 57)⟩,⟨⟨Z635,Z4085,Z635,Z635⟩,Z1505,Z2343,Z3192⟩,⟨Z799,Z1734,Z2488,Z3601⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3746,(R u65 Z31 65),(R u65 Z31 65)⟩,Z868,Z1813,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u71 Z328 71),Z3958,(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1097 u150 150),(R u56 Z2025 56),Z2758⟩,⟨⟨Z486,Z4028,Z486,Z486⟩,Z1322,Z2236,Z2999⟩,⟨⟨Z685,Z4115,Z685,Z685⟩,Z1581,Z2372,Z3261⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3900 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,Z897,Z1865,Z2627⟩,⟨⟨(R u71 Z364 71),Z3974,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u7 Z1135 7),(R u121 Z2096 121),Z2797⟩,⟨⟨Z531,Z4048,Z531,Z531⟩,(R Z1392 u92 92),Z2267,(R u121 Z3041 121)⟩,⟨⟨(R u71 Z733 71),Z4139,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1604,Z2394,Z3324⟩⟩,⟨⟨⟨Z161,Z3919,Z161,Z161⟩,Z956,(R u101 Z1896 101),(R u56 Z2653 56)⟩,⟨⟨(R u65 Z431 65),(R Z3992 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,(R u71 Z1174 71),Z2148,Z2850⟩,⟨⟨(R Z598 u92 92),(R Z4068 u32 32),(R Z598 u92 92),(R Z598 u92 92)⟩,(R Z1471 u157 157),(R u101 Z2322 101),(R u121 Z3144 121)⟩,⟨Z776,(R u101 (R u65 Z1692 65) 101),(R (R Z2460 u64 64) u176 176),Z3449⟩⟩,⟨⟨⟨Z288,(R Z3940 u84 84),Z288,Z288⟩,Z1050,(R u101 Z1938 101),(R (R (R Z2699 u84 84) u120 120) u124 124)⟩,⟨⟨Z460,Z4010,Z460,Z460⟩,(R u57 Z1253 57),Z2218,(R u57 Z2925 57)⟩,⟨⟨(R Z649 u69 69),Z4090,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1509,Z2347,(R (R Z3209 u94 94) u122 122)⟩,⟨Z803,Z1751,(R u57 Z2499 57),Z3613⟩⟩⟩,⟨⟨⟨⟨Z35,Z3810,Z35,Z35⟩,Z875,Z1819,Z2583⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3962,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1103,(R u56 Z2031 56),(R u56 Z2766 56)⟩,⟨⟨Z491,Z4034,Z491,Z491⟩,(R (R Z1339 u94 94) u122 122),(R u60 Z2240 60),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨(R Z701 u94 94),Z4120,(R Z701 u94 94),(R Z701 u94 94)⟩,Z1585,Z2376,Z3294⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3904,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z909,Z1869,Z2641⟩,⟨⟨(R u71 Z368 71),(R Z3980 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u7 Z1145 7),(R u121 Z2109 121),(R Z2801 u120 120)⟩,⟨⟨Z541,Z4053,Z541,Z541⟩,(R u60 (R u28 Z1403 28) 60),(R Z2275 u124 124),(R u57 Z3111 57)⟩,⟨⟨(R u71 Z742 71),Z4145,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1652,Z2411,Z3351⟩⟩,⟨⟨⟨Z180,Z3923,Z180,Z180⟩,(R Z966 u84 84),(R u101 (R Z1904 u69 69) 101),(R u60 (R u56 Z2658 56) 60)⟩,⟨⟨Z444,(R Z3998 u84 84),Z444,Z444⟩,(R u56 Z1186 56),(R Z2166 u122 122),(R u56 Z2862 56)⟩,⟨⟨Z609,(R Z4072 u32 32),Z609,Z609⟩,Z1489,Z2332,Z3178⟩,⟨Z787,Z1712,Z2473,Z3498⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3944,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1058,Z1957,(R u37 Z2719 37)⟩,⟨⟨Z472,Z4016,Z472,Z472⟩,(R u121 Z1270 121),Z2222,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨Z653,Z4094,Z653,Z653⟩,Z1519,Z2356,Z3231⟩,⟨(R u1 Z817 1),Z1755,(R u121 Z2516 121),Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3663,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u65 Z845 65),Z1761,(R u121 Z2532 121)⟩,⟨⟨(R u7 Z316 7),Z3949,(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z1075 u69 69),(R u101 (R u71 Z1988 71) 101),(R u101 Z2736 101)⟩,⟨⟨Z479,Z4021,Z479,Z479⟩,(R u121 Z1279 121),Z2227,(R u121 Z2939 121)⟩,⟨⟨Z671,Z4103,Z671,Z671⟩,Z1566,Z2365,(R (R Z3236 u64 64) u191 191)⟩⟩,⟨⟨⟨(R Z61 u130 130),Z3866,(R Z61 u130 130),(R Z61 u130 130)⟩,Z880,Z1846,(R Z2592 u122 122)⟩,⟨⟨(R u7 Z341 7),Z3967,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1115,(R Z2060 u120 120),Z2771⟩,⟨⟨Z514,Z4039,Z514,Z514⟩,(R Z1367 u155 155),Z2253,(R u57 Z3014 57)⟩,⟨⟨(R u7 Z710 7),Z4130,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1591,Z2381,(R (R Z3315 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3909 u32 32),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z921,(R u37 Z1880 37),Z2646⟩,⟨⟨(R u1 Z392 1),(R Z3985 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u71 Z1161 71),Z2128,(R u56 Z2808 56)⟩,⟨⟨Z573,Z4059,Z573,Z573⟩,(R u60 (R u28 Z1414 28) 60),(R u101 Z2307 101),(R u57 Z3124 57)⟩,⟨⟨(R u71 Z751 71),Z4152,(R u71 Z751 71),(R u71 Z751 71)⟩,(R Z1657 u92 92),Z2427,Z3385⟩⟩,⟨⟨⟨Z247,Z3929,Z247,Z247⟩,(R Z993 u148 148),(R u37 Z1913 37),Z2663⟩,⟨⟨Z452,Z4003,Z452,Z452⟩,(R Z1203 u32 32),(R Z2191 u171 171),(R (R (R u56 Z2884 56) u64 64) u184 184)⟩,⟨⟨Z629,Z4080,Z629,Z629⟩,(R Z1496 u94 94),Z2340,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z796,Z1728,Z2485,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3670,(R u65 Z23 65),(R u65 Z23 65)⟩,Z864,Z1788,Z2560⟩,⟨⟨(R u71 Z321 71),Z3953,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1087,Z2011,(R u56 Z2754 56)⟩,⟨⟨Z483,Z4025,Z483,Z483⟩,(R u28 Z1302 28),(R u60 Z2233 60),(R u121 Z2943 121)⟩,⟨⟨Z680,Z4112,Z680,Z680⟩,Z1572,Z2369,Z3258⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3897,(R u65 Z67 65),(R u65 Z67 65)⟩,Z884,Z1855,(R Z2618 u179 179)⟩,⟨⟨(R u71 Z361 71),Z3971,(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z1126 u94 94),(R u57 Z2074 57),Z2786⟩,⟨⟨Z525,Z4043,Z525,Z525⟩,(R Z1389 u92 92),Z2260,(R u121 Z3038 121)⟩,⟨⟨(R u7 Z722 7),Z4134,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1597,Z2388,Z3319⟩⟩,⟨⟨⟨Z156,Z3914,Z156,Z156⟩,Z938,(R u101 Z1891 101),Z2650⟩,⟨⟨(R u65 Z422 65),(R Z3989 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,(R u71 Z1169 71),(R (R Z2141 u58 58) u170 170),Z2817⟩,⟨⟨(R Z595 u92 92),(R Z4065 u32 32),(R Z595 u92 92),(R Z595 u92 92)⟩,(R Z1468 u157 157),(R u101 Z2316 101),(R u121 Z3138 121)⟩,⟨⟨Z765,Z4160,Z765,Z765⟩,(R u37 (R u1 Z1672 1) 37),Z2435,Z3425⟩⟩,⟨⟨⟨Z284,Z3937,Z284,Z284⟩,Z1041,(R u101 Z1934 101),(R u60 Z2667 60)⟩,⟨⟨Z457,Z4007,Z457,Z457⟩,Z1235,Z2197,(R u57 Z2922 57)⟩,⟨⟨Z637,Z4086,Z637,Z637⟩,Z1506,Z2344,(R Z3205 u122 122)⟩,⟨Z800,Z1735,(R u57 Z2490 57),Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3754,(R u65 Z32 65),(R u65 Z32 65)⟩,Z869,Z1814,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u71 Z330 71),Z3959,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1098 u150 150),(R u56 Z2028 56),Z2760⟩,⟨⟨Z487,Z4029,Z487,Z487⟩,(R (R (R Z1336 u92 92) u94 94) u122 122),(R u60 Z2237 60),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z691,Z4116,Z691,Z691⟩,Z1582,Z2373,Z3262⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3901,(R u65 Z71 65),(R u65 Z71 65)⟩,Z899,Z1866,Z2630⟩,⟨⟨(R u71 Z365 71),Z3975,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u7 Z1137 7),(R u121 Z2100 121),Z2798⟩,⟨⟨Z535,Z4049,Z535,Z535⟩,Z1393,(R Z2270 u124 124),Z3105⟩,⟨⟨(R u71 Z736 71),Z4140,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1605,Z2401,Z3325⟩⟩,⟨⟨⟨Z163,Z3920,Z163,Z163⟩,Z958,(R u101 Z1898 101),(R u56 Z2654 56)⟩,⟨⟨Z436,(R Z3993 u84 84),Z436,Z436⟩,(R u71 Z1175 71),Z2156,(R Z2853 u120 120)⟩,⟨⟨Z599,(R Z4069 u32 32),Z599,Z599⟩,(R Z1472 u157 157),Z2325,(R u121 Z3149 121)⟩,⟨(R Z779 u32 32),(R u101 (R u65 Z1698 65) 101),(R (R Z2461 u64 64) u176 176),Z3469⟩⟩,⟨⟨⟨Z290,Z3941,Z290,Z290⟩,Z1051,(R u101 Z1939 101),Z2700⟩,⟨⟨Z467,Z4011,Z467,Z467⟩,(R u57 Z1254 57),Z2219,(R u57 Z2926 57)⟩,⟨⟨(R Z650 u69 69),Z4091,(R Z650 u69 69),(R Z650 u69 69)⟩,Z1510,Z2348,(R (R Z3210 u94 94) u122 122)⟩,⟨Z804,Z1752,(R u57 Z2503 57),Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3820,(R u1 Z39 1),(R u1 Z39 1)⟩,Z876,(R Z1839 u164 164),Z2586⟩,⟨⟨Z334,Z3963,Z334,Z334⟩,Z1105,Z2033,(R u56 Z2767 56)⟩,⟨⟨Z493,(R Z4035 u32 32),Z493,Z493⟩,(R (R (R Z1340 u92 92) u94 94) u122 122),(R u60 Z2242 60),(R u57 Z3010 57)⟩,⟨⟨(R Z702 u94 94),Z4121,(R Z702 u94 94),(R Z702 u94 94)⟩,Z1586,Z2377,Z3300⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3905,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z910,Z1870,Z2642⟩,⟨⟨(R u71 Z370 71),(R Z3981 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,(R u7 Z1146 7),Z2112,(R Z2802 u120 120)⟩,⟨⟨Z545,Z4054,Z545,Z545⟩,(R u60 (R u28 Z1404 28) 60),Z2276,(R u57 Z3112 57)⟩,⟨⟨(R u71 Z745 71),Z4146,(R u71 Z745 71),(R u71 Z745 71)⟩,(R (R Z1653 u92 92) u94 94),Z2414,Z3352⟩⟩,⟨⟨⟨Z182,Z3924,Z182,Z182⟩,(R Z968 u84 84),Z1905,(R u56 Z2659 56)⟩,⟨⟨Z446,Z3999,Z446,Z446⟩,(R u56 Z1189 56),(R Z2167 u122 122),(R u56 Z2869 56)⟩,⟨⟨Z611,(R Z4073 u32 32),Z611,Z611⟩,Z1490,Z2333,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z790,Z1723,Z2477,Z3500⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z3945 u32 32),(R u7 Z305 7),(R u7 Z305 7)⟩,Z1067,(R u37 (R u7 Z1962 7) 37),(R Z2722 u181 181)⟩,⟨⟨Z473,Z4017,Z473,Z473⟩,(R u121 Z1271 121),Z2223,(R u121 Z2935 121)⟩,⟨⟨Z657,Z4099,Z657,Z657⟩,Z1520,Z2358,(R (R Z3232 u64 64) u191 191)⟩,⟨(R u1 Z830 1),Z1756,(R u121 Z2519 121),Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3665,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u65 Z847 65),Z1765,Z2541⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3950,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1076,(R u101 (R u71 Z1997 71) 101),(R u101 Z2742 101)⟩,⟨⟨Z480,Z4022,Z480,Z480⟩,(R u121 Z1280 121),Z2228,(R u121 Z2940 121)⟩,⟨⟨(R Z675 u142 142),Z4105,(R Z675 u142 142),(R Z675 u142 142)⟩,Z1568,Z2366,Z3240⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3868,(R u65 Z63 65),(R u65 Z63 65)⟩,Z881,Z1847,Z2594⟩,⟨⟨(R u7 Z342 7),Z3968,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1121,Z2064,Z2772⟩,⟨⟨Z519,Z4040,Z519,Z519⟩,Z1381,Z2254,(R u57 Z3015 57)⟩,⟨⟨(R u7 Z713 7),Z4131,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1592,Z2382,(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3910 u32 32),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z924,(R u37 (R Z1888 u5 5) 37),Z2647⟩,⟨⟨(R u65 Z415 65),(R Z3986 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u71 Z1163 71),Z2135,(R u56 Z2811 56)⟩,⟨⟨Z574,Z4060,Z574,Z574⟩,Z1447,(R u101 Z2310 101),(R u121 Z3132 121)⟩,⟨⟨Z754,Z4153,Z754,Z754⟩,(R (R Z1658 u92 92) u94 94),Z2430,Z3386⟩⟩,⟨⟨⟨Z264,Z3930,Z264,Z264⟩,Z1023,(R Z1931 u166 166),(R u60 (R u56 Z2664 56) 60)⟩,⟨⟨Z453,Z4004,Z453,Z453⟩,Z1210,(R Z2193 u171 171),(R (R (R u56 Z2885 56) u64 64) u184 184)⟩,⟨⟨Z631,Z4083,Z631,Z631⟩,(R Z1497 u94 94),Z2341,Z3186⟩,⟨Z797,Z1729,Z2486,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3690,(R u65 Z25 65),(R u65 Z25 65)⟩,Z865,Z1791,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u71 Z322 71),Z3954,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1091,Z2022,(R u56 Z2755 56)⟩,⟨⟨Z484,Z4026,Z484,Z484⟩,Z1305,Z2234,(R u121 Z2944 121)⟩,⟨⟨Z682,Z4113,Z682,Z682⟩,(R Z1574 u32 32),Z2370,Z3259⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3898,(R u65 Z68 65),(R u65 Z68 65)⟩,Z885,Z1857,(R Z2619 u179 179)⟩,⟨⟨(R u71 Z362 71),Z3972,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1127 u94 94),(R u57 Z2080 57),Z2788⟩,⟨⟨Z526,Z4044,Z526,Z526⟩,(R Z1390 u92 92),Z2262,(R u121 Z3039 121)⟩,⟨⟨(R u7 Z723 7),Z4135,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1598,Z2389,Z3321⟩⟩,⟨⟨⟨Z157,Z3915,Z157,Z157⟩,Z943,(R u101 Z1892 101),Z2651⟩,⟨⟨(R u65 Z424 65),(R Z3990 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u71 Z1171 71),(R (R Z2142 u58 58) u170 170),Z2832⟩,⟨⟨(R Z596 u92 92),(R Z4066 u32 32),(R Z596 u92 92),(R Z596 u92 92)⟩,(R Z1469 u157 157),(R u101 Z2317 101),(R u121 Z3142 121)⟩,⟨⟨Z771,Z4161,Z771,Z771⟩,(R u37 (R u1 Z1677 1) 37),(R (R Z2456 u64 64) u176 176),Z3427⟩⟩,⟨⟨⟨Z285,Z3938,Z285,Z285⟩,(R Z1046 u5 5),(R u101 Z1936 101),Z2676⟩,⟨⟨Z458,Z4008,Z458,Z458⟩,(R u57 Z1242 57),Z2211,(R u57 Z2923 57)⟩,⟨⟨(R Z646 u69 69),Z4087,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1507,Z2345,(R (R Z3206 u94 94) u122 122)⟩,⟨Z801,Z1749,(R u57 Z2493 57),Z3604⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3756,(R u65 Z33 65),(R u65 Z33 65)⟩,Z871,Z1817,Z2573⟩,⟨⟨(R u71 Z331 71),(R Z3960 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1099 u150 150),Z2029,(R u56 Z2764 56)⟩,⟨⟨Z488,Z4032,Z488,Z488⟩,(R (R (R Z1337 u92 92) u94 94) u122 122),Z2238,(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z696,Z4117,Z696,Z696⟩,Z1583,Z2374,Z3263⟩⟩,⟨⟨⟨Z87,Z3902,Z87,Z87⟩,Z907,Z1867,Z2633⟩,⟨⟨(R u71 Z366 71),Z3978,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u7 Z1139 7),(R u121 Z2102 121),Z2799⟩,⟨⟨Z538,(R Z4050 u32 32),Z538,Z538⟩,(R u28 Z1396 28),(R Z2272 u124 124),(R u57 Z3106 57)⟩,⟨⟨(R u71 Z739 71),Z4141,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1640,Z2404,Z3327⟩⟩,⟨⟨⟨Z164,Z3921,Z164,Z164⟩,Z961,(R u101 Z1899 101),(R u60 Z2655 60)⟩,⟨⟨Z440,(R Z3994 u84 84),Z440,Z440⟩,Z1177,Z2161,(R Z2855 u120 120)⟩,⟨⟨Z602,(R Z4070 u32 32),Z602,Z602⟩,(R Z1473 u157 157),Z2329,(R u121 Z3150 121)⟩,⟨(R Z783 u32 32),(R u101 (R u65 Z1703 65) 101),Z2464,Z3472⟩⟩,⟨⟨⟨Z293,Z3942,Z293,Z293⟩,Z1054,(R u101 Z1940 101),(R u37 Z2710 37)⟩,⟨⟨Z469,Z4012,Z469,Z469⟩,(R u121 Z1265 121),Z2220,(R u57 Z2927 57)⟩,⟨⟨(R Z651 u69 69),Z4092,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1517,Z2349,Z3211⟩,⟨Z806,Z1753,(R u57 Z2506 57),Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3823,(R u1 Z43 1),(R u1 Z43 1)⟩,Z877,(R Z1842 u164 164),(R Z2588 u122 122)⟩,⟨⟨(R u7 Z338 7),Z3964,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1108,Z2048,(R u56 Z2768 56)⟩,⟨⟨Z497,Z4036,Z497,Z497⟩,Z1341,(R u60 Z2243 60),(R u57 Z3011 57)⟩,⟨⟨(R Z703 u94 94),Z4122,(R Z703 u94 94),(R Z703 u94 94)⟩,Z1588,Z2378,Z3306⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3906,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z911 u84 84),(R u37 Z1873 37),Z2643⟩,⟨⟨Z386,(R Z3982 u84 84),Z386,Z386⟩,(R u7 Z1148 7),Z2117,(R Z2805 u120 120)⟩,⟨⟨Z546,Z4055,Z546,Z546⟩,(R u28 Z1408 28),(R u37 Z2278 37),(R u57 Z3116 57)⟩,⟨⟨(R u71 Z746 71),Z4147,(R u71 Z746 71),(R u71 Z746 71)⟩,(R (R Z1654 u92 92) u94 94),Z2415,Z3372⟩⟩,⟨⟨⟨Z185,Z3926,Z185,Z185⟩,Z971,(R u37 Z1906 37),(R u56 Z2660 56)⟩,⟨⟨Z447,Z4000,Z447,Z447⟩,(R u56 Z1195 56),(R Z2168 u122 122),(R (R (R u56 Z2880 56) u64 64) u184 184)⟩,⟨⟨(R Z620 u5 5),(R Z4074 u32 32),(R Z620 u5 5),(R Z620 u5 5)⟩,Z1493,Z2335,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z791,Z1724,Z2482,Z3506⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3946,(R u7 Z306 7),(R u7 Z306 7)⟩,(R Z1072 u69 69),(R u37 (R u7 Z1971 7) 37),(R u101 Z2729 101)⟩,⟨⟨Z476,Z4018,Z476,Z476⟩,(R u121 Z1274 121),Z2224,(R u121 Z2936 121)⟩,⟨⟨Z663,Z4100,Z663,Z663⟩,(R Z1521 u32 32),Z2359,(R (R Z3233 u64 64) u191 191)⟩,⟨(R Z833 u145 145),Z1757,(R u121 Z2523 121),Z3645⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2483558 ok2483558)
