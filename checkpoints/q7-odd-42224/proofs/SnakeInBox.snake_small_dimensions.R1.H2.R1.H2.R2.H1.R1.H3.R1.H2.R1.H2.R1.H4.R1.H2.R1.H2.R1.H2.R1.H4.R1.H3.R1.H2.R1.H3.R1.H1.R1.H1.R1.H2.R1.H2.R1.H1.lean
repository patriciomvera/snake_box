import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2272157 : Store4 := (node (node (node (node (node (lf 286739) (lf 8707709976289488437388) (lf 119311374549144) (lf 3211591)) (node (lf 1253525) (lf 12752191638) (lf 9445746396616225063072) (lf 1253525)) (node (lf 8117414157133615890572) (lf 140200686117039) (lf 69826438324327) (lf 8117414157133615890572)) (node (lf 3615787041520735256611) (lf 15705260236) (lf 572024230805094462) (lf 3615787041520735256611))) (node (node (lf 11342585993) (lf 12819226791) (lf 6241755165) (lf 3178845)) (node (lf 18143619751945) (lf 12953526425) (lf 61029808365607) (lf 18143619751945)) (node (lf 14966579355) (lf 292768064666468384) (lf 62129856946257) (lf 14966579355)) (node (lf 11745435815) (lf 62127843418185) (lf 141304291786976) (lf 11745435815))) (node (node (lf 253969) (lf 62125695672337) (lf 69825364418591) (lf 105563317338136)) (node (lf 32437673631771) (lf 35738222026797) (lf 131957033582792) (lf 32437673631771)) (node (lf 53330676293661) (lf 9445602263833815416992) (lf 141303419314385) (lf 53330676293661)) (node (lf 97318121824393) (lf 712787) (lf 3195149) (lf 97318121824393))) (node (node (lf 10805715081) (lf 106114751766673) (lf 53332622934048) (lf 1753174)) (node (lf 33537319477269) (lf 35738356244511) (lf 7315742765) (lf 33537319477269)) (node (lf 106113677893777) (lf 43985364631620) (lf 1040503) (lf 106113677893777)) (node (lf 128655344124075) (lf 531476438915366982) (lf 3227943) (lf 128655344124075)))) (node (node (node (lf 1351817) (lf 7449485359) (lf 6107586587) (lf 3162443)) (node (lf 47830433718291) (lf 1515577) (lf 7181492323) (lf 47830433718291)) (node (lf 6375612447) (lf 17114325179) (lf 13503584177088541573166) (lf 6375612447)) (node (lf 3020202019) (lf 7315529805) (lf 4686022498755334094910) (lf 3020202019))) (node (node (lf 110511187435657) (lf 1450033) (lf 123160135155868) (lf 3318163)) (node (lf 252219172996694024) (lf 34638710399027) (lf 531485236082032678) (lf 252219172996694024)) (node (lf 1318945) (lf 106115691421857) (lf 62129789829168) (lf 1318945)) (node (lf 126455515512999) (lf 62128917192777) (lf 3187075) (lf 126455515512999))) (node (node (lf 1302673) (lf 62126769446929) (lf 140202833862875) (lf 1277980)) (node (lf 50031738707987) (lf 1423171021246398492) (lf 1925227) (lf 50031738707987)) (node (lf 53330676293649) (lf 1630279) (lf 9445818463007429755056) (lf 53330676293649)) (node (lf 8560118009301034123400) (lf 6107586579) (lf 3244303) (lf 8560118009301034123400))) (node (node (lf 7674638256168252833928) (lf 132504104607913) (lf 123710025212113) (lf 2080894)) (node (lf 2213753419977885646860) (lf 69823216705583) (lf 7315497005) (lf 2213753419977885646860)) (node (lf 123705863905425) (lf 8560262142083443769540) (lf 8523800663) (lf 123705863905425)) (node (lf 59926672416805) (lf 122610110881943) (lf 3244331) (lf 59926672416805)))) (node (node (node (lf 882795696851353736) (lf 7449468967) (lf 14967070875) (lf 3293515)) (node (lf 10671562903) (lf 3825541145) (lf 6644342821) (lf 10671562903)) (node (lf 4228112407) (lf 9371810785588751483038) (lf 140203907735783) (lf 4228112407)) (node (lf 1384613) (lf 7315628109) (lf 140754603065534) (lf 1384613))) (node (node (lf 1207006483456327693) (lf 35737416622121) (lf 53332690034775) (lf 3211631)) (node (lf 119307280507017) (lf 4501284810151336230938) (lf 130857454854310) (lf 119307280507017)) (node (lf 35736342749209) (lf 141300197744801) (lf 132507192107241) (lf 35736342749209)) (node (lf 26940786663433) (lf 12396716465226405969936) (lf 3285391) (lf 26940786663433))) (node (node (lf 1187857) (lf 106114751783085) (lf 140202699579551) (lf 117659287601196)) (node (lf 102815008792731) (lf 12685107373) (lf 7449960491) (lf 102815008792731)) (node (lf 106113677910173) (lf 179227241136199) (lf 974899) (lf 106113677910173)) (node (lf 32438613270563) (lf 6241689621) (lf 3211543) (lf 32438613270563))) (node (node (lf 3422740499) (lf 3959840803) (lf 141302345474265) (lf 3422740499)) (node (lf 88521223397517) (lf 11732696719070832476190) (lf 130307833036972) (lf 88521223397517)) (node (lf 8265006124671624773784) (lf 8560262142083443753096) (lf 8523833403) (lf 8265006124671624773784)) (node (lf 3984712917445207425036) (lf 118761685827734) (lf 3178813) (lf 3984712917445207425036)))) (node (node (node (lf 1188972293469110281) (lf 12819243183) (lf 6241869853) (lf 3244369)) (node (lf 1253401) (lf 12953526441) (lf 6577225764) (lf 1253401)) (node (lf 10805829783) (lf 35738356162593) (lf 1080995317913796782) (lf 10805829783)) (node (lf 56627600613411) (lf 14832738445) (lf 141304358904033) (lf 56627600613411))) (node (node (lf 95118293082253) (lf 26941055115281) (lf 53332690001951) (lf 3252619)) (node (lf 7969822186296669536392) (lf 104466222637226) (lf 132506789404873) (lf 7969822186296669536392)) (node (lf 35736342732825) (lf 9445602264933595545776) (lf 132507192074417) (lf 35736342732825)) (node (lf 216195324652584968) (lf 132506252353737) (lf 3211529) (lf 216195324652584968))) (node (node (lf 3288604689) (lf 132504104607919) (lf 53332690051153) (lf 109964048269376)) (node (lf 1286173) (lf 12953559197) (lf 16040943787) (lf 1286173)) (node (lf 123708011454623) (lf 15436792007) (lf 811091) (lf 123708011454623)) (node (lf 10994736881380318601250) (lf 50583038361620) (lf 3277083) (lf 10994736881380318601250))) (node (node (lf 1946329107) (lf 103366442385556) (lf 8302034753247350751392) (lf 1946329107)) (node (lf 6936696433977169445004) (lf 140200686117051) (lf 62129856929839) (lf 6936696433977169445004)) (node (lf 2885984291) (lf 181426532859980) (lf 69827243663455) (lf 2885984291)) (node (lf 8707709976289488486564) (lf 119311441666201) (lf 3326269) (lf 8707709976289488486564))))) (node (node (node (node (lf 17314365458) (lf 1433647) (lf 1794139) (lf 3227975)) (node (lf 1286293) (lf 12349390998) (lf 843875) (lf 1286293)) (node (lf 1302559) (lf 140200686117023) (lf 69826438324271) (lf 1302559)) (node (lf 1351717) (lf 1679437) (lf 572024230804963390) (lf 1351717))) (node (node (lf 11342651529) (lf 16040452263) (lf 12839366271999406604316) (lf 3277149)) (node (lf 144128933447761928) (lf 12416524441) (lf 531485236082262086) (lf 144128933447761928)) (node (lf 12819095703) (lf 292768064398032928) (lf 62129856716849) (lf 12819095703)) (node (lf 127005338443943) (lf 62128917192781) (lf 141304291786944) (lf 127005338443943))) (node (node (lf 385041) (lf 35737416572945) (lf 12913153249393756520478) (lf 1245208)) (node (lf 32437539397651) (lf 35738222026781) (lf 131957033582760) (lf 32437539397651)) (node (lf 35736342700049) (lf 1613893) (lf 9445818464107210014928) (lf 35736342700049)) (node (lf 6789194545579406164104) (lf 745555) (lf 3244301) (lf 6789194545579406164104))) (node (node (lf 11879587985) (lf 132504104607917) (lf 53332622835744) (lf 1835104)) (node (lf 51129505521685) (lf 69823350956091) (lf 7584194637) (lf 51129505521685)) (node (lf 123705863938193) (lf 40136872591368) (lf 974951) (lf 123705863938193)) (node (lf 1417261) (lf 531476438915366934) (lf 3309863) (lf 1417261)))) (node (node (node (lf 1613961) (lf 4228243499) (lf 4501428942933745877018) (lf 3195211)) (node (lf 47830836387863) (lf 35737953443865) (lf 6913024035) (lf 47830836387863)) (node (lf 2080595991) (lf 140200551866543) (lf 13503584176538450182190) (lf 2080595991)) (node (lf 3020234789) (lf 5436448781) (lf 141304358756543) (lf 3020234789))) (node (node (lf 110512261177481) (lf 26941189365801) (lf 121510666272924) (lf 3342687)) (node (lf 252219172996677640) (lf 67624193466427) (lf 131407277777063) (lf 252219172996677640)) (node (lf 18144022470681) (lf 141300197744829) (lf 508967238280806448) (lf 18144022470681)) (node (lf 1384489) (lf 53331750363153) (lf 3195139) (lf 1384489))) (node (node (lf 1433745) (lf 91880723694654925561987088) (lf 140202833862871) (lf 94569274638376)) (node (lf 10404224882845128286226) (lf 1423172670715166748) (lf 7449976939) (lf 10404224882845128286226)) (node (lf 87046200935750735069642768) (lf 56630687899719) (lf 1007735) (lf 87046200935750735069642768)) (node (lf 8560118009301034107016) (lf 6241804357) (lf 3260687) (lf 8560118009301034107016))) (node (node (lf 1543675923) (lf 132503030800529) (lf 141302345490653) (lf 1543675923)) (node (lf 3394345040695296950284) (lf 69823216705567) (lf 13429734148749316948012) (lf 3394345040695296950284)) (node (lf 123708011454617) (lf 7969930299079227113608) (lf 7986798679) (lf 123708011454617)) (node (lf 59927477755949) (lf 122609976533143) (lf 3309867) (lf 59927477755949)))) (node (node (node (lf 1122313) (lf 7449600047) (lf 1810525) (lf 3342667)) (node (lf 14429659287) (lf 1581241) (lf 7315431461) (lf 14429659287)) (node (lf 6375596055) (lf 1581121) (lf 132507192058031) (lf 6375596055)) (node (lf 1417381) (lf 14832771277) (lf 140754602934462) (lf 1417381))) (node (node (lf 1207006484530069517) (lf 62125695688745) (lf 69825498701915) (lf 3285391)) (node (lf 119309428072601) (lf 4501284810151336165402) (lf 127558852591782) (lf 119309428072601)) (node (lf 53328528793625) (lf 141300197728433) (lf 141303419363565) (lf 53328528793625)) (node (lf 26940786647049) (lf 12396716473473078755344) (lf 3326211) (lf 26940786647049))) (node (node (lf 2214731785) (lf 132503030849709) (lf 1008928926708973726) (lf 123156845821996)) (node (lf 120409073885339) (lf 12685107357) (lf 7181459499) (lf 120409073885339)) (node (lf 123705863954589) (lf 127008023060679) (lf 1007715) (lf 123705863954589)) (node (lf 58827831861283) (lf 6174687300) (lf 3227927) (lf 58827831861283))) (node (node (lf 3025491222364862709779) (lf 3959840787) (lf 123709890896033) (lf 3025491222364862709779)) (node (lf 121506572230797) (lf 12953575611) (lf 1957999) (lf 121506572230797)) (node (lf 8265006124671624741008) (lf 745549) (lf 8255266875) (lf 8265006124671624741008)) (node (lf 3984766962290204639244) (lf 122060220711062) (lf 3195197) (lf 3984766962290204639244)))) (node (node (node (lf 1188989885655154697) (lf 11745452199) (lf 6510321741) (lf 3260753)) (node (lf 18143619768341) (lf 12953526425) (lf 7248314404) (lf 18143619768341)) (node (lf 12819112095) (lf 2398355985748246003744) (lf 1144046262788374702) (lf 12819112095)) (node (lf 56628003282983) (lf 15906480269) (lf 141304358904001) (lf 56628003282983))) (node (node (lf 112710479126669) (lf 62125695672361) (lf 69825498701855) (lf 3187075)) (node (lf 7969822190145161576584) (lf 104466222637210) (lf 132506789404841) (lf 7969822190145161576584)) (node (lf 53328528777241) (lf 9445602264933595545760) (lf 141303419363537) (lf 53328528777241)) (node (lf 252224121671548936) (lf 123709085524113) (lf 3227913) (lf 252224121671548936))) (node (node (lf 5436088337) (lf 106114751766697) (lf 53332690051105) (lf 117660629778496)) (node (lf 18143888236565) (lf 12684992669) (lf 1941613) (lf 18143888236565)) (node (lf 88521223381137) (lf 1646665) (lf 811059) (lf 88521223381137)) (node (lf 102816082665643) (lf 6174572564) (lf 3178785) (lf 102816082665643))) (node (node (lf 1946361877) (lf 12819161239) (lf 9445746397716005191840) (lf 1946361877)) (node (lf 8117414157133615939732) (lf 12953575599) (lf 69826572574823) (lf 8117414157133615939732)) (node (lf 2886000675) (lf 1794253) (lf 69827243532351) (lf 2886000675)) (node (lf 8707655931444491223180) (lf 123709622395033) (lf 3277119) (lf 8707655931444491223180))))) (node (node (node (node (lf 1155209) (lf 3288719399) (lf 6376104027) (lf 3260743)) (node (lf 1237015) (lf 104465954029718) (lf 876643) (lf 1237015)) (node (lf 2214846487) (lf 12819325103) (lf 69826438291503) (lf 2214846487)) (node (lf 24741763391523) (lf 5436448837) (lf 572024230268092478) (lf 24741763391523))) (node (node (lf 13490266249) (lf 16040583343) (lf 123709890977949) (lf 3211615)) (node (lf 252219172996694036) (lf 106115288604825) (lf 531485236082262054) (lf 252219172996694036)) (node (lf 14966579351) (lf 292766964886405152) (lf 62129722499121) (lf 14966579351)) (node (lf 15503532199) (lf 53331750395921) (lf 1157564758318907584) (lf 15503532199))) (node (node (lf 385055) (lf 62126769446953) (lf 12913288357932669026334) (lf 94568469331996)) (node (lf 50031738724379) (lf 33539064438813) (lf 128108541313192) (lf 50031738724379)) (node (lf 53328528744465) (lf 598085) (lf 9445818464107209818288) (lf 53328528744465)) (node (lf 8560118009301034123428) (lf 679955) (lf 3162383) (lf 8560118009301034123428))) (node (node (lf 14027071633) (lf 132503030833297) (lf 53332488618016) (lf 1884262)) (node (lf 51131384602653) (lf 69823350956079) (lf 7584194605) (lf 51131384602653)) (node (lf 123708011454621) (lf 43985364631560) (lf 974935) (lf 123708011454621)) (node (lf 59926403964965) (lf 531472590289027094) (lf 3326247) (lf 59926403964965)))) (node (node (node (lf 1220749) (lf 7449468971) (lf 14967087323) (lf 3244363)) (node (lf 1252017190694215698) (lf 4362543145) (lf 7181459491) (lf 1252017190694215698)) (node (lf 4228112411) (lf 17114325167) (lf 132507192090855) (lf 4228112411)) (node (lf 11611218085) (lf 6241755205) (lf 140203773386943) (lf 11611218085))) (node (node (lf 110512261243017) (lf 35737416622125) (lf 123160135041180) (lf 3178861)) (node (lf 88520954929289) (lf 2287666513556575436826) (lf 131407143297191) (lf 88520954929289)) (node (lf 35736342749213) (lf 141300197744825) (lf 62129789599792) (lf 35736342749213)) (node (lf 26940786663461) (lf 62128917192721) (lf 3227907) (lf 26940786663461))) (node (node (lf 1433759) (lf 91882494582086001678942224) (lf 140202833862815) (lf 105564391079976)) (node (lf 10404368998033204142098) (lf 12953559227) (lf 7315742763) (lf 10404368998033204142098)) (node (lf 87046201075363972919820304) (lf 179226167279687) (lf 974947) (lf 87046201075363972919820304)) (node (lf 1400875) (lf 6241804309) (lf 3293455) (lf 1400875))) (node (node (lf 1812111379) (lf 132504104607889) (lf 123710025212065) (lf 1812111379)) (node (lf 3394471143134332141588) (lf 11732417495893935505438) (lf 132507057873069) (lf 3394471143134332141588)) (node (lf 123708011454609) (lf 8560226109437932765320) (lf 8523833451) (lf 123708011454609)) (node (lf 59927477723173) (lf 122060287959238) (lf 3178801) (lf 59927477723173)))) (node (node (node (lf 22541666230281) (lf 4058562945784431853606) (lf 6510321755) (lf 3178833)) (node (lf 14429708439) (lf 1515689) (lf 7248560196) (lf 14429708439)) (node (lf 6375858207) (lf 35738356260913) (lf 140203907735727) (lf 6375858207)) (node (lf 1368103) (lf 15906480325) (lf 1153061708313116862) (lf 1368103))) (node (node (lf 10537279629) (lf 62126769446959) (lf 53332690034719) (lf 3309935)) (node (lf 6789122479188201341064) (lf 4501275802401721630746) (lf 1071984270166769830) (lf 6789122479188201341064)) (node (lf 53330676293663) (lf 141300197695665) (lf 141303419363561) (lf 53330676293663)) (node (lf 2066251531580122365960) (lf 132506252353741) (lf 3350935) (lf 2066251531580122365960))) (node (node (lf 3288473609) (lf 106114751783081) (lf 1144036915530088606) (lf 1409068)) (node (lf 119857371906203) (lf 103916399599773) (lf 16040960235) (lf 119857371906203)) (node (lf 106113677910169) (lf 14362935495) (lf 1007699) (lf 106113677910169)) (node (lf 10994736874783114616866) (lf 6174687252) (lf 3277079) (lf 10994736874783114616866))) (node (node (lf 1220629) (lf 1515685) (lf 141302345474209) (lf 1220629)) (node (lf 121508719730837) (lf 106115691405487) (lf 62129856929895) (lf 121508719730837)) (node (lf 8265006124671490523280) (lf 876621) (lf 8255135803) (lf 8265006124671490523280)) (node (lf 130304812884109) (lf 123709622509769) (lf 3244349) (lf 130304812884109)))) (node (node (node (lf 1188989886728896521) (lf 12819226795) (lf 6510321693) (lf 3293521)) (node (lf 13745439023113) (lf 12416524441) (lf 1892455) (lf 13745439023113)) (node (lf 10671579287) (lf 292768064666533936) (lf 1144045712696983726) (lf 10671579287)) (node (lf 1324083581899038754) (lf 1712209) (lf 141304358772929) (lf 1324083581899038754))) (node (node (lf 11611119757) (lf 35737416605713) (lf 69825364451415) (lf 3219847)) (node (lf 7969822190145161560200) (lf 103366643761306) (lf 128108608430249) (lf 7969822190145161560200)) (node (lf 35736342732817) (lf 9445602264933595480224) (lf 141303419363505) (lf 35736342732817)) (node (lf 252227970163589128) (lf 132505178546321) (lf 3293449) (lf 252227970163589128))) (node (node (lf 5436219409) (lf 97318390276241) (lf 53332555735073) (lf 1572928)) (node (lf 18143888236557) (lf 1564735) (lf 7584194667) (lf 18143888236557)) (node (lf 106113677893785) (lf 44535120453641) (lf 679987) (lf 106113677893785)) (node (lf 129205167038635) (lf 1761367) (lf 3326241) (lf 129205167038635))) (node (node (lf 10537345173) (lf 104465954029718) (lf 9445746397716005126304) (lf 10537345173)) (node (lf 8117414157133615939724) (lf 12953575583) (lf 62129856897071) (lf 8117414157133615939724)) (node (lf 3422871587) (lf 1925325) (lf 69826438225983) (lf 3422871587)) (node (lf 8707709976289488486540) (lf 123159866687688) (lf 3309887) (lf 8707709976289488486540))))) (node (node (node (node (lf 1220745) (lf 4228259887) (lf 6376087579) (lf 3342663)) (node (lf 17044108140563) (lf 12752044182) (lf 811043) (lf 17044108140563)) (node (lf 4228128799) (lf 12819325087) (lf 13503521126143666995246) (lf 4228128799)) (node (lf 2751766563) (lf 6241787981) (lf 572022031244836926) (lf 2751766563))) (node (node (lf 92919001391241) (lf 8781505959783715651750) (lf 123709890863261) (lf 3277151)) (node (lf 252215324504653832) (lf 1531963) (lf 531481387455791142) (lf 252215324504653832)) (node (lf 14966841503) (lf 106115691421873) (lf 62129789829200) (lf 14966841503)) (node (lf 15503581351) (lf 62127843418129) (lf 141303352131776) (lf 15503581351))) (node (node (lf 148437157003280) (lf 62125695639569) (lf 12913288357382577635358) (lf 105563585773596)) (node (lf 50031738740763) (lf 35738221912093) (lf 131957033337000) (lf 50031738740763)) (node (lf 53330676293657) (lf 630853) (lf 9445818464106941382832) (lf 53330676293657)) (node (lf 8560118005452542083208) (lf 5839151123) (lf 3211535) (lf 8560118005452542083208))) (node (node (lf 14027202705) (lf 106114751733905) (lf 123710025212121) (lf 1966192)) (node (lf 51131384569877) (lf 69823350956063) (lf 62129722466349) (lf 51131384569877)) (node (lf 106113677861009) (lf 43985364615176) (lf 8523800679) (lf 106113677861009)) (node (lf 33538393350181) (lf 531476438915268630) (lf 3195179) (lf 33538393350181)))) (node (node (node (lf 1613989) (lf 4228243495) (lf 14832853147) (lf 3260747)) (node (lf 1252047977422446610) (lf 4362543129) (lf 7315677253) (lf 1252047977422446610)) (node (lf 6375596059) (lf 17114325151) (lf 140203907735787) (lf 6375596059)) (node (lf 11611218085) (lf 7315497029) (lf 140754603065566) (lf 11611218085))) (node (node (lf 1155085) (lf 62125695688749) (lf 1826911) (lf 3309933)) (node (lf 119307817394327) (lf 4501284810151336230954) (lf 130857454854342) (lf 119307817394327)) (node (lf 53328528793629) (lf 141300197744817) (lf 62129655382064) (lf 53328528793629)) (node (lf 22542605918217) (lf 12396644407632368042000) (lf 3252619) (lf 22542605918217))) (node (node (lf 11678236816) (lf 97318524526761) (lf 140202699612375) (lf 1376296)) (node (lf 10404369013426501148690) (lf 106115557187757) (lf 7449960547) (lf 10404369013426501148690)) (node (lf 88521357631641) (lf 179227241021511) (lf 974931) (lf 88521357631641)) (node (lf 32438747504683) (lf 5570600981) (lf 3326223) (lf 32438747504683))) (node (node (lf 1812127763) (lf 8855234388183685070992) (lf 141302345490641) (lf 1812127763)) (node (lf 3394471143134332092428) (lf 11732696719620923834398) (lf 132507057627309) (lf 3394471143134332092428)) (node (lf 8264866511433774596240) (lf 8560262142083443769480) (lf 8523833435) (lf 8264866511433774596240)) (node (lf 2213825486369090469900) (lf 999917878962077846) (lf 3309873) (lf 2213825486369090469900)))) (node (node (node (lf 40134926082057) (lf 11879702695) (lf 53332555816989) (lf 3211601)) (node (lf 117658348617879) (lf 1515673) (lf 7248560164) (lf 117658348617879)) (node (lf 3468267126628559306774) (lf 35738356260897) (lf 140203773485287) (lf 3468267126628559306774)) (node (lf 25841275035683) (lf 15906611405) (lf 140203706269886) (lf 25841275035683))) (node (node (lf 11611021453) (lf 35737416605737) (lf 69825498701911) (lf 3342703)) (node (lf 7969822190145161576596) (lf 4501284809600976371738) (lf 130857387475110) (lf 7969822190145161576596)) (node (lf 18143888220177) (lf 7121298999747529801888) (lf 132507192074449) (lf 18143888220177)) (node (lf 252227970163589156) (lf 123709085556881) (lf 3178761) (lf 252227970163589156))) (node (node (lf 5435957257) (lf 132503030849705) (lf 1843297) (lf 1523770)) (node (lf 119859250970779) (lf 12953559213) (lf 15906726059) (lf 119859250970779)) (node (lf 123705863954585) (lf 15436677319) (lf 1007667) (lf 123705863954585)) (node (lf 10994736881380318609451) (lf 5503483924) (lf 3195163) (lf 10994736881380318609451))) (node (node (lf 1677893651) (lf 1515669) (lf 9445746397716005191888) (lf 1677893651)) (node (lf 121508719730829) (lf 106115691405471) (lf 69826572574827) (lf 121508719730829)) (node (lf 2617548835) (lf 876635) (lf 2089087) (lf 2617548835)) (node (lf 6936768500368374268044) (lf 123709622509721) (lf 3277117) (lf 6936768500368374268044)))) (node (node (node (lf 10268844169) (lf 16040452267) (lf 53332555702301) (lf 3342673)) (node (lf 18143619768329) (lf 12953526441) (lf 61029808365639) (lf 18143619768329)) (node (lf 12819095707) (lf 292768064666533920) (lf 1974385) (lf 12819095707)) (node (lf 1324114368627269666) (lf 53331750395977) (lf 141303419248833) (lf 1324114368627269666))) (node (node (lf 112711552966797) (lf 62126769446957) (lf 69825364451359) (lf 92369177608216)) (node (lf 1269787) (lf 1548349) (lf 132506789159081) (lf 1269787)) (node (lf 53328528777233) (lf 9445602264933327044768) (lf 132507191877809) (lf 53328528777233)) (node (lf 252227970163572744) (lf 132506252353681) (lf 3178765) (lf 252227970163572744))) (node (node (lf 10805715085) (lf 132503030833321) (lf 53332622934096) (lf 1638472)) (node (lf 51129237069845) (lf 35738356244527) (lf 62129722712109) (lf 51129237069845)) (node (lf 123705863938201) (lf 44535120437257) (lf 549504032302579762) (lf 123705863938201)) (node (lf 128654538801323) (lf 52232641372183) (lf 3211559) (lf 128654538801323))) (node (node (lf 10537345173) (lf 12752191654) (lf 9445746397715736690848) (lf 10537345173)) (node (lf 8117414155484147122316) (lf 17114341567) (lf 69826572574767) (lf 8117414155484147122316)) (node (lf 6644129827) (lf 1925339) (lf 572024230805094494) (lf 6644129827)) (node (lf 8707709974640019669132) (lf 123159866687640) (lf 3350935) (lf 8707709974640019669132))))))
set_option maxRecDepth 524288 in
private def p2272157 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x148c2c247db89ba1f6624284968faf0f0c20a83d4865b0a0c19682868fab13dc26e85288fa70bac2c147d1836e0654258472785c61c9a3e7c1950f9b021414344af869213cc25747cb85ca0b9c2d947c987621f1e2d486148f8b0ecc3e1c0030c3d1f062b882e30d891efe0c584968f7b135428c47bb868a0d9a3dcc28b048a051c19147b780f610741ea47b58ae21b123d9c281044206a23d8c5710f4d1ebe20a841b0c251eb61d5839f0f391eae24e81a88f5313dc2e646c58ad21b123d3c56709f616023d2c5b30be60d3a3d1c3450e351e8603d86488f3f011c2e585eb0bb2075406682b68f3b10cc21d86968f3700540a280aa8f33005c0df479783a2122c0c04795878a0f523c9c40701991e4627287208f1f15c42c082b7041a134402386350a0d1b6e1d186968da3035c07e460f846e183a31ec23b0a5d18ee33f83508c7308fc297463389b6125a137c04904dd18a60c581be8c3b0084034461b890a157a2ffc4870abd0b5616a86da800717fc00145f98bfe17e22f2c5ff0bc90de63148378808f18a402346118c5218722dec6290b79180e319861a8bc318e42f045d38c72174a2f9c6390c05173631e86d08b5718f42d545c98c7a17ca2e0c63d0b81171631d85c486f318441bc40478b9a011a2e2c5c5008d16ce2e48046800716cc00146bb853a1aea397c2c70e5d1b7616a86dc8e030a4438046a985321aa20d1c4bb03451e3618485968ec3087c3b047798d7e167422685950ef211f23c5c2ff0b360cfa3c4c4fb0f0f120c25245cb8b96011a374c0030dd217422fdc4f30b2d0bb62fd82ec8d2b110c1bc86950c4916ae2d580028f0b0d141b14783885e165a10cc063043112b6256828684a70994129804e8c170de4283860b0c7a18c23c0c09505010fbe04983ee8eff0b543bec1dd05711dee1c983970a8917763b783d285ef0de417b85dc8bb7011c2e2863b0bb51de61ce84f30a5917ee2fd80468b9718cc2e54777897214442a3477581b210aa3b9c50f09da15123b8c6bf009e094419e476f8ab20f3c24c46bb850209fc04886ba8edb068413f476b85fa0bec02746a784ce1a9a339c30d0ce51da61dd847e8ecf024c05d4765804e01a23b1c3c107c910b600480b4885310b41bd84288ec313640ef41a38346144c25841c9805607223afc27b039116ee31c85ba8ebb144425746ab85321aaa3adc29f04f1184e30983788eb3065414346ad85060a0411086ac8eaf086c143475585ba0a1a3a9c08504f91d4616c82788e9f0d141eb474d8912122c338474b8aaa0f52391c3450e451d260cc84a68e8f0d2c253474584c20944027424b849617b62f680468e8708fc14783248b8f171c023472f851e08fc397474186961cfe24184a28e7b0b74389473b836e1ce616e8737832a09fa39ac3b10e67011c30a863b0b891cc60d2827e8e5f0504192472d87820f52395c07b0e211ca61d484648e4f0b0c393460d8c1a0de2393c139063d1c961e083d28e47120c24a4721868a126a38fc14701491c7620e87148e3712642ac83d68e3309141924717868a1a9238ac34507b51c4e04982808e2304ec387c01701551c36049829d05011c2e01f8100815b02b40e14709897e1522307c2c1063916c61bc85b10c1d1c1e0ca84a68e0b00fc10041e184360782381c11d01ad1c0600b80a68dff154c24b46fd8a5a0d842798349096d1a160ab86848df7024c141460987460eb41bc80310c1218ec2df46f985e60aea37bc16704ce0a9419f42f1808e0bc42fdc5cb0c6617ea37ac3690017002c1b746f38122013a12bc257009d1bc61a984ae84b309b412c804e8ddf0ef402745a98b5218241bc46ed89f610dc2c246eb8906125a374c63d0b551b9e1d6852e88230d6425e835482eb0aec208859682e305c402481748dcb015402983228dc7132c26784948dc30f041f1458786c6015c1b045858b0e152c2c246df8ae20aba36ec0390db71b3436cc04f0daf034418382ba8d9b076c36646b1853e1ac236ac4fb0a4d1b4e1a983f28da3182c1bc46cf85a20aea366c30505711b2e16086568d93134c15b46c78896164a2dac30705010bde2da861285eb0bd417b46c5886e160a15ec2bb057a1ae608d86b88d870c2414041f383de07cc26681d88d830b7419046bf86020c0c02746bd85e60a0235dc1a1009d1ae610e804e8d6f063412f81ca8d6b0c3c14046b3834a071a302c6330c090fc61a983f0895b12b42cb46b184b606340e546af8906126217bc2f7009d1aae0d086aa84330864356c11b009d1aae17d827c8d5309540d081c88d4f095402742c5858a195a352c3c107ad1a8e1a984b28d4310741ed45d78c7a175a34fc25b031a0a7c0e145e78c7a179a34ec3b906dd1a6e13485468243025c14040d58242035234cc4fd09ea1a5e02383790b8e1a5631e860a8d2709fc1418123012d1a4620e868f82821182346c28b06451a2e04282808d1310dc230468782720c92342c169009d1a0e023801d0b8a18ec2db46818072080233fc6070b9f011c2da85ce8cfb0d0c1eb41fd83c207f233dc147063d19e61df847c8cef0a7c19c46758322072a2d7c003008e16ac31e85c68b5b000c2d785ac8ce70c3c027467180060de42d686390c1919be1df826b0a8d17b62e2863b0bd919b60b18153009d19ae25d81a50391107e1d1841f08c9105e20b843108c1) (q (ReplayFast.packedGroup 6 0x1f5c40585c30aa2152c2a787b705dd00be2ce86630cae00bc27c84030aea0f0c20a87d707021edc1e980750c9203ec08080bf0e0600e420586bf085e10c42cb866109e6145c1f985290cca0d2424785630945170e2e6882b068e106c3928446874f0f0c14885610ff615c43fc88210c4205341eb80470afe124c24785e309f606dc2af8271033d0e6e2d985c70fea0e0e03b87ff0b5903063ed87f709c61732017c38306f6078c28f82910cae115c2d08577074e00bc27c84db0736011402081030266217404381870b5a170c01986d1018219221d3c3c30fae1edc03a870b0c9103ae14887d510e60a443ea85610ff6061c43e852f074e053403d80ea874f1fe41d380770ce103ae2d9842300ee16b2017c51f08ae168427c810302661d143ac8183105e0804324802f018301ec20e80c101d51d661488758810f01dc04380a490bb1f6c29486eb0fee18c4285482f82061d140c182010f9b00e435f885c89f30a4427c8759836e065414982ff04fd13e60c3887d0a5e0eb414885290a5e0e8c27c83c500ee0f5422e80a506ef0214149820d85fe0a020cbc6430cae0a4412288710c92147c18985a708ae168c41f8875041a13241bb87db0702065c01f844d0da1083628f83130b4615dc2d384570cae190c41f8245052208343cc81b7037e00542c5c82f00e70f0c039420d8c860a4432b883f0a3e0c4c2d385a3048a21c443a86490aee115c0c3858b0786083424983d700ea01dc08080fb0b5a00e43818673050e06540de8015014220cc2d9420d8aea20fc12282910a5214bc06481bd032a1284409814305ba1f3405440c98aea0dcc00b8015075e186430a85ad0b8a09cc06482df041a0ada2c5c51f0626169c22b85a3048a0a440cb842f0b16112c330856510521b84042809d0eb206f243ac457048a100c2248875032f061c0cb887d89c61374249861300060f1403b83d6832f091429484f30b2e0b744098323084601dc05085ad037a08442d940738aea0ddc1b9824505221e640db81bf002a128429683af0c3218542e282df032e0c8c42685ad013e09cc06480728943084402385b30c6a142c2b184a10332157c43dc2730b5921e6294852f042221de39983ae90eb1f6c439c799036e06fc00a882f90e6138c2e686170b8e0ebc41748738a521fdc10885c6884714a429785b108461e5427c487185861a1a437c42f0b0521b616e885c90d708e40df4137802a04dc05548698ae20ba41158581042206da433c5650dc121961dc847c90c700540df482d8b061604407844309ee0f04416414d8b9e187c2e385710a5e14a42d883af09ee1c3c2e68821029921861488245028e0c9242fc187092d2176149833690b704cc42cc1110149215e16e875890ab00540a180aa827f04fc2324853830606da3d4c52f0f520eb42e348518586050418f445b84e60f142af83d5071a133c22d85cd0646090c11885c6909f203c1ea8827871a209a27cc5ab0b5a171c27c860c909b06fc050832290970b8c307484984121602423c0170375211620a84609087023c05448418762119241fc29105c204c441a46238a5e16c61c3838507b5108e21186230b9613e42d84835848a0c8a2fec14705221c3c41a85c50b96185431383b1088e118a177c5c5008e171c2f885fd05de1f6c26e8187031616ac16582af0562134403785290366029a41ec233041e084c0db84930a5120ee119852d0a5e084424981b690730ec430c86170b5a173441bc2710ae6074c15b46c98d92157a2ffc2710bfd20d6118883385be0c8a418c1470fae17142e385cb0b66185431385d510660e3441885730b9920ce1e083c5011d20c63eb838d0b9a0ec42318485088e157c04482710b5920be108852c90171f5c2e3880b0aaa15cc416c38d0b99202e40585c690570e8c20d845e871b0f541c683d690530f0435283d5071a209e2d886230845188640785c50b961884313844307821a941ea838d084516961718813102a16923fcc291002a02ac02d8059008614bc0de852d037e13ec0bb87f9104b16ac2ef819e8ff30f1424983d6893f15c42e387f90b6617cc2e585d50fae209404783c1086e0f842af857f093e0d3a412c5c7078a0f5c2af8347090a1732411c0e507a920861e180c50832203c205448d87aa157c210848d0b99134e1e280c307aa157c15a84190842134c2e6481f901e110a40ec5c70ae21584405481b82620b8418f481984620b7c18e48178c4a110a40ac57110061f4c05248138486050c19148118262044c052480f878610141ea45a585c60c4c2b8857708ae051c3e0871f0b4a0c8c28f82310b9617540478273078a01bc2af84830f1d203640580770ffe16aa405c7d70fe920261e184150866102a403c271037e06ec11d817b05960ad2402c3c1078a1ba6374808e8fa715c408987d29007041c0848582829b176c0a647ff84e21ffa400c57108761f4a3ffc187090e1dbc2af47fd84761ea426f84e70b991ea6297852907461ea23fdc57105d213fc2c047f58fea1fe613882730b551fd624887db0fea1c6a248c1870b560f142af849107ad1fde3ed849b0feb0d1c2e647f3832609e23f8c4e30c191fbe17187b08fdb0bf412c47eb8762118a3f4c22904761f8c1a047e7810619223f2c1930ca91f8e16b86548fc317840cf47df89f6159c2bf4611875e18442f147dd88c6) (ReplayFast.packedGroup 6 0x40c40882e102620b04165870f014a02ac11486690cbe022c08581b3036203ac33082910e1e1c6c1a3842308c6198c1cd844b08f9108e32f851f073a0ec43bb86190cca17cc2418383869a129a075c5630cca1ddc1de8227009d01ce01780110c860a4432b807301d615c417185830b0210bc1c18231042214940de8663002e0e9e23e83b90cbd0e0e2b882e30b06203c2c082910e4e21542e586210baa1c7c3e0845b011d03ae321802f01d600421b9c00d040103ae32b82910a3e01cc07586630cd221541cd847d06e6080c11882df103221c430782bf0c920e0c32a439b873a0ee432f80170f750e0e2268449009e00e436843738b9e16cc2e38607065a0e9c3d1865f077211f4217844b0cc20f041f086e101120d3c2d6848304e2157a075c855028e1c7c387883104621492039c2910ac215942b186690cc2199428880730e1e051c33180c9889619e4339859480e719a4288848f0cc1004632182910cae199c12288710c920e0c32186570522199c12288710c92004403a81010522199c12288710c9220fc17784e68023190c32b82910cce0914438883f10aa00442b085710ff60b8c075840a8023190c32b8667002203ac0398245107e0a4406487010f320d140c3880507ad03261488855048a21c441f80c90fb6162c0db40c9848a061c1cd837307860f5c41d84930a5221e406481bc873721f421140738522215441f85cf00e60cb62aa85730aea0e3430940738522215441f85c70b6603ac1cd83a700e503ae1488855048a20fc0a388610a4a1f5c41a85c705561fd2008c66905222154122883f0a96153c2b286610022198c225847d08f60e741fa852d0a5e197c2658017094206f2008c29101d619542a783d70686215412288710c9220fc0a385250fae02ac2e380c10026060c041803d002100be32182910cae00bc15f832d06ee206c32e437785b2192403d812b059602941bb8668865b0a442f48667065a19742cf859b05b20b5c33186690c92195409d856100f604dc3db83358e56029424f8805030a21a2196c5e90cce0a4415f8623046e195416d87a10cce0a4442a85a5066a0cb2311c325063a051c17185f18cc6166433445e9852217a432e82d705de19522f4c291048a21c4324838385b603ac32a4239837e05dc0de402f8cae00bc3338239070619742cf859b0cc619a42b088008707190c11c838300ea01ec324810105220b8430784e68aa3186430683cf08360f4a0eac655045201dc3ff85ad0bd218640ea855b061a0f3c24c8495030606cc26d80a903f202143ab43cf868e0d141e8884083ab0adc0ea84cd090a1b241e78494844f15442a585610ac60adc3348665039a19cc28a81a7044d0e0e020866705220b2c33485990b36198c32e81330fae216c38f8811010e1c3c085846108c60e1c41c42cb8ac22052160c2e102620c8a11cc64305820e0c03a807b00ee192407d8101017e192411486670be217f432e859b0cd215c443687ff0b0216b410485e90bea16cc11c82cb056613440ea45fd848608c428b45f18cce1584334859b0cba08dc27345c38932074c1a384ea8707199c1c185a58522198c2cf85990cba19a442a82310ac215c439382e3081718842c143838452199c14887d70f360cd4196865d0b3619a42b8840b10da2122196c79b028e1c7c11885a50e1e20c2160c6670c860a441c180770582198c2cf85990cba19a42b0857105c6204c19185810a2e028410881bc858301d4321807b0c92040414882c10b8600540a281bd0152065404285f1065a19722f8c7551025170e03b80750a2e149432e859b0cd215c417485810526084442982788a4b051c41945178b9e16cc2d68487030e1ffc24c85730aea0d1c30942c185221584334859b0cba051c19282c109cf00f432a4491833e06f21c1c66705220e0c331859f0b321974334887110aa15842b882e30b06160440786210422140c41481b7109e110c2ae84910c490e0e33382910fae1e6c19a83830cba166c334857108160ba42c087b509e6141410886610cca06f400b848f8cbe12e4378440b8ae2173c2d985c7074e15c438d83470c26121424b84e1099619542c0826310d90e9e0c3887b09210e0e3cd81470b4a1c7c191870f05be20c219ac7d70cce153c2b08565071a19a42fe859b0cb900be32182910cae00bc32a823b066a13940c585290f3206dc24b86eb09e6197c0ca854d0ab2199425b834906a6198404583e4866b0a44177c23b09ca062c2948799036e06fc24b849b042200542a68553068e171c406887881d70a44160823b064a050c40c883f1096011c31a80ea832f1f3c0de410f89ce188a075c23b09ca062c29486eb0fb6142a017c6430522195c0f181970cba00bc02280eb0cd215842b882eb102a1ffc2c1858100f601dc2d6810f09ee17a42fa81d505960aca075c1030e8a16741bb86630266029403a807b0c921f34080402f8cba078c28f8657005e19a42d085610ae21fec22b80eb0452091c436839b0b66160c1c1880e81d70a442b087fb0ae219743ea80eb074e01d403d80770ffe19242d680fb0bd217d42d980bf03aa0b2c00a82b3037e21b40c1833504f100be32e82910cae15dc2ce8663005e08cc12385c50b9616cc2e385f10c4e0bbc03a807b00ee19242d680fb090e061c05f80c1092e15d420a8525100e028423242ef8522))) (q (q (ReplayFast.packedGroup 6 0x208a446c5550fbd222e022819e9113121c0c043e7810a0f9a443c19104f1221601e81fe86e705242e7418f831e0dca441c18d0eb522060f184f090ff062c375487b905a20cc0274875813e06f2439c08501491f863f087ca8f2b01dc3ca46098c1207c2438c51709451fd61a287f490db160c109857e828b051400a80a890d3011c31a486181a60aea42fc5cb0baa023a42ec0170151215e14d82808bb7176c0a5482f89de13b41c047bb85321eea2b4c569105d20862ba8820906b0a3441a4855861e1d523e3c4ef0f8d074614581d090a70a2c42a479784e21e5a404c56f10111bc625c86f0805f0f0c1e280030c0e184c1a6802e908309140db43eb881a11521e7c28b079d0fa61f583e906d5180e1a5860307c920fe133802a90770bcc13f46a3897a1a8a28bc4370866145a117c4e5045e14a241cc76b0f02013a419c1a1060a09fa010c2670042072a418c07b0e390eae1d5814908c91d1e2418746905f10dc362855507c120b6141812304fd20ae0d0830d04fd20a62b382e50a0a160240ec7610b2d206e17983388f770bfc13f833f03421eea406c5670f11202e16d8278900f135428e47fd805a072a015c02b0395047608e80968ff3143425b47f7816e001c05d44b5897a0d4c25a47f587ae1fc62ac84948ab7156c24b42c1890a0b023f6c4fb09491fa6152826704aa1dac027828581220a12359c29d0d651f6e14e809101750816104820509491eee0b087ba8de3143437847cd8a1a12c23e3c25f0e091eee0a8804e8f6b020c13c4799853e0cda377c7770f321bba3d0c44b0b32163a3ccc5110b1e049c2c847798b56177c0ce46b581221ad2099c13301511dc603b85aa8eb3090c0a483248eaf10e421886968eab0464140474185ca0b9c34b44f789fe13dc34b469387ba1a4a046c195095101ae035808c8e6f159c27d873e8e4f15a427d87408d8304a436046db8f4e154c25146c98a4617a42b685808d7f06440e24699834a0a0a311c56d0c451a3630385f30b9e1f2c27f85848cff0f041f0467d85ca08d4191462f89ba1fc2312c4fb0f4e16142b6879c8c4715bc34b410d8932004c08646038ab2128a2fec56f0afd17a61d686da8b4b1394294458b886e117a2a8c1470d19153604082788a9708fc19045258c020d320efc21b03bd095e135825686bb0d74296410d86860daa077c0ed01de043401985c10b8d145e1a685038be6183227cc4a50946066c33f834c89a70a6c3b5827f0502069c379437789c20dda257c2970505128604580890b5d127e2b483e1095e15fa131c26305ae0d02247c345091b12542ac83d288b70a2c03d81390e1d0f3e1228686874f14bc294839b875a0e8c34c4377890a1efa082c1050226118219ec273078a157a19ac211041206da177c48509290ba6287858e85971cdc0db42c18c1a121c2d642af84620b9418e422786f218ba0eac5030b01074612181430649065e27b8580829b0cdc3c0874481bb0b7414040c985b20b5c3224045890e217a020c0750cf900fe008864e805f13d42514011805e190c32b80110082011432e829101920b2c01f40c98cba01ec32482d9013900fe2b885610522027415f82d905ae192432a88210192198c0cb803f0452053406e419785ba1dac2c1842f0cf105362b882e910d2073c2c08185055e140c2ae8273071a19c206ec291026e16cc06e810f84e221ea06ec291026e16cc2e985c71042134c2d6818503a212340f782b50782037404780a481930a4409b85610f6e04ec19a409d852601ce1a087ed0675011632e8643052219a40cb86690cba0274334851f0cba0a4406482d90c92011433182ff052600fc1408259010a049438083a6808b04dc3eb87b7083a04ec39583c108ca11842d884470762180c31340418c860a4433380450ac215c402082eb0fa6200440185830cc602a42178441002e11ec33083f50cbd01062b0865d05220104039807b0c9201dc03a87fb0cba145c00a81bf03060a4c3a84041852215843fd85710cba1fe42e3804105b20b5c3248655104208ec08787fd0b9a137c0a640418ac21fec3fc85cb0c4e171c2b8865d03aa20b416e804083ab15843fd87f91039011632e86430cd2011404ec07b0c920b6404e40458c8619743348291008a065e1bb809c808b199c022865d00e70a4c3f440458c86199c3348291008a198c333865d00e6190a064c65d013b0bfc020407385de195416b807304c20bfc19e40738ef21dc2022c7d70cd213e432e404185260cea01fc293067d00463218291005e195c008807300ea01ec324809d008a010408182e102620b04307831f0452195415f80fb020202fc01c804f044e00fc33485711002160c331842f08b500fe32a807b0c9201d4080803f01f602fc114851f0192198c1cd847d0ee611241c040c980ee07542a985550ae615d42a885ad030e12641a387c7079d027632180770522027433485610ae20b8c2c1842f0bfa190c191814708b6198a04ec64300ee0a4406485fd0c86065c331809d08b70e6c23e4423828616ca04ec42f089619843708085013a026c0de88570645065e3218077028e149419182dd0a2e0054075c1970151032632180770a3e0a442a685650ac6198433285110192198c0a380eb048608c42e285b30c2a16b40c383cf093103ae19182dd0b2101ce01780110c860a4432b885500e6) (ReplayFast.packedGroup 6 0xb9417382e30f96172c02385c70ba617dc2f5808f05921c7c05483250ee20e94126835f03620dd41c281d707a615742ac8180874b051c38c867c86bf173c30f824d002e0ec20eac147051e003c23281d507461f7209ac7d908361e7409a41d5828e0a3c00783a50c161194462807b0d4216c4055835f03a90e96147814708c210dc232860b118a003c191831f0f82160429185ef041222f42e385f30ba617241d280170f5a0b242678842874b171c0ea8375070a0e941a688708f8315543e086ec8d0723140a3832308c210dc232860b001e1e540ea838507a615542c082090d0616ca3c7c6ed10920932376c5710ada15bc16485f90c2507561d886170c2a17342e2856d03a918a611b8628819b16040a3843b0b9617642d985d30b8e10dc007879d0dda133c19e80cd0f1e09c40478771014921c61ed83d30ee215643a44843867a210a33ec2e7028e0a3c33e846108ca1e543948437075a1f2c341c5d3011e1a0c05447dd864609243ee44cb863e003c375887103d6118c2c284cb1139229e2e7879d0c3e229a2f6c20f094909362f6824c919b0d1c1ed488f88360e8c23247dd8cfa0c8c447843b0fb92326305880507a9231e2f78580901715542b6884e85970b7418a82ca8fe7064c36dc07f10151ace27d86da8c7313941d486388c1710ec35945ef8646119410485ee826b106c2c287af0c1604d43f948c582920c8c02e846491730504163831e874b17a4283860b0c6e0e942e7489d8712089a33ac4fb0ce9223e27b86230b0122362c285830ade13da3f9c7dd06451b2604087f28bdf017402386c90bde0932438c48308661abc1a2834710e216043d386ed0a02211411ec149047a0c8a438c56d0af221c2437c8350ccd211637586af068e089e11384ea8c0f090c09e832286e708dc163831c826b04d41b9434f8c0e0d3a3e0c38507a50e461a387250722126a3d9c23f0649001600286688ceb12942a987de8cb312fc32c465b853a02e232cc675053a095c13580910d5a1f6a1f3c88d07c5053e1f3814e800b198c002865c8c8f04441f145b5852e02e604080b2800b020405c8005052e02cc3e0439f851a1d6205cc005017109f6168865481730a5c0598661086e0a5c44786e105a6021405c415b855e230c18f88c5064902e62da80b9016e09f4030804e8167024c05c80b700c21ab2035c2c71195003e2198844800b19a4331839f000a0214049865b086e056a002c39f00d6001432d83fd010200b421b829d016a04a400788b90c8d003e01680b2800b0014035829d07f20a041ab865905ba003c323841d0f660d141e9439f873e021404988c8873f21bc035839f118e00b444e40b3853a02ca44ec29d0166223e3488648816701fc05980b490df0e7c1fe4829832a1d1a1cfc06b053a00141fc828106ae003c1cf842f07e50e7e16e86650cbe192420e839e801f01fc007415b90ce196a0a7c3e10aaa15642c1889d094d01f6011807d02b602d40a7804e82b7009c0ad80b48f67155443783f28ddb160441485010f3915a62a985790949003e049829d001e008c05a406b8cd201ac32e40dd89060d1424c406b8cc6193c00286ed086e0a5c04c828d0ad2219c04280dd00d61992376c0050cc20a5c04987b3095d1b1612982008a0b0ae400f827e87570c7418f82430bb50e7e1d5846108be160c2c28135073e1414311450380a6176a035c3c1086e1bb436285850ada15bc282806b06460e1c28182310696182a035c1350292188c2e5838d0baa01aa13ec30504fa086c15c450386460e1c23182430f9106a62e987ca81630a1c15c801f843606a2002c0b10cba198c334801f000a02144478660800b001400f829705020b7424e83fd06b61924330841d0a05232e14682370649007e04984af034e0fe40028663052e024c14082dd003e0c44327828d0102232c45b82bf04f1232e18f81410c91007e14b809305020b74040801f04f2060c324865f083a177200fc64f051a0afc168831d063e08dc0a08644800b19743318669000a1f0400f80851193198436cc43710cd001614b800f00fe024c00f800505b6193c32b8655051a212a00fc297001e01fc05a82d3003e1b62463c4370cc1231612187ca918704b409e85b2918311841c384150b9922fe24284cb092d15a621b867e8a0710dc36285690e4a117c2b6856f069e0e1428148bd8b661f2c11883228f8319843e08656800b0a0c14080b5034e001245dc195036d17761a285dd0e291ace09a8460800b0c4408f80048163069425780930162064435984bd07f922e620e8460916f046c21648b5853a0694141882d01620bda007c0af001d1b6636c81a7060a0a1a059c0b3001f056c35640098012003c1b648b386c6161c00c4777877a1dda3f4c1a50fd1113e22785969163059c0aa804e915f009c027466b884a0e0217bc2570cd5052e17b814a915b013c3398780915700a40274411896e104425843b7876e0e02454c309050d229e1d8845e814f01d405348a58a221e82451c5990ccd1d7625c875c91431454027489f822202a244ec195081f0b7413e40d781f2040420780d6913701443e5438788c20e1c231413f875a04fa3a9c1950ea5181e0018606913301d413c4897852a09e244ac34b07c1224e041803d01fd2246122831c800b001407c488f886e1b8234ac56d0ade0e2434a482381c2)) (q (ReplayFast.packedGroup 6 0xe960428762872706a42a640e58ada15bc070c5550799014e202866700a6193c070823d048a0c8c0a1813102720c74007845701ca16042c184ff0c420e9406681870ee1038607082e705ca08f412282dd062e03ac00a85c70b921f2c2f082e30faa0e4c164818b09ca222c0db43938f960b9c16e807b014a02141438195036e061c2d688050f2a0e3420c874081c30b8c32b82e705ca0b7411e8245001e115c1e781d1064a1f2c09485e10596195427280e085971924169877d0fce17dc213870a81c30114297819f0b6206f2029c64f0cce10142bb83130b46190c029823d048a0c7416585550ade0384072c0e509c6139437640e58aa61efc2978495070a1bb2070c23d048a1f54191831d001e115c07080e50c0e04b41ec872d068e173440b888c859708f41228323063a0afc321800f08ae16042c1880309fe0b2c324850300fe06fc1aec183052e09e2165c42f0252115c06c80e101ca181c39685cf0cc218ac1fb844308f611fc20183930855014e11e824505ba0b94173829705960a0413f8325010a024c0ca8661037a219c3b180530afa0d743d241098212160a165c2bf052e15340c182ca880b130c11e800f08ae193c333824509f61e243ea852d0a52066c0cc8389080a15bc30685cd10fa16b406680870be910161c487a70fbe0b9c2fa849310fa0f0c20283d289871274261800f0c9e199c321824509f60a5c0f387890fde14b40ca8657073a09f432586fb0cc1192e39b834907821c9c32f83fb06d20d0c357835f07ad0ede14b873c85ab0b5412e86cd0cda1b743bf8861076e1872066c1310199051632a8649031a0b6c0a2461f890e1f0a211c1310845124611c84908b6302842d883aa8c17020405e45f790c20e022fac245108206fc0cd83ab802a005c43b4109855e0c7c08483aa8ba70e0421381008b4b12fc12b802b03420712015c4bf04ae00ac027423d851e08f228dc7f107b1137e01380bc899f08fc2d2414f8aa6133c0a7423d8c8608f4144800f0aee0c4c26f85d3099602e433281a504fe20b420882250d0a013c01382f70a360dfc22a85a30cbe0fec3b445ef87f61a1405b80bd012222aa2e9c28906b6003c2bb8313099602e41aa8665034a09fc4168411096613cc11284bb062216042a986610cce0d1424c84950d4a060c27285d180ea09f413c45b587ee16d226fc643047a137c0078289099602e42a884098ae2127405c83590cbe195c1fd802d0812199c3c48195010202f40b4887a8aa31544007457988420d1c1e94551893a0d6432f83fb005a10243d3866689bf190c144800f017212be33083c106960f9404284ae899f15e425144af905212ba265c28d0c9d02e61fb80b8881312fc34e43cb87f600b432c439f81260fbc25783490e0d0e2e1e0889486bf060c44c423d8c860a2416e800f051a0756327870d0cc2020413f81d5032a06941fd86650e8e197a0f3c18b09ca1baa0eac6bb004e05a405e41bb88120f1406741a98322064c325400f801e198a09ac209049903360a185c6803b16dc00e4071828e0d7a007c0710aee0c4c00281bb026a07540f581470306193c18f82bf0646079c0668147001e0c8c05586e50352107420d86ed0fba160c21d878e83531d2c0d441d5826a06ec038828d028e0c7c2a8823103ce06cc12180ab00f601dc0c387710b5a171c2fa8801059104d62bb813483770b8c32b83130aee001403881bb03aa07c614a864e83ab15dc0388313000a06ec09a828903aa01ec03b86490316061c32a85ad11360b520eac14705ce0b94171871f0f3602ac2e381b30b920c940c58187059210744644135862604d20ddc2e305ba07540f586430376193a0eac2dd051a190c345814703061c7c0548075036609e415f832480e315dc18981d500e107ae147864283ab0a3c09ac0050c8501c60028071026a0b7417186430377195c0dac2950502021438f807500f6064432482d304f105163da8648826b05143218147063e08f4191800f047e08b40f581b5099604d20dac1ab0bba1a0a0a2c1450c8506a62c18433099d05160a381ab0caa075418f818d083a106c20a82bf0ba2160c19187dd08761e3c02a80ab019b01d444b4071800a033432180710c9e08dc0a382e505ce0b7419282bf03520514171865705ca0b9c2e781b506ee1eba0dac237028e0b743ca846508c210dc0dd8389071607c40e682b88353003c3d4888f037e137c00a869680e3193c038841d0351051600a81450f9e06d20ddc2e505ce1f2c2e785d30c3e023c42e83b080e3051c17282e705c6195432481a90cae106c20a85ef0bee0e7c19287190f961a5c2e785d30c3e06ec2318437090a12641e883cb0e3e157c038808e8377106c0dd870f076117de16485f70b96014416a45ef8dda0e7c31140cd800a190c06685238c9e08dc2a840cd8c9e033420e81d4819b148c33d8551048608c42e885830876172c2fb81d50592106c06645d183aa106c37645238f72193a267c60b118d11662c185550ada15bc0df80a1079b209c3a543a5837e0cd4050862086bf0b1c19241d780e2157a0ddc3cd0b8e105420d845906be15fc0dd86970ee2133c0be855e83530b9c0a3879508c2119421b81d700f60294055808f00ae06a20ebc14708c210dc232879505ce0b8c0eb805700ba02a4192808f059217242e841d7828e118421b84650f2a) (ReplayFast.packedGroup 6 0x15b42b783d7071a16a41a2801c81f70a3c2b0858101fe160a07cc1ab05ba03ce0f8828081e302fc32780f1062a0b9416e8561051e116c32f82c30cae0f9c04282bf001e0a1c0588195051619841fa83f081e302fc147807b027202ac16384b5064606cc118871b068e03c42a9856d0ade089c24b40f18ac20a3c38d834710a616042c188bf079d02fe32480fb0882064c15f810f01f202fc07d86570ae20b8c220856100a60afc147800f0132193c07980110252054c078866d0646094c10081f709b6073410d821d056e0a1c2ad8085036602a2079c64f01f202fc07d86570ae2158414782e30b06110402982bf001e115c212842701e620bc381838103fe080426481cd0452094c15b8323023e1574143884f032a02840de410f83561f9c25740f98ac203ec32b857105c61604279844100a60afc00787e701f2054c1298365084a11d4239882f0a8903e601e80f881f703ec32a810f0fce193c0c882bf095d043e2b0828f001e115c11b818b037e0054087884d0646039409884590b020cd4310410f851e08dc2b0818b037e00540db837705ce0b9418b81a3021e121c022817d09d2157c1e18696821f0b9c17285c70f9615841478771021e16b40528483078a075a2a8c2950b4912be0f88278826b020c0c8889681f703ec32440ff902204d207dc56100a60afc00780ff09da13bc069c7e70702109406980fa81ff158407f8052857b0e040c981dd110903fe15f8551057e15840078083007a12bc28040fb81fe03ec01c82bc8aa30344280c03d03261b12257c15301f11106365865486230a8c25f84408347154c311834709d2125209ec3450e2e038c3924109897e151a05cc72303d20372035c643095e04f42b080b90aee0c4c14b810900d61994327851b0a9a02440d18310827b158405c8297021201ac3278665097622d409e854c895f15840074109852e01ac0844441805a1ada21ec66107970a5c389439f869a1d221b9c295029d0d8e16982d10c890c1600b862883ab0654406415b90c217dc41787048297124c1b1413d853a0c1c18282570d0a013c013875f0175043e17287e08213190c2b0823d02121924087865710961fcc32a410f8c9201fc169827903061f942b0800f0c92057c22b823d046e0ddc0df81b70026065405a827f010a15a416e8867088210f41c883230dca052a084c561047a12d4084865705c615c416188190c0e0c7c0ad812d008e18d4087857c8213168c0c582370e760dca035c5610172003c321806b027a04220a7c2d3110d04f62b0864f0b6a19841e5865f0696053a084c561001e193c08482dd03a904262b0800f0b6a12bc2a8406b893a158400781ab00d60afc084813d0ae219241cf8656827b158411e8109057e06ac00784b50ba2192432b807f05c6212c24182790b02160c0c18501085e211409e843d0cc1174615f849d0ac2003c324839f80fe174209ec3f7073d042615f82c7027a1952035c56103561274007806b021215c4324865700fe0b4c2e8c2790a0a060c18280dd0bde197a084c06b0ac208f400784570ba204242edc2e30cad17460358561047a06ac24e800f08ae042416e85050b630b4c324406b8ac208f42d885710cae056c2dd806b0b4516c62b0823d096a056c24185bb00d6168c32b82e3067a16042d685010bfe061c1e188448b47195413e813d83260f32035c18b046e01ac06e81bf027a006a2bec5810a0e134436f457b8bca18da2b4c6610126190a085c10b00de217a2a6c2950e61146e14a86988a070a5414044c38ec602a400b80150f490a2e03d828b07ce04dc0db8187094112d628f856100a5110e1a384e30a3500be1e0802e88570a3438c402f8a9e00ba099c08b026510262b38674880b159c3594123824622da201c56b0c050f3614b854c871715ac1c543a18ad61d1a1b2c2db11250b5616b8882850714a42968389075d08d604a804e814f092409e832480a7014c33380b9046a08f404c829505aa19940d28283010a0f9c32480a70d2608f419181310cca0f3400786610806160c2c2888d0d1a1554279838d06a212d4050865f07420d92201c6610cca115c351865f0806160429486950a59100e27f863b0c4202843c240a7845208fc32a818d05b6070c13c8013014d0b5602982950cce02e411a823d001e115c27d87a70fde161432b8569032a0b5415f8295050602141f3880b00ea221a1f3c13907bf01ec05242d5863a0c7c11f81390caa09f4405818d113108d611e81ab001e115c16e82e305ca0b9c32b81f10e62199427d823507ce15fc21e83df0c920b54267865485ab0b4c16a43df878204e403d80a5071a02241ef874d094508d6398866509f619843c0883304fe013c0ca8051094a19d42e585c70916189c3b8881e8173014c33382350c860a8c201823d001e115c05c8661080a16042c285710882195c2048665034a104443d823f058e0144191822f0bb5102615180b9080a1604330814f06961022208c655031a0a8c13e854c846b190c1518403047a003c05c866107820c7418f823f049208d432a818d0db6192409684050b0215c431186570ba20e32202c4f309f619940d284108807190c16e82e30806195a1f3c4fb05ba154c2bd84a50ea60f9a201c29d0e62199427d81ab099e09f41c9424f849e013a1ecc18d112d0f3e408880f0d2d0f360a182490645)))) (q (q (q (ReplayFast.packedGroup 6 0x7e07482bf05ba003c055864905860b1c03d83e70cae1954352808505720a0414381f1052a007c22d81370cbe0bc441e86671146034c13287768157159407483c107ba0c5c18a82bf05ba026401c803b8cae0aac15482df0bfe157c24186650a9a193c26180eb002a128201cc0d905720aec08e8281050e07c40ca821b036e19b40c580aa806b198400e8317057e0b7418980350c920b0c03d8657007203342d3803b0b2e144405280850a0602c2066c01d0cc200d43248039058e19541618657057e0b7415c81db03ba01ec18b844b0b32165c28c80a5010a12b41f9403d90e602c201dc42f08961a44331403985ba1b1c2c98663085e1a4201ac661003a0c5c18a82bf05ba0c4c077803509e600c432b844105be0b8401d85a70a6614f428a850f03fa00e4456823504ea00f4143403b88ae228c06b864f01d614b42948389075500c616e800f06260a9c15c86d709b2087c2fb804f00a200ec01886630b4e14440668665022a158c178820f01e100c626c85f7043e0364336842702020b2c13b803104fd00d600e866101de036418b8315057e0b741898597089e10bc22584510cc6169c28f838708c603cc32b844105be0b844178253006a03ac00b80150e6900d632781f10a0600d40c6882b046a017c10040f3862e118c1c3831505ba0a9c0da864f01d6005c00a83b10c2e17244608377059103be06c8661003a0c5c18a82dd0d8e164c2c88663085e13cc066866708c2118c2678529082a13743d785f905920b7c17085e8819b0b7428886650ac603c42308195050e09fc04281f1014a02a41e881af0d5d007600e83c105ba0c4c2b280cd0a3e03a407983e710ce10bc07784570b4e164a077c0ff085e192416e866301f603bc2cb40fb801e0b7c07d40ff8286092419240fb8b8e173c31087710c5609c42228575080e157c0bf82b481df195c16980ee81e70214140828703e206541228875085503362b283dd05ba026433380f301f6228c433866307fe10bc0a385970ec602a429a853b0a220d2400980cc81f7164c07cc42f10cd03ce333856507820b74007808502220a0414381f1032a03c42cb8591085e228c0e88663028e0e1c2308325082a081c34b82f1094215cc2ff40f189e614443c38664819b0dbc332834b0cbd02e61e183d4812b062c0db4071830a06643cb40558c92109c331401d8cc2007417082df054e0b7418980cd08ae051c02a851f0b4e01c42c84055854e0b7c17080cd028e115c33082dd0626026405c864f064a08dc32a809505b6015204ac171085200fa02ac64f0cce198417082df054e0b741148243046e171c32a864f032600f41438085012a029402a8770807b00f410081f709da078205cc6670356140c2a682951056025411a8665032201442a883250cbe02e412640cd8cc20b7404c86630d8e112c45185990b2e13cc038812902860c6406685c50c2a035c327803f08261e5414185ab002e08e206bc54d052a199413f8563032a1e1a038c42b0c9e07c42a6882b115a14640c884d909aa1d0c1928655045200dc0fd40358c92140c14a882b012a1f9c456803501ad007632b801d01e20b74331814701e609f4169823f00e21922079c2b90a3e0c4c2d3842b0b22193c26c821f0a9a1462078c2dd0cc2112c2cb80ef04fa0b4c11f86870c9103be28f82b909b2087c28c854d0c9e10ac094813905961d8200ec2dd01de199c32b82dd003a01d403d8663028e192416988610dae0dcc3278325046e19544178500803b198c0a382dd001e007432788730a0500760a3885310b6007417840ef91461b1c33040ed820e2162074c111022a219a072c2530a89035633684270cf1034e2cc85930b22113445040bf884e00ec368405989de1402029c0390cda218402c4033857e0ae415d803307ba0474454821b0cda014a019c2bf00660ae2041c78d02ea0352029c2bb01a20ae432988a9009e00c402940338ca600cc32840598106174a029c78d0b22020c01a846b020100ce225881c806313640ef401d840e0c92007c01d0ac20a3c019831f026204e418e80590062003c22b86570ae216042c18209017e108c06680770b5a175c1388793056100ce2ed8031803a15841478031063e04c409c8129063a0164029800f08ae192416980330c9e0abc11b80bf0846195403b85ad01560c1c02ac187090e18cc2804033803a15841478031063e04e432482d302620c7402c8053001e115c0d580330caa08b405f807503e2221a019c64905a606343e380d306fe13b415e4031854e00c401981ab0c9207c43f3814e80630154074831902860b9417382a70066158400e828f001e115c25a864f084603342f98031014208e43b84031808e18d42f385c10ac20394310857f00620dd41c685070ab20f141e0885f0e020e7c2d540318062062c0f781b702f607ca074c01d019f232c327405585ba0a9c0198561001e015409480ab8596195202ac561051e0074153803305ba014c192822900a901be160849880ab0d8c32486550efe064c0ad4033803a0a3c09c83e7063e021416e80f3051e007409c807b063e0b9c1728325015601542e585d900de0f9c465803280df10841c681bb01d900ce2e285bf0b9617640778033083203a403780ce817f1584072840a803b03c405f82c7051e0f9c042807b027202ac25a81ab01f20c8c37280fb0aaa) (ReplayFast.packedGroup 6 0xfec3314261877e198a12ec3bb0cc5093e1dc8662849b11b4331424988d2198a11cc46f0cc508d62268662845b1124331421f8896198a10ec3b50cc5057e0af86628437119c33142158b3e198a104c4710cc508162ce866282cb0594331405d88ca118402e875683ff0b5c15086c883fb097412740ad9162068405686aa83f7096c16b867683e712fc3fe41f182ce137a0f7c0910fed075e0c5879082ab075c0aa825883bb0c8c411831c825b0b84096831e83af01cc19c82fb1161074e3b5833e80e70a6c03941c7854a0cbc14286a6811b13ec1a5808d038d074614e819281530a740a280a880c70cec10b811900c6013a0e7c43b100611820e6c23b0a51071e1a584fb0806021420784048377050c0a2811e819b127406640a9815219920dac49d0f7906be2a68664834f22d433241a5893a14120d1c7e90cc9064e3988664831b0bdc33241858da619920c0c7f90cc905fe378866482fb1f34332417b893e19920bbc4d30cc905d63e8866482e71bf4332417187e219920b1c1a70cc9056e1a9866482a7144c332414f895619920a5c50d0cc905160d28664828712ec3324139897a199209ac49d098904ce25c8664826312dc332412f8962199208fc4b30cc904562888664822312741ac410f893a1472085c49d0981041e24e8356820b13941d341038af6142a07fc2f3057103ce1d682470a5d03c620d8442815f22c405786aa817f107405f40e187f21d9a06ac3410676098417a40d386760d0413682f4819b0ef402584bf0a8e201c07d40bf825e1182058c34106760bf435340ab801e01aa044c3e307c202241a740a9805a12f40e340a385fe0f2a050c4fd033612a204fc2470379026e09283e9012d00fe2ee87a300ee00fa045c24704661a5a041c3bd0a8d01661bd837f09e1014e11d8094807b203439c87a680730a343074035806a19341488640806b0a3c146863e800b05a4458800480670a4c13f4031820e227a00fc00f0cba01d403d87510c9100764348508801f00740078668803b0a3c01a801f003a195c1618648803b00d400f82bf003a192409c807b058e195418486cf0062193c41a8667007a0c24288808280630a5443986c2803f00cc32b80350882078c06c82bf003a0c4c04c80590cc6051c029864f106a0c8c40982290462007c03b8039015200c41e08565026612842ff85c5030e01142b9862d072213aa01cc077036606c400b876f007200fc230846507a610d41c282c10762125c30c889d0b5a074c1388180807f106c20a83d100dd00e62e285c70c5a16ac1388045090e170c44440318072217c209841b082a0f44081803f05821254037817309b6060c340401f828e007419182311026029400f83c10aca022c25085cf065a17fa00fc147014a1c3c00e83230462204c41a800f0216007c04381051022106c23183b10c32185c2d688371181007e3eb870f0062172c2e283c50c4e185400f40598066195c01a844101b20afc00e809908ae0164327809b106a09140948131028600442098427084a0e04264809f0e5a1c94050884d037a124c1a3834510f1027e00e8835028604c4122845703c61984225809f0142213411c81bd0ee2180430b85c70422066c294828306a2052a04fc79507aa1d2c2ae854f0ab20f0c04f87010cbe0fd41f6834906a61994253819b03321e7a04fc09f0472201204dc6671146034c024816304ca0efc00880b10199016601a80330882036415f8053831a043a01cc10510bd00ce01a82bf003a00cc18486d700a61dfc01c864f0cc617dc0a3805910dd014e00e86630072148c32a4039806a0afc09a4033806a0afc01986cd00a500ce0518457006a0afc04c83090066026c225864f046e00e2051c035057e028c14a882b00a70c2436b877f00a6013a051c035057e026414a86c306121b5c04b844b0137207415c4035801e19a414780348077004c0514035806a00740884035817e198c0a283c1003a00d4332803b0b3214442c8830d0b1e11242b280d3077e02ac042809b0a3603cc32785450dde20bc32f83050ca900ee2cc85110b1e10bc2b2867f0e2e0d243ae865e806b051401d807b0aca16641e08483023e0c2418680ff0a3e007400780990cae19240698051006a02ac04d80e1040a0c6a01ac66d0b320ba401a80d50cd5038624185650782022c25085cf0b8e17fc31b85730aea17342848347094a05dc357403b828a159439684130e2e16641e08483023e0c2418680ff017e007404c86570cbe034c02880f10c92038433685ff006a02ac2c684a10076081408a864e828b03fc330411f8b26164421784f307c61f3c25241158636027c11c81bd0336128207fc01d01fe044633388910c9e07c418f831d027208fc0a240ff803a03fc33d866281ff166422588a50f42034c174866509e614541df85630906128c1a483f3010a0f9c324816301aa19ac23e40fb877a1c22079c229063503c609c801d063d03862b9857501c103be20d88cc81d7073c10a40e98e9a1294268818081a719cc06940d7830e16aa066c4250ee60e0205fc01d0cf502c61bd80be815710bc1f1403b897e19ba01ac865080211ea00ec00f003a19a2018c0a50f36217a00ec09903d6007200fc447071a1faa00ec03507820f7400e8317062a0afc16e856501d2007c33187b70c9200ec16e88610dae114c2c980310b2d)) (q (ReplayFast.packedGroup 6 0x86010865483f707ec32a405983c6016215ac3d90ca90ace1888654855b0b5432a418f831e1952152c82f0ca9077e0f181de829b053432a425f8e8a1952129c2530ca9096e3be865484a31ac432a422b8d3e195201bc0370ca907fe128865483eb07d432a41f784b619520f4c4ed0ca9076e12f8654838b0b6c32a41c383fe19520d5c01510d503ae19a822b033607a407541a585e60692085c1db0ca9036e0e181c5005a042a065c1f70ca901b61e184330ade15842bf84ff1012073c0d587d700b611842d985d701b601b42d685ff0195065e2b68196851f05ac15080e181c21952141c4e50c79050e0a281430d7d033606681388427158c39f4211849e0842050c4fb07520eb41d180af014210242c2857f0336154c2aa856d0c46128c2e682130a49028627d83a9075a0e8c21b843b09f212243ce851701410156141805481d3093c0744285872e0e0202ac0550701084e21c86468423055c15741ab90da016c2e3408f811e1ba42ea848b033218141c14149891606643f64147859e1952089c05b10da229a017c483068a0d1c0174047890612641a585870742120c0c4818b008d0076055801c80330d1400c40af886617f2023c5630696128c10881ab0ef2178c1e3804707ca044c44a40198906126424a818b0312138427480af003217342d583c9082a0f4a00cc147029216e400c836708ba07b61e983c5078619c20f4c2130bd902be2418563092a12640f681e90312062c1928321051e0b74142834b0c9e02bc0f54285835622cc2de85e284f713a4270834505ed099e1e1841907a5095612086e684431f5c33841bd84ca05ac05e4159803606f2078c291108d010610a833b02b20ce2014c3c104ca012c01480f1008202f2031c0630671070608c804e82b3056412c40978392012c02686ab05a6025a09cc14502720702106c215059108061c7838906cd07560c981d504fd07c60ca8787028906ae25184a7042206720d4c1ab0351068e13281a2835b06b429441d382821ca20bdc3c1086e05ea0e4c21505ca0cfa066c76b065603320e3c145027200cc0e0c29905fa1dac35381c8815b12fc056402380460a743054169851a2242078c04f115605a407880bb06920e920d1c27b0442013c45581a28163026403582970d6a19a2056c02d04ca0b8a049c2ad0aae0aca03ec29d0cc207041fc807d020e0b4203ec66101260a74058807d015902c6330829d03421bea056c6490162107405686610156024c1f982010cd1070632d8660834705a405d40b18cc209dc049829d05c21fda057c70d0cc102b6006865c811b0afc0d582ba810313cc267401f85fa0a12006c191001a0a74040808d003d00360568081001a0a7401381c103a5023605681a1001a0232056c00d010202c414e83170d4e0c9c142408d812209ec37b804e81030954056400d811a0684006808111620a740f886f3016d023614e81c70631007e04080b4801b02bc0d1829d003e003410a8265011a0cdc3b580270216072a006c00d011b099c19786ba801b023400f80af053a09a4152876b004e070c0e5827b0a8202d40068764811b007c057829d066e0bfc15b401f83460a74199832b011a00b413281f30386065415b820d010a007c2b18867085e17ec3c3408d853a0cac3898333056a0814182829d0e26068c33386690cbe023433041a3853a05140d181910633008c0e14317853a070c056802703a5055e0b48157009d0c56127828682a7054c1544307849e150a152c2a504d20cda12ac2551161016e230805b08bd0c1610a816b067d031614c8269018a085419c40c5842a031217dc5a90b6d098e285852a813f005404f40e1842a098a00ec34b09060d141c587630742128c391858706c2044c10886e30a420072002c0e101260014356418d828a20b40c642ef868a12543fa82ef0ab2121c03c83d300061064210861285ef0f4c1ed83c3078a1dbc0c4867085e30d2c251411b85260b3404e881b023609620c0c8bb03010ba63e48464819b09ac066410d821a06fa100c42f0d1e087a062c76b02da02c2061c0c3018a19c20fcc20103f2017c35c42d1828a1bea06ac2f305a20a4c06a833902361d12173c2dd035d0b960ac816d009d0b8e127836e859312fc16442e182d21ab2165c093053605ac05d826f80521dac389400b849e04cc13a815b00160b2a0a9c21502da05640a9421d843a0a1a12ec16d0ed50776026826e82ab01ec148871080e7055403940f184ba0daa015c3c103b9008619d834105fa1d1200fc02b0066065414f882b041a158c2b486610cce22b43c38483032213d4253801f00421f5c085835b069a180407885cc80570a7c415820d0b3609a43c587bb10aa15a40c8864900560b5e418865e85a720e43b581a100650b2e0ad827506d10b261278548858302740ac816d04b20af63b5833882a7013c12c81530a8d03a6132816b050d000600080e8811b159c04642bb852e0e4a056c2a50159055614d8154825b0b0c096411b82361d520f8c2a503e102c614c80b0800b012c002423d8ac208f215bc4570b410ad622b83fc82df115c0b742b188ae169a157c47f0cc50aae23c8662855311f433142a788f6198a145c4770cc50a1e240866282d305a4331416d82da198a0abc1570cc505660ac866285071094331416b82d6198a13bc3f70cc509d61fa866284cb) (ReplayFast.packedGroup 6 0x2ec27281b906ee1efc24d82830ab20e141d483e3003610c417d412584da0b0419f4123822a0b0418c41118fc61f9413c410d85e2081419f410b801a075c32740bb8ac21594178843c815b042c15c4095890604440864073842a193c0c5819302d604bc1448073049e099410c82af012a049c092801f024602ec0ca8229002606e204ac40d04b20c9c0564073832604bc144822b0826197c03982770cc20d14392407382d6085404a81ef04b20b3c03982950ef604d40a786fb036104be3278109021e04ba0c9c6430696043c321834b0212193c097c2e10cbd043e087837d06fe1dd40978265069e0bd2097c10f06fa0dfc3ba824f021204bc0c986f4825f093c097819382220d3c32e82f50156057c2f8821f055d04be25f864f090604bc0c5824f046e0432097c34f0cb9043e12781090906104c02a810f025e13cc109834902961bd425f85390c9e062c08682370cba0a4c056414b84ca09d432182db0cc104be2098095021e015408481f90be2093c241851f0a86151425f82290c9e062c43f8377036e13a40cc819b0ce216ac05c863100f61424321821304ca0d24086410f80aa093c0848095082602ac32e8215041a193c0c580ab0cba21fc27084e903f2043c2a2822904b206dc0ca8199003e046c338864305a2195a087c0ab0cba043c11182250065042604a8413021204540a580ab0cba085402a826f0cbe093c099800b041a1524330864f0452062c396807500f6190c15081bf002606f2084c09508260424055865d042a0c1c32f827b0395042604a84130be20c1c32f834501eb1c940d38660817b004c05e4095804e064c01ac0ab0cb9009e07a81eb050a08240f484db006a21fc0fa824f0be2151c114812f032a07a40138094806b07d412785f10c9e042411a803484130a140f481f509b604cc25f887f0c9d07d620984db039507ae20680348397123c32f41a7843e0c820c9c397034e0dfc0c941a7872e220407b41938eea0d3a091c2a1060903d607a839709aa220207ac0f501ef1f8c11540f58cba0bd429984db01560b7c08a82a5081a0844391865e81c30b9407040c582ca0b641a040b786060c0402740b3897e093c10a869a806b17c41904027804e00d404bc1eb0cb900d601380350512031404b876b0652098413483970c3a03dc1a881f4812f09a404b40ad842a0bc419f81c9049a0b7c1874027804e02b401a841300fa003407a830d0165009e0568035001a0a2410d820904ca069c32f80b7004e03d611e865c804f0c3417f804f04ae009c0e58531064102de0c180dc815b00d403e83dd0512064c08880ad0cbe064c26d872281671cb403a80b6806b00d41ab8289024501ce10a807302d60bc43b582fd04c20abc206832701661dd407a4123842a0e5c147835102450d5e265865c86a301643ba412382d60b6402083410246096201ac351006a08ac02c87e286a70bc418f4351872e1dd401a834f85b208aa1a6c24f02660dc21a5c2910c9d048e03f812304f10cd61a2818b0e35020e0998082859b0fe4088405383160a442b081ab09ca1e4411d805305061bfc02282cd075e21e430c8803010e16b2199c5611002139411d87fb00da1ea2183c133060d0cbe1848318865b0bfc18f410984ae0422135c1e901c905be2798115090609aa06cc0d902dd03f607e8648838b0714324415182a2192207bc0f70c910cae273864881eb03d4324416182c219220aec15d0c910b6616c864880ff01fc32440d181a2192215bc577056d043e2bb810e864f15dc22a43238b2e19a2190c58f0cd10c7e2c9866886331644334430f8b2a19a211ac2350cd10816102866886170c2c3344303860619a2180c3010cd10c36186866885ff0c3c33442f985f219a2178c2ff0cd10b7e28a86688597143c3344115822a19a2160c59b0cd100a60ab8028803b15ac00e41b18a6e06c214ac32b0581054e10a815284d715ac17840b7853a02da108c265042105262b3814883a710740e940cd85fe03320c6c2950319032e0d480ca841b09a4106421984ca0b2a0f1c21903c503ee13580fa803f0a6c00f423184620b7c18d431789e61e0c334422d845a19a2031c2930066018c14043118aca01f2184c3090cd10b361c283890935087e10f866880db105403640cb8fc607dc065410182021922160c76b064e09842a4400585420012115c293042a0b0202ac0550c91034e16680d283c308ac0fb81e101950b4e14c82d285eb0aec32e42e3878a1d3a0e0c27f0502058c0e042e18316037216dc07b0e590b5624284e1092d0b4603d8820817b0a5c05e405581b20152155c2770555028e051800f0c7d028e149864c800b028c00242cf84b20c12137c27b05dd089e03a807f0e3a19220d8c1150a6a06c2002c26f0009057e0af864883630a1c1f582ae833f099401687db005102de0ab80bd016e009c379416582ca1922081c4e50316014c19a8377008a040c0cf40d3842a034c02041a38e420d7c3fa40e98ae6186a014c029009d02be14b80b10796068c37d40a1842a03a2000c5ff0ffe01141388199030e0f0c38d838f0f2e000411340318522158c27d880d014202bc0cd852d0daa091c0d884dd09c61894018869681a70bd40b680d285930b3403942bb801e190a0fcc3c500f20f52072c0e50ca9035606a865483c707e432a41dd83c607720fec1fd0ca9))) (q (q (ReplayFast.packedGroup 6 0x7e00f81e70059008e0c186ea803f008c00c866705820bc400f8318805b008c327401f85be0a6c17888b1024a007c0274023801a006200ec48309ca1bac0c48495005e1eda00cc65d0072008c00e800f005a00643978643058e050409781d105ba152a00cc02d001e00e4011801d0cce011c32f80970032010a023c02d001e008c00e812f054606340e8802705fe22ba016c02d0072008c00782c7028210742a582dd08c20c5c267402d805a0aea021c2e7117100b6007801d004600e433384bf028200b402384e909c2010c0c64047805a199c25f8141083a011c0c64043883a119417b839d0686010a023c48d068611941ce804386e20b341b640398cba0aec00e800f00460134333865d00fe01f402383dd00860afc32f802d031a064401c404d85ea003c011801d0cba01fc28f82b10c72133c32f84f3065e1b2c0c880390151011e151807f110d00ae1a3848c8047008c00e8643001e06a4151802b083a011c33382b30cbe0d14392807c808f003c321801d0cba0a8c0d4802b083a0504188851f0562074c34884650cbe10bc03e80a9082e10e41cd832d03e207f406d4037831601ec38d8347083a1cac09d81370fae0b54174402381320bd200ec65d0996193c32e800f05ea0a5c00e8237031606dc0ca827f05ba0c24365831c803b0a5c3f2802b083a05040fc801d0cae2144161812d04620b7419287590b8e0f2c13f85ab0cc206540c3804504e222241c884cd00b9007613e83cc801f003c102801d0532053c08686a7046a0d4a00ec00f040a0d4c00e8099001e08d410f82f10526048200ec00f040a0074321816b05e20a6c19f80370cce01cc0114037840a0bc414d816b067e147c0ee80330796215c10b8661010a013c033803701f20aba01bc2650216197a011c2cf024e08d429f82a8803f1eac00f401d801e08143f1806280270b64031400f8cba003c321801d002600dc32e80130cc20a7401381570086197c132802280870d6c1a28355008e05140dd81310102199a00ec013003a197201bc3dd00f9007600780370be2199c321829d00fa0f042b28043004e02342bc801c806f003c321829d0086015c33381db004e055c026804f04c200dc3b24057811a01f42b283c1053a15e4013801d80ae197c1a282ef003a1c5c13383d309ba10440d7807901be19c432b82dd00de05e4049405782ae01f414e819e809b08d4196404383520a8c015c1c50175009e0d08104803707143f382b48027193c32e800f0c861974146865d017a004c2f886670036062c067401b8036199c05784c702a2197c17784e309ba0d14133862f048a0afc1618657015a055c041818703da16b407382e28037199c330801b0856029c09e865f048a00ac16e8565001e0a5c013827f0406065446185bb02b1006e3338661048a003c00d8565057e0b0c02b86570cbe02b4013c297016200a2009c65d017a04243338013034e09dc10f82df022a0fbc108810680271984034865f04ca093c02680e3004e062c11b81b7037e065400980950085009e01380e481c7159416f82970051009e01382a5045a0a2a034c069078215e41a2871702de1c94133807901c601bc0c385ad0c32043c18d824303660ecc1b34069857e0b1c1618657015a055c02b865f049e013445582110202013c129822d020601a41cc83808213042409c8151876e05a209cc2c3043e195c184831e821f0b7418c410982120914330856500560b7414b80b1050209fc01480850446219c217830e8213197c084842b027a1982084c65f0cc2015e1a2871701ce1c92021c11502660d340be8307072a220200dc4e503161c8443f81bf06ee011400d80c10b56106403c80b8803716e4318801b0086015c1314103859608d4124826a809b013409c40bd86ae02f2080c265062903d61148174817b02f417a40898aca1bac0228088817b193c05e815f01ea197411b85f102020994127810f050d04060c5865f05c2042408a810104ee0d540db8195026104062f882a7043a087c116835503020e0207ac0bd0316197433380cf89ca1bac08184ce817b193c0af80bd0be2033c132824f050e0abc02a82350201033e0e2807f06ba197c1a281c500fe17c40af80dd022a033c20980f4817b1974333807f038a0544132835d00fe057c12280bd037d05460e2807f048a057c263865f06ba020e1a280dd0e3606dc3b7819507a6047c0b9841306aa0e7410f82aa80d70b04041806a828f0a641798147026a20cc172414f85e20a643b682e4827308d4108413583ee1e62089c2dd0f6204e2010c02104ba044a047c08f0309049e160830f046a0b3a031c2f100c5048e010815102c2097c15e411386720cec0ff82e4820b0c3413f4101859609aa056c30b0159033e1958100816b073c089409182761a22035c0b7024500e614b803900d604ba01cc2790072195c2d88141024e033a035c4cb005a04d403582810d8202d2035c07d0ac6021404886e10aa210e421881050ccd00e62b180190cbe01ac32782370072062c39d406b813201ac189802d026a0c9418e812905ba02d413f809103e2154427982b1063104d6114823f03e6199a097c0190cbd049e1518127028200643d983250cbe199c11481f2824f0afc16380bb80fe09e2028c00d0c9e0a6c0bb816705e20494333823b00a2026401983cb10ae065433080850316) (ReplayFast.packedGroup 6 0x3c2b08003015601b4005841d027601ec3db86a1027e1d2c20f855d039e001c27b858105da083c103820b0faa14a401684931111001e0078561000620043fd806d000e02ac000824b0faa1a5a005c0010192001c28f8003001e0adc32782990245001e00780ab0cba147c00380030002003c15b80d50cad001e007856100060024018806d05221fec400800b0182001c0c3887d078a01dc13980f301d203bc34b400b8bbe171c00a8247092100260098642800f035c0604003803e002c0018001000e0a2414880090c85000e001800702ca00040648667042a0272001c00d0005002603f81108007001c000800302ca0324179825b00aa0a4c19b832b04be034407e4003801e002c321800702ca1584008841300aa1e5432b84c90ae21fec00b8009008a123441285ab00060d1c04f86130b8e0bac401843f0fa6031c08b40178526000400b80750221005e271800f0ac21fec40a83db01721a5c045849310c5002e00780ab0016001c000801b0c99002e00080070066193a003c01f0002008c00b80130c8601ec00f800b0e961cb41ed8343052600043f1800f0296198401e802102e2056c08883ed000e08e41f4400b803e0064149800a8033108420c800f002e0d6c009864300f6007414881370031002e209800f0026190c03d801d0522007c00087e309ba0084013800b00220cdc0a6883b045219840ca81b709261a92005c421083201ec148813705ca05b410181c10d2e0524005402785e60cc400840178026190c03d801d052204dc32f8345002e1e8c38a87f50e9e0d9c1008187004e0f143e240278026190c03d801d0832197c3d182ef030e21f2011c0f70ccd007600f80010fc600743278023053e199c02080e1044a02ca011c00f003a007c000864f053e051c32b811303a9007632f801f00021f8c17784db0c9e0ab40fb818e8033011400584f70a4e14a41d782330e65004e00f800d8002070a005c07b0ac204ac0768087032e19c2004c00f09f61bac0d6880c800b003c055864f00020014004865d0c8620c401940098002197411382ac800b0004333865d0cbe12fc156800704a10006002800103ae001400084e5003e193c14f82ef05b2068a002c001001e0024005800500a6190a002c01f0002003c00581e700121584150865f000a05dc330804b009200a2005c64f003e002432f81c70906003c00084fb09ca1bac0c4880d092a14a4293822f033a0d1c12086108013002400780ab00021974327865f038e003400e80228013000411d818b001e13940368019066601141bb8379039a095414185eb09fe13dc3ce81d9017e1822000c6670012009c327818b00260d2c0d580010cbe005c1a283350e420d9c24c807709d2187c1d940018002004c00480270c9e003c0c580ab0cba01cc1ad824f001604cc0a98661085e0f044338089010a136c149822b052a0a02000c009004e193c009800f0ac20ddc0c580ab0cba085424186eb09d2046c1a786570ae20004168833d0ce1009e00780ab0cba0a7c13481430012003c055865d053e085413480c5002601ec0698657058a009c32f802b05a61c5c330402b868a012c0e482dd0906125435784e909c206240f280c30125009e115829f042a09a4062807b097e03340e4833f0d561aa409480850075004e00780090156197410a86430592195c2b882a102d6158400680730c9e02840c5802702ee004c025804904c209b41ee81c905520b74217832700b215142798588804f037432f40138c8619842b482770fed00263338009002601ec38e801f0cbe009c3278291006d009e20e807b0e5a198414f84bf05a6064441f40138c86007c004841d001e1584006864f0026197c00c8377000a198421b858b016a016c2b787c8802710741374009803e0b6401380990fce004c3f3800f003e00ac16c802701320a4c13c803f0cbe00242b8865701fe20ec37c86bd03be05fc08e4009826605ec330815b001100ae00f82d9004e02643f3802b0027060c0c5801304f100ae3f3800f0ac2120c013801f05b20a4c13c8191034a193c32b8291035615c4038880101d60cf42d740278c86007c16c800f0542057403f8279085a021436c8568803f00d40074009823e058c00483bd1071006620d84e90055004e14f80a2801f004c00c800f003e009c148829305e20a04042802f02760f7a017c2930fce0442013c013003200960e18642803f004c00c87e3001e193c14f81f7055a01d401786430072011c16088310cbe0bc400f8135004e0a043508119068600940c780d9036a01940214047835207dc14f87e303f60d0417c80b703c6017c03080cb09ae078201cc64f00260064019c7e7055900be00981c30031004e0078039005e08ec0c5801300320bc40198051032a190c14881b68087026c19140398cce00bc00980190072190c0c580430cbe0bc4019819501e1010e1488115026603d4035403980260064028800e805f193c00c8013003f0bc40d740138032003c00f801300720b0401786430086046c32b404390fe13842748071005900be017803983ce199a009c01f0032003c00986670072007600e86428073003c00c801f0026199c011c2d909ca193c37581830fce1d6a009c2c10026190c3278269053e0b041788281004e0cfc08c804f05ae03ec26d80230b4900be1608012805b107403d81f90441)) (q (ReplayFast.packedGroup 1 0x15840018007000a002420e81f900020a440aa813b00f6024432f8461014a1984217843b010a023a000c00100490026000802e800f003c055865d0012) (ReplayFast.packedGroup 0 0x3c055865d001e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2272157 : (runProg 6 (evenMask 217) (s2272157,get4 s2272157 0) p2272157).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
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
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h52 h58 h62 h64 h66 h90 h91 h122 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u90 Z2976 90) 121) 122)
  have u126 := (R u122 (R u121 (R u90 Z2979 90) 121) 122)
  have u114 := (R u122 (R u121 (R u90 Z2981 90) 121) 122)
  have u106 := (R u122 (R u121 (R u90 Z2982 90) 121) 122)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3935 u62 62) u126 126)
  have u33 := (R (R Z4099 u62 62) u126 126)
  have u39 := (R (R Z4128 u62 62) u126 126)
  have u103 := (R (R Z4129 u62 62) u126 126)
  have u42 := (R (R (R Z4138 u62 62) u106 106) u126 126)
  have u50 := (R (R (R Z4156 u62 62) u114 114) u126 126)
  have u60 := (R (R (R Z4165 u62 62) u124 124) u126 126)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2272157 := ⟨⟨⟨⟨⟨(R u1 Z15 1),Z1128,(R (R Z2273 u106 106) u124 124),Z3644⟩,⟨(R u90 (R u66 Z480 66) 90),(R (R u91 (R Z1390 u89 89) 91) u123 123),Z2487,(R u90 (R u66 Z480 66) 90)⟩,⟨Z704,Z1588,Z2817,Z704⟩,⟨(R Z833 u145 145),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R (R Z3233 u64 64) u191 191),(R Z833 u145 145)⟩⟩,⟨⟨(R u66 Z179 66),(R u71 Z1172 71),(R u42 Z2347 42),Z3742⟩,⟨Z557,(R u90 Z1432 90),Z2607,Z557⟩,⟨(R u71 Z746 71),(R (R Z1630 u64 64) u160 160),Z2862,(R u71 Z746 71)⟩,⟨(R u91 Z948 91),Z2023,(R (R Z3311 u124 124) u126 126),(R u91 Z948 91)⟩⟩,⟨⟨(R u7 Z304 7),Z1198,Z2401,Z3945⟩,⟨Z602,Z1502,(R (R Z2694 u114 114) u124 124),Z602⟩,⟨Z774,Z1658,Z2902,Z774⟩,⟨Z1002,(R u57 (R u42 Z2067 42) 57),Z3373,Z1002⟩⟩,⟨⟨(R u71 Z365 71),Z1222,(R (R (R Z2458 u44 44) u64 64) u176 176),(R (R Z4145 u62 62) u126 126)⟩,⟨Z664,Z1556,(R u50 Z2760 50),Z664⟩,⟨Z798,(R (R (R Z1839 u44 44) u52 52) u164 164),(R u60 (R u57 Z3000 57) 60),Z798⟩,⟨(R (R Z1075 u69 69) u81 81),(R (R Z2191 u44 44) u171 171),Z3501,(R (R Z1075 u69 69) u81 81)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z64 65) 66),(R u7 Z1139 7),(R u37 Z2294 37),Z3661⟩,⟨Z497,Z1394,(R u57 Z2499 57),Z497⟩,⟨(R u7 Z714 7),(R u91 Z1592 91),(R Z2830 u39 39),(R u7 Z714 7)⟩,⟨(R u50 Z871 50),(R u37 Z1908 37),(R Z3237 u191 191),(R u50 Z871 50)⟩⟩,⟨⟨Z185,Z1182,(R (R Z2378 u106 106) u126 126),Z3756⟩,⟨(R (R Z571 u44 44) u140 140),Z1448,(R (R Z2619 u52 52) u179 179),(R (R Z571 u44 44) u140 140)⟩,⟨Z758,Z1635,(R (R (R Z2881 u52 52) u64 64) u184 184),Z758⟩,⟨(R (R Z966 u67 67) u81 81),Z2028,Z3318,(R (R Z966 u67 67) u81 81)⟩⟩,⟨⟨(R u71 Z320 71),Z1202,Z2411,(R (R Z3978 u62 62) u126 126)⟩,⟨Z618,(R (R Z1525 u26 26) u62 62),Z2700,Z618⟩,⟨Z778,Z1765,Z2911,Z778⟩,⟨Z1021,(R u57 Z2083 57),Z3385,Z1021⟩⟩,⟨⟨Z386,Z1226,Z2463,(R (R Z4167 u62 62) u126 126)⟩,⟨(R Z673 u142 142),Z1568,(R u50 Z2772 50),(R Z673 u142 142)⟩,⟨Z802,Z1865,(R u57 Z3011 57),Z802⟩,⟨Z1089,Z2203,Z3521,Z1089⟩⟩⟩,⟨⟨⟨(R u66 Z87 66),(R u7 Z1148 7),(R u101 Z2317 101),Z3668⟩,⟨(R u91 Z525 91),(R u60 Z1414 60),(R u50 Z2551 50),(R u91 Z525 91)⟩,⟨(R u7 Z722 7),Z1603,Z2837,(R u7 Z722 7)⟩,⟨(R u90 (R u66 Z904 66) 90),(R u37 Z1913 37),(R (R Z3259 u123 123) u125 125),(R u90 (R u66 Z904 66) 90)⟩⟩,⟨⟨(R (R Z269 u2 2) u5 5),Z1187,Z2383,Z3820⟩,⟨Z581,(R Z1470 u157 157),(R (R Z2642 u113 113) u123 123),Z581⟩,⟨Z764,Z1642,Z2886,Z764⟩,⟨Z976,(R Z2034 u39 39),Z3324,Z976⟩⟩,⟨⟨Z334,Z1210,Z2427,Z4009⟩,⟨Z628,(R u90 Z1531 90),(R u37 Z2716 37),Z628⟩,⟨Z787,(R (R (R Z1791 u3 3) u33 33) u39 39),(R u57 Z2922 57),Z787⟩,⟨Z1028,(R u42 Z2135 42),Z3424,Z1028⟩⟩,⟨⟨(R u1 Z401 1),(R u57 Z1253 57),Z2473,(R u1 Z401 1)⟩,⟨Z680,(R Z1579 u27 27),(R (R Z2804 u114 114) u126 126),Z680⟩,⟨Z807,Z1870,(R u57 Z3118 57),Z807⟩,⟨(R Z1099 u150 150),(R (R Z2220 u105 105) u123 123),Z3598,(R Z1099 u150 150)⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),(R u71 Z1163 71),(R u42 Z2336 42),Z3691⟩,⟨Z546,(R u91 Z1425 91),(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178),Z546⟩,⟨(R u71 Z736 71),Z1614,(R Z2855 u103 103),(R u71 Z736 71)⟩,⟨Z921,(R u101 Z1940 101),Z3298,Z921⟩⟩,⟨⟨Z287,Z1194,Z2389,Z3854⟩,⟨Z596,(R (R Z1495 u89 89) u125 125),Z2679,Z596⟩,⟨Z770,Z1654,Z2892,Z770⟩,⟨(R (R Z993 u52 52) u148 148),Z2054,Z3352,(R (R Z993 u52 52) u148 148)⟩⟩,⟨⟨(R u7 Z342 7),Z1217,Z2437,Z4067⟩,⟨Z652,(R u90 Z1538 90),(R u101 Z2742 101),Z652⟩,⟨Z794,(R (R (R Z1817 u67 67) u97 97) u103 103),(R u57 Z2926 57),Z794⟩,⟨(R Z1049 u5 5),(R (R (R u42 Z2142 42) u58 58) u170 170),Z3446,(R Z1049 u5 5)⟩⟩,⟨⟨(R u42 Z447 42),(R u90 (R Z1335 u89 89) 90),Z2483,(R u42 Z447 42)⟩,⟨Z699,Z1583,Z2810,Z699⟩,⟨(R u1 Z817 1),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3225,(R u1 Z817 1)⟩,⟨Z1124,Z2258,Z3604,Z1124⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u33 33),Z1129,Z2276,Z3645⟩,⟨(R u90 (R u66 Z483 66) 90),(R (R u91 (R Z1391 u89 89) 91) u123 123),(R u57 (R u50 Z2490 50) 57),(R u90 (R u66 Z483 66) 90)⟩,⟨Z705,Z1589,Z2821,Z705⟩,⟨Z864,Z1905,(R (R Z3234 u64 64) u191 191),Z864⟩⟩,⟨⟨(R u66 Z181 66),(R u71 Z1174 71),(R Z2353 u62 62),Z3746⟩,⟨(R (R Z568 u44 44) u140 140),(R u90 Z1434 90),(R (R Z2615 u52 52) u179 179),(R (R Z568 u44 44) u140 140)⟩,⟨(R u71 Z748 71),(R (R Z1631 u64 64) u160 160),Z2869,(R u71 Z748 71)⟩,⟨Z950,Z2025,(R (R Z3312 u124 124) u126 126),Z950⟩⟩,⟨⟨(R u7 Z305 7),Z1199,(R Z2404 u39 39),(R (R Z3958 u62 62) u126 126)⟩,⟨Z605,Z1503,(R (R Z2695 u114 114) u124 124),Z605⟩,⟨Z775,Z1712,Z2906,Z775⟩,⟨Z1017,(R u57 (R u42 Z2070 42) 57),Z3375,Z1017⟩⟩,⟨⟨(R u71 Z368 71),Z1223,(R (R (R Z2460 u44 44) u64 64) u176 176),(R (R Z4151 u62 62) u126 126)⟩,⟨Z665,Z1557,(R u50 Z2765 50),Z665⟩,⟨Z799,(R (R (R Z1842 u44 44) u52 52) u164 164),(R u60 (R u57 Z3001 57) 60),Z799⟩,⟨Z1076,(R (R Z2193 u44 44) u171 171),Z3505,Z1076⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z65 65) 66),(R u7 Z1143 7),(R Z2299 u173 173),Z3663⟩,⟨Z500,Z1411,(R u57 Z2503 57),Z500⟩,⟨(R u7 Z716 7),Z1594,(R Z2832 u39 39),(R u7 Z716 7)⟩,⟨(R u50 Z877 50),(R u37 Z1909 37),Z3247,(R u50 Z877 50)⟩⟩,⟨⟨Z186,Z1183,(R (R Z2380 u106 106) u126 126),Z3757⟩,⟨(R (R Z572 u44 44) u140 140),Z1451,Z2627,(R (R Z572 u44 44) u140 140)⟩,⟨Z759,Z1636,(R (R Z2882 u52 52) u184 184),Z759⟩,⟨Z970,Z2029,Z3319,Z970⟩⟩,⟨⟨(R u71 Z321 71),Z1203,Z2414,Z3980⟩,⟨(R Z620 u5 5),(R (R Z1526 u26 26) u62 62),(R u37 Z2703 37),(R Z620 u5 5)⟩,⟨Z780,Z1773,(R u57 Z2919 57),Z780⟩,⟨Z1022,(R u42 Z2122 42),Z3386,Z1022⟩⟩,⟨⟨(R u1 Z389 1),Z1227,Z2464,(R u1 Z389 1)⟩,⟨(R Z674 u142 142),Z1569,(R Z2777 u62 62),(R Z674 u142 142)⟩,⟨Z803,Z1866,(R u57 Z3013 57),Z803⟩,⟨Z1091,Z2214,Z3524,Z1091⟩⟩⟩,⟨⟨⟨Z141,(R u7 Z1149 7),Z2329,Z3670⟩,⟨(R u91 Z529 91),(R u91 (R u90 Z1421 90) 91),(R u50 Z2560 50),(R u91 Z529 91)⟩,⟨(R u7 Z723 7),Z1606,Z2839,(R u7 Z723 7)⟩,⟨(R u90 (R u66 Z907 66) 90),(R u101 Z1933 101),(R (R Z3260 u123 123) u125 125),(R u90 (R u66 Z907 66) 90)⟩⟩,⟨⟨(R (R Z270 u2 2) u5 5),Z1189,Z2385,Z3823⟩,⟨Z591,(R Z1471 u157 157),(R (R Z2644 u113 113) u123 123),Z591⟩,⟨Z765,Z1647,Z2887,Z765⟩,⟨Z982,(R Z2035 u39 39),Z3327,Z982⟩⟩,⟨⟨(R u7 Z339 7),Z1212,(R Z2430 u103 103),Z4010⟩,⟨Z635,(R u90 Z1532 90),(R u37 Z2719 37),Z635⟩,⟨Z788,Z1799,(R u57 Z2923 57),Z788⟩,⟨Z1041,(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),Z3425,Z1041⟩⟩,⟨⟨(R Z410 u137 137),(R u57 Z1254 57),Z2476,(R Z410 u137 137)⟩,⟨Z687,(R u91 Z1580 91),Z2806,Z687⟩,⟨Z809,(R u37 Z1875 37),(R u57 Z3123 57),Z809⟩,⟨(R Z1102 u150 150),(R (R Z2222 u105 105) u123 123),Z3599,(R Z1102 u150 150)⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),(R u71 Z1167 71),(R u42 Z2340 42),Z3692⟩,⟨Z547,(R u91 Z1426 91),(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z547⟩,⟨(R u71 Z739 71),(R Z1627 u160 160),(R Z2856 u103 103),(R u71 Z739 71)⟩,⟨Z924,(R u101 Z1941 101),Z3299,Z924⟩⟩,⟨⟨Z288,Z1195,Z2392,Z3866⟩,⟨Z597,(R (R Z1496 u89 89) u125 125),Z2680,Z597⟩,⟨Z771,Z1655,Z2893,Z771⟩,⟨(R (R Z994 u52 52) u148 148),Z2055,Z3353,(R (R Z994 u52 52) u148 148)⟩⟩,⟨⟨(R u7 Z343 7),Z1219,Z2439,Z4071⟩,⟨Z653,(R u90 Z1543 90),Z2753,Z653⟩,⟨Z795,Z1818,(R u57 Z2927 57),Z795⟩,⟨Z1051,(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),Z3469,Z1051⟩⟩,⟨⟨(R u42 Z453 42),(R u91 Z1384 91),Z2484,(R u42 Z453 42)⟩,⟨Z701,(R u91 Z1584 91),Z2811,Z701⟩,⟨(R u1 Z823 1),(R u101 Z1891 101),Z3227,(R u1 Z823 1)⟩,⟨Z1125,Z2267,Z3610,Z1125⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),(R u7 Z1135 7),(R u37 Z2278 37),Z3647⟩,⟨Z493,(R (R u91 Z1392 91) u123 123),(R u57 (R u50 Z2493 50) 57),Z493⟩,⟨(R u7 Z710 7),(R u91 Z1590 91),Z2824,(R u7 Z710 7)⟩,⟨Z865,(R u37 Z1906 37),(R (R Z3235 u64 64) u191 191),Z865⟩⟩,⟨⟨(R u66 Z183 66),(R u71 Z1175 71),Z2359,Z3752⟩,⟨(R (R Z569 u44 44) u140 140),Z1437,(R (R Z2616 u52 52) u179 179),(R (R Z569 u44 44) u140 140)⟩,⟨(R u71 Z749 71),(R (R Z1632 u64 64) u160 160),Z2875,(R u71 Z749 71)⟩,⟨(R u91 Z952 91),Z2026,(R Z3315 u124 124),(R u91 Z952 91)⟩⟩,⟨⟨(R u7 Z314 7),Z1200,(R Z2406 u39 39),Z3961⟩,⟨Z609,Z1508,(R (R Z2697 u114 114) u124 124),Z609⟩,⟨Z776,(R u50 (R u42 Z1726 42) 50),Z2909,Z776⟩,⟨Z1018,(R u57 (R u42 Z2074 42) 57),Z3382,Z1018⟩⟩,⟨⟨(R u71 Z369 71),Z1224,(R (R (R Z2461 u44 44) u64 64) u176 176),(R (R Z4160 u62 62) u126 126)⟩,⟨Z668,Z1562,(R u50 Z2766 50),Z668⟩,⟨Z800,(R (R (R Z1843 u44 44) u52 52) u164 164),(R u60 (R u57 Z3002 57) 60),Z800⟩,⟨Z1083,(R (R Z2194 u44 44) u171 171),Z3506,Z1083⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z66 65) 66),(R u7 Z1145 7),(R u101 Z2304 101),Z3665⟩,⟨(R (R Z514 u3 3) u27 27),(R u60 Z1412 60),(R u57 Z2506 57),(R (R Z514 u3 3) u27 27)⟩,⟨(R u7 Z719 7),(R u91 Z1597 91),Z2833,(R u7 Z719 7)⟩,⟨(R u90 Z901 90),(R u37 Z1910 37),Z3257,(R u90 Z901 90)⟩⟩,⟨⟨Z187,Z1184,(R (R Z2381 u106 106) u126 126),Z3810⟩,⟨Z577,(R Z1468 u157 157),Z2639,Z577⟩,⟨Z761,Z1639,(R (R (R Z2884 u52 52) u64 64) u184 184),Z761⟩,⟨Z971,Z2031,Z3321,Z971⟩⟩,⟨⟨(R u71 Z330 71),Z1205,Z2418,Z3984⟩,⟨(R Z621 u5 5),(R u90 Z1527 90),(R u37 Z2710 37),(R Z621 u5 5)⟩,⟨Z782,(R (R (R Z1787 u3 3) u33 33) u39 39),(R u57 Z2920 57),Z782⟩,⟨Z1023,(R u42 Z2124 42),Z3388,Z1023⟩⟩,⟨⟨(R u1 Z392 1),Z1228,Z2465,(R u1 Z392 1)⟩,⟨(R Z675 u142 142),(R Z1574 u27 27),Z2783,(R Z675 u142 142)⟩,⟨Z804,Z1867,(R u57 Z3116 57),Z804⟩,⟨Z1094,(R (R Z2217 u105 105) u123 123),Z3545,Z1094⟩⟩⟩,⟨⟨⟨Z158,(R Z1151 u151 151),(R u42 Z2330 42),Z3689⟩,⟨(R u91 Z538 91),(R u91 (R u90 Z1422 90) 91),(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178),(R u91 Z538 91)⟩,⟨(R u7 Z725 7),Z1608,Z2841,(R u7 Z725 7)⟩,⟨Z917,(R u101 Z1937 101),(R Z3262 u123 123),Z917⟩⟩,⟨⟨(R u66 Z284 66),Z1191,Z2386,Z3824⟩,⟨Z593,(R Z1472 u157 157),(R Z2645 u123 123),Z593⟩,⟨Z768,Z1650,Z2890,Z768⟩,⟨(R Z991 u148 148),Z2051,Z3328,(R Z991 u148 148)⟩⟩,⟨⟨(R u7 Z340 7),Z1213,(R Z2434 u103 103),(R (R Z4015 u62 62) u126 126)⟩,⟨(R (R Z647 u69 69) u73 73),Z1534,(R u101 Z2729 101),(R (R Z647 u69 69) u73 73)⟩,⟨Z790,(R (R (R Z1813 u67 67) u97 97) u103 103),(R u57 Z2924 57),Z790⟩,⟨(R Z1046 u5 5),(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),Z3427,(R Z1046 u5 5)⟩⟩,⟨⟨Z440,(R u122 (R u90 Z1329 90) 122),Z2477,Z440⟩,⟨Z697,Z1581,Z2807,Z697⟩,⟨Z810,(R u37 Z1876 37),(R u57 Z3124 57),Z810⟩,⟨Z1122,Z2254,Z3601,Z1122⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),(R u71 Z1169 71),(R u42 Z2342 42),Z3694⟩,⟨Z548,(R u91 Z1428 91),Z2594,Z548⟩,⟨(R u71 Z742 71),(R (R Z1628 u64 64) u160 160),(R Z2858 u103 103),(R u71 Z742 71)⟩,⟨(R (R Z938 u3 3) u27 27),Z2011,Z3300,(R (R Z938 u3 3) u27 27)⟩⟩,⟨⟨(R u66 Z290 66),Z1196,Z2394,Z3868⟩,⟨Z598,(R (R Z1498 u89 89) u125 125),Z2683,Z598⟩,⟨Z772,Z1656,Z2894,Z772⟩,⟨(R (R Z995 u52 52) u148 148),Z2056,Z3357,(R (R Z995 u52 52) u148 148)⟩⟩,⟨⟨(R u7 Z344 7),Z1220,Z2450,(R (R Z4077 u62 62) u126 126)⟩,⟨Z654,Z1553,(R u50 Z2754 50),Z654⟩,⟨Z796,Z1825,(R u57 Z2928 57),Z796⟩,⟨Z1058,Z2170,Z3475,Z1058⟩⟩,⟨⟨(R u66 Z477 66),(R u91 (R Z1388 u89 89) 91),Z2485,(R u66 Z477 66)⟩,⟨Z702,(R u91 Z1585 91),Z2813,Z702⟩,⟨(R u1 Z825 1),(R u101 Z1892 101),Z3231,(R u1 Z825 1)⟩,⟨Z1126,(R (R Z2270 u106 106) u124 124),Z3611,Z1126⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),(R u7 Z1137 7),(R u37 Z2291 37),Z3651⟩,⟨Z494,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R u57 (R u50 Z2497 50) 57),Z494⟩,⟨(R u7 Z713 7),(R u91 Z1591 91),(R Z2829 u39 39),(R u7 Z713 7)⟩,⟨(R u50 Z868 50),(R u37 Z1907 37),(R (R Z3236 u64 64) u191 191),(R u50 Z868 50)⟩⟩,⟨⟨Z184,Z1177,Z2370,Z3754⟩,⟨(R (R Z570 u44 44) u140 140),Z1447,(R (R Z2618 u52 52) u179 179),(R (R Z570 u44 44) u140 140)⟩,⟨(R u71 Z751 71),Z1634,(R (R (R Z2880 u52 52) u64 64) u184 184),(R u71 Z751 71)⟩,⟨(R u91 Z961 91),Z2027,(R (R Z3316 u124 124) u126 126),(R u91 Z961 91)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1201,(R Z2408 u39 39),Z3965⟩,⟨Z615,Z1514,(R (R Z2699 u114 114) u124 124),Z615⟩,⟨Z777,(R u50 (R u42 Z1729 42) 50),Z2910,Z777⟩,⟨Z1020,(R u57 Z2080 57),Z3384,Z1020⟩⟩,⟨⟨(R u71 Z370 71),Z1225,Z2462,(R (R Z4163 u62 62) u126 126)⟩,⟨Z671,Z1563,Z2769,Z671⟩,⟨Z801,(R (R (R Z1844 u44 44) u52 52) u164 164),(R u57 Z3010 57),Z801⟩,⟨Z1087,(R (R Z2195 u44 44) u171 171),Z3519,Z1087⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z71 65) 66),(R u7 Z1146 7),(R u101 Z2311 101),Z3666⟩,⟨(R (R Z519 u3 3) u27 27),(R u60 Z1413 60),(R u50 Z2547 50),(R (R Z519 u3 3) u27 27)⟩,⟨(R u7 Z720 7),(R u91 Z1598 91),Z2834,(R u7 Z720 7)⟩,⟨(R u66 Z902 66),(R u37 Z1911 37),(R (R Z3258 u123 123) u125 125),(R u66 Z902 66)⟩⟩,⟨⟨Z247,Z1186,Z2382,Z3816⟩,⟨Z579,(R Z1469 u157 157),(R (R Z2641 u113 113) u123 123),Z579⟩,⟨Z762,Z1641,(R (R (R Z2885 u52 52) u64 64) u184 184),Z762⟩,⟨Z973,(R Z2033 u39 39),Z3322,Z973⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1209,Z2420,(R (R Z3997 u62 62) u126 126)⟩,⟨(R Z625 u5 5),Z1528,(R u37 Z2712 37),(R Z625 u5 5)⟩,⟨Z785,(R (R (R Z1788 u3 3) u33 33) u39 39),(R u57 Z2921 57),Z785⟩,⟨Z1025,(R u42 Z2126 42),Z3390,Z1025⟩⟩,⟨⟨(R u1 Z398 1),Z1231,Z2469,(R u1 Z398 1)⟩,⟨(R Z678 u142 142),(R Z1578 u27 27),Z2795,(R Z678 u142 142)⟩,⟨Z806,Z1869,(R u57 Z3117 57),Z806⟩,⟨(R Z1097 u150 150),(R Z2218 u105 105),Z3550,(R Z1097 u150 150)⟩⟩⟩,⟨⟨⟨Z161,(R u71 Z1161 71),Z2333,Z3690⟩,⟨(R (R Z541 u67 67) u73 73),(R u91 (R u90 Z1423 90) 91),(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178),(R (R Z541 u67 67) u73 73)⟩,⟨(R Z728 u143 143),Z1609,Z2843,(R Z728 u143 143)⟩,⟨Z918,(R u101 Z1939 101),(R (R Z3263 u123 123) u125 125),Z918⟩⟩,⟨⟨(R u66 Z285 66),Z1193,Z2388,Z3825⟩,⟨Z595,(R Z1473 u157 157),(R (R Z2646 u113 113) u123 123),Z595⟩,⟨Z769,Z1653,Z2891,Z769⟩,⟨(R (R Z992 u52 52) u148 148),Z2052,Z3351,(R (R Z992 u52 52) u148 148)⟩⟩,⟨⟨(R u7 Z341 7),Z1215,Z2435,(R (R Z4063 u62 62) u126 126)⟩,⟨(R (R Z651 u69 69) u73 73),(R u90 Z1537 90),(R u101 Z2736 101),(R (R Z651 u69 69) u73 73)⟩,⟨Z791,(R (R (R Z1814 u67 67) u97 97) u103 103),(R u57 Z2925 57),Z791⟩,⟨(R Z1047 u5 5),(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),Z3443,(R Z1047 u5 5)⟩⟩,⟨⟨(R u42 Z444 42),(R u122 (R u90 Z1330 90) 122),Z2482,(R u42 Z444 42)⟩,⟨Z698,Z1582,Z2808,Z698⟩,⟨(R u1 Z814 1),(R u37 Z1885 37),Z3211,(R u1 Z814 1)⟩,⟨Z1123,Z2256,Z3602,Z1123⟩⟩⟩,⟨⟨⟨(R u66 Z178 66),(R u71 Z1171 71),Z2344,Z3696⟩,⟨Z551,(R u90 Z1431 90),Z2606,Z551⟩,⟨(R u71 Z745 71),(R (R Z1629 u64 64) u160 160),Z2859,(R u71 Z745 71)⟩,⟨(R (R Z943 u3 3) u27 27),Z2022,Z3310,(R (R Z943 u3 3) u27 27)⟩⟩,⟨⟨Z293,Z1197,Z2398,Z3940⟩,⟨Z599,Z1500,Z2692,Z599⟩,⟨Z773,Z1657,Z2895,Z773⟩,⟨(R (R Z996 u52 52) u148 148),Z2057,Z3372,(R (R Z996 u52 52) u148 148)⟩⟩,⟨⟨(R u71 Z362 71),Z1221,(R (R (R Z2456 u44 44) u64 64) u176 176),(R (R Z4112 u62 62) u126 126)⟩,⟨Z659,Z1555,Z2757,Z659⟩,⟨Z797,Z1831,(R (R (R u57 Z2929 57) u58 58) u185 185),Z797⟩,⟨(R (R Z1072 u69 69) u81 81),Z2188,Z3500,(R (R Z1072 u69 69) u81 81)⟩⟩,⟨⟨(R u90 Z478 90),(R (R u91 (R Z1389 u89 89) 91) u123 123),Z2486,(R u90 Z478 90)⟩,⟨Z703,(R u91 Z1586 91),Z2815,Z703⟩,⟨(R u1 Z830 1),(R u101 Z1901 101),(R (R Z3232 u64 64) u191 191),(R u1 Z830 1)⟩,⟨Z1127,(R (R Z2272 u106 106) u124 124),Z3613,Z1127⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2272157 ok2272157)
