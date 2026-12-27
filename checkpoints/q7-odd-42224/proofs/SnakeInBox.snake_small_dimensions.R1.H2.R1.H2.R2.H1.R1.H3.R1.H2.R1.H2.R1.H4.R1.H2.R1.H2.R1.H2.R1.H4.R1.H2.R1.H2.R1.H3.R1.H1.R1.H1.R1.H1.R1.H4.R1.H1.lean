import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2461461 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 12482773050) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3557187603) (lf 53332690034719) (lf 141304358887615)) (node (node (lf 1220629) (lf 16107823216) (lf 1220629) (lf 1220629)) (lf 11658900732827557789724) (lf 1044962122311188646) (lf 3244331)) (node (lf 15235113123) (lf 876623) (lf 68727060930605) (lf 3285391)) (node (lf 6789194545579406164104) (lf 5704818709) (lf 1007735) (lf 94568469331996))) (node (node (node (lf 13221666949) (lf 13422362688) (lf 13221666949) (lf 13221666949)) (lf 101167217918100) (lf 141302345490653) (lf 141304224686305)) (node (node (lf 2214797321) (lf 131956428636256) (lf 2214797321) (lf 2214797321)) (lf 1441187619047604256) (lf 66527500738601) (lf 3522881)) (node (lf 125905424130211) (lf 5436448781) (lf 139104127590573) (lf 3473785)) (node (lf 1417261) (lf 6510256153) (lf 1728691) (lf 139648446742556))) (node (node (node (lf 109960827576452) (lf 14228676692) (lf 109960827576452) (lf 109960827576452)) (lf 1531963) (lf 15369789603) (lf 3514795)) (node (node (lf 88521223348365) (lf 138555109113976) (lf 88521223348365) (lf 88521223348365)) (lf 112713432342661) (lf 136905372803301) (lf 3178833)) (node (lf 8412490009117514285188) (lf 778319) (lf 110621361574202983892762670) (lf 10469212167)) (node (lf 12819243183) (lf 16846151899) (lf 8523833451) (lf 138549740404776))) (node (node (node (lf 2214731785) (lf 116561655005256) (lf 2214731785) (lf 2214731785)) (lf 3959857181) (lf 1062975421309026468) (lf 3195163)) (node (lf 53330676293657) (lf 1035941177416278210) (lf 15906726115) (lf 3391845)) (node (lf 1035923583082487970) (lf 123709085556881) (lf 13577312605488510992432) (lf 12482723864)) (node (lf 35737416572945) (lf 139103053766813) (lf 141304224768237) (lf 139649520484396)))) (node (node (node (node (lf 13020446852) (lf 12482895930) (lf 13020446852) (lf 13020446852)) (lf 12148170915) (lf 140202833862875) (lf 1153061709118554302)) (node (node (lf 29139004497941) (lf 16913129596) (lf 29139004497941) (lf 29139004497941)) (lf 69823350956063) (lf 62129454243941) (lf 3473717)) (node (lf 55528088969251) (lf 1794253) (lf 139104396091627) (lf 3441009)) (node (lf 8560118009301034123400) (lf 117112149942421) (lf 1007715) (lf 10469531676))) (node (node (node (lf 319495) (lf 15033172032) (lf 319495) (lf 319495)) (lf 1515699) (lf 1153045214564941984) (lf 1157564759124345056)) (node (node (lf 50031738707987) (lf 126459138850916) (lf 50031738707987) (lf 50031738707987)) (lf 1614019) (lf 62129453998121) (lf 3293509)) (node (lf 99517413531813) (lf 14832771277) (lf 8855504637150434525356) (lf 3391869)) (node (lf 130303739125901) (lf 8120967241) (lf 8523800679) (lf 11274813480))) (node (node (node (lf 95118293049477) (lf 15302418532) (lf 95118293049477) (lf 95118293049477)) (lf 138001528610971) (lf 8634112179769926238370) (lf 3162383)) (node (lf 990879889489084556) (lf 125908377247941) (lf 136904835899561) (lf 3391829)) (node (lf 1368103) (lf 1827023) (lf 132507192058031) (lf 524295)) (node (lf 16040452267) (lf 9224371956933029675162) (lf 16980599019) (lf 11543248940))) (node (node (node (lf 82209907429036952849055752) (lf 131954818023496) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 8389091357) (lf 108203214782563847118798886) (lf 3195173)) (node (lf 10805805200) (lf 114912455614661) (lf 16846282987) (lf 3539301)) (node (lf 26940786663433) (lf 8855446076609906966728) (lf 141303419363565) (lf 13422362648)) (node (lf 132503030849709) (lf 139103322218701) (lf 140754468946156) (lf 13087703092)))) (node (node (node (node (lf 4630814725) (lf 125356808634426) (lf 4630814725) (lf 4630814725)) (lf 1482805) (lf 1843297) (lf 141304359002361)) (node (node (lf 46732801122309) (lf 125358553464916) (lf 46732801122309) (lf 46732801122309)) (lf 12819325103) (lf 66528037642343) (lf 3277117)) (node (lf 55528357437477) (lf 1794243) (lf 139104127639725) (lf 3539313)) (node (lf 96218878664867) (lf 117112082825364) (lf 811059) (lf 13892812828))) (node (node (node (lf 22541666230281) (lf 16643981376) (lf 22541666230281) (lf 22541666230281)) (lf 1466535) (lf 1859683) (lf 3195139)) (node (node (lf 14631010459) (lf 139653278580836) (lf 14631010459) (lf 14631010459)) (lf 1613893) (lf 128108608659657) (lf 3342663)) (node (lf 125906229469349) (lf 13758931085) (lf 62129856929895) (lf 3539325)) (node (lf 1062946280693907620) (lf 1794139) (lf 17181909224) (lf 11274936360))) (node (node (node (lf 647185) (lf 16107724912) (lf 647185) (lf 647185)) (lf 1126004372998013082) (lf 13134550210374361710628) (lf 3293455)) (node (lf 6375612447) (lf 8412670172896167502018) (lf 132506789159081) (lf 3473755)) (node (lf 10847144907794593103878) (lf 62128917192777) (lf 9372026984762366017742) (lf 15301640199)) (node (lf 8781505959783715651750) (lf 68725718605909) (lf 17114816731) (lf 13892943916))) (node (node (node (lf 10805715081) (lf 14227767375) (lf 10805715081) (lf 10805715081)) (lf 4362444829) (lf 128108608643271) (lf 3326247)) (node (lf 11208532131) (lf 936859236700815496) (lf 1941613) (lf 3457383)) (node (lf 10920940892388331913224) (lf 6107603027) (lf 141303419347121) (lf 15033171992)) (node (lf 132503030833297) (lf 121510330736797) (lf 2089087) (lf 116560312827956)))) (node (node (node (node (lf 10000375941) (lf 138550948364346) (lf 10000375941) (lf 10000375941)) (lf 101716973740181) (lf 53332555735073) (lf 141304358969569)) (node (node (lf 117110136283269) (lf 138552693194836) (lf 117110136283269) (lf 117110136283269)) (lf 139650796044462) (lf 66528037642341) (lf 3375425)) (node (lf 55528894341157) (lf 1679437) (lf 139104396091597) (lf 3375481)) (node (lf 129205167038635) (lf 1827015) (lf 2056403) (lf 126454307012636))) (node (node (node (lf 110510650499205) (lf 1695811) (lf 110510650499205) (lf 110510650499205)) (lf 16711622837) (lf 7181492323) (lf 3326211)) (node (node (lf 88521223397525) (lf 139653412798566) (lf 88521223397525) (lf 88521223397525)) (lf 97926090784102505085681668) (lf 132506789404841) (lf 3244363)) (node (lf 125905692565637) (lf 8707854109071898083468) (lf 62129856897071) (lf 3441023)) (node (lf 7449485359) (lf 14832853203) (lf 140754200363192) (lf 125355600674856))) (node (node (node (lf 1695889) (lf 16913031292) (lf 1695889) (lf 1695889)) (lf 4362559533) (lf 130307497435301) (lf 3408153)) (node (lf 53330676293663) (lf 8412670172895966150788) (lf 9150666052578913616040) (lf 3408225)) (node (lf 15503532199) (lf 123709085556937) (lf 1974385) (lf 10469212184)) (node (lf 62126769446959) (lf 139103322218715) (lf 2072701) (lf 126455380754476))) (node (node (node (lf 14027071633) (lf 15301640271) (lf 14027071633) (lf 14027071633)) (lf 8389042221) (lf 131407143526599) (lf 3457321)) (node (lf 11476983971) (lf 1044949476249731208) (lf 68727060930661) (lf 3178861)) (node (lf 97318121824393) (lf 1794259) (lf 8892402629997261095088) (lf 16643981336)) (node (lf 1080961229026295952) (lf 8265136760400524181660) (lf 14093884496544365527102) (lf 131953475846196))))) (node (node (node (node (node (lf 1335429) (lf 12482797626) (lf 1335429) (lf 1335429)) (lf 3959840787) (lf 69825498701855) (lf 141304358756543)) (node (node (lf 29138736029715) (lf 16643981391) (lf 29138736029715) (lf 29138736029715)) (lf 1564735) (lf 1071984270166769830) (lf 3375413)) (node (lf 8338730055520019054755) (lf 12175328519692063703106) (lf 68726792429613) (lf 3342703)) (node (lf 8560118009301034123428) (lf 12544200348022960848916) (lf 974947) (lf 98966515908636))) (node (node (node (lf 13221798021) (lf 647232) (lf 13221798021) (lf 13221798021)) (lf 828761849185206420) (lf 141302345474257) (lf 141303956250849)) (node (node (lf 1261025489527668744) (lf 136354475212896) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 565315) (lf 57731139051561) (lf 3547567)) (node (lf 99517413499043) (lf 6241755205) (lf 130307497500845) (lf 3539321)) (node (lf 97318390292645) (lf 8120868937) (lf 137454121795762) (lf 94569274638376))) (node (node (node (lf 1155085) (lf 15033172035) (lf 1155085) (lf 1155085)) (lf 4228341803) (lf 15772475619) (lf 3547567)) (node (node (lf 121506572181645) (lf 139654620758136) (lf 121506572181645) (lf 121506572181645)) (lf 125908377215173) (lf 132506789388489) (lf 3211601)) (node (lf 8412526037914533249156) (lf 909391) (lf 132507192090855) (lf 11274616839)) (node (lf 16040468655) (lf 14967070875) (lf 8523833435) (lf 139649252048936))) (node (node (node (lf 3288473609) (lf 123158724870216) (lf 3288473609) (lf 3288473609)) (lf 8389091381) (lf 1062977070777794724) (lf 3391773)) (node (lf 53330676293649) (lf 1646665) (lf 16846266603) (lf 3424613)) (node (lf 1384489) (lf 132506252353737) (lf 13577312605488510795824) (lf 524312)) (node (lf 62126769446953) (lf 123709890928845) (lf 141304224768221) (lf 102266661453876)))) (node (node (node (node (lf 1089541) (lf 13893058618) (lf 1089541) (lf 1089541)) (lf 1532083) (lf 17114603743) (lf 1153061709118423230)) (node (node (lf 29138736029701) (lf 17046683727) (lf 29138736029701) (lf 29138736029701)) (lf 69823216705583) (lf 66527500755045) (lf 3522869)) (node (lf 55528894275619) (lf 1925325) (lf 132507057873069) (lf 3457393)) (node (lf 8560118009301034107016) (lf 121510330671253) (lf 1007699) (lf 13087506460))) (node (node (node (lf 581639) (lf 15301640256) (lf 581639) (lf 581639)) (lf 12819308711) (lf 9445746397716005126304) (lf 1157564758855909600)) (node (node (lf 10404369013426501156891) (lf 131956697071716) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 1630403) (lf 66527500509225) (lf 3162439)) (node (lf 95119098552453) (lf 15906513101) (lf 9298240007368015970476) (lf 3416479)) (node (lf 130304007577765) (lf 6510157849) (lf 2039929) (lf 11274838056))) (node (node (node (lf 112711552966797) (lf 15435874371) (lf 112711552966797) (lf 112711552966797)) (lf 855786745484361882) (lf 1876069) (lf 3211535)) (node (lf 990878240020267148) (lf 117111747289221) (lf 128108474212521) (lf 3424597)) (node (lf 56627600613411) (lf 1958095) (lf 140203907735727) (lf 1695751)) (node (lf 12819226791) (lf 1810525) (lf 16980599003) (lf 13087637548))) (node (node (node (lf 9731940489) (lf 136352864600136) (lf 9731940489) (lf 9731940489)) (lf 4362510381) (lf 108203214755541699262988326) (lf 3211559)) (node (lf 15033704592) (lf 128106595147973) (lf 16040943787) (lf 3359079)) (node (lf 10920940892388331929636) (lf 8855378520966094717072) (lf 132507192107217) (lf 647192)) (node (lf 132503030849705) (lf 123709890863261) (lf 140754468946140) (lf 109963242962996)))) (node (node (node (node (lf 10000343173) (lf 126456320278586) (lf 10000343173) (lf 10000343173)) (lf 3557187621) (lf 6510338129) (lf 141304359002353)) (node (node (lf 99516339626117) (lf 126458065109076) (lf 99516339626117) (lf 99516339626117)) (lf 17114325179) (lf 62129454243913) (lf 3326269)) (node (lf 29139809902597) (lf 1925315) (lf 139104396091621) (lf 3359091)) (node (lf 102816082665643) (lf 990909030104334484) (lf 679987) (lf 116558702215196))) (node (node (node (lf 40134926082057) (lf 16912449600) (lf 40134926082057) (lf 40134926082057)) (lf 1564839) (lf 6913040483) (lf 3227907)) (node (node (lf 14631256219) (lf 131956831289446) (lf 14631256219) (lf 14631256219)) (lf 55531042054213) (lf 128108608659625) (lf 3539273)) (node (lf 125905424130181) (lf 15906611405) (lf 69826572574827) (lf 3359103)) (node (lf 1062946280693907596) (lf 6376104027) (lf 140754200363192) (lf 13892911144))) (node (node (node (lf 647199) (lf 16643981379) (lf 647199) (lf 647199)) (lf 1126002723126591642) (lf 13134568224772871192612) (lf 3326223)) (node (lf 6375858207) (lf 7822338331541218279556) (lf 136904835670185) (lf 3277151)) (node (lf 11342766243) (lf 62127843385361) (lf 8855513644349823500462) (lf 16107044871)) (node (lf 1450033) (lf 68725987057749) (lf 17114816699) (lf 116559775957036))) (node (node (node (lf 11879456905) (lf 14228774996) (lf 11879456905) (lf 11879456905)) (lf 8389140525) (lf 128108608643239) (lf 3375401)) (node (lf 11476967587) (lf 8560226109437932765320) (lf 62129722712165) (lf 3539303)) (node (lf 97318121824421) (lf 5704933395) (lf 141303419314353) (lf 15301640216)) (node (lf 132503030800529) (lf 139103053717661) (lf 14093884496544902529118) (lf 123157382692916)))) (node (node (node (node (lf 11074117765) (lf 139650460008506) (lf 11074117765) (lf 11074117765)) (lf 99517816152213) (lf 6510223393) (lf 141304358904033)) (node (node (lf 98966516703364) (lf 139652204838996) (lf 98966516703364) (lf 98966516703364)) (lf 4362592305) (lf 62129454227529) (lf 3408193)) (node (lf 88255274414894044026257412) (lf 5436448837) (lf 139104396091565) (lf 3408249)) (node (lf 129205167022243) (lf 14899888326) (lf 2056371) (lf 131951865233436))) (node (node (node (lf 110512261111941) (lf 1597519) (lf 110512261111941) (lf 110512261111941)) (lf 16711622825) (lf 6913024035) (lf 3350935)) (node (node (lf 121506840682651) (lf 136355548954736) (lf 121506840682651) (lf 121506840682651)) (lf 97926681079912863791333380) (lf 136904835915977) (lf 3260747)) (node (lf 125906229436549) (lf 1695823) (lf 69826572574767) (lf 3473791)) (node (lf 7449468967) (lf 16846135515) (lf 140754200363192) (lf 126455112319016))) (node (node (node (lf 1695919) (lf 17047249022) (lf 1695919) (lf 1695919)) (lf 4362559517) (lf 1062977070778040516) (lf 3473689)) (node (lf 35736342732825) (lf 1630279) (lf 1925227) (lf 3514795)) (node (lf 11745419427) (lf 132505178579145) (lf 62129856716849) (lf 11274616856)) (node (lf 35737416605737) (lf 123709890977949) (lf 8389615709) (lf 131952938975276))) (node (node (node (lf 14027202705) (lf 15302516836) (lf 14027202705) (lf 14027202705)) (lf 8389042205) (lf 131407143526567) (lf 3506473)) (node (lf 12013854883) (lf 647245) (lf 62129722662989) (lf 3195245)) (node (lf 128105521160359) (lf 1744981) (lf 9445818464107209818288) (lf 16912449560)) (node (lf 1466419) (lf 9298167940976811278492) (lf 14093884494345342271550) (lf 136351522422836))))) (node (node (node (node (node (lf 1597573) (lf 13087752250) (lf 1597573) (lf 1597573)) (lf 1482931) (lf 12913153249393756454942) (lf 140204578824415)) (node (node (lf 46730922074131) (lf 16644694136) (lf 46730922074131) (lf 46730922074131)) (lf 69823350956091) (lf 1071983720075411622) (lf 3391797)) (node (lf 1351717) (lf 1695949) (lf 110016824868412175078228012) (lf 3375473)) (node (lf 8560081976655523119240) (lf 121510330785989) (lf 974931) (lf 102265050841116))) (node (node (node (lf 7231862348606289805445) (lf 1695808) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 99517749035156) (lf 1153045214564942032) (lf 1157564759124410608)) (node (node (lf 1269787) (lf 138553498501216) (lf 1269787) (lf 1269787)) (lf 581699) (lf 66528037642313) (lf 3178821)) (node (lf 125905692565667) (lf 7315497029) (lf 139104127393965) (lf 3187075)) (node (lf 130304007577771) (lf 5704851481) (lf 8523817079) (lf 98967321215016))) (node (node (node (lf 95117487743109) (lf 15033983072) (lf 95117487743109) (lf 95117487743109)) (lf 94905178124557991190806554) (lf 15504007331) (lf 3383707)) (node (node (lf 720662262378037388) (lf 139654889193596) (lf 720662262378037388) (lf 720662262378037388)) (lf 117111478853765) (lf 132506789388457) (lf 3244369)) (node (lf 8412526040113556504708) (lf 1712335) (lf 140203907735787) (lf 12080021511)) (node (lf 11745452199) (lf 14698569883) (lf 8523833403) (lf 98967589650476))) (node (node (node (lf 5435957257) (lf 125357748158536) (lf 5435957257) (lf 5435957257)) (lf 3959791645) (lf 1892455) (lf 3522845)) (node (lf 87046200935750735069642768) (lf 44535120437257) (lf 15906726059) (lf 3457381)) (node (lf 26940786663461) (lf 123709085524113) (lf 13577312605488242360368) (lf 548888)) (node (lf 62125695639569) (lf 139103322218709) (lf 141304224653533) (lf 12080119860)))) (node (node (node (node (lf 4630585349) (lf 116560715481146) (lf 4630585349) (lf 4630585349)) (lf 1466531) (lf 17114587355) (lf 1153061708313116862)) (node (node (lf 46730922074117) (lf 17047347326) (lf 46730922074117) (lf 46730922074117)) (lf 69823216705567) (lf 57731273498697) (lf 3359035)) (node (lf 29140078370853) (lf 1794255) (lf 139104127639781) (lf 3482023)) (node (lf 10994520702001000833058) (lf 120960574963908) (lf 1007667) (lf 109961632350236))) (node (node (node (lf 1122313) (lf 15435874368) (lf 1122313) (lf 1122313)) (lf 1564857) (lf 1153045214564843680) (lf 3162371)) (node (node (lf 120409073885339) (lf 136354743648356) (lf 120409073885339) (lf 120409073885339)) (lf 1728707) (lf 132506789404901) (lf 3227975)) (node (lf 125905692598437) (lf 14832738501) (lf 9298226494919463764140) (lf 3441021)) (node (lf 130303739076749) (lf 8120967193) (lf 206716307161192) (lf 13087604776))) (node (node (node (lf 918820095555379332) (lf 15436636262) (lf 918820095555379332) (lf 918820095555379332)) (lf 1126004372998078634) (lf 13134568226422340206660) (lf 3244303)) (node (lf 990879889489035404) (lf 125907840311429) (lf 136905372803273) (lf 3490133)) (node (lf 56628003282983) (lf 1712209) (lf 140203773485287) (lf 14227767303)) (node (lf 16040452263) (lf 53332555817045) (lf 16980598971) (lf 109962706092076))) (node (node (node (lf 10805715085) (lf 138551887888456) (lf 10805715085) (lf 10805715085)) (lf 4362510365) (lf 108203214782563847118569510) (lf 3227943)) (node (lf 1335331) (lf 128106595147913) (lf 15772442795) (lf 3408231)) (node (lf 10920940888539839889416) (lf 8855446076609906966672) (lf 132507192074449) (lf 1695768)) (node (lf 97318390276241) (lf 139103322218653) (lf 139105000063196) (lf 12080242740)))) (node (node (node (node (lf 11074084997) (lf 131953878499386) (lf 11074084997) (lf 11074084997)) (lf 3557072917) (lf 6510338081) (lf 141304359002337)) (node (node (lf 117108525670533) (lf 131955623329876) (lf 117108525670533) (lf 117108525670533)) (lf 140200551866543) (lf 62129454243881) (lf 3277119)) (node (lf 55528894308389) (lf 1925339) (lf 132507057823949) (lf 3391859)) (node (lf 102815948431523) (lf 120960574849172) (lf 13651140118577370775602) (lf 123155772080156))) (node (node (node (lf 79791760533807327459983364) (lf 17046683712) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 104465954128038) (lf 7181475939) (lf 3252619)) (node (node (lf 1286173) (lf 136354877866086) (lf 1286173) (lf 1286173)) (lf 55531042086981) (lf 136905372803303) (lf 3162443)) (node (lf 99517413499013) (lf 14832738445) (lf 62129856929839) (lf 3383707)) (node (lf 1062944631225090188) (lf 104576584825608357357961242) (lf 17181909176) (lf 116559507521576))) (node (node (node (lf 647215) (lf 16644595832) (lf 647215) (lf 647215)) (lf 9224227823600260169882) (lf 13134568226422339960868) (lf 3490065)) (node (lf 1318945) (lf 8412634141899923931268) (lf 8855486620552901755048) (lf 3318163)) (node (lf 127004935774371) (lf 62128917192721) (lf 9372026984762365821102) (lf 16643981319)) (node (lf 62125695688749) (lf 68725718556749) (lf 16846250171) (lf 123156845821996))) (node (node (node (lf 14026940553) (lf 15033172047) (lf 14026940553) (lf 14026940553)) (lf 8389140509) (lf 131407277777095) (lf 3408169)) (node (lf 12013838499) (lf 1044945627757707400) (lf 68727060930667) (lf 3359083)) (node (lf 128104447402149) (lf 1745107) (lf 9445818464107210014928) (lf 15435874328)) (node (lf 797232803100295312) (lf 139103053652125) (lf 14093884496544902529086) (lf 125356405981236)))) (node (node (node (node (lf 13221601413) (lf 548928) (lf 13221601413) (lf 13221601413)) (lf 101716973625493) (lf 12986944728738600452128) (lf 141304224751857)) (node (node (lf 116558702747780) (lf 125359358771296) (lf 116558702747780) (lf 116558702747780)) (lf 4362592289) (lf 62129454227497) (lf 3440961)) (node (lf 95119098552483) (lf 6241787981) (lf 132507057627309) (lf 3424633)) (node (lf 1053937981860438178) (lf 6510256201) (lf 1859795) (lf 136349911810076))) (node (node (node (lf 110512261177481) (lf 1695939) (lf 110512261177481) (lf 110512261177481)) (lf 136901614280873) (lf 15504023779) (lf 3449251)) (node (node (lf 121506572230805) (lf 138554572243056) (lf 121506572230805) (lf 121506572230805)) (lf 117111747322053) (lf 136904835915945) (lf 3293515)) (node (lf 6641602578041397330052) (lf 663631) (lf 69826438324327) (lf 3539327)) (node (lf 11879702699) (lf 14832853147) (lf 2056315) (lf 131952670539816))) (node (node (node (lf 13825851536) (lf 13422420040) (lf 13825851536) (lf 13825851536)) (lf 8389140539) (lf 1062977070778040484) (lf 3490073)) (node (lf 53328528777241) (lf 12027628456416746422278) (lf 109412288176133265261609002) (lf 3539297)) (node (lf 15503515811) (lf 114912724066449) (lf 62129722499121) (lf 11543085080)) (node (lf 62125695672361) (lf 139103053766869) (lf 8389501021) (lf 136350985551916))) (node (node (node (lf 7674638256168252833928) (lf 15436734566) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8388976669) (lf 1071984270166999238) (lf 3522857)) (node (lf 15235080355) (lf 745549) (lf 62129722662957) (lf 3309933)) (node (lf 128105521225897) (lf 6241820741) (lf 9445818464106941382832) (lf 17046683672)) (node (lf 3959857203) (lf 1826911) (lf 141304358985951) (lf 138550545711156))))) (node (node (node (node (node (lf 1597603) (lf 109963645616186) (lf 1597603) (lf 1597603)) (lf 12550840499) (lf 15101321435) (lf 1153061709118554334)) (node (node (lf 46732801122323) (lf 16912449615) (lf 46732801122323) (lf 46732801122323)) (lf 69823350956079) (lf 1908841) (lf 3424565)) (node (lf 29139809902627) (lf 1679555) (lf 132507057873125) (lf 3408241)) (node (lf 8560118005452542083208) (lf 121510330785941) (lf 974899) (lf 10469507100))) (node (node (node (lf 73735) (lf 14227767360) (lf 73735) (lf 73735)) (lf 101167217803412) (lf 1013431976714698912) (lf 1157564759124410592)) (node (node (lf 50029859676187) (lf 139653010145376) (lf 50029859676187) (lf 50029859676187)) (lf 811075) (lf 66528037642281) (lf 3227973)) (node (lf 125906229436579) (lf 14027432133) (lf 9298240007368016167116) (lf 3219847)) (node (lf 130303739125925) (lf 8120868889) (lf 8121147495) (lf 102265856147496))) (node (node (node (lf 95118293082253) (lf 15301640259) (lf 95118293082253) (lf 95118293082253)) (lf 105015911211163) (lf 15772442787) (lf 3227913)) (node (lf 990879889489084564) (lf 125907571875973) (lf 136904835899593) (lf 3342673)) (node (lf 8412526040113757855876) (lf 1695943) (lf 140203907735783) (lf 12482723847)) (node (lf 12819226795) (lf 16846119067) (lf 17114833147) (lf 102266124582956))) (node (node (node (lf 5436088337) (lf 126457259802696) (lf 5436088337) (lf 5436088337)) (lf 8389091373) (lf 108203214782563847118798918) (lf 3178785)) (node (lf 123705863938193) (lf 99135754491495030974873608) (lf 16040943843) (lf 3506533)) (node (lf 22542605918217) (lf 132505178546321) (lf 13577312604388730732592) (lf 1597464)) (node (lf 97318524526761) (lf 123709890928797) (lf 1153060609606910172) (lf 12080144436)))) (node (node (node (node (lf 4630618117) (lf 123157785346106) (lf 4630618117) (lf 4630618117)) (lf 12550824099) (lf 1144037465621479630) (lf 1148555359906676926)) (node (node (lf 46732801155093) (lf 123159530176596) (lf 46732801155093) (lf 46732801155093)) (lf 11732417495893935505438) (lf 57731273498665) (lf 3195197)) (node (lf 24741763391493) (lf 1925327) (lf 130307900350637) (lf 3506545)) (node (lf 10994736874783114616866) (lf 120960574963860) (lf 811091) (lf 10469629980))) (node (node (node (lf 22541666164741) (lf 16107044928) (lf 22541666164741) (lf 22541666164741)) (lf 1515687) (lf 1153045214430625952) (lf 3187075)) (node (node (lf 12483526811) (lf 138553766936676) (lf 12483526811) (lf 12483526811)) (lf 1859779) (lf 136904835916005) (lf 3293511)) (node (lf 99517145063557) (lf 15906480325) (lf 1957999) (lf 3473789)) (node (lf 792728653582860428) (lf 8120770585) (lf 141303956185273) (lf 109962437656616))) (node (node (node (lf 918828891648401540) (lf 16107044931) (lf 918828891648401540) (lf 918828891648401540)) (lf 1126004372998078618) (lf 13134568226422340206628) (lf 3260687)) (node (lf 4228128799) (lf 125908377182341) (lf 136905372803241) (lf 3359067)) (node (lf 10846892702916925472774) (lf 62128917192781) (lf 140203773452463) (lf 15033171975)) (node (lf 16040583343) (lf 53332555816989) (lf 17114816747) (lf 11543371820))) (node (node (node (lf 11879456909) (lf 139651399532616) (lf 11879456909) (lf 11879456909)) (lf 8389140533) (lf 131407277777123) (lf 3309863)) (node (lf 2617548835) (lf 1044949476249747652) (lf 9224444023324234498218) (lf 3424615)) (node (lf 10920940892388331929608) (lf 1728595) (lf 141303419347177) (lf 14227767320)) (node (lf 132503030833321) (lf 139103053717709) (lf 140754468831452) (lf 13893009460)))) (node (node (node (node (lf 13221568645) (lf 136351925076026) (lf 13221568645) (lf 13221568645)) (lf 1387137825643986964) (lf 53332689952801) (lf 141304358969585)) (node (node (lf 117110136348821) (lf 136353669906516) (lf 117110136348821) (lf 117110136348821)) (lf 17114325167) (lf 66527500754985) (lf 3350935)) (node (lf 55528088969221) (lf 1053962173398220994) (lf 132507057823917) (lf 3252619)) (node (lf 129204227498147) (lf 1728711) (lf 2056419) (lf 125354795368476))) (node (node (node (lf 92918464454789) (lf 13423370312) (lf 92918464454789) (lf 92918464454789)) (lf 12416622761) (lf 6778806307) (lf 3285391)) (node (node (lf 85837127537679366701088780) (lf 138553901154406) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 55531042021381) (lf 132506789404873) (lf 3195211)) (node (lf 125906229502117) (lf 15906480269) (lf 69826572574823) (lf 3408255)) (node (lf 1062946280693858444) (lf 14967087323) (lf 16712007864) (lf 123156577386536))) (node (node (node (lf 9961593105864873607174) (lf 16912449603) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 4362559541) (lf 130307766132901) (lf 3522835)) (node (lf 35736342749209) (lf 8412670170696942895236) (lf 9150666052579047833768) (lf 3342687)) (node (lf 11745435815) (lf 101553310987325458780586000) (lf 9372026984762097385646) (lf 16912449543)) (node (lf 62125695688745) (lf 123709890978005) (lf 16846119099) (lf 125355869110316))) (node (node (node (lf 11879587985) (lf 15034081376) (lf 11879587985) (lf 11879587985)) (lf 3557138461) (lf 131407277777063) (lf 3424553)) (node (lf 15235063971) (lf 1044949476249747592) (lf 59930565189677) (lf 3391851)) (node (lf 101716705222823) (lf 14698586323) (lf 9445818464107210014896) (lf 16107044888)) (node (lf 1080961229026328720) (lf 9298167940976811344076) (lf 14093884496544902398014) (lf 126455917625396)))) (node (node (node (node (lf 11074183301) (lf 1597504) (lf 11074183301) (lf 11074183301)) (lf 101167217918116) (lf 123710025212113) (lf 141304224751841)) (node (node (lf 116560313360516) (lf 126458870415456) (lf 116560313360516) (lf 116560313360516)) (lf 4362477601) (lf 66527500738633) (lf 3473729)) (node (lf 99517145063587) (lf 7315529805) (lf 139104127590605) (lf 3449251)) (node (lf 1053944579064430763) (lf 8120967253) (lf 1859763) (lf 138548935098396))) (node (node (node (lf 92368641532036) (lf 14227767363) (lf 92368641532036) (lf 92368641532036)) (lf 136351858458792) (lf 15772459235) (lf 3482023)) (node (node (lf 121506572230797) (lf 139654083887216) (lf 121506572230797) (lf 121506572230797)) (lf 125907840344261) (lf 128108608430249) (lf 3342667)) (node (lf 8412526040113757855906) (lf 647239) (lf 110620845065368920025317422) (lf 196615)) (node (lf 11879702695) (lf 14967070931) (lf 8523849851) (lf 136350717116456))) (node (node (node (lf 1187857) (lf 13893173320) (lf 1187857) (lf 1187857)) (lf 3959857197) (lf 1044961022799544484) (lf 3522841)) (node (lf 35736342700049) (lf 15503794375) (lf 16040960235) (lf 3375461)) (node (lf 15503581351) (lf 132506252353741) (lf 13577312605488510992464) (lf 12080021528)) (node (lf 62126769446957) (lf 121510733455517) (lf 1711436586065690716) (lf 138550008840236))) (node (node (node (lf 10109185075051814354963) (lf 16107044943) (lf 10109185075051814354963) (lf 10109185075051814354963)) (lf 11658900736126495326236) (lf 1071984270166999206) (lf 3195179)) (node (lf 12013887651) (lf 745551) (lf 68727060930637) (lf 3211631)) (node (lf 128105521160329) (lf 6241820693) (lf 9445818463007429755056) (lf 92369446043676)) (node (lf 3557187619) (lf 69825498701915) (lf 141304358985919) (lf 139650057355316))))))
set_option maxRecDepth 524288 in
private def p2461461 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x256433c4965829205ba372c5df12ca1b9232fc5990719190e321865e948308ec2da464b8c96015a51ec32f071928e61d6877c945f10cc2334a03812e08824f9c0b30191263625d85b0919328e44f985c7106a216c446898d0b9a206c2e487a1119217bc2928a2e93e7171c51e8a030b3627cc10f4a3f809606d251eca030b8e216c41a85cd103609643f08123026a002231fc63f0cf128ee51482209473171c41a85cd146f096c40d4a3580ae1b0439286489467134c2db4a318a4a27da517c2590fc128b60ac8234945704a450c48cb90b6232a514c01f0139289e19583290bdd19de38f8676944b04dc1124a23866211824f9c9f304492886256845c943f18744744a1d8c3e229a31ac171054218d433b4a1b8b36087a35cc6b90605286611b821e942f115450ac9530ce9284e219844c9417121c25d8a0b089d2846159849b08a9283e0a4816a941b00b40b84a0b886622e2504c4c70b61280e2e38a031069281e1cf88a69407171c50187fe940b169c45c4a038b9a171c12b881a9403020406649ff874e1df24fec5250bdd27ee1608019067127e60a982348d770b24230410f821e05c231bc3030c6e1aea4fbc04b036d27d62cc89d093e7178c42d888d131a16643be8239118627d4004809913e527d63be83af10de000c4fa89d1013927d604b89f3874e226a32ec6db0cb927c6163845e93df06640da49ed93b204cc0c3845d08be0cbc00b82d293d710f416f84b10901277e126824b0bae02c24c5c98b0bd20cb44c6414787ba277a09fc13f0006051a4f4c3bd0161279e103821e8d2b193c380869493cb04cc0c349e38272049400449e185920e324efc3770725277621e82c30962117a4ecc133059e117a476c8ed13a61e324e6c407084923b64e689cb11d9273e284857491db1e5424387910f1623b416f89d90f360d8c17789db139e0c5c2a1844308f9273e15e89ce93b7101c1bc839a93b30b7c24384990f2e273c1ba88f905860e3420f82ee93af0ddc1c648ed8f321e54248879b09161e5c24387910f1623b44e741eb83d60172476c37505860e3447689d58a0e10fc22d49cd939a272c3ca49698b8e25a24e6c9cd0b59274e1d7875893a30af41c649cf8eb20e9c3c949cd8d6a1e842d3879908161d641d783a70f1a1e4c16f88f88d6b16942d6462f8c5e1ad418149cb875a1d624e4c433089d271e12783c30c1d271626f8555039e0724126498b8bde17ac28485191315270e0318061054117ee1e1840e8bf317ec2c085f89383161c2c685f6937f1fec08a88ac937b2254310888e8d971c7c36549bb8c4225324dcc05d1353064c4d449b78586116a4dac37107a20e0a4d9c5370abd26c62cb85ec935f110422e49ad92aa159a4d5c6b7060526a6148824c934f18442f549a584b220624d1c8a504e61f524d0c29500b9267e30a899d8816182a4cdc2df0fed266608e8180932f0654129499587e6264e1ba838e92f717342e988c48c7718ec35f4733849e25ec12946458c8a1ccc2fb4991899a16c24c7c59d071d26362e4898b8b960c5a46cc7950f3e1e843c0861511b126264b38960930f09ac12b87c692570624078818a8dd724ac37549858c2216c24c1c26f0ef526060ca81b092ff09ac13787de92fb083c004497b838e01724bcc43d08b525de091822492eb04dc4b9c52108b925c6091821e8cc71cac331496f825207bc0c5496d865e0cb42f3496b8b8e179a4b4c5470c11259e37285ad0c7e1c8246cc5c711b12596386872e92c70b0c22f49618866122c228495f8012257615482ab05e9237610b88dd08a1256e0e0805c92b318fc34448d1868a0d1c17b46658c861992370c8d10dc1255e2b3845512ab1c1c4a9c72b0dc1254608f821e929f082410f494d8a3617a24a5c377071d252617b82f5064e0b624a3c2df05ed238624c85ad11c20a824a2c2df090119863938660928714842f4467f8e4e19fa4a0c59b0bd924fe24585ac90832104004493d892216b249dc59d071924e6439805c8dc71c7c3714805900a002249bc615105124d625785b08b7708f426485ba92670de42d14931840a087a497c205044924b622385a292571cd4382492980ae0c0c32587270d6d249e11c85b4924b0dd4158839092470f9c1c74921898216c246cc5e90bd6144446c491f87e617aa48ec5c70bd1246e1f2838e92331ca4383491792261c1247ec8fd0e651bbe38f86ee921320dc484491589921172489c7350e65232e465821e922317342d1490f8e3e1c72486c43d096611fa485c5370ac12426093813b0011241e1fe85f2920b0dd42d1490387e617b2480c3770b4523fe27885e891fb1cd434c48fb87d60f6c18b468b8c861a2a47cc37507351c4e389859491ef025c11248f5808e06da479c6b10ca7015c31d865291e3011c02e46cd89821b32477c517026e1172366c51708b9190632086cc91d3133c47448ed87ae0f8c18b47298e561ca2475c2390b6523a611e85b291cf1b7c472c7350dd5238e26785b291c31c7431ac71f0d3918ce00086350c65237e22788dd8d12236e38686e48d43190c35048d987ba0fbc18b46c98e561b2246bc001060618cc38b86b88d0f0f942f3463d8c7a1a1a46ac0ad04a5234e39488d18e561c6a342c72b0d09233e12381b2919b039c02e48cb823e04bc004431386260022464c3e107ea0c5a463c2c30719) (ReplayFast.packedGroup 6 0x17242e5852500092c3e30e84b50b652c3600386d4961716741cd4b0984b21f543ed80e1160f078c1504b058bd617bc2e485cb0a4a2bca581c5eb0bde17242e585251603001c38b4aff85be0bc257ec5eb0bde17242e5852515f7001c4024af9800e1bda57bc5eb0bde17242e5852515eb001c4204af3800e1c52578c61f10512bbe0ee856695db159c33b870895d712ec3cc4ae983be159a573c4f1089d2b96572878104b21e12572c25b04e21f1a571c61d15c312d42d84adf822205c256ec54d08f92b6e02381ae95b316641c74ad78a9a110c2774ad5832a1bfc0034ad390ee0eb43b64ad18efa0eb44534acf8e4e0eb438b4acd8bae0f22565c77d15930ebc43749ab93561dc41d7886293570eb41d4876891b310fc2d1485b841e0c4242cc1a9034e009242ac1ff040218ca428c333065e0e4a426c5a5140a057437848498b3a0e42422c20b0526174c126483d806e01f241dc20f04a520de2cc8390903f16841c947e98efe04543cb47cb90e606540cc800510811eb615483928f17064c0ca86cf00b91d9e00e804c8e6b06cc0d7850b0a2e001c00281428e5720940cc8005032a1c322b4c79111b10c5e0e7856885c30d1c17042dd867e0a9416e4007800e0c5a002c005062d002642880088e4f2114004472590b2002238bc76700111c5642a80088e1b207c004470b8fd2002237dc84d00111bde3c580088deb212400446f190b6002236dc7ad00111b563e580088da320dc00446cf907a002234bc83b00110c46188800885570aac00442ad855a0022183c30700110aa61548008855f0abc00440018d2e0002349c6970d2519c634b867086071b5418140578daa015a354c6d50d511abe36a86ae8cdb1c5c33646ad8e2e1ab235ec727135518c639386308d571c9c37d468f8e4e1a3a324c7250c911a8e39286aa80ff1a8c03f467d8d4619f22cac72b0b291946395865080d31b6c03446578e1a1c2a32ac70d0de1137639a84dc8c9b1cd432645958e2a165226ec6f509b9194637b84dc876b1b441da464d8d9e0ed2181c6bd060501fe32b807e80d3195403440578ca2015a324c64900ad18e63268056800318e400045698c02137c2b4855492fb0c444be49ed887a168a2bfca7b0afd271e00289ec9373082c4dc48d98f16236229fc3430a7d262e154898a938b0d2c4e2495d8bae271a4a4c95d12912b1e2d3893c927f169c49f49ef8a2227ba562c48b139126a610589a892ef08244bb4151805205420a7c029029d0aee15182ba8a830d0c2a044058682101215cc2a3057100d6013803485bb00ac16e4357867a0d5a128c34504a10a3e149828e9487188c5214a69841225c2169c2a905a50dae1a2836a86d30d141b445538696154a207c349081d0b4615482d085ab0aa416a42d785520b5a2a8c34b0aa115561a585548aaf0d2c2ab4449855e1122170c2ab05c107260e48a6893d302f44f445fb869217ea561c36500b92b0629b843308d1193e16f847c86db0db402b428f8ba6183a069c5f50ac2075c2f9856101a60794327828e8c6318c40004abf806e060255ec4a1094e22aa31dc3030c7619c2346c7350d19256e03b895a957708fc11a4ab98882040a55bc3a70ec519161fe8644956b113c559c591042d1c4e39a87129557065412646ff8baa093235bc197020514fe181853f0d6e1c9c37f48fb84f223ec5554ab187fa0e6a555c3a70eb923ee47d8aaa955f0eec1db860a866b0ccc19a81b295570e9c13d87589517129c35a49e3874e1d8247dca95104a207c47d8aab104a2a5454581c1103e23ec1e58aaf03e2011c0f6882f0f52129c54e881f03320a4c41a88d309e213e40da89e310552abe412805c955b16742cc84ee95172a54412881f11f62a2c555c26310022aa610585d503320932553c5450c112a2e54a8aa7105e209440f88fb07962a2c278850f10561264469883505262a72469c5bf0d6a234c2ef4aa7904a207c47d850b1517209440f8a8b15392a963ad81150ee52a8e08a88aa9543079c0f6805c953f01cc01241e983e207a402e4a9d84c6200254dc0b1049d2a2e47d81990baa2a2c0d9466780ae1924392866695331534304470186920d1421646698e4e19a234ac62f0d49193e34a805686db1c04327425186520db2125c2510b36092a54bc4f10bbd2a561cf83a70ee12a4e08a87d692fb0ef454080c5009225f2540c3bb077a093a2bfca810afd0b6615482d895231514285857a951f085c33c816a951b012409581b49517012405f897d04a52a261a58347090515fe2be857f0666137c18b4a878a5e17d21dcc3b9150b0edc1cd4a8382b227ac3b94a058b4a2812483c52f120d2a0615482ab05dd29fe119818094fb0a5c02e4a7b86960d142be4a798b06113a53bc3510acd29d625385ac94e710f423e4a718986116a4f2c03b13c929be194857e94db10f45304a6b8526182a534c4eb0339299e08e8195035d29960ca810294c716fc2fb462d8e4a18b400046a78e2e1a9a38fc5650e3b1c7438f87088c8f1c5c3234a618a8e11f252fc4450b45297611e822694b701c452cc0130081295e47286728b73133c30e85b894ab09bc41a46bf8d7e0c0a529c3750721294611e85b6949f081c1124a4d8b6e16d426686289497045424e8170949313c42f64a4787ce0e52522c3910b420892521c4cd0b7125661598a128cf3)) (q (ReplayFast.packedGroup 6 0xd543254be581e208d25f1cbe30eee188454a4be397c60a142e285a50be216ac2ac84a703c618ac2d687190e42244c32b8bb70bee1dd41fe83a3084e1da416f834d0736159c2cc8a4897c71df430a8a9497c3095c3af4bdf84b21d725eec0930e2d2f6e1d381a897b304d40044bd792ee04d43934bd58b9602ca5e9c0490de124de49b883497a32f4445f8621114d2f4630a861311412f3e19e83430ac92f3615682af0b452f2e5248560979300bc0088170978f007c0044bc590ea188443f464d906a184c41743cd8a4217b20f0c1e101be0a82068c371079a0ffc32640cf819e03442fb4bc386860d042f94b458ace15841a78b4497831714145853b0be92efe5cd8455056a1af25dcc3af104126c64d88460835306a45dc87be97771ecc5dd4bb98f4e2ee43d287a70f52081411c825916ae08843d1801f14d21b6a5dec2850bed2eee00280070db52ee612b87a8976f0a145b741a98352230440c8bad10662ed612c8bb396ae1f7c09a8bb182461c925d7c23916d92eb63fe88191757095c4194ba987421dea5d0c003013d115e33681508353115c40b81a917412e9e29b85a90be52e9658287dc97470b7c2424ba18ff62e7e12b8830972b2e544514b9d813e03325cdc4f3086a113a5ccc565082e17e25cbc53309e615825cac89707421de25c9c1bb02a12e4612f87dc94e30afc5384b8f910a17bc2f585090a32172c57941a9902e06a458287dd04b220c25c6c40d0c0d06a60d4883093e70afc258845a8353205c0d488bb170e205c28d8b8913e617b20d4c817170e205c0d48b8984b61e7247ec44f02d610c40a4847e835327cc47e881703522e224f9c88513e52e2645688b5093a225c0f187790bda13c45c488c30c2a2e2e1d088a297130a1429b8b6f1663245c2b041a9910a06a44f9c5c90b962bcc0d6c04b13e506a60d68205110a17b4288852516622bcc10e8b1b088a057408185a303520f1406448fd840a205c47e8b8784b21f725bcc5c90a1a17b2578c13b024e1c5247ec885026e148411285ed0b2e17242e5846115e600841988b7888af23f4406845715e21fc259fc80d1657095c3f84af5800a2bd2578c257104d115e3b7880d15e2115c59582590fa51a5634a82b895e308e430f86110c3a209c447889b112a038414281e305421a644898b6f11262d0c1d5886091fb2cfc57888fc96cb0e944104af196ca2bc43e4825f10012c864128b2095e32bc458e4af9800a2be2549c10d15252e1629085ee96cb2bc412b8afd130d2bc65b28af0970704943864b658c3e095c5b24b818d5a215416e821708ce19543444b7f850e0a2431c4b7d901614842f685970b92172c22d8afb057e2c7e1d5880691fb23f458f8927164a1fe25bdc433091e113a22bc2390b66081458e85ef0bd62d5c1108b7b0a1214642e58457003e05044128006963f23f458f87e5163e156458e8b7b847216cc10285ef0bd62d5c11085c90b96115c00f8529066e2de64f9809c963f2c7c49387e296471fbc5914b778222113a5bac4df0aa52dae07080db0f292c7e4938b1f16d309643e24b1f8fde17ac2e585c90bde2c442928b1e91fb2cfc30f861d11fa0e8445048fd967e23f430f8b658742203a47ecb3f11fa2bc25adc9550ac12c26207839a95e30e8457848fd91fa2cfa505c43d095e117247ec61f16b623f411c8b6516d62db42db8b69090e2d945b588fd040a08e40f1861116120a0c1428235119222c40a4816b0cea254c5248a0a9613078c308861f16121a644898b7316de2c5a5b9c3a1113d2d9647e8b6516e304145ab4b6f8b8a2d025b6c4c70b6d23f60f186110ffe23f43fb4b6b83c61844433886f11fb16a429b85c5050a17d447e8b0896b7187c5ad8b69874204145ab87f296cf165c5aec22f09012d6e5ae86110c3e2d945ad84bb16c70e844314b5b96c62d6a5b2c1e30c22187c01984a902e218fc34f8b09050a2c5e1d088a69613187430f8b090542096c07087f30f2a08e41028b17012608825b1c1e316860b7c11c87f30ffe1fd40708285093a0a8434d869d12a619dc5a74b5d96c20e945ae4b6196862d7e11789ea96bb12bc5adc7eb16b308e42db4b57847224c25aac137043d2d4e23e8481039a15525a7c16b02e20524016848105ea10c41588450967f1d845a78b3e96a3021c04888d692af077427e835112ad2d3e12b8762967f1d7c59f8b4a969b0d342154b4b924e1d7a5a4c8c90bd52cfe3b086110ec61df42e282850c3a184430f8b490ec61ddc0f1877d0ee2081411c8537092a2d0439d86570aca15841a887690b6e131c3b984fd167d2d2630f877104721dd45a18b47873a1da25a2c5330d792d0e25d85b6968316a429b85f4967f1d7410f8123167b04d438b4b3b81ee168a57dc00515f52ce625d847e966f146c2f74af3800a2bca582c88516222c1259ac3ff080624a2599c033095205c2598c977165f03340248714965b2284571889e965721cc57bcb1115ed2ca63e887db0a322c360028b0c964f184441a4b258fde17bc2f585090a32172c591c007000a1c2a590c007000a1c3258fc0070e152c762f585cb0bde149428888251622001c38641ad94d22c6c1108227019a166c0d685ec9637024c38a4afd90162bf258cc4fd14212bf65888afc96072c445814b178fe629a43934b158fe229a44204b13869e24a2588c5eb0bde) (ReplayFast.packedGroup 6 0x32bc40985371036203c65788130b520a1c14484870e8e200c4048b1f0e0a32ac16d82e11966131c26986ef10221e9c39c843303c6329c5cb84131626170c2f94cab8b52121c3a38803101232c41fe8cad100e131c26988110f4e10cc0f18565172e0d5458988f30b861bbc39c85f2963f206c4078283195e204c2d482870512121c3a38803101223944898cb319620ff42f985c10b862c4c65581e30f4e1d842698b1e9967204c24382db05c2119c2638433102132c647c880d07421d82657c4bb100e32b61d58760995716242c0880f194e11a416d8149046a16841068b09073620143b083b707420eac4068807058a0e32589c355162532a6150841b0ac92bf62da823915fa1f8a5bdc11516f5322625e85b295fb200413689870f0a32242888afc994f326c2b24ca589a616c2651c4fd0ac132862e583dd0bd52bf64058afd0a4a325264fcafd0f8d327607082a099371bac2334c89901617bc2f483e107ea322264cc5c90bd1325e4088105021a282c29087c6992b0f8457d4c8b8c3e16d464588010c3e2bf43e38c9384d63242645cc8b1002202c1f483ed07b22bec2888ae49917187c6454c9184721f8a647c23b0f4d323630f85b49917202c2f485ef0b9617241f48afa9913172457d4c878c3a13044754c85859e007c2314c8397c61582637cc8315fa14446374c838bd217bc2e48c6e990300841574c6f90160f746374c7f8c3a23aa4c5c5130bd2262c2cb845a98fb18443044c7b87ca187c2f54c79840a08e41104c778c2216d263ac1e3166531ce0928139062531c62d0838e98df0fbc57d4c6d872611642f64c6b84de31a612e87e297d309745f44a5189a62942633c26f043e1fc25f1c6570d3d2ed65da8be298cb200460f826718c730343e44c61847a31621adc35b067107ce0e281f298bf1c94555c20f155507ce07c819c83d707cc0f54c5d8c4616c425a84cd05c1316e5ad844c98b304a44f34c5582522d5a627cc4f0b5e20cc62a8c5784da1ff262ac37b016a28ee1028a3b16ad195615086550d3d314e5ab87fc98a309b44194c4f906609b4626c9270ff923ce2348467029a23cc16e4c4b871a0e3c615c02105a92b0e561842e906f20dc1968ad889ef13dc6154c4989d2138c2bd4c47841a0aa2622c2c31092117a621c40b11f131062f989170abd2fa6137827304ea1f8c3e3878517d204d40918804987f081411c822116ae048c0dd45038a062dda61ec20504721f545ab82210246305a61dc62306c610ba61cc9170ac92f2609d8bc8986f1e6404986fa986b0b7c23e84811612073418a8554981b08e41028b570442007c6064c338fd612ec3fb4c3196ae04d4091800890eb0b1c154474f90ea1d3a617c2df10c530b621e88ee985710d45bb4c29808e0332613c01f0625306e024870a8377024c42041b9837606e40b5453f837214fa29ac1d70a691e262a285cf0c0d1ae635c84370c651d063a0878912511ab635c86ad05b9278e60d89e310193086222815d08fd2fa610f822704122fa260dc1a918363082612c0cd1847012438b4c2184ba1d8a60fc25d04c61f9260ec25d104d210e220870c8e9f1d3c4218928983706a412e83a7104d30661d78860982f1e540498726982b0f5427f85de982704ec09b8bc9824e1b5215dcbc9057530463608356981f0cf41a1855e97d710dc5f54c0d82461c32605c43d096211723a8c879108e1d4449441a9815206a43da83a70eb530262988466821f00bc0874c0781be18e2602c441055d300e22084609803130c1694bff805e045c0b840a9835202a43bd83a711312f8e12b87fc81df05c4077816e97b700c45e0c15102dd2efe02583388a6b14d42b04b0397362efc27d86bc95ef15842b381bb146b28d41ab4af58ac2289e29784ee831f222400380050e4902a60d48b03101a1dbc054818f094212ac24b84a711222184449889517f6144c21e85c90b9627cc08446d387fa17da0c7c5ef031e225428c85090212172c2f5418f8ede2d242e285a50bde13c443888730e9a17ac57b85c90b961f4c08481dd0632289c28f889102220eb435a888f0e321c8c38d842b122619f44a983fd178205c459984550bee00bc01882b9051a063a0d6c90f0d6902a605484a10956125c253889110c2224c44a8513087a27cc5bc85ed0b960422054c80d015206b2346c3ad137906b640681ad03c10db609d8245824e21020d6c5ed0b92172c413880d035a080e12d8792835b06b408440a98152224429081e0815302a40f0c7d304b2209a0c7c6a70c7102a65ed889b09e221c441f874d0342146c44a80a9104d04264398af4815316942d6871912262f0439086570e36254c391867d0d421a342e285ab050a078c31588e103c217dc2b38b970822035c32486c101522ccc22a831b06ad02a61b686d30c9619fc31c85c5022e0424319818f04060914054840497b718541d6888e96072f8c5ed87610eda2c0c3ae82590ec52c062e585c90eda00145804bfd889e160c2d64bfb8a26179a5fcc5c90b962c825f8cbf517e12fde5908519105d2fce28d852517e52fd6289851f17e72204003800500112fc6455887b0a32001c00286f497df17242e58b22963b2c743e44bed83ba078c3e44be383522f8c4f14beb8212113a5f4c09310092f9e3198b7e97c706a45ed8be30ec52c063b685c90b962c025a2c567168a))) (q (q (ReplayFast.packedGroup 6 0x25c0dd4bf38a222fca5fac50d17e92b5e2e78ad695bb110c56e4b0d8fa22c3257dc80b15f52bce4428af299c317546704c3b840e30ea3b3c3310ecd205e017881697a72f4c0664d65911a00146b24c0986e20dcc0008c0882c303e40b04c098d621afc16e8c089adf12540f1816a929b18744a64d6d8332094a6b5c075007d35a628885e89acf0f5c1f180069acb223400386f08ab715742ad4d63847628ca1b5c69d05410c9e193836a9ac30dd444b4d5f886612342274d5d8a2217ba0d1c045004600540d181a7049e01f419c80bb01610e661cc82f09ab7025438a4abf82562afa4f2c3ff0d591abe26589e4829f053c33786af05b935661ee8d5786ee231a6aac4cb08b5354e16d82df145e1fda6a8c2cf08c226c421f83dd07de00124aac50d0bd1061e27e8d4712aa26ca020ccf10082061a6a7c20b02ae0a4411a4d4d812a1c2a640c38d19020e3a6a5c1390e1535261fa85ee9a8f046427e8cfc9a8b16dc1ba84c9097a0b846a1c8f916120c241db8c4a9a831dec3af826f0ec534fe47384669a7b1e5c69dc0930de934e62e982930c1134de09787249a6b0a4c4ce4d3381321c5a64dcc9b0abd34c669785a1044534be08f812f055934b6119860e9a570fc41ef80049a530e441c7832d05a9349e08f812f00113496134878683ef060c67881f69a47139c2d149f9841a27e2375c6eb0ac134863fb8cff0fe9347e2d4853709f21224660856105061c1411a88e5029233e248cc9190bbd241e16f864f120e0e6a68ec61d192133062df84f91981346e10489509a33024c68c4af98b9a2be268cc12f14b9345e452861d114134562bc82f31a270cbc16c4d119132187444a4d0f8fbe18443f04d0d904e077c3e94d0b905a077c3ec4d09841a1c32683c82f0c3a20ca682c8350c2e20ba681c623105d340630885b299ff13e467ec4330912113a401c5a9100533ee1a583490c0d33e6219848908d12c4e1828345068e33e4177418b807a062a2adcb130ab6137267cc01705b133de10682aa99eb30bc3b88cf3874a223a678c18300e6061a677c0b104a5314613d8c5099db10f409981210556120257cc207049d1e463c88af899d7082c21e84af09022d4c23e815d0baa137c2d18a0b08b6008c1564ce9897a16da673c37507ca312a672c8850a1a147c5794ce3910a14642848af28da712fc663436f86de162c36983c899c317342eb818e8397071c0e5810299bf17444994a23866e288a4a7c127129d3376002809a99b70b145224083822a080404182168d7310d435c4cd98a6e11a266bc26d100131be1c6838f15670ac40408ab308a11a9663787c68c5b18b435282b899ab0b7c6214cd38cda18e24b4c61312d133462568978999f045422a4c2d895a30b2666c3f50a3217b2665c5430886193a664c543088611fa351c6a30d81331e16f848280c7018c032856694db12b45364cc58b4e125c2d64cc3897a134c1704cc1891232b265fc2b1005a0bd261dc209100915fe311836305de0bdc00b803f00e201cc61d842d076e15fa65ec3b7081d32ee31185b09247025c4914b31966217d262dc73712a61132046c4f918b50216042808d0c6132b65a085371661325e32b8560992b13242db4c93895e16da648c23b11c5272627c81151391323e11d8c88991711342c485de96fb127408a816a969f0a1c1448928963f14ec299892895fb0d4424989b295830dd44634a2f891216a429b8a2e900712245604747899a16da017c02f1032200432acc6b04722fa231ec5ed0b2e1172017cc8b005e32b4407402f963e323c017880715fa187440a8495093a204c5b08810805f2c7c648880715fa2c7c2d7861d102a200465d81e30c7a1c241368785005e204c16f8b6116ce1954297822f090519562b28561069a13c417b82ef0bda005c1f98649865a0b62017c80115fa187440a88071976078c58f8c8b101e184440d86550ec218f44c38c930e721c2414382890e8e200c40485370b5215942b08355069e325c32486390de61be4345867d197a2d3c0b58171029600bc319808317012d3e278880104da1e144c38afd163e16bc645880f0bb2202c0828115102214145be846309b60cb464a463d95fa184440d88071976200432a86e30cee2d3c40985a90c3a205429b86ef0c7a322c4078b1f0ec20a240f185af0e8e20244c3826d0f0a32f4479803114960e84408880d07e62df265ecafd163e16bc218859108662044290845d08b604141618217011e203264bc5a90a6e0d541a788f30b1210e459a85f28cab200457e861d102a201c65d81e30c22206c645880f0e8e20243b08c9d0d321a6c34e869f1226254c33b8657169e204c29b85a9168217e42b28589080619525a7c80115fa187440a81e3163e16bc16f8c9716c22d3c4084cbb991e2c7a65ccb410b12119a64bcb1f04721f8c11d87a7022a325a61cc2870a76076461c85f8995f17046574cb7850e07641504cb597d60632659c375071932c629b8b410bf2170459a4caf8b8624a232ac1e306aa105c32a88f28d1f1a3c1404ca98886168a58fcc8b10022bf4308861d102a16dc58f881b101e32bc6544cab87ba0e3a654c487102614dc2d48cab196232b41fe88070bf2134c39e873b0f4e1a8432b81e3195132ae409848705b60b8465984c709a61bcc40887a70d4210cc0f182a10836329a58fc81b101e) (ReplayFast.packedGroup 6 0x6546e58dd703a61a4409181ab023a03dc0828559041e03b43d887ab0f4a1d0c3e087b90f6a1f0c2e684990b4a16b412687190e461c6c390828312b60704489868b12a6195c0fc8b9b00f62acc00384ef0a5e15842fa84fb0b1a170c5a882168d23000c0f281951b96375c10781b509e2371c45786911189289e70087c08d23169424c85ad0e42195c2b08537116e111431bc15d020509fe2ac800303ca06546e58dd70342083c1208833106a20ac2e6824d050638043d48dc70366074c4ad81c103f201ec0da81230932169440e8823106602d43f281150b5a1c64391871b0e42244c34589530cae2e6c559800704fe111c513427f8ac217d427d85c30c6e1a4413f4ab387ea0ce455980cc882f17dc0f182a116fa05c42b38067019e0b9418d841715ed380e42288be94c70a0c2f885a50c4a1f946d088d303c6238438487390796159c06a8a63069a105c1fe842b0fe529960aa8a649c032a845334dff836606bc2788105089d37f613788309bf70a0c6fd87f50ffa1fdc66082930ffd37ee08a8dfa95471ef455187f89bf722bc6fcc26f105537de45688bb09f223026f6c283052636d46f08ded140a37cc45e88af116e259c67e4df3940a37cc45588b31beb16b43708ac49be733fc6f8c7f71bdf09bc4164cff99fe37a26f6c8c3116a22ec67f88c09bd7173448f4de9906a09bc3ff4de7875a23026f2c7f91bc709bc4174cff8b7e2d04656873703c6254c67f882a9bc31e946efc7c11bbb09bc3d44ddb87ce109a6ecc7b90f7a1f0c66087ba9baf04946e181b49bab1fe40f187a49b93083c0ca824d1b96000c0f281e91b921cd235dc1250a461aea6e9c7b703c622826e8c75f0ff21fac59987a491e30dd44784dcf9b9e0a826e1c50f1b85373e0708dcd93061d7a6e5c00303ca012c02380070baa26e26e4c19500060794107811d14ce2b6c0258007088e072c02e4dc78a4a144400347358366147439a4dc5824623da6e1c523000d23c600181e5041e23c46d78007088e37062ea85a29b7f1fe45a087f69b6b36d46de88a9092a22aa6dec48f093a22ca6dac7b90f7a12243dd48f1832a000c0f2820f1b6a36f40928441039636fc16480070a1e23c40da4dbf888204941c6846107e2143c0034dbd9b6a065400181e51a5236f41c683f1017a20ec0034dbd832a083c00182d5065e0cb41988a3f036603dc4ad80c90492168a6dac1950006079455589c70b9a20dc1f8804b012e0e34158832f059228fc0d98105023a074c0f48a171b6a1f043bd886d0ffa22bc45e8dbb18ea19d4342895318dd36d66da826f0f4936d66da8dbb9b76127425488649b7722ac25188689b6b36d46dcc26f0ebd36d66da8db784de1fe26dacdb50cea31d413787ea9b6b254c6d88db384de1fd26d8c4f908a9285e4178763104220cc41587a9094613e450b8b329b5f0af41f8838c9b5b0b1404a83909b57008c1544c89847a32226d4c6110b8e369e2f483330bd525064a082249b4b20d430c8828809f031c065806d009d368e1038220932f14842e585ec83cb02b42eb885b132d075e0f281d71669368625386e3121e113c2c18a749b3f14dc5ad4d9d87da2d224abc2b312ad366e167881e9b3304dc47b4d97833620ea6cac0ad0191364e02481b6954f173c5534d91887e258a600c46108ba0cb4600483b8baa20ea6c7c50708b936360c981ae9b17175c6c4c0ad049d1bfe27286fe9b0f14242f445fb84160dd447c8b090bf6175c48083b704aa040456a4d8596c222426c1c8951a2226426c0c26f0fe134ae11a8103038e0a62626c113020e18ca333c5150a0e063a072c66701c9312668d8d190e492b7e50a8a1094cb083c222811d14c918161c78d2b1a5115b62518ade883f31342d884c1115e12d445b8433099e1f0426682e110da121c08a877b074a22642da837511f2181411688330ada312446d845105620e3420f83b706522c240c785cf0c1131261ba8d8101020e3c20f83ab1149181641985b1099e1f0426088af022a12d445b84cd05c221b424385ab0ef60e94019822d045222641ba88f91b0618146c082570102205c41b8ce08c0b0f0408a84330c7e236c0b88b7b08a2074c27882b10af631241c68605031e0f8c2074d83915e1dec1d2889911f20dd40198115042222dc21985a31b06360431f88db02e22dec22881d309e20ac42bd8391071a139c1db8449031e000c1f8809a9b0723e41ba8081011221244c7879f065a0edc1f3818f1612139c3044d818e761a2432d83fd00660eac0518217114a0a7420589c1118935fe03881849afb21b41d2877a9af71474285818e9af302b40654b1f8332142c2a184ee959b02b4566471f89321c7c2d64af780522bda152c2a5163d255e088895693cb0a944f2491b86ea246a6bbc5d30b9e174457d40d39786034a2adc33d0ab52bde5e78af6963f0d0435649578952255a1b7c58506dd2b0e1a18b1e8e031c045614b3586822cd24f2c34113c92b562ce8c80939312544e4462d854618b23a0c78f0e8102a60b180a8938f083c56a46af8d5e271a676c23b0b6d2afe2598cec8aff13342bf495983da2afa246c48d12b12c4e58988d09aeb08ec6744a21887a28826b9c6231321319632a8c6481a3170c06849f3887a27ca538c51514e12ed612e8bb496532fcc5944d719a0620a2665c4b7199533462898cd08377)) (q (ReplayFast.packedGroup 6 0x1214500c9c50dfa073c55d494589be2e8a485c1950366083c222815d0206048c0828a650fea1fe434787a4908f1ed444884a1112d1eae39b85f48ea723c4076810501ee048c13f868f89e21c7c347826f0d22209a347c7e50fe21fac50886e90cfa31d43af427f91e2000c0f281951b96375c091811d01ee041407681b303a607a44228de509f2127434787f10ffe16fc3a981c103f201ec38f87f109f2000c3f5827f1422001c37185d50e122bd23a9c195108a074c232811d024604145548417184212ec6198adf1ba11a3e0ca8845020a03dc0918dd7036637940e9811d0bb20c0c20b8c21097609bc41388210566285a181c845093a13e42ea8aa909de0a0c2978a550ac216fc3838b3112a629e213fc7f109f20b5c3f58339142209261e586e481db372c0ca800303ca03b413f81e9036503b600181e505b2371c0ca8dcb060606bc09187fd14ce1f0445e8dd7115e13c441981e301da22dc4228637118903b6124800303ca0b646e381951b960c0c0d780f701e203b446088f11132083c42289c508fe12ec6be4637893a367c5bd4249800606546e58303035e048c4788ce1066a2e746e588f10006079416c8dc7032a0c0c0d781230ba6338419a863704920cac2ea8a6701e2375c68988990ef60e94436868f119a039c0e8803f05e20b7c2a8468f9752229231bc003013e032a181c00303ca06546e58dd705b203b46e388c109e206ac51381d3115e22f4629849d032a083c08a863702d60c0c0a486e302061c2422288b7108a242c4624637822a19d44a98b7b089e22dc218863685b323c400181e5032a372c6eb81b503660414091811d03a60b6444c8757110e215c45788bd0ffa1f04419849d0d1e22dc3a98845118a14dc3d58283155616642de877b011e0e944238673109f23944898a2f174e0b6c55848478b5210cc0b88bff00622e045bf47ab800607940ca8dcb036a03dc42781050366074c6eb88af024604743e08833108a231429b8433093a1eac34c86df0e0a11442b282b1108d213e0038ce109dd211e1a6833907d6373c45247ab9b9606540da81b3000607946eb88af023a1f041078845118a16a429b88570eae03dc472891319f22d042fc814d0b7a17041fe824d137213bc4ad805f00f6001c18c8b35114a0fac213475383861d0e42285568d1f372c0ca81b505b203b446080f701e21a3c38fc4bb12891bf62ea85d30aa91a3e16c88f11afa226220bc1c30aa90b660ca8dcb036606d408e80f701da23c400181e51bae083c2e6824d038207e4039807b0d1e105c41888270bd217b430883f505b2001c277855715fe1a465b287628d1f06546e581b3036a047410785cd049a07040fc807b00e603dc07688f1000607946eb88bb112a17a42f6861107ea0b6400384ef0aae2bfc300c777074a21a220bc1951b9606cc2e681b5041e09344ad88f10006048c20b8b9c85d70bac2424417832a372c0d985cd036a0474107824d038207e403d80730506074c07b80f111e2000c0f28dd707da0fd416c800709de14bc2f486010c56155c57f868f082e226c3be83a510dd1a3e3b988910742227220bc4170f5e1ed41ce87b688af1fac1d587f2882f105c22b8b470edd115e24e8c9d0d321a7c48986570bf2104c2b24417911e33d43b88481074a12ec43143258d3a1c245cc82a084ff371c6bd40ed8006079413f80ed1b8e35ec45e40ed84fe105c0ca8dcb036603b40f488bc81db06546e581b3036a047409180f7020a23c400181e51bae083c07685cd049a3724141895b03821ef443f87f90ea6213c44a81f9157a01ec42288bf0b4a16b438c87230e36244c34589531566001c26d84ef0a5e17d42c685890b86085c22784510122021c19288d6882f000c0f281951b96375c45788ab0b9a2fcc6e48123036909fe0ca884504fd0c0e0b5844f029210c4081427f800607940ca8dcb1bae03b413f830314ce06cc0d784f11b8e04140918757110e1ff445788c50f8212642d286b503c61c64391871b0e42244c350867d12a6195c0b8816b1bfe33f466785670ac2162420b80650a76115c5bf430391e2000c0f281951b96375c0d0820f03a61a4407b812303561d0c253868f115e21e442388b10b9a169435a824d0e321c84141895b1226195c181871f000d0c0e26d84ef0a5e17d42b085650b860c7c18186fd0a091a3e13f8743094e23c400181e5032a372c0e98691024606ac08e80f7020a1564107868f11361fc444c85a50d6a173438c87230e361c8412689130d421a2c4a986570506256c0e082a103f201ec559800709de14bc2fa8b990b1a223c10b83ed14011a3e478800303ca06546e58dd703a61a4409181ab023a03dc2ac820f0d1e23144bd824d12b607040fc807300f61eac16c800709de155c1d18aff10dd1eae001871f87ea2e72347c1d30d22048c08e80f10b56083c347828315751a3e3a184a703a61a44082827f0d6a1c8c33e8171004e1c8432b8bcf02d61c6c4a9868b0d421c6448985a50356047407b855901da23844e180d50e3e14bc29d85370d1e215c0a8866b0cde2c0c02b85c3019d1a3e6e58195000607940d0820f048203b405a85cd049a07040fc807b09de0544003866b15661a3a38fc6b50e42195c5e7871b12a62e6c38c89130b4a158438f85f5173213ec2c485c308a20a8c159862f18211d0e478800303ca) (q (ReplayFast.packedGroup 6 0x123437187090faa0d444d9483b891215843838953107613243e9848d0f9920ee3f8848d0fd50da63ec87f71a16224c44f88670232284424d8351135905fe0ef84c882fb070c2e68303041e000c00380ad07c2094c02781011202027a05fc4db0b9a23ec0e1884c8177173447d820f0c2236a42f485eb07da0f84003819b0dfe20ec4d080bb017e16c42da84d302fa05fc1b448fb86960d2444686110c0d0da61b4807c909b054c181820f047608d414987ff109709ac3f044c989fa132226dc3030ffa22240e187df1aea22dc10784db0b2e110408088af049a20cc27e81df0526231429b84c889b735d445b83030ffa22240e187df041e08ec0a98235052620cc0ef84db118a14dc2648c95115d13266a3848916b507de09084c903ed136e27884fd115e048448a4419869e32c220bcd4f00b90cd625d864e860708f468d41c38386079600181e5032a372c6eb88f101da105c18c820f108a38043008db508320a0c55585970b7a0cd40e984db024606d45ab8303020613c402f8149140e212c44a88bb074e1dda425c84b1216213438288e511f6331446188ad0b5233e2425c7230e361c8433e87290cae05bc2ef8561004e285c29b882d1126212c14483d11585285e44d89ff1185281e3e187bb0f7a1efc500c5370d6a271e38e856092171584426c84d11f722e435a88b4909b331429b88c289b703b40ca88451b96105c3008335000607946eb8e0109b606540018dcb1c02105c300833511e210641418aab0b2e083c08281b506060ccc03b8b9c89b7074c6da85d91bc2136c13787f50ff21fdc3ff84f90e87367c67e45519122023c3b944db905620b441a882f09b61f9219ac1951b96105c300841905062aac2de830b108a154407688f1000607946eb81af066a03c409181d11742033446687430e9f209c3b183a110511d0e0ca81af024604140d984f11b6e1d0c3a783d31b011d3e0ca81af024609bc3f947438bbe1cb413786e31a4118060f4851d036510666e581951c02211420b80ed0bb223c400181e51bae36d420c8123035e06d45ab81d309e20ccc19586250e86180444a88b3117e22ec2d485ad073e1c8c45086a1085e191606a82a08c031804458889b1186281447080d5085e2a52300c5bf195a22a444988b5140a23841cf80d5085e227a20cc601083213c40d981d30c8a1d0e415882d106a330441746459b6e13e46d94601820a2a8c0d781d30c021d3c32244199b6a17646f08743083236da3a1c82d19fe20ba300c1d303d2376226dc4f90c6d105e00181e5032a372c00389c7088e175420b81b309de07a40e081c30e85105e6e58e01082e1ea4107819500060794003844709b6048c08189c71b9606bc0e984170c02375c076882b041e21140ae822b106a347c41644db9b96065400181e5082e18044268dd70c8a136a426c00303ca06546e58dd70ea712744154645905604543f244db8c02105c278800303ca271c14180ed032a372c6eb81c309b620b2300c41700060794003850b105d105e00181e5000e142c2788dcb032a380422389c71bae083c20b88ab0f7a180432288bb157a1d4c09181af0206074c0a4816b0cea18fc4a9872117f91d4e00181e5032a372c6eb8abd050603b470181c30be237ca322c00303ca001c285841701da30c46db4601800607944e381951b9604140d7895b041e001c223883b1c02142c181807b0206375c20b8aa301da1ef4478889505061764422815d045630c445f86251166089c45d85bf0b4a27a41cf8cc511421c64322842a882f000c0f280070a16372c0ca8e01138e375c07684170386176430081231bc118061418195035e074c4228dd8882f03b400181e5000e142c2788dcb032a38044e382831bae078c0e18db5082e18044228b5708321d3e37e826f0fea33043ff46fd915204543fb441999fe1062300cdcb032a000c0f280071c02375c28581c31b6a03b427889c705060414091841909b7211467f441984de1fda20bc1c303c6000c0f280070a1613c46e581951c02271c07685d911e2375c20b850b1b6a078c278819510760a0c22385d9041e048c0d78103060601dc03d805f108a08ac312822713d2106445688c31a3e22d220cc1e3000621342d687190e461c8448986a10cae0a842b38561085e136c30085bf11a617dc29d80cf063a10641d9874e8c03281c44d44179bf637b2181c1af020606fc0fc427f91f6209a0e1ca6501da09fc6ee827f032a000c0f28dcb1bae03b46fc827f0c0207a40768de301da0654107844502ba040c30081ab04fe070c0f481d3020a21141818417174509fe0ca860103d2000c0f28dcb1bae083c222815d0206048c082884514ca03b42ec87f50ff21e943ff84f90ea612743fd8a631575070e0ca860103d2083c222815d0206048c532800303ca372c6eb81c304fe1fd43fc87530f4909fe0e181950c02083c222815d020606ac00181e51b96375c53280ed1bba09fc6fc41c3832a18040f4820f088a057400181e51b96375c53284d9184212040e186fd0d1f0e5c2d14601841e0654222815d0206048c4228a6501da23c400181e51b96375c0d98735142e180426c8a0118411806485860104de209a300ca65032a083c222815d0206041409181b3121637746fc868f0c01285e00181e5032a083c222815d0206048c5328dcb0e6a06cc422871f05be) (ReplayFast.packedGroup 6 0x21f433e895302d62ddc0a48431090910662d289668647169c0fb40ff82fa22140b988fb10f613c44408347061a0d241a58a0717e635ec07f888d035621f45308a890b2e34b20d5c8250b4e07dc08281150fde0814182841904ba21dc6bb861b19f503fe440830d02e605f444288fb140e2fcc6bd882510f61284278830f060a16942d6826f04ba09d438d87ef15f61e444a9820701fe2b1408288f709b621ca07fc4f111020c340b9817d110a23ec5038bf31af621ec412830f060a097457d8345069621f407f857d0356308442640ff90fa13c4440830d02e605f444288fb140e2fcc6bd85bf10f6128441285a50b5a1c6c39485df04de1fbc187830504ba2bec10389530e4619f438c891304ea1e4407f88390ae224c414d85f70bea0ecc2ad844f08aa10d4191853e8ab705f444288fb020a23dc2ad4931951205241a38345069605bc0b5802d020a06bc47b80491a2a24c442f4a07904a21ec250816309e2016c02c830f060a1f4429681f50222076c53d8613111a16940fb85ad10fa1c8c544867d141d23ee440830d0dcb145c5fa88fa82fb2204186830f02fa21ec5f88517142e199a0bec17309e222041878305089605f43e8852d0c3a1b9424384b5099a217c4938a0694b3254c2464a0790fa04443f78b7b0dd219f441281db02e224c6019876c8dcb112c18783050a5a18740b1805b00b20d141a581f50af905f60b98881068e0c341a58bf31af605f443e84b508fa111441289ad16ae04d4157417d89e2058c0be885f099a35cc3b688770dca23461d088728dcb0d1c02c834505de2344162803e82fb05f42df8347069225bc1a28349091a1b9437188770e5a188c2ef83cb08491b961e986e5091905f6182888d0c2e33ec6bb817704c61fba0bbcb5702eb04d409186ce82e7220418687b302e62fcc6bd8175110a05ec62a87ee82eb22040b9830d17e635ec3d9817514ce21f42d3851710f607bc27881770ade07dc0828183046e26b4412417783de0d141a5857d09a201640bd87ef025208dc1138a59030105d64408173061a2fcc6bd87b303de13c41a2834b02fa15f425c817510fa05dc3f7834b068a15f4186830f060a098c5038afa82ef07bc1a583450afa05d40bb893092df23e4439417d8f6622040b9856f02fa1fbc0948237040a054c4b7822300261b3a471c23718b105f64408173061a2fcc6bd817b84de20920b9c7b31102238c4428173142e22243108ad282e72094440817d11c622143e8830d061e05cc43d8bf104e6199a0b9c1770fa213c41878305089614b44b3817314c61fba0bbc17b02ee29ea4b3c9671119298e08c85a503ee056443e417382e605d4498417394f605cc49848e382fa22042678a171112187453d817711c5289e1a3834b14e505f63e8817d11f71f4447d888882fb2204533887d061a0c3c5f8817d1016096441249678b8e184c67d4187846e24c20bec4f102fa1fbc1038a19023e061c531417d8866259c309861d111a22142d4848b02f9259e08c834906960a3c648888d110a16a40fbc48b1be9061e21985a7091605f43f78207143204bc367417d8232259c22740ff91020c3402d830f03ee2fcc5948bf1033a07cc07f80f30202289c3d9811109e205f443e8a79110a2094135818694f31ecc56289530e363312513ca2710fa299e25c8a88944f289c531cd1d1109289e27885a7091616b438d8953158a046450c87ee83ef22240fb8a178fa223ee139882483ef23ec4408a17034a29ec44481a703ee20941b488250a2e22242788a270ab6221463089ac944f2224513887310f6188c30b8877111a0f4c2df85df0e5a1b8c26d4a2790f61ecc2478873110a169c2d6871b12a6136e24684da942f222444081a703ee23ec278856f140d0da61378369040e1fba503c3490696082c147888d104a281c48ac5a90b7e121c1a28349110a16b438d87290bbe10641e5842510ed23ee444888110fa23ec18783050a5a069c48a8825140f2d5c4d6c26f0fdd24561878305110221f447d852d034e07dc0ca887b111213c4442884d096e217c1d7876c92170e8c439484d86960d24147888d0b4a082c1a3830d061e0c14544847d02b210c43d984a10b5a1c6c4a9844f022a1fbc112882504ea21343c848fb861e145c25681f31511213604986ce8ab721cc1d184db9626217a20cc39f10e60da6186830f060a09bc13a87ef11ee1e420fbc889104a075612e880a830f2d5c3f7417d868e0d2c24240fd87ea0f8400340bf8ac2156c2af40bb9aea136c05f88250ab203f405d883481fb0c0c3f2881d10461d240e187c9105a173441d88290ab214dc11d81531a9e105c4fc81f700be0a0c41584891a8e13240c386df03aa244c20c40bf89b635d405f85f10b9a20ec107855901fa17b41f983f5109a05f4223819b09de0da4126484d90ee21cc1d0876c81fb173441d80fd0ab20c14187884d068e016c1a4820f02a623ec0ca8b0b020523ee0a9823b03ee14a2426c121023a14a241dc61f07da17aa1b4c1cf0aad03f607e817d03860c0c278850d107608ec5198368907703f40be820f0b9a111c48240fd83861734181820f1b4e0fd430f85ed09e2147c19b832f1076168c07e80f7020209341c683690006134c04f80cd01d6256c6bf483b860608ec519837506d30da43eb826b0fe90da61b484890a6e20ec0ef8d0d0f9a))))) (q (q (q (ReplayFast.packedGroup 6 0x205a3d9cae305620da42c187b30c3e16c44c68935090e1f4444a88611122078c01981151496285422847d199ce0cbc2f747b3911e0dd44c980210e4e083422285a30b9a095c407474b88a60da40b185a90b4a17c410888a3116a1d2c44b8d6112360e34010823f0e2a0834222815d0b4608d42e485cb0b9a0a645798d2b038e070419782c9066206cc09f474b80b216942d488b506d2228c229826d04ae09ac3ce88170fba17344d480ed074a233443589b905be0d940238715019a00e401082f08ab717341e644538b521694229855b118222dc37e88bd03c609b43cf83e707d60f6c44c818f08861d2c4578c9316be1db61d2886c8e97023c2c38115093a0e94547886d0e3f052438f46fd8c46107a2adc3e907b20f941f685a90b4a156c136879c8ab7187c2d8855b04da2bac3c6455b80661bf4571855b03c61ab61d288948ab71ab42e4855a8dfb09b43cc46ad8b62121c2c189350d5a05c433a826d12a617a457387968d5b058c13687e888a70da42d485a5113e228c4528ae3165a114c136879507e633ca2fdc26d0f29114e0b183691ba6169445185a9113e17c44318c2f09762d8444e8115093a114c5428b0888a7161c2ce83750902223c0a4808f151d0da602c85a90b4a17c420883ab074209bc35684531126218425d82df0b6e2d9c5b0826d04ae09ac3c988170fa6082c0768841137200e417a82f7045e08b401082c100f209341b4897d0f95114e13783a1075610442d485f108a609b436783750bf51b3e18a83dd067517ee36783f3116e17ec43646cf8f321e342fdc2df1611114e2f885a50b5210441d583a104de1ab41ba838d071e114c010886710da095c40b820b0b9a168c21e82d5065e17b2229c5a90b4a17c4463838d071e0ac415e808104ae205c670845305be2d0c11685fa88a708442c185870dfa22dc45482170d12236c229845109e236f430e85e68d5b22d46b0889710d60b7c18288f916120f041db85798b460e341c7856f8042311a2a8c993012a0aac2fd448d9326224a20cc081132615421b4c993112621843c984bb05be120417a89490b3a0074584839b0786032a1a5c8931b0a21821a4c30518690d1e3e983cd11210d1644b879d07e6230219dc8990f3e0fc41ef818e864b0fcc1ee83ef0f210c3e4c98898861b01644dc8715025623d2182c4450b3a0b7c47c8b09076e2b520bac26f04da095c460879d1bd6205a0b9c8b5099e22ca068c0d1054101660b9888500b208ec0b9888502ea22243b683050c3e21dc2db805909a60eac42f430582e616d4442428f8b82170c3568a2e82eb05d441241f591ce12320bdc237044d05d602c825d101609bc13987ef11c61f4202cc0590f65016e669815080b305d402d87ef00b207d443b861f02f507d63b68347069223e4468417b82f622220bbc5cd0bd903fe093813b0559016e41281770fa2106402d82390d9e2d5a02dc0590c2205dc0b1830f060a03fc2ac852900b608e41028b570442007c0a080f301e208d414c85cd04a627a42f6405980b2249c3f74059904a0d241a58059111a0a3c2b7405981fe078c2d5830d061e0c1402c84950a6e0cec137888904d61f4412b826d102e1e44670883b03ea21dc36f86e312260c9219dc0ff00b214dc24a81e30b560c14142881704de2224670833b11fe158219dc5ab050a205c02c826f11120c14670870712a607d413587d083eb17a4278852116f621ea068cbe30ac90166137887d0b560c1444481f505060a141438289102e338410580ff068a21ec24e81e310721d2c19d830d00b20c3c182826b04da093c12685e90bd61f443c880a513d21e2c27883f3107621cc43b83690ce619dc068870916890da61a2887b01fe078c1828a4b16fa00b40a48859151212ec16841f5911221f42d5830d061e0c140fa887704ae09b440b879119c220ea1a2c4af144d07d644480ff03c616ac186830f060a0d2c12b826b04da205c3e8879119c237ac2f4887309e2148443d849d022a07d433b86e311fa284425d885e83eb03fc0f1869d06d103fe3b681f502ea23ec41281751102213407f8881068a0d2c2ba888102ea133442f8347069223e41d2887283eb20940ba80ff11020d141a581f5099e15e42ba81ef0c3a1f4420cc273111107d620c888903ea1fbc3b6888102ea0d2c1a280ff0c3a15d4266885f061a0c3c18283a510e609b43c8890b87e617ba20cc9ad04e61f44102830d061e0c1413a822108321e420fac17501fe220402d8059068a0d2c30e857b02ee07d247dc2390fdd213630e826f11111b3e4a7813b0d9d1b962e685e88ae30fb42f7456f84ae202a2adc26d0f21018603080d9006a191c31c453f826e293a26dcb0b0909106604989710d9d0da664e876c83ab081447b41ab8256364a0bec12b003206da0bac88502e71db41a38349074e25ba07fc881061a1b9407f817d02e6220443d882502ea1f44088841882eb05f44428173104a21ec44080ff0ade136c278830d17e635ec0ba8105022a1fbc1b4887d0356223448a820703a90da626d8175020a0c341878305096e217c12e8afb06d2242a26dc34706920d2c2d285a7111a21f43068cfb0b2e07de119848482eb0c34187830503ee21f425b885f04de09741d187ef15f621cc0ba83688833221443d848709e20d1c1878305069606840ed852d083216b40fb87230e36) (ReplayFast.packedGroup 6 0x205c30f897b141b17ac6d385e910760f643c885110f0125f62d58835164e171c6d485eb0bd225f4590851109ca1f24422825f102d25f655783e105261e1c130881692e317642d582d104d6095c40b897b12e2343c3f085eb1b4e17a41498845155e1394586497180b20b442ec85ab04ae205c4bd826d04d626a44be82930f42229c02e804712e20e8444d497180b21e840e185d912f60fcc2f689710a2214940658d65140f0254188497d8b56095c40b820b0bb225ec55585d90b5609ac1368257102e25ec127824d12e22a044be89b11a1e072430487e09363016455489ad800a2f324becda907ea1e824b8c5d912f617ac2f686111a1e144429287a1015a35924b7c3f3064a06643c0496d8256061400b886780260e52168c5a505a2219c4b3cdfd11810106259804090cf0b442d288310fde1694168883110ce1734135826d0fba1e741f685ed0a221494579840710f5219e16885a511460e84433493184d61f72433c2d10b4a16a444b8d61116a219c40b85a505a22e7a48ac38d00420e3a433c20b0b9a168c221844508a60e341c780210e291abe0408089132a1e72229c3dd07de2bca1b4c38d071e25b46154041887a2afc357804085a30b442d484530f7608ec1b48c8d116e16a46f743698b52114c44f83690742224a0c4c07500f60622229c2d110ce114c1b48d750f6a0e943d7486785a20da46ba87b507421eda405ca4908991f4628f85ec86d30da416885a90b4a1f443dd817319d91f4616883691aea1ef45718dde86d31f442d482d106ea17c41b482e310161eec170823b11f216d41db84211611202e3e882d11aea202c1f387a904da1dfa405cd750be216a4168836905a224523e8c5a905a2202c3e887bb105a08ec2da861f04de22da3e8c80b0be216a4168836905c6219c22587d1126212f46ef47d186ea0e3430f87d090cf202c1688867126316c4676861f1bbd238e13787c0901717c42d482d106d20b8c40587bb04763512405c5a905a2264c1ba838d004217c41b482e30ab2202c22582d5065e238c25e891587561eda471c2d10be216c467686290f52095c0bb87a690170b444058867897a12bc3dc480b85a2264c1ba838d004217c42d88ced0c521ee43d4843d04ae1e9c623891086d3219c40588e30b6e33b41b487ae90cf1eec6b1886691c7202c2db8ced060a1eba444c23b1929202e25e84bb0f5d19e61e085a285a31694168867886930eac45142d19112202c168834911c616a42f8882d105620bc08a84b5197616dc1828821094623ec632827b04f21e1c3e483df07e22c8447ec4430baa2c7a47dc37511bb160c2c38993071a020415888dc860b0c1416f8b5c91c7202c444834905a2092243ec263102d09262c185811056045424e888109f20204227824913250d2616885a9105a0d244198ae3105d0d26168880b111221f42f885a9105a15641a482e3106620a41ba861f11a30f943e8838c90fb202c2f882d10b5220b42ac83ab069320841a4898d0822187c43e4349904212ec4108375069122262d288d1102e098c2d288d1102e2224405837b1182238c130834491cf17242e58af291c7169446888170b52222445a843d10160dec6b08b910a420f345bc85cb15e60b2435d83931362237e00f871491a316a42d28889116a10f4405837b1ac2082c2d185cd0baa175c4608af311a20fc413d879c91a30b2421e839304f61e7404a87150d7609e43ee488985a216a4416843d095e16dc5ae82df1111223613c87c891130b442d4882d101624d425785b706ea10f4444861f106608bc114847f0b4613a444683e307ae2c82446c375071a0b2459085d718c905b60a486890c7e05b2444c2d1110b20841d588289103160c2c38115093a13e446f821690fb114c452480b90160b442d4882d104e21dc414845316c921ee1bc8acc90ef0e844134873874a2d8a426c5831099217e24e844e907320e43ee484d89fa12745bb4839960a0fa41ec8af3104b17246b4480b8b4a19e616888308ae301c401f42d184de0b42273c4c11975114e25d85b706d308bc02c82df13b612ec241848109ce1114157800505820d64177430f85be15fa168c3690b5216942f885830b0e114c16888c1114a22dc37e88bd03c609b43cf8571061e085c33c868910da18fc46d82df04ae205c3a584bb115e12745258cbf08a11d2e16f8cea861f0204047830e8ae323040828115021a22bc3ef8a0b0a1e148c0c7840706f22b343f744198a5e320a168c45306d216a43a582d1113e187c2d884190ae222a450484c110ce22cc33c810d170a1f622b8c5a905a210641b4889f0c3e16c424385a50b06161c08a82170d12236c22784f11016179a20cc081011e1232168c36902c616a42c382d115c632cc20c888f165a374c0478571113a33d408a849d074a085c431868909760bd431f8a0c8ae3324c5af843d095e117c43181050cf1106602c82d119662b8c30f85b1131a24d4243857108322194455826d0f2e19e45498b11107617bc2e58dc70de919e62c382170cf231d22b8c61f0b06161c08a882510c2023c13682170f1a1a2446d844f09e215c2412c5a5074a09b412b87931076173440b47b3942a31d2168c2b106d216a42c185870f66023c1688b2d104a2d8444e8115093a2372412c3a510c50b461bd85a50c3e263449a82d112da202e2e687ef84ae)) (q (ReplayFast.packedGroup 6 0x2d8466a4d158c2617aa689c3ef186933fe67f88ab093e21a2685cad105a209b413582571a1622942b487d5101e171c1f98293041617b41278aa90a4a02b461a4d0b875a335267fc4a50932219267ec37b064a0cea67dcaa908922d1267ac2b1028d3356124883104de3352679cc1108bd3356124883106f62b446b08cd499db311c66ec5a308820aa266ac8c10b8e09b413582570f3a0d143ee88170bda14942888af3081a2b324d8c0ad1361334e1f085ea997f0dd46d74cb187de0f746b24a8987c62a2400282ab11f1320e53e839098ab30446594c5387c632ca2bcc3e506ea15e261ac005000e1c9a615c4ab09422192613c0070279304616782c917fb001c1544bf784c6201a5fac37516892fc600380050df52eae1f7851f12d52ea621e84b1136e35645fa4ba5874a21aa43ec5c70ba621f44604ba3872a2cb616282a896271c5450bc3f1142d0ca62f58da707ba2bca0bacb2d0b4e05d458983a7075e0ca4416882719aa2082194cb2d02ea2c4c13783289743168c66f85cf000d0ca61d783a7065221845cf886c86530e9c2d3826d17420ca45cf88929743226466a88b6973f18542e383e50bd52e165c28892973b0f945604b638cde0542194c6150b8e2674205841105be23e414b879315ea0ca2596c24910622d8c5964b9b85860d8c26182f906ea03f41c88b918026026a5b1c249106205d45898615049209b43ce83ed04d62e920bac17516c62e445ccc3a7111d2e461d68b62970b225416f8a6c96c705d412488a30742225a5b0c3ad10512d7e13788a492cf0b141ca417592ce05d41d688a504de20a25aecc1f10012d162e98b4496b7001c3684b5184de095c40c897b168b082c2d1496782ea09244b34b2d84de23024b4c20d0e29161e1628095072905d60ba858691ff20bc2848bf68b0f26ac2c346af8956129c43445878492228c1d5886a8463184c5fd4175849205d43df83ad0f6d05d60ba85a704620eb444f423182ea2c4c1ba821105be23e420685870d5e08c41d6889d022a23741f985fa8463171c415811511ba0fbc590854d0886121411885a28d5f121c55e89690a8e08cc241458785be0dd416188c709620e441f783f315ba29f20bacb130b8e0924108858710621abc59688ad137e2d1410b88bb0d12184c46d8175116a23fc5bd4b2d86ea0b0c463839107de0f745798ce5087e2364230820d184d05d62e3824904222cb445689bf168a22ec3098174968b17641bd8249093a09b413583450bda1f7446e85250a220ddc5794b2d896210f44db8d5919c92c4e16887c305a22b4458982491596230a589c2d11626226c1688249163f0e9c4614b1385a2092446189ad06ea0f945894ad185a2092456888c29627231c458811509422372380ca730c12152c02e4329919a1c02124c329049216d2588c3a511312c2e464891e95eb223c1f6879295d7229c1f687a0958b17ac288841f87c20422124c24906520b4420f8da514660eac4104a1d81020ac4562441f84de0b4447d841f07422baa20fc2d10652092420f8611146621b41d588fa883f28cc47d84111a89092650e8249083e09bc5b2441f961628741948af50bb216ac1378279083e298c41387c904160a4c42289a9046a05842398904961728741688a54943b092416888fb143a1844581c3ab10d9287616888fb04920eac437424985a2092447d826f1b4923ee47d8a1d118923ee3088619114909261d0832905a223ec57a84c704de341441382490f512bd619485b691f70b4457585b7090e131c57a861110661f04457826d022a25fc20f88fb05262aa419d4af585a21f0c46288b1164e045413687a107e623ea575c89b0c222262573c3ef16412b4e1f28368958b0f2c1ca4abb800a2f32559c11518e92ac62e3891e9547001c1564aa187e617b448a838d0a4a0b5207ec3e71581016602c80fc882f016420b41c380b2070a0f2c05903c9180602c86008c0b01643024a9f80b2371a549c0591b851cd602c8734951301646b342d980b20b62076c05901d923c602c88f0950b01646a84a7d80b233724c5c059131507ae02c81ea800b01640024a7b80b22c4253cc0591541001e02c800692b701644ad4a7380b229f24d0c059134107a602c81e88e67016439949b980b226e202ec05900b9233602c88cc94cf10f428b89b6865308ec1944a638422171c2e9881704ae307c41949719bde22da446c3e1110314446b2432992e2107c194885992fe2234419441f8b56205c6328baa865301644b88a1105a226b410585d3052621140e1824f137202b45e680451362107c05e832d06660ca40d18a9f11e9107e02c89711422070c168820b135a0a4c2e9824f015a26c45e689b9008a26a44228a630c12299c20f87a91066209c0478859074229cc41448598a4614744158881105d107e02c8a67008a09bc3e08859083e29ce4668361019a008419c441f84de22645548873131a107c2a94a67812a264a42ccd7b117a078c42c4a6380b20b444d685d3142226e42d78619142e289c5248873104d29862918a14949309bc3b68898944f00e4160835d05f1285e04a82cb0729285609c82cd08c521662c1858709e2148c19788af022a127422786e90d1619f410b8a4b010200b442c4a1198a21e7c507c26f0f0d26b652a88c492fb016454089ac92e317642d582d112fa09ac136825712e2) (q (ReplayFast.packedGroup 6 0x89c68d8d369cc7368c5f44e5f8b6e397c2da4ddd844604c46ee4e619cb60dd451988f9192a103c18483dd1895397e26786289cbb070c3864e5b998616da574c49b09fa0d445744e598cae1592264c537099136360f38d8c9caf142461a4cbd93260e4416182e1197a23e272ac4471c9923c647885a10b320ddc156824d142e06640024e538b9a16841bb8cef12de06642f685250f21394619785289c9f1114726c20f1221392e3ef825d0f8d39261ee8c109c8f12842d64e4587c209dc3c34e438bf217dc2e18ac29c83048c37b4e3f8bd6369c2f483e11c7b14240844e3b8f8a1fe430e894d1c4338845924e398fee2b8c3fc4e378c3a33342f585e907c214245914c398b9a0f341f083f5009204e44f7800480c312740f186a100c20a8420d8c389c5b254c34285f713821624716821680c3078c350867d054201845254e358c3a38aa70dc3790161260609189809bbf097413988170fba293c0e18dde9293252401182f4822f045c70d4e33826a0892718c1350da138be09a86f49c5b0e042284d1387ba344a715c4c1131525d6258843d12e938a621c84689c4f30441c94e25803a0b526f2c227129e3792711c5bf182a2b0a710c3f517dd019e03380e49c3f081c4884e1d8a421b9270dc2b708a10fde0e186d0877b012406680c5004a0ef41fb4e1985662582694cd2900460e42176c2ed05c1212e12b881b0386212a0bfc53702fd0d9e268836685a700141694dcf8b6a373c2db4e1794ae11b270ac43f09dd384e6098b5686cf0d9c17b4ae787ba2b9a708cd4f0fe1383e02f89b88a0710cc24785029c1b0b0c26182ee9c170c943c94e0999c21cca703c11d14f20602702c25b04ae1e0a5dec11f025e1c323d6c11f025e21023d5c2ad0f5916562e28bbc8a7b10e429e85950f55380e1f08c349c03145c0f481b69bfb082c126823502c307140b04dfb8bda17ac289862a9bf30fd46b24df58a322c8a6f9c513098611726f6cded0f8a37be13887829bdb09ac13687809bcb04ec3924de1865a37826f1c5eb0bda146c3154b6992fe1ff413987c491c7238c3d24987930e2da43f14bad98d62eb26f0ccd10a260b4c0118a209bbf04d438a4ddd844604bc6944ddb84722d642da8dcf896a18a26cec3df07e22c8a695c23702b20814222811f1a55237e68d822111be087a6b9c5c91951359e2228d6698ff005401182f29833025c4ca4957929e29a43b989570eb9237625a8c7e8aeb02645e6417582ea15d42d38775183205d43b181751b3a373c0ba88dd0eb635cc6ce4dd987de375a6b9c5c704da09ac12b87590eba1d841058a651552093c6b987169baf001400387169b9f0a4c6cf4dcb8b9e17440034dc9804211826d7c44509092d460c9805c80b700a402d48dd82ea367446e87631832185455d48dd82ea15d46de8b5102ea15d41ba87630ee612840b18aa5183209b43ac83f311b92d460ba85750ec636742d28daf0ec62d4413589830eba371e30a89429b87143c2304daf82ea15d46d78dbd952a1dba6d7c1751b3a10f41ba8b451b3f095c3b04d9d8aea16940ba877c907b174441e4a998b9e2a626c9c5d1081a183a4b4c9690e2a057411a43f7865a0fda6c2c2cf1b0304e42304d7f918a16a445b4b8d8ba22e324b9c12d12e531f615f845e95af001400386f490fb066456b47018faa144461a45778b8e31f22bac17510fa1de203dc7010aea01ec2bb4d7d87c62bca31dc63b02a1359e0ae84809a432364608487d82ea1d8c43e8175130605d43088aba90fb05d43bc8c1910fa187c690488d8bd6369c2f487a1111a1f82690c1750ec62aee136826b04ae1d643ae87610386173410585eb1b4e17a41f08511157521f643e8c1982ea260e4c1876290fb05d456a8c1910fa05d43b8876304da09ac12b87590eba1d845a185cd0ed22a841ce876e983321f40ba8c9315ab1df42d4877490fb05d4116887c95430dd45504a89982225e243ec76304da09bc13582570eb21dec3ae87610b9a082c12780ed155202b438b80050a4a0fd40bb483d881a182a2a6c3a7183112e61eb8a8888eb12e42a38482861b1534221848485a314445794249888a2b520bac2d1049211d441e887d02ea2d4418685a7105a25c412b86151a6a204a41eca05118511d643e817504920b4441e89ad16a20c344cc829308e926661088d6688eb284442c84751aa2102c307854d0a9e23344cc826f156d266642c8a111066095c40c820b18be26e41278049006e07b4056807d06c2063a23ac40b11f2056423a860f052e29cc11688cd03da25646ed82ab00ea266223ac3e70a9e11d402e88cd03da376c4b68075055604740c2430d861a20c241ec87d02ea0b4441e8b510c2a26741498b61173318546ce4b619a422bae1368ad184ae1e1241ec5d9082220d4136826b04ae1e8457587e1103625ec53289b901ce07b402380c9015a1bc4095883d13de0d846b2487d90fa2d845688b989ae726e4056812b03da28c40024b518422165c2cc85c70ba62d445ae4d679ab22d765ae88329ab309bc12b88189aa3209c13788989a9f209c6a2c2571019348640082610f0d2b461d6887d849220c41248ad110fa05d4186c26f118209b413582570f3a1f7440b829304162aa4076830c9a3b0f841fa8af2861b26e412781ed061a02b4685c52515e53356286846096c333545b0826f1a16) (ReplayFast.packedGroup 6 0x87c110801f1c6f048c36d49c18be20dec1d089c09c5b316468d86d49c431e5c3eb81c30de9380e13a8e210eb127061cb877b00c227043e8823904ea380c3ac4e2184e62fa47318d110eb9380e102821f18f22f7409182730eb9380609c8e009bc3070c58d4d1d81261c9268bc2271a23070c5ee4c3d84e61f0251dc033095605c24e0c3a1127126c6460895784ba205a3e8c3a10ebd0e5e4e08d11072e02d411c8a3a872f34444ab89c10f2a0e5c1818d190e4d0e5e4ab89c11a220e5c61e47b787ea1f421cbc795040a31e45ab8c1701e603c407b8127113a1edc0ed839704b2203a1cbc5cd1362094c70f8559093a13f405e83970e8617b444f89c5090934464ab8a95952a228a5ebc7d5040a2f5c1124cc785060a140178c9f840e17341268c3998f22d5c00f80f3179903ae03b80ea985f024c0044c238efe1e8c0e180930db52e5600f8bcc94bb0c0c52e812f02521b52582c205046e0882349c2050d2528ae2f585cd193d237e1028a2a904b2c144128d1c8d2708dc46f42818b8a17042e182810d261afa2b6c1db0ad921ee1f0887a96bf0e843f94a7f8c3a388471b49c180c21fcc4abc3a114fd038e102821f0ee22f74071894f02461ddc3b9875d17da255c27e849d0ed21d0c4e04b479a362f7253fca7f0eee24e43b8861d13222d1a57fc5cd005d038e30e80e316020fd455ac5190bdd2a0611b8d1a94ff018449c87710ebe0e743b48a510eb62ebc3b98c7916ae12740f1821d003e2d0c3ba874309fa1d74091871693832d0c3ba49398ee20e7c3bc483f8a4a2c823e5c3f507c22c823a7c74f0b9a172c2e48b6111fe3524590474f905e17ac4a685e90f92391447f474d8b9a17aa045c3a513222082030c74f00c2022c6a8469580be017220fc2750f290d2e34c869b12261a144e08216811701845af80610742260a030cb950bb201840458d11112a353c1a583ff8b9a38fa045c06101160d2e136879281172e54540808b05060a1420a802e81172e540458257005d022e5ca8a810b9a0364030820b082a26a449c804701161ed411d81ed0f9617b42888109015a1ae41298071034e29fa045ca8100c217344d48939008e017c5ca80d9111e1dbc1d5808b069617340d08105022a27bc20f83468697078c447876f193a1a6c34286991226038441f874d172a085c2c689c1168217d41ff840306962b0c27d8ab48117078c4478c9d0d3e195c34e86770d36254c34c8913042a022c63a8861038621c441f88411872224424e8b7d172e052434a8b410bea224c29784bb198d1a562c485c308a2113c27d869495030184431c26b0fa50dbe5fd8de119a101860308b9506de218a20dcda70835218e2ec8d1711421dc41d2899110c526c62ec8d170b9a380a1b7c061172a0dbc1418285005e09b41358795082a1f521b7c0610ee22e54136826b04ae1e543ea802f06de1a6c33a83a510c6173406c81c30ab226e46b1804715010dbe5ca80610ee21a14364836e836314440cc81b086df0e94431826b0faa09b43ca8257005e173406c81c30ab2023c4dc804713620dbc39e86a10cfa358c540c7b71ba60a8406a80a10d72292c61a889d18720c4a4d8c1c300721c9a1b7c5cd1372011c105886301b2070c1b783cb0bda0f342888c350d720de403c85a3089230bc25d82f686df17344dc80470416218c06c81c31362085c08289ef186a0f8405686b906f20f341b780790b460e0c22482b115fd26c6431858d0b262d041c1889f056230bc25d82f48d730f846ca441b95020fe220ac5cd01b2070c10589b1049d01861d080608703173406c80ad1bad0a7e1fa83e11bad038e30e8ccd0bd617a41f085091bad01865ca85d904da09ac12b87590eba00bc07685cd01b20184141871704162aa46c4800480c32e54136875904d61d7412b802f1cf20184552839d1ac61da206cc3f5010f14942f6406184da1d64135875d172a095c0178e790ee617344a687770bb203b439f87650ed6021c06a80d901c60a7c0488e6f0eb61c5c24e800b073a105420d80610e221cf435c8566812317342ec80ed0bda14942888dd7015a308c0644087810e09b43ac826b0eba2e5412b802f1cf21dcc2e6894d0eee1cfc3b2876b073a1da40488d630eb502460f1849d156a0a8427d84f30d321a6c489868512a638b410b83ff0b2207fc10086bf022e0002043c26d0eb209ac3ae8b9504ae00bc73c87730b9a25343bb873f0eca1dac04080911cee39bc3ad849d010e0364071839d0702105403086e90e7a115435cc4fb1c85021e136875904d61d7412b802f1cf21dcc2e6894d0eee020473b8e6f0eb612740f1808701221cfc3b2876b05420e0434c869b1226254c716845508a20ffc27d86b89cf317640768c390e2d2ad60f1849d05421a6c3428953156939de2e685d901da17b461285250a2203ac6eb80471af139d61d388c09ce705644864e718b9a378a5cacb951b7a2a5444747cb87ea0f8408487cb0a2206ca737c5d901da0fd41f08dd70e2e2a362888199151939b627881769b7b0eb46de4e6b898e118c22e82c71809389e2cc85d70baa389a734c2c31cd22772522c2c3148a39a607f8390997314dc47289131971395e31585191cad399e1f98de29c0717ac7338da71c05335621f8cd49ccf17644508d171b0d32ae1bb8caa9ccb14440cc89ef036207b40264d379cc6)))) (q (q (ReplayFast.packedGroup 6 0xbc13a85f1010a13c427c80ab095e324c50589790472008c5b4878319d6070c1554085850a00bc105828304ea021405584af192608e45b487830386041e5548d8b1646148c50a870a810b0a14017820b053a09cc1448287050616fc0f18465072e104424e81070fce1d145b48085182a177c1e8804300be26e42cb859906fe00c43f3849d03c616fc23281670146196432d89530cae2fac5cb863a82cf00c4232816f074a19cc61987eb1226241a042c49d0e621cb408986430dc62fac0a8866b0cde021402b80310145044e24e87310e5a1cbc33e86cb0dc6195c5ff816f17d6159c01886510c960f5415a80850c620dcc1c141078472398c5ab82351686007c0ae83a50da10346254874b0fd502ae10582830fea1e5c11c82350442057469d407f8386306c066406984de09cc12e82750ebe1d743ac802f03862f7459e8a4e80870a1c144864b0cfe0a140f18b4f15862e5c21a87050e0e13744a98cb480230e5c20882d900221f043ab8857110e22f445b81e3092a14dc11c8bb50ffa1dec0178b6904da010c034831919c226e402f81070b1202ac0a6807f01ae0a84068869f063e325a055c4690de61a8433e82a1014205ba03fc1e3092a041c2c5858d05fa023c29b864b0ca618e433086d70156044c10b8c4d011e14dc20285f900fe1cf2089c683122610142fc41078a6e2d04656873b063e3962034c26b0a6e12540f18397082201a42de85890b82170c4dc862f0d7a017c36086f9020e053432580d701a20e941ab4107892a295c23485050dd501a61358537092a078c1cb8411168232b439e873b0d4219f432b82a10aca035c06f8069022a044c083821302ce1b0c3258357029a00cc0b741678d5618c428283730a79010e00882d9117a1f0445b82390ffa1d5c42b88870ef62ed4017820b14222da41bd8283050e0a245548a4902360c6402185bd1c1e32ba08dcce11b12063a021c2e30eae221c0f18bb5005e0a7404784950086017c01889b90b2e338408d81710cf61974051411b820a045445784c718f9010e14482870a6e12540f1839708222dfc32986a70dae1b1c1ab85650e0a1c4438388e5122619f43648ba7080a0ecc1b8838311e610cc15d401185b2004411c88e280230b6400882391b6d00a66178bd9149d004616c823912e20b6411c81e30b7e0e5c20884950a6e2ed4139802900562da4137875f0fce010c5a08cc1195a1cf439b873b09ea13fc2ee86a10cfa1b2432b82a10aca035c06f8069014203bc0b7814d0c9624a4334808506e2046c008838280d312540f18d6f02e205343284043805e09bc13a878303ca1f9c3af85bf03c61254015853700520e5c141829d15522f3c0b384f109ea13fc51a810506a6159438782cd00be00c40348043036e06d40c981f8859b0a0c55487e7169e0b341d88b23147e0d845a843539ba2017c1a989b90fd6165c6f24dd1869a0b3251ac7e70ebe14dc24a81e3146a1594388867d1ba205c40188b4f059a0ec41ac8b22946b0d34166805f06a626e43f585970bae131c22d82bf16450b363f38b4f07622c8c1f5804b06720b343854651806200cc51a41678b7e078c24a802b0a6e00a413985610e0a1c4438388e50c8619f43948c150bbe0f44328816706fe028a0b3c03102ce38a45a7465185120a1c29b849503c635bc0b8814b00622d3c32584390ca219fc0c64bcf892a1fd427c8433122f1584383837d92a61ca4226837d0bbd00ae5e18917179d00a601580270052385c0b74de5898e11725e3c207043e08844a78bc685b30b643e088e3186f081471f42d985b222dc13a8bb112e325c43fb4bb196ae31e461b8123170309cc3ec42d985b222f45becdb7186209cc3ed42d996fa0e5c1bd81e3176a00bc74e8bb10ffa023c16c8b6d0ed90b6644388570eae078c5da802f041614dc24a8411115e2c440bf84330c6e04543ef84f109f6284416c8a570292053411a82830522017402f872500162e04362863906ae035c0684bb197623a144578b59189e37944a78d1c9d0b12547424bb184162ec274ec20b03c6347c13a82731d363a745b6826f1d3f0e943f54e9d83c6082c68f8db29d37384c3cb87d703ca34f463c4cf987d603325bece991b99295e67c8a5716f93a66701877a9d2f13440f5818b02ae060a0c5c4d103d6062c02e4ce387d2179a64ccb8f07d20f645798ce31931296674a84fd14b21c1a74ac1df19453a4e1a682f09d23173470f8cef1d1f0f141294e8d826a048c38a4e8b9c3e279c6d1801f05593a2631185b495370c542ea8a9a9d0f1d843bd8da30b9a007c12680f30e2d3a1608884fd0e853a0e219848f16ed38de71b811f8252047c09786d49c6f1e8c09a8e36982f09c43ca47d1817a365a1cbc7d1072e2a5220fc25d101d0e5e3e8837b00c21fcc5b885f106f61f441cb88a50caa17c43e8837b072e2294139841e935f049c4d7441f8be20dec03087d10fe60e5c452841f016a1f540e18c1718f124e611c8b5718f208d400f80f10e4d1f461bd806112721f42740c7bf1383237c3ee49398742270449c40c381860f8402c8a9f032e06d24e0cb71138139fe1138d1b1a3939f646f875c9a3b34743cf4e7b874e205a737c0ad1775391611b87c09bc31f746f0879c9c87279c5f44bb1843e08843ef801f176138fe13982751cc62fa410f8c23003e38b262cc20718b2) (ReplayFast.packedGroup 6 0x1c8c33e81e30ed61cfc05a828716fe14f4323866d01de0e8c01a800b0e2d158e2ec8e8713cd14f60f1820b0b9a0a0c1cb85370ac213c42f683e907b22a6c6eb40438022010c46083a70a0b1dec021c26f0085079e0f3805c82df1dd47398772808705bc1d3804289ff04a40bd422382c608dc71b82070445010e1398043002227043fd44f5968210cc62d43d18386362c126819303321c544668af3009233e20b7c16f050309743b0416f808609d413981078ebe1d643ae82370252345a068c3a3010b1dd454187688087004402188c1074e1dea021c26f0022010c46083a700861dea02dc05b09f613f4140405b8b122ddc2b3844d06360a02021c50500861e94139827504ba041c3d34043808613d42b183a703c616fc00888530eaa220c3fd88ad1bee1274068808500b5034613a879d050a205c1398de11bbd010e3ad804304ea09cc3af825d09fd01a613a853c808713d4299875f04ba16fc53a871b0e52305413982750e42195c4a987230cfa1a8438c891303c62af401585f1002218941cb80430bee0a841fe80d500d213e4068881080d3234c2b383cb1699010e0f18773172e0a1c0f185bf09f2234c0348beb0ace0f4435f867102a205bc0138065008514ce008877889eb004427a85330ac639d2014c2750f3609cc12e80290fb5158e008827504e609741d3853d8ff61f7440b8de10a7d14ce3bd84f50eee1d6c008849504e61de42d6871912262edc13a875f09ff08143ae87610eb2344451244f589ea13fc0088e7489ff13fc282c2730ff21f6c13a879b04ba00a6014881489ff11946da801109fe0e9c45644ff802213fc1d387be89ff13e421985370b7e078c48b44f58ef600443bb84651b6a14dc3ad81e30ef21dcc2d684f9138d0df6720878080230044444837c899f146c37244b58c3e29021bec37d072e187c5208010892713842244435847a1d7a1fbc4cf0c4623ac21a87f686fb0fdc1be44358c46323a1fbc3970022188c648437d87ee0df46db88bc86fb0fdc5d683f706fa36cc457437d9b9a0df40088d630ed90df6008823b00220df41378d750fed0df627c85bf08ca1224219826f086a36fc1be8736886b0a6c1058d1e87ef00441fb88bd04ea09cc3cd8303185e29721fbc011047a0fdc21a8be9115d10d600884350926004411e8be8886b00bc11e8537176e122439d865704b63a545f487df025239fa1fbc3f7086a124e6ba88b6886b081c11e81631c7d0fde1038c61047a058c21a8a3307ed10d611e8c4904e6346471643f787ee38fc43643f787ee1e7c139878087ef0fdc45782730fad0fde29b83f704ea1f7a1fbc49314b100461cb801105b20fda202c00516b50fde00882bb072d0b5e2f582d70bd10ece1f489fc85770dcc30f837f005e0aec4c3437f856a37bc02b43738c3e249a1b8c5cd0bd217ac6d3850906d70f646eb43598a3626ec2f7835387d22c0217ec26d0eb10b6612b8aff0c3e09b41358a0c85af14441ec8790859b13c437242bb9c0a0fb441d85ef0a4a2fba02bc7c5048217343728a2b1b4e144402b42b587da1d3202bc3d9164500461cb801100ae1bf2153c51d06be012c19c82d7004607a44fb405784de004402b84b519760e5a02bc3970022015c151cc5d0afd0a7609a8a4e80af0b841cb80110c4609d414e878304e61f1463585b513b608b402b429d872e005c008411384ea1e0a02bcaa916460d7c1f5804b085e23340c98600802f08e4744401186f6004402b87c1117a044c14e8211002e09ac3ef82a3095e10f45088bad04162924153897908be069c291850f19c2063c74785a2854f03b41638724854709ac3ef81e3110e215c3ab839706f622bc588886d04ae00bc06b8a4b005a046c15140d7822a127404781e30ce619d433b89130d0a254c04182170b1a16440ff85f5022e18cc29d836b01ae301a08dc36506b233844dc4017853a044c02b8017002103be0778bc0802f0a14017820b05060e5c1bd8b1110da12ec4bf8a1101da2aa408d835905460b7c183801705dd0a8e25d8946853b044c02b80110ffa059e11c8b430ed9044e3bd805780ae2df2014c1c30051015e02b88e304ea09cc12e802f020f38dc6118a4e80af16fc00881e300ae0cf41a18bc300561cec243849d0cae21e41398563087a1f3c278845d026e037e13787ec80af09bc02b405b96620a8429d80d701be016c71183d10bbd03463cb87d7038634f47178a4e810b078c24e869f0cae159c34d895317d61a7433b85bf166214ec02d85df07a23054299839708220e9435f86bd0ce21b0c5ed835680b712740f187310e5a1a8433e86e305422fac06b80df0142016c0b7406985460a9c2264057802201a4042825d005e09d40f18057095e10f4649823916d21e0c0e1810708fe14bc06884f11a96282a068c5bf0be2324c11c80d11661041e0e1820b0456041a02bc27300ae13e40b3405784ba00bc13985bf04ea078c23283970822084c3f3874516d21fd424e8b310a5e14cc29d8057182a177c1e883a50fce18bc360874503c61fac089892906ae035c2b38be30541044e02f80df006226e415085970d3a2ce433b896480af12740f187310e5a1a8437182a117d6035c06f805716c6044a109c23916ae31e45a18105003e38840f2878d07ee1f320f2cadf18e9059e3fa87d701572d5c09a81230de902160348011050a)) (q (ReplayFast.packedGroup 6 0xfb446685ed0bf213c44e2829b06d621ac0f286451159079608881e486d70d9416f842713b612143398445055e2bcc160803907310a6e115815d1636368a0fbc2910b9a02d41d2886b05be276c677829b0bda0fa4579844309d607da14dc5cd138a1394579852503e636bc0ce421589660e5c05581e3008617641bd88b5042a205c5db873d04b61a843ce82a107da03540544215815622d425983970086173414d829100ba0dac10a879d07da17b4322cce5080e21ea10ac5cd040a02d410a85ed07d20f6457980b115e2365c18983bd99aa0084112436b80be010c20881e3115a3a143ee836b0f3a37841f688cd18510dae24a8537006a078c06d83a505421a6434f864b0cae0b74351836a8537010c055820503c60a6c1de45f98f3a1f746f08c28896700d41428e7b09660a0c1cb80ab006a010c2f883a70b8708141bd85c3087a07645788e1f044a0de404e8ce51b91170e10285cd049a2be42ac88ad0b861e741f68d8b0bda13c437f89c515e60364195832f0fba07cc08881e510d60b7c24282f1088a0abc58d8015125d170e05a83a510d60b7c4ed80b089670a1425982a5102d12ce14183970156081401a84b3074e0a6a2e0c005000e2f32259c043050602ac01a81e3074e0ef62e68af9040a22d44568e850fba2aac5548e8d08921c541128e1f0126386a152c3a700690a6e02185cd03b21e7410a85ed07d20f641388af315521f7210ac521042709c43ee41d98b9a0fb46c587b716f22bca055c043006a00442d48239015632345a1887282df10f44a78e8a815732345b9404381562eb40558559008605d401a85f10b521fdc2d287fb02de1d2c74f416f8156156402181750ffa09d43c182730f8a070c0ec85a90fee16943fd837b02de30cc3f582df16ce1c2c4dc803905ee252417a836500f200841de41d98ab2010c05585a902ea1fdc2d287fb02de2d0c3f5416f874a00d2055c5590086169405588c112ae02ac2ac80430b4a059e460814f84ea09cc085c7dd1bc203467468a4e8157081411c80ab01a235d471f87c08157156402185a50156038e5da88168157034401a8239168602ac63c8093074a21b4368827303861f32055c03501a2038c11c879f04e61e0433080ab09f2084a071c27502cd03462ac80430b5217c46bf8275176100d601a85a50be22b543bc80e3006a05d43af85a50ef208e40858c8d01a1042e01a81750ebe16943bc80ef84723a62071cd750eb50346068881704b61d645ab8c79020a038a068c5cd13ce368c08280d11076038a068cda313ce007c1bd809c81232d843c1406793de0064329405b89660a6a01ac3970ab200d4021801106f61de402d80670eb20fb404885ad09221264068828681231d842ec87230d42024412b825901dd02463ad81a903c61912033c05b00cb096c3b0405b80221de42ac8043072e17c4032805b090e124424c816f050d016e2ac804300ca1d641cb83ed0b9a00443bc80350be2016c35a816300ce024438c87230ebe074c0ec81df12261a2c3ae89a9079a1dcc085877502b2053c10a858d042e0e8c082876903621554369414f8bea14bc0a7421581022334336414f87461b4c3b4410b8d6a1c6c4a987230d161c6448988e50a6e10cc5a0864b100617e42e085c3021608542278e1909f60a92085c58d042e042c1d1814e8ce7110c4a241a38612068a336c1c31849009e19e80268cd30774742466789f23682330c20716a916162c28c088ca3081461c4027804e194232ec2071d21196e244874286e318841b843598c420d62329c30b1cc9192e2d48cb88c8f070c5e9463d82c6278a31dc62119310ffe6f583fe8c5f081449c4367807a0d9a300c5c71a2917762568a668b170f844cb457f88821aea2b1c17514e914f62088dbc8a770f94689438186f61b3a18cc51b1af503b6289866681cb08246e240cf86623892048c75900221de42d687230d42019c3af826b0eba0e5c1f682a101aa0242033c237168e368a02dc20b0b9a1764008839708221de439f876b0eb21d6c1f681e30b5a1c64391871b0e42244c350868b0cfa254c32b82a101aa016c135875d01da39e46128773154a02045258217138616342fa80cf0a76039202dc7590ed61d9439f85d90bda13c42b085670a6e14ec0338775019e016c3b987b716f210f44998dd680cb0044032826d04e203bc143429b887a25ca143c779094e1d6a032c043006a01943ad826d04e203be73e875e80cb00443bc85ad0e42195c39186a1016a082c2e6839703c609c4150875d01aa01941ec80ef033233ba032c5ed09e2149428885671bae0d342038426806b0a143b08065006a0a1c021416f841617343ac877502de1dcc1f68159138a2afc31e428785060a14143826b041617343ac875d1b1626a45558aa90e2e375c095852500ba07b44fb4065850a1d8401a853300860e5c141820b0a7a16b4391867d0e36254c390865705360a0c10582890b9a093c20887590eb60fb46c585ed09e21bfc2b383811bae1d7418c851f0ee604440b581711632019457b453d8b9a129c24c877f0f720fb412787b716f239ba01ac26d006902162528084806b0a1402180350ec20a14141828686d715842b2831f06ad0a1e105875f046e158a01ac2850ec214cc02185cd0eb609c43ae89a90d2a00d2077c3e906d500d614185cd1556129c2d687210cae) (q (ReplayFast.packedGroup 6 0xdf435582e086fb0dd44ed869b07c6063c67088d8863300d437e88bc82ff0df40bf831888b7145422d46c381321c9a18cc37d0632005c36189568d8f0dd447c8b09076e0f04659891519d91b0e2f8820b06ea1b04257843d1bb624d42d186290baa175c60889790722117c28a8517003e309a360c37504160b8447c8b09076e175c659891519b91afe2eb85a28d7b175c60846bb8872119a1bec26f06f91aae21e893506ea168c2ea83d1084212e234dc3d10cff0dd44ed88d918a90df64ab8319002e09cc13a8e1316d20df43c189a907ce23340e18d4d00fd0df62ea85d707a20f8c591431986fa0c642a8c17500c10c6600b89570cfe00442d4844b063209d41398e130aa22da43c1843d0386352c366467f8fe208e433082730fa5154674d87f686fb005c4ab826f06f9139e0e181bb0a7d0c6601a831886fb09d422584e7063200d43f88239192609cc74d43198ff208e45e340178d360c643e0801702ff17c433f40178d360df4457801706321f043f7823b1aea3a2445b88bd02fe1f7c1c0c55114210cee0a4880286330df434d88af10da017c00b80330d562294070825704da205c3cf88af10da128c08a816304221aec14182910c6a01740e981db03c61f7c45e81c3008e0cec33b83770e4a0c6404a88cf01950cee1bd83810676066439a46bb8f3e0dec42c8aa9038623c419d86768d57128c08a805f0dfa0dd445e8c7504da19d43cf868512a60f9c637455187ce15440e18291119a017402387250d470254066469d85060a142a888168d3709bc1be455191e21542338c0950e4d0df600b837d0ffa0dd42f886710d2b248c3cf8271176519fe11d8e5e8aa3070c33d437d84ba205c13a80170be20dd41be8b690f06070c33d865b05c2373c11681c306ea19ec2a88aa91b390df61ba827504e608e43388e6316ae248c04c837c8cf70f9c33bc38d122a0aa2004c099001119c632d8ddb05c1196e1ba8d428cab245404d4017802e05d40088d508ca70d7c28e8bbe802f005c02f86531d3e1fc2329c65300be1db402f82390cb60e9413a86551c861e340e18e308cb7196c13987cc8cb709cc1ce87d482e7089c10f82090375005e00b81730cb600442d483f68cb7188c47487f082e7005c32d85a902e61fc401a87f882e708f42db8ce9112600d40b9465b80221fc40088899047a058c61b401780be196c31186710b52005c57087f68ce3017c32d8011002e1fc232dc65b0ce200d445587f90f7a044461887da8ce304143f88671113119ce0e181ba8ce3081411c8c668cb7196c2c186710ff200a445e4671806a218444c88910f6a13e43d9885e8cb700443f886539132192e139864584ea1f4c61f879280bf017c3bc45f9887e363a2e1c3d71af914ce26881eb1255136e2978b3887a316642ea85d7069730441c6430586ea0da20b0c62315c1017e02f875f02ea00443b781610eb636e43bd85f1054b08ec6468e6082c31d7c6dc877b02c2095c135826d0ec21d7473c875882c305d4008876f02c2095c3b0820b054a0fbc1ee8dd706ea35ca152c2570ec20b640ba80110ede09ac136875d0eb2070c0f28e7682c305d4008876f0eea05841f982fc82c305d4008876f054a18740b042a58ee6058c552877703c6095c32d8e6d0ec1091e25d83048403082c5548d8b1bad079604a871680bf017c11c877883b33a3411241c58a322c020beca9f0bd905862f585ef0b3228f4580411b84ba09cc3b0853f0eb9017e108805f1c061dbc3bd820506ea30643ac825b0ec2279c6d180ef9222173406bc0f70ae902861ba8d2880bf1de429980350be2017c3af82390eee2c3c56a405f81de1d7a02bc6710e05010e13a877a806b0a9401a80570fdd00d601a83a7015200d45af80a90ff60aec0214057806a0e9c01a805f02ea02a402185cd00ae05f202fc0570152010c1bd839700221fec3ce805f12620fb42e689b902c2039c02381ed01920334123809f003e2b6a02fc043072e015c008879d07da00d405487fb011e017c2e685d90f7e078c13587dd079a26fc1d2886b01420a841a583fd1372046c073842681430044021839700ae1e741f685cd006a02a43fd805f0f7e09ac3ee83cd115a078c3aa88531106035c0508a4a80bf015c02185cd015200d402f817502fb1fec3c1883b16bd017e1418057008617340548035072e00443fd879d011e082c12681d900be24c40b0c20b1b1617344dc81c307a22aa40f687151a1605f202fc8ad1106214c3aa87fb05061efc11f81e3137e127411a814902c20714547896900ba07fc100800b00be2f9a02bc035074e02a402184b3002205d40f282710fe6187c02b44b384da1fea1ccc9310ff50dae11b821f0442346c5ca421589da040422440a9806a0e9c05440ab8252293a054c0ab01521a4c3df41f784e21f620f2c3a1006902a601a80ab03ee16945c580ab03ee16942d488b50be200d402185d906f6079440b821507da02a45c388cd02be08147468225163611140c88102842b07dc2d285f1006a010c05585a9116a07945c4881683cb08142ac81e483ef00d41d384b3072e02ac01a81e3008617641bd821503ee205c2e2836b0f3a0fb405480d5119a0a840af8699122617dc2fa83fd0a5e2e9416f84da86d707dc14dc25b102d07de10a80ab072e081402180350ab217c40f2c5cd0b860a4402e81f70f3a) (ReplayFast.packedGroup 6 0x81463c838101321b6a123c247168503be0088375002e018401485f101de131c5048ac10d8e32f45ac83ef07ba0fcc2f285e3190a29f414dccf711b103be02f8061002e00a4187801106ea0b6407782bb03ee205c2e286c103c6327434c891304ae36fa0fbc375041624440fb83f3197e05dc33b84e1038614a20fbc20b0b9a07dc22480030202026c6558cee83ef082c18a84ed19dd03be014801106ea0b6400b8061061e017c60c892704722d5c1028c7901320a6c07788170b8a0e040fb800887030dd407b85a30b92172c2f189f5000d07de60c81e3193a1a644898b410f321bec53481f685371c9c3ca80f71c9a0a6a16cc283050a205c2e6820b1222085412642bb9142374c44f87f3113a18dc278825704da205c3ca816f87e605da008c0610052004415d86c88023005c014816f0bb2249c11c8b5718f218745b68b43003e02740088d831122224c61f86690fa5004601a80110b5222ca030c029002e187c1c0892705b201821c0c3e518f616642e485cb063324541c682a3857a2ff2014c0170be200a415187fd02ea004444c8319149a26641368859142208b42fd431980520a8c3fe8175002222643e080170dfa108421188bd115e22dc0f184c90fbe0e044cc42a3802e17c42388029063222641ba86948053005c01482a30af20dd41378c6b04ea2da43c181c31b5a1c2a2bcc05f0d9200440ba8b5e854700a400b85f108e1035e0e186fa8053005c01480d705461084211826f04ea2da43fc8dd50fee1fd43c1869d1981108e25d898d05be15e46b38b2c88430dd42638a0905862b0407e839108462e4417c40d7805209bc0304029802e035c12e82750052205c103863506ea108449187970efe078c11c8d1f16862ec231ac01701ae00a401a864a8843131c5b68a091582291421084b9043a36422fdc1c3155223c467e86768b730b0c17a82ef00ea00fc00a8013188915e617a82ef00ea00fc211886688e308e452643f78a6e3a52187c61d132105be0b787b4854b122427a406180c2005a06bca43047a0a8a030c7f1006a00443fc85a90fee0fdc187401781ae0a943fd87ef002e01841bd80d7054a1fec2ec85f10b9a11c42bc87dd1bc609b41a2457981ae0a9425ac26b0ff511c62e6837507ca246c2f6838d122a0cbc6738ce5080e21ec04d406181ae0a943fd8175002e225c030841b806a0d2631d88ba854b035c152886b0692017a152c01701ae18ec45d8035112e35841f28677054a035c00b863b117600d46b0889712461e741f2838d19ce0cbc2f685cd05350a961a584410af1035e00b85f101ae0a9406b801708e2035c00b805f0836287c36684b50dd50c0e68c8303108112d601a80110b5235d4459437f89ca094a0b7c0110bf605d43d240d781ae005c02f85f102de0dfc1b985b90cfe205a1bfc0d7002e05bc2f8837304721b1c64982e086e7187c1f2834b0bd505be06b801702de12d470882bb806a18d4008416f81ae005c643805f002e035c1b986cd02de205c375803504b608e43cd8c79129e30ba0b7c6eb006a00442d4823902de22ca06bc0170be20aec1bf80d70f4a05d4030865b002e0aec1bf80d70f4a05d4030826d0efe1b3c3f740d78576005c2fd87b501ae205c60c825b0efd035e1ba85cd040e035a2fdc03500221ef42d488dd0f750dfe30f83730f4a05d400886d70f690aee00b85f105760dfc2fd865b95c60b8432d45fb8df20dfc15d8559002e17ec35688168d931fc40ba86ca8d5b096c12b86c88bf717ec2e6861d129a17ac2f485090d5a00440ba839d0fe51be600b82bb0c3a249a356c3ff0fa609c4705437f802e0aec30e8559083618d400886d7002e0dfc59588168c6b05d42d48e388bf71fac43081750021106e1b980168577017c20d8017057617ec40b86350cff19fc12b87ea8cff0eac12b87f28c6b36ec3568c190c6a096c3c64635983218d412d879a8c6b30640f1803316d62dc431a45fb8df21ab4367867f075617ec3f946f98b9a081c356837501af387c5ab80d71a511ab636686ad006a1bae1d5888e85770aec00b46d786ea234215dc2d905751b36430803510d10dfe30f82d906fd0d2e2cc85c90b960d2a364c2590d911b2e03087f08d9338ec3c146c184ae1fe233fc6c90fd5106e02f8017050a205c20d85f1198e12d42dcc3750b9a082c488843d05c21b041f2867e896b173425a81750b521fc43fb80350ff218741b744b580221fc4030861f1c3a218a238c47102ea12d403044718fe208ec01a85b90ff1106e2f88cc708361fac0ba801110c211c430e86cf0d91106e66385cd050617c420d83750d9611c430e86cf08ae09b413583ab0d991b3e1ba85cd07e62a8433b85ed0d9e32ca238c5cd06ea1b2c2d8820b0cb6244423882e08d9f39342238e508837106c0ba82d900c1106e2e687f1041600d43fc861d14fe2c941bf841a8d9b17343c087951ca61b2e30f8ad28d9309b43c646ab840e23da034c25d04de01a234dc2051b310df60e18b2e80d309cc034417f8baa2362071c6930ff5005e00b80e31361059e0e18b1304162aa46c58af281c7005c46080e301db09bc3fd40e382ce005e0bf837d002e038c2f8820b0d3612bc21e86ab11320dd42d885a30c5217542eb80ed15111aae257801102ea2d643fe469b8be235fc00886c111310df60bf83191132005c5da88170416)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x230c1d088fa85af004c1a28b17068a004c16b87a104ea231413887e112f60e6430f8b1e8767237c3e1439987661b9216bc3a705ad0dfe1bc8e1e85af0d1400988c305ae0dae464883b162d0b5e0098345040e231413983990fc107b6105836a829f09c4135878280270e9c00940e384ea09743c240c795261182012c0cb00da031a009c1ed06fe0d1400988c9029e18442f484f10bd636a40718025102e2b9412c825b129a250c28882d70efe1e6c3cb879116d6078c24e83b705421064303437f8026053c1a288c90c2217ac1f0883b0bd236a40f6881704b20e84380435b97e62ca428487da83db004c1a288c903da053e009814f074215e20a7c013068a2e641ad40e38026038c0a78257102e0d1446481ed8c2210520a7c01301c618446528e9f047a16d2071c01301c609b43ce8257102e09ac3ee81c3068a2324259814f0a4a26e40f681ab060d053e0e18af3151a0c4a009c14f175a004c46083450742229447d85d31a69004e0a78bad04de0a4c0098b5e829f0dec0a788c1176a2d5c63c8817003e0dc404e414f86f609d4139825d102e053c1b8837f0f01053e12e814f102d0ece2f583b30a220f646b2457b80ba29cc2a786088a0b0de405783c88847146467144158526108a16bc6150f0236a416b4371840a174c149824d16ae31e4079837086b70e9c5c5407f840a08dc4654025804a0d1403f88c505060d6c3ff826d04d6095c3d087e1082a206a1adc34500fe009446282830a0a0d6c12d8c9f10350d6e1a2807f004a0d6c4624505868a009458f435b91920a0c3d0820504722d5c63c823501e20dc205cc25904b62232012c35b017216ac3f783450506009446480b90c22108e105850481730a0c012834511920e9c1d0899f1145009603f835b004a095c085402586b600941058998804b01fc1ad828306f628444cc88591b1609341278c5f0332064c024818f00ba292401c835d0582068c01280bd0172108c4fd45798f3a228c138861510710d6e1ad8283068a15e4464899f16bd0d6e2bc83a705060d142bd83a106b5170e3848e948af723244cf4579874e01fc46087fd0af21e7c6278b588af30a0c05a820516ae31e411c8be51a39141630485eb155e13ae6d385e909be1702264c49d022205aa259c40d10f5042e2e385d3103101fe1a285d9021601fc4d687fe88e3174c5d6407f84de042c5af826f02160a0c009c5d904ea31ac5b488450f06174c10589a913722aa40e180471b162334591870b07d60d8403f802100260ce4211c1a500f9108613488ec883707a42bd410b874e042c4ab43f7878602c21ccc1c30de20e060498e3286ff2d5c63c81350139042e1d0827304ea081c14183450216174c2ea85d706fe229c3f087a11aca23340e18193049602e41128135060d042e141827304ea0d141d3810a86e3024c5e64359812604ec112410b840e0934085835b06e20d646f0437f8ba617542eb88a70fc21e846b281c307d6191c04986f086fb13ac0f943718ca2230a1adc62f11450d6630c899c821731e408543538c2e26421a4cbc30b7e221a1a2c3a700210bae1f681c485b314243c842bb846e3a5a153c5d506fd0a6e2ea8d6c848f032c02580471c1107163108b3682cf07c44dc411b84ea315a083ce4b04e6269201ac035008603443bb80ef0a2618842f783530bd103be3bd8d41023609d4139825d0eb21d7468887608087010c3b7405f8bd607142f740438086034401a877706e20d645ef876080871dec137877b05021d7c3b980430eb21dec2df80110b4a141406882730eba041c0e1875b17ba12842d6805f0e360a4439481e9119a017433680470796031454b88ce80bf1d643ae81c3048208041f5865300be0b0418340d1802216941cb876e80bf1d843ae8759054e080200bc48907ed004607780290022005c2f8805f173a059c3ee852101a20fbc22988e7087e250c4db84c30c55059e00881a10732004401480ef00be0dec10280d107de114c4738d6111b1034600b80ef1582017e01480ef06f6176400880170be2017c3ce834501a2059c3ee88251bc618ac2f088e7057a012c1ad4167802212d4008805f0f3a00a460c80ee81a303bc008805f0f3a059c3fd82470fba03443f742478022059c25a41f79c9e19ea0b3c017002200a407781f70bb20dec02f83450f3a22b4102863b012e1a4c47b85ed1176291c4c787bf020a13c415882bd058a076438a849d08aa14a43ee80f10dc6137c38483f7116a0bac610405f8022017c2598011005203bc1bd80170be2081413887dd02ce0fbc22988e71ac2168c223857503b1059e0b38de280bf004401483490022017c25940618caa32aa02fc01100be078c0ef8e8080bf00444568061040a005c01480ef03ee0f9402f80db05421a7c32b82710fba237c2f687bf09e21444292849d15e615841bb85370cee297c45a41f787ca059e2cc89d111cd0186077801100c2084a077c011112e017c5c58011112e106c01440d187ce059c0e182911ab623341be4061840a005c0088283050a205c55485c300c22aac2cc85d7071a0af457940618cee16642ba80d08053004446080ed0022230413a801104e6042c4ab4011802e358c0088375002e00a418780610be2091c07782bb0f4a07dc2638a0915821b1c65e83ef07ba17942f18c8505362eea0fbc01703ee1fba15dc92716ae) (ReplayFast.packedGroup 6 0x34fc5bd46c184ca16c235ec2650e9e2662045c265124e1f9404582650e9e26645088e5d0d7709943a788588d5b0e943b1408b803e2d5c04588330fca09943a7408b8bb2022c4138099012a28443f245518aa220d2045c265105e022c3b1426584ca340c4178d051a0e18746328c0d0fca1544508860303861c34024818502ce0fc44c9416796421cac2ea850b02ce06ca132c7631ae21ab413288768d5b1f94417861d10b109965ab826518f11a9e2ea86bc8d2b041452741a78d4e1b12032c6990d261ab41f281a70eb209b43af8249123634cc1ba8e4d00c9069e0d386990d261ab448d875b0d32025c34a875e83ef070c3ae41a78d321a4c35683750d76069c0fb8d9f0ebd1aee34c86ad0d260f941ba8915123617c438b84451c9a34ac04d46ad8ef6350434c869304ea069c3ac469f86ea168c10486768d27004434f86930ebd1a7e34f86990be20dd416f88f9081e0f041db8677049208242d1469f9356004234ec0e5167a1aaa349c5ab0d3217c412b876104da1a4c3ac4699806a1dba34ac01104d6260c13682570eba1d643b081c305d639e41f685cd0ee62af402186b503ca1c6c06c817712a613c42888ccf19ea375a349c26b13061d742e68e668d1f0f746ec45318a621aea32fc5cd03d9194e09382090449194624c8db08c9b122c4c4460383860a3a209c123153e06da0a1c011027f226c009877c81eb023c044882707e61e1a075c2650fca194c075801f01ea04fc0a184130c9a026a209c5d90c06026c32f8d07082519360e18998828b193458540f5803e194413287e50ca603ac00f87c9028a03cc07a809b10b20fcc12f88010b9a17b412980ad11fd194e075882f0d1e38d4329468f8d1e03ac417801f106219fc3298513108626da33fc67f10411a3e075882f0986130441088310cff0ebc3b1467b87561d8a336c5eb0bd2369c1ee850d1641197e1f9891f0bde172c54f465b82ea0c5e24c85ac81d703ac13287e5003e041432d87c910b2097c13c827710021e1c2e683f3123e1c342f6812101e203cc07b80f5017613c4415824d10620c5c191882d0d1e121232dc01f0ca3047438640eb84ca1f9400f80eb0ca2196c32f83f307ba0fbc3c38b2104ee31cc3e4465f8fca2de41e685ed0f9204f428f825f04ee03cc07a8b21100223543c3425187e60e2c12887868cb703ac329c2650fca007c329465181d609943f2801f0ca2194e5c188588ca317242e58b210c970fbc1a540eb8f5209943f2801f01020414415813f0286127407980f701ea026c0e1880103fa085c342871b0c9626642e485cb11922a7c1f98b210d6a17bc02588310c3e06cc05980eb0191192e2d18901070e05f44cc464782ea16b2132c01f0e1a048c07980f704ca1f2231dc49d0dc6243c42685ac84cb025c3c3863b04ca200231dc6370cba20ca31bc27d0f0d18d613e88328c5f1754677452d86120c542964603905e18841f285ef0bd6172c47f45fd87ca0e32264c1dd099117961f2865f0d0d104e3b18829075a20c2147c0950e1909463b18387079602d437986dd105217c42ac80dd07562084147841d07fa23e416d82df105a28bc41584c7141218a42fe85e504a201d46428e6b12be049c04d428f90421cf43798829104620741a68413069e17f44c68a09105a20ac1478ba68bfb17c42ac86290bca0fbc1ee8b210bfa12ec263882d105628bc16d8b088bfb0bbc16d82df105a28bc415843f136d17ee00887c88bc717345ea457990561f2408887a886070c0c276c0971325041e08388330f9211d6133880088b7227c1d6877488af25844a9871b127d0c0e10283f111ee0dd418183df07e6116c2e085a309da115c42287250e1a0974402445b87e20f7c05a85cf1aee33f412e8b2088af081447b8023012e294a181cdcb16750b464ee812702760aaa12ac5cf1951084e07880f50469069e1ba892281db04041fb8254806f069c10980ed006e004c3da86110b8e36a42f485eb0a220f745dd423d8b8e10520d3c0ed006e1844520412981b22b142f440ed81da1f044ab80ed006e084c09488e2834b082c0e18aa90cee0fc44be412984723162076c1291ab200dc076821304760a4c4fc820b145a0dd464a8cfa830b0f7c6bc4129806e03b411d8a3301720dd42da85b7198623e42fe860313f215e422b40ed802622643da80370426354400987f1047a04a4721403784261efc07682d10ff6004c44b80370fdd02be05a80ae806f0dd42e38293135221145a28aa91556114c2ad81770892079c0d381a502b2364c188805d08de00dc0c242d18f7e237c10941e78a4a0b42076c8c10f7e1a4c076418399e2079c0c142138606084c3bf82710f45084e181821308ea116c6ba823b14660b841ba88f90bfa180c4fc8ded0af308142ba8ddc88eb084c18185b5047237b222dc30300261e4c13887d28833304422d434582b211d2109c30304261e72194cd8706510c0e00983450832171c30884150606261a20cc41900260d143e98b690f4608ec1028a028833106461e44b58b12329a259c617124110665b4834504760e645198205012e34c46ee439980260dae1398898868b1efc3ee869309690c0e2f583f306061ed2118c5c704610b5e08c8d5e817318642da4013868a004c58f8345002602e43ff826d0f420dac4d640b9874e0d1400982d71036097446288c90172)) (q (ReplayFast.packedGroup 6 0x95406b442388ca108a3bac46516e915ee2bd80d6868b0d1406b42498492035a3b6cae101ad05860b080d6892711942494765945a035a3abcce901ad016e02d80d68eab39a406b474f9c9e035a1b7c36f01ad0bb623282ec8e9711946fe474592ea035a3a1cd7301ad1cfe48680d68e7b2ea406b473b90fa035a39aca9901ad0c3618680d68e63359c06b4335866a035a2eec5dd01ad010602080d68e5f23f406b471f94ca035a389cc8901ad1c4648380d68da71b4c06b470f985a035a327c64f01ad1c165a980d68e0725e406b47019686035a37fcccb01ad1bf666480d68df7288406b46dd99a2035a36dca6d01ad1a8e4f980d68cd7302c06b46619416035a318cc2101ad188e4c680d68aaf2b7406b455393da035a2a7ca5f01ad15264ee80d68a8f27ac06b415f82be035a0aac15501ad05760ae80d685bf0b7c06b45438a92035a23bc47701ad15062a780d689b7150c06b447988f2035a222c44501ad05660ac80d689ab119426a44af895e035a25ec4bd01ad12fe25f80d6897712ec06b44b18962035a25bc4b701ad135e2328552890b121406b44838906035a23fc47f01ad120624080d688fb11f406b44ad8a8e035a246c4650aad11be23780d688f711ec06b447388e6035a224c4650891110e22180d6887b10f406b42e188ca0b8222dc4ad01ad092e23284d6839304dc21f8dc2838b12642b24035802600d202bc0570a8106162e986090c1606140e483f70495061610783f7049d035e3ba845b038a1fdc24688b7105a09b412b87991026136c0c2889f07ca05dc292851117e2176406b8246830b06143ba445b88b6224a0c2c48d116e06140e287f7105a004c136889307e61e62246c1c51be106163ba8185105a004c24644db84d61f620c2c1850db9116e009882c830b061440981c50fee095c41643b388820e2610685a2830b06143ec81c50fee09ac4164185838a035c04d80d70f32007c00c8185116e05dc4f7852517e20ddc48a40d7812a035a0c2c1c504f61fda027c309030a02b400d804e8457130c4db42138132089a0e2c82d09b6071441683030f32188c0e285f108b6227c1d982e11885071641684db040a1b6c04c86fb038a08dc4a841c5905a084c45a86db0eea1a8c3cc80990df6116c44f87bb0cd608ac0e240c786ee0e24063422b8882081412d827110261f642bf8661032a18c4081822b0499071606d8a05115209d425088b70b5a1c8c350825b04e2204c3ec85cd155607141418b0711651b6e22d889f0db6246c45b46f989e21bae15884548db720b410286db1701116e208821308b622d2335c2710cd61f62311c275116d084e1098893124e188c44f82130dbb224c1d08774842708e4102821f0442007c2d586fb042603dc1ba85b50b4617fc36e46238c32188c45c882d015222ca36ec8b9002220b236dc66b04491a8e04b84db89b6224a335c13502461bea31fc0490d4518c62eb85d517e1136e0098774886f2de41678147000910565498c02818f167406382ac838b0f940e2410f87ae320a086c08b01eb13f424e81dd0ec605d40d08749103a10dc5bb86df0dd21b8c4a989130d1619f4384871b0106097c264810f062e200441880f50b1a07fc318866b021a216441a85cd164e1052086c4fd093a19a45c980d281eb05d427e849d086e2ddc4a9871b062e20c4374867d09920524086876303ba2ccc410868b0dc61c240d08859042e020407a808f0d52209c41a86690ac2263c26d882c886f1d8c0d08749086e20c431f8858886f10dc2c884fd093a07740868175062e0ebc31d87230e361c24345867d12a6159c0418217021e11541a7808f0c5918fe219882d086207743b1810d0db61a2431f8b3309921c7c41046db8b221d8c0868217010203d40478993104d1b5e16183908d9f20a4366c3ad0ec51b262eb8b208d8f127c24d86c1811620c235ec17503fa17143894329971e0ca42e48452848f02b406582470092216a354c5c7134d019603287748d0f000c0938c008cdb173c691860889731864205899d1966173c25c42a3858a0a8a1d9c3b31235108e3eb864d0fb10ece21183b3173e1ffc1f2883504ae206c13587e102ee1494288866c8cdf1b2c3e4442387ca232421186150bd511b6370844c88470f9404c86f107660dd410488c9071a0af4496866c8767108c1f288c908220ddc463846d126e2f4430f8615118622c424c866f0ffe248c33b877d0f42036c51b88b109320ddc18a830907ca05dc2948aab076616b47278a0487670a0c39186a10542078c1d9466f871a0ac40ba85ad0e461c6c345895304ae31bc40d811502321f0c3f0817709e2113421988b914ca19da236c3e51691108e1f288c90c421a1c211850908da19b600380050a730aa4156838c88db18841f2836313990dce0a882b90d5219ba1a5c539029a11b2132c26507ca187c1a5866c84cb1b241b984af098e09921b9c6bd06e61aea35ec6bd0b3a10fc57388c68d7b0b0c4db89630a1a03ac57383948d7722143b146058a46143c590426585c21b1a045c2650115130630f86110aa1022e2da808b04721f920b3c5471a71022e3a786bb0d7a28443b181c3011620bc36084c1099a20841d288270c0a16641bb89b90e1a011c50b81668c0b18141c8830b062a033c0b346cb8a2220fa364c6110b8e19b2362c23b0f51123e0ba8433091e) (ReplayFast.packedGroup 6 0xb7c24042eb82421a5a173c161110608ae1d7876a82c31dac2f187b1045603f4411801310e2188c42e80330b5600444458603067e0cf40b086b3076221e425182e707560ac417582b8876312bc2d84161845603f43b588230c4621742f187b10cfa0eac15c85b102c212bc43f8ab310f108ae2d584b904560ec2301c76b0b5603f42da84b9057216dc25d858a8bcb0d041a1833d0b7e31022d9cd010b66187c03045e3847603f43ab43899116244c1a440fd871203f22c5c3ab10b9154627c8433193512e644186190aa10bae11684b881fb03f444382eb10ba1dac1d583a5057221c45cf85519116123e008882285d703f444188870ed60bac30f85b101fa220c30f8343067e05d424384d3098e1ec443c8433091e04540d984f10de61bb434589530dca114440482b103fa179410b808f10e10bae07e8883110e0d0c19f82b904560e844388ca514121ec443c848f09e2242c372878f04c2202215ac1bd104508ae308806081fb03f415c822b07522172115c0fd057208ac1cf887084a3184c4c5422b84a210cc43c843106860cf4161822b10fe124456387210cae15942af84f11aaa11843d881dd0f9e04e40928696845708ac2898517110e09e43e7428d8ed6208c009887081fb03f444582b510fe186c14687cf05d613d63c7826d10450bae17583b1910e0e261378822856b03f44458251086621e41a1833d02ea1244411893d0e42195c2b281df0f9e09bc12b88870216371a146c27904be09dc4438809056a1e3a07ec17504a216245e18739121e10cc43c893d198a03f443f425182ea094443c848b0366239438c85ac851721c41d3876a84a3094443f8175092206cc47287190d8503f607e87b0821f0eb43b540fd8ed603f41d682b881fb0ebc42e84c50422043c07e82c318a5043e1d3887081fb0b0c4ea8375158203f4087425184221dac1d683a7075e0ae44388b9b10b9090e43881bd80261daa0d9c33f0686119a086cd0d11290346288873a817f11f438284df0e05019e48180d911010186068806102860044461806704de09ac12b826d135a343c40b87a10b9a240c1f980d9038614446b286f1012a091a05dc1c311e219da033c0d100c200440a1826d0f4226b40088b0a80c3018406888310116019c41585590c52282435d4067906a018441985bf01a220c404585590c5205d43a484f900ce127413180bb139214dc36f86e312261c2406940bb8c461aea033c06101a220c404585590c5229043d440618bb20344418808b05721544030825f04ee205c3c383f304ca20ac08687a901760a3c4c94061857220d406888310116154440e87490f9201841f98067102e06cc1d885cb0b160ddc481882b09e20e3433b82b10712171421884450a6e122427a844d04860a3414586df0dc61c2405f41b38aa21f241f9866f120616645fc804b071e03ac4fb8a3f036306f42f1805d00ee0322033c3f30bb2180c0bb82470d9501863e4855104222d8403386cb07ba0ddc03040678aa205dc1f783dd15ce1cac03381b10366006c317806f841e1c32033c0d11062154415c883504ca20ac0bb83dd07de1cac57387630f0e0224045806700de1a2c12883ab10420dd41c88e55165901be10b81fb0c5d019e39585cd020a04544f787a900de1d9c03383910b4233ba068c2b90d9a0ae41d686ab0b561dec3be869301a2095c3b085cd04da1d641f98e710bda37ec3ae84f10f461dca355c26f0d9d107e0c8805c85730ae4414429d81320a721cbc52f01a50ae61cb841f072e1f9c15c82750f2a1c9c13787f3026a1aaa012c0250e651c9e15c81c30e4d0d5e0cc850f03690ae61cb85d9134620a20d3c31b0572069c1ab480f82ba040a3eac4cb13e11dc633a89530a050c4e0cd83128d8705d449e4671888a24043dd4397872e228c414801111f619c201bc163006d19c633889270fe50e5e1cb8828813b030c04e4397872e203c3b888250ce21fcc04b825b0f290e5e3b886710fe622941cb87d50b56081c2e688250d862aac3dd829307ba39c2412c6710fe60e5c5eb46fb8a261bea1cbc397182e19c43f983030ee10e5e0d085ab0ce21fcc45288a70b4a0e5c4478259101e173460b86ab012e0fcc6f58903009e395a409c4ad0c0d1b4e29781590da520162e48d868a7714ec18c46558caa0e3a338c67110510cee3b2833b04691fde22682b107191f6622283888197178c06546718fb2229413587d504da095c3fb8795101e144429283f3038619c23fbc26d04ae1e540b7880e8ce319c41238c348fdf21140b38b448fb3223c3ec8a948ee31dc444747d98fb21f9e44788290ee3004c3b847d98fb216ac00888288fb3229445388fb0fb200bc55882610f291f6645387d90faa37ac13b87948fb31b9435485110a75069647881a48f7f213c38047bb832a070c67747b38b9a24123d1c119064517f638683fb8e2e02e61838311062602e439283fb08ca2bca1fdc0b90e4a16ac00885fd0de102e63d180110de21c54009884104de1c2c2ec830705520c4411c830301720fec65947a380262104137870b055a2b3c49182750ded1e66052828315f117f62e3830706220c4c2fe82050b8117f6385870d04da1764386801310820aa41898cfd1965119638b82a9055a0e9c56785fd108108562d2801082cf119410a40d782ce035a349c69301ad0b4616880d684ab))) (q (q (ReplayFast.packedGroup 6 0x16ac0de80fd07a6121c26684c7097621fc43c833f09f2160448c8c0e80a705842a7405184721c02014c051110605843f6802b110e208c014888b04ea0c0c3c74051821e00ac44380a906020bfc17d805500a6014441180df1116186c43f82eb0fda0c0c0e240df904600ac44380df02f202a407e830105fe0bec02a805300a207ac3d884a106be1d420f5c2370602014402a805305f60bfc01588871cc6025c0e2c2750e8105e601580a9068203f601588830c3216ea054c1c5015205e43f682e701fa0bac42e887f036712dc1214179836621e41158487067a128424f848b10fe1ec442e836302f2136c0f5417986c605e40f5c1eb0af905e60bc83630152150c23c834905f20a8c1e083b7077e252c2d18677043214ca1a4c03d00b905e61b1836705ee05e42a1805c82f315f40bc848284870d8c20382df0dfe0a8c177422b8152090c2058349111506ce05481b310fe0cf4301824304562174161858b05d61fb4015888706ea2b04205839107c6222c04c86ab0bca1a5c21f84f1024e1182301c0a90056102c2ddc8230052222a0d9c0a90b76217411581b28b770b0c26189d50b161aac1f1893b14e1162e1db83bf07190d2601581ad0691090e2d2840b111502a62dd885d05ce1fb412180a903660d0c2c5888b0c061e24355460386ee0f5c214838f00f2025c07445bb8152090c1a183630586130c21289d507ae1aaa2c5c02b0b4a0d2439c890f0d6a121c1af87b1026217e43b586ab075e0ddc1eb88c710b90d7e24b84ab05a221720d9c921110502a61af81b3110603f405441b386be06cc1c4c2e111f106ce015835f0b4e21e4245843303661bbc39c834911161bb44a982430686221c1b1842505720f5c35585450c1a256c548857d0f9e134428187b086bf090c1a1835f06c610941eb86ff0d550d7e12183430eda220c1af85a511161e242568b8d0d550d7e42e887904861db4441849f00560d0c27a83d706be1aac38c8789071113d61ba8c4a86bf090c1a183d70d561e2435a888a86870d7c1f1842485a312c4168433d867a21e424c849b0912220c311885c867b0bac3f6833d0922125444185bb0f610cf624382eb0fda0b4442e84a9094a1ec4389888285a30b44161854905ea0bbc098813b1ad50bae18082ff05f60154029805102c20b9c07e888310ba162c19e8487094e12643d88751087a0baa19ec343067a180c27a458b85ce217407e802b110e0c0417f82fb00aa014c02884f109f21d442a8c4b1087a26da27ac1610c8e220a121c87f038a162c3f6837506020bfc17d805500a6014447c824309ea0b842d3833f0ea22b0416183e307ae0e443558099087e1a5c104812711b2138c230433f8056221c1a1833f067a154227ac1c505be13d21a0c88706820d0c2df85a50be606b60d687388b170dd417380fd10ba12d616f839a8487124425282df10b901e621480790849071644181bd82c202a62a785b4805706f407e87ed038a00ac441861f124d00ae41181c5005621fc5e2824307ca02a4359888b08161e22121c1c51046090c205888b0d660714121840700562f1443f83750ed60a341d7885c851b14ec25c85090bcd090e0e2802b178a06f407e87ed0852109403c828d183203a2054c1c507d21b0a015c1bd104607142ac802b1116171c30a840b0c16181c0e7877512d60f94121402b837a124441185a7038a03f43f680a910e20dd41f286770056078c54087b080570d0c19f833d096a00aa2abc58b0ed5153e11c87ec891f23242f441c58d2606f407e87ed038a222c11c8c76838b16ac24741bd8aae222c2e381c510ba0b9c3f68205104606f44388375120a153c21e85751a5208922abc48f038a13d6115885c856b0dd41f28676838b208c0e287ed037a13d20e2c8230d960d0c19e82b5090e12dc25f84b110fe1ec443c81c50e12243c35a888b04860b7c47c876b075a102a15ac8230aae0ad443885f105be0dd447c876b0d9e026439880b88d9f32ac1c7840f07c9155e41182430aae222a34fc2490d3d155e2e382df06ea1cc410288f90aae19dc2ba83b705460e42365c8231106004425d898511151b0e1ec86aa8d77102c30346a387ca17aa027c3df009d106618484188c570684729434b892a0d2a314c3e515e9104620886288c4f104431343f988220fe2216c4110c55103e208840e857310b415c4427884e0ae2215c42b057110a621482b8884b109415c442f885e0ae2203c40705710f6e1ed82b887b30f6415c43d787ae0ae21b0c36105710d961b282b886c70d8c15c440988120ae2205c40b05710d7e1af82b887c70f8c15c43eb87d60ae21f4c3e90571186e30d82b887cf0f9c15c40e781ce0ae21f6c3ed05710f961f282b88c43188415c46158c2a0ae230fc61f0571186630c82b88bc7136c4e744f590e20b9c42e80fd09ea21e421e84b10d761a8a27ac82302c2220c2f187b106860cf40ba84a10b5a1c8432b82571012071443f806107fe13d2030c6130c4201820e2c1e303891aee28689b68d47178c173885d01fa084421e86a30a920b0c4db86ab028e14842e58377003e1f6409e46a38a3e1a8a175c54913b20baa359c03510e11aae00380050d2d178e2f182b902c21a4e08788828c071c742af45e381fa0b9c42e84bf02c2220c3b583a710e20f9416f8375122a1cc434b44b98b3217242e5853a8763) (ReplayFast.packedGroup 6 0x65c3e984fd104e04340b987b50c761c242b0852f1a72226c02183ad00c505ce0f0880d046e1eb44f341718f5a05ca006c499001a16b2031c4990d6a003631d87230e361c2433e895309fa04440ee817108aa159c031800d05ca069a0f0c19703c10dfe18a83f885a7102c1cd4197832e0b4c44d8011104d0b4e41382d3101a133448e825d1131065e0cb837f1131065e26685e90bde17242e58109032e0fa2266c37f1132149428881090b9617ac1ec853d112e08e45348841112e04d45ab43f585be13621dcc25d10190e0618483150a4d0dfe1698c1d10190d9e16f83b885a7209c1bf889b00220d9c44c82d30b9617ac29e83d886ff174c535837f0482068444c82d3076e28aa1bfc82706cf09d419bc3c70f250b4e44c85cd05a50c5e27c86670e5a177c2c08589062e1b8442f42d3913217a46d385110211091613587f08183226406085ea82c3101c21240c19132172c06085ee818b007c5fd40c18a3238f200dc0ad1b16175c00d873280b322544de85e90bd6369c28483668037006c06087d304e609ac44c87f100b203140b082d30191016629e80e6803703043e98259101a09cc44c85cd04d61fc4103825300b20c2c18a819b054e06ec2f68225048a006c582814080b303043e98259101a09cc44c85cd04d61fc41038253038e067402c810102ee0cdc1bf810882c31ae406483f502110306060820b05260a4414d805d02c20f1c3f841618b56354402385cd0252036403081c5085a039c35c40c1901a353c12e87f111320e0404981bb162a048c0618209046e05844ad80c1035e104c0c8810119be0a621c0c977108208141c044798c260ffa210c61507810c4e1898108883f102c30543d38b56209c008889b1aa218442d588270022226c6a8826b04da298c1e8c7d302521e4a1e3c1c3040e0e0442043c582a62ae21e0c6290bd500962eb80ad00490efe1ec83e903890d9e1ec8108827b125c2d58163108e10f42558861094e2254243882706ce22642898df30e060b1c09e87f1135e36aa09ec3bf087a37cc0b18211027a03c42a343bf8e8a1fc40308e1d1a890d9e2d58163108e125c413826f04e61fc438787d286bf10f426d85f913aa141c2ea84ef069303cc6d5434188821a1a19ec12705550bee015877c85a30f0c207402b875a0e9c17d82d11136153454586b5198a225424382df06c61bfc01582bf02120de4203839a85a30bec1d783ad02c633141688a8b0d6a121c180886906ea0cf41a0869f071e0f4404b8421100d0d061d786b5090e10f41d683d712120cfe2fc8cf2867b2a2c3f5833d07ce09ec476433d86ea21a435a8487071e2454659833d182217e437e80f10ced0cf63f5840701362b345fb430185be16e217fc37707ae231a168cacb05fe0b442b187fe85f70e9c0b18301198a0bea180c5ab1136211c35a42fb85f629d41d682ff0d6a2af40d98c2a85ff2b2c45f81b386ea0b7c0d9839a85f70e9c1d681750b4a1ffc565889b06ea0b7c1cd840705f619dc34f82491966057415184e909090bee1f387a1028b09d441a40cb91860bec3ff83a7113622fc1f98097028a24bc17f85990b92172c1c98d650662032a17fcccd1206146c28487e11aca013c12c881a85f70e9c44d88bf00c223241d68acb06c60f942f3842506ea1424203853a85f308142d142eb87fa0b9e1ba84b4848b1fc4084820705a60d64122822485a71f440dd428b8c3e16c203bc07704ca209a03bc7e5051601dc29082770f910a2e3f2837b098201dc286801f0f0e1f2c2f541eb803e17a203bc01f04ca13042f4401f80ee007c46485cd05a60a2c093812503d50b4e4648077003e173409c813b03d707ac40087c904be1f92145c5c90b960c1c0e240298052235a140c0290b09090e01488f2840700a431c410f82b21cfa03bc10f00ee147c1014077803e232403b8011021e090c26085cb0b92165c230845d0bde131c19682d2848701dc464822b802220c2087c8c900ee004408788c900ee00443f242038b9617242e68597000e001457d82a904be11842908b0c80ef01dc2e585c90b9a165c1018b210fca200428f8a2308c20cb412f87c9036317345b081b7036206d2101c01f00ee23242e681eb806a2cfa03bc07703d6165c28f8461065a250203bc8c91436080c03b801f006a08dc3d4420383d6147c2cb8461057e007c43083af0edd01de464801f03d6147c2cb8461057e01dc01a869080ef07ac2cb851f08c20cb400f845d00420aa42e685ef02c6288c2e5859b101a209c12c87d3036e15cc03b820283d7172c2e481c4803f172c2e48597182207ac32585c90b96304400f80070bf9007e2e585c90b32007c002821987de0e4a0fcc007000a0fea0f5c4610a3e071600380050bf906fe05a809a837b2c0434789f4832f0eb43b740a980aa02a4049870d02461d8c1d3810e82f30e9c41841618bb206a2087cb57106103f61df867881bf0f141e385a280ef11040e180df01fa001c5118a3f00ee032207ec6b7032e06fc0da804703f1037e1e380b281530154049837b00261a6438b877d024602a43bd85c7018617ac30a86990efa1dec354853d0ef102a600980930e2e070c140407780ee107a02ac75d00261f22029c363096e00ae16f82ee805300ac4418029051500ae02985ab005603f42da402b8aae00ac02985b6805700a4438802b110e)) (q (ReplayFast.packedGroup 6 0x443ff83530ff210d46ea8a090fea134c3fe857709f21d7c00987f10f4a1254304852f0ac21c1c4a982750a061e0c02781a518c915de3f285ab00221ffc1498c6489a716d411684d30b561f94008875f00261fc42da87ff06ea08a433644d38b561f9400888c90ebe004c3f887eb0ffe0d4c26984d7039e182c20682a316460fbc65944d38b561f9400885b50ffe08b42bb44358b56134c01b84350b6d17ee009875e8b7729cc11a456391be013a21bc3a90f190dce1308cd68693082c3d9853c80f712b403d428f803e0fb41e6405580aa208441383f3009e0dcc1478deb123e0b942f785c90b9612942948afb012e097c592428f904e0fcc21b87e500c22b04413837317f2240c29484e1132a0d2414744a58b3217242e582a307250d261068904824304841a444379832209a1b9ccbf104d0b5e1a7837280ab01544134119803e240c1f987b7012e158c08c845911ee08243d5414787560ea43bc412f89fa2bb4599411987e610dc5bc814715460e4a02ac67b07e60b8c0278693120617ec48f88350c3e1884418882f0b4a129402a830b16f220ac03185ad0f521c8c38d868b12a604643f2809705ae0b540978c7111ed0b5e04b8393103e34bc47b411989e2046416b844f08aa164415882170102207c2dd40558d26240c1f980550d26247c31086970fca240c027852916420ddc33c844104be39344004697923e188448183f3012e1a5c2948b2106ee31b44974697865e0e52349c3f30b9a200434987e5012e2b62349c25f009d1a1e16280990721183600980428bf70fb430644b78c2a2eaa211c441041e168a07fc0ff0449107e35185ef0b321724728838c87ff007c2a942b584c6034a10cc5c7083d03de03083fe80ab0cbc659404f80aa1f4c3ae80f70f9217ec0278211075a0dd415a8219080e2b3432a42b58bf60eb410883e71bd9086610c80550fa60dd407b87c9009e09bc3ef8e550d0d086602a87d30bf61d741ba83af0f9a0eb458682a307c60e3207bc04f0422261c3e4404f8eba17ec02783af0f99013e3e280550fa6013c21184b7043a03dc2cc85c90b960a8c10c8b0c81ef1f1402a87d3096e0ad407b820512090ad602a87d3009e0ad43ae464787ca2e8a25bc7c90f8a01543e9804f0846191c10284b7016a0dd433b83dd04b61f1c058822d15f10ad62fd83ad0569191e3e280550fa6013c3ae82050bf60eb41f284b9158232cc1ba82bd0b46111c2f585ed0c4214a21fcc15d088a0fe225bc8f70f01108e102821f0eba1f4c10285fb075a0f9425c8375167619da1fcc4b70761055625f8154869311041fc404f8f921f7c02782750f01013e02a87d30f8a0814181809711ee0414083804f05060d242fd87e10b4a025c1ba864707222914158842286930f9c1a44687922a1b5233cc3f30ced191e1c783df04ab0b7c20788f88143110c6e0404f9792013c04b80a0809f013c04b8105148a17ec2d389250845013e04b804f04aa1f8416f88f90c8e103c1f346478bf6169404b804f020a1d543eb838f072a0ac46d582a31c6e03cc32385ad0bf6169438c871b1226254c22a845109e216245438aac86932b641ca83490499095604b804f040e0dd465f8255161917ee33c875d0d0e17ec3ef87dd0d2608e41028a030f0209d43e446938bf621643e245fb8d261f143e485d90bf6004402a87d304da2c2c3c046938bb217ec49387dc8d0f0e843e946798cf21f743e480110fc218642da823916d119e63ee87c9002201543e987e10c3219ae46486a282cb05942b0466787ba172c1bb83688c970f744eb45fb8fba17ec68746478942125c3aa87d685f72a2c17d88c48c73101c1e4461d888613ba06fc0df0791183630a85ea8c07041437545e584da09ac137878d0f9a21b41f98061166d16ee22189048afb09ac1adc57d112a09bc45e85bb07ca1f6c13682570f3620542e6817713720d6c07380471b2916ee13788bd0afa22542d5826d04d6095c3cd88151bd61734481820b06b6161421645b985c20b4e1ba82d28997132c622458b80260dec464801f008516161498d8a8b0301e4539860a8afb004c3bb41f786c610ba0f2c7610eb207dc0f24563813210da2abc1330fa9153e28985ec8a671e1c4e98010860f0264183421394d2084a293c061099d13a61e080611c39084e37b81350425133647d83ab0ef9123e4648d69099904de09b801f0a422a142f68cb103920e2c4bb86f081971564247861d0195136e0a18834891f136c284848e8197032c3be44db96920f846fc44d980c210b2266ccb10bd505560aa844507610fe62658962878338742ad842d07c90dfe2f6830b06fd0c161f2830486db0f942f341eb84ea09cc12e87930fa6139c40641a78cae236c22a81a70acd065e0868b3e82e70ff41a68424821b065c060817303d60db444c810d0fa50dc6073805c86db02d400f83c083d71e4c0cb87d303d609f444c41eb82e60db41f481ea86db0304172c01f0bd507ae060801f03d6143408483d90bd507ae0f580c083c3007c4aa41738a7a05ca0c2c7230e4219f432b816b0ac20414278866a82e7225c060836d16ad043613988268183249c44b853d104e04342ac81970fa609cc44c80c1077e172402c410d904e04340cb87d302e6096440641738022226c44b819702e60dc43c94173816a0a4c0c2410d83c2203444a88910932) (q (ReplayFast.packedGroup 6 0x13c427c877b0b8e25dc2f68905013900fe04285a702ea1d7c2d2877d021e1d6c38b876305be057425184850a5e1cc425887730312013c1028123020606543b081e30b06254c0468287007e01ac039825d0ef6337c209408d8ee60ac4046844d0ef613c42e385ed120a1922143c5a50efa169c16f815d090a150418681750ebe0814178805d06ba0d120c4c63b0b8500562d381750ebe16943be810f0eb61d8c0f185470ee60b7c0428717031236ac09a8015009e13f431d87091d26159a0c4c1750ebe16943be85a705be0a1c24285970b3a0624307840b0d0e14f20c4c17503121d7a143c2870b4e16943be82df061a11bc2a0829e868b337c6eb429f82ea1d7c102805d0072337c6eb835d05820bc2143c5a70b4a1df416f830d0902120c2ce85410e2e0174143840d144e375a143c5a709690626102822d043d043e16f8205046e05640aa84bf0b7606246788c7f0e2d02162d385ab021e1ddc24c8085050d043e2d2877d0b4e12b414f82df0ed2127c2558773021e1d6a14fc5a50efa169c36d83450ee612843ad42158c02184c6c3829e837b1764139825d04ea260c02787610eb21a743af41ad887a0be2055c37705f101963108bfa80bf1a640d687770156017c3af806100ca0f9412b874d0ec1019605581ad0eee017c3af806100221a641d48769037a019434785e70a3609ac02741bd8b9206f2032c05f0ebe02ac0d6877700c2361a02fc0ab0d32017c158837519660e441f7868f1a662c04032405f80221a64055805f0d1e0f941d4876906ea1a1c1f78b0108ca01961e6869880bf02ac03280110d32085402f83a919661da416182bd0ee62c04219848b0b5a1c6c4a9880a80bf02ac0d687770c42017a1e6c375041224b21a4ca69009d075659b804e8393072402740ab80ca1dec05580ef03aa0ac4139804f0d3209d43ac8db9012e03941c8892f026a0ab20eac0110ee6085434c864d020a2a943af827503aa1d62055c77b0d3209bc055875e835b019434c80110a6e12440d6877b06921dcc27c826f0ebe02ac00885f10eb6078c4e382fa869303bc0d6c01100ca12441a48761050a06b45b743c3879a013a1a4c559002216ac34c85f10b9a0d24032801107861dcc21985cd09221a6421c81df009e14ec4a9871b0d6910e62e6834f09e2124450043c38ab200442d586990be20f0402781df0872157c032820b07ca1734248834f16f213c428f8cad038a0a0c6ab824f05c20f0c47c455f8022019424885370ab216ac34c85f10b7a16fc2e2877b0ec21ad439086570abe1dcc21c83c1009e077c2b084f1069d157e008806509221ad439086570e36254c2df877b0b8a1d842c485bd0a6e15642d586990be23a54027853b069310b41a486e50bd61384347453b87ca0d3c04384f10a22071422685178562192a055c27304ba09d402781e501561d8221cc0ef002216ac2f8842d0d320b940f0868e8807145c027435584ea1d8a1a8c21f01d608821a7c3e50bd90d2e2fd87e48487125429b835106aa0d3c201824308722cd44f2834a87eb12141fa847e867b1834423430f887a151c24086fd10da1bec36e8023061e018419e87ea861f1b740628e49061d14266d188168a0722fc008808a824b04940274501800e001415544d580261dca269c8ef009d128e22282ae825f044425181dd06a204ba21dc01f128504b6096804e886b14042b0439b8fea127c3f5428d85c61fec1d683a7075e1fc43f5843b07ca2b043fa843509a61ffc14686210ff21ad438c88e51aa60e6a146c2e30ff60eb41d387f1075e1fac21d84d5073505861b181610519135625c83e50bce13c426987ff15821fd421a8cb305620dd416d899b05d210cc212844d080e1b7c14688e5145e1fe21cdc3e51966264c25c83750736101c32a856f0a7624b433c44d387ca32cc205861511f211c6174842488771f9408dc11b175910d617187fb091606cc24c87f882370b8c3fd87fd074e1fc41d6843507ce046a21ac2e30ff60ebc3f583a70fe209cc13a836f809e1e0c0e18d4d072a0b1405c43618876052c66c430f803e0dba182cd81009d0b8e2d580330a0501060ac8040817f10f405f403380661d7a089c4f914ed00ce2db843505c61f9400987f10b6200cc25782e107560b4a019c435075610d43f287f5060a17642388033086a0b8c2d587e5006e004c2d884d50fea0c142bb87350fe2157c3048b230a8215ec1f18361085e0dc408940338b561d7c26984b3061e1fd421a875f0f4a00cc30b85ab0eda1f94284804f0ada1f9400987f10bb2307c40b811b052606922b6c5d908e10c3e3af8617061d157e20483d70b0114263b8856c861f1ff42e3855f089619b434987f1061e0db433385091be91a4e00987e48abf38ac3fa44d3806e1f92182c4d308961ff417185ab0fca0044464875f00260c143f841738b7e1cb438487390bbe157c2f983cb02e516de2d585b7086a0eac3af466d875610d22dbc6190a071f9400887fe89a71ff42d586110fca004426644358b561f9400887ff086a30cc4c287fd0ebe15dc3fe80110ffe097440b85d300261fc428187fc8237046c3c144358b561f9400887ff086a18443fe84d30ba60a4c3af80130fe2140e13a8783034a2da2269c5ab0fca00443ff84350c2231a43fe44358b561f9400887ff09a61ff421a85d318d110d63f585ab0fca) (ReplayFast.packedGroup 6 0x8f404843298b5608ce3d080110f0d08a634289530e52085c6678a1d0bbd07560ca86f6818323b43ce400580e6104c2f48303000a03042c5802f02f1001620985e90b92172c0ea802f07de0ca4003800508c9085609282328357025404b87ff10961bc20d2c0990d26167c2bf40cb826a0fea019c02f11860eb40658033118a18843354033906a1a5c01987ff01960f9c27640cb913600bc58f403394aa231406587a100c2232413b84130bd100be01785ab0ab2022c00881a50f4200cc13682e2806708e401941a5806608e401785ab0ab2022c00880cb135a0b8a076c1ab07f500ce2ac808b006609cc054826f05c500ce01785ab00221d1c43784cd0b6900be2ac808b005e03b4365826f04e602a401940ed8b5603b440b8559011600bc5da40ed805e156404586170ba60a4c06b820b154e182c25989270b1206940768bf4834b0a4c2e981a4805f0d4c2ac808b0c2e0da4017821504520f4210ac5c708f2004c10a43d18ab2022c30b8369005e133c1e88239029d0f462ac808b0c2e0da401784cf07a2053a2e0c01300e50f464f38a291b450da62e385590116185c039836900260a1c12f826d07a10da61a98617045338d42e385b506ea199c1b48229045a0fbc55385c08d971dec00988988d871da4009886081db03b4224464588122eea288c0090f79143e28781ab0a2209320f0c5eb1b4e07841ec8b2086ab0b141f2838c844f304c1e684608153318c05482270c8a043400982fc815317641138645021a004c63c80a906a9191611c82270b5619140a18c628c8b18446318e99044e004c322889889ab135444843558ef60d543ac46bb898e27c235bc47b15cd1ace27c8c8a8bfb207c34d8392844f08e41a485fd013204d4113417d86ee0e1c0be46ab813204d466d46a98b320a7434782ac8d3712d434d8224843704d410d87aa8aeb19dc2d08599055a15d44b3469d88f6382a34dc135055907060e381c1035d135626a882a8d330f8c590469784ea1e822b6c26901521e1a29dc25d1a490cce2b6845c809f0cbc199838c807f00fc027441f8a76013a0d0c1a1083d01560d08054851f0a3c02744e789ce013a1e3c3c7009d106e20d804e8ce719cc0274087810e013a109c213009d1a4e6c2804e87830f04027448f891e013a274c4e9009d149e293804e899f133c0274137826e013a0d8c1b1009d0d5e1ab804e81a30344027429d853a013a338c671009d1a3e3dd804e80cf019c02741a5834a013a33cca79009d031e063804e8cdb1c7c02746558e5e013a326c70f009d17762ee804e8c7f18fc02746499462013a296c1a10a59091e123804e8c0b1814027417d82fa013a1a2c345009d041e0d081068af306842bc44ff89fe013a315cd8d009d079e0f3804e8307060c02741298252013a14dc29b009d17ee34d804e835706ac027437d83420df22adc55b009d170e70e804e83b3076402745bb9d1a013a02dc05b009d030e061804e81b3036402745b78c56013a2d8c1a1130d16260d08b688b07381c0274581834221620e1c1c3009d14fe29f804e8aff2894027457b92da013a2bbca61009d15b6549804e81cb0394027455f9aba013a2a0cdff009d14ae555804e8347068c027452992b2013a292c57f009d07ce0d081f28a4731cc027452183422fb228ec72b009d146e53d804e8a231e2c027450f91ea013a285c1a115c907a60f4804e8a0b2aa402745039352013a25ac977009d011e023804e8323064402741f183e2013a0ccc199009d12160d0852a88f7144402744778a1e013a239c1a10a510126024804e832b06540274141834205020cec1a10339067e0d0819e836b06d4027404b8096013a237c523009d10ee292804e836f06dc02744398a16013a20ac51d009d104e28d804e879b1484027412b8256013a08ec11d009d048e091804e826b04d402741398272013a0f7c1ef009d0c361868776804b0f84012430d874e225201bc981009d00264178037117615f43fc87770026225411b8d1b00120c321a2c4470d6d0cde3fc857d105d0c366938226806f20bc2d58503006e1dda181c43b009d064e0c9804e835f06bc02742fd80e61dea179c337009d02ee05d804e858318544de853711350a7e146875e81770f9c05d4287821a1fc2119c415009d05861f2837502c101ce3b1809d0ef208cc308807284672aec5a5420183ba328a087c4fd15dd02763b1805f0efa171c087875f04021d84149826b009e027417e420197c2043e087825b021e017c3be85c70ec20a4c138804f15522aac01c853d053a1a3c29c410f80be1df401c8759060614f204ec0d9040102362e381ec8073023403588c90efa17a42f5803909be1aea046c61500e71df4035c05f0ec501162038504807f257418884d700ba0114700403987b20fa46eb40158b4a1df42d382df007e000c00a815f00e6165c221847b08e634b4206805d000a00e4160806a80e7169c04682e70b4a1df401f8003002a01cc29e815f05be08cc02e860f00720d9423b82f6811b01cc0ba875f0b4a1df4102840b120a14f2042c13b096227c2039c5a7007e000c00a815f0b4a1df416f85cf0ba20014160805d00720d74178406b86ba0bca01fc5a702ea1d7c2d2877d021e1d6c16f8205010a1c5c251873102ba12143b184b10a5e078c3b98189009e01ac2b0803f0e0d01ae38b81230946))))) (q (q (q (ReplayFast.packedGroup 6 0xdc401181c080ff11ec0fc4067803e0f0a02ac26b04ee0154002402587ce001200ac0150ffe01fc063877d04d6004c44d80150ffe00144d680150ffe095c0d5881b041600942e68066821f0c0c26c828e81c7056c0c88ab8818f01fc00280c71186038c462810f13fe226a087cb0b147224da071c0151bd1031e03f8005002a1ffc4d685ab164e2c2c26d407f802a1ffc1368834802b01fc4628145000a01fc46280150efa20d4009889b04e617ea048c28f000901fe3be8015106a004c44d8137023200ce1388004802b1df40488ac9106a22c409f807f0f8602443be8033117e005406388c504ea0974002881b01ca0a741fd40c781221df4019807f0f8612842d5848f085a0f9425c85ed010e13c423d8d6506ee192c33b82b10fb23314060c43308d9024646188350286024404dc005012e31e2048c835118609c405440158222128427e81dd002a18ec191889b0e12158402b85ad05f605d446487ff040a1a7c1ba8743196100560ee84fd0222128431d83230e12158402b85ad074e0054565405789fa0444391871b0cfa254c26481b909ee2fac02b815080b70f8c65940058f0e08f402d87970122026c38d82730f3e031c3148953000a142c0a785cd02ee13c40f68e830efd026e11980c0812308f43c9809101361e1414e8205042608b40ea89de8137026c29d879e81c30ddc354409b818e08cc3ce878711da1c644898005047a1e4c2ec856901c2104c3cd809b176e1e12070c5d9018e08f43c985690c5208cc3ce878711da1c64489800502ee17bc3c28621176e1e6a068c59902f9031e11989cb0f3902463c3878304de1e0c119879d0f0e23b43cf80c701222b4404dc23d05a21734210809a81231e0c11e87930f3e016c0028233012216dc16887ef09b1031e0b58786813708f43c9871b12a608cc3ce805b0f2e0014219848b085a107a02dc05b01360f34070805b01360f343cf823d0f2611bc23b879106ee03443c3835304ba1e142eb84228137016c11e879304661e7404d80c701c61e0c60984610eb20b0c1d7878c81c7016c3c3823d0f2608cc12b878509d22842063c0d10f0e08f43c9843f08820d4c3c18257018e1e140bb8a108137034402d8787047a1e4c04d859d087e11041a987830dee2454063c26f19f9026e11e87930d26026c6098353040a031c2928ba081a3016c0688783182624ba068c05b047a1e4c3c3823314222bac0b5855b078225bc42240658a0a082c2e985030a56093c01f80b080b708cc3ce89cb0f0e05043c38005047a08cc3ce801f0c5201943cd849103be016c3d0853711da1c8432b8bca80b7001400f823d0f26016c25b850d0f220bfc2dc405b8c2a0db2002c787000a053c0718797000a1e0c119879d0f0e23b4391868b00b6095c3c2871b12a608f43c9810f0f3e087c2db82d10f36126416b821701020b643148e0b01a210b216cc1770df20e4a16bc1fb0b221d0c2278cfd1cd9043e0028a0f0f05038e002878301c61e1a02dc05b04661e743c380050f0608f43c982570f0a09bc3cf810f043e1e5c24c879a80b7016c002820b01210b4611e86e50d3a1d320b5ca110a4e2baa02dc16b0efe08cc3ce8787000a1e0c476871b12a608f43c9805b0f2e284457585b701422444192843102ee13c43fb405b800a1e0c02d8a1082d71e1c002878302c61fa4071c2570f0a038c087c0050f0608f43c9823309d2156c0688e0a81c70014070ca110f05001600280e10412111411e87930f0e142c13987b30f3d00160708209088a043c119879d11da1c64489823d0f261e1c091875902ba0d1408181950f0a038c3cf8cfd0826001430085ed0c421e842de83ab050a0edc3c640e1821e05ac070823d0f26087c002862104661e74476871912261e1c3c286130f420a142e283b7086d087e20985d90caa33f40bb416b8f3e03843c380e3047a1e4c14e86f681c31e1c087821f01c20506139879e81c308dc3bf81db047a1e4c1a982330f3a23b439186a10a16081c112810502820a0c0704141847a1e4c1a9850b040e0894082814081c30a843ac823d0f260d4c119879d11da1c8c33e8a3b01c2191c3c64141846e1dfc2858af904661e7416c81db047a1e4c1a988ed0e4619f43ac8a3b0f1a191c16882e6821f087c11e87930f0e1e6c1b482590f0a09cc3cf85cd06fe081c1a98225046e1dfc0878141055a154a087c1df04661e7425388ed0e4619f4082816b0e42195c38d8953047a002c09d87971d2a13f4426810f001a2ba40dc8beb05ae11521bfc78706d209cc3cf878706d20824222823d0f260dd4488850a86d3087c1b482370efd088e111866d06a50da63c3879b043e08f43c98369053a0dfc14e8207043a0d4c2518195101d0dfe25a86f686d31e143c3853b06d208cc3ce88ed0f0a1c64489837f0b8a0edc299878c876f08cc3ce85a50bee0ff411e82e70f250dfe3c381e304661e7447687230d421e1429d823d0f2615a464e875886d308cc3ce823d0f260a144e58568843f08f43c982130f0e087c2854353813202e4699421f847a1e4c1038da3043e1d6404c80b9094603cc139865d0f3d0b662e68613102618042f48da7076e0b62194c60f0c161dd426b837f0c2908f63ac8233074e1e72119c23d0b6a0ca43cf85ab0c2208ca194c32905c602a4139878686531764508423d865208e41718a110c22) (ReplayFast.packedGroup 6 0x3b600c80150c2a0862019c899003200540d583ad0c2900ae1dc826f05a61fc2013c2930029006600c826f004e09cc00c40278032176400885ab0be20a1c31285590c4e0b441dc401b84de07ac3f84019803200cc122401980321ed410a801b04da001200dc89900321ed4015801b0cf2192200dc1a9101a22641e387f101da006c0e180190f6a071423d8026803706a4406801b002103b60d4820b1019016621d8d48808708dc0b84033913206a440680190cbe1ed2015c11d02560fea013c26d0cf203b40024019913206a440685cd002216942f8802b003222442d687210cae00cc08681290336016403180270ace1594278852f058217b41df81990c39009e44c81a9101a004400c8891006617340cd805900c6009c09a812307f5009e44c81a9101a00442f8802b0032224402185a50b5a1c8c332871b12a61c8432b8033025217340cd805900c603dc10386430d4208940408673000a036c4708cb70512009c05140f7840e00442d284fb0ace0c7419080f7020a08940408673000a036c4708799016d066e0088019075a010a094c0331132043400880190086078c34640f786360c7c22a40338fe200442d580190be200ac2d285ad0e4609b40028891022a19f43908043113206a440685cd01ee15f40f1826b075e292c5ff8129006213643148e6d034d00662f88011113216ac00c87f104da0014135810e8033226400881a9101a16ac2f8810d040e0064216819b02ee2de428f810900660d641fd844106f20392019c8990352203408680110b5617c400c842d0066077a0cdc207077e0f641f6862f0336210409d83bc83bf081c2ad84e7077e0f640ef4019835220341038899021a1734289854f06820fec09d8359125e001400c802108c615cc13881b68353017c00882590482353c3f881a90ac61ed210ac5630fe106a60b18899101a0a142d285f10b5606ac12d8259000a0b5c2ac81e3085a085414781a91122035447042d791321a340d542d384ea0bca168c30d0fe20f1c002804504ea226215fc61b0029087e17f82c306c6130c1ba8e0d13aa09fc28040f18be21854585406180aa018407b82570d490336222811d01e20fd205fc5a10d35014e1c78c710d3500d60668004805700ac0178053006a1d4c4174053806a02fc015802f00a500ae0158035106102fe243802b043e0afc16f87310e2a10f432782df058e02fc381845f0ad631fa15fc21f090e00bc16f80bf0e6221d212ac21100ed087e0158035092a1b020eec441024e258a029c053105d057e23b869280a712a4410402b806a12ac24b81dd00a600aa09bc3ad0ef5014e410854901d604da015c1dd094e125c25585ab006a121c410802b02b620bc0b1804506c605f40af82df00a60bdc15f82c70ae22c840f9c407084d057e37f882e805720bc37f882f104e0e7c21e8a711642134c00a80451066087c1ed876300561c6448981f30c7a0dc42a1815e83e716fc21e85a5040e175c05682531b1607cc1418a8708fd087e0228833087a18dc26941dd894200d4415417f86ee172c17c413d8bca1faa072c20b0d7d03161ef8004806b00540088497094e12842558487006a176406280e50d5e0c3c36e86fb01e236aa072c011092e129c39e813d00260272062c01503ba21944558375018a0b9c1fc82550d9e192c0108310806b00540088497094e1284255803503ba219445588af07f206cc12a82750dea0d9c2c38004806b00540088497090e058c01a8301002a00d41ba8011092e10f425584870d5e21b407282d10fd60be4102817f04b2201a0bfc17f043d0b4621e8257100e082c1af8905043f10642eb840481cb10f420187030d26311c48286a704ba201a01ac011006a04f204bc821075a1534072886d012e07561f3821e812f0394436854d05a20a7c276800506ea0e3404b84f503aa0ecc3538269100d0b46072886d03aa15341ba82d110ca0ecc1c686a717ed0b4604b854d089613d20eac54d06ea245436840e5812e15341ba83ad07ca13d448a801f0766119204bc54d06ea0eb41f18821012e0754436891508ca23e4170874f100e095c12d8259053e039400241d5904215341d683e303aa13b4137829e83ab087c4104097875a102c00a85a507fa15341ba827f07c60c2404b886d03aa33fc02785ad0e32244c2ca8177100d025e1d6854d07c609bc14f8993012e087a13fc3e313c1057e0af847e847b0b1c1824233804a264a10fc275000908561f683e704271b2c419416188160052062c62103aa0f64062830902c213d2022c62103aa0f642e58cd30e9a01120f6c23502be01720efc1990c5d075631081d5038a0efc55a41dd9056183444841db8916125c3dc41d58c4220120e0c3a7007106e63d480130f6906ae0cb882683230b8c3fd417d8fca09fc419416b83b61484417415b8d9a20c20a8c12b0c55053e2fe8225056204143284145805e14420a1c097000905061698014826f0dd436b40d785860bfc10a407b8932122c288807b0f8204dc00a861b01ae099c3d3413789161264288849f0f5e16ac225813680f71264288849f0f5e0d8c24584870b56112c31085e300f604de0d9833c80f7188400a88c900f604dc409413f8c3e188a09bc5190c89046658e83e907b22fe433785e88177266405d8a10818f396c47c40bb87ce070c05d8677055a0254024863f072a)) (q (ReplayFast.packedGroup 6 0xe94410808b011e045424e800116f6217c25d82df0862164417a8481042e00b40b6400180160adc144807d0f52022c3f28115074217641d28821011e05d440e87490dbe1ba437188e512261a2c3848083042e098c2c681ff1332000435882dd045e07d20a8cda502a108be24e8599031a28bc6d28161004e08020c6c59d0c460cd41cb8da480170a2403e87a9011612743f28115074217641d28821011e05d440e8749199e1b7c37486e70dc6239434586410e12020c10b8263136a16342c8859303fe16044cc838307aa07d42ce859906f20434156800b10aa000401486810d6214d40c682dd09ba14c4297833483eb244c24e81f51b4a16bc42780d305be14bc117848283eb188c427815182c2009c0cb820080fb0a243f2823b1ac62084444882b06f6022c03e81f505060a1c159883304f213e42df82a502b2266420b866d02a107d614487e500fa358c410823b111220ac04582c1106613e44cc820b0eca07d419d42c184760a243f2837b050d01f66b18821073a01f2143c4c10b690546294870c80fb08ec143403b815a19e4086870d007601240a8805d01ce0d9403e42998b2e040a14bc45f08c6165c302826b0c710a5605686051cd50a4e03b828985121d8c11c870116c90a3e049870c85131d8c1d08691051229443d4428985121a44054808b0cd22ebc41542899b4a249a143cda50b690a0633785ec81d301e402e40c98872106a05ac0b501d1013605a804c816302d4058400581920012073c0e7000909be1f6800484db0fac002426b87b60012023c047000901260248004817b02f40024095812a0012049c0930009095e1f980048097012c002425187e20012056c0ad0009091e2f8842c848b17c420842438be20a62120c5f10c4908c62f8840e845317c424642198be2155200ac60f0029085630380148403182c00a41eb8c1200520f0c6190029077e14a801483870a5c00a41bb8a9600520d5c545002906a62568014834f17fc00a41a18ba200520cdc5cf0029065e2e980148313045411441858b1e0a020b8c5a9048505be17281a082bf007c0f040bb8b0202ea0aac20f0ce101ee250807a8227126c0894135893a0802095c5a906c104a6092833281ff168407f410f8b7e17d2015c02b0021038e09280e2821b083c3474085887a0212050c20b014102362e4808c821710fc0af410987360642070c20701c103de05485ba812f0ebc04b40f18c1a006206cc019104d030e1838850811b143470a408786e2001203fc409002900ce019801480c30fbc0434059842209ac137826d000a016400d83f300c217340b780f701b201fa030c08d002a00442d5805904da0014108801b07e609ac12b8a2b00be004c030835b021e030c40884990cb61c8c38d868b12a603c42e585e103f2012c2cc83f318de04140d840f184d6023400a8011042201642d5801b04da001402f801300c20d6c08782571022196c38d89530932030c1f98a2b09b203640fc8377195602541fd841f01db10cc3ec408d80b209b4002826f04ae09ac108810b011a11ec21d81f907c2006c07b881700b209ac108826d000a095c137810b011a11ec21d81f907c2006c07683ad01e103de0e18a07048d03b6002876103ca091a061c5c908f60236481801a80cb185400a405984da00144cc826f04d6070c3658059132609ac4cc826f0d9609b44c1800507ce070c39283751b5a2c0a02cc0950e49015e41880130ef100fe18584188037006400d803e8087170400c403f8b821b2a015c5a50b29006e00c80131b71006602b802b0086006400a803f0036016403282930ba603b202cc04300b2203400d80430896006400a85c71a9e096c1a387f1000a0814609857f018606ea00dc0430032005412c801b04e209ac4068899021600143f8820b108a16143db8359062500fe0468841007e010c59f8237129d0236046803f008604cc50c8b3e811b00fc1028e10807f00ac01f80430032005407b808d00b204b4149820b0ba60f34287824f0a060fdc194408d803200541b5826b011a1fc207bc019002a010c00d8899011a091433c403f8086006400a84c5007e07bc3b78251073100fe07b8043098a006400a82930416174c01f85150ede042444c839904ea04b42878004821314543098a6f046103de00c80150526174c021843f0a0e15142778aa70332184c1b5403f8086006400a82930ba600ac084810d0c2604a4307854b06d60a4c10580f7007d04a600c8111881a0052086c019002a0a4c41e40f7825a082c0ca83c481db08fc3a5406589ce0a4c032402b81da010c21e802b0fe202142a3815d108103b6021802b096210f400c801500ae225c2a3864f170a052429780ed0f6a155c0aa884081db05d40f18a75094e0612015c019002a010c07680f70056226430a83cd0dca065a07bc019002a09ac143861506d503b602b88970752218202cc01b1131010e021889700af006400a80570c220f4c1434057913200ae139802a8087010c186802b003200543b783990c2609ac143404380b2001402b87b5005609ac02187f080b309c401540578056224427e8499003200540c481110646015c53a817504e60a1c44c853d0c2900ae015876e80670a4c282402b8056225c05483d305c500ae01588990032005401983ad0c2a0a1c07689a104da001431480590abe039c02386b90211) (q (ReplayFast.packedGroup 6 0x15bc6384023803a003c00080d9005e0b3c1648c110102008c24280308103007400080d9182200b421e80290fca0b3c00788330776240442d8a9c803b00b400080d90886020400e82cf01160e1468485a2811700b425784430002036401184df08fe241407d870c804700b400080d90cc203ac4c9401d803a0f2c0114083862a020a011c081061600b401487e5001e000406c8c51133216040aa819900460b14386402385aa312c06780950046168401a81af12b6093200ec82b0562020401680290fca003c419800101b2022c05d89990b0205540cc8dab0e1a0b1400e8821035e1b1c0e981130e0e254c39486b28103003c01487e50baa266203ec0950e1900b6016882b00521f94007800101b231444cc858101020254386852500f9020600780290fca16044cc8c51005a20ac00080d90102023c5908c1104a20e52047c10b0baa04343864081818a252a03ec20f00ee1754364403180521f94007800101b231444cc86a7025100b60188d630116003c41984f9091200a43f281750e921ea45bd86df0dc6244c384802d0b7e14dc15a402d801e20cc01487e504c620040cb80270e96003c41980290fca098c400844b000203640478279005900c6045800f106613e422580290fca000406c882100621ea45bd86e30e12098c40080bb18a2160457e802d832e082c01380770a0a00b203bc195021a02b41294031801e20cc018820b18c900c611d800101b216d422580290fca003c01780bb133216041228027032e14144fc802d88922412014c0a9001e20cc00080d90b5608e4133827d0286142200ac197004e0052007c00f005a00c43f2800101b20994014882a801f000406c80310fca00b4132882b001e1ea430f8a40805b01dc14580310fca01dc2d9802d0d8901461ba804f809e13d2016c02d014620042e28051105600c43f2808b0cf603d403b800101b2208424e817501021a0c344891311b6029403e8ae708860dd4388407d80fa17b2052c4f10cde145c667407d8b2e166403e408180621f9440081fd00020364028882b022a0dcc10b82570102129465582808147014441580310fca022c07a800101b217340aa80a302ee19bc1bb8c8101c9028e105800101b2095c1ee8ae7010702c414d407780a220ac01887e50002036404584bd09761ea44108763010601da044c3771895020e0178277025e095c30f816e80ef01dc30f811880ef12ec33d882080a301dc018c00101b209943b189270c3e0eac4108051105600b404580a914a219a43d4402d964e249c00080d90fca0994415800101b200c43d488c9164e022c35180f5005900c65938a40805b2324593800101b22c7435b85e88053003c3d48a41001e1ea42258b270002036411d8d63018e08c418483dd09e9003e00080d9022a10cc04584890e9200c401486630d0a254c1b9885f1a8e114416685cd09e213ec158861f00c200b43258b2107961d8c044808301ba085c1d581fb03fe0a6c31680a5001e02da018c08b091200c45bd86e30e121ba434586df1226239400080d904ae04540ba881d0e9200b40518b1d0cde187c5938cab0a6e26cc0408171042e16342f940a38116000406c825704be19a44008b270e9900b6045800101b217b42cc8bf911920e3c1c683310cd200b2018c00101b2095c04584f109fa17b42cc8bf9071e012c016c0eb036100a604580290a5e14dc59388c903d6009c1b940298e0e19d4376811502ea10cc04584890002036440e874908ce11a416d814b029a034c27884f309f61d8c04480a30aca292c5ff8b33069a00b4018882105e20ac415e845117f21ba446d868b0106085c3198029069e16342c98203014e10041e783b481471bb43b1808b086605d4244846901a613ec27984f10db220743a4855d02d2028c1b982cd02ee187c1e580dd03ae1072051c0890cb2000406c8b2711920db406e80a281a7000406c87630112022c38381350e6e04540ba84890e922dec374868b06e6098410b858d01a62c9c0138a2b0a0a2b9a047c23918a21f9203ec00101b20e3c1c6856f057a2fe42d1400185121f94047883304f60a243f2808f0b021ab44108001105601f422082af058e049414487e5011e131c21f859d0aee04e45908297015a2662092c2890fca0004415807d0d5a208404788330882167c2cb802f14120914092827904c620042818027049e093402e80ad052a1474157835d0345049614487e5011e314203ec69105121f9403e8581011f0004149882a80fb000441582890fca095403e828916b901f614487e500fa0004415808f098e1c34092845d079a314203ec0011056023c263807d0bae04a6056885b022f094c0ca870c811f04e435d407d8c0a04a411e870c800300043b1400b82c20852000c07d0f520a243f28115011612741bd881d0e92023c1d28821000213e427d883309820b34005880103fa085c34183a1027e16d4219811702a2239435e812b030905460b088c9045a0802000c2890fca01f43d483a5104204541bd8001106613040058b7b0c45002e04786e90d16085c0fe88010e9a0e8408c827704dd000614487e500fa1ea41d28821011e04541d080010016085c34488db16f61c02005c07d0f520a243f28115011612740ba87490b1a16440fe885f10021b7c371815112261c240698537031a1efa000c00b05620a2403e87e50f52) (ReplayFast.packedGroup 6 0x7406c812902c20d0c06481c507ae10a403c80b482531d8c00e80d9105e02041e58161028232cc212807905d20c9a062c0270a5502060198763003a036406280e500c20c5c2bc8129013209a43868c3b100206540cb80808253018407283170d2a02da062c0e5014e20cc464806500720e9c35180d8814f09ec3f2403380661ea43ad80590372022c3d2405f81f21f02019c0a7006609cc084801301b2022c02f40a7814e042c41940a78ec6029c0628032824b0e9c06c40c584f21f941d3808b01b1029e072810b014e23040f085b500b208e40c840a781ca09cc019c0c50066036407c80a700b2049207cc8c901f1049606c802502021ff2084c0390ef5029e062803301b20094053810100560164066c02504ba1f8c00b805d008e039c01a80950199029e02c81010ebd00ce1bd80130072084c02c875f04ba1d84053804701ce00cc0cb8077006a024c1fd403380260dec01c821304ba1d84135826d006607e2062c10b018903260cd81ab0015031641981090ec603141d380d90cfe009415f81f706c6039c212805d00fe06ec064841b082a2c82084c763018a20bc09287e5156e0422092c06109f2128408a865b062e176c38d8953074e113c06c81138b220622085c8c900ca03ee13785ea818b039406280fb0213045c06c41018286014a07dc0e500261de405480c481f3019435140e5800220c2060c0c1158d03760cb8076819b065c03b870a814f029c02e406180c21fd402c882a8197138426f864e80ef083c03b406180c220aa053c207002d028e38e843480c30184138806104e6135407588ae8113070c11a406f832e009c00a824d06fa08d2031c11f046e05ec1a9815303050186102806100de12d4065822480c309d40304017832e077c00b406189aa0224457800301520d4c10480d10ee6232403088ad0b46111c56b80631941022645780a9115a12d43b984d5075e21941d6864680df050c26a406d805e16b4115404b870a0b3c6238d208057081410683fb0056012c036851b00b2082c3f1802b0026036412d825680db016410587e304b601640c8804b0056176400980d904ae019c0018063875a019202fc0590519012e10585b08057082c5d6401783260932001c06d000601643fe400380da005c02c80030fd6029c00840038022169402c81090b5a1c6448980f10b560cdc031825701121f8c14285c504b22edc2fa852f014600ac2f682470b362fbc080804b012a017c3858003019a01bc0da40a380c603c412b8050811303c403182570b9a01442f640638022016407885ab04e2028c12383e500c6173407d806101120712051c0f900c7096c3f1402b8bd217bc65085c907de071200bc06d01ba01640158011008a0cdc07884b907ca16943fa84990b5a1c6c4a9801702ee03ec03084f1038a0ddc32582b1089a10c407240178022169424c85ad0e42195c1bd8063002e028c36987a4805703c401580590fe900ae0088045066e169424c85ad0e32244c0088045066e00ac02c87e2805700ac5db82ea820b0eb402f410184ae2b641a740fb8b9211ec1a740f98b9a01843728ca108f60712036c06d01e7004404b805e81b70ebc403406d81b601b2075c25701e5036e078807b8ac608dc102827102860882036c06d0022169406d80dd008a01ec72385ad0932144203dc0f109720d3c27883e50022036c38d895300f609c4029835301a20e3415887d903b6284a03dc143022e24bc1ca807b0c05036e02f810101b50376080805e81b7036c39086570f7203c4008804507ca12e41a78abd115613c40f185610a6e1a7a06dc05f00220eb43dc80110b4a011455e85ac80db03e443680110b4a037407585ad0e36254c39186a10f8222bc078877b0202036c45e836306ea06cc34384330116096c13888191876042c17c850302ce01740f4854104a601b407d835313d207cc08640fb925e0e4408280fa81b70dec008806303c6045c06d825b054220641418112822f050c01280528227042c14e852b0e49042e2cc8ce107c62742080c3ad002103ee158845681f3004407ac3af0ef503ce0a1899281d7058c0788e451a6e346c1a940dd802222bc078848b09421f0406e81431c8a34da06ec25b04e2088c40c40d3812e01aa05ec0bd01b100660098018818f0b840a040c580b2064205ec3a700d502de13488008163165c0d0819b0a0211f204ec3ad0139029e1d48044811f0ddc0724003802216ac11f8059011e1f8c106801300320dd400140a389323a52001c00309460164336891104e61ff2047c059051a004c00c825b0286096425a408b828608ca037c10101e603e411a81cb048500c60ca829900ed00b6417804510650016023800480530b140378253049e071c16182a705460ddc014852d033a0404488402980de045a00ec00102f1003e3b180011062025c1d384b106020362000c01d00020364529800f00521f944cc8c51003a00b400080d9006202541c6870d04a2031405e8d9716410206013824c8063166462889990b020554011c0950559007601680290fca003c00080d9003a008c15182c5133216042eb81550e19008e00e80290fca003c00080d900460cb45908c510189008e00e800101b2008c01082cb12962c82011c023019e0b54197803100521f94007800101b231444cc85810e1a065403b81b501d620da018c00101b2)))) (q (q (ReplayFast.packedGroup 6 0x1c8c39087e511ca1a8432b81e300ba159c1a6842f01aa039c150806b047e0a0c01581ec805b000c03084f900120044250802d0796234a016c0610022000c13d84f90012003413a8a8b014e1c64390807511ca195c14e804901c2017429c838d0fb202842eb82a28007004403084a10012000c016883300f61f9454587230e361a2c4a98061002204541f2800d18de02942cc834e80f700240018833001a0f94016801100a60264386806b01a22a2c38c872111ca195c04384b900f617b2043c00900062ee203dc7d909e20172031c309061600a40864049801a014c04c8539024603840ca804880bb018425080090a6e0c8c0b28802809f1aac1a48538809300341c6804f019e06d2018c00d022d006e00880610942002435a871b12a616fc08a84f90226217a008c00d00120184018801b0f52000c00885d909f2126435a88d30e36238c13a83cb12a6050c031814e805316642eb83188037002403880490062003400d802900ba01d60368117183e1f8a036c275016d01762d580090ab21764120806109f212642d2806b001a1ad4469890f079605cc2978537097e19b401d87e504ea01740ac898f08fd00ee35585388053014400dc009001a000c00d80490012000c41984b907ca00c40308499001a084432d871b12a600a41b985ed09e219bc1bb8cab0c9601f415880ed089900a625c83e502ee19bc1bb8cab0c960d5401481bf0075012600480f301ca012404b81088093012400685628093014414f4035806a012438640518bb202ea018c07b006200343d480590f4a09d408b4045801a0dd465980510cee033c09181e9036d00c6288809500120514115807b001a01d4004806b008a00c402c811a806301840d9848b086613441b180090b4a00340f787e504f601b4012871904c6239448988010416021c141850501360b6c23581490af60aac08e8030810f00242d285bf001a043c2fb852f07fa109c04381570111026e47c82ef080e0a8a04ac1450012025411540898522022204ac0d3001102260c981d080ef0d4c3864075823e0aea006c08900ea01dc006809384fa022a03bc00900d6049403b4075801a00be13982790fc90036017800900ee1694030809500ea04241d3800c80eb025403a800900061ea411b82050212024c1d38076812b01dc09b809d00ed0226004808900d5024e1a880d881130eb403b407580ea002400187e480eb01d4004800300aa20ca03ac08900ea01da044c009000601dc3f28833073e015203bc00900e3004407240658c9e032c1d881cd043100be017808904e620ba017c08904fa019401780d9011601c2017c077001200bc1d3822a8113019403dc009000600b2032c07b00ca02062d5827302b501ee03283ad05f901de035800880e30a7c13c800900ca000c038802c80eb0e9c0844071873e015409b406f875a01aa032c00900221b0201ec26303c900e602c829e8037158c3f24009801200e41d6803901ca006c01e827101ca004c06c805901d6064201ec0e50072004c06c801b00b2064446480a9007a358417c806500de17b40f384930222031405783c880df01640c880a90056114c223835303b10196072801301b200ac02c8191049202a42298743070e02fa031c20904360d4c497403d84ae040201cc073003700e4419803d04e200f401c801b1066084c02c80c10ff900f601c801b106600241098de700b2026c3fe4039807209d400d803900120eb401e405d812a02e201ec2730026036402c8191028603dc49740398012009e000815a80371dec3b181bd0ec603640048213003609cc1cf800a803b027c01a400b81521de2004c00901f20024005801d00b2009c03d87fc804f002c13a802704e6002a013c00b004e00ac02c8009003a158c06640278012002c00e877b04e601643af811f046e08141ba806302f602241a9815313f205840a0805d0b0600f452d807505da0ae40d387d88013002c06c80130072002c06c8009002609cc08440098016036400e806500de0024013811f040a08dc044818b07461b0a037c00b01b2004c00e8559004e047c1028237011219e402e8081010e011c27f81b7035e024c1c084e50e2e375c06e826d01660012032c0d900261de40f08a40804f004c02c875e802f005c02e400b80ee01bc00580650c69002e0378077003a09f441988c9008a05840058201039e009c400805d04c21f9411b80c90bce137c3ba847302b20cac2158bbd00e2256c0c040c980ee01bc13e8833119205841008027100209843f2820500160f64275406f821620cc03b801d04f21f941028237020e0584037407780ee20cc032811880ef00742b187e504f601da044c157011101de03c87e504c620040cb8077004a140c02e804701ce1c3404a8034816b0a3c2b680dd100101e6072805f956e036200ec01d0eb606e402f801d01921ea2019c05905c50076019801d04e204a4084801d00f200cc05a812b00ca0302095c1290212007403c8033016a19ac060c0c104b62062094c01d019309d401940c1832e009c14e852b017102d613a805901f21ff203cc01d01b2004c03c80328103004c03cc2750211007600e88331192019403c80d906da0f940b08141196611c402840798382039200ec06101ca12843b1801d01b201e415f882f09f202041e5816119660ac41d7882101820b9a03cc0330ec6) (ReplayFast.packedGroup 6 0x2b412580f70042028401d402d84c6082c4004029800220c4048817d01ce011c1b28005003a02b402980f701420ce40628b20801f000c00780c6803724dc00d402584f2007e419893702010036003802700f2000c012800d018d00463b1800110620494001882f000220c400386cd021a031a003c02d002209c4008802d00d601c413e8833075a04940388049000e03345dc4011805a01c42d5806b003e00640148023005e0044018825b075a037c40c80cd01c2043c0c7402f805a09d400f40298072007e016804100e201ac01787a9024a000c00f8071105e16a401188330b7e29d4019871912262e9c1fe80290062033406b80df0d3215d2014c3890005007e00180710b561f9413d8029003e098440080e501b6091c28183bf04520664046402f81e6061c038806b024a1f94038802d0082098440085ab005e00a400f80ef01ca091c1a7402f8fca09ec016c04100d600b401b802f009600fc00c404b80e220bc3d4816b040a012c4198125009b007c0a18257044a17b406a804d0725012e0018071092214dc05186b4806f00dc017c07100d604940168039005e00a41bd80550fc90036069807d001900b6038806b024a01ac038802d001e025a020c06b00e201040924037806e061a020c06b00e200b40868096807f01ac1388143125e00f60838061017100ce1d68070805b01bc03840298ffa0164419402381de00cc0828112802b007c2f68083009e375a007c031004a035c1ca802307190036069803101920e4c03182ac8007003c0068002801f00a4001c003001e015c44b400f8006003c0928072802705ac21a82670a5e20040b08014801f000c01680d9002600f400740138026027a01ec15901620102016c00301b20d2c02c800300bd006e00f80fa800f013c03d81c48007000c00680288007001c00d8059003e0dec02a806707ba2b9c00180f10135006e00d800701f200b401e8190805b0274003c00700b2056c05d401b8456006c039837b005a015400d8073017e00fc024804f00f607141bb817f01a200ac3f24049803e0d3a01fc09d003500f600f8375022100b600f80ef075a0d3a00dc22b000e006c016877b04f209ec012803d132500b600d8007017e00b413c83af10da033c05b810d00c900b601680968037001c00d83ad0ef609e4016403381de03ac07f80ef003e17b4154838b096900a601980008037025c0a38768800f001c171800d814e2d62003c29f000e20cc0068085002321b407a88c0801b02fc05780bd007e004402482ad022233844d240078096003400d80bf040a00a402e815d00da0204003819b1209001e0148007012a016a020c237008101b61a28044805302fc0d080aa801b003400dc069106100360258051040a02fc0068081003624bc03082ad022200a40cd83e30389014604c8076805304441c9819b012900361028029017e03b4004800d003601140cd837500fd011604a81c500a20112025c07500da012c0ae805d048201c410280bf0012021c0718345001a001c1eb80fd01d101b6036804b8096022413e80bf0286009405280d505f10226139847480db0024044829d00d9022603b808900d900360068085819e02cc05b8109010a03b415681110186138c2424011817a02bc10280bf00ba057431881030022032c2a1808f033d01d605e80930097020403840498092018403a40038096000a089cc05000504460d6800281230244001400f801e000a01fc03f0005043e13f8002821b087c001408d811a000a085cd9b000504260ee8002820f194c0014105834a000a080c15f0005035e06b800281ff089c00140e381c6000a07bc139000503ce096800281e3148c00140ef879a000a076cc13000503ae349800281cb170c00140df8392000a06dc55b0005019e0338002808301040014085810a000a06ac0ff0005034e090800281a30ffc00140cf8aa2000a00fc01f0005033617f800281970cfc00140c98996000a062c357000502fe21e8002817b193400140b78962000a059c549000502c62a38002815f116c00140a7895e000a052ce2700050286302800280d301a4001409f81de000a04dccd5000502566088002811314fc00140878a4a000a041cb79000501fe46c800280f71434001407588be000a031c1330005018609d800280bb049c0014053858e000a028c46f0005013e28f8002809b11640014049859e000a022c461000500ee2318002806f04c400140318586000a016c003087a154425885dd00c900a6001843d08b606a401f80b11209006e0d0807f07ae0ddc06f40118006116c2fc400d84ea0ea441040098006304c00640038012000c038400d828624ba001c003001a0414004400d8d9a000e004800301e2039400480bd00070024038801b0022003408b8337000600a402c800900d601d401683af027900b608b802506dd00a6001802900a21f92014c0310023000c006802d040a00441eb83e303aa09a459080831001004600182750022000c00485a500c2391c38d8953005a011400d84a1105e01b40068053009e087401d86ab00c203840318195071a0ac40148433089a13c401b81b503e20132014c65500521f62022c003001201ac0168049008a096c06d404580360114417402d84ea029a00dc02d004a16ac00480030bb21564120806109f200442508163001a045c545801b0e32)) (q (ReplayFast.packedGroup 3 0x8c04f4007800200241388005004600240008275000e0302004c00502860eb4004877b04ae013400a810b020e0c42006c2730001002600082730012001601c8001800e009c002800104fa007a000c00110621d8c0928003001a009c007c007018e03b401880cd01ae037c02888490089003600287e504ee1f940028027000e09ec1308833100224dc07240058006009c0008831002212442ac85a7000e00343d48005003620cc53a87210cae004c003800901da036405a892e800b009c00387e5004a000c3f2800d004e00442ac80011062001c0488833001e05f4131880101ba00b400b80e7008e00140148035003a) (q (ReplayFast.packedGroup 2 0x1c10940018002010c001c001000601cc04f40038002000c1388001005600140a1803d0449001e0068003800a02a400180010016006401180691181000e00180010032001c0398212800f000400180190bb2027a001c001001209c40018007001e0012004c00701160012003c001001209c40038001000a) (ReplayFast.packedGroup 0 0x30002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2461461 : (runProg 6 (evenMask 217) (s2461461,get4 s2461461 0) p2461461).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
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
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  intro h28 h30 h44 h58 h64 h75 h91 h96 h107 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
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
  have u123 := (R u121 (R u107 (R u91 Z3041 91) 107) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s2461461 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4050 u96 96),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u57 Z1245 57),Z2386,Z3246⟩,⟨⟨Z440,Z4125,Z440,Z440⟩,(R u30 Z1525 30),(R Z2644 u123 123),Z3521⟩,⟨(R u65 Z856 65),(R u37 Z1880 37),Z2768,Z3823⟩,⟨Z1017,(R u44 Z2132 44),(R u57 Z2919 57),Z3961⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4067 u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R Z1337 u94 94) u122 122),Z2464,Z3304⟩,⟨⟨(R u44 Z564 44),Z4149,(R u44 Z564 44),(R u44 Z564 44)⟩,(R (R Z1631 u28 28) u64 64),Z2662,Z3619⟩,⟨Z894,(R u37 Z1909 37),Z2797,Z3862⟩,⟨Z1076,(R u44 Z2236 44),(R u121 Z2944 121),Z3979⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z4086,(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,Z1447,(R u121 Z2523 121),Z3337⟩,⟨⟨Z689,Z4165,Z689,Z689⟩,Z1751,Z2684,Z3689⟩,⟨Z913,(R u37 (R u7 Z1973 7) 37),Z2832,Z3897⟩,⟨(R u71 Z1163 71),(R u101 Z2316 101),(R u57 Z3116 57),Z3997⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4105,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u30 Z1506 30),(R Z2592 u122 122),Z3443⟩,⟨Z777,(R Z1814 u67 67),(R u101 Z2732 101),Z3776⟩,⟨(R Z966 u67 67),Z2052,(R Z2881 u64 64),(R Z3944 u76 76)⟩,⟨Z1199,Z2365,Z3186,Z4016⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),Z4054,(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73)⟩,(R u121 Z1270 121),Z2411,(R Z3259 u123 123)⟩,⟨⟨Z452,Z4129,Z452,Z452⟩,Z1563,Z2648,Z3568⟩,⟨Z868,(R u101 Z1891 101),Z2781,Z3828⟩,⟨Z1021,Z2152,(R u57 Z2923 57),Z3966⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4072 u96 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u91 (R u75 Z1370 75) 91),(R Z2484 u108 108),(R Z3314 u96 96)⟩,⟨⟨Z618,Z4153,Z618,Z618⟩,(R u101 (R u65 Z1692 65) 101),Z2666,Z3639⟩,⟨Z901,(R u101 Z1933 101),Z2802,Z3874⟩,⟨Z1112,(R u44 Z2240 44),(R u57 Z3010 57),(R Z3984 u96 96)⟩⟩,⟨⟨⟨Z290,Z4092,Z290,Z290⟩,Z1489,Z2537,Z3382⟩,⟨(R Z702 u94 94),Z1755,Z2688,Z3708⟩,⟨Z917,(R u101 (R u71 Z1999 71) 101),Z2839,(R Z3909 u96 96)⟩,⟨(R u71 Z1171 71),Z2325,(R u121 Z3136 121),(R Z4002 u96 96)⟩⟩,⟨⟨⟨Z360,Z4110,Z360,Z360⟩,(R u30 Z1510 30),Z2616,Z3489⟩,⟨(R (R (R Z805 u76 76) u79 79) u96 96),Z1845,(R u101 Z2740 101),Z3783⟩,⟨Z976,Z2058,Z2887,(R Z3948 u76 76)⟩,⟨Z1212,Z2369,(R (R Z3206 u94 94) u122 122),Z4021⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4059,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1288,Z2435,Z3291⟩,⟨⟨Z460,Z4134,Z460,Z460⟩,(R u91 Z1590 91),Z2652,Z3602⟩,⟨Z877,(R u101 Z1898 101),Z2788,Z3832⟩,⟨Z1050,(R (R Z2167 u108 108) u122 122),(R u57 Z2927 57),Z3970⟩⟩,⟨⟨⟨Z158,(R Z4076 u96 96),Z158,Z158⟩,(R u91 (R u75 Z1381 75) 91),Z2488,Z3319⟩,⟨⟨(R (R (R Z647 u69 69) u73 73) u79 79),Z4157,(R (R (R Z647 u69 69) u73 73) u79 79),(R (R (R Z647 u69 69) u73 73) u79 79)⟩,Z1712,Z2676,Z3651⟩,⟨Z905,(R u101 Z1938 101),Z2807,Z3879⟩,⟨(R Z1124 u94 94),Z2276,(R (R (R Z3099 u108 108) u122 122) u123 123),Z3988⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4096,(R u7 Z306 7),(R u7 Z306 7)⟩,(R Z1497 u94 94),(R Z2565 u58 58),Z3388⟩,⟨(R u7 Z714 7),Z1759,Z2692,Z3738⟩,⟨(R Z943 u27 27),Z2028,Z2853,Z3927⟩,⟨Z1177,Z2335,(R u121 Z3143 121),Z4007⟩⟩,⟨⟨⟨(R u71 Z365 71),Z4114,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u30 Z1514 30),Z2623,Z3506⟩,⟨(R u65 Z840 65),(R Z1866 u108 108),Z2753,Z3789⟩,⟨(R Z996 u28 28),(R u57 Z2070 57),Z2900,(R Z3953 u76 76)⟩,⟨Z1224,Z2373,Z3211,Z4025⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z4063,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1317,Z2450,Z3296⟩,⟨⟨Z486,Z4138,Z486,Z486⟩,(R (R Z1603 u79 79) u96 96),Z2658,Z3614⟩,⟨Z882,Z1905,Z2793,Z3858⟩,⟨Z1058,(R u107 (R u75 Z2214 75) 107),(R u121 Z2940 121),Z3975⟩⟩,⟨⟨⟨Z180,Z4082,Z180,Z180⟩,(R u91 Z1424 91),(R u57 Z2499 57),Z3327⟩,⟨⟨Z679,Z4161,Z679,Z679⟩,Z1734,Z2680,Z3665⟩,⟨Z909,Z1957,Z2813,Z3883⟩,⟨(R u7 Z1139 7),(R u101 Z2307 101),(R (R Z3103 u108 108) u123 123),Z3993⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4100,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u30 Z1502 30),Z2586,Z3433⟩,⟨Z768,Z1763,Z2699,Z3759⟩,⟨(R u91 Z952 91),Z2048,Z2859,(R Z3939 u76 76)⟩,⟨Z1191,Z2358,Z3158,Z4012⟩⟩,⟨⟨⟨(R u71 Z369 71),Z4120,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u30 Z1518 30),Z2632,Z3512⟩,⟨(R u65 Z849 65),(R Z1870 u108 108),Z2764,Z3810⟩,⟨Z1002,(R u121 (R u107 Z2102 107) 121),Z2908,(R Z3957 u76 76)⟩,⟨(R Z1233 u96 96),Z2377,(R Z3235 u64 64),Z4030⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4051,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u57 Z1254 57),Z2392,Z3247⟩,⟨⟨Z443,Z4126,Z443,Z443⟩,Z1553,(R Z2645 u123 123),Z3563⟩,⟨Z859,(R u37 (R Z1888 u5 5) 37),Z2771,Z3825⟩,⟨Z1018,(R Z2142 u58 58),(R u57 Z2920 57),Z3962⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4068 u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1338 u122 122),Z2475,Z3307⟩,⟨⟨(R (R Z567 u11 11) u28 28),Z4150,(R (R Z567 u11 11) u28 28),(R (R Z567 u11 11) u28 28)⟩,(R u37 (R u1 Z1666 1) 37),Z2663,Z3620⟩,⟨Z895,(R u37 Z1910 37),Z2798,Z3864⟩,⟨Z1103,(R u44 Z2237 44),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3980⟩⟩,⟨⟨⟨Z247,Z4089,Z247,Z247⟩,(R u30 Z1449 30),(R u121 Z2525 121),Z3339⟩,⟨⟨Z696,Z4166,Z696,Z696⟩,Z1752,Z2685,Z3690⟩,⟨Z914,(R u37 (R u7 Z1974 7) 37),Z2833,Z3899⟩,⟨(R u71 Z1165 71),(R u101 Z2317 101),(R u57 Z3117 57),Z3998⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4107,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u30 Z1507 30),(R Z2593 u122 122),Z3452⟩,⟨Z778,Z1818,(R u101 Z2734 101),Z3778⟩,⟨Z970,Z2054,(R Z2883 u64 64),(R (R Z3945 u76 76) u96 96)⟩,⟨Z1200,Z2366,Z3187,Z4018⟩⟩⟩,⟨⟨⟨⟨Z35,Z4055,Z35,Z35⟩,(R u121 (R u91 Z1274 91) 121),(R u107 Z2414 107),(R Z3260 u123 123)⟩,⟨⟨Z454,Z4130,Z454,Z454⟩,Z1568,Z2649,Z3570⟩,⟨Z873,(R u101 Z1892 101),Z2783,Z3829⟩,⟨Z1022,Z2161,(R u57 Z2924 57),Z3967⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4073 u96 96),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u91 Z1372 91),Z2485,(R Z3315 u96 96)⟩,⟨⟨(R Z623 u5 5),Z4154,(R Z623 u5 5),(R Z623 u5 5)⟩,(R u101 (R u65 Z1698 65) 101),Z2667,Z3642⟩,⟨Z902,(R u101 Z1934 101),Z2803,Z3875⟩,⟨Z1115,(R u44 Z2241 44),Z3052,Z3985⟩⟩,⟨⟨⟨Z293,Z4093,Z293,Z293⟩,(R Z1494 u94 94),Z2541,Z3384⟩,⟨(R Z703 u94 94),Z1756,Z2689,Z3710⟩,⟨Z921,(R u101 (R u71 Z2000 71) 101),Z2841,Z3918⟩,⟨(R u71 Z1172 71),Z2329,(R u121 Z3137 121),Z4004⟩⟩,⟨⟨⟨(R u71 Z361 71),Z4111,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u30 Z1511 30),Z2618,Z3500⟩,⟨(R (R (R Z809 u76 76) u79 79) u96 96),Z1847,(R u101 Z2742 101),Z3784⟩,⟨(R Z992 u28 28),Z2060,Z2888,(R Z3949 u76 76)⟩,⟨Z1215,Z2370,(R (R Z3207 u94 94) u122 122),Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4060,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u30 Z1293 30),(R u44 Z2440 44),Z3292⟩,⟨⟨Z483,Z4135,Z483,Z483⟩,(R u91 Z1592 91),Z2653,Z3604⟩,⟨Z878,(R u101 Z1899 101),Z2790,Z3833⟩,⟨Z1051,(R Z2168 u122 122),(R u57 Z2928 57),Z3971⟩⟩,⟨⟨⟨Z161,(R Z4077 u96 96),Z161,Z161⟩,(R u91 (R u75 Z1384 75) 91),(R u57 Z2490 57),Z3321⟩,⟨⟨(R (R (R Z651 u69 69) u73 73) u79 79),Z4158,(R (R (R Z651 u69 69) u73 73) u79 79),(R (R (R Z651 u69 69) u73 73) u79 79)⟩,Z1726,Z2677,Z3660⟩,⟨Z906,(R u101 Z1939 101),Z2808,Z3880⟩,⟨(R Z1126 u94 94),(R u37 Z2278 37),(R (R Z3100 u122 122) u123 123),Z3989⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4097,(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z1498 u94 94),(R Z2566 u58 58),Z3390⟩,⟨(R u7 Z725 7),Z1760,Z2693,Z3754⟩,⟨(R u91 Z945 91),Z2030,Z2855,Z3931⟩,⟨Z1182,Z2341,(R u121 Z3144 121),Z4008⟩⟩,⟨⟨⟨(R u71 Z366 71),Z4115,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u30 Z1515 30),Z2624,Z3508⟩,⟨(R u65 Z843 65),Z1867,Z2754,Z3792⟩,⟨Z997,(R u57 Z2074 57),Z2903,(R Z3954 u76 76)⟩,⟨Z1227,Z2374,(R Z3232 u64 64),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4064,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1322,(R u44 Z2453 44),Z3298⟩,⟨⟨(R (R Z487 u73 73) u76 76),Z4139,(R (R Z487 u73 73) u76 76),(R (R Z487 u73 73) u76 76)⟩,(R u30 Z1608 30),Z2659,Z3615⟩,⟨Z889,(R u37 Z1906 37),Z2794,Z3859⟩,⟨Z1067,(R (R (R u107 Z2217 107) u108 108) u123 123),(R u121 Z2941 121),Z3976⟩⟩,⟨⟨⟨Z183,Z4083,Z183,Z183⟩,(R u91 Z1429 91),(R u57 Z2503 57),Z3328⟩,⟨⟨Z682,Z4162,Z682,Z682⟩,Z1735,Z2681,Z3666⟩,⟨Z910,Z1958,Z2815,Z3884⟩,⟨(R u7 Z1148 7),(R u101 Z2310 101),(R (R Z3104 u108 108) u122 122),Z3994⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4102,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u30 Z1503 30),(R Z2588 u122 122),Z3436⟩,⟨Z770,Z1765,Z2700,Z3763⟩,⟨(R u91 Z954 91),Z2049,Z2869,(R Z3940 u76 76)⟩,⟨Z1193,Z2359,(R u30 Z3168 30),Z4013⟩⟩,⟨⟨⟨(R u71 Z370 71),Z4121,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u30 Z1519 30),Z2633,Z3514⟩,⟨(R u65 Z851 65),(R u37 Z1873 37),Z2765,Z3811⟩,⟨Z1005,Z2117,Z2909,(R Z3958 u76 76)⟩,⟨Z1235,Z2379,(R Z3236 u64 64),Z4031⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4052,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u121 (R u91 Z1265 91) 121),(R Z2404 u43 43),Z3251⟩,⟨⟨Z444,Z4127,Z444,Z444⟩,Z1557,(R Z2646 u123 123),Z3564⟩,⟨Z864,(R u101 Z1889 101),Z2778,Z3826⟩,⟨Z1019,Z2148,(R u57 Z2921 57),Z3964⟩⟩,⟨⟨⟨Z87,(R Z4069 u96 96),Z87,Z87⟩,(R (R Z1339 u94 94) u122 122),(R Z2482 u108 108),(R Z3312 u96 96)⟩,⟨⟨Z599,Z4151,Z599,Z599⟩,(R u37 (R u1 Z1672 1) 37),Z2664,Z3632⟩,⟨Z897,(R u37 Z1911 37),Z2799,Z3866⟩,⟨Z1106,(R u44 Z2238 44),(R u57 Z3000 57),Z3981⟩⟩,⟨⟨⟨Z285,Z4090,Z285,Z285⟩,Z1473,(R u121 Z2529 121),Z3341⟩,⟨⟨(R Z699 u94 94),Z4167,(R Z699 u94 94),(R Z699 u94 94)⟩,Z1753,Z2686,Z3691⟩,⟨Z915,(R u101 (R u71 Z1988 71) 101),Z2834,Z3903⟩,⟨(R u71 Z1167 71),(R u101 Z2320 101),(R u57 Z3118 57),Z3999⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4108,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u30 Z1508 30),Z2594,Z3458⟩,⟨Z780,Z1831,(R u101 Z2736 101),Z3780⟩,⟨Z971,Z2055,(R Z2884 u64 64),(R Z3946 u76 76)⟩,⟨Z1201,Z2367,Z3198,(R Z4019 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4056,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u121 (R u91 Z1276 91) 121),(R u107 Z2420 107),(R Z3262 u123 123)⟩,⟨⟨Z455,Z4131,Z455,Z455⟩,Z1569,Z2650,Z3589⟩,⟨Z875,(R u101 Z1895 101),Z2784,Z3830⟩,⟨(R Z1044 u5 5),(R (R Z2164 u108 108) u122 122),(R u57 Z2925 57),Z3968⟩⟩,⟨⟨⟨Z141,(R Z4074 u96 96),Z141,Z141⟩,(R u91 (R u75 Z1373 75) 91),(R Z2486 u108 108),Z3317⟩,⟨⟨Z635,Z4155,Z635,Z635⟩,(R u101 (R u65 Z1703 65) 101),Z2674,Z3645⟩,⟨Z903,(R u101 Z1936 101),Z2804,Z3876⟩,⟨Z1121,(R u44 Z2242 44),(R (R (R Z3074 u28 28) u58 58) u64 64),Z3986⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4094,(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z1495 u94 94),(R Z2562 u58 58),Z3385⟩,⟨(R Z704 u94 94),Z1757,Z2690,Z3713⟩,⟨Z924,Z2011,Z2843,Z3921⟩,⟨(R u71 Z1174 71),Z2330,(R u121 Z3138 121),Z4005⟩⟩,⟨⟨⟨(R u71 Z362 71),Z4112,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u30 Z1512 30),Z2619,Z3501⟩,⟨Z811,Z1854,(R u101 Z2745 101),Z3786⟩,⟨(R Z994 u28 28),Z2061,Z2891,(R Z3950 u76 76)⟩,⟨Z1220,Z2371,(R (R Z3209 u94 94) u122 122),Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4061,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u30 Z1305 30),(R u44 Z2442 44),Z3293⟩,⟨⟨Z484,Z4136,Z484,Z484⟩,Z1594,Z2654,Z3610⟩,⟨Z879,(R u101 Z1901 101),Z2791,Z3835⟩,⟨Z1054,(R (R Z2169 u108 108) u122 122),(R (R u57 Z2929 57) u58 58),Z3973⟩⟩,⟨⟨⟨Z163,(R Z4078 u96 96),Z163,Z163⟩,(R (R u91 Z1389 91) u123 123),(R u57 Z2493 57),Z3322⟩,⟨⟨Z652,Z4159,Z652,Z652⟩,Z1729,Z2678,Z3661⟩,⟨Z907,(R u101 Z1940 101),Z2810,Z3881⟩,⟨(R Z1127 u94 94),Z2299,(R (R (R Z3101 u108 108) u122 122) u123 123),Z3990⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4098,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1499,(R Z2567 u58 58),Z3397⟩,⟨Z758,Z1761,Z2696,Z3756⟩,⟨Z947,Z2031,Z2856,Z3933⟩,⟨Z1186,Z2346,(R u121 Z3149 121),Z4010⟩⟩,⟨⟨⟨(R u71 Z367 71),Z4118,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u30 Z1516 30),Z2626,Z3509⟩,⟨(R u65 Z845 65),(R Z1868 u108 108),Z2755,Z3801⟩,⟨Z1000,(R u121 (R u107 Z2093 107) 121),Z2906,(R Z3955 u76 76)⟩,⟨(R Z1229 u96 96),Z2375,(R Z3233 u64 64),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),(R Z4065 u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1328,(R Z2459 u64 64),Z3301⟩,⟨⟨(R (R Z488 u73 73) u76 76),Z4147,(R (R Z488 u73 73) u76 76),(R (R Z488 u73 73) u76 76)⟩,(R u30 Z1609 30),Z2660,Z3616⟩,⟨Z891,(R u37 Z1907 37),Z2795,Z3860⟩,⟨(R Z1072 u69 69),(R u44 Z2234 44),(R u121 Z2942 121),Z3977⟩⟩,⟨⟨⟨Z186,Z4084,Z186,Z186⟩,Z1435,(R u121 Z2516 121),Z3333⟩,⟨⟨Z685,Z4163,Z685,Z685⟩,Z1749,Z2682,Z3668⟩,⟨Z911,(R u37 (R u7 Z1962 7) 37),Z2817,Z3886⟩,⟨(R u71 Z1158 71),(R u101 Z2311 101),Z3105,Z3995⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),Z4103,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79)⟩,(R u30 Z1504 30),(R Z2589 u122 122),Z3437⟩,⟨Z771,(R Z1787 u43 43),Z2722,Z3764⟩,⟨(R u91 Z958 91),Z2050,Z2875,(R Z3941 u76 76)⟩,⟨Z1195,Z2361,(R u30 Z3178 30),Z4014⟩⟩,⟨⟨⟨Z386,Z4123,Z386,Z386⟩,(R u30 Z1520 30),(R Z2641 u123 123),Z3515⟩,⟨(R u65 Z853 65),(R u37 Z1875 37),Z2766,Z3816⟩,⟨Z1014,(R u44 Z2128 44),Z2910,(R Z3959 u76 76)⟩,⟨(R u57 Z1242 57),Z2382,Z3240,Z4032⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z33 65),Z4053,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u121 Z1268 121),(R u107 Z2409 107),(R Z3258 u123 123)⟩,⟨⟨Z450,Z4128,Z450,Z450⟩,Z1562,Z2647,Z3566⟩,⟨Z866,(R u101 Z1890 101),Z2780,Z3827⟩,⟨Z1020,Z2150,(R u57 Z2922 57),(R Z3965 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4070 u96 96),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R Z1340 u94 94) u122 122),(R Z2483 u108 108),(R Z3313 u96 96)⟩,⟨⟨Z603,Z4152,Z603,Z603⟩,(R u37 (R u1 Z1678 1) 37),Z2665,Z3635⟩,⟨Z899,(R u101 Z1932 101),Z2800,Z3868⟩,⟨Z1109,(R u44 Z2239 44),(R u57 Z3001 57),Z3983⟩⟩,⟨⟨⟨Z287,Z4091,Z287,Z287⟩,Z1487,(R u121 Z2532 121),Z3353⟩,⟨(R Z701 u94 94),Z1754,Z2687,Z3696⟩,⟨Z916,(R u101 (R u71 Z1997 71) 101),Z2837,Z3907⟩,⟨(R u71 Z1169 71),(R u101 Z2322 101),(R u121 Z3132 121),Z4001⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4109,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u30 Z1509 30),Z2615,Z3469⟩,⟨Z799,Z1841,(R u101 Z2738 101),Z3782⟩,⟨Z973,Z2056,(R Z2885 u64 64),(R Z3947 u76 76)⟩,⟨Z1209,Z2368,(R Z3205 u122 122),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4058,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u121 Z1279 121),(R Z2432 u79 79),(R Z3263 u123 123)⟩,⟨⟨Z456,Z4133,Z456,Z456⟩,(R Z1574 u27 27),Z2651,Z3599⟩,⟨Z876,(R u101 Z1896 101),Z2786,Z3831⟩,⟨(R Z1046 u5 5),(R (R Z2166 u108 108) u122 122),(R u57 Z2926 57),Z3969⟩⟩,⟨⟨⟨Z155,(R Z4075 u96 96),Z155,Z155⟩,(R u91 (R u75 Z1375 75) 91),(R Z2487 u108 108),Z3318⟩,⟨⟨(R (R (R Z646 u69 69) u73 73) u79 79),Z4156,(R (R (R Z646 u69 69) u73 73) u79 79),(R (R (R Z646 u69 69) u73 73) u79 79)⟩,(R u101 (R u65 Z1704 65) 101),Z2675,Z3649⟩,⟨Z904,(R u101 Z1937 101),Z2806,Z3877⟩,⟨(R Z1123 u94 94),(R u44 Z2243 44),Z3096,Z3987⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4095,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1496 u94 94),(R Z2563 u58 58),Z3386⟩,⟨(R u7 Z713 7),Z1758,Z2691,Z3733⟩,⟨(R Z938 u27 27),Z2025,Z2850,Z3925⟩,⟨(R u71 Z1175 71),Z2333,(R u121 Z3142 121),Z4006⟩⟩,⟨⟨⟨(R u71 Z363 71),Z4113,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u30 Z1513 30),Z2621,Z3505⟩,⟨(R u1 Z814 1),(R Z1865 u108 108),Z2748,Z3787⟩,⟨(R Z995 u28 28),Z2064,Z2896,(R Z3951 u76 76)⟩,⟨Z1221,Z2372,(R (R Z3210 u94 94) u122 122),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4062,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R Z1312 u28 28) u58 58),Z2444,Z3295⟩,⟨⟨Z485,Z4137,Z485,Z485⟩,(R u91 Z1597 91),Z2656,Z3613⟩,⟨Z880,(R u101 (R Z1904 u69 69) 101),Z2792,Z3854⟩,⟨Z1056,(R u107 (R u75 Z2211 75) 107),(R u121 Z2939 121),Z3974⟩⟩,⟨⟨⟨Z179,Z4080,Z179,Z179⟩,(R u91 Z1422 91),(R u57 Z2497 57),Z3324⟩,⟨⟨Z674,Z4160,Z674,Z674⟩,Z1732,Z2679,Z3663⟩,⟨Z908,(R u101 Z1941 101),Z2811,Z3882⟩,⟨(R Z1128 u94 94),(R u101 Z2304 101),(R (R (R Z3102 u108 108) u122 122) u123 123),Z3992⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4099,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u30 Z1501 30),Z2580,Z3410⟩,⟨Z764,Z1762,Z2698,Z3757⟩,⟨(R u91 Z948 91),Z2033,Z2857,Z3935⟩,⟨Z1189,Z2356,(R u121 Z3150 121),Z4011⟩⟩,⟨⟨⟨(R u71 Z368 71),Z4119,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u30 Z1517 30),Z2627,Z3510⟩,⟨(R u65 Z847 65),(R Z1869 u108 108),Z2760,Z3803⟩,⟨Z1001,(R u121 Z2096 121),Z2907,(R Z3956 u76 76)⟩,⟨(R Z1232 u96 96),Z2376,(R Z3234 u64 64),Z4029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),(R Z4066 u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R Z1336 u94 94) u122 122),Z2463,Z3302⟩,⟨⟨(R (R Z490 u73 73) u76 76),Z4148,(R (R Z490 u73 73) u76 76),(R (R Z490 u73 73) u76 76)⟩,(R u30 Z1620 30),Z2661,Z3617⟩,⟨Z892,(R u37 Z1908 37),Z2796,Z3861⟩,⟨(R Z1073 u69 69),(R u44 Z2235 44),(R u121 Z2943 121),Z3978⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u76 76),Z4085,(R (R Z188 u67 67) u76 76),(R (R Z188 u67 67) u76 76)⟩,(R (R Z1446 u76 76) u96 96),(R u121 Z2519 121),Z3335⟩,⟨⟨Z687,Z4164,Z687,Z687⟩,Z1750,Z2683,Z3670⟩,⟨Z912,(R u37 (R u7 Z1971 7) 37),Z2829,(R Z3895 u76 76)⟩,⟨(R u71 Z1161 71),(R u101 Z2313 101),(R u57 Z3106 57),Z3996⟩⟩,⟨⟨⟨Z334,Z4104,Z334,Z334⟩,(R u30 Z1505 30),(R Z2591 u122 122),Z3439⟩,⟨Z775,(R u107 Z1799 107),(R u101 Z2729 101),Z3775⟩,⟨(R u91 Z961 91),Z2051,(R Z2880 u64 64),(R Z3942 u76 76)⟩,⟨Z1197,Z2362,(R (R Z3179 u58 58) u64 64),Z4015⟩⟩,⟨⟨⟨(R Z410 u11 11),Z4124,(R Z410 u11 11),(R Z410 u11 11)⟩,(R u30 Z1524 30),(R Z2642 u123 123),Z3519⟩,⟨(R u65 Z854 65),(R u37 Z1879 37),Z2767,Z3820⟩,⟨Z1016,(R u44 Z2130 44),Z2911,Z3960⟩,⟨(R u57 Z1244 57),Z2385,Z3241,Z4033⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2461461 ok2461461)
