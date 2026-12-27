import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2296142 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3219847) (lf 286725) (lf 286725)) (lf 335909) (lf 7121298999747529801888) (lf 69826572574827)) (node (node (lf 3288473609) (lf 126457259802696) (lf 3288473609) (lf 3288473609)) (lf 11068532857727317475340) (lf 1712209) (lf 1777849)) (node (lf 48930482233365) (lf 132504104607913) (lf 1810525) (lf 3244303)) (node (lf 12819112095) (lf 855787295844155546) (lf 108203214782563847118798918) (lf 3162439))) (node (node (node (lf 11074084997) (lf 100065759117336) (lf 11074084997) (lf 11074084997)) (lf 56628540153895) (lf 127008023060679) (lf 1144046262788374758)) (node (node (lf 1543675923) (lf 139654083887216) (lf 1543675923) (lf 1543675923)) (lf 4228259887) (lf 1080987069898653896) (lf 25502253148)) (node (lf 7969822186296669536392) (lf 169328549068820) (lf 53332690034775) (lf 3195163)) (node (lf 35736342732825) (lf 69823350956087) (lf 7047274569) (lf 3408215))) (node (node (node (lf 9740205143287027277828) (lf 1376296) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 1035927981531660455) (lf 128107132035271) (lf 132507192074417)) (node (lf 10182728842672787832836) (lf 8781505959783715651750) (lf 122060287959190) (lf 1153061708313116862)) (node (lf 981871590655615122) (lf 855785096552431766) (lf 1008928926708973726) (lf 3309867)) (node (lf 88521223381137) (lf 106115691372719) (lf 16175145129) (lf 3375461))) (node (node (node (lf 9887797112474236461060) (lf 1490998) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 8560081976655523119240) (lf 6241787981) (lf 811091)) (node (lf 100615582834835) (lf 62126769446929) (lf 123709622395033) (lf 3252619)) (node (lf 8117414157133615939724) (lf 101717107875993) (lf 9445746397716005191840) (lf 3359035)) (node (lf 2886000675) (lf 1581121) (lf 7315742765) (lf 3342703)))) (node (node (node (node (lf 1335429) (lf 3441021) (lf 1335429) (lf 1335429)) (lf 303109) (lf 9445602264933327044768) (lf 69826438324327)) (node (node (lf 9731940489) (lf 1835104) (lf 9731940489) (lf 9731940489)) (lf 97318390292621) (lf 62128917192777) (lf 1040507)) (node (lf 84628054252196339615170568) (lf 8855234388183685070992) (lf 6510321741) (lf 3358995)) (node (lf 14966579355) (lf 106115557187741) (lf 108203214782563297027211302) (lf 3424585))) (node (node (node (lf 11074183301) (lf 117657945423896) (lf 11074183301) (lf 11074183301)) (lf 10847144907794660253730) (lf 1646665) (lf 1144045712696983726)) (node (lf 82814444134824463330082835) (lf 4228243495) (lf 1522266157846519826) (lf 14093884496544902529086)) (node (lf 32437673631771) (lf 65425170161687) (lf 69825498701855) (lf 3490077)) (node (lf 53330676293661) (lf 34638576148511) (lf 57731273269289) (lf 3539287))) (node (node (node (lf 92919001325701) (lf 131952670539816) (lf 92919001325701) (lf 92919001325701)) (lf 31338833174565) (lf 8560262142083443769540) (lf 9445818464107210014896)) (node (lf 83572884127876) (lf 35737416622121) (lf 1777753) (lf 17249067201)) (node (lf 51129237069845) (lf 3825655849) (lf 53332690051105) (lf 3375413)) (node (lf 123705863938193) (lf 140200686117023) (lf 1925227) (lf 3506533))) (node (node (node (lf 95118293049477) (lf 131953610063926) (lf 95118293049477) (lf 95118293049477)) (lf 32438747504683) (lf 7315497029) (lf 8523800679)) (node (lf 118209782161559) (lf 106114751783085) (lf 1794139) (lf 3350935)) (node (lf 2214846491) (lf 12953526441) (lf 843875) (lf 3277119)) (node (lf 11476983971) (lf 1441187619047669792) (lf 7584194605) (lf 3457393)))) (node (node (node (node (lf 872488965) (lf 3359103) (lf 872488965) (lf 872488965)) (lf 92370051022980) (lf 4899512325) (lf 13503584176538450182190)) (node (node (lf 10805715081) (lf 123159664394326) (lf 10805715081) (lf 10805715081)) (lf 130304812884133) (lf 12396644407632368042000) (lf 8523833451)) (node (lf 88520954929289) (lf 417827) (lf 12839366271999406604316) (lf 3227927)) (node (lf 1318945) (lf 105565801250972) (lf 131407143297191) (lf 3195211))) (node (node (node (lf 1122313) (lf 139648178307096) (lf 1122313) (lf 1122313)) (lf 100617059377319) (lf 44535120437257) (lf 62129856716849)) (node (lf 84672462880915) (lf 12819243183) (lf 103367511405016791359471638) (lf 115457101795695841518534718)) (node (lf 10404368998033204142098) (lf 93696104730989123407757334) (lf 12913288357382577635358) (lf 3227943)) (node (lf 53330676293649) (lf 69823216672815) (lf 62129453998121) (lf 3277149))) (node (node (node (lf 110511187435657) (lf 1409068) (lf 110511187435657) (lf 110511187435657)) (lf 89464347826477860678582280) (lf 8560262142083443769480) (lf 9445818463007429755056)) (node (lf 30238247673875) (lf 26941055115281) (lf 53332287234073) (lf 17248952545)) (node (lf 88521223397525) (lf 31339772715033) (lf 12986944728738332016672) (lf 3506485)) (node (lf 123708011454617) (lf 140200551866543) (lf 16040960235) (lf 3424615))) (node (node (node (lf 1433745) (lf 1572928) (lf 1433745) (lf 1433745)) (lf 102815948431523) (lf 14832771277) (lf 7986798647)) (node (lf 819742003801809042) (lf 132504104607919) (lf 8255168603) (lf 3514795)) (node (lf 4228112411) (lf 1531963) (lf 7046996005) (lf 3440961)) (node (lf 2751766563) (lf 106115691421873) (lf 7315497005) (lf 3391859)))) (node (node (node (node (lf 4630618117) (lf 3473791) (lf 4630618117) (lf 4630618117)) (lf 30239321546787) (lf 1630279) (lf 132507192058031)) (node (node (lf 14027071633) (lf 131956428636256) (lf 14027071633) (lf 14027071633)) (lf 8707709974640019669132) (lf 132506252353737) (lf 208915397443676)) (node (lf 101715094446217) (lf 169328549183524) (lf 123160135155868) (lf 3424537)) (node (lf 35736342749209) (lf 35738356244511) (lf 1071984270166769830) (lf 3244369))) (node (node (node (lf 22541666230281) (lf 94569274638376) (lf 22541666230281) (lf 22541666230281)) (lf 127005875298467) (lf 99135754527523827993837576) (lf 13577312605488510795824)) (node (lf 1946329107) (lf 16040452267) (lf 122610110881943) (lf 140203773386943)) (node (lf 102814874558611) (lf 105015642742935) (lf 140202833862815) (lf 3424553)) (node (lf 123705863954589) (lf 106115691405495) (lf 15638257865) (lf 3408225))) (node (node (node (lf 900803498022609028) (lf 131952938975276) (lf 900803498022609028) (lf 900803498022609028)) (lf 128104984289447) (lf 1925325) (lf 974899)) (node (lf 47832447000599) (lf 62125695672337) (lf 14564384969) (lf 1157564758318907584)) (node (lf 121508719730837) (lf 35737953443865) (lf 123709622460577) (lf 3424567)) (node (lf 1335331) (lf 7084410014100092207262) (lf 7584194667) (lf 3162479))) (node (node (node (lf 1140957193) (lf 131954281152576) (lf 1140957193) (lf 1140957193)) (lf 1417261) (lf 13758931085) (lf 2105561)) (node (lf 18143619768341) (lf 106114751766673) (lf 14967087323) (lf 3227913)) (node (lf 6375858207) (lf 105015911211163) (lf 1603338648525766692) (lf 3547567)) (node (lf 3020234789) (lf 141300197744801) (lf 131957302051020) (lf 3228023))))) (node (node (node (node (node (lf 286739) (lf 3375485) (lf 286739) (lf 286739)) (lf 2751766533) (lf 9445602264933595545776) (lf 69826572574823)) (node (node (lf 5435957257) (lf 131954818023496) (lf 5435957257) (lf 5435957257)) (lf 11068532859376786243596) (lf 53331750395977) (lf 17248887001)) (node (lf 84626873552489231146975240) (lf 132503030800529) (lf 6510321755) (lf 3260687)) (node (lf 14966595743) (lf 103366643761306) (lf 108203214782563847118798886) (lf 3211591))) (node (node (node (lf 13221568645) (lf 102264782405656) (lf 13221568645) (lf 13221568645)) (lf 56628540137507) (lf 14362935495) (lf 1080995317913796782)) (node (lf 1812111379) (lf 7449485359) (lf 1008921229187940496) (lf 2089087)) (node (lf 7969822190145161576584) (lf 1499191) (lf 69825498701915) (lf 3244315)) (node (lf 53328528777241) (lf 69823350956079) (lf 7047274537) (lf 3424599))) (node (node (node (lf 9740205152083120300036) (lf 117659019165736) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 1035927981531652258) (lf 128107668906183) (lf 141303419363505)) (node (lf 86321931657363) (lf 1450033) (lf 118761685827734) (lf 140203706269886)) (node (lf 981886983952629915) (lf 104465886920854) (lf 1144037465621479582) (lf 3457325)) (node (lf 106113677893785) (lf 106115691372703) (lf 132506789159081) (lf 3391845))) (node (node (node (lf 9887797121270329483268) (lf 117659958689846) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 8560118005452542083208) (lf 7315529805) (lf 811059)) (node (lf 118207768879251) (lf 91880723694654925561987088) (lf 15101272217) (lf 3285391)) (node (lf 8117414155484147122316) (lf 12416639145) (lf 9445746397716005126304) (lf 3391803)) (node (lf 6644129827) (lf 35738356228145) (lf 925805) (lf 3375473)))) (node (node (node (node (lf 1335443) (lf 3473789) (lf 1335443) (lf 1335443)) (lf 95119098552483) (lf 9445602263833815416992) (lf 69826438291503)) (node (node (lf 10805715085) (lf 1884262) (lf 10805715085) (lf 10805715085)) (lf 103915460059301) (lf 53331750363153) (lf 1007723)) (node (lf 84628054252200188107210760) (lf 8855301943827497320592) (lf 53332555702301) (lf 3178773)) (node (lf 12819095703) (lf 103916399599773) (lf 131407277777095) (lf 3457353))) (node (node (node (lf 13221666949) (lf 123155503644696) (lf 13221666949) (lf 13221666949)) (lf 10847144912193109418018) (lf 40136939708425) (lf 1974385)) (node (lf 10134659219) (lf 7449468967) (lf 1761367) (lf 14093884496544902398014)) (node (lf 32437539397651) (lf 93696104730989123407855654) (lf 69825364451415) (lf 3522845)) (node (lf 35736342700049) (lf 69823216705591) (lf 7584161865) (lf 3359067))) (node (node (node (lf 110511187370117) (lf 139649252048936) (lf 110511187370117) (lf 110511187370117)) (lf 89464347826477860678582308) (lf 7969930299079227113608) (lf 8892402629997261095088)) (node (lf 85771907383428) (lf 62125695688745) (lf 53332287348809) (lf 141304358904033)) (node (lf 51129505521677) (lf 3825655833) (lf 12986944728738600517712) (lf 3391797)) (node (lf 123708011454621) (lf 105015911309487) (lf 7449976939) (lf 3539301))) (node (node (node (lf 112711552966797) (lf 139650191573046) (lf 112711552966797) (lf 112711552966797)) (lf 10994736874783114616866) (lf 5167947789) (lf 8523800663)) (node (lf 100615985488019) (lf 132503030849709) (lf 6376104027) (lf 3416479)) (node (lf 4228128799) (lf 12953526425) (lf 876643) (lf 3350935)) (node (lf 93469629776035) (lf 1441187619047604256) (lf 62129722466349) (lf 3482023)))) (node (node (node (node (lf 1409359877) (lf 3383707) (lf 1409359877) (lf 1409359877)) (lf 94569074278532) (lf 1459208065542299652) (lf 132507192090855)) (node (node (lf 11879456905) (lf 126458199326806) (lf 11879456905) (lf 11879456905)) (lf 130303739076749) (lf 132505178579145) (lf 8523833435)) (node (lf 101715631349911) (lf 417811) (lf 123709890977949) (lf 3277079)) (node (lf 18144022470681) (lf 1564735) (lf 130857454854342) (lf 3244363))) (node (node (node (lf 22541666164741) (lf 92369446043676) (lf 22541666164741) (lf 22541666164741)) (lf 127005338443943) (lf 48933166948361) (lf 13577312605488510992464)) (node (lf 1220629) (lf 16040468655) (lf 103367511432038939215052822) (lf 141304358887647)) (node (lf 87421711769747) (lf 105015777091751) (lf 140202833862875) (lf 3309863)) (node (lf 87046200935750735069642768) (lf 69823216672799) (lf 16175145191) (lf 3211615))) (node (node (node (lf 110512261177481) (lf 117659287601196) (lf 110512261177481) (lf 110512261177481)) (lf 89464347826477860678565896) (lf 8560262142083443753096) (lf 1007735)) (node (lf 47830433718291) (lf 62125695672361) (lf 123709622509769) (lf 17248952513)) (node (lf 88521223397517) (lf 4362543145) (lf 12986944727638820388896) (lf 3522869)) (node (lf 123708011454609) (lf 140200551866527) (lf 16040943787) (lf 3457383))) (node (node (node (lf 1433759) (lf 117660629778496) (lf 1433759) (lf 1433759)) (lf 129205167038635) (lf 15906513101) (lf 7986667575)) (node (lf 963857191877664914) (lf 106114751766697) (lf 6376087579) (lf 3547567)) (node (lf 6375596059) (lf 11585104751532957909034) (lf 7315431461) (lf 3473729)) (node (lf 2751766563) (lf 141300197744829) (lf 7315497005) (lf 3424627)))) (node (node (node (node (lf 2483200005) (lf 3506559) (lf 2483200005) (lf 2483200005)) (lf 56627600613411) (lf 56630687899719) (lf 140203907735727)) (node (node (lf 14027202705) (lf 139653010145376) (lf 14027202705) (lf 14027202705)) (lf 8707709976289488437388) (lf 123709085524113) (lf 25502367852)) (node (lf 119307817394313) (lf 169328549183508) (lf 121510666272924) (lf 3473689)) (node (lf 53328528793625) (lf 69823350956091) (lf 130857387475110) (lf 3227987))) (node (node (node (lf 40133852274697) (lf 100066832859176) (lf 40133852274697) (lf 40133852274697)) (lf 127005875364007) (lf 99135754527527676485877768) (lf 13577312604388730732592)) (node (lf 1946361877) (lf 12819226791) (lf 119311441649815) (lf 140754603065566)) (node (lf 120409073885339) (lf 104465954168998) (lf 140202699612375) (lf 3457321)) (node (lf 106113677910169) (lf 106115691405487) (lf 15638257833) (lf 3490145))) (node (node (node (lf 900812294115631236) (lf 102266795671606) (lf 900812294115631236) (lf 900812294115631236)) (lf 101716168335497) (lf 1925339) (lf 1007715)) (node (lf 47830836371475) (lf 35737416572945) (lf 119311441666201) (lf 3162371)) (node (lf 6936696433977169445004) (lf 106115288719529) (lf 141302345375905) (lf 3473719)) (node (lf 2617548835) (lf 9371810785588751483038) (lf 7584194667) (lf 3211631))) (node (node (node (lf 3288473613) (lf 139650862661696) (lf 3288473613) (lf 3288473613)) (lf 59926672416811) (lf 15906611405) (lf 2105529)) (node (lf 48929945346069) (lf 132504104607917) (lf 14832853147) (lf 3178765)) (node (lf 86441664369572614550798358) (lf 855787295844155546) (lf 1603340847549022244) (lf 3178821)) (node (lf 24741763391493) (lf 106115557171377) (lf 130307833036972) (lf 3252619))))) (node (node (node (node (node (lf 141839281831940) (lf 3391869) (lf 141839281831940) (lf 141839281831940)) (lf 3020201989) (lf 9445602264933595545760) (lf 62129856897071)) (node (node (lf 3288604689) (lf 139651399532616) (lf 3288604689) (lf 3288604689)) (lf 97318390292645) (lf 62127843418185) (lf 15638143161)) (node (lf 84628054144109948558278664) (lf 132504104607889) (lf 53332555816989) (lf 3293455)) (node (lf 10671579287) (lf 104466155389082) (lf 108203214755541699262988326) (lf 3342663))) (node (node (node (lf 10000375941) (lf 105563317338136) (lf 10000375941) (lf 10000375941)) (lf 56628540203047) (lf 15436677319) (lf 1144046262788374702)) (node (lf 1812127763) (lf 3154468903) (lf 6107619411) (lf 69826438225983)) (node (lf 7969822190145161560200) (lf 34638307581975) (lf 69825498701911) (lf 3277083)) (node (lf 35736342732817) (lf 69823350956063) (lf 62129454243913) (lf 3473751))) (node (node (node (lf 92918464454789) (lf 123156577386536) (lf 92918464454789) (lf 92918464454789)) (lf 1384489) (lf 119310502125705) (lf 141303419314353)) (node (lf 86321931657349) (lf 35737416622125) (lf 999917878962077846) (lf 17249067249)) (node (lf 981886983952621714) (lf 1515577) (lf 1144036915530088606) (lf 3522861)) (node (lf 123705863938201) (lf 140200686117047) (lf 15638012073) (lf 3424613))) (node (node (node (lf 95117487743109) (lf 123157516910646) (lf 95117487743109) (lf 95117487743109)) (lf 8560118009301034123400) (lf 5436448781) (lf 679987)) (node (lf 100615985504407) (lf 91882494582086001678942224) (lf 14564270233) (lf 3293443)) (node (lf 8117414157133615890572) (lf 12416639129) (lf 9445746397715736690848) (lf 3440955)) (node (lf 11208532131) (lf 35738356162593) (lf 7584194605) (lf 3408241)))) (node (node (node (node (lf 10872832132) (lf 3506557) (lf 10872832132) (lf 10872832132)) (lf 95119098552453) (lf 1613893) (lf 13503521126143666995246)) (node (node (lf 11879456909) (lf 1966192) (lf 11879456909) (lf 11879456909)) (lf 130303739125925) (lf 62127843385361) (lf 1007707)) (node (lf 84628054252200188107194376) (lf 450611) (lf 6510321693) (lf 3227925)) (node (lf 14966579351) (lf 106115557073053) (lf 131407277777063) (lf 3490121))) (node (node (node (lf 13221798021) (lf 126454038577176) (lf 13221798021) (lf 13221798021)) (lf 100616656707747) (lf 44535120453641) (lf 62129856946225)) (node (lf 10403094675) (lf 7449600047) (lf 103367511432038939215151174) (lf 14093884496544365527102)) (node (lf 50031738724379) (lf 93696104730989123407855638) (lf 52232909938719) (lf 3440927)) (node (lf 53328528744465) (lf 69823216705583) (lf 7584161833) (lf 3490139))) (node (node (node (lf 110512261111941) (lf 105564659515436) (lf 110512261111941) (lf 110512261111941)) (lf 89464347790445215167578120) (lf 8560226109437932765320) (lf 9445818464107209818288)) (node (lf 85772108734596) (lf 62126769446959) (lf 53332287348761) (lf 141304358904001)) (node (lf 10478164982626875818004) (lf 35737953558569) (lf 12986944728738600517664) (lf 3424565)) (node (lf 106113677861009) (lf 105015911309471) (lf 7315742763) (lf 3359079))) (node (node (node (lf 148437157003280) (lf 1523770) (lf 148437157003280) (lf 148437157003280)) (lf 10994736881380318601250) (lf 7315628109) (lf 8523800631)) (node (lf 118209782145171) (lf 106114751783081) (lf 6241869907) (lf 3449251)) (node (lf 6375612447) (lf 12416524441) (lf 811043) (lf 3375425)) (node (lf 1351717) (lf 1441187618644951072) (lf 893005) (lf 3539313)))) (node (node (node (node (lf 2483101701) (lf 3408255) (lf 2483101701) (lf 2483101701)) (lf 94569275629700) (lf 13691846853) (lf 140203907735787)) (node (node (lf 14026940553) (lf 131955757547606) (lf 14026940553) (lf 14026940553)) (lf 6936768500368374268044) (lf 132506252353741) (lf 8523833403)) (node (lf 119307817394327) (lf 3959873587) (lf 123709890863261) (lf 3375385)) (node (lf 35736342749213) (lf 35738356244535) (lf 130857454854310) (lf 3260747))) (node (node (node (lf 40133852209157) (lf 1277980) (lf 40133852209157) (lf 40133852209157)) (lf 127005875314855) (lf 99135754527527676485877828) (lf 13577312605488510992432)) (node (lf 15944596496403) (lf 11745452199) (lf 103367511432038389123694614) (lf 141304358887615)) (node (lf 102815008792731) (lf 105015777091735) (lf 140202833862871) (lf 3375401)) (node (lf 88521357631641) (lf 96114251527134608856825886) (lf 132506789404873) (lf 3318163))) (node (node (node (lf 110512261243017) (lf 123156845821996) (lf 110512261243017) (lf 110512261243017)) (lf 92919941079177) (lf 181426532859980) (lf 974947)) (node (lf 30238650343447) (lf 35737416605713) (lf 15101272279) (lf 17248821441)) (node (lf 121506840682651) (lf 4362543129) (lf 123710025179297) (lf 3359031)) (node (lf 8265006124671624773776) (lf 140200551833775) (lf 130857723322538) (lf 3506535))) (node (node (node (lf 11678236816) (lf 123158187999296) (lf 11678236816) (lf 11678236816)) (lf 1053937981860438178) (lf 14832738501) (lf 13798732086115580952630)) (node (lf 963870386419851410) (lf 97318390276241) (lf 6107586587) (lf 3383707)) (node (lf 4228112407) (lf 11585104751532957909018) (lf 1603340847951921220) (lf 3506497)) (node (lf 3020202019) (lf 106115691389089) (lf 132507057873069) (lf 3506547)))) (node (node (node (node (lf 4630683653) (lf 3539327) (lf 4630683653) (lf 4630683653)) (lf 30239724216359) (lf 179226167279687) (lf 140203773485287)) (node (node (lf 7674638256168252833928) (lf 131956831289446) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1433647) (lf 132505178546321) (lf 25502367836)) (node (lf 6789122479188201341064) (lf 1387139474911428628) (lf 123160135041180) (lf 3490073)) (node (lf 53330676293663) (lf 35738356211759) (lf 1908841) (lf 3277139))) (node (node (node (lf 40134926016521) (lf 105564391079976) (lf 40134926016521) (lf 40134926016521)) (lf 819750800968704162) (lf 119310502125765) (lf 141303419363565)) (node (lf 1677893637) (lf 16040452263) (lf 122609976533143) (lf 140754603065534)) (node (lf 102815008776339) (lf 104465954168982) (lf 140202699612319) (lf 3522857)) (node (lf 123705863954585) (lf 106115691405471) (lf 128108608430249) (lf 3514795))) (node (node (node (lf 900812294652502148) (lf 105565330604086) (lf 900812294652502148) (lf 900812294652502148)) (lf 6789194545579406164104) (lf 15705260236) (lf 1007699)) (node (lf 47832446984211) (lf 62126769446953) (lf 14564384921) (lf 3195139)) (node (lf 8117288054694580748428) (lf 106115288719513) (lf 9445746397716005191888) (lf 3506487)) (node (lf 2885984291) (lf 9371810785588483047582) (lf 893035) (lf 3285391))) (node (node (node (lf 5435957261) (lf 1638472) (lf 5435957261) (lf 5435957261)) (lf 11068262641749675245580) (lf 14832738445) (lf 1908953)) (node (lf 18143619751945) (lf 132503030833297) (lf 14967070875) (lf 3162383)) (node (lf 10805829787) (lf 104466222637226) (lf 1603340847951675428) (lf 3195205)) (node (lf 3020234789) (lf 141300197728433) (lf 1957999) (lf 3449251))))) (node (node (node (node (node (lf 1204357) (lf 3416479) (lf 1204357) (lf 1204357)) (lf 368677) (lf 9445602264933595480224) (lf 69826572574767)) (node (node (lf 5436219409) (lf 1753174) (lf 5436219409) (lf 5436219409)) (lf 103915728511147) (lf 62128917192781) (lf 140753059381432)) (node (lf 84628054252200188107210772) (lf 7084346957107568115856) (lf 6241869853) (lf 3326223)) (node (lf 12819095707) (lf 106115557187757) (lf 108203214782563847118569510) (lf 3408201))) (node (node (node (lf 13221601413) (lf 1245208) (lf 13221601413) (lf 13221601413)) (lf 10846928735012546469922) (lf 15436792007) (lf 1144046262788341934)) (node (lf 5570256915) (lf 7449468971) (lf 5839151123) (lf 14093884496544902529118)) (node (lf 1269787) (lf 65425170161703) (lf 53332690001951) (lf 3326235)) (node (lf 53328528777233) (lf 34638576148527) (lf 62129454243881) (lf 3490135))) (node (node (node (lf 110510650499205) (lf 126455112319016) (lf 110510650499205) (lf 110510650499205)) (lf 26940786663461) (lf 128106595147913) (lf 9445818464107210014928)) (node (lf 85772108734610) (lf 62125695688749) (lf 122060220711062) (lf 17249067233)) (node (lf 1286173) (lf 4362543159) (lf 1843297) (lf 3178801)) (node (lf 106113677893777) (lf 140200686117039) (lf 1080992019110232232) (lf 3457381))) (node (node (node (lf 95118293082253) (lf 126456051843126) (lf 95118293082253) (lf 95118293082253)) (lf 8560118009301034107016) (lf 6241755205) (lf 13651140118577370775602)) (node (lf 118208171548823) (lf 97318524526761) (lf 1008925627905540248) (lf 3326211)) (node (lf 1302559) (lf 106115288604825) (lf 9445746396616225063072) (lf 3522875)) (node (lf 11476967587) (lf 1441187619047669808) (lf 7584194637) (lf 3441009)))) (node (node (node (node (lf 1089541) (lf 3539325) (lf 1089541) (lf 1089541)) (lf 94569275629730) (lf 5167980613) (lf 13503584177088541573166)) (node (node (lf 14026940557) (lf 2080894) (lf 14026940557) (lf 14026940557)) (lf 130304007577765) (lf 62128917192721) (lf 1007675)) (node (lf 119307280507029) (lf 483379) (lf 6241755165) (lf 3211543)) (node (lf 14966841503) (lf 103916332482716) (lf 128108608413863) (lf 3162443))) (node (node (node (lf 7231862348606289805445) (lf 131951596797976) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 127004935774371) (lf 48933703852101) (lf 62129856913457)) (node (lf 10403111059) (lf 11879702695) (lf 103367511432038939215151126) (lf 14093884494345342271550)) (node (lf 32437673615379) (lf 93696104703966975552176150) (lf 69825364418591) (lf 3178785)) (node (lf 53330676293657) (lf 69823216705567) (lf 7047028777) (lf 3244381))) (node (node (node (lf 92919001391241) (lf 109962706092076) (lf 92919001391241) (lf 92919001391241)) (lf 89464347826474012186542088) (lf 8560262138234951729288) (lf 9445818464106941382832)) (node (lf 1237015) (lf 35737416605737) (lf 48934106505241) (lf 141304358772929)) (node (lf 10478164982626875768844) (lf 35737953558553) (lf 12986944728738600452128) (lf 3473717)) (node (lf 123705863905425) (lf 140200551866551) (lf 7449960491) (lf 3408231))) (node (node (node (lf 1302673) (lf 117660227125306) (lf 1302673) (lf 1302673)) (lf 102816082665643) (lf 14027432133) (lf 7986798679)) (node (lf 118209782210711) (lf 132503030849705) (lf 6241869851) (lf 3482023)) (node (lf 2080595991) (lf 864792845495894168) (lf 7181492323) (lf 3408193)) (node (lf 24741763391523) (lf 106115691421881) (lf 892973) (lf 3359091)))) (node (node (node (node (lf 1409392645) (lf 3441023) (lf 1409392645) (lf 1409392645)) (lf 1368103) (lf 13691822212) (lf 140203907735783)) (node (node (lf 11879587985) (lf 139652339056726) (lf 11879587985) (lf 11879587985)) (lf 8707709976289488486540) (lf 132505178579089) (lf 8255266875)) (node (lf 119307280507017) (lf 3825508373) (lf 123160135155916) (lf 3408153)) (node (lf 53328528793629) (lf 35738356244527) (lf 127558852591782) (lf 3342667))) (node (node (node (lf 40134925950981) (lf 117658213859356) (lf 40134925950981) (lf 40134925950981)) (lf 127005338427555) (lf 99135754491495030974873608) (lf 111225344864161882050265136)) (node (lf 1677893651) (lf 12819226795) (lf 122610110881991) (lf 141304358756543)) (node (lf 120407194837147) (lf 101717107859607) (lf 123710025162911) (lf 3408169)) (node (lf 106113677910173) (lf 96114251522628260181950494) (lf 132506789404841) (lf 3375457))) (node (node (node (lf 756688309946753156) (lf 126455380754476) (lf 756688309946753156) (lf 756688309946753156)) (lf 97318121824393) (lf 1794253) (lf 974931)) (node (lf 47830836387863) (lf 62126769446957) (lf 123709622509721) (lf 141303419248833)) (node (lf 86322065875085) (lf 3825541145) (lf 141302345490641) (lf 3408183)) (node (lf 8265006124671624741008) (lf 140200551833759) (lf 1941613) (lf 3539303))) (node (node (node (lf 1187857) (lf 126456722931776) (lf 1187857) (lf 1187857)) (lf 1053944579064422562) (lf 15906480325) (lf 2105577)) (node (lf 1253401) (lf 132503030833321) (lf 104576584825608357357961242) (lf 3178761)) (node (lf 6375596055) (lf 11585104749883086422042) (lf 1603340847951921188) (lf 3522881)) (node (lf 303139) (lf 141300197744817) (lf 132507057627309) (lf 3539315)))) (node (node (node (node (lf 10000343173) (lf 92369177608216) (lf 10000343173) (lf 10000343173)) (lf 56628003282983) (lf 179227241136199) (lf 140203773452463)) (node (node (lf 1204243) (lf 139653412798566) (lf 1204243) (lf 1204243)) (lf 3288719399) (lf 132506252353681) (lf 208915397443676)) (node (lf 7969822190145161576596) (lf 169328146415636) (lf 1826911) (lf 3522841)) (node (lf 18143888220177) (lf 35738356211743) (lf 7584161895) (lf 3359063))) (node (node (node (lf 40134926082057) (lf 109962437656616) (lf 40134926082057) (lf 40134926082057)) (lf 1035923583082487970) (lf 119311039013063) (lf 132507192107217)) (node (lf 1946329093) (lf 16040583343) (lf 122060287959238) (lf 140754602934462)) (node (lf 120409073868947) (lf 101167352037526) (lf 140202699579551) (lf 3195179)) (node (lf 123708011454623) (lf 140200686117051) (lf 16175145161) (lf 3539297))) (node (node (node (lf 42334217805837) (lf 109963377180726) (lf 42334217805837) (lf 42334217805837)) (lf 8560118009301034123428) (lf 5436448837) (lf 1007667)) (node (lf 10256632915856673923090) (lf 62125695639569) (lf 15101272265) (lf 3227907)) (node (lf 8117414157133615939732) (lf 12953526455) (lf 8302034753247350751392) (lf 3522871)) (node (lf 6644080675) (lf 9371806279240076607646) (lf 7315742765) (lf 3309935))) (node (node (node (lf 2214731785) (lf 123158724870216) (lf 2214731785) (lf 2214731785)) (lf 11068532859376786292772) (lf 8707854109071898083468) (lf 1908921)) (node (lf 31338296188949) (lf 106114751733905) (lf 122060556427418) (lf 3211535)) (node (lf 10805829783) (lf 104466222637210) (lf 1892455) (lf 3227973)) (node (lf 2751766533) (lf 141300197695649) (lf 62129856929895) (lf 3187075))))))
set_option maxRecDepth 524288 in
private def p2296142 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x28d6187831e9467129429084ac94631a243554a2f8e5225fc0e081648db71ffc36d80048eff1fec3bf4a2d853e0caa515c2350b2a1ad419d4a2981b20422513c23504ca11142cb4a25819e12c237cc7fb0df1288e27285c500aa114a510c6170b25250e1ad8942943f0c3405d8a0e943b227c338886a9437225c339886a943313542604a17918e1cd250ac6d90d0d284e3478a118a1a1a723cbc79708a9283e18d8a0d91f6040a505c2010b5a094a504c36f0d0d277e2b485a31366277c2bb47c3900e1f0a503c10d140b23ec18d4a03861a0cba500c33d04b60d0a21dc48b087524f619f833d057624f24ffc65f0cc61a7c4fec7c70aed27ee27285c513f3015422749f78b7e137c34349f5861a0c624f9c0d501a222fa4f8c20113df0c3418e493986aa0c8239dc9390e7527b634d89eb921a18ea4f4c22d122d279e06c867306590dee09a837a93ab106c2c2494985f20ba403a42e385c622a6454806c8f8f25243e3494189a2275238ec9410e391c7e2f1869a8e331ff438c46f38de61c7a37fc6ff00d91d5647d810c8deb1d5437a876d07d127962b485808ddf1bbc39d49e3846a0cea460c2530e73230439c49e181da0cfa3c9c79308a9277e498873693bb03a426149db8062094a4e2c0af13892766074833c93af06bc1f449d5834600fc08649d381d227461b0833c939f044412e49cd8b8619424e5c22d06751ec60fd82528f2b1ec4371c4550dc61e524e4c06b0535271e10e83a7065527160c2814493871ef438e49c191821c62376c74d0e9e1bb437788090f8e26fe34f865b0aed26f618788ea91df06f447749bb81d20cfa4dcc67104420caa4b0c68f075619b44b0869a87bf01c417c83df081123961c6840308160f2447248058d1e0e5434d88d107cd1f0e3e18805136f15dc4dac65b0d3526ce2d18221049526c611085a9049d26be2048539132d1e7e0d789150d351e3e243848f08aa01843c787ff0df50856409879e841f083c0048214935b073417f836708110ede03683b70ed31c0c3ee87689357060c4d4c09700e91c2e00280c10db61ffc38549a78c26164a4d2c0e500e9268e36b81d10acd26860c883e8933f07b418c499d87420f9a47cc8f90ec1204640888130e91266e1778074933308d42cb4997860a0bc403a4995812e0acc03a499381d2253a4c8c6030a4a1ab24c7c30f063126362b485769317109c2de842293131a2434d4987861e0c7c46b869a930b1ff440446af8ba2189415f82b906f91ab635786530d59260e34a83729303196432f86aa92ff019c394497d8cb6197c2bc897b91760c624bcc2bd056609920eac17f03a925de33683ab065925d632f869c8e531ca403a8973826a0f341bf472984de1ca24b8c6030c6525be3c884548e530f2c1be46f18de21ca24b6c3d107a601d24b5c5350d7d25a61388382877b0eec1de49578a4a1aaa0bec17d06fe0e0c0c0895692cf0b9c03a4965879e0cf24b1c36d0b8a256213ec27d0506173413649618d56241c401495f878e0f2403a492184ca079413347cd92421f324aec3b90679256e118807492b313943434957856e01d2487c3ed0e9724ac19046eb8e961bac487495585ee099a4a9c23504c5254630b86bc929f1084261494d8d12252e2f7869a8ab71a3c34e41d58ab6075249bc283126e1a6a4a4c7eb1015251e116833e928b0f1435e43bd877a01d24a1c23107820d024a0c7bd101924fe158893d830201d249dc2ed0462099249cc6ef0e9d1cae379872a926f202c3a1c7eb0e8524d6176807492671f94498c8070f8524be133826503ca084a237c451089e11bc20b414f8a1a053a496c4210b2d1c864008720909b213417982f710f12136426830110b124ae455876e8e7f200439f47c58ffa1f12494c8890d8e223a493c9070f6d24964618734924706240a0492190261f8a48fc107123b1d5440987148c0b18142ff891b80da115437f88010f2124660c686be922f0cec19f818b01e5245646883ec92271dd43ddc7bd0f7524462a687b9900a201c3dc490f8ede0fb2486c8cf0fc9242e48387e291fb23f440847d18ffa1f42484c0e106791d7e379875e920f204c4084905830a02bc07849038a3e1a9a480c8170eb31ff43ac48ff902e1e8e3fe87a291fb204c3b647538de61d4a47dc74b100e1c5a47cc813100523be0e780749103168c44048b3916623dc477840891670f1445947ef8fde199a47bc3010376102247ac06d00861bf43ff86f691e704d41bf48f180ce0a6a383c7850dd301b4374870691df073403a48ed8a1a1532475c1f9063123a6033809c91cf081c18c48e5838e01d2471c1bf03a601d2459c36707920c0403a804f11652386181804f04c9237e186832a91bb0c3c46dc20106312366187869f0636235e458880884ef0c3c18d41e785360a5c0f3827691ab23441f448d387d21a74468c76f119f201c40248cd893e158a465c6710ad207f411085770b0623263e088c790261f32462c76d1187204c3aa48c18ffa1dc245fc00500da1b7440086fe8dc3001436fc6e10dbd22f62bb88bb8e9e22e63f587c6916f0c3418d47778de61dda45ac00508aa1b7c3fd87928a37116c28d48b384ca099c0f2824291631bb43a648af8d1e1a6a456c49f0606193a455c8070e9522a637e87ff0e8d229e0e481b900e922962db823504c9228e11286050b05) (ReplayFast.packedGroup 6 0x8f25a6c6d10932137c2b34b4b86ea0294393c37306ea173409887270f2d2a9636384d515492d262f482d313d92d1e09481930299181631d8635091e121c3024b458842164c2cb8ad9057a116c3124b438f1220225a0c35f14be101259fc5fd0c8d2cf643f842111212ca658f8b28967715ac56e4b398a3e28c20b4c39902d20fa259bc50d10692cd615582a3049505a60b4837496670a8c22a422b8456093a598c6090b01271e18a89c687530c5406a83a8965f19842c24b2d8c2a1aea595c7930ada1b82594cb27123606641d283e8964f0b241d183e6964b08e42ca4b2385b6246a590c31513712c7e16d81ab07d91e563ca85108f630f1419e416f82de0dd20f9c56d03e500ce01987b095630cac558832c963b06ac37242038066080c1294b1b80d611fa1d4c3a906592c6628f86aa962f0b441294b1587261af2589c3b307621bfa588c7f90f2507ce0f98576961f0b241cb83e696031a542948b00961b1a541d686070d512c2e0f083769613002c0794b07842e0cea582c5b1148d2c0e30186690d4d17662ec856b0aed2c061d786aa95ff092c10b859495fb242c31a4afb92560c6257cc3930bfa1af257bc35f15eb102c20283c312912bce25d833e95e309dc1cd8aec95df1cec12946eb8dd609da576c92b07d12b6656c84c295d710642fe859295d31e743a74ae787460e943724ae58ad2168c2bb4ae3887215e4570c9310f0d2b7e34a839b12ad2b760fe857695b7085438a4933926618d256cc0ef0a8612fa56bc69512ad2b562c98597057a1892569c6a711fe12b24abc66b12ad2b4633486030d512b3e33882210b462b2a566c5af049d2b2e2b48584959317f42ca4ac78b721652562c5230a52246a561c03f0b62094a560c4210b72164a38dc71b02192afe336821d0c0e0cac55ec9010d512aee3b788ab11d51e2e03687df0c191c6e3c5871a9573173c55bc0050e8209aa55ac2cf07cd2ac610e8ab0956713cc36f426984d222fa558c21913e507be10c81ef049d2abe383841e955b0b5c31d434f869a0d3c40f49c19382043253ac06f061129c60fe825294a719b41954987830a02bc07a496f8716019c14a48f1859a176c48d4833871623c230ec61d0ba9204e1dc838706ba10045298948900f0bcc1b3840090030c343f5831b0fff22ac3ab47fd879e0e123fdc051093a02723fcc31106261b823fbc135079a0e023fac3cf06f91fce022809c85d30e1c17482f906f51c062b587ee8dc7148c29287970dc61c04373856d0fdd0dee1de837b00e91fc610088328fd70c34196413f827e00323f4c6e10bda1e4a3ecc2970fa717d422e47bd84e611723dac6cd14e91ca61c587288ed71a3c4c3463d857e18f2373c76b0dcd1c9e3b5872680db1ed403640058f6a001233ac7fb0ce912a63fd84a88e631fec39847118ff61c42386c7fb0e191eb6400896e8dbb200436e477d90021df237ec7ff0df91e063ff87d88ef31ffc3c0473d8ef21cf23a2c7790e891cb63fe872c8f131ff43c44709900e1c223b1c8070ec51c163de87048f4f1ef43d3478d8f7a1e323d5c7eb0fd11e763f587d28f171fac3c544f7902613da054c813015119d63fc86748ccf1fd4333479b8fee199a396c7f30ccd1c263f8866689ef1eac27b47058f5a13da254c79b09511c063ce84a882f71cb40bd40a98e1202a2036c70500d91bf637e806c8dcb1c0403640058dca0012373c6e7000918f635a85d10c7a1892517c38b145d1da616e876894770d845384a1f8696287a1efc06f07bd25fe1c5897e9197168c46548a38ce2228a47bc36711ed28e62e18a3883ab02640ea4977862a25da49dc35b127516de2db8a3a93ef1b444fb4a4185722902555c3c50d9a1022554c603154f15a42c146cf878a1b3c2044aa58a6a1582551c4210b2527e621089f88e071c0c0364aa186260c440ff86e090df036443746dd8dba001254fc221049d2a7606784c29537046404e47678ef21d9a54cc3750e921d864098760927f025c49f4a978cc615da474c0ed06791fbe40987ee8fb70bf417580748f2309c41be472380a223a236fc131000a1b7c391445588aa18343c888010fb52a5615f807495270de414a4a918a3e12fa547c0ef0679238e19d823111c52a3627c86be88fb11ec23e82969517235c1904a89841a0972543c38b04e60df2542c6150d792a06100881e94eb0e245408a74950714bc295891a95030efc1c488f3132d29fe36686170c911cbe03686fd0ffe1cba3eec6890d391da616582df076b0ed43b4806c8e071f743814a7d88f6145a53dc30d137129e627d837e91d312744744a7780ce056a53ac3bf080d29ce2da86170c9d038e07184c094e30cf419d80e512b529be52f833a94db08c419d474d8d121d32535c64f0ca211ec2e8845c94d3070c0e8851894cf00a40654a6580aa048a481c5fd1205298e1c980cf06812986062812494bf0f0c1e0807494bb27fc376831894b70c344754a598a6a12fa52bc95f0a721b0252ac2ff1269294e072833c94a30f541eb8074949f03a40914a4d81660c6a28dc4590a35292e17f80749493116c28b4a47891218ea28ec2330c3e165228cc51d08ae14624c2c6170d751d363a689850d39291620684529487033c28f84c09483174c13a4a3f841609c414a4a3d841608bc13881ea947708cc30c859494730c0c51bc05304c9)) (q (ReplayFast.packedGroup 6 0x283417a8a3d04be09940108053001a03b42114a0d819e0e4463286250da2190c1328031106a31846338827034628344384c67905621d40d08a0c98cb116c2e98383015e0502222c33f0976111448b826304ca001c00582f50425317e1b88235067616ec2ca82bf067e062c03a8a2b0c7a0f6c36a86d307e60fdc31282650ba6022414b883518be318e1878c61063e22c44048a1298c302ec4134c5f9056215444c80bb0bca1daa62ec1a918b71a24286891098b31a245084c5786aa0fa262ac2350b761652222c4450845314e16e835307cd2d0632e86a695a7106c33584cb0a4a2d0432d866115a52a6654c8318856f0adc15d81ea98a31b341e28402989f080418980b70639313634585dd0d352cae2b58b2a98970d9c17f82ed14be01d4624c0e50681311e4fe894c980f141c6034c45840e17bc18c865f0d35310e36d877b0825310630f83c70d79254e1b08952987f0d840728122987b04940bf812098770a8c14f8582987307dc10487f90dba30de05c831a986b0c643318578986707dc3704c2f838e30ba618c2f7139130be0db807497c70f14202840317c62652616c5350d961aea615c6170d76063c35e4083810601fc2a84137826e13fa52bc305132e190452b4c298eae230c467876d07d223c61ce839f0dd21bf43a388f10a0614245ea879705ca309e34585e10d3523c637e87470d3a1a84345868d11e2246c2f982e4984b06bc1f64c2385fe0bb41b486c912be10144d586be95fb167c57e4c218daa072c2054b39920e2ce260fc30d0cda1a2406c89e710021d5c3ac80bb119e205c4c4869d14621aa4275846d0b961e5247eca3111fa275a60ec2e111e3179c4784c1b86d21b543434a0b8fda1cf45054c19843a086445f4c17831a03c260ac4190985304e33880d9099e106c60884b10cca19841978b6f0b09304633887a90f4a1d7c3ce832f0cc61612607c5b31441015e26f86d109321124228802300ae02440498b4d0aca13e453549278d56249c2a643318d5224041984b718bc62dc257ecad10c062bf25fcc221074219b41a688df0eae22ac5c84247861a0d343bb87530ebe091c1f34abd8cda165c2c982170bfa2af446f4ae18aea2b8421a4a338d1a28cc5fc869c981b170436986869817178c4c44c098a06301e346869c980b14242f386a098071a7434d846d0a061e4a123c32b048e0c62600c6890eae1d6446788170d3a15245184bfd8c7627ac4f687ed0a061424345877717f92ffe3388221136210ac2c24bfd87ce0fb45c0839d0362246a5fdc2db03620fb25fcc8cf0f411486293852112352fde1e289450b1a0cea5fac2d313d52fce2fe8b56941b0d54506893897e30d5405d81a10eaa24e25f7c93906322fb605e87f897d71bfc37286dd17d31fe405b831a97cf178c1008a0b0e6e22ac4988a97952e0c624c6c5e3040226325f2c64112892f8e0bf833c975b071c0db8a5f175927ae4f586a097c316ec4cc49af878a1afc2aa89ae97bf0f145eec6bf09720cf25edc7c517b320244c44bd7816604924bec353040215f44be8b5897a7176c5e94bd5859a23c448d8bd38d161a6a5e8c6070c02246a550c32115420c6a488c9110d39298e3bb86f307d2298c0854bcf803e00a41314bcd891216944b843db8d6a0afc1ed4bcb8bc616ac4f647b98f721a825e4c6990f72152a5e3c595067e0cec15f80e507b527962cf86690c062792554c59f15512f162d682dd16bd2f0e100857c978303a45dfc33d0d6e13025dec5010d392eee2928527076d2ee64c483a111a92ede3018b5e976b111c0e68122976708e41a14b87970e12ca5d8c56916b52ebe40a88cf13112eb64a48402975712242a8491f923e1faa5cacb9513ad2e6e3ae87590f4e205c5cd4913922615425d4c42709b21092030c6fd0df601825d3c4bb0b2d2e8e3488ba2974b10443fc4ba38d26246a557c525158a2abc2078434974312b43308580973f1a4c3534b9d81b213344f38665095d250605d894095cb08045724b9b895e19744ab4b99883212ca502ca05020d2e5e20d8580972b24ac18d4b938bca18d25c8c30d11b51f363e68580968316043ea87d10f4e205c25680cd8cba2d5a063c0c7000e033249ac36917222d0452f81b7126a100a5c8c1c7171f0bfc205491d865e24740844ac385a62b0a5c6c73b15852e2e103832097131fbc3a44adb895e2b6c0834b878f4e1f525c2c35905ba2b0a460c8c107d92e0e1c2837d071205025c0c39f16ff06741f440cb824604840e080ca96fb0aec15e86bc938302f448783ed002a27025bbc2b516ed2dee104831c96f304e41bf4b7783d209d24cdc3031335238e471840896eb0c341d0832c96e7135452c4b71926615d2383c5830b02087c383841c96df1e743ad4b6d86ba297c19d833d0476269259dc5df16752dae25284a711692da625884b3094e1b84296c7930a5a1b9206bc0d701a622fa5b3c1fd05a617944ef4b65922a1a820f7c35103dd2d8e1c6840a92171a9c485863296c30d4433882210b0617f458a832a96bf2624486c90d0c692d7617d838d080d2d6e5a885ef16b322e4405869a96af19ac29286a696ab1a6c5a9c90d0c652bae2f1820105a31a6c46b831884a319ac10a8907095a2bac35341fb86be0cf20f7c03f0b5219c411089b103de0cbc12881fb05a227ca5a8c5ef15b92d3e2cb8593057a) (q (ReplayFast.packedGroup 6 0x20964ad882481df03bc67248e38d121a9a25cc6490c9e11cc04c84a281df0d1402689af18f2170418086d30d0e03bc26a88e30846297c5f08c23093e320c19f40ef8b820c04369868709ce12e452584bb184603bc5f084090676320c118809900e9308e18083c114be0ce41328597012a1944640864e94970cfc63184c68973170418086d30d0e12e425b894303f60cfc5f083c314be320c2a18095092e026422d8267081618a432482910bf526be4138c89135e0d14637804d149617041808c9f0d0e321c66a84e71846109464286510c9e337c1e286bf097207ea66fccdf0486097c13282910042084a66fc06f001624840788091098e1ae42044c858602025404c826512422aac1214a4b99be22324d7cce519be209c6378345135e32141e28cbd0676238c52582590d0d26be1a285c10d0e26bc6464ce59912209a671c8c90b0133861e786bc8ccf12c43d3866694970f1435f85550a72292c3674cdf809a21f42f18c6f104e0d146448c8d197a0f1435f833d031a01d417f88e31942222441a8cdd89a212246674cdb87261afa66cc207063d335e2c586ba99ab288430b842319a712dc35d4c518ca61a6a611c5c11846314464f840b190e0264048864f04ca248430b82428f9b1f343194825904a2082668c51f0a9d333628681a9199931be6378826997f32fc34d4ccf83461434666c7b90aa5332e05787fc997b08c41ea833a997719bc2f185690b0a1f3c3ea88cf0f4e1a6c32e84b09973178c5ac8c9a994f097c010826498cb0bd40228a6f841a099a026cc79009a209c2e2834506aa319465c8991194e21d434383c509b229ba65ccc8b197a226a653c9910d9221d2632c345104e01342e28c650d0e31bc4474c65809a223c4138c6518df1b246444c6589b2151c413834518f229bc1e28c8894df171435f833b067a1af45be8235031a01d421380f30a82014c003845708b6105c311849d0899264626f86c70d0d0136413804d191903362cf8603197101364138c89019a01341a283e1192229bc1fb8cc7132129be19d823514dd033641380cd191102be0578c6e819b0d1463286a3009a329c65d823506760334664c2ff14bd32ee4468a6f998e222a066c3450d46329c2e2868709b213245138a6f042e221c44680cd1115329e653833b1472297a653c301144e17141188c83093a297c03a81fb02fe1022632c345194e1a8c41385c5199222244fb84df18361a1c65d8557046a0f6c2ca833b067e0f2c312818b122e116403a8007082e014c6324cbb86aa21da1edc2350b2a0cec19f818b07b5329e41385c5194e32ec4ad4cc9904e013444485c5068a137c3438cc706aa32c2663c6690c06178c2cf8afd0c6a0e4c3f1833b118e085c63e490388422a8c48184be998b19a41d1860b0d51330e11a8444944f171451386869233294403a89190679330623b865095fb1a242f18afc997f1a3c4364cbd8b8a32ee26f8c1a9973178c5af4cb388ee105a649c87305ae214a07fc87105ae2142026cc7901fe209c026835510e2324c1a281ed0fa232cc65bc5e317b6326a65ac5e30ed532ce16189918b8a32cc44547d18d92223a066c6030cd631f406687d1019e205c19e8393132132ce11a8a6f84ca014c5374cb18da21b5443c4caf90e61b4c44a4cad869621aa655c401058230ba654c815119e1a6207fc82701fe3232653c34b10c903fe2e283450d0e1364413804d0586329c413835501fd318e11a8ba881ff1a3c2e283450d0e318c26c84df0992209c02681ed058622244438871194224d4447838d0a4a21444a685ef100620343b589070f7603fc5ab85510bfa18c4240864f1119318e2e283450d0e137c413804d18f222241a2868709b207b41618c63194f21b46538c8898c7318c41a4ca787720cec0fd8409080607940bf80f3070e001c1094ca58772100a651c31510d932861e2833b081208c46174c9f878e327630d86bc9937178c64b4c998cda2c4c37f85290d55325e2b4859f0aed20961a3882498ef178c3448c76992b19a45544c9386aa32464388c8f8da62232646c34b10c131de34c866918ed322e1aa887a92b70d544ad4c8986aa21c2643c07512be10240c186be990b0d2c4344c838ca2193c15e8c818ba218a24adc95b10b931fe467894c98ef180c639c803118e31f2066c5250c0631f43ea87d10f4e205c06684ae809b0d1416185c504be099c6398c77009931f62b4859f0b0531ee4138889099a221a026c345009a31e6430834b104d256e1a58824809b0134116895b10e2003452f80eb067931de1aa882698eb171402a826698e71714638c05304cd1c963818725123604c434b837498df06140794035817a00d40864c6d8a661afa635c239067d016e02d8122803f047c00f812298d3163c2124c6798ce20f41aa881e98cf0d4c1ab8824978b2b5441e834710752b561a9834910b9008e01184168aaf108455184bf0b2e2b5415e85370aae116403a84510892011c20b48d3941a20d45e2850d111e21c4420868906a606a44694aed95da0c825e2c5fd11121b444948871108222342f18bc498cb126c2294211800e002c1084a0d8b7608d44cc8595067e0cec15f818b00ea317c0f68a0d01c203a4027842304ca139449f8a670249317e12f809304c528362dd823513320cec2ca82bf067e062c03a84450d0e28ac62f886d0772) (ReplayFast.packedGroup 6 0x11ec0b04d518cc619541954d4f87261e42548c8c7120e2794581841915213536461890716ea290e52186aa9a970acc31249bb86ca26ea6a4c9b3124a29ea6a3c8ab119e27c434c8d45816614040b24d438b5a314c3e1876e85270e2c14987909a8328fc4b3c2f512cd34fe14b82950bae07b42bb4d3d8402212269acceb1a6a21ea675c68915a233ac40a4d3b9092212c65b88469a7321dc42ec85d1a02263269bc9f110cd2bf6424884b15fa211a225c453089616e42134d3598a61dbc498898c9a671a245684d3184e20e2c1be8383030e0a4c4b487db1a5134be2448bca9a5b122444249578d12255a1eec30d13cd0a4e1388969071601ac033845d077a25b41c181870e520f7415b82bf05261752695c03f17cd34a614b85f70fb134961588d249a4f349c2d185ad1139349e424859f108d34061868d011371349617483dc9a4716b42d788829a43178c2be423783ca07a411b896f06f5243e05d81a1121d347e26e84e5084534761a683e712562e4243ac87b0d8e21d268dc3ab14a5346645588cf12ea0c6a68bc0bf0ff125a61c5813b12d1345616f82cb1589344e1df837c9a230eec1c04d0f8c0624ca4a5c8b11012252a686c64f08e61922685c7f918053426458880912992fb61b580c8926f17bc0fe8936978f01b43ef49c986d227225d9c36b09c61a1a524c45914912726180840a92731a3c51a88d70d3d1bc61378294882b04ec1bf420f841e1054017417186b208040b888d312721dbc1d183a5163e1b94108cb25101e1d4c5f7417184020d6412281af01ee197c347868b0d1a0c64436875111621bc43b88809184a2c7c16182c905ba0b3c446885102e2246c2f685090d4105c61c9816702e22f1c41a838b150e0df41bf813b08ba08442fb89c8842309c41088bb300192f1e2868c6102992ece137807504e62ecc22e493984020e4c1ac88d30ede309458f82c305920b74167888d10a224e44588809189a1a6c34e85d70bda143428188351236059c1cc839f10da21841c5837f0e522de41be813b106609c43de8bb3001924e6100839306b203dc5c88939131e2184630886d076e20d40b3838b06fe1ca45bc837d027609c43de800d0bee27245d9c49702a92c963448c4d13121a742f688a58a06246a3fdc5b3164a185c44785fd0472165c0f6862b19221b444448689114a21043fd8bb30676033c1a28365104e06bc4698717102a2d5c443842110fa134401f810a91a722ac467893906322fb461147fb914a18ac36888890b662c9432186d31922186430b85fd0472165c1c98d09104e0d94525833f178e01d40748423041e234c4bf81c10ff534261c98841111e1a240f68359035e315c3b6876f120e22ac35486590631229636888890b662c94321862b1922185c447861904720d8c4e588a50416292c1c9885100ea2534027880f104e1ddc683c1af18ad289e1b18a2712b7256c34341f183fe07c4370472f86ba0cf20d9c72f036529c62d78a709a0b001c0784be5869208042b4830d0ce2088419787570eb624c4377879d17ca15e24edc5a30ad2080437788b915ca15e42eb840d0ca2114c16189da9a070e2c1bf4d018ebe1f2a5bac66d16e933fe30d86489593085c5644cfd8276058a67dc2730bea184c2ea4cf989c60db463844ff827613fa65dc367009e0472146c071051932862cf8cba97ff0d6c6504be78b5a2f9a5c8c34917212f561708bd48aaf134c2ab4b2986b22ca2558c351156112c633984b0972b0d545ca4be58b522ffa322c64517c92eb61c68bac923f0d2c48f4b9d8ce62e724e0c35513812cbe1a38b2e931b169c4c64a578c8a295a1bdc38906f5264e26d8992989f0d5c627405986b60162618c5f71861015e2df805693e30d244f84b1f86b22c7a2aec3510ab9327e3668c9e941b0d8c506482581ee209263ac36d18e905f6037817c99ef07a411f4cf586d61a1a679c26f06f933c62b28cef89f2151266fc24b0e771cec18c4acb842e2b2a61ecc3d01e930461398382965f0e5440041d580aa049422881d5024112c61978c110eb612c43ce8b2e8deb1bd446f4c718b821b44343455d84421572631c8d70d412abe037804f140b03d409149c5882208242bc455d8b52304a28dc4cf14090a363118425093615942ae81c90a350a162b485a10aed05560328007005a00841458285051a0dfc04e847f02aa050249dc385030a2e0a17fc2ff18e11e261dc833a8887131c22184c089770d5c25d88408b4b16ac24484d10d12178c34c8bc91012202c40685290f121eac3dd86330aa6180430381ad155d12ee1aa8871068a323449d85a514960cfc19d8cdf0852151c31586a301ee0f0444585bb141a165c617807505fe329c2118a0d0b760f041dc89e118c6189425d845908b61a1c28b89c507e603240af45a599be16942448cee9277323411a8cdf0912222c2d28cee80b324ec11882ed00b2008412f4cef8c061a24676c5e316a933ae4988c9a80b301c402c893a99d3297c5478074879708c41e5833a99bf337c673c35710812d1626c8b4499cb081c2f28c9699bf03dc026887c990b0d2c1ab883a990716943018ad298ff08bc2ca4c7998fe2052565c5a1159527a600589e898df03b42634c63846a1652245c48b0aa127562d0856913a9308e6268c0295e7103c20888b494970cfc0c5833a92b72f8411a8af30845)))) (q (q (ReplayFast.packedGroup 6 0x1dc44048989189a17b45cd889110ca21fc59e8b2909b213a456c4b9b8cd6221c12280f7111a21f4210805695fb196439d825295f70d5c57d88b10ee205c44eb4afb8cb2236a56ac65915f60fb2558c6530cb22baa496c5b912592a6e2a684610aa129ee1cd83e892b70d8c4ad4a5b8a4a2e6a398c73115cd294e0fb8bea947f06c417083ec93bf106c256497589de30724b4c503183924ce0ed88be9257178c62848d19a2e0c8242ec1e90479215660180b703e12126070833e8df307e4190404180821be437247f7859e3092012c20d004a0a6a3fac3151a351e461a489de8c7b08041a4824e8c630d2453d4627870e100a310c2d5123518761a3830d0742294a2eac36304bd0dee4ce88d113110ba61a48a5a8583080457288bb131d0ade100897b15c90a66301829910aa0b5c12042998c060adc120829910a50ade1f082d719260a66641884e852f0c341a3829399ca081c4bd42418bca33942cf893283d70c341a3831883cb292c1e580748233112c08c41d99a1e325a08cc38b04e20a4c0ec81e50fee07ac6a7811883d71f6c2fb829682330e2c149827103ca1fdc6a087f503b211643108119048207ac147c5e3111909061c581ed052a080412041eb9a7607ac6a1889d114208de5ed8ae482330ee408c41eb90ee34d443c41e583b211641c58271052607ac1748d13147e0a5c14a847d0bee07b4310811907260ef40e3816501660794558886883cb21041a489f10e92230c53d888a823309c41c5829305d20a540f281d9052e11cc23e8009001632ac160837b185e02740b28119019107ae0ec838b04e20a4c11b828f056e24fc0f5820b1a820a6409a8d5283d70a3c1c5829303b208dc15b893f05860e4c41e883b03d61f6c09a85d502b507ae41e838b03d517560598bc507ce0e0e49588b6856f09c451f8297107a17dc0f5c1eb10910a3e1c5879084830b0c3ed8afc846f0e2c12082370f21090612281d9071609c41498297052a175c2fb81ed1a4e2a6a11bc237048a07641c5827105260b0c12082990bae17dc43c889d10d20d4c69e89de84830b0c1c9823703da2b5469882b6846f08041c582710526090414b85d71a4a353c11b424187160a4c3c88ad5072624fc11b8c530ede22ac4678319064235144ba423795aa34e20ecc38b12d209c4149845d0f220e0c1c981351a82076414c82970baa07b416182e90fb60ac42fe82370482349c31387f515aa0adc1478d38856f22746a48868851f314c3b987ab0bc618d2120c1d904e20e2c1c18135051e187211bc27107160e0c09a829303b20a5c3ed82e91a821e4441e8241109107661c5829304e20e0c09a8d410f220e4c15b863d03b220f41748d13046e0a54425884703da33aa0ecc2010c7a0adc1c58791072609c40ec844b10ee34d43fa8ad510b9076631e85d707160a4c1388791072607641748d13046e0ee41de863106922ac64338ceb10d518c60e380770c62325c44546318f961d4c3e08ab110ce227c69b86890c612ac648388c314f634cc435463d856e25a422e85f50bae0e2c1498271070604d46a08791072621e442482e9046e0ee414a8d27113a21a40f685690aee0d2468042b792d211742fa82b707160a4c1388383026a3504424863d0bae112c693889d15362b943fa87c517b2228231ec96908ba17d41c5829304e20e0c09a8d411a7a0ade4b4845d0bea0e2c1498271070604d46a087910c7a090622581eb87c209c442381eb03da326c69d87cb0fea1d4c65c8bc50cbe0c620f5c39304e20a540f582b7058609043fa8afc8c7b175c1c58791072608046a1444b88960804147844b1a6218f42eb8a9b0b5a223254dc6af0f0f2e4443046af8e9e22c445c8809136d18f614982710716355c14c444b947a210221bc41708950a3e1388437047207ac1478a3d1aae210221bc271071608dc4b482931a5209c41c582970bae08e40f581ed147a21044388d25111908de1388293071625a41748d29086e0a5c11b8d1318421abc33f85948c6318c418683490b5a02cc0b28501052a07b414b85d70d32351c4048757102a1f146908d3f003a19546a88ab1065a20c405086ab02ee3062318c30d069216b405981650a020a540f682970bae051c07b86991a8e20243ab87c51a4234fc00e8655065a028438544379ab20e2c004896904e20ba451e82931a52344c0058d5b02ca02cc0648813086e196c34488a1109621ac2d689f1117634fa21bc27107160a4c17489691a5222346ac8009001609c41c5829305d225a46ad816501920a5c11b843708e618c45f6863d0cee1652318c40708162a6c1de44379ab20024005827107160a4c174829512d2356c0b280c91026344c51e8d2903da0a5c2eb823708ba1e442e485d107260ef421b809d158e128221bc077006201442ca859b0b3a106469688411112357c40a87871aba18c443e8437111e2184207866d1a2a1aaa6aec7e50e6e094c31d84890692217a696cd5d1abe1f9431a8633090e122469682cb107d357e6b088409a5b1f9440a86331abe34b26b0cd4710c1357e56286ac9abb211444d88651a8e19b440a86a89ab711f428b4d59871630bc1dd879091f723ec0834bed8012002c0b28bed0801355e1c5827105260a5c1748d3103da22342f188711a4b353c6a1461d84e20a4c1c5829712d211743c8861d1a4935561af87889aa7) (q (ReplayFast.packedGroup 6 0x59c03a418b806a33ac0c5842504262dcc146418b84261364109818b0b7e33ac36280f714121a1c56e828d90e2194c14688888aaf1afc35e853f07df186c03a428d835e32aa109c0351835062e01a887104261fec26a887119d600d43fd86c707de25ac5b9853514321aec0c582bf051a01d21f7c03504272a545588b44811f12644ed403587f203dc109808f0b7600d41b483ef0d0e13644ad8557135e32b22abc213011e00d41b485bb07de1a1c26c855719aa33aa2abc3f9011e00d41b485bb07de1a1c10984d509b2223c28e86530cb22234444887d0bc616ac2448cdd0d3627b441a880f05861d4c47288e710a10fbe01a83f90fa100d604783f901ee00d412dc9af191500d604785bb04260fe412d867909b200d466a888e806b023c12d86790b76084c26c895b09aa091401a425b84b6023c2dd83f90d0e0fbc362888e87df096c04785bb0d0e0914109832919d61b1c51580348653108456084bf0d66155c36c425b811e16ec10980f70d0219ec1b18ceb028a096c30b8c2b185a1aec35e899b0a3e0e4c3278481111221c443e84d11225096e07b8213011e16ec3408363028a33ac33d8245006a25ac29a83930d7617f44388653111a21f42f1892b0b562d5440784810eee26842b2403590e22234329865910c2222443e85e3125606bc42a84d106521e7c407871906320b341708777006a07dc5c08bea828b10844a78597097e0634078825b000e11ba047c21307f203dc047834506ae32146338d1710962fdc5ef8686811f084c0a28ceb0d92023c33e84d919aa21046918b9a811f051467586c9011e1a1c2d98d28828b023c1098ceb028a0fbc2d986171442334c34343ef811e0514109887107de1a1c26a87fa87df05144388ceb04261fec5b9853519ad05164328cea811f084c1fc80f70ca6196433d867f108a0d7c4478c411a52185c6158595185a1aec35e899700ea217411e88890a760fbc1fa83bf0c9e1924686800b0012051404785d714fa03240af87d910720c644588809166e1a7a422c67f0cf6084c1fc80f706de223c68d8add0c2e2112109c3f901ee084c6968345144e26bc50d8c8a944f339c6964a1b8b76286c5068235144e24d41f8833a9a5b34d469685bb042603dc675851d10d6330e2dd86871232330c5f04d359a5a0d8c4354d2d9082084c6968ceb1a4a34ce2d98617144230ac34386bb084610fc26f854114e6191c698c45708b61f6c2fd4d2d9a5a0d7c4354d2d99d619fc10980f706de346c30b8d2990823496558888c9a371654689c3330d79084e1fc80f70cf619dc68983571a2e26bc1094d1798ce1b244254d138cee19ec1fc80f71a26084c515886b910e19cc4304213912e19cc43589e9046a084c5f04d1399d61b24432c6c50d8e211643887fb8ff621944224d0f911622342f18cdd197220d41038d01871a2142675c3f9111d2eb660d84d910f92bde5d68af6973722342f18655040215dc5cd87ca97c72f8c4a24bab835e0d5432984891756222a655c84102e208041f488d30edd21d644d88749757178c65c8bcb18a208240fb82e1059a203c40687770ea61eec62b8beb02f22eaa44fccab113d226e36a86c9113532ae3378896994f02bc1bf4c938cea1b9262ac2d71849308639282a506e5306e445866f110d305e30b859494232184338888a90c7218c5084881910220fc2d08846910316bc4404b45913a19bc44a4add8a6a25ac19a8a18952b211c3378842922706bc48983e890c719c44314a1190ce19cc44948638cde218a41cc207040220e245ecc17097d215632988090e3d1fee42086530cb206bc44682dd0f3e309456a85db0ede22ac467885506350ca626881af0ea222c44e18771101230941f4832911e200ec08546438ca62842309c8bd0631157e1008b44897b1e2443643f98cda2184334888b07f203dc64983630b7608d44cc85950676292c2228a9487f319b4430866911160fe407b866b0c263084649836318aa16ec11a86870676292c15f807518be22341b1823513c216ec62a8643194e1fec00643f981ee19ac3098c210d4618ac1fc833710820d8c5f08c550b7608d45068c1b12b60cec19f83db057e12f40f288a718be07b4524855f0a0232245f64a49812a026c13243f98c5603dc335861318421a8c649836318aa16ec11a8a0d15ba1a1c50a833b13c2292c52a805907e60fe452f8265194e189404480c914920592649c61310813086421836317c216ec11a89e90427108c48b8ac70676292c00382bf00ea317c029821305ea099260cc5bb0b7220fa5f6c6590e9b1d3418c43ff87fe0fe419e4bd9938604225d3c74f0dde093a309c61306ae2ac25cdc20106ae19643a98318968b178c2bb4add8b722d1227fc51309fd184e30988710cd22b744454afb89b216fc3434add8cda2184446835f0cd61b4c2d9868715ba221c57d8b3d842e0d5c32c820110fa00fc2d7873b049d2ca6455831895f72e9c19f4add89b2221a43fc65510fd2b660c88106912316b42bb487f8bca16b456e486595622262309cafb111221fc432803f06ae19641008ab10b5e0c64357888d15fa22c42eb85dd0bda1b442d982c30ee22ca4324865109d2184c24a845c90ff19a444548658cd2219444543378b721354496887f0d0e0cdc4a7487f8b72155a432cafb06ae19ac33686a30cb2080455883191162) (ReplayFast.packedGroup 6 0xb345c0859504ce1b9411780490dc2027c006414590d616ec26c832912c60514343432990d6108460784d90b760ca2225c1c100e905ae0478a1110e2032c047816b108221ac225888d0c2e30b444446438d8a1b1c44c444b978a196441e844b0586227c329869b111a175c30b85b30c91112e5e286590c8621dc4588319107234f43f886170b66165435e8c2b16fa08f422583d890ef1dc41f3888d0726254241ec6c5111905ae0b588408bcf194c32c83190bce22c43b8880917021a6c4b4869c82d715fc100883d011e2f1443b862b1a460b74065886b09561a8c32c831915fa1d3c01e86ef0496196418c88b10ee22b541f3816b064e0aa464946438352245432145e78ca6196418c8ad5116206740d8877110120f9c34d869d17a60e742f388a48c23184400287de907b023c50880cb011e21ac5e286530cb21084607892d12a620f4575887892a7032c047886b178a1084607888d042e210432c820105ba16b466f472385fa070439149138c8e026c32448478472165a047c0cb011e0d8c4238913108a137446985b70d0d244e4238363108a13745e0490d80ea2944547489d94a228ea423cc1b108e219e2dd886712c6256a433c5bb06c628aa423c3630b76211c28e8cc2908f00d41b185bb135e08d432c86c5105e24ac4078753063207b462f867594a20cea047c0cb0cea211c047882d89aa14d407484c0811f227401a8659103e319c4168a8110ce0c643a7808f16e627dc212408f89aa1b1c52c84250cfe023a44ec5350d8e261443384d50a6a1b1c1b288d319ae1a1a423c89d183519d606586751836211446988470849234e26e89dc908f03a426e836513760cf41ea8a5111a608fa33ac89d0cea16cc2dc886709ba211a415c4dd0b1d19d619180cb0d4615fc44e84ab0cea20ac1b284dd01d22efc343482b806a194c32c8c6710562a0418c88d718452276438890d0b662272486c8710196227436286170b2a344c69948ef910e132c43e489d944234a243dc05100e921de558883e90e7243434d4867806a207c63389128197032c425485d943a19a433688669097223c3368860888720c433688208197110c06546258092007c090893f00520972221c36308862114271862501d219ac421c9bb13ba08c421288ef14c919ae11a89ba8c4b0d8c2718cf90ff616ec11a8a0d17c20714211859b0676292c02a82bf00ea254c0928625149200a4325c459082e288a221c363006a110c42284dd01d2130c2db8a1513760cf42608231046a063c212854300ea266c22d849d18ea18a4511802d1966192a2dbc5bb0b8a1092221c7fb0b76110c19b8d1f13310cde11a85bb06c62f8450a85b70846292c51c80748197032c4c5885d09c60cdc343884310f619a433588770b1e21ca423c9bb18d22772421c0cb1316217427183370d0e211c421884a908f138c4fb85b3084a27743fd484389c619a433588430ff6211c4ee8353156210944fb889c908716cc421858f9376163c4ee43378196194c3688a1b10f620f465886690cd621dc43983371a46178c5ac855e9097212c4d088a09437286c510c3531081286e42080cb0da23492421c895108626861a98ab090bb00d440f883118ce1f64335882909aa2ac441784478da216cc3434443906219ac41440cb90ba262c42289a10ff613740748687098610944dd833d0886111c15d823f031e002c00480cb00e926864d0885590aa223a4d0c4dd01d226ec343858f0985262e01a8365104d244e558882e90bb00d433d885d0fb21fec26e88db81d2130c21289bb067a130415d818f047e01d4469c00b00120144065485d90ba223a44fc80f10cb1d4c46d485d8cf61b64422857f0c56215426e80e9098610844dd833d0982085c1c9851f031e150c274887110820d4c44482010cb22fb418c85090e921d3c458887d120e1bbc40485af0d5a092c6268b3290ab19ac4434845806a209a3fdc89f0cd219ac44947d9906219a4416459b8b36262c2ca471994a60c62359c467086919f61e783428b6b01d429f84c083af057c0b1817f0116075a2afc6550abd0fe6182849d14d50a36357831884b719444ca86468427185c2da86468317033c08541678b6a288201ac3f901ee00d40b389af111d059e6738035806a33ac12d8425051a059c0c5836919d61b2401a82130cfa2f7c508467d9112084c01a825b084a059c0c5836919d61b2426184bf0d0e063452a818b0b82096c0b3818b06d233ac36480350ca6284443e83c51a1e100a12dc16703160da467586c90b8a1a1c26c82128317062c6758167006a2104508835f078a2cf419d418b806a062c26c8c1a8317059c67580350d922104508835f0d0e16fc692416787f203dc0b3825b18cd059e0b3818b19d621c401a867d09aa306a33ec6790d0200d407b86550ca619642738889175a06bc508888b0b422f741c983cf18ae21b43b6876f0ec222ac49888cf11a60dd418d89c518a2313434e81f709de02dc3f4418b806a059c2128ceb03160a365b98c1a831733ac0b3818b10e200d44448a1110fa0d8c2688bab111a1704362868682cf062c01a85c50426136467581670d8a0a320b3c21309b233ac0c588710b8a00d44468167051b1a1c1b18a1082cf19ec2e2803507f2194c4948a11111632f42f1892b19721e7c40781ed041207dc16182cd05c21d4c1338beb00a6))) (q (ReplayFast.packedGroup 6 0xd4c0fc874b15691c4e38588348e231c2c4078c588e171d4c3bb870b10620c4c61b470b964e20f41f4884507d91c0e2868d188bd715a42d18b508a1703a4090811f012224f2221c811131d09f600b827c801f003c44744378416259c12e410f81ca01541b0899b04ca099c19c8437093a28ea007c88908860d84007810f128e21c4264850b0a4a194c2f543cd8b821c42007c00f11160f3408b80e5019e139422183610992142c292887d1906106c44684b30b82266c3d282650f3a085c4ea46cf86720994158899b00ea0bd414c43cd879a21c2245cacb067d0f36221800f0916222c3818361067a0cfc27284c90e160294367811c814b08c419180f7009e01d41e6887d106a0294436470b89ba1c0c41b81a90e151c4643e870f99062232385c4dd0992221c2c4c5250b111c0e1b0833f0462112c03a8133826602c2245c44306c2251c006804908860d8408e848b0d9f132428585250322162662d88348a171374443448b88860d844a3848b0a0b0124006448b88860d84367811c85330a6444a43eb80361c2a06fc907146102960d4852508361a541cd8adf061e249c40e881b1032142c28287770ece1e9c3dd879d07d60dd425984ad091604a4052866101be1c3c38987ad0e06182414f85888897013c0e0811c836b06d422546438cba2c64263444390e2110c444454b9712263a221c00f111e288427284c9064603dc1b284dd110e2104445887d0a4a106c2d48c5d15a620d4304860b0886214424185010e721b3c32144838d1214943ee8911146620340ce81b10f76246c241854a8887149434482cf03f219641d28443095a12cc33284a701be0c6438888b11012300a221c1f90f521e843a9873d119e23ac129844318051966167865890ef0df419d82b5856a33da434c3e707d20b6c0d946438716190a432c695061e29ec587816903660e6c04283e686870d0c4324867827229dc03a4343868607a41be486586860df415a823e90c70b3c1f6485d8d121aa2425c20d0019122e0d3848a908b0b6c573483d832a0694372483183e220b646883188c870464329864302ca1fee034800c8f8f1f1c2be47f195be2054467894d10a1003e0078d1f17c1003e26e800f10e2223c44484c90fb3221c29285eb98ba20d2007c4e5001e21c444788890d1221041a988870bd621441c5873990da0c3c3ec8ade801f223c007888888ab1154593873916691f8640e88150ea624c461a400f90e221041a9800f10da0c3c1cd888712ae1f66432881c8d9f0454220465987ce1db43b7890711562604475400f86a613941b28689110e17ac42881190ca6190c007800d0eda1dbc0348907119e255c34e83930a020cf408a81648ca7030c11dc0c50019003e08c868906ca190c006800f00d2194c1c9833d0676039408a8117047601d40b280770a0229e4573869d0a2e1fe440784750ea6267c01746538d12255c1f488150322233c5de81648c87038411c45eb88b221f22c7cc271a15157e0fc82cf06a62c9c1f383ed074a06c437486e50fc21fe418c87491162241c40488e31312309c2f4860c88b307e42d7835316b617bc331828c888700dc3fc4441838224f20b7c16f169510de010802d089909660c4818302b508e609c80b0811f023c35f420f8e461ca20f3c361046a0d02088c49d14e5032e20489970a7e1b02047c53f00e9017e2f5805f0505023611a8c4b04c902260e681bb00e900d604780350112023406588450222138c5d981d103ce218c29a8b730aca110421241e786d6138c0e88bb3078a20b4367872f128a0cec12c8a57056603942e38623047e01d424d84590012014421b4111811e0224422808d0222137460d4111908a0dac01a808d01961a1c50883c50e5e251419d86bf01d2039415e854100ea116c0e686230c8a1022065c0cb0fb21fec42e84dd01d21a1c39789dd14be2ed4212408d908a0dac04684dd0d0e16cc2dd811103ce2234430884106922ac2046c111108a083c11c886b09c60dac1e28c41128a1afc2c68d550682043c08a80e517c6102403a85411292023427c84fd02ba0e3a11cc11103ce21aa107c845022221ac1b586871a3e165c620895917660f14433891904721afc0fd806f039a038408781170a82102422b800d1292023410743ff8bc616b41f9cb590aed079e1af8bf70d0d044601a885503ce215401a80cb0d0e16742dd85b307e6163c08888690cda2282088c0350196223c343859d0cda044441d43f3806a190c4174089811e00d436480cb01121f643fd885d09ba03a426184250e5e0ffc52f80510245022601a808f0d92022442a81e789ba209a044c08f07c2324422180350d92032c413884b0d921b4c36a866b01d2157c4dd8b6d0e5e0ffc260886d047601bc1fb83f3023e048c2a180b30112115c22d85f903ce20e465a4643806a20c4088881e8abf03a44ae44438d922152194c051024905ae2f18b588223157c2f18bda81970dac1af8442811f023c508887102d616ec04780cb10d60444422814586da13743434111828a21ac2dd86c5108a0db426e8861068e1474088880f065224ac32141118cb21ddc3a9831b063202cc0f680e703220fb41618267009e04442da40e7823e0494073804f00e9179e1ce82cd07cd0ca61a38653111a21f449585e30b5612242f3880f16aa27b40f6820903ee1ddc2fe82c305c2) (q (ReplayFast.packedGroup 6 0x210c0ff484f86f2056a421c50116991cc60cc8b1c8c43200c40789070eee1884518471d914e05820b6c6891006203c48387770d5228c41f383e90c0e05b417081b28e1b04e40af864b8a26145419b4621964e0fa40b688688b4f169c31042278e62089a025c04b14c104ce075813287b72ebc35441e5809e04920e2c23509c633e43358be1141a16ec21181c512b20154563812507b609946a58bcf03ca026c32546cf89c603a4421448b918e122a310c1fd0bca07622edc1ab0dfd0cc646189070e1a1fd216ec5dd0aed0a7e14f82a3066107fe344864f0ca217f42eb8ca90d51075e47f898082e30b3c538402590e2003c4138889191206bc427839307420e6c430886d03fe223401281ed02e221040eb820710a1075e1b1833d019e075401881d7106a02ec62c871d0205075e543838b1862105422e4025904e2224644884f074221841cd886d07460e941c9817110820d8c1e5833d019e0b7445887711012309462c89890fba0b0c41a85d70a021424281844510a2075c1c5802501560322222cc270c41075e4288811071601dc0eb813500e90b761d088610726209c44481af17de0c64573866500ee01d45478c7b110e149425787a9042a1bcc3db80838106042a108c7f909521fba0ffc00f104e2224644884f074221841cd886d07261a24315821103fe21041b1833b088a085c2f186cf111507fe16e81ff184a1e7c3b785db1156233c6018be903e108461d183a50d12214c170821115cd214e612879f0ede176c45588cf17de300a427c68913ae23f43b6876f0a46241c45588cf0d5226243ee85cb08da1e4c5f7879303ee08243f487f9016e2e5241ecd190e2d20c610b803104c11b3e3018c73131111161b182350b762f84367844503c920b62dd895a903722dc430481191520b923f8c5bb046a17523ecc65f063d1a4e34985230d551e86233846d0af9003e007888e8ecf239c2f78c62810b006c3f580a1068e0f9c1f488df010a0a7c499400f801e22220cac19507d51c8e68488e687d71bfc3728c391059043e0fa86dc801f21c40078861074203dc1868347021e1c8c4438957103a1d4c3af88b706320cac1f58b748e47003c4308871068e0c341d084dd0e461db440183e707d22e040d88c01145a2c92391c871068e1a240d4470d95921aa2262c4c5110d1bc62d585e509122ab2367c5bb1429182e17386f0869b0d3416e85e306f51826461890714861faa1f5c1db01ba0faa2c7c51f01c506a61d08d4c821f06a4286810e879b1d5c3f580cf09810e0e5e88ba30d510cde09c8c1108b90bbe1108aa685330e0c1f4423b88de00b422741e78ea627c2087c8d50fb9037e55d8ab4814b1a2455e400f911e21c400780df021e029444441d58b822552087c1e7066d029600780df03aa015421289dd009e01240878361014a0384072807505de0a62052c05511de0d8419f833d110e029444541d5821e037c00783cd06c208ec21388ef12c617144fd81d5088300ac23743cd81be003c087823b0fb10a6650a8887079a222a11dc36101d2277409185b7084a24f4260806f012e02642a182671446115c0168416821f037c007823b021e013c02a88ef001e037c11d83610532033c0728075079621b43b3888685df0f2c43682310b820bbc2ea88870fe2082c006429986c2251c329893d023d043e00780df0476109c087836111de17142208a14821f003c06f823b084e0d8439182990b8a043c50a4299801e037c1b0823b0e4603940678609053201d40e081250d9e222c29280b306c2194c305822d139610dc3d487a30c260e4c2c78753102e081c386429984620f2c436861305321d9e2928adf1036222c3d3860a8533224c14c843705ce2a2400646138b82184a367c0e506c2224c329822d139610dc36785c105311c8e1b08121128e194a388c8cf0ab51c364c0831e83cf08d41b080e913c2079c4a3862500191106220810f821e11ba220c441024508ee1b0850b018608ea309c99b04c9182e259841b10f908ee1b080e90a16251c11d460981c2030c090458f8ece215a2afc98f0e9222c43b0877110c9152e187854a81bf037c444448386a61c2a221c65f0cb6184a060c70d0181037e06f887084fb2754265841b170d083e1f4876d0ede241c45589810631037e4208483001e0d9406f857f110e0d4c29282010c1216e450a84430b1e20d41b8827d041e214213ec3530abe253432c880f074a0e8c3bb827c8c131a2410088870a4a0d4c211887d0b5e182444685b30b2617f4471881d102a1f843a988cf08220c643fc8c228c130b746974483801e0d9406f80e918d6142c42086530b1e20d206fc841001e1e841b28711142a037c445888706a615a42d186890b1e08045ad883510a21c8c394844390da0e6c2218ad681bf23bc445888710fa037c2b485a315a6106c344858f10da18243058b5b106a120c42887a58a021e92388c3650e2216fc445888d05ba331a388c00f0f421c4443680df87360d4c44385250402037c3a4898e8e2323bc2ce83531116221c43e8ad308361a24304860b08b2120c42885010f4a1c4441a47a58232194c51747a186ca236a3b3c853109e320c42c474b82ea12ba2c7c3530e2109f60fc82cf06a6218c0d886ff0e7e09f4407894c84fb00043a9874504fa0c822afc1f90d120d4c2af876f1156233c2c783188e73) (ReplayFast.packedGroup 6 0xa621a6c94d05aa203c3728753113d0a7e2fb8650853b0d8c4f1422b85c212345e5420f87460e94344803515ce01b444f87df0e9222c44838809131231342f6860d15061a9a0e2c355034202ec57641a9859e230209fc4eb094a12b2002c16d0d460f8401a8355004a151c3448005108204fc445817710c20e8418686f5110e13540d288b703d6239c05b80bd03ee1b840e281a90eda0fa40cc80f9053d07162f1837b17720b3439841a5806a1d2445583cc82ef16ec34480350d460f8401283630c3a08d4446833b0b2a178c1ed413f806a2104344887d0d460f84012854702da0d542bf8227084a223409f820702ee21841d086f5110e13540d4876d09860fa40678199053d05de01a820710a20bdc0f685c10b421a8c1f0802506c6175463881d5042e132426a8031110e106c43287cf0faa233c3c689890ae610e209fc689006a1a8c1f080250a8e05b409f886107421bd40f588870e9213540d4413f806a15a42d0845510a20bdc2e086a307c20094368854702da0d541b18c71099213544438177106a0694280813f10da0c3c1a6828d0bda152a0d2c0350e9a1f74332848b100505de1aa80bb17e20c84018874904ca231c10b8864800b00144308bf902ed001601a86a307c200941008727111a1b4443e85af02da00fc1aa8323041e222c2d98005045606940e2422b89060804393888d0d12116442880350d460f84012854702da0d5411585c919f61e5443684ef07360c3c54c422b86aa00d435183e1004a151c10085af0906152c393888d0d121164428822b12fa1f842eb85dd0f2a13a4275845d088e1a9a115c8350a02151c206841104560a74274845c853b1e54288856b0f461eba115c4950bee2c6a002c5af04021d3434e87dd06220c4c208880f000a1ddc39e8733164e08aa107c03510fa120c35183e1004a0804393888d0da216bc01f86890a8e0d542bf8569084a08dc2ee87130a020a7426484cf110e14dc2a5820e8a6f08041aa870b0f36157c0d2881d019e190a14ec03510fa1c4c28082370bba15a424186a307c200941008727111a1b442d7803f0d12151c1aa8bf10a9619ac44384d5041f1e54275820f113e1e8c3a788b91389083e01a86a307c200941aa820f03221cc42b38561053a127c29b8074841f2304422820e8f4700d444f87f917111c4e2d782010d120d543a6869d0fba0c4418984111006203c36e86e1120e1ddc6628b1f0bb62b9c62b466b86aa08042d78483007e2fc42a582370bba00d420d866b0f2a13ac25687a90f461ddc3a98817163e227c5738a308cd716bc100869d006a1d343ee83110626200c57982150a5612b22afc03f04020d540d080bb0f361994507454b8cca0a343a685dd09da1e52241c5af081e17b44be44558bde311a0d2c5af07460e9424185070a1e203c6268b23180e246c01e81a51181111e24a8b3e869b1a542a5424797221ffc31841c584021c9c1a98689006a120c407881d1312301c35485ed189a11520b6c82707c21a8c4548035038a21841a383a10d460f840078547088e05dc4208cf902da22320bbc689068e0e8401a8b91069a091c3a4880f103a230c62681770fd5111e01a86a307c2003c5fc87131081071601a83650d460f84007866b110e157c0e28447108222343d2c2010e4d157e01a83e10d46003c445855f048a1c4e67c8621844e22322afc03511160d9435183e1001e1a242a3884106a60804452872710a222344fb887d0e26234441a86210abe1f743d2886c91a3168c10083530ad21c2c3cd87cb0fae203c25284a70af22194626821b15e51c4e420835311160e4c1cd833b10da085c43b886507161c4c3eb466b806a0d9435183e1001e19ac42082010e4e223422389f7119b10944ee48a989c600d4007479b8b5e1a2401a84830f96203c3cd8577138a301c62685ed16211c9e34483530b5a2bac2f1866313fa2622113c669044d11b62368726914b168c5d848a18bda15d2222c2c508891bd61a58c1e83530d1c0d4415588ae05522d3c2d30b4d1b3e1a386f48cd719ac367489386aa243a177c67105dd0c5e2de8892827f046409f4085862e0212304c0350c1106a601a81a882ab01bc0aa46578a0628ca0ecc59f03b1190e32b8642848f00d4123454b806a152a065c6cd019502361ad808c8deb00d437a489f86aa2fba44cc3b1157d1b3e1b286ce81bf0d4c06f427d8cde09f2433c38b10cd0b061a982c0912b00d448f4801806a2002386c38b0e190bbe2d182ee9127136c4fc479184021e4243cc035165d21a62d48be48c970e2c32548658cde275219bc38b066d218e36989c890b3073465d47eb806a1faa42bc03511bd214e189831a8f170b840d283ec8c5f200c40789070eee1aa431783e6827f0f2c1c5897f0e52229c4b988cd18ca058409f8544853f0e84344899d07d20a7c429448b88360854512848a8c3b1704368836313ee256a1edc3930bfa0f6a0b6c5e31312203c0ca816c879b2ce41e645db8332176a0cac7770ea60f9c1f482e1059a0652113c6030bc61a244c48cb7019a200c17082cd118e241c55486a903b60e84113417797221d24461861d043a0e8468e86ab0d520b6c0bb878a90a706ac408469d8d121d3434e866310121f142bc484387d2210c0c885131699210e24c85bf0da20f9c1f482c3032229ac5a641ff893216fc36882fd0392))))) (q (q (q (ReplayFast.packedGroup 6 0x1b400080150e66326c114420590c222dc45888090ee20d340d78c2518ae0e4c478820500ee22343628556869b21843518889125214d466d852b1001077e18780351006203c3b087770ea60fb418c82e10dfe2fac39081df03ba1fbc1bb84a502610b5e47d88b684d709ac05e830f0d1e00d43b2876111621db4401898f07ce1a6c1668c1d17d612940ef872c84d70c3c347827703c21d2445887610ee220241ba83e712ea1a6a0f1c39707320c3c347803504ee0784375874911620b843b0880900da2f4c34d8741183a1294277808506ee078c13542d584ee078437588b10a12140c1a642c5861e1a3c1f4876d0ede1d8445588cf06e60dd413b898f0ab61a6c0ee85cd014613bc05e87e881bf0e641cb830f0dd6037c503422589ea13cc25741f58bc633720f0c55b11ae09da087c5c11119010e42888410bde078402181e1111a043c16b8888821f22341cd888b0b3e081c2218cb880870c8c35186c5040e07d4444810f10da010c1e783a1110d07d61b180350b821b14343839b0532089445684d5111621f42fe88870ad2168420d8ce30509015e3c9868d1805010e26681af00860e946124043899a06bc01a82d5058a015c0218749116208543b8880918ae1a6c5dd83b70cba1d2a02bc4cd035e00d432f86650d36200c40782150eee315c5dd874b076d010e01a831b063202f405b81f501ae2fac36d85270dee010c02b869a80871334401880f101a085437987bb0966042c2a8842d0085043e187868f0d361e7c401880f05aa0b143b087770ea605a413b898f0dfe02f405b810e83c3078443040578d1a309c34d86a10cbe142402b42d78bde315416b876f0f3e22ac32f88e6874b1dbc5b2879f138222ac28485030cbe1a2c02bc793063602dc02b41e183c22142102cc25147e23c20f0c20503c109fe18680350eee1d4c379875f07da07ac085832f058607b4418420584fe06bc1f4876d11861dbc45587eb13ea081406a81f505aa0b142f0427f84fe08160d78c250ede22ac46789f5116e309c0fa8205016e1b843738c030d1a0e9445a850916c909fe1cf839d05aa23c446b827e83c311140c881e110da218444488510d1e0c541ca85ef11ce1d2445888c31012279c34f88870a022a920f0c86110a20dc40f088888ba717bc103828484ff27d40fa85e083c307840c8830d04fe221c55285010ecd09fe06c83dd10021d5c46180b7017a22ac2e941e1835606641c9839d07ca07c4443886b0dfe0c3406c873f0bde081c47387490e9e22c4461874310120cbc13f8c2703c209b22f0c9f5040a2faa2e9c76d00ae0f9c162873088cf081c65c444590c20c3442885ef11ce081c3b3874f116222e43b8880918ae0fb434d839f0cb61a342bd8467088917264438237846e22da2b9c3e9118a1faa263c209186504de29e813688b301d445382f508b111ce4798074887b130421e84c6866f0834034860b114e0a5414d82730bf211cc28a87f30ac614e403a406b8272192c5bc833707a201aa2afc53b0981152e34c865b112114de022820d005d14c62fe82ee80473304011452b819e2862288c07512da3272275c4c11752131a274c65f0e3d017602e809c892f12744e6422594a2089224ac30d061e216a245c6bd06662b1a0c0c18107b10216347808487df26e45b78ace87b70f3c19d43cd91aa1a6a15cc5d30572188a14fc49705fa0a7a1d0c5c106c62f74343439b8d8e0d8c14c882c86b30d8c65e434d90122f5214cc5c5132108de06c88fa844f266c2e08650844b1b2c35f86bd0a720fba107c3590fed07fe27e892283e31b1c4b541d78a622a6a0b6c49f0fe5037e0408810810b0c3c5c4827680af1b843fc81f506310096195832d044a088c4f9400580ae037c00284d9004a00d4344816d01ee01340eb83a1053220d4042888d108618243b641d780ae00140b6886106c6089c4fb888c82ef03642668176810b0c341d086890bc61c7c5dc8803101e18bc0cc88c30eee1d4c1468085116d071608c886c82ef14940eb40df804a037c443886102da151c1ed40df81be05dc02b40df800a015c0128363111609144fb862080af00940b68355000a037c07b8841038a222c2108057044e22320e2c00509b200140b687a5046e22342eb84990b7e1b444ed86510ee61d3c1618b1f07ce07c457340df804a151c01a816d06aa001407b888710820f6c43087a50402223402b84270afe083c06f81c510a220d442181ff079a1ca4436420f84021e940b6839b069a083c436885100ee0b6c39488931069009635183e1004911b662c80bb15150dee06c8800844f1a241aa871f0bc6200c40788c30ea60dec4208227111605dc43083a10fd62ee407c88b686f71ddc1bd8c5283af296c4f381d71739115610085af15de2372189c0bb06231d5419040df86b22ad406f86590e721dbc18883130a5602f446786e713120e962f985e10f2d0e8e103845480d701ac38e434d87460e941aa894d040e203c1a687770ea60fb444f873088b3019c427896e8873103c2f6843916861a6a1edc3a10de90f361ed83cc83e30d540f844478ade16021edc355034202ec57843cd861e0e6c1aa80350d121db43b78761120e22ac4678375146209dc4c4855b02e613cc05b846c866319b41984025806a00921bdc3550eee1d4c58f8ae703e3227c0f880b715410a661aa81a10176) (ReplayFast.packedGroup 6 0xfca14cc41b09610a562fe8636850f185c670427f8b52219450b824e84e726bc633426b896e108a130c1ed040e2134133425986fe0a1c1c2425392da144435f823983120dfa114c0350ad2168c6718ae4844b085c35e839310ad08161b284dd0d0e16cc2df88cc83e3068c62d41e385be0b2c48d41df8bd21a820ebc77f0f3107562ae8886836707e418683490442337a0d5c3bb19e505ce1d7837502e61aaa0d0c2e1059a06ca0ccc6a10a121e4a0b6c5ff088d058e18788e682830e2c617826f1a2104de3fe82b50cf904c6002888e821f0eb41b982a70d51040e177862d136504062f18cb90d5e1f6207ec31f0f8a03ee331889081f3115c22d85fa81db1a9c35682a1174503ae116843681bf03d442c406d8bde26da035cc3d024101161ca8b20801f073c044800e808708041294025978e183a00ac7a90fae2e82000c001004a02cc07b80431082318405e80b700d60f5c1ea807500ee0e4c3518363106a01144368015110e0c3c3478035058a06440cc81af01f203f4080888912520e6c14c888b10fa15a420d85a10cce10e4252806d111a09ac6108ca080db1704456849f053e1ae430a85630a261172035c6a301ee21041b18043106a01144368015110e01ac1628191035e2224494839b053203ac445887d01da019c19e833b015e085c0ae88650a021c443e7406b8d4603dc420836310da00544f48887061e1a3c41a8043072e0e6406f81af111224a4036806b0019037e4368015110e1a3c1cb839901be1b14081888c81bf0e641cb80f710820d8c00a89e9110e0c3c347804300d6003410680df01da03ec081c1df0e3d03ee1b1888d03aa1afc0c68a0081db0d6403a40df86c6319406f810e80db01b4075c5390d7d01b6034835900ea229c17a816d01be2232035c84106c6010c13c8cbd13c60cf419d888b01d6085c03a80770dfe1bf436e874703ee0c643a4874f1162231c45c877110ca326c43e82e5053230944444015861e1a3c42083630086005444481af058a0e4c1cb8399139601ac362888d11d20034106806d121a037e106807705ea1bfc3f886dd111607dc65c406d835e0d8c17382310baa09742e2803110fa1c7c2688a63101d01ae00a8889074222342f1871f0f3e203c17087530e3101161e783cb020604641c58415121a2de406f800c804b00040598841008603dc4308025110e21ac06c8c61017a02dc1868835008a21b4347839507ba1d5c3ae88ab0ec61e9c0f5837306ea077403581990202089436f406b872a0b12022c6a302320e2c0358191035e222449480450e1a0f441e9800d041a1162035c38b0232221c06c86a301ee01ac36386c5125215cc63d888d07260e745bc800d041a01a4305806d00ea04d41c0816302b609cc28081830d86188c2dd827f0f7e203c2a9854d17a6123c243852080db01a410682f5106625bc29b827308ee17e2035c88701b201ac2b94045808a1afa035c38b02320e4c66d8b79001a01a4022806b04b21502035ca8d19f9011608c838b16f2003410680690c1631b429c80df00e9009643080011082010c01a830d004a21b41ca82c5032206bc07c8889065a2a943ab85010e21009607b80b318c220d40358025035e2222012c0f7016621846308835061a02f401a811900d6222403680ed07260f441e98d070ae61b3c03a876d0ede033c10b807705ea230c4558239004a07ac006888b03da01142dd826081db0e2c08c8b79001a01a407d867901d903ee48280f102fe056a076c11907162de4006820d00d2182c2af85b501bf01a410680de80db03dc0598c61106a01ac44480b7017a12ac351806d111a03b468385730d9e1dbc3ba80d501f622ac46787bb03d62f4c0ed86dd0dc21ecc601868d03ae22d2076c38b02320e4c66d8b790a7614fc006820d00d2182c03a80df85ea20cc29b896f08ee1ef2036c38b0232170417b806d0ae61b3c0678217047200341068069186209843058295008a1ef44b68075151a04da036c39319b61af429d853f0c2a186c03a829f08b901ae1c581190a6a07c427f83d107a61164035884a80032104021827901ee00041b1806d110e03b40d784cd01be21b44b28103019e20d4083850d107903b6036888710820d8c021803501ee22241cd8299111621f42d0841b0ad203b40d08199035620d4081886d0d1e0c3c13b80850e921d3c25384a50ec2231c45c88650b02271415586ff0e421b740988b0a82070f3c4b2838b194d03b6036888710820d8c444829910fa133c3518929008609e4076886d01bf0b140f180de81db133c01a83cf12ca1afc067851f0a36199456d406d8086210400a8889035e01b4362888d01da0b141cc82d481db0054444836310da0f3c1e58965151e272c03a80cf01da003463285c510fa134408387171156233c274831a80db210400a8889035e010c036886d058a0e4c1cc83a105aa2232036c363079e0f2c4b286bf13c60e8454786bd01da14ec3118a8704e605043fe401586c60e6c5b98299084900064308205110e00040d784cd0b910006021884110c2081444380d910f221b445b874911860f741c986a3111224a466d8539000206440d08835071604645bc800d041a01a4305807505ea05b419b4001916e1d24461830d006a221c06c832f07ba0e7c1ce88b10ee21d3c45c8751138609e41f685c90206133c04088f51022)) (q (ReplayFast.packedGroup 6 0x135444441cb83962222314c6c71111188e3da8c9f185d002e23984d90015137e26f88888c4310b436282d51a3e1a1a30fc3530a410896362842d0886089422a461d97222ba4177461986d61b244ac40ff81fe22320cccc4d0331185e09d8d028a9b08042d1828c835307e40d441bb870e06ea198c3ab066114862f185ad04020a32261c201196d0cce221842d08aa153435e85270d0e0ccc1ec400b8842148400584c289231b241e2840888bf022411889cf12850286187868f006a156c0f0874d1006230c3b089070141075e22f841303ae12420f2c1cd03c9155e23c85568c1f073428e460d85a62eda305c737126217aa23ac47508e2114a304c36b0d0e347c22345fb88861af200fc0e5003d0bd612282f48bf3110c35d45f3809e048a2f8c6bd0d761924489818f12da0ac452883d88bc30ef41bf45db94be10222eac35d1555173e1b383f7189229522cac3610b7510ee11a8361067e0cec07486b50b290abe1a48b668543241c26c8a9108e6155a069c0d30211077601d843a81030ee46528405055e05fc4d4404184420d241868035065e18c40ba89b30c7a0a84040804083770be40ee81bb1291172629281f082fb0ef403a817d0801171e05d88b6898722f4261457f8a3e1ac21cec57f07390ae62bf82b8850f0a1c44541378afe04da134c2691115170e60b888a89d715fc275448b8916222a14ec29d11150cc6198888a8b7b31fc44545bb93c6222a2dcc7f1111516d62bf8876868715fc1a145b38afe22022cdc57f14210446088888a8427084c44545999056222a0b3c1671115165e423888a862f0c5c445408d811a222a2cac59b1115164e60c888a8b232b1c445458d905a222a2c5c57f1a4d15ce67d888a8abf28f444545579206222a2a8c9931115153666a888a8a97283444545378afe2ea2295caa31115149e615888a84a309444454521969e222a28ecb6d1115146e53f888a8a332bfc44544ff8a3a222a27aca73111513ce4a7888a846708cc44544ef8b22222a117c22f11151086210888a89d3186444544b98b1a222a25bc61f111508d611a888a896715fc2e344b18b16222a24bc5bb111511e62de888a88e716e4445423f8afe08fa235c57f0c45090e2bf824288b3166444544558b2a222a223c597111511162c9888a8887185c44544278afe109a21cc57f0c5110962bf8424885b16cc4454415877e1af21f9c03f153d020e0d6808287df02f45bd4275870a0e1c13a43ed8b9616021f4c5ef0dda27fc47542eb8d7a1afc1758a4106f90bae00581ff06fd05861758cfe815b0594056816087ab015407480c7128602221e5c0e112750f064ff86af063d0eee34a80a083b70c6434a81da82af123c16f863a82a320343e4854a8283013c44e40ed8dca03b448d4115811204544a140ed898e1762064cbd101da18d2063c4db149d02b60638141015a04d40ab80c9129200a45498406828305440a042f98816101417c83bc876f0d7c57b43ad8bd22fd21d2c38d077a06ac23942f187120e940e38c2f077a0bc21d2c40508160c141de43a186d60b2a047c95f011d0e7624e80710b86193c6408496842300d4108431389a200fc189439b8d1a140c34c403385a600ca010c0210139064e06a8193020d0e5e037809314090bc6178840286c7102c664840486b30d84070844b11390d361ba88f90d350cde36486be82c30e2c0a0816085eb26bc000406d919e24c40fe806c85cb24c446789be855702dc429426980aa16f41314027804e11e420b41df8a1a077a0eec40b080607341de40a58d2a0dd44c18129025609a202dc1dd014a223200fc01f00b502961b586d3014a223c15583c5059e19145558c9f01110b3e1b586d30d0e07ec08a80e5132e1022155c2cb10fa21044308349061a0aac4438423059e0b56607888a85570b2c43e84dd0d0e16cc4458425153a21a2052c84106d61b4c165887d055621841a4830d014a16cc445842510d20b3c067888709ba130a052c30d06920dac36982cb10fa1a1c26e8d1f110e0b3c052888a859f106c1f742cb8b7e2562155c84110fa16bc3698205110e0aac42882cf1112138c16542cf98f2255a165c6d306d61a1c2d9888b0ad20e8a155c6a30da60dac17d82cb0556070c5b142ab8da60814443836b106a0aac44484e303a2268c204849f14bd0b2e17d86d3040a0dac534840b08120e341e083c30a3201d4271849f19e10a464988709138a0a42155c957102a233c62c4291894e12945b58af3114107761b583e1192222344b183010b8233e443e8687028a077468f88870556343432786490946175c524804f042e099c0f682910bf60ad4162c9a711150ad643288c905090aae1b589630602170467c81dd111205142fe82b510aa0aaa15ac36b0b820c0464f861711650aae447885d102a233c62c8989106a080e2f78d0083bb100c2058089057e12e20edc10f0036260c1ba86a90b9e07740518ab68143043c00d83ab12ee1fd44c186a90142076c55c41a1892a0c620b4c68f100a1c7c401880f0ec21ddc0ca816903420fa20bdc5f1050611ac2be412f859e0a9c0b1874f11721bbc3a488c71162081c18780350ad2168c15b8ce50af2010c59d8203049611a401c821f0436310c209877b0efa1dfc3bc87810c1e160420e86fd0bb6035c2968399025e05ea153c03f08a90a3614684430cc6) (q (ReplayFast.packedGroup 6 0xe8c0bb827b90a221840d0c38d076d03461ab866f0c61023e187803f06ae00d4100808f10c22bdc42889bd056e1d243a787610dde0dcc13d8a70819700fc2d483570836133c100856915c60c8413f831108221d4410f821b033e035c5ec408f84420c541a883f3124a0caa00ac0cb108206841e28861002a17f430e8442802b06844af830500ee032c4208015104e0d5c04782850da619242eb820101a106860d0835f10c2032c42086d30bf61af42fe861c834300540658841011e1b4c34386bf193e17ec35e85fd0c3a21840fd8bdf06760634584823e802b032c420808f0da618ac30c836b00b6188443e8687072616a426484dd0d7e0b3c35e88870a3e21842fe841b17221d4c00a40cb8da618ac1808369193e321c065882700b60e4c4d640cb811e0da4369868709920c0464f8c87050a03dc07780cb10a2239441a850d0176068c0d08393077e0f1443688610d5608dc44a85d7110e033c489851b0d7213aa0d0c06f06d20c04369840308120e1c04c886d044e175c35540cb81ee03bc1808c9f06d21b4c643806f00ee023c14282790bde081c068840308121af40658099012218541c782270c2624bc07c8b77000e2e0a068c03507260efc1e2886d10c212540d0868f0e9222c4461876110120ea4196885706e61a7c06882a50a1a0dea065c035050a1b4c31581470c460e3443688510d1e0c3c065884106020da464f8c87185e01dc5ff85ef040e1024430839300b6209c077898f0e9222c4461876110120ea4196885706e61a7c06882a506f7140c284872481970e34428808f0da618ac065882706d6016c31081c30726102416785ef05861e4443040cb8c4621b41c68851019621f40fc808f06ae00fc4de874f0dde22e42f585af049e085c2e140cb8d1e0e844138357129626f2047c5c1085a16fc420887d084a023c1b5835f0d0a209c430855d10d22a74443408f8b8221041bd885103fa16fc43e842d0da618ac64f808f0112016c1c984090c8219140658861110e08842f782b4811f0dec42885bf10fa1704420842d0da6209c04788870836157443089450bde17f4114408f885a170442085bf10fa0dec428803f03fa15a42ce86d3011e21842cd822106a226c439a88c3118e160c5b085fd062a1054436408f993e1b4c14285c1108216fc43e837b10a2023c18281fd15560644617831310690dee2df887d0b82210421682850da60bec64f88e5106a08041bd819101120c4c413437b8922102419bc8610726091a142cc9f0c5e0cdc299868d10a20a142ea4337993e18bc36683370d76158c4af863f01f2074c289837b106918be366862b0c5e0cdc2fc839312be0f241e2805b060a074c24f8861104e19442b282270b7e13540ea88408c5f1b3429c8535132e01d444381d3093e12443268651044e218422186b90b7e2104204887d06d6157441345d5993e09e436685d701f2158c29c899700ea074c24f84910c9e21842fe84430d7210241b488cb1081158e3668337165a1aec4af845d0c7e074c23d856283ab075443e42858b7e21f42e08841085a17bc0fe86cd050a1f2c3a9862f10da26f4174835710c2209c32281d10ba918be1df86bd0d1617f4443841b04510dee31785630a0215942eb86a705f618bc27184d5104e221c05d86ab10da0be41c3835f080e21841c9837a8d571a3c46c46a785f618bc315834508120e4c02d869d904e1a6e0778ce68a27072c28985628d1b17dc3e9468b8a6a1afa0a0c3610282099a33ec96707a61b0c0c482588af707ac3a788b1117220244da857a83c3138c343862d1252001443841ab8a1a3184413846d03da080410381e11082214443685c506d20bfc1798387035605f233cc50d0e990be61c382f90806074c1de43df85e60da43278d0d094602641ef838710c519ae26f84d508450de643882011722263c430886d070e0202137c6530cd50206438835f1aaa3244040895c82ab09bc3de837900ea02640488155005e11dc14d466b8232057c0b281390ff5007e037801e8a8713f42a144e98c5e074c0df84e888cb04ac05a814c882702ec335406388261dfc3c940118022119403146738f76153a337c92507e519b63fa832f10de208a039c07314e919ae1ab82d303f22e3437c40ad815a2d7403383bc8ccf126c0e985648cbf1264328465d8a6a1aea274c075132e13a432743bb8cda0eea1f4c1f907d10c4e1ab831282a3178c0a8434d8d1e0d32087c695021d05ce34a8172846f0d2c11b46598d1e2baa097c353025d0b5e1a582d687e716a41f942a786aa0a9a00ac66f0029021601a808482ef19cc0bb445f86ce117a0eec4d103b9192e33789de8c870d5c4a0449186be12420f2c36703c90bd607b82f487ab0d741ea436386b60d8a1eec34b07b918de1a988dc87431b4c1d0400f80e2003a2a3c5470db1145e2a3851689cf151c27344a38a8e128a250c5470941150e2a385428a83151c2a045658aca22222b1c563111115862b088888acf159c44441cf839e22220e9c1d3111106e60dc8888837b06f444441bf837e2222289c513111107460e888888aab155444444d789ae2222269c4d31111138627088888ab31564444449f893e222224dc49b1111126624c88888a7314e444445338a66222229ac5351111145628a888883930724444462f8dae2222271c4e3111118b636a888889ab) (ReplayFast.packedGroup 6 0x14d40d0c4d5097d067e2df865e82ff187c438417b8f5622e42be81d70c75058e0e48074829708bc006412b8bf2149c2a0411b8496285c43240a58b8a018626f86868033241c3b086890bca07f416985ad16922d6c49b887f167607cc0bd857d16be198c330807d161a00640b98bd100c2029406885070d4a13da077ca5508110346095812d1169032e1cc8b7e815b0bdc4e6408f8fb6193202cc1bf03a601d2005c03500b20d141b5835f06d2209c4308841061a002c110808f0e921d3c46188c70dde0cbc06780d9110e02b443e803f0b5218f2056c4d9182a2b3a047c05906d221041af8786802b137c26a81d4801701641af8861061a0da4420836b104e0d1401a8015111e18ac1f0842d0016023c0568749137a0de442840ad87561a5446189070fea279c4bb8217110e135422a85fd01a1023e00a888f001601641af8861061a0da44208345011e1c8c428408f87561a54186827901421434281850917221d2445888c30ec220244bb816f115d002e02c8681001621b4216805906be2184186836910820dac4138345002a223c36982010e4611b4428883505f60e342b983a5038e019c14f80ad080e11741c984fb02ee056c44380b3034a27c2005c86d00b20d7c430830d06d221041b58827068a00543408201001621f401f85af011e1cec31e408f802a01644368681001621f4216821708aa111c2fe808e801710b4369836906be0dac005849909d215942b384f907f229ac2a283bd07f608e2047c05906d221041af886104020c341a284290846023c5948756811f01641b488410da608041af8861061a0dac4138345002a223c59485af007e087410c82010d1221b401a8737102a010c16180d10fd6032c1c983b30ad6023c41a8b91143e1d3c0c8819f0e86101c37f83870e7e214413685ef07d2052c14040d1819e0c942bf84c0819716bc01f87eb0726023c41a8b91143e1d3c0c888b9080e2d44057c38710a1023e1c481cb080d020601a893105ba0a4202cc035002a223c369862b00b210b434384c90196078426f866b09aa209c34e887d058a111c2228887042e0af4077883518c2046c436808110c20c3406880d9123a023c01f884081030f841dc895d0102165c0578274823720d46308827006a0dc418782770e921d3c46186ef0cda21842a58841007e080456640ef8da601642168687019619ac22285fd088e085c26a888703c21a7441384df002a223c3448035028e0bc4436830f01de21841d587f501b21d5c3ac880111561d8c40b80b7017a0c641ba86b103ee14bc55940ef90fa16340d0884110a220e401f85af174e058a065c6d300b210b43438015111e18ac065883505e221b4077805b07260eac167886081df1b4c00a888f00b210b434380cb106a0bc4436830f0d12209c34e80ef0e92200c18c82ab098e308a077c30f0d120cc4391827a81971a24264842d028e3164401880f120e1d4c37980cb104e31840f88525110e136443e8643108203bc2a5881a8197137468f888717e6111202cc015111e1b4c315805900b60e4c06588410236218418683ab069221b417881bb106a21440fc817f081219e40e8417f8da60164315805b002a223c08d8861075621b40dd8851074221f406588410b520b0c0d9411b80b218ac02d83930236265c072872e823701643698205110e0e84315805b072600544478409032207440e188ef0b11032e315805b07260e8436983010b8226b447b84090d0e078403a811b12f23434251864e80b3209c34d80590726209c00a888f0da6023c42080cb10c20eac1d8886d05e220d4630817f10a20bec313417f84420c3401a86f90e921d3c46186ef065e07bc06c887d15f6221a065c059011e210436980cb106a0bc4436830f034221442f782b681970164047884104020e4c3698c6101960c843a788b915ca17ac2eb885105f610240df817f10fa16fc24c825a82ff01641c9808f1082318410083210e9e1bbc2d18827007e2c1c12740cb80b2023c4208201104e0054236888e811f0e4c4138015111e1b4c31583e10602170420184090d0e0644047886103f605fc19d8231185e01d441a81d301220984236408f8992209c18683ab10da0e2441a8c61140e08dc018888704ce13540f6846c80b3209c00a888f0da6023c42083010b8203bc3438059073a137c26c888702ee1b4c2e0868709be03bc1808015111e218452f833b081206ac1188c2f10690166369808f108203bc413887d00b220d4178886d061e032c4308935071a214447388bb0ba5032e43e85a10ad2005444786d305e221b434a830f0b821a1c18083230196221c26a83a310a20e341ef886308060afc61740cb8b4215a401a841b07ba304c3ab875b04460a443ce8b3080b33184369808f1082170434380ef0602209c00a888f01a2218402c80cb0c9e19442e8843881a3200445b80d91162221c4048c5909a9032e36985c10d0e03bc180862b00b2032c273849f0ab2176a065c3e109aa33a4236809504c1023e4138035002a223c36983570402168c2b48689050a21f4212803f01a22184047883518c211b40658321110e1d243a784d5120e1bbc45c84bf049e010c572851f042e0b0c2eb86b1067617f452f849f0c99023e00a888f0d120d5c36982f110da0c3c0478203056d0a164138015111e1b4c2df868709be13640d58887106a)))) (q (q (ReplayFast.packedGroup 6 0x103c208821b043e21b431b82c1054e1d2416d8215118e035c1f68b68871b138c413438b91562e421c3c2a1110d044636285bf093a0444298864e869f0f841a7882510410236046885084f319f4428423984722142047c08f10a105560aa885084b7096c42841f183e22142056c0ad10a101ce13c8072837706ec428425984b221421bdc61710a103fe13c80fe86f3259c428437395ea21421b8c55f10a105860b0885085d709e417543639a06214207cc27901f103ae075885086c310dc4284119823221421a8c80710a10d0e4a48850868311f4428433390262142198c7db10a10cbe3948850865b09e4497406780ce2142032c06510a10a26144885085fb0bf442842e785ce2142034c06910a109c6138885085e70bcc428430784f20c1a184c27906110c2e13c830a85370a6c428432b84f20e3a192c5f510a10c562fb8850841b0834428420b84162142145c28b10a10bde17b885086230e2c42842ef84f20e420f4c039162d07160e2885081eb0b143a440ab930e03d403785e08083048c05581248027088417782010fae1d4c3af873d13e2004c020418787b633840c382bd03d208fa182c2d317250c0652f840285f722ec5c542f98912178c66642a38c760a8c319416f893a014422940e9893203a2050c2f1131e0284281816e85e30c3433c416f916220243a4876111860c3434483ab0ab622bc4bb850902dd0b462f482d084971364210847309e6092c22342ed8002207a074c1bd0ac9003e074835d0e5e1ec4007805114bd0b7648d8b6b0e950b5e0268c84859f0b0c31c42c58ce2230c46385870b0a17f458a8d5082d705ac2a042bf8bc6291a158cc4d123508ee362844305aa08ec35d41718c1605c2155c5010ac1029e21685fb06660aec2e14099814e12a2015c45108de113c04c802a855319ec2a880e913b21adc275429f853e2142152c61b0c9e0ac435e42918bc61a3c1f082450b3e0a4438f88031016241c3d5888f0c0619a43548b0d075e021a148c68f08cd0a1610a84a50fde13c432542818a462e7a0d8c19d03621bfa0dcc527088619244cb85f082c706e40b14275904e0134673426f840e15f212ac4e103a204920d3c4fd031215020cbc1a7032e0b8a0cac7530eee06543c585e7073e0faa127c03b13e508ee29a842283331fa40cc41758776263a00dc1750ed1004e009801b049d021e31a80870c65009e0138452822f08d423c8116810f021c171422d8bc608b211bc3cf068508c6110898d11923252116cc4f0b5a24c411688910afa07cc621866307dd08b62f185b1115624c44678c4f03e62f0c2ec839b15e507961a48520819b1a2438f880b0f56200c48388c70bc6180c3348569019a2f345ab8b0105be1c1a00ccc0b1006203c40487450f8a00620c3cccb12c905ae22d846a828716841d14121899a172208bc35b0786297c52a8a36805700ac09240e189ca27ec2e284410241031e02781cf024502c644384dd110e0d84074894701c2003405889d30c4a08d421289dc81630d8402480c7016200a44ec893f18e90386443803501d20d8447480e100aa136c00784c10d6e258a070c88706c2278411a842511a502c61b080e9128e038400689e111d2142c118823509b6109405840e181d20d8402484dd024102c61b0850b09ae03a407080b118de061c27e854312ca050a08ac59f0ad2178c347816b0ae902360248a6e80b7045443e805b011a01541ea85c509ca109c11d411586c20454074894304aa0224116411586c20794072826f022a045c13a808d14aa124411b84e284eb2954369861306721022137c26f039a0a12137c27500b607940728a5503da0234248826e84eb0d84606426f911e32dc44641e586c2250c044825502460794271425580b60d8412a804f14be0d020f2c00b03ca023411bc8870e1e223a0f2c3c503f5016e02d888706c2079411b8291045b1374091405b846e07941b082910246138c116826f0726016a137c9d103cb09bc11881e504e909be0f2823706c60d841378a5507e2312213ac0e5067226b403a422d845a07940468963111e320c43e4237846e117a116c1e5113a0f144d641e58d92223c3168689191e0a041528217045a08c40f2808905520aac292808d0c56320c58188190f3a09d402a8c75187e2952155c08d07c2194c3648caf0c5a20dc44b850d18ed0aa61b080e90be604ca0f2c08906c207944d2811e854b0d842e7825d0523013c142ca5f14750a061b0828514be0fdc0278280850b0d844e880e5022e2954140c68304cd09ee44688350bc61434350427591063254442408d811a013c28e408d892e0232137c36104ba117c02785da84db11a42318434837b073c0de807483031aec35f8a5112da0afc0c04261839e126c2b2425b8716030c5bc896d07a20f4c0e088668497085c06781be84730464137423785da022210ec217064a2e6422c4043807a0b6c021421988e61862101c26504ce08cc0f6808917ae0c7a0eac87509c61a1a02bc28d0bba22ac49888cf063230d45d28056832717bc0ea410986b608d43c4407f864a0aa405d88b70ea2270c0c9810905ae01fc1da41f18c5a0be20f7c6ed17210756103828c837f00d450141b38a1a1ee4476413394be29b4674400f818e03a4007893c81c30384061844b026601d2022c0450ffe263a0d5c861111e187457c8246834b) (q (ReplayFast.packedGroup 6 0x1b141b28205050e0f3c4b283db110e1afc06782170a3e09f2009c009002a002c43886c50d4621f40118051104e21040d7835509a200fc2d481a9004e0c4c41a801310da0c4424181ab00ae08dc38b818a8027004c4c7402780a2011a011c00b10e200dc36280230bf20a1c216800900160b541358a088047002c00486c5014d004e347830f006a1d244588761118e1dc440480cb161e2fec2ad88af0dca1ba428485030f2e172c2b785cd01ea1fbc04c837680130024249849d0d8a011421f8023072629444308013001609cc4388167048e009a022c013001621c40048493093a16fc362802314a200dc5044023950a1af435f845d0c3614f403a40138012124c24e85bf0d8a0b2c4b18365068a004c011886d008a01d40b085d7115e203c3a9898f008f080442040458d46149c0d5884080271b1416583450012124c24e801310da008e4b68511150a0112009c207131e22c440485ef115d00262df800b0d8a0024009802310da011c1658963068a081c4c782a511620c1c40486510bae22ba023c00b10e200dc0058871002a004c011886d04e60bb4023876f115626f2023c20f104d008e00980090b7e002c43886c512da14442fd86bd0d7e17f40c681890046011c32885d700a204dc1a7886111960bb2028c00b006e21c2023c6c50012008c00588710b7e0a940098307006f0bd441340238d8a00244b685fb0a221afc29f84270b7e0a94009800b12c61394183845100461122009c0090d8a004c1928315006e25b428880458d7e14f422e40378026175c00485bf001621c4362886d006e258c15280750a4e0b04420403790da00dc1a2800b0026175c43888af101e1d4c31b8026806f004c2eb80090b7e002c43886c5059609cc15280750a4e0b040134013801216fc00a800b10e21b141098651015a0b0c02382cb04e60bb401b820110da01140098860808f16fc36286510c8e17f4056821300120054005804706ca035c4204037866225b412982590d7e0c4401b4047868a0b0c438836f05da004e0098826806f04f40ff4013984a1dbc4558013106a0cbc46e886c802702ec381400980261394005887100de16fc3628009066213d432882730bae1534013c001104d002600a801309ca136403780090a82209c005827310e21b1417a808f0bf1002600984e5001609cc438802709b201bc03885bf0d8a115c07c81b9044e191c29b82ed0bfa113430e841710c2001c00480f3047e1a0419f402780261b142df809309ea19442eb84d909ca1a040498053001621c4362827300ba2b9416087c110da231c0c3811110c1004e03780710b7e005400588710d8a1a1c1a2803700261afc013887b00a6024c02e8a090ca20f3c2eb82c110d9009e36280130d7e0e4c00a85bf00de00dc3438345001621c42288453084e10f419a802705860144198402788a601bc32880271966044c68240138d8a16fc0098091012e022c229864f0ca214ec23b861508b9004e36280150b7e01bc01b8687068a002c43880130c9e19442fe85d7008e1064013822900b9009e013809c80bb01bc038887b00a60bb2023c4510892011c65940138d8a00542df806f006e1a1c1a28429001621c41618303066201742fe808f01ee0d9442088610b46004a047c2ed0bde153202ec6bd072601461f3876f1156233c6224037888614ac27a82131a6204aa00ac00b0d8a00542df84df09321a1c152803700a2017429a85330116159c535830301260dbc22884270886122a045c091012e114421384f480bb1b14005801509be12642df82a500a201bc01b86870bf21afc2b2893f0122067c22884531966109c21e8007066a03c2028c0750a7206042b240378d8a00542df8499054a137c01b805100ea14e4074405180a209842288535084d00de36280150b7e137c343836512c6126400584430b2217ec27a852716fa08f449f83d90a2221ec004856702de11d420b40158d8a002c438803700ba08ec0458015048a0dbc19a83d7079e21b4528849f023618dc3a488c70582175c2b48425006a1a8c43e8827025e023c2fe86b901ea131208dc681002903d62d48b9681171b1401b8035001621c42b485a30d161af42fe887d011621b431b8749118e160420d888681171b1454280150d7e14cc22e86810d8a002c00a8345006e017434586bd0d7e14e443e861b00ea127c2fe85a30402046c2b3808b02c603d418a411b802a002c36286bd0c361afc29c80750a2a19fc14f80f585de0baa045c569006a159c0b1808b08fe10342bc87c10f96231c3a985810642106c41480bb106d017601b80150d8a0d9411d805d0d7a17f406bc61d10c1017611d801506ca0cdc01bc015068a002c4388001104e0db442040158d8a005434385c1108221f400586c5002a08ec34385c1084a0694438805d104e167444382010836035c4308037042e0f6c19d8675149621b40e7849f058215942eb85ef0d72023a01bc41b040215a41a9803510ca046c15a827f0fae1f3c3ea82db059217b42ee80370ea624c43d383190af219943fc84330a5a12b206bc353044203d40f5405d81ee0d54000888710fa080401f855d099e05c45f8827f10c220d410b89170cea001c03381c9093e0bf402e40158d8a00d400588710992138c33584d504e60b542b4838d05ea00042d9888710fa0054100803f08362184571827f030e) (ReplayFast.packedGroup 6 0x48a073c36d0b8a015463a808d124207b4006828d068e242443040e1800a223c31483e1000622340bf8841072616742d5859f10fa10ec361852b10c2069c1ca886d04f20dfc1c2828b18e9035e002888f01a618a4066882707c2000c446817f10820db414783930bfa022c43e805501ae167c21d8861072a21b4073857b03da09a463a84ef06f209640c280e081cf167c2e280550bfa0db42068571144627ec0f5848109de1d3c13287ab059d035e2fe803501ce21cc32d80d7081a2dc2073c2c307c631d40f6828c81af17f41b68a2313f6120420c86330f9a1f942778931119e09a40f689b681a7033441383e1000622340bf884106da0a3c1c98035000a223c4b1887d0b561af435f85fd0a3e022c34581e1110e125c20d85690f9a1604242848d0f9e1f544638931119e1e9c3f189b70aea27143508c4d0c6a07dc217813f059a0b72045c003111a16ac14784890c662d543f2865b0d1e24c4467886d136e15d413d825b023207b4206800d0ca6012404540cd800a223c1f080f700060bd4139888d0c3e0bb2065c535111d032605d86f88183059441a40b586ba0952056c8351a02057a055c0031a45029e186817504ed02661ad8132812f0da40774095861a0e540b44091910e036443040898ad6177c2bb406b800620ba02ec041072d00b61b581ba805301542728497065a31d40038029005a0c5c0354025809e01045574013911e000c344801309ca137468f84e310fa2234443885509121494641828f0b56242c2fe80251082125c2224025911e0014009887109c6000c272887d111a1374147820106d6000c447868918160ffc02e802510d9004e4478005002621c200fc179010d004e00f80130c5a0dac343888f010221044b1849710fa0a442b4886d0286009a00fc0130c5a0dac343859d03a2223c0408689000609140448091051e08040f288610b32007c28e83ff0d5e198c18f80b3024a02542b38cef0ac90246122836b0d0e000c2594089911e130c23940138026000c4478005111a21c41b58687011221b404888410522125a048c013111e0224436800510e20dac3438003111a1a240488473051e0804290876b07fe0d2405980250a162182048c59d000603344464089800a21c41b586870b3a000c44681bb0bd2262440487c50112210430680908113000c4468ce5092d004e44780030a8e004c4368097000a324402d8861061a091401a836b00061a241478c0b1006203c404880b118e241c3a987c50f560264053849710fa12242d582bf0c660b0c2fe844508aa108c119808901ce02cc66c80af02fa013c10140a786d6016c2e280550aae221c5ab85fd0b2216f41198089024a0104091865314ce02ac1fe8c748133180c2cf8569160633944518529010d025e44780030a8e0014648801310da21042618091908200d41b580030d120a3c10085ad1816200c407880900ba085448387530f8a21f42bb84730cc20a84443852512ae2d5c1c985fd088a106425a80cf0e5e1e1a02ec4890b5a080401a88031012202c40689070f8a1eac3dd85d91786017415f840f015e0b0c68a8a31072610040c881c3166e153a009c88f000a3244001854700260a4444780051922024443e84890006151c009805b10c20c3c1b58689092e0a3c60585ab179625845aa880f0586147c29285fd0ea6221c2de820301c61412048c0030a8e004c02d8861006a223c0028c910d120a3c6058961100614941c340139082223c0028c910006151c1b586890bc614842d682010d5e0d2451a83ff10c202cc2858012811f340441a402786d2009a045c069005d0206001888c80e306f4092811f009e2692037c41b0ad2167c2f188af0d1e0454401840f118e1fbc0b68b6a80c3167c080405f861e1a3c168405d85a617a4582405785a607e402f4053839620d2028c8f50215011e09f879508c21aca022c6970e01010e15d8242806f11cc030403186ae1482013c2f303e1004e34780030a8e198c3308569004a11cc4468887111e0a3c60585251006203c4b082510ea621842668201063e209c0598012804b348c47786550cc61a3c446887d110e223c1478c0b09121494401880b13da2f243b089070f560b7c284850302e60322011c5ab107d0056307833280270dac272851d039a0ca2005c357040208b2004c0b501a5000e001800b026221c2001c0130012005400588710d8a21f401a802506da170431081450b4215a447788870836195c0018861068e064c17b808d0046085c111826504be00c40f6820b15c60a34006840f0822177404f88b48047168418680350836195c2b48299058a03743a487c110060c644e28c4d098e07dc0cc4003801200543628013004a17040a288ef006a0db4443862110fa106c32b85690b4203dc44e8023060623844368141042e0c3c34781ed10ca0ad43eb87cf0bba17b43a98931119e02043c98a35138a284c00180c0804b1b1401a800910fa004c00a862b001621c4351884106a600dc436830f0b5e080431b87490ea21d3c10a88c70f1a1bbc45c8043004e0d94102862111de221c2b482c110ca106c14280f50af2271413685cb0436087c5798b6901b60092013c841001621c4362803710da18dc3a488c306a61a8c0138860806f002c43886c510820d4c3518201004621840f587491186009e0d582248047002443e8013002a))) (q (ReplayFast.packedGroup 6 0x101c161887d1a562102092c3dd0eae0e2c4204101899e21f2072c827015704ec000409f8192027a011c0ab00462232007c35f01161f440018013001e1cbc19d8065023e039415e816a814b18b41b480a480b3022c1ad8a6d00b103ce44d80cb023d036e001889b07c20dac0ea84b301b612c408040b5913602bc0998135026d01ce077812f01160194039840506760acc03a84b90136024c259856701e602d2074c7d108090386029889b012a03ac20240298052019c01080f90126049408e84dd130d0306047835f0261008603380c101f203a407085170682008409e40e781de023c200834301ce0e04138828901f204fe06280c3001904f6138800c82771f4404780ef06d6102c09cc405018e0d0a09bc09501ae101c0648342826b027402c4133812a034a088c09502210106020811e82630dcc07a80f106860c0203cc1d3171d019604580d28043019423d847100420a6a038c07101a6102404e830880e301e403880d2825f022c44d840882572b642004123901e20243a987c5152d036e06580da8163031c0588074823f022c06b411b840225ec5e14119840207ba08ac50d09120eb200fc6031006202c46389070f56228c581801f15a1044e2678a2880df241c10a803501b21494266806f095e17f45a0406f842a230c06c852502ee01bc0df41118a3e035a085c4d5019621d434385b7097d040606581a0813f027c06b40ff828e0caa07cc15b106903d60db883480cf019c41a40c5818a20d2079c159106903c60e3883481df070c41a40eb871220d2061c0c3106903a609d883481cf04d441a40e1827220d206dc6bb111d035e35f888e81a71af444740cd8d82223a064c539111d031e1e4888e81630f1c447409f87ae223a04ec4b7111d02561df888e81170f1444740798886223a038c6cd111d01be193821c80d30c3c32c4061861e0a4a02ac34b0b8d012e2d582be809316b4182404386ae0322008c0790021004e10c80128003000443840418a66223a017c0bf017222d2015c9070ec20c3c01a81db04ed00a618888348003000c44680290b3e00ac2f283e101fe081c67287cb0f8a1d1440487e705060004120863b0bfe018460481df002e1e3a000c00110fa001449483e100062234014859f0056064c0bf8345014a2102000c005125200ac001888d005233943e5873d052e2184103888f0852000427183650d0e12cc0308cbd016601c2000c003111a001444783e1104e09cc5c28000805300ac001888d0bca001444783e1040e05fc42082f5092e209c1b681e1005e21f4272896300aa10ec27f8861005215ec185809b148900be2f286f10b561f0c3f2402b819a209c002888f00062234069802b0b3a16ac2cf85ad10fa2104272836d00aa258c0f0843b09fe21841a38049036a048c09280cf01662002015c3e100062234002888f019a209c017887d09ca0a3c0bf884106da01544b185c50c5200ac21d84ff10c20d1c024828d036a07b4020804b029609a2015c0cd104e0f84001888d005e21f40bf884106da001444785c512c60154272804305522274213802a80870014447802f10fa033441383e1000622340bf884112c618a42e2805506da0a3c430834700920a340f68c7504c60b0c1738243100a0712017c02f0bfa0f8401a8003111a001444780cd104e0a3c0bf884106da022c0f085b7092e06942b4888708361f342c08485091a1f3c3ea88c71262233c3d387e3193627142ba86a1189a18d40fb842f027e22d41668b6901b6246a017c003111a001444780cd104e0f84017804309c60a3c0bf884106da1af435d865d031e01bc0e7804f018e0104557833900d101be001888d000a223c4b68a5110da21841a3809480d30de41b6825d06c207b4106828d001a0d1c42488608087000c4468489005e10a41f08035000a223c066882702fe2104074804319c21634058886d022a1a3c1878411197207dc037404387c2000c446817f10820a3c06980cd104e21841868347051a2ff40f6820903ee0b34024804310da1a3c457834d079a203c0d887530dba028c45b404390c20d1c002888f0232010c35e4049868e0124446402f81a60f84001888d000a223c06688270c520a3c0bf884106da03a4017806901ae2182024c83504f60654407404386da001444780430092013c006896d013e21b436e868f03620f32021c26704ba010c24b406988520f3c058889d07ae21b4265804f01d60c3c1a682f9024e20d432981c100ce02740ae8471094100be4138005111e000c44683e10c5205fc42080e906da122406b88610162272c26582f9053a20d42b4841b0ca62b841ac840d001a0124034820d005d035e001888d000a223c314848907c205fc1a38bfd059a0b8406b87571852233c0ce839b180a0ac206bc3e1068e0a340f68827000622340bf884106da215c10b867704bd034e1f08003111a03344138005111e0e4c147817f1082034c31480d701c2039c43e808b000a223c001888d07c205fc420839301ce21f407484890d86147c07885090a060ab41f08003111a05fc4208393000a223c077886d0d1e0e641ca822b123621842ff859481e31a844f5880d07ca19ca077c5010a1a20d41bd825b02320c441b18653001a0df411c813502a60552074c48905862f2c347827910d9039e1b68005111e139402a86c301ce0b9c1bc89ab031a) (q (ReplayFast.packedGroup 6 0x196c3e88013037621b443e848916aa0a8c01f402f80860d14017852100d500be1b58000803708041108791005e215c00d81be8087010c4138001008e020442080070002012c000830f0fa2013a01fc5e3127202e42f189390bb215dc05f803e809f1a3c000800705e6002428685e30d4220343dd880b0f56200c3b0896310fa16ac2448bcb054618cc2fe804f081203340c88cd0809f0f841c980b106ea01dc09482e2809721b43e881ba809302540478407058618d42fe81328087001c00080470fa2023c021803305e6207a023c36b06d2207a021c03301de04e2017c5690eae1d6c49886ef0f3a040c4484023800e02aa007c84100b62182003c009000e00bc007808100460d5c41340238b5a1794103812303bd003e0018245001e000400480130102008c08a887c805f001c00087d1008621b40178345008b148404040438002001c02187d10102179416985ad0d1e01a44398357069217f403288208087001c122800f0002002400187d106d6004c017802310da02042f282d30d1e27b4020c48910f9009605184f6800f21040038207001e00040048039004a1f4404084970d0e17942648c61104e143449c81a3036604444364025801e000400487d10102125c01286870bca347c22285fd10fa077c2d5848916a500fe2b68610800f2104103800f000200e43e88081005e21b4003882700be01342c68c8c800f00043e8800f092e03bc3048145045e001c20480d7012e095c0c6813f0239001e000805b018e02c452a804f065a001c06280de80730da400040338806102c07880b0801f003c00080090072168c019803f008100ce2d187d10082179467282af0f8a20243f3803306ae018443681330bfa0122019c7d110420d7c0194041800620bc1ab81928073081c0078001001200e440f80810bca167c67287c51012077c457828d10da0d14642809501d616d201cc001001200e4040803f99ca1f1440481de80731f441b480810bca33943e28809006732fc017c09501d604cc06b84050806060c4ca400f801e0024017808119ca0b4c3e287e7009621f2017c009010233943e2880903be003c000800910821f441b380ef19ca1f143f388090bca21f402588af058621b404a8408801f00bc0008009010200d40078841055e2182017c001004b1f444b1400980120004017889b023e226c06b80b1006632341f0836902160092019c09506d2226c0588079006603fc01f83e106d2042c01c4033807e0da444d80b100f20f84085808f0066221a01fc3690162074c1f0810b008100be004800101922954017835b00b204ba017c03f191a010c01f800900020324065889b07c202041b480a5012e014c2aa86870b3a125c2b480bb005e21b401382fb19c900be2f1808504ee1aac27687490ea21d3c28789c31172221c430802f10f9010e01f8c8d0002010c01f80450067218401982070ffe27d2022c0cb110d010e01f8c8d000200fc0658039910e025443680b103a60e4c04085e3092a00e43ab89e710c100fe06480090002226c01f80010012032c06480430162009641381d309c60d9c01240439136022c02c80968083209c2718024807f025c0e8882680731a3c4558763119e09dc1ba869f0166049c0a48501015900de029808f080d00ce1c980951946279a017c8c301b206fc1ee80bb099e01fc01a88c307520c341ee8113074e00ec48d80ed094e0112004c02f008e000401980371082000c0048042806f011c01780330002000c44d83e1104e21840e8835d03aa022c202833b01a60cf402080ff09720ae41e54033806e0d2c02a874f0dde1d0c45c8841040e020420985ad0066015c69083e90112141c031403790820c3419185ef0002226c1f08349056e209c0e8836b09c60754009859d00ba0fa407f8501012a159c038809b081100be0238001005e2104001820100720d5c05d832100131d443a789c3117222341ab8201113616b42f1898d1a4229742ec81f310c2141c079835f110e00dc43e8101007e002457940399136209c43081d106ba04bc04f8342805f21040018001005e22341a48b910e92230c3a788b9040200d42d685e3193629742ec87a1016a141c43687ad138e0ea437f81e300722f9a017c003111a0d245c887490e9e22e4100830d000216b42f18c9b1122297408d85d903e61e8405a882700261984283886d10fa036c017841115e6221c06880dd015101ce04e80d2808f2104039804701ca000444d835701022184169835f17ce038401f886d10fa018401b4073808e0394001800111360f84413886106ba138c03981d4808f011c1a58003061a039410385ef11ce1d3c37788b90f56024c214884101020adc2d682d3006611cc13781e90a32075c14a4093840e239c3a786ef111a2104561887c808f039402388270bde000c1038001002615a42c585770f961d4c5c88840808f17bc001830d006a0004011882701b62104040887d110e0d24174811905a6046c3a487510e9e2f9c10a878d117210cc2158b3b008d0176000889b06d6138c06d8405081602c4049805c81cb000444d80e50183030443040e581ca000c446800100a6226c2f18125019604c426986670162035a098c023108213541558118824b178c0008053011e0c8c642889b0262210444384df0b5a046409285010726101c1a180c90ac104c644381250726) (ReplayFast.packedGroup 6 0x1000a006c0064001802e00d4002800d040202042d680070006003c00080090d12143462c802f051e05441ff89ff1006209c1e086610ad615b400a8011017e02e4436800b16561b8c0688704801f00240038861000a00341a4820105e100260008009005e209c00c83230026003c00dc0070986020200cc01310c20014003808104620032009c0130646005c0478827001e03bc1ae801510da00140038689104e00440408035040216bc24485e313120ffc5aa89ed100620242b5860705860b7c48387c508022c0469083930dfe103c34987ac802700244308035104e004404083490bc600640038349061a1a2444c80ef002e001410080a110da004c1b585230a52039c1c983bd005202cc00f89f10a121d244838382803316b400282df02ae00f4505401381de001400b800706d6039c1c983bd146200a440e80b303cd0046009887c80130034002c009104e005c01a8007000a0004316808100060a3c00c884105e60294013887d10da16ac18788af1006203c4058761120e1d4c3d5810f02e6021c301858d191a004200cc081001200c44134009802e00d40038005000218b40408003001200b42ce886d061e0a3c605880310161d8446389070f5605cc00d8841001e006424b401b8102001c0008017006a18b4016886d061e302c4018761120e05cc08788090f8a203c3a988c700060a3c004859d040201a40118b91003607cc5e1801d10c2030428e80b900ee22fa00fc0070d12178c34c880f10121d4c3e280fb0639006e00386031936092463e4019802e001c2b486031146021a005c5ed0015004646189070ec2001c00b849510da0c6c053802b10420e4c31680bb006d0036420800d000e000400b82f30102178c41384bb0032218400885ab003e04242dc886d03da048c457401186d221f400d887d006a178c00386890c0600444438baf16ad00462cf85c506d212ac00881ed05fe026200cc081000e005c0068001104e12ec2f1836905e61a2400c85ab0912007c24b85a50a06142401080bd016e2cac67686010f26131c2bb87c100de0842010c0070b4a142428184d10b56009425580210c0e18043cb87ad0f06107c0198b130dd2066c06a88948067134401d81ad0e360772010c4d1091216ac18680350bc6001c344890b0c6615243f187ed120e1d4c37986a907de27bc083810d076207dc127401f891216ac2f180070d12180c5aa4019864602040038017001a000441384bb06d20bcc344887d0b8a0064010801f0122221c012812102ee149403780bd011e0e4c1d983b10e2a1edc20080830322014200fc03509b2007a012c323002e001c0488887024205dc037808f07261c540954021806a1a2426484cd110e007e12589010aad00660408007002e178c34480050ad2167c00c401b846a045c19d400d9082001c3448017000a00041b582f300b602042f1801b0026125c430808d10fa16ac244801f06e200840068c590a1a2d545e5880d0c0e065c3dd85530a9e13242c788ee803f125c43689610a4a221c26e801e804303bc047835105e60dc41de800d0186008200fc68910da25845aa851f0bfa038c2de800c803702042f18007000a000400b86890ad2167c0078019803e2622008c569000e180c64b81d90f821f1446389070fce279461d828112e21074243848f0021005e00380010036009404086890b5a0b4c0fe85e503260e8c01983450cc6262449b8b4900da1abc18f8809101601f439b80170f8a09bc0bd843110c2093400c82170979006e04080070d1200942d6801b00822d22019c3490325009600d8007000202042f286891312203c3a980250c5a081c65c8033108216344304033840e32e44fa834b1082209c24b8008804b0204003801b0002009443e85ab0326003c25d8826804b020401985ab004900ce00d887c804b020424480070d12179410383a3061a26243578bcb0cc215ac2b688031012336416382d9120e1f1464c857d081e104456287ad0dba140c0124023916203f200dc081000e000400d85a70026020413a8520803702040038689040e1c7c65c880f0ea621040008013009a017c4fa886d02122182008c7830f0a1eb437486910a522c0a005c50f081e1f1c34f40098c5a138c67a40078046001c00080090016006c008802f86ae0112008c0bb0346143404085e303ea1a8440787530e5601540a681270fa200cc01c808b002200bc43640118a1a178c350880f0ea602ec0d1872b029e053401a8a3508ca2d1c096820903ee00fc28685e30d42202c3d5880f0de6200c46381f503460f8436d86fb0086164c34381fb0992033c66780110209010e2b48605187601ec171403f8b3e16ec420403981ee0b5c42f40338d5621b404a802f815e0dfa00dc00b004600040048345008a14341af80810bc61a84407875300aa0da441d400b800e0004019802300720d5c0038001001202042d685e300d200bc43687d10016012407a80f100ea01cc00d80c08017178c2d682010fda1f943a982e50a12002a01cc007000200e4019c08f006603a407a83430fa2100a019c08f018e0d0c3e88032807300e4420402f868a023c1c98095011602c41fa886d092a019c457834d101e049c3a98a4d01f1008e021802f104e080400380010012008c28680810b5a178c35082e510121f943e2898d0aee))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2296142 : (runProg 6 (evenMask 217) (s2296142,get4 s2296142 0) p2296142).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h30 h42 h50 h58 h62 h64 h90 h122 h123 h124
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u126 := (R u124 (R u122 (R u121 Z2973 121) 122) 124)
  have u106 := (R u124 (R u122 (R u121 Z2975 121) 122) 124)
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3921 u42 42) u106 106)
  have u67 := (R (R Z3922 u42 42) u106 106)
  have u26 := (R (R (R Z4025 u42 42) u90 90) u106 106)
  have u33 := (R (R Z4085 u42 42) u106 106)
  have u97 := (R (R Z4086 u42 42) u106 106)
  have u39 := (R (R Z4114 u42 42) u106 106)
  have u103 := (R (R Z4115 u42 42) u106 106)
  have good : Claims4 f s2296142 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3868,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u50 (R u26 Z879 26) 50),Z1653,Z2808⟩,⟨⟨(R u7 Z340 7),Z4109,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1101 u30 30),Z2011,(R u124 (R u122 Z3094 122) 124)⟩,⟨Z559,Z1226,Z2329,Z3385⟩,⟨(R u71 Z739 71),(R Z1497 u125 125),Z2615,Z3642⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3943,(R u65 Z64 65),(R u65 Z64 65)⟩,Z926,Z1799,(R Z2853 u103 103)⟩,⟨⟨(R u1 Z389 1),Z4164,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u7 Z1137 7),(R Z2058 u103 103),(R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64)⟩,⟨Z596,(R (R (R u26 Z1314 26) u30 30) u58 58),Z2383,Z3443⟩,⟨Z770,Z1560,(R u50 Z2650 50),Z3718⟩⟩,⟨⟨⟨(R Z163 u3 3),(R (R Z3990 u42 42) u106 106),(R Z163 u3 3),(R Z163 u3 3)⟩,(R Z968 u67 67),Z1850,Z2892⟩,⟨(R Z462 u42 42),Z1177,(R (R Z2219 u105 105) u123 123),(R Z3262 u123 123)⟩,⟨(R Z647 u69 69),(R Z1392 u123 123),(R Z2430 u103 103),Z3524⟩,⟨Z795,Z1584,(R u124 Z2691 124),Z3775⟩⟩,⟨⟨⟨(R Z269 u5 5),(R (R Z4041 u42 42) u106 106),(R Z269 u5 5),(R Z269 u5 5)⟩,Z1019,(R u37 Z1907 37),(R u57 Z2926 57)⟩,⟨Z522,Z1202,Z2267,Z3322⟩,⟨Z702,Z1428,Z2484,Z3589⟩,⟨(R u1 Z823 1),Z1606,(R u62 Z2762 62),Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3876,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u50 (R u26 Z884 26) 50),Z1657,Z2817⟩,⟨⟨(R u71 Z361 71),(R (R Z4133 u42 42) u106 106),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1105,Z2028,(R u62 (R u57 Z3106 57) 62)⟩,⟨Z570,Z1231,(R u62 Z2343 62),Z3401⟩,⟨(R u71 Z746 71),Z1529,Z2620,Z3654⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3952,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z940 u3 3),Z1818,(R Z2858 u103 103)⟩,⟨Z410,(R u7 Z1146 7),(R (R Z2086 u33 33) u42 42),(R Z3233 u64 64)⟩,⟨Z602,Z1360,Z2392,Z3456⟩,⟨Z774,Z1565,Z2657,Z3724⟩⟩,⟨⟨⟨Z181,Z3995,Z181,Z181⟩,Z972,Z1865,Z2907⟩,⟨(R (R Z490 u90 90) u106 106),Z1187,Z2223,(R u124 Z3297 124)⟩,⟨Z659,(R u26 Z1396 26),Z2439,Z3563⟩,⟨Z799,Z1589,Z2700,Z3782⟩⟩,⟨⟨⟨Z290,Z4046,Z290,Z290⟩,Z1025,(R u37 Z1911 37),(R u57 Z3010 57)⟩,⟨Z529,Z1210,Z2276,Z3328⟩,⟨(R u7 Z707 7),(R u124 Z1438 124),(R u57 (R u50 Z2490 50) 57),Z3610⟩,⟨(R u65 Z849 65),(R (R Z1629 u30 30) u64 64),(R u62 Z2768 62),Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3880,(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R Z914 u90 90) u114 114),(R u50 Z1728 50),(R Z2832 u39 39)⟩,⟨⟨(R u71 Z365 71),Z4140,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1120,(R Z2033 u39 39),(R u57 Z3116 57)⟩,⟨Z577,(R u57 (R u26 Z1244 26) 57),(R Z2351 u42 42),Z3425⟩,⟨Z758,(R (R Z1552 u90 90) u126 126),Z2639,Z3663⟩⟩,⟨⟨⟨Z141,Z3959,Z141,Z141⟩,Z948,Z1831,Z2869⟩,⟨(R (R Z436 u89 89) u105 105),(R u71 Z1163 71),Z2194,Z3237⟩,⟨(R Z621 u5 5),Z1366,(R Z2408 u39 39),Z3501⟩,⟨Z778,Z1571,Z2666,Z3746⟩⟩,⟨⟨⟨Z185,(R (R Z4008 u42 42) u106 106),Z185,Z185⟩,Z995,Z1869,Z2911⟩,⟨Z496,Z1194,Z2241,(R u124 Z3307 124)⟩,⟨Z679,Z1402,(R Z2460 u64 64),Z3569⟩,⟨Z803,Z1594,(R u101 Z2729 101),Z3787⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z4070 u42 42) u106 106),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1054,(R u101 Z1933 101),(R u57 Z3014 57)⟩,⟨(R Z540 u67 67),Z1217,(R u37 Z2290 37),Z3337⟩,⟨(R u7 Z719 7),Z1447,(R u50 Z2557 50),Z3616⟩,⟨(R u26 Z866 26),Z1634,(R u50 Z2772 50),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3884,(R u1 Z42 1),(R u1 Z42 1)⟩,Z919,Z1765,Z2839⟩,⟨⟨(R u71 Z369 71),Z4149,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1127,Z2054,(R (R u62 (R Z3179 u58 58) 62) u64 64)⟩,⟨Z586,(R (R (R u26 Z1310 26) u30 30) u58 58),(R (R Z2378 u106 106) u126 126),Z3434⟩,⟨Z764,Z1556,(R Z2645 u123 123),Z3691⟩⟩,⟨⟨⟨Z158,Z3980,Z158,Z158⟩,Z958,Z1842,(R Z2883 u64 64)⟩,⟨(R u26 Z446 26),(R u71 Z1171 71),Z2203,Z3257⟩,⟨Z631,Z1384,Z2418,Z3510⟩,⟨Z788,Z1580,(R u124 Z2681 124),Z3759⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4013,(R Z189 u67 67),(R Z189 u67 67)⟩,Z1003,(R u101 Z1892 101),(R u57 Z2922 57)⟩,⟨Z503,Z1198,(R u124 Z2257 124),(R Z3314 u126 126)⟩,⟨Z697,Z1411,Z2479,Z3575⟩,⟨Z811,Z1600,(R u50 Z2754 50),Z3818⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4075,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1076,(R u101 Z1938 101),(R u124 (R u122 Z3090 122) 124)⟩,⟨Z547,Z1222,(R u101 Z2304 101),Z3353⟩,⟨(R u7 Z725 7),Z1487,(R (R u50 Z2565 50) u58 58),Z3620⟩,⟨(R u26 Z875 26),Z1642,(R (R Z2800 u114 114) u126 126),Z3853⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3873,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u50 Z880 50),Z1654,Z2811⟩,⟨⟨(R u7 Z341 7),Z4110,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1102 u30 30),Z2022,(R u124 Z3095 124)⟩,⟨Z567,Z1227,(R u62 Z2332 62),Z3386⟩,⟨(R u71 Z740 71),(R (R Z1498 u89 89) u125 125),Z2616,Z3644⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3944,(R u65 Z65 65),(R u65 Z65 65)⟩,Z932,(R (R (R Z1813 u67 67) u97 97) u103 103),(R Z2855 u103 103)⟩,⟨(R u1 Z392 1),(R u7 Z1139 7),(R Z2059 u103 103),Z3211⟩,⟨Z597,Z1341,Z2385,Z3445⟩,⟨Z771,Z1562,(R u50 Z2651 50),Z3719⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3991,(R Z164 u3 3),(R Z164 u3 3)⟩,(R Z969 u67 67),Z1852,Z2894⟩,⟨Z467,Z1182,(R (R Z2220 u105 105) u123 123),(R (R Z3263 u123 123) u125 125)⟩,⟨(R Z649 u69 69),(R (R Z1393 u89 89) u123 123),(R Z2432 u103 103),Z3531⟩,⟨Z796,Z1585,Z2692,Z3776⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4042,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1020,(R u37 Z1908 37),(R u57 Z2927 57)⟩,⟨Z523,Z1203,(R u124 Z2268 124),Z3324⟩,⟨Z703,(R u124 Z1429 124),Z2485,Z3591⟩,⟨(R u1 Z830 1),Z1611,(R u62 (R u50 Z2764 50) 62),Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3877,(R u65 Z31 65),(R u65 Z31 65)⟩,Z891,Z1658,Z2824⟩,⟨⟨(R u71 Z362 71),(R (R Z4135 u42 42) u106 106),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1107,Z2029,(R u62 (R u57 Z3110 57) 62)⟩,⟨Z571,Z1232,Z2344,Z3412⟩,⟨(R u71 Z748 71),Z1534,Z2626,Z3656⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3953,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z943 u3 3),Z1822,Z2859⟩,⟨(R u65 Z415 65),(R u7 Z1148 7),Z2170,(R Z3234 u64 64)⟩,⟨Z605,Z1363,Z2394,Z3458⟩,⟨Z775,Z1566,(R u50 Z2659 50),Z3733⟩⟩,⟨⟨⟨Z182,Z3998,Z182,Z182⟩,Z992,Z1866,Z2908⟩,⟨(R (R Z491 u90 90) u106 106),Z1189,Z2228,Z3298⟩,⟨Z667,(R u26 Z1397 26),(R Z2456 u64 64),Z3564⟩,⟨Z800,Z1590,(R u37 Z2703 37),Z3783⟩⟩,⟨⟨⟨Z293,Z4049,Z293,Z293⟩,(R Z1046 u5 5),(R u37 Z1912 37),(R u57 Z3011 57)⟩,⟨Z531,Z1212,(R u37 Z2278 37),Z3331⟩,⟨(R u7 Z713 7),(R u124 Z1439 124),(R u57 (R u50 Z2493 50) 57),Z3613⟩,⟨(R (R Z859 u89 89) u113 113),(R (R Z1630 u30 30) u64 64),Z2769,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3881,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z915 u90 90) u114 114),(R (R Z1734 u33 33) u42 42),Z2833⟩,⟨⟨(R u71 Z366 71),Z4142,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1121,Z2049,(R u57 Z3117 57)⟩,⟨Z578,(R u57 (R u26 Z1245 26) 57),Z2359,Z3427⟩,⟨Z759,Z1553,(R (R Z2641 u113 113) u123 123),Z3665⟩⟩,⟨⟨⟨Z155,Z3960,Z155,Z155⟩,Z950,Z1833,(R Z2880 u64 64)⟩,⟨Z440,(R u71 Z1165 71),Z2195,Z3245⟩,⟨Z626,Z1372,Z2411,Z3505⟩,⟨Z780,Z1572,(R u124 Z2678 124),Z3752⟩⟩,⟨⟨⟨Z186,Z4009,Z186,Z186⟩,Z996,Z1870,(R u57 Z2919 57)⟩,⟨Z497,Z1195,Z2254,(R u124 Z3308 124)⟩,⟨Z680,(R u26 Z1405 26),(R Z2461 u64 64),Z3570⟩,⟨Z804,Z1595,(R u101 Z2742 101),Z3789⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4071,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1058,(R u101 Z1934 101),(R u57 Z3015 57)⟩,⟨(R Z541 u67 67),Z1219,(R u37 Z2291 37),Z3339⟩,⟨(R u7 Z720 7),(R Z1469 u30 30),(R u50 Z2560 50),Z3617⟩,⟨(R u50 Z868 50),Z1636,(R u62 Z2773 62),Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3885,(R u1 Z43 1),(R u1 Z43 1)⟩,Z921,Z1773,Z2841⟩,⟨⟨(R u71 Z370 71),Z4152,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1128,Z2055,(R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64)⟩,⟨Z590,(R (R (R u26 Z1311 26) u30 30) u58 58),(R (R Z2380 u106 106) u126 126),Z3436⟩,⟨Z765,Z1557,(R (R Z2646 u113 113) u123 123),Z3701⟩⟩,⟨⟨⟨Z159,Z3982,Z159,Z159⟩,Z961,Z1843,(R Z2885 u64 64)⟩,⟨(R u26 Z452 26),(R u71 Z1172 71),Z2205,(R (R Z3258 u123 123) u125 125)⟩,⟨Z635,(R (R Z1389 u89 89) u123 123),Z2420,Z3512⟩,⟨Z790,Z1581,(R u124 Z2682 124),Z3762⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4034,(R Z190 u67 67),(R Z190 u67 67)⟩,Z1004,(R u101 Z1901 101),(R u57 Z2923 57)⟩,⟨Z506,Z1199,Z2258,Z3317⟩,⟨Z699,Z1425,Z2481,Z3577⟩,⟨(R u1 Z814 1),Z1603,(R u62 Z2755 62),Z3820⟩⟩,⟨⟨⟨(R u7 Z337 7),Z4078,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1080,(R u101 Z1939 101),(R u124 (R u122 Z3091 122) 124)⟩,⟨Z550,Z1223,(R u101 Z2311 101),Z3372⟩,⟨Z728,(R Z1494 u89 89),(R (R u50 Z2566 50) u58 58),Z3632⟩,⟨Z876,Z1643,(R (R Z2804 u114 114) u126 126),Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3874,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R u26 Z881 26),Z1655,Z2813⟩,⟨⟨(R u7 Z342 7),Z4113,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1103,Z2023,(R u124 Z3098 124)⟩,⟨Z568,Z1228,Z2333,Z3388⟩,⟨(R u71 Z742 71),(R (R Z1499 u89 89) u125 125),Z2618,Z3651⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3945,(R u65 Z66 65),(R u65 Z66 65)⟩,Z935,(R (R (R Z1814 u67 67) u97 97) u103 103),(R Z2856 u103 103)⟩,⟨(R u1 Z398 1),(R u7 Z1141 7),(R u57 Z2076 57),Z3231⟩,⟨Z598,Z1358,Z2388,Z3446⟩,⟨Z772,Z1563,Z2653,Z3721⟩⟩,⟨⟨⟨Z179,Z3992,Z179,Z179⟩,Z970,Z1853,Z2903⟩,⟨Z477,Z1184,(R Z2221 u123 123),(R u124 Z3295 124)⟩,⟨(R Z651 u69 69),Z1394,(R Z2434 u103 103),Z3534⟩,⟨Z797,Z1586,(R u124 Z2693 124),Z3778⟩⟩,⟨⟨⟨Z285,Z4043,Z285,Z285⟩,Z1021,(R u37 Z1909 37),(R u57 Z2928 57)⟩,⟨Z525,Z1205,(R u124 Z2269 124),Z3325⟩,⟨Z704,(R u124 Z1430 124),Z2486,Z3593⟩,⟨(R u65 Z840 65),Z1614,(R u50 Z2766 50),Z3827⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3878,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z902,Z1712,(R Z2829 u39 39)⟩,⟨⟨(R u71 Z363 71),(R (R Z4136 u42 42) u106 106),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1109,Z2030,(R u62 (R u57 Z3111 57) 62)⟩,⟨Z572,(R u57 (R u26 Z1239 26) 57),(R u62 Z2345 62),Z3415⟩,⟨(R u71 Z749 71),Z1540,Z2627,Z3658⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3955,(R u65 Z71 65),(R u65 Z71 65)⟩,Z945,Z1825,Z2863⟩,⟨(R u65 Z418 65),(R u7 Z1149 7),Z2191,(R Z3235 u64 64)⟩,⟨Z609,Z1364,Z2395,Z3463⟩,⟨Z776,Z1568,(R u50 Z2660 50),Z3739⟩⟩,⟨⟨⟨Z183,Z4002,Z183,Z183⟩,Z993,Z1867,Z2909⟩,⟨(R (R Z492 u90 90) u106 106),Z1191,Z2230,Z3299⟩,⟨(R Z675 u30 30),Z1399,(R Z2458 u64 64),Z3566⟩,⟨Z801,Z1591,(R u37 Z2710 37),Z3784⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R Z4056 u42 42) u106 106),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,(R Z1049 u5 5),(R u37 Z1913 37),(R u57 Z3012 57)⟩,⟨Z535,Z1213,(R u37 Z2281 37),Z3333⟩,⟨(R u7 Z714 7),(R u124 Z1440 124),(R u57 (R u50 Z2497 50) 57),Z3614⟩,⟨Z864,(R (R Z1632 u30 30) u64 64),(R u62 (R u50 Z2770 50) 62),Z3832⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3882,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z916 u90 90) u114 114),(R (R (R Z1759 u97 97) u106 106) u114 114),Z2834⟩,⟨⟨(R u71 Z367 71),Z4143,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1123,Z2051,(R u57 Z3118 57)⟩,⟨Z579,(R u57 Z1248 57),Z2370,Z3432⟩,⟨Z761,Z1554,(R (R Z2642 u113 113) u123 123),Z3666⟩⟩,⟨⟨⟨Z156,(R (R Z3971 u42 42) u106 106),Z156,Z156⟩,Z952,Z1839,(R Z2881 u64 64)⟩,⟨Z441,(R u71 Z1167 71),Z2196,Z3246⟩,⟨Z628,Z1373,Z2414,Z3508⟩,⟨Z785,Z1577,Z2679,Z3756⟩⟩,⟨⟨⟨Z187,Z4010,Z187,Z187⟩,Z999,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u57 Z2920 57)⟩,⟨Z499,Z1196,(R u124 Z2255 124),(R u124 Z3309 124)⟩,⟨Z682,(R u26 Z1406 26),Z2468,Z3572⟩,⟨Z808,Z1597,(R (R Z2748 u113 113) u125 125),Z3791⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z4072,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,(R Z1072 u69 69),(R u101 Z1936 101),(R Z3024 u60 60)⟩,⟨(R Z545 u67 67),Z1220,(R u37 Z2294 37),Z3341⟩,⟨(R u7 Z722 7),(R Z1470 u30 30),(R (R u50 Z2562 50) u58 58),Z3618⟩,⟨(R u26 Z869 26),Z1638,Z2783,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3886,(R u1 Z44 1),(R u1 Z44 1)⟩,Z922,(R (R (R Z1787 u3 3) u33 33) u39 39),Z2843⟩,⟨⟨Z386,Z4158,Z386,Z386⟩,Z1129,Z2056,(R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64)⟩,⟨Z593,(R (R u26 Z1312 26) u58 58),(R (R Z2381 u106 106) u126 126),Z3437⟩,⟨Z768,Z1558,Z2647,Z3703⟩⟩,⟨⟨⟨Z160,Z3984,Z160,Z160⟩,(R Z964 u67 67),Z1846,Z2887⟩,⟨(R u26 Z454 26),(R u71 Z1174 71),Z2214,(R (R Z3259 u123 123) u125 125)⟩,⟨Z637,(R (R Z1390 u89 89) u123 123),Z2424,Z3515⟩,⟨Z791,Z1582,Z2683,Z3763⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4035,(R Z191 u67 67),(R Z191 u67 67)⟩,Z1017,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u57 Z2924 57)⟩,⟨Z509,Z1200,(R u124 Z2259 124),Z3319⟩,⟨Z700,Z1426,Z2482,Z3578⟩,⟨(R u1 Z817 1),Z1604,(R u62 (R u50 Z2758 50) 62),Z3823⟩⟩,⟨⟨⟨(R u7 Z338 7),(R (R Z4105 u42 42) u106 106),(R u7 Z338 7),(R u7 Z338 7)⟩,(R Z1097 u30 30),(R u101 Z1940 101),(R u124 (R u122 Z3092 122) 124)⟩,⟨Z557,Z1224,(R u101 Z2317 101),Z3382⟩,⟨(R u71 Z733 71),(R (R Z1495 u89 89) u125 125),(R (R u50 Z2567 50) u58 58),Z3633⟩,⟨(R u50 Z877 50),Z1647,Z2806,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3875,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u50 (R u26 Z882 26) 50),Z1656,Z2815⟩,⟨⟨(R u7 Z344 7),(R (R Z4132 u42 42) u106 106),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1104,Z2025,(R u124 (R Z3103 u123 123) 124)⟩,⟨Z569,Z1229,(R u62 Z2339 62),Z3390⟩,⟨(R u71 Z745 71),Z1528,Z2619,Z3653⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3951 u42 42) u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z938 u3 3),(R (R (R Z1817 u67 67) u97 97) u103 103),(R Z2857 u103 103)⟩,⟨(R u1 Z405 1),(R u7 Z1145 7),(R u57 Z2080 57),(R Z3232 u64 64)⟩,⟨Z599,Z1359,Z2389,Z3449⟩,⟨Z773,Z1564,Z2654,Z3722⟩⟩,⟨⟨⟨Z180,Z3994,Z180,Z180⟩,Z971,Z1854,Z2906⟩,⟨(R (R Z489 u90 90) u106 106),Z1186,(R (R Z2222 u105 105) u123 123),(R u124 Z3296 124)⟩,⟨Z652,(R u26 Z1395 26),Z2435,Z3545⟩,⟨Z798,Z1588,(R Z2696 u114 114),Z3780⟩⟩,⟨⟨⟨Z287,Z4045,Z287,Z287⟩,Z1022,(R u37 Z1910 37),(R (R u57 Z2929 57) u58 58)⟩,⟨Z526,Z1209,(R Z2271 u106 106),Z3327⟩,⟨Z705,Z1437,Z2487,Z3596⟩,⟨(R u65 Z843 65),(R (R Z1628 u30 30) u64 64),(R u62 Z2767 62),Z3828⟩⟩⟩,⟨⟨⟨⟨Z35,Z3879,Z35,Z35⟩,(R (R Z912 u90 90) u114 114),(R u50 Z1724 50),(R Z2830 u39 39)⟩,⟨⟨(R u71 Z364 71),(R (R Z4139 u42 42) u106 106),(R u71 Z364 71),(R u71 Z364 71)⟩,Z1115,Z2031,(R u62 (R u57 Z3112 57) 62)⟩,⟨Z576,(R u57 (R u26 Z1242 26) 57),(R u62 Z2349 62),Z3424⟩,⟨(R u71 Z751 71),(R (R Z1551 u90 90) u126 126),Z2630,Z3661⟩⟩,⟨⟨⟨Z87,Z3956,Z87,Z87⟩,Z947,Z1829,Z2866⟩,⟨(R u65 Z424 65),(R u71 Z1161 71),Z2193,(R Z3236 u64 64)⟩,⟨Z611,Z1365,Z2401,Z3469⟩,⟨Z777,Z1569,(R u50 Z2663 50),Z3745⟩⟩,⟨⟨⟨Z184,Z4005,Z184,Z184⟩,Z994,Z1868,Z2910⟩,⟨Z493,Z1193,Z2232,Z3300⟩,⟨(R Z678 u30 30),Z1400,(R Z2459 u64 64),Z3568⟩,⟨Z802,Z1592,(R u37 Z2716 37),Z3786⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4057,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1051,(R u101 Z1932 101),(R u57 Z3013 57)⟩,⟨Z538,Z1215,(R u37 Z2285 37),Z3335⟩,⟨(R u7 Z716 7),(R Z1441 u90 90),(R u57 Z2499 57),Z3615⟩,⟨Z865,Z1633,(R u62 (R u50 Z2771 50) 62),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3883,(R u1 Z40 1),(R u1 Z40 1)⟩,Z917,(R (R (R Z1763 u97 97) u106 106) u114 114),Z2837⟩,⟨⟨(R u71 Z368 71),Z4146,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1126,Z2053,(R u57 Z3123 57)⟩,⟨Z581,(R u26 Z1302 26),(R (R Z2376 u106 106) u126 126),Z3433⟩,⟨Z762,Z1555,(R (R Z2644 u113 113) u123 123),Z3670⟩⟩,⟨⟨⟨Z157,Z3972,Z157,Z157⟩,Z956,Z1841,Z2882⟩,⟨(R u26 Z443 26),(R u71 Z1169 71),Z2201,Z3247⟩,⟨Z629,Z1375,Z2415,Z3509⟩,⟨Z787,Z1579,Z2680,Z3758⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4012,(R Z188 u67 67),(R Z188 u67 67)⟩,Z1002,(R u101 Z1891 101),(R u57 Z2921 57)⟩,⟨Z500,Z1197,Z2256,Z3310⟩,⟨Z683,(R u26 Z1408 26),Z2469,Z3574⟩,⟨Z809,Z1598,Z2753,Z3792⟩⟩,⟨⟨⟨Z334,Z4074,Z334,Z334⟩,(R Z1075 u69 69),(R u101 Z1937 101),(R u124 (R u122 Z3089 122) 124)⟩,⟨Z546,Z1221,Z2299,Z3351⟩,⟨(R u7 Z723 7),(R Z1472 u30 30),(R (R u50 Z2563 50) u58 58),Z3619⟩,⟨(R u50 (R u26 Z873 26) 50),Z1641,Z2795,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3940,(R u65 Z63 65),(R u65 Z63 65)⟩,Z924,(R (R (R Z1791 u3 3) u33 33) u39 39),Z2850⟩,⟨⟨Z387,Z4161,Z387,Z387⟩,(R u7 Z1135 7),Z2057,(R u62 (R (R Z3183 u30 30) u58 58) 62)⟩,⟨Z595,(R (R (R u26 Z1313 26) u30 30) u58 58),Z2382,Z3439⟩,⟨Z769,Z1559,(R u50 Z2648 50),Z3716⟩⟩,⟨⟨⟨Z161,Z3987,Z161,Z161⟩,(R Z966 u67 67),Z1849,Z2888⟩,⟨(R u26 Z457 26),(R u71 Z1175 71),(R (R Z2217 u105 105) u123 123),(R (R Z3260 u123 123) u125 125)⟩,⟨Z644,(R (R Z1391 u89 89) u123 123),Z2427,Z3519⟩,⟨Z794,Z1583,(R u124 Z2690 124),Z3764⟩⟩,⟨⟨⟨Z267,Z4038,Z267,Z267⟩,Z1018,(R u37 Z1906 37),(R u57 Z2925 57)⟩,⟨(R Z514 u3 3),Z1201,(R u124 Z2266 124),Z3321⟩,⟨Z701,(R u124 Z1427 124),Z2483,Z3579⟩,⟨(R u1 Z821 1),Z1605,(R u50 Z2760 50),Z3824⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4107,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1098 u30 30),Z1957,(R u124 (R u122 Z3093 122) 124)⟩,⟨Z558,Z1225,(R (R Z2325 u105 105) u125 125),Z3384⟩,⟨(R u71 Z736 71),(R (R Z1496 u89 89) u125 125),Z2594,Z3635⟩,⟨(R u26 Z878 26),Z1651,Z2807,Z3866⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2296142 ok2296142)
