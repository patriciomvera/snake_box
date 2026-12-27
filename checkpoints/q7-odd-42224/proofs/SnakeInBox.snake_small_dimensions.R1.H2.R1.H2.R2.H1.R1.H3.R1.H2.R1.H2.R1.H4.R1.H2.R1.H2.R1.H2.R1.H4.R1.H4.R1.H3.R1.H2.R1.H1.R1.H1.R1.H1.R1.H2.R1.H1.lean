import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2464635 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293443) (lf 57349) (lf 57349)) (node (lf 2617548835) (lf 12214362166) (lf 2617548835) (lf 2617548835)) (lf 139101174472877) (lf 1843297)) (node (node (lf 253969) (lf 3440961) (lf 253969) (lf 253969)) (node (lf 128104984289447) (lf 17046683720) (lf 128104984289447) (lf 128104984289447)) (lf 46734412128261) (lf 9076870067985174806694)) (node (node (lf 30238650343447) (lf 3506557) (lf 30238650343447) (lf 30238650343447)) (lf 12819226795) (lf 5704933395) (lf 140203773485287)) (node (node (lf 85835946946058649289785356) (lf 102265050841116) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 100617327796375) (lf 123159866687700) (lf 966760))) (node (node (node (lf 1089541) (lf 3326223) (lf 1089541) (lf 1089541)) (node (lf 55528894275619) (lf 13893058618) (lf 55528894275619) (lf 55528894275619)) (lf 106115691405495) (lf 7181475939)) (node (node (lf 3288604689) (lf 3391829) (lf 3288604689) (lf 3288604689)) (node (lf 10994736874783114616866) (lf 125358553464916) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 48933166948361) (lf 7584161865)) (node (node (lf 1253401) (lf 12214255623) (lf 1253401) (lf 1253401)) (lf 62126769446953) (lf 12544182333624451366932) (lf 974947)) (node (node (lf 8117414157133615939732) (lf 102265856147496) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 101717040758936) (lf 1810525) (lf 16980598971))) (node (node (node (lf 13221666949) (lf 3277089) (lf 13221666949) (lf 13221666949)) (node (lf 774711505958748292) (lf 123158187999296) (lf 774711505958748292) (lf 774711505958748292)) (lf 7084410014100092207262) (lf 13134568226422340206628)) (node (node (lf 1812127763) (lf 3539297) (lf 1812127763) (lf 1812127763)) (node (lf 90671650296583557193433100) (lf 126459138850916) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 5436448837) (lf 16846282987)) (node (node (lf 101715094446217) (lf 15301927012) (lf 101715094446217) (lf 101715094446217)) (lf 3691421747) (lf 122610110881943) (lf 2023651)) (node (node (lf 12819095707) (lf 100067101294636) (lf 12819095707) (lf 12819095707)) (lf 9224227824150620029082) (lf 121510733455517) (lf 16980549869))) (node (node (node (lf 40134926082057) (lf 3391797) (lf 40134926082057) (lf 40134926082057)) (node (lf 127005875298467) (lf 15436636262) (lf 127005875298467) (lf 127005875298467)) (lf 12953526449) (lf 1892455)) (node (node (lf 46732801155093) (lf 3309935) (lf 46732801155093) (lf 46732801155093)) (lf 8707655931444491223180) (lf 778319) (lf 130307900350637)) (node (node (lf 87421711769747) (lf 13087473688) (lf 87421711769747) (lf 87421711769747)) (lf 1387137825643986964) (lf 5973401673) (lf 974951)) (node (node (lf 88521357631641) (lf 12482723892) (lf 88521357631641) (lf 88521357631641)) (lf 35738221977629) (lf 9298167940976408625308) (lf 140203773386943)))) (node (node (node (node (lf 286739) (lf 3416479) (lf 286739) (lf 286739)) (node (lf 11208532131) (lf 13893025846) (lf 11208532131) (lf 11208532131)) (lf 1135011022429847708) (lf 12986944728738332016672)) (node (node (lf 1187975) (lf 3547567) (lf 1187975) (lf 1187975)) (node (lf 128105521225897) (lf 14362992726) (lf 128105521225897) (lf 128105521225897)) (lf 117111747289221) (lf 57731273498665)) (node (node (lf 87421443301523) (lf 3408255) (lf 87421443301523) (lf 87421443301523)) (lf 16040583343) (lf 14295916691) (lf 1144045712696983758)) (node (node (lf 121506840682651) (lf 13892812828) (lf 121506840682651) (lf 121506840682651)) (lf 7010591510958326464662) (lf 6241869851) (lf 852056))) (node (node (node (lf 4630585349) (lf 3227927) (lf 4630585349) (lf 4630585349)) (node (lf 55528894308389) (lf 125356808634426) (lf 55528894308389) (lf 55528894308389)) (lf 106115691372719) (lf 15369789603)) (node (node (lf 9731940489) (lf 3424599) (lf 9731940489) (lf 9731940489)) (node (lf 102815948431523) (lf 139652204838996) (lf 102815948431523) (lf 102815948431523)) (lf 876635) (lf 108807456308923179341512744)) (node (node (lf 10330573015638421454868) (lf 12886007872) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 97318524526761) (lf 121510330785941) (lf 1007699)) (node (node (lf 2214846491) (lf 11274879016) (lf 2214846491) (lf 2214846491)) (lf 94905178124558541550665770) (lf 68725987057749) (lf 16846250171))) (node (node (node (lf 188423) (lf 3227943) (lf 188423) (lf 188423)) (node (lf 30239321546787) (lf 138551351017536) (lf 30239321546787) (lf 30239321546787)) (lf 1581121) (lf 130307766132963)) (node (node (lf 14161191059) (lf 3424613) (lf 14161191059) (lf 14161191059)) (node (lf 130304007577771) (lf 15435956326) (lf 130304007577771) (lf 130304007577771)) (lf 14832771277) (lf 1941613)) (node (node (lf 7969714099905612644488) (lf 16912449543) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3959873587) (lf 9076798002144061571270) (lf 2056403)) (node (node (lf 14966841503) (lf 11543314476) (lf 14966841503) (lf 14966841503)) (lf 1548349) (lf 123709890928797) (lf 9335178535360133824700))) (node (node (node (lf 92919001325701) (lf 3522869) (lf 92919001325701) (lf 92919001325701)) (node (lf 8486322021408760414342) (lf 16913031292) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 581699) (lf 108203214755541699262988326)) (node (node (lf 86321931657363) (lf 3482023) (lf 86321931657363) (lf 86321931657363)) (lf 3288719399) (lf 1827023) (lf 130307497500845)) (node (node (lf 102815008776339) (lf 116558433779736) (lf 102815008776339) (lf 102815008776339)) (lf 30239992635415) (lf 53332287332377) (lf 8523800663)) (node (node (lf 123705863954585) (lf 647220) (lf 123705863954585) (lf 123705863954585)) (lf 68723839311901) (lf 69825498701911) (lf 17114603713)))) (node (node (node (node (lf 1335429) (lf 3547567) (lf 1335429) (lf 1335429)) (node (lf 11476983971) (lf 125356540198966) (lf 11476983971) (lf 11476983971)) (lf 69823350956091) (lf 15101321433)) (node (node (lf 1433735) (lf 3195211) (lf 1433735) (lf 1433735)) (node (lf 8560118005452542083208) (lf 15436734566) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 954875284410613892) (lf 7047274569)) (node (node (lf 118208171548823) (lf 10201653272) (lf 118208171548823) (lf 118208171548823)) (lf 62125695688749) (lf 8043744303020015894674) (lf 62129856946281)) (node (node (lf 121506572230797) (lf 125354795368476) (lf 121506572230797) (lf 121506572230797)) (lf 9076653869361651826838) (lf 14967087323) (lf 8389615707))) (node (node (node (lf 9463472261) (lf 3490073) (lf 9463472261) (lf 9463472261)) (node (lf 88255274378863047984037892) (lf 139650460008506) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 140200686117023) (lf 8634112179769926238370)) (node (node (lf 14026940553) (lf 3277149) (lf 14026940553) (lf 14026940553)) (node (lf 129204361715875) (lf 14362214486) (lf 129204361715875) (lf 129204361715875)) (lf 1794253) (lf 15638233256)) (node (node (lf 84122774184073) (lf 1695751) (lf 84122774184073) (lf 84122774184073)) (lf 97318390276241) (lf 9003002018649834406036) (lf 679987)) (node (node (lf 2080595991) (lf 117659019165736) (lf 2080595991) (lf 2080595991)) (lf 103916399648923) (lf 68725718556749) (lf 1711436586065690684))) (node (node (node (lf 1237127) (lf 3408169) (lf 1237127) (lf 1237127)) (node (lf 88859811084653856798556166) (lf 1695811) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 11806208975238779502624) (lf 130307766132901)) (node (node (lf 14161240211) (lf 3359079) (lf 14161240211) (lf 14161240211)) (node (lf 130303739125901) (lf 17046683760) (lf 130303739125901) (lf 130303739125901)) (lf 13758931085) (lf 68727060930661)) (node (node (lf 7969822190145161560200) (lf 85772107743256) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12282388627) (lf 9076798002144061472918) (lf 1728691)) (node (node (lf 35736342749209) (lf 117659287601196) (lf 35736342749209) (lf 35736342749209)) (lf 68723839311931) (lf 139103053717709) (lf 14093884496544902398014))) (node (node (node (lf 86321394720901) (lf 3522871) (lf 86321394720901) (lf 86321394720901)) (node (lf 57727649128487) (lf 1695816) (lf 57727649128487) (lf 57727649128487)) (lf 1630403) (lf 131407143526599)) (node (node (lf 117108525703317) (lf 3449251) (lf 117108525703317) (lf 117108525703317)) (lf 7449468971) (lf 62128917192777) (lf 1135037413930401964)) (node (node (lf 981886983952629915) (lf 126454038577176) (lf 981886983952629915) (lf 981886983952629915)) (lf 11437512784544503578662) (lf 6510288969) (lf 7986667575)) (node (node (lf 106113677893777) (lf 15033172020) (lf 106113677893777) (lf 106113677893777)) (lf 68723570745373) (lf 123710025195735) (lf 17047486656)))) (node (node (node (node (lf 1335443) (lf 3211535) (lf 1335443) (lf 1335443)) (node (lf 1351717) (lf 139650191573046) (lf 1351717) (lf 1351717)) (lf 69823216705591) (lf 15101272273)) (node (node (lf 2214731789) (lf 3342667) (lf 2214731789) (lf 2214731789)) (node (lf 32438747504683) (lf 17046683727) (lf 32438747504683) (lf 32438747504683)) (lf 98530627489893313900199942) (lf 62129454227497)) (node (node (lf 118209782210711) (lf 11543085063) (lf 118209782210711) (lf 118209782210711)) (lf 62125695672361) (lf 51132995624981) (lf 13577312605488510992432)) (node (node (lf 121508719763613) (lf 139648446742556) (lf 121508719763613) (lf 121508719763613)) (lf 101717107875993) (lf 14967070875) (lf 8523833403))) (node (node (node (lf 10000375941) (lf 3293467) (lf 10000375941) (lf 10000375941)) (node (lf 95119098552453) (lf 12885549120) (lf 95119098552453) (lf 95119098552453)) (lf 140200551866543) (lf 59930430971973)) (node (node (lf 7674638256168252833928) (lf 3342687) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1053937981860438178) (lf 126458870415456) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1925315) (lf 7449960491)) (node (node (lf 119307817394327) (lf 14362001415) (lf 119307817394327) (lf 119307817394327)) (lf 864788446912544912) (lf 1761367) (lf 2007267)) (node (node (lf 6375858207) (lf 11275206696) (lf 6375858207) (lf 6375858207)) (lf 102816351084699) (lf 123709890978005) (lf 16980599021))) (node (node (node (lf 13745036271621) (lf 3440941) (lf 13745036271621) (lf 13745036271621)) (node (lf 100617059377319) (lf 14362894422) (lf 100617059377319) (lf 100617059377319)) (lf 12953575601) (lf 8707908163813707907236)) (node (node (lf 29139004465171) (lf 3228009) (lf 29139004465171) (lf 29139004465171)) (lf 103915460010125) (lf 8707854109071898083468) (lf 68726792429613)) (node (node (lf 50031738724379) (lf 100065759117336) (lf 50031738724379) (lf 50031738724379)) (lf 33538661834789) (lf 5973401685) (lf 16443547861)) (node (node (lf 53330676293661) (lf 11543642156) (lf 53330676293661) (lf 53330676293661)) (lf 33539064438813) (lf 9298167940976811344076) (lf 17114718431))) (node (node (node (lf 112710479093893) (lf 3522875) (lf 112710479093893) (lf 112710479093893)) (node (lf 97318121824421) (lf 15301640264) (lf 97318121824421) (lf 97318121824421)) (lf 55530505183301) (lf 9076870068535266394278)) (node (node (lf 954846693886673028) (lf 3391869) (lf 954846693886673028) (lf 954846693886673028)) (lf 11879702695) (lf 123709085556881) (lf 69826572574767)) (node (node (lf 18143888236565) (lf 92369446043676) (lf 18143888236565) (lf 18143888236565)) (lf 105015777091735) (lf 123709622509781) (lf 16577781975)) (node (node (lf 123705863905425) (lf 16912449588) (lf 123705863905425) (lf 123705863905425)) (lf 103916399599773) (lf 140202699612319) (lf 3219847))))) (node (node (node (node (node (lf 155653) (lf 3318163) (lf 155653) (lf 155653)) (node (lf 2885984291) (lf 13087719478) (lf 2885984291) (lf 2885984291)) (lf 139101174472861) (lf 53332690051161)) (node (node (lf 385041) (lf 3473729) (lf 385041) (lf 385041)) (node (lf 101716168335497) (lf 14227767375) (lf 101716168335497) (lf 101716168335497)) (lf 55531042021381) (lf 1908841)) (node (node (lf 84022336846697872777953286) (lf 3539325) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 16040452267) (lf 102157552558725185994768402) (lf 131407411994799)) (node (node (lf 85837127663781805736230924) (lf 105563585773596) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 105015642742935) (lf 123159866687640) (lf 966744))) (node (node (node (lf 872488965) (lf 3490065) (lf 872488965) (lf 872488965)) (node (lf 29140078370853) (lf 116560715481146) (lf 29140078370853) (lf 29140078370853)) (lf 106115691405487) (lf 106993846205060452603936802)) (node (node (lf 5436088337) (lf 3424597) (lf 5436088337) (lf 5436088337)) (node (lf 10994736881380318601250) (lf 126458065109076) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 57729259970569) (lf 7584161833)) (node (node (lf 48929945346069) (lf 12214919222) (lf 48929945346069) (lf 48929945346069)) (lf 62125695639569) (lf 12544200348022960848916) (lf 974931)) (node (node (lf 8117414157133615939724) (lf 105564391079976) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 105565532782744) (lf 68725987057755) (lf 17114816747))) (node (node (node (lf 13221798021) (lf 3522851) (lf 13221798021) (lf 13221798021)) (node (lf 1026913085091496068) (lf 125357211287616) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 9371810785588751483038) (lf 13134550210374361710628)) (node (node (lf 10134659219) (lf 3309923) (lf 10134659219) (lf 10134659219)) (node (lf 90673421238059478307602444) (lf 15301738596) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 6241755205) (lf 16040943787)) (node (node (lf 119307280490633) (lf 15436144742) (lf 119307280490633) (lf 119307280490633)) (lf 3959857203) (lf 119311441649815) (lf 2023635)) (node (node (lf 14966579355) (lf 102266124582956) (lf 14966579355) (lf 14966579355)) (lf 9224227824150619963546) (lf 139103053766813) (lf 16980549821))) (node (node (node (lf 79791760605864921497911300) (lf 3424565) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 127005875364007) (lf 917571) (lf 127005875364007) (lf 127005875364007)) (lf 12953460897) (lf 61029942616103)) (node (node (lf 46732801187861) (lf 3375473) (lf 46732801187861) (lf 46732801187861)) (lf 8707709976289488486540) (lf 909391) (lf 139104127639725)) (node (node (lf 102815008792731) (lf 10201137176) (lf 102815008792731) (lf 102815008792731)) (lf 11363464594523139899412) (lf 5973401625) (lf 974935)) (node (node (lf 106113677910173) (lf 12885426228) (lf 106113677910173) (lf 106113677910173)) (lf 68723839311925) (lf 1826911) (lf 9408965512754617893054)))) (node (node (node (node (lf 9518817198302440767492) (lf 3449251) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11476967587) (lf 116560447045686) (lf 11476967587) (lf 11476967587)) (lf 1564735) (lf 12986944727638820388896)) (node (node (lf 1302673) (lf 3178821) (lf 1302673) (lf 1302673)) (node (lf 6789194545579406164104) (lf 15033172047) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 125907840311429) (lf 7584161895)) (node (node (lf 100615582834835) (lf 3441023) (lf 100615582834835) (lf 100615582834835)) (lf 8781505959783715651750) (lf 14698602707) (lf 1076488969238724782)) (node (node (lf 86322065875085) (lf 116558702215196) (lf 86322065875085) (lf 86322065875085)) (lf 9076653869361651925158) (lf 6376087579) (lf 2056315))) (node (node (node (lf 2483200005) (lf 3277079) (lf 2483200005) (lf 2483200005)) (node (lf 29140078338053) (lf 126456320278586) (lf 29140078338053) (lf 29140078338053)) (lf 106115691372703) (lf 15772475619)) (node (node (lf 10805715085) (lf 3490135) (lf 10805715085) (lf 10805715085)) (node (lf 129204227498147) (lf 123159664394326) (lf 129204227498147) (lf 129204227498147)) (lf 12175328519692063703106) (lf 128108608659625)) (node (node (lf 10330573011789929414664) (lf 1597575) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 106114751783085) (lf 121510599237829) (lf 1007667)) (node (node (lf 2214846487) (lf 11274936360) (lf 2214846487) (lf 2214846487)) (lf 94905178124558541550665754) (lf 53332555767837) (lf 16846119099))) (node (node (node (lf 319495) (lf 3260711) (lf 319495) (lf 319495)) (node (lf 30239724216359) (lf 139650862661696) (lf 30239724216359) (lf 30239724216359)) (lf 11806208975238779502624) (lf 128108474425541)) (node (node (lf 10403111059) (lf 3457381) (lf 10403111059) (lf 10403111059)) (node (lf 103915460059301) (lf 138553901154406) (lf 103915460059301) (lf 103915460059301)) (lf 15906513101) (lf 62129722712165)) (node (node (lf 7969822190145161576596) (lf 16912539772) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 3959840803) (lf 8191327264458147414166) (lf 2056371)) (node (node (lf 8191210140627843104918) (lf 11543371820) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 35738222026805) (lf 139103322218701) (lf 2089087))) (node (node (node (lf 92919001391241) (lf 3359031) (lf 92919001391241) (lf 92919001391241)) (node (lf 8486322024707362447494) (lf 17046683715) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 680003) (lf 131407277777095)) (node (node (lf 117108257235091) (lf 3359091) (lf 117108257235091) (lf 117108257235091)) (lf 4228259887) (lf 1958095) (lf 139104127393965)) (node (node (lf 120409073868947) (lf 117657945423896) (lf 120409073868947) (lf 120409073868947)) (lf 34638307581975) (lf 5973385289) (lf 8523800631)) (node (node (lf 88521223381137) (lf 1695796) (lf 88521223381137) (lf 88521223381137)) (lf 33538661785629) (lf 53332690001951) (lf 16980385985)))) (node (node (node (node (lf 1597573) (lf 3383707) (lf 1597573) (lf 1597573)) (node (lf 12013887651) (lf 126456051843126) (lf 12013887651) (lf 12013887651)) (lf 35738356211759) (lf 15101305049)) (node (node (lf 1433759) (lf 3244363) (lf 1433759) (lf 1433759)) (node (lf 8560118009301034123400) (lf 917583) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1026932878448541828) (lf 7047274537)) (node (node (lf 118209782161559) (lf 10470088732) (lf 118209782161559) (lf 118209782161559)) (lf 62125695688745) (lf 1744981) (lf 62129856913457)) (node (node (lf 121508719730843) (lf 126454307012636) (lf 121508719730843) (lf 121508719730843)) (lf 9076653868811560468630) (lf 14832853203) (lf 8389615675))) (node (node (node (lf 10000343173) (lf 3195163) (lf 10000343173) (lf 10000343173)) (node (lf 95119098552483) (lf 12885450816) (lf 95119098552483) (lf 95119098552483)) (lf 105015911309487) (lf 1876069)) (node (node (lf 11879587985) (lf 3211615) (lf 11879587985) (lf 11879587985)) (node (lf 129205167055019) (lf 138552827412566) (lf 129205167055019) (lf 129205167055019)) (lf 1925325) (lf 1925227)) (node (node (lf 119307280507029) (lf 1695879) (lf 119307280507029) (lf 119307280507029)) (lf 106114751766673) (lf 9002984002601856041108) (lf 13651140118577370775602)) (node (node (lf 6375596059) (lf 123156577386536) (lf 6375596059) (lf 6375596059)) (lf 103916399583387) (lf 68725718556701) (lf 1711436586065559612))) (node (node (node (lf 1368199) (lf 3457321) (lf 1368199) (lf 1368199)) (node (lf 96218610196643) (lf 14227767363) (lf 96218610196643) (lf 96218610196643)) (lf 1441187619047604256) (lf 130307497435301)) (node (node (lf 7748434236364146507923) (lf 3408231) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103915728511141) (lf 139654889193596) (lf 103915728511141) (lf 103915728511141)) (lf 15906611405) (lf 62129722662957)) (node (node (lf 1269787) (lf 92369177608216) (lf 1269787) (lf 1269787)) (lf 12550824099) (lf 9076798001593970114710) (lf 9224480056518695862450)) (node (node (lf 53330676293663) (lf 123156845821996) (lf 53330676293663) (lf 53330676293663)) (lf 33539064504365) (lf 121510330736797) (lf 14093884496544365527102))) (node (node (node (lf 95117487743109) (lf 3359035) (lf 95117487743109) (lf 95117487743109)) (node (lf 10920940892388331929636) (lf 14227767368) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 1728707) (lf 127008828350631)) (node (node (lf 117108257235077) (lf 3187075) (lf 117108257235077) (lf 117108257235077)) (lf 4228243495) (lf 62128917192721) (lf 1957999)) (node (node (lf 981886983818403986) (lf 10201464856) (lf 981886983818403986) (lf 981886983818403986)) (lf 11437512784544503578646) (lf 6510288921) (lf 17114783975)) (node (node (lf 123705863938193) (lf 15301640244) (lf 123705863938193) (lf 123705863938193)) (lf 106115557187757) (lf 140202833862875) (lf 16913268928)))) (node (node (node (node (lf 1597587) (lf 3244303) (lf 1597587) (lf 1597587)) (node (lf 29139809902627) (lf 105565599039546) (lf 29139809902627) (lf 29139809902627)) (lf 69823216705583) (lf 8302034753247350751392)) (node (node (lf 2214731785) (lf 3211601) (lf 2214731785) (lf 2214731785)) (node (lf 32438613270563) (lf 17047347326) (lf 32438613270563) (lf 32438613270563)) (lf 963883583311200390) (lf 7047258185)) (node (node (lf 6715326495144419672198) (lf 11543830572) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 35737416605713) (lf 51133264076821) (lf 13577312605488510795824)) (node (node (lf 121508719730837) (lf 94569274638376) (lf 121508719730837) (lf 121508719730837)) (lf 106115288604825) (lf 14698569883) (lf 17114833147))) (node (node (node (lf 11074117765) (lf 3326235) (lf 11074117765) (lf 11074117765)) (node (lf 125905692598437) (lf 13893107776) (lf 125905692598437) (lf 125905692598437)) (lf 140200551866527) (lf 59930430971941)) (node (node (lf 1204243) (lf 3408225) (lf 1204243) (lf 1204243)) (node (lf 1053944579064430763) (lf 15033303136) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1925339) (lf 16040960235)) (node (node (lf 119307280507017) (lf 14362402902) (lf 119307280507017) (lf 119307280507017)) (lf 864788446912512144) (lf 52232775720983) (lf 2007251)) (node (node (lf 10805829787) (lf 138549740404776) (lf 10805829787) (lf 10805829787)) (lf 138001260044443) (lf 139103322218715) (lf 16980598973))) (node (node (node (lf 22541129293829) (lf 3457325) (lf 22541129293829) (lf 22541129293829)) (node (lf 127005338443943) (lf 15033172035) (lf 127005338443943) (lf 127005338443943)) (lf 12953575585) (lf 9003056068993060733092)) (node (node (lf 46732801122323) (lf 3309933) (lf 46732801122323) (lf 46732801122323)) (lf 130303739076749) (lf 1695823) (lf 68726792233005)) (node (node (lf 10404224882845128286226) (lf 102264782405656) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 11363464594523139899412) (lf 53332287348809) (lf 138554908639444)) (node (node (lf 53330676293657) (lf 138550008840236) (lf 53330676293657) (lf 53330676293657)) (lf 68723570860077) (lf 9298167940976811344028) (lf 17114718399))) (node (node (node (lf 112711552966797) (lf 3350935) (lf 112711552966797) (lf 112711552966797)) (node (lf 92919941079177) (lf 15435874376) (lf 92919941079177) (lf 92919941079177)) (lf 55531042054213) (lf 8781695141208057757862)) (node (node (lf 954848892909928580) (lf 3416479) (lf 954848892909928580) (lf 954848892909928580)) (lf 12819243183) (lf 123159329751244) (lf 69826438324327)) (node (node (lf 51129505521691) (lf 94568469331996) (lf 51129505521691) (lf 51129505521691)) (lf 135802505339063) (lf 119311441764505) (lf 16577781943)) (node (node (lf 123708011454617) (lf 17046683700) (lf 123708011454617) (lf 123708011454617)) (lf 139100906021037) (lf 140202699579551) (lf 3227907))))) (node (node (node (node (node (lf 286725) (lf 3326211) (lf 286725) (lf 286725)) (node (lf 2886000675) (lf 12214403126) (lf 2886000675) (lf 2886000675)) (lf 139100905906333) (lf 53332555800609)) (node (node (lf 647185) (lf 3506497) (lf 647185) (lf 647185)) (node (lf 128104447402121) (lf 14228774996) (lf 128104447402121) (lf 128104447402121)) (lf 97926090784102505085681668) (lf 62129454243941)) (node (node (lf 84023517438318590189256710) (lf 3359103) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12819226791) (lf 14430150867) (lf 140203773485231)) (node (node (lf 88521223397525) (lf 13087506460) (lf 88521223397525) (lf 88521223397525)) (lf 135802505322663) (lf 123159866671256) (lf 7919698008))) (node (node (node (lf 1409359877) (lf 3178773) (lf 1409359877) (lf 1409359877)) (node (lf 55528357437477) (lf 117660227125306) (lf 55528357437477) (lf 55528357437477)) (lf 106115691405471) (lf 15504023779)) (node (node (lf 5436219409) (lf 3473749) (lf 5436219409) (lf 5436219409)) (node (lf 96218878664867) (lf 14227996756) (lf 96218878664867) (lf 96218878664867)) (lf 99135754527527676485877828) (lf 62129453998121)) (node (node (lf 48930482233367) (lf 12483354682) (lf 48930482233367) (lf 48930482233367)) (lf 62126769446929) (lf 12544200349672429617172) (lf 974899)) (node (node (lf 8117414155484147122316) (lf 11274838056) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 1531963) (lf 68725718605909) (lf 17114816731))) (node (node (node (lf 7231862348606289805445) (lf 3178789) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1026915284114751620) (lf 126456722931776) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 9371810785588483047582) (lf 13134568224772871192612)) (node (node (lf 10403094675) (lf 3375461) (lf 10403094675) (lf 10403094675)) (node (lf 97318390292645) (lf 138553766936676) (lf 97318390292645) (lf 97318390292645)) (lf 7315628109) (lf 15772442795)) (node (node (lf 119309428072601) (lf 917511) (lf 119309428072601) (lf 119309428072601)) (lf 3557187619) (lf 118211661586583) (lf 2023603)) (node (node (lf 12819095703) (lf 105564659515436) (lf 12819095703) (lf 12819095703)) (lf 9224218816401005428890) (lf 123709890928845) (lf 16980484317))) (node (node (node (lf 84122371432581) (lf 3473717) (lf 84122371432581) (lf 84122371432581)) (node (lf 6715398561535624495238) (lf 1597552) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 7121298999747529801888) (lf 108203214782563847118798918)) (node (node (lf 46732801122309) (lf 3408241) (lf 46732801122309) (lf 46732801122309)) (lf 8707709974640019669132) (lf 1712335) (lf 139104127590605)) (node (node (lf 102814874558611) (lf 10201194520) (lf 102814874558611) (lf 102814874558611)) (lf 1387141674136010772) (lf 53332287332425) (lf 974903)) (node (node (lf 123705863954589) (lf 1597492) (lf 123705863954589) (lf 123705863954589)) (lf 35738221912093) (lf 53332690034775) (lf 17114833121)))) (node (node (node (node (lf 1106053) (lf 3482023) (lf 1106053) (lf 1106053)) (node (lf 12013838499) (lf 117659958689846) (lf 12013838499) (lf 12013838499)) (lf 35738356244535) (lf 15101321437)) (node (node (lf 1433745) (lf 3211591) (lf 1433745) (lf 1433745)) (node (lf 8560118009301034123428) (lf 15034081376) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 125908377182341) (lf 62129454243913)) (node (node (lf 118207768879251) (lf 3539327) (lf 118207768879251) (lf 118207768879251)) (lf 1450033) (lf 14430134419) (lf 1144045712696787118)) (node (node (lf 103914386186389) (lf 117658213859356) (lf 103914386186389) (lf 103914386186389)) (lf 9076653869361651925142) (lf 6107586587) (lf 8523849851))) (node (node (node (lf 4630683653) (lf 3293463) (lf 4630683653) (lf 4630683653)) (node (lf 55528894341157) (lf 12483166266) (lf 55528894341157) (lf 55528894341157)) (lf 140200686117047) (lf 15504007331)) (node (node (lf 10805715081) (lf 3342681) (lf 10805715081) (lf 10805715081)) (node (lf 129205167038635) (lf 125358687682646) (lf 129205167038635) (lf 129205167038635)) (lf 1695949) (lf 15638249700)) (node (node (lf 10330573015638421438472) (lf 589831) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 106114751783081) (lf 9003002018649834406084) (lf 811091)) (node (node (lf 4228128799) (lf 13892911144) (lf 4228128799) (lf 4228128799)) (lf 105016045559987) (lf 68725987057741) (lf 2072701))) (node (node (node (lf 581639) (lf 3309863) (lf 581639) (lf 581639)) (node (lf 56628540153895) (lf 589891) (lf 56628540153895) (lf 56628540153895)) (lf 1441187619047702576) (lf 130307497681093)) (node (node (lf 12013723795) (lf 3506533) (lf 12013723795) (lf 12013723795)) (node (lf 95119232770189) (lf 139653412798566) (lf 95119232770189) (lf 95119232770189)) (lf 14832738501) (lf 68727060930667)) (node (node (lf 7969822186296669536392) (lf 17046683655) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12550856883) (lf 9076798002144061571222) (lf 1859795)) (node (node (lf 1318945) (lf 13892943916) (lf 1318945) (lf 1318945)) (lf 35738222026797) (lf 123709890863261) (lf 14093884496544902529118))) (node (node (node (lf 684626317392527492) (lf 3408183) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1384489) (lf 17047249022) (lf 1384489) (lf 1384489)) (lf 811075) (lf 131407277777063)) (node (node (lf 117108525670547) (lf 3424627) (lf 117108525670547) (lf 117108525670547)) (lf 7449485359) (lf 1712209) (lf 1135037413930598604)) (node (node (lf 837756402579759250) (lf 123155503644696) (lf 837756402579759250) (lf 837756402579759250)) (lf 65424633159703) (lf 48933972287513) (lf 7986798679)) (node (node (lf 106113677893785) (lf 14227767348) (lf 106113677893785) (lf 106113677893785)) (lf 68723570810925) (lf 69825498701855) (lf 17047716064)))) (node (node (node (node (lf 1204359) (lf 3178761) (lf 1204359) (lf 1204359)) (node (lf 15235113123) (lf 12214730806) (lf 15235113123) (lf 15235113123)) (lf 35738356211743) (lf 15101305041)) (node (node (lf 927837191354318982) (lf 3260747) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8560118009301034107016) (lf 1695856) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1630279) (lf 7584161893)) (node (node (lf 100615985488019) (lf 11274616839) (lf 100615985488019) (lf 100615985488019)) (lf 62126769446959) (lf 51133264076883) (lf 62129722695729)) (node (node (lf 121506840682645) (lf 10469900316) (lf 121506840682645) (lf 121506840682645)) (lf 106115288719529) (lf 16846135515) (lf 8523833451))) (node (node (node (lf 11074084997) (lf 3244315) (lf 11074084997) (lf 11074084997)) (node (lf 125905424130211) (lf 13087801408) (lf 125905424130211) (lf 125905424130211)) (lf 105015911309471) (lf 59930430972003)) (node (node (lf 14027071633) (lf 3293535) (lf 14027071633) (lf 14027071633)) (node (lf 129205167022243) (lf 139652339056726) (lf 129205167022243) (lf 129205167022243)) (lf 1794255) (lf 7449976939)) (node (node (lf 88520954929289) (lf 14227767303) (lf 88520954929289) (lf 88520954929289)) (lf 106114751733905) (lf 9003002017000365523092) (lf 2023669)) (node (node (lf 4228112407) (lf 125355600674856) (lf 4228112407) (lf 4228112407)) (lf 105015911276699) (lf 68725718491165) (lf 14020088513050138345532))) (node (node (node (lf 1630343) (lf 3195179) (lf 1630343) (lf 1630343)) (node (lf 100616656707747) (lf 14228676692) (lf 100616656707747) (lf 100616656707747)) (lf 1441187618913386528) (lf 9003074085041039229124)) (node (node (lf 1220629) (lf 3424615) (lf 1220629) (lf 1220629)) (lf 97318390243469) (lf 14832738445) (lf 68727060930637)) (node (node (lf 32437673631771) (lf 94568200896536) (lf 32437673631771) (lf 32437673631771)) (lf 12550824083) (lf 1777753) (lf 16980549861)) (node (node (lf 35736342732825) (lf 125355869110316) (lf 35736342732825) (lf 35736342732825)) (lf 33539064504349) (lf 139103053717661) (lf 14093884494345342271550))) (node (node (node (lf 95118293082253) (lf 3391803) (lf 95118293082253) (lf 95118293082253)) (node (lf 10920940888539839889416) (lf 14362001480) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 1859779) (lf 131407143297191)) (node (node (lf 117108525670533) (lf 3219847) (lf 117108525670533) (lf 117108525670533)) (lf 7449468967) (lf 101553901350691461298487368) (lf 69826572574827)) (node (node (lf 981886983952621714) (lf 138548666662936) (lf 981886983952621714) (lf 981886983952621714)) (lf 11437512780695877238806) (lf 5973286937) (lf 17114783959)) (node (node (lf 123708011454621) (lf 15435874356) (lf 123708011454621) (lf 123708011454621)) (lf 106115557187741) (lf 140202833862871) (lf 3162371)))) (node (node (node (node (lf 1597603) (lf 3260687) (lf 1597603) (lf 1597603)) (node (lf 29140078338083) (lf 13087752250) (lf 29140078338083) (lf 29140078338083)) (lf 69823216705567) (lf 1859683)) (node (node (lf 3288473609) (lf 3342673) (lf 3288473609) (lf 3288473609)) (node (lf 58827831877675) (lf 117661971955796) (lf 58827831877675) (lf 58827831877675)) (lf 1035941177349128326) (lf 7047258153)) (node (node (lf 7895918115861830975622) (lf 425991) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 62126769446957) (lf 12544200349672429731908) (lf 13577312604388730732592)) (node (node (lf 6936696433977169445004) (lf 11274715176) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 105565532897448) (lf 16846119067) (lf 16980599019))) (node (node (node (lf 13221601413) (lf 3440925) (lf 13221601413) (lf 13221601413)) (node (lf 125905424130181) (lf 116561118134336) (lf 125905424130181) (lf 125905424130181)) (lf 140200551833775) (lf 57731139018789)) (node (node (lf 1543675923) (lf 3490145) (lf 1543675923) (lf 1543675923)) (node (lf 1053944579064422562) (lf 138553498501216) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 1053962173398220994) (lf 16846266603)) (node (node (lf 88520954912905) (lf 15033171975) (lf 88520954912905) (lf 88520954912905)) (lf 864788446778294416) (lf 103367511432038939215151174) (lf 2007219)) (node (node (lf 12819112095) (lf 139649252048936) (lf 12819112095) (lf 12819112095)) (lf 7010609527555859234970) (lf 123709890977949) (lf 139105067180253))) (node (node (node (lf 40133315338245) (lf 3178801) (lf 40133315338245) (lf 40133315338245)) (node (lf 127005875314855) (lf 15033983072) (lf 127005875314855) (lf 127005875314855)) (lf 12953559225) (lf 9003074083391570215076)) (node (node (lf 29139004497941) (lf 3211631) (lf 29139004497941) (lf 29139004497941)) (lf 6936768500368374268044) (lf 663631) (lf 110016382146554406048989228)) (node (node (lf 10404368998033204142098) (lf 105563317338136) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1387141674136125476) (lf 6510288983) (lf 2023543)) (node (node (lf 53330676293649) (lf 139649520484396) (lf 53330676293649) (lf 53330676293649)) (lf 68723570860061) (lf 9298167940976811278492) (lf 17114587327))) (node (node (node (lf 918820095555379332) (lf 3375425) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 128104447402149) (lf 917576) (lf 128104447402149) (lf 128104447402149)) (lf 55530236715013) (lf 9076843046387410583718)) (node (node (lf 1237015) (lf 3441021) (lf 1237015) (lf 1237015)) (lf 16040468655) (lf 114912791199888) (lf 110620845065368920025317422)) (node (node (lf 51129237069845) (lf 10469408796) (lf 51129237069845) (lf 51129237069845)) (lf 105015642841255) (lf 123709622509721) (lf 16577650871)) (node (node (lf 8265006124671624741008) (lf 102266795671606) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 139100906021021) (lf 8265145767599913156766) (lf 3252619))))) (node (node (node (node (node (lf 548869) (lf 3350935) (lf 548869) (lf 548869)) (node (lf 87650737709102135901454371) (lf 12214460470) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 864795044787617948) (lf 12986944728738600517664)) (node (node (lf 9961593105864873607174) (lf 3522881) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 128104447385737) (lf 14362001487) (lf 128104447385737) (lf 128104447385737)) (lf 125908377247941) (lf 7047274597)) (node (node (lf 84023517546408279781031942) (lf 3383707) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 16040452263) (lf 14698586323) (lf 140203773452463)) (node (node (lf 88521223397517) (lf 10469572636) (lf 88521223397517) (lf 88521223397517)) (lf 135801968320663) (lf 6376104027) (lf 7919698008))) (node (node (node (lf 2483101701) (lf 3211543) (lf 2483101701) (lf 2483101701)) (node (lf 29139809902597) (lf 123157785346106) (lf 29139809902597) (lf 29139809902597)) (lf 140200686117051) (lf 15772459235)) (node (node (lf 82209907429036952849055752) (lf 3490133) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 102816082665643) (lf 138552693194836) (lf 102816082665643) (lf 102816082665643)) (lf 745549) (lf 7047028777)) (node (node (lf 48930482233365) (lf 12885426183) (lf 48930482233365) (lf 48930482233365)) (lf 91882494582086001678942224) (lf 121510599237843) (lf 1007715)) (node (node (lf 8117414157133615890572) (lf 13087604776) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 34638576050203) (lf 68725718605853) (lf 17114816699))) (node (node (node (lf 73735) (lf 3211559) (lf 73735) (lf 73735)) (node (lf 1368103) (lf 12885819456) (lf 1368103) (lf 1368103)) (lf 9371806279240076607646) (lf 13134568226422339960868)) (node (node (lf 12013707411) (lf 3391845) (lf 12013707411) (lf 12013707411)) (node (lf 97318390292621) (lf 139653278580836) (lf 97318390292621) (lf 97318390292621)) (lf 14027432133) (lf 9224444023324234498218)) (node (node (lf 6789122479188201341064) (lf 1106032) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3557187603) (lf 122609976533143) (lf 2056419)) (node (node (lf 14966579351) (lf 13087637548) (lf 14966579351) (lf 14966579351)) (lf 9224227823600260169882) (lf 139103322218709) (lf 16980484285))) (node (node (node (lf 92918464454789) (lf 3506485) (lf 92918464454789) (lf 92918464454789)) (node (lf 8486285992611741450374) (lf 16912449603) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 565315) (lf 108203214782563847118798886)) (node (node (lf 83418980732527781374738436) (lf 3457393) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 8707709976289488437388) (lf 1695943) (lf 139104127590573)) (node (node (lf 120409073885339) (lf 13892780056) (lf 120409073885339) (lf 120409073885339)) (lf 1499191) (lf 6510288981) (lf 8523800679)) (node (node (lf 106113677910169) (lf 589876) (lf 106113677910169) (lf 106113677910169)) (lf 68723839311917) (lf 69825498701915) (lf 17114833089)))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 1204357) (lf 1204357)) (node (lf 15235063971) (lf 123157516910646) (lf 15235063971) (lf 15235063971)) (lf 35738356244511) (lf 123710025212065)) (node (node (lf 1302663) (lf 3490121) (lf 1302663) (lf 1302663)) (node (lf 8560081976655523119240) (lf 15302516836) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1026937276964839618) (lf 62129454243881)) (node (node (lf 100615985504407) (lf 10200743943) (lf 100615985504407) (lf 100615985504407)) (lf 35737416622125) (lf 14698569875) (lf 1144045712428351662)) (node (node (lf 121506572230805) (lf 123155772080156) (lf 121506572230805) (lf 121506572230805)) (lf 9076626847213796245654) (lf 104576584825608357357961242) (lf 8389615723))) (node (node (node (lf 4630814725) (lf 3408153) (lf 4630814725) (lf 4630814725)) (node (lf 55528894275589) (lf 138550948364346) (lf 55528894275589) (lf 55528894275589)) (lf 140200686117039) (lf 15772442787)) (node (node (lf 11879456905) (lf 3490139) (lf 11879456905) (lf 11879456905)) (node (lf 102816082649251) (lf 126458199326806) (lf 102816082649251) (lf 102816082649251)) (lf 1679555) (lf 15638249640)) (node (node (lf 88520954929301) (lf 1105992) (lf 88520954929301) (lf 88520954929301)) (lf 106114751766697) (lf 8117540287063797563540) (lf 811059)) (node (node (lf 6375612447) (lf 116559507521576) (lf 6375612447) (lf 6375612447)) (lf 103916399648939) (lf 68725987057693) (lf 1711436586065690716))) (node (node (node (lf 1122439) (lf 3375401) (lf 1122439) (lf 1122439)) (node (lf 88858040197222780681601030) (lf 1597512) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1441187619047702560) (lf 134706081112293)) (node (node (lf 12013756563) (lf 3539301) (lf 12013756563) (lf 12013756563)) (node (lf 130303739125925) (lf 16912449648) (lf 130303739125925) (lf 130303739125925)) (lf 15906480325) (lf 68726792478765)) (node (node (lf 7969822190145161576584) (lf 17046757502) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12282388643) (lf 9076770979996205891734) (lf 1859763)) (node (node (lf 35736342749213) (lf 116559775957036) (lf 35736342749213) (lf 35736342749213)) (lf 35738222026781) (lf 139103322218653) (lf 14093884496544902529086))) (node (node (node (lf 756683911430455428) (lf 3424567) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 26940786663461) (lf 647240) (lf 26940786663461) (lf 26940786663461)) (lf 1614019) (lf 128108608413863)) (node (node (lf 86321931657349) (lf 3252619) (lf 86321931657349) (lf 86321931657349)) (lf 3154468903) (lf 62128917192781) (lf 1067481769849749676)) (node (node (lf 981871590655615122) (lf 125354526933016) (lf 981871590655615122) (lf 981871590655615122)) (lf 11437260579116744491030) (lf 5973385241) (lf 7986798647)) (node (node (lf 123705863938201) (lf 14362001460) (lf 123705863938201) (lf 123705863938201)) (lf 68723570810909) (lf 105784551419033653416149022) (lf 17047716032)))) (node (node (node (node (lf 1335431) (lf 3162383) (lf 1335431) (lf 1335431)) (node (lf 8338730055520019054755) (lf 138550679928886) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 69823350956087) (lf 15101304993)) (node (node (lf 1187857) (lf 3293515) (lf 1187857) (lf 1187857)) (node (lf 1400875) (lf 16913129596) (lf 1400875) (lf 1400875)) (lf 56630687899719) (lf 62129454227529)) (node (node (lf 118209782145171) (lf 11275395112) (lf 118209782145171) (lf 118209782145171)) (lf 35737416605737) (lf 48933972369429) (lf 13577312605488510992464)) (node (node (lf 121506840682637) (lf 138548935098396) (lf 121506840682637) (lf 121506840682637)) (lf 106115288719513) (lf 14832853147) (lf 8523833435))) (node (node (node (lf 13221568645) (lf 3277083) (lf 13221568645) (lf 13221568645)) (node (lf 125905692565667) (lf 12885491776) (lf 125905692565667) (lf 125905692565667)) (lf 140200551866551) (lf 57731139264549)) (node (node (lf 14027202705) (lf 3318163) (lf 14027202705) (lf 14027202705)) (node (lf 837765199746654370) (lf 125359358771296) (lf 837765199746654370) (lf 837765199746654370)) (lf 1794243) (lf 7315742763)) (node (node (lf 101715631349911) (lf 14228185172) (lf 101715631349911) (lf 101715631349911)) (lf 864788446912544936) (lf 9003002018649834291348) (lf 2056437)) (node (node (lf 6375596055) (lf 126455112319016) (lf 6375596055) (lf 6375596055)) (lf 105015911211163) (lf 105180088500219139439820828) (lf 1711436585126035516))) (node (node (node (lf 1122313) (lf 3309867) (lf 1122313) (lf 1122313)) (node (lf 127004935774371) (lf 14362001475) (lf 127004935774371) (lf 127004935774371)) (lf 12953575613) (lf 9003074085041039229092)) (node (node (lf 29138736029715) (lf 3506535) (lf 29138736029715) (lf 29138736029715)) (lf 130304007577765) (lf 15906480269) (lf 68727060930605)) (node (node (lf 32437539397651) (lf 10200973336) (lf 32437539397651) (lf 32437539397651)) (lf 837769598262853778) (lf 53332287348821) (lf 16980549845)) (node (node (lf 35736342732817) (lf 126455380754476) (lf 35736342732817) (lf 35736342732817)) (lf 68723570860085) (lf 139103053652125) (lf 17114816735))) (node (node (node (lf 95118293049477) (lf 3440955) (lf 95118293049477) (lf 95118293049477)) (node (lf 10920940892388331913224) (lf 15033172040) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 1613893) (lf 9076870068535266394310)) (node (node (lf 702645114753925252) (lf 3375485) (lf 702645114753925252) (lf 702645114753925252)) (lf 7449600047) (lf 101553310987325458780586000) (lf 69826572574823)) (node (node (lf 1286173) (lf 139648178307096) (lf 1286173) (lf 1286173)) (lf 11437512784544503480342) (lf 103971162662587912732344344) (lf 17114783927)) (node (node (lf 106113677861009) (lf 917556) (lf 106113677861009) (lf 106113677861009)) (lf 139101174472891) (lf 140202699612375) (lf 3195139)))) (node (node (node (node (lf 873787397950718084) (lf 3293455) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 55528357404707) (lf 12482838586) (lf 55528357404707) (lf 55528357404707)) (lf 69823216672815) (lf 6913040483)) (node (node (lf 5435957257) (lf 3195219) (lf 5435957257) (lf 5435957257)) (node (lf 58827831894059) (lf 123159530176596) (lf 58827831894059) (lf 58827831894059)) (lf 48933703852101) (lf 57731139051561)) (node (node (lf 7896026205551422750854) (lf 1105972) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 35737416572945) (lf 12544200349672429731860) (lf 1007735)) (node (node (lf 8117288054694580748428) (lf 100066832859176) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 105565532897432) (lf 9224371956933029675162) (lf 16980599003))) (node (node (node (lf 11074183301) (lf 3178785) (lf 11074183301) (lf 11074183301)) (node (lf 125905692565637) (lf 117660629778496) (lf 125905692565637) (lf 125905692565637)) (lf 140200551833759) (lf 13134568226422340206660)) (node (node (lf 1812111379) (lf 3514795) (lf 1812111379) (lf 1812111379)) (node (lf 1417261) (lf 139653010145376) (lf 1417261) (lf 1417261)) (lf 1679437) (lf 15906726059)) (node (node (lf 101715631349909) (lf 15033491552) (lf 101715631349909) (lf 101715631349909)) (lf 1466419) (lf 122610110881991) (lf 2056439)) (node (node (lf 10671579287) (lf 11543150636) (lf 10671579287) (lf 10671579287)) (lf 9224227824150620029098) (lf 139103053766869) (lf 139105067180221))) (node (node (node (lf 40134926016521) (lf 3375413) (lf 40134926016521) (lf 40134926016521)) (node (lf 127005338427555) (lf 15302418532) (lf 127005338427555) (lf 127005338427555)) (lf 12953559217) (lf 9003074085041038983332)) (node (node (lf 29138736029701) (lf 3285391) (lf 29138736029701) (lf 29138736029701)) (lf 8707709976289488486564) (lf 647239) (lf 139104127639781)) (node (node (lf 10404369013426501148690) (lf 10201096216) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1387141674136125460) (lf 53332287348761) (lf 1040503)) (node (node (lf 87046200935750735069642768) (lf 12214255668) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 35738221977645) (lf 9298154428528259072156) (lf 140204578824383))) (node (node (node (lf 918828892453707908) (lf 3408193) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 97318121824393) (lf 16912449608) (lf 97318121824393) (lf 97318121824393)) (lf 55531042086981) (lf 9076870068535266164902)) (node (node (lf 30238247673875) (lf 3473789) (lf 30238247673875) (lf 30238247673875)) (lf 11745452199) (lf 5839167571) (lf 110621361574202983892762670)) (node (node (lf 51129237069837) (lf 100066027552796) (lf 51129237069837) (lf 51129237069837)) (lf 105015642841239) (lf 123709622493337) (lf 7919698008)) (node (node (lf 1335331) (lf 105565330604086) (lf 1335331) (lf 1335331)) (lf 106115557073053) (lf 9371954918371161129118) (lf 3285391))))))
set_option maxRecDepth 524288 in
private def p2464635 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2d8e1498209052923465b188d0978310841c64bbf84b202525decb310a412eee1f189749177001402c8081004e0094001800106ca0d841e583411176056a4edc3df07c6276a5dcc35506a6007a5dbc30101292ed6452899e800b016c00280829767189432a4bb18dce195a5d7c25d052100160028b6b07c2027404d8027004a2eae1b28bab10c122ee45d8102889710342254bad8f4e0f1a5d5c80910fe11525d4c78d0db21ec25d3c69511492e9612a801e97471e4c3d94ba18a461ca43d94b9f8cea1f8a002c05d00b200144b14b99871a2dde39f83c0961723a447f400580ba001451b464584aa0d3c1c7436b8eca2dca04fc25305150016002815301fa027c04d805d012e009c012802900ae00841cd832f149e29c449789e706d629cc3228683114a28145c3809503ce051c075801f0466095414548a58eca1e02322c92f14e2293c197839b052a0a4c11d823314f2007c5cc80eb0c890dae4978a71073622943418b0b140a2e1c1b5809514ee079c215814f0c22072a585c76515f229dc0fd8b0a914b24bc538832f07360a54149823b14f22e6404a81e706d6053c53b85550afa29d427f8521114a229c406880f1196219c5bb8a7b04ba28145cec34106c12e663b8825b140a2e6453d4b9b8d0e1dfa5ccc3410c3e1a1c5cbc361172b2bf43214b938eca2e461a0837089af0b7416f84d700f92e3e2b38b8d8ec21e125c5c42501292e2646588e911492e1e12c8837906e10a45c0c74507212dfe00f88c784aa0d3c1c4485b85f621660de8094906f10a41c44771865a096414943a7901a2192160c8e910b5001602e89c9000a279a151c76116e5060e196809482bf2394042c8fb118d001e3b18782800b001404e809b00b202140408027004a008c003800300020fac1b2885f10c6204c405886b107a21640c182c30582162426286b709560a8c44a87f90ffe209c41b8103020a057c3b883a6905b0a54149820904890e9e1a483a706e1001600283689057141c2984803900620b21b5cb7d0b56159c415436980b6020e02e89a8800b020c002424f8eea1532041c025004e026c04e80810106016402d824f06d60da45bf8b6a91431d6432b400580b20174002896286db15743c1400580ae008c012802700b2017402d82470102020c127836d013a0da400288a1146e27241cd832f16de0a4a5bdc6950f0122ee41388f5106522864f383eb06b60b0443188f110b120ae30588bb1141191604a81e7028d0016041805b10562e040408059049e0da4041805b16f6017401380250052001400089e706c2219440688cb0c892e164ec832f148d191632186450d6e0a8442a87f9108e1a1c1284b7b800a000430f862104a20a845bd884696172c2c0a74b8180b601744d4805900ba2e044b14b7f87c22dfc1ad8b8390ba21fa5c0cb6b10560204041805900b6093c1b4836b048e027404d805d004e009402b836110c2202443f8b7f146e29e44e4839b065e08ec1454b7f87c2112a5bec5ab0ace14925bdc8f510a9212e3a6865a8547020c00288550546212a52aca55003d2de62ae87878d161e1a5bac5590f0520ae040808300b2016c127836900020db404e809b00ba021401380250046001c0028b6b105622443fc884716ea09425bbc61f0d0e190a5baca7d16e71a2c3c04b71926e2a1404a4b6f8d061e025b6c5550f05287627f8a1c96d701744f34a1d8ab21482464c8f1119112a650e8925003d0a8e25481590545212e4488833010a0204003800302be0a74255482b87d60d6c431880b107a21640c182c3098a162435b84aa849f001400180010206093c41588df10952da648287ce96cf2c044274b65838605ba5b1c90711c52d8620c87d096bf021c255881911ea22425aec5c90a612d6e44288bd917e22f25acc60711f222ee47d88ba96af14142a74b55961e239246acb5311c521c647888d4902320444384b53920e24125a8c5090ea52d3e31286ab0cf12d360df80cb02352d2e2f486069693075422a4b4786a2007a3dcc7470f3a1e7c3dc4b458a0a15325a1c5d50f912d06485886f91e221ba3dcc7b9168212f2454c90b11e222a25a0c4870ca92cfe2e685bd09792cf62b18a7496770d7c59cc81110d12cde2828548966b218447d882e9667241c47b463d966623f4405886311460d7431e851c96671ecc3db872b0c7618e41ae851d16632c6c4334b2f81d614242984b2d83f20252595c8eb0e65205610c865680c7021c031881711e62052594c07505cd201e043880710412c9e111835c964b0fb4116835c964701ac4b14b218376025258fc22906b92c7657588fc9637203c4534b1986860d7a58bc2e705c6082c15e4b159622113a589c7b3162321fc587c8fb11f12c363b08780961715543c24b098ec22bba583c50f0ea52c1648388d0960721f4580c90710d52bfe00580870fee23d440c47fb80161ff43fd4afd90ca2bee47488ca95f3159c3c24af78a16154a57ac34106bd221e408888695e716fc2e884bc95e323ec4504aef8ab21e12576c00b09561fec477889295d7202c4314ae98f261ec2402c00b100e201242ec8fb10c10c9e0438327102e23cc42e4ae78d061e12572c3f9076e0b8a571c1f303ca0252570c4b9003d2b7e2ae857312d52b7655c868b15752b6e56c8aab0ac229da56cc55d0ae229d256bca110d2a285256ac31d0899) (q (ReplayFast.packedGroup 6 0x1a0c6324c678aea2a02632c5550f11318e57e836298c322044378c0698bf01ec172480d901a214a62ec10d01a5316e3758c1c98b309741c54c578ec61e1262ac4f10c152e263c287210e46190c5c4852098a7045c1c74c51879e3132627c7651431224e44984aa989b07542274c4b8c8e31260428850988f044c2a74c458ad2076c0944c1b8196306a292c5ab0aca11ec2924c4382260e32620cac7187f1a543c44c3d8ec22b3261dc11307320e3261cc6a10f0930de10c8360986b1aac32b4c338d061e22618c0e10a4130be3cd8c2d950215ac615cad118531a843c44c278ad61e22612c56b18471a443c24c218ad62a0209ac1350515307e3b18b74916309541c54895890e19723ffc8b109561ffc44a4c1d80f60b9a60dc1bf02e9306645f8830982f0fec15682e4982b18943558bd298272f7411e82910cae196c2678037092130461c7839106b6116411e828c965b07a45964c0f82260e3c0a5814f00660d6a606c5710f11302e089838e981315d43c44c078ede09341b84c05863a1b5c5fe4c038ae21e12600c7650efd2ffe355828c97fb1e4c20687b117f72c442264bf98092012c1ba4bf78ef61df45518559155d2fd632087270f612fce344824d04e52f862df8be097e30d3421083c097df0fb41ae4bed89a61afc25e4beb818a2fa62cb816e97cf1a543bf482581660252073c00b01ce1fd4479882497cb08fc11b801e97bf1d245ef4be3890e14b25f0c5070a692f7e296879d0f3e121c25e4bdd8eb208f4246865a97b71d7c3c14bd9821e02525ebc41708992cce599887297ab141c2964bd3846a195a4c5c99513161a844c34ba181e614ca4c5c98b1742263a4c5c781179e26643ae87630eca26344bf85f50f1215545e9895102261534282898b0ad6261a5e9c575130d2f3e3af8780975702cc17e809497431e242b88986968f0d0c1e5835c9643187c3204a1d8f1a1ec2463c34307ae0d8c430cb1d0f6120f647888fc906b1f6c38647d588de11d432e47d38faa1c7c3e948138f320ea2407c7890f061a6c3af8ac690171cf439b8075013d2026393872b0897190c57e835c831b1a9c3c4418b83da07bc520418791fa060647888a282b7218c433880b101e23f44538ba081070cbc5e6405b8ed610641b9400180b6000404141038e561eca04fc021012a01660b18435078100861538020800f0a9c5e7400180b20004003409b8dee1c5a02ec7470f91009644884aa80470d2420683aa804310cc1df40038eee0e32000c00101fa027404d805d012e009c01280290046015c0108a4f14e224bc4f38103146e0e6c04f8987000607b40a3814f01d2007c0c08a1f02b60f4c4e4832f04662d8c145868304aa2294502418183da0e6c3fe83f5031a1194308832d012a058c0e5415b8aaa0e6c1a1836310be219c409880f10e6229c50e85250a4229d4394857d075629dc20585a9118e29fc50287e708322a0204fca37073624bc5388a4f106a287c5dc87fd013e15540ad83c907de0fac53f89c90f420cbc1df83c108ca0a9c590415b925e29c441a8a1f0ffa0e6c5278181107a202c43188a3173a0d8c5028731170e231c2908095003e29cc0f380eb028d027e41a8a1f146e0e6c4978a71149e053c0f38095170e28141a0815b07920fbc1f5809f1391040e081898703160e64502876516da2e74430880910fe112c50f885f102621ac1a08765125e29c45278bab07920f8c1ef8a7f13921e845a381870291112e1e5844a83172f4c50f8bab149e24bc5dc8a7107920f8c1ef8a7f13921e840c3814701d2007c154823303160f120c3cbb903c21fe404a8329054e061a5e9c3cb17552f4621c843b012906361fa87fd08ca0cbc1968b6b012a06340b1801d09720ae41e14b6b8f421e9c3f64b4787f22ee4074801f04660aa40c583bd078a102c3a38371048e085a1adc34f168d061e0b2818706b5062e0b1818b16d602520c6cbb9031a0f045e7c16301292f36119828a97970aa41e2435b86b6007a5e4c0f10baa1d5c2828530978f1e843d38ad2976f1c943c14b8b8e461e0a5b5c32905b922ee2b38782906b0d0c1ea815a8ffb108c5c5409f829a2ee43fe809f0f4229240f38095054e108c1de47fd9772053c0a687f9013f06ec0628095003e0ca4119809e8ff30f041e281bd176d148e194809482070f840c0810306c90636074801f06a60abc1df818d078d0da621b838c86b708cc16e415b83020d6c081caeb10790006000836881031d34298400180020164003c05d12c500163b2836c8003017400389e7000a03f402e80570002219c40788a70a46000e51b898714e60e6c0f680f1028d000600280590102009c012800300022e741b08103068620a40ad87fd1069001e003839916d601743fc8555140a209e3b287828ff322ec433880f114e148c430880910fe00140a980fd013a026c02e8097004e009402b8a7314e224bc4c380f10292078404a8bab08a60f241ef83e30796102c4e48a7f143e1e8415383c28b1b263c4cb87e51331148e00280590102009401480030002287408288270ff220cc0ae858d0b12148a003c05d13ce2f242aa8bc714e615ec0038a749793001402e898701fa015c0a680f114e62f1e002809d013601640408027004a000c0008bab0796056c41987f9104e040c082876516e92f161ef83cb13852f0e21784310129) (ReplayFast.packedGroup 6 0x1e243508a149a5320fc3c14817902e021a41fc56b0ace29da40bc81711e620fa693c779169d34960ce82e702ca2f92679c56f12a20fbc07187e919e5348e199832b07fe07d404a87fd02c60f0c15682c7167e067400d801301f134862b789731822254a68fc56f0f0532c61f780e3196134765d18903111221a44c580e31631346e60889bc9a332854608899e8a97152c3a185509a2b1e343d944b598222682256c4ad096a177a687cd0f0eca345268bc09518ef058c1e182a9058e31dc0ce48df8eca304240ec8df1039345650a8a0f133e344e2b38d118d461e22687c7830ace32d665a89b29a1b0e842324d0b904e2702684c6c905cd33f62ed83ff19f233f40c481e3012a0a9c1e1c3c30e960ef2683c2e70d921eba682c783189f1d7c6274d018ace15bc4b64cfd9992176c67e8d0109a61762681c341180d20f641e8ba29a0333e466485db19fa176426a819d19ff001c1714cfd8b2e33ec0ce8077177133ee2ca8597078133e625684b50bb133de3b18765141933d603a819c99e732a42b7897712b21e341a08cb099e302e426a80750bbd33be6088a4699db1ea425e4ceb80ee06445dc83c499d304342a64ce78476189432c4cc7949620864108a3699570e3439e835b198e329e01b865a977f0e341c5810f177d30f62b58826981f09641c548f98f1a329a44ec1ed03f6176a31ec03f01f5029631e80a515a221ae4108a7c884b0fd421248218ebe107e2b58782814b18f465583ed0b421b5c3db88f711f2241c47d890511ca107c0dc84f70efe156405244f78d161a8453d40a58dae15ac2b38a81125a29bc0528a7a883f0fb436b87b71206222443488f7120e21ac3308c1f09ee15542b58567150228dc4b1892f149e24b45268a7514ee1d7c0fd8c1113520e6c2c98a05068204041af822b043a035406d800b02961fdc07e88f506e60dd4423841f04a1164e3bc8c0e89ef1e0c3af84a798522a02188c5930b221522052c78d014906e63af8c3c814b1d7c37b868b0f9a1f3c38b8719037202941888087104221ec45c889d0bde129c27b4ce58ebe2dd2671cc11134d338621584290129337e3538cdd8ad61e1266cc22d044626d24bcc9a7167e25e2661c9170d4e24ba31eccc30c7a0fb42d087e91346291c36b86a30f6e240c44488690f021c945934cc38c7a32ac6618cd883070cd40c14ba587321ddc035806906b610fc1c6838b02162e9221fc43d087e0252661c7770fd2184c30b895d148e336c6618399125228ec51a87770d061a543458a43148a189412e8add0fb619e266dc399125228d43b18761147e2914607c25d181d336631e87e919a9335e27284fc99ab27fc3b28ccf91461e0a666c06b0171330e3c288a38ad628da31ec63d114632f65238cb999a22e2e3508a3691471eb428982bf197a168431e856719560fb465c89730dae1edc5db88fd11e2228c2b38219045a1e244b786830cbe11dc5c54cb98f5a144c15f8cbd1992168431e856719720fb46668219199e330c1cb842d0eee30cc32f8477099a176425d84b50f4a16443f18cd50dae1edc47e88f111462e2e5c5851c99ab26e44a38add0e160bf4183828c99a70d341fa83c099a3159c3c44cc38ace30cc66782190ace0fb432f84770f061d94661465f8cbe1ce432c4ccf845a159c3c48ac30d4229e2666c5a10c7a159c1f68bb699971b6436b8ac2999312bc25b85d8998f0e44029835b01de331601a81469987285436b87b711fa23c4451851d0e4633063bf8cbf8d42281265ec4d30de212ec2ec45e1970e0e440a3805304ba01ac5488094832710b40f6810f072217840a3827f0326119265dc4f10e3932de12d87070cf12ede5db8cb706b932e61f68bb7164e32de43188f111fa1e0c38f87b28c7b32ac520863d12d932d655d8c118d461e022f0c1cb029617ec2c045db8bc212c42ed4add8d56097431283910cfa044c24d463d8b420fb431e856b14ed18f655d893f14ba1e0c3c4875d0e4a1c8c3b187650d0618f456e86a31556283c55b89b3072e044c12e8c1099671c943918c909963329c1af4caf924a0252655c3ed0ade03846558cad976e0d7a655c5a10ade038443388bf114e2e2c28f4ca9976e1e0c1af871f194f218c41e87b2994b1b0c15c4ca384660aa416e4ca18552085a64fc78d0fa1327603a81eb034d326e47987f5001532663b1836c992f1dcc3168752970f0e545c34c958a9e154428585fe992702b4019813d00d932461af8b319662147a2c1c5350a5e14142c14c8f8f2632362d787b2991726641f08a4a99130f8c5254899913212aa59ac56901c22cd2643c2470725312630f868917e631243204b35825a2cd41af4c8586860f2c1af4c8386820dd2640c5d50a6131fe1ea835e98fb16fc2cf4859871e0e34182885898f71ea45f84ba387ae2e8a63cc3d115d130de20583928a6f0384096452f8a5e1cec29b483184b22e1c07e812910621e2445f868310ce30dc1464c7781de03a400f4c758e561cbc3da8c7391961902638c5a90a3d31be394851e82030d045f740ff820203fc57f4bfd87a22ff2636c22917392c661eb8b1898d716a455f485386c21cc428f43a7874e214a617c7b5030f061c28f4bdf8f622d5438e4425884a058c1de4b0b86660cac04a48cb9616232a579c6d10f611ee63cd8a9b0f3a29b46178aa915e61cdc3dc8bdf18d3))) (q (q (ReplayFast.packedGroup 6 0x11845f68cfd17b6177c2ac856f12d5177e3be8119071905ce2a8833306560cbc3d68513095a176c44e83971a7a116404a810f0bbe184c306814b0396165c06281728bbf043c1cb8d3d07e60d345cc838d0712184c0b4877b04ce052c00880fa8b27134c26a82e28aa315442d0897919561e342a885930f5a144c2d083f3069a33ec2ef84d309aa0b9c10c8cf112a20fbc07187b3163a0d92678c56f19e125e668b8d1d130225e44ad4cab8aa21eb428985db0b421fa45f6c97717da2662616c05100a6253c3bb83928b27108421685a10b262f6c2b5856f12c515463d68513095a176c2d0889d072e32ac23283f30fd2184c30685510b261d7c68e8add8f0228b435189a08b2734745184551872e1fa42898d3d185a2b742b58559149e29d43be8593022612742a84add872e21ae3af877f10d62f9c35084f714f2293c56e4cab8b4210b42108caa9a7b0054028800d009e03ec0a34d318ad630e2691c56b185132ae68e8caa9a1717d43f14cf98b4206544c183ef1973038c4518ca897db0fbc4bcc0e3101715bc65447d58eee1df45258a3f0f1a13fc2ac8187830e1eca212c437198d065631b8195084a1f54197832b0666116440589790b4232e43f48bec997307d41cb87e90c26183465c8cf90129202e3ea832f101625e63f4897899b7044c2a5480b8faa11841ff81f50faa0cbc195833308b2336c28987e90c26183467e808f19f2348c4054cfd995e02541a6805100a60e2267cc10f0396063c0a54cc98aaa2f6a65cc051009e253c5ed85550ade053c4884caf944232ba3eac3ff03ea168465c84650fd20e541cb89790faa2fb65d18903111221a458c80e1167f25cc4bb8ce512a525e654a8a9b19ca26b23eac5bd0b42336c664856f01c22cc410c8bed1016090c3ea892b167d202e5188ce513411f560c8821902ee090c40583c3167e25e416882290faa297a5f6c2e705ba2fb453689a719cb1a8c5e74cc992b625846644cdb94ca28b4664c243167d32e620583ff03ea168465c83430f260f5c5d188f71206241c444887310d20eac58c815301aa03840ce80751992259c4888ce0999310b41cb861302a2052c027811319c22a246728a9a997310842168cab94621d7c6984c77979e292a41ec75d0ec6336c2be8a3e884b10945234675869a070e1fc81c2884b228c69b4243869a070e3d482ad077d065e41e8862832b18dc65c8243032a0cbc0cb893f1a26245a0cbc33306560cbc1ff87ad0a2633e466485a1012a33840f18197084a34041cb81c30fd910960f183ff0a261eb469787ed1956070e3bb810f07220e343a58751069e0d6c133807701de052c0ce81c30b021f8c33a8552832f0cac19987ad0a2633e404a81e319c20ffc664834d1a16027c2128c7719f61d1c39b8bed058a34042ec84cd0cba30fc5ed8ac6832b090c65c86370b421eb40ca805100a624fc2b381971a5e1e0c5ed875d129e10b41c8419780a601441a6842107261ddc3f64195848632e41ff87ad0a2633e466486370b42065441f8cfd1a5e119444e819703e2078c3f6809519561ddc12c838b0e960d6c11c82e705ba2fb418185910fc534be1ca8397195732ac0708ca907ae34444d04cab9a22254a5dbc23b12dd090e65c87ad0a2633e466486370b42090c4a38d3d065e0cac1998abb145a26e404a8ce10ace0f5c3c181e31a5e32a45db875d0ec20e5c08780d50f1208a456481470d062b0c3128caa9a7b18dc65c883f04860ffc67e87ad0a26168469e889d1a5d34f623283971a5f28b469789729a7728c469789769a4b03846544cfd87fe1eb42898cf9199216842168ce103e21e0c03a875f14620f5c6548bb701aa08640ce82e705ba165c5f64243928e090a678c0e11661090e3d6851307fe10841a68cfb0bb2135426984cd19f216840ca832f06560ccc55d89b9012a027c2b381e302c610943a38737033a0b1406a865d1662082e1148ac2832b1eb428983ff08420d3467d85d909a6168460e8219032a11941ca83971a02082c06a8b30841706541ff85d909aa134c1718c1d041613246648cfd1a4a33c41214b318f061c943918b3106c132e665c8a469a731d843c34cb99972290269bcb8b0f1134d6154801e9a170fe41a68cf919921e9c21b83bf0782027c67d82a917da06240c7819102ca176400f84cd099233c416280af008933c667882e695bb1dec56e4cf1806a33c231bc0a50c6e27242b58d0a9a671a6c3c24d2997b6277268bc3ef07ae260256bc16f078118de69485a10a2618dc66a8d17140a248c50489590ad6038465483c907de0f5c4bf89fd1a462b5a698c7830ad6287a68bc6371a2d34be07083d71951345e3b28c3d1a3e258a31bcd2919aa18dc502856b19d72f6c3f48a189837038c6544ad79412280c59f89230ad633ac370865995ae1e2231bc7ad0a26335444e8d290b421d941a088270aaa15ac5388a4f1a2e287c3c983d71746347447b89030b9a16f41ff8b3f120e222447588690f022c641ae868301aa145c10c87330c3a18dc53c86e10cb2124403b8037033a306c0a44d178ad60d043d68513113a168468b898719621e343f48a809a2f0fcc2b58a4f125e29c4697832b06661ff468b4d2f8ad629c45278b3f125e1d9467586e11a5b29f45bd8a7899d72cfc15687a905c60fe4675419583e2065467e4d299a521d94502883f1a57) (ReplayFast.packedGroup 6 0xb243f48a0f144e0d043c983d716320eac256c85f05c3241c43942c98b52159c65483d7104e27f2052c3ff0f5a109c3fe8c4f00ea327405281a301d203bc57282c900ea029416a8c110f02299434e8be515850b564cf89a7137222945f2869513690b4e2d4856716610b266668ca30476132c00f84b90dd904de1708cd5059204dc4c1889112ba038c1f785b30faa28ec494818b195234742b385591436290451f834d165a044c17c8392826f0b241708929147604dc4ae856f197a1e245208ae3065221ac523418b8166216a09bc2e1059202cc66a89291476062c0f08a1b012a0d341fc809f08660be439f838b026e0e4a164c8190592286c1eb879306861bf41708cd5125228d40048cbd148223744ae856f01c21e241af87830d06218c433872311e222fc47e88a70f62148436484770c72290c32f82d505a62f940d180c5034d0b2651a8cd50dfa19d451d800907f224a417084ad0346059c25e816302ca069c1a685130f5a1fd407c8041107a02dc26c82c910660efa41ec3f9069a025404f832905f21cfc1d1838a8feb28ec49482e100120fe451a86fd095a069c2f087a7198d1bf665e8a4105c233544948a3b084a10fc41e833112ba291c4d1856f1a2110963d687ee85c30b84212895d0ade33544948a3b1122260c37e8cbd0f061e24520875d0ebe1d8c3b0868315c6292c51f8a450bea098c38387e30e8e19e237ec42512ba22444c182e10ade33544948a3b197a1e0c520875f03e610fc52542e1884a2574070856f19aa24a451d8a350012144c448898305c20b3450d879307ae2c643c4878310c6219c341875d0e461d8c3b088f1117e28fc52288fd114e1ec461886c908ee18e4521865f19ce189432a8be507461cf41dec11707190b361a683f90cea001c3fa807b059a12f40b383bc800f1bf41688006912303842b783ef0b6632a2170c40b084a2574070856f19aa24a451d80090a26224450d83430f260f5c58c87890f06217c43188670e461d7c48388f1117e292c43988fd114e10fc1d487b11862291c03a82970d9218e435182e1148608ec4d14891886610d41fc8095108b01d405287f5834e068c01f816501f110962128a1b1122062e65e818b120908c600582310fea23cc4224905930616cc68e48dd999e1d743af87630ec2292c51f8a45022615f42fa824f0a961d443a4889d973e0e4a448ccbd1482335441eca47114620f2435c6a3134520f63c487830d4620f44d148559a6e291a212c42519aa0d344948a3b10aa260c1f785b301c61f5465485670ab2290451f8b2d022610cc1c983071042292c3d38d0a90ab0d344948a3b07f2062c0f58567013e1e9c5ed8a4a884b20641fc8929147628d400487ad084a066c16881a70bc220ce3d387ee884b109466a4831987e290a40cc98307de16cc65c480b8d4e1e12168c3f900f60b42003c3f9000e069c0d182dd02ce059435f80f9097a00cc26580b88dfb0fe416f8c1d05ce0aa41568077003e12f45dc81650f560f0231bc56f104d185e4838b2a895b0fe403d82c700ee12b22f0c3f901d203bc00f8bb90bb70aa41df419b87f2066c2ed85e100f601dc16684ac8bc30fe467f81a28bb70fe403a8c9d05c603a40778d348aa3001c03d83f90336001c168c07705a212b65dc83c3077e059c676400787f2068c00382dc83370fe4173807503350d663d483be83370fe417382df183a01dc15382a9055a2ee404a801f097a058c07481090a1e034a0cac2ab042d064e37486e1097905ce25586fd112223d446e40a587f2068c1db82dc8013144c3d685a1014a18dc0b989c5138e246c4e680090bb6064c0cd835912aa22741cb87e90c2627744ec875f1822266c19a832d032a02541ad810f00d2053a1acc0a50c6e05cc4e2800912f6038c1f785a1101506564e28397139a246c5c28335032a2efa0cdc4211a3a270a0c9c0090f5a144c2ed89cd12361fa430a86170c2627744ec875f1822266c0ca819312aa15bc5ed4193872a064c6708bbf08ca0d3420441958ef61df44eb89d10ab234e20c9c06b199a054426a803900fd00260ca89550ade00243f48d288013064c22f85a102ee00240ca89550ade038465483d713860d3467d89cd123615444cd8335065a2dac04a816319a506560c9846108c616840bb8009139a246c4e38195133617844e3891b139a16840bb80090326118c2308195095a266a0cac335065a065404a80e901de043c5bf41938b4205dc00489cd1236064c4aa856f01c233c4654835907920f5c4e1834d19f6066c4cd85510bc31fa44ee8ce513b1066e1ca8465039a07c40f188310129064e2d081770012273448d85130f5a22741cb84650336064c3f4861313ba27640a5875f022630444e8899b0ab221aa0c9c5a102ee00243d68513113a0e5c232819b139a246c4e389d3095a159c4cd89d90fda34e43bb8ba5032617840a881130b0115462d0895519e208a44ea82190ade144c3d685d9099a134c619865e895b274c2b3818d139106561cb8335065a0254087814700d209fc1ad83888013273448d89cb1232102c216842119c227744e180970f1a1d7c1a183d7174623dc4838873120a204c1d587cf193e1ae417881b30b16021c40c88f5106621540ae8009054105ce31b85a1032a33e40b989790aa205cc2d087ad0a26176c195833308b212b41d2834d0fd2)) (q (ReplayFast.packedGroup 6 0x21d22c7c8bf0b1d029e45f80a6903b22fc455481b917e223a40cc8e911cd1cce476873288db230c236458f915e163a281c89f0a0512ae44b84aa840f210c10340a79046029a043c81f010d200640d80868017200400547f787322efa07fc04901fd1f560098c12813f0d3404f417389c605ca3b8c3e71809018e3b68b78808f011c031470f8aba315a29bc56f0a6d1c362108cd28e171dcc65b47098d56339a37fc50718f91bf63718c1680430d34010405b8692016a311c3950ee1094602582508a0711ac281446d88da188a2f7c4e30dfd126627085ee890b119c242404d809a126227ac4dd09e9041e0248106820b0124082419b886e066a327c4eb175513ee3ab8be0892311bc248406f809e01ba036c04f00d9139627284fa823b014408e411f80a2047a08dc051023509ae029826a84cf014c133463789d61c2a132c05304c917fe27485fe8a2311cc288448f88de123a249c46f092518d627587088c6313ac38645fd89d61c3a2f0c4750c61154627485fc893711c424d426980a609a224ec471093914561818ca489fb013c6494137831e2faa041c0511699001e0038083026d12d637b861f0ccd0a5e63787b2826f04dc2b5898b0b66347450f41379a2e14544c54083826e0fcc0418297084211941ca84b50ade34044a987e909fa25ca25ac4b507de14562d98c1a896b001c4c542978106001c09b82970ade34044a885b319e50a5e00384b4810704dc1f98083072e10842324083800e0a5c04184b50ad628143c683410286262a25ac2970f050b3640e8086852f1c9438f876512fe050e2d98cb0810704dc1f987830ad6159c04184b50fd232d2041c39b08ca109c5404007810604dc003814309d613a427389670ade2f6c3c1878915361d743b08683085a1f8c54887470ced066e3bb87a70fc5050e0038083026e0ffc00485130286066c14b84650fd20e54166856f167d13f66728976859b001c09b83ff0a2600240418143052e11941ca819b0fd21e0c3af89bd057b3444568429787fe10a42158ce100ea068c0d380c501f205d4008803f09760af20cdc143000e020c09b83ff107e1e0c3af819b085a11941ca82cd07ae0a5c0708cb30f1216a44d986a315750a5e4b6829712e50b365138a2d052f16a4697419b98d634ea0a1c007010604dc1ff80090a261084166834d0036004c4b080f90ade069c03a809f0f4e2f6c53640078106001c504863712cd001e04181370286001c4ac856f19d5001e0418765000e3484413400786821d940038143010604dc1ff80090fd2209c2b7897312ee256c3c683d70832066c27e86c90da22c644b7885f0476241c16f8873052e204a1d0c25b06150d6e3fb800a85a31e04483871116d1001e0a18083026e0ffc004851305a211943f483a1189e144c3c187810ade25844b980070d2a2eda0a1c083026e00246808143104e34044ac8a0f13fa03842d483d719661e0a15ec2bd05b90b56033828a8287144c16882d50a26280c4ac8a0f000e03840a142d59a02209a168c3ff108a1ff20c9c87511f62422052c0d50341020e09b83ff0012020c27484e5014a28241cb8465085a2a6c5ed85550ace186c54640a58eca139427480a516da186a052c76511762a32041c13707fe00243d680a5072e1194205842d084210a42158ce100ea32740d180e901de05d425884bb096e16742cd8b17003e0d6c36488350dda2f9431482dd0422020c0c981b90df9064e3bd86790c9e1d4a041c06b0105029609b83ff00120294232839b10321fa462781931a320b4462783410f062b7416a8419096b346c56842d58f2613f428a42d1989e0b446278d1885a31b243c1856b05a22a040cd84b485a32b44516819b88321f520c9c19b1a0a15ac31a8a05189e064c6718a6483270b442a885e1034616740b288a503260b54419c69d0d462b0a31ac0750c6a068c2658167149e33b42f04819826e0ffc05284650736343a3fac69d114918d603a8c9d028202e20cdc635033517862f082d1034d18d65328a0311be269a164c7ad0fd9050e10c82d2814b04dc1ff800908160b245e18c4f02861fd405283430f26206428ac7d507ae1e4c1a18b190f06217c431890711e221cc47588fd07560ea43c08ba302a60a5c28a81a105be1ccc07482d50c6a30445618a6517c9029605282c91786050c6278adc903313f43c147f582860b245e18c4f014a102c1ff86c90dfb1bf43eac3430f260f5c3d88903111221a43c184fd16311bf64d08a1f0a4315ac0c644fd87ae035428d81a11746054c48183ab095b222443c44478d3a1e020a1c2c91786313c052840b07fe0e6c29086fd09fa050c06a81a102a60704223830105be086411d84b906861e4c1eb83ab095a0d7225cca2d16f628a20a1c3ff014a0b245e1839b0a421bf427e87ad097201ec62787d5012a07240e081c50342050c5b6814e8fab0c0416f821904761f541a187931632231c3c1885f10c615ac48388f111d623f43c08ba30a2a1ccc31a8a788fab27f45168ba7145113f63d684b900f60b6c3ea8095039207040e281a102860a54634814e8287050c27e861a8fab313c1828b6f051912e60d181a709720704062844702ea0c0425884bb096e0b745f286ec8dfb2afc41f8bda8a43313c45d44b983460b8c0e08301088d0b26052840b07fe02340458075193a111c0d180d502a6) (ReplayFast.packedGroup 6 0x152c2a78c950ea207242ef490b8a0a14b246bc62b0ea521c60798533006e0532279c5bf0a6113be27984ee903b08a45f2472997060d7a332c341163d114e0ed84528a7b199446b8871103a242c29e87291a39269e4d38374919b03844664c618642105c6308bd6977b133432f4b4196822da259ac321173d223611b823f15c120be312867c8cd303f42f189328a031d44298435b878e0efc1fa816e825b10540e9844e809b076c59a402f8e4613fc280866906b62234026402985fe3512013c0df004e04b4417885d15e20d840178c30804f009c0148bbc9a93351c44485db86a6176a6a3c35502ca0f026a2c2110571350e1a0841706e52f061a68bc0919b08a4466872f0e5a2ef65de8360919b08a44664d418afe1d4439e8d3f8b9203c42984d3d8a6201042494d3b819a047a69bc8b7099a2b7263fc0dd18fd2f661cb8ce107160e341318bd89a6b0d3c1a8846e9a5f17d459b4d29943a2d5438c4d2195f623fc3d84d1d8ed217a43e64d1b8f622d5438b4d198da208a43d88d0f963a0d72685c63f0e5a147267fc3ab018220ee1d483ab0d6e057441d889896930c845a44c718ad231c267ec40f089e06a41d542ed85da05ca67cc77b0c5a098433c4cf38ad6258a46dc3d107ae278a36ec4190f9d12ae36e84ab11b533c62ba8a728fff1bd43e745b78ffe16da001c42d000533b60d883aa97f32fe44904ceb89ba138c38b4ce78d4226a2671c50b0ea503fe1b880ff06e5335654b801d0026006c4444cd3979e2aa2453ca85114d331e5618cbd8dca32e654a801d0026006c00f4cb78f3a1e7c5cc4cb58eca277a643c2730816321a658c6a30efd32ae6888972994b2b443f28aba99271b9c5614c7d88e611d43a9460989ba13843044c6b8fd62aea634cd1113ed319e3f38ad098bb1b9c3aa87c898371e640db8c1a98af06b40d787d08df31e6420d86f90f9d017602e865c98a326b46284beb87962faa628c013003a006c4214bb788222eda365c40b08c9188636586210c81306e20e87d091ab235438c4c178f3a1b7c3e44c1397060d72453c013114d30162088c50919b190c46788cd16722c6c1b0873118612dfe51d8b7e97d732142088bea969b004c5a64bed874e09da5f5cb83089d2f9630f86890c812f8637286df173327ac5cc4bc394120074009801b10f12efe3208bb982be1c625dbc79916d12eb633b867d060e18c25d5c0db01ca2bb2454c7cd115214f25d2c2fd0c6d2da63b386f70f9d17b60098b688bcf179c2f68b5e973f018435282769733007400d801310e52dfe00e801b002621d25bcc87f10ba2c9a42bc0e106bd02960a980a489df13bc5af42a18d72002c42b82a096ef2d4c3e74b69803a006c2544b4d803a006c42d48a7803a229a07fc24b01fd0a6614c8afe81ff092407f471d86321c725a2c65b0cae133c2484b3f8ed60dc259ecab70d3a26ca598c9ab134a2bfa595c1bf0196047a594c75d168a33da58bc3f900ea0b7256ec7370e9214c2536c28f02820a32534c3150d9a2d7a532c24706ea03f4141c1490506052a530c3f9165122e640388b894bf1c0431586c681031ce404047dd8fba186a52ec34d055208cc12a82170e820e3c1c5810f0866025403583310515099e21083f3072e2964232832b1616043c1334a59865e0e6c23246ed891a010c37682e684cf0d341c4838d0e7e1dec1df82a904cd295615483590039293e546857312cd26164c28a8c946b21ec2b18868940725dc2b98abe93cb223c2b9887a939b2b7c555856312d9271e1a0867f06be269e42e886c93431eac2cf49858aba2a224bcca050aea25624b0cc6712ed25064a08b3d12c525062b0857512d524de49b896d0aea29da49bc5730ae2258a499c54b0a9a1de4234492b8eb224a6313875292370d3421b8bac92270d541a984b6920f03ac62e490582ce1eac3864345868a0d1c3fd48fb91ea164c17184d10a6923d626984cf0a6923ce3af81b904c22112478c7ab11560f02477c163086a0f0a476c34d086e23ae3d383be91d3019c05c48e787e60cac19988c291bb1d145bb48d98eb21972463c9b50da226e2461c7fd012a058c1e148bf86a60f1245bc7370e9214ca45ac151028e15ec08f48af8e7a1d4429a467f86820dca33dc67b0e8219fa455c16b096d229e00d886a913f11bc29a407d807a01f204fc3f9013d225e2b88c2891231e4c463401f928e007a447c93f112122264a5888e90f724444444879924621ea43ac92910f121ce48f887490d724dc52a4869927621ca431c94310d5216e4898868909325044314845929e216a421c91710911bfe48d884489bf24bc42144bd8f3e1bfa24ec933097911c602a84708937139c24d446989ce1272026c4df08d2013225ec92b0979007600e84bc8027004c25e401b803612f200fca65003d224652e801e911f29a400f488992c2007a43dca03003d21e651a801e90eb279400f487394b2007a435ca61003d21a64c2801e90c7297c00f485b94da007a424c9a7003d21164e3801e9087293c00f44b7896e007a238c471003d11ce239801e895f12bc00f446f88de007a23ac475003d20ee43d883a895722dc2554087916e021a005c8b7001520e645b8838907b22dc45a483591de2362414c8ef1091208e47788288a0723d4281402591ea00921adc8f506b5081e44482068e6723c4399481f91f6)))) (q (q (q (ReplayFast.packedGroup 6 0x23ae21388ea9bdf108c1e14bb98dee2ee26f6c48d115d2ea657588fd175137ae62787809bd3059c0d14de78ae21e0a17bc7d105ee1f326f2c42305660efa6f1c6d908f6342a6f0cc0d1409377e5ed8ddd8ae2281245fc7a9117d1afe15382dc86b31afc1ac4ddb83e201c40d34dd98bea33a62868ce89baf15cc5ed45ad958e105c50842278b5a1eda10dc22704361fea1c6c3970719205e40b81de99430d4c3168233194136b62988dad0999375640888ce9a871dac6a14dd382ce06921e3c7a90d7e0f1a6dfc167134111ae1cd806b028d00be235802e89df12242774c958e7236fa52ec75519291bb600b8a5c82d700540b5433d89ce13ac33d4337866e023419e402f8e5a00ba277c03d0dd90b2e1f182ca89bb13742774249809609222f3c4e10bcd36fe3a68dbe98f70e5463d4d8f802a363a590c68f164112162338484992b004464a4d4987f2352252ec39914b9230e1fa88c2966324545984a5586a6295242ccdab10b12d363558b4c80db0e540364c8f87ba323a63fc34318fd01763aa805c82d71eac0b542d586620b52623c77d188d241e286890691e723cc627471b8afe1c6a5c0c77d170136de3be8db6982f1d5460b4cbd8dbe32f2649cc9313b1297e3d18a5e9aff1ea46bf407d89a201f2234c05508d1202654d801310113746347832104e5373e15383be991707ec0f78c8a874f0e9c1ae4dcd8e6a1d045a24dcb815a01ba6ccc2ad078934fe1e5840d138d23c658e87b6823f022c035811f029d190e2dc85c5003908be23e822f0c85202654d801d0036211238dc7430e6a34fa167c5690b520f8c69242cb8da22022039c073001e010c01a82cb058a0b3c1e080b909b206240b7435b878e06fc1ad416b82d60d5400c800f097623c46cc83c48147028c050871a9b931d0439a86569b8f09743bd815e9b8b1b9c173482f88420d341c542d584720b52196c77d0239057e355882e80db188c12c832d00da00d4146409b8da636ec0af809a8937015424d406d811a01b43114dc399c2177c04a42919b0601b41484dc1869a0964219838a9b7f14b42988041018611d26dec7510a9136ee11686d31b25125e34686f7092d36e631682570cf136de28681170aa536d61fc8165034936ce1c781c5071536c601b828a98c71b4c1168c631b25342e3da88fd030223246854daf80e206726d6c5d30b82004a465c5330a6211dc2d0863f11961eda266c5330a6213342494dab80a2014c1c74339851a360c19c4d218da234846ca4da9851a00d41494da78662019c11c829491630d3c45848d191a21c626d2c6c90ca90a5e14b81869b3b1b5c50e411d819604723edc25d0cf20e2c1c781c50fb531ee1a6842107ea0e341c5825904aa36741978335012a230c0df8c7b0571368e36885a90e3236865aa87ae9aa31e343688d509a531b446944d9f947e0c744e849cf947a0c744e74c618da231846ca4d9d87ea078c23242978e620a5c1b14d9b88ca0c2c0f14d9986020ae26cbc04f00a60a4a6cac6d11b27187c3428640896b1d9c25a4d8f86a233846c780949b23187c34286669b1f04541c6411d837e047214fc893053e20026c6c34f04c20e3a6c5c06f029d36260a58033029d361e2d487b2852f219c5758b1b11fa0a5a6c2c34f08e1233653b896d153e26cc55b856d0d3e23326c1c28d015e0a425acc5af16b136061f783e11491314e3c68c8c97030d446294b4d8c4a08f411a84710cf9262642e8b0f06ba1cac3da48a993122d322f4c3e30a7b0c84226438997020e2224bc4970ed2156c2f4853d0e4e1cb44544825837620926bfc7a10f5633526beca3107ba2662182c301060a085a671c7a50eea338a6bbc3d907552bde25b886908e201443ba8af68a1f00746bb40c58a1e03142cf4d7b8036004c07b4d799382088c4cf4d778036004c24e835718f935d63a4853487230e6c19a832d19c2025408783909ae7044c3be857b16ad35562d783ef01ba15cc6544c9b8ae61e0a639cc7317512f662d38d5491171dec5ec44859936222c2424baf87322eba656c87f10ba32b26b8c399021e053a5cac5310a5a035423b8b9506c935ae34d8788924b287c34d8789143e1a6c6068a27124a15542b0856b0aea2894511895b0a0a35ac3b2875f13fa28c408985f5126520a64148800986f113c07e8c369adf1d743b187650ebe28944fe8a310afa09741cc81130bea35b61c78751049d35ae50f8d698d361e026b3c7550ca9078e0f881e29acb358c51645ed9442170c2f64d638d42287a0f1c1e3012917b62eb85ec9ac31d846afc6930f0135761a0835c9ab71e3c36787b09aa31a1437d4c6191962872534c3250daa29a2124c24b04922bfa46ac35f1aa21eca248c4c709211bee5b486f711a909be12684170ed61e341a083e317223184137886d1206243442e87b10f661f3c64f8665164e131437d8587095509be1a0888716722044137844c9ab32d4c5b44d5783da03c40a54d558f221eca137c37104de0d72096c44d08aa04b420981dd16bd354e0e3811e9aa303542d0853096431b441148b20919b11ec46648098452191c4048d209a9f1a6411482728d9b1b343c787b096b32d643d94d4d806600fc14847db8fb60c2422144b58d0a12d26a5c5a10f65351650e8417162934761f3844c992b18a432d86570dca12425f2c54f0a92071c061811a963f) (ReplayFast.packedGroup 6 0x1a3e15482db07f20b8c00b80110646007452a8a5f0d1d1e3e34c86d10f161c9c3c8878f077e190420588cf1bf22ce451e8927147228cc4ff8bab18d9207634c8bb91039237e26981a2909f1cbc39083708fbb2fcc5b38d02816f005c0088323016e1f746038ace8fbb02dc154801705b60fe4172823300220c8c6fd89b91066381c4768bcf15a102de1fc801700220c8c15482db1bf60d4c4c487a711da0efc21d8523016e213c4da40b7802e26241a982a907f21e9c1df8bd105b623b403080110646237c60382e3031602dc34a88a50f12282c2aa8567141e173c3ee48df8d2a237a4c4c9890d4601846698989162e1a8c6108788962f33944c4c3f9002e004419182a905b637ec4c48233136a1a7c4de498987f2005c008832305520b6c6fd82e5180e2b1434f8ad291f7290c34fc695179d01861fc801700220c8c15482db1bf6312c6308d29176a0184562869d11f61a7447688de80c30fe400b801106460aa416d8dfb18c234a45da883300c22f3c327c83315a223b4703406187f2005c008832305520b6c6fd8c611a522ed44198061179e27ec4768185914a277a030c3f9002e004419182a905b637ec6308d29176a20cc5e78c611a520b6c5da801706a60fe41548011064637ec0c2862d0d3e085c10c806105c61b24419840b0c9e26244768b17114a284258bcdf9114a27fa4c4cac71bf2292a327c8eb084237aa26cc85d161e31b43d7813781aa16840d3406186a60aa4630862d0d3e085c0c28d2905b62ed462583f9002e00441918dfb061a239c16b818b05f637540e08095016e193c419862d042e08642058061034e16842e9813714be007209bcc7709b204dc5e78ac689b327dc56883e30f1a2c4c22641378da22f3c4c489fa80c3070431682170432035407881370fde297c00e84d908ee018458b464f802e0b6c1548c611a522ed462583f900220c8c6fd8ac50d3a193c47688fb979e2b4a327cc4b0552005c16d8c611a522ed41fc8011064637ec32748df914a285a428c5d3034d1a7e0c2840b18c234a416d8bb507f2005c0088323055237ec123820904c20b74172830d0d921a7a3fac7651a9e2d9c5c8469f8d3e1fd4561884f91be28423fac69d045209cc427885116020214320872f0e420dc4706469f93e61fd44ef418585b60fe400b801106460aa42ed8a5507861cdc3a487a7030a082417284cf031e1554008801911e61e0a327cac50fea285a0c2c35307f2005c008832305520b6c6fd8c610c5a29542e985db0f4e1cfc3a48737078634a45da864f05c623ec26780f1030a063c5b5855507460e2c682464f87f20f0c0b187a70e7e239c32781a701e20e8c1c58c4f18221a7c3c04e0f87c627fa327c73f0c9e1ac433c42db802e004419183f900f60b6c52a4d2984ae32825dac3f9002e004419182a91bf626d44dc8695179e26f44768bb498c3312c154801700220c8c1fc8c610bb629541e187470e6e1e9c03d889502c6383c291899d136a26dc4de8e1113761a1c6944e1187f2005c008832318c2295403d82a90786058c2918e0f0bb61cdc3a388950f4e1d2462582dd11f60864078818516d62bf2694c30d11ce268c4dc83e30dee34a2291c01719460cc42914e0f87f231842ed87370e8e005c008832314aa22543d381b91c1e111c5604e0f8d260fe463085db0f4e2da2686c2e305ba1b2410c864096d70aa41fc83c302c6005c5858d0d05520fe41e18163002e00441918a5500f6176c39f87490e6e0d4c58582e305ba2dac2678209031e0e4c2bc811c9c1b304450a4c6198c20fe400b801106460aa416d8e0498971d5c6254c6185b60fe400b8ca30662062c17d8c611ba9382e7058d6113e9382e1148e0a841726e410589f69c0b37ec7024e0b9ac22b02704c5d309b1381670184370d122ed43448d611c09381e4528a149c0b22945094e038d122da26fcc5e91be2220237dc6fb149637e44fd4b6983721e0237dc78d16d21bec4848321010a36545214afd933a26d44dd89b9137a26dc57e89a29c03172430d4dff96422912137ca9315a227dc531826f148d2c864f18a4313fe2cd45904dfd958227d46368a1284df2b241378a149aa326d44dc89bd1aa226da6fdc23717da0b926fcc5e910fa21fc5a9808516422b1c6fbc78d16d131d61f187b712062ce41ae834118ea28424c4c3e3089a262443f4895846e1ba444a469790661a5c4da4dd58552005c008832307f2068c45f85d300392fb63708bec85b70aa400b801106460fe41a9807b00ea00743fe8bd10c5e22fc3d481c1013e1114182830905b61b1a630c1c10129312e00b801106460fe43d085d50f92301e37586e300392fb6374801c95fb0f8c630468f85f62bf2344cbed0d122b043478ac28d131a2434c8ac897db26d44dc8685136d2cd61a08dd5180d2bf64738444831f14b40c7853280c301844ce89a9136a26e41f18697173e2bf41b240619066018234fcac30d3e29f2030c06112ae25bc165897280c32cd44fb8a7d07c601845f68364966b312c4288b3513ce0b2c53c4c4b90ba02145cf89f307c60d925cfc6d10c8d2c5e523895d146e292452189a30d3e1b446258b9e84bf0824108825f162e230a5e5c71f0f612cfe20c8b3e86470fe40b387ab12262f2a189c3230626179a6fac7a1182e1f243728bc29be71a8c6044df18d46232432087211821)) (q (ReplayFast.packedGroup 6 0xaa465182dd1346083c13589b8820703fc05b87ad07f2005c008832305520b6c6fd85db07861e9c0b185231346267c4de841702060b7410c8afc82070c346a840ff816e0fe407f81370206176c3d3826e826f03fc05b806107f2005c008832305520b6c6fd835303fe0b7410c8a47059627da081c0ff04da0fe400b801106460aa416d8dfb061a040c17286c915862b2450a820b1891040e00b830d081603fc1fc801106460aa416d8dfb043211fa07fc3f9002e004419182a905b637ec70583f9002e004419182a905b637ec05b80ff05c61b240818321060a1cbc1f18a11158209341a083a71ba1040e1368689148629144ff8dff1b26187c126876f081623142ed8b050f4e199c37b8a4a81ff0fe400b801106460aa416d8dfb016e0c3418280ff0bb61e9c0818a43148a292c368881c820702dc1fc801705b6004419182a91bf60184186830506a607fc16540ff861a0c14205818b1bfe0f8c2f4887f10ba2c3c1ae8365026e040a016c0b707f2005c008832305520b6c6fd801d14aa18bc45f87a90816058c291802d05ca0b8c3638219061a239c17d86f301fe092434485fd11da11fc1898dfe88ff2b2450a8ac30fba27da189c30507c617a443f888310ba20641ae871906821b44508430593e627d44ef86d11891092601682a907f2005c0088323003a22fc0b181530d1d03fe15483f9002e0044191801d117e058c16d802d05c6239c291862f14aa02dc6fd89a3060a26e2016c3f905b60aa400b80110646007445f81630a46295420580b71bf60d4c1248313005a26d44d188e711d603fc16e89bd136e086423f402d87f20b6c154801700220c8c00e88bf02c6148c12483130b1e37ec26c802c8b1f0fe400b801106460aa416d8dfb0d121a6407f8a4289b30fe410c82dd11ce290c11489e2805b0c4c12486c907f2005c008832314aa102c05b82a905b637ec01689e3036e291437d88ed164100b6189801700220c8c00e86c907f20b6c1548a5508161acc05b80611bf60d4c0ff88e711d603fc210802d0ff9130e5098a1908ff36543c68d59118900b601689f314222b045638d030f1a2d02016c1f1012e00b46c984238c8e2a8c23d8a7a805b23145a9802d13ea37dc4fd402d919e2ce4462837714262b346fe878d00590dde5a98b011a0637dc50c43138492005c0088323003a1b241fc82db055222fc0b1852314aa102c6fd8ac3148e26e447380ff08420b743448ac9142a086430f89f7166a1902124c01700220c8c00e83f905b60aa445f81630a4609244dc83f9002e004419182a905b637ec41989f70c9e06dc3e58b688493005c0088323003a0fe416d82a9117e058c2918a550c5e37ec05b8249060b09ac0db899c84d726d44db826b043236544ce88cf07c62ce4690872b06b909ae20582a906a60b7410b8305061a09ac4768d508493092400b8011064600741fc82db055222fc0b185231c0a2952124c2490626108a1b7c3770e4a0dba211c1b702a6277a124c1b707f2005c008832305520b6c6fd89f2836f054c07f862d016e0fe400b801106460aa416d8dfb06a606dc211821904520b945218a110d920f8c1a08249081616b43d385da884707fc1a983f90552005c008832305b637ec03080b701fe054c0db8423059720cc4528a1514220f8c16586d118ea37c426188fd0f1e1ec2211c3f9002e004419182a905b637ec07f8a43036e291c0a989ff06271a64452425f801228f20dbc0ff1a52054c03083f9002e004419182a905b637ec05b89af1346267c1a083e31a5224544d289ab0c5a0aa41a981ff002e231c4dc81b7137a1e9c1df840b17a2025c124821906ba217c5758b01110223f4226844f0f621edc3668bcb062a1e442d8867f03562d7a124c2dd042e0c34123844d10fa21fc5808b0f17960dc20dbc34107c61e3420b876b1a8a287447b890316022d4c4438b391a860dc43e78c57089a2bd41ae80bd05ea0c940158b3082a70fe415488ed01fe109405b40ff80c20b6c154801700220c8c1fc801911ce097c07f842104ce295407c8593034d03fe154801700c202dc69488e704be112407f89af000e267207fc15306a60aa416d83f9002e00441918dfb00c202dc473825f11d6112407f89f313f6277c34c876b0f0103fe00b80ff000e282a0a9c3f9002e004419182a91a520b6c6fd89b9142a03fe41988a4805b054c1a0869901aa069c2d082dd04320b8c36487af09b223f443688e5121223246758b9f1a1a119c0168721109e03fc1b98977017a1f440db824882a70d0434c80d5033a054c0d385a105ba086417186c902ee04843d784d911fa240443688e5119233ac5cf8d0d08ce00b4390872d109e2fe41b980bd01ce2014124847f036e163c44c42c985520fe405b835311d60b2212fc3f9002e004419182a911ce34a416d82dd043237ec030825f06a623ac05b81f503da078c211830b0bb62954379878b097e262418988cd13e10c4e16e821905c61b2418989af133a214c4a9431385ba086417186c91466243c4b7897712d2257c34c85a91b461ebc47b88fd16a623243108d0d06261c843e64a33947227cc51989fa9473214c5548aa114671a645e7485381c216a42b487af120623f459c818110a5262655289f7157625cc07082d28e5f1a6415483e31bf2102c2ed878b0f62346447e872f11923432493c76913dd) (ReplayFast.packedGroup 6 0x32a2538ca4f136626a444b89b894ab101462e4a5190661e22527c121126e28ee3c48a398d4e1a8c53e4a3382421d7c4de896105792886540812112c2063250cc75f157e282654089eb8d4e30324dbc05100aa153a4d6c71f15e526ae02880530711269655f85cf133106d65398a6f036a29f235ec9a90d7a29e2175c2eb159915b6198809e8ad3189411d865a85d71db455a41dd8e3e1c9468c41b58e4a215c575888110ce3064070872303b615a40268c45004e113c0ee8455008f06d41758046841f15b410748cb9196240c06a8b3a91ab1c7c392885d161e235235ec321045218822cac7470ebe1c9411d86570d921ba435e8bcb1012240c2ca8b3910ae0d7c55480d515b9050638f8c8c81f3050407c402d828200b2164c141059126260a08dac830705040c149858282312a4b3c14117d9190e0a08642816f050405b406182820182412c14110490e460a08390926305046bd450f8282143a48ac14118f524260a08d8e920305046e148f982822c7a0f1c14103c5222e0a0888a80270504009401b8282006a477c14116151bb60a086ec91cf050447348c38282230a00ec1410039099e0a0826691d70504670418b8282062a21fc141087d237e0a08bd08fef05043fb485982822162467c14116591fe60a087f8813f050404f47fd82821ff204ac141012923360a08ae2918f34d45a848c595960f8c52248bf9c1e285a441c7a706a6325a2c9c07b05ba164c01f81a6831f14140c7485393b629241f689c490471ba4411484f81ea12242974823847e122c32f481d9b02265c1f189828fbb3224569478f969a2ffa3b7c0e1188900ce11c828f006e00cc297474d8d560a42397c52d008214c2396c1410306116408c8388852318945a687d505211ca63128c1717591bee39087250a5a1bec298471991f20d7237dc0d508ee2e5a34cc22307a60c641d3468f8a1636fa1d3c725074e09da344c72501ba0f843948b488ccf14c40208d348c8f324c5674635942e282c2ea897e8c431c9430ecc1308a9179e38f872507c63462083c823020d163e55389970ba6170466a43238baa16fc2e888a884d70d341c7420f88f630c20a0c63502822a5c107875f0eca0c8c54d8a090d061f9413544eb8d423022274c0851b75139e206844c86ef1df41a68c3a85b70f7c56a41dd83ba0c9422a41b787d62bd20a0c37709ce2a6c0a08a3b041e13a4275875d036e1d843b28a9114120b6c2c743778f06139c54d814114761fa41bb44e7952a1d7c31044db8d421e02212c32f000d0cf62b08d38830b1c54226414182820612107c20f1359061654a820f135a139c27589eb0bce28843c981851522109454786d10f62240c59c864715361dcc26d8a0904ba0cf434086830c3a1ce43a68c3f14e22c642aa856b01aa232c54244db93d62a542f38a210f26109454786d10f62240c59c888711ee0b841a18a511262136c2068bfd15ea357467e83ab064a0c540158221017e2bfa323c9eb152a179c5108793084a2a3c36887b1030a2a4420886670c8e2822212c1851522083c4d684e709d61aac31286770ee61092333c20f0cce26b22f3c5e70849199e12e833d0c9f1a0c5e7442588921092323c76b0f1a2a5447b890316022d4c4438b3917221f3c5eb8d5d15ea0bd419286468bcf179c31a46478056294449884db089e19fc5c880bd0356080457f4635952a18863c086a114e1179e27584e903361d9450445db8daa1eda2d6c0770349163e21687e28a4716d43db45198dae1ec2196c38b065a0e2223fc39703da1192107c5191412148c2aa820f12ce11fc27384e919b5148e6888a9484d709ac3c444818902179a1bbc9850eea0dda28cc76518222a5226cc07701de069a10dc21b11250846108826489871a443c0447f9512158453844238d4e2f3a1bbca8d09ce13a42aa89850ace2cdc54243618d262292191c761036e0cf454843138efa310a135c26b149d0c160ee880685b7139c27587470e7e1a02165c349167d0aa62bd8b36841f139c27485550ac615bc107426b89ce13a42aa826a84df15843c2426b99b62612126c3e31439083e5448a850efa2cda0dbc7610eca06da0f8c31b16bd06de548825d141106163b087810d2229c20a9cbd7162228720a0c3e313d504de2b08782820708d411986ee81f336cc6e08094805b00b40db8d2907f2005c008832305520b6c6fd80f901ff27cc34e899c81f300b40db8153030900b61fc82db055200b4477852311da005c00883231bf6380a016c02d096602dc03083f9002e004419182a905b637ec1a980ff11ce23ac65182e305ba164c36482190c6a03e420587fd03e2069c06a8103142a130c508410382061a2409b89f315862b041a0836106ee217a09bc13713ee27d44fd86f71b261dbc3c68b77118904de636885f10ca2c0457d8d03084503e615483f905b6005c47382dd041200b417184cb0b26018400880191b360c2c46181e30172069c0a080f8820726f44da89af136e267c4dc899d0f1a1d9c30f8d930682231446788c90c2e2ce447e87af0a322e7207fc02d016e0fe400b801106460aa416d8dfb01fe040c09b818b041e08cc29182e502c6237a107c01702060fe416d801106460aa46fd80b7005a03fc09b818b133e268c1fc8137061a102c15489b904d6083c17284d3034e03544ce83e3089a09265c18af4826f))) (q (q (ReplayFast.packedGroup 6 0x13ac2ca86890e461c7c3ae83c9036a282c07082cf142e2bfc16985a918e20fb45b582190302270403b88fd065e341a167c5950fce009a0dac121013b0974216839507161cf41a8874d1681009e2758027153e15bc5b4404d8d4229da023ca0f14820f244ed83e107c60f7c1e5898f157a274c5138437069a351c69483c1048630b44478167013e08e45018012804f0b3c2b981b510aa1c8c2b9872510ae219c58d8c3115d6220445e8c190d1209b40ed804d0ede1e2422a80270c12113c251809d008d06d634482cf0ae613ac1368a3d0f122a9435081b4859f1d943b084eb0b2a1a243af875d0792276c27e8aa3148a284c46282cf07c20f7c1e5899313ae28ac05b8437069a090c6a38c2d0782218c04f816704720cc462d801293b71d1c39b87490f361e9c5468b8289fb1d9427585950d1213f445f825d0a8a29844ed843716ce2e0e52488db14352d9e1678a89879628ba530c015001a005c4a582cf10e9276e275854501c21d9445f881d07921a24391871f13b6292416985a918e2236c1f682190302286c4e288fd013e1ebc19880751a11276e2b982cf0796276c517809f1a920cc411c806718660a3a2a2ca3d07c62a9a27ec3c90ae61d9427585950d1204845448545073e27fc4918a0b07c20f7c1e580e112fe27044fe8d2911be30cc50280750662369c43c835502ca0f141568a6118ba36d40d18a1109fa1a6c23d829504322e22544c3c90ae61d94344854513fe0f841ef83cb12fe27044fe8d291a8e21e403b82390dfa298462e865894c3170c2eb8bc29307286c1ea89828a8b048434485950f5a04742b988550ae60f2c5a0868904ba16543ae86250eaa057c3c48d6516921514544411d8ec6047451f4a0386621bac53044eb89d61d8456484eb0ec22d9c55c4915872a2454029882e931b1d843b18aae89d713ac090898d0eca2e0c507893714052e0e4c684eb0ae6280c5bbc7651a5628125b5c3c907ae0fb44fe89c10f4e109c6948d4710f1280e34481210eba09741ca8b8114062d02571c74f04ba19f46d48a20939b1f9c50b498d89d6165434481210eba1d8c67b89cd04ba10b41ca838b0e7a1d2c3a88583131a2b8a275c4eb148215cc42a44eb8ec213ac55c8ac90ec22d9e53d84f7181913ae3b284eb0fbf261450744eb824224dc2758759168113ae090859516ce24dc27587df16d32aec6148a768fbf0f8c0ed8b410d120974282875d0d5618940af85830cf21d2c3d187a50fbe2cc456a839301aa150c45b4b678ec61a240908cf7139a09742c68b51955a289661f8ab08b1b1d7424d815e89d713ac52384eb0eba1a243b08a450eca27fc3b18a3f0a0a1654524879b0eae160c5218a410ae630fa2c1c6ab0c4a2f7459a8752823b1d8c3b0875d19ee2abc559825d023913ae3b08a250b1a13ac5648a7b09ee3022275c583157613ac53b4b3b94421d4a596c5d115f9160e3b28583130b285444b8a048b07076c2b98583168118d659f8ac30d3629f22c1c68904ba1654090875d0d5618943ac8bdd0cf22cd43808b3119c6035406e8ad51556160a2c6ca250a0a1d943b085950ebe1d741e483e107be0f2c31a8985165a2af42c689d3144e1e6c3ab85d5086e0d343e48b170cea1bac0b38afc930b2b2c4c989d714561e6c3ab85d5130a10dc5448c5d0cea1782596c595144a1d9428286890ebe1d7459d8b508c6b14142898a1713fa25fc31a89c10f361d5c3e486eb0dc62cb45e14b518ae62d065a08b3f0f112d2621b834d07252d065618d6b14f92cfe350869514f12cee1e583e10792144c35586250eb22a345ee879b0ea62cd449189fd0c6a244c6fa4b3584ba28840af4aab8a260c8c2c74a258ec62aac558889714e9263661f8aac823b1e6c1f083cb131a289421b834d023a2c5a598c7250eba0d7c4338aeb1832220461b8128965b17dc6df4b21845a0c743104b1787fa0f0208ec11d0725280e3ac874c8b2b1d7c0908a030ebe30ac54042bb8ebe1d8c55a85050eba06e43128759189e1a2412e815f0d562f7451087530f722b4c33c86c10a86045c2ca8471169a085c32d830315aa1eac15d4a2186a23612344c75f0d1228844de87e9162d2c7e07a85d31bb52c5e51089b9144226a44d985731851293e2e285790c86004c00d8471166d288652786890fd22882498c5c50b9215e456a89310a652c2e2bc8ad5121528863af8a20950b1d7c3b18ab50372189462781210eba1d6428285790ea60d341a8834f146221141eb848d0e5e14cc2d0896115091bee2e387570a0a15e437d4b058026006c00e88688ccf171c28285790ea6199c4854aff9aaa262a57ec01b002600744474afb8b560f546484af395e62b2a120c01304812bce55c8d5513252b8e3b18ab095ab1234243849d003600742374a918c521d4a538c4870dd2197a427c5d3109d1a2634489b90d1213ac4d44a338eb22352344ca3b0aea28dc51d85750ade15543b287630ec229c45198ad514e629d453d8a7d140a17d4282824f022e1d742a485e70d1229e44c386250eb21724485872f1522121c238875319c61e8c00e4ad58aea1f9453f4369869a0da2566c7e5159d2a6e06180f6952f26a435089b8831b063453b4a898f4e2a2254ac01d09bd2a463ac8a05130e0d3c1a884df091a03d429a4a8f831a29fa546c3e3079622fc5178bc715130d343a94a8581aa) (ReplayFast.packedGroup 6 0x196a29bc1f703ce025227ec75504762ec227cc01b10f513ae0a58151022201ac04a44c188260c5422644a583d602521d3c5a116250bce1568a5e859b170456a400b8bde002c470429f8e3e361a139c71f0e4a0eac1d4815702b205543fd829e83bf09741cc84a3012a1d3c0d6c7070929017e1f18321004e1c7c392835d074e18844328aeb00be203444088fd04e617a43d886cd05e606b436a82cd16be21045ec81de813b1e9c1fc809c894736ac21f87f6890b24ac56a444b8e421c94225439f873e155c2b28a74873f2a742ad8a7286f303bc032815083bb009c4a98975020e25cc0ee896e85d70f840ec862085a701a41cc825d07120e3c5718d4d0316051a148c6ab0fa9083e0348d89029a062c0e8c03f051504ae38f84ed01622f7c66b86c9098e197208ec7550b8e199c485879d0f3e2b52083cbbb12b9027664e809e80670bac3b38769155d009e01380330fd200cc344875f0242258404e40d7872a09745c086ab0e9a2d340368d830e7a240204ecc4f072a1d740dc825d0ec62ad45c0894f0e5a2b443c78c4080671c8c3928033013a1d8406b8ac1020e2a8c42b88671636083c53d4107813a009c0dc898d0bea1d7408340d7813a1d843b28a13004e06e44c685f500661a2439187250eba035c5658107154615bc42b878910ce2bac3418b1b11fa30c45e584770d92197c11e823510c611a46db41078af211a459b40d7813a009c3f281b8813b00cc391872501ae041c3b28a0b10ae219c58d809d1422083c502409d8e46035c0838765141615bc392803310ae219c58d8c3108ee2bac47e8689013a285c5e586c90e12270436b8a14813b035c04e410781ae313c090839f004e1a243ae876519ee17d42bc8b2912f2041c32c86ab0c4a1d64148801901c1041e3b28cf70bea1d742bc8b37140a2ca412b866f0ce603846b58a1081c314143ac8bdd10f20334061875319c634dc3d18bc281af00cc08e810701ae038451e856f10a9038606f81291682037c344825d0e461c7c392875d0d5618941698aa51526298c53e80e110ae32cc0a1878910be219c57585b10b4a0b8460c8b1b11fa30c45e5847709461b2429b812b0caa197c0e880fd0e7a2d345a48393017628b4205883a85a7037c61486890e461c94539885710ce2bac58d88fd18622f2c23b86c90dae1c244e4412981be29fc6148ace81bf15bc67840d782521d6406b8a43146e15d416940d782521d64289811d00660de43798635094a13ac27c87210e3e1c9461f89ad0da215d448188fd1a3624b459c88c906be0d7431f80df01ae0884260848489d718d427544a58c6a12921bcc75d0d12097409487390cf21a0c1bc84f9981229f21bcc033023a041c09487370d12097439c875906f2009c3ae86790d0617d43f1840b094a1c9427c8c3f135a240c4438b39089e049c1af44f982521a2412e87390eb21d7433c868309d7302453c44a5981229fa1bcc76302420de224ac49b0d0104a63b18107023a00cc01386890eba04a451f85f50af22cdc51b8575092a1c043358671148e0aec418449584ba1d745a78a4305a730fc52341298d12097401381210eba13ac2fa85790a0a093c59b8129092a1c043358671057618d416942bb8a0a15e42fa824f022e2cdc5ee8583057611c224ac0270af21414344825d0eba2d3c27c868305a7302453c82d314f904a601385f50eba15e459b84950a0a093c07e872514fe15d427e835f10ce306440d8129039a07544cb85c91c0214b42768477159a1a8425244fd8a0a15e406a80dd16ba265a27cc5790a0a26dc33c8cf90c5632542dc8a4e89d71d8c2c68379955a250451242d38e421c9434a89ad0da2232a15dc7a50c862c2a083c11d0d1209741b380330ebe1c8c392875d14d62a645258ad30ec60aec55480e10ade215c692878910ce2bac2d885a50d06306458d88fd18622f2c23b86c90c722b1c31286550cbe1c24540873d169a27742518b310176356c09581d1020e224a15dc75f0ec62ad44a7868904ba009c090875d0af214145408961101e1aac3128a850eb20aec33c86c1126617c44988b0a823b009c3f2811c851f1c043158680823b1d7c013812112c218042538ca4806700cc0dc80270ec21f944624033806604743b288be823b00cc04ecc4f0fca009a019c0270d121d7c090875d06ce02743ee89db023a019c21b834d185a00ca033c06711b60f8c50d406795122922019c81d10a600cc2a285f50fc61c0438388cd00ce236c1f180070ada286a033c853103a0f2452483cb145e0d346a4809f078201dc033833102ce02e427c8cd4806715e428289b70bea15e459b850504ba24cc08b811900661f8c21e843f06f2233419882d51c0211c40588bcc80671724383866b012a23341988e01006602c42388233051d04763b18a3f07c6047204ec0270d121d7c3f2809c859f260c0dac3e10796260204ec7ad079218044a78a4b07c20f7c1e58999134a27745188bc71a52027c0f9833100ea068c0b38165108a08e447486fd09f22022013c6890eba165427587610eca009c04e8aa314262ae4070856f036a32cc2d487e7159506d63f38acb15e60f5c48a8a2a813b009c3b284eb0b2a1a243ae809d141e2a7c2b781b4813b009c3b284eb0b2a15cc167809d1416038465985a9139902762b980270b2a1a24090875d01390b3e2b980270eca)) (q (ReplayFast.packedGroup 6 0x15ac53e8321190e14f213bca39154e2a0c529893514e6017c5524275917e044c13b418d8ec62acc3b1818d153a1d8c2908a74831b1d8c0c68aad0bce2ac20c6c76314ae2a1c49c8cf70c02015c3ae8625093629d455886a700be086411189d1031a1e8c3d28274831b1d64312818d04ea17cc28382bd0ea60d3c1a88af684eb2b5458286e911b106363ac8625051e1b84029826111b212344638868828302743f28056813b063404e8a4114861a746068a36813b06343b28725013a09d40a08a11141e22fc50b82291a1e0a7a0a0c275013a16540c6813f04da015c3b2875f0eba044c0a0827793b60f8c31c4275813a16540c6813f0eca09d45088a0f0d3a334213ac26d04ea05060a08b3d156e08a4225847b14ed09d608980570f361eb43af83c907be0f2c13a814113a6289c21b834d016e30b42ab8621111d09d61f0898a8283159c528409d8b2a063409f80570eca0bac04e81411422283c34e8de0828309b402b871f0e4a1d740898141167a2a2c52d893d157a2adc54f82291ae60d742258a7710be2194575847708fa11e4170880d11fa1ecc3c485a1094214bc485827704ea03cc07880eb0e7a0c7c123847113162d241c981ff04e7249420582728283044c38f875d0ce214142a2854d1316178c0ec81410ae22d6454741418e4a29e453f82291a1e0502338c8330bdf30345394545906603c460688330e3e1c9453c8a7f04520d742258aeb08ee23f46a5852e813b0f241f183e10a8a22fc40e806710a6252c07884370486163c04e42eb8b2a063409f87650ce617bc5088a0b141e08a45e4898b05d60c8450a45ef80ae1e6c13687210eba044c2f78b3d156e2a7c11485051ae61d5c225854d172a11dc2fb85d10a662bf4079862b167517be4198671131607642f78c0d14f917be13685ef0d7919c641981770ce119ce2ca818d027e0f843398a9f1792263a339c13f07c220cc338cc0d14e62f244c34595831a1d8c2ca8aac8cdf175c00945958d3a07422adc7650ab506362ca866f107e0632337c567147518e6033881d10a6252c21b8d490c43027c077806503d605222cac1dd0b2a183e54f860993d629ca2f7c6a31819165609f87650eba015c2358a0f0ab727ac502446b8a0a0af43ac8625022635cc2a68a210fae1d4a15ec7590c4107763b18ab10d46074656d8788827f09b402b813f015e1f940ee413f827e009c2908962827f009c3b1896b00ae257413683a3015e18943b2875f0eba25a43f285050eb2258c5468973004e1d8c4b585050eb2015c05787e512ea235443f876512b21d742fa854d022e1a9c59b86010c4a243c4af896500be14f410c82230816255409f872f091a16e452786e111b104fe43d8a210ab502be01389371955015e3b1875f004e1d746278977129e2ad40898057039a047452580af137a0e6412e866717020e3c135818b15a20d3c518878f108a0f2c563806916420a2c11c89dc815f1d7c15e80ae823b0e5c29b8263106d02be02b875f004e25dc50c8c8b023a2b1c34e8229089611dc0578aa908f62a02057c75f0ec62ad462781130eba14142a6860f015e14ba08ec75f004e25dc02b8a1915021a9c2f7875f0ec62ad462781130eba14143ac854d0c1e14c4397813f0c1102be09f80f30c1101be44b8a8080af1d7c01389770ec62ad46278113129e1d7408e839700ae26f412e858d0cce2e041c788eb069e01ac23581d11089015e3af82bd189e1d7c0138977023a0e5c3b18ab50226253c0a78057137a199c03588ea80af313c3af802712ee1d8c55a811d02260e5c6c4814b0b2a09b40a7806f015e2b443af802712ee313c1cb8763156a044c6c4814b0c122aa40a780570eba2f045188449129e18e44ee87eb000e2b4a31cc6a30d3118263af8763156a313c089875d1ae603ac51088f3071d165606a875f004e25dc3b18ab5189e044c3ae8397178228c43918725157e23e45108a81071e15c447980eb01d22aa457d8998823b1d7c08e8ad0857b155415e44a787320974169866e823b1d7c08e8555094d04763af8a4b004e25dc3b18ab5189e044c3ae811d0b2a26f41cc825d1b122e041c7834f108916563af8ac70b2a1a543b18ab50bce08a4688863915a516563af802712ee1d8c55a8c4f02261d7455f86710ebe0c842f382291a221824569411d8b2a102c3af802712ee1d8c55a8c4f02261d7431286730c0204744de839904ba3624337c66f02bd04763af8a4b0ec62ad438f87250d4604743ee8ad30a7a21fc42e8b0f06be1ecc3c4851b1552141451946738ebe009c4bb8763156a313c089875d143219c64de839904ba362447c866f94420e3a2cac75f004e25dc3b18ab5189e044c33389bd0d4631942ca4667873209741c445958ebe1d8c55a8a4b06421a8c2ca8ac70bce08a45698d110c122afc31cc6fb18422aa2304c75f0ec62ad4013897705d6159c4cc8bc9155116563518c4f0ebe009c4bb8763156a292c54c8a6b129a1d743128595157e04745698a8100be086411189dd0bde189408985051ae61d642a685f10c1219bc1c98a210c4312345d046098eb229c432b86e1101104763af8abf0ec62ad44a78c4f0eba047454085ef984e2aa22cac75f1411163612e83908adb09741c882928acb1a042a387e28ab709841c545578f4e351a28fc48d047e236228ec7230a3a147c23b80d5198a) (ReplayFast.packedGroup 6 0x32022a2c05100a6023c04889ab04d6110a27cc7830ae228da252c8bb1479128651c8780893f1e0435389e68593058c16444918efa044c0a6814b015a2162247c70f13dd122e3d087570ea511f63a88a21188d11ee3aa865a88f335fc3fc446b879e0f2c4be444b892e007a220c00d00d20e9c194823904b20a2a1e6c44f089a02841878816874f01a4077838d028e078404a439388e6227a1c6c06b03d6051a18fc1e109490bde656844c85d734e44fb40bf8b6602fa164c1e103390aee2e1866e853f00540b28cf501290a462e181a084ef0f7c18b844c81f30e6412e877b07ca0f3c4df89e119420d341358dab01f2042c16a887284e703bc439422f817a039a110c3fb18b9077e4f589e681c303c407041dd8bfe154a0e8c77b1b1906364ce83e3137505e65e289e1079a26fa09fc5d700f2069a095c2f702e61f3207dc0e901de2222070c0e901de21aa06bc5071b7d02fe071878d02861cc40c3409d8916011202fc1a7008a175c247405799da33fa023c79d11ad009e005892713f5002e01387610eca002c4c681b912e2284c0898047157217d42be84690a95011e3b0800b15921d84005898d004e25c43b28a13008e2a8c27b8cd0808f11a46b9400b8eca015c023809d142a1fa43b2809d140a1a8414f809d0eca017c50889ff00ae33dc0138959140a1a84023857d140224843b0875f0e421c7c39287e5142e22fc36889ad187e240c47e8b3911920d7c1ae822f0c7e03541108477093e14bc5ef8d1b0b8a17242dc831512fe2f0c06c86b30015017e3b2809d00ae009c4ac805f133e28143508047053e1894355870b19ee1d742be8dd90bea1d9428287591652038408882351106196c2208487051e04aa04ec04700ae1d7406b825d013a17d405f8113073215f46b640bf80ae011c3f4802712e6009c4ae875d008e027402b85f512c6243c4af89650e421c7c39286a1017e25bc07d8975020e1b444d68c3f11ee240c47e85550ad60b8459c88c912d20d7c1ae822f0c7e0354110847708f2127c29788b717be346c2e483250de625443f1819b04e502fe013875d01ae011c04e805712c61a8405f8c2712d102fe12e8b4f0e021aac31287590575027602380570ec62ac43f48057008e1d8c51f809d14ae24e4013896b01ae0974390871f0e4a1d740c6840b086e35bc24d8a7502be1a8455680fb156626b461f88f7120623f42b582e1110e2ce446483ab0752113c6428b47045e02fc101817901cd03ee02b87e5008d035e023805f00ae1d8c01389531362044c2fa857d049e26a428289af1a4626e2023c7650fbe074407d80570ebe009c38f875d03be0974023842d072a0e244d5838b0226035c3a7874b12da25d44b789630c6a04fc4b986d109e2346c3798564808f077c12e81d10eba07740898399008e199a0eec027126e02ba0e8c76300be26c412e875d15b6126c0af8b50831b009c3b1896b03ba2ac207dc0fb0eca283c3b2898481f7015c3f380fb0eba0744089818d03be0e6412e804797020e3c39e8751069e08a413a86350732011c13b8cd11549011e12e80570eca1d7c3ae8047153e29dc4478ab7001a11ec21f844b05aa08b44e94277967e33442f74275822615ec6b9887108e108a639e874f04ba0a4459a41df80be26cc4dc805f112e26a20c6c0fb03a2044c02f8667137226cc0c689b50d2a30344d4418d80be015c089866713721d740c689af0ace30a44d441d181f6017c02b87630eba26c455881dd087a077c556869503a1077e12e83990c4a1aac0af84fd067201545a6810b094d07763b1805f136209741cc80570e421d7433389ab071622c4085810f0e9e1cf443481df092a0a4416a86f3155a367c4e886950da608b45df40fb804e03ec4b48d01015f02bc4b940fb804e015c02f89530ec625ac3cd875d0a0a1d5c2c1893712c635ac4b740af9852258a02fc05f00ae1fa43b280fb015e017c02b875d085a0e5c4d581dd02260e3408e8275147208a43074275822615ec6b98d89144108a641f8788831b15ec235413f885a11241e483d707de0fb44ad895112aa1e9c1a689050e1a0b2433a8557004230b409f816310f6027c0f188ef000e2c7c4b441418082196a09fc013003a13e207dc55b141d017e02f8555147502763b183e30fca2aca02fc0570eca1d8c09f809d00be28fc4ff85f50226093c2828a370a4228f202fc09d027e015c3b2875f0eba05040c6827500be03ec50b8a110bce285207dc057031a17d4300826d0226093c3a8850504ee08a41058aa114f215ac688405f8eba1d7c3b28057027e050404e818d04ea03ec50b8a050d4e017c14fcc271415017e136876500be35e4312875d00ae37642fa85050eb22ca415e88d5022221e443f8895051e04ac50a840b0a790a3e3d187a5003904ae44187530fc63504380816d003a190c2cf405f8eca281c50089210c022814353805f142903ee312875d00ae06346ec85f50c02044c235824f0a961d4439d874900aa28e413b82190256233c44e840b01f60a3c29e8c2714f90a3e38f872510fe2174587835f0f12146c2b587b314fd03ee51c871f154e2a9419085e9074e03ea095c707087a1f8a07dc28f0e3e186c276812b17be052436480fb00821972147c71f03de186c276812b17be052436480ef0922197213bc7250eba0d7413b886515d620344408a390f12))))) (q (q (q (ReplayFast.packedGroup 6 0x22dc3e5873b030a0b4401087a10892145c0f785cf07fa2f3c34a86a10dea13f44e446f585b6279a26cc3fd1336183c01684d91085017e0f7806901de08e402f451781f2262a27ec60f005a317426c884887cb06ac62b872b06e504161a4879900b61be40ae8c1b109a200c1d580c1020905761a487990fbe0b2a07cc0f910fe21743c1856b0406279c071815c8407008444e415d87c22bd207cc02105a203e407183e1089a113c0e7815d121a2ce457a889c82bb0c5419283e101c6008439d860105a213845e787130fa61f3c395879706be1cb442f8559160212645fc88b881f3231c1f2818519ca2f3c1fd899c80430b4407c802109fa21f443f888105c22d4c42e88cd0ed2036c45f87830f021e641a18b47176e321428b86950fa21f3c1d483ab0e661bd410181b30b16057441c846c919b1e0c465c56b13cd232635588ca907f1a0c34586951456232c51444fd85a2232416d883f030a1e0434186a10c6a272427e862509ed029664280a5075506be27089c3123206ba464c021107e061446381790f021a0c345869511a9231e41f82d1030a113418e8bcf07f71a0c3458635119a26fa0d7c799035e1f42010c8b7107e0e6407c82d1030a1cec3e5851308921e844c58783179e07bc1fe80590aaa1a0c345802111922fdc1ef88db0a8a370406a8451012900861fd86950d4200844e443fb87fa0fec4bd48bd8f0622f45e74769879622fa0c9c19319f903e645b88c5073203e42248bcf0c6a1da427b48c58f061e0445ec56b0d4626a20d7c44f089a02840d741f1861e07c2039c4b100e51da63bd87688adb1dec2b648958d36337242bc6d11be11db62b0876c8b071d642c142d38ef60b4a253c77b094d128e3bb84a28bfb1d642fe41f187ce07c2039c08b00e5017e202805e8ed31aac3b4456d872a15b2386c3ed0e1902fe1f780be8edb1db4611429f87f20a7a107c00d041d160e3bd858284eb141413a42d3801a0b4a253c6ab094d203e3aa8df481371a1404d47398016271a396c00b0f0516b61fc85ac874f00341d344a38732128a2c6c77b0b191c863a28ae28e1f002c69f411586a20452376c4050e4119fe1fe872c8cbf0fec39c4059869a01620b0c3f902c1191e3d08b1684531d1411445698d5615a22fec6291129165600588ba8867002c33f43698016304208bc77d022d0d1e300870e85ef171c2ca42118eee2d22068c77706d102de3198646813f0bfc10840218f421eb401085cf016e3174068809f193a03a440740d1802a231a010c7a100420d341a389910b9616ec3aa86e711520ab431383c50c721b1c06885fd0ef61d4a07cc78105ee0f8446289570d1603e44fa42f78f021a0c1a682d1030a1cec28988bd116e0e6434588c901c6236c32f844d05ee21fc2aa885717ee217421a84331b560d9404a88cf043201ac46b8d828cbf1a841cc86830f420c346cb89c907f61bb431a8c5d0dce08ec2e585bb0cbe1ce4009801b08dd236e1cc834d0a26112415f831d05b60bdc43f855510ae2fdc42e8435086636ac1b28095119e0864035833911af0e0c0a748d593e623364fa88cb8c4a13f2464c399069a1cec2898c1f0f06155442b8bf7086a10cc6d58095119e01ac0a7811313dd231e00688488baf1d542eb4347932231744bd40db81b60d1c1af48c58d46267245fcd630f0122f63518ce6916f33cc3c1411980a2046404a4185830a227e567878111071a8453f4185830a1e0c2b58a7c830b1e3443883e3113e1e0444181850499227e68f82d1882e2104168889d997e1e02168c41108161e043c1868b0d42215c50f418585a20612441c8f712062d4c44388798f9e1c4c22648718f02218e35089e68fb70f9c18e8bfb0fb5215e2ac8513069a2fdc679839906ee0e2c12e8aae90ab30445674841907e128625089b885a30b4443e483f982220de673878090631df4605481b8dd21b845cc480f81de2122406c01b00262a52404c065017106be0d788168fbf0ea42f7c20504a10cee153833a82c317bc3d4801a822b04540b080d288a301ac0a8427381d209ca0ebc3e503ae0c6c22847dd8afa336a3edc3e71b391f5e2d287b28fab00a425d87a915ad1dbe3bd8c588e771f2c22487f0822f143408b854c8baf175c39d468f8b861a3a3b4c62504521f6a39dc6e50f9107c66ad81f08e731b8c15682de8e5b170c6f447258c4e195a390c5d70dd61f22387c5731a0225a2386cb250db223c2385c6830cb51bee3538a808d7f2ea459244f38eae141c27946bd8c522f4a34ccde713cd125e50a8a0d092e2812344cd3d121519d61a081428b5b059c2e185ac89c70c7462a8b5b08a1138627184e10fa50a461fe82908ce70ca435f46698cd21f42030c06107f21d443a485070a1211cc1df884f055a004a31cc3bf0c720f12338c62d06a6122a337c1d907d2113a2b2c1d90b5e1592321c57117b518fe078898a8c7307040b7462186aa2c1a307c7a107fa03a41aa81651a8e0f1415682a7088a06740d0807b0b86006a2f7c35502ca366400d45e98492113a17ac2f506e116b607785ac8bcf1d146de45958b7e2cb22b2c3e90ac90c160718af483a7074c1824565962a34521b7c04900960dba13bc3df16f209da222c1bd08890a460b3829080bf01dc02f44cd899a010c299454b8eae152a2adc25d0ef61aac5a68bae8aaf013c0a6454b81e2) (q (ReplayFast.packedGroup 6 0x8443bd877d0ac6102c210837b0aad1c5600b800d002a28d45ed4557929e005c00a800d10ea13dc2ab885b0fe21c5438d8947146a34e22abc94f002e005400688751276155c447855d0f61155e49d8017001a005438a855713051ec6396891e8aaf013c028857f029e155c0e680d5123e0f842278cad0e3b15844974715802e003400a886b0042251a2b1c08f0112024465789230efa24ec38a805100a608444a7856317b51c564d5877b09ee1d7448883991abe245a35bc56b180113de27b8ac8814f1e4c05346058f320a822f7c53704cd13de27b89f48a3310841a683be89ef002c27b41398a6e04e45c344f5880231720dfc1a108ca06fc0c144e786a610844d98bf0883b0d0c1eb835c87a315c4405432782c6191a177c00b083a1e0216cc193034109c616c803b04890816005877e83e315c469941b18a0a15ec298417f8eae2d0a0bdc6d70e3904963cc8b60814f0f6c28c40258f260f4420683490eca1e043c184ad12061ecc3d884c5000221b4580881f10fa0eac1d4844f0b121adc302817b0b6d00063c983d10eca1e0425689030f621ecc2628783081a0d241b98371024a21f444282e107560ea40d880c10b120bbc10286b710762bb40128b5f0cde05ec0bf8847113600041288c110d4e09c427a80a6824b10341a4876506e20dcc3c983d10f621ecc26284e7089e0ba438a8271014204940d58605064e205c5ec81f0895b10341a48765110e204425684e7089e0dc41d48cfd05d2028413888290bdd270e1d58b330f61159603b856493670e5412a832c92cb0fe44b281a289ef13dc3c049b1982e123427d80128d2b1ecc34a87b0935b1a9c39c49a58c4a30d24cccd5b0b621f5c44949978a1a04342a742998b5e25ea0aac7990756204c0aa81570531264e6c48d8a9323059c0d2807b00ee244a150c2f10056106402d82cb10261f3c05e82010541263e005876313dd26361048494930b158c3c44983923e28d439649818e7227ea24ec49d003a004c00d846f08e614b2052c743014925fe20c85168dbb1e6436e46bf87da1afa2f4c7a90bd125ee36b83f10f6d25de3d4875292e300b44aa48398ebe0e2e1c58780883b217c47b883906b90e2e4b986a112c50c963bb838a836710741d581b30fa10c561928315102d25b615688e705c525961fc81e3054e37ba4afc00b12ad25763418738883715d43c142f188360ea417887ce888f002c22349599346278c4a6c00b19dd252e00584da92332e2c3c0473980161e02367c5c70a59155e0288556835b096c0d64317862e1b3a124c7a50b3d063e2bd818e824f07e429b87f08247048c09281270e71048e48c844f02460922187c413061e347249ec5730e5924e63c089378d4229ca15cc2b9123524d62e08dd289df0fe403b804509de0ab416e42cd8a660b3429847258dc21c921dec351077919be2068c8f162219ba498cba3163a2c62493c201046124962bc8d2e9233113c5818432922b28a4487c00b16f524161a688d491f3069405581a091e7002c6b448e197362b1246dc341068627f246bccbd158523565bb8782871710dc1c548cf962a1ec2052c49d014923363498784814b006c05248cb932e173455e486390c627da347c5f70d1d231e3cd87a7145d22e645c88bd8ade1cb245cc9f70ade218e43187888db716645b245b18b621b6a361c6c300511b6e36d87b68bb716c42ed47d78f221f5a1a5c34b0536204a129c253042d22de44a8a7e88f31ea46cc407b834a068403d807508f122ce6da807b02c121e64d488438ad61cb237acbdb0ad61bd241fc52113cd0d962ac856b14e90d161a280e504560d921a2c7fb068a08745f748398c762872401c69b04dd1f7e3af87d38c6a1e023cbc8cb17b51da600a800d10f51cee34d8c268e6715ac50247139ad2258a37cc55f1695122e3be848a8d9f0c744dc46718ce21b3a37aca73004229f210ac7490f3a1e7c10a46cf89161b161aa84708d2b168c334c6db0d9e2262307c7a91255136611684d88bd31eac56a45038932140c45941d583aa03745f545e183aa03741f085e889fb13f4298456581ea069a28bcb5316021e64334805a89fb14b439780ed08dd138620b856489b31b6463942218f4208821fdc48d01e614ba1f2c04308dd0dbe2838ad50a5e03cc23985fd00390b463a487a90f56085656a852c840703cc00f41af81da03d443d41938ba617040b041858d221a1c53c41059566044c4ba40218ebe347c01040f98d8a08542f040a58026007463e405f8ebe0612010c75f05a2339402f802110fa2c041708b530f06307c3c082030ad61a2c4f38a1f07960412010c05f01f2008439d860105a206144c585cf09b2064c0d781ef117a080c5e783fb068213843cc83cb07ca13041b7890d10be12b405244e1907e270a1f2c799079621e21b7cb5309c22c041b7844d089e0c941f28816835f06141688ce500be13644a98955179e1a2c34a8971119225ba0c9c3c9080a113422789cb138624644e08325062a0d243cc8817032606ba26cc2bf063a05e4226405f99ca03e401082d1030a1cec3e5851308921e8410188b709fa21f443f8b0110ba262c3c18781174e07bc2e783fd0aaa15ac4f3843301fa145c1ef84d91392183c0168c5d00be212228bc3410d060ff42248d5d06be086406a81a1029605240b2839d00d218d452e84de89fb) (ReplayFast.packedGroup 6 0x226a1e3c3ef078d253e0878992928f0f5c574494387ca36c249fc44304ba160c28487008a531a845e7415586960552293c06b029d10a61cd87510e86149c294842902a201ac458c78f0eed10a63a187510a6e07dc214877681530e6c12a88b1072210a43c78b630a6e02a40588ccc927714dc0a749338c56110c1a78752925f013c6b9492587fa05fa491c7a102fd013655d804d0f01103e20781cf089d0f0622e83c0923f0e6c48bc4590306244e0878388922311941e08163030524061cc871c91df043c04a48ed80162dca274c4e911a523ae12d8094855f0fbc629425386a60abc12948e7866a333246fc9f706b7002c3e940cb8196291c568875f06b631aa466c5050a8a1d4a464c35306aa007a09cc13917b5230e39689f6917b25cc4fb88ab80161e0c09cc57514f9032e5238a2d084e032c50a87e915761d941ad400d801a04e20dfc00d037d226e0068964824f0034093488f801a25b2446c00d13210c7e006831e911700344bf43e5801a0f92212c00d084901ee006807a89fb003427e4517801a145a1b7c00d06dd01860068060872700341c9458d801a163229bc00d0a6d13ae00684ea823b003408e456d801a15b2253c00d094d060e0068182904b00344124391801a0e42442c00d1201078e00681e290b7003469a4847801a223233ec00d0cf920ee0068c7c90530034455480b801a244a3fec00d11dd11be006846e88eb003423a44b7801a12da3fcc00d15c111ce00684728fef003447344af801a12ba3eec00d11851ec6006893284cf00341334007801a001a3c7c00d11d5062e006818a887f003421f477b801a237a3bbc00d0fed17be00687f888bb00343fe4095801a0252132c2f904c90f1e2d987b68767002c3f48abb06b71e0c192c57114f9032e523834d064a0d6c25d80cb078d0d6e1fb83f30eee1bc425880cb123600a422e882e81970d343d383b301960d6c2f740cb819617be22e80d086b31f9c5674325948e0c944b989f700161fa464d8aba864b00341a68397064a0d64476802905fe17ba0aac3d902a91de623e8113072e36223b9c00b13ed1dbe39c86830cb620ca3b4c25704d1164e2aa872c8777002c0c28780831300341fc84c909a601dc0b1818911de164c1738ae5054e0eec1dc80730129155e2448e0885ef003424e887b089212bc25b8ae10f961fc42ab875705ed1276439872d0aea137a17bc6010afe0bdc24e41dd8efa311c089857d03b91cc61f78af48d9f003443d846f08e615542b789e510d61d5c367472b98de1ed2330c72b0e6230ba27bc661174903e633080f8835b06b427b475d931a13da3a6c9a509ed19c633884f68e53349c27b47219b7213da38ec76f09ed1c6e6e384f68e2b232427b455b8ab613da0e8c1d109ed011e02384f68b1b163427b4709969e13da114c22909ed0bce17984f68e0f1c8427b41b98cc206e2019c6610065199e33384f6823b047427b4703976613da2c1c58309ed15a62b484f685a70b4c27b456d8ada13da253c4a709ed125624a84f68e031e3c27b46af8e5213da356c74d09ed1aae69484f682bf057c27b4681969a13da33ec88b09ed0e861d084f68cf71c2427b4679982a13da33bcbff09ed098e13184f684b7096c27b425784ae13da130c26109ed19b633684f68cd71c1c27b46378e0213da316c70309ed18ae31684f684bb097427b46258cd613da2b1c77309ed15163bc84f688d31aac27b44438ef613da1d1c6610c6d0dee34084f684d319ec27b42118cf213da048c67d09ed023e33b84f6811318ac27b40558c4a13da029c66104d1014633086ac809f198423440178cc21aba00ac189078500363d8800d009e1d943c0855500aa014449785610d2224ec0298942801b005c006801510d615ac49740538ef22d5a027c923012208441d280530eee023c02784431356253c00b8015001a1dec27b877d17b6358438a8a34809f247c491808900a61df449d804f1246014c3be871a8113248c029877b09ee1df43ae8017001a00541ca8397122e28d446640538112247c4918055002e0034028801500a60e8c1cb837a8747247c02a83a3122235cc49d804f809e1cb21d1c055002e0034028801502420dee396855516ae28d2029c089123e248c0298017001a014400a886b06f60e3c3a887b10aaa26dc2ac893a86f7005c1cb88bd0ed102264918017001a005443a8089123e1cb42ab8555002e005400687cb0a8a01540288b570ac628d2044c9230122023c044805300a20dec1c7891f00160e8c5b8878300aa01442aa8b570e3a24ea1d1c923123e002c00688b912221e0c2aa855908fa24ea1bdc017001a0054422892300aa0e8c49f87dd10d622e4488891f0e5a15641bd893a8fbb0e8c49f8017001a00544228055124a24ec49785610f610e8e00b800d002a0e8c43585670f610e8e3008017002a003449183a3122e0e6448f89e50e590e8e13683a3124601546b98c991275013e02780510aaa15740a781fb127d1c6e0058017002a003451a87828e2b0e6448b437b8bea1f72108c9230122023c0448caf06f608422abc6f510d508462ab8051002e0244047808900aa08443b488b916e22d5c2aa87b0842301440298211129e158c135455780a2014c108894f04d6155c2b1c3990ebe330c3c0455780a2014c1088715129d0dee491805100a6023c0448091195e))) (q (q (ReplayFast.packedGroup 6 0x87c16f865d066601f22ddc80b0781160e0058c8288ff10845f8847f06590ce6221825d0b061344234893f045236cc28482fd06521a0419c458b8efa1e3c6078884871b06e46114115821603a41c6811501290d162c588b081b7036c1a2458b869e0d44422429b80160a6a2c2c937179d156e253810b0ab507ce0f98094844f19a4113450b8d22300c2fa43118efa16ec2c8850b0622154c0898584884b1584212415d86921e640ae83ab109a162c41e84988fef17d42a447f187d231323dcc75f193d1e7e368885711fa1ebc38f8b7a8f2f0d1c3c1478b882e048a3a3c61302a1134622184d08df702b404a46b98316373c41244ab898a1ad425541a98f56059c0d44609822217fa302c6fb13011676045894e898f16642ff44bf8aea04844b08ce514f910463ba87a312510bb60818c170bae006a120c7fb0e8d040e1768241020628f441087b885db090417687b902060ea63cb89ec85db1ee43ce879f042a12fc3f881030f421e2c30482ed04da1672176c75f0432131c1a1841107962d1c37a885f15d6294c4d782e116a6220411d83a907561f443e7844d0b161ae44e782ec8437181410d40018c0a0002012c6050049055630281548d2b181434a43158c0a0c523f9c605133119a63028668879b18141e641d38c0a074a3f6c605102d04b6302812c80af181402b44ab8c0a12aa2dbc6050b6d1efe30288988f7b181440340878c0a021a3cdc60511251d1e30288008d5f181453446098f721d7c08186f50f021a4453944c78dea288a120c24102061ee4357824102061cac26386088d5f27b44f3875f19bd131e2ca872a8483131c12046518e3609745c0849a89a309743844241820619443f8879f0f3a1d1c3aa88a7003600740098c5107ca195423484df048232e2263c6af0ca21cac08187470f361ef46b384d1098e29cc2b88aa50d42302460087f312d11ef619184688f371cac2b387ec8d5f26743958103135e159c00589b919ce1dfa328c79f17c21efc3f886510f361ef439f879f0f3a1b9400d8013003a11c4357863311da331a3f8c1030fe227b43cf87550e8e2f844f386570d061ee43af8cdc8fe31ee43cf879d0e8e1d543f8801b003a004c237864f0cb51fce50587e90e7e1d2c45847f18e8e1d54372895d0cad167637a844b935e3394552432393da23b455242418ad634e2081c7b90f3e1e743a3875515aa040c191865d0dca006c00e801305ee09045bf43238eaa0c8c2e887f086471d543ce879f15aa112c08187b900360074191444b8f3e1e743a4803f0026174429a432385ee090443a421596fe006c00e801305ed040e081859d0f3a1e7c56a87470eaa359c3de82150b262f82081c79d0f3e2b543cd873f0e921d1c3aa87f31ace196c5ee86e50f7e1ef4081801b0a6a11c45f086af089603dc0bb83228fe71a0c3f985d10e7232da3f9c7550fe308542aa87ed97b61ee2225c79d0f3e2b543dc87490eaa085429a857f0af603ac2258868840b155410242418f3a1e7c56a82410b3a1a0c606872a8b3b1e743cf8ad50e921d54341859d18ca14ca2cec79d0f3e1d5434187f10fda167400e47f18f3a1e7c3aa86830b3a006a3f6c7470f3a1e7c56a87ed11b200fc26f47ed8f3a1e7c372880c86471d543ce83230b260852120c79f0f3a1d1c3aa8d670cb61b94373801d048116762e88c650429166e2cd859d0ea505d62ce81748fd70cd459182948d1307ec0a546618a0a1a22302ca6f0cc227a21ecc76b0c0905561ec81548a2f1dac28b415d88320572212c76718450bc63cc82f083671e640d9440f8892109209ac39b02690f3e1e7840e88a30e6c22847e983ee239a36ec76b0db904963b5812481af170406b4127811a049a300c6010fd9160630085808b0b18042c241fd8c0207f22eec6010bb9176630085d88fcb18043f8461b8c021fca272c60109c917fe30085fe8aa318042a8404d8c3601320fcc1f9009907960f2804c83d307a402645f18be201322dec5bd009916ee2dd804c8b7316e402641fb83f601322bcc579009915f62be804c8c2b185402646198c3201322f9c5f3009917d62fa804c8c1b183402645c58b8a01322e6c5cd0099172e2e5804c8b93172402641ef83de01320f9c1f30099173e2e7804c8c23184402646138c2601322bfc57f0099171e2e3804c8faf1f9402647b58fd201320fac1f500991cae3f5804c8db3024c04587dc8d9b134c5de466192962a4a2f7c75904761d322edc5711871174e2b882048a3715c439644ad97de0fb44304061805a018427e448981ea1d246bf85d3091214d2241c019002203da10dc3e310ba2c3c06d8d5d0fae176c366821a87b70fcc3fb82dc858b0b143fb400187c6002c39c80010f050ca61988329012904d629b8259026a2e1a16cc16505b10a861a183d70f26002c5d189310e3223dc58082e116a60a820d4c8f90bde0682026c9f100160132012c79317fa270c46781a9062900063c984ad00020094481886d0f66217428d8b188537048c3c1421f855a1b841724207888620ba017c61f0db20f6c3c985b30e56342c6f18c2f0f6a19844698483120600bc14d821f040d1cae5878af107e216cc395445183ee11423eac7d50a3125960fb867c89b30fb4343861f09b105ce1f6800b0f1a327c3e78d5b1a2a28742c384c502e5226e02a8752858f1fdc3fe82c702c6) (ReplayFast.packedGroup 6 0x1ac300828b052a09541c1838500a2051c0818755007220ec06487530c92192c02e80eb0b020c440ee4039808200e447484e50996132402e4119809e35cc08c4085804e155404280871a7229f2043c0270ec2021c66e413995ce0a52042c0850271046607581188273009c3b08555026706143bf411990d2137c2128844810b115c22f801f004e0e64042829500d604ec3bb8dc90f8e0462097c5910aa102163418085004d04662aa80030c0215fc023cd391549007e0138399008e007c1458295026a0e04341814f010b15545c6401f808e0d3c1a683510e8a1cf419f874f004e0e640c1839103ce043c12382811ae2051c042802f0cb61d8400f402f8082216a00fc0d5065e007c01780f3040621cc08c84a8803f035407782730952007c08cc6ff025e2122017c0d50aaa0cbc08c89f713c224744f989bf13da25f4342802f0fce27e208cc555089204644a28a2d170a2a944ca8ac3030a00bc1ac411982322a843458af90f6904663428204810b060c0f380470732043c0a380d51ae21d141c88281065e0d3439e833f0e9e009c04280f301de010432d81330ece0462099cad113f628c456389dd025f0f4c63141198e8a0e44123832f061a009c08c89f713e626fc37b8685096a1b4c4684119869a0cfc0138449023228b45c28aa5132a2b0c3cc83d3045a187c1b1885f10ce185c58d84ff156215f42928a7c823315543c38026810b1d141c88281048e0cd4197834f06a21cf43a7802710b621cc00f86ff068a196c00586f7109213a46c840478e8a011c13f8390808f04d41a8834f00d2007c1a8834f00d2137c013868d10e6002c02388690ef2300c2be40478d1a0d441a78873001609ba013c39904ba1634013828b0cee01a4035867d0f1e0d441a7866710e621243fc84df096e12bc089800b10062c12013c58d0732009c03582870e0e19f2013c12f03ee02342b686830ab608642c6820704ba110c1cc812102662404418838f081610b40858027035a0044119862b0eba1bcc31884b309761aec3608139008e075c2aa815101aa03c403f8ccd09da04641108085020a158453f40858da21c5c47188e516a60214587864117ea1c9c3e78d7c844327cc5628a2913aa332c44840479202110c3ab80470852115c3e441398a2224cc3ad8139073e1caa0d6c25d073204cc4188901085a110c1c7810b025e02340d6803f03ee0e640a8855503af009c573856c835b1fe423a8631092904ce09781f701160e643a88351069e04cc0898667028e10b401f8a21096e0772099c34f06a21d3c09781f7011a09742218399092a04cc216837f0c62051c01f87f88267110c3a7825d092a0d441a783e5025e07dc046855b0b1a0e64333846504e233340998151007e1fe4257863109ca1ed2099c1330c32160427284c9115d04be2b6868308860e6433e878f0e9e1cf43a88351069e199c1f2810f022602540d6812f004e1dfc2aa8151007e137c2b08868823329f45588561023104be089856d0d0607ec097800d0a660e7c09cc0270efd046653e80870ee61dfa043c3990c6a1a4438d855b09a2129c114871d093601ac18481188003002c000882115610006261833b154a22ac4b9857f010e28540008acf0b8e1d5c282890b0efa35cc089872f1442153439c86350be2040c2424087827202dc1ef840d010e0a6c4b9408786762a940008acf0986171c3ab808703622182043c139068602dc20682771372251439c868307be0cec552800b01aa03c41018c85132a07fc42f8aeb160222041b883cf089a075c12382e9010e0c344268a6d04a208d40c24139816e0cec5528001159e130c2e38757145a08844ca859305ee329409c8341082e20942f082770e722ac44b989b90d0618d40d886bd040504e62618001159e28b419d8aa50b26329450a854b1562184409c89728c231d5c2e385050a621e846b98203009e24ca2a5c8170e590bde0008acf0f420cec55284c30b8e1d5c17b8ac311ae141c53e852d0e5e1934464872d0ac21ce4558869111990bde00586330fa508860008acf0f420cec552800b07fa05fc1108cbd0fa508862618001159e0cec55285c70a0e36fc30885f10a96250439640b786b6276419d8aa500022b3c26185c70eae002c08180b714aa08844ca8a2d194a07544b9857f10020fec17b8629046e2dbc32b40018002130e28d8a7c894315e428287750fed00060008339915625ca000c00b09420cec552835b0eb229f42bf833907f62cbc00f86290986285439680010ac21ce45168ab10d220b4446488cc898729f40058399069e095441887f286730d6c53e833b154a112400585c50b7232e44498a150732130c19c86c109a1224e313833b154a1d640008a2d0f521ce4341869117ba23244668861904a2ac2000ca63128a229434880008fe704dc55841e983f207a404a46e98a1211ca06dcb0f01b61fca2abc5b31329101e15f840688772a9419dc84314f902c61fc848d00ee011449a821f00261ba42ab8c5f183a02c419d429f8f4e0fe40748d470ef610e421d81eb053d20be3488a7c840703ac10148258eca20863c188178ac229f2403c7550fbd20062bf85c7165d06be4ad895112e206ba3fdc05508d22f743b484b68e53068401c81a28783015432b4207872a097410342df8e52126a0b4c355078205a404a407d855a0fcc37087590c4e)) (q (ReplayFast.packedGroup 6 0xc1cc89e3001600cc50d826b04ba24bc51e8c25146d00ce02383990efa044c3228003074a0f4c16789c50066110443a404787321df40898645008e0e941e5846b02f200cc2208872808f0e643be81130c8a011c4f08179036a00cc22084a8808f1df41cc811306ee10d46e0809500d603440018127029e1f942be40418ec22dba01cc9ef00822ab424d80390e3501064798a748073003439c403386a20e64418850d04b20452013c2a314f9007e586800d8d1620ba001c027001a007c11a8185004e000c01981130262003400f820d046a0a1c054874302761cd426680390ec22c2466e808480731d845398a9d10062a8200fc00d000600cc089810b006a04d40134003801a009c1cc8003035a007c089877d10622e04027806301920e2432287510aa600fc2be842d096e17fa00fc003073206b40c18293004e00e400f8683171d007e0018399035a060c149800d004e04e4006801f073207ec0a8803f0192042c0138003035a060c149868300721d845778868803f15540018399035a060c1498683171a009a001c0270006155400f82ea8007003412c8003004e044c12a810b00ba00fc09a401f801a09e412c853700060e0c089810f012a09540858387070200e402380410f6a1cac00f40418732003413c825504b2025401385550a6e1194028801f0f861eec41d823d0081014600682790732096429b846504aa009c22487e700a215440b78087081208e40038888810f099c48d86c30335014625d87a5096e0e8c3f182390db60ae42044047873200e4289800d04f2000c089838304aa042c12c810f012a14dc2328403003e16043da401f801a180430c808709be00ec474400384b214dc12a8039001a009c1cc8063029e035401f85550006026c00f80e90ff212dc2578d391971007e3c780970842102c2aa800d0432009c082823b00a234e4023872b132a28b41ea801e808f009c2aa800d0842014469c8219159e345c0238d390aad0146216855500a2009a082c2590a6e003413c8255004e11241228007020a1d844704105804e1cac0c28d390209026e2168555004e0e344f340519a722b4200fc0510ec20d0c3cc83631a72217c433894514c626544ec82e116a62c6c0aa881305e21f445be829d0901000e0318399003e000c04d401f801a096429b839904f2119401f80d504fa095401c851304321d3c39e8351069a00bc31e887309520ffc00f88911b4a20b204dc0630072046404d808713cd0466006803f04aa021c26f80e9130d026e1cc800d00c6096429b827908ca0f240a7855501aa00e410c85950e56021c53f8a810b66011a028cd391459011e3c6829680730e6402886230a6e075c01c809b10d6042c0a78555008e009a04dc0510072188c29b800d007e00ec031805d021e044c0c1809511d2160430c403983ae188c29b800d004e0e64497811907ca050411e803f007608e40318133021e060c04a829311d20e0c1c384ed0072139425884b3099215441d187e30e6e35d201cc03913de2ad455689d101362ac201cc76d13ce272453c8a8109b21a1c01c41d7801a0e64104891716c506b6215891282830464013892f026b137c3b68868820b009c3b083250efd03261cc80c880a3003413e8027020a04d40a081ad047a01420d6c00d004e04e44354141804e0e641a8810b1702000c54e8425155104d60828135004e013c6b98119028215846194141801a009c4348139846a014209ac105001a0e6401f8133004e1a0c3b08c02826707ec2bf8150820b003453981190266137c11e81048267003411a81048233042c0758062820b014401340c9970e24ea031c399170e14dc0a34033801a0e6413d806b0f1e0e2200fc40301f500360138761001a00cc12c805d0732018c00f810f0262060c14a868304de00cc12c801f001a0174085825509be03cc006803304b2017400f81310732043c0c182950d06009c0318b0914e5007e03180270ec20034019825900ba14dc12a801f0732053c6c4806b050a1e3c3bb80c909be03ac5398dcd0ab22e6c53c40c980c61db4013406380c6003401982590a6e007c1cc8085029e044c53a4085873201ac2c58a7480c70034019825900ba14dc12a801f0732018c0a78d8900d60a143c7858b0eee21a44f787410e6a03ac5a288f31559018e01386910ec20034019825900ba0954085811310d203cc66e8a9c80bb14dc1cc845111de052a019c00d003e009c1cc8121123e0a34418813505161a0c034806b09461e3c3bb8033071211943a087350e86042c0878131012a01743d68063010a29d44f7886904a6085c15282b113a2102426c8aad059a2ac46988a9c810b009c00f83991062247c1468683051601a403584a30f1e1ddc3a08389021604d423281310e6a043c04a8121001a017403187ad0e8600cc13784df13ce094c10b82a5056210244e484d914f20b345778a7280c700cc55a826f1501017601986830072041453a8c030e5500e601c8a7f0e56018c53e4039806609ba006c00d0aaa009c1cc8761010a00e4232878f00d604e201cc0390afe00342aa801f0732060c19a891f08b2043c3bb828104fe051c3a0873500ba05046e6405d804e01063b081328073003400f8027073200e40c18335123e043c251858b04aa09fc0a3858101e6046201cc027009e0214006801f073211943c7842b085a) (ReplayFast.packedGroup 6 0x32c3ab80190f91026e417822880a3080c0288a1513ee09c453e8003013625ca028c9f7145a0d2413b8271019226541ea827d01aa03744b9839b00a203f43958acf0f261ed4568841900b621b440f8b0f075605f468a427d945a03244ca83d5069209dc138835f10be1ed45688a7d0eca01043f9427793ee2a942ca827104ee1cac567427784ee27dc51680c9132a2a943c9867484ef2a9450a8271000609dc4b941958c5e0652127c579049d09de2b788c284e703d403c8850819327dc064833884e327dc0008a4684d703f4088843303061b2a064c0c913ee03c421d40c993ee09ac5618a7d01921d644218aa484df103c05440c994fa002c6f3800b0f0615ac2b08aa501922ac2135c63311bd08a639c89f68407130c4fb40198baa16fc2e885c70f420fdc101801906a608a400e42038af6080c22881e708ba09aa101c57b01e603ac101847110e609bc154860916ad09be476854483cf0e6c04981e709d509ae2bd85ff012a024c28287b1021a2fa446e83c305520acc009847084b315ec12c4269854e02a212cc50512162cbc397846e84ab0b7405442538f2a1ffa030c061015109460dc8956829f053c061815080c31724030424596020b845a983d88477257c389423792be2dea014c3f7005108ce4ab800b0715018e3ab806284530ad431c422798ba02a2110c5c70f91085e01989de841f001439541dd8b7a0772106c3f30f5607d42de816703461ca403a85ba84131b5c25640f7893609a2063c0c701ed081611b80a883f31b5c1f688f10201065e0cb841c83e722e44b7412d87ce356c34a8791044e04b20f2c96b11722a720f1c23b015105ee36b817b16aa1eda0eec1dd0b96232a0eeccd50b9e22a204bc757012d04de09b89e683b3347418d83e71ab60f343de8bd90cd2148c3df41c98eca21c44fb40a38de6028a0dcc57513cd06d63d3877b0fc505be328825d0d5903e62e68b9881a70fcc05440ab88720efa037c515056e0bfc10840418a0a0722014c72b072a1f9c001834d0842081c3d0851917e20cb406980410052189c05580f900de319a07cc1b5084a375c4b540d380061e8428c87e7040e06e439580f9030a07643bf40ab80060e54210834d0f422fc4196825901a6139c442877d0bbe0cd41de846502de1f5405588290b3608e43e082e683b30d341a38adf0a0a122a020c4f5065e08ec02084d5072a0d342108bf101a6197c67d84650376006c0b741d78af22cda0e4c5791115070608185cf14a906f60f281f28337002c66f41718296372c0a64141828205c42018a3682e3066c2ea8141146e1f9c540872b0382040c60b85d7037a05c456a8cc909e5070653c87e715021a7c53e41bd81e206d66eb89628337050453940d3872a034c210834d1221062e4ef8155800a27ba008c011128505060aa81410ae230a44fb417984b60a2a068c77d01a105c62ea89b1182e1d5c27d853505da007423941558a3605063958a470d421f5c63b413d8f5217240fa80f50342069c6ed8163007a02544578de4827714142bc853082731e045b98683078104d620982f482670a44077880a826318dc3f140a981522722093c8bb0e55046631483530ea5045628385790be21ec404189a0820b1cf428040a9815227043b284db13b1021e081808681a714641a6846303c60bfc23f40d1869e2a42054c9c9137e26b405440c98b9206c2054c9bf1336002c0548955001a04dc4e440a9937e272404dc00b083502162218084812f175427e40878eaa226a042c08912ed018e2df8bd480bb339430240518afe1a22023c57916ad01062008dc4807f1cbc54d853080731d8c2ac8be6806700cc4f9800d0ec6200c4f3403393ee003429c849b13ce0cf438d400d873200e4089877d0c8a0104027825d094e2e043ef847105a61a0c39c89fb0072044c3be803f0082013c12e83990c8a2e0423882d300660034023840b00a215542bd86830e7227dc4f389ed087e10f416a83a712fa26fc0ec85ab09c5010601c803f0af61554020872d13d90106028859513ce01440068595007200fc2bd86f502261df40208553008e0e644fd87e100ba09741bd874f106101763b0850a808300e43a883991062007c12e403f873200e43be81130c8a00fc0208c47132e11ca020c0390732018c418804f04b900fe01c839900c620c412e805d092204f4023818b007e010414a4063808e00e4089839906fa083c23e405d808e00e40898399029e3624035847d10620964031825c80a3011c01c8113073215f4028847d1062096412e805d00c702540e4804f19b5017603581f9029d014601c857d008e1df408983991b12083c0fc837d10b1011e01c8113003e199a006c03907321df408986450006278c0318875146e011c2aa857d00a200342e9405180160172023c00300720e643be81130c8a018c43a8a37008e00fc034814f010a083c0c581bd04b20a5404a868300a207e2042c11307320c4c3338751009e311a031c00300720e645c0825d0a1a28dc0278c470afa0034028c0030ba6278a023c3990efa044c322800300a221d41a88b81077a096412e804f008d01460018113073201a40a6855513c6002c028805d95ce0b4a028c0030732044c034814d0af628f44f1857d0016003457c4047873212442be81130a1a04540698db70382166426380d102e100ce023877d0226)))) (q (q (q (ReplayFast.packedGroup 6 0x1141aa834d012a01941ce8147116a054459585d90af9014e1f185a10f6e240c47f8b3910320d7410681cf0415005603b8051002203bc0ce83b9047e069c2cb84d300260a0414e86bb059201141a6832f04aa0c3436483b50b421d2c3a28a431586284456289b5002a054c3db836f11fe1f8c40c860d14f220cc65d4045865205f412a4011863e0a24029828904da007404e81ed069a01140e4801103de03bc3a8873d039a27fc5248a43045a28f44c48a370aaa0d8a116c22d0b5207e20e6c34d03da01140e4809d05a607bc0e6831d00160cfc30e822d0bb629e204ec045051201a400880ef0e7a08f404e801905160a8c3a6409d80f20272022c1ef03da01144f185950281011639e801105760ff43a587c905aa0a240e680ef069a1d4419f827f0bae23d4022427f87fa004415d81ef03da03bc3a7801302ce069401d803d09f609fc23d87e50d061a3c1cf878884ff1cf41fe874b00220aec3e4827f05a9011600c831d00d203bc13f8079099e011410c830913e627b40a2889513cd0a2600880ef0ea21d2c39e82b505aa0a2449285d51bda23d413f428980220ad416a8289039a0cfc175830719b20c5c184c3df0c390b563a5873d05aa0b5c0094307869a03fc0a2878085d70ad41fe834d002207bc077874b0e7a1d3c2eb80130b86059c0d2803b007a196c3418739068e27b2144c1ed12b108e64a689a283c30bf411c41c98392277a0a2c00b1969014e0288077055100460f680110c3607ba00aca4307c62b12008c31f05661d2c3a780110d8e12ec0f581ef03c203bc1a687450e7a1b7c02981450ef606d400a855103620a246ee86588513080c5d38aa11a2626d20a2c1ef03da1f92029c31f05661d2c3a780110d8e1b7c02981eb01de1d14034825b092a0dec1088145029b1f7c1b741458ef606d41d0853f0a8e0a240a64053863e0acc3a5874f00221b1c0f581ed06a60d340a2836f0ef60ad414280530546006215ac1ef03da186a154c17d05d5014e02982b50615051618f82b30e961d3c00886c703de07b40a282a90ece129402f832285531b7c3ef41a98546291a0a2c4bb03c207bc3e585ff069a1d1402782a9092e00141b58ab080230c7c15981ed06a61cf4183830905fa18b4382801506de051412c8010828b0d340a2819993fe282c0108a14828b0d84151801c802307bc1a68011092d00560cc801480231cf43a880ef06aa0d4c1a684fd115e15540a2848d00220d840d441d98e0a06d20d4c99f13520d8c4da4193832606a20e7c6971975042e0858170829f0fa44368b01161e21f4187844f0fe2073c0ec411f80d6053c08f438596560f141e181c51a750e0e0338043103908364d4866514090186157898a80871724016805100c213f437480f500ee0c4429781bd00860832176c0f505d90e06142801a86fb026c4c5424b8642092c20987f486b30f7c1ac43778d4e22921b7c36f0c0a26f21b7c9fb0016006426d8a8086c71a6c600435987d605044c543478ace23521a2c5c913150cf613e81030baa089a0e0c7e503810c6618c86d7067905ee278817a867b1a9465d433987362672198c3dd15d10bee205842708ba116c219860101fa0bea180c41d128e18ec5e742fb8afe0e6c29341178af2045a14dca1d0f1a1f3c3dc8587095505e61cd8277055a07dc29b826902f201a414d42678ebe32c2110c267069a25920e9c757044104b60e9812c825304a44ba42bf92c622e4539401d803226e200dc01d00350a4631782910d8d07ce0f98aa08037006c009849d10f5083618082fb04a906a60d4833081530834054406f857e01ba19bc81b015107060e080a8866b1ae4054429f853e02a203ec07d01510cce28f80a8866322cc05440b1816202a210fc21f01510b1e16380a8865f0f6c0544329865202a2162c2c501510b6616c80a8865b17bc054432b8ad202a2192c67b0151070e0e180a886371aac05442f385e602a2188c56501510bfe52a80a88313062405442f7911e02a217ac88d015106560ca80a885db13bc05442eb8ce602a20c9c19301510b9e39280a880f701ec05442e588f202a2171c36f01510b7638a80a885af1bb405442d58b5a02a20b0c16101510b4e15f8852859f29c4054402d805a02a2166c82301510ae64b380a880e701cc05442b78bfa02a215ac2bf066d05ae15f816a8563211c05442ad94b202a2155c7fd0151099e13380a8800f001c05442a7857e1452121c24301510a9664e80a8853b1bf4054429b89ae02a203ac07501510a5e19580a880ff0afc03f4293855a02a2148c2ab01510a2e15f86f0850f0b5c05442858dc602a2140c6e1015109fe15f86ee80ef01dc054427d880a02a213bc32f015108fe17280a884730b8c05442298dd602a2107c6e7015105f611c80a8824f08fc05440cb866202a2064c3330151026e1ff80a880a30fe405440298fbe329200cc8bd13ee00045238019159e0ecc01440198002291c0058019024e2a92014cad117b600045238003142a0d0439c80c9132a1e340a18aa507de032c50e890316720d7410c86350eb21ce434180c9132a1e340a18aa50136014402a8bdd0052196a065c001148e000c50a83410e721a0c06489950f1a050c552809b00a21b2431a80550eb22f74381802994fa23242f48561119a2ac200cca4700a200a450a820f15620fdc3f387a1074a) (ReplayFast.packedGroup 6 0x150c5738090806303bc008805d002e00d4000834d03120fd402f80310075017e1cd80ef0022017400b8035069a00ee01d805f0b7a03e202fc36f13da027445d403b869a0dbc04e80ef0022017400b80350002005419f803b154e22ec01ec17703b900ee2d083ed00121c6411189ae806b1d446df80ff00f2004a018c0ef00d218040a381510c2606fa00bc0ef0022005402e800100be0dbc03880170d9200c41d4834d013a005400880ef07da28744818b3907da0cfc3c0835d0f061a0c2aa815100d204bc66c4031802e1b240778011002a0174000805f06de01c41a6809d067e00c41f68a1d0f02240c59c8b270fde0e6c54b4031869a03bc008801500ba000402f836f013a278c24f8338802f01c401a801701de004400a805d0002017c1b7874b0e7a0cfc3a786c7075e0ee4394819d0b42184c018803b007a054432e808d13c60ce44f982250f3e07ba046c6bf00122a82038c001159e03bc008834d154e005402e805f06de027401bcd3114fd00d60778011002a0174000805f0c01005e1a98015054e03bc008805d0002017c1a687ef07ea00dc02987dd002e00d44ef403787ea12ec25980ef00ca01c46ed85d90c2a1d1c23080b8806b18b417e83610672119200bc34d0022005402e800101de017c3f783f5002e285450b8a0b06d200244cf839b00d206fc0a3401781de004400a805d0002017c3008353054e1fbc1fa86bb06de02345538acf002e376c3ee82a30c59005e5678353054e184c00b869f1589005e1aa8353069a1d2c39e874f002e08f41f28035137619540a48361070a18942f340178e7a1d3c32b865d006e307c3a38ab30736179c00b8624811b0cfc008801500ba0004077805f0fde1aec1b7873d0e9e1afc1f6808d0b4200245e7871915421a0c40a408d87ea1aec1a98015054e0044077873d0e9e376c07f87dd007600f431682fd0cba0d84232839b1369017e1a9874b0e8a023409887e3054e1c140d484bb09660fd43da87dd0bb2376a000c10502a616f42e68013069a00540a681c90e7a1d441a9805d002203bc3a5874500be0dbc0468131054600020a9c34d002a05340e4873d0ea20d4c02e801101de1d143a78dbf01fe01e401d803d00e2004c0cc865d0d7606d40a941998ea236fc07f807900260d340e4874b0e8a1f7c1b7808d077604c20a6c105002203bc1fe8133027e173c3eb8013182e05320c7c8af007a03fa082c4490fca00440cc813301de0ff409f801300ba0d343a58745011a04c40a28b730405017639e875106a6063c0e7810500ba0666224861a831f0d3402e81c9031e066400580011272002c45d85f506ca209a0ccca0b0e5a16542ac85f51419063e082834d00ba00540e483530ea21cf40a9c36f00bf002c22482d30002017c0e78ddf082e1f6c2ed8a7e80bf0c7402f844903322a9c36b8152820b0174077801102660ff409f8013020a0dbc0c78c170fbd063e22487e50b9d0416077801102660ff409f80130e961d3c3ec8105031e069c0ce87c507721b1a0c7c3fd00220d34038809503c2155446a410587fa03bc0088133027e004c3ec874b069a1d3c15986c70dbe05143e9405d802a00440778355069a1cf419f874f039a0fd40c7810503b207c40d3803b007a1cac1b7809d04160174108899d0d7e1e0438589b484230274608420b803a1dbc4fb405d80ba26ea0f8c1050c1907be4fb8acf00122a92029c3f500a611720f0c0ef038e0b24018814883b304143da81cc820b04142b38904820b0d341aa80ef002207340c78105133a05141e889e6820b00540a080ef039a0414005834d06aa03bc008818f13760f4453f41058e5a15542b88a730ea20cfc08282bd0b421c3453c418f873601a40c741cd86a6278c00584f90ea21cf40e681cf8b9215fc27e41cd947a067e451872c831f05440a385411aa504be39e874f006a329a07fc1a70762067a046c77b075a014e1da8dae802b014403b80ef059200440ce83b9008a0d34029808d05aa0a1417b81a70b9e005409387e505e603fc4ce836113bd03fe00580ff06c228440f88a0481ff007448789b480a7014407780770592014c04a8015006a00440d3819d077201141aa834d0b9209cc45a84e5073a0b1405c408d80a201dc07782c9002206741dc8045069a014c04a8015006a069c046803500ee03fc097818993c6097c524412f858a185405c40ff8b2e17640c48958811b025403b80ef033a0114224839d06f2051c595861b0af9014e028807701de00440d3819d0b2e014c16a80130b9a062430d4053802203bc0288077033a0ee4046828500a502363a5874f03c21b1a029c34d00a203bc03b82c90022069c0ce835306aa00541f2805306de027401a812704320ee402283b50b420cfc36482870d760c2c12386010b92184c0a480fd011a2b0c2948a78813b002c3b589de811b023445b8aa6811b1e343d788f711fa2c041ba8a1510ae267a029c4b3011a0ee42cb874b0e8a1cf43a7870503b20734363812f0f8a063c2ec401580a201dc0778011034e06742cb83b9059201141a68745067e1d3c11f8255065e1b24269830d00260a7414086bb013a0be407f8015039e25643588053042235844dd41cf829a0736046860d03b103fe046874501fe2f3c1b781d90c36183204ec07701de014400881a7033a165c1dc823f09a6004c14e832f0592)) (q (ReplayFast.packedGroup 6 0x144c06a87ad002e258c526892d0aaa29f414582a30976189c35d8bdd0052137c05d80e7100a05dc45685dd0aee07ec29c8a6501ed00a612b82df0ed1009e3ac80810a5e0fec5978393036220ac32b8ad509361aec013876880270fb450e86d714f9001e4f38bcf0d06005c4b18555000e00a4539801315d623f468a8a1d0b421b2401a803110661a4c3ac83fb165e0f0410284de806b07ec0f680608063005c4b189a9073615545e7802914e6004c57588fd10be2d4c1708b010f5a00c41578005131629d404d826b1aad00c64d48341001600bc50f80d305f60ab2017c41900b60b2c0d982f10dba049429d866302b900a600b89630ace00a40fd826f1351004e1a0835d04322bd406a8683149a24b40098a1f05421684040802f048a23da017ca1d06021b244508a7880270d041ae8af500562934496801303fe00b44c580d9005e18cc51c8230805f0d9c53c802f06360832009c0d312c60d041ae821900622bd406a84df002607b416c401392c60d9c1a0835d043200c426f83550dd2034c57a80d50d06004c01a8a79005e08340bc839b0fd6117201ac759059e14c440685b90b2e00144838a7480631a0c31a8759057a1234425401380fa18d2003c9e707920fbc1eb898b143e07b4016800701c229cc16c84df109e01dc49a801305ee0a0431a402986d229f200bc1210ae6037c4a08505011a025c53f80170b4216e42e4880d131600c451b802906de094406e83ef1262345450f89030f522ce4398835f140a0cfc3be8052806315cc06f80170b92262c04685b9101a168404b8a7f0242250403c83e90a0a048401a836f1a2a00c44818a05110e1df46028a1f069a183a01ac7590a0a1dd42fa84a1049e1e8c208804f006a04c2018c3e9082e345458887f0802f0484128805d002d00be0c28bce802f023406f8573005e04844a08555012e29fc4bc803106de00fc51b8047002e287c08a880d00860d04282854500be01c401683530d7e24ac53c401786821d94282803b0082005c177875914f1017e044857301be025c53f8121005e25e4018836f007e28dc4a080430aaa017c3ac835a80e313f41fa8759027a124c26f80ed0a5d011e1e483ef07ae0fb44c58a1f03ea02a4016831102c2137a01fc3e30f1500c6090802f12f2025c53f808d1282037c282857300521dd42fa84a1049e28dc0278083049220343d18131081609441f18122805f0234090894101be14142b9802f007e0dbc250828f009e00c4499403f8242094404b8a7f0f9600bc090894101be14142b9855500e229e43ac862901a214b400b85e9143e2c6439c8aeb0d0623f44a384bf0d922f4c4d4402f81be00bc3ac812100f100c6128800b0eb234b2017c12112821df404680df0a0a15cc2aa866102761cbc29684fd005e137c128803f1316045c02385f50be2013c1b7880d090a02140188a1f03aa28da04bc08d0242250406f85050ae615542e387570cc204ec397852d0206025c502877d10b6034424286cf0be2031204bc57301be04844a08555011a171c3ab8661012e1414397813b013a1b3c06182510f6217d42f8836f101a305c39583c90f1628da04ec5c70eae04ec0908482812f040c06f875702422504282856f0ae6155404b833d04a205041ac80d112f21e2c048c7d706dd0236090894101be14142b9855500d218d439c825080f329e41288071921e29f2034c75900e1014e49587de808701a4090897900520dbc39f80df0a0a15d42b985550e5629fc021898b00a62f940eb860d15b9010e39b85050aaa172456e80d504a20d0401d8a1f00860b4435f8a7880772c6401d885e80d30484128857500bb23b453e40538aea15cc53e872b14fe00a41b7875f0e6e037c2828555024201a453c807100ba16842dc880d0f521b040298a1f11ee010450284bf09a226a202ec5550ae6037c28287370aea04840148a7d00d229e403881770a8a00c440685f1007e1532018c5750ae61cac53f802906de00c402e40718b8a2f8a034c69f06dd017e282813b0e5e031c466405d824215d406f804f00a616d42d386b302ee1e342828a4d0ebe155439b87a9143e0cc4128803f18fe1ec442f87390bc62d4c3e68711025500c62ba8029097e26a44818b39024200c41288c7f01ba287c57a82071409014e0188d148077106428b4035838a0dfc066811a80630fbc12840298ae61ed200bc0d501ba0d1409d401584a2218a008c56b057d002642e80da80030d541a980010e7a00444398751039e21ac396856b09bd001e2248009058e001a008c35506a60004439800b08de1d4439e801110d603845b6853280230d4c00083550b2a21ca000c011000200541a6814511760502008c001002a004409980ef07fa04fc00985cf0fae305c1b780290e5623ea00ac03101de004400b818f00ba035c00a873d0ea20d4c0e7861b07ea09cc009805306aa0d343a587450fc60a9c38284e50db20f0c3ee819100ca02e423088b48063005c39e875106a618040e740178002017400880ef002e00d40188053031100c61a980150e961d1402e80310fc60a9c0778011002e00d4000818907ea1b641e181ef02ce064400984c9007611844048095054619aa01dc00101de004402e8017006a1d14018874b03120d4c00a87e3054e1b641fa834d028a1d3c232818304ca0bf427b87dd00ca0de40a38555070a) (ReplayFast.packedGroup 6 0x1fe0bb807e818f05dc0b640c38342262a060c5bd131501de03b898a817b03bc4c540bb83da262a05cc5d5131502de1fa898a816b03a44c540b382ce262a058c7cb0fc902b63e585fe81571f2c31840a98fc60dba050c7b506dd027e31b836e813b17e41b7409b88620dba04cc42f06dd025e2fb836e812717ec1b7408d8cd60dba044c42706dd0216216836e81071f9c1b740818ac60dba03ec7a506dd01ee3d1836e807b1e9c1b7400987da0022007c00f007901e6169838280eb012c0b740738a120b8a038c7ab0c4101b6001806c80cf0e5c0d640618eae200202dc77d0779011637a8060807f0d0402380010016087416d887d10fe2c0442e800906e608bc57a40238682011c000800b081a1e4c011887d007e113c67e81ab10ee21bc1b940238f2610341a0800100162c04170804506e603040114059800235745758881098223f443282c10682011c18e82db0586187420a8099025a1fb2029c0011aba2bac47e885f05c22c041a0800b081a1e4c0cb802318f20dcc2c486d500ad012e006871b0a72126a022c07d0ee2249a01ec0eb021500b60de898a803717cc1b74017802e2f6a000c3c907be0f8c1f0898b007a000402287570baa006c3d08923005a0b5c1c0401b8036112401e83e113160f7c1e580b70382245200dc03d07be0f241f0898b00020f2c1f188c700960a14114801b0b860114029893d0fad00b601682f501da03d425b40539316256c0d782f4809705fc022c061008722e41194001807a0f844c583cb07be0f24000807503d6010c01687a10cfe01142598285053a058449182b10ff21f7c077836f009601e2022c3e1131600040f583df00ea00f41e580430cfe1e842248053007a0f7c1e583e11316000402187a107c6011455580f100f101161f0898b007a0114025c0710b9d01161ef83cb07c2262c01e800100861e84005808116f602da021c1eb00ea022c1e480450bda0a940d180e901e205d403882ff0fbe0242000c03d07c2262c1ef8449008600f41e583e1131600041e483df008a17b41f1800b118e0bfc25c40458f3a0a140bf806100e21bd40484001807a0f844c583df0892000402580450385012e1f0898b000200f43d083df07921124025816702c6025402d805386de201c16b821480970f844c58001007a0f7c2248647008b1dec021c36f03821f7a01ec3e113160f8c1ef83c90892019c016804301f60004025805300b2011401e807a808b00b40b281631112025403b82690089016601680fb00ea01ac15281eb0196067405c816709923352029c18d07c60da4567403d955601c401e404b8892019c1f0898b008600041f183df005a0f2400584b309760a4c172816102c6222403b804510aa0632021c3e113160f7c2248067005a0f8c1e481290a26020c042888900ee025c021858f0526012c049808b02c601641e1819d0ef61112025c3df0892019c1f181290a260f84021858f05261acc08380891566262c2e4855f03b616841e4802d0106021444480771292299c022818d159e026c562804b0c161be4303836f0bca17ac02984dd0496285a025c3e308920f7c1f0898b00ce04a401680830792021444485130086163c1498077008a063456783210b92041c46088870096114c50b840b0485010e04483df07c2262c2248067005a0f8c1e48129010602144448077020e0c440d28043015a02d4059808d005a020c0428889012e01dc49a829307720edc66a807305d902361f0898b07be1124033802d07c60f240948083010a222418881070112010c0598077011a0952021c02d0252020c042888900ee069418881bb0892025415480430137049c05840978e6e1222046c3e307c2262c1ef844900ce00b4094808307920214444817d024e0224021810681130f241f0898b0892019c1f183df005a04a40418085111201dc0838089062206940dd8097027607f4059808c812f00b404183c9010a222403b81a506221cf439b8335011b00b404183c9010a222403b81a5062206ec567808d04aa0bb413486fa811b22240be818d1be629fa044c3e302520f844c585c9159e225c53f408586aa064a041c0f501da2222025ca3911490126024804b0b06248203cc27d0002016c1528078810309f41138a2903e600b4000805b044e28a40f98001145207cc14f8079109203bc152407d881a0dc203cc0950ef60c9a038c0610ace01c4005886280e322ec030405180a2262a030c44900bf29cc138894b13d9017626d827080b709a40554053886e090a027c78d0ebe105c3c1802b1206243412687b30f9e1ee4262829b0d6a161c0278603029e16da027c78d0ebe105c3e78341172604d433181728057105c4438b3910222f5c2278af51aba10cc5c980a1017a00ac0d582e904020902023c72d002f15d400b4043958a26ec559869d130901062fa836e807f1e4c43e88f7089e11343d98947062a168c357403b86b627ca01ac5070afe16e42984031834e262a017cde502d100a604f86c6804f04340b840138b82262a003c9e7179e1e3400b8963001615541a0800707da28e44d4839b002623dc4818b0105c22d4c59c8af501aa009c53981430ace15644c581fb005e29d40a58a1f07ea09aa013c01712c60d041f6801312062ce41ae821d04322bd401580d511ee2c0435f8a79179e1a0c00585550eb2009c3668a7d0272))) (q (q (ReplayFast.packedGroup 6 0x4c00d8840809b00542838071023204ac25b401b807615fc040801500aa04fc0848163010e055c09880730a0e01f400d85b9018a167c04581bb19ae0132009c00f000201740058099108200ec00a8055027e058c098872d0ae237742ae8a37143e29d4337801301b9026600580811082021e00a8055027e04240b1814f063604c4038846e80bb0174012406b8d8a233202ec0810076005402a839b027e04240b1827702620a54146850700fa01ac12d82570ea6026404a8537096e033c066809d03950126025803a800300ec000804b02cd00d6001816680030004526852914c500ae08180150056046c1a7826102a606540788932805701540b0815908861ba44398351010d00960058840802f04fc040805502da023a000c00f02d2000439c888304e1000600b800f02d20054000857f00f200940728a04804b15fc00a85130682193c01a802b04320404097871910be2bac2d08b0111fa04b45978049143a00943648239026e21d2015c64f002a05243648bcf143a23dc4818b01009200ac51b86a104e100d61a08055002a049c079805d00e604c40a480350d92035406b8a1c80e715fc02a80150c7e03841a280350ea21d2437480730262055406f40019bbe005c007816900020d043c680ef04e22f3c10486a1045628dc4968417007d0006007834101b208640b1815312b2000405940d981b203be27080ee82d305a40b8417391062f3a0b8c00f02df002c44f416d827e015400a8139020a1aec07b828a824f08642bf801502a6049c37480e107de1c642d08b2f08de14b20b4cbcf14720074350800682cf2f3c0b2ca39152d036602a80d90c9e04c600a8105026204a206cc63f002a332406c40b3802a1c642d0825915b22f6a057c507016e02cc05789a0825f1e341044007800e2f6a08cc7ab023103ce00a864f0209008e0798022804b03cc012400d825e0032025c04b0019049e093800c82c7078c0064161841e00320afc2dd00190576192800c82b30ccc0064157859e00320aac2b90019054e102800c829f0cac006411982320032043c0870019040e081800c829b1fec0064149878200320a1c21f00190506328800c827f11a4006413d8e12003209dc71b001904e63a6800c80ab015400641378cf2003209ac15f001904ce6b3800c82630b9c006412d87f60032039c073001904ae15e800c82532b5400641258a3a0032091c2cd0019047e407800c82370adc00641178d02003208acc170019042e5f0800c82132f7400641078dbe0032082c65b001903ee11a800c81f31b9400640f7890e003207ac65300190176246800c809f1954006403381e61aa200ac7590019003e02e800f002a00cc4ce80f504e230440ef804e81eb00cc4ce842313cd003e02e80f701ea27dc050800d0eb201a44ce86a3001e123a07ac00d0eb2003c07a40f7801a1d640348075933a09446344069801a110c1ca807480bb01744fc40278af6009a02ec0f712ae0514034805d13cd0396294827080d301a405081450d3101a607d814513be01a403dc99d06ee279a034c00d01e61e3402a851308d2279c082857f020e0fc44fb80f90d4223dc1708b530efe15844f785050a8a01a403d89e1069210646bb834b03660494072825302b2126441e846c820f003402a846917ba1d6407080ff0e861ba424d825702bd04164f3826d0ae21e14350801c81ff00342a2857b073618fc05d81e7029613ac0c1810d04b61c0207dc14513be03ec24f899c81f7003402a875908d22f740f1832d04ee0cac1cd83370cee0a5412d825700d614dc04a80a508de04240a580350af6055207cc6d707e2287207bc1b911a901ee006875917ba01ec30787530f562e62079c6330019003e00183970af6044c00781d104e903be3218a3681cf15ec53a40e58ebe1e341ee84190692039200bc017107103961708b530c2e06cc1d587d102ae056428140d381a61522061c303015500363ef800c815f004c2cc80c2814b03ac079887280a726bc0018a0a808f000c0fb80ae80770054023823280731d5c27d88af014a14d2006c00d0072011c2b988628073014c00c8053007600e411b405381ca014c01d40e5801a00ec22381de801b028400640c580fa16e428380db018a031c2cf40af8736047a029c99d11e626a201cc90f00710036077803b04760034027805300762dec00c4039974e085a008cb7514e9003602f800d002202ba006c03b00a600e400c8539001a05145bd403980be0064072803903c9039607380e4815f22e405740e780720032072ccf716f5015e6988a3680a7014c02b8953008e267202bc05300761a74223895703721e22029c03b00a6017c0278b7b04e1013e4c7804f0289014e029803b0e7626a2029c03b0d3a111c61389e6809f044c07340258002013c39c4023881a011c1eb8793068603dc029802500461b540728c850e1e24c442f85a505c2015a07bc0010a7a086c43f40f58ebe04dc4f740f18a0e2e62077c0470372218a03dc35506a621ca014c081013e01ec014837a81db26ec553819b14fd00c603b80bd0061001e0038a0481d300445ed409b802e25a204cc09b01320252073c5050af201043d840e18afe18fc1a2853081bf0a44336819481bb18fc0d840db8b7220aa06cc0131055035e58e8730815b13cc05640d38a9e071c05640d182ee101a065c1770bb9) (ReplayFast.packedGroup 6 0x110c02a822113c21e4c1ee87850f661c8c4c788fd030e044c02d83130302035408e81d1071221cc39e874b028e098c09280650cda025404980a8801b001400383970006000405d800d0026002c008801706d2003a009c00113da279c4fb80130ad6263c61c400d800e00140018165000200340058014801b00140038019000600044f689f9133a279c4fb85a9001a009c38f85da801b001404280bb072e000c221800106fa119414b80c9055619f44848067021e16743a5834f10e6160405e8093028e02a4336800c8033001c01a8004802f26a4698801c80130024029401595f20042009c1130afa07446c480130295001e000802f000a00a405080070016005a003c0750886097409f813b00d201b41ca849b0e7a22140a081171b05001600a800501220514003800100be09c40108056801f148453e4007802a1cac002c145001e0014003833b118a001e0008010800b001c0078005000205140118aa7006e0062011c0150046000450587330e59008e1f7826d00460c1401283ef060a2bac47e85b301c61cb439c815b1ab62f644bd85b10ad600cc23388350f35009657588fd0b66038c1f7815b078e11dc364815c80470004050805e800f003c0028001000e03b4000844b0f1a19d439980be803720fc4ce4005803600140008165002221e41b48a150d6e29f200dc00500f6277a009c0b510e500464d7800986d22a92002c001028a0054003802b00be00e4090800500260b4c004802514fd0026000805f001200f401182708013000402f808104e2067c004841f14090026698831d0dae24b4526801100120164020887f11ca08ac01f830f08aa102c20a87ed014602a2009c00504e2004c0008271000a017c0a2801b004724646988a05125a287c52680228037051400082710636058c02f801b005a04fc69880510002017c0408a05104e307c2aa8a75008233a426f8077024600c40a180c110190016000800500bd00e6000802b005f010c02f402b802a0284003c0070002017c0a28045199d001e000801902e605142c28d31000d00a600080e90002026a013c3190dae3682012cd3104e100560a288bb0029006e040808d00e5005600089ed0002005200bc0010f2d005628d8a72801f00044f6800593be30f44f340018002040c0028049001e263c420400f8076005402a8d730af61414466812b14410016000800f0122001456c872d10c5001601d8001005601540078081003615ec282812b002a040c4668005002e09c401280d1005e17442878107013e1b1c01c802904260e7423880eb004d00e602a813f026e01ba017c01512160454094402b802a02e406e402586a60d5444b84de803714142bd80150b7e025c02680dd165e009425e400f800a0004007802f0936059c01d85c70afe04b4030801500aa04fc015801b027204dc1f28132805704fc01d857f002a12ec06d84b7029a095c07d802a805f00ec00080610afe171c00b8103002a01542a28505119a037412c835301a2074c00d85f10b3e00962a68111018d006e07c81070429003e05880058002020c000872b02ce003c3af80010032009401c80f9020e006c02380050a3629d200dc13f0076040c00a80550af61514466801b0a1e0d5c27980fb005d00e600c813f0ebe005402a8139026e04cc1f2801b0072011e2ed8a0480731d7c00285db14e9006e01d80eb0af6151400d4025827e00ec00a818b0af615140128107021616fc279806304b203d4017c72104ae00ae05582fd14d900962a2803b0af604fc00a8055027204dc09983e5014a006e67481e70159003e0b3800107ee1cac00780170076015409f81090936006c07c81070f8a1394012807f0fd21174015811f000a2c12015c055027e042400b8001020605ac405814d01860efa012c1030c7e02ec01c80af0251006e02a813f02120fdc081803b002a04dc3e481330b7e14ac2378129008e0d54017400f807601542bd85450a0a0134095800e802f000400b802b02be009200bc00102be0514420400f807601542bd85450ce2034a000c001009200940074001801e01ac02e800f00320004009c8830e710006000801b00d6013c0078013003200ec2bf801500f2236c0058071113a020401d8101002e08640f4816d00e7096c09e407195d623f405388be802f015409f8109007615fc040801502020d7c10c80d502da005c082813d0e42126c237810d050501ae000801b0141013e007801b0026000402780a100bb09c40058369106d006e00980010036003c0b7800f00ba09c439685711bba28dc3b88a1e80bb003c0058841009f00f4040801500aa04fc084805d02da027c07d86e90ea6202c1aa8129095e0a2c027405d80aa023c00a81090e4201ac24d401b8036285c3b2889e8037004c00080810036003c0058841001600ec090839b027e006402e82990b5e240c59c85db140a07e40db878306da086406a855514ea05b43f581e711d604f202ec019027e00ec1cd88db0016015431f80bb01fe126c09a808f048e05b410c827b02a2051c2aa80fd1982002c4d381008037004c00080810112003c0058841001600ec00a8055027e006400d82990b5e240c59c85db140a07e40db836d043203540738a75020a01340d880f70195006e09f803b0736015405d80b701fe119424d8135011e09e40b64013801e05bc007800b0002)) (q (ReplayFast.packedGroup 2 0x41b380090ace012c4ce89f704ce020a004c00913d9000e00280070006002e006800b00962102006c00100be012c00d4003800e00140068019001e002c00180010022059457c80a0801f000c00089ed13f226742d989e70d4e003c05083f102f627da007c003133a279c353800113da15ac2d98085072e) (ReplayFast.packedGroup 0 0xf8001000a002c0034001800a001c001872b06ce000400485950e56))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2464635 : (runProg 6 (evenMask 217) (s2464635,get4 s2464635 0) p2464635).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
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
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h58 h60 h64 h90 h100 h120 h128 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2464635 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3325,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u1 Z814 1),Z4036,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1541,Z2435⟩,⟨⟨(R u7 Z304 7),Z3616,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1003,(R Z4113 u100 100),Z1003,Z1003⟩,Z1730,Z2646⟩,⟨⟨Z499,Z3878,Z499,Z499⟩,(R u71 Z1169 71),(R u57 Z2074 57),Z2843⟩,⟨⟨Z673,Z3964,Z673,Z673⟩,Z1381,(R (R Z2270 u100 100) u124 124),(R (R (R u60 (R (R Z3074 u28 28) u58 58) 60) u64 64) u188 188)⟩⟩,⟨⟨⟨Z35,Z3390,Z35,Z35⟩,⟨Z873,Z4055,Z873,Z873⟩,Z1580,(R u57 Z2493 57)⟩,⟨⟨(R u7 Z342 7),Z3708,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1046 u5 5),Z4134,(R Z1046 u5 5),(R Z1046 u5 5)⟩,Z1833,(R u60 Z2664 60)⟩,⟨⟨Z546,Z3905,Z546,Z546⟩,Z1200,(R Z2141 u58 58),(R u57 Z2920 57)⟩,⟨⟨Z701,Z3983,Z701,Z701⟩,(R (R Z1444 u90 90) u124 124),Z2329,(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3472,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z911 u90 90),Z4072,(R Z911 u90 90),(R Z911 u90 90)⟩,Z1600,(R Z2563 u58 58)⟩,⟨⟨(R u1 Z398 1),Z3764,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1097,Z4153,Z1097,Z1097⟩,(R u37 Z1906 37),(R u101 Z2740 101)⟩,⟨⟨Z586,Z3928,Z586,Z586⟩,(R u57 Z1239 57),Z2203,(R u121 Z2936 121)⟩,⟨⟨(R u71 Z745 71),Z4000,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1496,Z2362,(R u128 Z3195 128)⟩⟩,⟨⟨⟨Z161,Z3564,Z161,Z161⟩,⟨Z958,Z4094,Z958,Z958⟩,(R u128 Z1650 128),Z2594⟩,⟨⟨Z456,Z3824,Z456,Z456⟩,Z1125,(R u37 (R u7 Z1973 7) 37),Z2786⟩,⟨⟨Z626,Z3947,Z626,Z626⟩,(R (R Z1312 u28 28) u58 58),(R u60 Z2231 60),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z785,(R Z4018 u90 90),Z785,Z785⟩,Z1512,Z2381,Z3257⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3331,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z840 65),Z4040,(R u65 Z840 65),(R u65 Z840 65)⟩,(R Z1551 u90 90),(R Z2460 u64 64)⟩,⟨⟨(R u71 Z319 71),Z3620,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1014,Z4117,Z1014,Z1014⟩,Z1756,Z2651⟩,⟨⟨Z520,Z3882,Z520,Z520⟩,(R u71 Z1175 71),(R u121 Z2100 121),(R Z2853 u120 120)⟩,⟨⟨Z682,Z3970,Z682,Z682⟩,Z1388,(R u37 Z2285 37),(R (R (R u60 (R (R Z3078 u28 28) u58 58) 60) u64 64) u188 188)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3425,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z879,Z4059,Z879,Z879⟩,Z1584,(R u121 Z2523 121)⟩,⟨⟨(R u71 Z361 71),Z3719,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1054,Z4139,Z1054,Z1054⟩,(R u37 Z1885 37),Z2670⟩,⟨⟨(R Z569 u28 28),Z3910,(R Z569 u28 28),(R Z569 u28 28)⟩,Z1209,Z2150,(R u57 Z2924 57)⟩,⟨⟨(R u7 Z707 7),(R Z3987 u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,Z1469,Z2341,(R u121 Z3149 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3501,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z919,Z4077,Z919,Z919⟩,Z1606,Z2568⟩,⟨⟨(R u65 Z422 65),Z3778,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1106,(R Z4158 u120 120),Z1106,Z1106⟩,(R u101 Z1933 101),Z2753⟩,⟨⟨Z594,Z3935,Z594,Z594⟩,(R u57 Z1248 57),Z2217,(R u121 Z2940 121)⟩,⟨⟨(R u71 Z751 71),(R Z4005 u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,Z1500,Z2368,Z3209⟩⟩,⟨⟨⟨Z181,Z3570,Z181,Z181⟩,⟨Z967,Z4100,Z967,Z967⟩,(R u37 (R u1 Z1672 1) 37),Z2618⟩,⟨⟨Z467,Z3830,Z467,Z467⟩,(R u7 Z1135 7),(R u101 (R u71 Z1999 71) 101),Z2798⟩,⟨⟨Z637,Z3951,Z637,Z637⟩,Z1355,Z2236,(R u57 Z3011 57)⟩,⟨⟨Z791,(R Z4023 u90 90),Z791,Z791⟩,Z1516,Z2388,(R u128 Z3300 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3339,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z849 65),Z4044,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1557,(R u128 Z2467 128)⟩,⟨⟨(R u71 Z328 71),Z3663,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1020,Z4123,Z1020,Z1020⟩,(R Z1760 u100 100),(R u60 Z2655 60)⟩,⟨⟨Z526,Z3896,Z526,Z526⟩,Z1186,Z2112,Z2860⟩,⟨⟨Z687,Z3974,Z687,Z687⟩,Z1392,(R u101 Z2304 101),(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3437,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z887,Z4064,Z887,Z887⟩,Z1589,Z2537⟩,⟨⟨(R u71 Z367 71),Z3746,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1062,(R Z4143 u120 120),Z1062,Z1062⟩,(R u101 Z1891 101),(R (R (R Z2699 u100 100) u120 120) u124 124)⟩,⟨⟨Z574,Z3918,Z574,Z574⟩,Z1220,Z2166,(R u57 Z2928 57)⟩,⟨⟨(R u7 Z716 7),Z3991,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1479,Z2346,(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3509,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z940,Z4082,Z940,Z940⟩,(R Z1630 u64 64),Z2580⟩,⟨⟨(R u65 Z431 65),Z3784,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1112,(R Z4164 u120 120),Z1112,Z1112⟩,(R u101 Z1938 101),Z2764⟩,⟨⟨Z598,Z3939,Z598,Z598⟩,(R u121 Z1277 121),Z2221,(R u121 Z2944 121)⟩,⟨⟨Z764,Z4009,Z764,Z764⟩,Z1504,Z2372,(R Z3234 u64 64)⟩⟩,⟨⟨⟨Z284,Z3579,Z284,Z284⟩,⟨Z977,(R Z4104 u100 100),Z977,Z977⟩,(R u101 (R u65 Z1698 65) 101),Z2632⟩,⟨⟨Z479,Z3861,Z479,Z479⟩,(R u7 Z1145 7),Z2028,(R Z2803 u120 120)⟩,⟨⟨(R Z649 u69 69),Z3955,(R Z649 u69 69),(R Z649 u69 69)⟩,(R Z1363 u28 28),(R u60 Z2240 60),(R u57 Z3015 57)⟩,⟨⟨Z798,(R Z4027 u90 90),Z798,Z798⟩,Z1520,Z2409,(R u128 (R (R Z3315 u120 120) u124 124) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3384,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z864,Z4049,Z864,Z864⟩,Z1566,(R u128 Z2478 128)⟩,⟨⟨(R u7 Z336 7),Z3670,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1025,Z4130,Z1025,Z1025⟩,Z1787,Z2660⟩,⟨⟨Z538,Z3901,Z538,Z538⟩,Z1195,Z2124,(R Z2881 u64 64)⟩,⟨⟨Z694,Z3979,Z694,Z694⟩,Z1428,(R u101 Z2317 101),(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3447,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z902,Z4068,Z902,Z902⟩,Z1594,Z2553⟩,⟨⟨Z386,Z3757,Z386,Z386⟩,⟨(R Z1072 u69 69),Z4148,(R Z1072 u69 69),(R Z1072 u69 69)⟩,(R u101 Z1899 101),(R u37 Z2716 37)⟩,⟨⟨Z579,Z3923,Z579,Z579⟩,(R Z1232 u120 120),Z2170,(R u121 Z2932 121)⟩,⟨⟨(R u7 Z725 7),(R Z3995 u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1490,Z2356,(R u128 Z3186 128)⟩⟩,⟨⟨⟨Z152,Z3530,Z152,Z152⟩,⟨Z948,Z4088,Z948,Z948⟩,(R u128 Z1641 128),Z2590⟩,⟨⟨Z446,Z3795,Z446,Z446⟩,Z1119,Z1957,Z2771⟩,⟨⟨Z609,Z3943,Z609,Z609⟩,Z1293,(R u60 Z2226 60),(R u121 Z2980 121)⟩,⟨⟨Z774,(R Z4013 u120 120),Z774,Z774⟩,Z1508,Z2376,(R u128 Z3245 128)⟩⟩,⟨⟨⟨Z291,Z3596,Z291,Z291⟩,⟨Z997,(R Z4108 u100 100),Z997,Z997⟩,Z1724,Z2642⟩,⟨⟨(R Z490 u90 90),Z3874,(R Z490 u90 90),(R Z490 u90 90)⟩,(R u71 Z1161 71),Z2052,Z2815⟩,⟨⟨Z653,Z3960,Z653,Z653⟩,Z1373,Z2250,(R u121 Z3039 121)⟩,⟨⟨Z802,(R Z4032 u90 90),Z802,Z802⟩,Z1534,Z2424,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3326,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z817 1),Z4037,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1542,Z2436⟩,⟨⟨(R u7 Z305 7),Z3617,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1004,Z4114,Z1004,Z1004⟩,Z1732,Z2647⟩,⟨⟨Z514,Z3879,Z514,Z514⟩,(R u71 Z1171 71),Z2086,Z2845⟩,⟨⟨Z678,Z3965,Z678,Z678⟩,Z1384,(R (R Z2274 u100 100) u124 124),(R (R (R u60 (R (R Z3075 u28 28) u58 58) 60) u64 64) u188 188)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3397,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z875,Z4056,Z875,Z875⟩,Z1581,Z2511⟩,⟨⟨(R u7 Z343 7),Z3710,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1049 u5 5),Z4135,(R Z1049 u5 5),(R Z1049 u5 5)⟩,Z1834,(R u60 Z2665 60)⟩,⟨⟨Z550,Z3906,Z550,Z550⟩,Z1201,(R Z2142 u58 58),(R u57 Z2921 57)⟩,⟨⟨Z702,Z3984,Z702,Z702⟩,(R (R Z1446 u90 90) u124 124),Z2332,(R u121 Z3142 121)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3486,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z914 u90 90),Z4073,(R Z914 u90 90),(R Z914 u90 90)⟩,Z1603,(R Z2565 u58 58)⟩,⟨⟨(R u65 Z415 65),Z3773,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1102,(R Z4154 u120 120),Z1102,Z1102⟩,(R u37 Z1910 37),(R u101 Z2742 101)⟩,⟨⟨Z587,Z3930,Z587,Z587⟩,(R u57 Z1242 57),Z2205,(R u121 Z2937 121)⟩,⟨⟨(R u71 Z746 71),Z4001,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1497,Z2365,(R u128 Z3197 128)⟩⟩,⟨⟨⟨Z164,Z3566,Z164,Z164⟩,⟨Z961,(R Z4095 u120 120),Z961,Z961⟩,(R u128 Z1652 128),Z2601⟩,⟨⟨Z459,Z3826,Z459,Z459⟩,Z1126,(R u37 (R u7 Z1974 7) 37),Z2788⟩,⟨⟨Z628,(R Z3948 u100 100),Z628,Z628⟩,(R Z1313 u58 58),(R u60 Z2233 60),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z787,(R Z4019 u90 90),Z787,Z787⟩,Z1513,Z2382,Z3263⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3333,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z843 65),Z4041,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1553,(R Z2461 u64 64)⟩,⟨⟨(R u71 Z320 71),Z3632,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1017,Z4118,Z1017,Z1017⟩,Z1757,(R u60 Z2652 60)⟩,⟨⟨Z522,Z3883,Z522,Z522⟩,Z1177,(R u121 Z2102 121),(R Z2855 u120 120)⟩,⟨⟨Z683,Z3971,Z683,Z683⟩,Z1389,(R u37 Z2291 37),Z3105⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3427,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z881,Z4060,Z881,Z881⟩,Z1585,(R u121 Z2525 121)⟩,⟨⟨(R u71 Z362 71),Z3722,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1056,Z4140,Z1056,Z1056⟩,(R u37 (R Z1888 u5 5) 37),Z2677⟩,⟨⟨(R Z570 u28 28),Z3914,(R Z570 u28 28),(R Z570 u28 28)⟩,Z1210,Z2154,(R u57 Z2925 57)⟩,⟨⟨(R u7 Z710 7),Z3988,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1470,Z2342,(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3503,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z922,Z4078,Z922,Z922⟩,(R Z1627 u28 28),Z2570⟩,⟨⟨(R u65 Z424 65),Z3780,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1107,Z4160,Z1107,Z1107⟩,(R u101 Z1934 101),Z2754⟩,⟨⟨Z595,Z3936,Z595,Z595⟩,(R u57 Z1253 57),Z2218,(R u121 Z2941 121)⟩,⟨⟨Z754,Z4006,Z754,Z754⟩,Z1501,Z2369,Z3211⟩⟩,⟨⟨⟨Z184,Z3572,Z184,Z184⟩,⟨Z968,Z4101,Z968,Z968⟩,(R u37 (R u1 Z1677 1) 37),Z2626⟩,⟨⟨Z470,Z3833,Z470,Z470⟩,(R u7 Z1137 7),(R u101 (R u71 Z2000 71) 101),Z2799⟩,⟨⟨Z644,Z3952,Z644,Z644⟩,Z1358,(R u60 Z2237 60),(R u57 Z3012 57)⟩,⟨⟨Z795,(R Z4024 u90 90),Z795,Z795⟩,Z1517,Z2389,(R u128 Z3306 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3341,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z854 65),Z4045,(R u65 Z854 65),(R u65 Z854 65)⟩,Z1558,(R u128 Z2473 128)⟩,⟨⟨(R u71 Z330 71),Z3665,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1021,(R Z4124 u120 120),Z1021,Z1021⟩,(R Z1761 u100 100),(R u60 Z2656 60)⟩,⟨⟨Z529,Z3898,Z529,Z529⟩,Z1189,Z2117,Z2866⟩,⟨⟨Z688,Z3975,Z688,Z688⟩,Z1393,(R u101 Z2307 101),(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3443,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z891,Z4065,Z891,Z891⟩,Z1590,Z2541⟩,⟨⟨(R u71 Z368 71),Z3752,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1064,Z4145,Z1064,Z1064⟩,(R u101 Z1892 101),Z2700⟩,⟨⟨Z576,Z3920,Z576,Z576⟩,Z1222,Z2167,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u7 Z720 7),Z3992,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1481,Z2348,(R (R Z3181 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3512,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z944,Z4085,Z944,Z944⟩,(R (R Z1631 u28 28) u64 64),Z2586⟩,⟨⟨Z436,Z3786,Z436,Z436⟩,⟨Z1113,Z4167,Z1113,Z1113⟩,(R u101 Z1939 101),Z2766⟩,⟨⟨Z599,Z3940,Z599,Z599⟩,(R u121 Z1279 121),Z2222,(R u121 Z2945 121)⟩,⟨⟨Z768,Z4010,Z768,Z768⟩,Z1505,Z2373,(R Z3235 u64 64)⟩⟩,⟨⟨⟨Z285,Z3589,Z285,Z285⟩,⟨(R Z992 u28 28),(R Z4105 u100 100),(R Z992 u28 28),(R Z992 u28 28)⟩,(R u101 (R u65 Z1703 65) 101),Z2636⟩,⟨⟨Z481,Z3866,Z481,Z481⟩,(R u7 Z1146 7),Z2031,Z2806⟩,⟨⟨(R Z650 u69 69),(R Z3956 u120 120),(R Z650 u69 69),(R Z650 u69 69)⟩,(R Z1364 u28 28),(R u60 Z2242 60),(R u121 Z3036 121)⟩,⟨⟨Z799,(R Z4028 u90 90),Z799,Z799⟩,Z1528,Z2411,(R u128 (R (R Z3316 u120 120) u124 124) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3385,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z866,Z4050,Z866,Z866⟩,Z1568,Z2483⟩,⟨⟨(R u7 Z339 7),Z3690,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1028,Z4131,Z1028,Z1028⟩,(R Z1813 u100 100),(R u60 Z2661 60)⟩,⟨⟨Z540,Z3902,Z540,Z540⟩,Z1196,Z2130,(R Z2883 u64 64)⟩,⟨⟨Z697,Z3980,Z697,Z697⟩,Z1437,(R u101 Z2320 101),(R u121 Z3132 121)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3449,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z903,Z4069,Z903,Z903⟩,Z1595,Z2554⟩,⟨⟨Z387,Z3759,Z387,Z387⟩,⟨(R Z1073 u69 69),(R Z4149 u120 120),(R Z1073 u69 69),(R Z1073 u69 69)⟩,(R u101 Z1901 101),(R u101 Z2729 101)⟩,⟨⟨Z581,Z3924,Z581,Z581⟩,(R Z1233 u120 120),Z2177,(R u121 Z2933 121)⟩,⟨⟨(R u71 Z733 71),Z3997,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1493,Z2358,(R u128 Z3188 128)⟩⟩,⟨⟨⟨Z153,Z3531,Z153,Z153⟩,⟨Z950,Z4089,Z950,Z950⟩,(R u128 Z1642 128),Z2591⟩,⟨⟨Z450,Z3816,Z450,Z450⟩,Z1121,Z1958,Z2773⟩,⟨⟨(R Z620 u5 5),Z3944,(R Z620 u5 5),(R Z620 u5 5)⟩,(R Z1309 u28 28),Z2228,(R (R Z2998 u90 90) u124 124)⟩,⟨⟨Z777,Z4015,Z777,Z777⟩,Z1509,Z2378,(R u128 Z3246 128)⟩⟩,⟨⟨⟨Z293,Z3613,Z293,Z293⟩,⟨Z999,(R Z4109 u100 100),Z999,Z999⟩,Z1726,Z2643⟩,⟨⟨(R Z491 u90 90),Z3875,(R Z491 u90 90),(R Z491 u90 90)⟩,(R u71 Z1163 71),(R (R Z2058 u100 100) u120 120),Z2817⟩,⟨⟨Z656,Z3961,Z656,Z656⟩,Z1374,Z2253,(R u121 Z3040 121)⟩,⟨⟨Z803,(R Z4033 u90 90),Z803,Z803⟩,Z1535,Z2427,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3327,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z823 1),(R Z4038 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,Z1546,Z2448⟩,⟨⟨(R u7 Z306 7),Z3618,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1006,Z4115,Z1006,Z1006⟩,Z1734,Z2648⟩,⟨⟨Z515,Z3880,Z515,Z515⟩,(R u71 Z1172 71),(R u121 Z2093 121),Z2847⟩,⟨⟨Z679,Z3967,Z679,Z679⟩,Z1385,(R (R Z2275 u100 100) u124 124),(R (R u60 (R (R Z3076 u28 28) u58 58) 60) u188 188)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3412,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z877,Z4057,Z877,Z877⟩,Z1582,(R u121 Z2516 121)⟩,⟨⟨(R u7 Z344 7),Z3712,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1050,(R Z4136 u120 120),Z1050,Z1050⟩,Z1839,Z2666⟩,⟨⟨Z553,Z3908,Z553,Z553⟩,Z1202,(R Z2143 u58 58),(R u57 Z2922 57)⟩,⟨⟨Z703,Z3985,Z703,Z703⟩,Z1447,Z2335,(R u121 Z3143 121)⟩⟩,⟨⟨⟨Z87,Z3488,Z87,Z87⟩,⟨(R Z915 u90 90),Z4074,(R Z915 u90 90),(R Z915 u90 90)⟩,Z1604,(R Z2566 u58 58)⟩,⟨⟨(R u65 Z418 65),Z3775,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1103,Z4156,Z1103,Z1103⟩,(R u37 Z1913 37),(R u101 Z2745 101)⟩,⟨⟨Z591,(R Z3931 u120 120),Z591,Z591⟩,(R u57 Z1244 57),Z2211,(R u121 Z2938 121)⟩,⟨⟨(R u71 Z748 71),Z4002,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1498,Z2366,(R u128 Z3198 128)⟩⟩,⟨⟨⟨Z178,Z3568,Z178,Z178⟩,⟨Z964,(R Z4096 u120 120),Z964,Z964⟩,Z1653,Z2615⟩,⟨⟨Z460,Z3827,Z460,Z460⟩,Z1127,(R u101 (R u71 Z1988 71) 101),Z2796⟩,⟨⟨Z631,Z3949,Z631,Z631⟩,(R (R Z1314 u28 28) u58 58),Z2234,(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z788,(R Z4021 u90 90),Z788,Z788⟩,Z1514,Z2383,(R u128 Z3293 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3335,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z845 65),Z4042,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1554,(R u128 Z2464 128)⟩,⟨⟨(R u71 Z321 71),Z3644,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1018,Z4119,Z1018,Z1018⟩,Z1758,Z2653⟩,⟨⟨Z523,Z3886,Z523,Z523⟩,Z1182,(R u121 Z2106 121),(R Z2856 u120 120)⟩,⟨⟨Z684,Z3972,Z684,Z684⟩,Z1390,(R u37 Z2294 37),(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3428,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z882,(R Z4061 u120 120),Z882,Z882⟩,Z1586,(R u121 Z2529 121)⟩,⟨⟨(R u71 Z365 71),Z3732,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1058,Z4141,Z1058,Z1058⟩,(R u101 Z1889 101),(R (R (R Z2694 u100 100) u120 120) u124 124)⟩,⟨⟨(R Z572 u28 28),(R Z3915 u100 100),(R Z572 u28 28),(R Z572 u28 28)⟩,Z1213,Z2164,(R u57 Z2926 57)⟩,⟨⟨(R u7 Z713 7),Z3989,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1474,Z2343,Z3158⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3505,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z926,(R Z4079 u100 100),Z926,Z926⟩,(R (R Z1628 u28 28) u64 64),Z2573⟩,⟨⟨(R u65 Z427 65),Z3782,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1108,Z4161,Z1108,Z1108⟩,(R u101 Z1936 101),Z2755⟩,⟨⟨Z596,Z3937,Z596,Z596⟩,(R u121 Z1274 121),Z2219,(R u121 Z2942 121)⟩,⟨⟨Z758,Z4007,Z758,Z758⟩,Z1502,Z2370,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3574,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z970,Z4102,Z970,Z970⟩,(R u37 (R u1 Z1678 1) 37),Z2627⟩,⟨⟨Z473,Z3837,Z473,Z473⟩,(R u7 Z1139 7),Z2011,(R Z2800 u120 120)⟩,⟨⟨(R Z646 u69 69),Z3953,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1361,Z2238,(R u57 Z3013 57)⟩,⟨⟨Z796,(R Z4025 u90 90),Z796,Z796⟩,Z1518,Z2392,(R u128 (R (R Z3311 u120 120) u124 124) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3351,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z856 65),(R Z4046 u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,Z1559,(R u128 Z2475 128)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3666,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1022,(R Z4125 u120 120),Z1022,Z1022⟩,Z1765,(R u60 Z2658 60)⟩,⟨⟨Z531,Z3899,Z531,Z531⟩,Z1191,Z2118,Z2872⟩,⟨⟨Z691,(R Z3976 u120 120),Z691,Z691⟩,Z1425,(R u101 Z2310 101),(R u57 Z3116 57)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3445,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z894,Z4066,Z894,Z894⟩,Z1591,Z2542⟩,⟨⟨(R u71 Z369 71),Z3755,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1067,Z4146,Z1067,Z1067⟩,(R u101 Z1895 101),(R u37 Z2703 37)⟩,⟨⟨Z577,Z3921,Z577,Z577⟩,Z1225,Z2168,(R u121 Z2930 121)⟩,⟨⟨(R u7 Z722 7),Z3993,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1485,Z2349,(R Z3183 u58 58)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3519,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z945,Z4086,Z945,Z945⟩,(R (R Z1632 u28 28) u64 64),Z2588⟩,⟨⟨Z440,Z3787,Z440,Z440⟩,Z1114,(R u101 Z1940 101),Z2767⟩,⟨⟨Z602,Z3941,Z602,Z602⟩,(R u121 Z1280 121),Z2223,(R u121 Z2977 121)⟩,⟨⟨Z770,Z4011,Z770,Z770⟩,Z1506,Z2374,(R Z3236 u64 64)⟩⟩,⟨⟨⟨Z287,Z3591,Z287,Z287⟩,⟨(R Z994 u28 28),(R Z4106 u100 100),(R Z994 u28 28),(R Z994 u28 28)⟩,(R u101 (R u65 Z1704 65) 101),Z2639⟩,⟨⟨Z484,Z3868,Z484,Z484⟩,(R u7 Z1148 7),Z2032,Z2808⟩,⟨⟨(R Z651 u69 69),Z3958,(R Z651 u69 69),(R Z651 u69 69)⟩,(R Z1365 u28 28),(R u60 Z2243 60),(R u121 Z3037 121)⟩,⟨⟨Z800,(R Z4029 u90 90),Z800,Z800⟩,Z1529,Z2414,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3386,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z869,Z4052,Z869,Z869⟩,Z1569,Z2488⟩,⟨⟨(R u7 Z340 7),Z3696,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1032,Z4132,Z1032,Z1032⟩,(R Z1814 u100 100),(R u60 Z2662 60)⟩,⟨⟨Z541,(R Z3903 u90 90),Z541,Z541⟩,Z1197,(R Z2138 u58 58),(R Z2885 u64 64)⟩,⟨⟨Z699,(R Z3981 u90 90),Z699,Z699⟩,(R (R Z1442 u90 90) u124 124),(R u101 Z2322 101),(R u121 Z3136 121)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3454,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z906,Z4070,Z906,Z906⟩,Z1597,Z2557⟩,⟨⟨(R u1 Z389 1),Z3762,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1075 u69 69),Z4151,(R Z1075 u69 69),(R Z1075 u69 69)⟩,(R u101 (R Z1904 u69 69) 101),(R u101 Z2734 101)⟩,⟨⟨Z583,Z3925,Z583,Z583⟩,(R Z1234 u120 120),Z2191,(R u121 Z2934 121)⟩,⟨⟨(R u71 Z739 71),Z3998,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1494,Z2359,Z3192⟩⟩,⟨⟨⟨Z154,Z3545,Z154,Z154⟩,⟨Z952,Z4090,Z952,Z952⟩,(R u128 Z1645 128),Z2592⟩,⟨⟨Z452,Z3820,Z452,Z452⟩,Z1123,(R u37 (R u7 Z1962 7) 37),Z2776⟩,⟨⟨(R Z621 u5 5),Z3945,(R Z621 u5 5),(R Z621 u5 5)⟩,(R (R Z1310 u28 28) u58 58),(R u60 Z2229 60),Z2999⟩,⟨⟨Z778,Z4016,Z778,Z778⟩,Z1510,Z2379,(R u128 Z3247 128)⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3614,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1000,(R (R Z4110 u100 100) u120 120),Z1000,Z1000⟩,Z1728,Z2644⟩,⟨⟨Z493,Z3876,Z493,Z493⟩,(R u71 Z1165 71),(R (R Z2060 u100 100) u120 120),Z2829⟩,⟨⟨Z659,(R Z3962 u90 90),Z659,Z659⟩,Z1378,Z2256,(R u121 Z3041 121)⟩,⟨⟨Z809,Z4034,Z809,Z809⟩,Z1536,Z2430,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3328,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z833,Z4039,Z833,Z833⟩,(R Z1547 u90 90),(R Z2458 u64 64)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3619,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨Z1012,Z4116,Z1012,Z1012⟩,Z1755,(R u60 Z2649 60)⟩,⟨⟨Z519,Z3881,Z519,Z519⟩,(R u71 Z1174 71),(R u121 Z2096 121),Z2850⟩,⟨⟨Z680,(R Z3968 u100 100),Z680,Z680⟩,Z1387,(R u37 Z2278 37),(R (R (R u60 (R Z3077 u28 28) 60) u64 64) u188 188)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3424,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z878,Z4058,Z878,Z878⟩,Z1583,(R u121 Z2519 121)⟩,⟨⟨Z360,Z3713,Z360,Z360⟩,⟨Z1051,Z4138,Z1051,Z1051⟩,(R u37 Z1875 37),(R u60 Z2667 60)⟩,⟨⟨Z559,Z3909,Z559,Z559⟩,Z1205,Z2144,(R u57 Z2923 57)⟩,⟨⟨Z704,Z3986,Z704,Z704⟩,Z1461,Z2339,(R u121 Z3144 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3500,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z917,(R Z4075 u120 120),Z917,Z917⟩,Z1605,(R Z2567 u58 58)⟩,⟨⟨(R u65 Z421 65),Z3776,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1105,Z4157,Z1105,Z1105⟩,(R u101 Z1932 101),Z2748⟩,⟨⟨Z593,(R Z3932 u120 120),Z593,Z593⟩,(R u57 Z1245 57),Z2214,(R u121 Z2939 121)⟩,⟨⟨(R u71 Z749 71),Z4004,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1499,Z2367,(R u128 Z3199 128)⟩⟩,⟨⟨⟨Z179,Z3569,Z179,Z179⟩,⟨Z966,Z4099,Z966,Z966⟩,(R u37 (R u1 Z1666 1) 37),Z2616⟩,⟨⟨Z462,Z3829,Z462,Z462⟩,Z1128,(R u101 (R u71 Z1997 71) 101),Z2797⟩,⟨⟨Z635,Z3950,Z635,Z635⟩,Z1341,(R u60 Z2235 60),(R u57 Z3010 57)⟩,⟨⟨Z790,(R (R Z4022 u90 90) u100 100),Z790,Z790⟩,Z1515,Z2385,(R u128 Z3294 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3337,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z847 65),Z4043,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1556,Z2465⟩,⟨⟨(R u71 Z327 71),Z3658,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1019,Z4121,Z1019,Z1019⟩,(R Z1759 u100 100),Z2654⟩,⟨⟨Z525,Z3895,Z525,Z525⟩,Z1184,(R u121 Z2109 121),(R Z2857 u120 120)⟩,⟨⟨Z685,Z3973,Z685,Z685⟩,Z1391,Z2299,(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3433,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z884,Z4063,Z884,Z884⟩,Z1588,(R u121 Z2532 121)⟩,⟨⟨(R u71 Z366 71),Z3739,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1060,Z4142,Z1060,Z1060⟩,(R u101 Z1890 101),(R (R (R Z2698 u100 100) u120 120) u124 124)⟩,⟨⟨Z573,(R Z3916 u100 100),Z573,Z573⟩,Z1219,Z2165,(R u57 Z2927 57)⟩,⟨⟨(R u7 Z714 7),Z3990,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1478,Z2345,(R (R Z3179 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3508,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z938,(R Z4080 u100 100),Z938,Z938⟩,(R (R Z1629 u28 28) u64 64),Z2578⟩,⟨⟨(R u65 Z430 65),Z3783,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1109,(R Z4163 u120 120),Z1109,Z1109⟩,(R u101 Z1937 101),Z2762⟩,⟨⟨Z597,Z3938,Z597,Z597⟩,(R u121 Z1276 121),Z2220,(R u121 Z2943 121)⟩,⟨⟨Z761,Z4008,Z761,Z761⟩,Z1503,Z2371,(R Z3233 u64 64)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3575,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z971,(R Z4103 u100 100),Z971,Z971⟩,(R u101 (R u65 Z1692 65) 101),Z2630⟩,⟨⟨Z477,Z3854,Z477,Z477⟩,(R u7 Z1141 7),Z2025,(R Z2802 u120 120)⟩,⟨⟨(R Z647 u69 69),Z3954,(R Z647 u69 69),(R Z647 u69 69)⟩,(R Z1362 u28 28),(R u60 Z2239 60),(R u57 Z3014 57)⟩,⟨⟨Z797,(R Z4026 u90 90),Z797,Z797⟩,Z1519,Z2404,(R u128 (R (R Z3312 u120 120) u124 124) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3382,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z859,Z4048,Z859,Z859⟩,Z1560,(R u128 Z2477 128)⟩,⟨⟨Z334,Z3668,Z334,Z334⟩,⟨Z1023,Z4129,Z1023,Z1023⟩,Z1773,Z2659⟩,⟨⟨Z535,Z3900,Z535,Z535⟩,Z1193,Z2121,(R Z2880 u64 64)⟩,⟨⟨Z693,Z3978,Z693,Z693⟩,Z1426,(R u101 Z2311 101),(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3446,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z897,(R Z4067 u100 100),Z897,Z897⟩,Z1592,Z2545⟩,⟨⟨(R u71 Z370 71),Z3756,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1070 u69 69),Z4147,(R Z1070 u69 69),(R Z1070 u69 69)⟩,(R u101 Z1898 101),(R u37 Z2710 37)⟩,⟨⟨Z578,Z3922,Z578,Z578⟩,(R Z1230 u120 120),Z2169,(R u121 Z2931 121)⟩,⟨⟨(R u7 Z723 7),Z3994,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1487,Z2351,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨Z141,Z3524,Z141,Z141⟩,⟨Z947,Z4087,Z947,Z947⟩,(R u128 Z1636 128),Z2589⟩,⟨⟨Z443,Z3791,Z443,Z443⟩,Z1115,(R u101 Z1941 101),Z2768⟩,⟨⟨Z605,(R Z3942 u90 90),Z605,Z605⟩,(R Z1282 u90 90),Z2224,(R u121 Z2978 121)⟩,⟨⟨Z772,Z4012,Z772,Z772⟩,Z1507,Z2375,(R u128 Z3240 128)⟩⟩,⟨⟨⟨Z290,Z3593,Z290,Z290⟩,⟨(R Z996 u28 28),(R Z4107 u100 100),(R Z996 u28 28),(R Z996 u28 28)⟩,Z1712,Z2641⟩,⟨⟨(R Z487 u90 90),Z3873,(R Z487 u90 90),(R Z487 u90 90)⟩,(R u7 Z1149 7),Z2033,Z2811⟩,⟨⟨Z652,Z3959,Z652,Z652⟩,(R Z1366 u28 28),Z2245,(R u121 Z3038 121)⟩,⟨⟨Z801,(R (R Z4030 u90 90) u120 120),Z801,Z801⟩,Z1530,Z2420,Z3319⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3388,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z871,(R Z4053 u100 100),Z871,Z871⟩,Z1571,(R u57 Z2490 57)⟩,⟨⟨(R u7 Z341 7),Z3699,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1038,Z4133,Z1038,Z1038⟩,Z1829,Z2663⟩,⟨⟨Z545,(R Z3904 u90 90),Z545,Z545⟩,Z1199,(R Z2140 u58 58),(R u57 Z2919 57)⟩,⟨⟨Z700,Z3982,Z700,Z700⟩,(R (R Z1443 u90 90) u124 124),Z2325,(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3469,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z909,Z4071,Z909,Z909⟩,Z1598,(R Z2562 u58 58)⟩,⟨⟨(R u1 Z392 1),Z3763,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1076,Z4152,Z1076,Z1076⟩,Z1905,(R u101 Z2736 101)⟩,⟨⟨Z584,Z3926,Z584,Z584⟩,Z1235,Z2201,(R u121 Z2935 121)⟩,⟨⟨(R u71 Z742 71),(R Z3999 u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1495,Z2361,Z3193⟩⟩,⟨⟨⟨Z160,Z3563,Z160,Z160⟩,⟨Z956,Z4092,Z956,Z956⟩,(R u128 Z1647 128),Z2593⟩,⟨⟨Z454,Z3823,Z454,Z454⟩,Z1124,(R u37 (R u7 Z1971 7) 37),Z2784⟩,⟨⟨(R Z625 u5 5),Z3946,(R Z625 u5 5),(R Z625 u5 5)⟩,(R (R Z1311 u28 28) u58 58),Z2230,(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z780,(R Z4017 u90 90),Z780,Z780⟩,Z1511,Z2380,Z3252⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3615,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1002,(R Z4112 u100 100),Z1002,Z1002⟩,Z1729,Z2645⟩,⟨⟨Z496,Z3877,Z496,Z496⟩,(R u71 Z1167 71),(R u57 Z2067 57),Z2832⟩,⟨⟨Z661,Z3963,Z661,Z661⟩,Z1379,Z2262,(R (R (R u60 (R Z3073 u58 58) 60) u64 64) u188 188)⟩,⟨⟨Z811,Z4035,Z811,Z811⟩,Z1540,Z2432,Z3324⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2464635 ok2464635)
