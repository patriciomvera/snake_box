import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s2479771 : Store4 := (node (node (node (node (node (lf 286739) (lf 11215908654132681342992) (lf 13134568226422340206628) (lf 3441023)) (node (lf 5436219409) (lf 3557138461) (lf 9298240007368016167084) (lf 126454307012636)) (node (lf 120409073868947) (lf 8486430125394151096454) (lf 8523833435) (lf 12885450816)) (node (lf 125905692565667) (lf 122609976533143) (lf 3244331) (lf 131956697071716))) (node (node (lf 13221568645) (lf 132504104607889) (lf 1071984270166769830) (lf 13422878792)) (node (lf 29138736029715) (lf 106115691405471) (lf 131407411994799) (lf 126455380754476)) (node (lf 4228128799) (lf 1679555) (lf 140754603065534) (lf 14227767363)) (node (lf 127005875298467) (lf 794649) (lf 3293511) (lf 127005875298467))) (node (node (lf 10268778629) (lf 11437512784544503480342) (lf 15638257865) (lf 94568200896536)) (node (lf 99516339626117) (lf 4362477601) (lf 8892402629997261095088) (lf 126455917625396)) (node (lf 14966841503) (lf 15906480269) (lf 1157564759124213952) (lf 123158724870216)) (node (lf 7315267629) (lf 69825498701911) (lf 3514795) (lf 7315267629))) (node (node (lf 647185) (lf 104466155389082) (lf 62129722662957) (lf 138548666662936)) (node (lf 118209782145171) (lf 117111747322053) (lf 1876181) (lf 138550679928886)) (node (lf 123708011454621) (lf 132505178579089) (lf 3293455) (lf 17046683727)) (node (lf 7449468967) (lf 6510338141) (lf 3375481) (lf 7449468967)))) (node (node (node (lf 1335429) (lf 12953460911) (lf 1062977070777794724) (lf 10469212167)) (node (lf 14026940553) (lf 11658630516849915559964) (lf 1957999) (lf 98967589650476)) (node (lf 6241361947) (lf 114912455614661) (lf 1711436586065690716) (lf 13893107776)) (node (lf 99517413499013) (lf 14430027926) (lf 3359031) (lf 138554572243056))) (node (node (lf 13221798021) (lf 3691405347) (lf 7047274597) (lf 14228185172)) (node (lf 29138736029701) (lf 140200686117023) (lf 9372022478413690945710) (lf 100067638165556)) (node (lf 4228112407) (lf 1925327) (lf 141304359002353) (lf 15033983072)) (node (lf 1908903) (lf 14899962010) (lf 3260747) (lf 1908903))) (node (node (lf 110511187435657) (lf 1581239) (lf 7449960547) (lf 105563317338136)) (node (lf 1237015) (lf 1153027620231053472) (lf 1007735) (lf 102266795671606)) (node (lf 35736342732817) (lf 778319) (lf 3252619) (lf 14227767375)) (node (lf 130303739125925) (lf 105784551419033653416149022) (lf 3539301) (lf 130303739125925))) (node (node (lf 647215) (lf 8389140539) (lf 132507057873069) (lf 100066027552796)) (node (lf 7896026205551489900678) (lf 125907571875973) (lf 974951) (lf 13087752250)) (node (lf 7084274890716363292816) (lf 132506252353681) (lf 3522841) (lf 125358553464916)) (node (lf 11745452199) (lf 140752589668512) (lf 3473785) (lf 11745452199)))) (node (node (node (lf 1335443) (lf 11879686289) (lf 108203214782563847118798886) (lf 12080021511)) (node (lf 7674638256168252833928) (lf 69823350956079) (lf 69826572574767) (lf 13087637548)) (node (lf 88521223397517) (lf 1044949476249747592) (lf 14093884496544902529118) (lf 125357211287616)) (node (lf 56628540203047) (lf 5839167513) (lf 3277117) (lf 56628540203047))) (node (node (lf 319495) (lf 1387137825643986964) (lf 7584161893) (lf 15301640199)) (node (lf 86321931657363) (lf 140200551866543) (lf 13577312605488510992432) (lf 13087703092)) (node (lf 10805829787) (lf 5436448837) (lf 141304358904001) (lf 16107724912)) (node (lf 102815948431523) (lf 68725987057749) (lf 3342673) (lf 102815948431523))) (node (node (lf 95117487743109) (lf 1482905) (lf 15906726059) (lf 10201194520)) (node (lf 30238650327059) (lf 811075) (lf 1007699) (lf 12214460470)) (node (lf 123705863954589) (lf 1827023) (lf 3350935) (lf 15034081376)) (node (lf 792728653582860428) (lf 140202833862871) (lf 3285391) (lf 792728653582860428))) (node (node (lf 1695889) (lf 8389091373) (lf 132507057823917) (lf 13087506460)) (node (lf 10805780631) (lf 7822338331541218279556) (lf 8523800631) (lf 116560715481146)) (node (lf 11476983971) (lf 5704933395) (lf 3211553) (lf 139652204838996)) (node (lf 16040452263) (lf 6913040483) (lf 3219847) (lf 16040452263)))) (node (node (node (lf 4630683653) (lf 132503030833297) (lf 130857454854342) (lf 12482723847)) (node (lf 10403094675) (lf 69823216672815) (lf 140203907735783) (lf 116559775957036)) (node (lf 87971467575436) (lf 876623) (lf 14093884494345342271550) (lf 139650862661696)) (node (lf 15503515811) (lf 794709) (lf 3547567) (lf 15503515811))) (node (node (lf 1368199) (lf 11437260579116744491030) (lf 128108608659657) (lf 16912449543)) (node (lf 86321931657349) (lf 7084410014100092207262) (lf 132507192074417) (lf 116560312827956)) (node (lf 12819095707) (lf 14027432133) (lf 141304224555201) (lf 13422420040)) (node (lf 1053937981860438178) (lf 51132995575837) (lf 3211615) (lf 1053937981860438178))) (node (node (lf 112710479093893) (lf 94905178124557991190806554) (lf 62129722712165) (lf 123155503644696)) (node (lf 87421443301523) (lf 55531042054213) (lf 13651140118577370775602) (lf 123157516910646)) (node (lf 106113677893785) (lf 123709085556937) (lf 3162383) (lf 16107044943)) (node (lf 1062946280693858444) (lf 140202699612319) (lf 3482023) (lf 1062946280693858444))) (node (node (lf 927837191354318982) (lf 8389140533) (lf 139104127590605) (lf 116558702215196)) (node (lf 120407194837147) (lf 56630687899719) (lf 8523849851) (lf 126456320278586)) (node (lf 55528894341157) (lf 14295793812) (lf 3309861) (lf 138552827412566)) (node (lf 62126769446959) (lf 59930162520133) (lf 3441021) (lf 62126769446959))))) (node (node (node (node (lf 9518817198302440767492) (lf 11879702701) (lf 13134550210374361710628) (lf 3473791)) (node (lf 10805715085) (lf 8389042221) (lf 8855504637150434525356) (lf 131951865233436)) (node (lf 981871590655615122) (lf 8486466157489704943750) (lf 8523833403) (lf 13087801408)) (node (lf 12148121765) (lf 14899929286) (lf 3178801) (lf 138553766936676))) (node (node (lf 10000375941) (lf 3691421747) (lf 130857387475110) (lf 1105999)) (node (lf 46731190509587) (lf 140200686117051) (lf 140203773452463) (lf 131952938975276)) (node (lf 6375612447) (lf 1794253) (lf 140754602934462) (lf 14228676692)) (node (lf 8486322024707295297670) (lf 598041) (lf 3490121) (lf 8486322024707295297670))) (node (node (lf 110511187370117) (lf 12819292311) (lf 16175145189) (lf 98966247473176)) (node (lf 117108525670533) (lf 1441187619047604256) (lf 9445818464107209818288) (lf 131953475846196)) (node (lf 1318945) (lf 1062963875027648652) (lf 3162371) (lf 125357748158536)) (node (lf 97318390292621) (lf 69825364451415) (lf 3375461) (lf 97318390292621))) (node (node (lf 253959) (lf 12550750362) (lf 68727060930637) (lf 139648178307096)) (node (lf 118209782210711) (lf 112713432342661) (lf 1876149) (lf 139650191573046)) (node (lf 123705863905425) (lf 132506252353737) (lf 3326223) (lf 17047347326)) (node (lf 7449600047) (lf 141302345490593) (lf 3408249) (lf 7449600047)))) (node (node (node (lf 1597573) (lf 16174686383) (lf 1892455) (lf 10470088732)) (node (lf 11879587985) (lf 1564735) (lf 69826572574827) (lf 100067101294636)) (node (lf 2214830101) (lf 1044949476249747652) (lf 17181941996) (lf 116561118134336)) (node (lf 125905692565637) (lf 122060220711062) (lf 3424567) (lf 139654083887216))) (node (node (lf 7231862348606289805445) (lf 3691405331) (lf 57731273498697) (lf 14362001415)) (node (lf 46732801155093) (lf 105015911309487) (lf 1974385) (lf 102266661453876)) (node (lf 6375596055) (lf 1794243) (lf 141304359002337) (lf 15301640259)) (node (lf 1044931881714614408) (lf 68725987057755) (lf 3342667) (lf 1044931881714614408))) (node (node (lf 13490069641) (lf 1499289) (lf 7449960491) (lf 10201096216)) (node (lf 30238247673875) (lf 565315) (lf 974947) (lf 105565330604086)) (node (lf 87046200935750735069642768) (lf 909391) (lf 3260675) (lf 14228774996)) (node (lf 130303739125901) (lf 123710025195735) (lf 3359079) (lf 130303739125901))) (node (node (lf 9961593105864873607174) (lf 3959857197) (lf 130307900350637) (lf 102265050841116)) (node (lf 7896026205551422750854) (lf 117111747289221) (lf 974935) (lf 109963645616186)) (node (lf 2617548835) (lf 8855378520966094717072) (lf 3195163) (lf 126458065109076)) (node (lf 12819226795) (lf 1153045214564843680) (lf 3506553) (lf 12819226795)))) (node (node (node (lf 1597587) (lf 16174686381) (lf 108203214755541699262988326) (lf 12080701492)) (node (lf 5570224147) (lf 34638576148511) (lf 69826438324327) (lf 109962706092076)) (node (lf 86322065875085) (lf 1044949476249731208) (lf 14093884496544902529086) (lf 126456722931776)) (node (lf 10846928735012479320070) (lf 794711) (lf 3375425) (lf 10846928735012479320070))) (node (node (lf 581639) (lf 1482901) (lf 7047258185) (lf 15301927012)) (node (lf 117108257235091) (lf 140200551866527) (lf 13577312605488242360368) (lf 109963242962996)) (node (lf 12819112095) (lf 7315529805) (lf 141304358772929) (lf 16912449603)) (node (lf 129205167038635) (lf 68725987057741) (lf 3227987) (lf 129205167038635))) (node (node (lf 95118293082253) (lf 1581209) (lf 16040943787) (lf 13892780056)) (node (lf 47832446984211) (lf 1614019) (lf 1007667) (lf 13893025846)) (node (lf 123705863954585) (lf 1958095) (lf 3416479) (lf 15301640271)) (node (lf 1062946280693907620) (lf 123710025162911) (lf 3375473) (lf 1062946280693907620))) (node (node (lf 1433759) (lf 8389091357) (lf 139104396091597) (lf 109961632350236)) (node (lf 720660063086346376) (lf 8412634141899923931268) (lf 7986798647) (lf 117660227125306)) (node (lf 93469629776035) (lf 102157552558725185994768402) (lf 3277089) (lf 123159664394326)) (node (lf 16040583343) (lf 7181475939) (lf 3375485) (lf 16040583343)))) (node (node (node (lf 4630814725) (lf 12953460881) (lf 130857454854310) (lf 12483354682)) (node (lf 10403111059) (lf 69823216672799) (lf 132507192058031) (lf 117659287601196)) (node (lf 86321998758028) (lf 745539) (lf 141304358756543) (lf 13423370312)) (node (lf 12282355879) (lf 696393) (lf 3178821) (lf 12282355879))) (node (node (lf 1630343) (lf 11437512784544503578662) (lf 15638257893) (lf 16912539772)) (node (lf 99516339658901) (lf 9371810785588483047582) (lf 141303419347177) (lf 117659824472116)) (node (lf 14966579355) (lf 15906513101) (lf 141303419248833) (lf 13893173320)) (node (lf 1053944579064422562) (lf 105180088500219139439820828) (lf 3244383) (lf 1053944579064422562))) (node (node (lf 112711552966797) (lf 105015911211163) (lf 68726792478821) (lf 125354526933016)) (node (lf 118207768879251) (lf 55531042086981) (lf 2072805) (lf 125356540198966)) (node (lf 123705863938201) (lf 132505178579145) (lf 3211535) (lf 16107823216)) (node (lf 3288719399) (lf 140202699579551) (lf 3359091) (lf 3288719399))) (node (node (lf 1187857) (lf 4362444829) (lf 130307497500845) (lf 117658213859356)) (node (lf 102814874558611) (lf 98530627489893313900199942) (lf 8389615723) (lf 131953878499386)) (node (lf 55528894275589) (lf 1761367) (lf 3211559) (lf 126458870415456)) (node (lf 62126769446957) (lf 55531981545509) (lf 3359103) (lf 62126769446957))))) (node (node (node (node (lf 1106053) (lf 106114751783085) (lf 13134568226422339960868) (lf 10200743943)) (node (lf 14026940557) (lf 8389042205) (lf 9298226494919463764140) (lf 138548935098396)) (node (lf 981886983952621714) (lf 1646665) (lf 2072701) (lf 109964048269376)) (node (lf 11611185285) (lf 122060220711062) (lf 3391797) (lf 138553901154406))) (node (node (lf 13221601413) (lf 3959857203) (lf 1908841) (lf 1695879)) (node (lf 46732801122323) (lf 140200686117047) (lf 8855513644349823500462) (lf 138550008840236)) (node (lf 2080595991) (lf 1925325) (lf 1153061708313116862) (lf 14362001475)) (node (lf 1450151) (lf 6376104027) (lf 3195211) (lf 1450151))) (node (node (lf 13490004101) (lf 104465886920854) (lf 15638241481) (lf 100065759117336)) (node (lf 117110136348821) (lf 12953575601) (lf 9445818464106941382832) (lf 138550545711156)) (node (lf 35736342749213) (lf 663631) (lf 3195139) (lf 131954818023496)) (node (lf 130304007577771) (lf 69825364451359) (lf 3391845) (lf 130304007577771))) (node (node (lf 385055) (lf 4362559541) (lf 68726792429645) (lf 94568469331996)) (node (lf 6715326495144419672198) (lf 125908377215173) (lf 1745077) (lf 105565599039546)) (node (lf 123708011454617) (lf 123709085524113) (lf 3391763) (lf 117661971955796)) (node (lf 12819243183) (lf 140752589668560) (lf 3424633) (lf 12819243183)))) (node (node (node (lf 1204359) (lf 132504104607919) (lf 61029808365607) (lf 11543085063)) (node (lf 14027071633) (lf 69823350956091) (lf 69826572574823) (lf 102266124582956)) (node (lf 6241394717) (lf 8560226109437932765320) (lf 2089087) (lf 117660629778496)) (node (lf 1368103) (lf 122060220711062) (lf 3359035) (lf 139654889193596))) (node (node (lf 73735) (lf 1482805) (lf 7584161895) (lf 14362402902)) (node (lf 46731190509573) (lf 105015911309471) (lf 62129856946225) (lf 105565196386356)) (node (lf 6375858207) (lf 1925339) (lf 141304359002305) (lf 15302418532)) (node (lf 10994520702001000833058) (lf 68725718605909) (lf 3244369) (lf 10994520702001000833058))) (node (node (lf 13490135177) (lf 1581237) (lf 109412288176133265261609002) (lf 13087473688)) (node (lf 30238650343447) (lf 581699) (lf 974899) (lf 13087719478)) (node (lf 88521357631641) (lf 1712335) (lf 3285391) (lf 14362001487)) (node (lf 130304007577741) (lf 140202833862875) (lf 3359083) (lf 130304007577741))) (node (node (lf 1302673) (lf 3959857181) (lf 139104127639725) (lf 105563585773596)) (node (lf 1253401) (lf 125908377182341) (lf 974903) (lf 12482895930)) (node (lf 2885984291) (lf 5839167571) (lf 3359007) (lf 131955623329876)) (node (lf 16040452267) (lf 1153045214564843680) (lf 3539321) (lf 16040452267)))) (node (node (node (lf 1597603) (lf 106114751766673) (lf 131407277777095) (lf 12214255623)) (node (lf 82814444134824463330082835) (lf 69823216705591) (lf 132507192090855) (lf 11543371820)) (node (lf 720662262378037388) (lf 647245) (lf 14093884496544902398014) (lf 131954281152576)) (node (lf 10847144907794593103878) (lf 712777) (lf 3440961) (lf 10847144907794593103878))) (node (node (lf 1122439) (lf 1499191) (lf 7584161865) (lf 15436144742)) (node (lf 99516339626131) (lf 140200551833775) (lf 13577312604388730732592) (lf 12080242740)) (node (lf 14966595743) (lf 6241755205) (lf 141304224686305) (lf 16913031292)) (node (lf 129205167055019) (lf 68725987057693) (lf 3391829) (lf 129205167055019))) (node (node (lf 112711552868493) (lf 105565331554456) (lf 130857723322538) (lf 116558433779736)) (node (lf 47832447049751) (lf 1630403) (lf 811091) (lf 116560447045686)) (node (lf 123708011454623) (lf 1712209) (lf 3449251) (lf 15302516836)) (node (lf 1062946280693907596) (lf 140202833862815) (lf 3441009) (lf 1062946280693907596))) (node (node (lf 1695903) (lf 4362510381) (lf 139104396091565) (lf 10469629980)) (node (lf 10404368998033204142098) (lf 8412670172895966150788) (lf 7986667575) (lf 123157785346106)) (node (lf 1351717) (lf 1744981) (lf 3326241) (lf 125358687682646)) (node (lf 8781505959783715651750) (lf 6778806307) (lf 3391869) (lf 8781505959783715651750)))) (node (node (node (lf 9463472261) (lf 16174817457) (lf 1071984270166769830) (lf 12885426183)) (node (lf 84672462880915) (lf 106115691405495) (lf 140203907735727) (lf 123156845821996)) (node (lf 87971467526284) (lf 12175328519692063703106) (lf 140203773386943) (lf 1597519)) (node (lf 15503581351) (lf 696345) (lf 3227973) (lf 15503581351))) (node (node (lf 1122313) (lf 11437512784544503578646) (lf 132506789404873) (lf 17046757502)) (node (lf 117108525703317) (lf 9371806279240076607646) (lf 9445818464107210014928) (lf 123157382692916)) (node (lf 12819095703) (lf 15906480325) (lf 1157564759124345056) (lf 116561655005256)) (node (lf 1417261) (lf 1826911) (lf 3318163) (lf 1417261))) (node (node (lf 918820095555379332) (lf 12752216234) (lf 68727060930661) (lf 126454038577176)) (node (lf 118208171548823) (lf 55531042021381) (lf 2072789) (lf 126456051843126)) (node (lf 106113677893777) (lf 132506252353741) (lf 3244303) (lf 16912449615)) (node (lf 4228259887) (lf 9371954918371161129118) (lf 3391859) (lf 4228259887))) (node (node (lf 2214731785) (lf 8389140525) (lf 139104127393965) (lf 123155772080156)) (node (lf 120409073885339) (lf 127008023060679) (lf 8389615707) (lf 138550948364346)) (node (lf 10773132750418740527108) (lf 6376054855) (lf 3227943) (lf 138553498501216)) (node (lf 62125695672337) (lf 59930162274341) (lf 3383707) (lf 62125695672337))))) (node (node (node (node (lf 1204357) (lf 132503030849709) (lf 15906676933) (lf 10201653272)) (node (lf 10805715081) (lf 8388976669) (lf 9298240007367613317292) (lf 139648446742556)) (node (lf 1286173) (lf 99135754491495030974873608) (lf 8389501021) (lf 12885549120)) (node (lf 15369347237) (lf 14899929238) (lf 3522869) (lf 139653412798566))) (node (node (lf 11074183301) (lf 3959873587) (lf 62129454243941) (lf 14227767303)) (node (lf 29139004497941) (lf 140200686117039) (lf 9372026984762365821102) (lf 139649520484396)) (node (lf 6375596059) (lf 1794255) (lf 140203706269886) (lf 14362894422)) (node (lf 1368201) (lf 14967070875) (lf 3244363) (lf 1368201))) (node (node (lf 10268844169) (lf 1499317) (lf 16175145161) (lf 102264782405656)) (node (lf 7822230218758660702340) (lf 17248559295) (lf 9445818463007429755056) (lf 139650057355316)) (node (lf 18143888220177) (lf 647239) (lf 3227907) (lf 138551887888456)) (node (lf 95119232770189) (lf 69825364418591) (lf 3424613) (lf 95119232770189))) (node (node (lf 647199) (lf 4362559533) (lf 139104396091627) (lf 98966515908636)) (node (lf 7895918115861830975622) (lf 117111478853765) (lf 1040503) (lf 12482797626)) (node (lf 123708011454609) (lf 132505178546321) (lf 3277079) (lf 123159530176596)) (node (lf 16040468655) (lf 123709957996704) (lf 3449251) (lf 16040468655)))) (node (node (node (lf 1335431) (lf 12953460909) (lf 108203214782563847118798918) (lf 11543830572)) (node (lf 14027202705) (lf 69823350956087) (lf 62129856897071) (lf 105564659515436)) (node (lf 88521223397525) (lf 1044945627757707400) (lf 69826438225983) (lf 123158187999296)) (node (lf 56628540137507) (lf 712789) (lf 3244349) (lf 56628540137507))) (node (node (lf 188423) (lf 3557072917) (lf 7047274569) (lf 15033491552)) (node (lf 46732801187861) (lf 140200551866551) (lf 13577312605488510992464) (lf 12080144436)) (node (lf 86441664369572614550798358) (lf 1053962173398220994) (lf 141304358904033) (lf 15436636262)) (node (lf 102816082665643) (lf 51133398294557) (lf 3260753) (lf 102816082665643))) (node (node (lf 86321394720901) (lf 12953493657) (lf 16040960235) (lf 109961363914776)) (node (lf 47832447000599) (lf 680003) (lf 1007715) (lf 109963377180726)) (node (lf 106113677910173) (lf 1695943) (lf 3293443) (lf 14362992726)) (node (lf 130303739076749) (lf 123710025195679) (lf 3391851) (lf 130303739076749))) (node (node (lf 1433745) (lf 8389091381) (lf 139104396091621) (lf 10469531676)) (node (lf 10330320810210796666888) (lf 8412670172896167502018) (lf 8523800679) (lf 13893058618)) (node (lf 11476967587) (lf 6107603027) (lf 3178785) (lf 138552693194836)) (node (lf 12819226791) (lf 140752589553824) (lf 3187075) (lf 12819226791)))) (node (node (node (lf 873787397950718084) (lf 132504104607917) (lf 131407143297191) (lf 12214919222)) (node (lf 10134659219) (lf 69823216705583) (lf 140203907735787) (lf 13892943916)) (node (lf 87971467575444) (lf 745551) (lf 14093884496544365527102) (lf 138551351017536)) (node (lf 11745419427) (lf 712729) (lf 3522881) (lf 11745419427))) (node (node (lf 1237127) (lf 34638307581975) (lf 132506789404901) (lf 16107233392)) (node (lf 117108525670547) (lf 140200551833759) (lf 132507192107217) (lf 13893009460)) (node (lf 10671579287) (lf 7315628109) (lf 141304224686273) (lf 17047249022)) (node (lf 129205167022243) (lf 68725718556749) (lf 3277149) (lf 129205167022243))) (node (node (lf 95118293049477) (lf 1531963) (lf 1941613) (lf 117657945423896)) (node (lf 84023517438318590189256710) (lf 1613893) (lf 811059) (lf 117659958689846)) (node (lf 88521223381137) (lf 101553310987325458780586000) (lf 3547567) (lf 15436734566)) (node (lf 1062944631225090188) (lf 140202699612375) (lf 3457393) (lf 1062944631225090188))) (node (node (lf 1695919) (lf 4362510365) (lf 132507057627309) (lf 13892812828)) (node (lf 102815008792731) (lf 1630279) (lf 25233899624) (lf 125356808634426)) (node (lf 55528894275619) (lf 12544200348022960848916) (lf 3227941) (lf 126458199326806)) (node (lf 1450033) (lf 1876069) (lf 3416479) (lf 1450033)))) (node (node (node (lf 10000343173) (lf 16174686353) (lf 127558852591782) (lf 12886007872)) (node (lf 1220629) (lf 106115691405487) (lf 140203773485287) (lf 125355869110316)) (node (lf 2214846487) (lf 1695949) (lf 140754603065566) (lf 1695939)) (node (lf 15503646887) (lf 794697) (lf 3227975) (lf 15503646887))) (node (node (lf 9731907717) (lf 11437512780695877238806) (lf 16175145191) (lf 85772107743256)) (node (lf 117110136316053) (lf 1581121) (lf 9445818464107210014896) (lf 125356405981236)) (node (lf 14966579351) (lf 13758931085) (lf 1157564759124345024) (lf 117661166649416)) (node (lf 3288703013) (lf 69825498701915) (lf 3342687) (lf 3288703013))) (node (node (lf 385041) (lf 12752216218) (lf 62129722662989) (lf 131951596797976)) (node (lf 118209782161559) (lf 97926090784102505085681668) (lf 2072757) (lf 131953610063926)) (node (lf 123705863938193) (lf 123709085556881) (lf 3260687) (lf 16913129596)) (node (lf 4228243495) (lf 1843297) (lf 3252619) (lf 4228243495))) (node (node (lf 5436088337) (lf 8389140509) (lf 9298240007368016167116) (lf 125354795368476)) (node (lf 102815008776339) (lf 7896134315035445444742) (lf 8523833451) (lf 139650460008506)) (node (lf 11611185315) (lf 52232641372183) (lf 3309863) (lf 139653010145376)) (node (lf 62126769446929) (lf 13134568226422340206660) (lf 3408255) (lf 62126769446929))))))
set_option maxRecDepth 524288 in
private def p2479771 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c2438185e10bfa17ec1f483bd0282216438c82b1079a01e443280b110ad22a61de8382914f0e3c1ce8656914b00dc01c824491470e7432448a1893a130a44fc0df070922760d9825c9137125c290479b89f2209c3cd85089133061c32d48978362005a44ac28504de19aa3d0c2a30a4917be1cd86ea8aeb0e6c3674551863a15442ba45598ab201aa2b7c39b0f4115662ac85ef0add224e1ce864091230e74142863e911f0e74322488d873a09bc323488b873a194a444c0dd07a60e121f6c351069a0fb21c5c2fd0715157e2e8855e8dc7139c371488787320e7432c486d873221b2442c80d03a9220e27584ed0dad1eb61b387ac9103014c08a42f585a60bd243fc38f0d3521f615182c890f700dc01a860b100e181a43cc0db070d21de0c384088b6f139c2db47bb89121eea43ac4ed0db9082610d8208856f0ad415b8078808f011c04848738736193a438c39b0e0921be1a9834d098921b61c7877290d700dc01d838c90d303241de838690cf114c0dc486580a6218c00b803f030a02440e8835f03660cba431c17f03620742430c1b102e5217e0ba817f030a1fc400b809f10bb03ec08b485b833a126c20d485989f2145242bc05302ae04722a1c5ef0a86000a2cec5df0b3921560ed84b090a7126420c485184f21c622d5c5ab0639213e111823e909b02e40588016908701341874549819a032c2a4458385b2210a27ac0cf09ea08f22b4c215040a01e2100c2010b0601aa2abc5570ad1156e2ad806a90970fc4207413b82760412424c4ed09ed211e1ce82510cc5211623e88408dc713b437145a78b4e0c72421c3f107fd20fe04d883e8f0f0e643bf45b789d21e1a2d4c5b70a9b0c742a685a89083016c0ec483f826e04120ebc1b303ad10e617e8439083d20d60178031047d20c609a8823811601e20c0c18b0302005a203c823080e19cc219867f073620be2708678880f208c417867d084a19dc3388407106219ec17e88350d060d8c1858311107a20fc1978495083120fe1708679073a013431f483d87960e0a41ac2fd084a19dc30584310cfe107c0ce84e10cf20e7431f804d06220d9403c83d3070520c61c78679106a1a0c2188830906b19f41cb863f06c60e3c33c883d106a19b241ec53b02ca0fba41cc4f9100520d626e84e5106a1a12203c67d084a19dc338860b0d0210b421486830cfe0d8c203867b06060e3c18582e50cf1101e2168683085219fc2708679073a18fc212867d06c6013418986770c16136c27184070d0a199c41f83d3107220f41f7483f86c60e1c07883ed107b14ec41dc2790cd920e61f18163098e082e1058078906f094441ac2790ccd20ce0cf841e905f208c1cf867307320e841c986790c7e19ec4178681085220c6270867e905f1094338860b05fa1fcc06d882b002e066420f482b80860b9c18748239056208c33e482b905613da416c447098d0886110820d00f120ae413868709d213ac27686810cf619a41e8882b0c7e037c1c3482b874619cc414c2fd0705209e27384f683cf022c0f380789047208c412c3a10c7d208e27b84e909d613b41cf86810cf619a433980df0fe514661f884008a2f0c0c22082fe899314642648516904313342698514903f127410584c4903b05640ad870e903713c414a823c855b206403c80f7055a097a40cc1af103120360d7880c8b4b169418e48198556097240bc27d0d392056129861e90270ac4159807890230e64387480f87a2148a406c0f700f1202e12586a8901306c4131480782b603ca2a8c5510b550a8614f82a08ff7097c13181330ff5201610180788bcf056c2f3480389ba1a12400c27504ca1a323e6c2a7055201e22e5c7cd0b951ffe13c86608ffb09d413c86a48ff707ac03c47f988ae13023fbc21308ea131a3fac38f0d751fce17e83888aa7154c201419782fe080c0cb81aa8b0b13b4111858504611fc6111823088070fc421484028fdf13a437445e58bca005a02ec1d103a60d0402e42a1854201e23f6c1e5026601e23f5c34d069e0c42104c20900f117162fb85c48fd30e6435c45e585a60b5418745538b8a154c2f187dc8aab15542f284f68fcf10c427b456b8be215aa3f2c7e5041e084c38a47e58d1e087435147af8f5e17123f1c187088a06aa3f0c2530d1d1f7e12987108fbb10a427b47238e46005a3edc36306211f6612886be8dd310b427b45e786c60fba2e3c5e70b8d186e374861b002d1f5e12887d584a61ab23e9c4df09ca1dba3e8c24d0c851f3e09d81028f9b17f42e947cb852a14523e4c06b063a156c3e3c5f10b491f162e987c38bfa17ea3e0c5e70bc91efe21d841a8f7b04dc04d80e48f770ef428847b98c02162e2f3858a8f6f04e41d447b58aae161a3d2c7a50e8e094c382825104f21aca3d9c5db09b11ec607b825e8ac701ac2a885628b0b16143d7c5530bc613da3d6c05301211eae10b82c88f53178427b47a783b207540b781ba8beb17dc2fa47a58a3e126426e873d0c421cec38d8301071e0e0c39f47a38bfa172a3d0c3990e811e7e2fe85888a93000c03585450be2156a2a3c0030a92151a2cbc5570b2d16d62fb85b48f3b000c18e85470bbe169a3cdc5f50bee178a2c1c5590bde160a3ccc25b03a91e5e0af815100f1123e0c8848f08211e561c983a10cad1e4e3b283930ecd1e4636e842d0dbd1e3e36d84310dbd) (ReplayFast.packedGroup 6 0x169a408c48d09de1442063c099018d203622c83f30801201624584590961183e005860e8e6b1c2439a45cd8016173239bc6b70e6d1fe636980150016004c2ef47ed8a061f723f1c51f03e6148a3eec4ef091a144a30dc00b0c351ee609c814107511e5623a850a8ee71a5c35184730b67002c2d947418026170239bc0150026002c2ec4735802a004c00585dc8e631ee4289472f877a0bdc1c245b3802600542d9461b802a004c30d45cd802a004c2e6460f802a183a396c4f104751ca624f841881d704dc04d80ea8e4f014c0e8472385da00a423f81d88e3f2274009471d8ea20e8432946918d221d4238dc73b073e1d42381c09904bd1b662f883970ba11b3636c83a10c891ac63ca8773072e1962348c3930e9d19c636783a30c891936326865907461d02326c3a10c6f0e7c32746358396072401546338656097a10ac03f0121081610282150c51036606c80ff013918a6150807901ee0982312c2230479188e111823a8657040419546218e9606c40d9800b0c1f004c2eb460b8e1206cc0058709036206cc00985dc802f18dc00b45fd8c5e17f22fbc63b0bed17c630385f08bbf185c2ef45dd8c3e17722ecc6130bb1175e31487228ba318b42eb45cf8c6a17422e6c60b0b9d170631985cc8b7b18f42e045b38c1e16f22d7c6210b65145e1a785168b4b188c2d242d580760b52181c34f06050c061a78300865f18942d742fb868e0b3417d4015802a0cba005c00b065d004e009832e802f1cc400b45fd8e52005a2fbc735002d17c632680168bbf1b3400b45dd8e06005a2ecc6b1002d175e39380168ba31cbc00b45cf8ce2005a2e6c72d002d170639b80168b7b1a4400b45b38e36005a2d7c71f002d169638e801686570cac00b42d585aa005a190c321002d0b4e169801680d716f403540038b7a000a2d0c5bd0b41152e2e8854a8b4717442d742cf8bbe0b3a2bec5df0af915de2ef85768b3f177c2cf456d8be2169228dc5f10a3513662fb84d88abb17dc2ae40958bee02522b2c5c10b4515862ec85d6889b17f4226412f8bfa04ba26cc5dd09b111362e6844c8abb173c22642cf8b660b3a097c56d025d02562b2809480d71584035454f8aba01aa001c54f0005152e2a580028a9300bc2a447c789d21f72247c4f3091d1ef621d887683af11b40eb45198852146228bc2d50a2d0dce113881a832700c40c9419580620652167c2cf06e50f261a483c885bf0b2c16f42fb80660bea1abc34506ad035e01780d68f6710fc42d4793855e149a0f3c35303cd12961a8883085e30b4c178436b869a0daa073c03701cd03ae01b80ea81cb00dc07240e9806e03a20d1c353094900e601c81a28bf721b43c943dd86a20f72177c2d305dd0bce16982f2894f0d4c253430385aa0c0a254c35309510c0616a83008be707b443345db806e1ef22ccc351069a176a2c6c53310f9162624683f1082104f62c6813d1121161e17e84188abf0bf442141978abe01aa09ec197049204f20cbc1970b1a222a0cbc1970b1a223218ec31d0f8e16e22a2c0cf0de5146e2a28002832f17ec2c6813d06ea08b42c482c90a6614ec37185990b0e1b340cb851b030a05fc0e3801701f609822ccc37509ee0e74326865f032e10c444c4587845a0dd409e858d0b1217b42cc85870be6004c00580c7023a045c02980f700f21eb60d7825c8bf7163444345f3845a217c0cb45898b120a822edc3e70ea11636129813c876317f42c6436d81161fb209ec13d1145065e1d8836d032d162602988650a37047408c802701f6031a09ec24b027a0a14336413d827a228a0cbc197023a04640e880fd01f61144063832f003e0cec04843b183a607640d88057002e060607d825e827b04f40c088aa843317f43d941818e12187c0c083b10432022c0a688048763070c12e42198c3e1c0c28d811c840f08641038078830322ac0c083991039060630f87090e06060428d8857023a073c1d8451b816202e400b840d836209720c0c181081a146c0e3825c8a37221408c440d80a6215c0ea80b10172225a1d8c181032e0db60e5825c832f046440681d08303076402981d903a6015c0d781b100f2005c07b80b101b2027209ec18103ca065c15c8141027a0e3c1c3870c832f079430f8709032e0bfe1088078832f04cc09c81190386098a0c0c8ab0d961f8c30f87090a0a06040ad8157102615020c0c1970d961f8c30f87090e06204417f852f10261c54029885710ca027c058817503021614218871085ff0a2c36584ed0a0a1c6429f84f907361c141b1836d077a050428a82bb0bf607cc2fe85e10be613dc28484250ff1065e45583b1103a1c3c36587e309da187c38487030a0a0bfc27b839b071e1094382870d081a065c29f440d8a36204c1b283e6832f01341b1836d0f5a0c440a0838100f2201c0cb884c85ff0ec440e870f0fc60a2c11184ed0c3e1c2428285e10bda17f42cc85890bb617ec2c3823b047a22b406488130e3214fc27c88590a260ef417f836d86c60f9a17fc3870912063430f87090e061c3417f836d09b21034389843f083922be3e185e0915b014c42b8865013e05d43f847e389da20441ef87e2915709bc37248658232096c0e847e3903a1f8c13788650dc91f8e30f870909ee0e6c1f483ef0e0a0504026836306ca1c5403c843103de1f8c3884865903a1c3c14584ed0c3e)) (q (ReplayFast.packedGroup 6 0x58438d47a186a20d4c3d047938456032c11f458b86a20d4c3c987630b16214e12487088b171d542778425086f111c39d84f70bc61714215890e87c31d6c3ab84370eaa0f8421f841d833e107221bc32908e210dc0b8841c87c31b4c276875f0eae1d6c4548457069e0ca41a8831f07ee12140d881c5039610fc1f085f90f8213dc219873b0fd60134329839707061d3a1f0c43f06a60d3426288530ec613e420e818d064e0ca418f850907c20a3c384853b0ea20e641da874b02b317342c581590e39162e08c811d01f6030c19743e189f214241938329063e0f843a8853b0e1209fc2e6890d0b1617843cf823901920d3c1a6835107ce0e140ad874f019e194a09bc74b073604da2c5c3f7109210cc09bc1370e750f8627683990e960f84311890a87c3162c30083e110b1214e1a78852921f1d2c486c2791217139435b48fb864e0ca41a68351063e0b241f5825b0ea2046447d4159864e0ca418f816502b21d4447dc3b50b9922a63af86ef115223ec38449098eae23f621f841c91f723ec12686b691f709bc3af48a984d21bba296c52d0a4921a61cc874a899b14b44724427885a13a43d78426848303dc08c42398482133411c44cb89ae132c11d48618f461f0c45f881105ee22a23ccc8690a291c9e13c86ca85ff066443041cf839e10320f7c1d503a2115c0ba8400839f003c0e7872706da079408c813905fd073e0d8800f0f32016c02980150542204c1318139055a0aec0f781f3039e1152393c1b1001e05fc393826303de04e403c48d78d861f74360486388ba1012404c2950e591e6607e880888ef0a7c1304217898a0cec25f4113822605640b086cc82270afc46b82170c361b84484847711fa185c09e86d50f32016c02b811311f6045a089c057016e044c2ef81b104c11e6608e80c3016e218c2ef44779212235c10b86170da60a8402981190f3203f423b84690ff1242636488d70c361b84126826f0d5123ee07e88fb0ff1235e12688d6920f0a2c42c48d78d52235c37082830d15241637184f6920703f408c490188ce142a47fc05703b106d614f81b504b923f612686a891f7060412e81b70bbd23e60d781d091d303f412f48e788a20972027c15d009e047246bc4dd0daa0e7412986448ab315640a5486182fe21822d3c4f10b4d234e131814111d1233623b846910bd230607e811a892b06cc234849508a91c8e07e83a8878f0b341e342eb85d61c8a1e0c2cd078118ce10988cc890f0034319441d869e0d4c20e448189020c9424343c786920f1a391c0250e45150e1a588c087830d241e041bb8596150a004c0090375226633a88988b0711dc469442b8856160a09bc1370fd5210e29888e68ee7216c3b940c5887a235a05ac0c5016902ee05d884290b711b442d461b8a6e1e522d9c6970b650366377861a816702cc06c45178076145a181c03b06050c0601d830091ef047408b805701f616f20e4c76300160722474c1eb057522f60d982628687084c26041c98ec6005400985bc83730ce41b5405188da142a014c051005207241a1416f853e098c0b781b88c6704040088007065a18cc47482628b3f115c45e43c187820efc2cf48f5818602dc2ec442782f2118421348f381f6046a478c6610c8609e432448ef89f214422e5c5cb095d039e07386c504d61a92073c26f04e21a2204dc09b01cd23b617e85870f760e0a17ac33d05e923ae38881fb0d3d23a60f581b891cf0a9c24e8520884f0fc421384008b1313bc2c448e586a60d4428f44a9889e12a2471c3910e1904de18f834d069e238418540e7826e039a470c02105e9237e14282770e2d173633b85cc904704c4411442188820bf421041ef83d607bc0b948dd81320ea226ac4d507fd166e2cd82850df9166e2cd8647073a1374378459b84ee094c37245438a86166c16f48db89460a9c29048d98496191a3fbc5350fed151e0bb8546919f057446748d7892a161a46ac4950835234e109884091a310e437948cf829e01e2466c471030e1ef40ec802509c20cfc17848cb849a1aaa464c6eb0746191a07cc0f90751231e09f80e48e6313c420f8419031a12243988622918b171445e48c385b21baa460c49109161f220ddc18500ae07640e88451037522fe21384ef091a212a2c4c4270b1122f616b83fe812f0e241c1813f012e039240dc7dd099e103a148c29103f20b0a22cc459103522ee06483848b97172c20748b98f46104a0f4c27904d21aaa0b8c1e902e122de0bd8230916b060420685f682e305c40dc420b843e082a2d3c223051e08f22cfc2fb0b3e169a459c2290456146a458c3d107051f1628887c5095d02d606080b50bad22b61f983fe8527089c06682929157125c28f48998c1219bc3e44897842e04f21e3c5a70b3e1f241e382fa912309a413786ac911b0a542894259852a0962442c1f7096121de1d1873c8b53122c28943bb8b520eea231c3b708c61422395c345069612ba318c7530e5618c43e4486d844e08f2433c05700550a4e149823c90cb117c2b6485f8ebe005400580130bed1d061de835507cd183e3a5860e88f311e43a0485b88ea11f442d447988de11e442dc75b002a002c00980168e831e043aa8473002a002c3a0484d85360a642ad4843816a03042f848318b720f22090c1210246145240ec34b0692144214bc503052e1244289481b88be) (ReplayFast.packedGroup 6 0x31a348c63d0e3209dc13a82650d0e1a9c37f82ff0542057c1088053023203f407d85bd030a08540eb835f039119de13286fc8ca71c2c326c2790edd18a638582650de1171e372826d0cd9026e275809b0e191666064872e8af313a42758776897713a425d84ed01da1b342bc80ed00ba193204dc4eb09d2220c3bb819f0135162e2c5878108661d122c5c43508621d0a2bcc0ed0d61026e13286f3055e097c04d82448ad30bf4458453d84da1a12296c00b002600542e844cd8026002c00a85fc89770e843bd448580260054169447985ce0de220ec0150b5d0e4601b803b07110db610882a08413231c1c14007800e08220e7c007039d0d460038822869f001c467420b800e082a005c0070015004e0038012869b001c38f4343800e15a2102c00704090cbe0038628802b001c00a4327800e0db215bc007056d0c36003881285eb001c3e64207800e081a110c00704410ab600387fa8543001c15641a5800e0a8203cc00700f105ce003879682b31e1413c8712826f1c9c37040e58d4e0a0c3c640df80b60744013811c80ef1ff438b82830d1d01d646f883b0d0901c6428878c804306140d58021003e0de202ec44105fa20ca00ec2e905a5001e00380710ebe05cc27384ed0ec61b4c295805c800f01d43a5888b00ea1d2c003839b0e75001e03a874b003a001c24284450eaa0fb4369838f061901d600e80710ebe0cbc03b852b0ec601d44134077869a0d441f2401d803a1adc03884df0ebd01d6003843109c21d5200ec0710ebe137400e870904ee19dc3a5839d07321664329815b0ea10076038875f003a13343b1401d81ca0a2c2f087c3000e01dc03a850d003a1d3c09b86ef057a1fb43ab841d034a110406f8326826f039400e874f049a1adc14585e10f3e0d3c1a8829d0da622ec312401d826e00741cb8652803b01c400e875e826f0dec34840e584a603943778249026e176c12f41378ca606940ac40e584921b4c2f0879f00e21d7c1a78351044e0d0c129865309ea08f445d874e803b14e400e407185ea1d8c0728709069e0cbc2998071026d0bd600384ab0a1a14141c8853d01ca1c241a6835105ea1adc142867702c20f9a21bc20f02790e46038874f069e0d441c142f581ca0bd2119c7c1104d01c61bd80e500e21c22074c0030af205f2072c07504d209e413f86ef0d6e19dc486874b0466091c128865301d203940d2839081d30d3c03a835101f602741c180e887db10c4424439187221d3a060c0c1071b015c08d430d861a1d3a1a9c2db07fd05be0b7825e86870d441a9828b052a14b43b1431f80ae02e408e430d869e0d4444f4007871a1c7418f875f06a60d34003875b061a12f429d870906860fb21c6c31f0ebe0c341c68353069a001c3ad84bd0a761c24260821307db09f434b438d861a21ba197c34f06a20cba1a1c75b061a001c1a6835306850cbe1c18690863f0c343ad8353069a001c43484bc861b0c343af831f000e1d6c194c5350a15017602e871c861b0c3419482790d6d0c7e18f875a86531d6c22385c6864f162c39d431f888e1c6a186c0070eb60d341a98709088e0874261853b0e3507160c288fe8353061401181d8834f089c40441a5869e0d441c6405d869e0d4402e417389ce23943b1413791621d3a038c3970d220074329405d913e1a4200ec16507d9001e3ad81a9064e216c4668007034a1b4c238875511fa1d5c274821308ae0d341a98443003a1314223873b00ba1c24129858a80bb1d6c1098353069a10dc262401d826e1d6c0d4821302ea0744003832710b623340388329063e12ec0d5801d00ba0c3435b824d0e1209a406c826301f605cc19741a58f4209e442940078eb606943ad81a908e20c9c42d88cd026e12ec18686b7000e178c0e2875509ee10cc39d81a70fd50c363ad84bb03520c9c42d88cd0f5e14ec23c41c589d213b40e240078b8a12ec2388213000e1bbc13482f5849a1c22003c183064e01d403881d105ea0174003810304c50bd63aa8457069e0d3427280570e960bd413180fb065e06640d38757061a10ac39d447984f21c220d4c75b0d2e06a4396870908f209d435b486f890a1c6a23cc75b035212ec23c875f10d314d43d7c71b0e3a121602687ea88f312ec194831f0a0a121423c85c78b8e1cea23cc34f069a1fac0268653073a11e2396c53b0ea20e841298652838b1d5c0cf86d2835307143ad81a58352069443743e184460a3c39641c58d2e0f843af81c5049a0a0c35b44798e960b9418543e18eb623f43ab832706520f8423c47a1848e1ada221c429088517e628682ba826f1d6c1938329026e216c3b9847902e20f8448445c784a2162e1d1865288871ebc28c43e188ae13a421484f70bc6171428c817909be1ada0acc3970e9d04de3ad8329063e1d7c09b8697090a05640e2c27d0e1105660ac8443043a21ba0acc53b0ea21384434413787c21d6c454875f08ae0c9c194831f036207140e584710eaa0fc42c5886f026e14c429d87630ea213e421483990e96139435b85c70bf2142414281588b8f0d3c1a685c707fe0b5c185871a826f1d7c384890d08e204da2c5c75f0eb611c43aa88a907c2115c2c586d30f421c2421bc4f3084a10dc3ad47a188ae071423884bb0b161b4c279842503960c9c194831f0f421d8c27c8447049a1adc27b85e30bea142414288fb0b9a))) (q (q (ReplayFast.packedGroup 6 0x1046026843905fa0c440ce88890821208e05d82510cc1206e246842d09ee17843cf87c30ea2144c26484d3077a08f41bf87270ef1204e264875109a6140411e837f07911fee330828f04961b8205dc0bb0ff609e436147fb817609443fd474587361d123fdc39d0cbd02ee13c80ba8cef0e3c1e440bb873a02ec33b8709857e094419c467785e209fc13e82510997199c344815b039e19dc3f540bb8176118e134864681771fec32180bb0862138c32d40bb84fe18fc32186510c960bc427c84f70bc2178c3cf87c30b8a17d43ee851304fa118c32e84890922190440481cf0c8a02ec271865b08ba1e6c1d684cb05b2193c220887b083606740b983bf8e120efa3fdc28f0ff6203e1258809848e190a3fdc7570c8901f60e787fa805b00b403e480188f611ac39b47278f3e1d44393823c89970ffc45683f509961ffe2b6857b03291076009800b08390fee1fd83768ff7045c08e80fb00ae005a168c2cb05a20ffa3f5c1cf023a045c02b80fb0bb1135626a83768cef02c433b47db888e1f6a166c2cd05a2103a3e6c38f0ef110461b2807885e3143415f809b110d009601282f080bb017432741df83be10423d7c47d0e691e5e1b882188af311b40d981d2877f1ac408e80570be10cde28083bf0a290cd619a833685c70e842bc409b81361e5c04d82e300e11e661cc87708f2f094436342e381360b8c3c3c4dd0ee10b8e04d8786813b0134171802a8137026c04e870f0efa09e436e4751891a1e8c3e1881a8e9705fc0cc81aa813b137404d809d0dbb094435e409d81361c3c04e856f84ca1bd2266c18d0871027604d809d0e1e133413b867c899b026c387824b099a09d434e44cd809a0aec0e7849f0bfa061402b81d700560b8c46084cc813b026c2b7876681370944125809d0d96026c356879707261d4438686dd052a1b941cf870500ee01d4026874b030a0b9c43346dd8e1a1c5c27c81e909c21d3c38885e109ee1094214871305fa1cc20f4c39f0e0902761288797013a1b7413c83930ef1027604d87970f321b1413f8667017a07a42b4809d039e1764020818500ae00ac17387a1873e1aca3ccc09b0f2e09e403a8077011202f40e7809d0bee01040c2805700560b9c1cf87468f2f137404dc09b07321c2c3b782790bf7094435c409b84a20e6438586b904ee0e6435c86790c520e6435c839f0e7a17ec385871d0f2e01340e785d70136061402b802b03ae0b8c307818b81fa062a3cbc2750d311dde214884a8ec7073c15d85d88ebf0d2c1a484c88eb701040c281aa8eaf09443544755840623e23a8c0bd00e91d3e3cf87c30f3218923a5c71d039e1772081c25d0206098a39dc4db0d3d0e363f982fd0719150e26485150a02150a081c13902051cbe233860e857702c407d818104c606bc15d81168e5b03ec45e80128e5303f4005472785ee22ea38fc7c30f3e0bf41c5838d819208e411e818d09a6144c2448422831702e41c640438086062a38ec0b101391c6e017803104711c2607b811685e70094179439181720e4204ec0db01390aee09982ba866f0cdc202455980fe1562377c69f05b21a4a371c28f051a1b22201c2d90805145e0c285bc83170ba40c585168da7111c36946dd87261aea369c36706210be607b82f88d9b1aec13b867a893f02e405885fc829b053424f46b7831a22e217cc14d022901f603e855880930be43394035806a0122358c00d01f6220403c469788e61cda348c2770cc919de05c85d88b4316842bf467180ae175a2e3c0bd013515a63fe86c504fa1a22133c8010d56099c344405980b2047219cc1e901121b1209bc0b1017217da04dc0b10172175a004c09b09d213b436e80090496197204dc4ed0012026c322825309da026c2b488830012191419c86cf0b8e026c27684dd026d171e1cd86d48137092c124800906da00240cf85c70136193c329c4dd0736195204ec0fb0139171e27580090496195a2a8c5510a450ce617e804d0882157c394831106721fe41eb83828b6f0e7c39e4579910e195225dc00b002a12ea2b4c4e70012198c12586e28aa30f6c03c452787ae147a28bc0b910cd007621d82fd009a10e43f9830f0332036c00e44bb802617c224fc15700f110562a8814a8093012403c4391816217721b6c7ff0c910d7e1eb85228013002427484ed06be092436e435f89da00241af84bb01da0db412485690ce10db6124888286bf002412486e2856b108c28b841a84870e8c3a340e3873a21da04dc44105fa107a01fc39d0ec90026004803f09d221d201fc0090b6e15e425d84e90e260564132852b0df20abc4074009801200fc2768136807f002437184bb01da14ac276809b0d960f4413b827504ca147c334868b0d92127c285847d0e461fe2004c4bb09ce03b400480710136022415788a5007d02261168089112209e437240898cee1c5a01fc07500ee022432983d1045a149c24f84a302e600fc4488279027a0db4372403f80ee01d438b82650dfa22d4150825f00ae00fc10880fd01220d7c42f408987220f441c1819f070e038407180890486149a044c4a3082a01e40b9821107ce008404482d502fe06aa004c4bb09ce03b411686910a56026c1e884dd101e147c157849f0932023c43582b5055e14ac00482b6811f171c13b82650cd500260b9850b09b60fac1af808f010a120c08e81190012) (ReplayFast.packedGroup 6 0x12b435084210f7e1bbc1ff88ea8217209c2f0879f0c461f0c3af871b000101760ad8251021500b625585a705420bc41ef8063023e051409088270bc21f0c2f485610f3e0b0c083802d00be12440a584b1096615cc19985a307360d5a016c4ab05420bc41ef80630a1a169c01988270bd215842f087a30f86017408f879f020e1d7c38d85eb0aca01ac0ad82bf0ab200b4259848909b6137c085862307c203240c681490576073c0b582d50846173a0b5c0410172201a0a4c6a1056a108c21082f70d261bbc1834121904e17843cf871b0bd215843e181fb04ea0b0c0a48121092212c20a4c46109b6137c35f41458956169c031814508621b3a0a2c11f05e212ac2d382a100c6101c2f0879f00d6094433383e10c460f7c0a281ff03f21b3c0c684070bc617142f087c30c1219d4000812b01aa1454264867b099e122424684ad0d020ffc21082d90ce500063e18000828b047c17884ab0b4e0a8403184070bc21e7c03582510cce0f840c685e90ac21f0c337867507be0b0c08384db0cfe20140a283df080e17a42b085e10f461f0c02e868109b619fc3cf81070bd6159430486750ab200b4259848908460ad417b82fd0ce60b64183412784a2199a035c11f0956169c03585950f820fb436b406b823e0bc425585a705420f7c26d865b07da10c42f085e30f3e1f0c2e284df0c86188c1f0818d024e07fc0fc806b0256035428a84c90cae133c244848d095a19741ff842105b2193a035c7c308621944302800180d6158c0cb857f0b7e159c0b9819500020e3c06b4127823e0bc425585a70542018c26d865b07da17843cf84df0c860f840c685e90ac21f0c3d184310c9619441ef82c3100a041c02e865d024e051602f84910296144c2588571025f140443241278c0a15640c984b2824b09d41664121904e17842f4879f0ac2041c2ac84b4823f1434178803300c60afc334864502b61d5c13a868b0576073c3c7408f811e199a086c2bb039e136c18f85c08217199c344876301721faa083c11f0242134c11e406389560a842d380630b2616543cf87c30f820e3c27b839b085a028c26f827701d31aec359838d0d81028e01984ab014502b63e1879f024e0494410823c80c709dc03140a388221912031c4ab0b4e018c30087c109ee10c411786d680c700cc25582a105f6018c16181490215018e13d84ab0b4e07e40fb822f00c6209c2f085e30f3e171418d8107014602b412886a90d5e04344108515099208ec26784ad080205ac074410d8256043411e845f05b6135c1ff41078956169c18d822f104e17843cf81f7058207e408382290772042412886a90d5e043441084c9025e08ec244848d01aa0634360839b028a1b32114c4ab0b4e08bc1c788270bc617142da85e10f3e07e411882510d521abc366810d1042132411d8489091a06341cd86c1028b1084359410d8ebe0f14095823d0472134c11485130fba122c3ff410b85f600cc17883df09560a842d382c3021604340a2822f104e0e3c16e85e30bd212442da856105950b7616e831b84a2185a16ec8270bd215842f185c50b6a17843cf838f0ebe08c43ab82510e361abc2ad85630a8616fc2d882dc85971d7c2648513096212cc26884ff0a020ccc1bb83c905960c7216ec5c50b6a08c41e4831b06de14041cd837706ae0b7425a88b307f2136217dc4ab0b4e0b3626f864284630b6c22f84d4845f094403f41f78956169c0fc81ff05e21d5c128807f0d5e209c2f085e30f3e171438d84db0d7e07dc28a84c90a86133c256835283ef0ef41ef88270bc21d7c3cf871b0ac616fc0b986c103ee0f0c35d83c70f2107de3af85630b7e19da0b9c79f091a204c3ee41238862136c37b407f8862185a02ec75f091a1f7425984b1059a132427f8501066601fc09184148067092c019864704ca2022019c4ab0b4e00cc21886d6806712ac2d3871d0c7e0bc411a82a10a1a209c123805d0bc217b432181f703fe07e40fd87c30f6a190440c84db0cb600cc32e819f045e05cc2698231114e0e6c0ba864f0af2129c210422f8a26064e244819282e7027c1df887b02e5064e1cd864f0842229a019c8270bc617142f687b50bc21f0c3d1848d07e21f743a08589099213fc2808193045e1004201845f0065064e269823102ee0df41cd81930b420bea1dfc1cf077d157e220855e8e9f0cec285472789de1c9a38fc0090e9d0f1e278871e806700cc1e34559868a15623a8c5350f291d0627787508da7073c47b444389d2110a312c04b0da5188e00486248b2f002431142e387be0b8a19cc2bf06710bce23a88cc82870cfc179405d89ee17b42cb85e90ac217843e182f10586050c3a0865d073601744534741891a12cc3a084c88f230e6c359461789b61afa150c2f105160a34147861705421914364866902b60944354879104ea1a2a3c8c181081a1e3e18f85de85430a3446c86170542169a36bc4db0cb50a86145880f04ea092c31f8641030223a4206889d0be212ec002818508fa0a8410888408d9f136c33f4617851e1c74322843584a209dc35444118c2e0bc427b838f084a10d43c787910dae1044367471d84ee203a2d3c39d017702ec3c482f1057e19843fd88230d8a1ff403a8089039e092c370881b0f0a1f3409b815b10661c742f085f70f3e01042d380c901e520ce31d84f707da109421a87830e8e)) (q (ReplayFast.packedGroup 6 0x4a61d3813a81b7036c1c440d7847e08ec09480d6863f0b9c1708484863b187c30982790c750c6e18388950a790c1e36282730ccd0bee0c6859685bb0b7434742eb8a06223216ec46d0f5d0b6e27d845b0a110b662ce85ac832f09740cb8520859b0d9c26242cb839e1902161c2650c8d0b06272864282170b0c32182c102150b0e272810b82161952160c2bf09ba0db214fc29f0f590aee0d288e685730d3c0d78476854310c443141b7836e097214bc3a10c910a4600487e6851b0c8c196848284f70e5c386412b8256188a133c083055908e61cb8778845f0e5c33d4229872e1d92112c05700560bac0d981d082f705ec2a340f987b203e2103c2650df507fe0ff86910d1107fe13d82750ccd020e08d8083022d07ee42d877308ce1a8a0fcc367105907de11182250d9104ce09982b883af06140eb41a384be03dc12e81af00f223a4179820706c200a4420419788a607b40d1419391d2002a0c1c74d030506461d387ce83071c9431587c882e7114c0b8416b903a13e43ae41498236045c02982ac828b23cc02d872c825f09fc0b94025867e0092092c1cf0b9d048e12886b4821b0e3c1cd873e8217000402f81210cbe02ec237832881770afc27188f080bf048415f805f0caa02ec33c815b04a21ae413a86290d32073c2e38107823a217433840bb80be195413b85fa80bf0484000805f0cb61e0405d867f020e048c3c141078cb609e43ec40bb8002017c3c0865b024209ec34f80bb0ea21e0a05dc2850fb1017e0868001020e048428682bf024a02ec02f810b025e14d4128814504ca05243ca89010a161a343b980fd0e46234c4744149824202ec02f850d000204340838125021604bc29a87950cc9051629a87950d1104be08582bf0d061a8c0ad82510d86099437d82bb039e0522085c2bf037a09d4085853504a2199c133850b120211cc0a2873701fa234c391405f8176041c0928001024209dc13d810b04a21a241cd86b306c6017a085c2510d8502ee0978107024a139c09080bb0306042c342816b02b617842f1879f0b8a06443528213032e1d1c0c98785087e0944362833907c2073c0c6813710ba1d6c2fb41978d4a1a14128804d0d8a0ce431181cf019204dc403419382b610ac201845702ea076402b82510672073c09b885d0bed06460de82510ad1042e13c8251021505ae27b842908661e143a3838f009a05ac3bc418384fe09440b9c2770d8904be083810d024a000409086df086a19a4097814b0ae9049600081210cbe05cc29a8795024a19020b9c66104f2139c13f863f09f2000432f8643030617843e1826904fa05cc42c85130c8e19041de848904260e6c3278363088e130423487230975060e000865f09ce13dc2148433114e197432780c505fa20f425d817384fa19040c185828247052c1cd8742821b092c08680010242197c29a82470c861e5413a8640821b092c33082791011041e086828f020e1b52086c10d051e0a2c090800102461b8c36f853509be1aa413b86690a16240423988e90ff105ae17e87da8247092c091414b8a6a179a0a4c07d0172005a0a2c6c30cce14d428588e912021a5a091c001021a0a3414581210c8e197c26f8643024609dc31f41238a6a142c4748473120212ea086c10d051e048c097c6e104a209e435441238496043615f810d11e10486273850d057e026c1788654823f092c36a410d851e091c322410b8ad206f419c86c504fe132a083c24b0ca903a61ca873c81ab08ec11e8191031e1522051c6a1039e1cb42e7408f88a2098a03fc22709e901ae061811c80cb02dc06185fc80c7050c1bc405f888e1fda019c0b7018617c2016c19f048900061ce84e709560a8401680010b2616543cf87c30f820e3c27b80a307da0e6c216803304a203a41f0818d04ca1be437b88d10dd500ce1cd8647114e196c327865d099a069a000c02d0956169c0358251000201fc1328122800312ac2d382a105e20f7c031802d104e17842f487c30ac21d7c26d800100be01940fc8297052212440a586e70dee144c2588571100a04ba000c2f109560a8401680330b4e0f7c41385e1011e088c3cf86230216136c1f0818d0f861d7c38d85e30b8a099437c86f7020e07fc000812b01aa145426486f3099e1224256842111860ffa083c2f109560a84016803307be018c41385e1011e088c3cf86230216099437c83e1031a1f0c38d85e90ac20b0c08385590966122415a84210bdd042e3e1848d0fda1d04264837f077a1c9c379408f89560a84016803300d6094441385e10f861e7c3558503034e0dcc28a851311ae063406483bd09120e1c15a4033806600b403586c904ca1d5a035c02d0c8e12ac2d3826505990176128808e805b018c01984ab0542169c178850d057e047c035802d0b2616543cf87c30f82101c1c784f707da0e6c26f842d01d2188c06482750e760aec0e784db02d61702016c06b0a1a0bc425585a700660afc0a2815b005a10c402e810d0e75017613a831a805b12ac2d3814505e201ac08f850d054200cc03183df057e209c2f085e30f3e1f0c2e2871b0ebe048401681ff03f2017431183e10192063408582bb039e136c0b585c1000204ac06a8515099217442678489091a12b41ff85cf05b210842d7410b831a209c2f0879f0c46178c2e287c3021604ac06a851509921a6c2678489091a) (ReplayFast.packedGroup 6 0x5960b2806486d30da4032436586ca01921b1c36300c90f4e1e9806487c70f8c03243d587aa01921e7c3cf00c90f361e6806487a30f44032435d86ba01921acc35900c91286297806482b7056c032415f82be019224fc53b00c9126e29a8064893314ac03244958a6601920b0c16100c9114629c8064813714a429a809a885f136c217806507321142248c2530ca110be2488253085d1246328839d08a313743a4442f8e0e10bc076843d89ba017a18ec2fd063910be26e8749071e1d341ab87390ec204841e880a2881f002439583ab8aaa17521abc3a3073619443a482530e0e137413c875c86930d241a5834509f21f12178c45d07e2172a0a5c39f0e7104860a58065081e04841f884e10ea5052e09083f10ea6052c383827906ad052e0a5876102420fc43a982f10d2a0a0c1abc4db0eb90bc63a9820f09b61d74142826f0cea10f4376414b80120484267881d0c021f041f887530dd20d5c3ac41218012052c3a9842902421e8c3d4414b8012052c3ac842d02421e8c2f086e8829700241ab85e10f46048421787390756052c1788650881f0e643a4435786ae0eae032839909c21d221abc2f10ca200240a58739085e13da0a5c14b04a61c1a0a5c27904ee1d740a5867485e313841ce874882430d1c1a5840e81370bc403283a10012026c331812106ae1374330435784f20bc6004809b052e0192102c20503a10b7e0a7834f068623e2101c211040601e2032c3570e1e11441788065050a19f204bc2fd012d01961ab870f09221bd416f824d00ca1af216fc2df039e0d3c15c80fb02220eac2fe406585e20b7c0e7870f041e04f43b3806510ba01ac2fe449186ae1c3c228826f05e1020e04182ad022d0d5e1ab86590dba09e4178435785e20e743b3827909ca1af216fc2f10922205c38742d986620b7c16c835689231244228441f86fa107a248c2f105061a72242c84300f112061808520838708141a181c301ee0cca06dc2fd01b50bc63be82f109be1af2228c24d0d79110614c849110aa165a178c2f109ba1df20b8c17104c50d060d2825e85e31d9c44382f1068110fe246800905d60e4645786e88683094c38742f18ece0024178877f073a196413b867d04ea1a742b781cf093e215c0a4830d01ee09740d7807885db033c1b94103833a01e203ec1cf0722005c05b807c811f1bec26e871505da10fc3c48441011e005c3c484e509c21b0c240847f06820cf408183330929040e04c8378802300440d881cf0205110614282830d06073c351408f89ba1e240478451065a110407d8683049a11da220c789002e110408142ed85da1c5426e848504b912561428682890b139436181a5092a1a0c061804e85db137424280c308a20de4176833d08fd12162428682892b0a143c444858f12139423bc2850d8500160028896821f00140874367800a0d9a1c8c00507210cce002833284cf001413342bb800a0aea15cc00505710c7e002831e829b00140a64437800a10da0d1c005034505260028148803b001400e4351800a0d421a7c005069d082e002820a865700141954343800a0d0a169c00505a511be00285e4840b00141024321800a0c82197c005065d04f6002813c864f001419342b7800a0ada186c00506190bd600282f483cf00140f34221800a0882229c00509490ab600282ac834b00140d24079800a01e2220c1cf0d46139414186c2800f0014003443f849a1b0a21ec1610b19044e365866902261b7a0acc4dd02b110ee076843b087217da21dc39d0bae09e427285d8841308241c444398be20e7426e85d688171274153852483f3102c0fc41978816065a051c829014500b601680a2886b1d2c051401d803a028a215c7bf0145108e2af80a2856b0ad4051438b8716028a210c49501450bfe17f80a2883f23b4051441b8842028a20cc8db0145105e31980a2882b1cc405144118b0e028a062c0c50145100e46a80a287f31ecc05143e18f7a028a1ecc43901450f1e3f980a2833b067405143c5882e028a0ccc199014506860d080a285fb0bf405143c38936028a1dfc4a301450e3625080a2833f067c0514385887e028a1bfc43b01450df622080a286a710f40514039881600e219fc42301450ca620d80a2863b107c05143038832028a180c499014502a620583028077102c180403785461482007c20f0591003605488b6800b00ec0078005006e003418e83890db10c76128832904a60c72194c03b001e001401b800d09ba175c1c78399073a18b43178607070a0f4431e8815001e001400681598bae0e7426d805e81470cfc051838c824b148429181250be60972092c0110322097a051c37f0d820d4c1be83290d420cfc0ac877b02b6049408e811700b6015c051437d86fe09d4360435386fe1b0413286f8867f0d4c3b5837f0d8205643bd833f06a60df20acc37f0d820e841cc865d0ed613741298158875706143aa410f821e0ae2092c0b1017204921b3c2f50aa107e61b3806f088e131425481f887230d3c15c81af022207521c6c2530e250dfe128865d073a13943b5437d89ba1daa1b6c4fd075614221b0c5030f950d4e1ce865c814703f4051433f8f0a0a0c142826f02b21a8434086f902c2073c03585cf016e2172035c05700d50cce15c8118865309dc340426781f6099a09dc08900ee073c1c881cf023a045c02b80fb0bb9)))) (q (q (q (ReplayFast.packedGroup 6 0x62e16f82650df61a8c13b8683039e13743b6839d0cbe017c3c5833b002e02e40c5805703ae002c02c8157029a0c343d6433b8162060418682b10566055c3584333863a0e2c0c680c909e90c963f1807885bf09e43c442b986c60fba093c127072e18fa093c12705720b2e1298074857303b4129866d040b136c21e41c989fe112426c40338c8e18fc16580328047045c011811883871f54321410f849a094432440e5873a18fa00fc50504de0a1407286ff003e1a1a06fc1a50591007e0e7801f064a0cb40d9872d0b7a015c0c28204803f070c15c810f003e072407e8333004f014c1a0401f839e016c08c80fb01ee16f401380df003e07640d7833b012201e215cc1cf0da60ae408880fb0a2e0b7a27ac009109d13ae1b184c182b60fba1e2c3c50981135642384e50ee1086e003821b01ee0d02268c44706c60c4a267c0b9016216f2194c18d065112ce10584c286ab0ef41aa83e484e309c437844ad82be01e210fc1a504b905560aa83d307d501861b183d100ce102c03083ea83f3087c0fc40d580f6035223fc47f0d320934385827d0fa503a6074876488ff1f4c25984ad06950666171819886470c8c196847e899b02d433c44ad8fa6093438580b5095913161d0805e897b05540b380788967093438544ad84fe19e2254c3cb07c91246239872e878703f447483c30d32116613e842f8ede09d426f86b88787103c0e7842f04c605240d783c30232015c029805b0bae01e4310814111b90f0e1e182ac885f073c2e38148881f0afc378862904d21f4c35c43c385c6057a1ddc3930ec90eae22384be87230d8c188435786d20faa1a9c16105910d461b484c2869709a43784189888e12ca083c3d10a45030602581aa816b073c05a8083020e05142eb81890182015c07b834b06a207640e8833d035e18d4043807886a30c9c3d683508697183c310889d064e0742083c1cf020d0d2627c834787221f72041c0fd0105088624f816702aa0882062c2fd07060d4c0624035806a11621a2c0350f39035601a80d4840300d41004319806a213218bc03507750c5601a854c861f00d42b642f1806a16aa174c0350ac508fe01a855a83e300d42a741e786ba0fba0d3c4510a15060e2f0882682d7069c11f85450c8d052e00082070d85048e39e81218746195206ec73500260054005815880d30f441c1406182aa01e201ac0350e920e7432880610242048a033c36502ce0faa030c0dd0eb2052c3a983450baa1f0401a874906320c5c18a806900ce01841c7839d0736060c328873905fa05ac44f83ed0da105ae18c806100d2019c18a8317006a1d241c781830732052c3a980dd0eb210c41e1875d08ba12b41e883490ec103760a580dd006a1d2418c8317062a01a40338061071e0e641cd81830e720bf41a9836302d60c44470833d07ca0fbc25e84c707a6079a0ccc3d107c905ae1a980350e920c6418b831500d2019c030838f0732060c17e83630615052e27a80350e9212a40cc874d006a131206ec0350e920c6418b831500d2019c030838f073a0e6c0c186510e72052c01a8749073205ac2508759063201840348067062a0c5c1c7818307a20e6c39c80dd073a19441a284310baa0bc43e082fd1092227c368416b82d61c1c01a8749073a0f0c3ae876100be09e427186b482d700d43a4839907361ce406e839d0ca20c64030806900ce0c5418b838f03060f0c24a849f0ec21d640b586030ac20d140a5c63103e2052a0ccc3d901b6066421182e90b4907c601a842e82971ad4090801c81bb13a418c806100d2019c18a831709d6060c17e84ed0da200d43a484ad113e12a201ac4e10ea60f0c3ae803501ba1d6201ac035068e0c6418b831500d2019c030839f07260e8439c81830ca20b9c22382510d6a048418e80db0332169201ac34707561d6401a814a81bb1174218840f099900d606e8651068e0c6418b831500d2019c0308393030600d409084cc81bb0e841a3403586a60c7420882fd078e07c418780dd00690d1e1ab8491092a127c3b0875909ce13441a3434587861d741a5834508ba10c425744918e0e0f0c3ae84e504f21ad21abc3c30eba135427286b506ae048426787390eb20d4c062874d04f21c1c1cb8490818b0d8c1e582fd018a0c7c18544f589ea1ce21a3c3c3068d12b618c8317062a01a4033806109ce13ac256876089eb0d5c35a82510746194226ac4d509ea0d8c1f244f58e720d5c26644f386ba0f9226bc36905e913561d5875889a313842188752899f0c6418b831500d2019c03084d1081e10c426744d187861d7418c8317062a01a4033806108ba133e270863087570f0c3ae834b068a138427287530d6a11742188009075612ba266c4e50d690d1e0b5823384661802178c3c30eba0d2c1a3834505e1132e1f4808d07c913161c7874889670d8c26344ad87a2060a254c39d0ca1129e0cc831c885f1d241ce82510ca10f0e21784df0d69088603c822107861312252c16507dd035627980d4800b0afc0024437857e10da056c4f101590bae27882ea86c313c41b044a38a0a1c22205c53108150c6e12b831a87cf139c2d3409b8a6e026a1efc3df0a810f761ef83dc80cb0f9c03243eb87d601921f4c3e900c90f961f2806487df0fbc032416382c601920b3c16700c905460a8806482a7054c032415582aa01921e5c3cb00c9) (ReplayFast.packedGroup 6 0x11cc23384bb079a137428f84b70331082e26e86550416099e1b188728417126c13384c704160f54291832707d5099e24d8267050f119c24b8455115614840f583d500f2082c1a84267850e13741338654850f126c1e883cd07aa195c25d8473050e12e40c483950c9d0a1e1ae84b28333195424d8199114d099e1cd81810c9d093e233847301b908ce3ca80008437139c1478346840f11c400041f9872619ea0dfc4e90eed04ce1e881328373056c09d41b786c61292013c16101fa009c08c41a1873a196a01fc03f0cad061e0c3800083030d8c25083e482ab09f435640e7873a1ae426e83a30d660e5c35d83a103fe1ab407386c7092a0b6a073c6c509f207fc356839d0d720e5c35d83a30d660e8407681550d560c1c07384a702c2138436186bf08ba06041e382fd07060f4c1e5883f0232045c029805b11ea025c03c873703420e3419f4181891a21841f884310b86174c10d4155873a1ae40aa84e10d7d055636284f903fe1ab41ce86b9072e1aec1d186b3074203b410381550d8611740dc82870cce05840c083c70492025c2ed811683030584273848d037e14443ee83bd05161c8c03283590e6e06dc01b81810bb106fe2ff86030b8a15840df84b083731b14361845d07420e5c35d839d0d720e8c359820703fe1ab40fc83f1091a06e42ff86030b8a158410dc51907fe12c4257801b01020b620dcc6c3091a1ab4362845d09f2139c28887dd025a092428686110d52241414c81b90bd107e627c84e70a1a092448285e10f86107a0aac50d093e0d8c06284a702aa199c143800103f20a7c03c41ff83fe0ce2103c429040d07fe097866703fe15a2103c0c508621b0a0ffc3a30d660e7435c81cf11ea1fac133837905ce10ea0bec4f90baa180425783550a2105b60b6817c83fb0ac412e41fb83f6148a0f2c1e50a41077e0ef824d063507b6126866683bf094c31f84dd073a19e20e0c26d0b3506fe0e081bf0a3106d60f181de83070544256400989ba0022027c431009d02161d0865a80131c2c042873d00121db429b81210891002638580850c4e1c840008183049a136c35c876902f211840da82490daa10c400488270bc2178c2f485850f3e17142b08441080a100400c83f504a61954050851b037615ec1988195096a165c0fe83188013136c3b484310002118412686b900121dc420c834f0fce17a42b0826b0de20a8c29081ff059106d6385824d0d72136c213876883071c2c228812184a60b8a042c4dd0e16094c090404f82f2101201bc1610186045c02780f7036a01e2000c0010d2600dc1cd8698806f0214000c0370d3600043478397040d00de01b831082e71c7c0c1403789ba08cc16f80010d1e094c127822d01ce1a340b982cf11d2097412f80f70bb60e1c10d82c906a60d3c1ee81ed006d0b3e11980010d1e094c320824f045a039c3468173034a05741d080428467199427284dd0d120a14352417382e608cc167432f885a1f0c3cf848d09da0d1c2698741047a1664264417380021a3c2288495093e1a9435386a302e60df4246842500020b7c34584ed0c1a111434f845d104e0d242f4829b053206e62b0820082e705cc000868f093e1a8c24a86a703720bdc21688270bc21e8c45f869f09c20c4634c839d0c8208ce00087e0837305cc1c180010d1e127c351842d092a1a9c22886a509f20ef4119881082e7000434781b900021a3c2288495093e05cc35386a509f20b7c34584ed104e17843cf87c308221eec199417385fa1a8c35280010d1e10c434f83d9082206740b984e30d12039c142868d0cca0cbc1b2804b06210b6e1e8810700ce0bd2146c4ab0fca0eaa103c2530c81000600082bf00ee15a412782da83f7062c186400188660e64219838b03f6000435384ab0932136c14684c10b66113c103851e898310cc0fd80010d4e1264449874f09be1a2413b84c10cc90e2e21981fb00021a9c27984990a1507fe244888483f70e2c11686a308660dd41ce84db00be1a9c294889309e607ec0ff44f3873210ca1c5c4330716224a219c4dd0d31021604286928717094434442f1873a017a103c3d110fd07ee0ad850b03f60f3410384b70a3d0b6e34c82511125093e272868883731a240dc84e50d3106e6344839d049e190205fc2db0a1211941784085871606e41ca869b074619041cf830505be1a2c04286a709f202fc1bc84e509c21a240a189050bc21c7c147868f02ca0a1427d40bf817e02f434482850cc906e621984e10d3d02161cd8699072a1a6c1d18641073e0c141e88383007613cc28b84950d1e09fc332815b017a0de403281b9010a047228bc3d10a2e0efc0a983e88a2f0f4428f44f387a21284455830109e6149c2d942018962080425744fd86c60faa115c22b0f2d13ee08e866489b3127c0c444a7893e11260b082b8887b12c425781dd0403020410042df84920b7a1c8c531081612f41f5438b89ba1a9216fc24b11261a6416f84dd00ed0c861be84a685bf091c34442cf8742190215bc0b701860c82049c093019e0b3a0b1c44702c5081e1e683ea82c701341c8401784ea005a0a9c16302a601e2099c1070a3e132c09983e883af147c2918133856e0c340f981328317058c1b283ea80870d941f74017840e075c3b682770d060e7432f818b0d46073c26d83e70f160cec00b80430e89075e13c84dd0f11)) (q (ReplayFast.packedGroup 6 0x1e3203fc2530e3101ee00f878c80db058401d405d8cc21de403f86fc8093166c465403b80921014072803b0d06101407f81df0cd619fc218805d0cf201b414582a3053a1a1c33481270cf620e40b9406d80da10140ef825f0cd501b6202824900d901ce14d820080db03b42ed805d0cf20e840368283100501b601d8683080a03fc0ef866b0cfe101c2f185c50bc21e8c02e8679041e01b434381270cf60e1c1c483a703220bdc1988099117e13741e383790d0a0b5c0a1833d07660a82036c03b080a12540cb812480c3078425881db03ba165a01dc40500ba19e4030866b0202141403684e5053e199c01d807305962092039c49f097a000201dc03b0d0e0404030866b09ce10140d281fb077a01cc24f816706ad01ce030866b080a069403d84070bc21e7c14e866900761a1c08084e703f604ac30484f90f860a2c28981e103e20ba431184ab0226141407f867f0bc617d402e866f066e02fc16585070c7e0b0c04981c880db07b40804061820209bc024c3270ccd00ee02481f9080a14c402e8679007608bc2748061042e19cc44d835f0b9a08ec039806d06cd08be01d84050a620c04293822f033e120433484ed042f101c2f0879f080a0a2c15182a50cd621b43344061873e012201dc0c9070e101429880c900c2226c10e805d0cf20f5c1ed85cd047600ec1808385042d08ee223831f06b6207c189804b00f100ee064803a80c3101410e8531080e17843cf828b05460bd4152866b0cd2089c276823b031a0e1c1eb851d00c208bc01dc03b071108be202821d070a085c20185cc80c3111c1664049880e17843cf8405081a19a4276804905160a8c3358227047a032412982bb04cd012620282530c7e01241e8822e8093101429880ff0cfe101c2f087a30816149425e8489060206fc030867b09fa0122206c249080901860348061007507b60f6840483f7101c2f087c3080a0a2c15188590d0d049624a8125083207ea0f6c28303d9040602e88030cf103fe02e882e80ab097412f81af020203fc03c8331040601540c24405864e199c02e867909ba01d2193c05d09ca19e20fdc2a3092a12f429181fb10f904961518495024907ee1ea832681cb094c31f405d81ca0e7431f805d080a1a14072866d073a0814343863f07320e3c1cd84990cf607ec339440581ca19b41ce88370c7d07ee1e881fa81cb094c07243ff83e6054a00fc4d5003e1b1a089c2bf0446044a1f0c66107b30e743b743d38c9e0e7439e43b382ea06120d0c88f0da905160d087688107020c0a240018f560002013c027000106f64008000801306f400440b5816a000219dc33b000105160a28000802300440004203840600021d5c3e100010e3621a800085ff0bfc000438b88420002002c0050001003e007800080d701ac000436d908a00021acc417000104960de8124853f0a7c00041a383460002112c22500010d563aa80008293052400041c5838a00021a9c1bd0ad10d46396800080ef06f403b41cf839e00020d4c1a900010086010800085e70bcc000405180a200020f7c1ef00010d3e3698000869b10340004029805200021a3c1bd090d0d0e31080008667182c0004331869a0002193c343000104f609e800086432274000431b90ae0002188c8190001014e02980008397072c00041c7838e00020e6c1cd000106ce0d98000860f11b400042df88d6000202bc057000106c60d88000841f083c00042138f4e00020eac1d50001016e02d800080ab0154000421188f600020ecc47d0001074e0e98000830b0764000417f88d2000206ac4750001023e0c2800080fb05fc000405984220002011c2130001005e00b82df0cbd005e18380230f12005c23b8682804713740114037851603540d2401785be197c00b8023873a1db200bc311002e0afc12b808f09ba1e2412686c305be197c011828300021f9403e40238742058401b80230e52030c02c431189ba1bec00b824d0d8609bc3c440178e2a005c36182df0cbe0c1e1ce84e50ed90b7e12882530d86005c38a41e3886e00020d7c1af000107860f081e30b2d04ae096812a85b7137436a41d183a2000206dc0db05fa01341be8321105611ba16cc24b0d9501c627f85a8803f141400f8070859f133400040e781ce190a161c68506da0ecc44c42bb87a20e1a133c63f019e19ea105c47f0d7105c61ce817109ba1c2a0b8c39d09ba1d943b882db01c505060b884df028106660858171021e05020b8c49908a2198c0b7c10b0c91050632184dd0caa05bc32288a70ca6193c0a0865f09b6196c218820b0cc6209c2f087c302e21924133863f02c20fa41f7850b077a0f2c3a7836506c2066424182bb0c8d099e0b8864905020004136850b0c8e11f4236829f097612f4110c3cb07d1082e0b8864909ba1954453839b05b6193a0ccc0510a1611f425d417182160994331864704ee09d431f800100a2142c23e84bb079a1c8a0b7c64309ba195412486490216198c0b7810b0cc60abc161416f820e229a0a0c4dd0caa099c24d850b08e60664331810b0c92137c321861b0002136c32d8179120212ec22b81410a3217243da824902f219143f8826b0502027c32380830c7d050624d850b08e6137432a81990cc6042c324861b120212ec1c2821d04920fe411082c907d605041cd83a700f20af4327816f02e203020ccc49b0416) (ReplayFast.packedGroup 6 0x446088803a81f703ec01d41498a1a0f7a09dc50d057904e6286853e826f14341ee401f8a3e007a098c523003d04a61ea801e8237125400f41158562007a083c2b3003d03e6154801e81bb0a9c00f40d9877e007a05ec2a3003d02d6157801e815b0e5c0b84075837201d204ec4f102d5023e09d8074809f1184027408d89f2144a045c4e90aa5021e14d80ac8107087426c40278746009a03fc2f1005501f6015870a80d301a438b407b8d5209d436540698016005a02fc183007500c61e6801e805300a401884dd008300ac1ce8051028100c601480ed006200a413a82770076010402f8069017a01f2034c02b04ea09dc01d80290082017c19d81cf00fa02e4028806880bf055c02980ed0636046405880bd0252014426d805f003e12641f4404181da00a4018802904ca09dc01d8041045a09d403d807f09ba014203fc499038e036407c83cd064901ee18384dd00560144005814b0a1601ae24c801e808309dc01d802901da09d403580f700f20104018406b805203b412f830d0063081400f402984ee00ec13c8275057e02240e78029026e00c40a481cf01f603dc2fb807900ae06bc0ad4031839e04dc18d402984ea09dc01d82bf0112073c13c83e100fe020c2fb805700d6046c098808f010e0234045815b039e01fc04185f700ae23040d9825b10be00c4014807a811f073c1f0807f010617dc02b811b00d604c4093807880ff030c05b85f68063068c1908192805f00bc01884f50c2901f6020831b00f20c343d84051873200ae015864d041500ae26d8459005501060d781fc80571da40288655013a10a41f8807d016a005c011824b0daa21242f185c504a21ae413286f100fe073c2eb85c70082023c02b81c50b3e00aa05ac76900a2195404e811f00fa0fc421483ed0bc6171412886b904ca09dc378803b039e175c2e38041011e015c17c802b0b3e065a03ec07d0bf50276028865504a21ae403e80510caa094435c809d04ca1bc413b82ff0076175c2e380570082023c17c802b032e0cf4177407d80fa007c132827702c21bc204ec5fb00fa007c13282770de200ec17f85c70676175c02b808f024e0be404e814d02b6045407e834280a302d43b7807d003e103c1d084990416037418682770076071c028815f00a6240c30740dd80fa007c24c810702d102d61a58279036e1ae203ec07d04f2082a03ec42f00fa00ec3b784df04ee1ae203ec1b50de21dbc0e480b50d7201f406e805b06da0d541018183048103760da86f10ede0afc05a86b903a2073c1a180dd060e04e20e8c1b507861bc20e3c1d90a1505661d0810a80fb01f4047815904ee00ec07d8263035e071c0c1811883930724262413984ba098c09c8277040600ec0e280fb02b1072626d876e836b0afc12b81b4836f09fc167419987a2007a0cbc203038906261cc800a82cb0e743b44161867600ea08ec11d0075009e07680e302a606243a3816501c60e8413c8705050a09bc141803b0dd6058401381cf00d60d442d74181848e039a0b2c0e30302065c0b28704832f038c07683a103121d1c00a828504de0a0c01d86eb02c2016c0e782b70239062626e80e2830313743a3416581da038c13c815389ca039a09ac2850029043614280e681d309bc37840d584de1bca054c1af097a003a00ac24d01cd002e054801f002a066426e80e30016126c1b184a909ba02a400f801502d2066204dc0090d7100fe1e787b6802b126c005801509ba05940db8221021a03a200ac4dd0016136c054801f09be12ac00a803f0d5a1c2c09a809b01aa054a09ac0a9003e002c26d84df007e1c2c0cc88e309be126c054801f0016136c01f86ad079604d4391823304d61b9201fc05f05e2103c07686b904ee0e5c01d803f07961c8a0b4c39d0451054e24d850a826b03b400583cb0752126c1f48131099605a2099c22d0fad002e054801f0936002c127850a802b1c4417887688017002c24d84670152007c26e801504a6038c0cc4015843a0622009c25301cd002e0d38473002a002c009843908e60054005801305aa1374248839b02c61072054c49b039202a40998473026a0f441e6852d072e05040db81d0826b02a424d839109ae148a099c0a9093604d409984bd07dd04d6054836905ea126c29183d5090904ce10688a08153126c09984dd03ae0d740f38181032e076c09a83d10602054c03c80a90c4a0f4c1ca803e83af07240eb818109ba183c1e8838f0a59076e24e81e50985060624d818083af126c1e6818187d2132c0eb413388e60724099818107a20f34296838f09ba183a099c473039204cc1e883cd0a5a07461ca841c8267126c26e80e302821e941ca839b02661d920e4c49b050d06d6207870a832f126c23984c303ce079422941918e1a0e3c385406985aa0e3c03485d082b7080c04781d0825705543624127811e0d52092c28302a903d611383c90b7215ac18780f50896096204dc281003e026c1fb837505e21c5401d8399073613ac382409b802e026c03b80170732127a089c15b007504060da812d040103fe1da80e586f202fe05e803a80ff09dc01d407b8186089200fc01f0cc60e743c3807a801309d4004401f803e1354363807f04ca02fc37f827704ea00ec0ad84cf069d02fe26a86c704ca1bfc13b82750127073c01d401f803e1e62004c281001200ea00fc01f09ba))) (q (q (ReplayFast.packedGroup 6 0x7e1d38116800f007c12680068063047408b805702c9001e00383a100ce00c400f8253008b0a14321403180ce007c07280450062195432180f104de191c079805b017a07ec12e81b3097503ce0a7814d02e503c6137803280cf03c426e803100ce1982050c0a1037503c601882e3000d033e06480cf078e1de2075c0c9019e0f1c35d40e5803e0934018800701ca039c14181da81cb00c400380e7015b0e64004403184a6007e056801f000e00c4072827d03b503960188297000d00c600f80eb0061031e38680db03d1007e00f80ad808a01ae26e807c808b0e64003401f800e0e84022801f01e2198200fc045000e007c02880290581007e014805104fe094413486ab017e007a022c007008a019e1d08006808b1924128839900fa1c5c02286ad0c9202fc13786e5003f05140a5815c8023046c0338129003d001e003806b002102a609f80c7023901ae08d825302820afc056404980d6003a003c011000e094c330804902360e5c0f0877880b3083c00f4049802205ac00382530cc2046c1cb877903320162003c00700220394024824d04a6026408d80a904b9039608d801f01ca083a003c007002202f402440078022001c072c24d01bb094c04cc28301cd001e008811b017a03e40b580dd02ce03940298007027e047404c8105065a0c8c10940438086009a072c36907dd0126139804880cf046c098405980ce009a00fc06d0591004602c84dd003e004402c802901da054a008c01100b20394160401184a2007c1a980110d8a0396014801e8023007c13f8059003e044c25180470021016602c807d073a05040f2801f00fa01641ce80e50281016600f807d00b203cc1ce827d039103ce02c801f01d709d4128812a80b303ac00f807d073a072413f826901c6016432340eb803e03ac078c25103a103ae03e839b04fe094401482690d66011c355405982ba055c02c804a81cb094401487f4808f044c0ef8115040601e40298365008d011614286ac803f011426e801f0e2e011414180b589ca1ab2022c0450c9202161ce807c808b092c022406b8862005a022c7d7003e0114035808506f60a040268113017e03cc0758116810b01ac022801f0e1a06640c1808504a202d2042c113010a0392035c705072a01ac38640b585021ab2035c01f0fae0a04022816101e20042018c0310e2d011603e801f008a1c5c09382810fad011600f803184a20a0c356401f808a1c5c26e807d1146011438b806b09be1ab4018838f0e1a066400f813103e60e6c382818b00f2041c0e0403180d6044c285803105b9011605a84e5008902d63568285008a1ab410286490d5a09bc37280b5074600fc38240b581260c4405a81df04be01e407d805302ae1774061811c840b14140fec113011d07ae12886ac808b01140f586ac808b0a1403e839b0e0a011403e41eb83d601f2022c04503d70944451404580fa1ab413786e501260114451811302b6045a0f2c06b0332007c1f483ff026107260a0866082e7045403c4127822601ac0934165812603ec2ec415d822a077c03c414583be04540f2811c801f051435f81650f060a1400741438572009a042c30900c9003e0a286bf02ca1e0c14181c9001e1f7c042400f828a1afc014800f0e22046c24f81730dee1f7c0a1829502b905ce0b981fd0ed21c44036834d03d602dc06185c082e7003c163871082bb196c3c081650f0613e40a286bf046a10fc1cb877502e6162c1e385db02b907f6388806d03f9003e0e4800e83d7045c08e80fb03d5050e12486da802302fc0a1400f801e004437b41fd82ca1e0c0a281e30d7d00460b28783028a09bc35f400f8e2201b40fe876900220694007401180a604fc08e80fd01f6030c00885c083fb1c440b28783028a1afc00782c5027905960b28711039305140e4403180620fa20e5c0fd027e00ec0d281cb04c107b607e81ed029a0d020fdc0bd01fa097a0b2c2530cb613740b241f985fa060a0f6c29f01fa04fc0f3405b80b604720f5c0570b81079e1a080f700f10516272814483bf041c0f34115822a077a0a2c2510289079e07b825e83cb014c03c41298252001a0f0c199026102e602b80b90239077e0d7825c83bb1e0c3a381dd0ef213841c7876e83bb1e0c00e866109c20f620edc3a10cc1075e14f8078838f014c02b81a5069a17dc07d834080c701b4031811c836b06d40e381d180521b120e7c0bf0226050e0a180e4839300a435f41c789ba01fa0e2c027021506e6128816e8287050c08e41b7804e19820dac4e500fd068e141825102a9065e12881708327038c091402b873a00aa00fc199003d060e0cc838281c7038c4394171873a05ba0b5c0f901ba01e208cc3c70232028a0b0c199070d057e0cc83e8827f014c01d413780a60472093c38f07d206643864119827e04da048c0fb0bb9012e025836500a6024201fc04504be098c0f5803f0666016c08c803a807f0ea401f85f90061011607b80fb01fa080c00885dd008a015c093807902ae0d94048415d85fa025c1c183e3022d056e05c80b10bb905461f484cb02a201e208cc157055900ee08c803a822f045c01d415182a200ea0abc15f0075053e0a7803a80a7014c01d405780ae00ea05cc0b90075030e061803a829b057401d414b82ae00ea058c0b1007502de05b803a80b7016c01d40fd81fa00ea07bc0f70075) (ReplayFast.packedGroup 6 0x3c1f881770006001c0bd83450b0200d427f81ad01f10086003800900fe0b6200ac007001201ea006c003000e003c1f8848d091e0802000c1a50001002601080990012094c0068015006e001c27c800309ca1ab4405827f043602fc08982ff00790056006850504a602241258253001a09e40018285007d0036003825301ad0026004800d002a00b201bc4e511221aaa016c00709ca141403286ac802b0084007800d0a0a002404c800304f20a4430e826f11be17843e0809b0dca1f0c016803e801b001c06b800984920054004809900420034007800709ce0afc3f385e1049a1e7c32186ab0c221aa41b9809b01d5003600a8021001e002400384e7057e02641ba81f70fce09bc2f086470c321b243cf809b001a0df424484110652027200ac0150006092412b8021001e002400384e7057e02641ba87e70bc20a143cf806d005e026c1be82ff007a00cc01b8489013e0036007800709ce1f9c2f485610bc21e7c22e843100060184039800c807b04741bc811700ae03ec1694037816e030c16a8302801b088c007845d0862001c27387e70bc6171416885e10f861e7c142879b047a21640388397019603341d283c9062e16ec0bd833480130084126810700120924006400984920022006c007001e0a442f0879f09ba1b8437e82950a061c7c02e4009839200840078431000e0afc04c830506ea000c26e824d0c721ccc37086c5104e088c2f085ed0bd21e7c3d187b50ac2003400483f1091a16242478037031e00f414d820108ae117c02a8175011602842c2405589ba083c0e981b10146015423c85f6814706a438185f6807b0e5c197877880130084003800f0862209c2f685570f6a17843cf809909ba093436287330c72000c273820f06fa033c17f862305360a64004806d014602b2004c4f5031a088c00680a70fe205d40bb81ab001200f40a380ee813302640598251014a038405586ac814b038411682790149038600380d7836a031626e87168167094c04cc007038a026401381c8815b071c08e40a3816e030c2fb409989ca0084007800709ce1f9c2f087c10f86039c04c861d013600b412a4091823a045c02b8090805b067c2828089000e12ac09c8285001e10c4273845d000605f42448311056a0cfc0a88381077a241c0164099850a000c03680990146047408b805301ee075a051c26f050a000c0138032813f02dc06185de8137003c00384e70fce17a42b085e10f861e8c218845d09f2000c1f8848d06920404408409984de2322010c0170136008405680290042028c00b804d09a20b9c0018023088e003c04c80070136139c0b182f705ae027c0568251018a0e3416982e104d21aac1c580b30e6e0cac1fc85f904bd03161f88429011613dc0ba85e10d6e06aa056c251001601d435640a38042026405180ab84fe073a052c6ad050a073a051c09b0042026400b800b04a21ab414281fc813f092c010c0990136005c0518021013d0196032816e813f001c0b7800b013e1394032409f816a000c142826f007e1b92010c02100520602010c0170132026c00380a3004209ec0b74021848e001c0b7800b0042019601481fe8043003c062842907e2111c1b1800709ce000c01186ad050a13dc2f0826f0f461f0c372806505160c8405282f708260634122802101c2024c16a4065800e139c27c8003011a145424483bd00ca017c0cd809e814b0e0c18583cb063d028e003809b004e05ba04fc2ab035e07d204dc253002e026404d81350145026e04d824d004e190a04dc099002e127c0138003050a09bc02c806d0c8e00cc09b81a48133005c00381b500d2094c00586610486002c001849f06c6020c17983e5079608e2033c399024201f2031c079035e0982001c003049a018a001c0030132094c031c06700c61394003807b810a05ba033c1250005018e0d18002801308fc0f8851b0afa06543c940038012000c00381b509be1c5a004c24d0007000c00486c50736137435c4009873e00241d181c88013092c004839b023e13743704009873e003c033800702f20e6c18281b5095601242c2809f0502002438b80630edd000e0018007036a1f5c0734003800601ec04d8249000e06d4004871681370024370407b8136000c1ce81c9049601ec027c25300330e740e44003801e05e40338007095601242738585013e13dc2f185c5009e0b5c001800906f21dba001c00f00ce12ac024817908c2001c27384f70bc6171420083f50b0a013c00c85e10f3e17a42b0806105a2088c41a8427015602941c780030a9615fc2b3819501ad026e04d81050732092416d86e08137026c35980ad0e8d026e082839901360394083c4dd0d8903960038393046a019c007846102f2110c13580090ef21bf412980e48137026c3b74105800e06d43568007036a02b438b40ed8912143c17d841a8147127c03682b880cf028c076807d09ca019a076c39d014603b2079c2530ca903b600381b900cd028e126806780ce028c07980e68147019c0738067000e03b40da81c280cf0a0403380a301cd03e6249855c8147019c05180f384a60552051c0670d861b1400584dd0fd1019e1418066803f046400f80a281cb0bf408c83470411019e0338017000e06d4072800b03921c5c24f806d0285039603383990012076a035c3a102dd019e00b8253000e06d438b818900d5)) (q (ReplayFast.packedGroup 6 0x1ec001c2490003003c00880070006006c14280008037001c35c8791000e008c35c4009812600c405c80b10bb100060228001004a006c004802d00ee00b4044800705fe01f400e805f0736001c03e838f0e7e066443c80b90b5d00b6003879100f9009e00380e300f9000e3b7839b000500960008007008a006c03e802d02260094095802910e10096003807d004a0ce44384025800e01f401383e70e2e0094356402d800e006c03d4025800e04f410180f7007600940e680368037094c004c001000e064a000c045060a006c004802d006a00fc0008003000e01f41c780d4807f001c1f0800700fa0e742318648806b00b40198077008d00ce003807d03f2229a016c00700fa008e1ce864300021fd2004c0450036007402f83050236094c0018009003e008c0af88a68047001c138401f8236083c02c804b02d5006e00380450036007c014802300020642011c00700f5007e003807d00661ab4095839d02160f9c01e8015009a0d8c0b18023078a06aa00dc007008a01b4129801b00260684019801f060a000c14181e2803f001c3b786f10caa13e414a83970eca0bf420a401b808a0c1400d80dd0005006e03682bf000e00fc107801b003e000c0168035027a183a022c3990089007606c801c808b001c1dd8007008600042db4043800e0b8a01fc03d041e06140298004805b03f40e5814d029e0694031401d833a00b2000c01d0001000e00181dc807b061c00040378756000201ac1bd000100ce1bf8000805b10ac000402786b20002010c0bb0001007e16f80008037084400040198812000200ac207000100462718000801f136c000400d85ca0002005c4450001002605e8010800f1384000400387ee00060008007036a09fc0014001801a000400480c5050a000a000c00103d60026129800180020b8c00484dd00060054142866080130004003806b00020e843e840038016000c00782350011003e003800102b2007a005c0290006002c0008235000e0b640354009848e202a001c009001601f426e8003001e006c21483f100160064000800709ce002403e801509ee1e6c0b780ff118a178a001c00b0032003c22e801b0852001c000814909ce005c01084f70bc21e8c3e18029073e003c232845b08ae001c273800100061c141468489037e0f044774021800e002c00a816f0032003c22e801708ae006c000814909ce000c00f825100461f1c35485e1051e1f0c0468489097e111c3d0401f8016002405a807c8037002c0008007001201f400a816f003600a41c980c68037002c000800900fa09441c986bb01b61e8200cc007036a1c5a005c00b002b0e84000400b8016000426e80668017001c00a84ef001e0fc400182bf001a094c302866108520934321820f09ee026c13785e30cbe191c01985c50032002c0a7814d00f206940d78261022207ba00cc20f02fe06cc0ea8053043d005600a84dd001203ca00ac0030012093412986550cc2190c07880010726195c00a86368017016c0058116802b0004003801f06fa053c0a68103063900360338000801703f425d400987320002002c29f03cd0006004800500fa094c00280090caa002c00c8015000601f412480070ede0034036862700fe00043b6809b05fe006c013809702d1006e08e811700ae03ec2eb4001841e01b424f800106d2014c10a80a880330024002865500161dbc378801504de1ae200ac009000a11fa005c00d0012001403e806d0006001c00584510492069c3b680490416016436a81d9060e209c30785e103da0e5c3dc879f0f861bc43b2813b087e0bac1b083cb00de03b41b583ea800b006c003800900fe001435680190a0a00541ce808f02dd00660028019073a00840e44019800e002403f800500d2003c21888270bc21f0c3cf800d00361ab40018015073a072400c86e5087e0d84175839b071e1c14076870c8033024c0ad8090802b001c002800d022605c2002c249009e003403680030036005400b80050025005600a804f001a01b400d800303c6094c3214015801e013c22e8431000e1e6c1db83ad001a01b400d800303c6003c22e8431000e209c2f185c505a217843e183b10f3e13e4006800900fe000c354801500320a2200dc007049a065a00cc4e705da0a4c1b9836105d6032c07a4015801e0b4400180070b1e16442bb831507e62034456848b089a006c0b6400d802a002400c876f001a0a1435c400d849a003200cc00d0006002400a820f08a2082c129865504da1bc414f84bd0086037a00ac015000e002403f839d021d00561ce8015008a006400ac253001b0054003800900fe1874380807d09ce003c09986ad015e0a140348431104e17842f685e30bd21e8c3e187b50b6a17142b0802104461fc413688b7006e0e3c118870d007e00d41b8803d06ee00b41fe8087001900fe00384e7001e14041b783fb043100f61b8837707360b5c2118704806f001c004807f001e01f400a81330d5a0a140348431104e17b43da80af004209b411188b70fe217a42b085e30bc21f0c30e870109ce0ebc1dc8109005a00d41b880950192034c386839b078e1c1201ac00f02ee001c0bd851b068a00d42458071100a12bc0408318805b088c3e187a3001e10c4003800900fe1874380807d09ce0fc42468589091e00b41b8822b012a13fc068823701a60c3c41884c8805b) (q (ReplayFast.packedGroup 3 0x1d400140058732001c000807c8007000c003804100560082001c0010c92001c0424001849a094c0098003001e000414181b68007000c007801300020a140db4003800a004c0078001000e06dc107806d00020afc09e81228003003c129800304a609340868253049a0004001c661000e0f62000c00501ce0924141800100da005400b87ef0bc217a43cf87c30ac2078c000802f00da005400b842d09d20afc00f84f9091a0d24288812d0006115c21e4003807a002c00c800d000603a200ac01501050016129804280070004005820f007a0a7c002809300720302000c0010496000c01380030036010c019401b800e) (ReplayFast.packedGroup 1 0x11001e001401480070002000c362800500a204ac0978891022600243554005801e000435680050002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479771 : (runProg 6 (evenMask 217) (s2479771,get4 s2479771 0) p2479771).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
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
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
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
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h30 h44 h58 h60 h64 h84 h92 h110 h122
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u28 := (R u92 Z1394 92)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2479771 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z1203 u20 20),(R Z2563 u58 58),Z3883⟩,⟨(R u7 Z344 7),(R u30 Z1517 30),Z2801,Z3975⟩,⟨Z644,Z1814,(R u57 Z3117 57),Z4065⟩,⟨Z897,Z2214,Z3521,Z4154⟩⟩,⟨⟨(R u65 Z65 65),Z1228,(R Z2645 u123 123),Z3916⟩,⟨Z443,Z1582,Z2845,Z4012⟩,⟨(R u7 Z713 7),(R u101 Z1890 101),(R (R Z3259 u123 123) u125 125),Z4085⟩,⟨Z958,(R u60 (R u44 Z2242 44) 60),Z3649,Z958⟩⟩,⟨⟨(R u84 Z181 84),(R Z1366 u28 28),(R u84 Z2683 84),Z3941⟩,⟨Z483,(R u30 Z1620 30),Z2908,Z4029⟩,⟨(R u71 Z751 71),(R u101 Z1941 101),(R Z3313 u124 124),Z4107⟩,⟨(R u30 Z1091 30),Z2388,Z3763,(R u30 Z1091 30)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z1497 u94 94) u125 125),Z2766,Z3958⟩,⟨Z535,Z1749,(R u122 (R u121 Z2980 121) 122),Z4048⟩,⟨Z800,Z2053,Z3388,Z4130⟩,⟨(R u7 Z1148 7),(R u44 Z2436 44),Z3858,(R u7 Z1148 7)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u84 Z1213 84),(R Z2590 u113 113),Z3897⟩,⟨(R u71 Z367 71),(R u30 Z1521 30),Z2806,Z3999⟩,⟨(R u30 Z662 30),Z1845,(R (R Z3179 u58 58) u64 64),Z4069⟩,⟨Z907,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3572,Z4163⟩⟩,⟨⟨(R u65 Z71 65),(R u57 Z1250 57),(R u60 Z2649 60),Z3922⟩,⟨Z454,Z1589,Z2858,Z4017⟩,⟨(R u7 Z722 7),(R u101 Z1896 101),Z3292,Z4090⟩,⟨(R u92 (R u84 Z1005 84) 92),(R (R (R Z2325 u105 105) u110 110) u125 125),Z3666,(R u92 (R u84 Z1005 84) 92)⟩⟩,⟨⟨Z185,(R u92 (R u84 Z1425 84) 92),(R u37 Z2712 37),Z3945⟩,⟨Z493,(R Z1656 u94 94),(R u57 Z2919 57),Z4034⟩,⟨Z772,(R u37 (R u7 Z1973 7) 37),Z3322,Z4114⟩,⟨Z1109,Z2404,Z3783,Z1109⟩⟩,⟨⟨(R u7 Z316 7),(R u30 Z1504 30),Z2783,Z3963⟩,⟨Z544,Z1754,(R u60 (R u57 Z3001 57) 60),Z4052⟩,⟨Z805,Z2057,Z3439,Z4134⟩,⟨(R u71 Z1167 71),(R (R Z2484 u108 108) u110 110),Z3862,(R u71 Z1167 71)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u84 Z1220 84),Z2616,Z3903⟩,⟨Z386,Z1562,Z2815,Z4004⟩,⟨Z680,(R Z1869 u108 108),(R Z3232 u64 64),Z4073⟩,⟨Z935,(R u44 Z2227 44),Z3602,Z935⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z1312 u28 28) u58 58),(R u60 Z2658 60),Z3927⟩,⟨Z467,Z1594,(R Z2881 u64 64),Z4021⟩,⟨(R u71 Z733 71),(R u37 Z1906 37),Z3299,Z4096⟩,⟨Z1054,Z2341,Z3696,Z1054⟩⟩,⟨⟨Z285,(R u92 (R u84 Z1434 84) 92),(R u101 Z2736 101),Z3949⟩,⟨Z505,(R u37 (R u1 Z1678 1) 37),(R u57 Z2924 57),Z4039⟩,⟨Z788,(R u101 (R u71 Z1999 71) 101),Z3328,Z4119⟩,⟨(R Z1123 u94 94),Z2414,Z3823,(R Z1123 u94 94)⟩⟩,⟨⟨(R u71 Z322 71),(R u30 Z1509 30),Z2792,Z3967⟩,⟨(R u92 Z578 92),Z1760,(R u57 Z3012 57),Z4056⟩,⟨(R u65 Z849 65),(R u57 Z2074 57),Z3470,Z4139⟩,⟨(R u71 Z1174 71),(R u57 Z2490 57),Z3868,(R u71 Z1174 71)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1224,(R (R Z2641 u113 113) u123 123),Z3907⟩,⟨(R u65 Z418 65),Z1571,Z2837,Z4008⟩,⟨(R (R Z702 u94 94) u110 110),(R u37 Z1880 37),(R Z3236 u64 64),Z4078⟩,⟨(R u84 Z947 84),(R u60 (R u44 Z2235 44) 60),Z3620,(R u84 Z947 84)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R Z1362 u28 28),Z2676,Z3935⟩,⟨Z477,Z1600,Z2892,Z4025⟩,⟨(R u71 Z745 71),(R u101 Z1932 101),Z3306,Z4103⟩,⟨(R Z1072 u69 69),Z2347,Z3752,(R Z1072 u69 69)⟩⟩,⟨⟨Z291,Z1473,Z2754,Z3953⟩,⟨Z520,Z1726,(R (R u57 Z2929 57) u58 58),Z4043⟩,⟨Z796,Z2048,Z3382,Z4124⟩,⟨(R Z1128 u94 94),Z2424,Z3830,(R Z1128 u94 94)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u30 Z1513 30),Z2796,Z3971⟩,⟨Z629,Z1773,(R u57 Z3106 57),Z4060⟩,⟨Z882,(R (R (R Z2165 u105 105) u108 108) u110 110),Z3495,Z4145⟩,⟨Z1191,Z2547,Z3876,Z1191⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u84 Z1209 84),(R Z2565 u58 58),Z3884⟩,⟨(R u71 Z362 71),(R u30 Z1518 30),Z2802,Z3976⟩,⟨(R Z647 u69 69),Z1817,(R u57 Z3118 57),Z4066⟩,⟨(R u84 Z901 84),(R (R (R Z2217 u105 105) u108 108) u123 123),Z3545,Z4156⟩⟩,⟨⟨(R u65 Z66 65),(R u57 Z1239 57),(R (R Z2646 u113 113) u123 123),Z3919⟩,⟨Z447,Z1583,Z2850,Z4013⟩,⟨(R u7 Z714 7),(R u101 Z1891 101),(R (R Z3260 u123 123) u125 125),Z4086⟩,⟨Z969,(R u60 (R u44 Z2243 44) 60),Z3658,Z969⟩⟩,⟨⟨Z182,(R u92 Z1373 92),(R u84 Z2686 84),Z3942⟩,⟨Z484,(R (R Z1631 u28 28) u64 64),Z2909,Z4030⟩,⟨Z758,(R Z1957 u110 110),Z3317,Z4108⟩,⟨Z1105,Z2394,Z3775,Z1105⟩⟩,⟨⟨(R u7 Z311 7),(R (R (R Z1498 u89 89) u94 94) u125 125),Z2767,Z3959⟩,⟨Z538,Z1751,(R u122 (R u121 Z2981 121) 122),Z4049⟩,⟨Z802,Z2054,Z3390,Z4131⟩,⟨(R u7 Z1149 7),Z2471,Z3859,(R u7 Z1149 7)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u84 Z1215 84),Z2594,Z3898⟩,⟨(R u71 Z368 71),Z1553,Z2808,Z4000⟩,⟨(R u30 Z664 30),(R Z1865 u108 108),(R (R (R Z3208 u94 94) u110 110) u125 125),Z4070⟩,⟨Z909,(R (R Z2221 u108 108) u123 123),Z3575,Z4164⟩⟩,⟨⟨Z87,(R u57 Z1251 57),Z2650,Z3923⟩,⟨Z456,Z1590,Z2859,Z4018⟩,⟨(R u7 Z723 7),(R u101 Z1898 101),Z3293,Z4091⟩,⟨(R u84 Z1019 84),Z2332,Z3670,(R u84 Z1019 84)⟩⟩,⟨⟨(R u84 Z186 84),(R u92 (R u84 Z1428 84) 92),(R u37 Z2716 37),Z3946⟩,⟨Z496,(R u37 (R u1 Z1666 1) 37),(R u57 Z2920 57),Z4035⟩,⟨Z780,(R u37 (R u7 Z1974 7) 37),Z3323,Z4115⟩,⟨Z1112,Z2409,Z3784,Z1112⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u30 Z1505 30),Z2786,Z3964⟩,⟨Z545,Z1756,(R u60 (R u57 Z3002 57) 60),Z4053⟩,⟨(R u1 Z814 1),Z2060,Z3443,Z4135⟩,⟨(R u71 Z1169 71),(R Z2485 u110 110),Z3863,(R u71 Z1169 71)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u84 Z1221 84),Z2618,Z3904⟩,⟨(R u1 Z402 1),Z1565,Z2817,Z4005⟩,⟨Z683,(R Z1870 u108 108),(R Z3233 u64 64),Z4074⟩,⟨(R Z938 u20 20),(R u60 (R u44 Z2229 44) 60),Z3614,(R Z938 u20 20)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u122 (R u92 Z1330 92) 122),(R u60 Z2661 60),Z3928⟩,⟨Z470,Z1595,(R Z2884 u64 64),Z4022⟩,⟨(R u71 Z739 71),(R u37 Z1908 37),Z3300,Z4099⟩,⟨Z1058,Z2343,Z3701,Z1058⟩⟩,⟨⟨Z287,(R u92 (R u84 Z1437 84) 92),(R u101 Z2742 101),Z3950⟩,⟨Z509,(R u101 (R u65 Z1692 65) 101),(R u57 Z2925 57),Z4040⟩,⟨Z791,(R u101 (R u71 Z2000 71) 101),Z3331,Z4120⟩,⟨(R Z1124 u94 94),Z2415,Z3826,(R Z1124 u94 94)⟩⟩,⟨⟨(R u71 Z330 71),(R u30 Z1510 30),Z2793,Z3968⟩,⟨(R Z594 u108 108),Z1761,(R u57 Z3014 57),Z4057⟩,⟨(R (R Z859 u89 89) u113 113),Z2086,Z3472,Z4140⟩,⟨(R u71 Z1175 71),(R u57 Z2493 57),Z3873,(R u71 Z1175 71)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u84 Z1225 84),(R (R Z2642 u113 113) u123 123),Z3908⟩,⟨(R u65 Z424 65),Z1572,Z2839,Z4009⟩,⟨(R (R Z703 u94 94) u110 110),(R u37 Z1882 37),Z3247,Z4080⟩,⟨(R u84 Z948 84),(R u60 (R u44 Z2237 44) 60),Z3632,(R u84 Z948 84)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R Z1363 u28 28),(R u84 Z2677 84),Z3936⟩,⟨Z478,Z1604,Z2896,Z4026⟩,⟨(R u71 Z746 71),(R u101 Z1934 101),Z3310,Z4104⟩,⟨(R Z1075 u69 69),Z2351,Z3753,(R Z1075 u69 69)⟩⟩,⟨⟨Z293,Z1487,Z2758,Z3954⟩,⟨Z523,Z1729,(R u122 (R u121 Z2977 121) 122),Z4044⟩,⟨Z797,Z2049,Z3384,Z4125⟩,⟨(R u7 Z1135 7),Z2427,Z3833,(R u7 Z1135 7)⟩⟩,⟨⟨Z334,(R u30 Z1514 30),Z2798,Z3972⟩,⟨Z631,Z1787,(R u57 Z3110 57),Z4061⟩,⟨Z884,Z2170,Z3500,Z4148⟩,⟨Z1197,Z2551,Z3880,Z1197⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1210,(R Z2567 u58 58),Z3895⟩,⟨(R u71 Z364 71),(R u30 Z1519 30),Z2804,Z3978⟩,⟨(R Z651 u69 69),Z1818,Z3158,Z4067⟩,⟨(R u84 Z902 84),(R (R Z2218 u105 105) u108 108),Z3564,Z4160⟩⟩,⟨⟨(R u65 Z68 65),(R u57 Z1242 57),Z2647,Z3920⟩,⟨Z450,Z1586,Z2855,Z4015⟩,⟨(R u7 Z716 7),(R u101 Z1892 101),(R Z3262 u123 123),Z4087⟩,⟨(R u92 (R u84 Z1001 84) 92),(R u37 Z2278 37),Z3663,(R u92 (R u84 Z1001 84) 92)⟩⟩,⟨⟨(R u84 Z183 84),(R (R Z1393 u89 89) u123 123),(R u84 Z2689 84),Z3943⟩,⟨Z485,(R u92 Z1637 92),Z2910,Z4032⟩,⟨Z761,(R u37 (R u7 Z1962 7) 37),Z3319,Z4110⟩,⟨Z1106,Z2398,Z3776,Z1106⟩⟩,⟨⟨(R u7 Z314 7),(R u30 Z1501 30),Z2770,Z3961⟩,⟨Z540,Z1752,(R u122 (R u121 Z2982 121) 122),Z4050⟩,⟨Z803,Z2055,Z3403,Z4132⟩,⟨(R u71 Z1163 71),(R (R Z2482 u108 108) u110 110),Z3860,(R u71 Z1163 71)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1217,Z2607,Z3901⟩,⟨(R u71 Z369 71),Z1557,Z2811,Z4001⟩,⟨(R u30 Z668 30),Z1867,Z3211,Z4071⟩,⟨Z917,(R (R Z2222 u105 105) u123 123),Z3589,Z4167⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1288,(R u60 Z2652 60),Z3924⟩,⟨Z458,Z1591,Z2863,Z4019⟩,⟨(R u7 Z725 7),(R u101 Z1901 101),Z3294,Z4092⟩,⟨(R Z1044 u5 5),Z2335,Z3691,(R Z1044 u5 5)⟩⟩,⟨⟨(R u84 Z187 84),(R u92 (R u84 Z1431 84) 92),Z2722,Z3947⟩,⟨Z499,(R u37 (R u1 Z1672 1) 37),(R u57 Z2922 57),Z4037⟩,⟨Z785,(R u101 (R u71 Z1988 71) 101),Z3324,Z4116⟩,⟨Z1118,Z2411,Z3801,Z1118⟩⟩,⟨⟨(R u71 Z320 71),(R u30 Z1506 30),Z2788,Z3965⟩,⟨Z546,Z1758,(R u60 (R u57 Z3003 57) 60),Z4054⟩,⟨(R u1 Z817 1),(R u57 Z2067 57),Z3460,Z4136⟩,⟨(R u71 Z1171 71),(R Z2486 u108 108),Z3864,(R u71 Z1171 71)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1222,Z2626,Z3905⟩,⟨Z410,Z1566,Z2833,Z4006⟩,⟨(R Z699 u94 94),(R u37 Z1873 37),(R Z3234 u64 64),Z4075⟩,⟨(R Z940 u20 20),(R u60 (R u44 Z2231 44) 60),Z3616,(R Z940 u20 20)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1341,(R u60 Z2664 60),Z3930⟩,⟨Z472,Z1597,(R Z2885 u64 64),Z4023⟩,⟨(R u71 Z740 71),(R u37 Z1910 37),Z3304,Z4100⟩,⟨Z1064,Z2345,Z3708,Z1064⟩⟩,⟨⟨Z289,(R (R u92 Z1443 92) u124 124),(R (R Z2748 u113 113) u125 125),Z3951⟩,⟨Z512,(R u101 (R u65 Z1698 65) 101),(R u57 Z2926 57),Z4041⟩,⟨Z794,Z2011,Z3333,Z4121⟩,⟨(R Z1126 u94 94),Z2418,Z3828,(R Z1126 u94 94)⟩⟩,⟨⟨(R u71 Z331 71),(R u30 Z1511 30),Z2794,Z3969⟩,⟨(R Z621 u5 5),Z1763,(R u57 Z3015 57),Z4058⟩,⟨Z864,Z2117,Z3475,Z4141⟩,⟨Z1177,(R u57 Z2497 57),Z3874,Z1177⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u84 Z1226 84),(R Z2643 u113 113),Z3909⟩,⟨(R (R Z436 u89 89) u105 105),Z1580,Z2841,Z4010⟩,⟨(R (R Z704 u94 94) u110 110),(R u37 (R Z1888 u5 5) 37),Z3257,Z4083⟩,⟨(R u84 Z950 84),(R u60 (R u44 Z2239 44) 60),Z3635,(R u84 Z950 84)⟩⟩,⟨⟨Z141,(R Z1364 u28 28),Z2679,Z3938⟩,⟨Z479,Z1605,Z2906,Z4027⟩,⟨(R u71 Z748 71),(R u101 Z1937 101),(R Z3311 u124 124),Z4105⟩,⟨Z1076,Z2382,Z3756,Z1076⟩⟩,⟨⟨(R Z295 u69 69),(R (R (R Z1495 u89 89) u94 94) u125 125),Z2764,Z3955⟩,⟨Z526,Z1732,(R u122 (R u121 Z2978 121) 122),Z4045⟩,⟨Z798,Z2051,Z3385,Z4128⟩,⟨(R u7 Z1137 7),Z2432,Z3835,(R u7 Z1137 7)⟩⟩,⟨⟨(R u7 Z339 7),(R u30 Z1515 30),Z2799,Z3973⟩,⟨Z635,Z1799,(R u57 Z3111 57),Z4063⟩,⟨(R Z885 u20 20),(R u44 Z2175 44),Z3501,Z4151⟩,⟨Z1198,Z2560,Z3881,Z1198⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1212,(R u122 Z2584 122),Z3896⟩,⟨(R u71 Z365 71),(R u30 Z1520 30),Z2805,Z3979⟩,⟨Z652,Z1841,(R u30 Z3178 30),Z4068⟩,⟨(R u84 Z903 84),(R (R (R Z2219 u105 105) u108 108) u123 123),Z3570,Z4161⟩⟩,⟨⟨(R u65 Z69 65),(R u57 Z1248 57),Z2648,Z3921⟩,⟨Z452,Z1588,Z2856,Z4016⟩,⟨(R u7 Z720 7),(R u101 Z1895 101),(R (R Z3263 u123 123) u125 125),Z4088⟩,⟨(R u92 (R u84 Z1004 84) 92),(R u101 Z2317 101),Z3665,(R u92 (R u84 Z1004 84) 92)⟩⟩,⟨⟨(R u84 Z184 84),(R u92 (R u84 Z1422 84) 92),(R u84 Z2692 84),Z3944⟩,⟨Z490,(R u92 Z1639 92),Z2911,Z4033⟩,⟨Z769,(R u37 (R u7 Z1971 7) 37),Z3321,Z4112⟩,⟨Z1108,Z2401,Z3778,Z1108⟩⟩,⟨⟨(R u7 Z315 7),(R u30 Z1502 30),Z2781,Z3962⟩,⟨Z541,Z1753,(R u60 (R u57 Z3000 57) 60),Z4051⟩,⟨Z804,Z2056,Z3427,Z4133⟩,⟨(R u71 Z1165 71),(R (R Z2483 u108 108) u110 110),Z3861,(R u71 Z1165 71)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u84 Z1219 84),Z2615,Z3902⟩,⟨(R u71 Z370 71),Z1560,Z2813,Z4002⟩,⟨Z679,(R Z1868 u108 108),Z3231,Z4072⟩,⟨Z932,(R u60 (R u44 Z2226 44) 60),Z3601,Z932⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u30 Z1305 30),(R u60 Z2655 60),Z3926⟩,⟨Z459,Z1592,(R Z2880 u64 64),Z4020⟩,⟨Z728,(R u101 (R Z1904 u69 69) 101),Z3298,Z4094⟩,⟨Z1051,Z2336,Z3692,Z1051⟩⟩,⟨⟨Z284,(R u92 Z1432 92),(R u101 Z2729 101),Z3948⟩,⟨Z503,(R u37 (R u1 Z1677 1) 37),(R u57 Z2923 57),Z4038⟩,⟨Z787,(R u101 (R u71 Z1997 71) 101),Z3325,Z4117⟩,⟨Z1121,Z2412,Z3803,Z1121⟩⟩,⟨⟨(R u71 Z321 71),(R u30 Z1507 30),Z2790,Z3966⟩,⟨(R Z567 u28 28),Z1759,(R u57 Z3010 57),Z4055⟩,⟨(R u65 Z843 65),(R u57 Z2070 57),Z3469,Z4138⟩,⟨(R u71 Z1172 71),(R (R Z2487 u108 108) u110 110),Z3866,(R u71 Z1172 71)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1223,Z2639,Z3906⟩,⟨(R u65 Z415 65),Z1568,Z2834,Z4007⟩,⟨(R (R Z701 u94 94) u110 110),(R u37 Z1879 37),(R Z3235 u64 64),Z4077⟩,⟨(R u84 Z944 84),(R u60 (R u44 Z2233 44) 60),Z3619,(R u84 Z944 84)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1358,Z2674,Z3932⟩,⟨Z473,Z1598,Z2888,Z4024⟩,⟨(R u71 Z742 71),(R u37 Z1913 37),Z3305,Z4102⟩,⟨Z1067,Z2346,Z3746,Z1067⟩⟩,⟨⟨Z290,Z1447,Z2753,Z3952⟩,⟨Z515,Z1712,(R u57 Z2927 57),Z4042⟩,⟨Z795,Z2033,Z3339,Z4123⟩,⟨(R Z1127 u94 94),Z2420,Z3829,(R Z1127 u94 94)⟩⟩,⟨⟨(R u71 Z332 71),(R u30 Z1512 30),Z2795,Z3970⟩,⟨Z628,Z1765,(R (R u60 (R (R Z3074 u28 28) u58 58) 60) u64 64),Z4059⟩,⟨Z873,(R Z2142 u58 58),Z3491,Z4142⟩,⟨Z1182,Z2541,Z3875,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u84 Z1227 84),(R (R Z2644 u113 113) u123 123),Z3910⟩,⟨Z440,Z1581,Z2843,Z4011⟩,⟨(R u7 Z710 7),(R u101 Z1889 101),(R (R Z3258 u123 123) u125 125),Z4084⟩,⟨(R u84 Z952 84),(R u60 (R u44 Z2240 44) 60),Z3645,(R u84 Z952 84)⟩⟩,⟨⟨(R u84 Z179 84),(R Z1365 u28 28),(R u84 Z2680 84),Z3939⟩,⟨Z482,Z1606,Z2907,Z4028⟩,⟨(R u71 Z749 71),(R u101 Z1938 101),(R Z3312 u124 124),Z4106⟩,⟨(R u30 Z1087 30),Z2385,Z3757,(R u30 Z1087 30)⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R Z1496 u89 89) u94 94) u125 125),Z2765,Z3956⟩,⟨Z529,Z1734,(R u122 (R u121 Z2979 121) 122),Z4046⟩,⟨Z799,Z2052,Z3386,Z4129⟩,⟨(R u7 Z1146 7),Z2435,Z3854,(R u7 Z1146 7)⟩⟩,⟨⟨(R u7 Z343 7),(R u30 Z1516 30),Z2800,Z3974⟩,⟨Z637,Z1813,(R u57 Z3116 57),Z4064⟩,⟨(R u84 Z891 84),Z2188,Z3505,Z4152⟩,⟨Z1202,(R Z2562 u58 58),Z3882,Z1202⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479771 ok2479771)
