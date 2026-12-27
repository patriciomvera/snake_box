import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s1568646 : Store4 := (node (node (node (node (node (node (lf 141839281831940) (lf 3424537) (lf 141839281831940) (lf 141839281831940)) (lf 1351717) (lf 12953575613) (lf 15101321437)) (node (node (lf 5436088337) (lf 3457353) (lf 5436088337) (lf 5436088337)) (lf 8560081976655523119240) (lf 181426532859980) (lf 7047258153)) (node (node (lf 819742003801809042) (lf 3375485) (lf 819742003801809042) (lf 819742003801809042)) (lf 3288670225) (lf 119311307415701) (lf 7449747505)) (node (node (lf 4228128799) (lf 109963377180726) (lf 4228128799) (lf 4228128799)) (lf 68723839311931) (lf 16846135515) (lf 1711436585663037500))) (node (node (node (lf 10000375941) (lf 3227943) (lf 10000375941) (lf 10000375941)) (lf 774711505958748292) (lf 125907840344261) (lf 15772475619)) (node (node (lf 10403094675) (lf 3359063) (lf 10403094675) (lf 10403094675)) (lf 1053937981860438178) (lf 14832738445) (lf 7449960547)) (node (node (lf 84628054252196339615170568) (lf 1245208) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 3959840787) (lf 122610110881991) (lf 811091)) (node (node (lf 12819095703) (lf 123158724870216) (lf 12819095703) (lf 12819095703)) (lf 1135012671898730668) (lf 68725718556701) (lf 1720444884563509310))) (node (node (node (lf 9740205152083120300036) (lf 3473719) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 127005338443943) (lf 179226167279687) (lf 9003074085041039229092)) (node (node (lf 117108257235091) (lf 3514795) (lf 117108257235091) (lf 117108257235091)) (lf 6936768500368374268044) (lf 1728595) (lf 8389501005)) (node (node (lf 1269787) (lf 125354795368476) (lf 1269787) (lf 1269787)) (lf 100617327796375) (lf 53332287332377) (lf 8389566565)) (node (node (lf 53330676293649) (lf 125359358771296) (lf 53330676293649) (lf 53330676293649)) (lf 69823216705567) (lf 1826911) (lf 3195139))) (node (node (node (lf 9887797121270329483268) (lf 3408193) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 31338833158153) (lf 99135164195684672269221896) (lf 128108608413863)) (node (node (lf 47830836387863) (lf 3211631) (lf 47830836387863) (lf 47830836387863)) (lf 12819226795) (lf 51133264076869) (lf 7449927727)) (node (node (lf 85837127663781805736230924) (lf 123156845821996) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 11584834534455804051482) (lf 119311307448473) (lf 2007257)) (node (lf 8265006124671624773784) (lf 140200551833759) (lf 1144037465621446814) (lf 3162383)))) (node (node (node (node (lf 10872832132) (lf 3195163) (lf 10872832132) (lf 10872832132)) (lf 24741763391493) (lf 1613893) (lf 15101305041)) (node (node (lf 10805715085) (lf 3195211) (lf 10805715085) (lf 10805715085)) (lf 1400875) (lf 15705260236) (lf 128108608659657)) (node (node (lf 1253401) (lf 3473789) (lf 1253401) (lf 1253401)) (lf 106114751783081) (lf 9002984002601856041108) (lf 1657385143260479568)) (node (node (lf 6375596059) (lf 125356540198966) (lf 6375596059) (lf 6375596059)) (lf 68723839311917) (lf 9224371956933029675162) (lf 14020088509751603462204))) (node (node (node (lf 13221666949) (lf 3375401) (lf 13221666949) (lf 13221666949)) (lf 56627600613411) (lf 125907571875973) (lf 1876069)) (node (node (lf 7748434236364146507923) (lf 3490135) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 90673421238059478307651620) (lf 5436448841) (lf 16846282987)) (node (node (lf 84122774184073) (lf 117657945423896) (lf 84122774184073) (lf 84122774184073)) (lf 12550824099) (lf 999917878962176150) (lf 2056437)) (node (node (lf 35736342749213) (lf 139651399532616) (lf 35736342749213) (lf 35736342749213)) (lf 35738356244535) (lf 139103053766813) (lf 17114718431))) (node (node (node (lf 92919001325701) (lf 3227961) (lf 92919001325701) (lf 92919001325701)) (lf 127005875298467) (lf 14362935495) (lf 9003074085041038983332)) (node (node (lf 117108257235077) (lf 3424613) (lf 117108257235077) (lf 117108257235077)) (lf 8707709974640019669132) (lf 6107619411) (lf 130307900350637)) (node (node (lf 87421711769747) (lf 100066832859176) (lf 87421711769747) (lf 87421711769747)) (lf 104465887019158) (lf 119311441764553) (lf 2007269)) (node (node (lf 123705863954589) (lf 138553766936676) (lf 123705863954589) (lf 123705863954589)) (lf 106115691405495) (lf 53332690001951) (lf 3285391))) (node (node (node (lf 112711552868493) (lf 3522881) (lf 112711552868493) (lf 112711552868493)) (lf 89464347826477860678582280) (lf 99135754527527676485861384) (lf 1071984270166999206)) (node (node (lf 10256632915856673923090) (lf 3441009) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 16040583343) (lf 102762974726248130400632900) (lf 13503584176538450182190)) (node (node (lf 103914386186389) (lf 1523770) (lf 103914386186389) (lf 103914386186389)) (lf 105015911211163) (lf 15101272217) (lf 16980599019)) (node (lf 2617548835) (lf 35738356260921) (lf 53332690051153) (lf 3293455)))) (node (node (node (node (lf 4630585349) (lf 3522845) (lf 4630585349) (lf 4630585349)) (lf 10773348923201055662084) (lf 46734143692805) (lf 6913040483)) (node (node (lf 11879587985) (lf 3178833) (lf 11879587985) (lf 11879587985)) (lf 10994520702001000833058) (lf 5167947789) (lf 128108608430249)) (node (node (lf 31338296188951) (lf 3383707) (lf 31338296188951) (lf 31338296188951)) (lf 106114751733905) (lf 52232641372183) (lf 1657384043480219696)) (node (node (lf 86441664369572614550798358) (lf 109964048269376) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 11658900734477227884572) (lf 53332555816989) (lf 16980484285))) (node (node (node (lf 22541666164741) (lf 3506473) (lf 22541666164741) (lf 22541666164741)) (lf 56628540203047) (lf 125908377182341) (lf 107598678076773038304280612)) (node (node (lf 46731190509587) (lf 3277151) (lf 46731190509587) (lf 46731190509587)) (lf 103915460059301) (lf 5436416017) (lf 1941613)) (node (node (lf 119307280507017) (lf 138548666662936) (lf 119307280507017) (lf 119307280507017)) (lf 34638307581975) (lf 1777753) (lf 2056419)) (node (node (lf 18143888220177) (lf 126458065109076) (lf 18143888220177) (lf 18143888220177)) (lf 35738356211759) (lf 123709890863261) (lf 2089213))) (node (node (node (lf 110511187435657) (lf 3440955) (lf 110511187435657) (lf 110511187435657)) (lf 1035927981531660455) (lf 44535120453701) (lf 65428391780423)) (node (node (lf 954846693886673028) (lf 3359079) (lf 954846693886673028) (lf 954846693886673028)) (lf 4228259887) (lf 14295916691) (lf 130307497500845)) (node (node (lf 120409073885339) (lf 123156577386536) (lf 120409073885339) (lf 120409073885339)) (lf 35737953558569) (lf 15101272279) (lf 16443547861)) (node (node (lf 106113677893785) (lf 139654889193596) (lf 106113677893785) (lf 106113677893785)) (lf 106115691372719) (lf 12913153249393756520478) (lf 3449251))) (node (node (node (lf 1302673) (lf 3342661) (lf 1302673) (lf 1302673)) (lf 128104447402149) (lf 119310502125705) (lf 1908841)) (node (node (lf 118207768879251) (lf 3539313) (lf 118207768879251) (lf 118207768879251)) (lf 35737416622121) (lf 102762974726246480931749908) (lf 139654017663206)) (node (node (lf 8117288054694580748428) (lf 1753174) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 9224227824150620029098) (lf 6376104027) (lf 17114816731)) (node (lf 87650737709102135901454371) (lf 35738222010417) (lf 53332689952801) (lf 3227925)))) (node (node (node (node (lf 9463472261) (lf 3227941) (lf 9463472261) (lf 9463472261)) (lf 95119098552453) (lf 11953868503918762827780) (lf 6913024035)) (node (node (lf 1204243) (lf 3424597) (lf 1204243) (lf 1204243)) (lf 102815948431523) (lf 14832738501) (lf 15638012073)) (node (node (lf 31338296188937) (lf 3506559) (lf 31338296188937) (lf 31338296188937)) (lf 3959873587) (lf 103367511405016791359471638) (lf 958515)) (node (node (lf 14966595743) (lf 125357211287616) (lf 14966595743) (lf 14966595743)) (lf 139100906021037) (lf 53332555767837) (lf 69826975227967))) (node (node (node (lf 40133852274697) (lf 3522861) (lf 40133852274697) (lf 40133852274697)) (lf 96218610196643) (lf 1026937276696404100) (lf 128108474425541)) (node (node (lf 46731190509573) (lf 3408225) (lf 46731190509573) (lf 46731190509573)) (lf 103915728511141) (lf 123709085556881) (lf 59930565189677)) (node (node (lf 972865490711134356) (lf 109961632350236) (lf 972865490711134356) (lf 972865490711134356)) (lf 93696104703966975552176150) (lf 53332287348809) (lf 1859763)) (node (node (lf 53330676293661) (lf 125358687682646) (lf 53330676293661) (lf 53330676293661)) (lf 69823350956063) (lf 139103053717661) (lf 2072769))) (node (node (node (lf 900803498022609028) (lf 3326269) (lf 900803498022609028) (lf 900803498022609028)) (lf 31338833174565) (lf 48933703852101) (lf 108203214755541699262988326)) (node (node (lf 17044108140563) (lf 3506535) (lf 17044108140563) (lf 17044108140563)) (lf 11879702695) (lf 981902380739747986) (lf 1957999)) (node (node (lf 33537319477269) (lf 139649252048936) (lf 33537319477269) (lf 33537319477269)) (lf 1405158271937331240) (lf 14564384921) (lf 7986798679)) (node (lf 123708011454621) (lf 140200551866551) (lf 140202699612375) (lf 3383707))) (node (node (node (lf 1187857) (lf 3342663) (lf 1187857) (lf 1187857)) (lf 97318121808009) (lf 8560226109437932765320) (lf 7047274569)) (node (node (lf 100615985488019) (lf 3252619) (lf 100615985488019) (lf 100615985488019)) (lf 3288703017) (lf 119311307530389) (lf 7449976937)) (node (node (lf 8117414157133615890572) (lf 2064508) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 9224227823600260169882) (lf 6107586587) (lf 9372081034554964132026)) (node (lf 11476983971) (lf 11806208975238779568160) (lf 12986944728738600517664) (lf 3277079))))) (node (node (node (node (node (lf 1204357) (lf 3473689) (lf 1204357) (lf 1204357)) (lf 24741763391523) (lf 12953575601) (lf 15101321425)) (node (node (lf 5436219409) (lf 3490121) (lf 5436219409) (lf 5436219409)) (lf 1044928033423917192) (lf 1794253) (lf 57731139051561)) (node (node (lf 963857191877664914) (lf 3391869) (lf 963857191877664914) (lf 963857191877664914)) (lf 4362477585) (lf 9003002018649834406084) (lf 7315726385)) (node (node (lf 6375612447) (lf 116560447045686) (lf 6375612447) (lf 6375612447)) (lf 68723570860077) (lf 14832853147) (lf 1711436585662906428))) (node (node (node (lf 11074117765) (lf 3260711) (lf 11074117765) (lf 11074117765)) (lf 1026915284114751620) (lf 112713432342661) (lf 15504007331)) (node (node (lf 10403111059) (lf 3408215) (lf 10403111059) (lf 10403111059)) (lf 1053944579064430763) (lf 15906480269) (lf 13355938164705535475754)) (node (node (lf 84628054252200188107210760) (lf 100065759117336) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 12550856883) (lf 119311441649815) (lf 811059)) (node (node (lf 14966579351) (lf 125357748158536) (lf 14966579351) (lf 14966579351)) (lf 1135012671898730652) (lf 123709890977949) (lf 1720444884026638398))) (node (node (node (lf 84122371432581) (lf 3506487) (lf 84122371432581) (lf 84122371432581)) (lf 127005875314855) (lf 179227241021511) (lf 8707908163813707907236)) (node (node (lf 117108525670547) (lf 3539297) (lf 117108525670547) (lf 117108525670547)) (lf 8707709976289488486564) (lf 5839167571) (lf 8389500973)) (node (node (lf 32437673631771) (lf 126454307012636) (lf 32437673631771) (lf 32437673631771)) (lf 105015642742935) (lf 48933972287513) (lf 8389566549)) (node (node (lf 87046200935750735069642768) (lf 126458870415456) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 69823216672815) (lf 53332690034775) (lf 3227907))) (node (node (node (lf 86321394720901) (lf 3440961) (lf 86321394720901) (lf 86321394720901)) (lf 57727112224777) (lf 99135754491495030974873608) (lf 131407143526599)) (node (node (lf 47832447000599) (lf 3285391) (lf 47832447000599) (lf 47832447000599)) (lf 16040452267) (lf 51133264076821) (lf 8523735087)) (node (node (lf 88521223397525) (lf 126455380754476) (lf 88521223397525) (lf 88521223397525)) (lf 11584834534455803985946) (lf 14564368537) (lf 1908953)) (node (lf 8265006124671624741008) (lf 9371810785588751483038) (lf 1144036915530088606) (lf 3211535)))) (node (node (node (node (lf 1089541) (lf 3244315) (lf 1089541) (lf 1089541)) (lf 55528357437477) (lf 46734412161093) (lf 15101272225)) (node (node (lf 10805715081) (lf 3244363) (lf 10805715081) (lf 10805715081)) (lf 32438613270563) (lf 1679437) (lf 128108608659625)) (node (node (lf 18143619768341) (lf 3506557) (lf 18143619768341) (lf 18143619768341)) (lf 106114751766697) (lf 9003002017000365523092) (lf 1657385143260479536)) (node (node (lf 4228112407) (lf 126456051843126) (lf 4228112407) (lf 4228112407)) (lf 68723839311901) (lf 1810525) (lf 16980599021))) (node (node (node (lf 13221798021) (lf 3408169) (lf 13221798021) (lf 13221798021)) (lf 30239724216359) (lf 125908377247941) (lf 57731139018789)) (node (node (lf 1220629) (lf 3539287) (lf 1220629) (lf 1220629)) (lf 97318390292645) (lf 6510223437) (lf 16040943787)) (node (node (lf 119307280507029) (lf 123155503644696) (lf 119307280507029) (lf 119307280507029)) (lf 12550824083) (lf 972895731106496662) (lf 2007267)) (node (node (lf 35736342749209) (lf 117661971955796) (lf 35736342749209) (lf 35736342749209)) (lf 35738356244527) (lf 123709890928845) (lf 17114718399))) (node (node (node (lf 110511187370117) (lf 3277113) (lf 110511187370117) (lf 110511187370117)) (lf 127005875364007) (lf 15436677319) (lf 1892455)) (node (node (lf 117108525670533) (lf 3457381) (lf 117108525670533) (lf 117108525670533)) (lf 8707709976289488437388) (lf 5839151123) (lf 139104127639725)) (node (node (lf 102815008792731) (lf 109962437656616) (lf 102815008792731) (lf 102815008792731)) (lf 100617260679318) (lf 14564384981) (lf 2007253)) (node (node (lf 106113677910169) (lf 139653278580836) (lf 106113677910169) (lf 106113677910169)) (lf 106115691405487) (lf 69825498701855) (lf 3293443))) (node (node (node (lf 95118293049477) (lf 3547567) (lf 95118293049477) (lf 95118293049477)) (lf 89464347826477860678565896) (lf 128106595147973) (lf 1044962122311188646)) (node (node (lf 10256777031044749778962) (lf 3457393) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 8781505959783715651750) (lf 102762089264516544363790356) (lf 140203773485287)) (node (node (lf 121506572230805) (lf 1572928) (lf 121506572230805) (lf 121506572230805)) (lf 138001528610971) (lf 14564270233) (lf 16980599003)) (node (lf 2885984291) (lf 35738356260913) (lf 53332690051105) (lf 3326223)))) (node (node (node (node (lf 4630618117) (lf 3522847) (lf 4630618117) (lf 4630618117)) (lf 95119098552483) (lf 55530236715013) (lf 7181475939)) (node (node (lf 14027071633) (lf 3211601) (lf 14027071633) (lf 14027071633)) (lf 10994736874783114616866) (lf 14027432133) (lf 15638241481)) (node (node (lf 18143619751945) (lf 3408255) (lf 18143619751945) (lf 18143619751945)) (lf 864788446912544912) (lf 65427317907479) (lf 974965)) (node (node (lf 10805829787) (lf 116561118134336) (lf 10805829787) (lf 10805829787)) (lf 106115557187757) (lf 68725718605909) (lf 16980353213))) (node (node (node (lf 40133852209157) (lf 3522857) (lf 40133852209157) (lf 40133852209157)) (lf 10846928735012546469922) (lf 1026937276964864197) (lf 107598382910851810972958756)) (node (node (lf 15944596496389) (lf 3318163) (lf 15944596496389) (lf 15944596496389)) (lf 95119232770189) (lf 6510223377) (lf 7315742821)) (node (node (lf 88520954912905) (lf 139648178307096) (lf 88520954912905) (lf 88520954912905)) (lf 93694038668630720082395158) (lf 53332287348821) (lf 2056403)) (node (node (lf 35736342732825) (lf 138552693194836) (lf 35736342732825) (lf 35736342732825)) (lf 35738356211743) (lf 139103322218653) (lf 2089185))) (node (node (node (lf 110512261177481) (lf 3506491) (lf 110512261177481) (lf 110512261177481)) (lf 1035927981531652258) (lf 57729259987013) (lf 61029808136231)) (node (node (lf 954848892909928580) (lf 3408231) (lf 954848892909928580) (lf 954848892909928580)) (lf 7449468971) (lf 14698602707) (lf 139104127393965)) (node (node (lf 120409073868947) (lf 125355600674856) (lf 120409073868947) (lf 120409073868947)) (lf 35737953558553) (lf 123709622509721) (lf 8523800679)) (node (lf 123705863938201) (lf 106115691372703) (lf 12913288357382577635358) (lf 3482023))) (node (node (node (lf 1433745) (lf 3211591) (lf 1433745) (lf 1433745)) (lf 97318121824393) (lf 119310502109321) (lf 7047274597)) (node (node (lf 100615985504407) (lf 3359091) (lf 100615985504407) (lf 100615985504407)) (lf 3288719401) (lf 102762974726248130400518164) (lf 131407344877742)) (node (node (lf 8117414157133615939732) (lf 1835104) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 9224227824150620029082) (lf 6241869907) (lf 17114816699)) (node (lf 11208532131) (lf 35738221944865) (lf 53332555800657) (lf 3277077)))) (node (node (node (node (lf 10000343173) (lf 3309861) (lf 10000343173) (lf 10000343173)) (lf 125905692598437) (lf 11953940561512800755716) (lf 15504023779)) (node (node (lf 1543675923) (lf 3473749) (lf 1543675923) (lf 1543675923)) (lf 129205167038635) (lf 15906480325) (lf 1049465172316979368)) (node (node (lf 48930482233353) (lf 3539327) (lf 48930482233353) (lf 48930482233353)) (lf 3691405347) (lf 103367511432038939215052822) (lf 974947)) (node (node (lf 10671579287) (lf 138551351017536) (lf 10671579287) (lf 10671579287)) (lf 139100906021021) (lf 68725987057741) (lf 69826438225983))) (node (node (node (lf 40134926016521) (lf 3359031) (lf 40134926016521) (lf 40134926016521)) (lf 100616656707747) (lf 1026937276964839556) (lf 130307497681093)) (node (node (lf 10182728842672787832836) (lf 3440993) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 130304007577765) (lf 123709085524113) (lf 8389501029)) (node (node (lf 972861642219094152) (lf 116558702215196) (lf 972861642219094152) (lf 972861642219094152)) (lf 93696104730989123407757334) (lf 53332287348761) (lf 1728691)) (node (node (lf 35736342700049) (lf 126458199326806) (lf 35736342700049) (lf 35736342700049)) (lf 34638576148527) (lf 139103053652125) (lf 1843393))) (node (node (node (lf 900812294115631236) (lf 3277119) (lf 900812294115631236) (lf 900812294115631236)) (lf 31339370061863) (lf 44535120437257) (lf 108203214782563847118569510)) (node (node (lf 30238247673875) (lf 3539303) (lf 30238247673875) (lf 30238247673875)) (lf 12819243183) (lf 1744981) (lf 7449960551)) (node (node (lf 51131384569877) (lf 1409068) (lf 51131384569877) (lf 51131384569877)) (lf 1531963) (lf 123709622493385) (lf 7986798647)) (node (lf 106113677861009) (lf 140200551866543) (lf 140202699579551) (lf 3178761))) (node (node (node (lf 2214731785) (lf 3375433) (lf 2214731785) (lf 2214731785)) (lf 128104447385737) (lf 8560262138234951729288) (lf 7047274537)) (node (node (lf 118208171532435) (lf 3449251) (lf 118208171532435) (lf 118208171532435)) (lf 4362477613) (lf 121510330785989) (lf 7449976913)) (node (node (lf 1302559) (lf 2080894) (lf 1302559) (lf 1302559)) (lf 1548349) (lf 12765570287955625000986) (lf 2072701)) (node (lf 15235080355) (lf 11806208975238779502624) (lf 12986944728738600452128) (lf 3326231))))) (node (node (node (node (node (lf 1335429) (lf 3490073) (lf 1335429) (lf 1335429)) (lf 55528088969251) (lf 12953575585) (lf 15101321377)) (node (node (lf 82209907429036952849055752) (lf 3539273) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1044931881915957384) (lf 1925325) (lf 7047028777)) (node (node (lf 963870386419859607) (lf 3416479) (lf 963870386419859607) (lf 963870386419859607)) (lf 97318524526761) (lf 8117540287063797563540) (lf 7315529777)) (node (node (lf 2080595991) (lf 117659958689846) (lf 2080595991) (lf 2080595991)) (lf 68723570860061) (lf 16846151899) (lf 1711436585126035516))) (node (node (node (lf 13221601413) (lf 3309863) (lf 13221601413) (lf 13221601413)) (lf 1368103) (lf 125908377215173) (lf 15772442787)) (node (node (lf 14161207443) (lf 3424599) (lf 14161207443) (lf 14161207443)) (lf 1417261) (lf 8707854109071898083468) (lf 16040960235)) (node (node (lf 84628054252200188107194376) (lf 105563317338136) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 12282388643) (lf 122609976533143) (lf 679987)) (node (node (lf 14966841503) (lf 126457259802696) (lf 14966841503) (lf 14966841503)) (lf 1135012671898615964) (lf 139103053766869) (lf 17114816735))) (node (node (node (lf 92918464454789) (lf 3522871) (lf 92918464454789) (lf 92918464454789)) (lf 100617059360931) (lf 179227241136199) (lf 9003056068993060733092)) (node (node (lf 86321931657349) (lf 3375461) (lf 86321931657349) (lf 86321931657349)) (lf 8707655931444491223180) (lf 6107603027) (lf 68726792429613)) (node (node (lf 50031738724379) (lf 139648446742556) (lf 50031738724379) (lf 50031738724379)) (lf 855784546461073558) (lf 53332287234073) (lf 7852564565)) (node (node (lf 88521357631641) (lf 138553498501216) (lf 88521357631641) (lf 88521357631641)) (lf 69823216672799) (lf 69825498701915) (lf 3252619))) (node (node (node (lf 95117487743109) (lf 3473729) (lf 95117487743109) (lf 95117487743109)) (lf 89464347826477860678582308) (lf 99135754527523827993837576) (lf 127008828350631)) (node (node (lf 47832446984211) (lf 3375473) (lf 47832446984211) (lf 47832446984211)) (lf 12819226791) (lf 51132995510293) (lf 69826438324327)) (node (node (lf 88521223397517) (lf 138550008840236) (lf 88521223397517) (lf 88521223397517)) (lf 11584825526706189451290) (lf 15101272265) (lf 16376463576)) (node (lf 8265006124671490523280) (lf 9371810785588483047582) (lf 1843297) (lf 3244303)))) (node (node (node (node (lf 872488965) (lf 3277083) (lf 872488965) (lf 872488965)) (lf 55528088969221) (lf 55530505183301) (lf 8302034753247350751392)) (node (node (lf 11879456905) (lf 3260747) (lf 11879456905) (lf 11879456905)) (lf 58826892337187) (lf 5436448837) (lf 15638257865)) (node (node (lf 31337759301653) (lf 3539325) (lf 31337759301653) (lf 31337759301653)) (lf 97318390276241) (lf 9003002018649834291348) (lf 1657385143260282928)) (node (node (lf 6375596055) (lf 139650191573046) (lf 6375596055) (lf 6375596055)) (lf 68723570745373) (lf 53332555817045) (lf 16980599005))) (node (node (node (lf 7231862348606289805445) (lf 3424553) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 56628003282983) (lf 117111747289221) (lf 59930162274341)) (node (node (lf 15944596496403) (lf 3359067) (lf 15944596496403) (lf 15944596496403)) (lf 103915728511147) (lf 6510223433) (lf 15772442795)) (node (node (lf 88520954929289) (lf 125354526933016) (lf 88520954929289) (lf 88520954929289)) (lf 1499191) (lf 999917878962077846) (lf 2007251)) (node (node (lf 53328528793625) (lf 123159530176596) (lf 53328528793625) (lf 53328528793625)) (lf 35738356244511) (lf 139103322218709) (lf 17114587327))) (node (node (node (lf 110512261111941) (lf 3359035) (lf 110512261111941) (lf 110512261111941)) (lf 819750800968704162) (lf 15436792007) (lf 57731273252903)) (node (node (lf 702645114753925252) (lf 3506533) (lf 702645114753925252) (lf 702645114753925252)) (lf 3288719403) (lf 14430150867) (lf 139104127590605)) (node (node (lf 102814874558611) (lf 116559507521576) (lf 102814874558611) (lf 102814874558611)) (lf 104465886920854) (lf 119311441764505) (lf 16980549861)) (node (node (lf 123705863954585) (lf 138553901154406) (lf 123705863954585) (lf 123705863954585)) (lf 106115691405471) (lf 69825364451415) (lf 3326211))) (node (node (node (lf 112711552966797) (lf 3178821) (lf 112711552966797) (lf 112711552966797)) (lf 97318121824421) (lf 110514274869385) (lf 1071984270166769830)) (node (node (lf 10256777044239291965458) (lf 3482023) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 1450033) (lf 102762974726248130400632852) (lf 131407411994799)) (node (node (lf 121508719730837) (lf 1638472) (lf 121508719730837) (lf 121508719730837)) (lf 102816351084699) (lf 8265118743802991411352) (lf 16980598971)) (node (lf 2886000675) (lf 35738356260897) (lf 53332690018385) (lf 3490065)))) (node (node (node (node (lf 4630683653) (lf 3178785) (lf 4630683653) (lf 4630683653)) (lf 125905424130211) (lf 55531042086981) (lf 6778806307)) (node (node (lf 14027202705) (lf 3375445) (lf 14027202705) (lf 14027202705)) (lf 10994736881380318601250) (lf 14832771277) (lf 15638241449)) (node (node (lf 31338296188949) (lf 3441023) (lf 31338296188949) (lf 31338296188949)) (lf 864788446912512144) (lf 103367511432038939215151174) (lf 958563)) (node (node (lf 10805829783) (lf 117660629778496) (lf 10805829783) (lf 10805829783)) (lf 106115557187741) (lf 53332555767885) (lf 9335178535360133824700))) (node (node (node (lf 40134925950981) (lf 3195179) (lf 40134925950981) (lf 40134925950981)) (lf 10847144907794660253730) (lf 954875284611965060) (lf 107598678058756990325784612)) (node (node (lf 46731190542357) (lf 3342687) (lf 46731190542357) (lf 46731190542357)) (lf 130303739125925) (lf 12396644407632368042000) (lf 8389501035)) (node (node (lf 720660063086346376) (lf 94568469331996) (lf 720660063086346376) (lf 720660063086346376)) (lf 93696104730989123407855654) (lf 48934106603593) (lf 2056371)) (node (node (lf 53328528777241) (lf 139652204838996) (lf 53328528777241) (lf 53328528777241)) (lf 69823350956087) (lf 139103053717709) (lf 2089153))) (node (node (node (lf 110512261243017) (lf 3195197) (lf 110512261243017) (lf 110512261243017)) (lf 1384489) (lf 40136939708425) (lf 108203214782563847118798918)) (node (node (lf 954848893111279748) (lf 3424615) (lf 954848893111279748) (lf 954848893111279748)) (lf 7449468967) (lf 14430134419) (lf 1135037413930598604)) (node (node (lf 981871590655615122) (lf 126455112319016) (lf 981871590655615122) (lf 981871590655615122)) (lf 31339772715033) (lf 14564384969) (lf 8523800663)) (node (lf 106113677893777) (lf 105015911309487) (lf 123710025195735) (lf 3514795))) (node (node (node (lf 1433759) (lf 3227975) (lf 1433759) (lf 1433759)) (lf 128104984289447) (lf 8560262142083443769540) (lf 57731273498697)) (node (node (lf 118208171548823) (lf 3391859) (lf 118208171548823) (lf 118208171548823)) (lf 4362477615) (lf 121510599237843) (lf 139654017663150)) (node (node (lf 8117414157133615939724) (lf 1867876) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 9224227824150619963546) (lf 6241869851) (lf 16846250171)) (node (lf 11476967587) (lf 35737953509409) (lf 53332287299617) (lf 3211543)))) (node (node (node (node (lf 11074084997) (lf 3326245) (lf 11074084997) (lf 11074084997)) (lf 125905424130181) (lf 11953940565911115702276) (lf 15772459235)) (node (node (lf 1812127763) (lf 3490133) (lf 1812127763) (lf 1812127763)) (lf 102816082649251) (lf 13758931085) (lf 1925227)) (node (node (lf 84626873552489231146975240) (lf 92369177608216) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 3691405331) (lf 103367511432038389123694614) (lf 974931)) (node (node (lf 12819095707) (lf 116561655005256) (lf 12819095707) (lf 12819095707)) (lf 106115557073053) (lf 68725987057693) (lf 1720444884563640414))) (node (node (node (lf 40134926082057) (lf 3408183) (lf 40134926082057) (lf 40134926082057)) (lf 127004935774371) (lf 1630279) (lf 130307766132901)) (node (node (lf 10182981046450943836164) (lf 3473761) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 130304812884133) (lf 123159329734856) (lf 7315693645)) (node (node (lf 972865490711134344) (lf 117658213859356) (lf 972865490711134344) (lf 972865490711134344)) (lf 93696104730988573316399126) (lf 48934106505241) (lf 1126034062429536434)) (node (node (lf 53328528744465) (lf 138552827412566) (lf 53328528744465) (lf 53328528744465)) (lf 69823216705591) (lf 9298167940976811344076) (lf 139654889996480))) (node (node (node (lf 900812294652502148) (lf 3350935) (lf 900812294652502148) (lf 900812294652502148)) (lf 31339370061861) (lf 48933703852041) (lf 128108608643239)) (node (node (lf 47830433718291) (lf 3359083) (lf 47830433718291) (lf 47830433718291)) (lf 16040468655) (lf 51132995624981) (lf 8523735147)) (node (node (lf 85837127537679366701088780) (lf 109962706092076) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 34638576115755) (lf 15101272277) (lf 7986667575)) (node (lf 123705863905425) (lf 140200551866527) (lf 1008928926708973726) (lf 3227913))) (node (node (node (lf 3288473609) (lf 3408201) (lf 3288473609) (lf 3288473609)) (lf 792726454291169416) (lf 8560262142083443769480) (lf 57731273269289)) (node (node (lf 118209782145171) (lf 3187075) (lf 118209782145171) (lf 118209782145171)) (lf 35737416572945) (lf 117112149942421) (lf 7449976881)) (node (node (lf 2214846491) (lf 102266795671606) (lf 2214846491) (lf 2214846491)) (lf 35738222026797) (lf 14967087323) (lf 68726792364093)) (node (lf 15235113123) (lf 11806208975238511067168) (lf 12986944728738332016672) (lf 3375385))))) (node (node (node (node (node (lf 1335443) (lf 3522841) (lf 1335443) (lf 1335443)) (lf 55528357404707) (lf 869299194305052832) (lf 15101305049)) (node (node (lf 9731940489) (lf 3162443) (lf 9731940489) (lf 9731940489)) (lf 1044931881915941000) (lf 1925339) (lf 15638257893)) (node (node (lf 963870386419851410) (lf 3441021) (lf 963870386419851410) (lf 963870386419851410)) (lf 106114751783085) (lf 9003002018649834406036) (lf 7047094321)) (node (node (lf 4228112411) (lf 123157516910646) (lf 4228112411) (lf 4228112411)) (lf 35738221912093) (lf 14967070875) (lf 14020088509751603462204))) (node (node (node (lf 11074183301) (lf 3326247) (lf 11074183301) (lf 11074183301)) (lf 30239321546787) (lf 117111478853765) (lf 1053968771944571042)) (node (node (lf 14161240211) (lf 3473751) (lf 14161240211) (lf 14161240211)) (lf 33538393350181) (lf 1712209) (lf 15906726059)) (node (node (lf 88520954929301) (lf 116558433779736) (lf 88520954929301) (lf 88520954929301)) (lf 12282388627) (lf 999917878962176198) (lf 13651122103079349665842)) (node (node (lf 1318945) (lf 138551887888456) (lf 1318945) (lf 1318945)) (lf 1564735) (lf 121510733455517) (lf 17114816703))) (node (node (node (lf 110510650499205) (lf 3211577) (lf 110510650499205) (lf 110510650499205)) (lf 127005338427555) (lf 127008023060679) (lf 9003074083391570215076)) (node (node (lf 117108525703317) (lf 3391845) (lf 117108525703317) (lf 117108525703317)) (lf 8707709976289488486540) (lf 5704933395) (lf 139104127639781)) (node (node (lf 10404368998033204142098) (lf 1376296) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 104465887019174) (lf 123709622509781) (lf 2072821)) (node (node (lf 106113677910173) (lf 126459138850916) (lf 106113677910173) (lf 106113677910173)) (lf 96114251522628260181950494) (lf 69825498701911) (lf 3260675))) (node (node (node (lf 95118293082253) (lf 3506497) (lf 95118293082253) (lf 95118293082253)) (lf 89464347826474012186542088) (lf 99135754527527676485877768) (lf 1071984270166999238)) (node (node (lf 47832447049751) (lf 3408241) (lf 47832447049751) (lf 47832447049751)) (lf 16040452263) (lf 64327672045589) (lf 69826438291503)) (node (node (lf 121506840682651) (lf 1490998) (lf 121506840682651) (lf 121506840682651)) (lf 11584834533905444192282) (lf 123709622395033) (lf 17114833147)) (node (lf 1335331) (lf 1581121) (lf 53332690051161) (lf 3260687)))) (node (node (node (node (lf 2483101701) (lf 3391773) (lf 2483101701) (lf 2483101701)) (lf 10773096719422698307588) (lf 55531042054213) (lf 1859683)) (node (node (lf 14026940553) (lf 3342667) (lf 14026940553) (lf 14026940553)) (lf 58827831861283) (lf 6241787981) (lf 15638257833)) (node (node (lf 18143619768329) (lf 3359103) (lf 18143619768329) (lf 18143619768329)) (lf 106114751766673) (lf 1761367) (lf 1657385142991847472)) (node (node (lf 6375858207) (lf 105565599039546) (lf 6375858207) (lf 6375858207)) (lf 11658630518499585654812) (lf 68725987057755) (lf 16980484317))) (node (node (node (lf 1122313) (lf 3457321) (lf 1122313) (lf 1122313)) (lf 56628540153895) (lf 125907840311429) (lf 107598678076773038304280644)) (node (node (lf 46730922074131) (lf 3211615) (lf 46730922074131) (lf 46730922074131)) (lf 130304007577771) (lf 53331750363153) (lf 9224444023324234498218)) (node (node (lf 119307817394327) (lf 126454038577176) (lf 119307817394327) (lf 119307817394327)) (lf 34638441930791) (lf 999917328870719638) (lf 2007219)) (node (node (lf 53330676293663) (lf 125358553464916) (lf 53330676293663) (lf 53330676293663)) (lf 69823350956091) (lf 123709890928797) (lf 1148555359906676926))) (node (node (node (lf 92919001391241) (lf 3391803) (lf 92919001391241) (lf 92919001391241)) (lf 1035923583082487970) (lf 1646665) (lf 61029808365639)) (node (node (lf 954848893111279762) (lf 3539301) (lf 954848893111279762) (lf 954848893111279762)) (lf 3288719399) (lf 14698586323) (lf 139104127590573)) (node (node (lf 120407060603027) (lf 117659019165736) (lf 120407060603027) (lf 120407060603027)) (lf 855784546461073558) (lf 123709622509769) (lf 16980549845)) (node (node (lf 88521223381137) (lf 139653412798566) (lf 88521223381137) (lf 88521223381137)) (lf 140200686117051) (lf 69825364418591) (lf 3350935))) (node (node (node (lf 148437157003280) (lf 3227973) (lf 148437157003280) (lf 148437157003280)) (lf 92919941079177) (lf 128107132035271) (lf 1071983720075411622)) (node (node (lf 100615582834835) (lf 3506545) (lf 100615582834835) (lf 100615582834835)) (lf 35737416622125) (lf 102762974708232082422267924) (lf 140203773452463)) (node (node (lf 6936696433977169445004) (lf 1736788) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 7010609527555859234970) (lf 1794139) (lf 17114816747)) (node (lf 6644097059) (lf 35738356228145) (lf 53332690018337) (lf 3195157)))) (node (node (node (node (lf 4630814725) (lf 3522851) (lf 4630814725) (lf 4630814725)) (lf 125905692565667) (lf 55531042021381) (lf 7181492323)) (node (node (lf 7674638256168252833928) (lf 3391829) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 102816082665643) (lf 15906513101) (lf 128108474212521)) (node (node (lf 31337759285257) (lf 3473791) (lf 31337759285257) (lf 31337759285257)) (lf 1466419) (lf 103367511432038939215151126) (lf 958547)) (node (node (lf 12819112095) (lf 123158187999296) (lf 12819112095) (lf 12819112095)) (lf 103916399599773) (lf 68725987057749) (lf 2089087))) (node (node (node (lf 22541666230281) (lf 3260715) (lf 22541666230281) (lf 22541666230281)) (lf 10847144912193109418018) (lf 1026932878649892996) (lf 107598678076773038304034852)) (node (node (lf 46730922074117) (lf 3375457) (lf 46730922074117) (lf 46730922074117)) (lf 130303739125901) (lf 114912724066449) (lf 7315742765)) (node (node (lf 7969714099905612644488) (lf 1277980) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 93696104730989123407855638) (lf 48934106603545) (lf 1859795)) (node (node (lf 35736342732817) (lf 123159664394326) (lf 35736342732817) (lf 35736342732817)) (lf 69823350956079) (lf 121510330736797) (lf 2072801))) (node (node (node (lf 756688309946753156) (lf 3277117) (lf 756688309946753156) (lf 756688309946753156)) (lf 26940786663461) (lf 48933703852103) (lf 108203214782563847118798886)) (node (node (lf 1237015) (lf 3457383) (lf 1237015) (lf 1237015)) (lf 7449600047) (lf 14698569875) (lf 1067481769849749676)) (node (node (lf 1286173) (lf 138549740404776) (lf 1286173) (lf 1286173)) (lf 35737953443865) (lf 119311441666201) (lf 8523800631)) (node (lf 123705863938193) (lf 105015911309471) (lf 123710025162911) (lf 3547567))) (node (node (node (lf 11678236816) (lf 3260743) (lf 11678236816) (lf 11678236816)) (lf 128104447402121) (lf 7969930299079227113608) (lf 57731273498665)) (node (node (lf 118209782161559) (lf 3424627) (lf 118209782161559) (lf 118209782161559)) (lf 35737416605737) (lf 119311307530437) (lf 139654017630382)) (node (node (lf 8117414155484147122316) (lf 1884262) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 9224218816401005428890) (lf 6376087579) (lf 16846119099)) (node (lf 15235063971) (lf 11806208975238779568176) (lf 12986944728738600517712) (lf 3227927)))) (node (node (node (node (lf 13221568645) (lf 3211559) (lf 13221568645) (lf 13221568645)) (lf 125905692565637) (lf 117111747322053) (lf 15369789603)) (node (node (lf 10134659219) (lf 3539285) (lf 10134659219) (lf 10134659219)) (lf 129205167022243) (lf 15906611405) (lf 7449976939)) (node (node (lf 84628054252200188107210772) (lf 94568200896536) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 3959840803) (lf 119311441748167) (lf 974899)) (node (node (lf 14966579355) (lf 117661166649416) (lf 14966579355) (lf 14966579355)) (lf 139100905906333) (lf 68725718556749) (lf 1720444884563640382))) (node (node (node (lf 9740205143287027277828) (lf 3424567) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 100617059377319) (lf 56630687899719) (lf 9003074085041039229124)) (node (node (lf 86321931657363) (lf 3490145) (lf 86321931657363) (lf 86321931657363)) (lf 130303739076749) (lf 123159329734800) (lf 7315693613)) (node (node (lf 972865490711117960) (lf 123155772080156) (lf 972865490711117960) (lf 972865490711117960)) (lf 105015642841255) (lf 53332287332425) (lf 2007157)) (node (node (lf 53330676293657) (lf 139652339056726) (lf 53330676293657) (lf 53330676293657)) (lf 69823216705583) (lf 9298167940976811278492) (lf 3187075))) (node (node (node (lf 1155085) (lf 3375425) (lf 1155085) (lf 1155085)) (lf 26940786647049) (lf 99135754527527676485877828) (lf 131407277777095)) (node (node (lf 30238650343447) (lf 3391851) (lf 30238650343447) (lf 30238650343447)) (lf 11745452199) (lf 46734814781461) (lf 8523735143)) (node (node (lf 85837127663781805736280084) (lf 116559775957036) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 11584834534455804051498) (lf 14564368585) (lf 2007273)) (node (lf 123708011454617) (lf 140200551833775) (lf 1144037465621479582) (lf 3195149))) (node (node (node (lf 5435957257) (lf 3424585) (lf 5435957257) (lf 5435957257)) (lf 1044931881915957412) (lf 8560262142083443753096) (lf 7047258185)) (node (node (lf 118209782210711) (lf 3219847) (lf 118209782210711) (lf 118209782210711)) (lf 4362477609) (lf 121510599237829) (lf 7449944113)) (node (node (lf 2214846487) (lf 105565330604086) (lf 2214846487) (lf 2214846487)) (lf 35738222026781) (lf 14832853203) (lf 1711436585663037532)) (node (lf 8338730055520019054755) (lf 11806208974138999439392) (lf 12986944727638820388896) (lf 3408153))))))
set_option maxRecDepth 524288 in
private def p1568646 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x185c30c89e2970b1d0c2cb84ec9707037c06d89ea96370e0458d4b45881e2d125c0c7430f0e2dfe56e84ec96fb08941344b7b8f022de6520871096ef08ec52a4b7581c61d7419b4b73879a052c1b74b718d2a19125b7c43f0cb12db6187830700ed2dae465862e96d306d42ff4a958efe232e54a88ca950f15145a84805950e20125b3c741100f1aec3c0480191f620023ebc7d7100d1f8e3f1806e96cb184432a47d98fb21d7407189dc96c7218c41f8b1c96c301b4164482f81ee04ea3e9c7d3105d2246037889111fa1f825afc243068d2d764f6826a905b23ec4164b31816a2cc25adc0d7074e0d225acca4b0bfd1f56112880504d21f544184b5784d60ff44f6c9ed10592d5625681bf08d20ff45a9c9ed10fd2d4625685fe969f08945a6c43d0cd52d2e07e834a96930dfc5a4488b911612025a4c1b307f1284e41788ed1005225e5098896968f231c4154b458c2218ba3b3c7690ece1cc4597c667165e19aa5a1c0f70a552d06207867f0c6d2cfe2a081bf023d2cf62cc8b38967718d439084ee967314fc20784ea966f03dc1a44b35874e0d1a598c1b516612cce2a18b31807a0492597c2e70de92cb61d382ed080d04b6096827c965708ec1a3488d86fa0fda3e4c4810f922232594c06d05950eee11583bb06692c9e4608804964b27b44004af98c361a2c57c4a0d95fe087414186410c8a126c00f8434839b07345064b238d0a12b42334b2181ee0d2a58fc61b088e1a2433544f38d1a13ca58ec75b045e0cd258dc3a90f022c664fa83f6962f1d0454c4b158cee08bc1324a678e3e299a589c6870cd12c461b8836f0eee066c0aa4b0f837e29343c048a192222282586c32307920dca585c0a110b7160c0aa43c780de0f1c3f388e310b52c2634a8b07843a0a0a582c09100ed2c0e30d84250d121912580c42b09112bfe3a8821d086219122eac5d509a6149a57ec0f300ed2bee1da83f695f308543204af78d521cf257ac61d0c7d2bce121866a910f032428447bf8f7e221c2404af181ee2a6a577c6df0b8e1e8a576c30309661c42350c6a50dea0ba4171837089e7111c54d87370cd507963ab83b50dbe19ec27941e183c201c40f2469f8d3e1a843174aeb833e161c2ef4ae98986145a573c71f0f412b96397872900ce2b62571c7290ec92b8617382dd05092b7e3c189f507f52b76483889991f6226256dc757077a0cda56ccacd00ee2b5e0a583d706e52b3614b8acc95ab13142c984f095a71b7c3844ad1888e14ba567ca7d0e2122264448480959b0f541b84acb87b60f7403b4ac985320dda563c0c7158b16e43a784cd0a0d2b0e3fd84810f9f1f3c4474a8f87962a3a560c5c70f412aae1b98377032e2aaa55fc30500ed2af61ec834895770f5403b434587aa0d1255cc561018e04da55bc7370a0d1dae3b4876b09112ad614281f3050d29762cb85fe91a329744684ab387920d22558c23f00ed2abe195832900112ab64b7874512e92aae1708076955308541414aa78c3618fa407c905101d2a961f083489547090c1414aa18e921d9254fc7470ec921de4718876953b1dcc1bc4a9b888e14aa54cc6c50f012a5e3bb8378952b23b44844a938ea21094322423984260c1411c8280952308ec192834a951f0f3403b4a8d919623b444d4a8b847e0f441a64a8984760c941a24a879182242a542c2db1507065c03b48118fae2042540c30900ed29fe388863714fb239c463c905118d29ee23e847b092610ea3e8c7d1117529e610d828094ef111c335480991fe202253ac5ff148b291444b4a738d261d92538c21b0d2e0a0241ac8ff106927e64fc880e94df086c4ad4a6d89a202a2464c8fb119120de471883694d725ac534c7b912f1208e471882294cf285c1fb4a658f3a298e51988b694c31ce43224a5f907620a252ec91111c9296e37086db14b301bc24087e311fe222252bc4870b7d29561a3834b0342040a529c4090a11294639b84f70c89293e2d78506949b27d41ff4a4b90ce22fe46088be9493158c3b24a478bf2240e4818a45920a22e2521c4cd0a5529064f988e6947f1c2c3ce8a3d9466239250bc79f121f285c48748d591f62352422c7d7108928ee34a8640947316640dc85f8946f06e41fd4a35918a28ce488890e94630d5c1fe4a2f91aa23ec48a4a2d8c361a2c3344a2b8336028c0804a2983660ffa513c5c10f39289630d8668944713342944a21922a20fe47d883e943f145c50ec915143723ec4524a19845e195a50bc91110bd28562668526942724143ff48f38e4e1e0c47989111201284606084d10a0d283e2d08782941b077403b4a0b91e61c9a504c06f00821f8447e87da940f1d6c32b8723067128162c5877e9407019c165487990f21fae03787cf0fd52806033807693ff07e4129489d8faa22724fec1bf13ed27ee4fa83f893f3241443049f787f21e0c4fac86113e7241448144d789ae1cf24f8c91111a127be42f883b922220ea4f6c8fb10c527ae000806f0f8223fc3f147c580021f0e3e287c293d323b446548698fae21a24f3c5a50b6a12224f2c905112d278e00084810f8623e444549e1850e07cc12949df82a20dda4eec83b066d07260eb81c900ed13ce11783510cae1c8c19a44eb89d61c5c27949db84621b8432b49d981ce17241d989d78a2e1c9419b45918b22170c2fc49d5884a140a4e9c3531241) (ReplayFast.packedGroup 6 0x2d42cc84ec99070b941274c818c361a1c3204c4990ce22fc431887f10020d5c6244c7f885218fa58fc4470c362c7c33382e70dea093435281f30c8131f636c87550f3d31ee3ce8a1d0a2929fe17c86bf095a29fa63cc58d0b2a223a63bc6b10db21c2a63ac3af18e70fdc4878c6698e323bc45f85fe98df1b744354c6d8c361fb440b87110e1e1ac436c863f0cce102421e845e95831d545604c6b8aaa31a63468b9a98cf1d4c36f879e98cb1f2c43a844298c721fc4744c6190fe2452011c02302f1317e346866898bb17142e58a5898b700dc0de812498b300f4342826a98af131c2764c558eae08ac371833514421e7a629c6bf1681313e296852b0f52313a5aac03d05fe1a145aa4c518fda200a627c7370ccd313634284ad006a10442344c4b89562962599c87f117e2cca624c1bf1665311e279896c988b111c3338c438e6e149a599c541007a1a142568b3308d213942ff488d85ee2232598ca330f3d14360da85990a8214345984c41888e11da61fc6d3091130f621e8c3b807a15145914c37845630da61cc4eb0bfe1024253847e986f089c5c14c358e8e25e2619c41109d5143625688010a1930c617c8710985f20b4474487990f21112616c2fb0e2130ae3438c298c361914320849b0869309e3ab8334984b066c051810698470e5c03382c098431ca43998506983f0bd435a8a58983b0e5c5014c1b8dd618843574ab78e562ada60cc7ad0c192afe1868abe982f0c8c109823b06960d1c07983d500ee013c186827c982b013c03b4c1387920e4c2038b6d01e63042604c43100561b541654ad985322fec2444a9d8976025a536c7770b1127563a8861d0e79244619183d9153924163a889d48c9305443bb864884ef09dc1a348ff91fe1284163849d0a1523fe24f849b0a1522b63bb88ad06e523f60a583d706dd23ee19183d911f31dcc1b848f7808a025a183c393060e0c3c46f48f58c2a282a476c7510c8d23ae1958a6c91c71aec4a948df951e01dc0a5836e9167160c3bb88b311bb0ca41bb48d78e521ccc28448c18e5e1cec28548b38eee0024456832b06ed22b60a9800891530e5c56c48898eba302242ec2e918251f3642e87cc90b3217442c482790ba209a40ec85d10391fee42e87fa80df22cc0374001916600023e3c8e30f8d212647c8848904323e4410481991f220623fbc8f90fed1fc647c87f090eb23e443a486b91fe22223e0c8ff0f81215647f88548fdf23fc3f747df91fe1f7a3f0c8fd0fc107c643581f0832321ac0c8483390d620ca41cc86b10711c9e47d872690ff23ec43f47e9920a1fa23f2c9050fc9213e482884e810b23040424883918222a2440c8c11105205e47688ea902723b446b47ed91da2202351c9110d4515ee488857a8e4f23dc39347e991ea1c9a351c8dd0d451f9646f86a28af722b42bd41f1902e07c20c8c813032102163f6808480df1fa403747e18fc201ba3e5c7e500dd00063e580008f8f1f1c00047cd8f9a0002609c7ab0d4a1bd2228c53908a12e9e3ac8ba696771d1459d4ad986462b624ecc75d13b12cc629f8b3097171d145c54ae5872e2b92604c53718112d063a28b4098230c8c1a449db8eb6276a324c3c90c9113ce2aa84f2959b0c8c5664ad58e862b5256dc31915b530161ec8c0496071d4458149ff85be27fa585c16b1615303e36f8c0d8c22195a605c4470ccd302626180e30a2d1f9e3f3806e980f1b643d74c058ee61eba3e0c7c10001300e022827c8f9f1c2438886dd06022962240c4810f9e209a426c91110992a160488a8498030c3403b4a0b9222282a5ffc6b105912ff614c837097f71dd41b8480b881213a23e1c14700021f0c4054bf986d20b025fbc5c10a4d2fd607f83488943127c25082c697e72dfc3c14bf181ee14b25f6c323072e2fb25f7c32317db1dd414d837097d705541b94be98b9e173452c44df89be13a240ac81500dd11462fb84510a292f9e36c866e902b1f8447e881497cb086c32149dd922227725f1c4470a592f863df886c8fcf238c3f34375892a12fa1b7c3750e6a0dba5efc6d90cd916062c0858306e52f76033816e89bf1c8426f863497b703c42944bd9898613b25ebc349068e03cc5584bd587a60d1a5e9c23f068d2f4601380d296e70e545b94a278db2289a1e9c3d307a201da540c31115012f3e1ef83e100ed2f3607b813c9797013c04b464986460e541b946438c921cac3214bc9862201da5e3c4c30a312f1624385bc978712b43884bc18c36199a583c04d160d2efe06b8528977b035c2e0852897771d3410e86409773084c14c82c0976f1cbc3958213047a2ed614c81fe97671cac5794bb18992170c28a4baf80ce073c0bc486f91f221ba5d6c2430cd21eac1a347dd91f21f725d5c56b0d32015423f4ba98c461cf25d3c679087e117c28a88a110f522962fc87d18fa222925d2c52b0a5a134c2ef4a238a6214fc29c89b5144626fa5d1c9cf0eb626325d0c9bf0eba26325cfc5510a512e764f8890097372a7c3de4b998b3a1e0a447c88f09012e5e38c8782972b2dd44f783f8962b184433b8b15168e18c25c9c5b90a0d156e2d7855b0a092e46257846695070d2c1a482e515052e3e396852908e214ba5c6cb8515ba1e0a586c7751619143645d85fe8a0b1414396850c9717130c29a840f09de2a343174b898ad61a6402a847a970f)) (q (ReplayFast.packedGroup 6 0x1c3a6eac6bf0e15225e44b8b3e9ba727942764a31837e28c26e8c8d10ca9373e32a8dcd91aa035648a8d66819f033c00180d49b97130c27685151b9327944514dc78b5212226e2c0e3007a04826e1c431004e190a6e0c3571b8136ce2cc84ad0a7e06e46d94dc1837e0bfc01e84ad0d0a04944018801102e218c45d870f07fa1e6c2fe4c8d8a2e323408f4dbf93b62e0a6dec1fb0eca09fc141855f011a01626ddc1b5023d36e6636891691b710fc46d49ef963a27bc1fe4db791062362509c26b1426048a6daccab1acd36ce2ff8c870e212d562a28b549b631fb445e4daf86ae0bfc62c4dad842e087c00449ed93da09a26d5c9f10cb136a630d866a96bb2d741ff4da78e76141a6d2c727120d368e1c089689b4304f409d81cf01a5367e17d86c307f61c44691c81710c92dfe3a180b50b422dfc6914d9d85f61b0c1fd8d9b93ea1e024c7cd13131d36662a58a149b2f1c7426184c70cb21f0443984409b2b1d14207868316722a3431b4d9185be36425fec32917f9364e195814d06e536460fc82a09b1f322c3174ab386462aca0c3c15f02c2061c03087df0fc52cd61128b349b1b2c9c45f811f177a17e26c5c1950201362640988409b0f00a421b4d8591ae12646104d83806202cc0924d8187a634a61a3834904962bf235cc6b91a5135fe1928d7d864e002206ec0e101ba27aa6bdc20b05f21afc58a4d5586360c743e048db8eb619f446d87230e422c746aa851491b71d6c11783510cb2236c46c884511062c7439285149af31d4421286450e561cdc2844d778a8222944444a4d949a1e226bac7430b2e12b466785c714c935ce3ce8d71947a1c226b7c78114821c2a6b6c801117535ae40b87109ad3325c36289e993d224243c04d678eaa171c3ce4d658f0229043844d338e821aec6994d638eaa22845198515194a1e726b0c53f09d632e42058a58992f1b1464b4d5f8cd6199c126c2e70499357627788970241356e20786831ab318bc39084e89aaf1d0c262859314061e0a6aac8831085354e51e870e94cb29942fb4d518a6e1d0c2cb877f1202241c48588a1113222fc085897a9a9f24dc1ce895a9a9b03f426a8a9a9a571d0c2a085971a561dfa6a5c7ed113528a617f8a289a8f1d0c69189031a8d2f6629b8bd89a93150425981bd14b9351e2a184ad036a297252dc7110e1612cc2558a5a9a6b0d5c3a185971a69351622386670cd6322417384870de9350e2a086bb0d0200f42078d408217165c26187550b8e2e1428b810b0bf128861de8319158228845ba4ccf895a1a143bf89071212242c43f8817117e2c8c38887090bee0bcc18086df199d35063a18597095a1dfc234887f120d34ce1ab8d329a7f25b469ec68d12ed34ee2a08b8493fb1d0c2cb89fc9a730c641de8b1d1a6f28846334d35870206fc17f8a4d0f0534ce1c082ff161d34c64f987829a5f09240044d2d8e5a18fa695c907113213aa501c907113213a2187c30f140534a63098c969a4f0c7c30a87e89a4b0c8426387e89a470e1450743bb86320eea690c7210cb1347e11283469a3b222c30a87c486cb0c7c1b24331866209a268dc86b19ce334c52c4d1985e20edc1fb4d17906a1f8a68ac623049219a259dc8c713ca105c1068b3a9a270e044b54d11898a13a2687c2fd03760ffa686c1ad01be048a685c59f0d821dfa00bc0170835339630a8ce49a1300e40924d0791421462682c203044e0992681c335186e0cda680c1bb0f95329e653812299ff187c0044cfd806208341354cfb80d600b267cc26b03d209a267bcce10cd133d601b8cf3846e09a2653cca704d1224644884b499e31c2c36c86ae99df17043d04ced837e0fe20d8c03703620492675c2250cad33a636986cb0911339e1e283c30fc53396102863099c700dc0dd812499c30894100826498df1c4463784b30fc5337e1bf81b907f13376132800f04d1336e1d7888c91eb16342fc486d891e123427547bf911e1efc3e6886d063e23d420d40178062005c1354cd9895616542fb4b1f891a17fa344c689163d02160de80848af713142c685c50af5335e2e3897099ab06040c187a0810b00dc18084b301090f062e583c098df1c4438584ab18dd0efe1df8cd38dc61e7a668c4170f812f9e36c866890471c9c48a4577844a2f9a0f6c75707520c641fc885f107621345198adb066a0d7c1b08cc90f421e7c06d80df05aa07b42bb8147046a208c4064ccf8b9621e2666c6bd1115332e1d787a099930ebc6334c4985fe0d5c0df8c4907fd31c60da8599095a31c2662c5651989331e34685550ec93316346876499871a4c2aa8aa09983208411b4cbf8dbe1d4c3ce4cbd8bfa1c043d14cbb8d66184c3184cb9898a16342764cb78dba1acc38543c187821e8265ac8bf106132ce21086890c7d28fe33d86df147d32c63078630995f18c4132860f044a19a2656c07500e20c52655ca3d0e1532a63b486c70f2910665f08418994f089406b834e991332242954ca5887a1b643334ca390be28cc3d14ca1876e0ee43e54c9f918e21f264ec6cd0d8e122264dc6bd0e2132661d78ac0992f082c3184c958d4a1bca649c34706960684648c09f020524fe0df81b3127d323e1ab82ff037e31241fe4c8d91421ff2599c4ad0e1e23c447488ef0fae2cca645ca7d0e15322607f85df0a4d31c6638870e990f22fc4774c858a82) (ReplayFast.packedGroup 6 0x66121868f0eca00647738ee91dca0d1c1a68739064a19ac00484491dbe15ac7318cc505060a145708103043201c418983e70f6a2c244b9895b12ea25bc535892112e21afc6a84ee58d1e1d94774824305d23bac33584491dbe15ac14182851dca2952775c2431dc53ba6121868f1c9a19a422487390ad62952773c0190d1e1d941218003000e0c9c1a5834703423b9c72686691dbe186c141828504460b6c6004ee78486029257bc38b0b3a291a052c327068e0ba43d5834b014a3b8c57b86f48033090c00c8b4b864e2d2a00cc68f0eca3214121801905060a1457082431dc619ac291834b069a3b96192832308060024725821900e20c4a771c7390c420d1c3d586f4990b090c3478e4d0cd2148c39c834a98e3087410a80088033331c34787650aa215642a5853104863b84291834b069a1ce419283a70cd2002436c885d0f560ba4506801d008a006413f83d305da1bd418986ab05920dec4b9893712f62ab463881b907f6217c4308a3313ca1e7c38e8921190a25ba638c999124a26444c9867f18e13b86121868f1c9a19ac39c862306960d1c00481a105d2011403b4edf88e2112276ec7470f2a1d8c3b34edb948a17da053c3230c361a1c3a4866b165e199c12487750d4a1aac39e8c810c7e0de4053802b00113b663aa86bb0cfe32ac36e86e30e821e047248901095212c45198be90f41373e3478bb30ec92c1621f87550a72171c6e7872118f5064e0c98b049daf00f42a2812499df130467785889dab0b8417281fe9da713bc768c7210c5d3b3e25685f69a3b184c68e4ecd86220c241e9807701e60d32765c0f70a9a290a0acc15902b617fa764c0f302793b1e09f81950275063e16885ff0bf2020c0c787ca9d8b186c3a6863e838f07540e380769d8701fc03d85fc9d832c7411787230cad3afe308843f1cdd3af636e870c9d77217c6764eb98a961d9275bc74b099a152c2834eb5837e0ffa759c68f0d32112a758c7c91162174a757c6b518b93ab6142827f003a01645c7cb8f1c8d3aae3398e849d5327cc753c5970f053a963eb81229d471d2c2a58e630eca1ed43478ea188963a3274fc90f19d9307e18186c1183d2f7e0de830102461c4440b88028457113c256868508922f7c6b942278456089c4f54e9d9ada048a64fc40908d2327c31b4d898eb6038c29e843f1d3a146439287210672362432c4e9d8eb622ac453884510260ce43918658989f111c6274e9b9c3a18042834e99837e3a5274bc60f0c5d3a562a085970bf13a4e0df8ac102461f5c48d4e918e4a1462747c7a114c617e2746c4cd0a961d2c6cc8a431c3a068c2838e8b8afa177a744c75b01c610fc5e34cab99561e7a6c7c6bb1b1d297e1348a5f06753a1e05780b70f810cc61aa833098c71c44631846886631f5c419833102453a1663386df19553a0e06385049d0327cc4154e7f9466319a73ec74b149139be3178c9f08bd2ec65d88e6f0f0539ee34a8aa09cf3074406381389cef27942744e75834e101a739c77f14822b4a738c687154138e636f8e389cdf27cc4514e2d9c5a17da736c5c90b862962735c813113539a63f68e3496f32de43c44af38c362bca2e6c4c90b9a1d5436f843f18f5399e1db83b914b1399633d86e10e1d398e34c8e5c9cc31ad43c04e5f835a396a72ec55f0ec9396e37186dd14b12e3626185971719291e52387829caf28cc3d048c18006395c72c88c114a9396600d80270505395e00f802b0505395634a821b04fd394e256867915a539460618e4f81960022726c68f0cd9392e3d582e907c535866bf834a9a97352c2344d41895a165c3bf89071212242c44c8817117e1c246a485ff0dc61b7408a81ad1ac134ae35d840f0cfe34ac08b8d408ef3120c24286230ef21cf26e9cdd311710c3e34a830b04360a1c1878643003e0162724c6bb0cfe2dea723c5551c8b1a643b24e4385e63172720c6bb095a2d1452e88bf119938fe4f987809c7b00ec2588e3518c61c3a71dc6df076e08b471ccc67145e196a71bc61b1ac5376e33c843f0dc2376a71ac679087e119a719c8bf08a213a2718c0f7168614b439d87ad069138be3bf89030bed38b63e885149c5714a41a582e5034a0f8a5b2c6730ea61b7c5b24c0f8ce6303a714c3250011347e1d38d1f04d127ee3c083b513f5389e1c483f69c4b0c94124834e9c4736dc28d4435886a1b3424c8e218f2a1cc43204e1f895a17f270ec52b0a4e068c04f8100947b1e8c51e8dd69c371c043cf4e199142286c45b89151979385e41f8e15922a2b02709ca4b0bf92e96296852b174a1cec0d28bf4943f0d1c1a583a701ae287c3d14e11889a15542254e0f8c361d1c24286c71bbf32046ef863e9c1b217c1fe4e0b881218fa704cc4b0bf9381e1fe8d230e193816291866a9aa70edc37182f51aa61e8a66cc59508163364522ca4509d1380e26185149c03117c32a8dff93e221ea6fec3b705ea0ff2666c8750d6633326fdc0d7027937e667282909bef13342814df58b8e317443c840d08bd37ce3f18855072137c64898919122e231c44088170c6a11a438782011bdf00bc176827c9bdb1c8432a4deb8c421cf26f4c0c90a12007c09d4de7884e221a625c4b31895379604a82869bc7038c29d8b750e4a145a6f0c85f14662b026efc02b086937760dc85fa9bb737443874dd994960ff26ebc4ad0d0a))) (q (q (ReplayFast.packedGroup 6 0x3aaa63ec5330b2e1d0c2e38907117624543bf85f70df6359a5eac7550223171c08849c98e821aec6b747898e822722088c4c317aa0454088878917092fce1c48b1697ab14ec3a185970219264e3a18bf2821b17e445b88b911422794574810d17b1257e24d843a90ef130c3ac85c710ee1b7c1128a1e8883264c17d895e81f73c8c490844101f5272635d89e91e2d25961ca81c7080d24ae73186991362090c42582850e5e014c5ea48778eaa3732425c6990eca090c14284710cda029477040d58dbe1d4c1008347069208940f980d50012087410c89c912ca24a435f88d3118e374a06ac0d70a8203f44de85c715d2286c06a47899b922ba2220ce6312de1a64220897914d630d43d887b707de0fd417d87651c8e25ec4b9895b0a6225c410d82190426171c3aa84c312ea002470c8517064e035c1a58225048624ac4bb44419cc625bc10086990e8611044bd87b30f6a25cc4b585410b2e0fc41fa82fb12b6086c10c821312ea002435d83270f12241c48588c9117e3c5c52e89770e0e32c45d644419cc625bc3a1877b0d321e5c22083e707de0fc43de8f0d0aca1cac396874912ea1aec3c089011466319c4bb824305ce19a463e897088831e5c731896f0e860cb434c844f04aa25ac1ac87bb109625cc43b85410b2e1c144b884410aaa330c72389750e561cb435d8d450efe25dc48089f116c93c8e49080fb05da1a644e98f0b0f6a1eec4bd8f230056013410e8285044a29ac79289710aaa2e74223847a94ef29dc4bb4f258a1e398c78a4f239e161ed44bd87bb12e6274c5358f230a62157c2aa896f12e2165c3a187049e47248478587bb12e61ed407d82010d32398c4b785410b2e1d0c4bd870512e2330c3b289750e561aec3bf890711923c5c4bb84470cd609bc53d4f21818624da78fc74112e93c7620382eb038d0b8617082a09e3722dc4508ae89e33170474c4f178e821aec6e94f098eae339c3f185cb0f41374e30886730c6124ae36f892b15dd2e3e6e985f88e0b171c3828d670e021bf47174705922624644f988bf0efe1c142fb4b8d8e862e32552c6cf0c8517b63a98c0e81f7248434c80fb05da3bfc13f8287154a3c2461a87650aca398c2f6804d044a3c2c11d823f048601dc004817b01f20c9c1a483a7034a2e3c4b8875512de25cc4b589770b8e2b041fa830305ea1b7c48c89171d1e1fac45f881318f217f430b87070cad3c263cb804d0d321dec7868f0b047608fc12180771e120022786cf0d0ec93c263978f090e921cfc1eb89691a2625ac4ba89770d7619cc30140fb954a17b407d8a689e0f1d5407183bd1c2e0cf2781c3271e0d03ee3dd87971cc61a64176828704fe3bfc78180fb0e721cbc3b28e4708e6191478ac96f12e625c44ba8f138d763542781c7971cc6089411d823d173a25c43aa896f12e625dc2cb8d510b8e1b7c7814b9d9cc6391c661873f1e261d5c4b7897312ee25d42cb8b9c9e27260c4c3898b1312165c788c753173b1b7c35d8929173a1dfa07dc04d00121eec3cb8e631e1e25bc4b989670e86165c3ab80fb12e2171c6a886fd1e071c1453240fb92ce1d5c1128555198603ec4ba82410d7625dc781877e81f71354129807701f62a6a787c23f1e0d398e3a58e629e0f0f4c7834aa5954a25ea786c5650f792a9634c82ed050e013413f8eff0f6a3c2c11f8aa500ed3c2e4e9896a954b08ec6be823b15493c1e7848076954b3c3c5524f038dbe24044f889289b9b1b7c6e689288bdb0bb434c827f050e3bfc2988f030bda1d2c3b2433d86320ef419e492b945e24a630886730cad17b67858f070a6224a47238cc31e221cfc396874712d61ed43dd8f0d124e24cc498892b125a1d5c2cb86bb0efe17b449784471536068c293492992521eec4c989250a6e2652494c9291e2626b429d89aa9e27150429b89b69253249c495853312513c4634c8f0b1e0e14c473d87650e7e1d1c03b824112d61ed43dd8f0d124e24cc4978931125a24ac3ab86bb0b2e17b43bf4f0d9e0a15044b94f0b809a1a6411d8ab10a621d943a5872d0e5e3c347858009124a03e42a085370692265c4ca81a5173d3c2e29887650e5e3c2a787c0f900113c364c98f0b80120f4c784c0f906913c1e491897f0f76261c2a0853b13063a8c4c24f038d3214c47818f050ec9274e4e989669e0b1d2c4b74f0385da3bfc34c827f050e3c0c29b89209e0701344b889d31242259c2a0823b047e002403b80fd12e6175c5c74f018d3201541434eff8d32014c1434efd837e0d5c76b4efb8336040a77cc0c70ac214122f6c909102e240451986730dbe2b4c2f6879c9def0c94124834a9deb016c09e4ef38c0a3bc609c801b02793bbe330844a8c071d4c36f87811ade24041f78b3085cf111c60585270cd62cbc17385d70c06121403b847d08ea011c21d4eed897611fa771c073176f19ac771866c80331a3c12180190e561cbc3a58bb30cd20d2c1a382e9034201dc7738bb701de03dc0278449050a15ac5428bd1027d3b9e13f808d05052ede00c872f0d1e1cac1218bb3068e19a4174834b034201dc5d687470e523b9c4b483c91dda0c345db827f050a0074029800901fa1122776c3a50dea121c355837701460552773c35b0486006439783470d1e1cac33482e90696068403b874b1c960f9c3dd8403050a014c49b897312de29ac4908d4712d9) (ReplayFast.packedGroup 6 0x11244b8856d04460f643d38bcf1b4601e407d858b0b3a166c49b876b064e1344061850b0e7a102430787bf12ee090c77147bf895a1d6433c843f1c02117c36d86e110fe39b445d8e1e8ed70e9c77289770cf2367c4ad8473001218ee1928b7688e70c34022826d84320a1a111c7b112f21ed4785822306f6368c1c5877306460dcc49b8349029a3bea111c7b51e1611c406a896d0f6225e43d98973095a25c411187650ada06fc29880fb0b16167449b826d1e3e25d433f847300122304112824312ee1d64308843f08f3196471f88d288e70c9c26880c3068e142c12184091d7e25da136c473086235fc1a3824312ee19e4136447388e20d74004832705720d22238c32516550d7657f80cb065f1cdc28542b989a2027c285426d887e1d64204843108be35fc43d8347069222844f8822501ae348428c42238eca14c435886c30d76256c4ba821b1902190432189770c1e1ce420487590cf210fc1a3845f044a36ac43d40fb895a17fc45c88bb13e621fc3c286b10d861aec4ad8975043632043218977081219e421f845e81ab035407d810d8f6225ea07dc0d512f225ec3d98973021a398c4b7874301aa25ec49080fb0d32165c13689710aaa330c7238ae312ea1cac39787b50d762eb44b58977037e19cc111877f1482242c36c88bf1e321eba13cc8d10e1509b60868e6312de165c3a180d512f61ed44b5826d04e71dfc3c186b10d861aec6d1838b12b625d43b989371152086c1868c1c84db03ec08687430b2e24840df822309861504480890d120e242c4348899117e34ec2748e991a92297405780b709561a6408685c10b8624840df850f01f6113c13687af0db209cc19183470692090c11f8f350de61aac1bc42738b9225a46d183fb075639b43e586b510de1f1420d8615051e1a8a136c7310e6a1dcc5d689691b4625dc1fd8759170e1efc39386b50db60d743514223874e0f646d18ade821b035478587b512f5035649080d513a62c340868971136629ac088c53b17a9043606a89670eae3c2c58685e501f61a642aa8cc31d46391c556897512de1cac3968c350b2e1aec3bf89011466289c4bb8b9d065e32c206acb0d0bca1e5c34c80d5021a25c42aa8b9a821b248458680d512d606fc07d8e6312de21242a086990a1e1d542e384c317aa04444bc8765021a25d44258977089a1b7c6b3891b123221a444188bf15d217e42fe80d70b16129c111827304f211cc5308a1e8447088c4b584791afe10841a583490ed608fc11d826d074e00241fd837b19523884244863b09ad088e026842908f104364908b0d1cc603544b785410d32143c08887650986171c3aa896b037e03ec42486290e8a04342c58599126e088c4bb86df10ee18447938d668447143c34c8243169a1b647748d150cda000c1938471068e0d2c1418a851e6a027c11182b902e5212e121861b17ce2d32424c5e50f2e21244b4884b0ef61ef2425cc351c8e25c426185c70eaa0c8c2a0869912d625e40df876d109625dc36f88771ace287c4ba8919047e08ec75588bf001217e42c585991e4624da424c5410d32212461a8e470eca25c43aa896b12f2326448d891710d2212c409840112ee0df436f895b154a086c10c821312ea00241938876954b09fc143822508e624a4552897490931d0c2cb8d130f062434434896b08030ebc0df83fa81ab2c3449086990f7203544d98849176e29a47998d7f1dfe3cbc11f821b0426398c2f287971e62155472380090e5a03f478183490a5201c4202840115d6177c054857d019e019c0ba4eff9afe1a6413f8eff04763c3c0044f3394d21ee45db854117aa35fc34c89711e5e330c11d822300123bfc7874bb79cc61a640268eab050e0a1455682010432090c4bc8597176e1e0c48388c912ee3c5c4ba48498f720f9c185830910922f264bc8bb78706256a424c9790d3215042cb87430f06242c45f890114662f5419682551a922edc3a983c1077e0d6442487ca976f25dc4b88243088e2eda4d9ce6312dd24ae361878081ab1a643dc8e63161a248407d896906460f241a3824301aa14c42a08aa11e6626ca06ac96906460f241a387b91cc62c3449080fb1e6e330c5fa8bc901aa26cc4958f2b135d2f2611f8bc881ab398c55680d5064625d4795832307920d1c4e6c24312ed035619183c9068e08fc12187b9139a01dc06a83111dfd3cde7318b0d124225bc5348bd512e13cd60518efa822330d44b88755022225ba799c9af1e5626c2798c5e50f2e3c52797c347050a014c1e94eed8aca25ca586cf2f1cc61e5c34c8b0d12e615943dd8aa10eca1cac397872d12ee0b9c1218e4b0cd20d1c1a583d50dea068452a848500ee000c21d80531dd9392e1218669068e0d2c0d08e4a9e5f25cc3dd8f0a961b03ec797897292cb0c8c1e4839506920d1c11f823b12ca0c2c188807711be066c58682a09e5f1a642b28aa10eca1cbc61a8f2d92ea3cae3a986df0d7619cc658870b074e23941a389f11e5308944944b4d8eaa287c63d873916993c9e48983170fd1290635d85970e1629043bf4a27888e302c51385269b6b19cc36f8db49e4b01e40e083fb074e0d1c5fa8ab08dcf1d4c1db86e70f3d18ee367863b0626025423c4f23873605343ca8ca906ee3b8636782a09d57013470cc21d050d373624b84be971f06e42cc8b8e9b931d0c3c04cb18d76)) (q (ReplayFast.packedGroup 6 0x1d5458285c712ee35cc11586d90492199c30787370e7209746b58c63074e10241a482b91c9e142a12ec6850a8a0c0412e8e5b0c6206b4502c8cd117e387a382c35712d61ee44bc825b0e923c1466689748cbb0c8c4b44639940a374412d803d0a8a04543af87630c7239c44ba8f1f199a1aec4b78ccf0b16167449b865d12e2133475b87050196030c31180088cbb374412d8545007a1d8c08a8a050ebe18e47388f1f12ea1aec667859d126e162c666896f06ae25ac34284ad089e143c3aa85c7089235cc36c865d0e6e1344337824b0492071c00480cb0a0a10240128c6302f20be46a7465d9ba2096c2a2803d0ec60454502875f0c7239c478f89750d76333c2ce89370b1633344b781090e0a141c39c865d01862952667c4ad199e171c7174c9f8a06141c014809f001118e612a84ad089e17943cb869b12ee112c3a986df160a25c45d280fd193e1cdc31c8527191217042be8a650a06352e2cb896e993f1a142568c9f098213344b787430b2e35d435886c312b634bc2048dad0c8d34be6a584e8993f17943cb873d0a4e322419285c10afa0024532859712de10c42814a059ba2096c22781150bca1e5c39887290e661d8c382897708962c144b885270b0a3222382c25b0d0a00f42568545022a39c44ba8f1f199a1aec4b7870518c61c4420488e70a0627cc50247058d761a14256844f04ba1c142878ccf0b16327c281470592e211243aa85c70e0a35cc2c5859d0db2140c28389370cde00a40618d2e9be3171c70f4dd186ae29aa6b5c4ad18c61c4420788e512de28cc2a58d59958225c2675c6b11ad52f564f88ceb068d096e6ac896d128e0d5c12d85310abe15544b7897117aa29aa12dcd5912da251c1ab8dd112de36ac33886931a7e29ac4ba87530dbe1aec12d892911a627c446388e51e2e0974385425b8d76096c12c870b14fa3c5a6e8cd5912da251c1ab84db1ba219c43498d3f12ea2ab436f8a6b0b2e3c4412d8a409ba3136c08a8d5912da251c1ab896b0bca1e5c3dc8aa10eca25e478f89750e561cbc39685971e2a35144bb8f1104b63caa6d5c74b1cb9367e1a38d878e76149a6acc10901aa25b268dcb77099a152c34a868f089627ae6cc8c89090615f4146ceb71b0e140a08ac1091a4203544b6844f1a42042478585e51ab21ee44bc89671b3e04544b78f051d4625c4224828d12ea1aec14689750cfe3c7c2e38757095a15146b986d90dba1b8c3338e4d0c1e1cdc0fd89eb0c5e1024717858b0b3a346c2858e4f126d346e2c5859d1e42142a4f5c0e30b8e1d5c46288cd114228cc45f8517158217dc2fe8573078a166c0de8a58851b1e5c30d8aff0cd62cbc3338225047a00243548f0709a21cf41958968822b1d5c25685450e8633342cb89750e92186c537877f1202241c484890b1466226440b88bf0bee17fc6a485c50b96045427584ed081210442058721098e191468d8e5b04363af4351879f12b60b4414689ea94df1d2435886c314de32026cfc1091e1635643dc89790a8a113c69089770cf22c144b88b7712de1d0c6668d4112ea1ac4361874912b60c2c10d8e550c82190c14381fb003e016403982529ab334843478977160a25c434a810913a63c2c2f289751d4625bc6668a6a9a57184448b8df110263ca2690c96706aa251a666c5451a552cf64b88b058cf21b7c5824a75836a166453a80b51679045e2078745095a19fc43f8899119211a422f8117088a3b4c65c8ccc9a271b7c2e08a64976f188c11e86688c77001c31d4bad93e61e125cec4d501fa14ba5bbc74b1d712dbe1918b5e969b090c64286690e561d92257c4af038217fa3e8c7d10a352d1633a861116dd2cae206841313c52c3620787450c692b7e1a581a1068d2a9620784ad1a962ce2530c55d12e5287e44188cc93671d6c21f80e31c461952475c545095a1efa460c787120e22644648d589097374438447a78e8a2d122b6c59d03721e9a07dc0fb124111e60a688ea86bb2bfc218835d0c3a09de2db85a7091103ee3da87b312e603544b680fb0d2a1ec44bc8f1f12ea1a3c4bb856d12de212c2a284ad0d76230406580031e161d8c3af867112d611e41bd8da307121dcc1ec832306e6256c5f7827702a222a410c8067091210b401644798d7618444d9873b099a25c452a843f044a11e24d9c5090a0e10242c5862f1207232c3c248c192d624dc1c587be90971ed43d9897301aa25b407d86950f6225e478f89750d1e25dc2b6896f08963c2c3b1875f0ce2230419384d111a2027c061834907b225a44b58d13037e212a468c5090a0e126421b48c18f621ed44bc80fb0d1e0354225896d0f6625cc4bb869512ea3c2c0048325047611c452a87ad1b3225bc556856c90971d0435d8781120e2324308862f081a2d144848817121622fc256854515da35943df8e1f0db61b8449d85c11cda366449e484994ba045427547bf836a16743d3c5ff12061e12189c27f1dce0c4a3b5c23f07be0d1a07dc7b30f6a0354785897301f61cfc395872f0e961d2461a8bad12de25d44bb896d0adb15043398e41037e25aa07dc7b501f625aa23cc7590d76184423c4273805e38d2111c27f003a0a1207dc7650a621ed43d989731e161ec406a81bf12da25e425680fb0a9625bc3a1859714ba22e44f9827281f71ed43d9897301aa25b425687b112f206fc3b285311e16) (ReplayFast.packedGroup 6 0x271417f8a3110c6157c4168daf134d2d1e5a38b409b772b9c58e4bb58652188c1098bb48007133450a8e1d0346234400181009b67022c1404d2d908a233a5f3c22517cd2f7e0a88a6c94831cdc69648778a6621da1a9c03717bd07b61a981ec873b1d14520430f873a0c3a6d4c3011b6536760028da891b70d4446d4a7f841629fa604c42d18112a9629f8aa49b2f15146e04c9f871236725aac35716a930ae3958c9e969b1d24615454f8d1e2d32228c5970e861e0c4808a331ace14cc45084c30eaa171c28a8907113213a448588bf08a22b0416b8ae9031617e42fb80810f9621d436f844285cf153c1734bdf89662f7a681c7211b2d2cce3428b3286ab0d54681422b8e9208aa460c743118136e63a98e3a9b671a1471e4da983ee36f2085c533021529fe3428a7e981300946044bad8eb22eb2677c71d19dd26ce29e89b2954b19fc5524d898e8a3b4a6bac7430efd10d621a84389ae31d0472449d78eba275a6b5c75d1bc535a63ad8ec09ab71d646ed4cd98a7e336251fc753147d35063a28d5a93df0d444f74d318e8235a263dc75518f51ade3ac86b6993f1cdc64f4d2b8e8634c268dc7411e2129d62a18a748adb0e2c2b64b8d8a662e3256cc7431d51237e1ca88de941b0ca456c440188022832578c55715e10d763a8835c9a270e145cc4d0f85e63992685c5351d11338e3a68e20992f1d0464b4ccf8e86342a666c3571a1d32ce1ab8ce2908f0d5442341538eee054a2c4c30d0b110fd63a883f48f4f19d43d3433d8eae0cf2654c1091e15263e6d1898e990b186c6594c81870225e2628c74d195130a63a48c8098371dbc60d4a9d80ce2a72601c1f9049d2fd633d82ff04c92f063088745098610fc29a840f0cb239ac2774bad8a6a10fc26187450c2219d42078635118a23344508881113a146423284ef01ae00bc055813a973b20cc1324b3d80922c2414382d904a52c1e73b887c95f331440914af59d8e041a02dc08b00b5294e0558a5295e70a6c1bb4a6f81c614ec6dd4a29895a19e422f48d9805e318a456cb25023d211e11788468b5716ac24448498d862eb2423c67d1b111e2e59e896c85c3268c58289b88557218c1fe406586ae28a200ec065000600ac00e82b105560ad41b98097094a059c0aa415382a60cac0038003090e22b417083768e0b19e421f86b7914227c46f685188d2f216c3ca428384860a0a32bc3c906460d1a31ccd710f45162610c8c0288031a5c58343f5884a1a5c57a42b981860022141c68b1b51097633f84ad0a8a1aec3bf8e2f120e242448585cb10fe205c45f87090bfe1b7437181bd1be9096e35d859b0b1e396c6b9422b8c36199c59784850d4a377a08cc3d317ea01da08bcee700b20a0a08ac22b04b6113c08a8109128e0ae408b86710cf219fc5bb897712ea090c30d8b4d0e9228340528c711851045e12d825d12ea045c61a8ccd1e09045e12e8975022e18443a986df0232195c1128109022a096c1158947057212b42a2844f0bca1e5c68d896f155a333420789791a561ee44b58cc912d20c8c1a383a718cd046608b86df04ba25d4084811504b608ac4a382b9095a151422785e50f2e23644f88881117e2394569870f0d761acc35e8c3512f2346c4b7840f08d200e408c87b91c3e25ac17a8c5c86b30c8c11f83d5068d045e12e89750212045412d822b128e0ae428784ad0a8a25dc3478b4d16ee1b644b78ccd022e22ec47489150e1e1c2453582f507de0c0c1fa86b30d7a317465e42b9889e25c42248b0512ee1a3c1218bb30cda19ac052873914a90976115894704b6113c08a869504ba25c42248b0515e625da12ec22b128e1a545bb896f04b612b42a2825d14d625e40df835905721e3c3c58c9d0d9e134c4ad82fb1b661c4449b88f111de21a445f85fd0b8216240a8896906fa100215cc1bf0e92096c2568545089e045431c897715a60ae447285ff1466162c2cc8cc9126e25a43b6839b0f2918e673d86950e9218e21acc1150456251c34a8e7b0e92096c22786b106b225dc31cc243190a186c57c8a0d014a00221acc6b1022a08ac4a3869516ee25bc12e8a6b037e25e43a4825b095a151436f82b90bfa17fc2c585990b2a24dc1ac895b05f61adc38788e511e228cc4348c6719921b9c1f4896918ba0c8c792435984360e7c71042b98dbe22dc45e8a33102e319c1f7870e84bb0454115894704b612b42a2832d0bca1e5c3bd87430b2e1ef46a083e70d6a1b04537835912ee211c3a986df10d61714532422b84b6151401e83570d0a25ac31c87b912f21c141158b9d05f2256c12e897116ee212415c425d895a113c3cb850f160a11244bb825d0c36246459788810d92382c2344b9d84561c1431c825b0d0a12b42a2844f178221244b88449160a09746dc8976909304541ab896b0c721ee44bc86c312b61ac411587050eca096c342803d095a15145bb896f0b2e2124204863f173a186c70848498b2e12b42a2846910fa21fc4f288bb10912e76321863f03ee087c30d800912ee2e743a98d12978308ac1ab896b0c721ee44bc825b0d0a00f425685450e2223944748a3310fe2c8c21e825d12e22ddc15cc96f0e86350212ecb051ace25dc36c8bc08457045431c87050eca0d5c4b587b912f2096c342803d095a151422789751e3e333435d896f199e2ddc2c5859d0b36163c4b88449126e)))) (q (q (q (ReplayFast.packedGroup 6 0x23c755499585fe09ac4168863132926064c08c9112d511be1cb80590abe399419482990e660dc411c81d713360ddc0ce84fb058e1ac427e81f304021cdc73180051c7a305c3a584f912fe129c24b84890d4a11bc23d866f0ce23aac54e8981074e309455c8eb9079e251c785896b05fe25cc3888d2300b93ae64bd897112e62b0448b881715a625da755c6b1151e373445485af1df228064b58f0b192111be2378669089913ee2af8a8505b613ea4bfc47f08ee1a3422644fd872e01642af8e650e6e0ca414c873306e208e41bb819d13360b0476a8a8509f701dc04680951b561a34226847703af13f427d817880b30a641cb832900b2157450087370e660dc41bb8239033a075c1098bb9061a3b5403b41d7872e001471e8299065201642ae8a010e660dc411c8c170e6e16bc4cd874b09f21ecc4bf81d6982f085c31e82c892ff0ca414c837106ee06742f1897f150a0b6c306809500ed25fe14c8329058e0b040f982be83af1ecc3dd896b128e0e9c4bb82ff12f625d4658897880b3266c3a584f906520a640028e3d072e0164063856314021cdc399837106ee08e40ce81d712fe0b1c160863d03e626046128c171596073c09c4c9191fe25e478f897512ce251c58a8976982f158c3a582bf13231a6c3b2497f833a2a1416d8077011a04fa0ebc23905320e5c5dc8c17061a2b2c5b04059872e001471e8059141a2ff4194899b05320dbc79a87330296075c4c8877312d625fc1a4897312f63244703c3b512cd37162568d709923017462cc85f146635624cbc4ad135126461a48f0a92ff01641cb8bfd05320dbc39980051c7a28340a581d712d601b41768bb911ff0bfc4a341d78e962db447f8163080d016614c8059060e25ac1cb82390532075c164820100b22a144c8819d05b601dc186830705da0e9c3a584f90f7a0f64785897f132b01744b9497f90c620b4492c92112da31644a341d780b20a64183874b09f20e5c0eb88fb0f79075e0028e3d0c7a1ac402c8239150a26440ce82db00ee0c3414c830705da0e9c4cd81d7015624944bf8972924b265c4928994933713342a58e6492ff3c2c02e8865102e25b4256899b0e212496785896d0a7212b44cd871111e221a43eb894700ba24946e2897e80bb01741fe499b9d3219fc4a949918532001471e839702ea23742db84888c7b1b2475541d78d620a6402c8307150a0bb411c874b0652001471e839702f205bc2c585b706d61224312873d099a13d43b2867112e225cc4b68539095a1c4447788bf0bfe25ac02ec1bf1241016611c83a70e960ca414c80051c7a0e5c02c867103ae017416382c10d6218f40f981f70d36264424485b709363ae424b807300e2025c0d381c719220ddc39e82bf02c613341ec85051e16112433786d9133626dc4cf894f132a12b4703499b8a62069c4a3896d12e612b438488f10fae381c492897f01c6266a703c2ff1c0d32463a583290e661dcc732850b07ca152c648834a9d732a3c56582bf06d605d40cb81e2857f1cf435082be9847112433749918eea1a9439e82bf8cde133422442398532001471e8397065201b40338489151e2b2c31288dd0eea067445483e51daa0ba415f86ae83af0a640028e3d072e0ca41098bb9184601b4244862511ba3b544c840598532001471e839703ae084c5dc8c2300da0164244823911ba26460ce807683af1d2c27c8299072e075c4c0c8fb07921ef20ebc74b03ae13e60028e3d072e1db42dc8ce90f29075e3a58b7708921d94002805d074e0ca414c83971d721ef43b98acb00ce308c163820103e6085c0fb86b10cd61cf427a84f9128e019c0bc8f0b03ae3c7c4c08985137226ec75f8994930325dc78f8f0b1d7a268c4c089911d7f0bfc58a4ebd92ce211c4904eb9872e10145478067012e0b1c24b84bc9d571b442444ea98d7626e2732c74b000a38f41948a011cca122431287750e793a8e5198e8998ce25da5b0c2db16c136166c286810cf6271a6c2c9530ce625525b0c30707c928063a58299000a38f41cb83291b0a2d8410b861f1daa3a2421584890d922374164819d14013a2630f82170a06191c2db86c909112d863a58d850532001471e839711a22d8428185b702d623742444b6185320e5c1948005086e126c24c849d16c20b1c0fb8a8502ea0dac39e4d858532001471e839717fa28341b7876d1b0a16dc036814b018e140c204849b08562d84163820104262db44b58979128e3a2474cc6810d0a268a744c9211d1220ac6d7896c9d133c7c46389751cd71aec31b4e65883e16dc281424783e607e41238c2311bd397621380cb0a1139562ac856b0891392638987809c8725ec720c7b312e52e4601d8b90984f0ef46134bc5890a2f1252bc48514ad38f61cb81510eee2abc5644e3b8abe241259dc0b71675315e0578c569c470c0472146fb8df61b8c2ff85f7037a3172184c23d0d2207fc13f866906121aac37a48f9879e23e2710c3cb06dd322e36f8c8a9c171d142078a7e9c0301b41634df581da377a6f6c59709d5378e03582ca9bbf06f401b81229bb71b1420788c09aeb27cc6ba48dd8eea23726e8c297058137063bb815106e52fee3538bfa97b713545ed4dbd8fce1fe407649c59cae217a4d3c58f14b1266e01e8122926316842618535132520566408c74838720540e141d783aa2ebc0eb899b1262) (ReplayFast.packedGroup 6 0xaec0ff822502fe259a2b8c03d0a86103c134882b13ca231c6c4417f8d760bfc340874106a205fc41e8841107620fc4f9881710be24543bf870b07fa25ec65b87570dc61e8466a857114b105fe4b7817f0eae25ea0bfc3510d761a043a08335067605fc4bd44bd906609a20bfc35105fe32ac371817f1cb61f8c2c98d550efe3a0466e417f82fe06344e283fc89430e5c0028e3d053208e460b8974887308e414c8397059207cc21c407b83e6076403d42eb872e0a641948623049207fc0ec84fb000a38f411c8c1712ea01ec4a3424784920d1a0ecc7bb03b20164002800705320e5c11c8307058238f42d9877b05d605e40688c13015605d419488f909f62dcc2ef8c17155a080416386b1048e188c25e8497080e0e9c547885d0cd20dac04b8c5f0ce21d7c250873d098225bc4b985970efe241c44c88c9170a32ec29f89a2897b076402c8005000e0a641cb8239060e38f42d9877b05d605e40688c13065223e427d8b730bbe0b1c35882470c46305c2448a0d0d3a1a941d38a8f0942025c62f84bc894301e4055802f00a204a4334866f0ce210f425085bd12a625344a8894b0b2e2a922dec9730b7a244c43e879d0e0225b459184630a7e288c4d78983081a1d5c71187a08f3b239c38884ad12d912864b985bd11ce1c2c38484ab095a1284179894a8b7b2ab44f98d4b0efd128647389130e12265c62e87a285d712842de41d9872e001471e8299060e13ec11c8c1700b20b1c4af8247065223e42d981d903a2071c0ea8dcd00ae0f2c1758a0d0db2122c4ac8973128e2ab41608201058e1ac454a892d1266249c3408597073a1dfc48089071466232465d84051c461c6c3ce4a9592ea25bc6a1863112d9256678a892080f716cc0fb8397000a38f421c82bb0ef601ec34686690d4a122424b895917fa1ca43b98f0c92b30a641cb80051c7a122425080590db216cc17486f512b207242b28c1892b31a044b582ff12e60e744b7407b847201642d9820103ee084c1cb80051c7a0a6460b8aad08720aec54a86b10ef60ca4003807b0ee60dc41d383db15962ed461180d102f207244ac896a984708040e7817901561ecc4b6897312de165c6ca4bb589421ecc2de407b97ee1a044b5896f11fe259c4bd896d0eae0ed45a08cab118a233c46486e30dba28cc4348833120e1e841fe826b0efe333c0c1857100f6296254ac6b10ef60a641cb832911f6195c54a868112d625bc47f896d1682233c464883311d236bc38589210db22c846114a958cae0ca434686690d421ca4786443980b20e5c0028e3d053208e460b821303ee08042d982c705da0c1c54a88fb0d761a044bd8bb5074e0b6c18a809508721a34334866b0db2111c6558c1b8eaa25c221cc96f0d7600144b6843916821224464877511d233c25dac329068d2d8614c8239072e0b1c0028e3d0912283460d8b60952b16cc14c8239072e0b1c02c80051c7a305c0fb820106522ed43b98c1b06e21224565809508721a343d58668887325bc35d8aad087225b42528b410b162a525dac29904720e5c163830717ee084c65682ed0c9601640028e3d182e2ab40fb82010b662d845fe8a0d0eea0b745da866897ef25ac1a88966976b1aec245867112d625bc4bd89671a7e0ed43ab8b411956231446788c9146621a441989070f420ff4135877f030615c403d8e5a946b14dc51a45b3800a38f42d98ce912f12a7624f8174946b130c071851894031c8c38d83348b6716cc4bc499b93e228cc5b28cbf087a2fda4ccc7750ee61bd24cacbbd0f410b7616e86f48b670a6411c8397058e0c1c4b583970eda16cc4c0c7470f2916ce1cb829904720b1c183876d0592084c194837105b60c5404a808d06ee06741d381f703e601640028e3d182e001c2d985bb0876122435787470f560f9437b873d09b22c843188981125a268c4d789c1191e254a4c0c94712b324844b6896f12e6103c5aa46318aaa310227eccc1194108e60028e3d072e01b411c8a0c89f708f45da44f9957e2ee2202c2c705821ac4100863083af25ec6338e8512260bfc4638f17133101661cb8329053201642af8e650e660ddc39b837109fa07cc11c899b033a13ec163846f03ae398c0028e3d182e1ac4100874b09f210144ac8acb07b2073c500495980b20ca43a584f905320e5c2af8e650e660dc439b82391cc613f40f9899b06ee067427d82c708de075c6d58405000a38f460b83a7089e25ac4bc897b12ea34fc47f8cb088df1a3442e866883af11bc017829906520e5c02c855f1cca1ccc1b8823909fa080473180051c7a305c1d38d8503ae2b2c1e783d90f6601444a3896b1e1626520ebc0051c7a0ca43a584f9133601642af8e650e660a641cb837106ee067411c8c171cc613f410084fb058e075c2378a9d074e178c55c898112a2253c4a9895712b225545608a351e2d260602c855f000a38f4194874b09f2266c732873305320e5c1b88377033a08e460b8e6309fa080427d82c703ae11bc54e85e3157226043de83c9151e34840288920930301642af80051c7a0ca43a584f9133639943998299072e0dc41bb819d0472305c73184fd040213ec16381d708de2a742f18ab9005e1ac41d3898107923614100897b1d7226f44dd8eab18cd3ae64bc8eab1582319c4e14eab9236244c41988c712ee099c78b822f13112ae62d7860c953b)) (q (ReplayFast.packedGroup 6 0x2602247c5f9091e17f23fbc7f701d92586191834a92bf188c39b84470a922a6c50a8c890afa30aa4aec68f149125663d38a7d0e111b3636683fc929b2084650494b887e28a2496c1c106060ffa493c00f1411206e25686790b2e1d0c73940018002206c10748fd85f61b0c6b748df80d605da46ec2ff07ed1e761178c0e8def0e7c3ca46f18986171c5c746ed8e86103c35d84e915ba1dfa366cd230e1d15fe35e888e8a4708944f64521871234c228fce870fc513e6077834a8947310c33744a185ee3ad2220c1c10fd510e61178332879f08646f143cd8632309a1e5c0d706650c4e17e83fa853f026c19c4215805e39ec298812301ae0d220fbcd9b15f5043601c8468810f25e404387b912d5021e4bc8087021a1e5c1f3876d07361d1c19481f70f2a16ec10a8625053e1abc1898370860f187c18341f78f6e07da189c2e90ded07de1f381f7042a1b1c194876d0e8e189439e84870d6201ec1e541f780f61d1c1cd876d0652120c2dd87b70f2a1ac436684a30936125c1e5873d03f607dc0fe837106ee052c18985030ec6158c6ce431387ce0c4c00280070d322eac068817903c62a146d943cb800e0f2c7318e4709b10f2e17084cd062725d41f389770ce61b7c18982fb088225743d388c911d225842568ad2862719cc38588e7118e25bc3d3896c861319fc2568ace85c325dc3c58972853b271c17089c0842b01ec3a3839b0eda0ca424481510b520ddc3ca81f9053a085436b410d821a25e210ac2150d2a0c4a183c21514750aee31183290eda1d1c39e87b107361db419482ba810f021c311823d0d1e19ac3348329000e25e43b6839b0e8e2a7c39e8e550a3e1ec452a82bb8d420aea16dcadf06b201da0eac5650aa21122043c23d0c461a3c3348005000e0e543dc82db0e960c241e783cd151e0f2c54081d50dea1eec55a8bc5009e021c1834311895a1c22184c2db0e520e5411e86230d1e19a4194837103ea0a7c3da82dd04fd0b6e311823d0d1e19ac33483290f6a1d9472a82db0a3e148c290873d0eea266416e80731d590b6e311823d0cd619a419484491dbe0c2455a8ae103ea0c4446f42bb8c460ca439987950afe16ec244829f11ba1abc376837102960f9214cc3891c4e09464fa8b1683b31a34605407b811a13ec4a3808d05d607641cb84a10872259c4b5807b074e0ed45fe877312f508e65fb894683af062c08f417f8e861d044d7408d8b660e5c14c825111f608e447e879d000a38f460b84f900b2249c14c8397000a38f411c8c1704a223ec47e84f902fe1e7402c84850de20b6c0eb83a717fa1cc4194800704020b2415d895f093e125c046809102f2034460880f702562b8c4bf869a924f2ab41768d8512ea25dc4bd86bb11f3322c6e9479d872e0a6411c825103ae0e9c19482c103e60d1a183c0d102f1075e1cb82390532094447e84f911f605fc24285b3000a38f460b86f105b60c1c0eb85bd8d7625d2183c39704020b04176892c83af36140eb894685b70f2416d425182fe12142d98059072e001471e82990472305c1948251060e23e416382c10d62080437882db074e16f43ce89888b7b2ab44ba897712f61b7c6e9875b1662231216dc299072e08e418382c103e63c72128c17f072e0a6411c82db04a216f45428927042613e4164814b1539249e16d89468b7b2ee44a3425185b60e5c14c823906de052c12842db8b660e5c0028e3d053208e460b82db129625dc17f897512ce16f44bd83b5196116f61cb80051c7a0a6411c8c1705b625dc19485b3129625d44b3875b045e01644b7861102fe08041648497093e257c3588255058232b46c280070ee60dc41bb8a85159605e404680d10b7a25cc2cb892712da15ac23b843d0cb235d446942db97ee01641cb80051c7a0a6411c8c17155a16cc4b582ff130505fe2d98059072e001471e82990472305c2448a0d0c4a1dd40bf82c9058e1abc10082ed060e0b6c556894d12b21bdc47d8bf7130725d44bb89670d762c524acc17f05320e5c0028e3d091223740a582eb16c1253614c8397000a38f424488dd029608e4128c4f9128d05fe11c829902fe09444a5c39704020b04183896a84a305fc4b580051c7a1ac41cb8239053228341d38059182e0ca447c81d904a11e764c5898d1e2e39fc462425192ea2ab41288dd312ed09464628a3312ee319c4bd417f800a38f4244839704720a6446e814b09f205fc4a341ff90760cca0bfc5b3000a38f4244839704720a6446e814b09f228341d38625182e0ca417f817f0f3a07fc76a825111f624b64bb8975196225ea0ebc1d712ed1e761cb82390532001471e848911ba052c27c8c1702fe36142d983e70d6228341d3877b040225dc0eb88fb17ee32420bfc0051c7a0e5c50683a700f705fc1948299072e1dcc1b88acb047212840028e3d0b6601ec1608059012a02340488c17000a257c325800712de1e74493896d1a7e18c423f84d90ec22ea2493c96f0d760bfc34087b312e614fc256871111ce27944638d408b7b00140038b0b0b791e7600280070b16165c0bc89730b7b03442b48c1886771a043a0820d082e39aa199c33b0e3e0cca0bfc4a103b213ec311823905320e5c194817f00f60aee16081ff05b20c520bfc005072e38f414c823900b216cc25082eb03b20ca4039807107ca2834245817f00f60b020bfc0790c46) (ReplayFast.packedGroup 6 0x24e449b876d064639f434989750dbe23fc4b886710e960dec1c38c0312b60e9c1ea83d715de36cc48b8813102e24a4385870f044a1ac4253834b0f2a25fc077885b084e2b24004493986461db4063839b15ae36ac55d8c0288db031c23641fb92862c1449c41378e9603dc26689cf026e37a406081fb1c55208e17f8dc48d3f1ef44a384510e8e1d9433888230c9639c43468aad12de34fc47f8975081e14fc70584ad12b6332c4b885c70986336476d8d530b32163449b839f1dc625a479183af1226246451e88c7110222fc34f84691b4217f2665c67101ee3c9421e8eef08be0d2c43d8a33199536867618ee490471d1c3b2897712de36844b8878b09861a4c55689750c2221dc18b832310463c8a6d0c74712ee1d946d08f2512d210f42258cc90d26245c4ba881316c93c9e17f8c749e4b03dc5d24f2392d232644b8493b8e9e136c3b4893b0a0d3c7607b8ba51e3604ec78e844a9e430dfc4b44e2b81ee13346bf8e2b069107ee19180f7099a258400481fb13cd325e3088677192d368619180f7174a320c4b083490896001c002824507ae01dc6d98da09e3b012c6bf4f15864604ec09c8f15011601da78dc0f7027604e40458a8288db1d3c2dc839f18421e5209bc0f71486133422585290a0e14242be846d0bbe066409b49e78eda1d3c39e493b93ce24ea786c3231e19332e39d83230a5225a42e08cca91eb171447a4f198e9a1912788c409145137fe5a28dff08c922964b8896d12de24dc2e388a49ce70dfc49b4c5d80920022558c04f039e04d20e2c1c51ce51b9e558834c8dcb1e7c37386e518b9229621f81b90b322294701445192e611444bd89770ab215ac3c54c8386462584641834898070c8c1b883470ff30b7c60146af85361aba074c7f901d13c367888f0c9e2b0f541a682df06e12f760a68bdd00ed3c461a781f906e13c3e2d481729e1b0d3c1b882df049d2bde0dc8af69e0f06a40db87ca9c07171c7014e05840a1f1227ac74f0b4a16d427a8e049e0725e41c4895a86fb25a41be895a89bf103c46389e509be2ce277fc1af0bf13bee6d18978948b29145a84ef98b8e2b0450e8ae89dd7232c31b44519a621142774c66b0cda188416e4d31848639543478d3088a314c42ac856308a225cc4b5897b12e225bc49b85c7037216642fc88b7114228cc5748c9901ae25a41918349074e2b02228c5631caa15ac774837b12e625ec4a3897112da25bc2288979073e256c1158e0b12e93ba64bd89730ac639542b5853112d625c44b6896f0b8e130c76e84510e86165c6d18e3306462b041d383ed069217e406b8f1a9dbb25bc4b689470a6225e447f822b095a1a144ba8aad081e382c76d895b0b163b7435886cb0e22239c46387630c5e183c5974e77881e39da719c4c3122624644f288831c6508ae343822a86d7052c19188a900ee0dac12583469dcb06bc52c4ee38eda0c8c03d88a919be019c0e78baf02de16a42dd814d09b238163b4848899bf02fc709490f99be243c64c4deb899e2f7a1a2c24b06892bee19384d501fa2bec05447698ed237aa599c6231c091e660df894706ae23fc64787991665308e0038c229837306c4bd4edf829a02a276ac0f70a9a37a400444018e5e1ce412184011afd3b4e36982ca9b3b031402181cf026d221e3a8888696c31d3c5b04d61848636746b04ec184860d32443c431110d3afe1218ecc9d7b090c76682849d7314943d74ead8ee217643d74eab805e02ac09a4e8383b6072c03b4cfb818a33ea60ac139027e03d460a4e73839e01da732c7a90a4d2a3638e871b0e2618bc54684f09c7b16e47414e278d9e191a240c481046d384e0628008980f301c3864e05849219aa6e9cbcf17ad2aa611d8aa880c70874031802c9a532f3c6944dab80a236aa6d9c05100ed36ae0e7813e97470bfc6eb4ba197461d4c3ab898a930b2e843ab8755130936760248243069a0d2c6608e59150a04d2200c68b080136560248ef102762a14013827c9a9715646a2c243120a1cbc5904d43890a10ec5d54d318cd619b439c834705d23baa690c68f1735273e07b874b16ee13347658de90cc235fc5904933939e1d4c3aa89ba925f24cc3a9892e96c313345b04cf18b762602660c243044635fa656ce1d0a1132460a8848899170e6c1b94c5189aa1cf22a3c547160237da620c61f0e7910ae21586d10c8530be2138008885b16dc2164abd86462af2613c09f0199308e1248a5498331f5c06b8122982f111c0ec85270f520b9c3de4c138e26201a5dcc18b0245273e5dc89ce978b186c10d864497731d644df4bb59e6a0dca5d9c2fb1d692ea66178268973306fc70983f880071334001852a971f044c2304b7386560022520c425148238ea5b0c39f0b721e5451185030da610da591c71317311526266854896171dcc1948ba895f72bac2944add8da22b3a569c047084612dc23f442d819610b42824acf843e10bc32145818b021222552cbef09112a562dc89e7053624d2547c4090a0929f600d85048d231a442238bb293db1a2c4f64a49823e2ef470f4a238a0600a42834a0d8486153c347832306b23bac4c149ed8c3631c42008116938b00a401281769383186c6288b2e9333023c04a8284932f255473d89c6920b1a3c3b245498a9224124c6c68d0aaa331c395872d1a8926262698bde930738141a549818eda))) (q (q (ReplayFast.packedGroup 6 0x8e011893681771b7c33d8c671a6e28bc6b440238f7a25bc6e288db0122008c0b385c712e225a41a88319076a315417f85cb0b8a079405d8841107620fc40b885f122a0ff43cf81c10be21b744ba8a590d02326a05dc3511a720ed40848adb01ae1704296843d12ee2f8c74c82ff12da25d4556853f095a103c22f888510fa21a405d85eb07f907964b483511a720bfc2e08747076a0aec0f288411076217c1fe85ef0be205be4bb896d0d0e05ba0f2c96906a20ed411081e50db2285c44642bb99ae25da0f2cb9b12d22b6c06b852909a614b4110844b0cbe383c24482dd0dea32744ad806d05c60b1a0b3c0230b8e172c2e087471b8a0d441da88db012204244b888ff057625d4556868102ce20f441d8d3710be37a41fe853f0bd602ea0b3c9750d022ab44b8893911fe1d1c1a883b5177e07946f4853f1c16103c4ad807b0012002c035816701ae0ccc19b831d1aaa089c43981c1007611141fe8b5308c9059e062840f095a14fc340839b021214b46ce843d02ce117c0bc887d0b1602ea15dc5c712e223fc2e0874706a20ed415d88411076217c1fe85ef0be234dc4bb86870d1205bc4b643bb922a319a15dc39b0eda1d1c1a883b5177e07944bb861b0d0e1a2439e8e0f09a6122464e8cf083cb0ed432581e511aa2454744422195b60f3406b82250a5a14a422587371625059e3b6839b034e2aac1fe816710ca33ac3ca416f8d0a31b2011cdc5004625a41a883b50f42246c42283cd044a2b6c06b8319163a0eec48c8883110221a417f83fd035e07040a989710a66380c5648c4d18c9054e4bb815309e614fc4b6415385fe25dc3f98c4680471dec6e28351076a236c048835b11fe32444bb8dc712e214cc261802312ea2ab470a882d107e286c46489d913ae380c072815312da110c43988550442256c1c8807b02de0fdc0048867117e237a110c68104161afc6828cd10c6d054e1a883b5147212b42078a3d19b2070476d858d1cb5008e1cd861b1c26008c15d816f000e054c1108c9d18510aee1cd876d0e8e0aec00440238d0e186c062842900963b144bf8f190f1e373404980229c27112459a4dc78e8e0bfc6488dc71bd325dc6ecccc712d9371e29f87f299230ed436f87a31236245c422881303c91fce1a883b50d0a28e42568a3d035e07046a986dd0fd631e47678e57116d05be3b6839b017e0cac0a68d9306ee0a6c14b87f302de05cc0368dc693bf0cac0a68af309110aee19482bb0e7a317c26c81f913bd237e3b6839b0e8e37642c5879511be1b4c3658c909bb3012c06285f9034e04fa6e2c09112cd30361178c0c8d3f171c34f4dbb94f600ac23d4d7d946620ec6be4bbf862e1cec5df83369b4309a466e803e9afb111c5f184a381ae128a16ac2d50669335e3a6868889470ccc19b822515ce1e7c2e086d90945237e06288de826f012c09b407f80fe17fa49cc0bf1271236e2b188da94730bfc6ec8e1e91b725cc4b5894711b6024451c49f78e860e2c4fb4a3997ee156429889371c0e28e44d58de103720bfc1fe4a399726219c45f8cd714712e4e0dc88ff07f911060d7844091b7158c46d4025804a10da46dc973012208e44a3809112d615ac2ac853112ce236c4b8896f076a25b44bc874317252cd63438b3491b7259c72a856b0ab225bc1da88db07360e7c4b489711932246c434888d12b5236e3bd83b512e2171c261853112da236c76e897692730cac07889389abf333c72d4cfb865624e23f9c19707c902ee20789e509be2ce42748205041a131c3e387f30175332e0a88f0e98c310545f4424d8cd6199c0f9824c97370e7c4ad4b938b8e165c7198ac0966b186c6af866b000a07cc5a647f18fe202ea564c335066e03941134a3f8db2089433649b1907628cc6dd497d876a0ebc4be493989aa3b7a228c8d10056142214ecbad13950246048897a826f10a410f8cfa812325ac22881371a4225cc09b845112ee24e44b78091005e01240278055089625b4792853f053a229249cc74b1cc628fc3574091826e114404886af0d322e6a494c02914f5024673d80f71e4a04f4759844b0eca1cbc3968a830a5201c404880930bbe0a1c5d58483005610ea14ec451026e24a473d89b101ae03cc03b835912d20ebc5cd829d0ce224e44dd89ab133e103c2568cc918c211a2551c213001126c65488cdf027235f454149398b8e326477c89191362220c5748938947f03dc78e84cd1522030476a4a378d1631c455149299e3a02fc4944943818e2e4a49cc51b087e2672494c0f71e3a2a4470946af8f1625da09bc13712e51a7e2998a38826f25ac3de894708a21a7c09b8e7d0ce224a43258e7112e234fc47f89750b8e14e425686af1e46246448b88bf102e387c38881b90d621afc49b846d12b51abe3258e7d1a7e12b409b89710a7239c44ba86710eda24e449b81b91c3e22f440b8ba30e221b6435886bf12b60e644c085a50b6a122431086ae92730e6c191876d1cfa1a343a580c70b7238f456b8507156e260478a84cf09360afc1a18bfb091124a673e897712e223fc3c585c70d2625d449489691e460ebc48d8a3f10d21ac435f895b08da24dc7398a36925339f44bb878b0d2625d436f88ff12e219c4191876d127224dc0dc89431252217c47283fb0e160e9c35f8c0315770e644ad49298dbe27c45198929166a2bba4a1c9770f16) (ReplayFast.packedGroup 6 0x1b1c1d383b5075e259c4b4876d0ed22ab44ba86f10d0225c42aa8afb18d61db4191837312ee3c3447c819b0d621a5a3b4c32306e625cc0df825506ae16644f088ff016a1504349876912e23cd42e384c30d3e3c3471b88b68ed31a4c12a89730a82155463589771e1a19ec06b8a13023e00bc3ff880113ca22ec61c46c7936225ca0f2c99506ae09544b9854111fe07942c585950b1a1da41d383b5075e0ee41db896712d21db449c898106461ac45fd8c8b06e205441448d91193a0d3c4ba80d70d020d4c63786c711cd1da62c5825511fe0d5c0df85411462323c42f886312da2284519882d02ce25dc69f84d9138225d43408265044a19b436c86cd0bd21e8a26cc43d088e380c4b841e5932a0d5c12a8973037e150401189e109b22ab40f283a7076a0ebc4b3896906461db46c98c8b06e205444fb41e592e63a3c2e381e512e231ac4bb44d9804625cc4ca81bf04aa0d5c4f088ff0e8e26c41d383b5075e259c4b483230eda364c645893906e205444ad89f712ea1a0435f88f912ee31ac19184d91e6a1da47128345054127de3a38693193a1e5421485bb03ea122400486ad18fd278647f896d124a32d417149b184aa23fc0df85411462217c4338a33117e23d42ff84ab09661d3a4cac0231241100630d84011c9525f634a86cf19c51d3e3cf874f0f4118de2d089f6806300c4092416783ca059a0f1c1510c6e05dc03381e283cb19ec0f249598d960a6c161457f8fd6250c6378cb70afd250e33f8681141124e63a3876d0b660c8c64581511549243e2ca84ab0bfd236e347824304fd21561fe81530b9632f23a7c5cb1cb51b4e36c854e8503094c14046c794b2396c30987e48b6716ec3698794856f054431b817700ce0adc0f1819706dd128e0928def07f910a63a486930c8619042148cfe8047008c4bd44358d1e188c2514433845e2fd20f3c00503cd008e0118972883f1d1c34a86cf043610d20f3c6951679024630e86c71775008e3de81e7004602443a7856312ba16cc31a841f0d5d07ee0fd893c883f158c02a8699171211f420f84328c6b16cc3a784cd1c8e36645218e7b0346177c24185a5051918ce30f8a9283cf1ef40f3896e8b673acc54f41e783ce25aa219c4bf00e602544f0899883cf1d1c01188551b8a0ed401181e70b66348421989710c6a25da219c3b5037216643a3863283cf10cc6e283b50046243c69081e7089a24dc46d897100aa1a645c48ef908fa035c24984bf039e04f20f3c0231b8a10cc4878d21012224dc0f38976921f15642b58e5511b724dc4b8896d17360e6c7918919122e220c40b8e03087e25dc1158975114b19fc35f84ad185910ce3a3802308662156299853f0ecf25c4723896c886737141da8747004610cc0dc85990b6634844bb863312e218d65778a630d3d18ce723896d16a23a8c45b45b38b32055c2ac856b1caa22944b8896d12ee130c34f822b11722ab473b8974886737141da802301221d9c6908977126e079c22689710d5e171c57780550d322e2448c847d1106124c25f8ae9039e37ea0f3c6df0e8e391c31987651cf625b43388aad12ea12b44ac840f0c221afc35986bd12b616cc219896900120c6466481e7122624644638d250fd2220431a84c508d2223c00787cc8b671d1c319877b0b660024219c21908651d9e1da85590ad639544b8896d10aa2b0448c88831c0610fc4bb868f0ecd21564b884c30b8e25b43a386af095a1a3c1158aad12ea3364207867f1db6354c2c5858d0f2a1ac431c86d90dba199c447860f088228143174435886a190a36bc5cb1dfd1a861fe8e1b0bfd10b64ad842d126d18de1cd8cca86131afc17d830918a518ce26a80f10eca3acc29544a3847a19aa219c39f1cf61d1c02480c500d63b1c09f813b005a073c08380771c8e0c14769843288db0c146e8442d83720e1c1fc43e58e820d4417f86bb03ed008e011897286ef1d2c75b8509084a112c6cc852b03463a2a15fc6330e2a18da0cec5c70a723b3a011c96b00461ef202cc059072e1cec39984cf09a200241b8842d05361222011c94701222fdc251802311b602440ce896912fa0afc4b8890f126d0afe4b4874b1286133c791891b10d2336c4ad8ce908d906764b889670b8e0ed40ce8de111bd06764b3876d0e96250c71e85b90736215439b873b099e1e5464e86a10936324436b897717f61a9c1bb819d07ca0b9462f82be85770e643b6873b099e134415d8a95053630fc3ca42bb86e20aec1bb488d89361b5a42ac94308da133c67444a381222fdc01188db158e13343a5809112ce24dc1da81b911be217c433883b1466223445f8977094625b425689391d6e288c060800910aa25a44ca8ada927313342c585a50b6a17ec24485c1177e1da246fcb93126d223641d89b1177a10e242ac6230fe70ca44f346e583720e2c1fc4689907628cc4ca833689472a6c22384a28cbf0c741134023804625aa2f7c67f081e2c1c22f41539cb61e7a011c94711b6008c6e2896f02a6171c2e083510372166405d83b512ee25c447f83fd10be219c6be88bf12da0b8e29f8b5081770d441da80ba82a725bc6488351076a06e417f83fd10be219c41d8a33117e2b9c34f8337066a035c112815312e10aee0ce815484430bfc29f8dd7190e2d420f2c6df05fe0ff4366885f096612ac51986e482cf0bfc36f8ca307f9)) (q (ReplayFast.packedGroup 6 0x24dc3b685b30146162c4c086cb056e1222051c8ad0f2e0f9c4bc8087004624843838c350026005c4a3810d013a24dc3b685b30a8206fc10083090146219c45f80d98bf20b8c3fb40a386b624dc3838921037e25e41f383fd0b760bb40bd8959091216a40f1409d8a8206fc05a85990023137c008401787ce1e5c0118087115a25e461a80130e0e24842a081bf002e24dc04e8b9b06f60e6c1048203044225a442f886310ce21345198801117e2b043cf83c111ea028c76b86f0814715040578e870f861fd41b0836306320b4c369409d8f2e0f9c4568979004624843838087186a004c12a8541037e23fc6478167146225b44bb8d3f10be218c43286c7114228cc40088170b1616342ca84d90de200c44c089c10d6225d41028681196e2bb463c81530f9a018605780d9083d005e12a854102ae02d42cc88df06aa06c2009c70712420e9c1d783b512d2259c19180130692035c00b837b07360e6449b895b016a2ecc5928b3e802f0ed44b38947075e25a419183a7068e090c4bb86df069211c41ac876d07720edc49081bf06e60dc40cd8f3500ee143c03c876719421fac25686791032005c15282fb05421c3c34e88ef18f222fc1714017928e12b4238832306921db41b980a30012002c4ad8211127229d449b4013875e25a41dc83b7076a15040df801706f60e6c1cc893712b602d42cc801304120bdc101815518b6047c04e80dd1b79005e1da8967075e25a4191876d074e15040df879706e60dc40a08aeb002e0bdc105897500c224dc6c98151193a27dc4c0858b02dd01860df80b50b32055200bc3a7075e25a43b683b512ce0c8c1b9814104aa0ee41db8541037e256c49c8bfd126e23fc05a85991b2e018445b88c3117222f42bd87d7102220cc4f288170062316c092815d09d63284131857f092221bc00b4061816a365c4b68599076a259c1dc83b70a8206fc47a869f121e17fc4b884b31896155465087e30d9e21bc3ef800900c2002c44f88f109d6106c3408cb680ff15040df807e844306fc67682a707f900462a081bf061206c46fe87e10fb60ff474785c5044222dc46188b914661f5c4f2879f024a00442754221837e150418481b11bfa0b8c48786d712361f5c493812482df25b417184ad044222f436f816e915b1dec42dc79710ab0f9c3de47a38e62186c6014707822a2482369cdf50fc5021e3cb83e709b6021c3de4031816e00c2367c4d501fa14a2216c829105620ec59d815e883f22b41fe407f80fe06c643388bf037e06c21bec15f1e110d560df8c5b05fa0aae40082aa80ff218c4338801117e01fc0924309860612cc5ac83fc8023004417f8e5b081601020f6ce8f0b8a243c3a741b18a8217fc47a885f10c228cc4f2854110da1d3a0afcd5506a905561c383ff13f2057a030c7d71022360c030815c810f26544b981b1010e0dec08683a7076a0ebc4b3896906460e6c1cc8349126e256c06b80b505f6045459f8b251d6904361bd8747128e06fc0868937022a0df452583f8821b0dec4a381bf02ae0e6c5cd8969022a0bec5d981ed18ea217c4b3897714661e7c3698f22810f1d1c0d8894712e62654011810d074e0ed41d7896712d20c8c3b6837106920d6423883730336028c5758f350a1e1d9c2568087126e055442d8a75090e26047708974810f1d1c28787671272021c4ad830912e904364b989950362251c08a8747037e15040868937016a16641be88b7118622e4519886913ca0ff421684eb0606102420f8aad12ea32e420a874e883f1a543678be486fb16640df85410d3e2d443b3410d92e626540d88947022a06fc20f85950b1a043445b88c3146621a41fe83030e9d04364b989950362251c20f858d0b2a162c0ab81150e8e06fc2a0810d12da1e8c556897510aa1bc448d886907fa391c4b885c71df217f4070870706f921564b981150e8e15043bd835b10aa217c5198e471ab121560df8ced07fa1b5c17d830312260e442dd88c710ae172c3e485fd0e0e32ea3d1c9470d3225cc08a81bf0a8202440f2895b05f60ff442f88a114661e8c36f897709b22702086c973132a06c44a3841f0b1a16542c58115037e15042568e1f0b96079455689750cfe103c1be885f10c628cc43f810d0e9d0df61fe8dfd0dae0c0c52c8913118e32ea0f2c9730b8e25c42e08157022a251c0df8695010e25a4048895b06fa0bec0f68c7512ce10044bb4091843625f2043c6950e8e1dec04381e50121107e0ab8115037e15043bd8855116e230c45c8a3310d20ff417682fb0606256c20f844f0de20d6c2dd84df8b963a3a20fc96d09be107c367821b1bc5137e55689750cfe137a42ac747037e15042fc8b510fef171c3b34769846225da2ddc1bf19da0ff46fe82fb1be502463b68c9d0f2a16ec244861d012200241958c508daf0ff418188548797111c395872d0d2219ac5688967044a0f2a0f2c5a9131106c64ca8973037e150412a835703ca0dec47f83ff1892217c430886310ce28cc4078801117e1bc41cd8937016a16640d8869f167e1b1c0af86d7076a328404e87f68de325b44b48f23075e319c2aa879f1d121e8469f86d9088e302c2e08c42802702d41ab87ff1002203c4f2886302c213ac1ff83f91a323334009849105ee061a34bca2512ed07963a3899506ae09544b981bf0a82008c0f280cf126e02d42cc88ff13c2) (ReplayFast.packedGroup 6 0x37520b5c16b1242003c3cb84db07ce066c04ac2430ad207946a28dcf00321a3c482844903a61cac397805518be04fc725828505ba396416d80951a85066e00787b712f225dc26d800f124205ac0f28aad0122080a0b5c921012205ac4a381b7001e07e432587b712f21d0c4ba896d11fe34fc66286810d7632ac39586d90dba1b8c6058c5f1a2a25c412584c303da02ac66f819b126d06de4a3844f001e15a40fc87b712f21d0c74c897511fe103c0f1895b036e25c407b8ef703523c6c09c873b0c0a2e7a0d4c40f0156337c49b816d0716240448689071ae228cc4348899095212c41fd8ad50352054a0dbc40f098614d410881b703a624da108c535081e130c0db893711fe1bb476c858b06f6368c1758cdf04132ebc1b5817282d725dc00789210ad21edc4bc8743012205ac1018aa10d2625b2101c17b12e905ae00789210ad2080c5508671089e112c3cb83e70f6e136c3a1816b01ee2fc45a186050bae1cec26a81391de22c841a4800901a60b941f1807b1e0601fa0b5c091128e1d0c4b884c30a6a10fc36f816b1b5236e463d86c10d6a2fa2101c44f0896003c2b489910e5a2d0c4a3867d12ea25c42078535087e2eb413082591bfd07e62b48e7083db159c0e68139027e03cc6d9419b871616840b68901121a241c519886911321e840cd8c6109e107962b48e7a83c72fcc362820b1dd506de3a185a1140605b20d8c743081e1aec4f48e6a833706dc189417b8ce61aec0b5416f871224aa0b6c7430716283a0b5c60307e23a120aecf2b0d760fc430140a584861a3c482855103aa393477480a519822952048c09102b9028e36f86790145059e33a8bc082bb003c0a0c7b712f102461da809112cd04a60508378821b1b7c33989c881c30a1c571837306f20ab41d240918122248203fc97700fe256a06cc0e112ed02461d7896906460e9c1f7800f0ad202441a4834701ae03dc07780f303e600240138140813b24dc498896c81230e9c1d7800f12d215a41918349068e035c07b80ef01e6024406c809d02ce07340e982df162103661d7896906460e9c1a480f301de0d1c2b483e907de1e5c26d812902ba034c08683230692049c07980ef01ee0d1c06c800882bb049c2b4877b018a008458882df00ee251c73d816d1b220c341658bcb09721b52094c3230692049c07980ef01ee0d1c2b4879709b60954094800901a6036612381f9048a300c1b780770eea1ddc0b580d882530c8c1a48129015603cc07780f7068e15a4062802100522c440ae8d9102db121c3ba8bea81230ebc4b48323074e0d2407980ef01ee035c1a3800f0ad20fbc0488141813a251c1128323001e15a40a08971027e073412589771e5625d455086710d26038636f80a312d902461d383af12d20c8c1a38225069203cc07780f7001e15a43a1877b07d20fbc26d83e70156049c09480e1074a034c010802902ba251c5eb8e7b04862afc2398f01179619c4253809102da265c6b889a482db05b479589a282db24c45e0894081233aa4048415d8e8625c449b893112da25fc25d807705b20a5c12582c512ee1ac433d815c82cf04fc0a0894682bb1b7c6b74141844a25c40aa8009049209144bb8db3028225b20aac2250096010c4b68077049625dc0a0c67d0dbe028a070c1d3075e25a419183a7069203cc07780f7068e15a43cb80c502d205b4070410d88e20022070c323001207e4122837900ee1dd43bb80d98912178c25c860c814714d421f8bc71b6e196a04ecbd7009e077409f40918c0626ea043c20b0d7233941548d17052901fe3618602801f003c4b94017893600b2009c1bb0fc5004641d8a33079a2f9c3cf400f87ce1e5c0118707124215040df88ad12f2021c1008c350026005c4a3810d001e088442f886310ce28cc40088bf11ea243c06c858b00fe0044092874f00721fdc761407f8d621afc3ca89750e6228ea008c3e70f2e008c49080b7015e06fc2a08707115a30d404389790026005c4a3810d001e088443388bf01b2162c432881705f6027449b801109661c342fe86dd03ca31e44ba82070f9900461f38797004624840df85410e0e22b461a808712f2004c007822110be219c45f890f11ea28cc3a7400f8f2e0f9c01188ad12f2248400b8947010e30d4009810d0e0e15040df895b014601fc008858b0b1a16540488975001e217c4318a3310021bc4684874e801f251c0df83fd1bfa0c0c3a7891b1232245c3eb88bf102e047c092800f0282172c0708e1f0ecd050652c8e5b1412250c3598310802315040df801080ff028c3cb83e709b6256c043802312421c1c4568c3512f2004c00b8947021a027449b854106b61db42d9807f0b1616342ca898101221ac43658aad12ea12240a8814110be21844328a3313ca205c67784ef0c562bb43a74141837e33b41fe8dfd07220c0c42b874f106e1f2448986dd0c261f940f5829080ff15040df84df00fe0c242dd40a38f2e0f9c4ad80870046248438388ad186a25e40098017128e043404e8541037e02ac05780b7014625a40a0858b0b1a165426e84e7012225d40008d2710c222e448986d6828315040df83090282217c4338a33117e07b20a0c541037e3a3c2e285cb061202bc6fe87e310123a1c0a3831f03d60d9c429884f117e244c35040a38f2e0f9c043802312421c1c4568c3512f2004c00b810d013a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3704004848904b20534036817506dd04761d7896906460fb41bd83b9076e0ed41d3815d05fe01fc3cb811d12ea1d243438f03126e029c03d8bed1b8212243688c29154e32145678201081225b422480090a86143c04c8685007a318c2588dbd142504761d7896906460fb41c4837b07720edc1da83a702ba0bfc3a1864b00fe003c2f286811e0624dc1308ccf0efe162c2c981cd00f200dc45487310e66047405580af016e139427182a71a3a072431783451832233a08ec0370d020bfc3a1864b00fe0a44112834f01ae04743ff8803118e205c6728cb709010a4601b864b00fe003c1348571105220c469f896d14662c9c2b28a27196614dc4b842618d021d0c486890704c21f5c464822519ca0d3c11b80d7103e2094743806f006e0472130c6810e862434483890910662264464881719fa09a46728711006e09843f1859f082a3a1c3e084c709e1060e00785e500fe192c0aa83af12d20e9c0ae8975126e060c35886c31852256c10f8217072e002412c814d06de0acc0bac297039205d20c1c00f0bca01fc325815512ea186c34383b9076e0bfc3a18781121a21a41ff81830d0a25b42b28e70838739c411081d50455060e3a18781120e226448688331ade2dec36c811b16fa19a20aac6bb05fe1d0c3c0890d10d20ffc66689071192226441983b9076e0ed43408ce516f6046c27e82688237046c089886d04c1027604e8946826f24044868a3310d21e7c3d083f707f21b8c0c18303038502763a180cf00fe003c2f2809d124205541bd838907020e2c4b48295126e074c4ad807b19be0a9c2c5825905220024340868512ea04dc4b642a780f605e40b9806b029a002214ac6b10d7625d43a4868718522a9c4ad8937005601ec0e9800919be053412c817285231dfc17f8cab0dc624044868909146621a440b83fd0e22335404081c282ab0bfc3a1807f07ee217c4308863146627cc416879f0f021b6435886bb0df225d4343861b19ee30a204ec3b5019e01fc007809d0712259c1d78969074e0bfc3a1832312420d241a381f901e60894125807700f232843ee89750d761a040aa859f0b2607361db83b90fc620d41d782ff1cce396c65b861311ca239c35188c71bf1055635d87430efe2434483890910662264464881719ba09a4388803f08ba350204ec3b512ce0ebc4b48323074e0bfc3a180cf001e0d241a380d704960924490856903f203cc07b80ef039a25d44b880090d761a040aa8b7b027e129c05580c5005225fc04e426b8cf60bfc5fa826b045a0982131c2cb05920a5c18a4261806e00f444842598b4616c4127c9df0eea1222067c947019e091e4bb80bb12cd084636181f6819f033c4a341ed900a047a067c0cf12ed078e0d986368293184429040cf819e01fc17f881512d225e403f800f0292078c110867b0dbe1d0c0d8832305fe256c0468c8301ae07b44b68543007a08441198e89123621a441983fd04d233e40d581bb045a147a119c3a707da0d1c3ea8122844315943498aa08423150c01e81210ffa200c51987d31a3e3a220f6c67b0dbe06c44ad8397011a0c8c17f8d6f01f21ac41d3834717da300c1278777052e0b64700848883c7057449b414985fe05220d8c38911f905761c5806501a327d40b640cf928e25e44bb815d00fe003c2f282ff0cf61b7c40a89690646033c490856915423c6c34980d1071625c44b689370986036429a843f1b52074c112822d18f604e41a385cf01ae0e9c0e186b71c1903461918f1b00fe03e41d38347044a0342067c07f05fe20544b4815d019e3c0c1c58921126e06a603d8cde819f0c8c36f867b05fe1d0c3a4807f001e136c07c8d6f074e1ac43618349068e0894067856901ee2a8434980d181b225c2067c3230692027c48f80cf01a20e5c01480270f46191a0aec15d128d06864a6823282bb25e44bb807f05fe20544b4814986463cb207cc2ff18e502a63ee8da0812303e40a480a880ff003c0a083e7012204241ab894701aa25b4654800f0f2e1d0c03f868f04860294395872f0e9219a41a389750db20e9c35d867f03d901fe3a1809102120d5c4a380d512da0f9c65489770cf2057439c872f064a0c8c1938da30012180c03f86b10d76086451d897482bb0f9c04889770e8604241ab894701aa25b42a18ca9001e05744ba8e7b0aa225c421f80d9044a0d1c1a583a701ae3a2450e8bc681b325b421f867901b22d6c71c415d8ce60572051c34701ae0894051417b8e861aec2078781120e22644648d8882d719fc35d840f02da16841c5890703622264464862f0e42185427880b9016200043e28f07193d0246007809102d605ec4e9879709b615a40fc87b703c61a3c3b2872b0e5a25d44bc86bb035225b402a82e712ce0384142866905da1b6457086f50f3e07342428917027e205c72c870d0876041e2538baa81c315a434787650e5e1edc1f38225048208f40e6813f027a337c06b8c25013e24dc004810702da009c0d0890101c220ec101c33d12d106a600785690f6e1a3c3b2897903f225d435d872b0e7e113c207867f03da1b6433386690892090411e81cd182a02ac0d48cdf07e224dc3c085a1120e22644648ed109e107b63cf8cab12260fc471f417b92ee02440f181ed001e15a473d800f09b62ab44ba817b028107b60b589d283c705ac1f38238836f013c09f419b85f6) (ReplayFast.packedGroup 6 0x5ba020c243137500ce05b8041024500ae36f89c905fe05d2007c00f0f6e0384051802b00661a543a4807f001e044c4b383b512ee25e430d81e3126e02741bd8da31e0613ec10d8bc51852126c36484890b4605444e2877700122abc26b409d8056003c03f8033014603844bc874312ee044c4b386950bca027409b821b12b60bec10841378c360ed43a48c290c8a1ac424d878103ee27ec48082fb06060bd40d58a3312b61fac3d086c9116a12242b785d0813b00ac0078033014603844bc874312ee186c3cb811312ce0ed434a84c30a6e038c04e82fb12b6086c61486b10d921e045978901087a341a089c1090e921e5c05289768147003c3db80a281b318f432184290842093a051c00f0066028c110896c814700ac01986950e92003c05185510ec9028e07080a312e2381c32589671a16287474440a380fe00ac019874901c225c4051800f0d2a1d94303860b0a860424227864b0b9a044c1bd8c8112d20c8c4bc8f0303c6036449b822519260a9a089ce7f1202217c03f83f907ee06ac4bc8c1f1b9103860158033001e079449040a3874e0ebc4b4832301460d22019c00f0f6e00ca04ac83b14660ccc3cf82250db23932019c97512f21aec0c680e1012a1cb4395873f005601fc007879709b625dc34781370226259c6d18f03076a00cc48d8913123221144f288c713e6220c667877f0b2605ac4b8817b05ce25b20bdc543081e19fc6c4862f015e02dc68e416b8e56130c29b80e306662d3c28c41378d1e1cbc395873f0f2e0f9c00c8243068e2b7c33483a70db20ba43cf86f507c601dc42e89130d5627cc0b7878112b60dec572830d058d038604a873f12f200ac12a8175039a368a04ac9790e7e0684015800f124225dc2b4809506f60e2c78189371b46074c27d817a812b0f9c26d8797001e00ac490809512ce0ed434786bb0e561cfc12a807f0bca1e040fb8901026e0bd441d8a3302d61e7c3d0896d0db217041e5805501c219a20d0c97900560954007808d82ea02346d1418d89b62ab40c68efb12ea06844bc802b04aa05d40f441a192f200ac12a800f02ea060a0c6c4db155a25d40d0897880db159472240338226259c1da802b03da25dc347838b126e0e241bd86bb00fe003c3cf87a10db21b7437185c10066333c3bf858b0b2621ac439801300da0c0c37f87011abe2fa40c68971088a15440dd8c4512d906ee2a1840f1cde117c39189dd10f501b61da8977005601fc00783fd10be218443288a1118e205c036867f12da110c104406d8d1e1c440ea84a70c1a07241208305052e19a430787370c4210145ef806d0911004e0d580128067170437186d912ce0ed401589770d1e095403f800f12022434483886910fe226446481bb07fa0c0c37f870103aa00044b682371afa173c4b840018a86103c5a084690c5e36240198615015e00020eac56503aa25b4333840f1d2d06ee48388c9113224044b383b512ee01fc00781ab037608dc3f18543081e19fc3178d890c2a3a1a089c1ed0d7601fc0078781120224344838a3310d221fc703879f0f420fdc1fc86e30dfe1c042e083030356044c4bb82379142259c4b68c65041315946be8a3512e107b635d802b001e1b7c339861112ce0ed46338913122e231c40988170f4e18bc5b2870912da102421e84a70d32159423a41a18d760684084802b00fe003c3cb81cd03d20dec1c58f0312ee24dc6628905014a25b429885510c16181c4b3840f0cfe25c415383b5098602ac2778b8b112a1c8c3ec41e98d7600ac03f800f0f0224044868907146621a443f81e90f3e0fdc1fc86ff0e02044c4bb8cc512d907a60848797076a25dc0528966839b1aec015825500fe192c339861102ea07346588e8907e6246c489891710d21f5c46389f310263c5c317877f181e080427284e1044a128a0e6c3b507d6259c1918f2a834325e4015800f011a00ac007818392ee24142b48920811b0954325817506f60e2c7818921126e15a404681d302f7337c09f82a70092096400441758dbe1aec3c08789021a240418182f513e228cc607879f03d20ed40d041138a86103c0bd811308d1057e35d8da30f0100ae01587b7001d05760d581bb044e297c178815d1c0a036a0aec2270fc610b4133411b836602d40f6816c81b706ac68040cf99f233ca04ec07f07ee217c450883b0a6e038c5ba8bc7194a299a037cc2918ee19a2015c02b12f101861cb82088057251c04e80cf0c96003c3cb84db0056070c17f874300fe25d435d868100c232ac1fe86e3035606ec0378d5f0b261dfa030c2ff0d02219440b87110e8621844638ce50676218c4168cab0dc601bc3bf8593199e1b7403f800f0bca0184447886b1116209c44980db19ea12d2037c68105fe01fc00785e5121a241c484886910662264464881707fa339438881ab0376046c134806f104a057411b40db8d021d0c42f88611076231c19d8ce50f8a036c18e833682bb2404486883b10d220cc1fe8cfd035606ec0af87e2823b0284004406185fe1a0465586e30dba1d0c03f8543007a103c08e8c63040a12a4258815d0efe164c4458a590f8a06ac030415d920224344838a3310d221fc3d083fd08ca2fa40d58878823b2d1c6d7402b813a033c1da818312ce0dec1d78969074e05740078323023a1ac435d89750e921a1c6148aa700563c0c49b807b17da)) (q (ReplayFast.packedGroup 6 0x1aec6d78e810f0108863a086bb1b360192001c74b0a96000a015c7530cee1d0401541f98e96152c26689ea8363151429e89b683070ed407182dc819f038c41d80cf147e0cca0a0c43101921412074c7c701d102361db84fc80c31e5c1f3892105b6018473d806105ca0234490410d8e661dd43bb8b010a0502361f38797011a008c08681f912ed04363cb83e7011a008c0a089470c961e5c1f3808d00461d2c16d86df05fe02ec33d89670442112c4b68ecb12e210fc13081830cb6195411287150e42185c0d8895b021a35bc36081d31d1239fc48c885f11ca240444183fb0e1e1e0c0d384b10b162fa4508851d01ae0d2c7788e2883a70e9c1d7865d068d060e36f89f111aa239448a870b0e1e32fc35a86c109622fa2030c2e500c224820b8c02502e105d60558a8e80c30f9c3cb8975011a008c0308140811b1e5c3a98757183625dc104896680c31d043bd874b00c209540c18753011901861f3894700c2259c11c83b502ea256c1f2810d9b460e2c49b81d3018e16bc15340618ef61e5c1f38e7d11fe19c408689771a7e082460d897105d6263c781838b126e074c06385af00c10bae35d874113921e045bd8ed90dba1e6c48084a909620e9c1d788a11cce25a426483230692035c28e84570a2d0436795810d0646263a172c04112dd0b6e2ac85691836008a14cc74b099a28542ea80fd0c023adc1088a2317da0332111c5b703ab169c0ea41fd80aa0124468417585ee0a620a4c7410ea605d2070c6770291020617b867b0dbe1d4c0d886c30e2a1c2c65588e5074e2f52020c2eb05ca020402081090f2e0f9c0fe800f0e8e1d4c3aa8757183625dc4b382db014a090c070868f0a9e25cc1658b4b095a1b640df89750cfe1b3417682fb04fe088c551895a85d70b941d7896885cb02043cb800f0ea61d5c60d896712ee1d1c16d8a0d12090b6e020800f01021edc4b987470ea625dc3cb8c1b0f32376215bc01912ed07f60408041038704540d5c7b712e505561ab894681b71ab40fe8626800319fc00040cf8eae2cc204ec32d06ae329c067882101b5020602081090f2e0f9c007871d0ea61d5c4bc896712ee306c04089470d1e02743de80a50e561cbc72540e192da1a443b3409d84862d2c00c854f0d1e0c8c1ac896105b61bd477389990c4231c44c1866b12ea34842238525039225b430685430b161bb2040c797001e306c3a989770eae259c4bc87130082042412a82ff06ae02044b48efb075e34d41fb809d12e62184431895b0aa227cc4168e4918261ac44ba8c290402087c10b89251a9a0022040c00f0eae259c191879718361d4c4bb84db07ce02040708d3f12da331c15b872b0e5a0b92070c04106ae0bfc12a800f0ea625dc4bc87550e361c4c3cb84db0a861e64342803d12e6070c4ba86bb081e18bc63188cf119a23242588869110223a41fe84650e1606ac371887881031e5c0078c1b0ea625dc3ab8967074e0d241a380fd0492092c00480e1010234fc4b68555088e263402384bb08f90206007875712ce0e9c1a480d700820d5c17f82550ea625dc4bc879709b6150c3cc8685007a25cc11981c302aa25d2020c797001e1c4c38d871d0ea61d5c490804112ce25dc60d80810e8e03dc2ac87b7198e39c43b28ba512e625b474c8975087a198429f84ad1c16103c1698e6f1642256c2c585990d621cd437b893680832484020800f0eae1d4c3cb83e712f2259c4bb8c1b010203dc2ac82ff1dee0bac39d8d7f0f7a3bcc29442eb966e3c6c1d38cdf126e0e2c58c816c8083003c3ab87530f2e010449080810f6e1d1c38e83e712ce25dc60d897318d603dc2ac896d174a1d94738853f095a10f4330897505a62c84705858b0b321cec6bf895b126e14a4062806b073e2bac0bb429386fe16640dc83fb14960b8a020c00f0eae1d4c3cb8921008202020becd31120902064b3894712ee352c60d40419242010400787570ea61c6c38f87130f2e0f9c17f82eb12d225e44bb8efb060e25d435d868102be14844e48b7b1202243448386dd0dc6213443488c906c20d7c1fd8ce502fa0a4c0408d16860f07e43de42eb85fe1c74389897912ce25dc60d8323166e03dc2ac83d707aa3bdc7388f1b12ea02ac66f86bb0d0224dc1c585a113262dec54684a7081211644b684471b6611da020c00f075e25a41d387570eaa1d4c3cb82eb060e259c1918b37068e01044a74307924624bc5b7891c85d7003c1d78969074e0f9c4908bf70eaa0c8c59b897085d31d344ba41899466334a0c2ca33107606240c28ae7066d0076241801c81b31a4c06c42e783820c220f3c21d03cd0b6e19182da84831d6c12042e58aaa305a135c35704d50b7e36e86fa812b1d5c04a401d80e2007212ec74104b903661cb80d885bb14ec74942d98b1e2ec2169c7450bdd0b2e3458400856f155473842a7872e0a9a159c54b0c690aa61cb8bdc852b1a2c6b042918eb21c12130c67b1b7109661cd8938849f0d4421942418cee303211bc325184508463a8854680c7011403142098ab2273a0f6c7530f39059e3ac816681230c9c04841e986462b5a0f2c5611bcd078e3ac8b4483ab0e5c12741cd8eda322a0ddc75114a106861c58b22831b1a4c520417b8d162f120b7c323068904de3a5895c82271d241834025893a0092070c0ff00ed028e6aa8336813b0e2403fc2fb1632) (ReplayFast.packedGroup 6 0x9aa06ac74b0aca0a44212869306f616bc2ad8e3b031a032c0b480c30e6e1cec0048a9303ea07cc1bc83a708de03e44bb408792f21d2c007856501aa01b44ba8b67120e2324486883910d21aec78f8061128e23fc0328681199a34641fb8937075e0ee416e808712b50356007806102120d5c06a8cc512a6255c47189551b0a1d04301415b926e0e5c4ad40a7875e06aa009c2f704162d5a007c0130f2e029c172815b001d033e25684cd07f22e6442f88670b8220ec45f8529177e2d4439e858b185502762568b98801f0b94053800f002601840fc80cf036225b44b981bf1e46298c04e40cf83621124170896d03861a3c0c1897112e606fc2e38e1f116e033c4b341c38eda1d1c1918243003224145af84f51c9a0e6c42e8794830704243838972814f251c0e18183001e004c03081090f2e0b942a587b7014e0c4c21e896d046625ca053c54b014d0846738844a8387251c0308183001e004c0fc81c312da152c1088ac50156365c4b94211927e0d5c17f83fd10ce22fc4b985450466387c21e82fc83873a640e1803d06ae010417f89af135a28c40df8545095a2d544328b5714721b34206862d102e172c2e28aed1cb507e63db8012838701044ce4183801e004c0c1806083573a7c64c41838f6e06c4108409d92e237c44b9406f8f2e0baa007c06100260ebc4b4800f02121e5c04e82e50a9601bc3db80a79ce23a82037c4cd0a961db419189e70c36112c18885ad00dd02760308013075e25a400783b5074e259c3db897308921e5c05386ae801f1e5c007809d05ca056e3db82b2813b003c1da83a712ce0c8c5af86af0355003e4b6800f03860edc1da83a70e8e0b942a587b702b60274266854b0f2e259c4a38973062a24dc0fc8e99095a365c21e8159055622ea04ec2e5099a02720adc4cd0eda16e45b0839b00561e546fb87f30c4a223204ec76d12ce251c4ba8183064600f4341895b1576279c5fe825917de189c49b88ff0c9601944318801105a02743db8314801f0d2c0e183b5074e0fac1f6896d0f2e306c007810906f61db44b3894712ea25c44b78323039a00f4341853d06e624dc79a834f044a09a44188b27117e04940ad8b5103550d561c3896712de073449b434b83860ed41d3834b06aa25b20e6c74704b207321aac76d0212259c4a3897512b62aec191803d0d0609641b9893711fe3cd40328523069d0d2e4b681c3030706ac0df894712ea1a0c01e8182839b0c8c3b685b9073607343ca83711e6a2fec6c8834e8307082c0c14013802625e21a2c3b503ed004e009885a862b25b42a28972862713343a48a431b32322407e857d0b0a288c0048d7f18810c4626683230e92112c1bb8a431b32322404f857d0eee288c67f873c836306c44d081b10a76267a184c77716010c1e30b8654842325cc0df815512da251c4b885c7147102562ae84cd1d363662037c4cd0baa2754108401385ca004c03787490aba1a543b2408181c60252008c757002101be040896907020ebc0098061021225b40aa894711fe00f4793868507ee25dc43188650d0e186c4168817124a09a4100822500dd0206172855d002602044a389671ce202ec4bb40959076228404a429987ce32a2040c2e50aba004c3a4808106f60e2c7818291126e2b342d781c900f63944153408180c205544a388ff01010a463ba810d8eee16ac08641d39b3225c2040c96d0aba1a1401e8323021239c4225897701f21b7c04083a703a6256c1a4822501ae0a641348971105214f414842fd8b823662178c9fd12e50bae4b78c1b001d00ae015850685bb0e9c1d7826112d10ae618184b11ae1098602c82608027004c4bc42ab8a8a00f4400887f1dfa294c23242678556048a0c1c2f716b9004e0098974812b3a445ba401385ca1e5c1f3801306f60e041c58969012a251c781893703061ef20fbc5c71582385c50e8d6a830701ec3a5855d0b5e023426880590012032c10c806b054e05dc5428bf8812b004c1c0896907160b943a580610f2e0f9c04a81f70305098603d808c84670bfc61d8b531461060e1ab825507161d2c3cb8449130a25b44b889671e0624dc01e8683076a038c423807b030625dc4b9855d011a23fc39b86bb195615dc52f409580260e044b4838b05ca1d2c3cb83e7012a07de2a584cd1e0624dc03d808d0f790256009838112d201841728971012a25cc4b6803d0d0614ec2e381bf0eaa0c8c1ab874103ee2b0474782dd1236244c3be80d710d220cc463896107fa339411282f105fa099c10680dc83ef0d5c1d383eb0692035c11941498bfa36c4233409587160dec3a5855d1e0624dc03d85af011a1ccc2688009159a032c0e482a6811b16bc527802b94460ae2009c2e500c20234015854b099a1d041f38ca90d7625b44b3878103ee27ec33f83b50eae240448382f50d12232400987231aaa104c317402b811a00ac030844902921d041f38947195225c44b38977076a038c04a8901100d02964bb8905128d023601582e500c2052442d874b02121e5c4bb80a5128d00ae4b6802b07ca259a015c06100560b943a58797011a152c110893712ee0984105895b05d6208c4b942eb899a16bc5278df71446030c00484371afe01ec3bc426184c20182046c02b00c225c4196803d06ae0984102868304aa1d0447f86bb1db22dec3c084b1121a023425e42618e82))) (q (q (ReplayFast.packedGroup 6 0x205c04b83c705ae029c0558017128e2e8c4b684b70846011c037401780ce011400b40a78a821d0c2cb89e518ae2cfc65c8d7501da1ad456140979e0625a41d3832306f60dcc0a58acd00ee019c0a68bfd001205445f784890316025c09180ab005e005c4a3803d12da12dc211806f803a00b200bcabf0432005c594400d8f6625cc2cb8541037e002c1d3806f0b821ebc00683ff1a562182037c1bf00dd025e0c081d680fb03ec0aa40418ef60dec1c58da31e0623ec49b877306462b344548bef00f6019c6c98dc10392122400485b109720a9c014801b094a0abc04b400d874e0b4417d800d06460bec47f895b02b62d7c5668bef0de5002e00583a912cd002e1d389690f66259c1d883b3014e0fac1f6877b1e060e2c49b877306f62ff46c9800900d6002c4b9859712ce0f9c0848f0b0e8601043bf86b10d7625d43a4821f08520b24614896d05360a5c4bb844b05c61bcc45b87af1142342c4b885d90bb612240808add085e1d8c32387370a5501062cb8541001e1d0c4808907121620ec44c88bf18ae3a542ff890f1a920b8c2e084a70fd61f8c3d788b510e21f046aa86d90082130c071875d00fa1c9a020c96d0e8625c42e985550082102420d839d0ce219cc02b8474814f1ecc4b383b112d21dcc1f381091e161d0c1d38973037e15042cb8783121a242c43488bf1d6a2ecc17182ed11fe256c006896d126e056c34c807b1b260024026826c812b3a1c6aa807d0fd1023633b8c9704162e744674087828e0a3c1b2408586ae128203ec71b03de0ce2006c00d01a20ffa006c5a1016a05b448689070fae204444c812502c213ac03e800d0922061a037cad911723a52032c77515e501861c5897880af25dc22389708083164c68840138e86264c479831f1d0d003e007801300820b943a58e468083003c0098e6300dd004e007806102121e5c04382e5012a029c746843d088e004c4a483b5198625544a98b6511aa0eea009c00f012a0184084808705ca1e5c0538e8d088e0a6402b855f0e8e01040468cc316ee11ac6fb85b9002625a47398064802706fc7038d850f2e2e841f382ff1462217c431886510ce20ec5198e7f105a205c4c589c719fa06241be8079006e0214576801316ae017c35889630402098a053c095001e021c3cb898d128e0b9404a84cd001e157c04380570f2e029c349854906ee16d42d2878f0f1a370c2448d7f13a9029e030808700ae025417284cd0082029c4b982ff14623a8c42f40a7874e0ebc4b4876d0646279c06d8370812b003c172855f010e1e5c1f38c6900c2029c0438155012a381c0b440a7928e029c056806105fe316451840ad810e25ca053c00f021a1a3417280570082018408483a7075e25a43b680ad084a2c0c0538ec4815b0184007808705ca015c0868109074e0ebc4b481cd12e60c8c020876d06e63cd41a782251c4a24fc1b8832d02aa157c4b889750f2e306c29d82ff076e0ee41d384db0e8e042406a8eb506aa02b449a8a95057624ec511811c815b1a0429d85c705fe0edc1dc80bb19fa09a41328037040a328406e87c5015a132c64640bb8b8e20c441688bf11d202ea06ac68101aa24da086c08700ae0104086894702d325cc03082ff1462217c519897115de25da086c06102120e9c1d789690eda0c8c1b98f351e1903562e3886510ce205c45f80bb996e1644704409592a2253c1a28948811b270c05d8986810f1edc02bc9790f2e0f9c3de800f011a1554030810905ca1d2c6618057010e0e2c78188ff12ee25d449b82dd1961015e2aa84cd0e961a342238a9b00ae025459980fd185d02361f38797011a1ef2047c0590055023600782e50e9602346628247128d02364bc82e50e96003c2b28797011e368c1c58f03126e098403d83d707aa023403b81c9099e12ec2f18ab8811f003c03082e50e9615943cb8c1b02aa0104047868d010e109455380d5021a23fc1fb410d8d1a1d2c2128aa70d622c0c42f8861146627cc3cf87850db2162c68a8e3b0a0a1344013800881ab003c581806102120e9c1d7896906462fec08680a786462fec1b983711e6a07d415a816f0541023e172800f0aca0184084844d010e1a4c212805788f611d404780570c1229f2043c08705c9010600780d50e8e029c2aa8e45008101964b38977076a39fc75d4041801e029c2aa80d50e8e019403081090f2e01044b7818d02d23a345bb879308d637da0b4c00f01aa029c032804112de05a4030818306f61e5c0cd8969075e33b442f8a33199226344bb419b899a01840c1800f0f2e0c8c4f3895f1b0a0dec4ba8abb12ee2ecc69186df0335029e00780a701aa1d1c722855f00dd029e06a800f00de029c0c6c7910f260632053c00f00de05a403081bf0356136c06a837b089e251c4b88975014e14ec2e3896907362aec49b820b05ee0ffc430886310ca219c4638801102e22fc6c18591091e1a0435f8cb708320afa0d5c15500c105a6032897281f3217c430883b13e62e5c5ba40d58f2e019442a406d93e62d9a032c7b705ca1d2c007806d001e0dec17280870d261d2c2f2806107ce05544a380650b5e035471d818d07421cdc15e8a9280cb23fc4a3800f084a25e41bd806107ce24dc1d2806510be28cc0b489771d120ee407c4169884a2c0c15e8aa681f3219440b8863105a1b7c33d870b0e1e1ac436086430402) (ReplayFast.packedGroup 6 0x1fc3898719066a0cdc5ba8947044a035c4b8854b099a14ac29487a9145a1b0c22587850b16152200ec017003a3c7c01b401d875225a43b983a7003a25c43ae80e30a7600dc38b804117661b0c17d885f10ca1e144508817006501064868869176500de5d988610d8638fa019c5170b8217a4603401d8e9604242a5801d0b1600c65d9884910c100762a484cd0a0e00ac70e8b0b0895005e4b78001801e25ec0348000802700744a3400b82ee02240b940018f62004c61a80ad00c23bec009872906f6042449b80010062002c1ec81e91b26040c55e400b815a251c4b8874912ea018449b8f031df61cfc1bd800b0212259c071803311fe005c56580790f6625cc0df85971aee0374086805c802f1d8400b403392e2259c071875d0a6e130c005896d007a103c3418d5d015e02dc0ae88ff04cd00c60568061126e3c0c77d80130e521cbc1bd801d07b202b47818efb06f6004c397872900c224dc00e8acb00f2095400089710a6e1cfc00589670eba038c018844f0d321ecc4b981bf0b2e35dc06e85c9016e019441d88a10666028c0b587690fc500c6009800112e214dc261874912ea1cfc4b6840f0f6625cc0df85971489007603d8d9306e237041b98009052e0a6c244814b00d601dc18683cf092e126c47b81630089000600980010e9225d439f800b02121ecc4b9859711fe1aec02e886113e61dfa00bc7290e5e1d7c00e4001815a3c0c77d8061126e01ec00987290e5e0dec00083d9115207a45f68d931b820dcc00480170911000605680130e923c0c77d8061126e01ec394872f06f6136c00086990aaa00741ed8acb061a014c0188dbb088e094c142403180a60c34143401d80f6364c1b88dc106e6002414b829b0296122456980768003259c12a896d00023902009c979015a3bec3b980611e060dec00581090e8624dc03d801306460f6447d8acd115207a40208bed1b2637041b9806712e612240048597002e251c47f8c8f00ba25b443084b70846011c4f2801d005a00cc0558bd912e1004e005810912ce004c17f87b312e606fc2a08c8f00ba25b442f8863107622844f88801105a00c4053803712e2013666389768027259c3a1800b002625c429b80e30eba013422787b312e606fc2cb82e71aee03742e480b700ca20ec05d8333014621cc3f18231088501960df81090ffa217c091811b00b901363ae80e30a6e1d0c005810912da1ecc4b981bf0b2e0b8c1738d7701ba22dc46185c9016e20ec43480a301a20172009c0ad128e259c03089371df61dcc781837b02121ecc4b9800112da1554009830d060a01dc56585db02960dcc1b787af1b0e0a6c22386f28027155434c807b024a28ac02680130012040410c806b079e065416086a7153a1b52009c7731b260194009404d8aaa01ec10d80d909a617645368527088e020c035804d08da094c5384083955e22cc6e089ff01062b2a092c5550d3201ec3b98c4f023a03640098009043201ac026846d0501004e195801281b3086c06c411d89a6176429440018a82002c2cb81bf015a251c03089370e863c0c1528efb06f6042425682e3116e230c45c88bb107621a43eb89e5118e21fc02e82ed023a0ccc0918225005e04944ba86bb0001049634a8a78823b165c03d80d7024a002408e83ce824b27942cb8cfb024a02ac10d8b3912e904963b98d931596307408ec6b11ae900de17f822f0cf627bc21c8a0104d20c6c01b8dbe821b1724057810c82370bd450440658f5a1eac622401380f6053426a80650025043605b885f044e07fa022c045043200b206ec89717b102b600780ad12f5036e174897881ab1cb42948e110a5d034617a87e281172a140458284815b01a43d880ac81771d7404040ad92f21ecc00582f0814f038c5ba89d90666377c32f409795f21192043c3d9068d020e0298a7080fb003c4bd400b801e002c4bd40338aaa18c423b86f31d723c3200bc03302c6005a037c4b30bfd004e313873c8017002c006c7b112f1002e007897b0ef600343b98efb0ede1dc43d9800b065a1d0c4b98969091206fc2a0859707560eb42458a470f06240448689071216213443487d7113222fc62b85ff00d20ffc009808309862e342e187e70fc639b45bf8e87101a021a034c10900f9004e2a081bf001e0ffc04187e71b7a22c408f81230ba602dc6ab845b1a6a2822006c00d0a6e130c3d98743021225cc0df859700d20e041d583ad171a291c3c180af016e2434483890b0fae226445f84e90bfe123469a82e31a92251c50487cb0fc603ec091886f0f8a144c20d8615002501a63d98973001a14dc287800b074e04244b4832300d20dec1b98f35069101a62cb81bf00d2055447f8eb515b22182034c3230e86042407d834901ae3cd408d837302b60bec3618a4c806701a455f83cf092e23da006c10900fa1ecc4b985970a8206fc005832d0e8600341c083ab075a34d43c1890d120e242c43487d7113222fc75a892d18ae063c1718dbd0fba00cc59f400d8f6625c44b985970a8206fc005877b074e25a4191800d06f60e2c78188fb06e62fbc5668bfd126e05440a5814d091201dc004806f1d2a17fc17185c1094e25b43d78423008e18c4379406f871624dc4b483a706460dec1b9814b0ef63c0c566807700f205445f784890916019c0a68bfd001215040df832d001e230c45c88bd0fae)) (q (ReplayFast.packedGroup 6 0x14cc5c240958b2e1d0c3ab85c7098607dc0718d7711120f141e181bd1156228c3f1884513ca34ec05b809481231dd418440839b4a1e1a040cb6b0efd01fe18082f314b101d6361838d0f09019e2e3851a80cb1b6c183405f872e071c14b8e2080bb1a545f240538ab239ea023c54b1bed010628b851501ce3192019c9f1146617b45b28c67197e089421e83a70b82367a018c9f110761b7c33d822f140d008e2b18e6311a1008657a813a803b0774741802280371ebc3d985dc803306045dc400b8f62002a00bc32300f60e5c5f6802b0b6e1602005c00b128d004e1cb806b005a302414d82c08017005c00e810900161ecc731801b0c7611240d8802112d232044bc897112e625b40df84ad006600c400c893712ee167400988eb087e2d4435886bb117625d443f821b1e22190a019c3e7074e2f3c1fc830d10c2218c4f9887f16ce25d410d869505960a1c139897680631ecc4b98e6312da12b40df83e7006201041fc809d10c217244f98b6712ea0b2c019897705ea1b8433c86cc808300c472887b312e6398c4b684ad037e0eac1d680331e3e25d40af86bb0cfe0ae44858d65117e1b645a88e1f0b16166c2e08e6d0f5e1b6c3988c210ec600de3338976806739440ab8e6312da00041f3810904361a541658e7b03760d744bb8009022e19e421f8099064e024411f834900ee035c03c830d0fc60a1c3f7802f017a005404b40318f6625cc731896d095a06fc1f380311e3e25d40af86bb0cfe24344858d650fae22fc36c811f1c3e035c2e083490e6a1eba018ce511cc625b4084821b0d2a0b2c73d81bb06ba25dc0048117064e024411f834900ee035c186811f050e200c0178e68804306c4084877306460f6455e804112f225cc4b68f35126e24fc256891106e60e2c2ce856d05620ab40098b510d760a1c46189750fae085200dc74b1cc61ecc287854b099a2ddc73d8eb31b32290c2e087ad01fa11c44bc876712e60c5478f8975001212b435d8a230b1638ba005c017003a0084055800b12d2006c77d803280371d2c2a584cd1d6e14243d9858b12ce25e477d8973075206fc1fc886113e61e145b387830d6225d4389821b0d2a1094320811312da0c5439880ce801700840558017003a04244bc801b001624dc059838b12e2259c3d989730b3a00c407c86e4806325c43a5801d076200dc2af803112d900de1d983b10a760e2c0d980e30e960074009803112da00dc35d8975043635e201bc59d0f7e1e14259890d14123a92018c38b0026167429d81b311d62d4435886c10d761ad4461897510d2086c3208c2907fe24b430789770dfa1c0c73689b280271a6434a803680171dcc03d839700260f745658105061a019c00582c1043211e4004400b872e0a6c1b482770015006e4bc8109008e006a010c017003a25e40108031074e007408483db07ba259c03b8079008e25c472080e30eba06fc29d841f023e1ff43ff88031076228404089f3102e2dd44eb89d906661c6418d85c3059e1f2c60f88210efe08d42f4864d0ca61c22023c96707ba0e9c3a5854b099a1ecc3d689730a52035c080809f1d6e14242c5849903aa24dc1c586e510be218441d89f3172e068419b4021802e0074010803192d2368c01880338f6600ca022c59d16a100ce4b3897312e20ea418c81bf172900c66d187b3006624fc1f3896712e60e8c49b83a9063216745a4803110be218478f884d101e27cc10d835f02c21e14144805f17fd00ce266854b00663adc2c5896712e609dc1d481bf07f2218443389f31b1a2d9c3c2831512ea1ac41fa4033899a152c08480cb1c3a030c4b389731d6600241d481bf04260fe4430886310ce27cc40088bf16ce00cc4ba863312d9008600b801d0ee6259c00d8971002624dc0d9838b0f6625cc29d8a6f0b3a1ff43ff8801107622844f98863117627643c283ff0b22307a009c07b072e364c022802100260024153821900d611b40bb836d03260b0200dc7730e960f9c2a584cd00360dec1c58bfd126e0084015401b8e96152c3d98973099a1dcc00d8eb70a121264010893714ae16fc2ec8ead0b06366475980470e722abc57f8427006f25d401b896c808f1cf41bc8663052e1bca010c07b072e364c13b800905360864035836f058211b40a58c0080371d2c2a581090f6625cc26687731c3a3acc022893703c2011c0668a23003600a452b802100ea01c42ed83750f5e11fc379896d02f616f44754021819a00842668a2300a6040403b811d061a23dc24a85be808f1dcc0228937099a152c3a580070656027c05080470e7a04741b982b10536122421589750c4e1aec33284f311d625b2029c4cd0ee60c1414b8047019a040410c8a23004204742df849f0589011e1958128808b01ec1cb8d931c9d01063b9832307b22af41cb8bb480630ea468989f50dc9007600e87b30f6224dc4ad8973006225e201bc6bb11d500c61c3859d006100ce2a28a48803b1ec44ad8947003a005c0198e631c823c0c4b689751766348c45240338e960f9c084869506ba2ddc31d8e51001200dc268832701221dcc3b8876f0ed601dc15184890b6e00ca01bce5100121344193809113aa1dac03b82a104ee00ce268850b1602053c48883a1001500763d8896712b639047818979037e00741fc886113e6005c0198f1f153225d2019c1bf07f221844f9885f1076) (ReplayFast.packedGroup 6 0x337c55841198ce618443a086bb028e18ba059c0b312da0464091805502361a6473182810ad605446dd40b3816603dc54581b71d0604c2059c14b01de0464638814b0166048c3da81ff0512158c29880d7023208044b881fb02de10fc5e38a1f0c2219d458640b38296113c08c8201024607cc05981df0386076c09383d31cf62f5c39784510f6a1ee410289ab137202044de420583f62eb40b741fb960a272a0f9c119009e09ec1e980d38eca1cbc5eb40b3850a046409f8027029603cc54080ef0402048c73d87b501a609c432b89690166031c3dc8cdf04262f240f989bf053a26d20f9c1f312e902ce3da89691cf6046410081230f7202cc4ba81f30f1227420f9cb050f1226f2069cab51cfa337c069414b95163a0c0db813d0a6206dc2b1814b051106de08c826f009e0f4c1a6414b95163a0c09a87b50246052c4d5816f960a26d20a5ca9112f6048c2278cdf029616640ff80ab07ce25c421f85c71b961d0c535414b83f62512098c559027904b602a828b027904663da897b050a04c40b78225047608fc0db812d1d0604640f985c702462c1465f89171cf6204c0a580551e023b2454041f38246337c3da87b9050a39ec49e89bf137a26e42ce8d1a823303dc1358118836f3a0c0db8afd027105be766827d009e0f4c0968bd6826304c41e98403009e07ca098c16f01e604c454081f38ec60a1a0b7c12d0691052e4d185ed135104b60b7814b04fa0a1c09683410ec604f20c0c0291afd052e54081cb02de03cc09a80ab1d923b3413a872f0e7235fc06480c50052191455685311d9a08941858323024625a44ba895b12de24dc339814b14d105be193832518b9048e10c82430432048c027827b040a064a091c16503e502fe3b98397017e364c56583db07ba073c15440ed82de060453b40e58996039428b403f807e09a205ec2f51ab5026e261843f05a500661ab8545007a0bfc256867f11e223a447788690fae20cc43f88bf14620ffc77e812319fa30ec2fe801906620564288809b01da1fd43f780bc82c70c2c34a821b058609fc0b1818e856305a434b411987a62f4c08c427381021aec1448272854710fc4808907114221fc44c8bc71c6a0a8c06b8eaa855f1d046c7423588fa124c23d41ef83de03bc11a42ad837e19ec1178351074e2b2c4f78a3100f21c8c18d885f10c620ec4f8882d066633746df42ab87020c641d4835116c62372153c773115103ae73080eb18950a962c382948547130c29a84ec848f091c4e68b4b08910a3669e87648223133414640418eba010204ac111012909363da824c830b1d5c0c2410186ae0402053c67b014d019e3aa8066814315140504085871202120a6c1970299002e084800a8543169c6f5401d80e6007214dc5e50f790a662f284be852b17942ef42918bca17820eec1dd12e5077e0ef8972851f154c4b9428b8ace25ca144c56912e50a163dd8972850700dc0d586a503e9023e03d808e80230ef4008418d921a241c41988c90319081e1158e55034104b6741823f025a2a2a0cac6950ac62a820a6c195182103f60a680fc83e30c9c27c414b8c221b141c185a1050623046ed8b810f0e052c4698417121a340c145820703e10a0e4f9838d0b421e1a0dbc1db036d0a063a4856b14e508462ac821104b1021e191808684e7075448187a684db0d4446e422187160882005c255001509ae027813c83871cec74181db07a22f5a00bc059002d01365198555133634f40e1872b0099099e5438db11875099621f8759178e287c3d342638e922dc2130c4cd0e7909662ac8e3084a71d240aa81690c8909363b181aa82971c945c040818b2e1d0c33f840f0d76052c39080808497192c64a40d58c960352008c01112ed09265db897682fb05f44bb4247850625da121c8db12ed08f621a897683f7192c0fd41e78c96079a11bc64b180508d651b8976846709344bb422d9c2625da115c22b12ed088e59a897684333afc4bb4215846e25da104cd2912ed0816660897683ff192c49941f99d8225da0facaa712ed05ee0bd897683e73af44bb41ef852a25da0f4c20912ed07660ec8976826f04dc4bb41e18c961fe20ebcb0b12ed07564828976839b27b44bb41c98c9636120e1ca2712ed06ee578897683672d344bb41b1981625da0d5cb2f12ed068673889768337358c4bb41939b0225da0c7cc2912ed06366578976831731b44bb4189953625da0c1c24b12ed060611e897682ef09244bb41758dde25da0b9c6eb12ed05be311897682d7192c34d41698d0e25da0b2c68f12ed058e32589fe82c319bc4bb415f8cda25da0aec66b12ed055630d897682a3192c226414f8c96112a0a5c53f0b2e1bb20a3c8cb16cd04a60ba8468824b0e4c203411b80aa03dc0818a8b1d05045e10f8646822706f472f410d8be617d4526404583720112082c21b1c4d040e2ab8bcc82030bfc75a40fd844605ca07dc0491c31017e0e3805f052e059416340f9899a153428340eb8b1e1dfa073c6c3186103762cc8b68801703ec00540d98ad6015476340d193e62c5a067c7410d7619fc31740cd85e60c043f340cb89aa03c429540758b3a01d2061cef11de902ee19c8335031603aa04fc127013e362a059c979070a24da056cd2d0671006e36c8c050b0e006a053c6e1045a196a051c0f71579028601c81bd0245027605b8c328133)))) (q (q (q (ReplayFast.packedGroup 6 0x9b2026c2790481011e6aa8ce6806700cc4b383e712da1ed4535828512f61d5c0238d3f01060684146817f12de25d4395872d0b2e1aec3bf8901009a013c4b840478f6a25ec1f38a6b050a1b7c023873f0e5a1d2478289750b2e1aec3bf89011466266c6b38970808f1ed44bd86df07ce29ac142803312ce25b4086896d12e21d9c6618947039225d478f822f0c221aec0f68d1b11a6162c2cb88c712de18bc2048046821b359c48b88130eca1a64349894703da25d2019c96d0f7225e40868d3f0d321a4c4a38f1f12ea1ee44bc86bb0ce21ed4142875f12f61b7c01989711b6a359c4898917118e204c78b82570bd900ce30886bb00662314480862f0efe10242c585971bee25ba086c7b912f21d94550873f0e561cbc3968f050f6a0a144ba897b0b2e1aec3bf8901021a013c4b880570312149c0d580ff090e0a52086c877133625c2082cc351e0a1d24074c08112e9004608a801081b72f8420e405b8272016c09d40c9835a0f1406440d987620b52069c9f11076276c11883b1140101be0e0806e8193037c0c285cb032103060b987ae817b067c15240b98c3e0ca439e40b38e5e369a058c31d053d026e2ab882e81170c94620408982aa00dc0d582330d4a063a041c74b0abe0a3200cc019178501e641d89e513e622fc19e8b850f0605641c74077821a2de2031c78516f2240418189f105ea019452c404f898614cc2e3819a8093143c5828214805300a41b085750af2020a014c851109a1c9c48085730f0d009e5118c270a0d00762618409005218bc09a88c5119a232406b88a1113a23a428b84e90bd21c4200ac015001e390a00ac00509b6009c09b8f050ac6065473e8e63001e1d644ba867112da25ec3088539087e12b43d880bd12f23c7c35d8e6f0ada212c204840d126e1b6c06385050a12162c39d84c11c5a374c03c8e6c800b001406b896f001e25ec027804900ee25d400a8343179e01e4031896d0ad61a6472c808b027d005603b804f0092003c4bd801d139a0adc0b28e59002900764ba802712de143c0a8801d0ad61a64069847d1b76379203bc04f009225bc007897b004e14cc0028b091cf60a040f783430f6204bc095896d0eb225e400a84ad0e86165c49b82a302d9013e007897b000a03bc00483251ba6013c03b8695155101de00280ef001225bc007897b064a374c0278079004e035c238850f12ea018c4b6856b0d3229ec3d581510491018e25680270a66130c2078081186a05f41328611174e1acc35e80bd1cd90056002896f01de11c40048049002a04bc0e781c517ae08fc397800f16123914031897a802b25bc024813f002a01240598b090ad60b6c031c975003b25b4040800c802b012409f896f000a03cc06b8225047e273403b80270eb214cc2b5896d087e2f1c45387ed1026078c4ba8f1100c500160028a89069a08fc00a8937038a337c05c4015804e00140fc87590a1e054454480b112de130c29985990182013c06480b9003a00540448349064e0024093813312da00b4256821d0135030606080c9815602c40ab8027000a07e42878151069a089454483490e720c9c0c0800917a20124093896f12da098c0b389748183001437380b112de16640138533098607e41a6823f151202e400a819900fa374c39c872f0e6a0c9c3d78009009204ec06c807d12de25b43d88763026625e412582730c7e25d205cca89026a012405c40b1800a2a2405880b980120c9c1a4401d809e007409a40b18092032200ac02703f21d647908abd029a00743734005802a001411d823f016602c449b811b038a337c5e782db027102c60ab8122802b00144e6823b074e009c03e8abd179e25a403c811b037203044b784c30a66166407487150e46185c00a84e9112a227c44c884d10d222ec096835f07f616442ff8143059a312a00ac7150c32185c00a89790c2225d430780db081204144ad850f02a202c42058b8912d902c630b81b90162219c42983fb025a0bbc0a2814314b102c638a85990a66130c44e88bf09da164405c80b1170d00562cc8533098606e47538131171a2bdc48580150162170c45f8b1f13c503a6002823b00fa2f3c08d80c112de166401385330986013c55e8969139a1d64287815102120cb4093896d087e1ec44bc87431d4e04c44798b8d15ee240400a831f11422f1c19085c901d1026e04d8974826725bc204800d02631d0c5018ea6824f15ac5c482810d3224a409d40c1800a08ec03e8bcf009e030400480c98192049a096c72306c1030603e8bcf009e0304093c563027500160028a9103e20022091ce73024625a2002cd95000a0e9c0938abd179e25a42c4811b12b6158c2b5896f12da0bec14941279b2a02cc16d402792e215644b8802701ee2a440048bdb0262049c00787ad12f5009e4b88147027a3c6c0998131150a009c143812d1d662fc2096c131027a25c40cb812d02962d0c26982590529052e098813d150a25c40a38f1b0266009c7598286828f04c44b880f7067e36546bf413d826225c407b813d1de201540278d7f164208fc4e6816f00ed04b6098897101ee0a3c0a38d7f164208fc4e6814b150601dc096816f834a053c5f8414b809e077409e414792e20a3c09880f71de236540ee833f150504c64b88b370e5e156472380f7166e07e439d814f1685049e059896a82472af403e411b926e) (ReplayFast.packedGroup 6 0xa14720803e800f25d4002802d0d7619fc78f877b000e259c256801d0f6a25ac01985c10f4a003412a81d50c221d6c00989691df6046418c83a91aca35c43c087890826103401486db05f62404447884d103a0d7c0f5820e802725d40ea8611000a02044b784ad0d7619fc3bd844f002e22e44738bc3114a0bb44ad801f126e031c02c802303fa1144009401f8b3a377200bc08112de1aec46389f3019e102400b87850b1616740108504802f1dec1bd838b1e062ff449b805919be1422006c96b010225bc25686bb0cfe1dec47f8239002e1c44006837b1b463c0c477893717fa02fc0478059117e031c004858b0bf6142400f811a806700743da896b000a25d4016808112de12b435d867f1e3e001c4b387650066075475986110eb636644b8843f0a72212c2b68e6f0db224dc20487af018e235a019c96b095a25d435d867f1e3e1dec227816b11fe08e400b8da30ee60304019401d800a25d4016808112de12b435d8f1f0ef6001c227897b0536006c0ea8947009600744b885390b8e38bc2c5859d126e074473c80c7184a05c4282401d92ce1d5c002808112de12b435d867f003a133429483bd01ea25a4026858b0efe24244858817117e1c245e180e70f360bb44ad85fb072639d2026c4cd0a0e37dc04f840914fe256c5b68124809701041488295090615f4088404180e2072c0d180c2807f01f44b5403392f21aec33f8081095a00344b78017126e3c0c13b808e800f001c016c9790f6201f45354007874e259c4ba80051e3e001c4b587b5050a25ec3ab867f0d760204256896f003607544a3801d12e22b0429c85c7122624647178d73118e220c2cd858f0dba33940728b2b13c6083415f401d810225bc35d801d122627cc3bf858b0b3a03e4010c0c7126d007625686bb0cfe1e7c3d086e30b8217142e58d99087a007438887cf081a166c3bf890710fe2324231825f057d00763d085cb0b8a239c47489f310fe1dfc2cd85e71722054a00dc005089e394c3c588e5099a266a003cf1f12ea001c007897b12ce001433f86bb0eca39043d68081095a25bc00b81d51d6618443ad8d9912e214e421f856d05b239bc49b8409081a031c28485050982162c71685c900c5005e47f8b7a800f003c4bd877b1b460e2c78183db159624dc03d80bf038a337c0048043027d00164b68005000e0a32006c0610041001e4b68005005a00cc4b5800f12f61ec44bc8e41000e25b40028e45128e00741ec800d124200044b78221126e005c4ad8f0304a20212006c03312d6003c4bd8007003a0f643b983230c221ec44bc8e4112da001472289470cf623fc0518087157a08dc0f080f3122200fc253800d0812006c157403f86f61aec3a0871116f2239c2ce80d102b50076019896b001e25ec3d8897912da001435d87411c82001c72289470cf623fc4b4898f1a6604646b78b670f122dec070892108121b84486820d094e12ac25988691022007400683a707be0f841fd8db3034e040c4bf401d800e00cc4b5800f12f61ec44bc8e4112da001472288ff0e760c9c19280090096079408d897f12de0fec04d8597015603140c38936801b25b459b8347069225fc07780f300960072003c03312d6003c4bd800d12da00cc4b580051c8a23fc4b68005000e00b6539897480431674041400792ce25b40028e45128e1aec339804d000a1d9437086730d7618443a0803312d6259c3ad8005001e25ec4b68699128e08e411782ab011a2c544b4895b040208343b98e41004200b40038b7b076603ac259890d0f9620cc3ee8b0f007d00b64ad874106f60e2c5fe89371b260024035804112de00042cb892119be012c09f813b005a071406b8409021a18bc18b80ac8083016472e4021874e2b2c156800712420e2c49b81a91b5500163af8004800f09b40368860800b00cc4b58f0500022484397800f12f625b40038967000a01440258bcf068e0d2407780f3003b00241228db2800b00cc4b5800f12f63904782896d000224840038967004225c429984c30e9225d43a58005128e1a0447f8c350d76165c397873f003a082403980410f0a2de448384a71132202c23f4041986a00cc4b580771b45007629986110eb2054423e823514f611ec14c809300390086396872f037603dc59b87ad01a9001e61a874912ea00cc4b5800f12f61aec7828e410b2e0004490872d0e561cfc4b6832d0082251c02a80a90f0a013c483890b113222fc003811b004225c402b8e6503b10086261853309d217fc2048106800f015400380ed004225c405584c30131046e0d381b9027e337c49b40a9986a1d1c394872f006625ac007897b06f6368c7818077052e0f6c1b8404f8ce6184402a86bb0f0a241c4648f170c5e0804204828717560bb42538b7880830cb461a874912ea00cc4b5800f12f61aec7828e410b2e0004394872f0e561cfc5fb868105fe2c6c4b4811b00ee1e140278b79008224341d883b3096608bc41980a90f9501de019896b1e0a00044908c350e8e003c4bd896d1e060e2c49b81c5017e01ec66f8009009604fa020c2ff0d021aec2cb896d0f0a01dc0278b79149a2404483890907620ecc25985f11142232440b87cb0676339438587c50db2131c0d8804112e1046e17f86810d760f6c086820b1af60e240ba818d0f0904364ad829706e20dec0ad808383722932027c78513ea)) (q (ReplayFast.packedGroup 6 0x25d2005c7b11c8200044908029089e1ed44b5800b0a6214fc29c800712de25c473d8211099a251c47f89670472221c342801502aa00844b48efb075209b44318865105a205c5d18bc30db21ac41588ce1031d0086266877303ae2dcc1304015800224840058531000e00a42278e410a7225c410889671cf6251c29f896f0f6225e43da896b029e0aac6cc89690f4a008a005c7b512d60004490800b12de158c00380151cf600cc4b8802f11fe0082017c015006625c43ac8001124200a421f800b12de158c0038e7b0cf2390425687b112f2113c2c5859d028224dc06385050a0e1024260845f10f6228428c80d700b500863ac8001124200a421f896f0ac6001c73d89470cf218a472084ad0f6225e401087ed1026205c4a58e3500ca2f0c01a86c1005e036c2648e2c80670004490800b12de158c0038e7b128e00a42278015029e1ec44bc87b512d63b2c6cc89670f4a0aac0118968805f00044908563000e39ec4a38029089e053c72087b512d6170401f81d2804300044908563000e39ec4a38029089e053c33c8e41095a1ec44bc87b512d6242445e80450bee2d4449b85c1034e36644b8843f007e000449080c70ac6001c0148e41095a1ec44bc87b512d6122c3608bc30f0a23a41bd8f031df621fc07e82a108be122431e84090c3a36b4476401580022484005896f0ac60684003400b800224840148e41095a1ec44bc844f0f6a25ac04087430b2e25d4010801512b63c0c17d86c316f21e1434286791212251c40b80530e1a112436c800a80431ec44bc8e4100022484014808112ea165c256844f0f6a25ac3cb87250e3a130c26384c512e2084402989670472251c47f86850066008440b8ba317861ad4360888f10d61fec45788e10ba617dc45b883b01b202ec11786e88043165c3a18909117a333c3bf85f70d6a3ac200ac7b112f239040008921005202044ba844f0f6a25ac3cb802f081200544b885590422014c4b38239128e23fc010816904a607d410b821f0c7a0024078811c804312b4019868512e2104420584090b2e113c490814f0eb60aac11780cb12d2008422a8269105220ac418883b01a6279445f8b85008a01bc05887f10f9500863ad844f029e1a144b8808112ea165c25680210ade18f401d80450bee24dc2e0807b0a4e002439b8116807708bc3ad88b7118627c44198659049e183c100864680670ecc0d783fd14962972010c685095a00845d18d0f0db6223c4358a59088222bc01d85d3029100560008921005200bc20584090f6225e4720808112ea165c3a184ad0f6a25ac28780330cf210fc3ac8e2d0b92170c01f8947002a1a5410d805d03ce1914358861f0ada018c0048937017e368a01fc5c30b921d6421f8679095a00845d18d0f0db639b42578db11721008633c88e511d227c443f8065004100ce3d889791c8200044908029010225d42cb874309b612b422787b512d605a40bd822d04a607d44a388ff056a1ac415e868516f223ec77d402f8f6225e47208001124200a404089750b2e1d0c26d84ad089e13a444d87ed102e00bc4a380530d2a086c4b884491296002c0c781b30db21ac407d82ed0e1900be72087b512d6000449080290f6225e42cb874309d2226445d8b51035e01bc44d88170fda22540408975095a1a145d18d2f08be1b6401a843d0016343c3278651087e1f8c4b88259141635544b3402992da15ac00240238196133444380b90011008643580a717221f8a000c7b50001007e25686bb06f623ac6a780e701a2239a00dc22f0eb620ec4f88a19140e18645c140178fa2387a005c15502d200da000c96b0016251c000896f0042157c4b6803d0d0a298400d844912e223fc03487630f62005c4bc8975003e055401b815d0db208945d48ba2804325ac0008f0500321ec47208979034206fc00285450016251c01e844f11fe00044b78069029e007c4b88d991486170406b8e9d1c3d007e0df84ad0a8a00f4342843f1c6a0524133888510fe17242e1886911d2296c3be81008037152c2ac896f0002248200cc00d12ea001401686bb0cfe001c490808112de005c4b587b512f6006c12e859b0b1e00844b38757014a162c08a8005095a00f400c801f022635ca010c00512ea00b40038921002e25ac3da897b0d7602044b7801b04ba163c2ce89370b36162c08a84ad0cfe07544a3803d0032007c0d681bd04b6396c60d8639099a3adc6fb83a7005606040bb8346803f00f42a284ad1c3e230c45d87d710fe04a476b40198b1600142a285c10b8e25c42f584cd1b3214a46fb843d01ae102404b4017805a020435d867f0ef60f9c0df829b0016251c47f8018800f25d4002844f000e005c3b2802d0ce23c7c35d800d010212b44b7801f0f6a25ac00a894702d623fc0f48bc312e223bc29c88bf0ada24dc06380210b82008c2048a7f18c6256c017813f1ae2073c1538da28047235c282858b04ee2de406083d91b45008625685f70bfa162c0d38505027e102446c401f800a00b4006808112de12b435d877b0eca19c4227897b0536006c0f489710892306c29c85c71c5e35cc2c5859d0db2284449b81d1018e2adc059813f02c2064c02181770011005e4ba8005186a3c14009897b0102003c142896a800f25d40028007002e00764b581050509005e002800f12f6004e7828c3501023902003c007001b) (ReplayFast.packedGroup 5 0x256c55981628007000c00c8966800700544b8800112f604540718a21000625a200cc00112f6003c535801512e2171c002844f0f16306c2248109095a25ac02480170ec600cc28084ff003225d4012867f04ba1aec2ce8d73126e1b640af89cd0306251c0e3801f02f1006627b876302aa10c412680371afe1aa44ea4015800a1514084800112f612b4227800b0a961334017801512d2006401889670342053c3a986df1b32290c2e081a314ca0a542c58585004e022c0154031800225ec08a8adb077a20fc48a8c67034100be2a58005089e035c521814f002f002c0d08018802b152c000897b022a0014227800b001e25ac001801912ce0f24559865706462ddc0d08e7b01fe3bbc0f08d99017a2a5c14a4003800225ec002800f14d6000c43d888510fe28cc06487d71176028400a897103ee359c0ce83c30dba166c4d34015800225ec0078a6b000621ec005854b0032068473d8031128d000e000897b000a15140848757065a002c0018c3b128e00540ea854b12e207dc2e38067078a005c4508a1b037a22dc48a819d1ace166c2c78e5a802b0014227800b000225ec3c5814f14521024017400382120cb4002844f000225ec21e8015128e00d43c5854b1cf6000a01ac00112f610f43ab80050016075411e81650a9625c40fb85c7078a00ec01984f7006a25d40aa8aff01222abc39e4035895a151433f825d08d200e412d4033800a002c000803512ea19fc019403b887a001400580010812114c0198975006b05541414033800225ec00284ad00161aec12e8d730b16167436c8937006e39441974015800225ec00284ad0a8a04243ab832d089e002c12a803d0d0a11a4204802f12e21e2c0fb85c7002a0f144ba86bb04ba0d4c12d402f8a961334656401582d20222006c969065a0014227800112f6003c4b584db0a8600345358081095a25d400e8937072a008c4a380150ffa200c01887ed187a088a011c4ad0e86165c2a184db0eae0cb422780210efe38bc480890d120e242448585cb0b8a28cc3eb887f1132205c45f80a11ca62a1c11581a7087a008c014c40b1cb61e7c596870c8047150c5c78dec80431ac4361816312b500760da80b501ba35b408f4015807a150c3ab80a10242343405b80af044e0ccc0238338802700044bd800f012a29aa002c96d002625d434980050abe25bc2aa897109863bb4000897b0b8e00a449085310016003c5358c7d0b2e1d0c44c8a1b1aa213a408586b1081222dc0fa8a33197d004e000897b001e29ac002896d0aaa25c42af896f0052248477680011e25002e00587610009002e000897b001e0072000c001124200a400587490026))) (q (q (ReplayFast.packedGroup 4 0x17142e5874313ca27cc62b877f0d6a01fc4f18229003900663a1859710f621f443f8a3313e622ec1df8ccf0efe352475740138e86165c2a28c3b04ce21f443f81ad13e622ec4748ccf0efe3b3c35a82df0b8a01fc6eb400d800225ec0078a6b12d2000c4b7800112f6045400f8967000a00644a386850a8a12b40058597010225d4009801d045e05a40c58841117a226c0068d49013a30da009c00312de1d0c2cb8969000225ec08a801f12ce004c0028019128e1a1400a8545001e0be418082f30042003406f80cd0f96215c43a838f0f062404483887f113230ec04e84450dbe006a010c7430b2e20f442189f3117e333c3bf8eaf1d9d007e00c8947000225ec007896b002a24dc1ca800312de045400283c90cae19241128a6b010225d400e82ed05f2101c4ad863d00bd00763a185970d0a00f42a28269105620c441689f3117e23a4667877f05be375a00cc00112f6003c4b58015126e0e545358965000a000c4b7808112ea1d0c2cb800112f6003c4b581150a8a12b4227896700421d5c011877f1c5e037c48089071212242c2e28a3310fe205c45f8e531a92297411581a7021e10f40148460802b000c4b7800112f604540028545095a003c4b585990a1a037453a801d128e22e44ba80d713e629ac6a38d751a5601d44b486b106f6) (ReplayFast.packedGroup 3 0x1304117881b0d861b0435a8e23111e375c42c88e511ce01e4477400d805a00040018921000a113c00b856312de081c0744003800225ec0078a6b0026251c000897b002a24dc001896f02120014227800f12d6165c3a1808112ea00643bf89f3000625bc3a18597000225ec006800f12d600142278109002a24dc0098947010225d400c877f12021a5400588e71ca605540088967048e27340e640198d621b0c187895a802700044bd800d000625bc08a80050a8a12b4227803d0d0a00b42cb808112ea004c21e822b0ea61b7c532801908d2102c208801b1172239c6a48e531a1e3aba00dc597095a15143a986df14ca)) (q (ReplayFast.packedGroup 2 0x39ec0018921000225ec002844f001a1e2c2ac8007029e032c007896b0016251c008896f1b3213347658a430b820104443896701ae32fc14a8009045e246c2c288450172080a008c003124200044bd8005089e00343c585590dbe1d4c0a7802d095a003c29f85970e8629942e085c517e214b4293896701ae) (ReplayFast.packedGroup 0 0x897b001e25ac1428005089e00044bd8003124200343c58559000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1568646 : (runProg 6 (evenMask 217) (s1568646,get4 s1568646 0) p1568646).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2611 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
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
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h60 h61 h64 h90 h92 h120 h123 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3903 u26 26) u90 90)
  have u67 := (R (R Z3904 u26 26) u90 90)
  have u33 := (R (R Z4020 u26 26) u90 90)
  have u97 := (R (R Z4021 u26 26) u90 90)
  have u39 := (R (R Z4023 u26 26) u90 90)
  have u103 := (R (R Z4024 u26 26) u90 90)
  have u56 := (R (R (R Z4030 u26 26) u90 90) u120 120)
  have u124 := (R (R (R Z4031 u26 26) u60 60) u90 90)
  have good : Claims4 f s1568646 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3434,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z864,(R u128 Z1636 128),(R u128 Z2464 128)⟩,⟨⟨(R u7 Z343 7),Z3656,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1019,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u56 Z2660 56)⟩,⟨⟨(R Z540 u67 67),Z3873,(R Z540 u67 67),(R Z540 u67 67)⟩,(R u56 Z1201 56),Z2158,(R u56 Z2869 56)⟩,⟨⟨(R u7 Z713 7),Z4038,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1504,(R u101 Z2310 101),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3501,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z911 u90 90),Z1750,(R u121 Z2525 121)⟩,⟨⟨(R u65 Z418 65),Z3716,(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1072 u69 69),(R u101 Z1940 101),(R u37 Z2712 37)⟩,⟨⟨Z570,(R (R Z3942 u26 26) u90 90),Z570,Z570⟩,(R u57 Z1254 57),Z2201,(R u57 Z2926 57)⟩,⟨⟨(R u71 Z748 71),Z4107,(R u71 Z748 71),(R u71 Z748 71)⟩,(R Z1548 u90 90),Z2348,(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3577,(R Z164 u3 3),(R Z164 u3 3)⟩,Z950,(R (R (R Z1787 u3 3) u33 33) u39 39),Z2589⟩,⟨⟨Z470,Z3763,Z470,Z470⟩,Z1123,Z2064,(R u56 Z2767 56)⟩,⟨⟨Z599,Z3974,Z599,Z599⟩,Z1381,Z2236,(R u57 Z2951 57)⟩,⟨⟨Z778,Z4147,Z778,Z778⟩,Z1569,Z2382,Z3319⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3615,(R Z270 u5 5),(R Z270 u5 5)⟩,Z984,Z1840,Z2630⟩,⟨⟨Z500,Z3820,Z500,Z500⟩,(R u71 Z1169 71),Z2128,(R u56 Z2813 56)⟩,⟨⟨Z678,Z4010,Z678,Z678⟩,(R Z1470 u61 61),Z2264,(R u128 (R u124 Z3090 124) 128)⟩,⟨Z807,Z1598,(R Z2433 u103 103),Z3382⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3443,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z876,Z1712,(R u128 Z2475 128)⟩,⟨⟨(R u71 Z362 71),Z3663,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1023,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2676⟩,⟨⟨Z546,Z3877,Z546,Z546⟩,Z1213,Z2167,(R (R u56 Z2880 56) u64 64)⟩,⟨⟨(R u7 Z720 7),Z4044,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1515,Z2325,(R Z3184 u64 64)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3508,(R u65 Z70 65),(R u65 Z70 65)⟩,Z921,Z1754,Z2541⟩,⟨⟨Z436,Z3722,Z436,Z436⟩,Z1098,(R u56 Z2023 56),(R u101 Z2740 101)⟩,⟨⟨Z574,Z3952,Z574,Z574⟩,(R u121 Z1279 121),(R Z2219 u123 123),(R u121 Z2931 121)⟩,⟨⟨Z761,Z4113,Z761,Z761⟩,Z1554,Z2365,(R u128 Z3245 128)⟩⟩,⟨⟨⟨Z181,Z3583,Z181,Z181⟩,Z958,(R (R (R Z1813 u67 67) u97 97) u103 103),Z2593⟩,⟨⟨Z481,Z3778,Z481,Z481⟩,Z1127,(R u57 Z2076 57),Z2786⟩,⟨⟨Z626,Z3982,Z626,Z626⟩,(R (R Z1390 u92 92) u123 123),Z2251,(R u124 (R u121 Z2974 121) 124)⟩,⟨⟨Z788,Z4156,Z788,Z788⟩,Z1580,Z2389,Z3324⟩⟩,⟨⟨⟨Z289,Z3619,Z289,Z289⟩,Z995,Z1844,(R Z2642 u123 123)⟩,⟨⟨(R Z514 u3 3),Z3828,(R Z514 u3 3),(R Z514 u3 3)⟩,(R u71 Z1175 71),Z2138,(R Z2832 u39 39)⟩,⟨⟨Z684,(R (R Z4018 u26 26) u90 90),Z684,Z684⟩,Z1487,(R u124 Z2268 124),(R u121 Z3136 121)⟩,⟨(R u1 Z814 1),Z1607,Z2437,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3458,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z890 u26 26),Z1727,(R u57 Z2490 57)⟩,⟨⟨(R u71 Z368 71),Z3689,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1044 u5 5),(R u37 Z1912 37),Z2683⟩,⟨⟨Z552,Z3881,Z552,Z552⟩,Z1225,Z2188,(R (R u56 Z2885 56) u64 64)⟩,⟨⟨Z728,Z4067,Z728,Z728⟩,(R Z1525 u26 26),Z2333,(R u128 Z3199 128)⟩⟩,⟨⟨⟨Z155,Z3514,Z155,Z155⟩,Z935,Z1758,Z2563⟩,⟨⟨Z447,Z3754,Z447,Z447⟩,Z1107,(R u56 Z2030 56),Z2753⟩,⟨⟨Z581,Z3958,Z581,Z581⟩,Z1358,Z2223,(R u121 Z2939 121)⟩,⟨⟨Z769,Z4135,Z769,Z769⟩,Z1558,Z2370,(R u128 (R u124 Z3291 124) 128)⟩⟩,⟨⟨⟨Z185,Z3593,Z185,Z185⟩,(R Z968 u67 67),Z1819,Z2611⟩,⟨⟨(R Z490 u90 90),Z3784,(R Z490 u90 90),(R Z490 u90 90)⟩,(R u7 Z1137 7),(R u121 Z2100 121),Z2798⟩,⟨⟨Z635,Z3992,Z635,Z635⟩,Z1399,(R u124 Z2255 124),(R u121 Z2980 121)⟩,⟨⟨Z796,Z4167,Z796,Z796⟩,Z1584,(R Z2404 u39 39),Z3333⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3641,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1000,Z1853,Z2647⟩,⟨⟨Z523,Z3832,Z523,Z523⟩,Z1187,Z2142,(R (R Z2853 u103 103) u120 120)⟩,⟨⟨Z700,(R (R Z4026 u26 26) u90 90),Z700,Z700⟩,Z1495,(R u37 Z2278 37),(R u121 Z3143 121)⟩,⟨Z833,Z1617,Z2444,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3491,(R u65 Z62 65),(R u65 Z62 65)⟩,Z902,(R Z1734 u33 33),(R u57 Z2503 57)⟩,⟨⟨Z387,Z3710,Z387,Z387⟩,Z1054,(R u101 Z1936 101),(R u124 Z2693 124)⟩,⟨⟨Z563,Z3885,Z563,Z563⟩,(R u57 Z1248 57),Z2194,(R u57 Z2918 57)⟩,⟨⟨(R u71 Z740 71),Z4073,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1535,Z2342,Z3229⟩⟩,⟨⟨⟨Z159,Z3534,Z159,Z159⟩,Z944,(R Z1762 u97 97),Z2570⟩,⟨⟨Z458,Z3759,Z458,Z458⟩,Z1113,Z2052,Z2760⟩,⟨⟨(R Z595 u92 92),Z3968,(R Z595 u92 92),(R Z595 u92 92)⟩,Z1365,Z2228,(R u121 Z2943 121)⟩,⟨⟨Z774,Z4141,Z774,Z774⟩,Z1563,Z2374,(R u128 (R u124 Z3303 124) 128)⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3604,(R Z189 u67 67),(R Z189 u67 67)⟩,Z972,Z1829,Z2618⟩,⟨⟨Z494,Z3791,Z494,Z494⟩,(R u71 Z1161 71),(R Z2112 u97 97),Z2806⟩,⟨⟨Z664,Z3998,Z664,Z664⟩,(R (R Z1416 u26 26) u60 60),(R u124 Z2259 124),(R u57 Z3013 57)⟩,⟨Z800,Z1592,Z2420,Z3341⟩⟩,⟨⟨⟨Z334,Z3651,Z334,Z334⟩,Z1008,Z1867,(R u56 Z2653 56)⟩,⟨⟨Z531,Z3854,Z531,Z531⟩,(R u56 Z1195 56),Z2147,(R u56 Z2860 56)⟩,⟨⟨Z704,(R (R Z4032 u26 26) u90 90),Z704,Z704⟩,Z1499,(R u37 Z2294 37),Z3155⟩,⟨(R u65 Z849 65),(R Z1629 u64 64),(R Z2458 u64 64),Z3427⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3436,(R u65 Z21 65),(R u65 Z21 65)⟩,Z865,(R u128 Z1641 128),(R u128 Z2469 128)⟩,⟨⟨(R u7 Z344 7),Z3658,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1020 u92 92),(R u101 Z1891 101),Z2663⟩,⟨⟨(R Z541 u67 67),Z3874,(R Z541 u67 67),(R Z541 u67 67)⟩,(R u56 Z1202 56),Z2164,(R u56 Z2872 56)⟩,⟨⟨(R u7 Z714 7),Z4041,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1509,(R u101 Z2311 101),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3503,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z915 u90 90),Z1751,(R u121 Z2529 121)⟩,⟨⟨(R u65 Z424 65),Z3718,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1073 u69 69),(R u101 Z1941 101),(R Z2722 u61 61)⟩,⟨⟨Z571,Z3943,Z571,Z571⟩,(R u121 Z1274 121),Z2205,(R u57 Z2927 57)⟩,⟨⟨(R u71 Z749 71),Z4108,(R u71 Z749 71),(R u71 Z749 71)⟩,(R Z1549 u90 90),Z2359,(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨⟨Z178,Z3578,Z178,Z178⟩,Z952,(R (R (R Z1788 u3 3) u33 33) u39 39),Z2590⟩,⟨⟨Z473,Z3764,Z473,Z473⟩,Z1124,(R u57 Z2067 57),(R u56 Z2768 56)⟩,⟨⟨Z602,Z3975,Z602,Z602⟩,Z1384,Z2238,(R u57 Z2952 57)⟩,⟨⟨Z780,Z4148,Z780,Z780⟩,Z1571,Z2383,Z3321⟩⟩,⟨⟨⟨Z284,Z3616,Z284,Z284⟩,Z986,Z1841,Z2632⟩,⟨⟨Z503,Z3823,Z503,Z503⟩,(R u71 Z1171 71),Z2130,(R u56 Z2815 56)⟩,⟨⟨Z679,Z4012,Z679,Z679⟩,(R Z1471 u61 61),(R u124 Z2265 124),(R u128 (R u124 Z3095 124) 128)⟩,⟨Z809,Z1603,(R Z2434 u103 103),Z3384⟩⟩⟩,⟨⟨⟨⟨Z35,Z3445,Z35,Z35⟩,Z877,Z1723,(R u128 Z2480 128)⟩,⟨⟨(R u71 Z365 71),Z3665,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1028,Z1905,Z2677⟩,⟨⟨Z547,Z3878,Z547,Z547⟩,Z1219,Z2168,(R (R u56 Z2881 56) u64 64)⟩,⟨⟨(R u7 Z722 7),Z4045,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1516,Z2329,(R u128 Z3186 128)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3509,(R u65 Z71 65),(R u65 Z71 65)⟩,Z922,Z1755,Z2557⟩,⟨⟨Z440,Z3724,Z440,Z440⟩,Z1103,(R u56 Z2025 56),(R u101 Z2742 101)⟩,⟨⟨Z576,Z3953,Z576,Z576⟩,(R u121 Z1280 121),(R Z2220 u123 123),(R u121 Z2932 121)⟩,⟨⟨Z764,Z4132,Z764,Z764⟩,Z1555,Z2366,(R u128 Z3246 128)⟩⟩,⟨⟨⟨Z182,Z3585,Z182,Z182⟩,Z961,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2594⟩,⟨⟨Z484,Z3780,Z484,Z484⟩,Z1128,(R u57 Z2080 57),Z2788⟩,⟨⟨Z628,Z3987,Z628,Z628⟩,(R (R Z1391 u92 92) u123 123),(R u124 Z2252 124),(R u124 (R u121 Z2975 121) 124)⟩,⟨⟨Z790,Z4157,Z790,Z790⟩,Z1581,Z2392,Z3325⟩⟩,⟨⟨⟨Z290,Z3620,Z290,Z290⟩,Z996,Z1847,(R Z2644 u123 123)⟩,⟨⟨(R Z515 u3 3),Z3829,(R Z515 u3 3),(R Z515 u3 3)⟩,Z1177,Z2139,Z2843⟩,⟨⟨Z685,(R (R Z4019 u26 26) u90 90),Z685,Z685⟩,Z1489,(R u124 Z2269 124),(R u121 Z3137 121)⟩,⟨(R u1 Z817 1),Z1608,Z2439,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3467,(R u1 Z42 1),(R u1 Z42 1)⟩,Z891,Z1728,(R u57 Z2493 57)⟩,⟨⟨(R u71 Z369 71),Z3690,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1046 u5 5),(R u101 Z1932 101),(R u124 Z2687 124)⟩,⟨⟨Z557,Z3882,Z557,Z557⟩,(R Z1232 u120 120),Z2189,(R u57 Z2914 57)⟩,⟨⟨(R u71 Z733 71),Z4070,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1528,Z2335,(R u128 Z3200 128)⟩⟩,⟨⟨⟨Z156,Z3515,Z156,Z156⟩,(R Z938 u3 3),(R Z1759 u97 97),Z2564⟩,⟨⟨Z451,Z3756,Z451,Z451⟩,Z1108,(R u56 Z2031 56),(R u56 Z2754 56)⟩,⟨⟨Z583,Z3959,Z583,Z583⟩,Z1362,Z2224,(R u121 Z2940 121)⟩,⟨⟨Z770,Z4138,Z770,Z770⟩,Z1559,Z2371,(R u128 (R u124 Z3296 124) 128)⟩⟩,⟨⟨⟨Z186,Z3595,Z186,Z186⟩,(R Z969 u67 67),Z1821,Z2613⟩,⟨⟨(R Z491 u90 90),Z3786,(R Z491 u90 90),(R Z491 u90 90)⟩,(R u7 Z1145 7),(R u121 Z2102 121),Z2799⟩,⟨⟨Z644,Z3993,Z644,Z644⟩,Z1400,Z2256,(R u57 Z3010 57)⟩,⟨Z797,Z1585,(R Z2408 u39 39),Z3335⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3644,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1002,Z1859,(R u56 Z2648 56)⟩,⟨⟨Z525,Z3833,Z525,Z525⟩,(R u56 Z1189 56),Z2143,(R (R Z2855 u103 103) u120 120)⟩,⟨⟨Z701,(R (R Z4027 u26 26) u90 90),Z701,Z701⟩,Z1496,(R u37 Z2281 37),(R u121 Z3144 121)⟩,⟨(R u65 Z840 65),Z1620,Z2446,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3495,(R u65 Z63 65),(R u65 Z63 65)⟩,Z903,(R Z1735 u33 33),(R u121 Z2516 121)⟩,⟨⟨(R u1 Z389 1),Z3712,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1058,(R u101 Z1937 101),(R Z2696 u120 120)⟩,⟨⟨Z564,Z3886,Z564,Z564⟩,(R u57 Z1250 57),Z2195,(R u57 Z2920 57)⟩,⟨⟨(R u71 Z742 71),Z4077,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1536,Z2343,Z3231⟩⟩,⟨⟨⟨Z160,Z3572,Z160,Z160⟩,Z945,(R Z1763 u97 97),Z2573⟩,⟨⟨(R Z461 u26 26),Z3760,(R Z461 u26 26),(R Z461 u26 26)⟩,Z1115,Z2055,(R u56 Z2764 56)⟩,⟨⟨(R Z596 u92 92),Z3971,(R Z596 u92 92),(R Z596 u92 92)⟩,Z1366,Z2230,(R u121 Z2944 121)⟩,⟨⟨Z775,Z4142,Z775,Z775⟩,Z1564,Z2375,(R u128 (R u124 Z3309 124) 128)⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3610,(R Z190 u67 67),(R Z190 u67 67)⟩,Z975,Z1831,Z2619⟩,⟨⟨Z496,Z3792,Z496,Z496⟩,(R u71 Z1163 71),Z2117,(R u56 Z2807 56)⟩,⟨⟨Z671,(R (R Z3999 u26 26) u90 90),Z671,Z671⟩,Z1447,Z2260,(R u57 Z3014 57)⟩,⟨Z801,Z1594,Z2427,Z3351⟩⟩,⟨⟨⟨(R u7 Z339 7),Z3652,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1012,Z1868,(R u56 Z2654 56)⟩,⟨⟨Z532,Z3861,Z532,Z532⟩,(R u56 Z1197 56),Z2148,(R u56 Z2862 56)⟩,⟨⟨Z705,(R (R Z4033 u26 26) u90 90),Z705,Z705⟩,Z1500,(R Z2299 u61 61),Z3158⟩,⟨(R u65 Z853 65),(R Z1630 u64 64),(R Z2459 u64 64),Z3430⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3437,(R u65 Z22 65),(R u65 Z22 65)⟩,Z868,(R u128 Z1642 128),(R u128 Z2471 128)⟩,⟨⟨Z360,Z3660,Z360,Z360⟩,(R Z1021 u92 92),(R u101 Z1892 101),(R u56 Z2666 56)⟩,⟨⟨(R Z544 u67 67),Z3875,(R Z544 u67 67),(R Z544 u67 67)⟩,Z1209,Z2165,(R u56 Z2875 56)⟩,⟨⟨(R u7 Z716 7),Z4042,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1510,(R u101 Z2316 101),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3505,(R u65 Z68 65),(R u65 Z68 65)⟩,Z917,Z1752,(R u121 Z2532 121)⟩,⟨⟨(R u65 Z428 65),Z3719,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1076,Z1957,(R u101 Z2729 101)⟩,⟨⟨Z572,Z3945,Z572,Z572⟩,(R u121 Z1276 121),Z2214,(R u57 Z2928 57)⟩,⟨⟨(R u71 Z751 71),Z4109,(R u71 Z751 71),(R u71 Z751 71)⟩,(R Z1552 u90 90),Z2361,(R u128 Z3240 128)⟩⟩,⟨⟨⟨Z179,Z3579,Z179,Z179⟩,Z954,(R (R (R Z1791 u3 3) u33 33) u39 39),Z2591⟩,⟨⟨Z477,Z3775,Z477,Z477⟩,Z1125,(R u57 Z2070 57),Z2771⟩,⟨⟨Z609,Z3979,Z609,Z609⟩,(R Z1388 u92 92),Z2241,(R u57 Z2954 57)⟩,⟨⟨Z785,Z4151,Z785,Z785⟩,Z1572,Z2385,Z3322⟩⟩,⟨⟨⟨Z285,Z3617,Z285,Z285⟩,Z992,Z1842,Z2636⟩,⟨⟨Z509,Z3826,Z509,Z509⟩,(R u71 Z1172 71),Z2135,Z2817⟩,⟨⟨Z680,Z4015,Z680,Z680⟩,(R Z1472 u61 61),(R u124 Z2266 124),(R u124 (R (R Z3102 u92 92) u123 123) 124)⟩,⟨Z810,Z1604,Z2435,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3446,(R u1 Z36 1),(R u1 Z36 1)⟩,Z880,Z1724,Z2483⟩,⟨⟨(R u71 Z366 71),Z3666,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1030,(R u37 Z1906 37),(R u124 Z2681 124)⟩,⟨⟨Z549,Z3879,Z549,Z549⟩,Z1220,Z2169,(R (R u56 Z2883 56) u64 64)⟩,⟨⟨(R u7 Z723 7),Z4049,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1520,Z2330,(R u128 Z3187 128)⟩⟩,⟨⟨⟨Z87,Z3510,Z87,Z87⟩,Z924,Z1756,Z2560⟩,⟨⟨Z441,Z3733,Z441,Z441⟩,Z1104,(R u56 Z2028 56),(R u101 Z2745 101)⟩,⟨⟨Z577,Z3954,Z577,Z577⟩,Z1341,(R Z2221 u123 123),(R u121 Z2933 121)⟩,⟨⟨Z765,Z4133,Z765,Z765⟩,Z1556,Z2367,(R u128 Z3247 128)⟩⟩,⟨⟨⟨Z183,Z3589,Z183,Z183⟩,(R Z964 u67 67),(R (R (R Z1817 u67 67) u97 97) u103 103),Z2604⟩,⟨⟨(R Z487 u90 90),Z3782,(R Z487 u90 90),(R Z487 u90 90)⟩,(R u7 Z1132 7),(R u121 Z2093 121),Z2796⟩,⟨⟨Z631,Z3990,Z631,Z631⟩,(R (R Z1392 u92 92) u123 123),Z2253,(R u121 Z2977 121)⟩,⟨⟨Z791,Z4160,Z791,Z791⟩,Z1582,Z2394,Z3327⟩⟩,⟨⟨⟨Z293,Z3632,Z293,Z293⟩,Z997,Z1848,(R Z2645 u123 123)⟩,⟨⟨(R Z519 u3 3),Z3830,(R Z519 u3 3),(R Z519 u3 3)⟩,Z1182,Z2140,Z2845⟩,⟨⟨Z697,(R (R Z4022 u26 26) u90 90),Z697,Z697⟩,Z1490,Z2271,(R u121 Z3138 121)⟩,⟨(R u1 Z823 1),Z1609,Z2440,Z3397⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3469,(R u1 Z44 1),(R u1 Z44 1)⟩,Z894,Z1729,(R u57 Z2497 57)⟩,⟨⟨(R u71 Z370 71),Z3707,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1049 u5 5),(R u101 Z1933 101),(R u124 Z2688 124)⟩,⟨⟨Z558,Z3883,Z558,Z558⟩,(R Z1233 u120 120),Z2191,(R u57 Z2916 57)⟩,⟨⟨(R u71 Z736 71),Z4071,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1529,Z2340,Z3209⟩⟩,⟨⟨⟨Z157,Z3519,Z157,Z157⟩,(R Z940 u3 3),(R Z1760 u97 97),Z2565⟩,⟨⟨Z453,Z3757,Z453,Z453⟩,Z1109,(R Z2033 u39 39),(R u56 Z2755 56)⟩,⟨⟨(R Z593 u92 92),Z3961,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1363,Z2225,(R u121 Z2941 121)⟩,⟨⟨Z771,Z4139,Z771,Z771⟩,Z1560,Z2372,(R u128 (R u124 Z3297 124) 128)⟩⟩,⟨⟨⟨Z187,Z3599,Z187,Z187⟩,Z970,Z1822,Z2615⟩,⟨⟨(R Z492 u90 90),Z3787,(R Z492 u90 90),(R Z492 u90 90)⟩,(R u7 Z1148 7),(R u121 Z2106 121),(R Z2800 u120 120)⟩,⟨⟨(R Z647 u69 69),Z3994,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1402,(R u124 Z2257 124),(R u57 Z3011 57)⟩,⟨Z798,Z1590,Z2409,Z3337⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3645,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1003,Z1865,Z2650⟩,⟨⟨Z526,Z3835,Z526,Z526⟩,(R u56 Z1191 56),Z2144,(R (R Z2856 u103 103) u120 120)⟩,⟨⟨Z702,(R (R Z4028 u26 26) u90 90),Z702,Z702⟩,Z1497,(R u37 Z2285 37),(R u121 Z3149 121)⟩,⟨(R u65 Z843 65),Z1623,Z2453,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3496,(R u65 Z64 65),(R u65 Z64 65)⟩,Z906,(R Z1737 u33 33),(R u121 Z2519 121)⟩,⟨⟨(R u1 Z398 1),Z3713,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1060,(R u101 Z1938 101),Z2700⟩,⟨⟨Z567,Z3940,Z567,Z567⟩,(R u57 Z1251 57),Z2196,(R u57 Z2921 57)⟩,⟨⟨(R u71 Z745 71),Z4105,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1540,Z2345,(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨⟨Z161,Z3574,Z161,Z161⟩,Z947,Z1765,Z2580⟩,⟨⟨(R Z465 u26 26),Z3761,(R Z465 u26 26),(R Z465 u26 26)⟩,Z1120,(R (R Z2058 u103 103) u120 120),(R u56 Z2765 56)⟩,⟨⟨(R Z597 u92 92),Z3972,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1367,Z2232,(R (R u121 Z2945 121) u123 123)⟩,⟨⟨Z776,Z4145,Z776,Z776⟩,Z1566,Z2376,(R u128 (R Z3314 u120 120) 128)⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3613,(R Z191 u67 67),(R Z191 u67 67)⟩,Z981,Z1836,Z2624⟩,⟨⟨Z497,Z3801,Z497,Z497⟩,(R u71 Z1165 71),Z2124,(R u56 Z2808 56)⟩,⟨⟨Z674,Z4005,Z674,Z674⟩,Z1458,(R u124 Z2261 124),(R u57 Z3015 57)⟩,⟨Z802,Z1595,(R Z2430 u103 103),Z3353⟩⟩,⟨⟨⟨(R u7 Z340 7),Z3653,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1017 u92 92),Z1869,Z2657⟩,⟨⟨Z535,Z3866,Z535,Z535⟩,Z1199,Z2152,(R u56 Z2863 56)⟩,⟨⟨(R u7 Z707 7),Z4034,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1502,(R u101 Z2304 101),Z3178⟩,⟨(R u65 Z856 65),(R Z1631 u64 64),(R Z2460 u64 64),Z3432⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3439,(R u65 Z31 65),(R u65 Z31 65)⟩,Z871,(R Z1653 u92 92),(R u128 Z2473 128)⟩,⟨⟨(R u71 Z361 71),Z3661,(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z1022 u92 92),(R u101 Z1901 101),(R u124 Z2675 124)⟩,⟨⟨(R Z545 u67 67),Z3876,(R Z545 u67 67),(R Z545 u67 67)⟩,Z1210,Z2166,(R u56 Z2878 56)⟩,⟨⟨(R u7 Z719 7),Z4043,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1514,(R u101 Z2317 101),(R Z3183 u61 61)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3506,(R u65 Z69 65),(R u65 Z69 65)⟩,Z919,Z1753,(R Z2537 u97 97)⟩,⟨⟨(R u65 Z431 65),Z3721,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1087,Z2011,(R u101 Z2736 101)⟩,⟨⟨Z573,Z3951,Z573,Z573⟩,(R u121 Z1277 121),(R Z2217 u123 123),(R (R u57 Z2929 57) u61 61)⟩,⟨⟨Z758,Z4112,Z758,Z758⟩,Z1553,Z2362,(R u128 Z3241 128)⟩⟩,⟨⟨⟨Z180,Z3582,Z180,Z180⟩,Z956,Z1799,Z2592⟩,⟨⟨Z479,Z3776,Z479,Z479⟩,Z1126,(R u57 Z2074 57),Z2784⟩,⟨⟨(R Z621 u5 5),(R (R Z3981 u26 26) u90 90),(R Z621 u5 5),(R Z621 u5 5)⟩,(R (R Z1389 u92 92) u123 123),Z2250,(R u124 (R u121 Z2973 121) 124)⟩,⟨⟨Z787,Z4153,Z787,Z787⟩,Z1579,Z2388,Z3323⟩⟩,⟨⟨⟨Z287,Z3618,Z287,Z287⟩,Z994,Z1843,(R Z2641 u123 123)⟩,⟨⟨Z512,Z3827,Z512,Z512⟩,(R u71 Z1174 71),Z2136,Z2824⟩,⟨⟨Z682,(R (R Z4017 u26 26) u90 90),Z682,Z682⟩,(R Z1473 u61 61),Z2267,(R u121 Z3132 121)⟩,⟨Z811,Z1606,Z2436,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3452,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z885 u26 26),Z1726,Z2488⟩,⟨⟨(R u71 Z367 71),Z3670,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1041,(R u37 Z1907 37),(R u124 Z2682 124)⟩,⟨⟨Z551,Z3880,Z551,Z551⟩,Z1222,Z2170,(R (R u56 Z2884 56) u64 64)⟩,⟨⟨(R u7 Z725 7),Z4050,(R u7 Z725 7),(R u7 Z725 7)⟩,(R Z1521 u26 26),Z2332,(R u128 Z3198 128)⟩⟩,⟨⟨⟨Z141,Z3512,Z141,Z141⟩,Z926,Z1757,Z2562⟩,⟨⟨Z444,Z3752,Z444,Z444⟩,Z1106,Z2029,Z2748⟩,⟨⟨Z579,Z3955,Z579,Z579⟩,Z1346,(R Z2222 u123 123),(R u121 Z2934 121)⟩,⟨⟨Z768,Z4134,Z768,Z768⟩,Z1557,Z2368,(R Z3263 u123 123)⟩⟩,⟨⟨⟨Z184,Z3591,Z184,Z184⟩,(R Z966 u67 67),Z1818,Z2606⟩,⟨⟨(R Z489 u90 90),Z3783,(R Z489 u90 90),(R Z489 u90 90)⟩,(R u7 Z1135 7),(R u121 Z2096 121),Z2797⟩,⟨⟨Z632,Z3991,Z632,Z632⟩,(R Z1393 u123 123),Z2254,(R u121 Z2978 121)⟩,⟨⟨Z795,Z4161,Z795,Z795⟩,Z1583,Z2401,Z3328⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3635,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z999,Z1850,(R Z2646 u123 123)⟩,⟨⟨Z522,Z3831,Z522,Z522⟩,Z1184,Z2141,Z2850⟩,⟨⟨Z699,(R (R Z4025 u26 26) u90 90),Z699,Z699⟩,Z1494,Z2276,(R u121 Z3142 121)⟩,⟨(R u1 Z827 1),Z1611,Z2442,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3486,(R u1 Z45 1),(R u1 Z45 1)⟩,Z897,Z1732,(R u57 Z2499 57)⟩,⟨⟨Z386,Z3708,Z386,Z386⟩,Z1051,(R u101 Z1934 101),Z2689⟩,⟨⟨Z560,Z3884,Z560,Z560⟩,Z1235,Z2193,(R u57 Z2917 57)⟩,⟨⟨(R u71 Z739 71),Z4072,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1534,Z2341,Z3211⟩⟩,⟨⟨⟨Z158,Z3522,Z158,Z158⟩,(R Z943 u3 3),(R Z1761 u97 97),Z2567⟩,⟨⟨Z455,Z3758,Z455,Z455⟩,Z1112,Z2050,(R u56 Z2757 56)⟩,⟨⟨Z594,(R (R Z3962 u26 26) u90 90),Z594,Z594⟩,Z1364,Z2227,(R u121 Z2942 121)⟩,⟨⟨Z772,Z4140,Z772,Z772⟩,Z1562,Z2373,(R u128 (R u124 Z3302 124) 128)⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3602,(R Z188 u67 67),(R Z188 u67 67)⟩,Z971,Z1823,Z2616⟩,⟨⟨Z493,Z3789,Z493,Z493⟩,(R u7 Z1149 7),(R u121 Z2109 121),(R Z2802 u120 120)⟩,⟨⟨Z652,Z3997,Z652,Z652⟩,Z1411,Z2258,(R u57 Z3012 57)⟩,⟨Z799,Z1591,Z2415,Z3339⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3647,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z1006,Z1866,Z2651⟩,⟨⟨Z529,Z3837,Z529,Z529⟩,Z1193,Z2145,(R (R Z2857 u103 103) u120 120)⟩,⟨⟨Z703,(R (R Z4029 u26 26) u90 90),Z703,Z703⟩,Z1498,(R u37 Z2291 37),(R u121 Z3150 121)⟩,⟨(R u65 Z847 65),(R Z1628 u64 64),(R Z2456 u64 64),Z3425⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3500,(R u65 Z65 65),(R u65 Z65 65)⟩,Z909,Z1749,(R u121 Z2523 121)⟩,⟨⟨(R u65 Z415 65),Z3715,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1067,(R u101 Z1939 101),(R u37 Z2703 37)⟩,⟨⟨Z569,Z3941,Z569,Z569⟩,(R u57 Z1253 57),Z2198,(R u57 Z2922 57)⟩,⟨⟨(R u71 Z746 71),Z4106,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1546,Z2346,(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3575,(R Z163 u3 3),(R Z163 u3 3)⟩,Z948,Z1773,Z2588⟩,⟨⟨Z467,Z3762,Z467,Z467⟩,Z1121,(R (R Z2061 u103 103) u120 120),(R u56 Z2766 56)⟩,⟨⟨(R Z598 u92 92),Z3973,(R Z598 u92 92),(R Z598 u92 92)⟩,Z1378,Z2234,Z2946⟩,⟨⟨Z777,Z4146,Z777,Z777⟩,Z1568,Z2379,Z3318⟩⟩,⟨⟨⟨Z247,Z3614,Z247,Z247⟩,Z982,Z1839,Z2626⟩,⟨⟨Z499,Z3803,Z499,Z499⟩,(R u71 Z1167 71),Z2126,(R u56 Z2811 56)⟩,⟨⟨Z675,Z4008,Z675,Z675⟩,(R Z1469 u61 61),(R u124 Z2263 124),(R u128 (R u124 Z3089 124) 128)⟩,⟨Z803,Z1597,(R Z2432 u103 103),Z3373⟩⟩,⟨⟨⟨(R u7 Z341 7),Z3654,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1018 u92 92),Z1870,(R u56 Z2659 56)⟩,⟨⟨Z538,Z3868,Z538,Z538⟩,(R u56 Z1200 56),Z2154,(R u56 Z2866 56)⟩,⟨⟨(R u7 Z710 7),Z4035,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1503,(R u101 Z2307 101),(R (R Z3179 u61 61) u64 64)⟩,⟨Z859,(R Z1632 u64 64),(R Z2461 u64 64),Z3433⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1568646 ok1568646)
